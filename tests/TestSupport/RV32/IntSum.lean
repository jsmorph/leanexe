module

public import TestSupport.RV32.Esp32c3
public import TestSupport.RV32.Oled
public import TestSupport.RV32.IntSumSpec

@[expose] public section

/-!
A program for the ESP32-C3 board that reads one decimal integer per line on UART0, clips each to
[0, 63], and shows on the display the count of the integers read and their running sum modulo 64.
`tests/TestSupport/RV32/IntSumSpec.lean` holds the specification, `specRun`, and the parser on
words, `feed`, and `feed_correct` of `tests/TestSupport/RV32/IntSumProof.lean` states that `feed`
over the bytes of any list of lines gives the verdicts, counts, and sums of `specRun`.

`intTick` is the program's step.  It reads UART0's status and the received byte when one waits,
passes the byte to `feed`, and after each line writes a reply on UART0: "OK", the count, and the
sum, in decimal, separated by spaces, for an integer, and "ERR" for any other line, each ended by a
line feed, one byte for each status read that shows fewer than 120 bytes in the transmit FIFO.  It
reads no input while a reply is pending.  Its display, through the driver of
`tests/TestSupport/RV32/Oled.lean`, shows "LEANEXE", "N" and the count, and "S" and the sum.  The
step's parser state changes only through `feed` of each byte read from `UART_FIFO_REG`, so the
theorem states its count and sum; the replies' and the lines' decimal text and the windows'
requests are not covered by a theorem.
-/

namespace TestSupport.RV32.IntSum

open LeanExe.RV32 LeanExe.Native TestSupport.RV32.Esp32c3 TestSupport.RV32.Display
open LeanExe.Pipeline (Flat)

/-! ## Decimal text -/

/-- 10 to the power `k`, for `k` up to 19. -/
def pow10 (k : UInt64) : UInt64 :=
  if k == 0 then 1 else if k == 1 then 10 else if k == 2 then 100 else if k == 3 then 1000
  else if k == 4 then 10000 else if k == 5 then 100000 else if k == 6 then 1000000
  else if k == 7 then 10000000 else if k == 8 then 100000000 else if k == 9 then 1000000000
  else if k == 10 then 10000000000 else if k == 11 then 100000000000
  else if k == 12 then 1000000000000 else if k == 13 then 10000000000000
  else if k == 14 then 100000000000000 else if k == 15 then 1000000000000000
  else if k == 16 then 10000000000000000 else if k == 17 then 100000000000000000
  else if k == 18 then 1000000000000000000 else 10000000000000000000

/-- The number of decimal digits of `x`. -/
def ndig (x : UInt64) : UInt64 :=
  if x < 10 then 1 else if x < 100 then 2 else if x < 1000 then 3 else if x < 10000 then 4
  else if x < 100000 then 5 else if x < 1000000 then 6 else if x < 10000000 then 7
  else if x < 100000000 then 8 else if x < 1000000000 then 9 else if x < 10000000000 then 10
  else if x < 100000000000 then 11 else if x < 1000000000000 then 12
  else if x < 10000000000000 then 13 else if x < 100000000000000 then 14
  else if x < 1000000000000000 then 15 else if x < 10000000000000000 then 16
  else if x < 100000000000000000 then 17 else if x < 1000000000000000000 then 18
  else if x < 10000000000000000000 then 19 else 20

/-- Character `i` of the decimal text of `x`, the most significant first, for `i` below
`ndig x`. -/
def digitChar (x i : UInt64) : UInt64 := 48 + (x / pow10 (ndig x - 1 - i)) % 10

/-- Character `p` of a display line of the letter `tag`, a space, and the decimal text of `x`,
whose digits past the line's 12 characters are cut. -/
def lineChar (tag x p : UInt64) : UInt64 :=
  if p == 0 then tag else if p == 1 then 0x20
  else if p - 2 < ndig x then digitChar x (p - 2) else 0x20

/-- The two words of the display line of the letter `tag` and the number `x`. -/
def numLine (tag x : UInt64) : UInt64 × UInt64 :=
  (lineChar tag x 0 ||| (lineChar tag x 1 <<< 8) ||| (lineChar tag x 2 <<< 16) |||
    (lineChar tag x 3 <<< 24) ||| (lineChar tag x 4 <<< 32) ||| (lineChar tag x 5 <<< 40) |||
    (lineChar tag x 6 <<< 48) ||| (lineChar tag x 7 <<< 56),
   lineChar tag x 8 ||| (lineChar tag x 9 <<< 8) ||| (lineChar tag x 10 <<< 16) |||
    (lineChar tag x 11 <<< 24))

/-- Byte `p` of the reply of kind `k`, 1 for "OK", the count `c`, and the sum `s`, 2 for "ERR",
each ended by a line feed, or 256 past its end. -/
def replyByte (k c s p : UInt64) : UInt64 :=
  if k == 2 then
    if p == 0 then 0x45 else if p == 1 then 0x52 else if p == 2 then 0x52
    else if p == 3 then 0x0A else 256
  else
    let nc := ndig c
    let ns := ndig s
    if p == 0 then 0x4F else if p == 1 then 0x4B else if p == 2 then 0x20
    else if p - 3 < nc then digitChar c (p - 3)
    else if p - 3 == nc then 0x20
    else if p - 4 - nc < ns then digitChar s (p - 4 - nc)
    else if p - 4 - nc == ns then 0x0A else 256

/-! ## The step -/

instance : Flat Acc (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun a => (a.ph, a.neg, a.cr, a.val, a.count, a.sum)⟩

/-- The step's state. -/
structure IntState where
  /-- The last request: 0 the UART's status, 1 its FIFO, 2 a bus transition, 3 the driver's
  read, 4 a reply byte. -/
  pend : UInt64
  acc : Acc
  /-- The reply in progress: 0 none, 1 "OK", 2 "ERR", and the position of its next byte. -/
  rk : UInt64
  rpos : UInt64
  /-- Lines 2 and 3. -/
  l2a : UInt64
  l2b : UInt64
  l3a : UInt64
  l3b : UInt64
  disp : Oled

instance : Flat IntState (UInt64 × Acc × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × Oled) :=
  ⟨fun s => (s.pend, s.acc, s.rk, s.rpos, s.l2a, s.l2b, s.l3a, s.l3b, s.disp)⟩

/-- Line 1, "  LEANEXE   ". -/
@[inline] def l1a : UInt64 := 0x58454E41454C2020
@[inline] def l1b : UInt64 := 0x20202045

/-- The display's turn: the driver's next request, or the UART's status when the display shows
its lines. -/
@[inline] def displayTurn (s : IntState) : IntState × UInt64 :=
  if oledIdle s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b then ({ s with pend := 0 }, readReq 7)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b
    ({ s with pend := 2 + d.rd, disp := d }, r)

/-- The step. -/
def intTick (s : IntState) (v : UInt64) : IntState × UInt64 :=
  let s := if s.pend == 3 then { s with disp := oledTake s.disp v } else s
  if s.pend == 1 then
    let (a, out) := feed s.acc (v &&& 255)
    if out == 0 then ({ s with pend := 0, acc := a }, readReq 7)
    else
      let (l2a, l2b) := numLine 0x4E a.count
      let (l3a, l3b) := numLine 0x53 a.sum
      ({ s with pend := 0, acc := a, rk := out, rpos := 0, l2a, l2b, l3a, l3b }, readReq 7)
  else if s.pend == 0 then
    if s.rk != 0 && (v >>> 16) &&& 0x3FF < 120 then
      let b := replyByte s.rk s.acc.count s.acc.sum s.rpos
      let last := replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) == 256
      ({ s with pend := 4, rpos := s.rpos + 1, rk := if last then 0 else s.rk }, writeReq 0 b)
    else if s.rk == 0 && v &&& 0x3FF != 0 then ({ s with pend := 1 }, readReq 0)
    else displayTurn s
  else if s.pend == 2 && s.disp.t &&& 31 != 0 then displayTurn s
  else ({ s with pend := 0 }, readReq 7)

verified_compile (pages := 1) (cap := 1) intCompiled := [readReq, writeReq, initCmd,
  TestSupport.RV32.Font5x7.glyph, txByte, hwReq, hwNext, pow10, ndig, digitChar, lineChar, numLine,
  replyByte, intTick]

/-- The state in which `intTick` starts: no line read, line 2 "N 0", and line 3 "S 0". -/
def intInit : IntState :=
  ⟨2, Acc.start 0 0, 0, 0, 0x202020202030204E, 0x20202020, 0x2020202020302053, 0x20202020,
    oledInit⟩

/-- The words of `intTick`'s state. -/
def intWords (s : IntState) : List UInt64 :=
  [s.pend, s.acc.ph, s.acc.neg, s.acc.cr, s.acc.val, s.acc.count, s.acc.sum, s.rk, s.rpos, s.l2a,
    s.l2b, s.l3a, s.l3b] ++ oledWords s.disp

/-- The layout of the image: the watchdogs' initialization and I2C0's. -/
def intBoot : Boot := { boot with init := init ++ i2cInit }

/-- The bytes of the image, run from SRAM: `intTick`, function 15 of `intCompiled.module`, from
`intInit`. -/
def intImage : GenM (List UInt8) := sramImage intBoot intCompiled.module 15 (intWords intInit)

/-- The address of the loop's head of the image's `main`. -/
def intHead : UInt32 := sramHead intCompiled.module 15 (intWords intInit)

end TestSupport.RV32.IntSum
