module

public import TestSupport.RV32.Esp32c3
public import TestSupport.RV32.Oled

@[expose] public section

/-!
Programs with requests for the display of the ESP32-C3 board, through the driver of
`tests/TestSupport/RV32/Oled.lean`.

`probeTick` finds the display's bus: it sends, twice, the address byte alone to the addresses
`0x3C` and `0x3D` on the pin pairs (SDA, SCL) = (5, 6), (6, 5), (8, 9), and (9, 8), with the
driver's `busReq`, and sets bit `j - 1` of `acks` when transaction `j` was acknowledged.  Its image
initializes the pins 5, 6, 8, and 9 for the bus.

`rxTick` shows what UART0 receives.  It reads UART0's status, and the received byte when one
waits; while the receive FIFO is empty it gives the display its windows, and it reads the status
again after every 32nd transition of a transaction and after each transaction, so that the 128
bytes of the FIFO hold what arrives meanwhile.  It passes a value read to `oledTake` only after the
driver's read.  Its
lines are "LEANEXE", "RX" and the count of bytes received, and the last 12 bytes received, the
oldest first.  It counts the bytes in packed decimal in `bcd` and forms line 2 from the count when a
byte arrives.

`numTick` shows the last line of text that UART0 delivers: line 1 "LEANEXE", line 2 the first 12
characters of the last nonempty line, ended by `0x0A` or `0x0D`, "42" before the first, and line 3
blank.
-/

namespace TestSupport.RV32.Esp32c3Oled

open LeanExe.RV32 LeanExe.Native TestSupport.RV32.Esp32c3 TestSupport.RV32.Display
open LeanExe.Pipeline (Flat)

/-! ## The probe -/

/-- The SDA mask of the probe's transaction `j`. -/
@[inline] def prSda (j : UInt64) : UInt64 :=
  let p := ((j - 1) &&& 7) >>> 1
  if p == 0 then 0x20 else if p == 1 then 0x40 else if p == 2 then 0x100 else 0x200

/-- The SCL mask of the probe's transaction `j`. -/
@[inline] def prScl (j : UInt64) : UInt64 :=
  let p := ((j - 1) &&& 7) >>> 1
  if p == 0 then 0x40 else if p == 1 then 0x20 else if p == 2 then 0x200 else 0x100

/-- The address byte of the probe's transaction `j`: `0x3C` or `0x3D` with the write bit. -/
@[inline] def prAddr (j : UInt64) : UInt64 := if (j - 1) &&& 1 == 0 then 0x78 else 0x7A

/-- The probe's step: 16 transactions of one address byte, then the UART's status forever. -/
def probeTick (d : Oled) (v : UInt64) : Oled × UInt64 :=
  let j := d.job
  let d := if d.rd == 1 && v &&& prSda j == 0 then
    { d with acks := d.acks ||| ((1 : UInt64) <<< (j - 1)) } else d
  if j > 16 then ({ d with ctl := j }, readReq 7)
  else
    let t := d.t
    let r := busReq (prSda j) (prScl j) 1 (prAddr j) t
    let rd : UInt64 := if r == readReq 0x100F then 0x1000000 else 0
    (if t + 1 == 33 then { d with ctl := j + 1 }
     else { d with ctl := j ||| ((t + 1) <<< 8) ||| rd }, r)

/-! ## The display of UART0's bytes -/

/-- The state of `rxTick`. -/
structure RxState where
  /-- The last request: 0 the UART's status, 1 its FIFO, 2 a bus transition, 3 the driver's read.
  -/
  pend : UInt64
  /-- The number of bytes received, in packed decimal. -/
  bcd : UInt64
  /-- Line 2 and line 3. -/
  l2a : UInt64
  l2b : UInt64
  l3a : UInt64
  l3b : UInt64
  disp : Oled

instance : Flat RxState (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Oled) :=
  ⟨fun s => (s.pend, s.bcd, s.l2a, s.l2b, s.l3a, s.l3b, s.disp)⟩

/-- Line 1, "  LEANEXE   ", in its two words. -/
@[inline] def l1a : UInt64 := 0x58454E41454C2020
@[inline] def l1b : UInt64 := 0x20202045

/-- The packed decimal `a` plus 1, for `a` of at most 15 digits. -/
@[inline] def bcdInc (a : UInt64) : UInt64 :=
  let t1 := a + 0x0666666666666666
  let t2 := t1 + 1
  let t5 := (t2 ^^^ (t1 ^^^ 1) ^^^ 0xFFFFFFFFFFFFFFFF) &&& 0x1111111111111110
  t2 - ((t5 >>> 2) ||| (t5 >>> 3))

/-- The number of decimal digits of the packed decimal `x`, at most 9. -/
def digits (x : UInt64) : UInt64 :=
  if x < 0x10 then 1 else if x < 0x100 then 2 else if x < 0x1000 then 3
  else if x < 0x10000 then 4 else if x < 0x100000 then 5 else if x < 0x1000000 then 6
  else if x < 0x10000000 then 7 else if x < 0x100000000 then 8 else 9

/-- Character `p` of line 2: "RX", a space, and the `n` low digits of the packed decimal `x`. -/
def countChar (x n p : UInt64) : UInt64 :=
  if p == 0 then 0x52 else if p == 1 then 0x58 else if p == 2 then 0x20
  else if p - 3 < n then 0x30 + ((x >>> (4 * (n - 1 - (p - 3)))) &&& 15) else 0x20

/-- The first word of line 2 for the packed decimal `x`. -/
def countA (x : UInt64) : UInt64 :=
  let n := digits x
  (0x205852 : UInt64) ||| (countChar x n 3 <<< 24) ||| (countChar x n 4 <<< 32) |||
    (countChar x n 5 <<< 40) ||| (countChar x n 6 <<< 48) ||| (countChar x n 7 <<< 56)

/-- The second word of line 2 for the packed decimal `x`. -/
def countB (x : UInt64) : UInt64 :=
  let n := digits x
  countChar x n 8 ||| (countChar x n 9 <<< 8) ||| (countChar x n 10 <<< 16) |||
    (countChar x n 11 <<< 24)

/-- The state after the byte `b` arrived. -/
def received (s : RxState) (b : UInt64) : RxState :=
  let x := bcdInc s.bcd
  { s with
    pend := 0
    bcd := x
    l2a := countA x
    l2b := countB x
    l3a := (s.l3a >>> 8) ||| ((s.l3b &&& 255) <<< 56)
    l3b := (s.l3b >>> 8) ||| (b <<< 24) }

/-- The display's step. -/
def rxTick (s : RxState) (v : UInt64) : RxState × UInt64 :=
  let s := if s.pend == 3 then { s with disp := oledTake s.disp v } else s
  if s.pend == 1 then (received s (v &&& 255), readReq 7)
  else if s.pend == 0 && v &&& 0x3FF != 0 then ({ s with pend := 1 }, readReq 0)
  else if s.pend != 0 && s.disp.t &&& 31 == 0 then ({ s with pend := 0 }, readReq 7)
  else if oledIdle s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b then ({ s with pend := 0 }, readReq 7)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b
    ({ s with pend := 2 + d.rd, disp := d }, r)

/-! ## The display of the last line received -/

/-- The state of `numTick`. -/
structure NumState where
  /-- The last request: 0 the UART's status, 1 its FIFO, 2 a bus transition, 3 the driver's read.
  -/
  pend : UInt64
  /-- The characters of the line in progress, spaces after its `n` characters. -/
  bufA : UInt64
  bufB : UInt64
  n : UInt64
  /-- Line 2. -/
  l2a : UInt64
  l2b : UInt64
  disp : Oled

instance : Flat NumState (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Oled) :=
  ⟨fun s => (s.pend, s.bufA, s.bufB, s.n, s.l2a, s.l2b, s.disp)⟩

/-- The state after the byte `b` arrived: the end of a nonempty line moves it to line 2, and
another byte joins the line in progress while it has fewer than 12. -/
@[inline] def numByte (s : NumState) (b : UInt64) : NumState :=
  if b == 0x0A || b == 0x0D then
    if s.n == 0 then { s with pend := 0 }
    else
      { s with
        pend := 0, l2a := s.bufA, l2b := s.bufB, bufA := 0x2020202020202020, bufB := 0x20202020,
        n := 0 }
  else if s.n < 8 then
    { s with pend := 0, bufA := s.bufA ^^^ ((0x20 ^^^ b) <<< (8 * s.n)), n := s.n + 1 }
  else if s.n < 12 then
    { s with pend := 0, bufB := s.bufB ^^^ ((0x20 ^^^ b) <<< (8 * (s.n - 8))), n := s.n + 1 }
  else { s with pend := 0 }

/-- The step of the display of the last line received. -/
def numTick (s : NumState) (v : UInt64) : NumState × UInt64 :=
  let s := if s.pend == 3 then { s with disp := oledTake s.disp v } else s
  if s.pend == 1 then (numByte s (v &&& 255), readReq 7)
  else if s.pend == 0 && v &&& 0x3FF != 0 then ({ s with pend := 1 }, readReq 0)
  else if s.pend != 0 && s.disp.t &&& 31 == 0 then ({ s with pend := 0 }, readReq 7)
  else if oledIdle s.disp l1a l1b s.l2a s.l2b 0x2020202020202020 0x20202020 then
    ({ s with pend := 0 }, readReq 7)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a s.l2b 0x2020202020202020 0x20202020
    ({ s with pend := 2 + d.rd, disp := d }, r)

verified_compile (pages := 1) (cap := 1) oledCompiled := [readReq, writeReq, busReq, initCmd,
  TestSupport.RV32.Font5x7.glyph, txByte, hwReq, hwNext, probeTick, digits, countChar, countA,
  countB, received, rxTick, numTick]

/-- The state in which `numTick` starts: no character of a line, and line 2 "42". -/
def numInit : NumState :=
  ⟨2, 0x2020202020202020, 0x20202020, 0, 0x2020202020203234, 0x20202020, oledInit⟩

/-- The words of `numTick`'s state. -/
def numWords (s : NumState) : List UInt64 :=
  [s.pend, s.bufA, s.bufB, s.n, s.l2a, s.l2b] ++ oledWords s.disp

/-- The state in which `rxTick` starts: no byte received, line 2 "RX 0", and line 3 blank. -/
def rxInit : RxState :=
  ⟨2, 0, 0x2020202030205852, 0x20202020, 0x2020202020202020, 0x20202020, oledInit⟩

/-- The words of `rxTick`'s state. -/
def rxWords (s : RxState) : List UInt64 :=
  [s.pend, s.bcd, s.l2a, s.l2b, s.l3a, s.l3b] ++ oledWords s.disp

/-! ## The images -/

/-- The probe's layout: the watchdogs' initialization and that of the pins 5, 6, 8, and 9. -/
def probeBoot : Boot := { boot with init := init ++ gpioInit [5, 6, 8, 9] }

/-- The display's layout: the watchdogs' initialization and I2C0's. -/
def oledBoot : Boot := { boot with init := init ++ i2cInit }

/-- The probe's instructions: `probeTick`, function 10 of `oledCompiled.module`, from
`oledInit`. -/
def probeProgram : GenM (List Instr) :=
  bootProgram probeBoot oledCompiled.module 10 (oledWords oledInit) stackLimit devBase 0 0

/-- The display's instructions: `rxTick`, function 16 of `oledCompiled.module`, from `rxInit`. -/
def oledProgram : GenM (List Instr) :=
  bootProgram oledBoot oledCompiled.module 16 (rxWords rxInit) stackLimit devBase 0 0

/-- The instructions of the display of the last line: `numTick`, function 17 of
`oledCompiled.module`, from `numInit`. -/
def numProgram : GenM (List Instr) :=
  bootProgram oledBoot oledCompiled.module 17 (numWords numInit) stackLimit devBase 0 0

/-- The bytes of the image of the display of the last line. -/
def numImage : GenM (List UInt8) := do return directBytes (← numProgram)

/-- The address of the loop's head of the display of the last line. -/
def numHead : UInt32 := oledBoot.loopHead oledCompiled.module 17 (numWords numInit)

/-- The layout of the display's images with I2C0: the watchdogs' initialization and I2C0's. -/
def numBoot : Boot := { boot with init := init ++ i2cInit }

/-- The bytes of the image of the display of the last line with I2C0, run from SRAM. -/
def numSramImage : GenM (List UInt8) :=
  sramImage numBoot oledCompiled.module 17 (numWords numInit)

/-- The address of the loop's head of the display of the last line run from SRAM. -/
def numSramHead : UInt32 := sramHead oledCompiled.module 17 (numWords numInit)

/-- The bytes of the probe's image. -/
def probeImage : GenM (List UInt8) := do return directBytes (← probeProgram)

/-- The bytes of the display's image. -/
def oledImage : GenM (List UInt8) := do return directBytes (← oledProgram)

/-- The address of the loop's head of the probe's `main`. -/
def probeHead : UInt32 := probeBoot.loopHead oledCompiled.module 10 (oledWords oledInit)

/-- The address of the loop's head of the display's `main`. -/
def oledHead : UInt32 := oledBoot.loopHead oledCompiled.module 16 (rxWords rxInit)

end TestSupport.RV32.Esp32c3Oled
