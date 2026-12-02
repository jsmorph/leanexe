module

public import Demos.Pump.Step
public import Library.Numerics.Bignum.Flat
public import Verified.Reflect.Command
public import TestSupport.RV32.Esp32c3
public import LeanExe.RV32.Setup
public import TestSupport.RV32.Oled

@[expose] public section

/-!
The pump's leak posterior on the ESP32-C3 board.  The program reads the lines of the patch's
command on UART0, each three 0/1 flags separated by commas and ended by LF or CRLF, and after
each line writes the posterior's four places and LF, as the command does.  At an invalid line, or
at a line past the bound `lineBound`, it writes an error line with the line's number and then
reads no more input, as the command stops with status 2.  The step functions of
`Demos/Pump/Step.lean` read the lines and compute the posterior from the eight counts with the
bignum library, so the step allocates, and `main` resets the heap before each call of the step.

The display, through the driver of `tests/TestSupport/RV32/Oled.lean`, shows "LEANEXE" on line 1,
"P" and the posterior on line 2, from the prior 0.1000 before any line, and on line 3 "N", the
number of lines, and the last line's flags, or "ERR" and the line's number after an error line.

`pumpTick` is the step.  It reads UART0's status, reads the received byte when one waits and no
line is pending, and writes each byte of an output line after a status read that shows fewer than
120 bytes in the transmit FIFO.  A window that has neither gives the display its turn.  A line's
computation takes from 0.3 to about 12 million instructions, so it runs only in a window in which
the display's driver is between I2C transactions: inside a transaction, I2C0 holds SCL low
between two chunks, and a computation there outlasts the controller's timeout and aborts the
transfer.

The image runs from SRAM 1, into which its boot code copies the program from the flash's data
bus.  The program from `pumpInit` takes 65,646 instructions, more than the default 128 KiB room of
`sramImage`, so its room is the 272 KiB from `sramCodeData`, `0x40380000` on the instruction bus.
The area of the program's linear memory, one page and its header, follows from `0x3FCC4000`, and
the stack runs from `stackTop` down to the area's end at `0x3FCD5000`, 28,672 bytes.
-/

namespace TestSupport.RV32.Pump

open LeanExe.RV32 LeanExe.Native TestSupport.RV32.Esp32c3 TestSupport.RV32.Display Demos.Pump
open LeanExe.Pipeline (Flat)
open Library.Numerics.Bignum
open Library.Numerics.MultiPrecision Library.Numerics.Arithmetic.Uscale

/-- The bound on the number of lines, from the instructions of a window at an LF in the model:
11,793,456 at the 250th line of 0,0,0, the most costly pattern measured, 1 s at 20 MHz for 1.69
cycles an instruction. -/
def lineBound : UInt64 := 250

/-- Line 1, "  LEANEXE   ". -/
@[inline] def l1a : UInt64 := 0x58454E41454C2020
@[inline] def l1b : UInt64 := 0x20202045

/-- The first word of line 2 for the posterior `d` in ten-thousandths, "P d.dddd".  The second
word is four spaces. -/
def posLine (d : UInt64) : UInt64 :=
  (0x2050 : UInt64) ||| ((48 + d / 10000) <<< 16) ||| ((0x2E : UInt64) <<< 24) |||
    ((48 + d / 1000 % 10) <<< 32) ||| ((48 + d / 100 % 10) <<< 40) |||
    ((48 + d / 10 % 10) <<< 48) ||| ((48 + d % 10) <<< 56)

/-- Character `i` of line 3: "N", the number of lines `n`, and the flags of the pattern `p` for
an error-free line, and "ERR" and the line's number `n` after an error line, which `e` marks. -/
def line3Char (e n p i : UInt64) : UInt64 :=
  let d := digitCount5 n
  let k := if e == 1 then 4 else 2
  if e == 1 && i < 4 then wordByte 0x20525245 i
  else if e == 0 && i < 2 then wordByte 0x204E i
  else if i < k + d then 48 + n / Demos.Pump.pow10 (d - 1 - (i - k)) % 10
  else if e == 1 || i == k + d then 0x20
  else if i == k + d + 1 then 48 + p / 4 % 2
  else if i == k + d + 2 then 48 + p / 2 % 2
  else if i == k + d + 3 then 48 + p % 2
  else 0x20

/-- The two words of line 3. -/
def line3 (e n p : UInt64) : UInt64 × UInt64 :=
  (line3Char e n p 0 ||| (line3Char e n p 1 <<< 8) ||| (line3Char e n p 2 <<< 16) |||
    (line3Char e n p 3 <<< 24) ||| (line3Char e n p 4 <<< 32) ||| (line3Char e n p 5 <<< 40) |||
    (line3Char e n p 6 <<< 48) ||| (line3Char e n p 7 <<< 56),
   line3Char e n p 8 ||| (line3Char e n p 9 <<< 8) ||| (line3Char e n p 10 <<< 16) |||
    (line3Char e n p 11 <<< 24))

/-- The step's state: the last request, 0 UART0's status, 1 its FIFO, 2 a bus transition, 3 the
driver's read, and 4 a byte of an output line; the counts `c0` and `c1`; the line reader's state;
1 while an output line is pending; 1 after an error line, when the step reads no more input; 1
while a line's LF waits for the line's computation; the output line of `Step.lean`; the first word
of line 2 and the words of line 3; and the driver. -/
structure PumpState where
  pend : UInt64
  c0 : UInt64
  c1 : UInt64
  rd : UInt64
  busy : UInt64
  stop : UInt64
  lf : UInt64
  out : UInt64
  l2a : UInt64
  l3a : UInt64
  l3b : UInt64
  disp : Oled

instance : Flat PumpState (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × Oled) :=
  ⟨fun s => (s.pend, s.c0, s.c1, s.rd, s.busy, s.stop, s.lf, s.out, s.l2a, s.l3a, s.l3b, s.disp)⟩

/-- Whether the driver is between transactions: no transaction is in progress, or one is at its
first step, before any access that reaches the bus.  Inside a transaction, I2C0 holds SCL low
after a chunk that ends with END until the next chunk starts, and it aborts the transfer when
that takes longer than its timeout, so a line's computation waits for this. -/
@[inline] def between (d : Oled) : Bool := d.job == 0 || d.t == 40

/-- The display's turn: the driver's next request, or UART0's status when the display shows its
lines. -/
@[inline] def displayTurn (s : PumpState) : PumpState × UInt64 :=
  if oledIdle s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b then ({ s with pend := 0 }, readReq 7)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b
    ({ s with pend := 2 + d.rd, disp := d }, r)

/-- The state after the byte `b` of a line: at an LF, the line waits for its computation. -/
@[inline] def received (s : PumpState) (b : UInt64) : PumpState :=
  if b == 10 then { s with pend := 0, lf := 1 } else { s with pend := 0, rd := readByte s.rd b }

/-- The state after a line's computation: the counts, the stop flag, the output line, and the
display's lines from `lineDone`. -/
@[inline] def finishLine (s : PumpState) : PumpState :=
  let r := lineDone lineBound s.c0 s.c1 s.rd
  let c0 := r.1
  let c1 := r.2.1
  let e := r.2.2.1
  let out := r.2.2.2
  let l2a := if e == 1 then s.l2a else posLine (out >>> 8)
  let l3 := line3 e (if e == 1 then out >>> 8 &&& 65535 else total c0 c1) (lineEndW s.rd - 8)
  { s with
    pend := 0, c0 := c0, c1 := c1, rd := 0, busy := 1, stop := e, lf := 0, out := out,
    l2a := l2a, l3a := l3.1, l3b := l3.2 }

/-- The state with the value `v` of the driver's read passed to the driver. -/
@[inline] def taken (s : PumpState) (v : UInt64) : PumpState :=
  if s.pend == 3 then { s with disp := oledTake s.disp v } else s

/-- The step.  A line's computation runs in the first window after its LF in which the driver is
between transactions, and the step reads no input until the line's output is sent. -/
def pumpTick (s : PumpState) (v : UInt64) : PumpState × UInt64 :=
  let s := taken s v
  if s.pend == 1 then (received s (v &&& 255), readReq 7)
  else if s.lf == 1 && between s.disp then (finishLine s, readReq 7)
  else if s.pend == 0 then
    if s.busy == 1 && (v >>> 16) &&& 0x3FF < 120 then
      let pos := s.out &&& 255
      let busy := if pos + 1 == outLen s.out then 0 else 1
      ({ s with pend := 4, out := s.out + 1, busy := busy }, writeReq 0 (outByte s.out pos))
    else if s.busy == 0 && s.stop == 0 && s.lf == 0 && v &&& 0x3FF != 0 then
      ({ s with pend := 1 }, readReq 0)
    else displayTurn s
  else if s.pend == 2 && s.disp.t &&& 31 != 0 then displayTurn s
  else ({ s with pend := 0 }, readReq 7)

verified_compile (pages := 1) (cap := 1) pumpCompiled := [width,
  Library.Numerics.MultiPrecision.add, Library.Numerics.MultiPrecision.sub,
  Library.Numerics.MultiPrecision.mul, significant, mulSmall, wordBits, shortDiv, tooBig,
  trial, longDiv, divide, natTrim, natAdd, natMul, readReq, writeReq, initCmd,
  TestSupport.RV32.Font5x7.glyph, txByte, hwReq, hwNext, natPow, smooth, field16, total,
  limbDigits, smallValue, countDigits, lineEndW, wordByte, invalidText, boundText, digitCount5,
  Demos.Pump.pow10, outLen, outByte, observeW, readByte, lineDone, posLine, line3Char, line3,
  pumpTick]

/-- The state in which `pumpTick` starts: no line read, line 2 "P 0.1000", and line 3 "N 0". -/
def pumpInit : PumpState :=
  ⟨2, 0, 0, 0, 0, 0, 0, 0, posLine 1000, 0x202020202030204E, 0x20202020, oledInit⟩

/-- The state of the image for the time of a line at the bound: the counts of `lineBound - 1`
lines of 0,0,0, so that the next line of 0,0,0 is the last that the step counts, and the display's
lines of those counts.  After 249 lines of 0,0,0 the odds are `(1/9) (15/60)^249`, so the
posterior's four places are 0.0000, the digits 0 that `countDigits` gives.  The word holds that
number, since a closed term with `countDigits` would run the bignum library at the program's
start, where its `natAdd` reads past the shorter operand with `get!` and prints a panic message. -/
def pumpBoundInit : PumpState :=
  let c0 := lineBound - 1
  let l3 := line3 0 c0 0
  { pumpInit with c0 := c0, l2a := posLine 0, l3a := l3.1, l3b := l3.2 }

/-- The words of `pumpTick`'s state. -/
def pumpWords (s : PumpState) : List UInt64 :=
  [s.pend, s.c0, s.c1, s.rd, s.busy, s.stop, s.lf, s.out, s.l2a, s.l3a, s.l3b] ++
    oledWords s.disp

/-- The index of `pumpTick` in `pumpCompiled.module`. -/
def pumpIndex : Nat := 45

/-- The area's pages. -/
def pumpPages : Nat := 1

/-- The room of the program's code: 272 KiB, which holds the program with about 15 KiB to spare
and leaves 28,672 bytes for the stack above the area. -/
def pumpCodeRoom : Nat := 0x44000

/-- The area's header: the end of the room of the program's code on the data bus. -/
def pumpHeader : UInt32 := sramHeader pumpCodeRoom pumpPages

/-- The stack's limit: the end of the area. -/
def pumpLimit : UInt32 := sramLimitOf pumpCodeRoom pumpPages

/-- The layout: the setup of the area, then the watchdogs' initialization and I2C0's. -/
def pumpBoot : Boot :=
  { boot with init := setupCode pumpHeader pumpPages pumpCompiled.module ++ init ++ i2cInit }

/-- The program from `s0`, placed at `sramCode`, which `pumpImage` holds. -/
def pumpProgram (s0 : PumpState) : GenM (List Instr) :=
  genProgram pumpCompiled.module pumpIndex (pumpWords s0) sramCode pumpLimit devBase pumpHeader
    pumpPages udivmod64

/-- The bytes of the image from `s0`, run from SRAM with the room `pumpCodeRoom` and the area. -/
def pumpImage (s0 : PumpState) : GenM (List UInt8) :=
  sramImage pumpBoot pumpCompiled.module pumpIndex (pumpWords s0) pumpCodeRoom pumpPages

/-- The address of the loop's head of the image from `s0`. -/
def pumpHead (s0 : PumpState) : UInt32 :=
  sramHead pumpCompiled.module pumpIndex (pumpWords s0)

end TestSupport.RV32.Pump
