module

public import Demos.Pump.Window
public import Verified.Reflect.Command
public import TestSupport.RV32.Esp32c3
public import TestSupport.RV32.Oled

@[expose] public section

/-!
The pump's posterior over a sliding window on the ESP32-C3 board, with its input on a timer.  Once
a second the step draws a pattern from a simulated pump and writes the posterior of a leak given
the last 32 patterns, with the patch's prior and table, rounded to four places with ties upward.
The posterior's computation is `windowDigits` of `Demos/Pump/Window.lean`: fixed-width words, a
fixed number of operations, and no allocation, so the step's generated allocation bound is 0 and
its program has no area.

The cycle's timing comes from the system timer, SYSTIMER (ESP32-C3 Technical Reference Manual,
version 1.4, chapter 10), whose counter UNIT0 counts at 16 MHz on average from the 40 MHz crystal
(section 10.3) and works after reset (`SYSTIMER_TIMER_UNIT0_WORK_EN`, bit 30 of
`SYSTIMER_CONF_REG`, resets to 1).  A write of `SYSTIMER_TIMER_UNIT0_UPDATE`, bit 30 of
`SYSTIMER_UNIT0_OP_REG` at `0x6002_3004`, latches the count, after which
`SYSTIMER_TIMER_UNIT0_VALUE_VALID`, bit 29 of the same register, is set and
`SYSTIMER_UNIT0_VALUE_LO_REG` at `0x6002_3044` holds the low 32 bits (section 10.4.1).  The step
latches, reads the register until the valid bit is set, and reads the low word; a cycle starts when
that word passes the cycle's deadline, modulo `2 ^ 32`, and the next deadline lies 16,000,000
counts, one second, later.  The first reading sets the first deadline.

The pattern comes from `RNG_DATA_REG` at `0x6002_60B0` (chapter 24), a 32-bit random number on each
read, true random when an ADC or `RC_FAST_CLK` feeds its noise (section 24.4).  The image's
initialization sets `RTC_CNTL_DIG_CLK8M_EN`, bit 10 of `RTC_CNTL_CLK_CONF_REG` at `0x6000_8070`,
which enables `RC_FAST_CLK` for the digital system, and `SYSTIMER_CLK_EN`, bit 31 of
`SYSTIMER_CONF_REG` at `0x6002_3000`, the clock of the timer's registers.  Cycle `n`'s condition is
`condOf n`, healthy for 40 cycles and leaking for 40, and its pattern `drawPattern` of the
condition and the number read.  Both registers lie in the requests' window: word indices `0x8C01`,
`0x8C11`, and `0x982C` from `0x6000_0000`.  The theorems about the outputs hold for any values that
the reads return.

After each cycle the step writes on UART0 the line "`n` `C` `a,b,c` `d.dddd`": the cycle's number,
H or L for the condition, the pattern's three flags as the patch's lines give them, and the
posterior.  The display shows "LEANEXE" on line 1, "P" and the posterior on line 2, and on line 3
"N", the cycle's number modulo 100,000, the pattern's flags, and H or L, for example
"N12345 111 L"; past 99,999 cycles the number on the display starts again from 0, and the line on
UART0 keeps the full number.  As in `tests/TestSupport/RV32/Pump.lean`, the posterior's computation
runs only in a window in which the display's driver is between I2C transactions.
-/

namespace TestSupport.RV32.PumpWin

open LeanExe.RV32 LeanExe.Native TestSupport.RV32.Esp32c3 TestSupport.RV32.Display Demos.Pump
open LeanExe.Pipeline (Flat)

instance : Flat W8 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun x => (x.a0, x.a1, x.a2, x.a3, x.a4, x.a5, x.a6, x.a7)⟩

/-- The word index of `SYSTIMER_UNIT0_OP_REG`. -/
@[inline] def timerOp : UInt64 := 0x8C01

/-- The word index of `SYSTIMER_UNIT0_VALUE_LO_REG`. -/
@[inline] def timerLo : UInt64 := 0x8C11

/-- The word index of `RNG_DATA_REG`. -/
@[inline] def rngData : UInt64 := 0x982C

/-- The counts of the system timer in one cycle: one second at 16 MHz. -/
@[inline] def period : UInt64 := 16000000

/-- Line 1, "  LEANEXE   ". -/
@[inline] def l1a : UInt64 := 0x58454E41454C2020
@[inline] def l1b : UInt64 := 0x20202045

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

/-- Byte `i` of a cycle's line on UART0 for the cycle `n`, the condition `c`, the pattern `p`, and
the posterior `d` in ten-thousandths: the number, a space, H or L, a space, the flags, a space, the
posterior, and LF. -/
def lineByte (n c p d i : UInt64) : UInt64 :=
  let k := ndig n
  if i < k then 48 + n / pow10 (k - 1 - i) % 10
  else if i == k || i == k + 2 || i == k + 8 then 32
  else if i == k + 1 then (if c == 0 then 72 else 76)
  else if i == k + 3 then 48 + p / 4 % 2
  else if i == k + 4 || i == k + 6 then 44
  else if i == k + 5 then 48 + p / 2 % 2
  else if i == k + 7 then 48 + p % 2
  else if i == k + 9 then 48 + d / 10000
  else if i == k + 10 then 46
  else if i == k + 11 then 48 + d / 1000 % 10
  else if i == k + 12 then 48 + d / 100 % 10
  else if i == k + 13 then 48 + d / 10 % 10
  else if i == k + 14 then 48 + d % 10
  else 10

/-- The length of a cycle's line for the cycle `n`. -/
def lineLen (n : UInt64) : UInt64 := ndig n + 16

/-- The first word of line 2 for the posterior `d`, "P d.dddd"; its second word is four spaces. -/
def posLine (d : UInt64) : UInt64 :=
  (0x2050 : UInt64) ||| ((48 + d / 10000) <<< 16) ||| ((0x2E : UInt64) <<< 24) |||
    ((48 + d / 1000 % 10) <<< 32) ||| ((48 + d / 100 % 10) <<< 40) |||
    ((48 + d / 10 % 10) <<< 48) ||| ((48 + d % 10) <<< 56)

/-- Character `i` of line 3 for the cycle `n`, the pattern `p`, and the condition `c`: "N", `n`
modulo 100,000, a space, the flags, a space, and H or L. -/
def line3Char (n p c i : UInt64) : UInt64 :=
  let m := n % 100000
  let k := ndig m
  if i == 0 then 78
  else if i < k + 1 then 48 + m / pow10 (k - i) % 10
  else if i == k + 1 || i == k + 5 then 32
  else if i == k + 2 then 48 + p / 4 % 2
  else if i == k + 3 then 48 + p / 2 % 2
  else if i == k + 4 then 48 + p % 2
  else if i == k + 6 then (if c == 0 then 72 else 76)
  else 32

/-- The two words of line 3. -/
def line3 (n p c : UInt64) : UInt64 × UInt64 :=
  (line3Char n p c 0 ||| (line3Char n p c 1 <<< 8) ||| (line3Char n p c 2 <<< 16) |||
    (line3Char n p c 3 <<< 24) ||| (line3Char n p c 4 <<< 32) ||| (line3Char n p c 5 <<< 40) |||
    (line3Char n p c 6 <<< 48) ||| (line3Char n p c 7 <<< 56),
   line3Char n p c 8 ||| (line3Char n p c 9 <<< 8) ||| (line3Char n p c 10 <<< 16) |||
    (line3Char n p c 11 <<< 24))

/-- The step's state: the last request, 0 UART0's status, 1 the timer's update, 2 the timer's
operation register, 3 the timer's low word, 4 the random number, 5 a byte of a line, 6 a bus
transition, and 7 the driver's read; the number of cycles; 1 once the first deadline is set; the
next deadline; the ring and the number of its patterns; 1 while a cycle waits for its computation;
1 while a line is pending and the position of its next byte; the last cycle's condition, pattern,
and posterior; the first word of line 2 and the words of line 3; and the driver. -/
structure WinState where
  pend : UInt64
  n : UInt64
  armed : UInt64
  next : UInt64
  r0 : UInt64
  r1 : UInt64
  len : UInt64
  lf : UInt64
  busy : UInt64
  pos : UInt64
  cond : UInt64
  pat : UInt64
  dig : UInt64
  l2a : UInt64
  l3a : UInt64
  l3b : UInt64
  disp : Oled

instance : Flat WinState (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Oled) :=
  ⟨fun s => (s.pend, s.n, s.armed, s.next, s.r0, s.r1, s.len, s.lf, s.busy, s.pos, s.cond, s.pat,
    s.dig, s.l2a, s.l3a, s.l3b, s.disp)⟩

/-- Whether the driver is between transactions, as in `tests/TestSupport/RV32/Pump.lean`. -/
@[inline] def between (d : Oled) : Bool := d.job == 0 || d.t == 40

/-- The state with the value `v` of the driver's read passed to the driver. -/
@[inline] def taken (s : WinState) (v : UInt64) : WinState :=
  if s.pend == 7 then { s with disp := oledTake s.disp v } else s

/-- Whether the timer's low word `v` has passed the deadline `next`, modulo `2 ^ 32`. -/
@[inline] def due (v next : UInt64) : Bool := (v - next) &&& 0xFFFFFFFF < 0x80000000

/-- The state after a cycle's random number `v`: the cycle's number, condition, and pattern, and
the pattern in the ring. -/
@[inline] def drawn (s : WinState) (v : UInt64) : WinState :=
  let n := s.n + 1
  let c := condOf n
  let p := drawPattern c v
  let r := pushRing s.r0 s.r1 p
  { s with
    pend := 0, n := n, cond := c, pat := p, r0 := r.1, r1 := r.2,
    len := (if s.len < 32 then s.len + 1 else 32), lf := 1 }

/-- The state after a cycle's computation: the posterior over the window, the line on UART0, and
the display's lines. -/
@[inline] def finished (s : WinState) : WinState :=
  let d := windowDigits s.r0 s.r1 s.len
  let l3 := line3 s.n s.pat s.cond
  { s with
    pend := 0, lf := 0, dig := d, busy := 1, pos := 0, l2a := posLine d, l3a := l3.1,
    l3b := l3.2 }

/-- The display's turn: the driver's next request, or the timer's update when the display shows
its lines. -/
@[inline] def displayTurn (s : WinState) : WinState × UInt64 :=
  if oledIdle s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b then
    ({ s with pend := 1 }, writeReq timerOp 0x40000000)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b
    ({ s with pend := 6 + d.rd, disp := d }, r)

/-- The step. -/
def winTick (s : WinState) (v : UInt64) : WinState × UInt64 :=
  let s := taken s v
  if s.pend == 1 then ({ s with pend := 2 }, readReq timerOp)
  else if s.pend == 2 then
    if v &&& 0x20000000 != 0 then ({ s with pend := 3 }, readReq timerLo)
    else ({ s with pend := 2 }, readReq timerOp)
  else if s.pend == 3 then
    if s.armed == 0 then
      ({ s with pend := 0, armed := 1, next := (v + period) &&& 0xFFFFFFFF }, readReq 7)
    else if s.lf == 0 && s.busy == 0 && due v s.next then
      ({ s with pend := 4, next := (s.next + period) &&& 0xFFFFFFFF }, readReq rngData)
    else ({ s with pend := 0 }, readReq 7)
  else if s.pend == 4 then (drawn s v, readReq 7)
  else if s.lf == 1 && between s.disp then (finished s, readReq 7)
  else if s.pend == 0 && s.busy == 1 then
    if (v >>> 16) &&& 0x3FF < 120 then
      let b := lineByte s.n s.cond s.pat s.dig s.pos
      let busy := if s.pos + 1 == lineLen s.n then 0 else 1
      ({ s with pend := 5, pos := s.pos + 1, busy := busy }, writeReq 0 b)
    else ({ s with pend := 0 }, readReq 7)
  else if s.busy == 1 then ({ s with pend := 0 }, readReq 7)
  else displayTurn s

verified_compile (pages := 1) (cap := 1) winCompiled := [readReq, writeReq, initCmd,
  TestSupport.RV32.Font5x7.glyph, txByte, hwReq, hwNext, mulStep, addStep, mulSmall8, add8, le8,
  quot14, leakW, healthyW, pushRing, nib, windowPQ, windowDigits, condOf, drawPattern, pow10,
  ndig, lineByte, lineLen, posLine, line3Char, line3, winTick]

/-- The state in which `winTick` starts: no cycle, line 2 "P 0.1000", the prior, and line 3 "N0". -/
def winInit : WinState :=
  ⟨6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, posLine 1000, 0x202020202020304E, 0x20202020,
    oledInit⟩

/-- The words of `winTick`'s state. -/
def winWords (s : WinState) : List UInt64 :=
  [s.pend, s.n, s.armed, s.next, s.r0, s.r1, s.len, s.lf, s.busy, s.pos, s.cond, s.pat, s.dig,
    s.l2a, s.l3a, s.l3b] ++ oledWords s.disp

/-- The accesses of the image's initialization beyond the watchdogs' and I2C0's: `RC_FAST_CLK` for
the digital system, by a read-modify-write that sets `RTC_CNTL_DIG_CLK8M_EN` in
`RTC_CNTL_CLK_CONF_REG`, and the clock of the system timer's registers, by one that sets
`SYSTIMER_CLK_EN` in `SYSTIMER_CONF_REG`. -/
def winOps : List InitOp := [.rmw 0x60008070 0 0x400, .rmw 0x60023000 0 0x80000000]

/-- The layout: the watchdogs' initialization, I2C0's, and `winOps`. -/
def winBoot : Boot := { boot with init := init ++ i2cInit ++ initCode winOps }

/-- The index of `winTick` in `winCompiled.module`. -/
def winIndex : Nat := 30

/-- The room of the program's code: 144 KiB.  The program takes 33,228 instructions, 132,912 bytes,
more than the default room of 128 KiB, and the stack runs from `stackTop` down to the room's end
at `0x3FCA4000`, 229,376 bytes. -/
def winRoom : Nat := 0x24000

/-- The program from `s0`, placed at `sramCode`, without an area, which `winImage` holds. -/
def winProgram (s0 : WinState) : GenM (List Instr) :=
  genProgram winCompiled.module winIndex (winWords s0) sramCode (sramLimitOf winRoom 0) devBase 0
    0 udivmod64

/-- The bytes of the image from `s0`, run from SRAM in the room `winRoom` without an area. -/
def winImage (s0 : WinState) : GenM (List UInt8) :=
  sramImage winBoot winCompiled.module winIndex (winWords s0) winRoom

/-- The address of the loop's head of the image from `s0`. -/
def winHead (s0 : WinState) : UInt32 :=
  sramHead winCompiled.module winIndex (winWords s0)

/-- The step allocates nothing: its generated allocation bound is 0 for every state and value. -/
theorem winTick_bound (s : WinState) (v : UInt64) : winCompiled.winTick.bound (s, v) = 0 :=
  winCompiled.winTick.bound_eq s v

end TestSupport.RV32.PumpWin
