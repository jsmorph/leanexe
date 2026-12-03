module

public import TestSupport.RV32.PumpWin

@[expose] public section

/-!
The run of the sliding-window image for the ESP32-C3 in the RV32 model, with the board's layout:
the boot code at the direct-boot entry, the program's words where the copy places them at
`sramCode`, SRAM 1 from `sramCodeData` to the stack's top and the image file's bytes at the flash's
data-bus mapping `flashData` as memory, and the device space of the C3.  The far end plays UART0,
I2C0, the system timer, and the random number generator.  A status read of UART0 shows an empty
transmit FIFO, except every fifth, which shows 120 bytes to send.  A read of `I2C_INT_RAW_REG`
shows TRANS_COMPLETE.  A write of the timer's update latches its count, which then advances by
`tick` counts, from `start`; a read of `SYSTIMER_UNIT0_OP_REG` shows the valid bit, except every
third, and a read of `SYSTIMER_UNIT0_VALUE_LO_REG` the latched count's low 32 bits.  A read of
`RNG_DATA_REG` returns the next number of a 32-bit xorshift generator from the seed `seed`.

At each pass of `main`'s loop head the run compares the state and the value in `main`'s frame with
native Lean's `winTick`.  It counts the instructions of each kind of window and of each window that
computes a cycle's posterior, records the random numbers in the order read and the longest gap
between two chunks of an I2C transaction, and ends when `cycles` cycles have written their lines
and the display shows its lines.  A jump to a trap stub ends the run with an error.
-/

namespace TestSupport.RV32.PumpWinRun

open LeanExe.RV32 TestSupport.RV32.Esp32c3 TestSupport.RV32.PumpWin TestSupport.RV32.Display

/-- The base of the memory of the run: the program's room on the data bus. -/
def ramBase : UInt32 := sramCodeData

/-- SRAM 1 from `ramBase` to `stackTop` and the 8 MiB of the flash's data-bus mapping as Normal
memory, and the devices of `platform`. -/
def runPlatform : Platform :=
  { normal := fun b => b - ramBase < stackTop - ramBase || b - flashData < 0x800000
    device := platform.device }

def uartFifo : UInt32 := 0x60000000
def uartStatus : UInt32 := 0x6000001C
def i2cIntRaw : UInt32 := 0x60013020
def i2cCtr : UInt32 := 0x60013004
def i2cComd1 : UInt32 := 0x6001305C
def i2cComd2 : UInt32 := 0x60013060
def timerOpAddr : UInt32 := 0x60023004
def timerLoAddr : UInt32 := 0x60023044
def rngAddr : UInt32 := 0x600260B0

/-- The far end: the output, the counts of status and timer reads, the timer's count and latched
count, the generator's state, the numbers read, and the value that the last device read returned. -/
structure Far where
  output : Array UInt8 := #[]
  statusReads : Nat := 0
  opReads : Nat := 0
  count : Nat
  latched : Nat := 0
  rng : UInt32
  rngs : Array UInt32 := #[]
  last : UInt32 := 0

/-- The next number of the xorshift generator. -/
def xorshift (x : UInt32) : UInt32 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

/-- The far end's answer to a word load from the device address `a`, and the far end after it. -/
def Far.read (f : Far) (a : UInt32) : UInt32 × Far :=
  if a = uartStatus then
    let busy := f.statusReads % 5 = 4
    let v : UInt32 := (if busy then (120 : UInt32) else 0) <<< 16
    (v, { f with last := v, statusReads := f.statusReads + 1 })
  else if a = timerOpAddr then
    let v : UInt32 := if f.opReads % 3 = 2 then 0 else 0x20000000
    (v, { f with last := v, opReads := f.opReads + 1 })
  else if a = timerLoAddr then
    let v := UInt32.ofNat f.latched
    (v, { f with last := v })
  else if a = rngAddr then
    let x := xorshift f.rng
    (x, { f with last := x, rng := x, rngs := f.rngs.push x })
  else
    let v : UInt32 := if a = i2cIntRaw then 0x80 else 0
    (v, { f with last := v })

/-- The counts of a run: the least and the most instructions of each kind of window, the
instructions of each window that computes a cycle's posterior, the most instructions from the start
of a chunk of an I2C transaction that ends with END to the start of the next chunk, the windows,
the steps, the steps to `main`'s entry, the output, the random numbers read, the instructions of
the program, the lowest SP, and the final state. -/
structure Counts where
  kinds : Std.HashMap String (Nat × Nat) := {}
  cycles : Array Nat := #[]
  maxGap : Nat := 0
  windows : Nat := 0
  steps : Nat := 0
  entry : Nat := 0
  output : Array UInt8 := #[]
  rngs : Array UInt32 := #[]
  instrs : Nat := 0
  minSp : UInt32 := stackTop
  final : Option WinState := none

/-- The kind of a window from the states before and after it. -/
def kind (s s' : WinState) : String :=
  if s.lf == 1 && s'.lf == 0 then "cycle"
  else if s.pend == 0 then "status" else if s.pend == 1 then "update" else if s.pend == 2 then "op"
  else if s.pend == 3 then "lo" else if s.pend == 4 then "draw" else if s.pend == 5 then "sent"
  else if s.pend == 6 then "bus" else "read"

/-- The run of the image from `s0` for at most `limit` steps, with the timer's count from `start`
advancing by `tick` at each update and the generator from `seed`, to `cycles` cycles, or the first
difference from native Lean. -/
def run (s0 : WinState) (cycles : Nat) (start tick : Nat) (seed : UInt32) (limit : Nat) :
    Except String Counts := do
  let file ← winImage s0
  let prog ← winProgram s0
  let flash := ByteArray.mk file.toArray
  let boot := sramBoot winBoot prog.length
  let words := winWords s0
  let mut code : Std.HashMap UInt32 Instr := {}
  for (i, k) in boot.zipIdx do
    code := code.insert (entry + 4 * UInt32.ofNat k) i
  for (i, k) in prog.zipIdx do
    code := code.insert (sramCode + 4 * UInt32.ofNat k) i
  let b := biasOf winCompiled.module winIndex words
  let head := winHead s0
  let size := (stackTop - ramBase).toNat
  let mut ram := ByteArray.mk ((Array.range size).map fun j => (j * 167 + 89).toUInt8)
  let mut regs : Array UInt32 := Array.replicate 31 0
  let mut pc := entry
  let mut far : Far := { count := start, rng := seed }
  let mut counts : Counts := { instrs := prog.length }
  let mut native : Option (WinState × UInt64) := none
  let mut inMain := false
  let mut term : UInt32 := 0
  let mut held : Option Nat := none
  let mut since := 0
  for _ in [0:limit] do
    if pc = sramCode ∧ !inMain then
      inMain := true
      counts := { counts with entry := counts.steps }
    if inMain ∧ regs[1]! < counts.minSp then counts := { counts with minSp := regs[1]! }
    if pc = head then
      let base := regs[1]! - UInt32.ofNat b
      let word (o : Nat) : UInt64 :=
        let byte (j : Nat) : UInt64 :=
          (ram.get! (base + UInt32.ofNat (o + j) - ramBase).toNat).toUInt64
        (List.range 8).foldl (fun acc j => acc ||| byte j <<< (8 * j).toUInt64) 0
      let n := words.length
      let got := (List.range (n + 1)).map fun i => word (8 * i)
      match native with
      | none =>
          if got ≠ words ++ [0] then throw s!"main's start left {got}"
          native := some (s0, 0)
      | some (g, v) =>
          let (g', q) := winTick g v
          let v' := if q >>> 63 = 1 then 0 else far.last.toUInt64
          if got ≠ winWords g' ++ [v'] then
            throw s!"window {counts.windows}: {got}, native {winWords g' ++ [v']}"
          let k := kind g g'
          let (lo, hi) := counts.kinds.getD k (since, since)
          let kinds := counts.kinds.insert k (min lo since, max hi since)
          let cs := if k = "cycle" then counts.cycles.push since else counts.cycles
          counts := { counts with kinds, cycles := cs, windows := counts.windows + 1 }
          native := some (g', v')
          if cycles ≤ g'.n.toNat ∧ g'.lf = 0 ∧ g'.busy = 0 ∧
              oledIdle g'.disp l1a l1b g'.l2a 0x20202020 g'.l3a g'.l3b then
            return { counts with output := far.output, rngs := far.rngs, final := some g' }
      since := 0
    let i ← match code.get? pc with
      | some i => pure i
      | none => throw s!"no instruction at {pc}"
    if encode i = 0x6F then throw s!"a trap stub at {pc} after {counts.windows} windows"
    let st : State :=
      { regs := fun r => regs[r.val]!, pc,
        mem := fun a => if a - ramBase < UInt32.ofNat size then ram.get! (a - ramBase).toNat
          else if a - flashData < UInt32.ofNat flash.size then flash.get! (a - flashData).toNat
          else 0,
        trace := [], reads := 0 }
    let (dev, far') := match i with
      | .lw _ rs1 imm =>
          let a := st.x rs1 + sext 12 imm.val
          if runPlatform.device a then far.read a else (0, far)
      | _ => (0, far)
    far := far'
    let t ← match exec runPlatform (fun _ => dev) i st with
      | some t => pure t
      | none => throw s!"the model stops at {pc} on {repr (encode i)}"
    regs := Array.ofFn t.regs
    match i with
    | .sw _ rs1 imm7 imm5 =>
        let a := st.x rs1 + sext 12 (imm7.val * 32 + imm5.val)
        if a - ramBase < UInt32.ofNat size then
          for j in [0:4] do
            let c := a + UInt32.ofNat j
            ram := ram.set! (c - ramBase).toNat (t.mem c)
    | _ => pure ()
    for e in t.trace do
      match e with
      | .write a v =>
          if a = uartFifo then far := { far with output := far.output.push v.toUInt8 }
          else if a = timerOpAddr ∧ v &&& 0x40000000 ≠ 0 then
            far := { far with latched := far.count % 2 ^ 32, count := far.count + tick }
          else if (a = i2cComd1 ∨ a = i2cComd2) ∧ (v = 0x1000 ∨ v = 0x2000) then term := v
          else if a = i2cCtr ∧ v = 0x33B then
            if let some t0 := held then
              counts := { counts with maxGap := max counts.maxGap (counts.steps - t0) }
            held := if term = 0x2000 then some counts.steps else none
      | .read _ _ => pure ()
    pc := t.pc
    since := since + 1
    counts := { counts with steps := counts.steps + 1 }
  throw s!"no end after {limit} steps, {far.output.size} bytes written"

/-- The text of a display line from its two words. -/
def lineText (a b : UInt64) : String :=
  let ch (w : UInt64) (j : Nat) : Char := Char.ofNat ((w >>> (8 * j).toUInt64) &&& 255).toNat
  String.ofList ((List.range 8).map (ch a) ++ (List.range 4).map (ch b))

end TestSupport.RV32.PumpWinRun
