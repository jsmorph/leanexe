module

public import TestSupport.RV32.Pump

@[expose] public section

/-!
The run of the pump's image for the ESP32-C3 in the RV32 model, with the board's layout: the boot
code at the direct-boot entry, the program's words where the copy places them at `sramCode`, SRAM 1
from `sramCodeData` to the stack's top and the image file's bytes at the flash's data-bus mapping
`flashData`, from which the copy loads, as memory, and the device space of the C3.  The far end
plays UART0 and I2C0: a status read shows the input bytes not yet read, up to 127, and an empty
transmit FIFO, except every fifth, which shows no input and 120 bytes to send.  A read of
`I2C_INT_RAW_REG` shows TRANS_COMPLETE, and every other read 0.  At each pass of `main`'s loop
head the run compares the state and the value in `main`'s frame with native Lean's `pumpTick`.
It counts the instructions of each kind of window and of each window that computes a line, and it
records the highest byte of the area that a store of `main` or the step reaches and the lowest SP.
It also records the most instructions from the start of a chunk of an I2C transaction that ends
with END to the start of the next chunk, the time in which I2C0 holds SCL low on the board and
which its timeout of 32.8 ms bounds.  A jump to a trap stub, a `JAL x0` to itself, ends the run
with an error.
-/

namespace TestSupport.RV32.PumpRun

open LeanExe.RV32 TestSupport.RV32.Esp32c3 TestSupport.RV32.Pump TestSupport.RV32.Display

/-- The base of the memory of the run: the program's room on the data bus. -/
def ramBase : UInt32 := sramCodeData

/-- SRAM 1 from `ramBase` to `stackTop` as Normal memory, so that the copy's stores reach the
program's room, the 8 MiB of the flash's data-bus mapping from `flashData`, from which the copy
loads, and the devices of `platform`. -/
def runPlatform : Platform :=
  { normal := fun b => b - ramBase < stackTop - ramBase || b - flashData < 0x800000
    device := platform.device }

def uartFifo : UInt32 := 0x60000000
def uartStatus : UInt32 := 0x6000001C
def i2cIntRaw : UInt32 := 0x60013020
def i2cCtr : UInt32 := 0x60013004
def i2cComd1 : UInt32 := 0x6001305C
def i2cComd2 : UInt32 := 0x60013060

/-- The far end: the input, the next input byte, the output, the number of status reads, and the
value that the last device read returned. -/
structure Far where
  input : Array UInt8
  pos : Nat := 0
  output : Array UInt8 := #[]
  statusReads : Nat := 0
  last : UInt32 := 0

/-- The far end's answer to a word load from the device address `a`, and the far end after it. -/
def Far.read (f : Far) (a : UInt32) : UInt32 × Far :=
  if a = uartStatus then
    let busy := f.statusReads % 5 = 4
    let rx := if busy then 0 else min (f.input.size - f.pos) 127
    let v := UInt32.ofNat rx ||| ((if busy then (120 : UInt32) else 0) <<< 16)
    (v, { f with last := v, statusReads := f.statusReads + 1 })
  else if a = uartFifo then
    let v := (f.input.getD f.pos 0).toUInt32
    (v, { f with last := v, pos := f.pos + 1 })
  else
    let v : UInt32 := if a = i2cIntRaw then 0x80 else 0
    (v, { f with last := v })

/-- The counts of a run: the least and the most instructions of each kind of window, the
instructions of each window that computes a line, the most instructions from the start of a chunk
of an I2C transaction that ends with END to the start of the next chunk, the windows, the steps,
the output, the instructions of the program, the steps to `main`'s entry, the bytes of the area up
to the highest that a store of `main` or the step reached, the lowest SP, and the final state. -/
structure Counts where
  kinds : Std.HashMap String (Nat × Nat) := {}
  lines : Array Nat := #[]
  maxGap : Nat := 0
  windows : Nat := 0
  steps : Nat := 0
  output : Array UInt8 := #[]
  instrs : Nat := 0
  entry : Nat := 0
  areaTop : Nat := 0
  minSp : UInt32 := stackTop
  final : Option PumpState := none

/-- The kind of a window from the states before and after it and the value that the last request
read. -/
def kind (s s' : PumpState) (v : UInt64) : String :=
  if s.pend == 1 then (if v &&& 255 == 10 then "lf" else "byte")
  else if s.lf == 1 && s'.lf == 0 then "line"
  else if s.pend == 0 then "status" else if s.pend == 2 then "bus"
  else if s.pend == 3 then "read" else "sent"

/-- The run of the image from `s0` on `input` for at most `limit` steps, to a pass of the loop
head at which the step has read all input or stopped, has no output pending, and shows its lines
on the display, or the first difference from native Lean. -/
def run (s0 : PumpState) (input : Array UInt8) (limit : Nat) : Except String Counts := do
  let file ← pumpImage s0
  let prog ← pumpProgram s0
  let flash := ByteArray.mk file.toArray
  let boot := sramBoot pumpBoot prog.length
  let words := pumpWords s0
  let mut code : Std.HashMap UInt32 Instr := {}
  for (i, k) in boot.zipIdx do
    code := code.insert (entry + 4 * UInt32.ofNat k) i
  for (i, k) in prog.zipIdx do
    code := code.insert (sramCode + 4 * UInt32.ofNat k) i
  let m := pumpCompiled.module
  let b := biasOf m pumpIndex words
  let head := pumpHead s0
  let size := (stackTop - ramBase).toNat
  let areaLo := (pumpHeader - ramBase).toNat + 4096
  let areaHi := (pumpLimit - ramBase).toNat
  let mut ram := ByteArray.mk ((Array.range size).map fun j => (j * 167 + 89).toUInt8)
  let mut regs : Array UInt32 := Array.replicate 31 0
  let mut pc := entry
  let mut far : Far := { input }
  let mut counts : Counts := { instrs := prog.length }
  let mut native : Option (PumpState × UInt64) := none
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
          let (g', q) := pumpTick g v
          let v' := if q >>> 63 = 1 then 0 else far.last.toUInt64
          if got ≠ pumpWords g' ++ [v'] then
            throw s!"window {counts.windows}: {got}, native {pumpWords g' ++ [v']}"
          let k := kind g g' v
          let (lo, hi) := counts.kinds.getD k (since, since)
          let kinds := counts.kinds.insert k (min lo since, max hi since)
          let lines := if k = "line" then counts.lines.push since else counts.lines
          counts := { counts with kinds, lines, windows := counts.windows + 1 }
          native := some (g', v')
          if (far.pos = input.size ∨ g'.stop ≠ 0) ∧ g'.busy = 0 ∧ g'.pend = 0 ∧
              oledIdle g'.disp l1a l1b g'.l2a 0x20202020 g'.l3a g'.l3b then
            return { counts with output := far.output, final := some g' }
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
          let o := (a - ramBase).toNat
          if inMain ∧ areaLo ≤ o ∧ o < areaHi ∧ counts.areaTop < o + 4 - areaLo then
            counts := { counts with areaTop := o + 4 - areaLo }
          for j in [0:4] do
            let c := a + UInt32.ofNat j
            ram := ram.set! (c - ramBase).toNat (t.mem c)
    | _ => pure ()
    for e in t.trace do
      match e with
      | .write a v =>
          if a = uartFifo then far := { far with output := far.output.push v.toUInt8 }
          else if (a = i2cComd1 ∨ a = i2cComd2) ∧ (v = 0x1000 ∨ v = 0x2000) then term := v
          else if a = i2cCtr ∧ v = 0x33B then
            if let some t0 := held then
              counts := { counts with maxGap := max counts.maxGap (counts.steps - t0) }
            held := if term = 0x2000 then some counts.steps else none
      | .read _ _ => pure ()
    pc := t.pc
    since := since + 1
    counts := { counts with steps := counts.steps + 1 }
  throw s!"no end after {limit} steps, {far.pos} bytes read and {far.output.size} written"

/-- The text of a display line from its two words. -/
def lineText (a b : UInt64) : String :=
  String.mk ((List.range 8).map (fun j => Char.ofNat ((a >>> (8 * j).toUInt64) &&& 255).toNat) ++
    (List.range 4).map (fun j => Char.ofNat ((b >>> (8 * j).toUInt64) &&& 255).toNat))

end TestSupport.RV32.PumpRun
