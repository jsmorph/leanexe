module

public import Std.Data.HashMap
public import LeanExe.RV32.Image
public import LeanExe.RV32.Proof.Step
public import TestSupport.Bare.Req

@[expose] public section

/-!
A run of a program that `LeanExe/RV32/Gen.lean` generates, in the model of
`LeanExe/RV32/Machine.lean`, with a far end that plays a UART's registers, and the instruction
counts of its windows.  The program is the echo `usart3Tick`, function 9 of `reqCompiled.module`,
from the state 3, whose requests name USART3's registers `USART_ISR`, `USART_RDR`, and
`USART_TDR` by their indices `0x1207`, `0x1209`, and `0x120A` in a window of words from `devBase`.
`main`'s accesses are word loads and stores, so the run tests the generator, `main`, and
`udivmod64` with a device of 32-bit registers.  It does not run on QEMU's `virt` machine, whose
NS16550A places its registers one byte apart.

`boot` places the image at `0x80000000`, as QEMU's `virt` machine loads one, with SP at
`stackTop`, and the platform names the 1 MiB below `stackTop` as Normal memory and the 65,536
words from `devBase` as devices.  The run executes the image from its first instruction with
`exec`, the model's step after its fetch and decoding, with the decoding of every address
computed once.  The model's registers and memory are functions, so the run keeps them in an array
and a byte array and writes each step's result back, the four bytes of a store among them.  For a
load from a device word, the run passes `exec` the far end's answer as the device value.  The far
end shows a received byte in `USART_ISR` while input bytes remain, except on every seventh status
read, and room in the transmitter, except on every fifth, so that every kind of window occurs.  A
read of `USART_RDR` takes the next input byte, and a write of `USART_TDR` appends its low byte to
the output.

`echo_covered`, `echo_noArea`, and `echo_stackBound` state, by the kernel's evaluation, that the
functions that the echo's step reaches use only the forms that the simulation's statement covers,
that its program has no area, and that a call of the step needs 360 bytes of stack.

At each arrival at the loop's head after the first, the run compares the state word in `main`'s
outgoing area with the state that `usart3Tick` computes in native Lean from the state and the
value before the window, and the value word with the value that the window's request read, or 0
after a write.  At the end it compares the output with the input with bit 5 of each byte flipped.
-/

namespace TestSupport.RV32.Windows

open LeanExe.RV32 Wasm TestSupport.Bare

def stackTop : UInt32 := 0x80200000
def stackLimit : UInt32 := 0x80100000
def devBase : UInt32 := 0x40000000

/-- The image's layout: at `0x80000000`, with SP at `stackTop` and no initialization. -/
def boot : Boot := { org := 0x80000000, sp := stackTop, init := [] }

/-- The 1 MiB below `stackTop` as Normal memory, and the 65,536 device words from `devBase`. -/
def platform : Platform :=
  { normal := fun b => b - stackLimit < stackTop - stackLimit,
    device := fun a => a - devBase < 0x40000 }

def isr : UInt32 := devBase + 4 * 0x1207
def rdr : UInt32 := devBase + 4 * 0x1209
def tdr : UInt32 := devBase + 4 * 0x120A

/-- The far end: the input, the next input byte, the output, the status reads so far, and the
value that the last device read returned. -/
structure FarEnd where
  input : Array UInt8
  pos : Nat := 0
  output : Array UInt8 := #[]
  statusReads : Nat := 0
  last : UInt32 := 0

/-- The far end's answer to a word load from the device address `a`. -/
def FarEnd.answer (f : FarEnd) (a : UInt32) : UInt32 :=
  if a = isr then
    (if f.pos < f.input.size ∧ f.statusReads % 7 ≠ 6 then 0x20 else 0) |||
      (if f.statusReads % 5 ≠ 4 then 0x80 else 0)
  else if a = rdr then (f.input.getD f.pos 0).toUInt32
  else 0

/-- The far end after a device access. -/
def FarEnd.after (f : FarEnd) : Access → FarEnd
  | .read a v =>
      let f := { f with last := v }
      if a = isr then { f with statusReads := f.statusReads + 1 }
      else if a = rdr then { f with pos := f.pos + 1 }
      else f
  | .write a v => if a = tdr then { f with output := f.output.push v.toUInt8 } else f

/-- The kind of a window of the echo from its state and value. -/
def echoKind (s v : UInt64) : String :=
  match s &&& 255 with
  | 0 => if v &&& 0x20 != 0 then "rxne" else "idle"
  | 1 => "byte"
  | 2 => if v &&& 0x80 == 0x80 then "tx" else "txwait"
  | _ => "sent"

/-- The counts of a run: the instructions of each kind of window, as the least and the most, the
number of windows and of steps, the output, and the number of instructions of the image. -/
structure Counts where
  kinds : Std.HashMap String (Nat × Nat) := {}
  windows : Nat := 0
  steps : Nat := 0
  output : Array UInt8 := #[]
  instrs : Nat := 0

/-- The run of the echo's image on `input` for at most `limit` steps, or the first difference
from native Lean. -/
def runEcho (input : Array UInt8) (limit : Nat) : Except String Counts := do
  let is ← bootProgram boot reqCompiled.module 9 [3] stackLimit devBase 0
  let mut code : Std.HashMap UInt32 Instr := {}
  for (i, k) in is.zipIdx do
    code := code.insert (boot.org + 4 * UInt32.ofNat k) i
  let head := boot.loopHead [3]
  let size := (stackTop - stackLimit).toNat
  let mut ram := ByteArray.mk (Array.replicate size 0)
  let mut regs : Array UInt32 := Array.replicate 31 0
  let mut pc := boot.org
  let mut far : FarEnd := { input }
  let mut counts : Counts := { instrs := is.length }
  let mut native : Option (UInt64 × UInt64) := none
  let mut since := 0
  for _ in [0:limit] do
    if pc = head then
      let spv := regs[1]!
      let word (o : UInt32) : UInt64 :=
        let b (j : UInt32) : UInt64 := (ram.get! (spv + o + j - stackLimit).toNat).toUInt64
        b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24 ||| b 4 <<< 32 ||| b 5 <<< 40 |||
          b 6 <<< 48 ||| b 7 <<< 56
      let s := word 0
      let v := word 8
      match native with
      | none =>
          if (s, v) ≠ (3, 0) then throw s!"main's start left {s} and {v}"
      | some (s0, v0) =>
          let (s', q) := usart3Tick s0 v0
          let want := if q >>> 63 = 1 then 0 else far.last.toUInt64
          if s ≠ s' ∨ v ≠ want then
            throw s!"window {counts.windows}: state {s} and value {v}, native {s'} and {want}"
          let kind := echoKind s0 v0
          let (lo, hi) := counts.kinds.getD kind (since, since)
          let kinds := counts.kinds.insert kind (min lo since, max hi since)
          counts := { counts with kinds, windows := counts.windows + 1 }
      native := some (s, v)
      since := 0
      if far.pos = input.size ∧ far.output.size = input.size then
        return { counts with output := far.output }
    let i ← match code.get? pc with
      | some i => pure i
      | none => throw s!"no instruction at {pc}"
    let st : State :=
      { regs := fun r => regs[r.val]!, pc,
        mem := fun a => if a - stackLimit < UInt32.ofNat size then ram.get! (a - stackLimit).toNat
          else 0,
        trace := [], reads := 0 }
    let dev := match i with
      | .lw _ rs1 imm => far.answer (st.x rs1 + sext 12 imm.val)
      | _ => 0
    let t ← match exec platform (fun _ => dev) i st with
      | some t => pure t
      | none => throw s!"the model stops at {pc} on {repr (encode i)}"
    regs := Array.ofFn t.regs
    match i with
    | .sw _ rs1 imm7 imm5 =>
        let a := st.x rs1 + sext 12 (imm7.val * 32 + imm5.val)
        if a - stackLimit < UInt32.ofNat size then
          for j in [0:4] do
            let b := a + UInt32.ofNat j
            ram := ram.set! (b - stackLimit).toNat (t.mem b)
    | _ => pure ()
    for e in t.trace do
      far := far.after e
    pc := t.pc
    since := since + 1
    counts := { counts with steps := counts.steps + 1 }
  throw s!"no end after {limit} steps, {far.pos} bytes read and {far.output.size} written"

/-- The functions that the echo's step reaches use only the forms that the simulation covers. -/
theorem echo_covered : reachCovered reqCompiled.module 9 = true := by decide +kernel

/-- The echo's program has no area. -/
theorem echo_noArea : usesArea reqCompiled.module 9 = false := by decide +kernel

/-- A call of the echo's step needs 360 bytes of stack. -/
theorem echo_stackBound : stackBound reqCompiled.module 9 = 360 := by decide +kernel

end TestSupport.RV32.Windows
