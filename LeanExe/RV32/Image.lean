module

public import LeanExe.FileNat
public import LeanExe.RV32.Div

@[expose] public section

/-!
The bytes of generated RV32IM code and the image of a program with requests that a RISC-V core
starts at its first byte.  `imageBytes` lays out each instruction's word with its low byte first,
the order in which the processor fetches it.  `fileOk` compares those bytes with the number that
`file_nat%` of `LeanExe/FileNat.lean` reads from a file, so that the kernel's evaluation of the
generator checks the file that the machine loads.  The check forms the number of the bytes with
`natOfBytesPaired`, which equals `natOfBytes`, as the Cortex-M7 back end's `fileOk` does.

A RISC-V core has no vector table: after reset the processor, or the reset code of QEMU's `virt`
machine with `-bios none`, jumps to the image's first byte with SP undefined.  `Boot` names that
address `org`, the initial SP, and an initialization of the machine's devices.  The image sets SP
with `LUI` and `ADDI`, runs the initialization, which falls through, and continues with `main`,
which the generator places after it, so the program's base follows from the initialization's
length.
-/

namespace LeanExe.RV32

/-- The four bytes of a word, the low byte first. -/
def wordBytes (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- The bytes of the instructions `is`. -/
def imageBytes (is : List Instr) : List UInt8 := is.flatMap fun i => wordBytes (encode i)

/-- The generator's result `g` is code whose bytes have the number `n` and the length `len`. -/
def fileOk (g : Except String (List Instr)) (n len : Nat) : Bool :=
  match g with
  | .ok is =>
      LeanExe.FileNat.natOfBytesPaired (imageBytes is) == n && (imageBytes is).length == len
  | .error _ => false

theorem fileOk_ok {g : Except String (List Instr)} {n len : Nat} (h : fileOk g n len = true) :
    ∃ is, g = .ok is ∧ LeanExe.FileNat.natOfBytes (imageBytes is) = n ∧
      (imageBytes is).length = len := by
  unfold fileOk at h
  split at h
  · rename_i is
    simp only [Bool.and_eq_true, beq_iff_eq, LeanExe.FileNat.natOfBytesPaired_eq] at h
    exact ⟨is, rfl, h.1, h.2⟩
  · cases h

/-- The layout of an image: the address `org` of its first byte, where the processor starts, the
initial SP, and the initialization, which falls through. -/
structure Boot where
  org : UInt32
  sp : UInt32
  init : List Instr

/-- The instructions that set SP: `LUI` and `ADDI`. -/
def Boot.start (B : Boot) : List Instr := liWord LeanExe.RV32.sp B.sp.toNat

/-- The program's base: the address of `main`, after the setting of SP and the initialization. -/
def Boot.base (B : Boot) : UInt32 := after B.org (2 + B.init.length)

/-- The instructions of the image: the setting of SP, the initialization, and the program of step
`k` of `m` from the state `s0`, placed at the base, with the stack's limit `limit`, the device
window from `dev`, the area of `pages` pages at `header` for a program with one, and the code of
`udivmod64`. -/
def bootProgram (B : Boot) (m : Wasm.Module) (k : Nat) (s0 : List UInt64)
    (limit dev header : UInt32) (pages : Nat) : GenM (List Instr) := do
  let prog ← genProgram m k s0 B.base limit dev header pages udivmod64
  return B.start ++ B.init ++ prog

/-- The address of the loop's head of `main` in the layout `B` for step `k` of `m` from the initial
state `s0`. -/
def Boot.loopHead (B : Boot) (m : Wasm.Module) (k : Nat) (s0 : List UInt64) : UInt32 :=
  after B.base (mainStart s0 (biasOf m k s0))

end LeanExe.RV32
