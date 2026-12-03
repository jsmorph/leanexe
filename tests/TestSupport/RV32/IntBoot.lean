module

public import TestSupport.RV32.IntSum
public import TestSupport.RV32.Esp32c3Boot

@[expose] public section

/-!
The facts of the integer sum's program that its board theorems take, by the kernel's evaluation:
the functions that `intTick`, function 15 of `intCompiled.module`, reaches use only the covered
forms of the simulation theorem, the program has no area, its bias is 2,048 bytes, and a call of
the step needs 2,792 bytes of stack, `stackBound`.  `intBoot_init` states the image's
initialization as the code of the list `intOps`, the watchdogs' accesses followed by I2C0's, and
`int_ready` the premises of `main_run` for a state at `sramCode` with SP at `stackTop` under
`sramPlatform`.  `int_boot` runs an image of the program that the kernel's check `hk` finds in
flash from reset to `sramCode`, and `int_handover` joins it to `int_ready`: for every code map that
holds the program at `sramCode`, the state that the boot reaches meets the premises of `main_run`
there.
-/

namespace TestSupport.RV32.IntSum

open LeanExe.RV32 TestSupport.RV32.Esp32c3 TestSupport.RV32.Display

/-- The accesses of the image's initialization: the watchdogs' and then I2C0's. -/
def intOps : List InitOp := wdtOps ++ i2cOps

theorem intBoot_init : intBoot.init = initCode intOps := by
  rw [intOps, initCode_append]
  rfl

theorem intOps_ok : ∀ op ∈ intOps, OpOk platform op := by decide

theorem initReads_int : initReads intOps = 2 := rfl

/-- The functions that the step reaches use only the covered forms. -/
theorem int_covered : reachCovered intCompiled.module 15 = true := by decide +kernel

/-- The program has no area. -/
theorem int_noArea : usesArea intCompiled.module 15 = false := by decide +kernel

/-- The program's bias is 2,048 bytes. -/
theorem int_bias : biasOf intCompiled.module 15 (intWords intInit) = 2048 := by decide +kernel

/-- A call of the step needs 2,792 bytes of stack. -/
theorem int_stackBound : stackBound intCompiled.module 15 = 2792 := by decide +kernel

theorem int_imports : intCompiled.module.imports = [] := by decide +kernel

theorem intWords_length : (intWords intInit).length = 23 := rfl

/-- A state at `sramCode` with SP at `stackTop` meets the premises of `main_run` for the step
over the stack, the area, and the device window under `sramPlatform`. -/
theorem int_ready {α : Type} (st : Wasm.Store α) (t : State) (hsp : t.sp = stackTop) :
    sramCode.toNat % 4 = 0 ∧ DevWindow sramPlatform devBase ∧
      8 * ((intWords intInit).length + 1) ≤ t.sp.toNat ∧
      StackOk sramPlatform (biasOf intCompiled.module 15 (intWords intInit)) sramLimit
        ((intWords intInit).length + 1) (stackBound intCompiled.module 15)
        (t.setX LeanExe.RV32.sp (t.sp - UInt32.ofNat (8 * ((intWords intInit).length + 1)) +
          UInt32.ofNat (biasOf intCompiled.module 15 (intWords intInit)))) ∧
      AreaHolds sramPlatform intCompiled.module 15 0 0 sramLimit st t :=
  sram_ready int_noArea (by rw [int_bias])
    (by rw [intWords_length, int_stackBound]; decide) st t hsp

/-- The image of the integer sum whose bytes the kernel's check `hk` finds in flash, run from
reset under `bootPlatform` with memory that holds the file's bytes at the data bus's mapping: the
model reaches `sramCode` with SP at `stackTop`, the accesses of
`intOps` in the trace, whose two reads take `σ 0` and `σ 1`, and the program's words in memory
from `sramCodeData`. -/
theorem int_boot {n len : Nat}
    (hk : sramFileOk intBoot intCompiled.module 15 (intWords intInit) n len = true)
    {σ : Nat → UInt32} {code : UInt32 → Option UInt32} (hf : Flash code n len) (b : State)
    (hb : Reset entry b) (hd : FlashData b n len) :
    ∃ prog, genProgram intCompiled.module 15 (intWords intInit) sramCode sramLimit devBase 0
        0 udivmod64 = .ok prog ∧
      ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.sp = stackTop ∧
        t.trace = initTrace intOps σ ∧ t.reads = 2 ∧
        ∀ i (hi : i < prog.length),
          load32 t.mem (sramCodeData + UInt32.ofNat (4 * i)) = encode prog[i] := by
  obtain ⟨prog, hg, -, t, r, p, sp, tr, rd, hm⟩ :=
    sram_boot (σ := σ) intOps_ok intBoot_init rfl (by decide) hk hf b hb hd
  exact ⟨prog, hg, t, r, p, sp, tr, rd, hm⟩

/-- The boot of `int_boot` hands over to the program: at the state that it reaches, for every
code map that holds the program at `sramCode` and every store, the premises of `main_run` for the
step hold under `sramPlatform`. -/
theorem int_handover {n len : Nat}
    (hk : sramFileOk intBoot intCompiled.module 15 (intWords intInit) n len = true)
    {σ : Nat → UInt32} {code : UInt32 → Option UInt32} (hf : Flash code n len) (b : State)
    (hb : Reset entry b) (hd : FlashData b n len) :
    ∃ prog, genProgram intCompiled.module 15 (intWords intInit) sramCode sramLimit devBase 0
        0 udivmod64 = .ok prog ∧
      ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.trace = initTrace intOps σ ∧
        t.reads = 2 ∧
        ∀ (code' : UInt32 → Option UInt32), CodeAt code' sramCode prog →
          ∀ {α : Type} (st : Wasm.Store α),
            sramCode.toNat % 4 = 0 ∧ DevWindow sramPlatform devBase ∧
            8 * ((intWords intInit).length + 1) ≤ t.sp.toNat ∧
            StackOk sramPlatform (biasOf intCompiled.module 15 (intWords intInit)) sramLimit
              ((intWords intInit).length + 1) (stackBound intCompiled.module 15)
              (t.setX LeanExe.RV32.sp (t.sp - UInt32.ofNat (8 * ((intWords intInit).length + 1)) +
                UInt32.ofNat (biasOf intCompiled.module 15 (intWords intInit)))) ∧
            AreaHolds sramPlatform intCompiled.module 15 0 0 sramLimit st t := by
  obtain ⟨prog, hg, t, r, p, sp, tr, rd, -⟩ := int_boot (σ := σ) hk hf b hb hd
  exact ⟨prog, hg, t, r, p, tr, rd, fun _ _ _ st => int_ready st t sp⟩

end TestSupport.RV32.IntSum
