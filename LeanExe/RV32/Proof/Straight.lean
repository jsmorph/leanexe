module

public import LeanExe.RV32.Proof.Memory

@[expose] public section

/-!
Branches and jumps of the generated code, after the branch lemmas of
`LeanExe/M7/Proof/Straight.lean`.  `bTo_fields` states that a conditional branch that `Instr.bTo`
builds with an even offset from -4096 to 4094 carries fields whose offset, sign-extended, is that
offset, and `jalTo_fields` the same of `JAL` that `Instr.jalTo` builds with an even offset from
-2^20 to 2^20 - 2.  `add_ofInt_dist` states that an address plus the distance from it to a target
is the target.
-/

namespace LeanExe.RV32

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

theorem toNat_ofInt32 (x : Int) : (UInt32.ofInt x).toNat = (x % 4294967296).toNat := by
  rw [UInt32.ofInt, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- An address plus the distance from it to a target, read as a word, is the target. -/
theorem add_ofInt_dist (here target : UInt32) :
    here + UInt32.ofInt ((target.toNat : Int) - (here.toNat : Int)) = target := by
  apply UInt32.toNat_inj.mp
  have h1 := toNat_lt32 here
  have h2 := toNat_lt32 target
  rw [UInt32.toNat_add, toNat_ofInt32]
  simp only [Nat.reducePow]
  omega

/-- The offset of the fields of a B-type form that `bFields` gives for an even offset from -4096
to 4094, sign-extended, is that offset. -/
theorem bOffset_bFields {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off) (hhi : off < 4096) :
    bOffset (bFields off).1 (bFields off).2.1 (bFields off).2.2.1 (bFields off).2.2.2 =
      UInt32.ofInt off := by
  have e1 : (bFields off).1.val = (off % 8192).toNat / 4096 % 2 := rfl
  have e2 : (bFields off).2.1.val = (off % 8192).toNat / 32 % 64 := rfl
  have e3 : (bFields off).2.2.1.val = (off % 8192).toNat / 2 % 16 := rfl
  have e4 : (bFields off).2.2.2.val = (off % 8192).toNat / 2048 % 2 := rfl
  unfold bOffset sext
  rw [e1, e2, e3, e4]
  apply UInt32.toNat_inj.mp
  rw [toNat_ofInt32]
  split
  · rename_i h
    rw [UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega
  · rename_i h
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega

/-- The fields of a B-type form that `Instr.bTo` gives for an even offset from -4096 to 4094
encode that offset. -/
theorem bTo_fields (mk : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr) {off : Int} (he : off % 2 = 0)
    (hlo : -4096 ≤ off) (hhi : off < 4096) :
    ∃ b12 imm6 imm4 b11, Instr.bTo mk off = mk b12 imm6 imm4 b11 ∧
      bOffset b12 imm6 imm4 b11 = UInt32.ofInt off :=
  ⟨_, _, _, _, rfl, bOffset_bFields he hlo hhi⟩

/-- The fields of `JAL` that `Instr.jalTo` gives for an even offset from -2^20 to 2^20 - 2 encode
that offset. -/
theorem jalTo_fields (rd : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -1048576 ≤ off)
    (hhi : off < 1048576) :
    ∃ b20 imm10 b11 imm8, Instr.jalTo rd off = .jal rd b20 imm10 b11 imm8 ∧
      jOffset b20 imm10 b11 imm8 = UInt32.ofInt off := by
  refine ⟨_, _, _, _, rfl, ?_⟩
  have e1 : (field 2 ((off % 2097152).toNat / 1048576)).val =
      (off % 2097152).toNat / 1048576 % 2 := rfl
  have e2 : (field 1024 ((off % 2097152).toNat / 2)).val = (off % 2097152).toNat / 2 % 1024 := rfl
  have e3 : (field 2 ((off % 2097152).toNat / 2048)).val = (off % 2097152).toNat / 2048 % 2 := rfl
  have e4 : (field 256 ((off % 2097152).toNat / 4096)).val = (off % 2097152).toNat / 4096 % 256 :=
    rfl
  unfold jOffset sext
  rw [e1, e2, e3, e4]
  apply UInt32.toNat_inj.mp
  rw [toNat_ofInt32]
  split
  · rename_i h
    rw [UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega
  · rename_i h
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega

end LeanExe.RV32
