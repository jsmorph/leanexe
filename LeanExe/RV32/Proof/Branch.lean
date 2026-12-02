module

public import LeanExe.RV32.Proof.Forms

@[expose] public section

/-!
Branches with offsets that the generator computes, after the offset lemmas of
`LeanExe/M7/Proof/Branch.lean`.  `offsetTo_ok` states that an offset that the generator accepts is
even, fits its field, and leads from the branch to its target; `jalAt_ok` and `bLong_ok` invert
the generator's `JAL` and long branch; `exec_jalTo` and the `exec_bTo_*` lemmas state that `JAL`
and the conditional branches built from such an offset branch by it.  `steps_jal` runs a `JAL`,
and `steps_bLong_skip` and `steps_bLong_jump` the two outcomes of the long branch, the branch of
the opposite condition over `JAL x0`: one step past the `JAL` when that branch is taken, and two
steps to the target when it is not.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Offsets -/

theorem offsetTo_ok {bits : Nat} {here target : UInt32} {d : Int}
    (h : offsetTo bits here target = .ok d) :
    d = (target.toNat : Int) - here.toNat ∧ d % 2 = 0 ∧ -((2 ^ bits : Nat) : Int) ≤ d ∧
      d < ((2 ^ bits : Nat) : Int) := by
  unfold offsetTo at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨rfl, by omega, by omega, by omega⟩

theorem jalAt_ok {rd : Fin 8} {here target : UInt32} {i : Instr}
    (h : jalAt rd here target = .ok i) :
    ∃ off, i = Instr.jalTo rd off ∧ off % 2 = 0 ∧ -1048576 ≤ off ∧ off < 1048576 ∧
      here + UInt32.ofInt off = target := by
  unfold jalAt at h
  simp only [except_bind_ok, except_pure_ok] at h
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨rfl, he, hlo, hhi⟩ := offsetTo_ok hd
  exact ⟨_, rfl, he, by simpa using hlo, by simpa using hhi, add_ofInt_dist here target⟩

theorem bLong_ok {inv : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr} {here target : UInt32}
    {l : List Instr} (h : bLong inv here target = .ok l) :
    ∃ off, l = [Instr.bTo inv 8, Instr.jalTo 0 off] ∧ off % 2 = 0 ∧ -1048576 ≤ off ∧
      off < 1048576 ∧ after here 1 + UInt32.ofInt off = target := by
  unfold bLong at h
  simp only [except_bind_ok, except_pure_ok] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨off, rfl, he, hlo, hhi, ht⟩ := jalAt_ok hj
  exact ⟨off, rfl, he, hlo, hhi, ht⟩

/-! ## Jumps -/

theorem jump_ok (s : State) {t : UInt32} (h : t % 4 = 0) : jump s t = some { s with pc := t } := by
  simp [jump, h]

theorem setX_zero (s : State) (v : UInt32) : s.setX 0 v = s := by
  simp [State.setX]

theorem exec_jalTo (rd : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -1048576 ≤ off)
    (hhi : off < 1048576) (s : State) :
    exec P σ (Instr.jalTo rd off) s = jump (s.setX rd (s.pc + 4)) (s.pc + UInt32.ofInt off) := by
  obtain ⟨b20, imm10, b11, imm8, e, hj⟩ := jalTo_fields rd he hlo hhi
  rw [e]
  simp only [exec, hj]

/-- A placed `JAL x0` to a target that is a multiple of 4, in one step. -/
theorem steps_jal0 {s : State} {off : Int} {target : UInt32}
    (hc : CodeAt code s.pc [Instr.jalTo 0 off]) (he : off % 2 = 0) (hlo : -1048576 ≤ off)
    (hhi : off < 1048576) (ht : s.pc + UInt32.ofInt off = target) (h4 : target % 4 = 0) :
    Steps P σ code 1 s { s with pc := target } := by
  have e : exec P σ (Instr.jalTo 0 off) s = some { s with pc := target } := by
    rw [exec_jalTo 0 he hlo hhi, setX_zero, ht, jump_ok s h4]
  exact steps_exec hc e (Steps.refl _)

/-! ## Conditional branches -/

theorem exec_bTo_beq (r1 r2 : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (s : State) :
    exec P σ (Instr.bTo (.beq r1 r2) off) s =
      if s.x r1 = s.x r2 then jump s (s.pc + UInt32.ofInt off)
      else some { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, e, hb⟩ := bTo_fields (.beq r1 r2) he hlo hhi
  rw [e]; simp only [exec, hb]

theorem exec_bTo_bne (r1 r2 : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (s : State) :
    exec P σ (Instr.bTo (.bne r1 r2) off) s =
      if s.x r1 ≠ s.x r2 then jump s (s.pc + UInt32.ofInt off)
      else some { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, e, hb⟩ := bTo_fields (.bne r1 r2) he hlo hhi
  rw [e]; simp only [exec, hb]

theorem exec_bTo_bltu (r1 r2 : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (s : State) :
    exec P σ (Instr.bTo (.bltu r1 r2) off) s =
      if s.x r1 < s.x r2 then jump s (s.pc + UInt32.ofInt off)
      else some { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, e, hb⟩ := bTo_fields (.bltu r1 r2) he hlo hhi
  rw [e]; simp only [exec, hb]

theorem exec_bTo_bgeu (r1 r2 : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (s : State) :
    exec P σ (Instr.bTo (.bgeu r1 r2) off) s =
      if s.x r2 ≤ s.x r1 then jump s (s.pc + UInt32.ofInt off)
      else some { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, e, hb⟩ := bTo_fields (.bgeu r1 r2) he hlo hhi
  rw [e]; simp only [exec, hb]

theorem exec_bTo_blt (r1 r2 : Fin 8) {off : Int} (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (s : State) :
    exec P σ (Instr.bTo (.blt r1 r2) off) s =
      if sint (s.x r1) < sint (s.x r2) then jump s (s.pc + UInt32.ofInt off)
      else some { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, e, hb⟩ := bTo_fields (.blt r1 r2) he hlo hhi
  rw [e]; simp only [exec, hb]

/-- The address 8 bytes after a multiple of 4 is one. -/
theorem add8_mod4 {a : UInt32} (h : a % 4 = 0) : (a + UInt32.ofInt 8) % 4 = 0 := by
  have ha : a.toNat % 4 = 0 := by
    have := congrArg UInt32.toNat h; simpa [UInt32.toNat_mod] using this
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 a
  simp only [UInt32.toNat_mod, UInt32.toNat_add, toNat_ofInt32,
    show (4 : UInt32).toNat = 4 from rfl,
    show (0 : UInt32).toNat = 0 from rfl, Nat.reducePow]
  omega

/-! ## The long branch -/

/-- The long branch at `s.pc` when its skip branch is taken: one step to the address past its
`JAL`. -/
theorem steps_bLong_skip {s : State} {inv : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr} {j : Instr}
    (hc : CodeAt code s.pc [Instr.bTo inv 8, j])
    (hb : exec P σ (Instr.bTo inv 8) s = some { s with pc := s.pc + UInt32.ofInt 8 }) :
    Steps P σ code 1 s { s with pc := s.pc + UInt32.ofInt 8 } :=
  steps_exec (CodeAt.cons.mp hc).1 hb (Steps.refl _)

/-- The long branch at `s.pc` when its skip branch is not taken: two steps to the target of its
`JAL x0`. -/
theorem steps_bLong_jump {s : State} {inv : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr} {off : Int}
    {target : UInt32} (hc : CodeAt code s.pc [Instr.bTo inv 8, Instr.jalTo 0 off])
    (hb : exec P σ (Instr.bTo inv 8) s = some { s with pc := s.pc + 4 })
    (he : off % 2 = 0) (hlo : -1048576 ≤ off) (hhi : off < 1048576)
    (ht : s.pc + 4 + UInt32.ofInt off = target) (h4 : target % 4 = 0) :
    Steps P σ code 2 s { s with pc := target } := by
  obtain ⟨h1, h2⟩ := CodeAt.cons.mp hc
  exact steps_exec h1 hb (steps_jal0 (s := { s with pc := s.pc + 4 }) h2 he hlo hhi ht h4)

end LeanExe.RV32
