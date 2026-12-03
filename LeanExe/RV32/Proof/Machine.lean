module

public import LeanExe.RV32.Encode

@[expose] public section

/-!
The runs of the RV32IM model that the statements about emitted code name, after
`LeanExe/M7/Proof/Machine.lean`: (a) `Reach`, the states that zero or more steps reach; (b)
`Steps c`, the states that at most `c` steps of `run` reach, which bounds the instructions that a
piece of code executes; and (c) `CodeAt`, instructions placed at an address in the words that
`encode` gives, one every 4 bytes.  x2, `State.sp`, holds the frame's base plus the program's
bias, `State.base` gives the base, and x1, `State.ra`, holds the return address.  Addresses are
32-bit words, so code that a statement places at `a` covers the addresses `a + 4 * UInt32.ofNat k`,
which wrap at 2^32 as the processor's do.
-/

namespace LeanExe.RV32

/-- SP, the register x2. -/
def State.sp (s : State) : UInt32 := s.regs 1

/-- The return address, the register x1. -/
def State.ra (s : State) : UInt32 := s.regs 0

/-- The frame's base, x2 less the bias `b`. -/
def State.base (b : Nat) (s : State) : UInt32 := s.sp - UInt32.ofNat b

/-- The states that zero or more steps reach from a state. -/
inductive Reach (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) :
    State → State → Prop
  | refl (s : State) : Reach P σ code s s
  | next {s t u : State} : step P σ code s = some t → Reach P σ code t u → Reach P σ code s u

/-- At most `c` steps reach `t` from `s`. -/
def Steps (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (c : Nat)
    (s t : State) : Prop :=
  ∃ n, n ≤ c ∧ run P σ code n s = some t

/-- The instructions `is` lie at `a`, each in the word that `encode` gives and each 4 bytes after
the one before it. -/
def CodeAt (code : UInt32 → Option UInt32) (a : UInt32) (is : List Instr) : Prop :=
  ∀ k (h : k < is.length), code (a + 4 * UInt32.ofNat k) = some (encode is[k])

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

theorem Reach.trans {s t u : State} (h1 : Reach P σ code s t) (h2 : Reach P σ code t u) :
    Reach P σ code s u := by
  induction h1 with
  | refl => exact h2
  | next hs _ ih => exact .next hs (ih h2)

theorem Reach.single {s t : State} (h : step P σ code s = some t) : Reach P σ code s t :=
  .next h (.refl t)

/-- `a + b` steps are `a` steps and then `b`. -/
theorem run_add (a b : Nat) (s : State) :
    run P σ code (a + b) s = (run P σ code a s).bind (run P σ code b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
      rw [Nat.add_right_comm]
      cases h : step P σ code s with
      | none => simp [run, h]
      | some t => simp [run, h, ih]

theorem reach_of_run : ∀ {n : Nat} {s t : State}, run P σ code n s = some t → Reach P σ code s t
  | 0, s, t, h => by
      simp only [run, Option.some.injEq] at h
      exact h ▸ .refl s
  | n + 1, s, t, h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨u, hs, hr⟩ := h
      exact .next hs (reach_of_run hr)

theorem Steps.refl (s : State) : Steps P σ code 0 s s := ⟨0, Nat.le_refl 0, rfl⟩

theorem Steps.trans {a b : Nat} {s t u : State} (h1 : Steps P σ code a s t)
    (h2 : Steps P σ code b t u) : Steps P σ code (a + b) s u := by
  obtain ⟨n1, l1, r1⟩ := h1
  obtain ⟨n2, l2, r2⟩ := h2
  exact ⟨n1 + n2, Nat.add_le_add l1 l2, by rw [run_add, r1, Option.bind_some, r2]⟩

theorem Steps.mono {a b : Nat} {s t : State} (h : Steps P σ code a s t) (hab : a ≤ b) :
    Steps P σ code b s t :=
  let ⟨n, l, r⟩ := h
  ⟨n, Nat.le_trans l hab, r⟩

theorem Steps.next {c : Nat} {s t u : State} (hs : step P σ code s = some t)
    (hr : Steps P σ code c t u) : Steps P σ code (c + 1) s u := by
  obtain ⟨n, l, r⟩ := hr
  exact ⟨n + 1, Nat.succ_le_succ l, by simp only [run, hs, Option.bind_some, r]⟩

theorem Steps.reach {c : Nat} {s t : State} (h : Steps P σ code c s t) : Reach P σ code s t :=
  let ⟨_, _, r⟩ := h
  reach_of_run r

theorem add_ofNat_add (a : UInt32) (x y : Nat) :
    a + UInt32.ofNat x + UInt32.ofNat y = a + UInt32.ofNat (x + y) := by
  rw [UInt32.ofNat_add, UInt32.add_assoc]

theorem four_mul_ofNat (k : Nat) : 4 * UInt32.ofNat k = UInt32.ofNat (4 * k) := by
  rw [UInt32.ofNat_mul]; rfl

theorem CodeAt.append {a : UInt32} {l1 l2 : List Instr} :
    CodeAt code a (l1 ++ l2) ↔
      CodeAt code a l1 ∧ CodeAt code (a + UInt32.ofNat (4 * l1.length)) l2 := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · have := h (l1.length + k) (by simp; omega)
      rw [four_mul_ofNat, add_ofNat_add, ← Nat.mul_add]
      rw [four_mul_ofNat] at this
      simpa [List.getElem_append] using this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hl : k < l1.length
    · rw [List.getElem_append_left hl]
      exact h1 k hl
    · have hk2 : k - l1.length < l2.length := by simp at hk; omega
      have := h2 (k - l1.length) hk2
      rw [four_mul_ofNat, add_ofNat_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at this
      rw [List.getElem_append_right (by omega), four_mul_ofNat]
      exact this

theorem CodeAt.at_eq {a b : UInt32} {is : List Instr} (h : CodeAt code a is) (e : a = b) :
    CodeAt code b is := e ▸ h

theorem CodeAt.cons {a : UInt32} {i : Instr} {l : List Instr} :
    CodeAt code a (i :: l) ↔ CodeAt code a [i] ∧ CodeAt code (a + 4) l := by
  rw [show i :: l = [i] ++ l from rfl, CodeAt.append]
  simp

/-- At a placed instruction, a step executes it. -/
theorem step_at {s : State} {i : Instr} (h : CodeAt code s.pc [i]) :
    step P σ code s = exec P σ i s := by
  have h0 := h 0 (by simp)
  rw [show (4 : UInt32) * UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero,
    List.getElem_cons_zero] at h0
  simp only [step, h0, Option.bind_eq_bind, Option.bind_some, decode_encode]

/-- A step at a placed instruction that executes, followed by more steps. -/
theorem reach_exec {s t u : State} {i : Instr} (hc : CodeAt code s.pc [i])
    (he : exec P σ i s = some t) (hr : Reach P σ code t u) : Reach P σ code s u :=
  .next (by rw [step_at hc]; exact he) hr

/-- A step at a placed instruction that executes, followed by at most `c` steps. -/
theorem steps_exec {c : Nat} {s t u : State} {i : Instr} (hc : CodeAt code s.pc [i])
    (he : exec P σ i s = some t) (hr : Steps P σ code c t u) : Steps P σ code (c + 1) s u :=
  .next (by rw [step_at hc]; exact he) hr

end LeanExe.RV32
