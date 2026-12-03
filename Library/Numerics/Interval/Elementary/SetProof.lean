module

public import Library.Numerics.Interval.Elementary.Program
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

/-!
The set operations.  `hull_sound` states that an accepted hull contains every point of both
operands, and `hull_accepted` that the hull of two intervals with a point each is accepted.
`intersection_sound` states that an accepted intersection contains every point of both operands,
`intersection_empty` that the status of the empty set means that no real lies in both, and
`intersection_accepted` that two intervals with a common point have an accepted intersection.
`encloses_meet` states that the intersection of two enclosures of one quantity encloses it.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds
open CodeLib.IEEE64 (value Finite)

/-! ### Bounds of `fmin` and `fmax` -/

theorem fmin_le_left {a b : Float} (ha : Finite a.toBits) (hm : Finite (fmin a b).toBits) :
    value (fmin a b).toBits ≤ value a.toBits := by
  unfold fmin at hm ⊢
  by_cases h : a ≤ b
  · simp only [h, ite_true]
    exact le_rfl
  · simp only [h, ite_false] at hm ⊢
    exact le_of_lt (not_le.mp fun h' => h ((le_iff_value ha hm).mpr h'))

theorem fmin_le_right {a b : Float} (hb : Finite b.toBits) (hm : Finite (fmin a b).toBits) :
    value (fmin a b).toBits ≤ value b.toBits := by
  unfold fmin at hm ⊢
  by_cases h : a ≤ b
  · simp only [h, ite_true] at hm ⊢
    exact (le_iff_value hm hb).mp h
  · simp only [h, ite_false]
    exact le_rfl

theorem le_fmax_left {a b : Float} (ha : Finite a.toBits) (hm : Finite (fmax a b).toBits) :
    value a.toBits ≤ value (fmax a b).toBits := by
  unfold fmax at hm ⊢
  by_cases h : a ≤ b
  · simp only [h, ite_true] at hm ⊢
    exact (le_iff_value ha hm).mp h
  · simp only [h, ite_false]
    exact le_rfl

theorem le_fmax_right {a b : Float} (hb : Finite b.toBits) (hm : Finite (fmax a b).toBits) :
    value b.toBits ≤ value (fmax a b).toBits := by
  unfold fmax at hm ⊢
  by_cases h : a ≤ b
  · simp only [h, ite_true]
    exact le_rfl
  · simp only [h, ite_false] at hm ⊢
    exact le_of_lt (not_le.mp fun h' => h ((le_iff_value hm hb).mpr h'))

/-! ### Hull -/

theorem hull_cases (a b : Interval) :
    hull a b = if a.status = 0 ∧ b.status = 0 then make (fmin a.lo b.lo) (fmax a.hi b.hi)
      else if a.status = 2 then b else if b.status = 2 then a else rejected := by
  unfold hull
  by_cases h1 : a.status = 0 ∧ b.status = 0
  · have hb : (a.status == 0 && b.status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
    rw [ite_eq_left hb, ite_eq_left h1]
  · have hb : ¬ (a.status == 0 && b.status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
    rw [ite_eq_right hb, ite_eq_right h1]
    simp only [beq_iff_eq]

/-- An accepted hull comes from operands that are accepted or empty, and it contains every point
of both. -/
theorem hull_sound {a b : Interval} (h : (hull a b).status = 0) :
    (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2) ∧
      (∀ x, Contains a x → Contains (hull a b) x) ∧
      (∀ x, Contains b x → Contains (hull a b) x) := by
  rw [hull_cases] at h ⊢
  by_cases h1 : a.status = 0 ∧ b.status = 0
  · rw [ite_eq_left h1] at h ⊢
    obtain ⟨fl, fh, -, hc⟩ := make_sound h
    refine ⟨Or.inl h1.1, Or.inl h1.2, fun x hx => hc x ?_ ?_, fun x hx => hc x ?_ ?_⟩
    · exact (fmin_le_left hx.2.1 fl).trans hx.2.2.2.1
    · exact hx.2.2.2.2.trans (le_fmax_left hx.2.2.1 fh)
    · exact (fmin_le_right hx.2.1 fl).trans hx.2.2.2.1
    · exact hx.2.2.2.2.trans (le_fmax_right hx.2.2.1 fh)
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : a.status = 2
    · rw [ite_eq_left h2] at h ⊢
      refine ⟨Or.inr h2, Or.inl h, fun x hx => absurd (h2.symm.trans hx.1) (by decide),
        fun x hx => hx⟩
    · rw [ite_eq_right h2] at h ⊢
      by_cases h3 : b.status = 2
      · rw [ite_eq_left h3] at h ⊢
        exact ⟨Or.inl h, Or.inr h3, fun x hx => hx,
          fun x hx => absurd (h3.symm.trans hx.1) (by decide)⟩
      · rw [ite_eq_right h3] at h
        exact absurd h (by decide)

/-- The hull of two intervals that each contain a point is accepted. -/
theorem hull_accepted {a b : Interval} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    (hull a b).status = 0 := by
  rw [hull_cases, ite_eq_left ⟨hx.1, hy.1⟩]
  obtain ⟨fl, -⟩ := fmin_value hx.2.1 hy.2.1
  obtain ⟨fh, -⟩ := fmax_value hx.2.2.1 hy.2.2.1
  have l1 := fmin_le_left hx.2.1 fl
  have h1 := le_fmax_left hx.2.2.1 fh
  have hle : value (fmin a.lo b.lo).toBits ≤ value (fmax a.hi b.hi).toBits := by
    linarith [hx.2.2.2.1, hx.2.2.2.2]
  unfold make
  have hf : (finite (fmin a.lo b.lo) && finite (fmax a.hi b.hi)) = true := by
    simp only [Bool.and_eq_true, finite_iff]; exact ⟨fl, fh⟩
  rw [ite_eq_left hf, ite_eq_left ((le_iff_value fl fh).mpr hle)]

/-- The hull of the empty set and `b` is `b`. -/
theorem hull_empty_left (b : Interval) : hull empty b = b := by
  rw [hull_cases]
  simp

/-! ### Intersection -/

theorem intersection_cases (a b : Interval) :
    intersection a b = if a.status = 0 ∧ b.status = 0 then
        (if fmax a.lo b.lo ≤ fmin a.hi b.hi then ⟨0, fmax a.lo b.lo, fmin a.hi b.hi⟩ else empty)
      else if (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2) then empty
      else rejected := by
  unfold intersection
  by_cases h1 : a.status = 0 ∧ b.status = 0
  · have hb : (a.status == 0 && b.status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
    rw [ite_eq_left hb, ite_eq_left h1]
  · have hb : ¬ (a.status == 0 && b.status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
    rw [ite_eq_right hb, ite_eq_right h1]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- An accepted intersection comes from accepted operands and contains every real in both. -/
theorem intersection_sound {a b : Interval} (h : (intersection a b).status = 0) :
    a.status = 0 ∧ b.status = 0 ∧
      ∀ x, Contains a x → Contains b x → Contains (intersection a b) x := by
  rw [intersection_cases] at h ⊢
  by_cases h1 : a.status = 0 ∧ b.status = 0
  · rw [ite_eq_left h1] at h ⊢
    refine ⟨h1.1, h1.2, fun x ha hb => ?_⟩
    by_cases hle : fmax a.lo b.lo ≤ fmin a.hi b.hi
    · rw [ite_eq_left hle]
      obtain ⟨fl, vl⟩ := fmax_value ha.2.1 hb.2.1
      obtain ⟨fh, vh⟩ := fmin_value ha.2.2.1 hb.2.2.1
      exact ⟨rfl, fl, fh, by rw [vl]; exact max_le ha.2.2.2.1 hb.2.2.2.1,
        by rw [vh]; exact le_min ha.2.2.2.2 hb.2.2.2.2⟩
    · rw [ite_eq_right hle] at h
      exact absurd h (by decide)
  · rw [ite_eq_right h1] at h
    split_ifs at h <;> exact absurd h (by decide)

/-- The status of the empty set means that no real lies in both operands. -/
theorem intersection_empty {a b : Interval} (h : (intersection a b).status = 2) :
    (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2) ∧
      ∀ x, Contains a x → Contains b x → False := by
  rw [intersection_cases] at h
  by_cases h1 : a.status = 0 ∧ b.status = 0
  · rw [ite_eq_left h1] at h
    refine ⟨Or.inl h1.1, Or.inl h1.2, fun x ha hb => ?_⟩
    by_cases hle : fmax a.lo b.lo ≤ fmin a.hi b.hi
    · rw [ite_eq_left hle] at h
      simp at h
    · obtain ⟨fl, vl⟩ := fmax_value ha.2.1 hb.2.1
      obtain ⟨fh, vh⟩ := fmin_value ha.2.2.1 hb.2.2.1
      refine hle ((le_iff_value fl fh).mpr ?_)
      rw [vl, vh]
      exact (max_le ha.2.2.2.1 hb.2.2.2.1).trans (le_min ha.2.2.2.2 hb.2.2.2.2)
  · rw [ite_eq_right h1] at h
    by_cases h2 : (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2)
    · refine ⟨h2.1, h2.2, fun x ha hb => h1 ⟨ha.1, hb.1⟩⟩
    · rw [ite_eq_right h2] at h
      exact absurd h (by decide)

/-- Two intervals with a common point have an accepted intersection. -/
theorem intersection_accepted {a b : Interval} {x : ℝ} (ha : Contains a x) (hb : Contains b x) :
    (intersection a b).status = 0 := by
  rw [intersection_cases, ite_eq_left ⟨ha.1, hb.1⟩]
  obtain ⟨fl, vl⟩ := fmax_value ha.2.1 hb.2.1
  obtain ⟨fh, vh⟩ := fmin_value ha.2.2.1 hb.2.2.1
  have hle : fmax a.lo b.lo ≤ fmin a.hi b.hi := by
    refine (le_iff_value fl fh).mpr ?_
    rw [vl, vh]
    exact (max_le ha.2.2.2.1 hb.2.2.2.1).trans (le_min ha.2.2.2.2 hb.2.2.2.2)
  rw [ite_eq_left hle]

theorem encloses_intersection {a b : Interval} {x : ℝ} (ha : Encloses a x) (hb : Encloses b x) :
    Encloses (intersection a b) x := fun h => by
  obtain ⟨sa, sb, hc⟩ := intersection_sound h
  exact hc x (ha sa) (hb sb)

/-! ### Intersection of enclosures -/

theorem meet_cases (a b : Interval) :
    meet a b = if a.status = 0 ∨ a.status = 2 then
      (if b.status = 0 ∨ b.status = 2 then intersection a b else a) else b := by
  unfold meet
  simp only [Bool.or_eq_true, beq_iff_eq]

/-- The intersection of two enclosures of `x` encloses `x`, and a rejected operand gives the
other operand. -/
theorem encloses_meet {a b : Interval} {x : ℝ} (ha : Encloses a x) (hb : Encloses b x) :
    Encloses (meet a b) x := by
  rw [meet_cases]
  split_ifs
  · exact encloses_intersection ha hb
  · exact ha
  · exact hb

/-- The intersection of two enclosures with a common point is accepted. -/
theorem meet_accepted {a b : Interval} {x : ℝ} (ha : Contains a x) (hb : Contains b x) :
    (meet a b).status = 0 := by
  rw [meet_cases, ite_eq_left (Or.inl ha.1), ite_eq_left (Or.inl hb.1)]
  exact intersection_accepted ha hb

#print axioms hull_sound
#print axioms hull_accepted
#print axioms hull_empty_left
#print axioms intersection_sound
#print axioms intersection_empty
#print axioms intersection_accepted
#print axioms encloses_intersection
#print axioms encloses_meet
#print axioms meet_accepted

end Library.Numerics.Interval
