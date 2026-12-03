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

/-- The hull of `a` and the empty set is `a`, when `a` is not the empty set. -/
theorem hull_empty_right {a b : Interval} (hb : b.status = 2) (ha : a.status ≠ 2) :
    hull a b = a := by
  rw [hull_cases, ite_eq_right (fun e => absurd (hb.symm.trans e.2) (by decide)),
    ite_eq_right ha, ite_eq_left hb]

/-- The hull of the empty set and `b` is `b`. -/
theorem hull_left_empty {a b : Interval} (ha : a.status = 2) : hull a b = b := by
  rw [hull_cases, ite_eq_right (fun e => absurd (ha.symm.trans e.1) (by decide)), ite_eq_left ha]

/-- A rejected operand gives a rejection when neither operand is the empty set. -/
theorem hull_rejected {a b : Interval} (ha : a.status ≠ 2) (hb : b.status ≠ 2)
    (hn : ¬ (a.status = 0 ∧ b.status = 0)) : (hull a b).status = 1 := by
  rw [hull_cases, ite_eq_right hn, ite_eq_right ha, ite_eq_right hb]

theorem make_eq_of' {lo hi : Float} (f1 : Finite lo.toBits) (f2 : Finite hi.toBits)
    (hle : value lo.toBits ≤ value hi.toBits) : make lo hi = ⟨0, lo, hi⟩ := by
  have hb : (finite lo && finite hi) = true := by
    simp only [Bool.and_eq_true, finite_iff]
    exact ⟨f1, f2⟩
  unfold make
  rw [ite_eq_left hb, ite_eq_left ((le_iff_value f1 f2).mpr hle)]

/-- The hull of two intervals that contain a point each runs from the smaller lower end to the
larger upper end. -/
theorem hull_values {a b : Interval} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    value (hull a b).lo.toBits = min (value a.lo.toBits) (value b.lo.toBits) ∧
      value (hull a b).hi.toBits = max (value a.hi.toBits) (value b.hi.toBits) := by
  have h := hull_accepted hx hy
  rw [hull_cases, ite_eq_left ⟨hx.1, hy.1⟩] at h ⊢
  obtain ⟨fl, fh, hle, -⟩ := make_sound h
  obtain ⟨-, vl⟩ := fmin_value hx.2.1 hy.2.1
  obtain ⟨-, vh⟩ := fmax_value hx.2.2.1 hy.2.2.1
  have e := make_eq_of' fl fh hle
  rw [e]
  exact ⟨vl, vh⟩

/-- The hull encloses what an operand that is not the empty set encloses. -/
theorem encloses_hull_left {a b : Interval} {x : ℝ} (ha : Encloses a x) (h2 : a.status ≠ 2) :
    Encloses (hull a b) x := fun h => by
  obtain ⟨s1, -, c1, -⟩ := hull_sound h
  rcases s1 with s | s
  · exact c1 x (ha s)
  · exact absurd s h2

theorem encloses_hull_right {a b : Interval} {x : ℝ} (hb : Encloses b x) (h2 : b.status ≠ 2) :
    Encloses (hull a b) x := fun h => by
  obtain ⟨-, s2, -, c2⟩ := hull_sound h
  rcases s2 with s | s
  · exact c2 x (hb s)
  · exact absurd s h2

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

/-- A rejected operand gives a rejection. -/
theorem intersection_rejected {a b : Interval}
    (h : ¬ (a.status = 0 ∨ a.status = 2) ∨ ¬ (b.status = 0 ∨ b.status = 2)) :
    (intersection a b).status = 1 := by
  rw [intersection_cases, ite_eq_right (fun e => by rcases h with h | h <;> simp [e.1, e.2] at h)]
  rw [ite_eq_right (fun e => by rcases h with h | h <;> exact h (by first | exact e.1 | exact e.2))]

/-- An empty operand gives the empty set when the other is accepted or empty. -/
theorem intersection_empty_operand {a b : Interval}
    (ha : a.status = 0 ∨ a.status = 2) (hb : b.status = 0 ∨ b.status = 2)
    (he : a.status = 2 ∨ b.status = 2) : (intersection a b).status = 2 := by
  rw [intersection_cases,
    ite_eq_right (fun e => by rcases he with h | h <;> simp [e.1, e.2] at h), ite_eq_left ⟨ha, hb⟩]

/-- Two intervals that contain a point each and share none have the empty intersection. -/
theorem intersection_disjoint {a b : Interval} {x y : ℝ} (hx : Contains a x) (hy : Contains b y)
    (hd : ∀ t, Contains a t → Contains b t → False) : (intersection a b).status = 2 := by
  rw [intersection_cases, ite_eq_left ⟨hx.1, hy.1⟩]
  obtain ⟨fl, vl⟩ := fmax_value hx.2.1 hy.2.1
  obtain ⟨fh, vh⟩ := fmin_value hx.2.2.1 hy.2.2.1
  rw [ite_eq_right]
  intro hle
  have v := (le_iff_value fl fh).mp hle
  rw [vl, vh] at v
  refine hd (max (value a.lo.toBits) (value b.lo.toBits)) ⟨hx.1, hx.2.1, hx.2.2.1, le_max_left _ _,
    v.trans (min_le_left _ _)⟩ ⟨hy.1, hy.2.1, hy.2.2.1, le_max_right _ _,
    v.trans (min_le_right _ _)⟩

/-- An accepted intersection of two intervals that contain a point each runs from the larger
lower end to the smaller upper end. -/
theorem intersection_values {a b : Interval} {x y : ℝ} (hx : Contains a x) (hy : Contains b y)
    (h : (intersection a b).status = 0) :
    value (intersection a b).lo.toBits = max (value a.lo.toBits) (value b.lo.toBits) ∧
      value (intersection a b).hi.toBits = min (value a.hi.toBits) (value b.hi.toBits) := by
  rw [intersection_cases, ite_eq_left ⟨hx.1, hy.1⟩] at h ⊢
  obtain ⟨-, vl⟩ := fmax_value hx.2.1 hy.2.1
  obtain ⟨-, vh⟩ := fmin_value hx.2.2.1 hy.2.2.1
  by_cases hle : fmax a.lo b.lo ≤ fmin a.hi b.hi
  · rw [ite_eq_left hle]
    exact ⟨vl, vh⟩
  · rw [ite_eq_right hle] at h
    exact absurd h (by decide)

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
#print axioms hull_empty_right
#print axioms hull_left_empty
#print axioms hull_rejected
#print axioms hull_values
#print axioms encloses_hull_left
#print axioms encloses_hull_right
#print axioms intersection_sound
#print axioms intersection_empty
#print axioms intersection_accepted
#print axioms intersection_rejected
#print axioms intersection_empty_operand
#print axioms intersection_disjoint
#print axioms intersection_values
#print axioms encloses_intersection
#print axioms encloses_meet
#print axioms meet_accepted

end Library.Numerics.Interval
