module

public import Library.Numerics.Interval.Elementary.Program
public import Library.Numerics.Interval.Proof
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

/-!
Real bounds from a word within `n` steps of the nearest-even reference of `y`: a finite word more
than `n` positions above it is at least `y`, and one more than `n` positions below it is at most
`y`.  `outward3` and `outward4` move a word three and four steps, which bounds `y` for a word
within two and three steps, and `increasing4_sound` is `increasing_sound` for values within three
steps.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps)
open LeanExe.ProofKit.F64Adjacent (nextUp nextDown)
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem upper_of_steps {n : ℕ} {y : ℝ} {w u : UInt64} (h : WithinSteps n y w) (hu : Finite u)
    (hp : position w + n < position u) : y ≤ value u :=
  Steps.upper_of_position y u hu (by have := abs_le.mp h.2; omega)

theorem lower_of_steps {n : ℕ} {y : ℝ} {w u : UInt64} (h : WithinSteps n y w) (hu : Finite u)
    (hp : position u + n < position w) : value u ≤ y :=
  Steps.lower_of_position y u hu (by have := abs_le.mp h.2; omega)

/-- The position of the neighbor of a finite word. -/
theorem position_neighbor (up : Bool) {w : UInt64} (hw : Finite w) :
    position (F64Outward.neighbor up w) = position w + if up then 1 else -1 := by
  cases up
  · show position (nextDown w) = _
    rw [Steps.position_nextDown w hw]
    simp only [Bool.false_eq_true, ite_false]
    omega
  · show position (nextUp w) = _
    rw [Steps.position_nextUp w hw]
    simp only [ite_true]

theorem outward3_bits {up : Bool} {w : Float} (h : (outward3 up w).status = 0) :
    Finite w.toBits ∧ Finite (F64Outward.neighbor up w.toBits) ∧
      Finite (F64Outward.neighbor up (F64Outward.neighbor up w.toBits)) ∧
      Finite (F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up w.toBits))) ∧
      (outward3 up w).value.toBits =
        F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up w.toBits)) := by
  unfold outward3 at h ⊢
  by_cases he : ((outward2 up w).status == 0) = true
  · simp only [he, ite_true] at h ⊢
    obtain ⟨f1, f2, f3, hv⟩ := outward2_bits (beq_iff_eq.mp he)
    obtain ⟨-, f4, hv2⟩ := endpoint_bits h
    rw [hv] at f4 hv2
    exact ⟨f1, f2, f3, f4, hv2⟩
  · simp only [he, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

theorem outward4_bits {up : Bool} {w : Float} (h : (outward4 up w).status = 0) :
    Finite w.toBits ∧ Finite (F64Outward.neighbor up w.toBits) ∧
      Finite (F64Outward.neighbor up (F64Outward.neighbor up w.toBits)) ∧
      Finite (F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up w.toBits))) ∧
      Finite (F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up
        (F64Outward.neighbor up w.toBits)))) ∧
      (outward4 up w).value.toBits = F64Outward.neighbor up (F64Outward.neighbor up
        (F64Outward.neighbor up (F64Outward.neighbor up w.toBits))) := by
  unfold outward4 at h ⊢
  by_cases he : ((outward2 up w).status == 0) = true
  · simp only [he, ite_true] at h ⊢
    obtain ⟨f1, f2, f3, hv⟩ := outward2_bits (beq_iff_eq.mp he)
    obtain ⟨-, f4, f5, hv2⟩ := outward2_bits h
    rw [hv] at f4 f5 hv2
    exact ⟨f1, f2, f3, f4, f5, hv2⟩
  · simp only [he, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

/-- Three steps above a word within two steps of the reference of `y`. -/
theorem outward3_upper {w : Float} {y : ℝ} (hw : WithinSteps 2 y w.toBits)
    (h : (outward3 true w).status = 0) :
    Finite (outward3 true w).value.toBits ∧ y ≤ value (outward3 true w).value.toBits := by
  obtain ⟨f1, f2, f3, f4, hv⟩ := outward3_bits h
  rw [hv]
  refine ⟨f4, upper_of_steps hw f4 ?_⟩
  rw [position_neighbor true f3, position_neighbor true f2, position_neighbor true f1]
  simp only [ite_true]
  push_cast
  omega

/-- Three steps below a word within two steps of the reference of `y`. -/
theorem outward3_lower {w : Float} {y : ℝ} (hw : WithinSteps 2 y w.toBits)
    (h : (outward3 false w).status = 0) :
    Finite (outward3 false w).value.toBits ∧ value (outward3 false w).value.toBits ≤ y := by
  obtain ⟨f1, f2, f3, f4, hv⟩ := outward3_bits h
  rw [hv]
  refine ⟨f4, lower_of_steps hw f4 ?_⟩
  rw [position_neighbor false f3, position_neighbor false f2, position_neighbor false f1]
  simp only [Bool.false_eq_true, ite_false]
  push_cast
  omega

/-- Four steps above a word within three steps of the reference of `y`. -/
theorem outward4_upper {w : Float} {y : ℝ} (hw : WithinSteps 3 y w.toBits)
    (h : (outward4 true w).status = 0) :
    Finite (outward4 true w).value.toBits ∧ y ≤ value (outward4 true w).value.toBits := by
  obtain ⟨f1, f2, f3, f4, f5, hv⟩ := outward4_bits h
  rw [hv]
  refine ⟨f5, upper_of_steps hw f5 ?_⟩
  rw [position_neighbor true f4, position_neighbor true f3, position_neighbor true f2,
    position_neighbor true f1]
  simp only [ite_true]
  push_cast
  omega

/-- Four steps below a word within three steps of the reference of `y`. -/
theorem outward4_lower {w : Float} {y : ℝ} (hw : WithinSteps 3 y w.toBits)
    (h : (outward4 false w).status = 0) :
    Finite (outward4 false w).value.toBits ∧ value (outward4 false w).value.toBits ≤ y := by
  obtain ⟨f1, f2, f3, f4, f5, hv⟩ := outward4_bits h
  rw [hv]
  refine ⟨f5, lower_of_steps hw f5 ?_⟩
  rw [position_neighbor false f4, position_neighbor false f3, position_neighbor false f2,
    position_neighbor false f1]
  simp only [Bool.false_eq_true, ite_false]
  push_cast
  omega

theorem increasing_status {a : Interval} {flo fhi : Float}
    (h : (increasing a flo fhi).status = 0) : a.status = 0 := by
  unfold increasing at h
  exact beq_iff_eq.mp (join_accepted h).1

theorem decreasing_status {a : Interval} {flo fhi : Float}
    (h : (decreasing a flo fhi).status = 0) : a.status = 0 := by
  unfold decreasing at h
  exact beq_iff_eq.mp (join_accepted h).1

theorem increasing4_status {a : Interval} {flo fhi : Float}
    (h : (increasing4 a flo fhi).status = 0) : a.status = 0 := by
  unfold increasing4 at h
  exact beq_iff_eq.mp (join_accepted h).1

theorem neg_one_value : Finite (-1.0 : Float).toBits ∧ value (-1.0 : Float).toBits = -1 := by
  obtain ⟨f, v⟩ := neg_value one_value.1
  exact ⟨f, by rw [v, one_value.2]⟩

theorem nonneg_iff_value {u : Float} (f : Finite u.toBits) : 0 ≤ u ↔ 0 ≤ value u.toBits := by
  rw [le_iff_value zero_value.1 f, zero_value.2]

theorem pos_iff_value {u : Float} (f : Finite u.toBits) : 0 < u ↔ 0 < value u.toBits := by
  rw [lt_iff_value zero_value.1 f, zero_value.2]

theorem neg_iff_value {u : Float} (f : Finite u.toBits) : u < 0 ↔ value u.toBits < 0 := by
  rw [lt_iff_value f zero_value.1, zero_value.2]

theorem encloses_sq_abs {a : Interval} {x : ℝ} (ha : Encloses a x) : Encloses (sq a) (x * x) := by
  have h := encloses_mul (encloses_abs ha) (encloses_abs ha)
  rwa [abs_mul_abs_self] at h

theorem pos_of_lo {a : Interval} (hp : 0 < a.lo) (f : Finite a.lo.toBits) :
    0 < value a.lo.toBits := by
  rw [← zero_value.2]; exact (lt_iff_value zero_value.1 f).mp hp

/-- The image of an interval under a function that is increasing on it, from computed values
within three steps of the nearest-even rounding of the function at the two ends. -/
theorem increasing4_sound {a : Interval} {flo fhi : Float} {f : ℝ → ℝ}
    (h : (increasing4 a flo fhi).status = 0)
    (hf : MonotoneOn f (Set.Icc (value a.lo.toBits) (value a.hi.toBits)))
    (hlo : Finite a.lo.toBits → WithinSteps 3 (f (value a.lo.toBits)) flo.toBits)
    (hhi : Finite a.hi.toBits → WithinSteps 3 (f (value a.hi.toBits)) fhi.toBits) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (increasing4 a flo fhi) (f x) := by
  unfold increasing4 at h ⊢
  obtain ⟨hok, hl, hh, he⟩ := join_accepted h
  refine ⟨beq_iff_eq.mp hok, fun x hx => ?_⟩
  obtain ⟨-, f1, f2, hx1, hx2⟩ := hx
  obtain ⟨fl, bl⟩ := outward4_lower (hlo f1) hl
  obtain ⟨fh, bh⟩ := outward4_upper (hhi f2) hh
  have hle := hx1.trans hx2
  rw [he]
  exact ⟨rfl, fl, fh, bl.trans (hf ⟨le_rfl, hle⟩ ⟨hx1, hx2⟩ hx1),
    (hf ⟨hx1, hx2⟩ ⟨hle, le_rfl⟩ hx2).trans bh⟩

end Library.Numerics.Interval
