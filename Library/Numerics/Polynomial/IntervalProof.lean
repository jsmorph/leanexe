module

public import Library.Numerics.Polynomial.HornerProof
public import Library.Numerics.Interval.ArithEncloses
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
The enclosures of `hornerI`, `hornerDerivI`, and `centered`.  Each state of the interval
recurrences encloses the corresponding partial sum of `Seq.lean` at every real point of `X`, by
`Interval.encloses_add` and `Interval.encloses_mul` at each step, so `hornerI a X` encloses `p(x)`
and the second interval of `hornerDerivI a X` encloses `p'(x)` for every `x` in `X`.  For the
centered form, an accepted result has an accepted `X` and an accepted point `c = center X`, whose
value lies in `X`; the mean value theorem gives `p(x) = p(c) + p'(ξ) (x - c)` with `ξ` between `c`
and `x`, so in `X`, and the three enclosures compose.  An accepted result of any of the three
forms has an accepted `X` and finite coefficients.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Rounding LeanExe.Dialect

/-! ### The states -/

/-- The state of `hornerI` after `k` steps over `a[0], …, a[n]`. -/
def hIstate (a : Array Float) (X : Interval) (n : ℕ) : ℕ → Interval
  | 0 => point a[n]!
  | k + 1 => add (mul X (hIstate a X n k)) (point a[n - 1 - k]!)

/-- The state of `hornerDerivI` after `k` steps over `a[0], …, a[n]`. -/
def pIstate (a : Array Float) (X : Interval) (n : ℕ) : ℕ → Interval × Interval
  | 0 => (point a[n]!, point 0.0)
  | k + 1 => (add (mul X (pIstate a X n k).1) (point a[n - 1 - k]!),
      add (mul X (pIstate a X n k).2) (pIstate a X n k).1)

theorem hornerI_eq (a : Array Float) (X : Interval) (hX : X.status = 0) (h0 : 0 < a.size)
    (h : a.size < 2 ^ 64) : hornerI a X = hIstate a X (a.size - 1) (a.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
  simp only [hornerI, hX', hne, Bool.false_eq_true, ite_false, ite_true]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1) (init := point a[a.size - 1]!)
    (f := fun i p => add (mul X p) (point a[(a.size.toUInt64 - 2 - i).toNat]!))
    (fun k s => s = hIstate a X (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [hIstate]
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

theorem hornerDerivI_eq (a : Array Float) (X : Interval) (hX : X.status = 0) (h0 : 0 < a.size)
    (h : a.size < 2 ^ 64) : hornerDerivI a X = pIstate a X (a.size - 1) (a.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
  simp only [hornerDerivI, hX', hne, Bool.false_eq_true, ite_false, ite_true]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1)
    (init := (point a[a.size - 1]!, point (0.0 : Float)))
    (f := fun i s => (add (mul X s.1) (point a[(a.size.toUInt64 - 2 - i).toNat]!),
      add (mul X s.2) s.1))
    (fun k s => s = pIstate a X (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [pIstate]
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

/-! ### Enclosures -/

theorem encloses_point (f : Float) : Encloses (point f) (value f.toBits) := fun h =>
  (point_sound h).2

theorem encloses_rejected (t : ℝ) : Encloses rejected t := fun h => absurd h (by decide)

theorem hIstate_encloses (a : Array Float) (X : Interval) (n : ℕ) {t : ℝ} (ht : Encloses X t)
    (k : ℕ) (hk : k ≤ n) : Encloses (hIstate a X n k) (hseq (coeffs a) n t k) := by
  induction k with
  | zero => rw [hseq_zero]; exact encloses_point _
  | succ k ih =>
    rw [hseq_succ _ _ _ (by omega)]
    exact encloses_add (encloses_mul ht (ih (by omega))) (encloses_point _)

theorem pIstate_encloses (a : Array Float) (X : Interval) (n : ℕ) {t : ℝ} (ht : Encloses X t)
    (k : ℕ) (hk : k ≤ n) :
    Encloses (pIstate a X n k).1 (hseq (coeffs a) n t k) ∧
      Encloses (pIstate a X n k).2 (dseq (coeffs a) n t k) := by
  induction k with
  | zero =>
    refine ⟨by rw [hseq_zero]; exact encloses_point _, ?_⟩
    rw [dseq_zero, ← v_zero]
    exact encloses_point _
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [hseq_succ _ _ _ (by omega), dseq_succ _ _ _ (by omega)]
    exact ⟨encloses_add (encloses_mul ht h1) (encloses_point _),
      encloses_add (encloses_mul ht h2) h1⟩

theorem point_zero_encloses : Encloses (point 0.0) 0 := by
  rw [← v_zero]; exact encloses_point _

/-- **Horner's rule in interval arithmetic.**  `hornerI a X` encloses `p(x)` for every `x` that
`X` encloses. -/
theorem hornerI_encloses (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64) {t : ℝ}
    (ht : Encloses X t) : Encloses (hornerI a X) ((poly a).eval t) := by
  by_cases hX : X.status = 0
  · rcases Nat.eq_zero_or_pos a.size with h0 | h0
    · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
      have hp : poly a = 0 := by simp [poly, h0]
      have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
      simp only [hornerI, hX', hz, beq_self_eq_true, ite_true, hp, Polynomial.eval_zero]
      exact point_zero_encloses
    · rw [hornerI_eq a X hX h0 hs, ← hseq_poly a h0]
      exact hIstate_encloses a X _ ht _ le_rfl
  · have hX' : (X.status == 0) = false := by simpa using hX
    simp only [hornerI, hX', Bool.false_eq_true, ite_false]
    exact encloses_rejected _

/-- **The paired recurrence in interval arithmetic.**  The second interval of
`hornerDerivI a X` encloses `p'(x)` for every `x` that `X` encloses. -/
theorem hornerDerivI_encloses (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64) {t : ℝ}
    (ht : Encloses X t) :
    Encloses (hornerDerivI a X).1 ((poly a).eval t) ∧
      Encloses (hornerDerivI a X).2 ((poly a).derivative.eval t) := by
  by_cases hX : X.status = 0
  · rcases Nat.eq_zero_or_pos a.size with h0 | h0
    · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
      have hp : poly a = 0 := by simp [poly, h0]
      have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
      simp only [hornerDerivI, hX', hz, beq_self_eq_true, ite_true, hp, Polynomial.eval_zero,
        Polynomial.derivative_zero]
      exact ⟨point_zero_encloses, point_zero_encloses⟩
    · rw [hornerDerivI_eq a X hX h0 hs, ← hseq_poly a h0, ← dseq_poly a h0]
      exact pIstate_encloses a X _ ht _ le_rfl
  · have hX' : (X.status == 0) = false := by simpa using hX
    simp only [hornerDerivI, hX', Bool.false_eq_true, ite_false]
    exact ⟨encloses_rejected _, encloses_rejected _⟩

/-! ### Acceptance -/

theorem hIstate_accepted (a : Array Float) (X : Interval) {n : ℕ} (k : ℕ)
    (hk : k ≤ n) (h : (hIstate a X n k).status = 0) :
    ∀ i, n - k ≤ i → i ≤ n → Finite a[i]!.toBits := by
  induction k with
  | zero =>
    intro i h1 h2
    rw [show i = n by omega]
    exact (point_sound h).1
  | succ k ih =>
    obtain ⟨hm, hp, -⟩ := add_sound h
    obtain ⟨-, hr, -⟩ := mul_sound hm
    intro i h1 h2
    by_cases hi : i = n - 1 - k
    · rw [hi]; exact (point_sound hp).1
    · exact ih (by omega) hr i (by omega) h2

/-- An accepted `hornerI a X` has an accepted `X` and finite coefficients. -/
theorem hornerI_accepted (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (h : (hornerI a X).status = 0) : X.status = 0 ∧ ∀ i < a.size, Finite a[i]!.toBits := by
  by_cases hX : X.status = 0
  · refine ⟨hX, fun i hi => ?_⟩
    have h0 : 0 < a.size := by omega
    rw [hornerI_eq a X hX h0 hs] at h
    exact hIstate_accepted a X _ le_rfl h i (by omega) (by omega)
  · have hX' : (X.status == 0) = false := by simpa using hX
    simp only [hornerI, hX', Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

theorem pIstate_fst (a : Array Float) (X : Interval) (n k : ℕ) :
    (pIstate a X n k).1 = hIstate a X n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pIstate, hIstate, ih]

/-- An accepted value interval of `hornerDerivI a X` has an accepted `X` and finite coefficients,
and an accepted derivative interval has an accepted `X` and finite coefficients `a[1], …, a[n]`,
the coefficients on which the derivative depends. -/
theorem hornerDerivI_accepted (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64) :
    ((hornerDerivI a X).1.status = 0 → X.status = 0 ∧ ∀ i < a.size, Finite a[i]!.toBits) ∧
      ((hornerDerivI a X).2.status = 0 →
        X.status = 0 ∧ ∀ i, 1 ≤ i → i < a.size → Finite a[i]!.toBits) := by
  by_cases hX : X.status = 0
  · rcases Nat.eq_zero_or_pos a.size with h0 | h0
    · exact ⟨fun _ => ⟨hX, fun i hi => by omega⟩, fun _ => ⟨hX, fun i _ hi => by omega⟩⟩
    rw [hornerDerivI_eq a X hX h0 hs]
    refine ⟨fun h => ⟨hX, fun i hi => ?_⟩, fun h => ⟨hX, fun i h1 hi => ?_⟩⟩
    · rw [pIstate_fst] at h
      exact hIstate_accepted a X _ le_rfl h i (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos (a.size - 1) with hn | hn
      · omega
      obtain ⟨k, hk⟩ : ∃ k, a.size - 1 = k + 1 := ⟨a.size - 2, by omega⟩
      rw [hk] at h
      simp only [pIstate] at h
      obtain ⟨-, hp, -⟩ := add_sound h
      rw [pIstate_fst] at hp
      exact hIstate_accepted a X k (by omega) hp i (by omega) (by omega)
  · have hX' : (X.status == 0) = false := by simpa using hX
    simp only [hornerDerivI, hX', Bool.false_eq_true, ite_false]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ### The centered form -/

/-- An accepted point at the center of an interval with finite ordered endpoints lies between
them. -/
theorem center_mem {X : Interval} (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (hle : value X.lo.toBits ≤ value X.hi.toBits) (hc : Finite (center X).toBits) :
    value X.lo.toBits ≤ value (center X).toBits ∧ value (center X).toBits ≤ value X.hi.toBits := by
  unfold center at hc ⊢
  set m := 0.5 * X.lo + 0.5 * X.hi
  unfold fmin fmax at hc ⊢
  by_cases h1 : X.lo ≤ m
  · simp only [h1, ite_true] at hc ⊢
    by_cases h2 : m ≤ X.hi
    · simp only [h2, ite_true] at hc ⊢
      exact ⟨(le_iff_value hlo hc).mp h1, (le_iff_value hc hhi).mp h2⟩
    · simp only [h2, ite_false]
      exact ⟨hle, le_rfl⟩
  · simp only [h1, ite_false] at hc ⊢
    by_cases h2 : X.lo ≤ X.hi
    · simp only [h2, ite_true]
      exact ⟨le_rfl, hle⟩
    · simp only [h2, ite_false]
      exact ⟨hle, le_rfl⟩

/-- The mean value theorem for a polynomial: `p(x) = p(c) + p'(ξ) (x - c)` for some `ξ` between
`c` and `x`. -/
theorem poly_mvt (p : Polynomial ℝ) (c x : ℝ) :
    ∃ ξ, min c x ≤ ξ ∧ ξ ≤ max c x ∧ p.eval x = p.eval c + p.derivative.eval ξ * (x - c) := by
  rcases lt_trichotomy c x with h | h | h
  · obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope (fun s => p.eval s) h
      p.continuous.continuousOn p.differentiable.differentiableOn
    rw [Polynomial.deriv] at he
    refine ⟨ξ, by rw [min_eq_left h.le]; exact hξ.1.le, by rw [max_eq_right h.le]; exact hξ.2.le, ?_⟩
    rw [he]
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  · subst h
    exact ⟨c, min_le_left _ _, le_max_left _ _, by ring⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope (fun s => p.eval s) h
      p.continuous.continuousOn p.differentiable.differentiableOn
    rw [Polynomial.deriv] at he
    refine ⟨ξ, by rw [min_eq_right h.le]; exact hξ.1.le, by rw [max_eq_left h.le]; exact hξ.2.le, ?_⟩
    rw [he]
    field_simp [sub_ne_zero.mpr h.ne]
    ring

/-- **The centered form.**  `centered a X` encloses `p(x)` for every `x` that `X` encloses. -/
theorem centered_encloses (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64) {t : ℝ}
    (ht : Encloses X t) : Encloses (centered a X) ((poly a).eval t) := by
  intro h
  unfold centered at h ⊢
  set C := point (center X)
  obtain ⟨hP, hM, -⟩ := add_sound h
  obtain ⟨hD, hS, -⟩ := mul_sound hM
  obtain ⟨hX, hC, -⟩ := sub_sound hS
  have hXt := ht hX
  obtain ⟨hcf, -⟩ := point_sound hC
  obtain ⟨-, hlo, hhi, h1, h2⟩ := hXt
  obtain ⟨hc1, hc2⟩ := center_mem hlo hhi (h1.trans h2) hcf
  set c := value (center X).toBits
  obtain ⟨ξ, hξ1, hξ2, he⟩ := poly_mvt (poly a) c t
  have hξ : Encloses X ξ := fun _ =>
    ⟨hX, hlo, hhi, le_trans (le_min hc1 h1) hξ1, le_trans hξ2 (max_le hc2 h2)⟩
  rw [he]
  exact encloses_add (hornerI_encloses a C hs (encloses_point _))
    (encloses_mul (hornerDerivI_encloses a X hs hξ).2 (encloses_sub ht (encloses_point _))) h

/-- An accepted `centered a X` has an accepted `X` and finite coefficients. -/
theorem centered_accepted (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (h : (centered a X).status = 0) : X.status = 0 ∧ ∀ i < a.size, Finite a[i]!.toBits := by
  unfold centered at h
  obtain ⟨hP, hM, -⟩ := add_sound h
  obtain ⟨-, hS, -⟩ := mul_sound hM
  obtain ⟨hX, -, -⟩ := sub_sound hS
  exact ⟨hX, (hornerI_accepted a _ hs hP).2⟩

end Library.Numerics.Polynomial
