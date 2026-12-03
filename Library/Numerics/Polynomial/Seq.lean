module

public import Library.Numerics.Polynomial.Spec
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
Horner's recurrences over the reals.  For coefficients `c 0, …, c n`, `hseq c n y k` is the value
after `k` steps of `p ← y p + c (n - 1 - k)` from `p = c n`, the sum `Σ_{j ≤ k} c (n - k + j) y^j`,
and `dseq c n y k` is the derivative of that sum in `y`, which the paired recurrence
`d ← y d + p` computes.  At `k = n` they are the polynomial `Σ c i y^i` and its derivative
(`hseq_poly`, `dseq_poly`).  With the magnitudes of the coefficients at `|y|` they bound the
magnitudes of the partial sums (`abs_hseq_le`, `abs_dseq_le`) and are bounded by sums over all
coefficients with `max 1 |y|` in place of `|y|` (`hseq_le_wsum`, `dseq_le_wsum`).
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value)

/-- The partial sum after `k` steps of Horner's rule over `c 0, …, c n`. -/
noncomputable def hseq (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), c (n - k + j) * y ^ j

/-- The derivative in `y` of `hseq c n y k`. -/
noncomputable def dseq (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (j : ℝ) * c (n - k + j) * y ^ (j - 1)

theorem hseq_zero (c : ℕ → ℝ) (n : ℕ) (y : ℝ) : hseq c n y 0 = c n := by
  simp [hseq]

theorem dseq_zero (c : ℕ → ℝ) (n : ℕ) (y : ℝ) : dseq c n y 0 = 0 := by
  simp [dseq]

theorem hseq_succ (c : ℕ → ℝ) (n : ℕ) (y : ℝ) {k : ℕ} (hk : k < n) :
    hseq c n y (k + 1) = y * hseq c n y k + c (n - 1 - k) := by
  unfold hseq
  rw [Finset.sum_range_succ', Finset.mul_sum, show n - (k + 1) + 0 = n - 1 - k by omega]
  simp only [pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n - (k + 1) + (j + 1) = n - k + j by omega, pow_succ]
  ring

theorem dseq_succ (c : ℕ → ℝ) (n : ℕ) (y : ℝ) {k : ℕ} (hk : k < n) :
    dseq c n y (k + 1) = y * dseq c n y k + hseq c n y k := by
  unfold dseq hseq
  rw [Finset.sum_range_succ', Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n - (k + 1) + (j + 1) = n - k + j by omega, show j + 1 - 1 = j by omega]
  cases j with
  | zero => simp
  | succ m =>
    rw [show m + 1 - 1 = m by omega, pow_succ]
    push_cast
    ring

theorem hseq_full (c : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    hseq c n y n = ∑ i ∈ Finset.range (n + 1), c i * y ^ i := by
  unfold hseq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.sub_self, zero_add]

theorem dseq_full (c : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    dseq c n y n = ∑ i ∈ Finset.range (n + 1), (i : ℝ) * c i * y ^ (i - 1) := by
  unfold dseq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.sub_self, zero_add]

/-- The coefficient values of an array. -/
noncomputable abbrev coeffs (a : Array Float) : ℕ → ℝ := fun i => value a[i]!.toBits

theorem poly_eval (a : Array Float) (y : ℝ) :
    (poly a).eval y = ∑ i ∈ Finset.range a.size, coeffs a i * y ^ i := by
  unfold poly
  rw [Polynomial.eval_finsetSum]
  simp

theorem poly_derivative_eval (a : Array Float) (y : ℝ) :
    (poly a).derivative.eval y =
      ∑ i ∈ Finset.range a.size, (i : ℝ) * coeffs a i * y ^ (i - 1) := by
  unfold poly
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem hseq_poly (a : Array Float) (h : 0 < a.size) (y : ℝ) :
    hseq (coeffs a) (a.size - 1) y (a.size - 1) = (poly a).eval y := by
  rw [hseq_full, poly_eval, Nat.sub_add_cancel h]

theorem dseq_poly (a : Array Float) (h : 0 < a.size) (y : ℝ) :
    dseq (coeffs a) (a.size - 1) y (a.size - 1) = (poly a).derivative.eval y := by
  rw [dseq_full, poly_derivative_eval, Nat.sub_add_cancel h]

theorem hseq_abs (a : Array Float) (h : 0 < a.size) (y : ℝ) :
    hseq (fun i => |coeffs a i|) (a.size - 1) |y| (a.size - 1) = absSum a y := by
  rw [hseq_full, Nat.sub_add_cancel h]
  rfl

theorem dseq_abs (a : Array Float) (h : 0 < a.size) (y : ℝ) :
    dseq (fun i => |coeffs a i|) (a.size - 1) |y| (a.size - 1) = absDerivSum a y := by
  rw [dseq_full, Nat.sub_add_cancel h]
  rfl

/-! ### Magnitudes -/

theorem hseq_nonneg (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) :
    0 ≤ hseq (fun i => |c i|) n |y| k :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem dseq_nonneg (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) :
    0 ≤ dseq (fun i => |c i|) n |y| k :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem abs_hseq_le (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) :
    |hseq c n y k| ≤ hseq (fun i => |c i|) n |y| k := by
  unfold hseq
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_pow]

theorem abs_dseq_le (c : ℕ → ℝ) (n : ℕ) (y : ℝ) (k : ℕ) :
    |dseq c n y k| ≤ dseq (fun i => |c i|) n |y| k := by
  unfold dseq
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]

/-- A sum over the indices from `n - k` to `n` is at most the sum over all indices up to `n`. -/
theorem tail_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), f (n - k + j) ≤ ∑ i ∈ Finset.range (n + 1), f i := by
  have e : ∑ j ∈ Finset.range (k + 1), f (n - k + j) = ∑ i ∈ Finset.Ico (n - k) (n + 1), f i := by
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (n - k) = k + 1 by omega]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hf i
  intro i hi
  simp only [Finset.mem_Ico] at hi
  simp only [Finset.mem_range]
  omega

theorem hseq_le_wsum (c : ℕ → ℝ) (n : ℕ) (y : ℝ) {k : ℕ} (hk : k ≤ n) :
    hseq (fun i => |c i|) n |y| k ≤ ∑ i ∈ Finset.range (n + 1), |c i| * max 1 |y| ^ i := by
  unfold hseq
  have hw : 1 ≤ max 1 |y| := le_max_left _ _
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (tail_le (fun i => |c i| * max 1 |y| ^ i) (fun i => by positivity) hk)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |y| ^ j ≤ max 1 |y| ^ j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) j
    _ ≤ max 1 |y| ^ (n - k + j) := pow_le_pow_right₀ hw (by omega)

theorem dseq_le_wsum (c : ℕ → ℝ) (n : ℕ) (y : ℝ) {k : ℕ} (hk : k ≤ n) :
    dseq (fun i => |c i|) n |y| k ≤
      ∑ i ∈ Finset.range (n + 1), (i : ℝ) * |c i| * max 1 |y| ^ i := by
  unfold dseq
  have hw : 1 ≤ max 1 |y| := le_max_left _ _
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (tail_le (fun i => (i : ℝ) * |c i| * max 1 |y| ^ i) (fun i => by positivity) hk)
  have h1 : (j : ℝ) ≤ ((n - k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ n - k + j)
  have h2 : |y| ^ (j - 1) ≤ max 1 |y| ^ (n - k + j) :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ hw (by omega))
  have h3 : 0 ≤ |c (n - k + j)| := abs_nonneg _
  calc (j : ℝ) * |c (n - k + j)| * |y| ^ (j - 1)
      ≤ ((n - k + j : ℕ) : ℝ) * |c (n - k + j)| * max 1 |y| ^ (n - k + j) := by
        gcongr
    _ = _ := rfl

end Library.Numerics.Polynomial
