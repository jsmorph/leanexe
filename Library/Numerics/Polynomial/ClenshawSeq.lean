module

public import Library.Numerics.Polynomial.Spec
public import Library.Numerics.Polynomial.Seq
public import Mathlib.Tactic

@[expose] public section

/-!
Clenshaw's recurrence over the reals.  `rstate y d m` is the state `(bₖ, bₖ₊₁)` after `m` steps of
`b ← 2 y b₁ - b₂ + d j` from `(0, 0)`, with the input `d j` at step `j`.  The state is linear in
the inputs (`rstate_add`).  For `|y| ≤ 1` the quadratic form `Q(a, b) = a² - 2 y a b + b²` of the
state stays at most `(Σ_{j<m} |d j|)²` (`rstate_Q`), since a step adds `2 d (y a - b) + d²` to it
and `(y a - b)² ≤ Q(a, b)`.  The form bounds `|y a - b|`, which is the combination that the last
step of Clenshaw's sum takes (`rstate_final`), and `|a| - |b|`, so the states grow at most
linearly in the number of steps (`rstate_bound`).  With the inputs `d j = c (n - j)`, the last state
gives the Chebyshev series: `y b₁ - b₂ + c 0 = Σ_{k ≤ n} c k Tₖ(y)` (`clenshaw_identity`).
-/

namespace Library.Numerics.Polynomial

/-- The state of Clenshaw's recurrence after `m` steps with inputs `d`. -/
noncomputable def rstate (y : ℝ) (d : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | m + 1 => (2 * y * (rstate y d m).1 - (rstate y d m).2 + d m, (rstate y d m).1)

/-- The quadratic form `a² - 2 y a b + b²`. -/
def qform (y a b : ℝ) : ℝ := a ^ 2 - 2 * y * a * b + b ^ 2

theorem rstate_add (y : ℝ) (d e : ℕ → ℝ) (m : ℕ) :
    rstate y (fun j => d j + e j) m =
      ((rstate y d m).1 + (rstate y e m).1, (rstate y d m).2 + (rstate y e m).2) := by
  induction m with
  | zero => simp [rstate]
  | succ m ih =>
    simp only [rstate, ih]
    refine Prod.ext ?_ ?_ <;> simp; ring

theorem qform_ge (y a b : ℝ) (hy : |y| ≤ 1) : (|a| - |b|) ^ 2 ≤ qform y a b := by
  unfold qform
  have h : |2 * y * a * b| ≤ 2 * |a| * |b| := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_right hy (mul_nonneg (abs_nonneg a) (abs_nonneg b))
    nlinarith [abs_nonneg a, abs_nonneg b]
  have h2 := le_abs_self (2 * y * a * b)
  have ha := sq_abs a
  have hb := sq_abs b
  have e : (|a| - |b|) ^ 2 = |a| ^ 2 - 2 * |a| * |b| + |b| ^ 2 := by ring
  rw [e, ha, hb]
  linarith

theorem qform_final (y a b : ℝ) (hy : |y| ≤ 1) : (y * a - b) ^ 2 ≤ qform y a b := by
  unfold qform
  have : y ^ 2 ≤ 1 := by
    have := sq_abs y
    nlinarith [abs_nonneg y]
  nlinarith [sq_nonneg a]

/-- The quadratic form of the state stays at most the square of the sum of the inputs'
magnitudes. -/
theorem rstate_Q (y : ℝ) (hy : |y| ≤ 1) (d : ℕ → ℝ) (m : ℕ) :
    qform y (rstate y d m).1 (rstate y d m).2 ≤ (∑ j ∈ Finset.range m, |d j|) ^ 2 := by
  induction m with
  | zero => simp [rstate, qform]
  | succ m ih =>
    set a := (rstate y d m).1
    set b := (rstate y d m).2
    set S := ∑ j ∈ Finset.range m, |d j|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hf := qform_final y a b hy
    have hyab : |y * a - b| ≤ S := by
      have := hf.trans ih
      exact abs_le_of_sq_le_sq' (by nlinarith [sq_abs (y * a - b)]) hS |> fun h => abs_le.mpr h
    have e : qform y (rstate y d (m + 1)).1 (rstate y d (m + 1)).2 =
        qform y a b + 2 * d m * (y * a - b) + d m ^ 2 := by
      simp only [rstate, qform, a, b]; ring
    rw [e, Finset.sum_range_succ]
    have h1 : 2 * d m * (y * a - b) ≤ 2 * |d m| * S := by
      have := abs_mul (d m) (y * a - b)
      have := le_abs_self (d m * (y * a - b))
      have := mul_le_mul (le_refl |d m|) hyab (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have h2 := sq_abs (d m)
    nlinarith

theorem rstate_final (y : ℝ) (hy : |y| ≤ 1) (d : ℕ → ℝ) (m : ℕ) :
    |y * (rstate y d m).1 - (rstate y d m).2| ≤ ∑ j ∈ Finset.range m, |d j| := by
  have hS : 0 ≤ ∑ j ∈ Finset.range m, |d j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := (qform_final y _ _ hy).trans (rstate_Q y hy d m)
  exact abs_le_of_sq_le_sq' h hS |> fun h => abs_le.mpr h

/-- The states grow at most linearly: both components after `m` steps are at most
`m Σ_{j<m} |d j|` in magnitude. -/
theorem rstate_bound (y : ℝ) (hy : |y| ≤ 1) (d : ℕ → ℝ) (m : ℕ) :
    |(rstate y d m).1| ≤ m * ∑ j ∈ Finset.range m, |d j| ∧
      |(rstate y d m).2| ≤ m * ∑ j ∈ Finset.range m, |d j| := by
  induction m with
  | zero => simp [rstate]
  | succ m ih =>
    have hS : 0 ≤ ∑ j ∈ Finset.range m, |d j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmono : ∑ j ∈ Finset.range m, |d j| ≤ ∑ j ∈ Finset.range (m + 1), |d j| := by
      rw [Finset.sum_range_succ]; linarith [abs_nonneg (d m)]
    have hS1 : 0 ≤ ∑ j ∈ Finset.range (m + 1), |d j| := by linarith
    have hq := (qform_ge y _ _ hy).trans (rstate_Q y hy d (m + 1))
    have hab : |(rstate y d (m + 1)).1| - |(rstate y d (m + 1)).2| ≤
        ∑ j ∈ Finset.range (m + 1), |d j| := (abs_le_of_sq_le_sq' hq hS1).2
    have h2 : (rstate y d (m + 1)).2 = (rstate y d m).1 := rfl
    have hm : (m : ℝ) * ∑ j ∈ Finset.range m, |d j| ≤
        (m : ℝ) * ∑ j ∈ Finset.range (m + 1), |d j| :=
      mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg m)
    have hb : |(rstate y d (m + 1)).2| ≤ (m : ℝ) * ∑ j ∈ Finset.range (m + 1), |d j| := by
      rw [h2]; exact ih.1.trans hm
    push_cast
    constructor
    · linarith
    · nlinarith

/-- **Clenshaw's identity.**  After `n` steps with the inputs `c n, …, c 1`, the state
`(b₁, b₂)` gives `y b₁ - b₂ + c 0 = Σ_{k ≤ n} c k Tₖ(y)`. -/
theorem clenshaw_identity (c : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    y * (rstate y (fun j => c (n - j)) n).1 - (rstate y (fun j => c (n - j)) n).2 + c 0 =
      ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval y := by
  set T : ℕ → ℝ := fun k => (Polynomial.Chebyshev.T ℝ k).eval y with hT
  have hrec : ∀ k : ℕ, T (k + 2) = 2 * y * T (k + 1) - T k := by
    intro k
    simp only [hT]
    have := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
    push_cast at this ⊢
    rw [this]
    simp [Polynomial.eval_sub, Polynomial.eval_mul]
  have hT0 : T 0 = 1 := by simp [hT]
  have hT1 : T 1 = y := by simp [hT]
  -- after `m` steps the sum of the series is the sum of its first `n - m + 1` terms plus the
  -- state against `T (n - m + 1)` and `T (n - m)`
  have key : ∀ m, m ≤ n →
      ∑ k ∈ Finset.range (n + 1), c k * T k =
        ∑ k ∈ Finset.range (n - m + 1), c k * T k +
          (rstate y (fun j => c (n - j)) m).1 * T (n - m + 1) -
          (rstate y (fun j => c (n - j)) m).2 * T (n - m) := by
    intro m hm
    induction m with
    | zero => simp [rstate]
    | succ m ih =>
      rw [ih (by omega)]
      simp only [rstate]
      have e1 : n - m + 1 = (n - (m + 1) + 1) + 1 := by omega
      have e2 : n - m = n - (m + 1) + 1 := by omega
      rw [e1, Finset.sum_range_succ, e2, hrec (n - (m + 1))]
      rw [show n - (m + 1) + 1 = n - m by omega]
      ring
  rw [key n le_rfl, Nat.sub_self, zero_add, Finset.sum_range_one, hT0, hT1]
  ring

theorem chebyshev_eval (c : Array Float) (y : ℝ) :
    (chebyshev c).eval y =
      ∑ k ∈ Finset.range c.size, coeffs c k * (Polynomial.Chebyshev.T ℝ k).eval y := by
  unfold chebyshev
  rw [Polynomial.eval_finsetSum]
  simp

/-- A sum over the inputs `c (n - j)` of the first `m` steps is at most the sum over all
coefficients. -/
theorem reflect_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {n m : ℕ} (hm : m ≤ n + 1) :
    ∑ j ∈ Finset.range m, f (n - j) ≤ ∑ i ∈ Finset.range (n + 1), f i := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hf i
  · have e : ∑ j ∈ Finset.range m, f (n - j) = ∑ j ∈ Finset.range (m - 1 + 1), f (n - (m - 1) + j) := by
      rw [show m - 1 + 1 = m by omega, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      congr 1
      omega
    rw [e]
    exact tail_le f hf (by omega)

end Library.Numerics.Polynomial
