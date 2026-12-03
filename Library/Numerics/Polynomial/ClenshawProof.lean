module

public import Library.Numerics.Polynomial.ClenshawSeq
public import Library.Numerics.Polynomial.HornerProof

@[expose] public section

/-!
The rounding error of `clenshaw`.  `cstate c t n m` is the state `(b̂ₖ, b̂ₖ₊₁)` after `m` steps,
with `t = x + x`.  The values of the computed states are the exact recurrence with the inputs
`c (n - j) + ε j` (`cstate_values`), where `ε j` is the rounding error of step `j` against the
exact step on the computed operands, so the difference of the computed and the exact state is the
recurrence with the inputs `ε j`, and its last combination `y e₁ - e₂` is at most `Σ |ε j|`
(`rstate_final`).  `tmsa_step` bounds each `ε j` by the computed operands, which gives the bound
by the computed states (`clenshaw_error_states`).  `clenshaw_error` then bounds the computed
states by `m (C + E)`, with `C = Σ |cₖ|` and `E` the sum of the errors so far, and closes the
circle with a fixed point `E*` of the bound on `E`: for `n ≤ 2^20` the error is at most
`(6 n² + 3) u Σ |cₖ| + 2 (n + 1) η`.  `clenshaw_finite` states that the result is finite for
finite inputs with `(n + 1) Σ |cₖ| ≤ 2^1020`.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Rounding LeanExe.Dialect

set_option exponentiation.threshold 4096

/-! ### One step -/

/-- `t * p - q + b` is an infinity or a NaN when one of its operands is. -/
theorem tmsa_nonfinite {t p q b : Float}
    (h : ¬Finite t.toBits ∨ ¬Finite p.toBits ∨ ¬Finite q.toBits ∨ ¬Finite b.toBits) :
    ¬Finite (t * p - q + b).toBits := by
  rcases h with h | h | h | h
  · exact fadd_nonfinite (Or.inl (fsub_nonfinite (Or.inl (fmul_nonfinite (Or.inl h)))))
  · exact fadd_nonfinite (Or.inl (fsub_nonfinite (Or.inl (fmul_nonfinite (Or.inr h)))))
  · exact fadd_nonfinite (Or.inl (fsub_nonfinite (Or.inr h)))
  · exact fadd_nonfinite (Or.inr h)

/-- The error of `t * p - q + b` against `Y p - q + b`, for a `t` within `θ |Y|` of `Y`, when the
result is finite. -/
theorem tmsa_step {t p q b : Float} {Y θ : ℝ}
    (ht : Finite t.toBits) (hp : Finite p.toBits) (hq : Finite q.toBits) (hb : Finite b.toBits)
    (htY : |v t - Y| ≤ θ * |Y|) (hs : Finite (t * p - q + b).toBits) :
    |v (t * p - q + b) - (Y * v p - v q + v b)| ≤
      ((1 + u) ^ 3 * (1 + θ) - 1) * (|Y| * |v p|) + ((1 + u) ^ 2 - 1) * |v q| + u * |v b| +
        (1 + u) ^ 2 * η := by
  have hd : Finite (t * p - q).toBits := by
    by_contra h; exact fadd_nonfinite (Or.inl h) hs
  have hm : Finite (t * p).toBits := by
    by_contra h; exact fsub_nonfinite (Or.inl h) hd
  have e1 := fmul_rel ht hp hm
  have e2 := fsub_rel hm hq hd
  have e3 := fadd_rel hd hb hs
  have hu := u_nonneg
  have hη := η_nonneg
  have hY := abs_nonneg Y
  have hP := abs_nonneg (v p)
  have hτ : |v t| ≤ (1 + θ) * |Y| := by
    have := abs_sub_abs_le_abs_sub (v t) Y; linarith
  have hmY : |v (t * p) - Y * v p| ≤ ((1 + u) * (1 + θ) - 1) * (|Y| * |v p|) + η := by
    have h1 : |v t * v p - Y * v p| ≤ θ * (|Y| * |v p|) := by
      rw [← sub_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right htY hP
    have h2 : u * |v t * v p| ≤ u * ((1 + θ) * |Y| * |v p|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hP) hu
    calc |v (t * p) - Y * v p| ≤ |v (t * p) - v t * v p| + |v t * v p - Y * v p| :=
          abs_sub_le _ _ _
      _ ≤ (u * |v t * v p| + η) + θ * (|Y| * |v p|) := add_le_add e1 h1
      _ ≤ (u * ((1 + θ) * |Y| * |v p|) + η) + θ * (|Y| * |v p|) := by linarith
      _ = ((1 + u) * (1 + θ) - 1) * (|Y| * |v p|) + η := by ring
  have hmabs : |v (t * p)| ≤ (1 + u) * (1 + θ) * (|Y| * |v p|) + η := by
    have := abs_sub_abs_le_abs_sub (v (t * p)) (Y * v p)
    rw [abs_mul Y] at this
    linarith
  have hdabs : |v (t * p - q)| ≤ (1 + u) * (|v (t * p)| + |v q|) := by
    have := abs_sub_abs_le_abs_sub (v (t * p - q)) (v (t * p) - v q)
    have h4 := abs_sub (v (t * p)) (v q)
    have := mul_le_mul_of_nonneg_left h4 hu
    linarith
  have hsplit : |v (t * p - q + b) - (Y * v p - v q + v b)| ≤
      |v (t * p - q + b) - (v (t * p - q) + v b)| + |v (t * p - q) - (v (t * p) - v q)| +
        |v (t * p) - Y * v p| := by
    have := abs_add_three (v (t * p - q + b) - (v (t * p - q) + v b))
      (v (t * p - q) - (v (t * p) - v q)) (v (t * p) - Y * v p)
    calc _ = |(v (t * p - q + b) - (v (t * p - q) + v b)) + (v (t * p - q) - (v (t * p) - v q)) +
          (v (t * p) - Y * v p)| := by ring_nf
      _ ≤ _ := this
  have h3 : |v (t * p - q) + v b| ≤ |v (t * p - q)| + |v b| := abs_add_le _ _
  have h4 : |v (t * p) - v q| ≤ |v (t * p)| + |v q| := abs_sub _ _
  have k1 := mul_le_mul_of_nonneg_left h3 hu
  have k2 := mul_le_mul_of_nonneg_left h4 hu
  have k3 := mul_le_mul_of_nonneg_left hdabs hu
  have k4 : (u * (1 + u) + u) * |v (t * p)| ≤
      (u * (1 + u) + u) * ((1 + u) * (1 + θ) * (|Y| * |v p|) + η) :=
    mul_le_mul_of_nonneg_left hmabs (by positivity)
  have e : ((1 + u) ^ 3 * (1 + θ) - 1) * (|Y| * |v p|) + ((1 + u) ^ 2 - 1) * |v q| +
      u * |v b| + (1 + u) ^ 2 * η =
      (u * (1 + u) + u) * ((1 + u) * (1 + θ) * (|Y| * |v p|) + η) + (u * (1 + u) + u) * |v q| +
        u * |v b| + (((1 + u) * (1 + θ) - 1) * (|Y| * |v p|) + η) := by ring
  rw [e]
  nlinarith

/-- `t * p - q + b` is finite when the bounds of `tmsa_step` stay below the overflow threshold. -/
theorem tmsa_finite {t p q b : Float} {Y θ : ℝ}
    (ht : Finite t.toBits) (hp : Finite p.toBits) (hq : Finite q.toBits) (hb : Finite b.toBits)
    (htY : |v t - Y| ≤ θ * |Y|) (hθ : 0 ≤ θ)
    (hT : (1 + u) ^ 3 * (1 + θ) * (|Y| * |v p|) + (1 + u) ^ 2 * |v q| + (1 + u) * |v b| +
      (1 + u) ^ 2 * η < 2 ^ 1024 - 2 ^ 970) :
    Finite (t * p - q + b).toBits := by
  have hu := u_nonneg
  have hη := η_nonneg
  have hY := abs_nonneg Y
  have hP := abs_nonneg (v p)
  have hQ := abs_nonneg (v q)
  have hB := abs_nonneg (v b)
  have hτ : |v t| ≤ (1 + θ) * |Y| := by
    have := abs_sub_abs_le_abs_sub (v t) Y; linarith
  have hYP : 0 ≤ |Y| * |v p| := by positivity
  have hp1 : 1 ≤ (1 + u) := by linarith
  have hp3 : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ hp1
  have hp2 : (1 + u) ≤ (1 + u) ^ 2 := le_self_pow₀ hp1 (by norm_num)
  have hp32 : (1 + u) ^ 2 ≤ (1 + u) ^ 3 := pow_le_pow_right₀ hp1 (by norm_num)
  have htp : |v t * v p| ≤ (1 + θ) * (|Y| * |v p|) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hτ hP
  have hθY : 0 ≤ (1 + θ) * (|Y| * |v p|) := by positivity
  have hm : Finite (t * p).toBits := by
    refine fmul_finite ht hp (lt_of_le_of_lt htp (lt_of_le_of_lt ?_ hT))
    have : (1 + θ) * (|Y| * |v p|) ≤ (1 + u) ^ 3 * (1 + θ) * (|Y| * |v p|) := by
      have := mul_le_mul_of_nonneg_right hp3 hθY; linarith
    nlinarith
  have e1 := fmul_rel ht hp hm
  have hmabs : |v (t * p)| ≤ (1 + u) * (1 + θ) * (|Y| * |v p|) + η := by
    have := abs_sub_abs_le_abs_sub (v (t * p)) (v t * v p)
    have := mul_le_mul_of_nonneg_left htp hu
    nlinarith
  have hd : Finite (t * p - q).toBits := by
    refine fsub_finite hm hq (lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt ?_ hT))
    have a1 : (1 + u) * (1 + θ) * (|Y| * |v p|) ≤ (1 + u) ^ 3 * (1 + θ) * (|Y| * |v p|) := by
      have := mul_le_mul_of_nonneg_right ((show (1 + u) ≤ (1 + u) ^ 3 from
        le_self_pow₀ hp1 (by norm_num))) hθY
      nlinarith
    have a2 : |v q| ≤ (1 + u) ^ 2 * |v q| := by nlinarith
    have a3 : η ≤ (1 + u) ^ 2 * η := by nlinarith
    nlinarith
  have e2 := fsub_rel hm hq hd
  have hdabs : |v (t * p - q)| ≤ (1 + u) * (|v (t * p)| + |v q|) := by
    have := abs_sub_abs_le_abs_sub (v (t * p - q)) (v (t * p) - v q)
    have h4 := abs_sub (v (t * p)) (v q)
    have := mul_le_mul_of_nonneg_left h4 hu
    linarith
  refine fadd_finite hd hb (lt_of_le_of_lt (abs_add_le _ _) (lt_of_le_of_lt ?_ hT))
  have b1 : (1 + u) * |v (t * p)| ≤ (1 + u) * ((1 + u) * (1 + θ) * (|Y| * |v p|) + η) :=
    mul_le_mul_of_nonneg_left hmabs (by linarith)
  have b2 : (1 + u) * (1 + u) * (1 + θ) * (|Y| * |v p|) ≤ (1 + u) ^ 3 * (1 + θ) * (|Y| * |v p|) := by
    have := mul_le_mul_of_nonneg_right hp32 hθY
    nlinarith
  have b3 : |v b| ≤ (1 + u) * |v b| := by nlinarith
  nlinarith

/-! ### The states of the program -/

/-- The state of `clenshaw` after `m` steps over `c[0], …, c[n]`, with `t = x + x`. -/
def cstate (c : Array Float) (t : Float) (n : ℕ) : ℕ → Float × Float
  | 0 => (0.0, 0.0)
  | m + 1 => (t * (cstate c t n m).1 - (cstate c t n m).2 + c[n - m]!, (cstate c t n m).1)

theorem toNat_sub_one_sub {N m : ℕ} (hN : N < 2 ^ 64) (hm : m + 1 ≤ N) :
    (N.toUInt64 - 1 - UInt64.ofNat m).toNat = N - 1 - m := by
  have h2 : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, size_toNat hN, h2]
  · simp
  · rw [UInt64.le_iff_toNat_le, size_toNat hN]; simp; omega
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, size_toNat hN, h2]
    · simp; omega
    · rw [UInt64.le_iff_toNat_le, size_toNat hN]; simp; omega

theorem clenshaw_eq (c : Array Float) (x : Float) (h0 : 0 < c.size) (h : c.size < 2 ^ 64) :
    clenshaw c x = x * (cstate c (x + x) (c.size - 1) (c.size - 1)).1 -
      (cstate c (x + x) (c.size - 1) (c.size - 1)).2 + c[0]! := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  simp only [clenshaw, hne, Bool.false_eq_true, ite_false]
  have hl := loop_induction (n := c.size.toUInt64 - 1) (init := ((0.0 : Float), (0.0 : Float)))
    (f := fun i s => ((x + x) * s.1 - s.2 + c[(c.size.toUInt64 - 1 - i).toNat]!, s.1))
    (fun k s => s = cstate c (x + x) (c.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [cstate]
      rw [toNat_sub_one_sub h (by omega)])
  rw [h1] at hl
  rw [hl]
  rfl

/-! ### The local errors -/

variable (c : Array Float) (x : Float)

/-- The rounding error of step `m` against the exact step on the computed state. -/
noncomputable def cerr (n m : ℕ) : ℝ :=
  v (cstate c (x + x) n (m + 1)).1 -
    (2 * v x * v (cstate c (x + x) n m).1 - v (cstate c (x + x) n m).2 + coeffs c (n - m))

theorem cstate_values (n m : ℕ) :
    (v (cstate c (x + x) n m).1, v (cstate c (x + x) n m).2) =
      rstate (v x) (fun j => coeffs c (n - j) + cerr c x n j) m := by
  induction m with
  | zero => simp [cstate, rstate, v_zero]
  | succ m ih =>
    have h1 : v (cstate c (x + x) n m).1 = (rstate (v x) (fun j => coeffs c (n - j) + cerr c x n j) m).1 := by
      rw [← ih]
    have h2 : v (cstate c (x + x) n m).2 = (rstate (v x) (fun j => coeffs c (n - j) + cerr c x n j) m).2 := by
      rw [← ih]
    simp only [rstate, ← h1, ← h2]
    refine Prod.ext ?_ ?_
    · simp only [cerr]; ring
    · rfl

/-- The computed state less the exact state is the recurrence on the local errors. -/
theorem cstate_diff (n m : ℕ) :
    (v (cstate c (x + x) n m).1 - (rstate (v x) (fun j => coeffs c (n - j)) m).1,
      v (cstate c (x + x) n m).2 - (rstate (v x) (fun j => coeffs c (n - j)) m).2) =
      rstate (v x) (cerr c x n) m := by
  have h := cstate_values c x n m
  rw [rstate_add] at h
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2]
  simp

/-- The bound of `tmsa_step` on the local error of step `m`, by the computed state. -/
noncomputable def cbound (n m : ℕ) : ℝ :=
  ((1 + u) ^ 4 - 1) * (2 * |v x| * |v (cstate c (x + x) n m).1|) +
    ((1 + u) ^ 2 - 1) * |v (cstate c (x + x) n m).2| + u * |coeffs c (n - m)| + (1 + u) ^ 2 * η

theorem cerr_le (n m : ℕ) (hf : Finite (cstate c (x + x) n (m + 1)).1.toBits) :
    |cerr c x n m| ≤ cbound c x n m := by
  simp only [cstate] at hf
  have ht : Finite (x + x).toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inl h) hf
  have hp : Finite (cstate c (x + x) n m).1.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inl h)) hf
  have hq : Finite (cstate c (x + x) n m).2.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inr (Or.inl h))) hf
  have hb : Finite c[n - m]!.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inr (Or.inr h))) hf
  have hx : Finite x.toBits := by
    by_contra h; exact fadd_nonfinite (Or.inl h) ht
  have htY : |v (x + x) - 2 * v x| ≤ u * |2 * v x| := by
    have := fadd_rel hx hx ht
    rw [show v x + v x = 2 * v x by ring] at this
    exact this
  have h := tmsa_step ht hp hq hb htY hf
  unfold cerr cbound
  simp only [cstate]
  rw [abs_mul, abs_two] at h
  have e : (1 + u) ^ 3 * (1 + u) = (1 + u) ^ 4 := by ring
  rw [e] at h
  have e2 : v c[n - m]! = coeffs c (n - m) := rfl
  rw [e2] at h
  calc _ = |v ((x + x) * (cstate c (x + x) n m).1 - (cstate c (x + x) n m).2 + c[n - m]!) -
        (2 * v x * v (cstate c (x + x) n m).1 - v (cstate c (x + x) n m).2 + coeffs c (n - m))| :=
        rfl
    _ ≤ _ := by linarith

theorem cstate_finite_down (n : ℕ) {m : ℕ} (hf : Finite (cstate c (x + x) n (m + 1)).1.toBits) :
    Finite (cstate c (x + x) n m).1.toBits ∧ Finite (cstate c (x + x) n m).2.toBits := by
  simp only [cstate] at hf
  constructor
  · by_contra h; exact tmsa_nonfinite (Or.inr (Or.inl h)) hf
  · by_contra h; exact tmsa_nonfinite (Or.inr (Or.inr (Or.inl h))) hf

/-- When the state after `n` steps is finite, every step's result is finite. -/
theorem cstate_all_finite (n : ℕ) (h1 : Finite (cstate c (x + x) n n).1.toBits)
    (h2 : Finite (cstate c (x + x) n n).2.toBits) :
    ∀ m < n, Finite (cstate c (x + x) n (m + 1)).1.toBits := by
  have H : ∀ k ≤ n, Finite (cstate c (x + x) n (n - k)).1.toBits ∧
      Finite (cstate c (x + x) n (n - k)).2.toBits := by
    intro k hk
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      have ih := ih (by omega)
      rw [show n - k = (n - (k + 1)) + 1 by omega] at ih
      exact cstate_finite_down c x n ih.1
  intro m hm
  have := H (n - (m + 1)) (by omega)
  rw [show n - (n - (m + 1)) = m + 1 by omega] at this
  exact this.1

/-- The bound of the final combination `x b̂₁ - b̂₂ + c₀` by the computed state. -/
noncomputable def cfinal (n : ℕ) : ℝ :=
  ((1 + u) ^ 3 - 1) * (|v x| * |v (cstate c (x + x) n n).1|) +
    ((1 + u) ^ 2 - 1) * |v (cstate c (x + x) n n).2| + u * |coeffs c 0| + (1 + u) ^ 2 * η

/-- A finite `clenshaw c x` lies within the sum of the local errors plus `cfinal` of the series,
and every step of it is finite. -/
theorem clenshaw_error_cerr (hs : c.size < 2 ^ 64) (h0 : 0 < c.size) (hy : |v x| ≤ 1)
    (hf : Finite (clenshaw c x).toBits) :
    (∀ m < c.size - 1, Finite (cstate c (x + x) (c.size - 1) (m + 1)).1.toBits) ∧
      |v (clenshaw c x) - (chebyshev c).eval (v x)| ≤
        ∑ j ∈ Finset.range (c.size - 1), |cerr c x (c.size - 1) j| + cfinal c x (c.size - 1) := by
  set n := c.size - 1
  set B := cstate c (x + x) n n
  rw [clenshaw_eq c x h0 hs] at hf ⊢
  have hx : Finite x.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inl h) hf
  have hB1 : Finite B.1.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inl h)) hf
  have hB2 : Finite B.2.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inr (Or.inl h))) hf
  have hc0 : Finite c[0]!.toBits := by
    by_contra h; exact tmsa_nonfinite (Or.inr (Or.inr (Or.inr h))) hf
  have hfin := tmsa_step (Y := v x) (θ := 0) hx hB1 hB2 hc0 (by simp) hf
  simp only [add_zero, mul_one] at hfin
  refine ⟨cstate_all_finite c x n hB1 hB2, ?_⟩
  have hS : (chebyshev c).eval (v x) =
      v x * (rstate (v x) (fun j => coeffs c (n - j)) n).1 -
        (rstate (v x) (fun j => coeffs c (n - j)) n).2 + coeffs c 0 := by
    rw [clenshaw_identity, chebyshev_eval, show n + 1 = c.size by omega]
  have hd := cstate_diff c x n n
  have hd1 := congrArg Prod.fst hd
  have hd2 := congrArg Prod.snd hd
  simp only at hd1 hd2
  have hE := rstate_final (v x) hy (cerr c x n) n
  rw [← hd1, ← hd2] at hE
  rw [hS]
  have e2 : v c[0]! = coeffs c 0 := rfl
  rw [e2] at hfin
  have key : v (x * B.1 - B.2 + c[0]!) -
      (v x * (rstate (v x) (fun j => coeffs c (n - j)) n).1 -
        (rstate (v x) (fun j => coeffs c (n - j)) n).2 + coeffs c 0) =
      (v (x * B.1 - B.2 + c[0]!) - (v x * v B.1 - v B.2 + coeffs c 0)) +
        (v x * (v B.1 - (rstate (v x) (fun j => coeffs c (n - j)) n).1) -
          (v B.2 - (rstate (v x) (fun j => coeffs c (n - j)) n).2)) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  unfold cfinal
  linarith

/-- **Clenshaw's recurrence, bound by the computed states.**  When `clenshaw c x` is finite and
`|x| ≤ 1`, its distance from `Σₖ cₖ Tₖ(x)` is at most the sum of the local bounds `cbound` of the
steps plus the bound `cfinal` of the final combination `x b̂₁ - b̂₂ + c₀`. -/
theorem clenshaw_error_states (hs : c.size < 2 ^ 64) (h0 : 0 < c.size) (hy : |v x| ≤ 1)
    (hf : Finite (clenshaw c x).toBits) :
    |v (clenshaw c x) - (chebyshev c).eval (v x)| ≤
      ∑ m ∈ Finset.range (c.size - 1), cbound c x (c.size - 1) m + cfinal c x (c.size - 1) := by
  obtain ⟨hall, h⟩ := clenshaw_error_cerr c x hs h0 hy hf
  refine h.trans ?_
  have := Finset.sum_le_sum fun m hm =>
    cerr_le c x (c.size - 1) m (hall m (Finset.mem_range.mp hm))
  linarith

/-! ### The bound by the coefficients -/

/-- The sum of the local errors of the first `m` steps. -/
noncomputable def esum (n m : ℕ) : ℝ := ∑ j ∈ Finset.range m, |cerr c x n j|

/-- The weight of the computed states in the local error bound, `2 κ₄ + κ₂` with
`κⱼ = (1 + u)^j - 1`. -/
noncomputable def cw : ℝ := 2 * ((1 + u) ^ 4 - 1) + ((1 + u) ^ 2 - 1)

theorem cw_nonneg : 0 ≤ cw := by
  have hu := u_nonneg
  unfold cw
  have h4 : 1 ≤ (1 + u) ^ 4 := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
  linarith

theorem sum_id (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Both computed states after `m ≤ n + 1` steps are at most `m (C + E)` in magnitude, with
`C = Σ |cₖ|` and `E` the sum of the local errors so far. -/
theorem cstate_le (h0 : 0 < c.size) (hy : |v x| ≤ 1) (m : ℕ) (hm : m ≤ c.size) :
    |v (cstate c (x + x) (c.size - 1) m).1| ≤ m * (coeffSum c + esum c x (c.size - 1) m) ∧
      |v (cstate c (x + x) (c.size - 1) m).2| ≤ m * (coeffSum c + esum c x (c.size - 1) m) := by
  have hv := cstate_values c x (c.size - 1) m
  have hb := rstate_bound (v x) hy (fun j => coeffs c (c.size - 1 - j) + cerr c x (c.size - 1) j) m
  rw [← hv] at hb
  have hsum : ∑ j ∈ Finset.range m, |coeffs c (c.size - 1 - j) + cerr c x (c.size - 1) j| ≤
      coeffSum c + esum c x (c.size - 1) m := by
    have h1 := Finset.sum_le_sum (s := Finset.range m) fun j _ =>
      abs_add_le (coeffs c (c.size - 1 - j)) (cerr c x (c.size - 1) j)
    rw [Finset.sum_add_distrib] at h1
    have h2 := reflect_le (fun i => |coeffs c i|) (fun i => abs_nonneg _)
      (n := c.size - 1) (m := m) (by omega)
    rw [show c.size - 1 + 1 = c.size by omega] at h2
    unfold coeffSum esum
    exact h1.trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hsum hm0
  exact ⟨hb.1.trans this, hb.2.trans this⟩

/-- The local error of step `m < n` by the coefficients and the errors so far. -/
theorem cerr_le_sum (hy : |v x| ≤ 1) (m : ℕ) (hm : m < c.size - 1)
    (hf : Finite (cstate c (x + x) (c.size - 1) (m + 1)).1.toBits) :
    |cerr c x (c.size - 1) m| ≤ cw * (m * (coeffSum c + esum c x (c.size - 1) m)) +
      u * |coeffs c (c.size - 1 - m)| + (1 + u) ^ 2 * η := by
  have h := cerr_le c x (c.size - 1) m hf
  obtain ⟨h1, h2⟩ := cstate_le c x (by omega) hy m (by omega)
  have hu := u_nonneg
  have k4 : 0 ≤ (1 + u) ^ 4 - 1 := by
    have : 1 ≤ (1 + u) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have k2 : 0 ≤ (1 + u) ^ 2 - 1 := by
    have : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hB1 : 2 * |v x| * |v (cstate c (x + x) (c.size - 1) m).1| ≤
      2 * (m * (coeffSum c + esum c x (c.size - 1) m)) := by
    have := mul_le_mul hy h1 (abs_nonneg _) zero_le_one
    linarith
  have a1 := mul_le_mul_of_nonneg_left hB1 k4
  have a2 := mul_le_mul_of_nonneg_left h2 k2
  unfold cbound at h
  unfold cw
  nlinarith

/-- `E*`: a fixed point of the bound on the sum of the local errors. -/
noncomputable def cfix (n : ℕ) (C : ℝ) : ℝ :=
  let l := cw * ∑ j ∈ Finset.range n, (j : ℝ)
  (1 + 2 * l) * ((l + u) * C + n * (1 + u) ^ 2 * η)

/-- The sum of the local errors of the first `m` steps stays at most `E*`, by induction on the
steps with the bound `P m` on the partial sums. -/
theorem esum_le (h0 : 0 < c.size) (hy : |v x| ≤ 1)
    (hl : cw * ∑ j ∈ Finset.range (c.size - 1), (j : ℝ) ≤ 1 / 2) (m : ℕ) (hm : m ≤ c.size - 1)
    (hf : ∀ j < m, Finite (cstate c (x + x) (c.size - 1) (j + 1)).1.toBits) :
    esum c x (c.size - 1) m ≤ cfix (c.size - 1) (coeffSum c) := by
  obtain ⟨n, hn_def⟩ : ∃ n, n = c.size - 1 := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C, C = coeffSum c := ⟨_, rfl⟩
  obtain ⟨l, hl_def⟩ : ∃ l, l = cw * ∑ j ∈ Finset.range n, (j : ℝ) := ⟨_, rfl⟩
  obtain ⟨Es, hEs_def⟩ : ∃ E, E = (1 + 2 * l) * ((l + u) * C + n * (1 + u) ^ 2 * η) := ⟨_, rfl⟩
  have hEs_eq : cfix (c.size - 1) (coeffSum c) = Es := by
    rw [hEs_def, hl_def, hC_def, hn_def]; rfl
  rw [hEs_eq]
  rw [← hn_def] at hm hf hl ⊢
  rw [← hl_def] at hl
  let P : ℕ → ℝ := fun m => cw * (C + Es) * ∑ j ∈ Finset.range m, (j : ℝ) +
    u * ∑ j ∈ Finset.range m, |coeffs c (n - j)| + m * (1 + u) ^ 2 * η
  have hu := u_nonneg
  have hη := η_nonneg
  have hcw := cw_nonneg
  have hC : 0 ≤ C := by rw [hC_def]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl0 : 0 ≤ l := by
    rw [hl_def]; exact mul_nonneg hcw (Finset.sum_nonneg fun j _ => Nat.cast_nonneg j)
  have hW : 0 ≤ (l + u) * C + n * (1 + u) ^ 2 * η := by positivity
  have hEs : 0 ≤ Es := by rw [hEs_def]; positivity
  have hPn : P n ≤ Es := by
    have hr := reflect_le (fun i => |coeffs c i|) (fun i => abs_nonneg _) (n := n) (m := n)
      (by omega)
    rw [show n + 1 = c.size by omega] at hr
    have hr' : ∑ j ∈ Finset.range n, |coeffs c (n - j)| ≤ C := by rw [hC_def]; exact hr
    have h1 : P n ≤ l * (C + Es) + u * C + n * (1 + u) ^ 2 * η := by
      have := mul_le_mul_of_nonneg_left hr' hu
      have e : cw * (C + Es) * ∑ j ∈ Finset.range n, (j : ℝ) = l * (C + Es) := by
        rw [hl_def]; ring
      show cw * (C + Es) * ∑ j ∈ Finset.range n, (j : ℝ) +
        u * ∑ j ∈ Finset.range n, |coeffs c (n - j)| + n * (1 + u) ^ 2 * η ≤ _
      rw [e]
      linarith
    have h2 : l * (C + Es) + u * C + n * (1 + u) ^ 2 * η ≤ Es := by
      have h3 : 0 ≤ l * ((1 - 2 * l) * ((l + u) * C + n * (1 + u) ^ 2 * η)) :=
        mul_nonneg hl0 (mul_nonneg (by linarith) hW)
      have e : Es - (l * (C + Es) + u * C + n * (1 + u) ^ 2 * η) =
          l * ((1 - 2 * l) * ((l + u) * C + n * (1 + u) ^ 2 * η)) := by
        rw [hEs_def]; ring
      linarith
    linarith
  have hPmono : ∀ j ≤ n, P j ≤ P n := by
    intro j hj
    have s1 : ∑ i ∈ Finset.range j, (i : ℝ) ≤ ∑ i ∈ Finset.range n, (i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
        fun i _ _ => Nat.cast_nonneg i
    have s2 : ∑ i ∈ Finset.range j, |coeffs c (n - i)| ≤
        ∑ i ∈ Finset.range n, |coeffs c (n - i)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
        fun i _ _ => abs_nonneg _
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hCE : 0 ≤ cw * (C + Es) := mul_nonneg hcw (by linarith)
    have a1 := mul_le_mul_of_nonneg_left s1 hCE
    have a2 := mul_le_mul_of_nonneg_left s2 hu
    have a3 := mul_le_mul_of_nonneg_right hj' (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2 * η)
    show cw * (C + Es) * ∑ i ∈ Finset.range j, (i : ℝ) +
        u * ∑ i ∈ Finset.range j, |coeffs c (n - i)| + j * (1 + u) ^ 2 * η ≤
      cw * (C + Es) * ∑ i ∈ Finset.range n, (i : ℝ) +
        u * ∑ i ∈ Finset.range n, |coeffs c (n - i)| + n * (1 + u) ^ 2 * η
    linarith
  suffices H : esum c x n m ≤ P m from H.trans ((hPmono m hm).trans hPn)
  induction m with
  | zero => simp [esum, P]
  | succ m ih =>
    have ih := ih (fun j hj => hf j (by omega)) (by omega)
    have hstep := cerr_le_sum c x hy m (by omega) (by rw [← hn_def]; exact hf m (by omega))
    rw [← hn_def, ← hC_def] at hstep
    have hEm : esum c x n m ≤ Es := ih.trans ((hPmono m (by omega)).trans hPn)
    have e1 : esum c x n (m + 1) = esum c x n m + |cerr c x n m| := by
      simp only [esum, Finset.sum_range_succ]
    have e2 : P (m + 1) = P m + cw * (C + Es) * m + u * |coeffs c (n - m)| +
        (1 + u) ^ 2 * η := by
      simp only [P, Finset.sum_range_succ]; push_cast; ring
    rw [e1, e2]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : cw * (m * (C + esum c x n m)) ≤ cw * (C + Es) * m := by
      have := mul_le_mul_of_nonneg_left (show C + esum c x n m ≤ C + Es by linarith) hm0
      have := mul_le_mul_of_nonneg_left this hcw
      linarith
    linarith

theorem u_val : u = 1 / 2 ^ 53 := u_eq

theorem cw_le : cw ≤ (10 + 1 / 2 ^ 40) * u := by
  unfold cw; rw [u_val]; norm_num

theorem k3k2_le : ((1 + u) ^ 3 - 1) + ((1 + u) ^ 2 - 1) ≤ (5 + 1 / 2 ^ 40) * u := by
  rw [u_val]; norm_num

theorem sq_le : (1 + u) ^ 2 ≤ 1 + 1 / 2 ^ 40 := by
  rw [u_val]; norm_num

/-- The numeric part of `clenshaw_error`: the coefficients of `C` and `η` in the bound. -/
theorem clenshaw_constants {N l b : ℝ} (hN0 : 0 ≤ N) (hN1 : N ≤ 2 ^ 20) (hNN : 0 ≤ N * (N - 1))
    (hl0 : 0 ≤ l) (hlu : l ≤ (10 + 1 / 2 ^ 40) * u * (N * (N - 1) / 2)) (hb0 : 0 ≤ b)
    (hb : b ≤ (5 + 1 / 2 ^ 40) * u) :
    (1 + 2 * l) * (1 + b * N) * (l + u) + b * N + u ≤ (6 * N ^ 2 + 3) * u ∧
      (1 + 2 * l) * (1 + b * N) * (N * (1 + u) ^ 2) + (1 + u) ^ 2 ≤ 2 * (N + 1) := by
  have hu := u_nonneg
  have hu53 := u_val
  have hNN2 : N * N ≤ 2 ^ 40 := by
    have := mul_le_mul hN1 hN1 hN0 (by norm_num); linarith
  have hl : l ≤ 1 / 2 ^ 10 := by
    rw [hu53] at hlu
    nlinarith
  have hbN : b * N ≤ 1 / 2 ^ 30 := by
    have := mul_le_mul hb hN1 hN0 (by positivity)
    rw [hu53] at this
    linarith [show (5 + 1 / 2 ^ 40 : ℝ) * (1 / 2 ^ 53) * 2 ^ 20 ≤ 1 / 2 ^ 30 by norm_num]
  have hbN0 : 0 ≤ b * N := mul_nonneg hb0 hN0
  have hlb : l * (b * N) ≤ 1 / 2 ^ 10 * (1 / 2 ^ 30) := mul_le_mul hl hbN hbN0 (by norm_num)
  have hρ : (1 + 2 * l) * (1 + b * N) ≤ 1 + 1 / 2 ^ 8 := by
    have e : (1 + 2 * l) * (1 + b * N) = 1 + 2 * l + b * N + 2 * (l * (b * N)) := by ring
    rw [e]; linarith
  have hR0 : 0 ≤ (1 + 2 * l) * (1 + b * N) := by positivity
  constructor
  · have h2 := mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ l + u)
    have h3 : (1 + 1 / 2 ^ 8) * l ≤ (1 + 1 / 2 ^ 8) * ((10 + 1 / 2 ^ 40) * u * (N * (N - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hlu (by norm_num)
    have hX : 0 ≤ u * (N * (N - 1)) := mul_nonneg hu hNN
    have h5 : (1 + 1 / 2 ^ 8) * ((10 + 1 / 2 ^ 40) * u * (N * (N - 1) / 2)) ≤
        (51 / 10) * (u * (N * (N - 1))) := by
      have hk : (1 + 1 / 2 ^ 8) * ((10 + 1 / 2 ^ 40) / 2) ≤ (51 / 10 : ℝ) := by norm_num
      have := mul_le_mul_of_nonneg_right hk hX
      linarith
    have h4 : b * N ≤ (5 + 1 / 2 ^ 40) * u * N := mul_le_mul_of_nonneg_right hb hN0
    have hY : 0 ≤ u * N := mul_nonneg hu hN0
    have hZ : 0 ≤ u * N ^ 2 := by positivity
    linarith
  · have hsq := sq_le
    have h2 : (1 + 2 * l) * (1 + b * N) * (N * (1 + u) ^ 2) ≤
        (1 + 1 / 2 ^ 8) * (N * (1 + 1 / 2 ^ 40)) :=
      mul_le_mul hρ (mul_le_mul_of_nonneg_left hsq hN0) (by positivity) (by norm_num)
    linarith

/-- **Clenshaw's recurrence.**  For `|x| ≤ 1` and `n + 1` coefficients with `n ≤ 2^20`, a finite
`clenshaw c x` lies within `(6 n² + 3) u Σₖ |cₖ| + 2 (n + 1) η` of `Σₖ cₖ Tₖ(x)`. -/
theorem clenshaw_error (hs : c.size < 2 ^ 64) (hn : degree c ≤ 2 ^ 20) (hy : |v x| ≤ 1)
    (hf : Finite (clenshaw c x).toBits) :
    |v (clenshaw c x) - (chebyshev c).eval (v x)| ≤
      (6 * (degree c : ℝ) ^ 2 + 3) * unit * coeffSum c + 2 * ((degree c : ℝ) + 1) * eta := by
  have hC : 0 ≤ coeffSum c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : (0 : ℝ) ≤ eta := by unfold eta; positivity
  have hu' : (0 : ℝ) ≤ unit := by unfold unit; positivity
  rcases Nat.eq_zero_or_pos c.size with h0 | h0
  · have hz : c.size.toUInt64 = 0 := by rw [h0]; rfl
    have hp : chebyshev c = 0 := by simp [chebyshev, h0]
    simp only [clenshaw, hz, beq_self_eq_true, ite_true, hp, Polynomial.eval_zero, v_zero,
      sub_zero, abs_zero]
    have h1 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (degree c : ℝ) ^ 2 + 3) hu') hC
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((degree c : ℝ) + 1)) he
    linarith
  have hu := u_nonneg
  have hη := η_nonneg
  have hcw := cw_nonneg
  have hdeg : degree c = c.size - 1 := rfl
  obtain ⟨n, hn_def⟩ : ∃ n, n = c.size - 1 := ⟨_, rfl⟩
  rw [hdeg, ← hn_def] at hn ⊢
  obtain ⟨N, hN_def⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  rw [← hN_def]
  obtain ⟨C, hC_def⟩ : ∃ C, C = coeffSum c := ⟨_, rfl⟩
  rw [← hC_def] at hC ⊢
  have hN0 : 0 ≤ N := by rw [hN_def]; exact Nat.cast_nonneg n
  have hN1 : N ≤ 2 ^ 20 := by rw [hN_def]; exact_mod_cast hn
  have hNN : 0 ≤ N * (N - 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [hN_def, h]; simp
    · have : (1 : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast h
      nlinarith
  obtain ⟨l, hl_def⟩ : ∃ l, l = cw * ∑ j ∈ Finset.range n, (j : ℝ) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by
    rw [hl_def]; exact mul_nonneg hcw (Finset.sum_nonneg fun j _ => Nat.cast_nonneg j)
  have hlu : l ≤ (10 + 1 / 2 ^ 40) * u * (N * (N - 1) / 2) := by
    rw [hl_def, sum_id n, ← hN_def]
    exact mul_le_mul_of_nonneg_right cw_le (by positivity)
  obtain ⟨b, hb_def⟩ : ∃ b, b = ((1 + u) ^ 3 - 1) + ((1 + u) ^ 2 - 1) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    have : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
    have : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
    rw [hb_def]; linarith
  have hb : b ≤ (5 + 1 / 2 ^ 40) * u := by rw [hb_def]; exact k3k2_le
  obtain ⟨hCc, hηc⟩ := clenshaw_constants hN0 hN1 hNN hl0 hlu hb0 hb
  have hl2 : l ≤ 1 / 2 := by
    have := (clenshaw_constants hN0 hN1 hNN hl0 hlu hb0 hb).1
    have hX : 0 ≤ u * (N * (N - 1)) := mul_nonneg hu hNN
    rw [u_val] at hlu
    have hNN2 : N * N ≤ 2 ^ 40 := by
      have := mul_le_mul hN1 hN1 hN0 (by norm_num); linarith
    nlinarith
  obtain ⟨hall, herr⟩ := clenshaw_error_cerr c x hs h0 hy hf
  rw [← hn_def] at hall herr
  have hE := esum_le c x h0 hy (by rw [← hn_def, ← hl_def]; exact hl2) n
    (by rw [hn_def]) (by rw [← hn_def]; exact hall)
  rw [← hn_def] at hE
  obtain ⟨Es, hEs_def⟩ : ∃ E, E = (1 + 2 * l) * ((l + u) * C + N * (1 + u) ^ 2 * η) := ⟨_, rfl⟩
  have hEs_eq : cfix n (coeffSum c) = Es := by
    rw [hEs_def, hl_def, ← hC_def, hN_def]; rfl
  rw [hEs_eq] at hE
  have hW : 0 ≤ (l + u) * C + N * (1 + u) ^ 2 * η := by positivity
  have hEs0 : 0 ≤ Es := by rw [hEs_def]; positivity
  obtain ⟨hB1, hB2⟩ := cstate_le c x h0 hy n (by omega)
  rw [← hn_def, ← hC_def, ← hN_def] at hB1 hB2
  have hfinal : cfinal c x n ≤ b * (N * (C + Es)) + u * C + (1 + u) ^ 2 * η := by
    unfold cfinal
    have k3 : 0 ≤ (1 + u) ^ 3 - 1 := by
      have : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith); linarith
    have k2 : 0 ≤ (1 + u) ^ 2 - 1 := by
      have : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith); linarith
    have hNE : N * (C + esum c x n n) ≤ N * (C + Es) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0
    have hb1 : |v x| * |v (cstate c (x + x) n n).1| ≤ N * (C + Es) := by
      have := mul_le_mul hy hB1 (abs_nonneg _) zero_le_one
      linarith
    have hb2 : |v (cstate c (x + x) n n).2| ≤ N * (C + Es) := by linarith
    have hc0 : |coeffs c 0| ≤ C := by
      rw [hC_def]
      exact Finset.single_le_sum (s := Finset.range c.size) (f := fun i => |coeffs c i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr h0)
    have a1 := mul_le_mul_of_nonneg_left hb1 k3
    have a2 := mul_le_mul_of_nonneg_left hb2 k2
    have a3 := mul_le_mul_of_nonneg_left hc0 hu
    rw [hb_def]
    linarith
  have htot : |v (clenshaw c x) - (chebyshev c).eval (v x)| ≤
      Es + b * (N * (C + Es)) + u * C + (1 + u) ^ 2 * η := by
    unfold esum at hE
    linarith
  refine htot.trans ?_
  have e1 : Es + b * (N * (C + Es)) + u * C + (1 + u) ^ 2 * η =
      ((1 + 2 * l) * (1 + b * N) * (l + u) + b * N + u) * C +
        ((1 + 2 * l) * (1 + b * N) * (N * (1 + u) ^ 2) + (1 + u) ^ 2) * η := by
    rw [hEs_def]; ring
  have hunit : unit = u := by rw [u_val]; rfl
  rw [e1, eta_eq, hunit]
  have a1 := mul_le_mul_of_nonneg_right hCc hC
  have a2 := mul_le_mul_of_nonneg_right hηc hη
  linarith

theorem cl_le {n : ℕ} (hn : n ≤ 2 ^ 20) : cw * ∑ j ∈ Finset.range n, (j : ℝ) ≤ 1 / 2 ^ 10 := by
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN1 : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  rw [sum_id n]
  have hNN : (0 : ℝ) ≤ n * ((n : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hNN2 : (n : ℝ) * n ≤ 2 ^ 40 := by
    have := mul_le_mul hN1 hN1 hN0 (by norm_num); linarith
  have h1 := mul_le_mul_of_nonneg_right cw_le (by positivity : (0 : ℝ) ≤ n * ((n : ℝ) - 1) / 2)
  rw [u_val] at h1
  nlinarith

/-- `E* ≤ C / 2^9 + 2 n η` for `n ≤ 2^20`. -/
theorem cfix_le {n : ℕ} (hn : n ≤ 2 ^ 20) {C : ℝ} (hC : 0 ≤ C) :
    cfix n C ≤ C / 2 ^ 9 + 2 * n * η := by
  have hl := cl_le hn
  have hu := u_nonneg
  have hη := η_nonneg
  have hcw := cw_nonneg
  have hl0 : 0 ≤ cw * ∑ j ∈ Finset.range n, (j : ℝ) :=
    mul_nonneg hcw (Finset.sum_nonneg fun j _ => Nat.cast_nonneg j)
  have hsq := sq_le
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [cfix]
  set l := cw * ∑ j ∈ Finset.range n, (j : ℝ)
  have hu53 : u ≤ 1 / 2 ^ 53 := le_of_eq u_val
  have a1 : (1 + 2 * l) * (l + u) ≤ 1 / 2 ^ 9 := by nlinarith
  have a2 : (1 + 2 * l) * (1 + u) ^ 2 ≤ 2 := by nlinarith
  have b1 := mul_le_mul_of_nonneg_right a1 hC
  have b2 := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ n * η)
  have e : (1 + 2 * l) * ((l + u) * C + n * (1 + u) ^ 2 * η) =
      (1 + 2 * l) * (l + u) * C + (1 + 2 * l) * (1 + u) ^ 2 * (n * η) := by ring
  rw [e]
  linarith

theorem pow4_le : (1 + u) ^ 4 ≤ 1 + 1 / 2 ^ 40 := by rw [u_val]; norm_num

theorem pow3_le : (1 + u) ^ 3 ≤ 1 + 1 / 2 ^ 40 := by rw [u_val]; norm_num

theorem η_le : η ≤ 1 / 2 ^ 1075 := le_of_eq η_eq

/-- **Clenshaw's recurrence without overflow.**  For finite coefficients and a finite `x` with
`|x| ≤ 1`, `n ≤ 2^20`, and `(n + 1) Σₖ |cₖ| ≤ 2^1020`, `clenshaw c x` is finite. -/
theorem clenshaw_finite (hs : c.size < 2 ^ 64) (hn : degree c ≤ 2 ^ 20) (hy : |v x| ≤ 1)
    (hc : ∀ w ∈ c, Finite w.toBits) (hx : Finite x.toBits)
    (hT : ((degree c : ℝ) + 1) * coeffSum c ≤ 2 ^ 1020) :
    Finite (clenshaw c x).toBits := by
  rcases Nat.eq_zero_or_pos c.size with h0 | h0
  · have hz : c.size.toUInt64 = 0 := by rw [h0]; rfl
    simp only [clenshaw, hz, beq_self_eq_true, ite_true]
    rw [show (0.0 : Float).toBits = 0 from rfl]
    unfold CodeLib.IEEE64.Finite; decide
  have hget : ∀ i, i < c.size → Finite c[i]!.toBits := fun i hi => by
    rw [getElem!_pos c i hi]; exact hc _ (Array.getElem_mem hi)
  have hu := u_nonneg
  have hη := η_nonneg
  have hη' := η_le
  have hdeg : degree c = c.size - 1 := rfl
  rw [hdeg] at hn hT
  set n := c.size - 1 with hn_def
  set C := coeffSum c
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN1 : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have hNC : (n : ℝ) * C ≤ 2 ^ 1020 := by nlinarith
  have hC1 : C ≤ 2 ^ 1020 := by nlinarith
  have hEs := cfix_le hn hC
  have hEs0 : 0 ≤ cfix n C := by simp only [cfix]; have := cw_nonneg; positivity
  have hl2 : cw * ∑ j ∈ Finset.range n, (j : ℝ) ≤ 1 / 2 := (cl_le hn).trans (by norm_num)
  -- every state stays below `2^1021`
  have hNE : (n : ℝ) * (C + cfix n C) ≤ 2 ^ 1021 := by
    have h1 := mul_le_mul_of_nonneg_left hEs hN0
    have h2 : (n : ℝ) * (2 * n * η) ≤ 2 * (2 ^ 20 * 2 ^ 20) * (1 / 2 ^ 1075) := by
      have := mul_le_mul hN1 hN1 hN0 (by norm_num)
      have := mul_le_mul this hη' hη (by positivity)
      nlinarith
    nlinarith
  have hmag : ∀ m ≤ n, (∀ j < m, Finite (cstate c (x + x) n (j + 1)).1.toBits) →
      |v (cstate c (x + x) n m).1| ≤ 2 ^ 1021 ∧ |v (cstate c (x + x) n m).2| ≤ 2 ^ 1021 := by
    intro m hm hf
    have hE := esum_le c x h0 hy hl2 m hm hf
    obtain ⟨h1, h2⟩ := cstate_le c x h0 hy m (by omega)
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have : (m : ℝ) * (C + esum c x n m) ≤ n * (C + cfix n C) :=
      mul_le_mul hm' (by linarith) (add_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hN0
    exact ⟨by linarith, by linarith⟩
  have hsq := sq_le
  have hp4 := pow4_le
  have hp3 := pow3_le
  have ht : Finite (x + x).toBits := fadd_finite hx hx (by
    have : |v x + v x| ≤ 2 := by
      have := abs_add_le (v x) (v x); linarith
    linarith)
  have htY : |v (x + x) - 2 * v x| ≤ u * |2 * v x| := by
    have := fadd_rel hx hx ht
    rw [show v x + v x = 2 * v x by ring] at this
    exact this
  -- all states are finite
  have hall : ∀ m ≤ n, Finite (cstate c (x + x) n m).1.toBits ∧
      Finite (cstate c (x + x) n m).2.toBits ∧
      ∀ j < m, Finite (cstate c (x + x) n (j + 1)).1.toBits := by
    intro m hm
    induction m with
    | zero =>
      have : Finite (0.0 : Float).toBits := by
        rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide
      exact ⟨this, this, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      obtain ⟨f1, f2, fall⟩ := ih (by omega)
      obtain ⟨b1, b2⟩ := hmag m (by omega) fall
      have hcm := hget (n - m) (by omega)
      have hγ : |v c[n - m]!| ≤ 2 ^ 1020 := by
        have : |coeffs c (n - m)| ≤ C :=
          Finset.single_le_sum (s := Finset.range c.size) (f := fun i => |coeffs c i|)
            (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
        exact this.trans hC1
      have hnext : Finite (cstate c (x + x) n (m + 1)).1.toBits := by
        simp only [cstate]
        refine tmsa_finite ht f1 f2 hcm htY hu ?_
        have hY : |2 * v x| ≤ 2 := by rw [abs_mul, abs_two]; linarith
        have k1 : |2 * v x| * |v (cstate c (x + x) n m).1| ≤ 2 * 2 ^ 1021 :=
          mul_le_mul hY b1 (abs_nonneg _) (by norm_num)
        have k2 : (1 + u) ^ 3 * (1 + u) ≤ 1 + 1 / 2 ^ 40 := by
          rw [show (1 + u) ^ 3 * (1 + u) = (1 + u) ^ 4 by ring]; exact hp4
        have k3 : 0 ≤ |2 * v x| * |v (cstate c (x + x) n m).1| := by positivity
        have k4 := mul_le_mul k2 k1 k3 (by norm_num)
        have k5 := mul_le_mul hsq b2 (abs_nonneg _) (by norm_num)
        have k6 : (1 + u) * |v c[n - m]!| ≤ (1 + 1 / 2 ^ 40) * 2 ^ 1020 :=
          mul_le_mul (by nlinarith) hγ (abs_nonneg _) (by norm_num)
        have k7 := mul_le_mul_of_nonneg_left hη' (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2)
        have k8 : (1 + u) ^ 2 * (1 / 2 ^ 1075) ≤ (1 + 1 / 2 ^ 40) * (1 / 2 ^ 1075) :=
          mul_le_mul_of_nonneg_right hsq (by norm_num)
        nlinarith
      refine ⟨hnext, f1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact fall j hj
      · rw [hj]; exact hnext
  obtain ⟨f1, f2, fall⟩ := hall n le_rfl
  obtain ⟨b1, b2⟩ := hmag n le_rfl fall
  rw [clenshaw_eq c x h0 hs]
  have hc0 := hget 0 h0
  have hγ : |v c[0]!| ≤ 2 ^ 1020 := by
    have : |coeffs c 0| ≤ C :=
      Finset.single_le_sum (s := Finset.range c.size) (f := fun i => |coeffs c i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr h0)
    exact this.trans hC1
  refine tmsa_finite (Y := v x) (θ := 0) hx f1 f2 hc0 (by simp) le_rfl ?_
  have k1 : |v x| * |v (cstate c (x + x) n n).1| ≤ 2 ^ 1021 := by
    have := mul_le_mul hy b1 (abs_nonneg _) zero_le_one; linarith
  have k3 : 0 ≤ |v x| * |v (cstate c (x + x) n n).1| := by positivity
  have k4 := mul_le_mul (show (1 + u) ^ 3 * (1 + 0) ≤ 1 + 1 / 2 ^ 40 by simpa using hp3) k1 k3
    (by norm_num)
  have k5 := mul_le_mul hsq b2 (abs_nonneg _) (by norm_num)
  have k6 : (1 + u) * |v c[0]!| ≤ (1 + 1 / 2 ^ 40) * 2 ^ 1020 :=
    mul_le_mul (by nlinarith) hγ (abs_nonneg _) (by norm_num)
  have k8 : (1 + u) ^ 2 * η ≤ (1 + 1 / 2 ^ 40) * (1 / 2 ^ 1075) :=
    mul_le_mul hsq hη' hη (by norm_num)
  nlinarith

end Library.Numerics.Polynomial
