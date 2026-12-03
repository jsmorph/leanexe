module

public import Library.Numerics.Polynomial.Program
public import Library.Numerics.Polynomial.Seq
public import Library.Numerics.Polynomial.Rounding
public import Library.Numerics.Reductions.SumError
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The rounding errors of `horner` and `hornerDeriv`.  `hstate a x n k` is the state of Horner's rule
after `k` steps over the coefficients `a[0], …, a[n]`, and `pstate` that of the paired recurrence.
After `k` steps the computed value, when it is finite, lies within
`((1 + u)^(2k) - 1) Σ |c| |y|^j + under y k` of `hseq` (`hstate_cases`), and the computed
derivative within `((1 + u)^(2k-1) - 1) Σ j |c| |y|^(j-1) + gunder y k` of `dseq`
(`pderiv_cases`), where `under` and `gunder` collect the underflow terms of the products.  A
state that is not finite stays not finite, so a finite result has finite states at every step,
and a finite result of a step has an exact value below the overflow threshold.  `horner_error`
and `hornerDeriv_error` state the bounds with Higham's `γ_k`, and `horner_finite` and
`hornerDeriv_finite` state that the results are finite when the bounds of every step stay below
the overflow threshold.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Rounding LeanExe.Dialect

set_option exponentiation.threshold 4096

/-! ### Words and indices -/

theorem size_toNat {N : ℕ} (hN : N < 2 ^ 64) : (N.toUInt64).toNat = N :=
  UInt64.toNat_ofNat_of_lt' hN

theorem toNat_sub_one {N : ℕ} (hN : N < 2 ^ 64) (h : 1 ≤ N) : (N.toUInt64 - 1).toNat = N - 1 := by
  rw [UInt64.toNat_sub_of_le, size_toNat hN]
  · simp
  · rw [UInt64.le_iff_toNat_le, size_toNat hN]; simp; omega

theorem toNat_sub_two {N k : ℕ} (hN : N < 2 ^ 64) (hk : k + 2 ≤ N) :
    (N.toUInt64 - 2 - UInt64.ofNat k).toNat = N - 2 - k := by
  have h2 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, size_toNat hN, h2]
  · simp
  · rw [UInt64.le_iff_toNat_le, size_toNat hN]; simp; omega
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, size_toNat hN, h2]
    · simp; omega
    · rw [UInt64.le_iff_toNat_le, size_toNat hN]; simp; omega

theorem size_ne_zero {N : ℕ} (hN : N < 2 ^ 64) (h : 1 ≤ N) : (N.toUInt64 == 0) = false := by
  have h1 := size_toNat hN
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h0
  rw [h0] at h1
  simp at h1
  omega

theorem size_eq_zero : ((0 : ℕ).toUInt64 == 0) = true := rfl

/-! ### The states of the programs -/

/-- The state of Horner's rule after `k` steps over `a[0], …, a[n]`. -/
def hstate (a : Array Float) (x : Float) (n : ℕ) : ℕ → Float
  | 0 => a[n]!
  | k + 1 => x * hstate a x n k + a[n - 1 - k]!

/-- The state of the paired recurrence after `k` steps over `a[0], …, a[n]`. -/
def pstate (a : Array Float) (x : Float) (n : ℕ) : ℕ → Float × Float
  | 0 => (a[n]!, 0.0)
  | k + 1 => (x * (pstate a x n k).1 + a[n - 1 - k]!, x * (pstate a x n k).2 + (pstate a x n k).1)

theorem pstate_fst (a : Array Float) (x : Float) (n k : ℕ) :
    (pstate a x n k).1 = hstate a x n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pstate, hstate, ih]

theorem pstate_succ_snd (a : Array Float) (x : Float) (n k : ℕ) :
    (pstate a x n (k + 1)).2 = x * (pstate a x n k).2 + hstate a x n k := by
  simp only [pstate, pstate_fst]

theorem horner_eq (a : Array Float) (x : Float) (h0 : 0 < a.size) (h : a.size < 2 ^ 64) :
    horner a x = hstate a x (a.size - 1) (a.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  simp only [horner, hne, Bool.false_eq_true, ite_false]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1) (init := a[a.size - 1]!)
    (f := fun i p => x * p + a[(a.size.toUInt64 - 2 - i).toNat]!)
    (fun k s => s = hstate a x (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [hstate]
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

theorem hornerDeriv_eq (a : Array Float) (x : Float) (h0 : 0 < a.size) (h : a.size < 2 ^ 64) :
    hornerDeriv a x = pstate a x (a.size - 1) (a.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  simp only [hornerDeriv, hne, Bool.false_eq_true, ite_false]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1) (init := (a[a.size - 1]!, (0.0 : Float)))
    (f := fun i s => (x * s.1 + a[(a.size.toUInt64 - 2 - i).toNat]!, x * s.2 + s.1))
    (fun k s => s = pstate a x (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [pstate]
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

theorem hornerDeriv_fst (a : Array Float) (x : Float) (h : a.size < 2 ^ 64) :
    (hornerDeriv a x).1 = horner a x := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have : a.size.toUInt64 = 0 := by rw [h0]; rfl
    simp [hornerDeriv, horner, this]
  · rw [hornerDeriv_eq a x h0 h, horner_eq a x h0 h, pstate_fst]

/-! ### Underflow terms -/

/-- The underflow term of Horner's rule after `k` steps: `η Σ_{j<k} (1 + u)^(2j+1) |y|^j`. -/
noncomputable def under (y : ℝ) (k : ℕ) : ℝ :=
  η * ∑ j ∈ Finset.range k, (1 + u) ^ (2 * j + 1) * |y| ^ j

theorem under_zero (y : ℝ) : under y 0 = 0 := by simp [under]

theorem under_succ (y : ℝ) (k : ℕ) : under y (k + 1) = (1 + u) * (η + (1 + u) * |y| * under y k) := by
  unfold under
  have e : ∑ j ∈ Finset.range k, (1 + u) ^ (2 * (j + 1) + 1) * |y| ^ (j + 1) =
      (1 + u) ^ 2 * |y| * ∑ j ∈ Finset.range k, (1 + u) ^ (2 * j + 1) * |y| ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by ring, pow_add, pow_succ |y|]
    ring
  rw [Finset.sum_range_succ', e]
  ring

theorem under_nonneg (y : ℝ) (k : ℕ) : 0 ≤ under y k := by
  unfold under
  have := η_nonneg
  have := u_nonneg
  positivity

theorem under_le (y : ℝ) (k : ℕ) :
    under y k ≤ (1 + u) ^ (2 * k) * η * ∑ j ∈ Finset.range k, |y| ^ j := by
  unfold under
  have hη := η_nonneg
  have hu := u_nonneg
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have h1 : (1 + u) ^ (2 * j + 1) ≤ (1 + u) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpj : 0 ≤ |y| ^ j := by positivity
  have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη hpj)
  linarith

/-- The underflow term of the derivative after `k` steps. -/
noncomputable def gunder (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + u) * (η + (1 + u) * |y| * gunder y k + under y k)

theorem gunder_nonneg (y : ℝ) (k : ℕ) : 0 ≤ gunder y k := by
  induction k with
  | zero => simp [gunder]
  | succ k ih =>
    simp only [gunder]
    have := η_nonneg
    have := u_nonneg
    have := under_nonneg y k
    positivity

theorem gunder_le (y : ℝ) (k : ℕ) :
    gunder y k ≤ (1 + u) ^ (2 * k) * η * ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * |y| ^ j := by
  have hu := u_nonneg
  have hη := η_nonneg
  have hy := abs_nonneg y
  induction k with
  | zero => simp [gunder]
  | succ k ih =>
    simp only [gunder]
    have hU := under_le y k
    set S := ∑ j ∈ Finset.range k, |y| ^ j
    set G := ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * |y| ^ j
    have hG : 1 + |y| * G + S ≤ ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 2) * |y| ^ j := by
      have e1 : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 2) * |y| ^ j =
          2 + ∑ j ∈ Finset.range k, ((j : ℝ) + 3) * |y| ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, pow_zero, Nat.cast_zero, zero_add, mul_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have e2 : |y| * G = ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * |y| ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have e3 : S ≤ 1 + ∑ j ∈ Finset.range k, |y| ^ (j + 1) := by
        have : S = ∑ j ∈ Finset.range (k + 1), |y| ^ j - |y| ^ k := by
          simp only [S, Finset.sum_range_succ]; ring
        rw [this, Finset.sum_range_succ']
        simp only [pow_zero]
        have : 0 ≤ |y| ^ k := by positivity
        linarith
      rw [e1, e2]
      have e4 : ∑ j ∈ Finset.range k, ((j : ℝ) + 3) * |y| ^ (j + 1) =
          ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * |y| ^ (j + 1) +
            ∑ j ∈ Finset.range k, |y| ^ (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e4]
      linarith
    have hp1 : (1 + u) ≤ (1 + u) ^ (2 * (k + 1)) := le_self_pow₀ (by linarith) (by omega)
    have hp2 : (1 + u) * (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * (k + 1)) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hp3 : (1 + u) * (1 + u) * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    have hGn : 0 ≤ G := Finset.sum_nonneg fun _ _ => by positivity
    have hP : 0 ≤ (1 + u) ^ (2 * k) := by positivity
    calc (1 + u) * (η + (1 + u) * |y| * gunder y k + under y k)
        ≤ (1 + u) * (η + (1 + u) * |y| * ((1 + u) ^ (2 * k) * η * G) +
            (1 + u) ^ (2 * k) * η * S) := by
          gcongr
      _ = (1 + u) * η + (1 + u) * (1 + u) * (1 + u) ^ (2 * k) * η * (|y| * G) +
            (1 + u) * (1 + u) ^ (2 * k) * η * S := by ring
      _ ≤ (1 + u) ^ (2 * (k + 1)) * η + (1 + u) ^ (2 * (k + 1)) * η * (|y| * G) +
            (1 + u) ^ (2 * (k + 1)) * η * S := by
          rw [hp3]
          have := mul_le_mul_of_nonneg_right hp1 hη
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 hη) hS
          linarith
      _ = (1 + u) ^ (2 * (k + 1)) * η * (1 + |y| * G + S) := by ring
      _ ≤ _ := by
          have : 0 ≤ (1 + u) ^ (2 * (k + 1)) * η := by positivity
          exact mul_le_mul_of_nonneg_left hG this

/-! ### The value -/

/-- The value-part step: a finite result of `x * p + a` has the error of the next step. -/
theorem value_step {x p b : Float} {c : ℕ → ℝ} {n k : ℕ} (hk : k < n)
    (hb : v b = c (n - 1 - k)) (hx : Finite x.toBits) (hp : Finite p.toBits)
    (hbf : Finite b.toBits)
    (he : |v p - hseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |c i|) n |v x| k + under (v x) k)
    (hs : Finite (x * p + b).toBits) :
    |v (x * p + b) - hseq c n (v x) (k + 1)| ≤
      ((1 + u) ^ (2 * (k + 1)) - 1) * hseq (fun i => |c i|) n |v x| (k + 1) +
        under (v x) (k + 1) := by
  have hu := u_nonneg
  have h := fma_step (R := hseq c n (v x) k) (B := c (n - 1 - k))
    (MR := hseq (fun i => |c i|) n |v x| k) (MB := |c (n - 1 - k)|)
    (ρ := (1 + u) ^ (2 * k)) (σ := 1) (γ := under (v x) k) (δ := 0)
    hx hp hbf he (abs_hseq_le c n (v x) k) (by rw [hb]; simp) le_rfl hs
  rw [hseq_succ c n (v x) hk, hseq_succ (fun i => |c i|) n |v x| hk, under_succ]
  refine h.trans ?_
  have hp1 : 1 + u ≤ (1 + u) ^ (2 * (k + 1)) := le_self_pow₀ (by linarith) (by omega)
  have hp2 : (1 + u) ^ 2 * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1)) := by
    rw [← pow_add]; ring_nf
  have hM := hseq_nonneg c n (v x) k
  have hc := abs_nonneg (c (n - 1 - k))
  have hX := abs_nonneg (v x)
  rw [hp2]
  have : u * |c (n - 1 - k)| ≤ ((1 + u) ^ (2 * (k + 1)) - 1) * |c (n - 1 - k)| :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  nlinarith

/-- After `k` steps, the state of Horner's rule is not finite, or it is finite and within the
bound of `k` steps of the exact partial sum. -/
theorem hstate_cases (a : Array Float) (x : Float) {n : ℕ} (k : ℕ) (hkn : k ≤ n) :
    ¬Finite (hstate a x n k).toBits ∨
      (Finite (hstate a x n k).toBits ∧
        |v (hstate a x n k) - hseq (coeffs a) n (v x) k| ≤
          ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |coeffs a i|) n |v x| k + under (v x) k) := by
  induction k with
  | zero =>
    by_cases h : Finite (hstate a x n 0).toBits
    · refine Or.inr ⟨h, ?_⟩
      simp [hstate, hseq_zero, under_zero, v, coeffs]
    · exact Or.inl h
  | succ k ih =>
    have ih := ih (by omega)
    by_cases hs : Finite (hstate a x n (k + 1)).toBits
    · refine Or.inr ⟨hs, ?_⟩
      simp only [hstate] at hs ⊢
      have hx : Finite x.toBits := by
        by_contra h; exact fma_nonfinite (Or.inl h) hs
      have hp : Finite (hstate a x n k).toBits := by
        by_contra h; exact fma_nonfinite (Or.inr (Or.inl h)) hs
      have hb : Finite a[n - 1 - k]!.toBits := by
        by_contra h; exact fma_nonfinite (Or.inr (Or.inr h)) hs
      rcases ih with ih | ⟨-, ih⟩
      · exact absurd hp ih
      · exact value_step (by omega) rfl hx hp hb ih hs
    · exact Or.inl hs

theorem gamma_ge (k : ℕ) (hk : k * unit < 1) : (1 + u) ^ k - 1 ≤ gamma k := by
  have h := Library.Numerics.Reductions.SumError.gamma_le u u_nonneg k (by rw [u_eq]; exact hk)
  rw [u_eq] at h ⊢
  exact h

theorem pow_le_one_add_gamma (k : ℕ) (hk : k * unit < 1) : (1 + u) ^ k ≤ 1 + gamma k := by
  have := gamma_ge k hk; linarith

theorem v_zero : v 0.0 = 0 := by
  show value (0.0 : Float).toBits = 0
  rw [show (0.0 : Float).toBits = 0 from rfl]
  simp [value, show Wasm.IEEE64.scaledValue 0 = 0 by decide]

theorem eta_eq : eta = η := by rw [η_eq, eta]

/-- **Horner's rule.**  When `horner a x` is finite, it lies within
`γ_{2n} Σᵢ |aᵢ| |x|^i + (1 + γ_{2n}) η Σ_{j<n} |x|^j` of `p(x)`, for `n + 1` coefficients. -/
theorem horner_error (a : Array Float) (x : Float) (hs : a.size < 2 ^ 64)
    (hn : 2 * degree a * unit < 1) (hf : Finite (horner a x).toBits) :
    |v (horner a x) - (poly a).eval (v x)| ≤
      gamma (2 * degree a) * absSum a (v x) +
        (1 + gamma (2 * degree a)) * eta * ∑ j ∈ Finset.range (degree a), |v x| ^ j := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hp : poly a = 0 := by simp [poly, h0]
    have hd : degree a = 0 := by simp [degree, h0]
    simp [horner, hp, hd, absSum, h0, v_zero, gamma]
  · rw [horner_eq a x h0 hs] at hf ⊢
    rcases hstate_cases a x (a.size - 1) le_rfl with h | ⟨-, h⟩
    · exact absurd hf h
    · rw [hseq_poly a h0, hseq_abs a h0] at h
      refine h.trans ?_
      have hg := gamma_ge (2 * degree a) (by push_cast; exact hn)
      have hA : 0 ≤ absSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
      have hU := under_le (v x) (a.size - 1)
      have hS : 0 ≤ ∑ j ∈ Finset.range (degree a), |v x| ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hη := η_nonneg
      rw [eta_eq]
      unfold degree at hg hS ⊢
      have := mul_le_mul_of_nonneg_right hg hA
      have : (1 + u) ^ (2 * (a.size - 1)) * η * ∑ j ∈ Finset.range (a.size - 1), |v x| ^ j ≤
          (1 + gamma (2 * (a.size - 1))) * η * ∑ j ∈ Finset.range (a.size - 1), |v x| ^ j := by
        gcongr
        linarith
      linarith

/-- The value-part step without overflow: the step is finite when the bound of the next step
stays below the overflow threshold. -/
theorem value_step_finite {x p b : Float} {c : ℕ → ℝ} {n k : ℕ} (hk : k < n)
    (hb : v b = c (n - 1 - k)) (hx : Finite x.toBits) (hp : Finite p.toBits)
    (hbf : Finite b.toBits)
    (he : |v p - hseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |c i|) n |v x| k + under (v x) k)
    (hT : (1 + u) ^ (2 * (k + 1)) * hseq (fun i => |c i|) n |v x| (k + 1) + under (v x) (k + 1) <
      2 ^ 1024 - 2 ^ 970) :
    Finite (x * p + b).toBits := by
  have hu := u_nonneg
  refine fma_step_finite (R := hseq c n (v x) k) (B := c (n - 1 - k))
    (MR := hseq (fun i => |c i|) n |v x| k) (MB := |c (n - 1 - k)|)
    (ρ := (1 + u) ^ (2 * k)) (σ := 1) (γ := under (v x) k) (δ := 0)
    hx hp hbf he (abs_hseq_le c n (v x) k) (one_le_pow₀ (by linarith)) (under_nonneg _ _)
    (by rw [hb]; simp) le_rfl le_rfl le_rfl (lt_of_le_of_lt ?_ hT)
  rw [hseq_succ (fun i => |c i|) n |v x| hk, under_succ]
  have hp1 : 1 + u ≤ (1 + u) ^ (2 * (k + 1)) := le_self_pow₀ (by linarith) (by omega)
  have hp2 : (1 + u) ^ 2 * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1)) := by
    rw [← pow_add]; ring_nf
  have hc := abs_nonneg (c (n - 1 - k))
  rw [mul_one, add_zero, ← hp2]
  have : (1 + u) * |c (n - 1 - k)| ≤ (1 + u) ^ 2 * (1 + u) ^ (2 * k) * |c (n - 1 - k)| :=
    mul_le_mul_of_nonneg_right (by rw [hp2]; exact hp1) hc
  nlinarith

/-- `Σᵢ |aᵢ| max(1, |x|)^i`. -/
noncomputable def wSum (a : Array Float) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, |value a[i]!.toBits| * max 1 |y| ^ i

theorem hstate_finite (a : Array Float) (x : Float) {n : ℕ} (hn : n < a.size)
    (ha : ∀ w ∈ a, Finite w.toBits) (hx : Finite x.toBits)
    (hT : ∀ k, k ≤ n → (1 + u) ^ (2 * k) * hseq (fun i => |coeffs a i|) n |v x| k +
      under (v x) k < 2 ^ 1024 - 2 ^ 970) (k : ℕ) (hk : k ≤ n) :
    Finite (hstate a x n k).toBits ∧
      |v (hstate a x n k) - hseq (coeffs a) n (v x) k| ≤
        ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |coeffs a i|) n |v x| k + under (v x) k := by
  have hget : ∀ i, i < a.size → Finite a[i]!.toBits := fun i hi => by
    rw [getElem!_pos a i hi]; exact ha _ (Array.getElem_mem hi)
  induction k with
  | zero =>
    refine ⟨hget n hn, ?_⟩
    simp [hstate, hseq_zero, under_zero, v, coeffs]
  | succ k ih =>
    obtain ⟨hp, he⟩ := ih (by omega)
    have hb := hget (n - 1 - k) (by omega)
    have hs : Finite (hstate a x n (k + 1)).toBits :=
      value_step_finite (by omega) rfl hx hp hb he (hT (k + 1) hk)
    exact ⟨hs, value_step (by omega) rfl hx hp hb he hs⟩

/-- The bound of every step of Horner's rule stays below the overflow threshold when
`(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j)` does. -/
theorem value_cond (a : Array Float) (x : Float) (h0 : 0 < a.size)
    (hn : 2 * degree a * unit < 1)
    (hT : (1 + gamma (2 * degree a)) * (wSum a (v x) +
      eta * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) < 2 ^ 1024 - 2 ^ 970)
    (k : ℕ) (hk : k ≤ a.size - 1) :
    (1 + u) ^ (2 * k) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k + under (v x) k <
      2 ^ 1024 - 2 ^ 970 := by
  refine lt_of_le_of_lt ?_ hT
  have hu := u_nonneg
  have hη := η_nonneg
  have hg := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hn)
  have hP : (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * degree a) :=
    pow_le_pow_right₀ (by linarith) (by unfold degree; omega)
  have hH := hseq_le_wsum (coeffs a) (a.size - 1) (v x) hk
  rw [Nat.sub_add_cancel h0] at hH
  have hU := under_le (v x) k
  have hSk : ∑ j ∈ Finset.range k, |v x| ^ j ≤
      ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j := by
    refine (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |v x|) j).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by
      unfold degree; omega)) fun _ _ _ => by positivity
  have hW : 0 ≤ wSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
  have hS1 : 0 ≤ ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [eta_eq]
  have hPk : 0 ≤ (1 + u) ^ (2 * k) := by positivity
  calc (1 + u) ^ (2 * k) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k + under (v x) k
      ≤ (1 + u) ^ (2 * k) * wSum a (v x) +
          (1 + u) ^ (2 * k) * η * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j := by
        have h1 := mul_le_mul_of_nonneg_left hH hPk
        have h2 := mul_le_mul_of_nonneg_left hSk (mul_nonneg hPk hη)
        unfold wSum
        linarith
    _ ≤ (1 + gamma (2 * degree a)) * (wSum a (v x) +
          η * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) := by
        have h1 := mul_le_mul_of_nonneg_right (hP.trans hg) hW
        have h2 := mul_le_mul_of_nonneg_right (hP.trans hg) (mul_nonneg hη hS1)
        nlinarith

/-- **Horner's rule without overflow.**  For finite coefficients and a finite `x` with
`(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j) < 2^1024 - 2^970`, where `w = max(1, |x|)`,
`horner a x` is finite. -/
theorem horner_finite (a : Array Float) (x : Float) (hs : a.size < 2 ^ 64)
    (hn : 2 * degree a * unit < 1) (ha : ∀ w ∈ a, Finite w.toBits) (hx : Finite x.toBits)
    (hT : (1 + gamma (2 * degree a)) * (wSum a (v x) +
      eta * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) < 2 ^ 1024 - 2 ^ 970) :
    Finite (horner a x).toBits := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    simp only [horner, hz, beq_self_eq_true, ite_true]
    rw [show (0.0 : Float).toBits = 0 from rfl]
    unfold CodeLib.IEEE64.Finite; decide
  · rw [horner_eq a x h0 hs]
    exact (hstate_finite a x (by omega) ha hx (value_cond a x h0 hn hT) _ le_rfl).1

/-! ### The derivative -/

theorem deriv_step {x d p : Float} {c : ℕ → ℝ} {n k : ℕ}
    (hx : Finite x.toBits) (hd : Finite d.toBits) (hp : Finite p.toBits)
    (hed : |v d - dseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k - 1) - 1) * dseq (fun i => |c i|) n |v x| k + gunder (v x) k)
    (hep : |v p - hseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |c i|) n |v x| k + under (v x) k)
    (hs : Finite (x * d + p).toBits) :
    |v (x * d + p) - (v x * dseq c n (v x) k + hseq c n (v x) k)| ≤
      ((1 + u) ^ (2 * (k + 1) - 1) - 1) *
          (|v x| * dseq (fun i => |c i|) n |v x| k + hseq (fun i => |c i|) n |v x| k) +
        gunder (v x) (k + 1) := by
  have hu := u_nonneg
  have h := fma_step (R := dseq c n (v x) k) (B := hseq c n (v x) k)
    (MR := dseq (fun i => |c i|) n |v x| k) (MB := hseq (fun i => |c i|) n |v x| k)
    (ρ := (1 + u) ^ (2 * k - 1)) (σ := (1 + u) ^ (2 * k)) (γ := gunder (v x) k)
    (δ := under (v x) k) hx hd hp hed (abs_dseq_le c n (v x) k) hep (abs_hseq_le c n (v x) k) hs
  have hfirst : ((1 + u) ^ 2 * (1 + u) ^ (2 * k - 1) - 1) *
      (|v x| * dseq (fun i => |c i|) n |v x| k) ≤
      ((1 + u) ^ (2 * (k + 1) - 1) - 1) * (|v x| * dseq (fun i => |c i|) n |v x| k) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp [dseq_zero]
    · rw [← pow_add, show 2 + (2 * k - 1) = 2 * (k + 1) - 1 by omega]
  have e2 : (1 + u) * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1) - 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ']
  have e3 : gunder (v x) (k + 1) =
      (1 + u) * (η + (1 + u) * |v x| * gunder (v x) k + under (v x) k) := rfl
  calc _ ≤ _ := h
    _ ≤ ((1 + u) ^ (2 * (k + 1) - 1) - 1) * (|v x| * dseq (fun i => |c i|) n |v x| k) +
        ((1 + u) ^ (2 * (k + 1) - 1) - 1) * hseq (fun i => |c i|) n |v x| k +
        gunder (v x) (k + 1) := by
      rw [e2, e3]; linarith
    _ = _ := by ring

/-- After `k` steps, the derivative of the paired recurrence is not finite, or it is finite and
within the bound of `k` steps of the exact derivative of the partial sum. -/
theorem pderiv_cases (a : Array Float) (x : Float) {n : ℕ} (k : ℕ) (hkn : k ≤ n) :
    ¬Finite (pstate a x n k).2.toBits ∨
      (Finite (pstate a x n k).2.toBits ∧
        |v (pstate a x n k).2 - dseq (coeffs a) n (v x) k| ≤
          ((1 + u) ^ (2 * k - 1) - 1) * dseq (fun i => |coeffs a i|) n |v x| k +
            gunder (v x) k) := by
  induction k with
  | zero =>
    refine Or.inr ⟨?_, ?_⟩
    · show Finite (0.0 : Float).toBits
      rw [show (0.0 : Float).toBits = 0 from rfl]
      unfold CodeLib.IEEE64.Finite; decide
    · show |v 0.0 - dseq (coeffs a) n (v x) 0| ≤ _
      simp [v_zero, dseq_zero, gunder]
  | succ k ih =>
    have ih := ih (by omega)
    by_cases hs : Finite (pstate a x n (k + 1)).2.toBits
    · refine Or.inr ⟨hs, ?_⟩
      rw [pstate_succ_snd] at hs ⊢
      have hx : Finite x.toBits := by
        by_contra h; exact fma_nonfinite (Or.inl h) hs
      have hd : Finite (pstate a x n k).2.toBits := by
        by_contra h; exact fma_nonfinite (Or.inr (Or.inl h)) hs
      have hp : Finite (hstate a x n k).toBits := by
        by_contra h; exact fma_nonfinite (Or.inr (Or.inr h)) hs
      rcases ih with ih | ⟨-, ih⟩
      · exact absurd hd ih
      rcases hstate_cases a x k (by omega : k ≤ n) with hv | ⟨-, hv⟩
      · exact absurd hp hv
      have h := deriv_step hx hd hp ih hv hs
      rw [dseq_succ (coeffs a) n (v x) (by omega),
        dseq_succ (fun i => |coeffs a i|) n |v x| (by omega)]
      exact h
    · exact Or.inl hs

/-- **The derivative by the paired recurrence.**  When the derivative that `hornerDeriv a x`
returns is finite, it lies within `γ_{2n-1} Σᵢ i |aᵢ| |x|^(i-1) + (1 + γ_{2n}) η Σ_{j<n} (j + 2)
|x|^j` of `p'(x)`, for `n + 1` coefficients. -/
theorem hornerDeriv_error (a : Array Float) (x : Float) (hs : a.size < 2 ^ 64)
    (hn : 2 * degree a * unit < 1) (hf : Finite (hornerDeriv a x).2.toBits) :
    |v (hornerDeriv a x).2 - (poly a).derivative.eval (v x)| ≤
      gamma (2 * degree a - 1) * absDerivSum a (v x) +
        (1 + gamma (2 * degree a)) * eta *
          ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * |v x| ^ j := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hp : poly a = 0 := by simp [poly, h0]
    have hd : degree a = 0 := by simp [degree, h0]
    simp [hornerDeriv, hp, hd, absDerivSum, h0, v_zero, gamma]
  · rw [hornerDeriv_eq a x h0 hs] at hf ⊢
    rcases pderiv_cases a x (a.size - 1) le_rfl with h | ⟨-, h⟩
    · exact absurd hf h
    · rw [dseq_poly a h0, dseq_abs a h0] at h
      refine h.trans ?_
      have hg := gamma_ge (2 * degree a - 1) (by
        have : ((2 * degree a - 1 : ℕ) : ℝ) ≤ 2 * degree a := by
          have := Nat.sub_le (2 * degree a) 1; exact_mod_cast this
        have hu : (0 : ℝ) ≤ unit := by unfold unit; positivity
        nlinarith)
      have hg2 := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hn)
      have hA : 0 ≤ absDerivSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
      have hU := gunder_le (v x) (a.size - 1)
      have hS : 0 ≤ ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * |v x| ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hη := η_nonneg
      rw [eta_eq]
      unfold degree at hg hg2 hS ⊢
      have := mul_le_mul_of_nonneg_right hg hA
      have : (1 + u) ^ (2 * (a.size - 1)) * η *
          ∑ j ∈ Finset.range (a.size - 1), ((j : ℝ) + 2) * |v x| ^ j ≤
          (1 + gamma (2 * (a.size - 1))) * η *
            ∑ j ∈ Finset.range (a.size - 1), ((j : ℝ) + 2) * |v x| ^ j := by
        gcongr
      linarith

/-- `Σᵢ (i + 1) |aᵢ| max(1, |x|)^i`. -/
noncomputable def wDerivSum (a : Array Float) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, ((i : ℝ) + 1) * |value a[i]!.toBits| * max 1 |y| ^ i

theorem deriv_step_finite {x d p : Float} {c : ℕ → ℝ} {n k : ℕ}
    (hx : Finite x.toBits) (hd : Finite d.toBits) (hp : Finite p.toBits)
    (hed : |v d - dseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k - 1) - 1) * dseq (fun i => |c i|) n |v x| k + gunder (v x) k)
    (hep : |v p - hseq c n (v x) k| ≤
      ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |c i|) n |v x| k + under (v x) k)
    (hT : (1 + u) ^ (2 * (k + 1) - 1) *
        (|v x| * dseq (fun i => |c i|) n |v x| k + hseq (fun i => |c i|) n |v x| k) +
      gunder (v x) (k + 1) < 2 ^ 1024 - 2 ^ 970) :
    Finite (x * d + p).toBits := by
  have hu := u_nonneg
  refine fma_step_finite (R := dseq c n (v x) k) (B := hseq c n (v x) k)
    (MR := dseq (fun i => |c i|) n |v x| k) (MB := hseq (fun i => |c i|) n |v x| k)
    (ρ := (1 + u) ^ (2 * k - 1)) (σ := (1 + u) ^ (2 * k)) (γ := gunder (v x) k)
    (δ := under (v x) k) hx hd hp hed (abs_dseq_le c n (v x) k) (one_le_pow₀ (by linarith))
    (gunder_nonneg _ _) hep (abs_hseq_le c n (v x) k) (one_le_pow₀ (by linarith))
    (under_nonneg _ _) (lt_of_le_of_lt ?_ hT)
  have hfirst : (1 + u) ^ 2 * (1 + u) ^ (2 * k - 1) *
      (|v x| * dseq (fun i => |c i|) n |v x| k) ≤
      (1 + u) ^ (2 * (k + 1) - 1) * (|v x| * dseq (fun i => |c i|) n |v x| k) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp [dseq_zero]
    · rw [← pow_add, show 2 + (2 * k - 1) = 2 * (k + 1) - 1 by omega]
  have e2 : (1 + u) * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1) - 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ']
  have e3 : gunder (v x) (k + 1) =
      (1 + u) * (η + (1 + u) * |v x| * gunder (v x) k + under (v x) k) := rfl
  calc (1 + u) ^ 2 * (1 + u) ^ (2 * k - 1) * (|v x| * dseq (fun i => |c i|) n |v x| k) +
        (1 + u) * (1 + u) ^ (2 * k) * hseq (fun i => |c i|) n |v x| k +
        (1 + u) * (η + (1 + u) * |v x| * gunder (v x) k + under (v x) k)
      ≤ (1 + u) ^ (2 * (k + 1) - 1) * (|v x| * dseq (fun i => |c i|) n |v x| k) +
        (1 + u) ^ (2 * (k + 1) - 1) * hseq (fun i => |c i|) n |v x| k +
        gunder (v x) (k + 1) := by
          rw [e2, e3]; linarith
    _ = _ := by ring

/-- **The paired recurrence without overflow.**  For finite coefficients and a finite `x` with
`(1 + γ_{2n}) (Σᵢ (i + 1) |aᵢ| w^i + η Σ_{j<n} (j + 2) w^j) < 2^1024 - 2^970`, where
`w = max(1, |x|)`, both results of `hornerDeriv a x` are finite. -/
theorem hornerDeriv_finite (a : Array Float) (x : Float) (hs : a.size < 2 ^ 64)
    (hn : 2 * degree a * unit < 1) (ha : ∀ w ∈ a, Finite w.toBits) (hx : Finite x.toBits)
    (hT : (1 + gamma (2 * degree a)) * (wDerivSum a (v x) +
      eta * ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j) <
        2 ^ 1024 - 2 ^ 970) :
    Finite (hornerDeriv a x).1.toBits ∧ Finite (hornerDeriv a x).2.toBits := by
  have hu := u_nonneg
  have hη := η_nonneg
  have hw : 1 ≤ max 1 |v x| := le_max_left _ _
  have hg := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hn)
  have hγ0 : 0 ≤ gamma (2 * degree a) := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 1 + u) (n := 2 * degree a) (by linarith); linarith
  have hWW : wSum a (v x) ≤ wDerivSum a (v x) :=
    Finset.sum_le_sum fun i _ => by
      have : 0 ≤ |value a[i]!.toBits| * max 1 |v x| ^ i := by positivity
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have hSS : ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j ≤
      ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j :=
    Finset.sum_le_sum fun j _ => by
      have : 0 ≤ max 1 |v x| ^ j := by positivity
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
  have hTv : (1 + gamma (2 * degree a)) * (wSum a (v x) +
      eta * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) < 2 ^ 1024 - 2 ^ 970 := by
    refine lt_of_le_of_lt ?_ hT
    have : 0 ≤ eta := by unfold eta; positivity
    have := mul_le_mul_of_nonneg_left hSS this
    have h1 : 0 ≤ 1 + gamma (2 * degree a) := by linarith
    nlinarith
  rw [hornerDeriv_fst a x hs]
  refine ⟨horner_finite a x hs hn ha hx hTv, ?_⟩
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    simp only [hornerDeriv, hz, beq_self_eq_true, ite_true]
    rw [show (0.0 : Float).toBits = 0 from rfl]
    unfold CodeLib.IEEE64.Finite; decide
  rw [hornerDeriv_eq a x h0 hs]
  have hvc := value_cond a x h0 hn hTv
  have hval := hstate_finite a x (by omega : a.size - 1 < a.size) ha hx hvc
  suffices H : ∀ k, k ≤ a.size - 1 → Finite (pstate a x (a.size - 1) k).2.toBits ∧
      |v (pstate a x (a.size - 1) k).2 - dseq (coeffs a) (a.size - 1) (v x) k| ≤
        ((1 + u) ^ (2 * k - 1) - 1) * dseq (fun i => |coeffs a i|) (a.size - 1) |v x| k +
          gunder (v x) k from (H _ le_rfl).1
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · show Finite (0.0 : Float).toBits
      rw [show (0.0 : Float).toBits = 0 from rfl]
      unfold CodeLib.IEEE64.Finite; decide
    · show |v 0.0 - dseq (coeffs a) (a.size - 1) (v x) 0| ≤ _
      simp [v_zero, dseq_zero, gunder]
  | succ k ih =>
    obtain ⟨hd, hed⟩ := ih (by omega)
    obtain ⟨hp, hep⟩ := hval k (by omega)
    rw [pstate_succ_snd]
    have hfin : Finite (x * (pstate a x (a.size - 1) k).2 + hstate a x (a.size - 1) k).toBits := by
      refine deriv_step_finite hx hd hp hed hep (lt_of_le_of_lt ?_ hT)
      rw [← dseq_succ (fun i => |coeffs a i|) (a.size - 1) |v x| (by omega)]
      have hD := dseq_le_wsum (coeffs a) (a.size - 1) (v x) hk
      rw [Nat.sub_add_cancel h0] at hD
      have hDW : ∑ i ∈ Finset.range a.size, (i : ℝ) * |coeffs a i| * max 1 |v x| ^ i ≤
          wDerivSum a (v x) :=
        Finset.sum_le_sum fun i _ => by
          have : 0 ≤ |coeffs a i| * max 1 |v x| ^ i := by positivity
          nlinarith
      have hP : (1 + u) ^ (2 * (k + 1) - 1) ≤ (1 + u) ^ (2 * degree a) :=
        pow_le_pow_right₀ (by linarith) (by unfold degree; omega)
      have hG := gunder_le (v x) (k + 1)
      have hP2 : (1 + u) ^ (2 * (k + 1)) ≤ (1 + u) ^ (2 * degree a) :=
        pow_le_pow_right₀ (by linarith) (by unfold degree; omega)
      have hSk : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 2) * |v x| ^ j ≤
          ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j := by
        refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |v x|) j)
          (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by
          unfold degree; omega)) fun _ _ _ => by positivity
      have hDn := dseq_nonneg (coeffs a) (a.size - 1) (v x) (k + 1)
      have hS0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 2) * |v x| ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hS1 : 0 ≤ ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hWD : 0 ≤ wDerivSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
      rw [eta_eq]
      have hPk : 0 ≤ (1 + u) ^ (2 * (k + 1) - 1) := by positivity
      have h1 : (1 + u) ^ (2 * (k + 1) - 1) *
          dseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) ≤
          (1 + gamma (2 * degree a)) * wDerivSum a (v x) :=
        mul_le_mul (hP.trans hg) (hD.trans hDW) hDn (by linarith)
      have h2 : gunder (v x) (k + 1) ≤
          (1 + gamma (2 * degree a)) * (η *
            ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j) := by
        refine hG.trans ?_
        calc (1 + u) ^ (2 * (k + 1)) * η * ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 2) * |v x| ^ j
            ≤ (1 + gamma (2 * degree a)) * η *
                ∑ j ∈ Finset.range (degree a), ((j : ℝ) + 2) * max 1 |v x| ^ j := by
              gcongr
              exact hP2.trans hg
          _ = _ := by ring
      linarith
    refine ⟨hfin, ?_⟩
    have h := deriv_step hx hd hp hed hep hfin
    rw [dseq_succ (coeffs a) (a.size - 1) (v x) (by omega),
      dseq_succ (fun i => |coeffs a i|) (a.size - 1) |v x| (by omega)]
    exact h

end Library.Numerics.Polynomial
