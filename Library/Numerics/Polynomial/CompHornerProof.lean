module

public import Library.Numerics.Polynomial.HornerProof
public import Library.Numerics.ErrorFree.TwoSum
public import Library.Numerics.ErrorFree.TwoProductErr
public import Library.Numerics.ErrorFree.Dot2

@[expose] public section

/-!
The error of `compHorner`.  Its value part is Horner's rule: the TwoProduct of `x` and the state
`s` has the first component `x * s` and the TwoSum of that product and the coefficient the first
component `x * s + c`, so the states are those of `hstate`, with their bounds.  TwoSum is exact and
Dekker's product lies within `2^-1073` of the exact product (`ErrorFree.twoProduct_err`), so the
exact partial sums are `hseq k = sₖ + E k - D k`, where `E` is the Horner value of the corrections
`qₖ = πₖ + σₖ` and `D` that of the products' errors (`hseq_split`).  The program evaluates `E` by
Horner's rule on the rounded `fl(πₖ + σₖ)`, with the error of `fma_step` (`corr_bound`), and the
corrections satisfy `|qₖ| ≤ ((1 + u)^(2k+2) - (1 + u)^(2k)) Tₖ₊₁` plus underflow terms, which
telescope to `((1 + u)^(2n) - 1) Σ |aᵢ| |x|^i` (`cM_le`).  With `(1 + u)((1 + u)^(2n) - 1) ≤ γ_{2n}`
(`ErrorFree.Dot2Proof.one_add_gamma'`) the final error is `u |p(x)| + γ_{2n}² Σ |aᵢ| |x|^i` plus
`(1 + γ_{2n})² 2^-1071 Σ_{j<n} |x|^j` (`compHorner_error`).
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Rounding LeanExe.Dialect
open Library.Numerics.ErrorFree (twoSum twoProduct)

set_option exponentiation.threshold 4096

/-! ### One step -/

theorem twoProduct_fst (a b : Float) : (twoProduct a b).1 = a * b := rfl

theorem twoSum_fst (a b : Float) : (twoSum a b).1 = a + b := rfl

/-- One step of the error-free Horner rule: the TwoProduct of `x` and the state `s` and the
TwoSum of that product and the coefficient `c`, for operands below `2^996`. -/
theorem eft_step {x s c : Float} (hx : Finite x.toBits) (hs : Finite s.toBits)
    (hc : Finite c.toBits) (hxb : |v x| ≤ 2 ^ 996) (hsb : |v s| ≤ 2 ^ 996)
    (hxs : |v x * v s| ≤ 2 ^ 996) (hf : Finite (x * s + c).toBits) :
    Finite (twoProduct x s).2.toBits ∧ Finite (twoSum (x * s) c).2.toBits ∧
      |v (x * s) + v (twoProduct x s).2 - v x * v s| ≤ 1 / 2 ^ 1073 ∧
      v (x * s + c) + v (twoSum (x * s) c).2 = v (x * s) + v c ∧
      |v (twoProduct x s).2| ≤ u * |v x * v s| + η + 1 / 2 ^ 1073 ∧
      |v (twoSum (x * s) c).2| ≤ u * ((1 + u) * |v x * v s| + η + |v c|) := by
  have hO : (2 : ℝ) ^ 996 * (2 ^ 27 + 1) < Library.Numerics.ErrorFree.Spec.overflow := by
    unfold Library.Numerics.ErrorFree.Spec.overflow; norm_num
  have hO2 : (2 : ℝ) ^ 996 * (1 + 1 / 2 ^ 26) ^ 2 < Library.Numerics.ErrorFree.Spec.overflow := by
    unfold Library.Numerics.ErrorFree.Spec.overflow; norm_num
  obtain ⟨fP, -, fPi, herr⟩ := Library.Numerics.ErrorFree.TwoProductErrProof.twoProduct_err x s hx hs
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxb (by positivity)) hO)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsb (by positivity)) hO)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxs (by positivity)) hO2)
  have hm : Finite (x * s).toBits := by
    by_contra h; exact fadd_nonfinite (Or.inl h) hf
  have e1 := fmul_rel hx hs hm
  have hu := u_nonneg
  have hη := η_nonneg
  have hP : |v (x * s)| ≤ (1 + u) * |v x * v s| + η := by
    have := abs_sub_abs_le_abs_sub (v (x * s)) (v x * v s); linarith
  have hPlt : |Library.Numerics.ErrorFree.Spec.val (x * s)| <
      Library.Numerics.ErrorFree.Spec.maxFinite := by
    unfold Library.Numerics.ErrorFree.Spec.maxFinite Library.Numerics.ErrorFree.Spec.val
    have h1 : (1 + u) * |v x * v s| + η ≤ 2 * 2 ^ 996 + 1 := by
      have : u ≤ 1 := by rw [u_eq]; norm_num
      have : η ≤ 1 := by rw [η_eq]; norm_num
      nlinarith [abs_nonneg (v x * v s)]
    have : (2 : ℝ) * 2 ^ 996 + 1 < 2 ^ 1024 - 2 ^ 971 := by norm_num
    show |v (x * s)| < _
    linarith
  obtain ⟨-, -, fSig, hsum⟩ := Library.Numerics.ErrorFree.TwoSumProof.twoSum_eft_of_lt (x * s) c hm hc hf hPlt
  have hsum' : v (x * s + c) + v (twoSum (x * s) c).2 = v (x * s) + v c := hsum
  have herr' : |v (x * s) + v (twoProduct x s).2 - v x * v s| ≤ 1 / 2 ^ 1073 := herr
  refine ⟨fPi, fSig, herr', hsum', ?_, ?_⟩
  · have : v (twoProduct x s).2 =
        (v (x * s) + v (twoProduct x s).2 - v x * v s) - (v (x * s) - v x * v s) := by ring
    rw [this]
    have := abs_sub (v (x * s) + v (twoProduct x s).2 - v x * v s) (v (x * s) - v x * v s)
    linarith
  · have e2 := fadd_rel hm hc hf
    have : v (twoSum (x * s) c).2 = -(v (x * s + c) - (v (x * s) + v c)) := by linarith
    rw [this, abs_neg]
    refine e2.trans (mul_le_mul_of_nonneg_left ?_ hu)
    exact (abs_add_le _ _).trans (by linarith)

/-! ### The states -/

/-- The state of `compHorner` after `k` steps over `a[0], …, a[n]`: the Horner value and the
computed correction. -/
def chState (a : Array Float) (x : Float) (n : ℕ) : ℕ → Float × Float
  | 0 => (a[n]!, 0.0)
  | k + 1 =>
    ((twoSum (twoProduct x (chState a x n k).1).1 a[n - 1 - k]!).1,
      x * (chState a x n k).2 + ((twoProduct x (chState a x n k).1).2 +
        (twoSum (twoProduct x (chState a x n k).1).1 a[n - 1 - k]!).2))

theorem chState_fst (a : Array Float) (x : Float) (n k : ℕ) :
    (chState a x n k).1 = hstate a x n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chState, twoSum_fst, twoProduct_fst, ih, hstate]

theorem compHorner_eq (a : Array Float) (x : Float) (h0 : 0 < a.size) (h : a.size < 2 ^ 64) :
    compHorner a x = (chState a x (a.size - 1) (a.size - 1)).1 +
      (chState a x (a.size - 1) (a.size - 1)).2 := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  simp only [compHorner, hne, Bool.false_eq_true, ite_false]
  rw [h1]
  have hl := loop_induction (n := a.size.toUInt64 - 1) (init := (a[a.size - 1]!, (0.0 : Float)))
    (f := fun i st =>
      let (p, pe) := twoProduct x st.1
      let (h, se) := twoSum p a[(a.size.toUInt64 - 2 - i).toNat]!
      (h, x * st.2 + (pe + se)))
    (fun k s => s = chState a x (a.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only []
      rw [toNat_sub_two h (by omega), show a.size - 2 - k = a.size - 1 - 1 - k by omega]
      rfl)
  rw [h1] at hl
  rw [hl]

/-! ### Corrections -/

variable (a : Array Float) (x : Float) (n : ℕ)

/-- The error of the TwoProduct of step `k`. -/
noncomputable def tpe (k : ℕ) : ℝ := v (twoProduct x (chState a x n k).1).2

/-- The error of the TwoSum of step `k`. -/
noncomputable def tse (k : ℕ) : ℝ := v (twoSum (x * (chState a x n k).1) a[n - 1 - k]!).2

/-- The correction of step `k`, `πₖ + σₖ`. -/
noncomputable def cq (k : ℕ) : ℝ := tpe a x n k + tse a x n k

/-- The deviation of Dekker's product of step `k` from the exact product. -/
noncomputable def ctau (k : ℕ) : ℝ :=
  v (x * (chState a x n k).1) + tpe a x n k - v x * v (chState a x n k).1

/-- The exact Horner value of the corrections. -/
noncomputable def cE : ℕ → ℝ
  | 0 => 0
  | k + 1 => v x * cE k + cq a x n k

/-- The Horner value of the corrections' magnitudes at `|x|`. -/
noncomputable def cM : ℕ → ℝ
  | 0 => 0
  | k + 1 => |v x| * cM k + |cq a x n k|

/-- The Horner value of the products' deviations. -/
noncomputable def cD : ℕ → ℝ
  | 0 => 0
  | k + 1 => v x * cD k + ctau a x n k

theorem cM_nonneg (k : ℕ) : 0 ≤ cM a x n k := by
  induction k with
  | zero => simp [cM]
  | succ k ih => simp only [cM]; positivity

/-! ### The conditions -/

/-- The conditions of the bound: finite coefficients and `x`, `|x| ≤ 2^996`, `4 n u ≤ 1`, and
`(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j) ≤ 2^996` with `w = max(1, |x|)`. -/
structure CompCond : Prop where
  size : a.size < 2 ^ 64
  pos : 0 < a.size
  deg : 4 * degree a * unit ≤ 1
  coef : ∀ w ∈ a, Finite w.toBits
  fx : Finite x.toBits
  xb : |v x| ≤ 2 ^ 996
  bound : (1 + gamma (2 * degree a)) * (wSum a (v x) +
    eta * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) ≤ 2 ^ 996

variable {a x}

theorem CompCond.deg2 (hc : CompCond a x) : 2 * degree a * unit < 1 := by
  have := hc.deg
  have : 0 ≤ (degree a : ℝ) * unit := by unfold unit; positivity
  linarith

theorem CompCond.gamma_le_one (hc : CompCond a x) : gamma (2 * degree a) ≤ 1 := by
  have h := hc.deg
  unfold gamma
  push_cast
  have h1 : 2 * (degree a : ℝ) * unit ≤ 1 / 2 := by linarith
  have h0 : 0 ≤ 2 * (degree a : ℝ) * unit := by unfold unit; positivity
  rw [div_le_one (by linarith)]
  linarith

theorem CompCond.gamma_nonneg (hc : CompCond a x) : 0 ≤ gamma (2 * degree a) := by
  have h := hc.deg
  unfold gamma
  push_cast
  have h0 : 0 ≤ 2 * (degree a : ℝ) * unit := by unfold unit; positivity
  exact div_nonneg h0 (by linarith)

/-- Every state of Horner's rule and its bound stay at most `2^996`. -/
theorem CompCond.state_le (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    (1 + u) ^ (2 * k) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k + under (v x) k ≤
      2 ^ 996 := by
  refine le_trans ?_ hc.bound
  have h0 := hc.pos
  have hn := hc.deg2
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
  have h1 := mul_le_mul_of_nonneg_left hH hPk
  have h2 := mul_le_mul_of_nonneg_left hSk (mul_nonneg hPk hη)
  have h3 := mul_le_mul_of_nonneg_right (hP.trans hg) hW
  have h4 := mul_le_mul_of_nonneg_right (hP.trans hg) (mul_nonneg hη hS1)
  unfold wSum at *
  nlinarith

/-- The states of Horner's rule are finite and within the bound of `hstate_finite`. -/
theorem CompCond.states (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    Finite (hstate a x (a.size - 1) k).toBits ∧
      |v (hstate a x (a.size - 1) k) - hseq (coeffs a) (a.size - 1) (v x) k| ≤
        ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k +
          under (v x) k :=
  hstate_finite a x (by have := hc.pos; omega) hc.coef hc.fx
    (fun j hj => lt_of_le_of_lt (hc.state_le j hj) (by norm_num)) k hk

theorem CompCond.state_abs (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    |v (hstate a x (a.size - 1) k)| ≤
      (1 + u) ^ (2 * k) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k + under (v x) k := by
  have h := (hc.states k hk).2
  have := abs_hseq_le (coeffs a) (a.size - 1) (v x) k
  have := abs_sub_abs_le_abs_sub (v (hstate a x (a.size - 1) k)) (hseq (coeffs a) (a.size - 1) (v x) k)
  linarith

/-- `|x| |sₖ|` is at most the bound of the next state. -/
theorem CompCond.prod_abs (hc : CompCond a x) (k : ℕ) (hk : k < a.size - 1) :
    |v x| * |v (hstate a x (a.size - 1) k)| ≤
      (1 + u) ^ (2 * k) * (|v x| * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k) +
        |v x| * under (v x) k := by
  have := mul_le_mul_of_nonneg_left (hc.state_abs k hk.le) (abs_nonneg (v x))
  linarith

theorem under_mono (y : ℝ) (k : ℕ) : |y| * under y k ≤ under y (k + 1) := by
  rw [under_succ]
  have hu := u_nonneg
  have hη := η_nonneg
  have h0 := under_nonneg y k
  have h2 : 0 ≤ |y| * under y k := by positivity
  have h1 : |y| * under y k ≤ (1 + u) * (1 + u) * (|y| * under y k) :=
    le_mul_of_one_le_left h2 (by nlinarith)
  have h3 : 0 ≤ (1 + u) * η := by positivity
  linarith

theorem CompCond.prod_le (hc : CompCond a x) (k : ℕ) (hk : k < a.size - 1) :
    |v x| * |v (hstate a x (a.size - 1) k)| ≤ 2 ^ 996 := by
  refine (hc.prod_abs k hk).trans (le_trans ?_ (hc.state_le (k + 1) (by omega)))
  have hu := u_nonneg
  have hs := hseq_succ (fun i => |coeffs a i|) (a.size - 1) |v x| hk
  have hT0 := hseq_nonneg (coeffs a) (a.size - 1) (v x) k
  have hP : (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * (k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
  have hm := under_mono (v x) k
  rw [hs]
  have h1 : (1 + u) ^ (2 * k) * (|v x| * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k) ≤
      (1 + u) ^ (2 * (k + 1)) * (|v x| * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k +
        |coeffs a (a.size - 1 - 1 - k)|) := by
    have : 0 ≤ |v x| * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k := by positivity
    have : 0 ≤ (1 + u) ^ (2 * (k + 1)) * |coeffs a (a.size - 1 - 1 - k)| := by positivity
    nlinarith
  linarith

/-- The step facts of `eft_step` at step `k < n`. -/
theorem CompCond.step (hc : CompCond a x) (k : ℕ) (hk : k < a.size - 1) :
    Finite (twoProduct x (chState a x (a.size - 1) k).1).2.toBits ∧
      Finite (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2.toBits ∧
      |ctau a x (a.size - 1) k| ≤ 1 / 2 ^ 1073 ∧
      v (hstate a x (a.size - 1) (k + 1)) + tse a x (a.size - 1) k =
        v (x * hstate a x (a.size - 1) k) + coeffs a (a.size - 1 - 1 - k) ∧
      |tpe a x (a.size - 1) k| ≤ u * (|v x| * |v (hstate a x (a.size - 1) k)|) + η + 1 / 2 ^ 1073 ∧
      |tse a x (a.size - 1) k| ≤
        u * ((1 + u) * (|v x| * |v (hstate a x (a.size - 1) k)|) + η +
          |coeffs a (a.size - 1 - 1 - k)|) := by
  have hget : Finite a[a.size - 1 - 1 - k]!.toBits := by
    rw [getElem!_pos a _ (by omega)]; exact hc.coef _ (Array.getElem_mem (by omega))
  obtain ⟨fS, -⟩ := hc.states k hk.le
  obtain ⟨fS', -⟩ := hc.states (k + 1) (by omega)
  have hsb : |v (hstate a x (a.size - 1) k)| ≤ 2 ^ 996 :=
    (hc.state_abs k hk.le).trans (hc.state_le k hk.le)
  have hxs : |v x * v (hstate a x (a.size - 1) k)| ≤ 2 ^ 996 := by
    rw [abs_mul]; exact hc.prod_le k hk
  rw [chState_fst]
  have hf : Finite (x * hstate a x (a.size - 1) k + a[a.size - 1 - 1 - k]!).toBits := fS'
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := eft_step hc.fx fS hget hc.xb hsb hxs hf
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · unfold ctau tpe; rw [chState_fst]; exact h3
  · unfold tse; rw [chState_fst]; exact h4
  · unfold tpe; rw [chState_fst, ← abs_mul]; exact h5
  · unfold tse; rw [chState_fst, ← abs_mul]; exact h6

/-! ### The exact sum -/

/-- The exact partial sums are the computed state plus the corrections' value less the products'
deviations. -/
theorem CompCond.hseq_split (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    hseq (coeffs a) (a.size - 1) (v x) k =
      v (hstate a x (a.size - 1) k) + cE a x (a.size - 1) k - cD a x (a.size - 1) k := by
  induction k with
  | zero => simp [hseq_zero, cE, cD, hstate, v, coeffs]
  | succ k ih =>
    have ih := ih (by omega)
    obtain ⟨-, -, -, h4, -, -⟩ := hc.step k (by omega)
    rw [hseq_succ _ _ _ (show k < a.size - 1 by omega), ih]
    simp only [cE, cD, ctau, cq]
    rw [chState_fst]
    have hm : v (x * hstate a x (a.size - 1) k) = v (x * hstate a x (a.size - 1) k) := rfl
    linarith

theorem cD_bound (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    |cD a x (a.size - 1) k| ≤ 1 / 2 ^ 1073 * ∑ j ∈ Finset.range k, |v x| ^ j := by
  induction k with
  | zero => simp [cD]
  | succ k ih =>
    have ih := ih (by omega)
    obtain ⟨-, -, h3, -, -, -⟩ := hc.step k (by omega)
    simp only [cD]
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    have e : ∑ j ∈ Finset.range k, |v x| ^ (j + 1) = |v x| * ∑ j ∈ Finset.range k, |v x| ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [e]
    calc |v x * cD a x (a.size - 1) k + ctau a x (a.size - 1) k|
        ≤ |v x| * |cD a x (a.size - 1) k| + |ctau a x (a.size - 1) k| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |v x| * (1 / 2 ^ 1073 * ∑ j ∈ Finset.range k, |v x| ^ j) + 1 / 2 ^ 1073 :=
          add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _)) h3
      _ = _ := by ring

/-! ### The corrections' magnitudes -/

/-- The underflow terms of the correction of step `k`. -/
noncomputable def Uq (y : ℝ) (k : ℕ) : ℝ :=
  u * (2 + u) * (|y| * under y k) + (1 + u) * η + 1 / 2 ^ 1073

/-- Their Horner value at `|y|`. -/
noncomputable def Mu (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => |y| * Mu y k + Uq y k

theorem Uq_nonneg (y : ℝ) (k : ℕ) : 0 ≤ Uq y k := by
  unfold Uq; have := u_nonneg; have := η_nonneg; have := under_nonneg y k; positivity

theorem Mu_nonneg (y : ℝ) (k : ℕ) : 0 ≤ Mu y k := by
  induction k with
  | zero => simp [Mu]
  | succ k ih => simp only [Mu]; have := Uq_nonneg y k; positivity

theorem Mu_le (y : ℝ) (k : ℕ) :
    Mu y k ≤ ((1 + u) * η + 1 / 2 ^ 1073 + u * (2 + u) * k * (1 + u) ^ (2 * k) * η) *
      ∑ j ∈ Finset.range k, |y| ^ j := by
  have hu := u_nonneg
  have hη := η_nonneg
  induction k with
  | zero => simp [Mu]
  | succ k ih =>
    simp only [Mu, Uq]
    have hU := under_le y k
    set S := ∑ j ∈ Finset.range k, |y| ^ j
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    have hS1 : ∑ j ∈ Finset.range (k + 1), |y| ^ j = 1 + |y| * S := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hS1]
    have hP : (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * (k + 1)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hy := abs_nonneg y
    have hyS : 0 ≤ |y| * S := by positivity
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have c1 : 0 ≤ u * (2 + u) := by positivity
    have a1 := mul_le_mul_of_nonneg_left ih hy
    have a2 : u * (2 + u) * (|y| * under y k) ≤ u * (2 + u) * (|y| * ((1 + u) ^ (2 * k) * η * S)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hy) c1
    have a3 : u * (2 + u) * k * (1 + u) ^ (2 * k) * η * (|y| * S) ≤
        u * (2 + u) * k * (1 + u) ^ (2 * (k + 1)) * η * (1 + |y| * S) := by
      have : 0 ≤ u * (2 + u) * k * η := by positivity
      have h1 : (1 + u) ^ (2 * k) * (|y| * S) ≤ (1 + u) ^ (2 * (k + 1)) * (1 + |y| * S) :=
        mul_le_mul hP (by linarith) hyS (by positivity)
      nlinarith
    have a4 : u * (2 + u) * (1 + u) ^ (2 * k) * η * (|y| * S) ≤
        u * (2 + u) * (1 + u) ^ (2 * (k + 1)) * η * (1 + |y| * S) := by
      have : 0 ≤ u * (2 + u) * η := by positivity
      have h1 : (1 + u) ^ (2 * k) * (|y| * S) ≤ (1 + u) ^ (2 * (k + 1)) * (1 + |y| * S) :=
        mul_le_mul hP (by linarith) hyS (by positivity)
      nlinarith
    push_cast
    nlinarith

theorem abs_cE_le (k : ℕ) : |cE a x n k| ≤ cM a x n k := by
  induction k with
  | zero => simp [cE, cM]
  | succ k ih =>
    simp only [cE, cM]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left ih (abs_nonneg (v x))
    linarith

theorem CompCond.cq_le (hc : CompCond a x) (k : ℕ) (hk : k < a.size - 1) :
    |cq a x (a.size - 1) k| ≤
      ((1 + u) ^ (2 * (k + 1)) - (1 + u) ^ (2 * k)) *
          hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) + Uq (v x) k := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hc.step k hk
  have hp := hc.prod_abs k hk
  have hu := u_nonneg
  have hη := η_nonneg
  set XS := |v x| * |v (hstate a x (a.size - 1) k)|
  set T := hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k
  set m := |coeffs a (a.size - 1 - 1 - k)|
  have hs := hseq_succ (fun i => |coeffs a i|) (a.size - 1) |v x| hk
  rw [hs]
  have hP1 : 1 ≤ (1 + u) ^ (2 * k) := one_le_pow₀ (by linarith)
  have e : (1 + u) ^ (2 * (k + 1)) - (1 + u) ^ (2 * k) = u * (2 + u) * (1 + u) ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
  rw [e]
  have hq : |cq a x (a.size - 1) k| ≤ |tpe a x (a.size - 1) k| + |tse a x (a.size - 1) k| :=
    abs_add_le _ _
  have hm0 : 0 ≤ m := abs_nonneg _
  have c1 : 0 ≤ u * (2 + u) := by positivity
  have b1 := mul_le_mul_of_nonneg_left hp c1
  have b2 : u * m ≤ u * (2 + u) * (1 + u) ^ (2 * k) * m := by
    have : u ≤ u * (2 + u) * (1 + u) ^ (2 * k) := by
      have : u * 1 ≤ u * ((2 + u) * (1 + u) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hu
      linarith
    exact mul_le_mul_of_nonneg_right this hm0
  unfold Uq
  nlinarith

theorem CompCond.cM_le (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    cM a x (a.size - 1) k ≤
      ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k + Mu (v x) k := by
  induction k with
  | zero => simp [cM, Mu]
  | succ k ih =>
    have ih := ih (by omega)
    have hq := hc.cq_le k (by omega)
    simp only [cM, Mu]
    have hu := u_nonneg
    have hs := hseq_succ (fun i => |coeffs a i|) (a.size - 1) |v x| (show k < a.size - 1 by omega)
    have hT := hseq_nonneg (coeffs a) (a.size - 1) (v x) k
    have hP1 : 1 ≤ (1 + u) ^ (2 * k) := one_le_pow₀ (by linarith)
    have a1 := mul_le_mul_of_nonneg_left ih (abs_nonneg (v x))
    have a2 : ((1 + u) ^ (2 * k) - 1) * (|v x| * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| k) ≤
        ((1 + u) ^ (2 * k) - 1) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) := by
      rw [hs]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (coeffs a (a.size - 1 - 1 - k))])
        (by linarith)
    nlinarith

/-- `η Σ_{j<k} |x|^j ≤ 2^996` and the states' bound at `k ≤ n`. -/
theorem CompCond.eta_sum (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    η * ∑ j ∈ Finset.range k, |v x| ^ j ≤ 2 ^ 996 := by
  have h := hc.bound
  have hg := hc.gamma_nonneg
  have hη := η_nonneg
  have hW : 0 ≤ wSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
  have hS : ∑ j ∈ Finset.range k, |v x| ^ j ≤
      ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j := by
    refine (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |v x|) j).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by
      unfold degree; omega)) fun _ _ _ => by positivity
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [eta_eq] at h
  have h1 : η * ∑ j ∈ Finset.range k, |v x| ^ j ≤
      η * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j := mul_le_mul_of_nonneg_left hS hη
  have h2 : wSum a (v x) + η * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j ≤
      (1 + gamma (2 * degree a)) * (wSum a (v x) +
        η * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  linarith

theorem CompCond.Mu_small (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    Mu (v x) k ≤ 2 ^ 999 := by
  refine (Mu_le (v x) k).trans ?_
  have he := hc.eta_sum k hk
  have hg := hc.gamma_le_one
  have hu := u_nonneg
  have hη := η_nonneg
  have hS : 0 ≤ ∑ j ∈ Finset.range k, |v x| ^ j := Finset.sum_nonneg fun _ _ => by positivity
  have hP : (1 + u) ^ (2 * k) ≤ 2 := by
    have := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hc.deg2)
    have : (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * degree a) :=
      pow_le_pow_right₀ (by linarith) (by unfold degree; omega)
    linarith
  have hk' : u * (2 + u) * k ≤ 1 := by
    have h4 := hc.deg
    have hkd : (k : ℝ) ≤ degree a := by unfold degree; exact_mod_cast hk
    have hunit : unit = u := by rw [u_eq]; rfl
    rw [hunit] at h4
    have hu1 : u ≤ 1 := by rw [u_eq]; norm_num
    have h1 : u * k ≤ u * degree a := mul_le_mul_of_nonneg_left hkd hu
    have h2 : u * (u * k) ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hu
    have e : u * (2 + u) * k = 2 * (u * k) + u * (u * k) := by ring
    rw [e]
    linarith
  have hc1 : (1 + u) * η + 1 / 2 ^ 1073 + u * (2 + u) * k * (1 + u) ^ (2 * k) * η ≤ 8 * η := by
    have h5 : u * (2 + u) * k * (1 + u) ^ (2 * k) ≤ 1 * 2 :=
      mul_le_mul hk' hP (by positivity) (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 hη
    have h7 : (1 : ℝ) / 2 ^ 1073 = 4 * η := by rw [η_eq]; norm_num
    have hu1 : u ≤ 1 := by rw [u_eq]; norm_num
    have h8 : u * η ≤ 1 * η := mul_le_mul_of_nonneg_right hu1 hη
    linarith
  have := mul_le_mul_of_nonneg_right hc1 hS
  have h9 : 8 * η * ∑ j ∈ Finset.range k, |v x| ^ j ≤ 8 * 2 ^ 996 := by linarith
  linarith [show (8 : ℝ) * 2 ^ 996 ≤ 2 ^ 999 by norm_num]

/-! ### The correction -/

theorem CompCond.corr (hc : CompCond a x) (k : ℕ) (hk : k ≤ a.size - 1) :
    Finite (chState a x (a.size - 1) k).2.toBits ∧
      |v (chState a x (a.size - 1) k).2 - cE a x (a.size - 1) k| ≤
        ((1 + u) ^ (2 * k) - 1) * cM a x (a.size - 1) k + under (v x) k := by
  have hu := u_nonneg
  have hη := η_nonneg
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · show Finite (0.0 : Float).toBits
      rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide
    · show |v 0.0 - 0| ≤ _
      simp [v_zero, cM, under_zero]
  | succ k ih =>
    obtain ⟨fC, eC⟩ := ih (by omega)
    obtain ⟨f1, f2, -, -, -, -⟩ := hc.step k (by omega)
    have hq := hc.cq_le k (by omega)
    have hMk := hc.cM_le k (by omega)
    have hMk1 := hc.cM_le (k + 1) hk
    have hst := hc.state_le (k + 1) hk
    have hMu := hc.Mu_small (k + 1) hk
    have hMu0 := Mu_nonneg (v x) (k + 1)
    have hg := hc.gamma_le_one
    have hP2 : (1 + u) ^ (2 * (k + 1)) ≤ 2 := by
      have := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hc.deg2)
      have : (1 + u) ^ (2 * (k + 1)) ≤ (1 + u) ^ (2 * degree a) :=
        pow_le_pow_right₀ (by linarith) (by unfold degree; omega)
      linarith
    have hT1 := hseq_nonneg (coeffs a) (a.size - 1) (v x) (k + 1)
    have hU1 := under_nonneg (v x) (k + 1)
    have hUq := Uq_nonneg (v x) k
    -- the float `b = π + σ`
    have hcq : v (twoProduct x (chState a x (a.size - 1) k).1).2 +
        v (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2 =
        cq a x (a.size - 1) k := rfl
    have hP1 : (1 + u) ^ (2 * k) ≤ (1 + u) ^ (2 * (k + 1)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hcqb : |cq a x (a.size - 1) k| ≤ 2 ^ 1000 := by
      have h1 : ((1 + u) ^ (2 * (k + 1)) - (1 + u) ^ (2 * k)) *
          hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) ≤
          (1 + u) ^ (2 * (k + 1)) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) := by
        have : 0 ≤ (1 + u) ^ (2 * k) := by positivity
        nlinarith
      have h2 : Uq (v x) k ≤ Mu (v x) (k + 1) := by
        simp only [Mu]; have := Mu_nonneg (v x) k; nlinarith [abs_nonneg (v x)]
      linarith
    have fb : Finite ((twoProduct x (chState a x (a.size - 1) k).1).2 +
        (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2).toBits :=
      fadd_finite f1 f2 (by rw [hcq]; linarith)
    have eb := fadd_rel f1 f2 fb
    rw [hcq] at eb
    have hb : |v ((twoProduct x (chState a x (a.size - 1) k).1).2 +
        (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2) -
          cq a x (a.size - 1) k| ≤ ((1 + u) - 1) * |cq a x (a.size - 1) k| + 0 := by linarith
    have hE := abs_cE_le (a := a) (x := x) (a.size - 1) k
    have hρ1 : 1 ≤ (1 + u) ^ (2 * k) := one_le_pow₀ (by linarith)
    have hM0 := cM_nonneg a x (a.size - 1) k
    -- the bound of the next step
    have key : (1 + u) ^ 2 * (1 + u) ^ (2 * k) * (|v x| * cM a x (a.size - 1) k) +
        (1 + u) * (1 + u) * |cq a x (a.size - 1) k| +
        (1 + u) * (η + (1 + u) * |v x| * under (v x) k + 0) ≤
        (1 + u) ^ (2 * (k + 1)) * cM a x (a.size - 1) (k + 1) + under (v x) (k + 1) := by
      simp only [cM]
      rw [under_succ]
      have e2 : (1 + u) ^ 2 * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1)) := by
        rw [← pow_add]; ring_nf
      rw [e2]
      have : (1 + u) * (1 + u) ≤ (1 + u) ^ (2 * (k + 1)) := by
        rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by omega)
      have := mul_le_mul_of_nonneg_right this (abs_nonneg (cq a x (a.size - 1) k))
      nlinarith
    have hfin : Finite (x * (chState a x (a.size - 1) k).2 +
        ((twoProduct x (chState a x (a.size - 1) k).1).2 +
          (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2)).toBits := by
      refine fma_step_finite (R := cE a x (a.size - 1) k) (B := cq a x (a.size - 1) k)
        (MR := cM a x (a.size - 1) k) (MB := |cq a x (a.size - 1) k|) (ρ := (1 + u) ^ (2 * k))
        (σ := 1 + u) (γ := under (v x) k) (δ := 0) hc.fx fC fb eC hE hρ1 (under_nonneg _ _) hb
        le_rfl (by linarith) le_rfl (lt_of_le_of_lt key ?_)
      have : (1 + u) ^ (2 * (k + 1)) * cM a x (a.size - 1) (k + 1) ≤ 2 * (2 * 2 ^ 996 + 2 ^ 999) := by
        have h1 : cM a x (a.size - 1) (k + 1) ≤ 2 * 2 ^ 996 + 2 ^ 999 := by
          have : ((1 + u) ^ (2 * (k + 1)) - 1) *
              hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) ≤
              2 * (2 ^ 996) := by
            have h3 : hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) ≤ 2 ^ 996 := by
              have : hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) ≤
                  (1 + u) ^ (2 * (k + 1)) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) :=
                le_mul_of_one_le_left hT1 (one_le_pow₀ (by linarith))
              linarith
            nlinarith
          linarith
        have := cM_nonneg a x (a.size - 1) (k + 1)
        nlinarith
      have : under (v x) (k + 1) ≤ 2 ^ 996 := by
        have : 0 ≤ (1 + u) ^ (2 * (k + 1)) * hseq (fun i => |coeffs a i|) (a.size - 1) |v x| (k + 1) :=
          by positivity
        linarith
      linarith [show (2 : ℝ) * (2 * 2 ^ 996 + 2 ^ 999) + 2 ^ 996 < 2 ^ 1024 - 2 ^ 970 by norm_num]
    have herr := fma_step (R := cE a x (a.size - 1) k) (B := cq a x (a.size - 1) k)
      (MR := cM a x (a.size - 1) k) (MB := |cq a x (a.size - 1) k|) (ρ := (1 + u) ^ (2 * k))
      (σ := 1 + u) (γ := under (v x) k) (δ := 0) hc.fx fC fb eC hE hb le_rfl hfin
    refine ⟨hfin, ?_⟩
    show |v (x * (chState a x (a.size - 1) k).2 +
        ((twoProduct x (chState a x (a.size - 1) k).1).2 +
          (twoSum (x * (chState a x (a.size - 1) k).1) a[a.size - 1 - 1 - k]!).2)) -
        (v x * cE a x (a.size - 1) k + cq a x (a.size - 1) k)| ≤ _
    refine herr.trans ?_
    simp only [cM]
    rw [under_succ]
    have e2 : (1 + u) ^ 2 * (1 + u) ^ (2 * k) = (1 + u) ^ (2 * (k + 1)) := by
      rw [← pow_add]; ring_nf
    rw [e2]
    have h3 : (1 + u) * (1 + u) - 1 ≤ (1 + u) ^ (2 * (k + 1)) - 1 := by
      have : (1 + u) * (1 + u) ≤ (1 + u) ^ (2 * (k + 1)) := by
        rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have := mul_le_mul_of_nonneg_right h3 (abs_nonneg (cq a x (a.size - 1) k))
    nlinarith

/-! ### The bound -/

theorem gamma_conv (k : ℕ) (hk : k * unit < 1) :
    (1 + u) * ((1 + u) ^ k - 1) ≤ gamma k := by
  have hu : (k : ℝ) * Library.Numerics.ErrorFree.Spec.u < 1 := by
    unfold Library.Numerics.ErrorFree.Spec.u; unfold unit at hk; exact hk
  have h := Library.Numerics.ErrorFree.Dot2Proof.one_add_gamma' k hu
  unfold Library.Numerics.ErrorFree.Spec.gamma Library.Numerics.ErrorFree.Spec.u at h
  rw [u_eq]
  unfold gamma unit
  exact h

/-- The final arithmetic of the bound of compensated Horner, over real numbers: the value `Sv`, the
computed correction `C`, its exact value `E`, the products' deviations `D`, and the bounds of
`corr`, `cM_le`, `Mu_le`, `under_le`, and `cD_bound`. -/
theorem comp_final {r Sv C E D p A S g γ Mu U M : ℝ}
    (hr : |r - (Sv + C)| ≤ u * |Sv + C|) (hid : p = Sv + E - D) (hCE : |C - E| ≤ g * M + U)
    (hM : M ≤ g * A + Mu) (hMu : Mu ≤ 1 / 2 ^ 1072 * S) (hU : U ≤ 2 * (1 / 2 ^ 1075) * S)
    (hD : |D| ≤ 1 / 2 ^ 1073 * S) (hg : g ≤ γ) (hgc : (1 + u) * g ≤ γ) (hg0 : 0 ≤ g)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hMu0 : 0 ≤ Mu) (hU0 : 0 ≤ U) :
    |r - p| ≤ u * |p| + γ ^ 2 * A + (1 + γ) * (1 / 2 ^ 1071) * S := by
  have hu := u_nonneg
  have hu2 : u ≤ 1 := by rw [u_eq]; norm_num
  have hsum : |Sv + C| ≤ |p| + |C - E| + |D| := by
    have : Sv + C = p + ((C - E) + D) := by rw [hid]; ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (C - E) D])
  have h1 : |r - p| ≤ u * |p| + (1 + u) * (|C - E| + |D|) := by
    have e : r - p = (r - (Sv + C)) + ((C - E) + D) := by rw [hid]; ring
    rw [e]
    have := abs_add_le (r - (Sv + C)) ((C - E) + D)
    have := abs_add_le (C - E) D
    have := mul_le_mul_of_nonneg_left hsum hu
    linarith
  refine h1.trans ?_
  have hγ0 : 0 ≤ γ := hg0.trans hg
  have hgM : g * M ≤ g * (g * A + Mu) := mul_le_mul_of_nonneg_left hM hg0
  have hgg : (1 + u) * g * g ≤ γ * γ := mul_le_mul hgc hg hg0 hγ0
  have hggA := mul_le_mul_of_nonneg_right hgg hA
  have hgMu : g * Mu ≤ γ * (1 / 2 ^ 1072 * S) := mul_le_mul hg hMu hMu0 hγ0
  have hcS : 0 ≤ 1 / 2 ^ 1072 * S := by positivity
  have hrest : g * Mu + U + |D| ≤ (γ + 3 / 4) * (1 / 2 ^ 1072 * S) := by
    have : (1 : ℝ) / 2 ^ 1073 * S = 1 / 2 * (1 / 2 ^ 1072 * S) := by ring
    have : 2 * (1 / 2 ^ 1075 : ℝ) * S = 1 / 4 * (1 / 2 ^ 1072 * S) := by ring
    linarith
  have hrest0 : 0 ≤ g * Mu + U + |D| := by
    have := mul_nonneg hg0 hMu0
    have := abs_nonneg D
    linarith
  have hr2 := mul_le_mul (show 1 + u ≤ 2 by linarith) hrest hrest0 (by norm_num)
  have e2 : (1 : ℝ) / 2 ^ 1071 = 2 * (1 / 2 ^ 1072) := by norm_num
  have hCE' := mul_le_mul_of_nonneg_left hCE (by linarith : (0 : ℝ) ≤ 1 + u)
  have hgM' := mul_le_mul_of_nonneg_left hgM (by linarith : (0 : ℝ) ≤ 1 + u)
  rw [e2]
  nlinarith

/-- **Compensated Horner.**  For finite coefficients and a finite `x` with `|x| ≤ 2^996`,
`4 n u ≤ 1`, and `(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j) ≤ 2^996`, where `w = max(1, |x|)`,
`compHorner a x` is finite and lies within
`u |p(x)| + γ_{2n}² Σᵢ |aᵢ| |x|^i + (1 + γ_{2n}) 2^-1071 Σ_{j<n} |x|^j` of `p(x)`. -/
theorem compHorner_error (a : Array Float) (x : Float) (hs : a.size < 2 ^ 64)
    (hn : 4 * degree a * unit ≤ 1) (ha : ∀ w ∈ a, Finite w.toBits) (hx : Finite x.toBits)
    (hxb : |v x| ≤ 2 ^ 996)
    (hT : (1 + gamma (2 * degree a)) * (wSum a (v x) +
      eta * ∑ j ∈ Finset.range (degree a), max 1 |v x| ^ j) ≤ 2 ^ 996) :
    Finite (compHorner a x).toBits ∧
      |v (compHorner a x) - (poly a).eval (v x)| ≤
        unit * |(poly a).eval (v x)| + gamma (2 * degree a) ^ 2 * absSum a (v x) +
          (1 + gamma (2 * degree a)) * (1 / 2 ^ 1071) *
            ∑ j ∈ Finset.range (degree a), |v x| ^ j := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hp : poly a = 0 := by simp [poly, h0]
    have hd : degree a = 0 := by simp [degree, h0]
    simp only [compHorner, hz, beq_self_eq_true, ite_true, hp, Polynomial.eval_zero, hd]
    refine ⟨?_, ?_⟩
    · rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide
    · simp [v_zero, absSum, h0]
  have hc : CompCond a x := ⟨hs, h0, hn, ha, hx, hxb, hT⟩
  set n := a.size - 1 with hn_def
  have hdeg : degree a = n := rfl
  have hu := u_nonneg
  have hη := η_nonneg
  have hg0 := hc.gamma_nonneg
  have hg1 := hc.gamma_le_one
  rw [hdeg] at hg0 hg1
  obtain ⟨fS, -⟩ := hc.states n le_rfl
  obtain ⟨fC, eC⟩ := hc.corr n le_rfl
  have hSn := hc.state_abs n le_rfl
  have hstn := hc.state_le n le_rfl
  have hMn := hc.cM_le n le_rfl
  have hMun := Mu_le (v x) n
  have hDn := cD_bound hc n le_rfl
  have hsplit := hc.hseq_split n le_rfl
  rw [hseq_poly a h0] at hsplit
  rw [hseq_abs a h0] at hMn hSn hstn
  have hUn := under_le (v x) n
  set S := ∑ j ∈ Finset.range n, |v x| ^ j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  set g := (1 + u) ^ (2 * n) - 1
  have hg : g ≤ gamma (2 * n) := gamma_ge (2 * n) (by push_cast; rw [← hdeg]; exact hc.deg2)
  have hgc : (1 + u) * g ≤ gamma (2 * n) :=
    gamma_conv (2 * n) (by push_cast; rw [← hdeg]; exact hc.deg2)
  have hgnn : 0 ≤ g := by
    have : 1 ≤ (1 + u) ^ (2 * n) := one_le_pow₀ (by linarith); simp only [g]; linarith
  have hP : (1 + u) ^ (2 * n) ≤ 2 := by
    have := pow_le_one_add_gamma (2 * degree a) (by push_cast; exact hc.deg2)
    rw [hdeg] at this; linarith
  have hA : 0 ≤ absSum a (v x) := Finset.sum_nonneg fun _ _ => by positivity
  have hMu0 := Mu_nonneg (v x) n
  have hM0 := cM_nonneg a x n n
  -- `|Mu n| ≤ 2^-1072 S`
  have hMuS : Mu (v x) n ≤ 1 / 2 ^ 1072 * S := by
    refine hMun.trans ?_
    have hk' : u * (2 + u) * n ≤ 1 := by
      have h4 := hc.deg
      have hunit : unit = u := by rw [u_eq]; rfl
      rw [hunit, hdeg] at h4
      have hu1 : u ≤ 1 / 2 ^ 53 := le_of_eq u_eq
      nlinarith
    have h1 : (1 + u) * η + 1 / 2 ^ 1073 + u * (2 + u) * n * (1 + u) ^ (2 * n) * η ≤ 1 / 2 ^ 1072 := by
      rw [η_eq]
      have : u ≤ 1 / 2 ^ 53 := le_of_eq u_eq
      have h5 : u * (2 + u) * n * (1 + u) ^ (2 * n) ≤ 2 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hS0
  -- the computed sum
  have hCabs : |v (chState a x n n).2| ≤ 2 ^ 1002 := by
    have hE := abs_cE_le (a := a) (x := x) n n
    have hMb : cM a x n n ≤ 2 ^ 1000 := by
      have := hc.Mu_small n le_rfl
      have : g * absSum a (v x) ≤ 2 * 2 ^ 996 := by
        have : absSum a (v x) ≤ 2 ^ 996 := by
          have : absSum a (v x) ≤ (1 + u) ^ (2 * n) * absSum a (v x) :=
            le_mul_of_one_le_left hA (one_le_pow₀ (by linarith))
          have := under_nonneg (v x) n
          linarith
        nlinarith
      linarith
    have : under (v x) n ≤ 2 ^ 996 := by
      have : 0 ≤ (1 + u) ^ (2 * n) * absSum a (v x) := by positivity
      linarith
    have hgM : g * cM a x n n ≤ 1 * 2 ^ 1000 := mul_le_mul (hg.trans hg1) hMb hM0 (by norm_num)
    have := abs_sub_abs_le_abs_sub (v (chState a x n n).2) (cE a x n n)
    linarith
  have hSabs : |v (hstate a x n n)| ≤ 2 ^ 996 := hSn.trans hstn
  have hfin : Finite ((chState a x n n).1 + (chState a x n n).2).toBits := by
    rw [chState_fst]
    refine fadd_finite fS fC ?_
    have := abs_add_le (v (hstate a x n n)) (v (chState a x n n).2)
    linarith [show (2 : ℝ) ^ 996 + 2 ^ 1002 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  rw [compHorner_eq a x h0 hs]
  refine ⟨hfin, ?_⟩
  have er := fadd_rel (by rw [chState_fst]; exact fS) fC hfin
  rw [chState_fst] at er ⊢
  have hunit : unit = u := by rw [u_eq]; rfl
  rw [hunit, hdeg]
  have hCE : |v (chState a x n n).2 - cE a x n n| ≤
      g * cM a x n n + under (v x) n := eC
  have hU2 : under (v x) n ≤ 2 * (1 / 2 ^ 1075) * S := by
    have := mul_le_mul_of_nonneg_right hP (mul_nonneg hη hS0)
    rw [η_eq] at this hUn
    linarith
  exact comp_final er hsplit hCE hMn hMuS hU2 hDn hg hgc hgnn hA hS0 hMu0 (under_nonneg _ _)

end Library.Numerics.Polynomial
