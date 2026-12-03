module

public import Library.Numerics.ErrorFree.Product
public import Library.Numerics.ErrorFree.Program
public import Library.Numerics.Arithmetic.Fma.FmaTheorem
public import LeanExe.ProofKit.F64Bits

@[expose] public section

/-!
TwoProduct by the fused multiply-add: `p = a b` rounded and `e = fma (a, b, -p)`.  The software
`fma` is the nearest-even rounding of `a b - p` (`Fma.FmaTheorem.fma_toBits`), and `a b - p` is the
rounding error of a product.  Under the exponent condition, `a b` lies on the grid
`2 ^ (gx a + gx b)` in units of `2 ^ -2148`, at or above the least subnormal, the nearest word `p`
lies on that grid too, and `a b - p`, at most `2 ^ -53 |a b|`, has fewer than `2 ^ 53` steps of it,
so a word holds it and `e` is exact.  Without the condition, `a b` lies below `2 ^ -969`, so
`a b - p` lies below `2 ^ 53` units of `2 ^ -1074`, where the rounding of `e` errs by at most half
a unit: `|p + e - a b| ≤ 2 ^ -1075` for every finite `a` and `b` with a finite product.  There
`a b - p` is exact when `a b` is a multiple of `2 ^ -1074`, and a sum of two words is always such a
multiple, so `p + e = a b` holds exactly when `a b` lies on that grid.
-/

namespace Library.Numerics.ErrorFree.TwoProductFmaProof

open CodeLib.IEEE64 (value Finite not_nan_of_finite not_infinite_of_finite)
open LeanExe.ProofKit Grid RoundingMul Product Spec
open Library.Numerics.Arithmetic.Fma

set_option exponentiation.threshold 4096

/-- The value of the FMA reference of finite operands is the value of the reference of the exact
`a b + c`. -/
theorem value_reference (a b c : UInt64) (ha : Finite a) (hb : Finite b) (hc : Finite c) :
    value (FmaTheorem.fmaReference a b c) =
      value (F64SignedRounding.roundNearestEven (value a * value b + value c)) := by
  unfold FmaTheorem.fmaReference
  simp only [not_nan_of_finite ha, not_nan_of_finite hb, not_nan_of_finite hc,
    not_infinite_of_finite ha, not_infinite_of_finite hb, not_infinite_of_finite hc,
    Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases hv : value a * value b + value c = 0
  · rw [ite_eq_left hv, hv, Rounding.reference_zero]
    split_ifs
    · exact Rounding.value_signMask _
    · exact F64Magnitude.value_zero
  · rw [ite_eq_right hv]

theorem finite_reference (a b c : UInt64) (ha : Finite a) (hb : Finite b) (hc : Finite c)
    (hT : |value a * value b + value c| < T) : Finite (FmaTheorem.fmaReference a b c) := by
  unfold FmaTheorem.fmaReference
  simp only [not_nan_of_finite ha, not_nan_of_finite hb, not_nan_of_finite hc,
    not_infinite_of_finite ha, not_infinite_of_finite hb, not_infinite_of_finite hc,
    Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases hv : value a * value b + value c = 0
  · rw [ite_eq_left hv]
    split_ifs <;> (cases (Wasm.IEEE64.sign a != Wasm.IEEE64.sign b && Wasm.IEEE64.sign c) <;>
      (unfold CodeLib.IEEE64.Finite; decide))
  · rw [ite_eq_right hv]
    exact (Rounding.reference_nearest _ hT 0 (by unfold CodeLib.IEEE64.Finite; decide)).1

theorem neg_facts (p : Float) (hp : Finite p.toBits) :
    Finite (-p).toBits ∧ value (-p).toBits = -value p.toBits := by
  rw [F64Bits.toBits_neg]
  have hz : Finite (0x8000000000000000 : UInt64) := by unfold CodeLib.IEEE64.Finite; decide
  have hzv : value (0x8000000000000000 : UInt64) = 0 := Rounding.value_signMask true
  obtain ⟨hf, hv⟩ := sub_exact _ _ hz hp (by rw [hzv, zero_sub]; exact rep_neg (rep_word _ hp))
  rw [hzv, zero_sub] at hv
  exact ⟨hf, hv⟩

/-- The FMA TwoProduct: for finite `a` and `b` whose product lies below the overflow threshold,
`p` is the nearest-even rounding of `a b`, `e` is finite, `p + e` lies within `2 ^ -1075` of `a b`,
and `p + e = a b` exactly when `a b` is an integer multiple of `2 ^ -1074`. -/
theorem twoProductFma_spec (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hab : |val a * val b| < overflow) :
    Finite (twoProductFma a b).1.toBits ∧ val (twoProductFma a b).1 = rn (val a * val b) ∧
      Finite (twoProductFma a b).2.toBits ∧
      |val (twoProductFma a b).1 + val (twoProductFma a b).2 - val a * val b| ≤ 1 / 2 ^ 1075 ∧
      (val (twoProductFma a b).1 + val (twoProductFma a b).2 = val a * val b ↔
        ∃ k : ℤ, val a * val b = k / 2 ^ 1074) := by
  unfold twoProductFma val rn
  dsimp only
  rw [F64Bits.toBits_mul, FmaTheorem.fma_toBits]
  have hT : |value a.toBits * value b.toBits| < T := hab
  have hpf : Finite (Wasm.IEEE64.mul a.toBits b.toBits) := (finite_mul_iff _ _ ha hb).mpr hT
  have hpn := (mul_nearest _ _ ha hb hpf).2
  have hpv := value_mul _ _ ha hb
  have hpf' : Finite (a * b).toBits := by rw [F64Bits.toBits_mul]; exact hpf
  obtain ⟨hcf, hcv⟩ := neg_facts (a * b) hpf'
  rw [F64Bits.toBits_mul] at hcv
  -- `e` is the rounding of `y = a b - p`
  set y := value a.toBits * value b.toBits - value (Wasm.IEEE64.mul a.toBits b.toBits) with hy
  have hyc : value a.toBits * value b.toBits + value (-(a * b)).toBits = y := by
    rw [hcv]; ring
  have hev := value_reference a.toBits b.toBits _ ha hb hcf
  rw [hyc] at hev
  -- the exact case
  have hexact : Rep y → Finite (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) ∧
      value (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) = y := by
    intro hr
    obtain ⟨w, hw, hwv⟩ := hr
    have hyT : |y| < T := by rw [← hwv]; exact abs_lt_T w hw
    refine ⟨finite_reference _ _ _ ha hb hcf (by rw [hyc]; exact hyT), ?_⟩
    rw [hev]
    exact eq_of_nearest (fun v hv => (Rounding.reference_nearest _ hyT v hv).2) ⟨w, hw, hwv⟩
  -- the size of `y`
  have hlt : |value a.toBits * value b.toBits| <
      2 ^ (106 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148 := by
    rw [abs_mul]
    have h1 := word_lt a.toBits
    have h2 := word_lt b.toBits
    have e : (2 : ℝ) ^ (106 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148 =
        2 ^ (53 + gx a.toBits) / 2 ^ 1074 * (2 ^ (53 + gx b.toBits) / 2 ^ 1074) := by
      rw [show 106 + (gx a.toBits + gx b.toBits) = (53 + gx a.toBits) + (53 + gx b.toBits) by ring,
        pow_add, show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add]]
      ring
    rw [e]
    exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have hy_eq : |y| = |value (Wasm.IEEE64.mul a.toBits b.toBits) -
      value a.toBits * value b.toBits| := by rw [hy, abs_sub_comm]
  have hysize : |y| ≤ 1 / 2 ^ 53 * |value a.toBits * value b.toBits| ∨
      |y| ≤ 2 ^ 0 / 2 / 2 ^ 1074 := by
    by_cases hbig : 2 ^ 52 / 2 ^ 1074 ≤ |value a.toBits * value b.toBits|
    · left; rw [hy_eq]; exact nearest_rel _ _ hpn hT hbig
    · right
      push Not at hbig
      obtain ⟨q, ⟨w, hw, hwv⟩, hq⟩ := near_grid _ 0 (by norm_num)
        (lt_of_lt_of_le hbig (by gcongr <;> norm_num)) hT
      have := hpn w hw
      rw [hwv] at this
      rw [hy_eq]
      linarith
  have hyT : |y| < T := by
    rcases hysize with h | h
    · refine lt_of_le_of_lt h (lt_of_le_of_lt ?_ hT)
      have : (0 : ℝ) ≤ |value a.toBits * value b.toBits| := abs_nonneg _
      nlinarith [show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num]
    · exact lt_of_le_of_lt h (by rw [T_eq]; norm_num)
  have hef : Finite (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) :=
    finite_reference _ _ _ ha hb hcf (by rw [hyc]; exact hyT)
  have hen : Nearest (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) y := by
    intro v hv
    rw [hev]
    exact (Rounding.reference_nearest _ hyT v hv).2
  -- the exact case
  have hgab : OnGrid2 (value a.toBits * value b.toBits) (gx a.toBits + gx b.toBits) :=
    onGrid2_mul (onGrid_word _) (onGrid_word _)
  have hrep : 1074 ≤ gx a.toBits + gx b.toBits → Rep y := by
    intro hj
    have hg := onGrid_of_grid2 hgab hj
    have hpg := nearest_grid hpn hT hg
    have hyg : OnGrid y (gx a.toBits + gx b.toBits - 1074) := onGrid_sub hg hpg
    apply rep_of_grid2 (onGrid2_mono (onGrid2_of hyg) (by omega)) hj _ hyT
    rcases hysize with h | h
    · refine lt_of_le_of_lt h ?_
      have e : (2 : ℝ) ^ (53 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148 =
          1 / 2 ^ 53 * (2 ^ (106 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148) := by
        rw [show 106 + (gx a.toBits + gx b.toBits) = 53 + (53 + (gx a.toBits + gx b.toBits)) by
          ring, pow_add]
        ring
      rw [e]
      exact mul_lt_mul_of_pos_left hlt (by positivity)
    · refine lt_of_le_of_lt h ?_
      have : (2 : ℝ) ^ (53 + 1074) / 2 ^ 2148 ≤ 2 ^ (53 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      refine lt_of_lt_of_le ?_ this
      norm_num
  -- without the exponent condition `|y|` lies below `2 ^ 53` units
  have hy53 : ¬ 1074 ≤ gx a.toBits + gx b.toBits → |y| < 2 ^ (53 + 0) / 2 ^ 1074 := by
    intro hj
    rcases hysize with h | h
    · refine lt_of_le_of_lt h ?_
      have h1 : (2 : ℝ) ^ (106 + (gx a.toBits + gx b.toBits)) / 2 ^ 2148 ≤
          2 ^ (106 + 1073) / 2 ^ 2148 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have h2 : 1 / 2 ^ 53 * |value a.toBits * value b.toBits| <
          1 / 2 ^ 53 * (2 ^ (106 + 1073) / 2 ^ 2148) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt h1) (by positivity)
      refine lt_of_lt_of_le h2 ?_
      norm_num
    · exact lt_of_le_of_lt h (by norm_num)
  have e : value (Wasm.IEEE64.mul a.toBits b.toBits) +
      value (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) -
        value a.toBits * value b.toBits =
      value (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits) - y := by
    rw [hy]; ring
  refine ⟨hpf, hpv, hef, ?_, ?_⟩
  · by_cases hj : 1074 ≤ gx a.toBits + gx b.toBits
    · rw [e, eq_of_nearest hen (hrep hj), sub_self, abs_zero]
      positivity
    · -- the rounding of `y` errs by half a unit at most
      obtain ⟨q, ⟨w, hw, hwv⟩, hq⟩ := near_grid y 0 (by norm_num) (hy53 hj) hyT
      have := hen w hw
      rw [hwv] at this
      rw [e]
      norm_num at hq this ⊢
      linarith
  · constructor
    · -- a sum of two words is a multiple of `2 ^ -1074`
      intro h
      obtain ⟨n, hn⟩ := onGrid_add
        (onGrid_mono (onGrid_word (Wasm.IEEE64.mul a.toBits b.toBits)) (Nat.zero_le _))
        (onGrid_mono (onGrid_word (FmaTheorem.fmaReference a.toBits b.toBits (-(a * b)).toBits))
          (Nat.zero_le _))
      exact ⟨n, by rw [← h, hn]; ring⟩
    · rintro ⟨k, hk⟩
      have hg0 : OnGrid (value a.toBits * value b.toBits) 0 := ⟨k, by rw [hk]; ring⟩
      have hr : Rep y := by
        by_cases hj : 1074 ≤ gx a.toBits + gx b.toBits
        · exact hrep hj
        · exact rep_of_grid (onGrid_sub hg0 (onGrid_mono (onGrid_word _) (Nat.zero_le _)))
            (by norm_num) (hy53 hj)
      rw [eq_of_nearest hen hr, hy]
      ring

/-- The Handbook's condition, a zero factor or `expo a + expo b ≥ -970`, makes `a b` an integer
multiple of `2 ^ -1074`. -/
theorem grid_of_expo (a b : Float)
    (hexp : val a * val b = 0 ∨ -970 ≤ expo (val a) + expo (val b)) :
    ∃ k : ℤ, val a * val b = k / 2 ^ 1074 := by
  rcases hexp with h0 | hc
  · exact ⟨0, by rw [h0]; simp⟩
  · unfold val at hc ⊢
    have hj := (expo_cond _ _).mp hc
    obtain ⟨n, hn⟩ := onGrid_mono (onGrid_of_grid2
      (onGrid2_mul (onGrid_word a.toBits) (onGrid_word b.toBits)) hj) (Nat.zero_le _)
    exact ⟨n, by rw [hn]; ring⟩

/-- The FMA TwoProduct is an error-free transformation when a factor is zero or
`expo a + expo b ≥ -970`, for finite `a` and `b` whose product lies below the overflow
threshold. -/
theorem twoProductFma_eft (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hab : |val a * val b| < overflow)
    (hexp : val a * val b = 0 ∨ -970 ≤ expo (val a) + expo (val b)) :
    Eft (val a * val b) (twoProductFma a b) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := twoProductFma_spec a b ha hb hab
  exact ⟨h1, h2, h3, h5.mpr (grid_of_expo a b hexp)⟩

#print axioms twoProductFma_spec
#print axioms grid_of_expo
#print axioms twoProductFma_eft

end Library.Numerics.ErrorFree.TwoProductFmaProof
