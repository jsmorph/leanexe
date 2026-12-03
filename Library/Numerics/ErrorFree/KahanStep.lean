module

public import Library.Numerics.ErrorFree.TwoSum

@[expose] public section

/-!
One step of Kahan's summation.  From the sum `s` and the correction `c`, the step computes
`y = x - c`, `t = s + y`, `z = t - s`, and the new correction `c' = z - y`.  With
`β = y - (x - c)`, `δ = s + y - t`, and `ε = c' + δ`, the new state satisfies
`t - c' = (s - c) + x + β - ε` and `t = (s - c) + x + β - δ`.

Two facts about rounding to nearest, ties to even, drive the bound.  A rounded sum lies within half
the spacing of its own binade of the exact sum (`err_le_hu`), and at an exact tie the rounded sum is
even, a multiple of twice that spacing (`tie_even`), which follows from `Rounding.roundShift_spec`.
With `hu w`, half the spacing of the binade of `w`, and `Even w`:

* `inv_step`: `|c'| ≤ hu t`, or `t` is even and
  `|c'| ≤ 2 hu t`; and `|c'| ≤ 2 u |t|`.
* `eps_zero_of_even`: when `y` lies one binade above `s` and `s` is even, `ε = 0`.
* `step_err`: if the old state meets the conclusion of `inv_step`, then
  `|β| + |ε| ≤ (3/2) u (1 + u) |x - c| + u |δ|`.

When `y` lies in a binade at or below that of `s`, `z` and `c'` are exact by Fast2Sum and `ε = 0`.
Otherwise `|s| < |y|`, `z` is the rounding of `y - δ`, and `c' = z - y` is exact by Sterbenz's
lemma, so `ε` is the rounding error of `z`, at most `u |y - δ|`, while `|β| ≤ |c|` and the old
correction lies at most `u |y| / 2` unless `eps_zero_of_even` applies.
-/

namespace Library.Numerics.ErrorFree.KahanProof

open CodeLib.IEEE64 (value Finite not_nan_of_finite not_infinite_of_finite)
open LeanExe.ProofKit Grid TwoSumProof

set_option exponentiation.threshold 4096

/-- Half the spacing of the binade of `w`, as a real number. -/
noncomputable def hu (w : UInt64) : ℝ := 2 ^ gx w / 2 / 2 ^ 1074

/-- `w` is even: a multiple of twice the spacing of its binade. -/
def Even (w : UInt64) : Prop := OnGrid (value w) (gx w + 1)

theorem hu_pos (w : UInt64) : 0 < hu w := by unfold hu; positivity

/-- The rounding error of a finite sum is at most half the spacing of the result's binade. -/
theorem err_le_hu (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) :
    |value a + value b - value (Wasm.IEEE64.add a b)| ≤ hu (Wasm.IEEE64.add a b) := by
  obtain ⟨hT, hn⟩ := add_nearest a b ha hb hs
  have hg := gx_le _ hs
  rw [abs_sub_comm]
  unfold hu
  apply half_spacing a b ha hb hs _ hg
  by_contra hc
  push Not at hc
  by_cases h45 : gx (Wasm.IEEE64.add a b) = 2045
  · rw [h45] at hc
    have : T < 2 ^ (53 + 2045) / 2 ^ 1074 := by rw [T_eq]; norm_num
    linarith
  · have hge := nearest_ge hn (rep_pow _ (by omega)) (by positivity) hc
    have := word_lt (Wasm.IEEE64.add a b)
    linarith

/-- The word of a magnitude `m` below `2 ^ 63`: its fields. -/
theorem fields_ofNat (m : ℕ) (hm : m < 2 ^ 63) :
    Wasm.IEEE64.sign (UInt64.ofNat m) = false ∧
      Wasm.IEEE64.exponent (UInt64.ofNat m) = m / 2 ^ 52 % 2 ^ 11 ∧
      Wasm.IEEE64.fraction (UInt64.ofNat m) = m % 2 ^ 52 := by
  have ht : (UInt64.ofNat m).toNat = m :=
    UInt64.toNat_ofNat_of_lt' (by rw [show UInt64.size = 2 ^ 64 from rfl]; omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Wasm.IEEE64.sign, ht, decide_eq_false_iff_not]; omega
  · simp only [Wasm.IEEE64.exponent, ht]
  · simp only [Wasm.IEEE64.fraction, ht]

/-- At an exact tie of its own binade, the rounding of a positive magnitude `n` is even. -/
theorem tie_pos (n : ℕ) (hn : 0 < n) (hf : Finite (Wasm.IEEE64.roundScaledMagnitude false n))
    (htie : |value (Wasm.IEEE64.roundScaledMagnitude false n) - (n : ℝ) / 2 ^ 1074| =
      hu (Wasm.IEEE64.roundScaledMagnitude false n)) :
    Even (Wasm.IEEE64.roundScaledMagnitude false n) := by
  generalize hw : Wasm.IEEE64.roundScaledMagnitude false n = w at hf htie ⊢
  by_cases h53 : n < 2 ^ 53
  · -- the magnitude is exact, so there is no tie
    exfalso
    have hrep : Rep ((n : ℝ) / 2 ^ 1074) := by
      have := rep_grid (n : ℤ) 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h53)
        (by norm_num)
      simpa using this
    have hnear : Nearest w ((n : ℝ) / 2 ^ 1074) := by
      intro v hv
      rw [← hw, Rounding.round_pos n hn]
      have hy : (n : ℝ) / 2 ^ 1074 < F64PositiveRounding.overflowThreshold := by
        obtain ⟨u', hu', hv'⟩ := hrep
        rw [← hv']
        exact lt_of_le_of_lt (le_abs_self _) (abs_lt_T u' hu')
      exact (Rounding.positive_nearest _ (by positivity) hy v hv).2
    rw [eq_of_nearest hnear hrep, sub_self, abs_zero] at htie
    exact absurd htie.symm (ne_of_gt (hu_pos w))
  · have hn0 : n ≠ 0 := by omega
    have hlog : 53 ≤ Nat.log2 n := (Nat.le_log2 hn0).2 (by omega)
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hge : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
    obtain ⟨r1, r2, r3⟩ := Rounding.roundShift_spec n (Nat.log2 n - 52) (by omega)
    generalize hQ : Wasm.IEEE32.roundShift n (Nat.log2 n - 52) = Q at r1 r2 r3
    generalize hsh : Nat.log2 n - 52 = sh at r1 r2 r3 hQ
    have hsh1 : 1 ≤ sh := by omega
    have hH : 2 ^ sh = 2 * 2 ^ (sh - 1) := by rw [← pow_succ', show sh - 1 + 1 = sh by omega]
    have hn1 : 2 ^ 52 * 2 ^ sh ≤ n := by
      rw [← pow_add, show 52 + sh = Nat.log2 n by omega]; exact hge
    have hn2 : n < 2 ^ 53 * 2 ^ sh := by
      rw [← pow_add, show 53 + sh = Nat.log2 n + 1 by omega]; exact hlt
    -- the significand lies between `2 ^ 52` and `2 ^ 53`
    have hQ52 : 2 ^ 52 ≤ Q := by
      by_contra hc
      have : (2 * Q + 1) * 2 ^ sh ≤ (2 * 2 ^ 52 - 1) * 2 ^ sh :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (2 * 2 ^ 52 - 1) * 2 ^ sh < 2 * (2 ^ 52 * 2 ^ sh) := by
        have : 0 < 2 ^ sh := by positivity
        rw [Nat.sub_mul, one_mul]; omega
      omega
    have hQ53 : Q ≤ 2 ^ 53 := by
      by_contra hc
      have : 2 * (2 ^ 53 + 1) * 2 ^ sh ≤ 2 * Q * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * n + 2 ^ sh < 2 * (2 ^ 53 + 1) * 2 ^ sh := by
        have : 0 < 2 ^ sh := by positivity
        nlinarith
      omega
    have hw' : w = Rounding.packed sh Q := by
      rw [← hw, ← hsh]
      exact Rounding.roundScaled_large n h53 Q (by rw [hsh]; exact hQ) hQ52 hQ53
    -- the packing is finite
    have hfin : ¬ (2047 ≤ sh + 1 ∨ 2047 * 2 ^ 52 ≤ sh * 2 ^ 52 + Q) := by
      intro hc
      rw [hw'] at hf
      unfold Rounding.packed at hf
      rw [ite_eq_left hc] at hf
      unfold CodeLib.IEEE64.Finite F64PositiveRounding.positiveInfinity at hf
      exact absurd hf (by decide)
    have hwv : w = UInt64.ofNat (sh * 2 ^ 52 + Q) := by
      rw [hw']; unfold Rounding.packed; rw [ite_eq_right hfin]
    have hm : sh * 2 ^ 52 + Q < 2 ^ 63 := by omega
    obtain ⟨hsg, hex, hfr⟩ := fields_ofNat _ hm
    rw [← hwv] at hsg hex hfr
    by_cases hQe : Q = 2 ^ 53
    · -- a power of two is even
      have he : Wasm.IEEE64.exponent w = sh + 2 := by rw [hex]; omega
      have hf0 : Wasm.IEEE64.fraction w = 0 := by rw [hfr]; omega
      have hg : gx w = sh + 1 := by unfold gx; omega
      have hmag : Wasm.IEEE64.scaledMagnitude w = 2 ^ (53 + sh) := by
        unfold Wasm.IEEE64.scaledMagnitude
        rw [he, hf0, ite_eq_right (by simp), add_zero, show sh + 2 - 1 = sh + 1 by omega, ← pow_add]
        congr 1
        omega
      have hv : value w = (2 : ℝ) ^ (53 + sh) / 2 ^ 1074 := by
        simp only [value, Wasm.IEEE64.scaledValue, hsg, Bool.false_eq_true, ite_false, hmag]
        push_cast
        ring
      unfold Even
      rw [hg, hv]
      exact ⟨2 ^ 51, by push_cast; rw [show 53 + sh = 51 + (sh + 1 + 1) by omega, pow_add]; norm_num⟩
    · have hQlt : Q < 2 ^ 53 := lt_of_le_of_ne hQ53 hQe
      have he : Wasm.IEEE64.exponent w = sh + 1 := by rw [hex]; omega
      have hfq : Wasm.IEEE64.fraction w = Q - 2 ^ 52 := by rw [hfr]; omega
      have hg : gx w = sh := by unfold gx; omega
      have hmag : Wasm.IEEE64.scaledMagnitude w = Q * 2 ^ sh := by
        unfold Wasm.IEEE64.scaledMagnitude
        rw [he, hfq, ite_eq_right (by simp), Nat.add_sub_cancel,
          show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega]
      have hv : value w = (Q : ℝ) * 2 ^ sh / 2 ^ 1074 := by
        simp only [value, Wasm.IEEE64.scaledValue, hsg, Bool.false_eq_true, ite_false, hmag]
        push_cast
        ring
      -- the tie in naturals
      unfold hu at htie
      rw [hv, hg] at htie
      have hpos : (0 : ℝ) < 2 ^ 1074 := by positivity
      have htie' : |(Q : ℝ) * 2 ^ sh - n| * 2 = 2 ^ sh := by
        rw [show (Q : ℝ) * 2 ^ sh / 2 ^ 1074 - n / 2 ^ 1074 = ((Q : ℝ) * 2 ^ sh - n) / 2 ^ 1074 by
          ring, abs_div, abs_of_pos hpos] at htie
        field_simp at htie
        linarith
      have hcases : 2 * n = (2 * Q + 1) * 2 ^ sh ∨ 2 * n + 2 ^ sh = 2 * Q * 2 ^ sh := by
        rcases le_total ((Q : ℝ) * 2 ^ sh) n with h | h
        · left
          rw [abs_of_nonpos (by linarith)] at htie'
          have : ((2 * n : ℕ) : ℝ) = ((2 * Q + 1) * 2 ^ sh : ℕ) := by push_cast; linarith
          exact_mod_cast this
        · right
          rw [abs_of_nonneg (by linarith)] at htie'
          have : ((2 * n + 2 ^ sh : ℕ) : ℝ) = ((2 * Q * 2 ^ sh : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      have hev := r3 hcases
      unfold Even
      rw [hg, hv]
      have hQ2 : (Q : ℝ) = 2 * ((Q / 2 : ℕ) : ℝ) := by
        have : Q = 2 * (Q / 2) := by omega
        exact_mod_cast this
      have e : (Q : ℝ) * 2 ^ sh / 2 ^ 1074 = ((Q / 2 : ℕ) : ℝ) * 2 ^ (sh + 1) / 2 ^ 1074 := by
        rw [hQ2, pow_succ]; ring
      exact ⟨((Q / 2 : ℕ) : ℤ), by rw [e, Int.cast_natCast]⟩

/-- At an exact tie of the result's binade, a rounded sum of finite words is even. -/
theorem tie_even (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b))
    (htie : |value (Wasm.IEEE64.add a b) - (value a + value b)| = hu (Wasm.IEEE64.add a b)) :
    Even (Wasm.IEEE64.add a b) := by
  set S := Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b with hSd
  have hSv : value a + value b = (S : ℝ) / 2 ^ 1074 := by
    simp only [value, hSd]; push_cast; ring
  have hS0 : S ≠ 0 := by
    intro h0
    have hz : value a + value b = 0 := by rw [hSv, h0]; simp
    rw [Rounding.value_add a b ha hb, hz, Rounding.reference_zero, sub_zero, abs_zero] at htie
    exact absurd htie.symm (ne_of_gt (hu_pos _))
  have hadd : Wasm.IEEE64.add a b = Wasm.IEEE64.roundScaledMagnitude (decide (S < 0)) S.natAbs := by
    simp only [Wasm.IEEE64.add, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, beq_iff_eq, ← hSd, hS0]
  have hn : 0 < S.natAbs := Int.natAbs_pos.mpr hS0
  rw [hadd] at hs htie ⊢
  rcases lt_or_gt_of_ne hS0 with hneg | hpos
  · rw [decide_eq_true hneg] at hs htie ⊢
    have hneg' : Wasm.IEEE64.roundScaledMagnitude true S.natAbs =
        Wasm.IEEE64.negate (Wasm.IEEE64.roundScaledMagnitude false S.natAbs) :=
      (F64NegateOps.negate_roundScaledMagnitude false _).symm
    rw [hneg'] at hs htie ⊢
    have hwf : Finite (Wasm.IEEE64.roundScaledMagnitude false S.natAbs) := by
      have := F64NegateOps.finite_negate _ hs
      rwa [F64RelativeStep.negate_negate] at this
    obtain ⟨-, hnv⟩ := F64Magnitude.negate_value _ hwf
    have hpe : hu (Wasm.IEEE64.negate (Wasm.IEEE64.roundScaledMagnitude false S.natAbs)) =
        hu (Wasm.IEEE64.roundScaledMagnitude false S.natAbs) := by
      unfold hu; rw [gx_negate]
    rw [hnv, hpe, hSv] at htie
    have hSn : (S : ℝ) = -((S.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]; ring
    rw [hSn, show -value (Wasm.IEEE64.roundScaledMagnitude false S.natAbs) -
        -((S.natAbs : ℕ) : ℝ) / 2 ^ 1074 =
        -(value (Wasm.IEEE64.roundScaledMagnitude false S.natAbs) - ((S.natAbs : ℕ) : ℝ) / 2 ^ 1074)
        by ring, abs_neg] at htie
    have := tie_pos _ hn hwf htie
    unfold Even at this ⊢
    rw [hnv, gx_negate]
    exact onGrid_neg this
  · rw [decide_eq_false (by omega)] at hs htie ⊢
    rw [hSv, show (S : ℝ) = ((S.natAbs : ℕ) : ℝ) by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]] at htie
    exact tie_pos _ hn hs htie

#print axioms err_le_hu
#print axioms tie_even

/-- The state invariant of `inv_step`: the correction lies within half the spacing of the sum's
binade, or the sum is even and the correction lies within the spacing. -/
def InvC (w c : UInt64) : Prop := |value c| ≤ hu w ∨ (Even w ∧ |value c| ≤ 2 * hu w)

theorem invC_zero : InvC 0 0 := Or.inl (by rw [F64Magnitude.value_zero, abs_zero]; exact (hu_pos 0).le)

/-- The facts of a rounded sum `t = s + y` and of `z = t - s`. -/
theorem sum_facts (s y : UInt64) (fs : Finite s) (fy : Finite y) (ft : Finite (Wasm.IEEE64.add s y))
    (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s)) :
    |value s + value y - value (Wasm.IEEE64.add s y)| ≤ hu (Wasm.IEEE64.add s y) ∧
      |value s + value y - value (Wasm.IEEE64.add s y)| ≤ 1 / 2 ^ 53 * |value s + value y| ∧
      |value s + value y - value (Wasm.IEEE64.add s y)| ≤ |value s| ∧
      Rep (value s + value y - value (Wasm.IEEE64.add s y)) ∧
      Nearest (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s)
        (value (Wasm.IEEE64.add s y) - value s) ∧
      |value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - (value (Wasm.IEEE64.add s y) - value s)| ≤
        1 / 2 ^ 53 * |value (Wasm.IEEE64.add s y) - value s| := by
  obtain ⟨-, hn⟩ := add_nearest s y fs fy ft
  obtain ⟨hns, hnsv⟩ := F64Magnitude.negate_value s fs
  have hz := add_nearest _ _ ft hns fz
  have hzr := add_rel _ _ ft hns fz
  rw [hnsv, ← sub_eq_add_neg] at hz hzr
  refine ⟨err_le_hu s y fs fy ft, ?_, ?_, add_err s y fs fy ft, hz.2, hzr⟩
  · rw [abs_sub_comm]; exact add_rel s y fs fy ft
  · have h := hn y fy
    rw [abs_sub_comm, show value y - (value s + value y) = -value s by ring, abs_neg] at h
    exact h

/-- Case A of a step, the binade of `y` at or below that of `s`: Fast2Sum makes `z = t - s` and
`c' = z - y = -δ` exact. -/
theorem caseA (s y : UInt64) (fs : Finite s) (fy : Finite y) (ft : Finite (Wasm.IEEE64.add s y))
    (hA : gx y ≤ gx s) :
    Finite (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) ∧
      value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) =
        -(value s + value y - value (Wasm.IEEE64.add s y)) := by
  obtain ⟨hzf, hzv, -, -⟩ := fast_two_sum s y fs fy ft (onGrid_mono (onGrid_word s) hA)
  have hrep : Rep (value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y) := by
    rw [hzv, show value (Wasm.IEEE64.add s y) - value s - value y =
      -(value s + value y - value (Wasm.IEEE64.add s y)) by ring]
    exact rep_neg (add_err s y fs fy ft)
  obtain ⟨hcf, hcv⟩ := sub_exact _ y hzf fy hrep
  exact ⟨hcf, by rw [hcv, hzv]; ring⟩

/-- In case B, `|s| < |y|` and `y` is normal. -/
theorem caseB_mag (s y : UInt64) (hB : gx s < gx y) :
    |value s| < 2 ^ (52 + gx y) / 2 ^ 1074 ∧ 2 ^ (52 + gx y) / 2 ^ 1074 ≤ |value y| := by
  have he : 1 ≤ Wasm.IEEE64.exponent y := by unfold gx at hB; omega
  exact ⟨lt_of_lt_of_le (word_lt s) (two_pow_le _ _ (by omega)), word_ge y he⟩

/-- Case B of a step: `c' = z - y` is exact by Sterbenz's lemma. -/
theorem caseB_exact (s y : UInt64) (fs : Finite s) (fy : Finite y)
    (ft : Finite (Wasm.IEEE64.add s y)) (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s))
    (hB : gx s < gx y) :
    Finite (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) ∧
      value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) =
        value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y := by
  obtain ⟨-, hrel, -, -, hzn, -⟩ := sum_facts s y fs fy ft fz
  obtain ⟨hs, hy⟩ := caseB_mag s y hB
  generalize Wasm.IEEE64.add s y = t at *
  generalize Wasm.IEEE64.sub t s = z at *
  have hδ : |value s + value y - value t| ≤ 2 / 2 ^ 53 * |value y| := by
    have := abs_add_le (value s) (value y)
    have h1 : 1 / 2 ^ 53 * |value s + value y| ≤ 1 / 2 ^ 53 * (|value s| + |value y|) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hzy : |value z - value y| ≤ 4 / 2 ^ 53 * |value y| := by
    have h := hzn y fy
    rw [show value y - (value t - value s) = value s + value y - value t by ring] at h
    have := abs_sub_le (value z) (value t - value s) (value y)
    rw [abs_sub_comm (value t - value s) (value y),
      show value y - (value t - value s) = value s + value y - value t by ring] at this
    linarith
  have hy0 : 0 ≤ |value y| := abs_nonneg _
  obtain ⟨h1, h2⟩ := sub_exact z y fz fy (sub_rep z y fz fy (by
    have := abs_sub_abs_le_abs_sub (value y) (value z)
    rw [abs_sub_comm] at this
    nlinarith) (by nlinarith))
  exact ⟨h1, h2⟩

/-- In case B the result lies at most one binade above `y`. -/
theorem gx_t_le (s y : UInt64) (fs : Finite s) (fy : Finite y) (ft : Finite (Wasm.IEEE64.add s y))
    (hB : gx s < gx y) : gx (Wasm.IEEE64.add s y) ≤ gx y + 1 := by
  obtain ⟨hs, -⟩ := caseB_mag s y hB
  have hyl := word_lt y
  have hrel := add_rel s y fs fy ft
  by_contra hc
  have he : 1 ≤ Wasm.IEEE64.exponent (Wasm.IEEE64.add s y) := by unfold gx at hc; omega
  have hge := word_ge _ he
  have h1 : (2 : ℝ) ^ (54 + gx y) / 2 ^ 1074 ≤ 2 ^ (52 + gx (Wasm.IEEE64.add s y)) / 2 ^ 1074 :=
    two_pow_le _ _ (by omega)
  have hsum : |value s + value y| < 3 * (2 ^ (52 + gx y) / 2 ^ 1074) := by
    have := abs_add_le (value s) (value y)
    have e : (2 : ℝ) ^ (53 + gx y) / 2 ^ 1074 = 2 * (2 ^ (52 + gx y) / 2 ^ 1074) := by
      rw [show 53 + gx y = (52 + gx y) + 1 by ring, pow_succ]; ring
    linarith
  have ht : |value (Wasm.IEEE64.add s y)| ≤ (1 + 1 / 2 ^ 53) * |value s + value y| := by
    have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.add s y)) (value s + value y)
    linarith
  have e2 : (2 : ℝ) ^ (54 + gx y) / 2 ^ 1074 = 4 * (2 ^ (52 + gx y) / 2 ^ 1074) := by
    rw [show 54 + gx y = (52 + gx y) + 2 by ring, pow_add]; ring
  have hP : (0 : ℝ) < 2 ^ (52 + gx y) / 2 ^ 1074 := by positivity
  have h3 : (1 + 1 / 2 ^ 53 : ℝ) * |value s + value y| <
      (1 + 1 / 2 ^ 53) * (3 * (2 ^ (52 + gx y) / 2 ^ 1074)) :=
    mul_lt_mul_of_pos_left hsum (by positivity)
  have h4 : (1 + 1 / 2 ^ 53 : ℝ) * (3 * (2 ^ (52 + gx y) / 2 ^ 1074)) <
      4 * (2 ^ (52 + gx y) / 2 ^ 1074) := by nlinarith
  linarith

/-- A word within one spacing of a normal `y` equals `y`, or lies one binade below at half a
spacing from it. -/
theorem near_y (z y : UInt64) (hG : 1 ≤ gx y) (h : |value z - value y| < 2 ^ gx y / 2 ^ 1074) :
    value z = value y ∨ (gx z + 1 = gx y ∧ |value z - value y| = 2 ^ gx y / 2 / 2 ^ 1074) := by
  have hU : (0 : ℝ) < 2 ^ gx y / 2 ^ 1074 := by positivity
  by_cases hzg : gx y ≤ gx z
  · left
    obtain ⟨n, hn⟩ := onGrid_sub (onGrid_mono (onGrid_word z) hzg) (onGrid_word y)
    rw [hn, show (n : ℝ) * 2 ^ gx y / 2 ^ 1074 = n * (2 ^ gx y / 2 ^ 1074) by ring, abs_mul,
      abs_of_pos hU] at h
    have h1 : |(n : ℝ)| < 1 := by nlinarith
    have h2 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h1
      obtain ⟨h3, h4⟩ := abs_lt.mp this
      omega
    have : value z - value y = 0 := by rw [hn, h2]; simp
    linarith
  · have he : 1 ≤ Wasm.IEEE64.exponent y := by unfold gx at hG; omega
    have hy := word_ge y he
    have hz1 : 2 ^ (52 + (gx y - 1)) / 2 ^ 1074 ≤ |value z| := by
      have := abs_sub_abs_le_abs_sub (value y) (value z)
      rw [abs_sub_comm (value y)] at this
      have e1 : (2 : ℝ) ^ (52 + gx y) / 2 ^ 1074 = 2 * (2 ^ (52 + (gx y - 1)) / 2 ^ 1074) := by
        rw [show 52 + gx y = (52 + (gx y - 1)) + 1 by omega, pow_succ]; ring
      have e2 : (2 : ℝ) ^ gx y / 2 ^ 1074 ≤ 2 ^ (52 + (gx y - 1)) / 2 ^ 1074 :=
        two_pow_le _ _ (by omega)
      linarith
    have hgz : gx z = gx y - 1 := by have := gx_ge z _ hz1; omega
    obtain ⟨n, hn⟩ := onGrid_sub (onGrid_word z) (onGrid_mono (onGrid_word y) (by omega))
    rw [hgz] at hn
    have hU' : (0 : ℝ) < 2 ^ (gx y - 1) / 2 ^ 1074 := by positivity
    have eU : (2 : ℝ) ^ gx y / 2 ^ 1074 = 2 * (2 ^ (gx y - 1) / 2 ^ 1074) := by
      rw [show gx y = (gx y - 1) + 1 by omega, pow_succ, show gx y - 1 + 1 - 1 = gx y - 1 by omega]
      ring
    rw [hn, show (n : ℝ) * 2 ^ (gx y - 1) / 2 ^ 1074 = n * (2 ^ (gx y - 1) / 2 ^ 1074) by ring,
      abs_mul, abs_of_pos hU', eU] at h
    have h1 : |(n : ℝ)| < 2 := by nlinarith
    have h2 : -1 ≤ n ∧ n ≤ 1 := by
      have : |n| < 2 := by exact_mod_cast h1
      obtain ⟨h3, h4⟩ := abs_lt.mp this
      omega
    have h0' : n = 0 ∨ |n| = 1 := by
      rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with h | h | h
      · right; rw [h]; rfl
      · left; exact h
      · right; rw [h]; rfl
    rcases h0' with h0 | h0
    · left
      have : value z - value y = 0 := by rw [hn, h0]; simp
      linarith
    · right
      refine ⟨by omega, ?_⟩
      rw [hn, show (n : ℝ) * 2 ^ (gx y - 1) / 2 ^ 1074 = n * (2 ^ (gx y - 1) / 2 ^ 1074) by ring,
        abs_mul, abs_of_pos hU', show |(n : ℝ)| = 1 by exact_mod_cast h0, one_mul]
      have : (2 : ℝ) ^ gx y / 2 / 2 ^ 1074 = (2 ^ gx y / 2 ^ 1074) / 2 := by ring
      rw [this, eU]
      ring

/-- A subnormal word lies below `2 ^ 52` scaled units. -/
theorem subnormal_lt (w : UInt64) (he : Wasm.IEEE64.exponent w = 0) :
    |value w| < 2 ^ 52 / 2 ^ 1074 := by
  rw [F64RoundNearest.abs_value]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hf : Wasm.IEEE64.fraction w < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have : Wasm.IEEE64.scaledMagnitude w < 2 ^ 52 := by
    simp only [Wasm.IEEE64.scaledMagnitude, he, beq_self_eq_true, ite_true]; exact hf
  exact_mod_cast this

/-- `inv_step` in case B, for `c' = z - y`. -/
theorem invB (s y : UInt64) (fs : Finite s) (fy : Finite y) (ft : Finite (Wasm.IEEE64.add s y))
    (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s)) (hB : gx s < gx y) :
    |value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y| ≤ hu (Wasm.IEEE64.add s y) ∨
      (Even (Wasm.IEEE64.add s y) ∧
        |value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y| ≤ 2 * hu (Wasm.IEEE64.add s y)) := by
  obtain ⟨hhu, -, -, -, hzn, -⟩ := sum_facts s y fs fy ft fz
  have hgt := gx_t_le s y fs fy ft hB
  have htie_t := tie_even s y fs fy ft
  obtain ⟨hns, hnsv⟩ := F64Magnitude.negate_value s fs
  have htie_z := tie_even (Wasm.IEEE64.add s y) _ ft hns fz
  rw [hnsv, ← sub_eq_add_neg, ← Grid.sub_eq] at htie_z
  have hgxt := gx_le _ ft
  generalize hδd : value s + value y - value (Wasm.IEEE64.add s y) = δ at hhu
  have hvt : value (Wasm.IEEE64.add s y) - value s = value y - δ := by rw [← hδd]; ring
  rw [hvt] at hzn htie_z
  rw [show value (Wasm.IEEE64.add s y) - (value s + value y) = -δ by rw [← hδd]; ring,
    abs_neg] at htie_t
  generalize Wasm.IEEE64.add s y = t at *
  generalize Wasm.IEEE64.sub t s = z at *
  have hG1 : 1 ≤ gx y := by omega
  -- `|z - y| ≤ 2 |δ|`
  have hz1 : |value z - (value y - δ)| ≤ |δ| := by
    have := hzn y fy
    rwa [show value y - (value y - δ) = δ by ring] at this
  have hzy : |value z - value y| ≤ 2 * |δ| := by
    have := abs_add_le (value z - (value y - δ)) (-δ)
    rw [show value z - (value y - δ) + -δ = value z - value y by ring, abs_neg] at this
    linarith
  have hg0 : (0 : ℝ) < 2 ^ gx y / 2 ^ 1074 := by positivity
  rcases (show gx t = gx y + 1 ∨ gx t = gx y ∨ gx t < gx y by omega) with h1 | h1 | h1
  · -- `t` one binade above `y`: `|c'| ≤ 2 ^ G`
    left
    have hhut : hu t = 2 ^ gx y / 2 ^ 1074 := by
      unfold hu; rw [h1, pow_succ]; ring
    rw [hhut] at hhu ⊢
    obtain ⟨m, hm⟩ := onGrid_word y
    have hmb : |m| < 2 ^ 53 := steps_lt hm (word_lt y)
    have hG : gx y ≤ 2044 := by omega
    have hrep : ∀ k : ℤ, |k| ≤ 1 → Rep (value y + k * (2 ^ gx y / 2 ^ 1074)) := fun k hk => by
      have := rep_grid_le (m + k) (gx y) (by
        have := abs_add_le m k
        omega) hG
      convert this using 1
      rw [hm]; push_cast; ring
    rcases le_total 0 δ with hd | hd
    · obtain ⟨w, hw, hwv⟩ := hrep (-1) (by norm_num)
      have h := hzn w hw
      rw [hwv, show value y + ((-1 : ℤ) : ℝ) * (2 ^ gx y / 2 ^ 1074) - (value y - δ) =
        -(2 ^ gx y / 2 ^ 1074 - δ) by push_cast; ring, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ gx y / 2 ^ 1074 - δ by
          rw [abs_of_nonneg hd] at hhu; linarith)] at h
      have := abs_add_le (value z - (value y - δ)) (-δ)
      rw [show value z - (value y - δ) + -δ = value z - value y by ring, abs_neg,
        abs_of_nonneg hd] at this
      linarith
    · obtain ⟨w, hw, hwv⟩ := hrep 1 (by norm_num)
      have h := hzn w hw
      rw [hwv, show value y + ((1 : ℤ) : ℝ) * (2 ^ gx y / 2 ^ 1074) - (value y - δ) =
        2 ^ gx y / 2 ^ 1074 + δ by push_cast; ring,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ gx y / 2 ^ 1074 + δ by
          rw [abs_of_nonpos hd] at hhu; linarith)] at h
      have := abs_add_le (value z - (value y - δ)) (-δ)
      rw [show value z - (value y - δ) + -δ = value z - value y by ring, abs_neg,
        abs_of_nonpos hd] at this
      linarith
  · -- `t` in the binade of `y`
    have hhut : hu t = 2 ^ gx y / 2 / 2 ^ 1074 := by unfold hu; rw [h1]
    by_cases heq : |δ| = hu t
    · right
      exact ⟨htie_t heq, by linarith⟩
    · left
      have hlt : |δ| < hu t := lt_of_le_of_ne hhu heq
      rw [hhut] at hlt ⊢
      have : |value z - value y| < 2 ^ gx y / 2 ^ 1074 := by
        have e : (2 : ℝ) ^ gx y / 2 ^ 1074 = 2 * (2 ^ gx y / 2 / 2 ^ 1074) := by ring
        linarith
      rcases near_y z y hG1 this with h2 | ⟨-, h2⟩
      · rw [h2, sub_self, abs_zero]; positivity
      · rw [h2]
  · -- `t` below the binade of `y`: `c' = 0`
    left
    have hhut : hu t ≤ 2 ^ gx y / 2 ^ 1074 / 4 := by
      unfold hu
      have : (2 : ℝ) ^ gx t ≤ 2 ^ (gx y - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ gx y = 2 * 2 ^ (gx y - 1) := by
        rw [← pow_succ', show gx y - 1 + 1 = gx y by omega]
      rw [e]
      have hp : (0 : ℝ) < 2 ^ 1074 := by positivity
      rw [div_div, div_le_iff₀ (by positivity)]
      field_simp
      linarith
    have hδ4 : |δ| ≤ 2 ^ gx y / 2 ^ 1074 / 4 := hhu.trans hhut
    have : |value z - value y| < 2 ^ gx y / 2 ^ 1074 := by linarith
    rcases near_y z y hG1 this with h2 | ⟨h3, h2⟩
    · rw [h2, sub_self, abs_zero]; exact (hu_pos t).le
    · exfalso
      -- `z` is at an exact tie, hence even, hence on the grid of `y`
      have hz4 : |value z - (value y - δ)| = hu z := by
        have hhuz : hu z = 2 ^ gx y / 2 ^ 1074 / 4 := by
          unfold hu
          rw [show gx y = gx z + 1 by omega, pow_succ]; ring
        rw [hhuz]
        apply le_antisymm (hz1.trans hδ4)
        have := abs_sub_abs_le_abs_sub (value z - value y) (-δ)
        rw [show value z - value y - -δ = value z - (value y - δ) by ring, abs_neg, h2] at this
        have e : (2 : ℝ) ^ gx y / 2 / 2 ^ 1074 = 2 * (2 ^ gx y / 2 ^ 1074 / 4) := by ring
        linarith
      have hev := htie_z hz4
      unfold Even at hev
      rw [show gx z + 1 = gx y by omega] at hev
      obtain ⟨n, hn⟩ := onGrid_sub hev (onGrid_word y)
      rw [hn, show (n : ℝ) * 2 ^ gx y / 2 ^ 1074 = n * (2 ^ gx y / 2 ^ 1074) by ring, abs_mul,
        abs_of_pos hg0] at h2
      have h4 : |(n : ℝ)| = 1 / 2 := by
        have e : (2 : ℝ) ^ gx y / 2 / 2 ^ 1074 = 1 / 2 * (2 ^ gx y / 2 ^ 1074) := by ring
        rw [e] at h2
        exact mul_right_cancel₀ hg0.ne' h2
      rcases abs_cases (n : ℝ) with ⟨h5, -⟩ | ⟨h5, -⟩
      · rw [h5] at h4
        have : (2 : ℝ) * n = 1 := by linarith
        have : (2 : ℤ) * n = 1 := by exact_mod_cast this
        omega
      · rw [h5] at h4
        have : (2 : ℝ) * n = -1 := by linarith
        have : (2 : ℤ) * n = -1 := by exact_mod_cast this
        omega

/-- The new state of a step satisfies the invariant, and a subnormal sum has a zero
correction. -/
theorem inv_step (s y : UInt64) (fs : Finite s) (fy : Finite y) (ft : Finite (Wasm.IEEE64.add s y))
    (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s)) :
    Finite (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) ∧
      InvC (Wasm.IEEE64.add s y) (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) ∧
      (Wasm.IEEE64.exponent (Wasm.IEEE64.add s y) = 0 →
        value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) = 0) := by
  obtain ⟨hhu, -, -, hrepδ, hzn, -⟩ := sum_facts s y fs fy ft fz
  obtain ⟨hT, htn⟩ := add_nearest s y fs fy ft
  -- a subnormal sum is exact
  have hsub : Wasm.IEEE64.exponent (Wasm.IEEE64.add s y) = 0 →
      value s + value y - value (Wasm.IEEE64.add s y) = 0 := by
    intro he
    have hlt := subnormal_lt _ he
    have hss : |value s + value y| < 2 ^ (53 + 0) / 2 ^ 1074 := by
      by_contra hc
      push Not at hc
      have := nearest_ge htn (rep_pow 52 (by norm_num)) (by positivity)
        (le_trans (two_pow_le 52 53 (by norm_num)) (by simpa using hc))
      linarith
    have hg0 : OnGrid (value s + value y) 0 :=
      onGrid_add (onGrid_mono (onGrid_word s) (Nat.zero_le _)) (onGrid_mono (onGrid_word y)
        (Nat.zero_le _))
    rw [eq_of_nearest htn (rep_of_grid hg0 (by norm_num) hss)]
    ring
  by_cases hA : gx y ≤ gx s
  · obtain ⟨hcf, hcv⟩ := caseA s y fs fy ft hA
    refine ⟨hcf, Or.inl (by rw [hcv, abs_neg]; exact hhu), fun he => by rw [hcv, hsub he, neg_zero]⟩
  · have hB : gx s < gx y := by omega
    obtain ⟨hcf, hcv⟩ := caseB_exact s y fs fy ft fz hB
    refine ⟨hcf, ?_, ?_⟩
    · unfold InvC
      rw [hcv]
      exact invB s y fs fy ft fz hB
    · intro he
      have h0 := hsub he
      have hzn' : Nearest (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) (value y) := by
        rw [show value y = value (Wasm.IEEE64.add s y) - value s by linarith]; exact hzn
      rw [hcv, eq_of_nearest hzn' (rep_word y fy), sub_self]

/-- When `y` lies one binade above an even `s`, `z = y - δ` is exact, so the correction is
`c' = -δ` and `ε = 0`. -/
theorem eps_zero_of_even (s y : UInt64) (fs : Finite s) (fy : Finite y)
    (ft : Finite (Wasm.IEEE64.add s y)) (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s))
    (hB : gx s + 1 = gx y) (hev : Even s) :
    value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) =
      -(value s + value y - value (Wasm.IEEE64.add s y)) := by
  obtain ⟨hhu, -, -, hrepδ, hzn, -⟩ := sum_facts s y fs fy ft fz
  obtain ⟨hT, htn⟩ := add_nearest s y fs fy ft
  have hgt := gx_t_le s y fs fy ft (by omega)
  obtain ⟨-, hcv⟩ := caseB_exact s y fs fy ft fz (by omega)
  rw [hcv]
  unfold Even at hev
  rw [hB] at hev
  have hsum : OnGrid (value s + value y) (gx y) := onGrid_add hev (onGrid_word y)
  have hG : gx y ≤ 2045 := gx_le y fy
  -- `δ` lies on the grid of `y`, within one spacing
  have hδ : OnGrid (value s + value y - value (Wasm.IEEE64.add s y)) (gx y) ∧
      (value s + value y - value (Wasm.IEEE64.add s y) = 0 ∨
        (gx y ≤ 2044 ∧ |value s + value y - value (Wasm.IEEE64.add s y)| ≤
          2 ^ gx y / 2 ^ 1074)) := by
    by_cases hsm : |value s + value y| < 2 ^ (53 + gx y) / 2 ^ 1074
    · have := eq_of_nearest htn (rep_of_grid hsum hG hsm)
      rw [this, sub_self]
      exact ⟨onGrid_zero _, Or.inl rfl⟩
    · push Not at hsm
      have h53 : 53 + gx y ≤ 2097 := by
        by_contra hc
        have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ 2 ^ (53 + gx y) / 2 ^ 1074 := two_pow_le _ _ (by omega)
        have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
        linarith
      have hge := nearest_ge htn (rep_pow _ h53) (by positivity) hsm
      have hgt1 : gx y + 1 ≤ gx (Wasm.IEEE64.add s y) :=
        gx_ge _ _ (by rwa [show 52 + (gx y + 1) = 53 + gx y by ring])
      refine ⟨onGrid_sub hsum (onGrid_mono (onGrid_word _) (by omega)), Or.inr ⟨by
        have := gx_le _ ft; omega, ?_⟩⟩
      refine hhu.trans (le_of_eq ?_)
      unfold hu
      rw [show gx (Wasm.IEEE64.add s y) = gx y + 1 by omega, pow_succ]
      ring
  obtain ⟨hδg, hδb⟩ := hδ
  have hzn' : Nearest (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s)
      (value y - (value s + value y - value (Wasm.IEEE64.add s y))) := by
    rw [show value y - (value s + value y - value (Wasm.IEEE64.add s y)) =
      value (Wasm.IEEE64.add s y) - value s by ring]
    exact hzn
  generalize value s + value y - value (Wasm.IEEE64.add s y) = δ at hδg hδb hrepδ hzn' ⊢
  have hrep : Rep (value y - δ) := by
    rcases hδb with h0 | ⟨hG4, hb⟩
    · rw [h0, sub_zero]; exact rep_word y fy
    · apply rep_of_grid_le (onGrid_sub (onGrid_word y) hδg) hG4
      have := word_le y
      have := abs_sub (value y) δ
      have e : (2 : ℝ) ^ (53 + gx y) / 2 ^ 1074 =
          (2 ^ 53 - 1) * 2 ^ gx y / 2 ^ 1074 + 2 ^ gx y / 2 ^ 1074 := by rw [pow_add]; ring
      linarith
  rw [eq_of_nearest hzn' hrep]
  ring

/-- One step's errors.  With `v = x - c` exact, `y` its rounding, `β = y - v`,
`δ = s + y - t`, and `ε = c' + δ`, if the old state meets `InvC`, then
`|β| + |ε| ≤ (3/2) u (1 + u) |v| + u |δ|`. -/
theorem step_err (s c y : UInt64) (v : ℝ) (fs : Finite s) (fy : Finite y)
    (ft : Finite (Wasm.IEEE64.add s y)) (fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s))
    (hinv : InvC s c) (hβ1 : |value y - v| ≤ 1 / 2 ^ 53 * |v|) (hβ2 : |value y - v| ≤ |value c|) :
    |value y - v| + |value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) y) +
        (value s + value y - value (Wasm.IEEE64.add s y))| ≤
      3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * |v| +
        1 / 2 ^ 53 * |value s + value y - value (Wasm.IEEE64.add s y)| := by
  have hu0 : (0 : ℝ) ≤ 1 / 2 ^ 53 := by positivity
  have hv0 : 0 ≤ |v| := abs_nonneg _
  have hδ0 : 0 ≤ |value s + value y - value (Wasm.IEEE64.add s y)| := abs_nonneg _
  have hbase : |value y - v| ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * |v| +
      1 / 2 ^ 53 * |value s + value y - value (Wasm.IEEE64.add s y)| := by
    have : 1 / 2 ^ 53 * |v| ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * |v| := by
      have h1 : (1 / 2 ^ 53 : ℝ) ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) := by norm_num
      exact mul_le_mul_of_nonneg_right h1 hv0
    have : 0 ≤ 1 / 2 ^ 53 * |value s + value y - value (Wasm.IEEE64.add s y)| :=
      mul_nonneg hu0 hδ0
    linarith
  by_cases hA : gx y ≤ gx s
  · obtain ⟨-, hcv⟩ := caseA s y fs fy ft hA
    rw [hcv, show -(value s + value y - value (Wasm.IEEE64.add s y)) +
      (value s + value y - value (Wasm.IEEE64.add s y)) = 0 by ring, abs_zero, add_zero]
    exact hbase
  · have hB : gx s < gx y := by omega
    by_cases h3 : gx s + 1 = gx y ∧ Even s
    · rw [eps_zero_of_even s y fs fy ft fz h3.1 h3.2, show -(value s + value y -
        value (Wasm.IEEE64.add s y)) + (value s + value y - value (Wasm.IEEE64.add s y)) = 0 by
        ring, abs_zero, add_zero]
      exact hbase
    · obtain ⟨-, hcv⟩ := caseB_exact s y fs fy ft fz hB
      obtain ⟨-, -, -, -, -, hzr⟩ := sum_facts s y fs fy ft fz
      obtain ⟨-, hy⟩ := caseB_mag s y hB
      rw [hcv]
      -- `|ε| ≤ u |y| + u |δ|`
      have hε : |value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y +
          (value s + value y - value (Wasm.IEEE64.add s y))| ≤
          1 / 2 ^ 53 * |value y| + 1 / 2 ^ 53 * |value s + value y - value (Wasm.IEEE64.add s y)| := by
        rw [show value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) - value y +
          (value s + value y - value (Wasm.IEEE64.add s y)) =
          value (Wasm.IEEE64.sub (Wasm.IEEE64.add s y) s) -
            (value (Wasm.IEEE64.add s y) - value s) by ring]
        refine hzr.trans ?_
        rw [show value (Wasm.IEEE64.add s y) - value s =
          value y - (value s + value y - value (Wasm.IEEE64.add s y)) by ring]
        have := abs_sub (value y) (value s + value y - value (Wasm.IEEE64.add s y))
        nlinarith
      -- `|β| ≤ u |y| / 2`
      have hc : |value c| ≤ 2 ^ gx y / 4 / 2 ^ 1074 := by
        have hle : ∀ k : ℕ, k + 2 ≤ gx y → (2 : ℝ) ^ k / 2 ^ 1074 ≤ 2 ^ gx y / 4 / 2 ^ 1074 :=
          fun k hk => by
            refine le_trans (two_pow_le k (gx y - 2) (by omega)) (le_of_eq ?_)
            rw [pow_sub₀ (2 : ℝ) two_ne_zero (by omega)]
            norm_num
            ring
        unfold InvC hu at hinv
        rcases hinv with h | ⟨hev, h⟩
        · refine h.trans ?_
          rw [show (2 : ℝ) ^ gx s / 2 / 2 ^ 1074 = 2 ^ (gx s + 1) / 4 / 2 ^ 1074 by
            rw [pow_succ]; ring]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        · have hk : gx s + 2 ≤ gx y := by
            by_contra hk
            exact h3 ⟨by omega, hev⟩
          refine h.trans (le_trans (le_of_eq (by ring)) (hle _ hk))
      have hcy : 2 ^ gx y / 4 / 2 ^ 1074 ≤ 1 / 2 * (1 / 2 ^ 53) * |value y| := by
        have e : (2 : ℝ) ^ gx y / 4 / 2 ^ 1074 = 1 / 2 * (1 / 2 ^ 53) * (2 ^ (52 + gx y) / 2 ^ 1074) := by
          rw [pow_add]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hy (by positivity)
      have hyv : |value y| ≤ (1 + 1 / 2 ^ 53) * |v| := by
        have := abs_sub_abs_le_abs_sub (value y) v
        linarith
      have h4 : (3 / 2 * (1 / 2 ^ 53) : ℝ) * |value y| ≤ 3 / 2 * (1 / 2 ^ 53) * ((1 + 1 / 2 ^ 53) * |v|) :=
        mul_le_mul_of_nonneg_left hyv (by positivity)
      linarith

#print axioms inv_step
#print axioms eps_zero_of_even
#print axioms step_err

end Library.Numerics.ErrorFree.KahanProof
