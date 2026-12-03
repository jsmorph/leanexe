module

public import Library.Numerics.ErrorFree.Grid

@[expose] public section

/-!
Talos's rounded multiplication is the nearest-even rounding.  `Wasm.IEEE64.roundDyadicMagnitude`
rounds the product `n` of two scaled magnitudes, in units of `2 ^ -2148`, once to the final
precision: with `os = log₂ n - 1126`, it rounds `n / 2 ^ (1074 + os)` to an integer `Q` by
`roundShift` and packs `Q · 2 ^ os`, which carries no further rounding.  `dyadic_pos` equates it
with the nonnegative reference through `FmaGrid.RoundsTo` in binade `os + 1`, `mul_eq` adds the
sign, and `value_mul` and `finite_mul_iff` follow as for the sum.  `mul_nearest`, `mul_exact`, and
`mul_rel` give the nearest property, the exactness of a product that a word holds, and the relative
error `2 ^ -53` of a product at or above the least normal magnitude.
-/

namespace Library.Numerics.ErrorFree.RoundingMul

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma Rounding Grid

set_option exponentiation.threshold 4096

theorem log2_eq (n k : ℕ) (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : Nat.log2 n = k := by
  have hn : n ≠ 0 := by have : 0 < 2 ^ k := by positivity
                        omega
  apply le_antisymm
  · have := (Nat.log2_lt hn).mpr h2; omega
  · exact (Nat.le_log2 hn).mpr h1

theorem roundShift_exact (Q s : ℕ) (hs : 1 ≤ s) : Wasm.IEEE32.roundShift (Q * 2 ^ s) s = Q := by
  have hp : 0 < 2 ^ s := by positivity
  have hh : 0 < 2 ^ s / 2 := by
    have : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  unfold Wasm.IEEE32.roundShift
  simp only [Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
  rw [ite_eq_left hh]

theorem packed_top (os : ℕ) : packed (os + 1) (2 ^ 52) = packed os (2 ^ 53) := by
  unfold packed
  have e : (os + 1) * 2 ^ 52 + 2 ^ 52 = os * 2 ^ 52 + 2 ^ 53 := by ring
  rw [e]
  by_cases h : 2047 ≤ os + 1 + 1
  · rw [ite_eq_left (Or.inl h), ite_eq_left (Or.inr (by nlinarith))]
  · rw [ite_eq_right (by
      rintro (h1 | h1)
      · omega
      · rw [← e] at h1; nlinarith),
      ite_eq_right (by
      rintro (h1 | h1)
      · omega
      · rw [← e] at h1; nlinarith)]

/-- The packing of a significand `Q` between `2 ^ 52` and `2 ^ 53` shifted by `os`. -/
theorem roundScaled_shifted (Q os : ℕ) (hQ52 : 2 ^ 52 ≤ Q) (hQ53 : Q ≤ 2 ^ 53) :
    Wasm.IEEE64.roundScaledMagnitude false (Q * 2 ^ os) = packed os Q := by
  by_cases hQe : Q = 2 ^ 53
  · subst hQe
    rw [← packed_top, show 2 ^ 53 * 2 ^ os = 2 ^ 52 * 2 ^ (os + 1) by ring]
    have hlog : Nat.log2 (2 ^ 52 * 2 ^ (os + 1)) = 52 + (os + 1) :=
      log2_eq _ _ (by rw [pow_add]) (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    apply roundScaled_large _ (by
      rw [not_lt, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)) _ (by
      rw [hlog, show 52 + (os + 1) - 52 = os + 1 by omega]
      exact roundShift_exact _ _ (by omega)) le_rfl (by norm_num) |>.trans (by
      rw [hlog, show 52 + (os + 1) - 52 = os + 1 by omega])
  · have hlt : Q < 2 ^ 53 := lt_of_le_of_ne hQ53 hQe
    by_cases hos : os = 0
    · subst hos
      rw [pow_zero, mul_one, roundScaled_small Q hlt]
      unfold packed
      rw [ite_eq_right (by
        rintro (h | h)
        · omega
        · norm_num at h hlt; omega)]
      simp
    · have hlog : Nat.log2 (Q * 2 ^ os) = 52 + os := by
        apply log2_eq
        · rw [pow_add]; exact Nat.mul_le_mul_right _ hQ52
        · rw [show 52 + os + 1 = 53 + os by ring, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      have h53 : ¬ Q * 2 ^ os < 2 ^ 53 := by
        rw [not_lt]
        calc 2 ^ 53 = 2 ^ 52 * 2 ^ 1 := by norm_num
          _ ≤ Q * 2 ^ os := Nat.mul_le_mul hQ52 (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [roundScaled_large _ h53 Q (by
        rw [hlog, show 52 + os - 52 = os by omega]
        exact roundShift_exact Q os (by omega)) hQ52 hQ53, hlog,
        show 52 + os - 52 = os by omega]

/-- The rounding of a positive product `n` in units of `2 ^ -2148` is its nonnegative
reference. -/
theorem dyadic_pos (n : ℕ) (hn : 0 < n) :
    Wasm.IEEE64.roundDyadicMagnitude false n 1074 =
      F64PositiveRounding.roundNearestEven ((n : ℝ) / 2 ^ 2148) := by
  have hY : (n : ℝ) / 2 ^ 2148 = ((n * 2 ^ 252 : ℕ) : ℝ) / 2 ^ 2400 := by
    push_cast
    field_simp
    ring
  rw [hY]
  have hn0 : n ≠ 0 := by omega
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hge : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  unfold Wasm.IEEE64.roundDyadicMagnitude
  rw [ite_eq_right (by simpa using hn0)]
  dsimp only
  by_cases hos : Nat.log2 n - (1074 + 52) = 0
  · rw [hos]
    simp only [beq_self_eq_true, ite_true, show (1074 == 0) = false from rfl, Bool.false_eq_true,
      ite_false]
    obtain ⟨r1, r2, r3⟩ := roundShift_spec n 1074 (by norm_num)
    generalize hQ : Wasm.IEEE32.roundShift n 1074 = Q at r1 r2 r3
    have hRT : FmaGrid.RoundsTo (n * 2 ^ 252) 1 Q := by
      apply FmaRound.roundsTo_of n 252 1 Q 1074 le_rfl (by norm_num)
      · unfold FmaGrid.spacing
        have h1127 : n < 2 ^ 1127 :=
          lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc n * 2 ^ 252 < 2 ^ 1127 * 2 ^ 252 := Nat.mul_lt_mul_of_pos_right h1127 (by positivity)
          _ = 2 ^ 53 * 2 ^ (1 + 1325) := by norm_num
      · exact Or.inl rfl
      · exact r1
      · exact r2
      · exact r3
    obtain ⟨hQ53, -⟩ := FmaGrid.significand_bounds _ _ _ hRT
    rw [FmaNearestEven.positive_reference _ _ _ hRT, show (1 : ℕ) = 0 + 1 from rfl, packWord_eq]
    by_cases hQ52 : 2 ^ 52 ≤ Q
    · rw [show Q = Q * 2 ^ 0 by ring, roundScaled_shifted Q 0 hQ52 hQ53, pow_zero, mul_one]
    · rw [roundScaled_small Q (by omega)]
      unfold packed
      rw [ite_eq_right (by
        rintro (h | h)
        · omega
        · norm_num at h hQ52; omega)]
      simp
  · have hos1 : 1 ≤ Nat.log2 n - (1074 + 52) := by omega
    rw [ite_eq_right (by simpa using hos)]
    set os := Nat.log2 n - (1074 + 52) with hosd
    obtain ⟨r1, r2, r3⟩ := roundShift_spec n (1074 + os) (by omega)
    generalize hQ : Wasm.IEEE32.roundShift n (1074 + os) = Q at r1 r2 r3
    have hRT : FmaGrid.RoundsTo (n * 2 ^ 252) (os + 1) Q := by
      apply FmaRound.roundsTo_of n 252 (os + 1) Q (1074 + os) (by omega) (by omega)
      · unfold FmaGrid.spacing
        rw [← pow_add, show 53 + (os + 1 + 1325) = (Nat.log2 n + 1) + 252 by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      · right
        unfold FmaGrid.spacing
        rw [← pow_add, show 52 + (os + 1 + 1325) = Nat.log2 n + 252 by omega, pow_add]
        exact Nat.mul_le_mul_right _ hge
      · exact r1
      · exact r2
      · exact r3
    obtain ⟨hQ53, hQ52⟩ := FmaGrid.significand_bounds _ _ _ hRT
    have hQ52' : 2 ^ 52 ≤ Q := hQ52.resolve_left (by omega)
    rw [FmaNearestEven.positive_reference _ _ _ hRT, packWord_eq,
      roundScaled_shifted Q os hQ52' hQ53]

/-- The rounded product of finite operands with a nonzero exact product is the signed reference
of the exact product. -/
theorem mul_eq (a b : UInt64) (ha : Finite a) (hb : Finite b) (h : value a * value b ≠ 0) :
    Wasm.IEEE64.mul a b = F64SignedRounding.roundNearestEven (value a * value b) := by
  have hma : Wasm.IEEE64.scaledMagnitude a ≠ 0 := by
    intro h0; apply h; rw [show value a = 0 by
      have := F64RoundNearest.abs_value a; rw [h0] at this; simpa using this, zero_mul]
  have hmb : Wasm.IEEE64.scaledMagnitude b ≠ 0 := by
    intro h0; apply h; rw [show value b = 0 by
      have := F64RoundNearest.abs_value b; rw [h0] at this; simpa using this, mul_zero]
  have hpos : 0 < Wasm.IEEE64.scaledMagnitude a * Wasm.IEEE64.scaledMagnitude b :=
    Nat.mul_pos (Nat.pos_of_ne_zero hma) (Nat.pos_of_ne_zero hmb)
  have hmul : Wasm.IEEE64.mul a b = Wasm.IEEE64.roundDyadicMagnitude
      (Wasm.IEEE64.sign a != Wasm.IEEE64.sign b)
      (Wasm.IEEE64.scaledMagnitude a * Wasm.IEEE64.scaledMagnitude b) 1074 := by
    simp only [Wasm.IEEE64.mul, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false]
    rw [ite_eq_right (by simp [hma, hmb])]
  have habs : |value a * value b| =
      ((Wasm.IEEE64.scaledMagnitude a * Wasm.IEEE64.scaledMagnitude b : ℕ) : ℝ) / 2 ^ 2148 := by
    rw [abs_mul, F64RoundNearest.abs_value, F64RoundNearest.abs_value]
    push_cast
    field_simp
  rw [hmul]
  unfold F64SignedRounding.roundNearestEven
  rcases lt_or_gt_of_ne h with hneg | hp
  · rw [ite_eq_right (not_le.mpr hneg), show -(value a * value b) = |value a * value b| by
      rw [abs_of_neg hneg], habs, ← dyadic_pos _ hpos, F64NegateOps.roundDyadicMagnitude_negate]
    congr 1
    -- the signs differ
    have hs : (Wasm.IEEE64.sign a != Wasm.IEEE64.sign b) = true := by
      by_contra hc
      simp only [bne_iff_ne, ne_eq, not_not] at hc
      have : 0 ≤ value a * value b := by
        cases hsa : Wasm.IEEE64.sign a
        · have h1 := F64TwoSum.value_nonneg_of_sign a hsa
          have h2 := F64TwoSum.value_nonneg_of_sign b (by rw [← hc, hsa])
          positivity
        · have h1 := F64TwoSum.value_nonpos_of_sign a hsa
          have h2 := F64TwoSum.value_nonpos_of_sign b (by rw [← hc, hsa])
          nlinarith
      linarith
    rw [hs]; rfl
  · rw [ite_eq_left hp.le, show value a * value b = |value a * value b| by
      rw [abs_of_pos hp], habs, ← dyadic_pos _ hpos]
    congr 1
    have hs : (Wasm.IEEE64.sign a != Wasm.IEEE64.sign b) = false := by
      by_contra hc
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_false] at hc
      have : value a * value b ≤ 0 := by
        cases hsa : Wasm.IEEE64.sign a
        · have h1 := F64TwoSum.value_nonneg_of_sign a hsa
          have h2 := F64TwoSum.value_nonpos_of_sign b (by
            cases hsb : Wasm.IEEE64.sign b
            · exact absurd (hsa.trans hsb.symm) (by simpa using hc)
            · rfl)
          nlinarith
        · have h1 := F64TwoSum.value_nonpos_of_sign a hsa
          have h2 := F64TwoSum.value_nonneg_of_sign b (by
            cases hsb : Wasm.IEEE64.sign b
            · rfl
            · exact absurd (hsa.trans hsb.symm) (by simpa using hc))
          nlinarith
      linarith
    exact hs

/-- The value of a rounded product of finite operands is the value of the reference of the exact
product. -/
theorem value_mul (a b : UInt64) (ha : Finite a) (hb : Finite b) :
    value (Wasm.IEEE64.mul a b) =
      value (F64SignedRounding.roundNearestEven (value a * value b)) := by
  by_cases h : value a * value b = 0
  · rw [h, reference_zero]
    have hz : Wasm.IEEE64.scaledMagnitude a = 0 ∨ Wasm.IEEE64.scaledMagnitude b = 0 := by
      rcases mul_eq_zero.mp h with h0 | h0
      · left
        have := F64RoundNearest.abs_value a
        rw [h0, abs_zero] at this
        have h' : ((Wasm.IEEE64.scaledMagnitude a : ℕ) : ℝ) = 0 := by
          field_simp at this; linarith
        exact_mod_cast h'
      · right
        have := F64RoundNearest.abs_value b
        rw [h0, abs_zero] at this
        have h' : ((Wasm.IEEE64.scaledMagnitude b : ℕ) : ℝ) = 0 := by
          field_simp at this; linarith
        exact_mod_cast h'
    have hz' : (Wasm.IEEE64.scaledMagnitude a == 0 || Wasm.IEEE64.scaledMagnitude b == 0) = true := by
      rcases hz with h0 | h0 <;> simp [h0]
    simp only [Wasm.IEEE64.mul, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, hz', ite_true]
    exact value_signMask _
  · rw [mul_eq a b ha hb h]

/-- A product of finite operands is finite exactly when the exact product lies below the overflow
threshold in magnitude. -/
theorem finite_mul_iff (a b : UInt64) (ha : Finite a) (hb : Finite b) :
    Finite (Wasm.IEEE64.mul a b) ↔ |value a * value b| < T := by
  by_cases h : value a * value b = 0
  · rw [h, abs_zero]
    refine ⟨fun _ => F64PositiveRounding.threshold_positive, fun _ => ?_⟩
    have hz : Wasm.IEEE64.scaledMagnitude a = 0 ∨ Wasm.IEEE64.scaledMagnitude b = 0 := by
      rcases mul_eq_zero.mp h with h0 | h0
      · left
        have := F64RoundNearest.abs_value a
        rw [h0, abs_zero] at this
        have h' : ((Wasm.IEEE64.scaledMagnitude a : ℕ) : ℝ) = 0 := by
          field_simp at this; linarith
        exact_mod_cast h'
      · right
        have := F64RoundNearest.abs_value b
        rw [h0, abs_zero] at this
        have h' : ((Wasm.IEEE64.scaledMagnitude b : ℕ) : ℝ) = 0 := by
          field_simp at this; linarith
        exact_mod_cast h'
    have hz' : (Wasm.IEEE64.scaledMagnitude a == 0 || Wasm.IEEE64.scaledMagnitude b == 0) = true := by
      rcases hz with h0 | h0 <;> simp [h0]
    simp only [Wasm.IEEE64.mul, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, hz', ite_true]
    cases (Wasm.IEEE64.sign a != Wasm.IEEE64.sign b) <;> (unfold CodeLib.IEEE64.Finite; decide)
  · rw [mul_eq a b ha hb h]
    refine ⟨fun hf => ?_, fun hl => (reference_nearest _ hl 0 (by
      unfold CodeLib.IEEE64.Finite; decide)).1⟩
    by_contra hc
    exact reference_infinite _ (le_of_not_gt hc) hf

/-- A finite rounded product lies below the threshold and is nearest. -/
theorem mul_nearest (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.mul a b)) :
    |value a * value b| < T ∧ Nearest (Wasm.IEEE64.mul a b) (value a * value b) := by
  have hT := (finite_mul_iff a b ha hb).mp hs
  refine ⟨hT, fun v hv => ?_⟩
  rw [value_mul a b ha hb]
  exact (reference_nearest _ hT v hv).2

/-- A product that a word holds is computed exactly. -/
theorem mul_exact (a b : UInt64) (ha : Finite a) (hb : Finite b) (hr : Rep (value a * value b)) :
    Finite (Wasm.IEEE64.mul a b) ∧ value (Wasm.IEEE64.mul a b) = value a * value b := by
  obtain ⟨w, hw, hv⟩ := hr
  have hT : |value a * value b| < T := by rw [← hv]; exact abs_lt_T w hw
  have hs : Finite (Wasm.IEEE64.mul a b) := (finite_mul_iff a b ha hb).mpr hT
  exact ⟨hs, eq_of_nearest (mul_nearest a b ha hb hs).2 ⟨w, hw, hv⟩⟩

/-- A nearest word to a number at or above the least normal magnitude and below the threshold
lies within the fraction `2 ^ -53` of it. -/
theorem nearest_rel (c : UInt64) (y : ℝ) (hn : Nearest c y) (hT : |y| < T)
    (hy : 2 ^ 52 / 2 ^ 1074 ≤ |y|) : |value c - y| ≤ 1 / 2 ^ 53 * |y| := by
  -- the binade of `y`
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ, (2 : ℝ) ^ (52 + g) / 2 ^ 1074 ≤ |y| ∧
      |y| < 2 ^ (53 + g) / 2 ^ 1074 := by
    have hpos : 0 < |y| * 2 ^ 1074 := by positivity
    set z := |y| * 2 ^ 1074 with hz
    have hz1 : 2 ^ 52 ≤ z := by
      rw [hz]; rwa [div_le_iff₀ (by positivity)] at hy
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (2 : ℝ) ^ m ≤ z ∧ z < 2 ^ (m + 1) := by
      refine ⟨Nat.log 2 ⌊z⌋₊, ?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ z := le_trans (by norm_num) hz1
        have := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr h1).ne'
        calc (2 : ℝ) ^ Nat.log 2 ⌊z⌋₊ = ((2 ^ Nat.log 2 ⌊z⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ⌊z⌋₊ := by exact_mod_cast this
          _ ≤ z := Nat.floor_le hpos.le
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊z⌋₊
        calc z < ⌊z⌋₊ + 1 := Nat.lt_floor_add_one z
          _ ≤ ((2 ^ (Nat.log 2 ⌊z⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast this
          _ = 2 ^ (Nat.log 2 ⌊z⌋₊ + 1) := by push_cast; rfl
    have hm52 : 52 ≤ m := by
      by_contra hc
      have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine ⟨m - 52, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), show 52 + (m - 52) = m by omega]; exact hm1
    · rw [lt_div_iff₀ (by positivity), show 53 + (m - 52) = m + 1 by omega]; exact hm2
  have hg : g ≤ 2045 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (52 + 2046) / 2 ^ 1074 ≤ 2 ^ (52 + g) / 2 ^ 1074 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have h2 : T < 2 ^ (52 + 2046) / 2 ^ 1074 := by rw [T_eq]; norm_num
    linarith
  obtain ⟨p, ⟨w, hw, hv⟩, hp⟩ := near_grid y g hg hg2 hT
  have h1 := hn w hw
  rw [hv] at h1
  have h3 : (2 : ℝ) ^ g / 2 / 2 ^ 1074 = 1 / 2 ^ 53 * (2 ^ (52 + g) / 2 ^ 1074) := by
    rw [pow_add]; ring
  have h4 : 1 / 2 ^ 53 * (2 ^ (52 + g) / 2 ^ 1074) ≤ 1 / 2 ^ 53 * |y| :=
    mul_le_mul_of_nonneg_left hg1 (by positivity)
  linarith

#print axioms dyadic_pos
#print axioms mul_eq
#print axioms value_mul
#print axioms finite_mul_iff
#print axioms mul_exact
#print axioms nearest_rel

end Library.Numerics.ErrorFree.RoundingMul
