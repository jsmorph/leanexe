module

public import Library.Numerics.Arithmetic.Fma.FmaRound
public import Library.Numerics.Arithmetic.Fma.FmaNearestEven
public import LeanExe.ProofKit.F64NegateOps
public import LeanExe.ProofKit.F64Magnitude
public import LeanExe.ProofKit.F64SignedRounding
public import LeanExe.ProofKit.F64TwoSum

@[expose] public section

/-!
Talos's rounded addition is the nearest-even rounding.  `roundShift_spec` states that
`Wasm.IEEE32.roundShift n s` rounds `n / 2 ^ s` to the nearest integer, the even one at a tie, in
the inequalities of `FmaGrid.RoundsTo`.  `round_pos` equates `Wasm.IEEE64.roundScaledMagnitude false n`
with the nonnegative reference `F64PositiveRounding.roundNearestEven` of `n · 2 ^ -1074` through
`FmaNearestEven.positive_reference`, whose packed word is the word that `roundScaledMagnitude`
encodes.  `add_eq` follows for finite operands with a nonzero sum, `value_add` gives the value of
every sum of finite operands, and `finite_add_iff` states that the sum is finite exactly when the
exact sum lies below the overflow threshold `2 ^ 1024 - 2 ^ 970`.  `reference_nearest` states that a
finite reference is no farther from its argument than any finite word.
-/

namespace Library.Numerics.ErrorFree.Rounding

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma

set_option exponentiation.threshold 4096

/-- `Wasm.IEEE32.roundShift n s` is the integer nearest to `n / 2 ^ s`, the even one at a tie. -/
theorem roundShift_spec (n s : ℕ) (hs : 1 ≤ s) :
    2 * n ≤ (2 * Wasm.IEEE32.roundShift n s + 1) * 2 ^ s ∧
      2 * Wasm.IEEE32.roundShift n s * 2 ^ s ≤ 2 * n + 2 ^ s ∧
      (2 * n = (2 * Wasm.IEEE32.roundShift n s + 1) * 2 ^ s ∨
          2 * n + 2 ^ s = 2 * Wasm.IEEE32.roundShift n s * 2 ^ s →
        Wasm.IEEE32.roundShift n s % 2 = 0) := by
  have hR : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have hdm := Nat.div_add_mod n (2 ^ s)
  have hml := Nat.mod_lt n (show 0 < 2 ^ s by positivity)
  have hhalf : 2 ^ s / 2 = 2 ^ (s - 1) := by rw [hR]; omega
  unfold Wasm.IEEE32.roundShift
  simp only [hhalf]
  generalize n / 2 ^ s = q at hdm ⊢
  generalize n % 2 ^ s = r at hdm hml ⊢
  rw [hR] at hdm hml ⊢
  generalize 2 ^ (s - 1) = H at hdm hml ⊢
  have e1 : (2 * (q + 1) + 1) * (2 * H) = 4 * (q * H) + 6 * H := by ring
  have e2 : 2 * (q + 1) * (2 * H) = 4 * (q * H) + 4 * H := by ring
  have e3 : (2 * q + 1) * (2 * H) = 4 * (q * H) + 2 * H := by ring
  have e4 : 2 * q * (2 * H) = 4 * (q * H) := by ring
  have hn : n = 2 * (q * H) + r := by rw [← hdm]; ring
  split_ifs with h1 h2 h3
  · rw [e3, e4]; generalize q * H = A at hn ⊢; omega
  · rw [e1, e2]; generalize q * H = A at hn ⊢; omega
  · rw [e3, e4]
    refine ⟨by generalize q * H = A at hn ⊢; omega, by generalize q * H = A at hn ⊢; omega,
      fun _ => by simpa using h3⟩
  · rw [e1, e2]
    have hq : q % 2 = 1 := by simp at h3; omega
    refine ⟨by generalize q * H = A at hn ⊢; omega, by generalize q * H = A at hn ⊢; omega,
      fun _ => by omega⟩

theorem zero_or (w : UInt64) : ((0 : UInt64) <<< 63) ||| w = w := by simp

theorem infinity_false : Wasm.IEEE64.infinity false = F64PositiveRounding.positiveInfinity := by
  decide

theorem packWord_inf : ((0 : UInt64) <<< 63) ||| 0x7FF0000000000000 =
    F64PositiveRounding.positiveInfinity := by decide

theorem encode_pos (e f : ℕ) :
    Wasm.IEEE64.encodeFinite false e f = UInt64.ofNat (e * 2 ^ 52 + f) := by
  simp [Wasm.IEEE64.encodeFinite]

/-- The word of biased exponent `sh + 1` and significand `Q`, between `2 ^ 52` and `2 ^ 53`,
or positive infinity from the exponent field 2047 on. -/
def packed (sh Q : ℕ) : UInt64 :=
  if 2047 ≤ sh + 1 ∨ 2047 * 2 ^ 52 ≤ sh * 2 ^ 52 + Q then F64PositiveRounding.positiveInfinity
  else UInt64.ofNat (sh * 2 ^ 52 + Q)

theorem packWord_eq (sh Q : ℕ) : FmaGrid.packWord 0 (sh + 1) Q = packed sh Q := by
  unfold FmaGrid.packWord packed
  by_cases h1 : 2047 ≤ sh + 1
  · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), packWord_inf]
  · rw [ite_eq_right h1]
    by_cases h2 : 2047 * 2 ^ 52 ≤ sh * 2 ^ 52 + Q
    · rw [ite_eq_left (show 0x7FF0000000000000 ≤ (sh + 1 - 1) * 2 ^ 52 + Q by
        simp only [Nat.add_sub_cancel]; norm_num at h2 ⊢; omega),
        ite_eq_left (Or.inr h2), packWord_inf]
    · rw [ite_eq_right (show ¬ 0x7FF0000000000000 ≤ (sh + 1 - 1) * 2 ^ 52 + Q by
        simp only [Nat.add_sub_cancel]; norm_num at h2 ⊢; omega),
        ite_eq_right (by tauto), zero_or, Nat.add_sub_cancel]

theorem roundScaled_large (n : ℕ) (h53 : ¬ n < 2 ^ 53) (Q : ℕ)
    (hQ : Wasm.IEEE32.roundShift n (Nat.log2 n - 52) = Q) (hQ52 : 2 ^ 52 ≤ Q)
    (hQ53 : Q ≤ 2 ^ 53) :
    Wasm.IEEE64.roundScaledMagnitude false n = packed (Nat.log2 n - 52) Q := by
  have h52 : ¬ n < 2 ^ 52 := fun h => h53 (lt_of_lt_of_le h (by norm_num))
  unfold Wasm.IEEE64.roundScaledMagnitude packed
  rw [ite_eq_right h52, ite_eq_right h53]
  dsimp only
  rw [hQ]
  generalize Nat.log2 n - 52 = sh
  by_cases hQe : Q = 2 ^ 53
  · subst hQe
    simp only [beq_self_eq_true, ite_true]
    by_cases hE : 0x7FF ≤ sh + 1 + 1
    · rw [ite_eq_left hE, infinity_false, ite_eq_left (by omega)]
    · rw [ite_eq_right hE, ite_eq_right (by omega), encode_pos]
      exact congrArg UInt64.ofNat (by norm_num; omega)
  · have hQlt : Q < 2 ^ 53 := lt_of_le_of_ne hQ53 hQe
    simp only [beq_iff_eq, hQe, ite_false]
    by_cases hE : 0x7FF ≤ sh + 1
    · rw [ite_eq_left hE, infinity_false, ite_eq_left (Or.inl (by omega))]
    · rw [ite_eq_right hE, ite_eq_right (by omega), encode_pos]
      exact congrArg UInt64.ofNat (by norm_num at hQ52 ⊢; omega)

theorem roundScaled_small (n : ℕ) (h53 : n < 2 ^ 53) :
    Wasm.IEEE64.roundScaledMagnitude false n = UInt64.ofNat n := by
  unfold Wasm.IEEE64.roundScaledMagnitude
  by_cases h52 : n < 2 ^ 52
  · rw [ite_eq_left h52, encode_pos]
    simp
  · rw [ite_eq_right h52, ite_eq_left h53, encode_pos]
    exact congrArg UInt64.ofNat (by norm_num at h52 ⊢; omega)

/-- The rounding of a positive magnitude `n` in units of `2 ^ -1074` is its nonnegative
reference. -/
theorem round_pos (n : ℕ) (hn : 0 < n) :
    Wasm.IEEE64.roundScaledMagnitude false n =
      F64PositiveRounding.roundNearestEven ((n : ℝ) / 2 ^ 1074) := by
  have hY : (n : ℝ) / 2 ^ 1074 = ((n * 2 ^ 1326 : ℕ) : ℝ) / 2 ^ 2400 := by
    push_cast
    field_simp
    ring
  rw [hY]
  by_cases h53 : n < 2 ^ 53
  · -- subnormal and least normal binades: the magnitude is exact
    have hR : FmaGrid.RoundsTo (n * 2 ^ 1326) 1 n := by
      apply FmaRound.roundsTo_exact _ 1 n le_rfl
      · unfold FmaGrid.spacing; rfl
      · unfold FmaGrid.spacing
        exact Nat.mul_lt_mul_of_pos_right h53 (by positivity)
      · exact Or.inl rfl
    rw [FmaNearestEven.positive_reference _ _ _ hR, roundScaled_small n h53,
      show (1 : ℕ) = 0 + 1 from rfl, packWord_eq]
    unfold packed
    rw [ite_eq_right (by norm_num at h53 ⊢; omega)]
    simp
  · have hn0 : n ≠ 0 := by omega
    have hlog : 53 ≤ Nat.log2 n := (Nat.le_log2 hn0).2 (by omega)
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hge : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
    have hsh1 : 1 ≤ Nat.log2 n - 52 := by omega
    obtain ⟨r1, r2, r3⟩ := roundShift_spec n (Nat.log2 n - 52) hsh1
    generalize hQ : Wasm.IEEE32.roundShift n (Nat.log2 n - 52) = Q at r1 r2 r3
    have hRT : FmaGrid.RoundsTo (n * 2 ^ 1326) (Nat.log2 n - 52 + 1) Q := by
      apply FmaRound.roundsTo_of n 1326 (Nat.log2 n - 52 + 1) Q (Nat.log2 n - 52) (by omega)
        (by omega)
      · unfold FmaGrid.spacing
        rw [← pow_add, show 53 + (Nat.log2 n - 52 + 1 + 1325) = (Nat.log2 n + 1) + 1326 by omega,
          pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      · right
        unfold FmaGrid.spacing
        rw [← pow_add, show 52 + (Nat.log2 n - 52 + 1 + 1325) = Nat.log2 n + 1326 by omega,
          pow_add]
        exact Nat.mul_le_mul_right _ hge
      · exact r1
      · exact r2
      · exact r3
    obtain ⟨hQ53, hQ52⟩ := FmaGrid.significand_bounds _ _ _ hRT
    have hQ52' : 2 ^ 52 ≤ Q := hQ52.resolve_left (by omega)
    rw [FmaNearestEven.positive_reference _ _ _ hRT, packWord_eq,
      roundScaled_large n h53 Q hQ hQ52' hQ53]

/-- The rounding of a nonzero integer `z` in units of `2 ^ -1074`, with its sign, is its
signed reference. -/
theorem round_signed (z : ℤ) (hz : z ≠ 0) :
    Wasm.IEEE64.roundScaledMagnitude (decide (z < 0)) z.natAbs =
      F64SignedRounding.roundNearestEven ((z : ℝ) / 2 ^ 1074) := by
  have hp : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  unfold F64SignedRounding.roundNearestEven
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hr : ¬ (0 ≤ (z : ℝ) / 2 ^ 1074) := by
      have : (z : ℝ) < 0 := by exact_mod_cast hneg
      intro h
      have := (div_nonneg_iff.mp h)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith [show (0 : ℝ) < 2 ^ 1074 by positivity]
    rw [ite_eq_right hr, decide_eq_true hneg, show -((z : ℝ) / 2 ^ 1074) =
      ((z.natAbs : ℕ) : ℝ) / 2 ^ 1074 by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]; ring,
      ← round_pos _ hp, F64NegateOps.negate_roundScaledMagnitude]
    rfl
  · have hr : 0 ≤ (z : ℝ) / 2 ^ 1074 := by
      have : (0 : ℝ) < z := by exact_mod_cast hpos
      positivity
    rw [ite_eq_left hr, decide_eq_false (by omega), round_pos _ hp]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]

/-- The rounded sum of finite operands with a nonzero exact sum is the signed reference of the
exact sum. -/
theorem add_eq (a b : UInt64) (ha : Finite a) (hb : Finite b) (h : value a + value b ≠ 0) :
    Wasm.IEEE64.add a b = F64SignedRounding.roundNearestEven (value a + value b) := by
  have hS : value a + value b =
      ((Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b : ℤ) : ℝ) / 2 ^ 1074 := by
    simp only [value]; push_cast; ring
  have hz : Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b ≠ 0 := by
    intro h0; apply h; rw [hS, h0]; simp
  rw [hS, ← round_signed _ hz]
  simp only [Wasm.IEEE64.add, not_nan_of_finite ha, not_nan_of_finite hb,
    not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
    ite_false, beq_iff_eq, hz]

theorem value_signMask (s : Bool) : value (Wasm.IEEE64.signMask s) = 0 := by
  cases s
  · exact F64Magnitude.value_zero
  · have h : Wasm.IEEE64.scaledValue (Wasm.IEEE64.signMask true) = 0 := by decide
    simp [value, h]

/-- The value of the reference of 0 is 0. -/
theorem reference_zero : value (F64SignedRounding.roundNearestEven 0) = 0 := by
  unfold F64SignedRounding.roundNearestEven
  rw [ite_eq_left le_rfl, F64SignedRounding.positive_reference_zero]
  exact F64Magnitude.value_zero

/-- The value of a rounded sum of finite operands is the value of the reference of the exact
sum. -/
theorem value_add (a b : UInt64) (ha : Finite a) (hb : Finite b) :
    value (Wasm.IEEE64.add a b) =
      value (F64SignedRounding.roundNearestEven (value a + value b)) := by
  by_cases h : value a + value b = 0
  · have hz : Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b = 0 := by
      have : ((Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b : ℤ) : ℝ) = 0 := by
        have := h
        simp only [value] at this
        push_cast
        field_simp at this
        linarith
      exact_mod_cast this
    rw [h, reference_zero]
    simp only [Wasm.IEEE64.add, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, beq_iff_eq, hz, ite_true]
    split_ifs
    · exact value_signMask true
    · exact F64Magnitude.value_zero
  · rw [add_eq a b ha hb h]

/-- A nonnegative reference below the overflow threshold is no farther from its argument than any
finite word. -/
theorem positive_nearest (y : ℝ) (hy0 : 0 ≤ y) (hy : y < F64PositiveRounding.overflowThreshold)
    (v : UInt64) (hv : Finite v) :
    Finite (F64PositiveRounding.roundNearestEven y) ∧
      |value (F64PositiveRounding.roundNearestEven y) - y| ≤ |value v - y| := by
  rw [F64PositiveRounding.reference_finite y hy]
  have hne := F64NearestEven.roundNearestEven_spec y
  generalize F64NearestEven.roundNearestEven y = w at hne ⊢
  obtain ⟨hn, -⟩ := hne
  refine ⟨(F64NearestNonnegative.nearest_finite y w hn).1, ?_⟩
  cases hs : Wasm.IEEE64.sign v
  · exact hn.2 v (F64Magnitude.lt_limit_of_finite v hv hs)
  · have h0 := hn.2 0 (by decide)
    rw [F64Magnitude.value_zero] at h0
    have hv0 := F64TwoSum.value_nonpos_of_sign v hs
    calc |value w - y| ≤ |0 - y| := h0
      _ = y := by rw [zero_sub, abs_neg, abs_of_nonneg hy0]
      _ ≤ y - value v := by linarith
      _ ≤ |value v - y| := by rw [abs_sub_comm]; exact le_abs_self _

/-- A reference below the overflow threshold in magnitude is finite and no farther from its
argument than any finite word. -/
theorem reference_nearest (y : ℝ) (hy : |y| < F64PositiveRounding.overflowThreshold)
    (v : UInt64) (hv : Finite v) :
    Finite (F64SignedRounding.roundNearestEven y) ∧
      |value (F64SignedRounding.roundNearestEven y) - y| ≤ |value v - y| := by
  unfold F64SignedRounding.roundNearestEven
  split_ifs with h0
  · exact positive_nearest y h0 (by rw [abs_of_nonneg h0] at hy; exact hy) v hv
  · have hneg : y < 0 := lt_of_not_ge h0
    rw [abs_of_neg hneg] at hy
    obtain ⟨hnv, hnvv⟩ := F64Magnitude.negate_value v hv
    obtain ⟨hf, hd⟩ := positive_nearest (-y) (by linarith) hy _ hnv
    obtain ⟨hf', hv'⟩ := F64Magnitude.negate_value _ hf
    refine ⟨hf', ?_⟩
    rw [hv', show -value (F64PositiveRounding.roundNearestEven (-y)) - y =
      -(value (F64PositiveRounding.roundNearestEven (-y)) - -y) by ring, abs_neg]
    rw [hnvv, show -value v - -y = -(value v - y) by ring, abs_neg] at hd
    exact hd

/-- A reference at or beyond the overflow threshold in magnitude is infinite. -/
theorem reference_infinite (y : ℝ) (hy : F64PositiveRounding.overflowThreshold ≤ |y|) :
    ¬ Finite (F64SignedRounding.roundNearestEven y) := by
  unfold F64SignedRounding.roundNearestEven
  split_ifs with h0
  · rw [abs_of_nonneg h0] at hy
    rw [F64PositiveRounding.reference_overflow y hy]
    unfold CodeLib.IEEE64.Finite; decide
  · rw [abs_of_neg (lt_of_not_ge h0)] at hy
    rw [F64PositiveRounding.reference_overflow _ hy]
    unfold CodeLib.IEEE64.Finite; decide

/-- A sum of finite operands is finite exactly when the exact sum lies below the overflow
threshold in magnitude. -/
theorem finite_add_iff (a b : UInt64) (ha : Finite a) (hb : Finite b) :
    Finite (Wasm.IEEE64.add a b) ↔
      |value a + value b| < F64PositiveRounding.overflowThreshold := by
  by_cases h : value a + value b = 0
  · rw [h, abs_zero]
    refine ⟨fun _ => F64PositiveRounding.threshold_positive, fun _ => ?_⟩
    have hz : Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b = 0 := by
      have : ((Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b : ℤ) : ℝ) = 0 := by
        have := h
        simp only [value] at this
        push_cast
        field_simp at this
        linarith
      exact_mod_cast this
    simp only [Wasm.IEEE64.add, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, beq_iff_eq, hz, ite_true]
    split_ifs <;> (unfold CodeLib.IEEE64.Finite; decide)
  · rw [add_eq a b ha hb h]
    refine ⟨fun hf => ?_, fun hl => (reference_nearest _ hl 0 (by unfold CodeLib.IEEE64.Finite; decide)).1⟩
    by_contra hc
    exact reference_infinite _ (le_of_not_gt hc) hf

#print axioms roundShift_spec
#print axioms round_pos
#print axioms add_eq
#print axioms value_add
#print axioms reference_nearest
#print axioms finite_add_iff

end Library.Numerics.ErrorFree.Rounding
