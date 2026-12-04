module

public import Library.Numerics.Float64.Rounding.ExponentTheorem
public import Library.Numerics.Arithmetic.Fma.FmaRoundPack
public import Library.Numerics.Arithmetic.Fma.FmaNearestEven
public import Library.Numerics.Arithmetic.Fma.FmaSpecial

@[expose] public section

/-!
The theorems of `ldexp` and `scalbn`.  `scaleBits s m k` is the nearest-even word of
`(-1) ^ s · m · 2 ^ k` (`scaleBits_spec`): below `2 ^ -1076` the reference is a zero
(`reference_tiny`), from `2 ^ 1024` on an infinity, and in between `Fma.roundPack` packs the
rounding of `m · 2 ^ (k + 2400)` in units of `2 ^ -2400`, which `FmaNearestEven.signed_reference`
equates with the reference.  The clamp of `n` to `[-3000, 3000]` keeps the exponent in the range
of the reference's underflow or overflow, so `ldexp` rounds `x · 2 ^ n` for every `n`.
-/

namespace Library.Numerics.Float64.Rounding.ScaleTheorem

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode FmaWords FmaGrid
  RoundingWords ExponentTheorem Spec

theorem toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  by_cases h : a ≤ b
  · have h' := Int64.le_iff_toInt_le.mp h
    simp only [h, ↓reduceIte]
    omega
  · have h' : ¬a.toInt ≤ b.toInt := fun h'' => h (Int64.le_iff_toInt_le.mpr h'')
    simp only [h, ↓reduceIte]
    omega

theorem toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = _
  by_cases h : a ≤ b
  · have h' := Int64.le_iff_toInt_le.mp h
    simp only [h, ↓reduceIte]
    omega
  · have h' : ¬a.toInt ≤ b.toInt := fun h'' => h (Int64.le_iff_toInt_le.mpr h'')
    simp only [h, ↓reduceIte]
    omega

set_option exponentiation.threshold 4096 in
/-- The nearest-even word of a nonnegative number below `2 ^ -1075`, half the least subnormal, is
positive zero. -/
theorem reference_tiny (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1 / 2 ^ 1075) :
    F64PositiveRounding.roundNearestEven y = 0 := by
  have ht : y < F64PositiveRounding.overflowThreshold := by
    rw [show F64PositiveRounding.overflowThreshold = (2 : ℝ) ^ 1024 - 2 ^ 970 from rfl]
    have : (1 : ℝ) / 2 ^ 1075 < 2 ^ 1024 - 2 ^ 970 := by norm_num
    linarith
  rw [F64PositiveRounding.reference_finite y ht]
  have hs := F64NearestEven.roundNearestEven_spec y
  set r := F64NearestEven.roundNearestEven y
  by_contra hne
  have hpos : 1 ≤ r.toNat := by
    rcases Nat.eq_zero_or_pos r.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (h.trans (by decide))) hne
    · exact h
  have hlim : F64NearestNonnegative.limit < 2 ^ 63 := by decide
  have hr63 : r.toNat < 2 ^ 63 := lt_trans hs.1.1 hlim
  have hle := (F64PositiveOrder.value_le_iff (left := (1 : UInt64)) (right := r) (by decide)
    hr63).mpr (by simpa using hpos)
  have h1v : value (1 : UInt64) = 1 / 2 ^ 1074 := by
    rw [value]
    have : Wasm.IEEE64.scaledValue 1 = 1 := by decide
    rw [this]; norm_num
  have hd := hs.1.2 0 (by decide)
  have hz : value (0 : UInt64) = 0 := by
    rw [value]
    have : Wasm.IEEE64.scaledValue 0 = 0 := by decide
    rw [this]; norm_num
  rw [hz, zero_sub, abs_neg, abs_of_nonneg h0] at hd
  rw [h1v] at hle
  have : |value r - y| ≥ value r - y := le_abs_self _
  have h2 : (1 : ℝ) / 2 ^ 1074 = 2 * (1 / 2 ^ 1075) := by norm_num
  linarith

theorem not_nan_reference (y : ℝ) :
    Wasm.IEEE64.isNaN (F64SignedRounding.roundNearestEven y) = false :=
  FmaSpecial.reference_not_nan y

set_option exponentiation.threshold 4096 in
/-- `scaleBits s m k` is the nearest-even word of `(-1) ^ s · m · 2 ^ K`, for an exponent `K` equal
to `k`, or beyond `1023` or below `-1140` together with `k`. -/
theorem scaleBits_spec (s m : UInt64) (k : Int64) (K : ℤ) (hs : s = 0 ∨ s = 1) (hm : 0 < m.toNat)
    (hK : K = k.toInt ∨ (1023 < k.toInt ∧ 1023 < K) ∨ (k.toInt < -1140 ∧ K < -1140)) :
    scaleBits s m k =
      F64SignedRounding.roundNearestEven ((if s = 1 then -(m.toNat : ℝ) else m.toNat) * 2 ^ K) := by
  have hm64 := m.toNat_lt
  have hmr : (1 : ℝ) ≤ m.toNat := by exact_mod_cast hm
  have hmr' : (m.toNat : ℝ) < 2 ^ 64 := by exact_mod_cast hm64
  unfold scaleBits
  by_cases hlo : k < -1140
  · rw [ite_eq_left hlo]
    have hk := Int64.lt_iff_toInt_lt.mp hlo
    have hk' : (-1140 : Int64).toInt = -1140 := by decide
    rw [hk'] at hk
    have hKlo : K < -1140 := by omega
    have hy : (m.toNat : ℝ) * 2 ^ K < 1 / 2 ^ 1075 := by
      have h1 : (2 : ℝ) ^ K ≤ 2 ^ (-1141 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (m.toNat : ℝ) * 2 ^ K ≤ 2 ^ 64 * 2 ^ (-1141 : ℤ) :=
        mul_le_mul hmr'.le h1 (by positivity) (by positivity)
      have h3 : (2 : ℝ) ^ 64 * 2 ^ (-1141 : ℤ) < 1 / 2 ^ 1075 := by norm_num
      exact lt_of_le_of_lt h2 h3
    have hy0 : (0 : ℝ) ≤ (m.toNat : ℝ) * 2 ^ K := by positivity
    rcases hs with rfl | rfl
    · rw [ite_eq_right (by decide), F64SignedRounding.roundNearestEven, ite_eq_left hy0,
        reference_tiny _ hy0 hy]
      decide
    · rw [ite_eq_left rfl, F64SignedRounding.roundNearestEven,
        ite_eq_right (by intro h; nlinarith [show (0 : ℝ) < m.toNat * 2 ^ K by positivity]),
        neg_mul, neg_neg, reference_tiny _ hy0 hy]
      decide
  rw [ite_eq_right hlo]
  by_cases hhi : k > 1023
  · rw [ite_eq_left hhi]
    have hk := Int64.lt_iff_toInt_lt.mp hhi
    have hk' : (1023 : Int64).toInt = 1023 := by decide
    rw [hk'] at hk
    have hKhi : 1023 < K := by omega
    have hy : F64PositiveRounding.overflowThreshold ≤ (m.toNat : ℝ) * 2 ^ K := by
      rw [show F64PositiveRounding.overflowThreshold = (2 : ℝ) ^ 1024 - 2 ^ 970 from rfl]
      have h1 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (1024 : ℤ) ≤ (m.toNat : ℝ) * 2 ^ K :=
        calc (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ K := h1
          _ = 1 * 2 ^ K := by ring
          _ ≤ (m.toNat : ℝ) * 2 ^ K := mul_le_mul_of_nonneg_right hmr (by positivity)
      have h3 : (2 : ℝ) ^ 1024 - 2 ^ 970 ≤ (2 : ℝ) ^ (1024 : ℤ) := by
        rw [zpow_ofNat]; norm_num
      linarith
    have hy0 : (0 : ℝ) ≤ (m.toNat : ℝ) * 2 ^ K := by positivity
    rcases hs with rfl | rfl
    · rw [ite_eq_right (by decide), F64SignedRounding.roundNearestEven, ite_eq_left hy0,
        F64PositiveRounding.reference_overflow _ hy]
      decide
    · rw [ite_eq_left rfl, F64SignedRounding.roundNearestEven,
        ite_eq_right (by intro h; nlinarith [show (0 : ℝ) < m.toNat * 2 ^ K by positivity]),
        neg_mul, neg_neg, F64PositiveRounding.reference_overflow _ hy]
      decide
  rw [ite_eq_right hhi]
  have hk1 : -1140 ≤ k.toInt := by
    have := mt Int64.lt_iff_toInt_lt.mpr hlo
    have hk' : (-1140 : Int64).toInt = -1140 := by decide
    rw [hk'] at this; omega
  have hk2 : k.toInt ≤ 1023 := by
    have := mt Int64.lt_iff_toInt_lt.mpr hhi
    have hk' : (1023 : Int64).toInt = 1023 := by decide
    rw [hk'] at this; omega
  have hKk : K = k.toInt := by omega
  subst hKk
  have hw : (k + 2400).toUInt64.toNat = (k.toInt + 2400).toNat := by
    have h1 := Signed64Value.toNat_toUInt64 (k + 2400)
    have h2 : (k + 2400).toInt = k.toInt + 2400 := by
      rw [Int64.toInt_add, show (2400 : Int64).toInt = 2400 by decide]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [h2] at h1
    omega
  have hpair : pair 0 m = m.toNat := by simp [pair]
  obtain ⟨E, Q, hrp, hrt, -⟩ := FmaRoundPack.roundPack_spec s (k + 2400).toUInt64 0 m
    (by rw [hpair]; omega) (by rw [hpair]; omega) (by rw [hw]; omega)
  rw [hrp, hpair, hw] at *
  have hY : 0 < m.toNat * 2 ^ (k.toInt + 2400).toNat := Nat.mul_pos hm (by positivity)
  rw [← FmaNearestEven.signed_reference _ E Q s hs hY hrt]
  congr 1
  have hz : (2 : ℝ) ^ k.toInt = (2 : ℝ) ^ (k.toInt + 2400).toNat / 2 ^ 2400 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ two_ne_zero, zpow_ofNat,
      mul_div_assoc, div_self (by positivity), mul_one]
  rw [hz]
  push_cast
  split_ifs <;> ring

/-- `ldexp` is C's `ldexp`: the nearest-even rounding of `x · 2 ^ n` for a finite nonzero `x`, and
`x` itself for a zero, an infinity, or a NaN. -/
theorem ldexp_spec (x : Float) (n : Int64) : Scales x n (ldexp x n) := by
  have he := exponent_bits x.toBits
  have hz := zero_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  simp only [ldexp]
  by_cases hc : ((x.toBits >>> 52) &&& 0x7FF == 0x7FF || x.toBits <<< 1 == 0) = true
  · rw [ite_eq_left hc]
    refine ⟨fun hf hv => absurd hc ?_, fun _ => rfl⟩
    rw [Bool.or_eq_true, exponent_beq, hz]
    simp only [decide_eq_true_eq, not_or]
    exact ⟨finite_ne _ hf, fun h => hv (hmz.mp h)⟩
  rw [ite_eq_right hc]
  rw [Bool.or_eq_true, exponent_beq, hz] at hc
  simp only [decide_eq_true_eq, not_or] at hc
  obtain ⟨hne, hnz⟩ := hc
  have hfin : Finite x.toBits := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; simpa using hne
  have hv0 : value x.toBits ≠ 0 := fun h => hnz (hmz.mpr h)
  refine ⟨fun _ _ => ?_, fun h => ?_⟩
  swap
  · rcases h with h | h
    · exact absurd hfin h
    · exact absurd h hv0
  have hsig := msig_bits x.toBits
  have hexp := mexp_bits x.toBits
  have hmpos := msig_pos x.toBits hnz
  have hmexp1 := mexp_pos x.toBits
  have hmexp2 := mexp_le x.toBits hfin
  have hsb := sign_bit x.toBits
  generalize hmw : (if (x.toBits >>> 52) &&& 0x7FF == 0 then x.toBits &&& 0xFFFFFFFFFFFFF
    else (x.toBits &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000) = mw at hsig ⊢
  generalize hew : (if (x.toBits >>> 52) &&& 0x7FF == 0 then (1 : UInt64)
    else (x.toBits >>> 52) &&& 0x7FF) = ew at hexp ⊢
  have hek : (ew.toInt64 - 1075 + max (-3000) (min 3000 n)).toInt =
      (mexp x.toBits : ℤ) - 1075 + max (-3000) (min 3000 n.toInt) := by
    have h1 : ew.toInt64.toInt = mexp x.toBits := by
      rw [Signed64Value.toInt_toInt64, hexp, ite_eq_left (by omega)]
    have h2 : (max (-3000) (min 3000 n)).toInt = max (-3000) (min 3000 n.toInt) := by
      rw [toInt_max, toInt_min, show (-3000 : Int64).toInt = -3000 by decide,
        show (3000 : Int64).toInt = 3000 by decide]
    have hc1 : -3000 ≤ max (-3000) (min 3000 n.toInt) := le_max_left _ _
    have hc2 : max (-3000) (min 3000 n.toInt) ≤ 3000 := max_le (by norm_num) (min_le_left _ _)
    have h3 : (ew.toInt64 - 1075).toInt = (mexp x.toBits : ℤ) - 1075 := by
      rw [Int64.toInt_sub, h1, show (1075 : Int64).toInt = 1075 by decide]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [Int64.toInt_add, h3, h2]
    generalize max (-3000) (min 3000 n.toInt) = c at hc1 hc2 ⊢
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hs01 : x.toBits >>> 63 = 0 ∨ x.toBits >>> 63 = 1 := by
    by_cases h : Wasm.IEEE64.sign x.toBits
    · right; apply UInt64.toNat_inj.mp; rw [hsb, ite_eq_left h]; rfl
    · left; apply UInt64.toNat_inj.mp; rw [hsb, ite_eq_right h]; rfl
  have hspec := scaleBits_spec (x.toBits >>> 63) mw
    (ew.toInt64 - 1075 + max (-3000) (min 3000 n))
    ((mexp x.toBits : ℤ) - 1075 + n.toInt) hs01 (by rw [hsig]; exact hmpos) (by
      rw [hek]
      rcases lt_or_ge n.toInt (-3000) with h1 | h1
      · rw [min_eq_right (by omega : n.toInt ≤ 3000), max_eq_left (by omega : n.toInt ≤ -3000)]
        right; right; constructor <;> omega
      · rcases lt_or_ge 3000 n.toInt with h2 | h2
        · rw [min_eq_left h2.le, max_eq_right (by norm_num)]
          right; left; constructor <;> omega
        · rw [min_eq_right h2, max_eq_right h1]
          left; ring)
  rw [hspec, F64Bits.toBits_ofBits, not_nan_reference]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  rw [value_units x.toBits, hsig]
  have hsgn : (x.toBits >>> 63 = 1) ↔ Wasm.IEEE64.sign x.toBits = true := by
    constructor
    · intro h; by_contra h'; have := hsb; rw [h, ite_eq_right h'] at this; exact absurd this (by decide)
    · intro h; apply UInt64.toNat_inj.mp; rw [hsb, ite_eq_left h]; rfl
  have hp : (2 : ℝ) ^ ((mexp x.toBits : ℤ) - 1075 + n.toInt) =
      (2 : ℝ) ^ (mexp x.toBits + 1325) / 2 ^ 2400 * 2 ^ n.toInt := by
    rw [zpow_add₀ two_ne_zero, show ((mexp x.toBits : ℤ) - 1075) =
      ((mexp x.toBits + 1325 : ℕ) : ℤ) - ((2400 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  rw [hp]
  by_cases h : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left (hsgn.mpr h), ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right (fun h' => h (hsgn.mp h')), ite_eq_right h]; push_cast; ring

/-- `scalbn` is C's `scalbn`, which equals `ldexp`. -/
theorem scalbn_spec (x : Float) (n : Int64) : Scales x n (scalbn x n) := ldexp_spec x n

#print axioms reference_tiny
#print axioms scaleBits_spec
#print axioms ldexp_spec
#print axioms scalbn_spec

end Library.Numerics.Float64.Rounding.ScaleTheorem
