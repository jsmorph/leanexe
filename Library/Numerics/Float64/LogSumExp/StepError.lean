module

public import LeanExe.ProofKit.F64Compose
public import LeanExe.ProofKit.F64NearestRelative
public import LeanExe.ProofKit.F64NearestSteps
public import LeanExe.ProofKit.F64Decoded
public import LeanExe.ProofKit.F64NearestSum
public import LeanExe.ProofKit.F64Magnitude
public import LeanExe.ProofKit.F64Bits
public import Library.Numerics.Float64.Log1p.Log1pTheorem
public import Library.Numerics.Float64.Exp.ExpTheorem
public import LeanExe.ProofKit.F64UpperWord
public import LeanExe.ProofKit.F64Approx

@[expose] public section

/-!
Lemmas that the proofs of the family share.  `within_one_error` turns one step of a nonnegative
reference into an error: `3 y / 2 ^ 53`, plus `2 ^ -1019` for the subnormal range.
`within_two_near` moves one step of `y₁` to two steps of a nearby `y₂ ≤ y₁`, for the tiny
results that the programs return unchanged.  `one_add_tiny`, `div_one`, and `log1p_tiny` state
the exact operations of those paths, and `exp_neg_inf` and `exp_nan` the exponential at negative
infinity and at a NaN.
-/

namespace Library.Numerics.Float64.LogSumExp.StepError

open CodeLib.IEEE64 LeanExe.ProofKit

set_option exponentiation.threshold 4096

theorem finite_of_mod (c : UInt64) (h : c.toNat % 2 ^ 63 < 0x7FF0000000000000) : Finite c := by
  have hc := c.toNat_lt
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.exponent
  simp only [bne_iff_ne, ne_eq]
  omega

theorem ofNat_toNat (k : ℕ) (hk : k < 2 ^ 63) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)

/-- The nearest-even reference of a nonnegative `y` below the overflow threshold. -/
theorem reference_nearest (y : ℝ) (hyt : y < F64PositiveRounding.overflowThreshold) :
    F64NearestNonnegative.Nearest y (F64PositiveRounding.roundNearestEven y) := by
  rw [F64PositiveRounding.reference_finite y hyt]
  exact (F64NearestEven.roundNearestEven_spec y).1

/-- The position bounds of a word within one step of a nonnegative reference. -/
theorem position_bounds (y : ℝ) (hy0 : 0 ≤ y) (c : UInt64) (n : ℕ)
    (h : F64SignedRounding.WithinSteps n y c)
    (hr : (F64PositiveRounding.roundNearestEven y).toNat < 2 ^ 63) :
    (c.toNat < 2 ^ 63 → c.toNat ≤ (F64PositiveRounding.roundNearestEven y).toNat + n ∧
        (F64PositiveRounding.roundNearestEven y).toNat ≤ c.toNat + n) ∧
      (2 ^ 63 ≤ c.toNat → c.toNat - 2 ^ 63 + (F64PositiveRounding.roundNearestEven y).toNat ≤ n) := by
  obtain ⟨-, hp⟩ := h
  have href : F64SignedRounding.roundNearestEven y = F64PositiveRounding.roundNearestEven y := by
    simp only [F64SignedRounding.roundNearestEven, hy0, ite_true]
  rw [href, F64SignedRounding.position_of_lt _ hr] at hp
  have hp' := abs_le.mp hp
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [F64SignedRounding.position_of_lt _ hc] at hp'
    omega
  · have hneg : F64SignedRounding.position c = -((c.toNat - 2 ^ 63 : ℕ) : ℤ) := by
      simp only [F64SignedRounding.position, Wasm.IEEE64.sign, decide_eq_true hc, ite_true]
    rw [hneg] at hp'
    omega

/-- One step of a nonnegative `y` below `2 ^ 1023`: a finite word within `3 y / 2 ^ 53` of `y`,
and within `2 ^ -1019` more below `2 ^ -1021`. -/
theorem within_one_error (y : ℝ) (hy0 : 0 ≤ y) (hy : y < 2 ^ 1023) (c : UInt64)
    (h : F64SignedRounding.WithinSteps 1 y c) :
    Finite c ∧ |value c - y| ≤ 3 * y / 2 ^ 53 + 1 / 2 ^ 1019 := by
  have hyt : y < F64PositiveRounding.overflowThreshold := F64NearestSteps.below_threshold y hy
  set r := F64PositiveRounding.roundNearestEven y with hrd
  have hw : F64NearestNonnegative.Nearest y r := reference_nearest y hyt
  have hlim : F64NearestNonnegative.limit = 2047 * 2 ^ 52 := rfl
  have hv0 : value (UInt64.ofNat 0) = 0 := F64Magnitude.value_zero
  have hr2 : r.toNat ≤ 2046 * 2 ^ 52 := by
    have h3 := F64PositiveOrder.nearest_interval y r (UInt64.ofNat 0)
      (UInt64.ofNat (2046 * 2 ^ 52)) hw (by rw [ofNat_toNat 0 (by norm_num), hlim]; norm_num)
      (by rw [ofNat_toNat _ (by norm_num), hlim]; norm_num) (by rw [hv0]; exact hy0)
      (by
        rw [F64PositiveSpacing.boundary_value 2046 (by norm_num) (by norm_num)]
        have : (2 : ℝ) ^ (2046 + 51) / 2 ^ 1074 = 2 ^ 1023 := by norm_num
        rw [this]; exact hy.le)
    rw [ofNat_toNat _ (by norm_num)] at h3
    exact h3.2
  obtain ⟨hpos, hneg⟩ := position_bounds y hy0 c 1 h (by rw [← hrd]; omega)
  rw [← hrd] at hpos hneg
  have hfin : Finite c := by
    apply finite_of_mod
    rcases Nat.lt_or_ge c.toNat (2 ^ 63) with hc | hc
    · have := (hpos hc).1
      rw [Nat.mod_eq_of_lt hc]; omega
    · have := hneg hc
      have := c.toNat_lt
      omega
  refine ⟨hfin, ?_⟩
  have hslop : (0 : ℝ) ≤ 1 / 2 ^ 1019 := by positivity
  rcases le_or_gt (1 / 2 ^ 1021) y with hbig | hsmall
  · obtain ⟨e, he1, he2, hlo, hhi⟩ := F64NearestRelative.binade_of y
      (le_trans (by norm_num) hbig) hyt
    have he2' : 2 ≤ e := by
      by_contra hlt
      have : e = 1 := by omega
      subst this
      have : (2 : ℝ) ^ (1 + 52) / 2 ^ 1074 = 1 / 2 ^ 1021 := by norm_num
      linarith
    have he3 : e ≤ 2045 := by
      by_contra hlt
      have : (2 : ℝ) ^ (2046 + 51) ≤ 2 ^ (e + 51) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (2 : ℝ) ^ (2046 + 51) / 2 ^ 1074 = 2 ^ 1023 := by norm_num
      have h5 : (2 : ℝ) ^ (2046 + 51) / 2 ^ 1074 ≤ 2 ^ (e + 51) / 2 ^ 1074 :=
        div_le_div_of_nonneg_right this (by positivity)
      linarith
    have hhi' : y < 2 * ((2 : ℝ) ^ (e + 51) / 2 ^ 1074) := by
      rw [show e + 52 = (e + 51) + 1 by omega, pow_succ] at hhi
      linarith
    obtain ⟨h5, h3⟩ := F64Compose.error_of_within y c h e he2' (by omega) hlo hhi'
    set sp := (2 : ℝ) ^ (e - 1) / 2 ^ 1074 with hsp
    set B := (2 : ℝ) ^ (e + 51) / 2 ^ 1074 with hB
    have hsp0 : 0 < sp := by positivity
    have hBsp : B = 2 ^ 52 * sp := by
      rw [hB, hsp, show e + 51 = (e - 1) + 52 by omega, pow_add]
      ring
    by_cases hc : y + 2 * sp ≤ 2 * B
    · have := h3 hc
      have : 3 / 2 * sp ≤ 3 * y / 2 ^ 53 := by
        rw [hBsp] at hlo
        have h53 : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
        rw [le_div_iff₀ (by positivity), h53]
        nlinarith
      linarith
    · push Not at hc
      have : 5 / 2 * sp ≤ 3 * y / 2 ^ 53 := by
        rw [hBsp] at hc
        have h53 : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
        rw [le_div_iff₀ (by positivity), h53]
        have h52 : (16 : ℝ) ≤ 2 ^ 52 := by norm_num
        nlinarith
      linarith
  · -- below `2 ^ -1021` the reference and the word lie below `2 ^ -1020`
    have hB2 := F64PositiveSpacing.boundary_value 2 (by norm_num) (by norm_num)
    have hB3 := F64PositiveSpacing.boundary_value 3 (by norm_num) (by norm_num)
    have hr53 : r.toNat ≤ 2 * 2 ^ 52 := by
      have h3 := F64PositiveOrder.nearest_interval y r (UInt64.ofNat 0)
        (UInt64.ofNat (2 * 2 ^ 52)) hw (by rw [ofNat_toNat 0 (by norm_num), hlim]; norm_num)
        (by rw [ofNat_toNat _ (by norm_num), hlim]; norm_num) (by rw [hv0]; exact hy0)
        (by
          rw [hB2]
          have : (2 : ℝ) ^ (2 + 51) / 2 ^ 1074 = 1 / 2 ^ 1021 := by norm_num
          rw [this]; exact hsmall.le)
      rw [ofNat_toNat _ (by norm_num)] at h3
      exact h3.2
    have hcv : |value c| ≤ 1 / 2 ^ 1020 := by
      rcases Nat.lt_or_ge c.toNat (2 ^ 63) with hc | hc
      · have hcle := (hpos hc).1
        have h0 : 0 ≤ value c := by
          rw [F64Adjacent.unsigned_word_value c hc]; positivity
        have h1 : value c ≤ value (UInt64.ofNat (3 * 2 ^ 52)) :=
          (F64PositiveOrder.value_le_iff hc (by rw [ofNat_toNat _ (by norm_num)]; norm_num)).mpr
            (by rw [ofNat_toNat _ (by norm_num)]; omega)
        rw [hB3] at h1
        rw [abs_of_nonneg h0]
        have : (2 : ℝ) ^ (3 + 51) / 2 ^ 1074 = 1 / 2 ^ 1020 := by norm_num
        linarith
      · have hm := hneg hc
        have hct := c.toNat_lt
        rw [F64RoundNearest.abs_value]
        have hmag : Wasm.IEEE64.scaledMagnitude c ≤ 1 := by
          unfold Wasm.IEEE64.scaledMagnitude Wasm.IEEE64.exponent Wasm.IEEE64.fraction
          have he : c.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by omega
          simp only [he, beq_self_eq_true, ite_true]
          omega
        have : (Wasm.IEEE64.scaledMagnitude c : ℝ) ≤ 1 := by exact_mod_cast hmag
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 1020)
        have h3 : (2 : ℝ) ^ 1020 ≤ 2 ^ 1074 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        linarith
    have h1 := abs_sub (value c) y
    rw [abs_of_nonneg hy0] at h1
    have h3y : 0 ≤ 3 * y / 2 ^ 53 := by positivity
    have : (1 : ℝ) / 2 ^ 1020 + 1 / 2 ^ 1021 ≤ 1 / 2 ^ 1019 := by norm_num
    linarith

/-- Two steps through a nearby value: a word within one step of the reference of `y₁` lies
within two steps of the reference of `y₂` when both lie at or above the start of binade `a` and
closer than one spacing of that binade.  `F64Compose.within_two_of_close` with `a = 0`
allowed. -/
theorem within_two_at (y₁ y₂ : ℝ) (c : UInt64) (h : F64SignedRounding.WithinSteps 1 y₁ c)
    (a : ℕ) (ha : a < 2047) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (h₁ : value (UInt64.ofNat (a * 2 ^ 52)) ≤ y₁) (h₂ : value (UInt64.ofNat (a * 2 ^ 52)) ≤ y₂)
    (hd : |y₁ - y₂| < (2 : ℝ) ^ (a - 1) / 2 ^ 1074)
    (ht₁ : y₁ < F64PositiveRounding.overflowThreshold)
    (ht₂ : y₂ < F64PositiveRounding.overflowThreshold) :
    F64SignedRounding.WithinSteps 2 y₂ c := by
  have hw₁ := reference_nearest y₁ ht₁
  have hw₂ := reference_nearest y₂ ht₂
  have hst := F64RoundNearest.steps_of_nearest y₁ y₂ _ _ hw₁ hw₂ a ha h₁ h₂ hd
  have hp₁ := F64SignedRounding.positive_reference_le y₁
  have hp₂ := F64SignedRounding.positive_reference_le y₂
  obtain ⟨hcn, hcp⟩ := h
  refine ⟨hcn, ?_⟩
  have href (y : ℝ) (hy : 0 ≤ y) :
      F64SignedRounding.roundNearestEven y = F64PositiveRounding.roundNearestEven y := by
    simp only [F64SignedRounding.roundNearestEven, hy, ite_true]
  rw [href y₁ hy₁,
    F64SignedRounding.position_of_lt (F64PositiveRounding.roundNearestEven y₁) (by omega)] at hcp
  rw [href y₂ hy₂,
    F64SignedRounding.position_of_lt (F64PositiveRounding.roundNearestEven y₂) (by omega)]
  have h1 := abs_le.mp hcp
  rw [abs_le]
  constructor <;> omega

/-- A word within one step of the reference of `y₁` lies within two steps of the reference of
`y₂ ≤ y₁` when `y₁ - y₂ ≤ y₂ / 2 ^ 54`, and `y₁ - y₂ < 2 ^ -1074` when `y₂` is subnormal. -/
theorem within_two_near (y₁ y₂ : ℝ) (c : UInt64) (h : F64SignedRounding.WithinSteps 1 y₁ c)
    (hy₂ : 0 ≤ y₂) (h12 : y₂ ≤ y₁) (hy₁ : y₁ < 2 ^ 1023)
    (hrel : y₁ - y₂ ≤ y₂ / 2 ^ 54) (habs : y₂ < 1 / 2 ^ 1022 → y₁ - y₂ < 1 / 2 ^ 1074) :
    F64SignedRounding.WithinSteps 2 y₂ c := by
  have ht₁ := F64NearestSteps.below_threshold y₁ hy₁
  have ht₂ := F64NearestSteps.below_threshold y₂ (by linarith)
  have hd : |y₁ - y₂| = y₁ - y₂ := abs_of_nonneg (by linarith)
  rcases le_or_gt (1 / 2 ^ 1022) y₂ with hbig | hsmall
  · obtain ⟨e, he1, he2, hlo, hhi⟩ := F64NearestRelative.binade_of y₂ hbig ht₂
    have hB := F64PositiveSpacing.boundary_value e he1 (by omega)
    refine within_two_at y₁ y₂ c h e (by omega) (by linarith) hy₂ (by rw [hB]; linarith)
      (by rw [hB]; exact hlo) ?_ ht₁ ht₂
    rw [hd]
    have hsp : (2 : ℝ) ^ (e + 52) = 2 ^ (e - 1) * 2 ^ 53 := by
      rw [← pow_add]; congr 1; omega
    rw [hsp] at hhi
    have h54 : y₂ / 2 ^ 54 < (2 : ℝ) ^ (e - 1) / 2 ^ 1074 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hhi
      have h4 : (2 : ℝ) ^ 54 = 2 * 2 ^ 53 := by norm_num
      have hp : (0 : ℝ) < 2 ^ (e - 1) := by positivity
      nlinarith
    linarith
  · have hv0 : value (UInt64.ofNat (0 * 2 ^ 52)) = 0 := F64Magnitude.value_zero_boundary
    refine within_two_at y₁ y₂ c h 0 (by norm_num) (by linarith) hy₂ (by rw [hv0]; linarith)
      (by rw [hv0]; exact hy₂) ?_ ht₁ ht₂
    rw [hd]
    have := habs hsmall
    simpa using this

theorem one_bits : (1.0 : Float).toBits = 0x3FF0000000000000 := rfl

theorem value_one : value (0x3FF0000000000000 : UInt64) = 1 := by
  have h := F64PositiveSpacing.boundary_value 1023 (by norm_num) (by norm_num)
  have h2 : (UInt64.ofNat (1023 * 2 ^ 52)) = 0x3FF0000000000000 := rfl
  rw [h2] at h
  rw [h]; norm_num

theorem one_finite : Finite (0x3FF0000000000000 : UInt64) := by
  unfold CodeLib.IEEE64.Finite; decide

/-- `1 + e` rounds to 1 for `0 ≤ e ≤ 2 ^ -54`. -/
theorem one_add_tiny (e : Float) (he : Finite e.toBits) (h0 : 0 ≤ value e.toBits)
    (h1 : value e.toBits ≤ 1 / 2 ^ 54) : 1.0 + e = 1.0 := by
  suffices hb : (1.0 + e).toBits = (1.0 : Float).toBits by
    rw [← F64Bits.ofBits_toBits (1.0 + e), hb, F64Bits.ofBits_toBits]
  rw [F64Bits.toBits_add, one_bits]
  set c := Wasm.IEEE64.add 0x3FF0000000000000 e.toBits with hcdef
  have hr := F64RoundNearest.add_rounded 0x3FF0000000000000 e.toBits one_finite he
    (by rw [value_one]; linarith)
    (by rw [value_one, abs_of_pos (by linarith)]; have : (1 : ℝ) / 2 ^ 54 < 2 ^ 1023 - 1 := by
          norm_num
        linarith)
  rw [← hcdef, value_one] at hr
  obtain ⟨hcf, -, hcs, hnear⟩ := hr
  have hsgn := hcs (by linarith)
  have hc63 : c.toNat < 2 ^ 63 := by
    simpa [Wasm.IEEE64.sign] using hsgn
  have hcv0 : 0 ≤ value c := by
    rw [F64Adjacent.unsigned_word_value c hc63]; positivity
  have hn := hnear 0x3FF0000000000000
  rw [value_one, abs_of_nonneg hcv0, abs_of_pos (by linarith : (0 : ℝ) < 1 + value e.toBits),
    abs_one, show (1 : ℝ) - (1 + value e.toBits) = -value e.toBits by ring, abs_neg,
    abs_of_nonneg h0] at hn
  have hcl := (abs_le.mp hn).1
  have hcu := (abs_le.mp hn).2
  have hge : (0x3FF0000000000000 : UInt64).toNat ≤ c.toNat :=
    (F64PositiveOrder.value_le_iff (by decide) hc63).mp (by rw [value_one]; linarith)
  have hle : c.toNat ≤ (0x3FF0000000000000 : UInt64).toNat := by
    by_contra hgt
    push Not at hgt
    have hnext : value (0x3FF0000000000000 + 1 : UInt64) - value 0x3FF0000000000000 =
        (2 : ℝ) ^ ((0x3FF0000000000000 : UInt64).toNat / 2 ^ 52 - 1) / 2 ^ 1074 :=
      F64Adjacent.positive_successor_gap 0x3FF0000000000000 (by decide)
    have hk : (0x3FF0000000000000 : UInt64).toNat / 2 ^ 52 - 1 = 1022 := by decide
    rw [hk, value_one] at hnext
    have hstep : value (0x3FF0000000000000 + 1 : UInt64) ≤ value c :=
      (F64PositiveOrder.value_le_iff (by decide) hc63).mpr (by
        have : (0x3FF0000000000000 + 1 : UInt64).toNat = (0x3FF0000000000000 : UInt64).toNat + 1 :=
          by decide
        omega)
    have : (2 : ℝ) ^ 1022 / 2 ^ 1074 = 2 / 2 ^ 53 := by norm_num
    have h54 : (1 : ℝ) / 2 ^ 54 * 2 < 2 / 2 ^ 53 := by norm_num
    linarith
  exact UInt64.toNat_inj.mp (by omega)

theorem roundQuotient_exact (q d : ℕ) (hd : 0 < d) : Wasm.IEEE32.roundQuotient (q * d) d = q := by
  unfold Wasm.IEEE32.roundQuotient
  have hne : (d == 0) = false := by simpa using hd.ne'
  simp only [hne, Bool.false_eq_true, ite_false, Nat.mul_mod_left, Nat.mul_zero,
    Nat.mul_div_cancel _ hd, hd, ite_true]

/-- Division by 1 returns a nonnegative finite word unchanged. -/
theorem div_one (e : Float) (he : Finite e.toBits) (hs : Wasm.IEEE64.sign e.toBits = false) :
    e / 1.0 = e := by
  suffices hb : (e / 1.0).toBits = e.toBits by
    rw [← F64Bits.ofBits_toBits (e / 1.0), hb, F64Bits.ofBits_toBits]
  rw [F64Bits.toBits_div, one_bits]
  have hone : Wasm.IEEE64.scaledMagnitude 0x3FF0000000000000 = 2 ^ 1074 := by decide
  have hos : Wasm.IEEE64.sign 0x3FF0000000000000 = false := by decide
  have hon : Wasm.IEEE64.isNaN 0x3FF0000000000000 = false := by decide
  have hoi : Wasm.IEEE64.isInfinite 0x3FF0000000000000 = false := by decide
  have hen := not_nan_of_finite he
  have hei := not_infinite_of_finite he
  by_cases hz : Wasm.IEEE64.scaledMagnitude e.toBits = 0
  · simp only [Wasm.IEEE64.div, hen, hon, hei, hoi, hone, hz, hs, hos, Bool.or_false,
      Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, bne_self_eq_false]
    have hb : (2 ^ 1074 == 0) = false := by decide
    simp only [hb, Bool.false_eq_true, ite_false]
    -- a nonnegative word of magnitude 0 is `+0`
    have hct := e.toBits.toNat_lt
    have hc63 : e.toBits.toNat < 2 ^ 63 := by simpa [Wasm.IEEE64.sign] using hs
    unfold Wasm.IEEE64.scaledMagnitude Wasm.IEEE64.exponent Wasm.IEEE64.fraction at hz
    apply UInt64.toNat_inj.mp
    have h0 : e.toBits.toNat = 0 := by
      dsimp only at hz
      split at hz <;> rename_i hE
      · simp at hE; omega
      · have : 0 < (2 ^ 52 + e.toBits.toNat % 2 ^ 52) * 2 ^ (e.toBits.toNat / 2 ^ 52 % 2 ^ 11 - 1) :=
          by positivity
        omega
    rw [h0]; decide
  · have hrv := F64Decoded.roundScaled_value e.toBits (by
      have := he; unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at this; simpa using this) hz
    rw [hs] at hrv
    set Ma := Wasm.IEEE64.scaledMagnitude e.toBits with hMa
    have hb : (2 ^ 1074 == 0) = false := by decide
    have hz' : (Ma == 0) = false := by simpa using hz
    have hnum : (Ma * 2 ^ 1074 == 0) = false := by simp [hz]
    simp only [Wasm.IEEE64.div, hen, hon, hei, hoi, hone, ← hMa, hz', hs, hos, Bool.or_false,
      Bool.false_eq_true, ite_false, bne_self_eq_false, hb]
    unfold Wasm.IEEE64.roundRationalMagnitude
    simp only [hnum, hb, Bool.false_eq_true, ite_false]
    have hq : Ma * 2 ^ 1074 / 2 ^ 1074 = Ma := Nat.mul_div_cancel _ (by positivity)
    rw [hq]
    have hcand : (if (Nat.log2 Ma - 52 == 0) = true then
        Wasm.IEEE32.roundQuotient (Ma * 2 ^ 1074) (2 ^ 1074)
      else Wasm.IEEE32.roundQuotient (Ma * 2 ^ 1074) (2 ^ 1074 * 2 ^ (Nat.log2 Ma - 52)) *
        2 ^ (Nat.log2 Ma - 52)) = Ma := by
      split
      · exact roundQuotient_exact Ma _ (by positivity)
      · have hdvd := F64NearestSum.magnitude_dvd e.toBits (Nat.log2 Ma - 52) (by
          rw [← hMa]
          by_cases hl : Nat.log2 Ma < 52
          · rename_i hne
            simp at hne; omega
          · rw [show 52 + (Nat.log2 Ma - 52) = Nat.log2 Ma by omega]
            exact Nat.log2_self_le hz)
        rw [← hMa] at hdvd
        obtain ⟨k, hk⟩ := hdvd
        generalize Nat.log2 Ma - 52 = L at hk ⊢
        have hnum : Ma * 2 ^ 1074 = k * (2 ^ 1074 * 2 ^ L) := by rw [hk]; ring
        rw [hnum, roundQuotient_exact k _ (by positivity), hk]
        ring
    rw [hcand]
    exact hrv

/-- `log1p` returns a nonnegative `x` below `2 ^ -54` unchanged. -/
theorem log1p_tiny (x : Float) (hx : Finite x.toBits) (hpos : x.toBits.toNat < 2 ^ 63)
    (h : value x.toBits < 1 / 2 ^ 54) : Log1p.log1p x = x := by
  have h0 := (Log1p.Log1pTheorem.sign_value x hx).2 hpos
  have habs : |value x.toBits| < 1 / 2 ^ 54 := by rw [abs_of_nonneg h0]; exact h
  have T54 := Log1p.Log1pTheorem.ax_lt x 0x3c900000 (by norm_num) (1 / 2 ^ 54) (by decide +kernel)
  rw [Log1p.Log1pTheorem.ax_toNat] at T54
  push_cast at T54
  have c0 := T54.mpr habs
  rw [Log1p.Log1pTheoremBranches.log1p_tiny_eq x (by bits_omega) (by bits_omega),
    Log1p.Log1pTheorem.two54_sum x hx (by
      have : (1 : ℝ) / 2 ^ 54 < 1 := by norm_num
      linarith), Bool.true_and]
  have hc : decide (Log1p.Log1pTheoremBranches.axOf x < 0x3c900000) = true := by bits_omega
  rw [hc]
  rfl

theorem within_mono (k n : Nat) (hkn : k ≤ n) (y : ℝ) (w : UInt64)
    (h : F64SignedRounding.WithinSteps k y w) : F64SignedRounding.WithinSteps n y w := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, h2.trans (by exact_mod_cast hkn)⟩

/-- Two relative errors in sequence. -/
theorem rel_trans (a b c α β : ℝ) (hα : 0 ≤ α) (h1 : |a - b| ≤ α * |b|)
    (h2 : |b - c| ≤ β * |c|) : |a - c| ≤ (α + β + α * β) * |c| := by
  have hb : |b| ≤ (1 + β) * |c| := by linarith [abs_sub_abs_le_abs_sub b c]
  have h3 := abs_sub_le a b c
  have h4 := mul_le_mul_of_nonneg_left hb hα
  linarith

theorem value_nonneg_of_lt (w : UInt64) (h : w.toNat < 2 ^ 63) : 0 ≤ value w := by
  rw [F64Adjacent.unsigned_word_value w h]; positivity

theorem sign_of_lt (w : UInt64) (h : w.toNat < 2 ^ 63) : Wasm.IEEE64.sign w = false := by
  simp only [Wasm.IEEE64.sign, decide_eq_false_iff_not, not_le]; exact h

theorem one_approx : F64Approx.FApprox 1.0 1 0 := by
  have h := F64Approx.fapprox_ofBits 0x3FF0000000000000 one_finite
  rw [value_one] at h
  have h2 : Float.ofBits 0x3FF0000000000000 = 1.0 := by rw [← one_bits, F64Bits.ofBits_toBits]
  rwa [h2] at h

theorem zero_bits : (0.0 : Float).toBits = 0 := rfl

theorem zero_finite : Finite (0 : UInt64) := by unfold CodeLib.IEEE64.Finite; decide

/-- `x < 0` on a finite float compares its value with 0. -/
theorem lt_zero_iff (x : Float) (hx : Finite x.toBits) : x < 0.0 ↔ value x.toBits < 0 := by
  rw [F64UpperWord.float_lt_iff x 0.0 hx (by rw [zero_bits]; exact zero_finite), zero_bits,
    F64Magnitude.value_zero]

theorem le_zero_iff (x : Float) (hx : Finite x.toBits) : x ≤ 0.0 ↔ value x.toBits ≤ 0 := by
  rw [F64Bits.le_iff, zero_bits]
  simp only [Wasm.IEEE64.le, not_nan_of_finite hx,
    show Wasm.IEEE64.isNaN 0 = false from by decide, Bool.or_false, Bool.false_eq_true,
    ite_false, decide_eq_true_eq]
  rw [← F64Magnitude.value_zero, value, value]
  constructor
  · intro h; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · intro h
    have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 1074)).mp h
    exact_mod_cast this

/-- `-|x|` of a finite `x` is finite, of value `-|x|`. -/
theorem neg_abs (x : Float) (hx : Finite x.toBits) :
    F64Approx.FApprox (-x.abs) (-|value x.toBits|) 0 := by
  have h1 : F64Approx.FApprox x.abs |value x.toBits| 0 := by
    unfold F64Approx.FApprox F64Approx.Approx
    rw [F64Bits.toBits_abs, F64UpperWord.value_abs, sub_self, abs_zero]
    refine ⟨?_, le_rfl⟩
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
    rw [(F64Sign.fields_abs _).1]
    exact hx
  exact F64Approx.fapprox_neg h1

/-- The exponential of a finite float: within one step of `exp`, on a nonnegative word. -/
theorem exp_within (a : Float) (ha : Finite a.toBits) :
    F64SignedRounding.WithinSteps 1 (Real.exp (value a.toBits)) (Exp.exp a).toBits ∧
      (Exp.exp a).toBits.toNat < 2 ^ 63 := by
  obtain ⟨h0, h1, h2⟩ := Exp.ExpTheorem.exp_one_step a ha
  exact ⟨F64SignedRounding.within_of_nonneg 1 _ (Real.exp_pos _).le _ h0 h1 h2, by omega⟩

theorem abstop_toNat (w : UInt64) : ((w >>> 52) &&& 0x7ff).toNat = w.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
  have h : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod, show (52 : UInt64).toNat % 64 = 52 from rfl,
    Nat.shiftRight_eq_div_pow]

/-- The exponential of negative infinity is 0. -/
theorem exp_neg_inf (tab : Array UInt64) (x : Float) (hx : x.toBits = 0xFFF0000000000000) :
    Exp.expWith tab x = 0.0 := by
  unfold Exp.expWith
  simp only [hx]
  have c1 : ((0xFFF0000000000000 : UInt64) >>> 52 &&& 2047) - 969 ≥ 1032 - 969 := by decide
  have c2 : ¬ (((0xFFF0000000000000 : UInt64) >>> 52 &&& 2047) - 969 ≥ 2147483648) := by decide
  have c3 : (0xFFF0000000000000 : UInt64) >>> 52 &&& 2047 ≥ 1033 := by decide
  rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3, ite_eq_left (by decide)]

/-- The exponential of a NaN is the canonical NaN. -/
theorem exp_nan (tab : Array UInt64) (x : Float) (hx : Wasm.IEEE64.isNaN x.toBits = true) :
    (Exp.expWith tab x).toBits = Wasm.IEEE64.canonicalNaN := by
  have ht := abstop_toNat x.toBits
  have hn := hx
  simp only [Wasm.IEEE64.isNaN, Wasm.IEEE64.exponent, Wasm.IEEE64.fraction, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at hn
  have hxt := x.toBits.toNat_lt
  have ha : (x.toBits >>> 52) &&& 0x7ff = 0x7ff := by
    apply UInt64.toNat_inj.mp; rw [ht]; simp only [UInt64.reduceToNat]; omega
  have hne : (x.toBits == 0xFFF0000000000000) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; rw [h] at hn; simp at hn
  unfold Exp.expWith
  simp only [ha, hne]
  have c1 : (0x7ff : UInt64) - 0x3c9 ≥ 0x408 - 0x3c9 := by decide
  have c2 : ¬ ((0x7ff : UInt64) - 0x3c9 ≥ 0x80000000) := by decide
  have c3 : (0x7ff : UInt64) ≥ 0x409 := by decide
  have c4 : (0x7ff : UInt64) ≥ 0x7ff := by decide
  rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3, ite_eq_right (by simp), ite_eq_left c4,
    F64Bits.toBits_add]
  simp only [Wasm.IEEE64.add, hx, Bool.or_true, ite_true]

end Library.Numerics.Float64.LogSumExp.StepError
