module

public import Library.Numerics.Float64.Remainder.RemainderWords
public import Library.Numerics.Float64.Rounding.RoundingTheorem

@[expose] public section

/-!
The theorems of `fmod`, `remainder`, and `remquo`.  `divRem_spec` writes the magnitudes of `x` and
`y` as `(Q b + r) 2 ^ (e - 1)` and `b 2 ^ (e - 1)` units of `2 ^ -1074` with `r < b`, so that
`x / y = ±(Q + r / b)`.  Then `trunc(x / y) = ±Q` and the nearest integer, ties to even, is
`±(Q + 1)` exactly when `2 r > b`, or `2 r = b` and `Q` is odd, which the low word of `Q` decides.
The result `±r` or `∓(b - r)` on the same grid is exact (`RemainderWords.packExact_spec`).  The
special cases of C17 F.10.7 follow from the tests `invalid` and `keeps` on the fields.
-/

namespace Library.Numerics.Float64.Remainder.RemainderTheorem

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode FmaWords
  Library.Numerics.Float64.Rounding.RoundingWords Library.Numerics.Float64.Rounding.ExponentTheorem
  Library.Numerics.Float64.Rounding.RoundingReal Library.Numerics.Float64.Rounding.Spec
  RemainderWords Spec

theorem sig_toNat (w : UInt64) : (sig w).toNat = msig w := msig_bits w

theorem gexp_toNat (w : UInt64) : (gexp w).toNat = mexp w := mexp_bits w

/-- The exact division of the magnitudes, for `e_x + 1 ≥ e_y`. -/
theorem divRem_spec (wx wy : UInt64) (hfx : Finite wx) (hfy : Finite wy)
    (hy0 : Wasm.IEEE64.scaledMagnitude wy ≠ 0) (hk : mexp wy ≤ mexp wx + 1) :
    ∃ Q : ℕ, Wasm.IEEE64.scaledMagnitude wx =
        (Q * (divRem wx wy).2.2.1.toNat + (divRem wx wy).1.toNat) *
          2 ^ ((divRem wx wy).2.2.2.toNat - 1) ∧
      Wasm.IEEE64.scaledMagnitude wy =
        (divRem wx wy).2.2.1.toNat * 2 ^ ((divRem wx wy).2.2.2.toNat - 1) ∧
      (divRem wx wy).1.toNat < (divRem wx wy).2.2.1.toNat ∧
      (divRem wx wy).2.1.toNat = Q % 2 ^ 64 ∧
      1 ≤ (divRem wx wy).2.2.2.toNat ∧ (divRem wx wy).2.2.2.toNat ≤ 2046 ∧
      (divRem wx wy).1.toNat < 2 ^ 53 ∧ (divRem wx wy).2.2.1.toNat < 2 ^ 54 := by
  have hmx := magnitude_msig wx
  have hmy := magnitude_msig wy
  have hpy := msig_pos wy hy0
  have hlx := msig_lt wx
  have hly := msig_lt wy
  have hex1 := mexp_pos wx
  have hey1 := mexp_pos wy
  have hex2 := mexp_le wx hfx
  have hey2 := mexp_le wy hfy
  unfold divRem
  simp only []
  by_cases hc : gexp wx ≥ gexp wy
  · rw [ite_eq_left hc]
    have hc' : mexp wy ≤ mexp wx := by
      have := (UInt64.le_iff_toNat_le.mp hc); rwa [gexp_toNat, gexp_toNat] at this
    have hd : (gexp wx - gexp wy).toNat = mexp wx - mexp wy := by
      rw [UInt64.toNat_sub_of_le _ _ hc, gexp_toNat, gexp_toNat]
    obtain ⟨h1, h2⟩ := shiftRem_spec (sig wx) (sig wy) (gexp wx - gexp wy)
      (by rw [sig_toNat]; exact hpy) (by rw [sig_toNat]; exact hly)
    rw [sig_toNat, sig_toNat, hd] at h1 h2
    refine ⟨msig wx * 2 ^ (mexp wx - mexp wy) / msig wy, ?_, ?_, ?_, h2, ?_, ?_, ?_, ?_⟩
    · show _ = (msig wx * 2 ^ (mexp wx - mexp wy) / msig wy * (sig wy).toNat +
        (shiftRem (sig wx) (sig wy) (gexp wx - gexp wy)).1.toNat) * 2 ^ ((gexp wy).toNat - 1)
      rw [h1, sig_toNat, gexp_toNat, hmx, Nat.mul_comm (msig wx * 2 ^ (mexp wx - mexp wy) / msig wy),
        Nat.div_add_mod, Nat.mul_assoc, ← pow_add, show mexp wx - mexp wy + (mexp wy - 1) =
          mexp wx - 1 by omega]
    · show _ = (sig wy).toNat * 2 ^ ((gexp wy).toNat - 1)
      rw [sig_toNat, gexp_toNat, hmy]
    · show (shiftRem (sig wx) (sig wy) (gexp wx - gexp wy)).1.toNat < (sig wy).toNat
      rw [h1, sig_toNat]; exact Nat.mod_lt _ hpy
    · show 1 ≤ (gexp wy).toNat; rw [gexp_toNat]; exact hey1
    · show (gexp wy).toNat ≤ 2046; rw [gexp_toNat]; exact hey2
    · show (shiftRem (sig wx) (sig wy) (gexp wx - gexp wy)).1.toNat < 2 ^ 53
      rw [h1]; exact lt_of_lt_of_le (Nat.mod_lt _ hpy) hly.le
    · show (sig wy).toNat < 2 ^ 54; rw [sig_toNat]; omega
  · rw [ite_eq_right hc]
    have hc' : mexp wx < mexp wy := by
      have := mt UInt64.le_iff_toNat_le.mpr hc; rw [gexp_toNat, gexp_toNat] at this; omega
    have hyn : 2 ^ 52 ≤ msig wy := by
      unfold msig mexp at *
      split_ifs at * <;> omega
    have hsh : (sig wy <<< 1).toNat = 2 * msig wy := by
      rw [shl_toNat, sig_toNat, show (1 : UInt64).toNat % 64 = 1 from rfl, pow_one,
        Nat.mod_eq_of_lt (by omega)]
      ring
    refine ⟨0, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · show _ = (0 * (sig wy <<< 1).toNat + (sig wx).toNat) * 2 ^ ((gexp wx).toNat - 1)
      rw [sig_toNat, gexp_toNat, hmx]; ring
    · show _ = (sig wy <<< 1).toNat * 2 ^ ((gexp wx).toNat - 1)
      rw [hsh, gexp_toNat, hmy, show mexp wy - 1 = (mexp wx - 1) + 1 by omega, pow_succ]; ring
    · show (sig wx).toNat < (sig wy <<< 1).toNat
      rw [sig_toNat, hsh]; omega
    · show 1 ≤ (gexp wx).toNat; rw [gexp_toNat]; exact hex1
    · show (gexp wx).toNat ≤ 2046; rw [gexp_toNat]; exact hex2
    · show (sig wx).toNat < 2 ^ 53; rw [sig_toNat]; exact hlx
    · show (sig wy <<< 1).toNat < 2 ^ 54; rw [hsh]; omega

theorem invalid_iff (x y : Float) :
    invalid x.toBits y.toBits = true ↔ Invalid x y := by
  have hn := nan_bits y.toBits
  unfold invalid Invalid
  rw [Bool.or_eq_true, Bool.or_eq_true, exponent_beq, hn, zero_bits]
  simp only [decide_eq_true_eq]
  have hmz := magnitude_zero_iff y.toBits
  constructor
  · rintro ((h | h) | h)
    · have : Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isInfinite x.toBits = true := by
        unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite
        by_cases hf : Wasm.IEEE64.fraction x.toBits = 0 <;> simp [h, hf]
      rcases this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inr ⟨?_, hmz.mp h⟩))
      have he : Wasm.IEEE64.exponent y.toBits = 0 := by
        by_contra he
        unfold Wasm.IEEE64.scaledMagnitude at h
        rw [ite_eq_right (by simpa using he)] at h
        have : 0 < (2 ^ 52 + Wasm.IEEE64.fraction y.toBits) *
          2 ^ (Wasm.IEEE64.exponent y.toBits - 1) := Nat.mul_pos (by omega) (by positivity)
        omega
      unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; rw [he]; decide
  · rintro (h | h | h | ⟨_, h⟩)
    · left; left; unfold Wasm.IEEE64.isNaN at h; simp at h; exact h.1
    · left; right; exact h
    · left; left; unfold Wasm.IEEE64.isInfinite at h; simp at h; exact h.1
    · right; exact hmz.mpr h

theorem not_invalid (x y : Float) (hfx : Finite x.toBits) (hyn : Wasm.IEEE64.isNaN y.toBits = false)
    (hy0 : ¬ (Finite y.toBits ∧ value y.toBits = 0)) :
    invalid x.toBits y.toBits = false := by
  rw [← Bool.not_eq_true, invalid_iff]
  rintro (h | h | h | h)
  · exact absurd hfx (by unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.isNaN at *; simp at h ⊢; exact h.1)
  · rw [hyn] at h; exact absurd h (by decide)
  · exact absurd hfx (by unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.isInfinite at *; simp at h ⊢; exact h.1)
  · exact hy0 h

theorem keeps_iff (wx wy : UInt64) :
    keeps wx wy = true ↔ Wasm.IEEE64.exponent wy = 2047 ∨ Wasm.IEEE64.scaledMagnitude wx = 0 ∨
      mexp wx + 1 < mexp wy := by
  unfold keeps
  rw [Bool.or_eq_true, Bool.or_eq_true, exponent_beq, zero_bits]
  simp only [decide_eq_true_eq]
  have h1 : gexp wx + 1 < gexp wy ↔ mexp wx + 1 < mexp wy := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, gexp_toNat, gexp_toNat]
    have := mexp_pos wx
    have hle : mexp wx ≤ 2047 := by
      unfold mexp; split_ifs <;> have := exponent_lt wx <;> omega
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, show (2047 : UInt64).toNat = 2047 from rfl, or_assoc]

/-- The value of a finite word from its sign and magnitude. -/
theorem value_of (w : UInt64) :
    value w = (if Wasm.IEEE64.sign w then -1 else 1) *
      ((Wasm.IEEE64.scaledMagnitude w : ℝ) / 2 ^ 1074) := value_sign_mag w

theorem truncR_small (t : ℝ) (h : |t| < 1) : truncR t = 0 := by
  unfold truncR
  split_ifs with h0
  · rw [abs_of_nonneg h0] at h
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  · rw [abs_of_neg (by linarith)] at h
    rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith

theorem roundEven_small (t : ℝ) (h : |t| < 1 / 2) : roundEven t = 0 := by
  by_cases h0 : 0 ≤ t
  · rw [abs_of_nonneg h0] at h
    rw [show t = ((0 : ℤ) : ℝ) + t by simp, roundEven_of 0 t h0 (by linarith), ite_eq_left h]
  · rw [abs_of_neg (by linarith)] at h
    rw [show t = -(-t) by ring, roundEven_neg,
      show -t = ((0 : ℤ) : ℝ) + -t by simp, roundEven_of 0 (-t) (by linarith) (by linarith),
      ite_eq_left h]
    rfl

/-- A finite `x` with `e_x + 2 ≤ e_y` lies below `|y| / 2`. -/
theorem small_quotient (wx wy : UInt64) (hk : mexp wx + 1 < mexp wy) (hy : Finite wy) :
    |value wx / value wy| < 1 / 2 := by
  have hmx := magnitude_msig wx
  have hmy := magnitude_msig wy
  have hlx := msig_lt wx
  have hyn : 2 ^ 52 ≤ msig wy := by unfold msig mexp at *; split_ifs at * <;> omega
  have hx1 := mexp_pos wx
  have hb : 2 * Wasm.IEEE64.scaledMagnitude wx < Wasm.IEEE64.scaledMagnitude wy := by
    rw [hmx, hmy]
    calc 2 * (msig wx * 2 ^ (mexp wx - 1)) < 2 * (2 ^ 53 * 2 ^ (mexp wx - 1)) := by
          have : 0 < 2 ^ (mexp wx - 1) := by positivity
          nlinarith
      _ = 2 ^ 52 * 2 ^ (mexp wx - 1 + 2) := by rw [pow_add]; ring
      _ ≤ msig wy * 2 ^ (mexp wy - 1) :=
          Nat.mul_le_mul hyn (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hy0 : 0 < Wasm.IEEE64.scaledMagnitude wy := by omega
  rw [abs_div, abs_value, abs_value, div_div_div_cancel_right₀ (by positivity),
    div_lt_iff₀ (by exact_mod_cast hy0)]
  have : (2 * Wasm.IEEE64.scaledMagnitude wx : ℝ) < Wasm.IEEE64.scaledMagnitude wy := by
    exact_mod_cast hb
  linarith

/-- The quotient of the values from the magnitudes `(Q b + r) U` and `b U`. -/
theorem quotient_value (sx sy : Bool) (Q b r : ℕ) (U : ℝ) (hU : 0 < U) (hb : 0 < b) :
    ((if sx then -1 else 1) * (((Q * b + r : ℕ) : ℝ) * U)) / ((if sy then -1 else 1) * ((b : ℝ) * U)) =
      (if (sx == sy) then 1 else -1) * ((Q : ℝ) + r / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast
  cases sx <;> cases sy <;> simp <;> field_simp <;> ring

theorem frac_lt (b r : ℕ) (hb : 0 < b) (hr : r < b) : 0 ≤ (r : ℝ) / b ∧ (r : ℝ) / b < 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hb']; exact_mod_cast hr

theorem truncR_quot (σ : Bool) (Q b r : ℕ) (hb : 0 < b) (hr : r < b) :
    truncR ((if σ then 1 else -1) * ((Q : ℝ) + r / b)) = (if σ then 1 else -1) * (Q : ℤ) := by
  obtain ⟨f0, f1⟩ := frac_lt b r hb hr
  have hfl : ⌊(Q : ℝ) + r / b⌋ = Q := by
    have := floor_of (Q : ℤ) ((r : ℝ) / b) f0 f1; simpa using this
  cases σ
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul]
    rw [truncR_neg _ (by positivity), hfl]
  · simp only [ite_true, one_mul]
    rw [truncR_of_nonneg _ (by positivity), hfl]

theorem roundEven_quot (σ : Bool) (Q b r : ℕ) (hb : 0 < b) (hr : r < b) :
    roundEven ((if σ then 1 else -1) * ((Q : ℝ) + r / b)) = (if σ then 1 else -1) *
      ((if r + r > b ∨ (r + r = b ∧ Q % 2 = 1) then Q + 1 else Q : ℕ) : ℤ) := by
  obtain ⟨f0, f1⟩ := frac_lt b r hb hr
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hre : roundEven ((Q : ℝ) + r / b) =
      ((if r + r > b ∨ (r + r = b ∧ Q % 2 = 1) then Q + 1 else Q : ℕ) : ℤ) := by
    have := roundEven_of (Q : ℤ) ((r : ℝ) / b) f0 f1
    push_cast at this
    rw [this]
    have hlt : (r : ℝ) / b < 1 / 2 ↔ r + r < b := by
      rw [div_lt_iff₀ hb']; constructor
      · intro h; have : ((r + r : ℕ) : ℝ) < b := by push_cast; linarith
        exact_mod_cast this
      · intro h; have : ((r + r : ℕ) : ℝ) < b := by exact_mod_cast h
        push_cast at this; linarith
    have hgt : 1 / 2 < (r : ℝ) / b ↔ b < r + r := by
      rw [lt_div_iff₀ hb']; constructor
      · intro h; have : (b : ℝ) < ((r + r : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · intro h; have : (b : ℝ) < ((r + r : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
    have hev : Even (Q : ℤ) ↔ Q % 2 = 0 := by rw [Int.even_natCast, Nat.even_iff]
    by_cases h1 : r + r < b
    · rw [ite_eq_left (hlt.mpr h1), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun h => h1 (hlt.mp h))]
      by_cases h2 : b < r + r
      · rw [ite_eq_left (hgt.mpr h2), ite_eq_left (Or.inl h2)]; push_cast; ring
      · rw [ite_eq_right (fun h => h2 (hgt.mp h))]
        by_cases h3 : Q % 2 = 0
        · rw [ite_eq_left (hev.mpr h3), ite_eq_right (by omega)]
        · rw [ite_eq_right (fun h => h3 (hev.mp h)), ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
          push_cast; ring
  cases σ
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul]
    rw [roundEven_neg, hre]
  · simp only [ite_true, one_mul]
    rw [hre]

theorem units (A k : ℕ) : ((A * 2 ^ k : ℕ) : ℝ) / 2 ^ 1074 = (A : ℝ) * ((2 : ℝ) ^ k / 2 ^ 1074) := by
  push_cast; ring

theorem finite_not_nan (w : UInt64) (h : Finite w) : Wasm.IEEE64.isNaN w = false :=
  not_nan_of_finite w h

theorem infinite_not_nan (w : UInt64) (h : Wasm.IEEE64.isInfinite w = true) :
    Wasm.IEEE64.isNaN w = false := by
  unfold Wasm.IEEE64.isInfinite at h; unfold Wasm.IEEE64.isNaN; simp at h ⊢; omega

theorem infinite_not_finite (w : UInt64) (h : Wasm.IEEE64.isInfinite w = true) : ¬ Finite w := by
  unfold Wasm.IEEE64.isInfinite at h; unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
  simp at h ⊢; exact h.1

theorem nan_bits_eq : (Float.ofBits 0x7FF8000000000000).toBits = Wasm.IEEE64.canonicalNaN := by
  rw [F64Bits.toBits_ofBits]; decide

theorem sign_bit_le (w : UInt64) : (w >>> 63).toNat ≤ 1 := FmaDecode.sign_bit_le w

theorem sign_bit_iff (w : UInt64) : (w >>> 63).toNat = 1 ↔ Wasm.IEEE64.sign w = true := by
  rw [sign_bit]; split_ifs with h <;> simp [h]

/-- The facts of the core case: the operands' values on the grid of `divRem`. -/
theorem core_values (x y : Float) (hfx : Finite x.toBits) (hfy : Finite y.toBits)
    (hy0 : value y.toBits ≠ 0) (hk : keeps x.toBits y.toBits = false) :
    ∃ Q : ℕ, (divRem x.toBits y.toBits).2.1.toNat = Q % 2 ^ 64 ∧
      (divRem x.toBits y.toBits).1.toNat < (divRem x.toBits y.toBits).2.2.1.toNat ∧
      1 ≤ (divRem x.toBits y.toBits).2.2.2.toNat ∧ (divRem x.toBits y.toBits).2.2.2.toNat ≤ 2046 ∧
      (divRem x.toBits y.toBits).1.toNat < 2 ^ 53 ∧ (divRem x.toBits y.toBits).2.2.1.toNat < 2 ^ 54 ∧
      value x.toBits = (if Wasm.IEEE64.sign x.toBits then -1 else 1) *
        (((Q * (divRem x.toBits y.toBits).2.2.1.toNat + (divRem x.toBits y.toBits).1.toNat : ℕ) : ℝ) *
          ((2 : ℝ) ^ ((divRem x.toBits y.toBits).2.2.2.toNat - 1) / 2 ^ 1074)) ∧
      value y.toBits = (if Wasm.IEEE64.sign y.toBits then -1 else 1) *
        (((divRem x.toBits y.toBits).2.2.1.toNat : ℝ) *
          ((2 : ℝ) ^ ((divRem x.toBits y.toBits).2.2.2.toNat - 1) / 2 ^ 1074)) := by
  have hk' := (not_congr (keeps_iff x.toBits y.toBits)).mp (by rw [hk]; decide)
  simp only [not_or, not_lt] at hk'
  have hm0 : Wasm.IEEE64.scaledMagnitude y.toBits ≠ 0 := fun h => hy0 ((magnitude_zero_iff _).mp h)
  obtain ⟨Q, hX, hY, hrb, hq, he1, he2, hr53, hb54⟩ :=
    divRem_spec x.toBits y.toBits hfx hfy hm0 (by omega)
  refine ⟨Q, hq, hrb, he1, he2, hr53, hb54, ?_, ?_⟩
  · rw [value_of, hX, units]
  · rw [value_of, hY, units]

theorem fmod_spec (x y : Float) : Fmod x y (fmod x y) := by
  simp only [fmod]
  by_cases hinv : invalid x.toBits y.toBits = true
  · rw [ite_eq_left hinv]
    refine ⟨fun hfx hfy hy0 => ?_, fun hfx hiy => ?_, fun _ => nan_bits_eq⟩
    · rw [not_invalid x y hfx (finite_not_nan _ hfy) (fun h => hy0 h.2)] at hinv
      exact absurd hinv (by decide)
    · rw [not_invalid x y hfx (infinite_not_nan _ hiy)
        (fun h => infinite_not_finite _ hiy h.1)] at hinv
      exact absurd hinv (by decide)
  rw [ite_eq_right hinv]
  have hnot : ¬ Invalid x y := fun h => hinv ((invalid_iff x y).mpr h)
  by_cases hk : keeps x.toBits y.toBits = true
  · rw [ite_eq_left hk]
    refine ⟨fun hfx hfy hy0 => ?_, fun _ _ => rfl, fun h => absurd h hnot⟩
    rcases (keeps_iff _ _).mp hk with h | h | h
    · exact absurd h (finite_ne _ hfy)
    · have hv : value x.toBits = 0 := (magnitude_zero_iff _).mp h
      refine ⟨hfx, ?_, rfl⟩
      rw [hv, zero_div, truncR_small 0 (by simp)]; simp
    · have := small_quotient _ _ h hfy
      refine ⟨hfx, ?_, rfl⟩
      rw [truncR_small _ (by linarith)]; simp
  have hk0 : keeps x.toBits y.toBits = false := by simpa using hk
  rw [ite_eq_right hk]
  refine ⟨fun hfx hfy hy0 => ?_, fun hfx hiy => ?_, fun h => absurd h hnot⟩
  swap
  · exact absurd ((keeps_iff _ _).mpr (Or.inl (by
      unfold Wasm.IEEE64.isInfinite at hiy; simp at hiy; exact hiy.1))) hk
  obtain ⟨Q, hq, hrb, he1, he2, hr53, hb54, hvx, hvy⟩ := core_values x y hfx hfy hy0 hk0
  generalize divRem x.toBits y.toBits = d at hq hrb he1 he2 hr53 hb54 hvx hvy ⊢
  obtain ⟨r, q, b, e⟩ := d
  simp only [] at hq hrb he1 he2 hr53 hb54 hvx hvy ⊢
  obtain ⟨hf, hn, hs, hm⟩ := packExact_spec (x.toBits >>> 63) r e (sign_bit_le _) hr53 he1 he2
  rw [F64Bits.toBits_ofBits, hn, ite_eq_right (by decide)]
  have hsx : Wasm.IEEE64.sign (packExact (x.toBits >>> 63) r e) = Wasm.IEEE64.sign x.toBits := by
    rw [Bool.eq_iff_iff, hs, sign_bit_iff]
  have hb0 : 0 < b.toNat := by omega
  set U := (2 : ℝ) ^ (e.toNat - 1) / 2 ^ 1074 with hU
  have hU0 : 0 < U := by positivity
  refine ⟨hf, ?_, hsx⟩
  rw [value_of, hm, units, hsx, hvx, hvy, quotient_value _ _ Q b.toNat r.toNat U hU0 hb0,
    truncR_quot _ Q b.toNat r.toNat hb0 hrb, ← hU]
  cases Wasm.IEEE64.sign x.toBits <;> cases Wasm.IEEE64.sign y.toBits <;> simp <;> push_cast <;> ring

theorem toInt_small (n : UInt64) (h : n.toNat < 2 ^ 31) : n.toInt64.toInt = n.toNat := by
  rw [Signed64Value.toInt_toInt64, ite_eq_left (by omega)]

theorem toInt_neg_small (n : UInt64) (h : n.toNat < 2 ^ 31) :
    ((0 : Int64) - n.toInt64).toInt = -(n.toNat : ℤ) := by
  rw [Int64.toInt_sub, toInt_small n h, show (0 : Int64).toInt = 0 from rfl, zero_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The core case of `remquo`: the exact remainder on the grid of `divRem` and the low bits of
the quotient. -/
theorem remquo_core (x y : Float) (hfx : Finite x.toBits) (hfy : Finite y.toBits)
    (hy0 : value y.toBits ≠ 0) (hinv : invalid x.toBits y.toBits = false)
    (hk0 : keeps x.toBits y.toBits = false) :
    (Finite (remquo x y).1.toBits ∧
      value (remquo x y).1.toBits =
        value x.toBits - roundEven (value x.toBits / value y.toBits) * value y.toBits ∧
      (value (remquo x y).1.toBits = 0 →
        Wasm.IEEE64.sign (remquo x y).1.toBits = Wasm.IEEE64.sign x.toBits)) ∧
      (remquo x y).2.toInt = (if Wasm.IEEE64.sign x.toBits = Wasm.IEEE64.sign y.toBits then 1 else -1) *
        ((roundEven (value x.toBits / value y.toBits)).natAbs % 2 ^ 31 : ℕ) := by
  obtain ⟨Q, hq, hrb, he1, he2, hr53, hb54, hvx, hvy⟩ := core_values x y hfx hfy hy0 hk0
  have hsxy := sign_xor_bit x.toBits y.toBits
  have hsb := sign_bit_iff x.toBits
  have hsl := sign_bit_le x.toBits
  simp only [remquo, hinv, hk0, Bool.false_eq_true, ite_false]
  generalize divRem x.toBits y.toBits = d at hq hrb he1 he2 hr53 hb54 hvx hvy ⊢
  obtain ⟨r, q, b, e⟩ := d
  simp only [] at hq hrb he1 he2 hr53 hb54 hvx hvy ⊢
  have hb0 : 0 < b.toNat := by omega
  have hrr : (r + r).toNat = r.toNat + r.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hq1 : (q &&& 1 == 1) = true ↔ Q % 2 = 1 := by
    rw [beq_toNat, UInt64.toNat_and, hq]
    simp only [UInt64.reduceToNat, Nat.and_one_is_mod]
    omega
  have hup : (r + r > b || (r + r == b && q &&& 1 == 1)) = true ↔
      (r.toNat + r.toNat > b.toNat ∨ (r.toNat + r.toNat = b.toNat ∧ Q % 2 = 1)) := by
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_toNat, hq1, gt_iff_lt,
      UInt64.lt_iff_toNat_lt, hrr, gt_iff_lt]
  set U := (2 : ℝ) ^ (e.toNat - 1) / 2 ^ 1074 with hU
  have hU0 : 0 < U := by positivity
  have hre := roundEven_quot (Wasm.IEEE64.sign x.toBits == Wasm.IEEE64.sign y.toBits) Q b.toNat
    r.toNat hb0 hrb
  rw [hvx, hvy, quotient_value _ _ Q b.toNat r.toNat U hU0 hb0, hre]
  have hquo : ∀ n : UInt64, n.toNat < 2 ^ 31 →
      (if ((x.toBits ^^^ y.toBits) >>> 63 == 1) = true then 0 - n.toInt64 else n.toInt64).toInt =
        (if Wasm.IEEE64.sign x.toBits = Wasm.IEEE64.sign y.toBits then 1 else -1) * (n.toNat : ℤ) := by
    intro n hn
    by_cases hs : Wasm.IEEE64.sign x.toBits = Wasm.IEEE64.sign y.toBits
    · have : ¬ ((x.toBits ^^^ y.toBits) >>> 63 == 1) = true := by
        rw [beq_toNat, hsxy]; simp [hs]
      rw [ite_eq_right this, ite_eq_left hs, toInt_small n hn, one_mul]
    · have : ((x.toBits ^^^ y.toBits) >>> 63 == 1) = true := by
        rw [beq_toNat, hsxy]; simp [hs]
      rw [ite_eq_left this, ite_eq_right hs, toInt_neg_small n hn]; ring
  have hmask : ∀ n : UInt64, (n &&& 0x7FFFFFFF).toNat = n.toNat % 2 ^ 31 := by
    intro n
    rw [UInt64.toNat_and, show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have habs : ∀ (c : Bool) (N : ℕ), (((if c then 1 else -1) * (N : ℤ)) : ℤ).natAbs = N := by
    intro c N; cases c <;> simp
  by_cases hu : r.toNat + r.toNat > b.toNat ∨ (r.toNat + r.toNat = b.toNat ∧ Q % 2 = 1)
  · have hut := hup.mpr hu
    simp only [hut, ite_true, ite_eq_left hu]
    have hbr : (b - r).toNat = b.toNat - r.toNat := UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (by omega))
    have hsl' : ((x.toBits >>> 63) ^^^ 1).toNat ≤ 1 := by
      rw [UInt64.toNat_xor]; rcases (show (x.toBits >>> 63).toNat = 0 ∨ (x.toBits >>> 63).toNat = 1 by omega) with h | h <;> rw [h] <;> decide
    have hsf : ((x.toBits >>> 63) ^^^ 1).toNat = 1 ↔ Wasm.IEEE64.sign x.toBits = false := by
      rw [UInt64.toNat_xor]
      rcases (show (x.toBits >>> 63).toNat = 0 ∨ (x.toBits >>> 63).toNat = 1 by omega) with h | h
      · rw [h]; have := hsb; rw [h] at this; simp at this ⊢; simpa using this
      · rw [h]; have := hsb.mp h; simp [this]
    obtain ⟨hf, hn, hs, hm⟩ := packExact_spec ((x.toBits >>> 63) ^^^ 1) (b - r) e hsl'
      (by rw [hbr]; omega) he1 he2
    rw [F64Bits.toBits_ofBits, hn, ite_eq_right (by decide)]
    have hsgn : Wasm.IEEE64.sign (packExact ((x.toBits >>> 63) ^^^ 1) (b - r) e) =
        !Wasm.IEEE64.sign x.toBits := by
      rw [Bool.eq_iff_iff, hs, hsf]; simp
    have hq1' : ((q + 1) &&& 0x7FFFFFFF).toNat = (Q + 1) % 2 ^ 31 := by
      rw [hmask, UInt64.toNat_add, hq]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 31 ∣ 2 ^ 64)]
      omega
    refine ⟨⟨hf, ?_, fun hz => ?_⟩, ?_⟩
    · rw [value_of, hm, units, hsgn, hbr]
      have hcast : ((b.toNat - r.toNat : ℕ) : ℝ) = (b.toNat : ℝ) - r.toNat := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast]
      cases Wasm.IEEE64.sign x.toBits <;> cases Wasm.IEEE64.sign y.toBits <;> simp <;> push_cast <;>
        ring
    · exfalso
      have hmz := (magnitude_zero_iff _).mpr hz
      rw [hm, hbr] at hmz
      have : 0 < (b.toNat - r.toNat) * 2 ^ (e.toNat - 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    · rw [hquo _ (by rw [hq1']; omega), hq1', habs]
  · have hut : (r + r > b || (r + r == b && q &&& 1 == 1)) = false := by
      simpa using fun h => hu (hup.mp h)
    simp only [hut, Bool.false_eq_true, ite_false, ite_eq_right hu]
    obtain ⟨hf, hn, hs, hm⟩ := packExact_spec (x.toBits >>> 63) r e hsl hr53 he1 he2
    rw [F64Bits.toBits_ofBits, hn, ite_eq_right (by decide)]
    have hsx : Wasm.IEEE64.sign (packExact (x.toBits >>> 63) r e) = Wasm.IEEE64.sign x.toBits := by
      rw [Bool.eq_iff_iff, hs, hsb]
    refine ⟨⟨hf, ?_, fun _ => hsx⟩, ?_⟩
    · rw [value_of, hm, units, hsx]
      cases Wasm.IEEE64.sign x.toBits <;> cases Wasm.IEEE64.sign y.toBits <;> simp <;> push_cast <;>
        ring
    · have hq0 : (q &&& 0x7FFFFFFF).toNat = Q % 2 ^ 31 := by
        rw [hmask, hq, Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 31 ∣ 2 ^ 64)]
      rw [hquo _ (by rw [hq0]; omega), hq0, habs]

theorem remquo_spec (x y : Float) : Remquo x y (remquo x y) := by
  by_cases hinv : invalid x.toBits y.toBits = true
  · have hr : remquo x y = (Float.ofBits 0x7FF8000000000000, 0) := by
      simp only [remquo, hinv, ite_true]
    rw [hr]
    refine ⟨⟨fun hfx hfy hy0 => ?_, fun hfx hiy => ?_, fun _ => nan_bits_eq⟩, fun hfx hfy hy0 => ?_,
      fun hfx hiy => ?_, fun _ => rfl⟩
    · exact absurd hinv (by rw [not_invalid x y hfx (finite_not_nan _ hfy) (fun h => hy0 h.2)]; decide)
    · exact absurd hinv (by rw [not_invalid x y hfx (infinite_not_nan _ hiy)
        (fun h => infinite_not_finite _ hiy h.1)]; decide)
    · exact absurd hinv (by rw [not_invalid x y hfx (finite_not_nan _ hfy) (fun h => hy0 h.2)]; decide)
    · exact absurd hinv (by rw [not_invalid x y hfx (infinite_not_nan _ hiy)
        (fun h => infinite_not_finite _ hiy h.1)]; decide)
  have hinv0 : invalid x.toBits y.toBits = false := by simpa using hinv
  have hnot : ¬ Invalid x y := fun h => hinv ((invalid_iff x y).mpr h)
  by_cases hk : keeps x.toBits y.toBits = true
  · have hr : remquo x y = (x, 0) := by
      simp only [remquo, hinv0, hk, Bool.false_eq_true, ite_false, ite_true]
    rw [hr]
    have hcase : Finite x.toBits → Finite y.toBits → value y.toBits ≠ 0 →
        roundEven (value x.toBits / value y.toBits) = 0 := by
      intro hfx hfy hy0
      rcases (keeps_iff _ _).mp hk with h | h | h
      · exact absurd h (finite_ne _ hfy)
      · rw [(magnitude_zero_iff _).mp h, zero_div]; exact roundEven_small 0 (by simp)
      · exact roundEven_small _ (small_quotient _ _ h hfy)
    refine ⟨⟨fun hfx hfy hy0 => ⟨hfx, ?_, fun _ => rfl⟩, fun _ _ => rfl, fun h => absurd h hnot⟩,
      fun hfx hfy hy0 => ?_, fun _ _ => rfl, fun h => absurd h hnot⟩
    · rw [hcase hfx hfy hy0]; simp
    · rw [hcase hfx hfy hy0]; simp
  have hk0 : keeps x.toBits y.toBits = false := by simpa using hk
  have hinf : Finite x.toBits → Wasm.IEEE64.isInfinite y.toBits = true → False := fun _ hiy =>
    hk ((keeps_iff _ _).mpr (Or.inl (by
      unfold Wasm.IEEE64.isInfinite at hiy; simp at hiy; exact hiy.1)))
  exact ⟨⟨fun hfx hfy hy0 => (remquo_core x y hfx hfy hy0 hinv0 hk0).1,
    fun hfx hiy => absurd (hinf hfx hiy) id, fun h => absurd h hnot⟩,
    fun hfx hfy hy0 => (remquo_core x y hfx hfy hy0 hinv0 hk0).2,
    fun hfx hiy => absurd (hinf hfx hiy) id, fun h => absurd h hnot⟩

theorem remainder_spec (x y : Float) : Remainder x y (remainder x y) := (remquo_spec x y).1

#print axioms fmod_spec
#print axioms remquo_spec
#print axioms remainder_spec

end Library.Numerics.Float64.Remainder.RemainderTheorem
