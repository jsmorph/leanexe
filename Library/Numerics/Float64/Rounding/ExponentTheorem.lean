module

public import Library.Numerics.Float64.Rounding.RoundingTheorem
public import LeanExe.ProofKit.Signed64Value
public import Mathlib.Data.Int.Log
public import LeanExe.ProofKit.Signed64Wasm

@[expose] public section

/-!
The theorems of `frexp`, `ilogb`, `logb`, and `copysign`.  A finite nonzero word has the magnitude
`msig · 2 ^ (mexp - 1075)`, which lies in `[2 ^ k, 2 ^ (k + 1))` for `k = e - 1023` when its biased
exponent `e` is positive and for `k = p - 1074` when it is subnormal with its highest fraction bit
at `p`.  `frexp` writes the sign, the exponent field 1022, and the fraction with its highest bit
at 52 into one word, `half_word`, and `Int.log 2` of the magnitude is `k` by
`Int.zpow_le_iff_le_log` and `Int.lt_zpow_iff_log_lt`.
-/

namespace Library.Numerics.Float64.Rounding.ExponentTheorem

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode FmaWords
  RoundingWords Spec

theorem or_add (a b k : ℕ) (hb : b < 2 ^ k) (ha : a % 2 ^ k = 0) : a ||| b = a + b := by
  have h := Nat.two_pow_add_eq_or_of_lt hb (a / 2 ^ k)
  have hd : 2 ^ k * (a / 2 ^ k) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)
  rw [hd] at h
  exact h.symm

theorem value_sign_mag (w : UInt64) :
    value w = (if Wasm.IEEE64.sign w then -1 else 1) *
      ((Wasm.IEEE64.scaledMagnitude w : ℝ) / 2 ^ 1074) := by
  unfold value Wasm.IEEE64.scaledValue
  by_cases hs : Wasm.IEEE64.sign w = true
  · rw [ite_eq_left hs, ite_eq_left hs]; push_cast; ring
  · rw [ite_eq_right hs, ite_eq_right hs]; push_cast; ring

theorem not_nan_of_finite (w : UInt64) (hw : Finite w) : Wasm.IEEE64.isNaN w = false := by
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hw
  unfold Wasm.IEEE64.isNaN
  simp only [bne_iff_ne, ne_eq] at hw
  simp [hw]

theorem half_value (n : ℕ) : ((n * 2 ^ 1021 : ℕ) : ℝ) / 2 ^ 1074 = (n : ℝ) / 2 ^ 53 := by
  have h53 : (2:ℝ) ^ 1074 = 2 ^ 1021 * 2 ^ 53 := by rw [← pow_add]
  rw [h53, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (n : ℝ),
    mul_div_mul_left _ _ (by positivity)]

theorem sub_identity (F p : ℕ) (hp : p ≤ 52) :
    (F : ℝ) / 2 ^ 1074 = ((F * 2 ^ (52 - p) : ℕ) : ℝ) / 2 ^ 53 * (2 : ℝ) ^ ((p : ℤ) - 1073) := by
  have e : ((p : ℤ) - 1073) = ((p : ℕ) : ℤ) - ((1073 : ℕ) : ℤ) := by norm_num
  rw [e, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_mul_div_comm, mul_assoc, ← pow_add, show 52 - p + p = 52 by omega,
    show (2 : ℝ) ^ 53 * 2 ^ 1073 = 2 ^ 52 * 2 ^ 1074 by rw [← pow_add, ← pow_add],
    mul_comm (F : ℝ), mul_div_mul_left _ _ (by positivity)]

theorem normal_identity (G E : ℕ) (hE : 1 ≤ E) :
    ((G * 2 ^ (E - 1) : ℕ) : ℝ) / 2 ^ 1074 = (G : ℝ) / 2 ^ 53 * (2 : ℝ) ^ ((E : ℤ) - 1022) := by
  have e : ((E : ℤ) - 1022) = (((E - 1 : ℕ) : ℕ) : ℤ) - ((1021 : ℕ) : ℤ) := by push_cast [hE]; ring
  rw [e, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_mul_div_comm,
    show (2 : ℝ) ^ 53 * 2 ^ 1021 = 2 ^ 1074 by rw [← pow_add]]

/-- The word with the sign of `w`, the exponent field 1022, and the fraction `g`: a finite double
of magnitude `(2 ^ 52 + g) / 2 ^ 53` in `[1/2, 1)`. -/
theorem half_word (w g W : UInt64) (hg : g.toNat < 2 ^ 52)
    (hWdef : W = (w &&& 0x8000000000000000) ||| 0x3FE0000000000000 ||| g) :
    Finite W ∧ Wasm.IEEE64.isNaN W = false ∧ Wasm.IEEE64.sign W = Wasm.IEEE64.sign w ∧
      value W = (if Wasm.IEEE64.sign w then -1 else 1) * (((2 ^ 52 + g.toNat : ℕ) : ℝ) / 2 ^ 53) := by
  have hsb : (w &&& 0x8000000000000000).toNat = if Wasm.IEEE64.sign w then 2 ^ 63 else 0 := by
    rw [sign_mask]; split_ifs <;> decide
  have hW : W.toNat = (if Wasm.IEEE64.sign w then 2 ^ 63 else 0) + 1022 * 2 ^ 52 + g.toNat := by
    rw [hWdef]
    rw [UInt64.toNat_or, UInt64.toNat_or, hsb]
    have hc : (0x3FE0000000000000 : UInt64).toNat = 1022 * 2 ^ 52 := rfl
    rw [hc]
    have h1 : (if Wasm.IEEE64.sign w then 2 ^ 63 else 0) ||| 1022 * 2 ^ 52 =
        (if Wasm.IEEE64.sign w then 2 ^ 63 else 0) + 1022 * 2 ^ 52 := by
      split_ifs
      · rw [or_add _ _ 63 (by norm_num) (by norm_num)]
      · simp
    rw [h1, or_add _ _ 52 hg (by split_ifs <;> omega)]
  have hE : Wasm.IEEE64.exponent W = 1022 := by
    unfold Wasm.IEEE64.exponent; rw [hW]; split_ifs <;> omega
  have hF : Wasm.IEEE64.fraction W = g.toNat := by
    unfold Wasm.IEEE64.fraction; rw [hW]; split_ifs <;> omega
  have hS : Wasm.IEEE64.sign W = Wasm.IEEE64.sign w := by
    have hW' := hW
    by_cases hs : Wasm.IEEE64.sign w = true
    · rw [ite_eq_left hs] at hW'
      rw [hs]
      show decide (2 ^ 63 ≤ W.toNat) = true
      rw [hW']; simp only [decide_eq_true_eq]; omega
    · rw [ite_eq_right hs] at hW'
      rw [Bool.not_eq_true] at hs
      rw [hs]
      show decide (2 ^ 63 ≤ W.toNat) = false
      rw [hW']; simp only [decide_eq_false_iff_not, not_le]; omega
  have hfin : Finite W := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; rw [hE]; decide
  refine ⟨hfin, not_nan_of_finite W hfin, hS, ?_⟩
  have hm : Wasm.IEEE64.scaledMagnitude W = (2 ^ 52 + g.toNat) * 2 ^ 1021 := by
    unfold Wasm.IEEE64.scaledMagnitude; rw [hE, hF, ite_eq_right (by decide)]
  rw [value_sign_mag, hS, hm, half_value]

/-- `x = m · 2 ^ k` in magnitude for a finite nonzero word, with `2 ^ 52 ≤ m < 2 ^ 53`: `m = msig`
and `k = e - 1075` for a normal word, and the fraction shifted to bit 52 for a subnormal one. -/
theorem msb_fraction (w : UInt64) (hnz : Wasm.IEEE64.fraction w ≠ 0) :
    (msb64 (w &&& 0xFFFFFFFFFFFFF)).toNat < 52 ∧
      2 ^ (msb64 (w &&& 0xFFFFFFFFFFFFF)).toNat ≤ Wasm.IEEE64.fraction w ∧
      Wasm.IEEE64.fraction w < 2 ^ ((msb64 (w &&& 0xFFFFFFFFFFFFF)).toNat + 1) := by
  have hf := fraction_bits w
  obtain ⟨h1, h2, h3⟩ := msb64_spec (w &&& 0xFFFFFFFFFFFFF) (by rw [hf]; exact hnz)
  rw [hf] at h2 h3
  have hlt := fraction_lt w
  refine ⟨?_, h2, h3⟩
  generalize (msb64 (w &&& 0xFFFFFFFFFFFFF)).toNat = p at h2 ⊢
  by_contra hc
  have : 2 ^ 52 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `Int.log 2 r = k` from `2 ^ k ≤ r < 2 ^ (k + 1)`. -/
theorem log_of_bounds (r : ℝ) (k : ℤ) (h1 : (2 : ℝ) ^ k ≤ r) (h2 : r < (2 : ℝ) ^ (k + 1)) :
    Int.log 2 r = k := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  have a := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hr).mp (by exact_mod_cast h1)
  have b := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hr).mp (by exact_mod_cast h2)
  omega

theorem finite_ne (w : UInt64) (hw : Finite w) : Wasm.IEEE64.exponent w ≠ 2047 := by
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hw
  simpa using hw

/-- The magnitude of a finite word over `2 ^ 1074`, from its fields. -/
theorem abs_value (w : UInt64) :
    |value w| = (Wasm.IEEE64.scaledMagnitude w : ℝ) / 2 ^ 1074 := by
  rw [value_sign_mag]
  split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Wasm.IEEE64.scaledMagnitude w : ℝ) / 2 ^ 1074)]

theorem frexp_spec (x : Float) : Frexp x (frexp x) := by
  have he := exponent_bits x.toBits
  have hz := zero_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  simp only [frexp]
  by_cases hc : ((x.toBits >>> 52) &&& 0x7FF == 0x7FF || x.toBits <<< 1 == 0) = true
  · rw [ite_eq_left hc]
    refine ⟨fun hf hv => absurd hc ?_, fun _ => ⟨rfl, rfl⟩⟩
    rw [Bool.or_eq_true, exponent_beq, hz]
    simp only [decide_eq_true_eq, not_or]
    exact ⟨finite_ne _ hf, fun h => hv (hmz.mp h)⟩
  · rw [ite_eq_right hc]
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
    have hxv := value_sign_mag x.toBits
    by_cases h0 : Wasm.IEEE64.exponent x.toBits = 0
    · -- subnormal: shift the fraction to bit 52
      have hb0 : ((x.toBits >>> 52) &&& 0x7FF == 0) = true := by
        rw [exponent_beq]; simpa using h0
      rw [ite_eq_left hb0, ite_eq_left hb0]
      have hfnz : Wasm.IEEE64.fraction x.toBits ≠ 0 := by
        intro h; apply hnz; unfold Wasm.IEEE64.scaledMagnitude; simp [h0, h]
      obtain ⟨hp52, hp1, hp2⟩ := msb_fraction x.toBits hfnz
      set p := (msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)).toNat with hpdef
      set F := Wasm.IEEE64.fraction x.toBits with hF
      have hsh : (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)).toNat = 52 - p := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        rfl
      have hshift : ((x.toBits &&& 0xFFFFFFFFFFFFF) <<< (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF))).toNat =
          F * 2 ^ (52 - p) := by
        rw [shl_toNat, fraction_bits, hsh, show (52 - p) % 64 = 52 - p by omega]
        apply Nat.mod_eq_of_lt
        calc F * 2 ^ (52 - p) < 2 ^ (p + 1) * 2 ^ (52 - p) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
          _ < 2 ^ 64 := by norm_num
      have hlow : 2 ^ 52 ≤ F * 2 ^ (52 - p) := by
        calc 2 ^ 52 = 2 ^ p * 2 ^ (52 - p) := by rw [← pow_add]; congr 1; omega
          _ ≤ F * 2 ^ (52 - p) := Nat.mul_le_mul_right _ hp1
      have hhigh : F * 2 ^ (52 - p) < 2 ^ 53 := by
        calc F * 2 ^ (52 - p) < 2 ^ (p + 1) * 2 ^ (52 - p) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
      have hg : (((x.toBits &&& 0xFFFFFFFFFFFFF) <<<
          (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF))) &&& 0xFFFFFFFFFFFFF).toNat =
          F * 2 ^ (52 - p) - 2 ^ 52 := by
        rw [UInt64.toNat_and, hshift]
        have : (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        omega
      obtain ⟨hWf, hWn, hWs, hWv⟩ := half_word x.toBits _ _ (by rw [hg]; omega) rfl
      rw [hg] at hWv
      have hbits := F64Bits.toBits_ofBits ((x.toBits &&& 0x8000000000000000) |||
        0x3FE0000000000000 ||| (((x.toBits &&& 0xFFFFFFFFFFFFF) <<<
          (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF))) &&& 0xFFFFFFFFFFFFF))
      rw [hWn, ite_eq_right (by simp)] at hbits
      simp only [hbits]
      have hk : ((0 : Int64) - 1021 - (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)).toInt64).toInt =
          (p : ℤ) - 1073 := by
        refine Signed64Value.toInt_of_word _ _ (by omega) (by omega) ?_
        show (((0 : UInt64) - 1021 - (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF))).toNat : ℤ) = _
        generalize 52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF) = S at hsh ⊢
        rw [UInt64.toNat_sub, UInt64.toNat_sub, hsh]
        simp only [UInt64.reduceToNat]
        omega
      have hnum : 2 ^ 52 + (F * 2 ^ (52 - p) - 2 ^ 52) = F * 2 ^ (52 - p) := by omega
      rw [hnum] at hWv
      have hmag : Wasm.IEEE64.scaledMagnitude x.toBits = F := by
        unfold Wasm.IEEE64.scaledMagnitude; simp [h0, hF]
      rw [hmag] at hxv
      have habs : |value ((x.toBits &&& 0x8000000000000000) ||| 0x3FE0000000000000 |||
          (((x.toBits &&& 0xFFFFFFFFFFFFF) <<< (52 - msb64 (x.toBits &&& 0xFFFFFFFFFFFFF))) &&&
            0xFFFFFFFFFFFFF))| = ((F * 2 ^ (52 - p) : ℕ) : ℝ) / 2 ^ 53 := by
        rw [hWv]; split_ifs <;> simp only [neg_one_mul, one_mul, abs_neg] <;>
          exact abs_of_nonneg (by positivity)
      refine ⟨hWf, ?_, ?_, hWs, ?_⟩
      · rw [habs, le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ 52 ≤ ((F * 2 ^ (52 - p) : ℕ) : ℝ) := by exact_mod_cast hlow
        norm_num at this ⊢; linarith
      · rw [habs, div_lt_one (by positivity)]
        exact_mod_cast hhigh
      · have hp' : p ≤ 52 := le_of_lt hp52
        have hid := sub_identity F p hp'
        rw [hxv, hWv, hk, mul_assoc, hid]
    · -- normal: keep the fraction
      have hb0 : ¬ ((x.toBits >>> 52) &&& 0x7FF == 0) = true := by
        rw [exponent_beq]; simpa using h0
      rw [ite_eq_right hb0, ite_eq_right hb0]
      have hs0 : ((x.toBits &&& 0xFFFFFFFFFFFFF) <<< (0 : UInt64)) &&& 0xFFFFFFFFFFFFF =
          x.toBits &&& 0xFFFFFFFFFFFFF := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, shl_toNat, fraction_bits]
        simp only [UInt64.reduceToNat, Nat.zero_mod, pow_zero, mul_one]
        rw [Nat.mod_eq_of_lt (lt_trans (fraction_lt _) (by norm_num))]
        have : (4503599627370495 : ℕ) = 2 ^ 52 - 1 := by norm_num
        rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (fraction_lt _)]
      rw [hs0]
      obtain ⟨hWf, hWn, hWs, hWv⟩ := half_word x.toBits (x.toBits &&& 0xFFFFFFFFFFFFF) _
        (by rw [fraction_bits]; exact fraction_lt _) rfl
      rw [fraction_bits] at hWv
      have hbits := F64Bits.toBits_ofBits ((x.toBits &&& 0x8000000000000000) |||
        0x3FE0000000000000 ||| (x.toBits &&& 0xFFFFFFFFFFFFF))
      rw [hWn, ite_eq_right (by simp)] at hbits
      simp only [hbits]
      set E := Wasm.IEEE64.exponent x.toBits with hEdef
      set F := Wasm.IEEE64.fraction x.toBits with hF
      have hE2 := finite_ne x.toBits hfin
      have hElt := exponent_lt x.toBits
      have hk : (((x.toBits >>> 52) &&& 0x7FF).toInt64 - 1022).toInt = (E : ℤ) - 1022 := by
        refine Signed64Value.toInt_of_word _ _ (by omega) (by omega) ?_
        show ((((x.toBits >>> 52) &&& 0x7FF) - 1022).toNat : ℤ) = _
        rw [UInt64.toNat_sub, he]
        simp only [UInt64.reduceToNat]
        omega
      have hmag : Wasm.IEEE64.scaledMagnitude x.toBits = (2 ^ 52 + F) * 2 ^ (E - 1) := by
        unfold Wasm.IEEE64.scaledMagnitude; rw [ite_eq_right (by simpa using h0)]
      rw [hmag] at hxv
      have habs : |value ((x.toBits &&& 0x8000000000000000) ||| 0x3FE0000000000000 |||
          (x.toBits &&& 0xFFFFFFFFFFFFF))| = ((2 ^ 52 + F : ℕ) : ℝ) / 2 ^ 53 := by
        rw [hWv]; split_ifs <;> simp only [neg_one_mul, one_mul, abs_neg] <;>
          exact abs_of_nonneg (by positivity)
      have hFlt := fraction_lt x.toBits
      refine ⟨hWf, ?_, ?_, hWs, ?_⟩
      · rw [habs, le_div_iff₀ (by positivity)]
        push_cast
        have : (0 : ℝ) ≤ F := by positivity
        linarith
      · rw [habs, div_lt_one (by positivity)]
        have : 2 ^ 52 + F < 2 ^ 53 := by omega
        exact_mod_cast this
      · rw [hxv, hWv, hk, mul_assoc, normal_identity (2 ^ 52 + F) E (by omega)]


/-- `Int.log 2 (M / 2 ^ 1074) = n - 1074` for `2 ^ n ≤ M < 2 ^ (n + 1)`. -/
theorem log_units (M n : ℕ) (h1 : 2 ^ n ≤ M) (h2 : M < 2 ^ (n + 1)) :
    Int.log 2 ((M : ℝ) / 2 ^ 1074) = (n : ℤ) - 1074 := by
  have hz : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℤ) - 1074) = 2 ^ k / 2 ^ 1074 := fun k => by
    rw [show ((k : ℤ) - 1074) = ((k : ℕ) : ℤ) - ((1074 : ℕ) : ℤ) by norm_num,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  apply log_of_bounds
  · rw [hz, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast h1
  · rw [show (n : ℤ) - 1074 + 1 = ((n + 1 : ℕ) : ℤ) - 1074 by push_cast; ring, hz,
      div_lt_div_iff_of_pos_right (by positivity)]
    exact_mod_cast h2

/-- The exponent that `ilogb` computes for a finite nonzero `x`: `Int.log 2 |x|`, from -1074 to
1023. -/
theorem ilogb_value (x : Float) (hf : Finite x.toBits) (hv : value x.toBits ≠ 0) :
    (ilogb x).toInt = Int.log 2 |value x.toBits| ∧ -1074 ≤ (ilogb x).toInt ∧
      (ilogb x).toInt ≤ 1023 := by
  have he := exponent_bits x.toBits
  have hfb := fraction_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  have hE2 := finite_ne x.toBits hf
  have hElt := exponent_lt x.toBits
  have hFlt := fraction_lt x.toBits
  rw [abs_value]
  simp only [ilogb]
  rw [ite_eq_right (by rw [exponent_beq]; simpa using hE2)]
  by_cases h0 : Wasm.IEEE64.exponent x.toBits = 0
  · rw [ite_eq_left (by rw [exponent_beq]; simpa using h0)]
    have hfnz : Wasm.IEEE64.fraction x.toBits ≠ 0 := by
      intro h; apply hv; apply hmz.mp; unfold Wasm.IEEE64.scaledMagnitude; simp [h0, h]
    have hb : ¬ ((x.toBits &&& 0xFFFFFFFFFFFFF) == 0) = true := by
      rw [beq_toNat, hfb]; simpa using hfnz
    rw [ite_eq_right hb]
    obtain ⟨hp52, hp1, hp2⟩ := msb_fraction x.toBits hfnz
    have hk : ((msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)).toInt64 - 1074).toInt =
        ((msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)).toNat : ℤ) - 1074 := by
      refine Signed64Value.toInt_of_word _ _ (by omega) (by omega) ?_
      show (((msb64 (x.toBits &&& 0xFFFFFFFFFFFFF)) - 1074).toNat : ℤ) = _
      rw [UInt64.toNat_sub]
      simp only [UInt64.reduceToNat]
      omega
    have hmag : Wasm.IEEE64.scaledMagnitude x.toBits = Wasm.IEEE64.fraction x.toBits := by
      unfold Wasm.IEEE64.scaledMagnitude; simp [h0]
    rw [hk, hmag, log_units _ _ hp1 hp2]
    omega
  · rw [ite_eq_right (by rw [exponent_beq]; simpa using h0)]
    have hk : (((x.toBits >>> 52) &&& 0x7FF).toInt64 - 1023).toInt =
        (Wasm.IEEE64.exponent x.toBits : ℤ) - 1023 := by
      refine Signed64Value.toInt_of_word _ _ (by omega) (by omega) ?_
      show ((((x.toBits >>> 52) &&& 0x7FF) - 1023).toNat : ℤ) = _
      rw [UInt64.toNat_sub, he]
      simp only [UInt64.reduceToNat]
      omega
    have hmag : Wasm.IEEE64.scaledMagnitude x.toBits =
        (2 ^ 52 + Wasm.IEEE64.fraction x.toBits) * 2 ^ (Wasm.IEEE64.exponent x.toBits - 1) := by
      unfold Wasm.IEEE64.scaledMagnitude; rw [ite_eq_right (by simpa using h0)]
    set E := Wasm.IEEE64.exponent x.toBits
    set F := Wasm.IEEE64.fraction x.toBits
    have hlo : 2 ^ (E - 1 + 52) ≤ (2 ^ 52 + F) * 2 ^ (E - 1) := by
      rw [pow_add, Nat.mul_comm (2 ^ (E - 1))]
      exact Nat.mul_le_mul_right _ (show 2 ^ 52 ≤ 2 ^ 52 + F by omega)
    have hhi : (2 ^ 52 + F) * 2 ^ (E - 1) < 2 ^ (E - 1 + 52 + 1) := by
      rw [show E - 1 + 52 + 1 = (E - 1) + 53 by omega, pow_add, Nat.mul_comm (2 ^ (E - 1))]
      exact Nat.mul_lt_mul_of_pos_right (show 2 ^ 52 + F < 2 ^ 53 by omega) (by positivity)
    rw [hk, hmag, log_units _ _ hlo hhi]
    omega

theorem ilogb_spec (x : Float) : Ilogb x (ilogb x) := by
  have hmz := magnitude_zero_iff x.toBits
  refine ⟨fun hf hv => (ilogb_value x hf hv).1, fun hf hv => ?_, fun hf => ?_⟩
  · have hE2 := finite_ne x.toBits hf
    have hm0 := hmz.mpr hv
    have h0 : Wasm.IEEE64.exponent x.toBits = 0 := by
      by_contra h
      unfold Wasm.IEEE64.scaledMagnitude at hm0
      rw [ite_eq_right (by simpa using h)] at hm0
      have : 0 < (2 ^ 52 + Wasm.IEEE64.fraction x.toBits) * 2 ^ (Wasm.IEEE64.exponent x.toBits - 1) :=
        Nat.mul_pos (by omega) (by positivity)
      omega
    have hf0 : Wasm.IEEE64.fraction x.toBits = 0 := by
      unfold Wasm.IEEE64.scaledMagnitude at hm0; simpa [h0] using hm0
    simp only [ilogb]
    rw [ite_eq_right (by rw [exponent_beq]; simpa using hE2),
      ite_eq_left (by rw [exponent_beq]; simpa using h0),
      ite_eq_left (by rw [beq_toNat, fraction_bits]; simpa using hf0)]
    decide
  · have h7 : Wasm.IEEE64.exponent x.toBits = 2047 := by
      by_contra h; apply hf
      unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; simpa using h
    simp only [ilogb]
    rw [ite_eq_left (by rw [exponent_beq]; simpa using h7)]
    decide

theorem logb_spec (x : Float) : Logb x (logb x) := by
  have he := exponent_bits x.toBits
  have hz := zero_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  refine ⟨fun hf hv => ?_, fun hf hv => ?_, fun hi => ?_, fun hn => ?_⟩
  · have hE2 := finite_ne x.toBits hf
    simp only [logb]
    rw [ite_eq_right (by rw [exponent_beq]; simpa using hE2),
      ite_eq_right (by rw [hz]; simpa using fun h => hv (hmz.mp h))]
    obtain ⟨h1, h2, h3⟩ := ilogb_value x hf hv
    obtain ⟨hf', hv'⟩ := Signed64Value.toFloat_exact (ilogb x) (by omega)
    refine ⟨hf', by rw [hv', h1], fun h0 => ?_⟩
    have hz0 : ilogb x = 0 := Int64.toInt_inj.mp (by rw [h1, h0]; rfl)
    rw [hz0, Signed64Wasm.toBits_toFloat]
    decide +kernel
  · have hE2 := finite_ne x.toBits hf
    simp only [logb]
    rw [ite_eq_right (by rw [exponent_beq]; simpa using hE2),
      ite_eq_left (by rw [hz]; simpa using hmz.mpr hv), F64Bits.toBits_ofBits]
    decide
  · have h7 : Wasm.IEEE64.exponent x.toBits = 2047 ∧ Wasm.IEEE64.fraction x.toBits = 0 := by
      unfold Wasm.IEEE64.isInfinite at hi; simpa using hi
    simp only [logb]
    rw [ite_eq_left (by rw [exponent_beq]; simpa using h7.1), F64Bits.toBits_abs]
    unfold Wasm.IEEE64.abs
    rw [h7.1, h7.2]
    decide
  · have hc := F64Bits.toBits_canonical x
    rw [ite_eq_left hn] at hc
    have h7 : Wasm.IEEE64.exponent x.toBits = 2047 := by
      unfold Wasm.IEEE64.isNaN at hn; simp at hn; exact hn.1
    simp only [logb]
    rw [ite_eq_left (by rw [exponent_beq]; simpa using h7), F64Bits.toBits_abs, ← hc]
    decide

theorem copysign_spec (x y : Float) : Copysign x y (copysign x y) := by
  have hW : (x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.toBits &&& 0x8000000000000000) =
      Wasm.IEEE64.copySign x.toBits y.toBits := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, UInt64.toNat_and, sign_mask]
    have hm : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have hx := x.toBits.toNat_lt
    have hsz : UInt64.size = 2 ^ 64 := rfl
    unfold Wasm.IEEE64.copySign Wasm.IEEE64.encodeFinite Wasm.IEEE64.exponent Wasm.IEEE64.fraction
    rw [UInt64.toNat_ofNat_of_lt' (by split_ifs <;> omega)]
    split_ifs
    · have : ((1 : UInt64) <<< 63).toNat = 2 ^ 63 := by decide
      rw [this, Nat.or_comm, or_add _ _ 63 (Nat.mod_lt _ (by norm_num)) (by norm_num)]
      omega
    · simp only [UInt64.toNat_zero, Nat.or_zero]
      omega
  have hfields : Wasm.IEEE64.isNaN (Wasm.IEEE64.copySign x.toBits y.toBits) =
      Wasm.IEEE64.isNaN x.toBits := by
    unfold Wasm.IEEE64.copySign Wasm.IEEE64.isNaN
    rw [exponent_encodeFinite _ _ _ (exponent_lt _) (fraction_lt _),
      fraction_encodeFinite _ _ _ (exponent_lt _) (fraction_lt _)]
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · simp only [copysign]
    rw [F64Bits.toBits_ofBits, hW, hfields, hn]
    rfl
  · simp only [copysign]
    rw [F64Bits.toBits_ofBits, hW, hfields, hn]
    rfl

#print axioms ilogb_spec
#print axioms logb_spec
#print axioms copysign_spec
#print axioms frexp_spec

end Library.Numerics.Float64.Rounding.ExponentTheorem
