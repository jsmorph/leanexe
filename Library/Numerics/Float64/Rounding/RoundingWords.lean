module

public import Library.Numerics.Float64.Rounding.Program
public import Library.Numerics.Float64.Rounding.RoundingReal
public import Library.Numerics.Arithmetic.Fma.FmaDecode
public import Library.Numerics.Arithmetic.Fma.FmaGrid
public import LeanExe.ProofKit.F64Convert
public import LeanExe.ProofKit.F64GridExact
public import LeanExe.ProofKit.F64Magnitude

@[expose] public section

/-!
The words of `Rounding.roundMag` and `Rounding.roundWith`.  For a finite word of biased exponent
`e` from 1022 to 1074, `roundMag` computes `magNat` of the significand `msig w` and the shift
`1075 - e` (`roundMag_large`), and below 1022 it gives 0, or 1 away from zero for a nonzero word
(`roundMag_small`).  The integer `n ≤ 2 ^ 53` converts exactly to a double, and ORing the sign bit
of `w` into it negates it when `w` is negative (`signed_int`).
-/

namespace Library.Numerics.Float64.Rounding.RoundingWords

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode FmaWords

set_option exponentiation.threshold 4096

/-- The magnitude rounding of `roundMag` on naturals: `m / 2 ^ s` toward zero (mode 0), away from
zero (1), to nearest with ties away (2), and to nearest with ties to even (3 and above). -/
def magNat (mode m s : ℕ) : ℕ :=
  if mode = 0 then m / 2 ^ s
  else if mode = 1 then (if m % 2 ^ s = 0 then m / 2 ^ s else m / 2 ^ s + 1)
  else if mode = 2 then (if m % 2 ^ s < 2 ^ (s - 1) then m / 2 ^ s else m / 2 ^ s + 1)
  else if m % 2 ^ s < 2 ^ (s - 1) ∨ (m % 2 ^ s = 2 ^ (s - 1) ∧ m / 2 ^ s % 2 = 0) then m / 2 ^ s
  else m / 2 ^ s + 1

theorem lt_lit (a : UInt64) (n : ℕ) (hn : n < 2 ^ 64) : a < UInt64.ofNat n ↔ a.toNat < n := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by simpa using hn)]

theorem le_lit (a : UInt64) (n : ℕ) (hn : n < 2 ^ 64) : UInt64.ofNat n ≤ a ↔ n ≤ a.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by simpa using hn)]

theorem beq_toNat (a b : UInt64) : (a == b) = true ↔ a.toNat = b.toNat := by
  rw [beq_iff_eq, UInt64.toNat_inj]

theorem msig_large (w : UInt64) (h : 1 ≤ Wasm.IEEE64.exponent w) :
    ((w &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toNat = msig w := by
  have hb := msig_bits w
  have hne : ¬ (((w >>> 52) &&& 0x7FF == 0) = true) := by
    rw [exponent_beq]
    simp only [decide_eq_true_eq]
    show ¬ Wasm.IEEE64.exponent w = 0
    omega
  rw [ite_eq_right hne] at hb
  exact hb

theorem roundMag_small (mode w : UInt64) (h : Wasm.IEEE64.exponent w < 1022) :
    (roundMag mode w).toNat =
      if mode.toNat = 1 ∧ Wasm.IEEE64.scaledMagnitude w ≠ 0 then 1 else 0 := by
  have he := exponent_bits w
  simp only [roundMag]
  have hlt : (w >>> 52) &&& 0x7FF < 1022 := by
    rw [UInt64.lt_iff_toNat_lt, he]; exact h
  rw [ite_eq_left hlt]
  have hz := zero_bits w
  by_cases hc : mode.toNat = 1 ∧ Wasm.IEEE64.scaledMagnitude w ≠ 0
  · have hb : (mode == 1 && w <<< 1 != 0) = true := by
      rw [Bool.and_eq_true, beq_toNat, bne, hz]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hc.1, hc.2⟩
    rw [ite_eq_left hb, ite_eq_left hc]; rfl
  · have hb : ¬ (mode == 1 && w <<< 1 != 0) = true := by
      rw [Bool.and_eq_true, beq_toNat, bne, hz]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h' => hc ⟨h'.1, h'.2⟩
    rw [ite_eq_right hb, ite_eq_right hc]; rfl

theorem roundMag_large (mode w : UInt64) (h1 : 1022 ≤ Wasm.IEEE64.exponent w)
    (h2 : Wasm.IEEE64.exponent w ≤ 1074) :
    (roundMag mode w).toNat = magNat mode.toNat (msig w) (1075 - Wasm.IEEE64.exponent w) := by
  have he := exponent_bits w
  have hm := msig_large w (by omega)
  have hmlt := msig_lt w
  simp only [roundMag]
  generalize (w >>> 52) &&& 0x7FF = e at he ⊢
  generalize (w &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000 = m at hm ⊢
  have hnlt : ¬ e < 1022 := by rw [UInt64.lt_iff_toNat_lt, he]; simp; omega
  rw [ite_eq_right hnlt]
  set E := Wasm.IEEE64.exponent w with hEdef
  set M := msig w with hMdef
  have hs : (1075 - e).toNat = 1075 - E := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, he]; simp; omega), he]
    rfl
  generalize 1075 - e = s at hs ⊢
  have hs64 : s.toNat % 64 = 1075 - E := by rw [hs]; omega
  have hq : (m >>> s).toNat = M / 2 ^ (1075 - E) := by rw [shr_toNat, hm, hs64]
  generalize m >>> s = q at hq ⊢
  have hpow : 2 ^ (1075 - E) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqs : (q <<< s).toNat = M / 2 ^ (1075 - E) * 2 ^ (1075 - E) := by
    rw [shl_toNat, hq, hs64]
    apply Nat.mod_eq_of_lt
    have := Nat.div_mul_le_self M (2 ^ (1075 - E))
    omega
  have hr : (m - q <<< s).toNat = M % 2 ^ (1075 - E) := by
    have hle : (q <<< s).toNat ≤ m.toNat := by
      rw [hqs, hm]; exact Nat.div_mul_le_self _ _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle), hqs, hm]
    have := Nat.div_add_mod M (2 ^ (1075 - E))
    rw [Nat.mul_comm] at this
    omega
  generalize m - q <<< s = r at hr ⊢
  have hh : ((1 : UInt64) <<< (s - 1)).toNat = 2 ^ (1075 - E - 1) := by
    rw [shl_toNat, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega),
      hs]
    simp only [UInt64.reduceToNat, one_mul]
    have h52 : 1075 - E - 1 < 64 := by omega
    rw [Nat.mod_eq_of_lt (by simpa using h52 : 1075 - E - 1 < 64)]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  generalize (1 : UInt64) <<< (s - 1) = half at hh ⊢
  have hqlt : M / 2 ^ (1075 - E) < 2 ^ 53 := lt_of_le_of_lt (Nat.div_le_self _ _) hmlt
  have hq1 : (q + 1).toNat = M / 2 ^ (1075 - E) + 1 := by
    rw [UInt64.toNat_add, hq]; simp only [UInt64.reduceToNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hand : (q &&& 1).toNat = M / 2 ^ (1075 - E) % 2 := by
    rw [UInt64.toNat_and, hq]; simp only [UInt64.reduceToNat]
    exact Nat.and_one_is_mod _
  unfold magNat
  have c0 : (mode == 0) = true ↔ mode.toNat = 0 := beq_toNat mode 0
  have c1 : (mode == 1) = true ↔ mode.toNat = 1 := beq_toNat mode 1
  have c2 : (mode == 2) = true ↔ mode.toNat = 2 := beq_toNat mode 2
  have cr0 : (r == 0) = true ↔ M % 2 ^ (1075 - E) = 0 := by rw [beq_toNat, hr]; rfl
  have crh : r < half ↔ M % 2 ^ (1075 - E) < 2 ^ (1075 - E - 1) := by
    rw [UInt64.lt_iff_toNat_lt, hr, hh]
  have creq : (r == half) = true ↔ M % 2 ^ (1075 - E) = 2 ^ (1075 - E - 1) := by
    rw [beq_toNat, hr, hh]
  have cpar : (q &&& 1 == 0) = true ↔ M / 2 ^ (1075 - E) % 2 = 0 := by
    rw [beq_toNat, hand]; rfl
  by_cases m0 : mode.toNat = 0
  · rw [ite_eq_left (c0.mpr m0), ite_eq_left m0, hq]
  rw [ite_eq_right (fun h => m0 (c0.mp h)), ite_eq_right m0]
  by_cases m1 : mode.toNat = 1
  · rw [ite_eq_left (c1.mpr m1), ite_eq_left m1]
    by_cases hr0 : M % 2 ^ (1075 - E) = 0
    · rw [ite_eq_left (cr0.mpr hr0), ite_eq_left hr0, hq]
    · rw [ite_eq_right (fun h => hr0 (cr0.mp h)), ite_eq_right hr0, hq1]
  rw [ite_eq_right (fun h => m1 (c1.mp h)), ite_eq_right m1]
  by_cases m2 : mode.toNat = 2
  · rw [ite_eq_left (c2.mpr m2), ite_eq_left m2]
    by_cases hlt : M % 2 ^ (1075 - E) < 2 ^ (1075 - E - 1)
    · rw [ite_eq_left (crh.mpr hlt), ite_eq_left hlt, hq]
    · rw [ite_eq_right (fun h => hlt (crh.mp h)), ite_eq_right hlt, hq1]
  rw [ite_eq_right (fun h => m2 (c2.mp h)), ite_eq_right m2]
  have cb : (decide (r < half) || (r == half && q &&& 1 == 0)) = true ↔
      (M % 2 ^ (1075 - E) < 2 ^ (1075 - E - 1) ∨
        (M % 2 ^ (1075 - E) = 2 ^ (1075 - E - 1) ∧ M / 2 ^ (1075 - E) % 2 = 0)) := by
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, crh, creq, cpar]
  by_cases hc : M % 2 ^ (1075 - E) < 2 ^ (1075 - E - 1) ∨
      (M % 2 ^ (1075 - E) = 2 ^ (1075 - E - 1) ∧ M / 2 ^ (1075 - E) % 2 = 0)
  · rw [ite_eq_left (cb.mpr hc), ite_eq_left hc, hq]
  · rw [ite_eq_right (fun h => hc (cb.mp h)), ite_eq_right hc, hq1]

/-- The magnitude of a word of biased exponent `e ≥ 1` as `msig w / 2 ^ (1075 - e)`, for
`e ≤ 1075`. -/
theorem abs_value_large (w : UInt64) (h1 : 1 ≤ Wasm.IEEE64.exponent w)
    (h2 : Wasm.IEEE64.exponent w ≤ 1075) :
    |value w| = (msig w : ℝ) / 2 ^ (1075 - Wasm.IEEE64.exponent w) := by
  have hv := value_units w
  have hmexp : mexp w = Wasm.IEEE64.exponent w := by unfold mexp; rw [ite_eq_right (by omega)]
  rw [hmexp] at hv
  have hpos : (0 : ℝ) ≤ ((msig w * 2 ^ (Wasm.IEEE64.exponent w + 1325) : ℕ) : ℝ) / 2 ^ 2400 := by
    positivity
  have habs : |value w| = ((msig w * 2 ^ (Wasm.IEEE64.exponent w + 1325) : ℕ) : ℝ) / 2 ^ 2400 := by
    rw [hv]
    split_ifs <;> simp only [neg_one_mul, one_mul, neg_div, abs_neg, abs_of_nonneg hpos]
  rw [habs]
  push_cast
  have h3 : (2 : ℝ) ^ 2400 = 2 ^ (Wasm.IEEE64.exponent w + 1325) *
      2 ^ (1075 - Wasm.IEEE64.exponent w) := by
    rw [← pow_add]; congr 1; omega
  rw [h3]
  field_simp

/-- A finite word of biased exponent below 1022 has magnitude below `1/2`. -/
theorem abs_value_small (w : UInt64) (h : Wasm.IEEE64.exponent w < 1022) : |value w| < 1 / 2 := by
  have hv := value_units w
  have hm := msig_lt w
  have hmexp : mexp w ≤ 1021 := by unfold mexp; split_ifs <;> omega
  have hb : ((msig w * 2 ^ (mexp w + 1325) : ℕ) : ℝ) < 2 ^ 2399 := by
    have h1 : msig w * 2 ^ (mexp w + 1325) < 2 ^ 53 * 2 ^ 2346 := by
      calc msig w * 2 ^ (mexp w + 1325) < 2 ^ 53 * 2 ^ (mexp w + 1325) :=
            Nat.mul_lt_mul_of_pos_right hm (by positivity)
        _ ≤ 2 ^ 53 * 2 ^ 2346 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : msig w * 2 ^ (mexp w + 1325) < 2 ^ 2399 := by
      calc _ < 2 ^ 53 * 2 ^ 2346 := h1
        _ = 2 ^ 2399 := by rw [← pow_add]
    exact_mod_cast h2
  have hpos : (0 : ℝ) ≤ ((msig w * 2 ^ (mexp w + 1325) : ℕ) : ℝ) := by positivity
  have habs : |value w| = ((msig w * 2 ^ (mexp w + 1325) : ℕ) : ℝ) / 2 ^ 2400 := by
    rw [hv]
    split_ifs
    · rw [neg_one_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    · rw [one_mul, abs_of_nonneg (by positivity)]
  rw [habs, div_lt_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 2399 = 1 / 2 * 2 ^ 2400 := by norm_num
  linarith

/-- A finite word of biased exponent 1075 or more is the integer `±msig w · 2 ^ (e - 1075)`. -/
theorem value_int (w : UInt64) (h : 1075 ≤ Wasm.IEEE64.exponent w) :
    ∃ N : ℤ, value w = N := by
  have hv := value_units w
  have hmexp : mexp w = Wasm.IEEE64.exponent w := by unfold mexp; rw [ite_eq_right (by omega)]
  rw [hmexp] at hv
  refine ⟨(if Wasm.IEEE64.sign w then -1 else 1) *
    ((msig w * 2 ^ (Wasm.IEEE64.exponent w - 1075) : ℕ) : ℤ), ?_⟩
  rw [hv]
  have h3 : ((msig w * 2 ^ (Wasm.IEEE64.exponent w + 1325) : ℕ) : ℝ) / 2 ^ 2400 =
      ((msig w * 2 ^ (Wasm.IEEE64.exponent w - 1075) : ℕ) : ℝ) := by
    push_cast
    have h4 : (2 : ℝ) ^ (Wasm.IEEE64.exponent w + 1325) =
        2 ^ (Wasm.IEEE64.exponent w - 1075) * 2 ^ 2400 := by
      rw [← pow_add]; congr 1; omega
    rw [h4]
    field_simp
  rw [mul_div_assoc, h3]
  split_ifs <;> push_cast <;> ring

theorem magnitude_zero_iff (w : UInt64) :
    Wasm.IEEE64.scaledMagnitude w = 0 ↔ value w = 0 := by
  constructor
  · intro h
    rw [value, Wasm.IEEE64.scaledValue]
    simp only [h, Nat.cast_zero, neg_zero, ite_self, Int.cast_zero, zero_div]
  · intro h
    rw [value, div_eq_zero_iff] at h
    rcases h with h | h
    · have h' : Wasm.IEEE64.scaledValue w = 0 := by exact_mod_cast h
      have := natAbs_scaledValue w
      rw [h'] at this
      simpa using this.symm
    · exact absurd h (by positivity)

/-- An integer `n ≤ 2 ^ 53` converts to the double of value `n`, whose sign bit is clear. -/
theorem int_word (n : UInt64) (hn : n.toNat ≤ 2 ^ 53) :
    n.toFloat.toBits.toNat < 2 ^ 63 ∧ Finite n.toFloat.toBits ∧
      value n.toFloat.toBits = n.toNat := by
  have hfv : Finite n.toFloat.toBits ∧ value n.toFloat.toBits = n.toNat := by
    rw [F64Convert.toBits_toFloat]
    unfold Wasm.IEEE64.convertI64U Wasm.IEEE64.fromInt
    have hg := F64GridExact.signed_grid_packing_exact (n.toNat : ℤ) 1074 (by simpa using hn)
      (by norm_num)
    refine ⟨hg.1, ?_⟩
    rw [value, hg.2, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, mul_div_assoc,
      div_self (pow_ne_zero _ two_ne_zero), mul_one]
  refine ⟨?_, hfv⟩
  rcases Nat.eq_zero_or_pos n.toNat with h0 | hpos
  · have : n = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
    subst this
    rw [F64Convert.toBits_toFloat]
    decide +kernel
  · have hs := F64Exact.sign_of_pos _ (by rw [hfv.2]; exact_mod_cast hpos)
    simpa [Wasm.IEEE64.sign] using hs

/-- The word `(1 <<< 63) ||| c` of a word `c` with clear sign bit is the negation of `c`. -/
theorem or_sign_negate (c : UInt64) (hc : c.toNat < 2 ^ 63) :
    ((1 : UInt64) <<< 63) ||| c = Wasm.IEEE64.negate c := by
  apply UInt64.toNat_inj.mp
  rw [FmaGrid.or_sign c hc, F64SignedRounding.negate_toNat]
  have : Wasm.IEEE64.sign c = false := by
    simp only [Wasm.IEEE64.sign, decide_eq_false_iff_not, not_le]; exact hc
  rw [this]
  simp only [Bool.false_eq_true, ite_false]
  omega

theorem sign_mask (w : UInt64) :
    w &&& (0x8000000000000000 : UInt64) =
      if Wasm.IEEE64.sign w then (1 : UInt64) <<< 63 else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have hw := w.toNat_lt
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  rw [h63]
  have hx : w.toNat &&& 2 ^ 63 = 2 ^ 63 * (w.toNat / 2 ^ 63) := by
    have h1 : (w.toNat &&& 2 ^ 63) % 2 ^ 63 = 0 := by rw [Nat.and_mod_two_pow]; simp
    have h2 : (w.toNat &&& 2 ^ 63) / 2 ^ 63 = w.toNat / 2 ^ 63 := by
      rw [Nat.and_div_two_pow, Nat.div_self (by positivity), Nat.and_one_is_mod]
      have : w.toNat / 2 ^ 63 < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hw
      omega
    have := Nat.div_add_mod (w.toNat &&& 2 ^ 63) (2 ^ 63)
    rw [h1, h2] at this
    omega
  rw [hx]
  unfold Wasm.IEEE64.sign
  by_cases h : 2 ^ 63 ≤ w.toNat
  · rw [ite_eq_left (decide_eq_true h)]
    have : ((1 : UInt64) <<< 63).toNat = 2 ^ 63 := by decide
    rw [this]
    have : w.toNat / 2 ^ 63 = 1 := by
      have : w.toNat / 2 ^ 63 < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hw
      have : 1 ≤ w.toNat / 2 ^ 63 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h)
      omega
    rw [this, mul_one]
  · rw [ite_eq_right (by simpa using h)]
    simp only [UInt64.toNat_zero]
    rw [Nat.div_eq_of_lt (by omega), mul_zero]

/-- The double of magnitude `n ≤ 2 ^ 53` with the sign bit of `w`: finite, of value `±n` with the
sign of `w`, and not a NaN. -/
theorem signed_int (n w : UInt64) (hn : n.toNat ≤ 2 ^ 53) :
    let c := n.toFloat.toBits ||| (w &&& 0x8000000000000000)
    Finite c ∧ value c = (if Wasm.IEEE64.sign w then -(n.toNat : ℝ) else n.toNat) ∧
      Wasm.IEEE64.sign c = Wasm.IEEE64.sign w ∧ Wasm.IEEE64.isNaN c = false := by
  intro c
  obtain ⟨hlt, hfin, hval⟩ := int_word n hn
  have hnan : ∀ v : UInt64, Finite v → Wasm.IEEE64.isNaN v = false := fun v hv => by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hv
    unfold Wasm.IEEE64.isNaN
    simp only [bne_iff_ne, ne_eq] at hv
    simp [hv]
  have hs0 : Wasm.IEEE64.sign n.toFloat.toBits = false := by
    simp only [Wasm.IEEE64.sign, decide_eq_false_iff_not, not_le]; exact hlt
  show Finite c ∧ _
  simp only [c]
  rw [sign_mask]
  by_cases hs : Wasm.IEEE64.sign w
  · rw [ite_eq_left hs, UInt64.or_comm, or_sign_negate _ hlt]
    obtain ⟨hf', hv'⟩ := F64Magnitude.negate_value _ hfin
    refine ⟨hf', by rw [hv', hval, ite_eq_left hs], ?_, hnan _ hf'⟩
    rw [hs]
    have := F64SignedRounding.negate_toNat n.toFloat.toBits
    rw [hs0] at this
    simp only [Bool.false_eq_true, ite_false] at this
    simp only [Wasm.IEEE64.sign, decide_eq_true_eq]
    omega
  · rw [ite_eq_right hs, UInt64.or_zero]
    simp only [Bool.not_eq_true] at hs
    exact ⟨hfin, by rw [hval, ite_eq_right (by simp [hs])], by rw [hs0, hs], hnan _ hfin⟩

end Library.Numerics.Float64.Rounding.RoundingWords
