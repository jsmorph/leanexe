module

public import Library.Numerics.Float64.Rounding.RoundingWords

@[expose] public section

/-!
The theorems of `floor`, `ceil`, `trunc`, `round`, and `rint`: each meets `Spec.RoundsBy` of its
real rounding for every `Float`.  `roundMag_spec` states the four roundings of a magnitude that
`roundMag` computes: below `1/2` from `roundMag_small`, and from 1022 to 1074 from `magNat` and
`RoundingReal.quotient_roundings`.  `roundWith_spec` attaches the sign: a word with the sign bit
set has the value `-|x|`, and the rounding of `-|x|` is the negated rounding of `|x|` in the mode
that each function chooses from the sign.
-/

namespace Library.Numerics.Float64.Rounding.RoundingTheorem

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode RoundingWords
  RoundingReal Spec

set_option exponentiation.threshold 4096

theorem roundMag_le (mode w : UInt64) (hE : Wasm.IEEE64.exponent w ≤ 1074) :
    (roundMag mode w).toNat ≤ 2 ^ 53 := by
  by_cases h : Wasm.IEEE64.exponent w < 1022
  · rw [roundMag_small mode w h]; split_ifs <;> norm_num
  · rw [roundMag_large mode w (by omega) hE]
    have hm := msig_lt w
    have hq : msig w / 2 ^ (1075 - Wasm.IEEE64.exponent w) < 2 ^ 53 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hm
    unfold magNat
    split_ifs <;> omega

theorem abs_nonneg_split (w : UInt64) :
    value w = if Wasm.IEEE64.sign w then -|value w| else |value w| := by
  by_cases hs : Wasm.IEEE64.sign w
  · rw [ite_eq_left hs]
    have hle : value w ≤ 0 := by
      rw [value, Wasm.IEEE64.scaledValue]
      simp only [hs, ite_true]
      have : (0 : ℝ) ≤ ((Wasm.IEEE64.scaledMagnitude w : ℤ) : ℝ) := by positivity
      push_cast at this ⊢
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [abs_of_nonpos hle, neg_neg]
  · rw [ite_eq_right hs]
    have hv := F64Exact.value_of_sign w (by simpa using hs)
    rw [abs_of_nonneg (by rw [hv]; positivity)]

/-- The four magnitude roundings of `roundMag`, for a finite word of biased exponent at most
1074. -/
theorem roundMag_spec (mode w : UInt64) (hE : Wasm.IEEE64.exponent w ≤ 1074) :
    (mode.toNat = 0 → ((roundMag mode w).toNat : ℤ) = ⌊|value w|⌋) ∧
      (mode.toNat = 1 → ((roundMag mode w).toNat : ℤ) = ⌈|value w|⌉) ∧
      (mode.toNat = 2 → ((roundMag mode w).toNat : ℤ) = ⌊|value w| + 1 / 2⌋) ∧
      (mode.toNat = 3 → ((roundMag mode w).toNat : ℤ) = roundEven |value w|) := by
  have ha0 : 0 ≤ |value w| := abs_nonneg _
  by_cases h : Wasm.IEEE64.exponent w < 1022
  · have hs := abs_value_small w h
    rw [roundMag_small mode w h]
    have hfl : ⌊|value w|⌋ = 0 := by
      rw [show |value w| = ((0 : ℤ) : ℝ) + |value w| by simp]
      exact floor_of 0 _ ha0 (by linarith)
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rw [ite_eq_right (by omega), hfl]; rfl
    · rw [show |value w| = ((0 : ℤ) : ℝ) + |value w| by simp, ceil_of 0 _ ha0 (by linarith)]
      have hz := magnitude_zero_iff w
      by_cases hv : value w = 0
      · rw [ite_eq_right (fun h' => h'.2 (hz.mpr hv)), hv, abs_zero, ite_eq_left rfl]; rfl
      · rw [ite_eq_left ⟨hm, fun h' => hv (hz.mp h')⟩, ite_eq_right (abs_ne_zero.mpr hv)]; rfl
    · rw [ite_eq_right (by omega)]
      rw [show |value w| + 1 / 2 = ((0 : ℤ) : ℝ) + (|value w| + 1 / 2) by simp,
        floor_of 0 _ (by linarith) (by linarith)]
      rfl
    · rw [ite_eq_right (by omega), show |value w| = ((0 : ℤ) : ℝ) + |value w| by simp,
        roundEven_of 0 _ ha0 (by linarith), ite_eq_left hs]
      rfl
  · have hE1 : 1022 ≤ Wasm.IEEE64.exponent w := by omega
    rw [roundMag_large mode w hE1 hE, abs_value_large w (by omega) (by omega)]
    obtain ⟨q0, q1, q2, q3⟩ := quotient_roundings (msig w) (1075 - Wasm.IEEE64.exponent w)
      (by omega)
    unfold magNat
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rw [ite_eq_left hm, q0]
    · rw [ite_eq_right (by omega), ite_eq_left hm, q1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm, q2]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), q3]

/-- `roundWith mode x` meets `RoundsBy R`, when `R` returns integers unchanged and the signed
magnitude rounding of `roundMag` is `R` of the value for every finite `x` of biased exponent at
most 1074. -/
theorem roundWith_spec (mode : UInt64) (x : Float) (R : ℝ → ℤ) (hint : ∀ z : ℤ, R z = z)
    (hmag : Finite x.toBits → Wasm.IEEE64.exponent x.toBits ≤ 1074 →
      (if Wasm.IEEE64.sign x.toBits then -((roundMag mode x.toBits).toNat : ℤ)
        else ((roundMag mode x.toBits).toNat : ℤ)) = R (value x.toBits)) :
    RoundsBy R x (roundWith mode x) := by
  have he := exponent_bits x.toBits
  unfold roundWith
  simp only []
  by_cases hbig : (x.toBits >>> 52) &&& 0x7FF ≥ 1075
  · rw [ite_eq_left hbig]
    have hE : 1075 ≤ Wasm.IEEE64.exponent x.toBits := by
      rw [← he]; exact (le_lit _ 1075 (by norm_num)).mp hbig
    refine ⟨fun hf => ⟨hf, ?_, rfl⟩, fun _ => rfl⟩
    obtain ⟨N, hN⟩ := value_int x.toBits hE
    rw [hN, hint]
  · rw [ite_eq_right hbig]
    have hE : Wasm.IEEE64.exponent x.toBits ≤ 1074 := by
      have : ¬ 1075 ≤ ((x.toBits >>> 52) &&& 0x7FF).toNat := fun h' =>
        hbig ((le_lit _ 1075 (by norm_num)).mpr h')
      rw [he] at this; omega
    have hfin : Finite x.toBits := by
      unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
      simp only [bne_iff_ne, ne_eq]
      omega
    obtain ⟨hf, hv, hs, hn⟩ := signed_int (roundMag mode x.toBits) x.toBits
      (roundMag_le mode x.toBits hE)
    have hb : (Float.ofBits ((roundMag mode x.toBits).toFloat.toBits |||
        (x.toBits &&& 0x8000000000000000))).toBits =
        (roundMag mode x.toBits).toFloat.toBits ||| (x.toBits &&& 0x8000000000000000) := by
      rw [F64Bits.toBits_ofBits, hn]; rfl
    refine ⟨fun _ => ⟨by rw [hb]; exact hf, ?_, by rw [hb]; exact hs⟩, fun h' => absurd hfin h'⟩
    rw [hb, hv, ← hmag hfin hE]
    split_ifs <;> push_cast <;> rfl

theorem mode_sign (w : UInt64) : (w >>> 63).toNat = if Wasm.IEEE64.sign w then 1 else 0 :=
  sign_bit w

theorem mode_sign_flip (w : UInt64) :
    ((w >>> 63) ^^^ 1).toNat = if Wasm.IEEE64.sign w then 0 else 1 := by
  have h := sign_bit w
  have hb : w >>> 63 = if Wasm.IEEE64.sign w then 1 else 0 := by
    apply UInt64.toNat_inj.mp
    rw [h]; split_ifs <;> rfl
  rw [hb]
  split_ifs <;> rfl

theorem floor_int (z : ℤ) : ⌊(z : ℝ)⌋ = z := Int.floor_intCast z

theorem ceil_int (z : ℤ) : ⌈(z : ℝ)⌉ = z := Int.ceil_intCast z

theorem truncR_int (z : ℤ) : truncR z = z := by
  unfold truncR; split_ifs <;> simp

theorem roundAway_int (z : ℤ) : roundAway z = z := by
  unfold roundAway
  split_ifs
  · rw [Int.floor_eq_iff]; constructor <;> linarith
  · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

theorem roundEven_int (z : ℤ) : roundEven z = z := by
  rw [show (z : ℝ) = (z : ℝ) + 0 by ring, roundEven_of z 0 le_rfl (by norm_num), ite_eq_left (by norm_num)]

/-- `floor` is C's `floor`: `⌊x⌋` for every finite `x`, with the sign of `x`, and `x` itself for an
infinity or a NaN. -/
theorem floor_spec (x : Float) : RoundsBy (fun v => ⌊v⌋) x (floor x) := by
  apply roundWith_spec _ x _ floor_int
  intro _ hE
  obtain ⟨s0, s1, -, -⟩ := roundMag_spec (x.toBits >>> 63) x.toBits hE
  have hm := mode_sign x.toBits
  conv_rhs => rw [abs_nonneg_split x.toBits]
  by_cases hs : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left hs, ite_eq_left hs, Int.floor_neg, s1 (by rw [hm, ite_eq_left hs])]
  · rw [ite_eq_right hs, ite_eq_right hs, s0 (by rw [hm, ite_eq_right hs])]

/-- `ceil` is C's `ceil`: `⌈x⌉` for every finite `x`, with the sign of `x`, and `x` itself for an
infinity or a NaN. -/
theorem ceil_spec (x : Float) : RoundsBy (fun v => ⌈v⌉) x (ceil x) := by
  apply roundWith_spec _ x _ ceil_int
  intro _ hE
  obtain ⟨s0, s1, -, -⟩ := roundMag_spec ((x.toBits >>> 63) ^^^ 1) x.toBits hE
  have hm := mode_sign_flip x.toBits
  conv_rhs => rw [abs_nonneg_split x.toBits]
  by_cases hs : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left hs, ite_eq_left hs, Int.ceil_neg, s0 (by rw [hm, ite_eq_left hs])]
  · rw [ite_eq_right hs, ite_eq_right hs, s1 (by rw [hm, ite_eq_right hs])]

/-- `trunc` is C's `trunc`: `x` rounded toward zero for every finite `x`, with the sign of `x`, and
`x` itself for an infinity or a NaN. -/
theorem trunc_spec (x : Float) : RoundsBy truncR x (trunc x) := by
  apply roundWith_spec _ x _ truncR_int
  intro _ hE
  obtain ⟨s0, -, -, -⟩ := roundMag_spec 0 x.toBits hE
  conv_rhs => rw [abs_nonneg_split x.toBits]
  by_cases hs : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left hs, ite_eq_left hs, truncR_neg _ (abs_nonneg _), s0 rfl]
  · rw [ite_eq_right hs, ite_eq_right hs, truncR_of_nonneg _ (abs_nonneg _), s0 rfl]

/-- `round` is C's `round`: the nearest integer, halfway cases away from zero, for every finite
`x`, with the sign of `x`, and `x` itself for an infinity or a NaN. -/
theorem round_spec (x : Float) : RoundsBy roundAway x (round x) := by
  apply roundWith_spec _ x _ roundAway_int
  intro _ hE
  obtain ⟨-, -, s2, -⟩ := roundMag_spec 2 x.toBits hE
  conv_rhs => rw [abs_nonneg_split x.toBits]
  by_cases hs : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left hs, ite_eq_left hs, roundAway_neg _ (abs_nonneg _), s2 rfl]
  · rw [ite_eq_right hs, ite_eq_right hs, roundAway_of_nonneg _ (abs_nonneg _), s2 rfl]

/-- `rint` is C's `rint` in the default rounding mode: the nearest integer, halfway cases to even,
for every finite `x`, with the sign of `x`, and `x` itself for an infinity or a NaN. -/
theorem rint_spec (x : Float) : RoundsBy roundEven x (rint x) := by
  apply roundWith_spec _ x _ roundEven_int
  intro _ hE
  obtain ⟨-, -, -, s3⟩ := roundMag_spec 3 x.toBits hE
  conv_rhs => rw [abs_nonneg_split x.toBits]
  by_cases hs : Wasm.IEEE64.sign x.toBits
  · rw [ite_eq_left hs, ite_eq_left hs, roundEven_neg, s3 rfl]
  · rw [ite_eq_right hs, ite_eq_right hs, s3 rfl]

#print axioms floor_spec
#print axioms ceil_spec
#print axioms trunc_spec
#print axioms round_spec
#print axioms rint_spec

end Library.Numerics.Float64.Rounding.RoundingTheorem
