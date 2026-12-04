module

public import Library.Numerics.Float64.Hypot.HypotScale
public import Library.Numerics.Float64.Hypot.Spec
public import LeanExe.ProofKit.F64PowerScale
public import LeanExe.ProofKit.F64NearestScale
public import LeanExe.ProofKit.F64MulBounds
public import Library.Numerics.Float64.Rounding.ExponentTheorem
public import Library.Numerics.Float64.Hypot.HypotTop

@[expose] public section

/-!
The accuracy theorem of `Hypot.hypot`.  On the core range the corrected root lies within
`0.27 u s` of `s` before its last rounding (`HypotCore.core_bound`), so the rounded `corr` lies
within `1.28 u s` (`corr_bound`).  Scaling back by 1, by `2 ^ 600`, or by `2 ^ -600` is exact
while the result stays normal and finite, and `F64RelativeSteps.within_steps_relative` turns the
relative error into one step for results from `17/16 · 2 ^ -1022` on.  A product that overflows is
positive infinity, one step above the largest finite double, which the result reaches only from
`2 ^ 1024 (1 - 1.28 u)` on (`F64FullStep.one_step_binades`).  A result below `17/16 · 2 ^ -1022`
lies within `1.2 · 2 ^ -1074` of the exact value, by the subnormal rounding of
`F64MulBounds.mul_real_adaptive`, and `within_steps_low` gives one step.  The shortcut `a` for
`2 ^ 27 b ≤ a` is within `2 ^ -55 a` of `√(a² + b²)` (`F64WithinSelf.within_one_of_self`).
An overflowing `hypotCore a b` needs `√(a² + b²) > 2 ^ 1024 - 11 · 2 ^ 968`, so that `a` has biased
exponent 2046 and `b` is normal, and `HypotTop.belowTop_iff` applies (`core_top`): where
`a² + b² < (2 ^ 1024 - 2 ^ 970)²` the program returns the largest finite double, which lies
within one step wherever `+∞` does (`within_max`), and elsewhere `√(a² + b²)` reaches the
overflow threshold, its nearest-even rounding is `+∞`, and the result `+∞` stays.
-/

namespace Library.Numerics.Float64.Hypot.HypotTheorem

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx Library.Numerics.Arithmetic
  Library.Numerics.Arithmetic.Fma.FmaDecode HypotScale HypotCore

set_option exponentiation.threshold 4096

/-- The corrected root of the core range, rounded: within `1.28 u s` of `s`. -/
theorem corr_bound (a1 b1 : Float) (ha : Finite a1.toBits) (hb : Finite b1.toBits)
    (hb0 : 1 / 2 ^ 500 ≤ value b1.toBits) (hba : value b1.toBits ≤ value a1.toBits)
    (ha1 : value a1.toBits ≤ 2 ^ 499) :
    Finite (corr a1 b1).toBits ∧
      |value (corr a1 b1).toBits - Real.sqrt (value a1.toBits ^ 2 + value b1.toBits ^ 2)| ≤
        128 / 100 / 2 ^ 53 * Real.sqrt (value a1.toBits ^ 2 + value b1.toBits ^ 2) := by
  obtain ⟨hhf, hcf, hz⟩ := core_bound a1 b1 ha hb hb0 hba ha1
  set s1 := Real.sqrt (value a1.toBits ^ 2 + value b1.toBits ^ 2) with hs1
  have hs1lo : 1 / 2 ^ 500 ≤ s1 := by
    rw [hs1]; apply Real.le_sqrt_of_sq_le
    have : (1 / 2 ^ 500 : ℝ) ^ 2 ≤ value b1.toBits ^ 2 := by gcongr
    nlinarith [sq_nonneg (value a1.toBits)]
  have hs1hi : s1 ≤ 2 ^ 500 := by
    rw [hs1, show (2 ^ 500 : ℝ) = Real.sqrt ((2 ^ 500) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have hB0 : 0 ≤ value b1.toBits := le_trans (by positivity) hb0
    have h1 : value a1.toBits ^ 2 ≤ (2 ^ 499) ^ 2 := by gcongr; linarith
    have h2 : value b1.toBits ^ 2 ≤ (2 ^ 499) ^ 2 := by gcongr; linarith
    have : ((2 : ℝ) ^ 499) ^ 2 + (2 ^ 499) ^ 2 ≤ (2 ^ 500) ^ 2 := by norm_num
    linarith
  have hz' := abs_le.mp hz
  have hk : (27 : ℝ) / 100 / 2 ^ 53 * s1 ≤ 1 / 100 * s1 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hf, hv⟩ := rsub _ _ hhf hcf ((1 + 1 / 100) * s1) (by
    rw [abs_le]; constructor <;> linarith [hz'.1, hz'.2]) (by
    have : (1 + 1 / 100) * (2 : ℝ) ^ 500 < 2 ^ 1023 := by norm_num
    nlinarith)
  have hcorr : corr a1 b1 = (Fma.fma a1 a1 (b1 * b1)).sqrt -
      ((Fma.fma (-b1) b1 ((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt -
        a1 * a1) + Fma.fma (Fma.fma a1 a1 (b1 * b1)).sqrt (Fma.fma a1 a1 (b1 * b1)).sqrt
        (-((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt))) -
        Fma.fma a1 a1 (-(a1 * a1))) / (2.0 * (Fma.fma a1 a1 (b1 * b1)).sqrt) := rfl
  rw [hcorr]
  refine ⟨hf, ?_⟩
  have hv' := abs_le.mp hv
  have hk2 : (1 + 1 / 100) * s1 / 2 ^ 53 ≤ 101 / 100 / 2 ^ 53 * s1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [abs_le]; constructor <;> linarith [hz'.1, hz'.2]

/-- One step from a relative error of `1.28 u`, from `17/16 · 2 ^ -1022` on. -/
theorem rel_step (c : UInt64) (hc : Finite c) (t : ℝ) (ht : 17 / 16 / 2 ^ 1022 ≤ t)
    (h : |value c - t| ≤ 128 / 100 / 2 ^ 53 * t) : F64SignedRounding.WithinSteps 1 t c := by
  apply F64RelativeSteps.within_steps_relative 1 le_rfl (by norm_num) t c hc
    (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) ht)]; exact ht)
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) ht), show unitRoundoff64 = 1 / 2 ^ 53 from rfl]
  have : 128 / 100 / 2 ^ 53 * t ≤ ((1 : ℕ) + 3 / 8) * (1 / 2 ^ 53) * t := by
    have : (0 : ℝ) ≤ t := le_trans (by positivity) ht
    norm_num; nlinarith
  linarith

/-- The magnitude of a finite word lies below `2 ^ (mexp - 1022)` and, for a normal word, at or
above `2 ^ (mexp - 1023)`. -/
theorem mag_bounds (w : UInt64) :
    |value w| < (2 : ℝ) ^ ((mexp w : ℤ) - 1022) ∧
      (2 ≤ mexp w ∨ Wasm.IEEE64.exponent w ≠ 0 → (2 : ℝ) ^ ((mexp w : ℤ) - 1023) ≤ |value w|) := by
  have hm := magnitude_msig w
  have hlt := msig_lt w
  have hm1 := mexp_pos w
  have habs : |value w| = ((msig w * 2 ^ (mexp w - 1) : ℕ) : ℝ) / 2 ^ 1074 := by
    rw [Library.Numerics.Float64.Rounding.ExponentTheorem.abs_value, hm]
  have hz : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℤ) - 1074) = 2 ^ k / 2 ^ 1074 := fun k => by
    rw [show ((k : ℤ) - 1074) = ((k : ℕ) : ℤ) - ((1074 : ℕ) : ℤ) by norm_num,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  rw [habs]
  constructor
  · rw [show (mexp w : ℤ) - 1022 = ((mexp w - 1 + 53 : ℕ) : ℤ) - 1074 by push_cast; omega, hz,
      div_lt_div_iff_of_pos_right (by positivity)]
    have : msig w * 2 ^ (mexp w - 1) < 2 ^ (mexp w - 1 + 53) := by
      rw [pow_add, Nat.mul_comm (2 ^ (mexp w - 1))]
      exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    exact_mod_cast this
  · intro hn
    have h52 : 2 ^ 52 ≤ msig w := by
      unfold msig mexp at *; split_ifs at * <;> omega
    rw [show (mexp w : ℤ) - 1023 = ((mexp w - 1 + 52 : ℕ) : ℤ) - 1074 by push_cast; omega, hz,
      div_le_div_iff_of_pos_right (by positivity)]
    have : 2 ^ (mexp w - 1 + 52) ≤ msig w * 2 ^ (mexp w - 1) := by
      rw [pow_add, Nat.mul_comm (2 ^ (mexp w - 1))]
      exact Nat.mul_le_mul_right _ h52
    exact_mod_cast this

/-- `≤` on finite floats is `≤` on their values. -/
theorem float_le_iff (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) :
    a ≤ b ↔ value a.toBits ≤ value b.toBits := by
  rw [F64Bits.le_iff]
  simp only [Wasm.IEEE64.le, not_nan_of_finite ha, not_nan_of_finite hb,
    Bool.or_false, Bool.false_eq_true, ite_false, decide_eq_true_eq, value]
  constructor
  · intro h; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · intro h
    have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 1074)).mp h
    exact_mod_cast this

theorem pv (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2046) (k : ℤ) (hk : (k : ℤ) = (e : ℤ) - 1023) :
    value (Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits = (2 : ℝ) ^ k := by
  rw [pow_value e he1 he2, hk, show ((e : ℤ) - 1023) = ((e + 51 : ℕ) : ℤ) - ((1074 : ℕ) : ℤ) by
    push_cast; ring, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

/-- `√((c A)² + (c B)²) = c √(A² + B²)` for `c ≥ 0`. -/
theorem sqrt_scale (A B c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((A * c) ^ 2 + (B * c) ^ 2) = Real.sqrt (A ^ 2 + B ^ 2) * c := by
  rw [show (A * c) ^ 2 + (B * c) ^ 2 = (A ^ 2 + B ^ 2) * c ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/-- A positive finite word is at least `2 ^ -1074`. -/
theorem pos_ge (w : UInt64) (h0 : 0 < value w) : 1 / 2 ^ 1074 ≤ value w := by
  have ha := Library.Numerics.Float64.Rounding.ExponentTheorem.abs_value w
  rw [abs_of_pos h0] at ha
  rw [ha]
  have : Wasm.IEEE64.scaledMagnitude w ≠ 0 := by
    intro hz; rw [hz] at ha; simp at ha; linarith
  have : (1 : ℝ) ≤ Wasm.IEEE64.scaledMagnitude w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  exact div_le_div_of_nonneg_right this (by positivity)

/-- Positive infinity lies within one step of the reference of a number from
`2 ^ 1024 (1 - 1.4 u)` on. -/
theorem inf_step (t : ℝ) (ht : 2 ^ 1024 * (1 - 14 / 10 / 2 ^ 53) ≤ t) :
    F64SignedRounding.WithinSteps 1 t 0x7FF0000000000000 := by
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hinf : value (0x7FF0000000000000 : UInt64) = 2 ^ 1024 := by
    rw [show (0x7FF0000000000000 : UInt64) = UInt64.ofNat (2047 * 2 ^ 52) by decide,
      F64PositiveSpacing.boundary_value 2047 (by norm_num) (by norm_num)]; norm_num
  have h46 : value (UInt64.ofNat (2046 * 2 ^ 52)) = 2 ^ 1023 := by
    rw [F64PositiveSpacing.boundary_value 2046 (by norm_num) (by norm_num)]; norm_num
  by_cases hth : F64PositiveRounding.overflowThreshold ≤ t
  · refine F64SignedRounding.within_of_nonneg 1 t ht0 _ (by decide) ?_ ?_
    all_goals rw [F64PositiveRounding.reference_overflow t hth]; decide
  · have h3 : t < 2 ^ 1024 - 2 ^ 970 := by
      have := not_le.mp hth
      rwa [show F64PositiveRounding.overflowThreshold = (2 : ℝ) ^ 1024 - 2 ^ 970 from rfl] at this
    have hya : value (UInt64.ofNat (2046 * 2 ^ 52)) ≤ t := by
      rw [h46]; have : (2 : ℝ) ^ 1023 ≤ 2 ^ 1024 * (1 - 14 / 10 / 2 ^ 53) := by norm_num
      linarith
    have hca : value (UInt64.ofNat (2046 * 2 ^ 52)) ≤ value (0x7FF0000000000000 : UInt64) := by
      rw [h46, hinf]; norm_num
    have hcb : value (0x7FF0000000000000 : UInt64) ≤ value (UInt64.ofNat (2047 * 2 ^ 52)) := by
      rw [show (0x7FF0000000000000 : UInt64) = UInt64.ofNat (2047 * 2 ^ 52) by decide]
    have he : |value (0x7FF0000000000000 : UInt64) - t| <
        3 * ((2 : ℝ) ^ (2046 - 1) / (2 : ℝ) ^ 1074) / 2 := by
      rw [hinf, abs_of_pos (show (0 : ℝ) < 2 ^ 1024 - t by linarith)]
      have : (2 : ℝ) ^ 1024 - 2 ^ 1024 * (1 - 14 / 10 / 2 ^ 53) < 3 * (2 ^ (2046 - 1) / 2 ^ 1074) / 2 := by
        norm_num
      linarith
    obtain ⟨h1, h2⟩ := F64FullStep.one_step_binades t 0x7FF0000000000000 2046 2047 (by norm_num)
      le_rfl hya (fun h => absurd h (by norm_num)) (by decide) hca hcb he
    exact F64SignedRounding.within_of_nonneg 1 t ht0 _ (by decide) h1 h2

/-- The result `r` of the shortcut or of `hypotCore` against `t = √(a² + b²)`: one step, positive
for positive `t`, and finite or else `+∞` with `t > 2 ^ 1024 - 11 · 2 ^ 968`, which lies above the
start `2 ^ 1024 - 3 · 2 ^ 970` of the values that round to the largest finite double. -/
def Good (t : ℝ) (r : Float) : Prop :=
  F64SignedRounding.WithinSteps 1 t r.toBits ∧ (0 < t → 0 < value r.toBits) ∧
    (Finite r.toBits ∨ (r.toBits = 0x7FF0000000000000 ∧ 2 ^ 1024 - 11 * 2 ^ 968 < t))

/-- The shortcut: `a` when `2 ^ 27 b ≤ a`. -/
theorem shortcut_spec (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hsa : Wasm.IEEE64.sign a.toBits = false)
    (hsc : b * Float.ofBits 0x41A0000000000000 ≤ a) :
    F64SignedRounding.WithinSteps 1
      (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2)) a.toBits := by
  set A := value a.toBits
  set B := value b.toBits
  have hA0 : 0 ≤ A := le_trans hB0 hBA
  rcases eq_or_lt_of_le hB0 with hB | hB
  · rw [← hB, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hA0]
    exact F64WithinSelf.within_one_of_self a.toBits ha A 0 le_rfl (by norm_num)
      (show |value a.toBits - value a.toBits| ≤ 0 * |value a.toBits| by simp)
  -- the product `b 2 ^ 27` is exact or infinite, so `2 ^ 27 B ≤ A`
  have h27 : B * 2 ^ 27 ≤ A := by
    rw [c27] at hsc
    by_cases he : Wasm.IEEE64.exponent b.toBits = 0
    · have hm : mexp b.toBits = 1 := by unfold mexp; rw [ite_eq_left he]
      obtain ⟨hpf, hpv⟩ := mul_pow2 b 1050 (by norm_num) (by norm_num) hb (by omega) (by omega)
      have := (float_le_iff _ _ hpf ha).mp hsc
      rw [hpv] at this
      have k : (2 : ℝ) ^ (1050 + 51) / 2 ^ 1074 = 2 ^ 27 := by norm_num
      rwa [k] at this
    · have hw : (Float.ofBits (UInt64.ofNat (1050 * 2 ^ 52))).toBits =
          Wasm.IEEE64.encodeFinite false 1050 0 := by
        rw [ofBits_word _ (pow_word 1050 (by norm_num) (by norm_num)).2.2.1]; decide
      have hmul : (b * Float.ofBits (UInt64.ofNat (1050 * 2 ^ 52))).toBits =
          Wasm.IEEE64.mul (Wasm.IEEE64.encodeFinite false 1050 0) b.toBits := by
        rw [F64Bits.toBits_mul, hw, F64NearestScale.mul_comm_finite _ _ hb
          (show Wasm.IEEE64.isFinite (Wasm.IEEE64.encodeFinite false 1050 0) = true by decide)]
      have hye : 1 ≤ Wasm.IEEE64.exponent b.toBits := Nat.one_le_iff_ne_zero.mpr he
      by_cases hov : 0x7FF ≤ Wasm.IEEE64.exponent b.toBits + 1050 - 1023
      · exfalso
        have hinf := F64PowerScale.mul_power_overflow 1050 b.toBits (by norm_num) (by norm_num) hb hye
          (by omega) hov
        rw [F64Bits.le_iff, hmul, hinf] at hsc
        have hsb : Wasm.IEEE64.sign b.toBits = false := by
          rcases (show Wasm.IEEE64.sign b.toBits = true ∨ Wasm.IEEE64.sign b.toBits = false by
            cases Wasm.IEEE64.sign b.toBits <;> simp) with h | h
          · exfalso
            have := F64Exact.value_of_sign b.toBits
            have hneg : value b.toBits ≤ 0 := by
              rw [value, Wasm.IEEE64.scaledValue]; simp only [h, ite_true]
              push_cast
              exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
            linarith
          · exact h
        rw [hsb] at hsc
        have hinfw : Wasm.IEEE64.infinity false = 0x7FF0000000000000 := by decide
        rw [hinfw] at hsc
        have hma := magnitude_msig a.toBits
        have hla := msig_lt a.toBits
        have hmx := mexp_le a.toBits ha
        have hmag : Wasm.IEEE64.scaledMagnitude a.toBits < 2 ^ 2098 := by
          rw [hma]
          calc msig a.toBits * 2 ^ (mexp a.toBits - 1) < 2 ^ 53 * 2 ^ (mexp a.toBits - 1) :=
                Nat.mul_lt_mul_of_pos_right hla (by positivity)
            _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ = 2 ^ 2098 := by norm_num
        have hsv : Wasm.IEEE64.scaledValue a.toBits = Wasm.IEEE64.scaledMagnitude a.toBits := by
          simp [Wasm.IEEE64.scaledValue, hsa]
        have hiv : Wasm.IEEE64.scaledValue 0x7FF0000000000000 = 2 ^ 2098 := by decide
        unfold Wasm.IEEE64.le at hsc
        rw [not_nan_of_finite ha, show Wasm.IEEE64.isNaN 0x7FF0000000000000 = false by decide,
          hsv, hiv] at hsc
        simp only [Bool.or_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hsc
        have : ((2 : ℕ) ^ 2098 : ℤ) ≤ (Wasm.IEEE64.scaledMagnitude a.toBits : ℤ) := by
          exact_mod_cast hsc
        have : 2 ^ 2098 ≤ Wasm.IEEE64.scaledMagnitude a.toBits := by exact_mod_cast this
        omega
      · obtain ⟨hpf, hpv⟩ := F64PowerScale.mul_power_finite 1050 b.toBits (by norm_num) (by norm_num)
          hb hye (by omega) (by omega)
        rw [← hmul] at hpf hpv
        have := (float_le_iff _ _ hpf ha).mp hsc
        rw [hpv] at this
        have k : (2 : ℝ) ^ ((1050 : ℕ) - 1023 : ℤ) = 2 ^ 27 := by norm_num
        rw [k] at this
        linarith
  have hA : 0 < A := lt_of_lt_of_le (by positivity) h27
  have hsq : Real.sqrt (A ^ 2 + B ^ 2) - A ≤ B ^ 2 / (2 * A) := by
    have hr : A ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hr2 : Real.sqrt (A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hB2 : B ^ 2 ≤ A ^ 2 / 2 ^ 54 := by
    have : B ≤ A / 2 ^ 27 := by rw [le_div_iff₀ (by positivity)]; exact h27
    have : B ^ 2 ≤ (A / 2 ^ 27) ^ 2 := pow_le_pow_left₀ hB0 this 2
    rw [div_pow] at this; norm_num at this ⊢; linarith
  apply F64WithinSelf.within_one_of_self a.toBits ha _ (1 / 2 ^ 55) (by positivity) (by norm_num)
  rw [abs_of_pos hA, abs_sub_comm, abs_of_nonneg (by
    have : A ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith)]
  have : B ^ 2 / (2 * A) ≤ 1 / 2 ^ 55 * A := by
    rw [div_le_iff₀ (by positivity)]
    have : A ^ 2 / 2 ^ 54 = 1 / 2 ^ 55 * A * (2 * A) := by ring
    linarith
  linarith

/-- The exponent bounds of a finite word from bounds on its magnitude. -/
theorem mexp_ge (w : UInt64) (k : ℤ) (h : (2 : ℝ) ^ k ≤ |value w|) : k + 1023 ≤ (mexp w : ℤ) := by
  have h1 := (mag_bounds w).1
  have : (2 : ℝ) ^ k < 2 ^ ((mexp w : ℤ) - 1022) := lt_of_le_of_lt h h1
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  omega

theorem mexp_le' (w : UInt64) (k : ℤ) (hk : -1022 ≤ k) (h : |value w| < (2 : ℝ) ^ k) :
    (mexp w : ℤ) ≤ k + 1023 := by
  by_cases hn : 2 ≤ mexp w
  · have h2 := (mag_bounds w).2 (Or.inl hn)
    have : (2 : ℝ) ^ ((mexp w : ℤ) - 1023) < 2 ^ k := lt_of_le_of_lt h2 h
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    omega
  · have := mexp_pos w; omega

/-- The case `a > 2 ^ 499`: scale by `2 ^ -600`, then by `2 ^ 600`, exact or infinite. -/
theorem case_big (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 < value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hA : 2 ^ 499 < value a.toBits) (h27 : value a.toBits < 2 ^ 27 * value b.toBits) :
    Good (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2))
      (corr (a * Float.ofBits 0x1A70000000000000) (b * Float.ofBits 0x1A70000000000000) *
        Float.ofBits 0x6570000000000000) := by
  unfold Good
  set A := value a.toBits
  set B := value b.toBits
  have hAlt : A < 2 ^ 1024 := by
    have := (mag_bounds a.toBits).1
    have h2 : (2 : ℝ) ^ ((mexp a.toBits : ℤ) - 1022) ≤ 2 ^ (1024 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := mexp_le a.toBits ha; omega)
    rw [abs_of_pos (by linarith)] at this
    have : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_num
    linarith
  have hBlo : 2 ^ 472 < B := by
    have : (2 : ℝ) ^ 499 < 2 ^ 27 * B := lt_trans hA h27
    nlinarith [show (2 : ℝ) ^ 499 = 2 ^ 27 * 2 ^ 472 by norm_num]
  have hma : 1522 ≤ mexp a.toBits := by
    have := mexp_ge a.toBits 499 (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    omega
  have hmb : 1495 ≤ mexp b.toBits := by
    have := mexp_ge b.toBits 472 (by rw [abs_of_pos hB0]; norm_num; linarith)
    omega
  rw [cm600, c600]
  obtain ⟨ha1f, ha1v⟩ := mul_pow2 a 423 (by norm_num) (by norm_num) ha (by omega)
    (by have := mexp_le a.toBits ha; omega)
  obtain ⟨hb1f, hb1v⟩ := mul_pow2 b 423 (by norm_num) (by norm_num) hb (by omega)
    (by have := mexp_le b.toBits hb; omega)
  have k600 : (2 : ℝ) ^ (423 + 51) / 2 ^ 1074 = 1 / 2 ^ 600 := by norm_num
  rw [k600] at ha1v hb1v
  set a1 := a * Float.ofBits (UInt64.ofNat (423 * 2 ^ 52))
  set b1 := b * Float.ofBits (UInt64.ofNat (423 * 2 ^ 52))
  obtain ⟨hcf, hcv⟩ := corr_bound a1 b1 ha1f hb1f
    (by rw [hb1v]
        calc (1 : ℝ) / 2 ^ 500 ≤ 2 ^ 472 * (1 / 2 ^ 600) := by norm_num
          _ ≤ B * (1 / 2 ^ 600) := by gcongr)
    (by rw [ha1v, hb1v]; exact mul_le_mul_of_nonneg_right hBA (by positivity))
    (by rw [ha1v]
        calc A * (1 / 2 ^ 600) ≤ 2 ^ 1024 * (1 / 2 ^ 600) := by gcongr
          _ ≤ 2 ^ 499 := by norm_num)
  rw [ha1v, hb1v, sqrt_scale A B _ (by positivity)] at hcv
  set t := Real.sqrt (A ^ 2 + B ^ 2) with htdef
  have ht : 2 ^ 499 ≤ t := by
    rw [htdef]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  set c := corr a1 b1
  set C := value c.toBits
  have hcv' := abs_le.mp hcv
  have hCpos : 1 / 2 ^ 102 ≤ C := by linarith [hcv'.1]
  have hC0 : 2 ^ (-102 : ℤ) ≤ |C| := by
    rw [show (2 : ℝ) ^ (-102 : ℤ) = 1 / 2 ^ 102 by norm_num,
      abs_of_pos (lt_of_lt_of_le (by positivity) hCpos)]
    exact hCpos
  have hce : 1 ≤ Wasm.IEEE64.exponent c.toBits := by
    have := mexp_ge c.toBits (-102) hC0
    unfold mexp at this; split_ifs at this <;> omega
  have hw : (Float.ofBits (UInt64.ofNat (1623 * 2 ^ 52))).toBits = Wasm.IEEE64.encodeFinite false 1623 0 := by
    rw [ofBits_word _ (pow_word 1623 (by norm_num) (by norm_num)).2.2.1]; decide
  have hmul : (c * Float.ofBits (UInt64.ofNat (1623 * 2 ^ 52))).toBits =
      Wasm.IEEE64.mul (Wasm.IEEE64.encodeFinite false 1623 0) c.toBits := by
    rw [F64Bits.toBits_mul, hw, F64NearestScale.mul_comm_finite _ _ hcf
      (show Wasm.IEEE64.isFinite (Wasm.IEEE64.encodeFinite false 1623 0) = true by decide)]
  rw [hmul]
  by_cases hov : 0x7FF ≤ Wasm.IEEE64.exponent c.toBits + 1623 - 1023
  · rw [F64PowerScale.mul_power_overflow 1623 c.toBits (by norm_num) (by norm_num) hcf hce
      (by omega) hov]
    have hsc : Wasm.IEEE64.sign c.toBits = false := F64Exact.sign_of_pos _ (by linarith)
    rw [hsc, show Wasm.IEEE64.infinity false = 0x7FF0000000000000 by decide]
    have hm : 1447 ≤ mexp c.toBits := by unfold mexp; split_ifs <;> omega
    have hCge := (mag_bounds c.toBits).2 (Or.inl (by omega))
    have h424 : (2 : ℝ) ^ 424 ≤ C := by
      have : (2 : ℝ) ^ (424 : ℤ) ≤ 2 ^ ((mexp c.toBits : ℤ) - 1023) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [abs_of_pos (show (0 : ℝ) < C by linarith)] at hCge
      have : (2 : ℝ) ^ (424 : ℤ) = 2 ^ 424 := by norm_num
      linarith
    refine ⟨?_, fun _ => by rw [F64FullStep.infinity_value]; positivity, Or.inr ⟨rfl, ?_⟩⟩
    · apply inf_step
      linarith [hcv'.2]
    · -- the overflow needs `t (1 + 1.28 u) ≥ 2 ^ 1024`
      by_contra hle
      push Not at hle
      have h1 := hcv'.2
      have h2 : t * (1 / 2 ^ 600) * (1 + 128 / 100 / 2 ^ 53) ≤
          (2 ^ 1024 - 11 * 2 ^ 968) * (1 / 2 ^ 600) * (1 + 128 / 100 / 2 ^ 53) := by gcongr
      have h3 : ((2 : ℝ) ^ 1024 - 11 * 2 ^ 968) * (1 / 2 ^ 600) * (1 + 128 / 100 / 2 ^ 53) <
          2 ^ 424 := by
        norm_num
      linarith [hcv'.2]
  · obtain ⟨hpf, hpv⟩ := F64PowerScale.mul_power_finite 1623 c.toBits (by norm_num) (by norm_num)
      hcf hce (by omega) (by omega)
    rw [show (2 : ℝ) ^ (((1623 : ℕ) : ℤ) - 1023) = 2 ^ 600 by norm_num] at hpv
    have hCp : (0 : ℝ) < C := lt_of_lt_of_le (by positivity) hCpos
    refine ⟨?_, fun _ => ?_, Or.inl hpf⟩
    swap
    · rw [hpv]; exact mul_pos (by positivity) hCp
    apply rel_step _ hpf t (le_trans (by norm_num) ht)
    rw [hpv, abs_le]
    constructor <;> linarith [hcv'.1, hcv'.2]

/-- The case `b < 2 ^ -500`: scale by `2 ^ 600`, then by `2 ^ -600`, exact while normal. -/
theorem case_small (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 < value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hBs : value b.toBits < 1 / 2 ^ 500) (h27 : value a.toBits < 2 ^ 27 * value b.toBits) :
    Good (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2))
      (corr (a * Float.ofBits 0x6570000000000000) (b * Float.ofBits 0x6570000000000000) *
        Float.ofBits 0x1A70000000000000) := by
  unfold Good
  set A := value a.toBits
  set B := value b.toBits
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hBA
  have hAs : A < 1 / 2 ^ 473 := by
    have : 2 ^ 27 * B < 2 ^ 27 * (1 / 2 ^ 500) := by gcongr
    have k : (2 : ℝ) ^ 27 * (1 / 2 ^ 500) = 1 / 2 ^ 473 := by norm_num
    linarith
  have hBmin := pos_ge b.toBits hB0
  have hma : mexp a.toBits ≤ 550 := by
    have := mexp_le' a.toBits (-473) (by norm_num) (by
      rw [abs_of_pos hA0, show (2 : ℝ) ^ (-473 : ℤ) = 1 / 2 ^ 473 by norm_num]; exact hAs)
    omega
  have hmb : mexp b.toBits ≤ 550 := by
    have := mexp_le' b.toBits (-473) (by norm_num) (by
      rw [abs_of_pos hB0, show (2 : ℝ) ^ (-473 : ℤ) = 1 / 2 ^ 473 by norm_num]; linarith)
    omega
  rw [c600, cm600]
  obtain ⟨ha1f, ha1v⟩ := mul_pow2 a 1623 (by norm_num) (by norm_num) ha (by omega) (by omega)
  obtain ⟨hb1f, hb1v⟩ := mul_pow2 b 1623 (by norm_num) (by norm_num) hb (by omega) (by omega)
  have k600 : (2 : ℝ) ^ (1623 + 51) / 2 ^ 1074 = 2 ^ 600 := by norm_num
  rw [k600] at ha1v hb1v
  set a1 := a * Float.ofBits (UInt64.ofNat (1623 * 2 ^ 52))
  set b1 := b * Float.ofBits (UInt64.ofNat (1623 * 2 ^ 52))
  obtain ⟨hcf, hcv⟩ := corr_bound a1 b1 ha1f hb1f
    (by rw [hb1v]
        calc (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 1074 * 2 ^ 600 := by norm_num
          _ ≤ B * 2 ^ 600 := by gcongr)
    (by rw [ha1v, hb1v]; exact mul_le_mul_of_nonneg_right hBA (by positivity))
    (by rw [ha1v]
        calc A * 2 ^ 600 ≤ 1 / 2 ^ 473 * 2 ^ 600 := by gcongr
          _ ≤ 2 ^ 499 := by norm_num)
  rw [ha1v, hb1v, sqrt_scale A B _ (by positivity)] at hcv
  set t := Real.sqrt (A ^ 2 + B ^ 2) with htdef
  have htB : B ≤ t := by rw [htdef]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  set c := corr a1 b1
  set C := value c.toBits
  have hcv' := abs_le.mp hcv
  have hwn := (pow_word 423 (by norm_num) (by norm_num)).2.2.1
  have hwf := (pow_word 423 (by norm_num) (by norm_num)).1
  have hwv : value (UInt64.ofNat (423 * 2 ^ 52)) = 1 / 2 ^ 600 := by
    rw [(pow_word 423 (by norm_num) (by norm_num)).2.2.2.2]; norm_num
  by_cases ht : 17 / 16 / 2 ^ 1022 ≤ t
  · have hC : 1 / 2 ^ 422 ≤ C := by
      have : 17 / 16 / 2 ^ 1022 * 2 ^ 600 ≤ t * 2 ^ 600 := by gcongr
      have k : (1 : ℝ) / 2 ^ 422 ≤ 17 / 16 / 2 ^ 1022 * 2 ^ 600 * (1 - 128 / 100 / 2 ^ 53) := by
        norm_num
      nlinarith [hcv'.1]
    have hmc : 601 ≤ mexp c.toBits := by
      have := mexp_ge c.toBits (-422) (by
        rw [show (2 : ℝ) ^ (-422 : ℤ) = 1 / 2 ^ 422 by norm_num,
          abs_of_pos (lt_of_lt_of_le (by positivity) hC)]; exact hC)
      omega
    obtain ⟨hpf, hpv⟩ := mul_pow2 c 423 (by norm_num) (by norm_num) hcf (by omega)
      (by have := mexp_le c.toBits hcf; omega)
    rw [show (2 : ℝ) ^ (423 + 51) / 2 ^ 1074 = 1 / 2 ^ 600 by norm_num] at hpv
    have hCp : (0 : ℝ) < C := lt_of_lt_of_le (by positivity) hC
    refine ⟨?_, fun _ => by rw [hpv]; exact mul_pos hCp (by positivity), Or.inl hpf⟩
    apply rel_step _ hpf t ht
    rw [hpv, abs_le]
    constructor <;> linarith [hcv'.1, hcv'.2]
  · have ht' : t < 17 / 16 / 2 ^ 1022 := not_le.mp ht
    rw [F64Bits.toBits_mul, ofBits_word _ hwn]
    have hCl : C ≤ t * 2 ^ 600 * (1 + 128 / 100 / 2 ^ 53) := by linarith [hcv'.2]
    have hCg : t * 2 ^ 600 * (1 - 128 / 100 / 2 ^ 53) ≤ C := by linarith [hcv'.1]
    have hCv : C * (1 / 2 ^ 600) ≤ 107 / 100 / 2 ^ 1022 := by
      have : C * (1 / 2 ^ 600) ≤ t * (1 + 128 / 100 / 2 ^ 53) := by
        have := mul_le_mul_of_nonneg_right hCl (show (0 : ℝ) ≤ 1 / 2 ^ 600 by positivity)
        have e : t * 2 ^ 600 * (1 + 128 / 100 / 2 ^ 53) * (1 / 2 ^ 600) =
            t * (1 + 128 / 100 / 2 ^ 53) := by field_simp
        linarith
      have : t * (1 + 128 / 100 / 2 ^ 53) ≤ 17 / 16 / 2 ^ 1022 * (1 + 128 / 100 / 2 ^ 53) := by
        gcongr
      have k : (17 : ℝ) / 16 / 2 ^ 1022 * (1 + 128 / 100 / 2 ^ 53) ≤ 107 / 100 / 2 ^ 1022 := by
        norm_num
      linarith
    have hC0 : 0 ≤ C := le_trans (by positivity) hCg
    have hlt : |value c.toBits * value (UInt64.ofNat (423 * 2 ^ 52))| < 2 ^ 1022 := by
      rw [hwv, abs_of_nonneg (by positivity)]
      linarith [show (107 : ℝ) / 100 / 2 ^ 1022 < 2 ^ 1022 by norm_num]
    obtain ⟨hpf, hpe⟩ := F64MulBounds.mul_real_adaptive c.toBits _ hcf hwf hlt
    rw [hwv] at hpe
    have herr : |value (Wasm.IEEE64.mul c.toBits (UInt64.ofNat (423 * 2 ^ 52))) - C * (1 / 2 ^ 600)| ≤
        107 / 100 / 2 ^ 1075 := by
      refine hpe.trans ?_
      rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl]
      have hmax : max |C * (1 / 2 ^ 600)| minNormal64 ≤ 107 / 100 / 2 ^ 1022 := by
        rw [abs_of_nonneg (by positivity), show minNormal64 = 1 / 2 ^ 1022 from rfl]
        exact max_le hCv (by norm_num)
      dsimp only
      split_ifs
      · norm_num
      · calc 1 / 2 ^ 53 * max |C * (1 / 2 ^ 600)| minNormal64 ≤ 1 / 2 ^ 53 * (107 / 100 / 2 ^ 1022) :=
            by gcongr
          _ = 107 / 100 / 2 ^ 1075 := by norm_num
    have herr' := abs_le.mp herr
    have hdiff : |C * (1 / 2 ^ 600) - t| ≤ 128 / 100 / 2 ^ 53 * t := by
      rw [abs_le]; constructor <;> linarith [hcv'.1, hcv'.2]
    have hdiff' := abs_le.mp hdiff
    have hpos : 0 < value (Wasm.IEEE64.mul c.toBits (UInt64.ofNat (423 * 2 ^ 52))) := by
      have : 1 / 2 ^ 1074 ≤ t := le_trans hBmin htB
      have k : (0 : ℝ) < 1 / 2 ^ 1074 * (1 - 128 / 100 / 2 ^ 53) - 107 / 100 / 2 ^ 1075 := by norm_num
      have h1 : t * (1 - 128 / 100 / 2 ^ 53) ≤ C * (1 / 2 ^ 600) := by linarith [hdiff'.1]
      have h2 : 1 / 2 ^ 1074 * (1 - 128 / 100 / 2 ^ 53) ≤ t * (1 - 128 / 100 / 2 ^ 53) :=
        mul_le_mul_of_nonneg_right this (by norm_num)
      have h3 := herr'.1
      set V := value (Wasm.IEEE64.mul c.toBits (UInt64.ofNat (423 * 2 ^ 52)))
      set X := C * (1 / 2 ^ 600)
      set Y := t * (1 - 128 / 100 / 2 ^ 53)
      set Z : ℝ := 1 / 2 ^ 1074 * (1 - 128 / 100 / 2 ^ 53)
      set W : ℝ := 107 / 100 / 2 ^ 1075
      linarith only [h1, h2, h3, k]
    refine ⟨?_, fun _ => hpos, Or.inl hpf⟩
    apply F64RelativeSteps.within_steps_low 1 le_rfl (by norm_num) t (le_trans hB0.le htB) _ hpf
      (F64Exact.sign_of_pos _ hpos)
    rw [abs_lt]
    have k : (128 : ℝ) / 100 / 2 ^ 53 * (17 / 16 / 2 ^ 1022) + 107 / 100 / 2 ^ 1075 <
        (2 * (1 : ℕ) + 1) * (1 / 2 ^ 1074) / 2 := by norm_num
    have k2 : 128 / 100 / 2 ^ 53 * t ≤ 128 / 100 / 2 ^ 53 * (17 / 16 / 2 ^ 1022) := by
      gcongr
    constructor <;> linarith

/-- The middle case: no scaling. -/
theorem case_mid (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hBA : value b.toBits ≤ value a.toBits) (hA : value a.toBits ≤ 2 ^ 499)
    (hBs : 1 / 2 ^ 500 ≤ value b.toBits) :
    Good (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2)) (corr (a * 1.0) (b * 1.0) * 1.0) := by
  unfold Good
  set A := value a.toBits
  set B := value b.toBits
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBs
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hBA
  have hma : mexp a.toBits ≤ 1523 := by
    have := mexp_le' a.toBits 500 (by norm_num) (by
      rw [abs_of_pos hA0, show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_num]
      linarith [show (2 : ℝ) ^ 499 < 2 ^ 500 by norm_num])
    omega
  have hmb : mexp b.toBits ≤ 1523 := by
    have := mexp_le' b.toBits 500 (by norm_num) (by
      rw [abs_of_pos hB0, show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_num]
      linarith [show (2 : ℝ) ^ 499 < 2 ^ 500 by norm_num])
    omega
  rw [cone]
  have k1 : (2 : ℝ) ^ (1023 + 51) / 2 ^ 1074 = 1 := by norm_num
  obtain ⟨ha1f, ha1v⟩ := mul_pow2 a 1023 (by norm_num) (by norm_num) ha (by omega) (by omega)
  obtain ⟨hb1f, hb1v⟩ := mul_pow2 b 1023 (by norm_num) (by norm_num) hb (by omega) (by omega)
  rw [k1, mul_one] at ha1v hb1v
  set a1 := a * Float.ofBits (UInt64.ofNat (1023 * 2 ^ 52))
  set b1 := b * Float.ofBits (UInt64.ofNat (1023 * 2 ^ 52))
  obtain ⟨hcf, hcv⟩ := corr_bound a1 b1 ha1f hb1f (by rw [hb1v]; exact hBs)
    (by rw [ha1v, hb1v]; exact hBA) (by rw [ha1v]; exact hA)
  rw [ha1v, hb1v] at hcv
  set t := Real.sqrt (A ^ 2 + B ^ 2) with htdef
  have htB : B ≤ t := by rw [htdef]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have ht2 : t ≤ 2 ^ 500 := by
    rw [htdef, show (2 ^ 500 : ℝ) = Real.sqrt ((2 ^ 500) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have h1 : A ^ 2 ≤ (2 ^ 499) ^ 2 := by gcongr
    have h2 : B ^ 2 ≤ (2 ^ 499) ^ 2 := by gcongr; linarith
    have : ((2 : ℝ) ^ 499) ^ 2 + (2 ^ 499) ^ 2 ≤ (2 ^ 500) ^ 2 := by norm_num
    linarith
  set c := corr a1 b1
  set C := value c.toBits
  have hcv' := abs_le.mp hcv
  have hmc : mexp c.toBits ≤ 2044 := by
    have hC0 : 0 < C := by
      have : (0 : ℝ) < t * (1 - 128 / 100 / 2 ^ 53) := by
        have : 0 < t := lt_of_lt_of_le hB0 htB
        have : (0 : ℝ) < 1 - 128 / 100 / 2 ^ 53 := by norm_num
        positivity
      linarith [hcv'.1]
    have := mexp_le' c.toBits 502 (by norm_num) (by
      rw [abs_of_pos hC0, show (2 : ℝ) ^ (502 : ℤ) = 2 ^ 502 by norm_num]
      have : C ≤ t * (1 + 128 / 100 / 2 ^ 53) := by linarith [hcv'.2]
      have : t * (1 + 128 / 100 / 2 ^ 53) ≤ 2 ^ 500 * (1 + 128 / 100 / 2 ^ 53) := by gcongr
      linarith [show (2 : ℝ) ^ 500 * (1 + 128 / 100 / 2 ^ 53) < 2 ^ 502 by norm_num])
    omega
  obtain ⟨hpf, hpv⟩ := mul_pow2 c 1023 (by norm_num) (by norm_num) hcf (by omega) (by omega)
  rw [k1, mul_one] at hpv
  have hCpos : 0 < C := by
    have : (0 : ℝ) < t * (1 - 128 / 100 / 2 ^ 53) := by
      have : 0 < t := lt_of_lt_of_le hB0 htB
      have : (0 : ℝ) < 1 - 128 / 100 / 2 ^ 53 := by norm_num
      positivity
    linarith [hcv'.1]
  refine ⟨?_, fun _ => by rw [hpv]; exact hCpos, Or.inl hpf⟩
  apply rel_step _ hpf t (le_trans (by norm_num) (le_trans hBs htB))
  rw [hpv]; exact hcv

/-- `b · 2 ^ 27` is exact, or infinite with `2 ^ 997 ≤ |b|`. -/
theorem prod27 (b : Float) (hb : Finite b.toBits) :
    (Finite (b * Float.ofBits 0x41A0000000000000).toBits ∧
        value (b * Float.ofBits 0x41A0000000000000).toBits = value b.toBits * 2 ^ 27) ∨
      (2 ^ 997 ≤ |value b.toBits| ∧ (b * Float.ofBits 0x41A0000000000000).toBits =
        Wasm.IEEE64.infinity (Wasm.IEEE64.sign b.toBits)) := by
  rw [c27]
  have k : (2 : ℝ) ^ (1050 + 51) / 2 ^ 1074 = 2 ^ 27 := by norm_num
  by_cases he : Wasm.IEEE64.exponent b.toBits = 0
  · have hm : mexp b.toBits = 1 := by unfold mexp; rw [ite_eq_left he]
    obtain ⟨hpf, hpv⟩ := mul_pow2 b 1050 (by norm_num) (by norm_num) hb (by omega) (by omega)
    exact Or.inl ⟨hpf, by rw [hpv, k]⟩
  · have hw : (Float.ofBits (UInt64.ofNat (1050 * 2 ^ 52))).toBits =
        Wasm.IEEE64.encodeFinite false 1050 0 := by
      rw [ofBits_word _ (pow_word 1050 (by norm_num) (by norm_num)).2.2.1]; decide
    have hmul : (b * Float.ofBits (UInt64.ofNat (1050 * 2 ^ 52))).toBits =
        Wasm.IEEE64.mul (Wasm.IEEE64.encodeFinite false 1050 0) b.toBits := by
      rw [F64Bits.toBits_mul, hw, F64NearestScale.mul_comm_finite _ _ hb
        (show Wasm.IEEE64.isFinite (Wasm.IEEE64.encodeFinite false 1050 0) = true by decide)]
    have hye : 1 ≤ Wasm.IEEE64.exponent b.toBits := Nat.one_le_iff_ne_zero.mpr he
    rw [hmul]
    by_cases hov : 0x7FF ≤ Wasm.IEEE64.exponent b.toBits + 1050 - 1023
    · refine Or.inr ⟨?_, F64PowerScale.mul_power_overflow 1050 b.toBits (by norm_num) (by norm_num)
        hb hye (by omega) hov⟩
      have hm : 2020 ≤ mexp b.toBits := by unfold mexp; rw [ite_eq_right he]; omega
      have := (mag_bounds b.toBits).2 (Or.inl (by omega))
      have h2 : (2 : ℝ) ^ (997 : ℤ) ≤ 2 ^ ((mexp b.toBits : ℤ) - 1023) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (997 : ℤ) = 2 ^ 997 := by norm_num
      linarith
    · obtain ⟨hpf, hpv⟩ := F64PowerScale.mul_power_finite 1050 b.toBits (by norm_num) (by norm_num)
        hb hye (by omega) (by omega)
      refine Or.inl ⟨hpf, ?_⟩
      rw [hpv, show (2 : ℝ) ^ (((1050 : ℕ) : ℤ) - 1023) = 2 ^ 27 by norm_num, mul_comm]

/-- Infinity is not below a finite word of clear sign bit. -/
theorem inf_not_le (a : Float) (ha : Finite a.toBits) (hsa : Wasm.IEEE64.sign a.toBits = false)
    (z : Float) (hz : z.toBits = 0x7FF0000000000000) : ¬ z ≤ a := by
  intro hsc
  rw [F64Bits.le_iff, hz] at hsc
  have hma := magnitude_msig a.toBits
  have hla := msig_lt a.toBits
  have hmx := mexp_le a.toBits ha
  have hmag : Wasm.IEEE64.scaledMagnitude a.toBits < 2 ^ 2098 := by
    rw [hma]
    calc msig a.toBits * 2 ^ (mexp a.toBits - 1) < 2 ^ 53 * 2 ^ (mexp a.toBits - 1) :=
          Nat.mul_lt_mul_of_pos_right hla (by positivity)
      _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 2098 := by norm_num
  have hsv : Wasm.IEEE64.scaledValue a.toBits = Wasm.IEEE64.scaledMagnitude a.toBits := by
    simp [Wasm.IEEE64.scaledValue, hsa]
  have hiv : Wasm.IEEE64.scaledValue 0x7FF0000000000000 = 2 ^ 2098 := by decide
  unfold Wasm.IEEE64.le at hsc
  rw [not_nan_of_finite ha, show Wasm.IEEE64.isNaN 0x7FF0000000000000 = false by decide,
    hsv, hiv] at hsc
  simp only [Bool.or_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hsc
  have : 2 ^ 2098 ≤ Wasm.IEEE64.scaledMagnitude a.toBits := by exact_mod_cast hsc
  omega

theorem abs_word (x : Float) (hx : Finite x.toBits) :
    Finite x.abs.toBits ∧ value x.abs.toBits = |value x.toBits| ∧
      Wasm.IEEE64.sign x.abs.toBits = false ∧ x.abs.toBits.toNat < 0x7FF0000000000000 := by
  rw [F64Bits.toBits_abs]
  obtain ⟨he, hf, hs⟩ := F64Sign.fields_abs x.toBits
  have hE := Library.Numerics.Float64.Rounding.ExponentTheorem.finite_ne _ hx
  refine ⟨by unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at *; rw [he]; exact hx,
    F64UpperWord.value_abs _, hs, ?_⟩
  have h1 : (Wasm.IEEE64.abs x.toBits).toNat < 2 ^ 63 := by
    simpa [Wasm.IEEE64.sign] using hs
  have h2 : Wasm.IEEE64.exponent (Wasm.IEEE64.abs x.toBits) < 2047 := by
    rw [he]; have := exponent_lt x.toBits; omega
  unfold Wasm.IEEE64.exponent at h2
  omega

/-- Without the shortcut, `a < 2 ^ 27 b`. -/
theorem not_shortcut (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hsc : ¬ b * Float.ofBits 0x41A0000000000000 ≤ a) :
    value a.toBits < 2 ^ 27 * value b.toBits := by
  set A := value a.toBits
  set B := value b.toBits
  have hAlt : A < 2 ^ 1024 := by
    have := (mag_bounds a.toBits).1
    have h2 : (2 : ℝ) ^ ((mexp a.toBits : ℤ) - 1022) ≤ 2 ^ (1024 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := mexp_le a.toBits ha; omega)
    have : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_num
    have := le_abs_self A
    linarith
  rcases prod27 b hb with ⟨hpf, hpv⟩ | ⟨hbig, -⟩
  · have := (not_congr (float_le_iff _ _ hpf ha)).mp hsc
    rw [hpv] at this; linarith
  · rw [abs_of_nonneg hB0] at hbig
    have : (2 : ℝ) ^ 1024 = 2 ^ 27 * 2 ^ 997 := by norm_num
    nlinarith

/-- The ordered pair `a ≥ b ≥ 0`: the shortcut or `hypotCore`. -/
theorem pair_spec (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hsa : Wasm.IEEE64.sign a.toBits = false) :
    Good (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2))
      (if b * Float.ofBits 0x41A0000000000000 ≤ a then a else hypotCore a b) := by
  by_cases hsc : b * Float.ofBits 0x41A0000000000000 ≤ a
  · rw [ite_eq_left hsc]
    refine ⟨shortcut_spec a b ha hb hB0 hBA hsa hsc, fun ht => ?_, Or.inl ha⟩
    by_contra hA
    push Not at hA
    have hB : value b.toBits = 0 := le_antisymm (hBA.trans hA) hB0
    have hA0 : value a.toBits = 0 := le_antisymm hA (hB0.trans hBA)
    rw [hB, hA0] at ht
    norm_num at ht
  rw [ite_eq_right hsc]
  set A := value a.toBits
  set B := value b.toBits
  have h27 : A < 2 ^ 27 * B := not_shortcut a b ha hb hB0 hsc
  have hBpos : 0 < B := by
    rcases eq_or_lt_of_le hB0 with h | h
    · exfalso; rw [← h] at h27
      have : 0 ≤ A := le_trans hB0 hBA
      linarith
    · exact h
  obtain ⟨hbig, hsmall, hmid⟩ := hypotCore_cases a b
  have hcf : ∀ e : ℕ, 1 ≤ e → e ≤ 2046 → Finite (Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits :=
    fun e h1 h2 => pow_finite e h1 h2
  by_cases hb1 : a > Float.ofBits 0x5F20000000000000
  · rw [hbig hb1]
    have hv : 2 ^ 499 < A := by
      rw [c499, gt_iff_lt, F64UpperWord.float_lt_iff _ _ (hcf 1522 (by norm_num) (by norm_num)) ha,
        pow_value 1522 (by norm_num) (by norm_num)] at hb1
      norm_num at hb1 ⊢; exact hb1
    exact case_big a b ha hb hBpos hBA hv h27
  · have hv : A ≤ 2 ^ 499 := by
      rw [c499, gt_iff_lt, F64UpperWord.float_lt_iff _ _ (hcf 1522 (by norm_num) (by norm_num)) ha,
        pow_value 1522 (by norm_num) (by norm_num)] at hb1
      norm_num at hb1 ⊢; exact hb1
    by_cases hs1 : b < Float.ofBits 0x20B0000000000000
    · rw [hsmall hb1 hs1]
      have hv2 : B < 1 / 2 ^ 500 := by
        rw [cm500, F64UpperWord.float_lt_iff _ _ hb (hcf 523 (by norm_num) (by norm_num)),
          pow_value 523 (by norm_num) (by norm_num)] at hs1
        norm_num at hs1 ⊢; exact hs1
      exact case_small a b ha hb hBpos hBA hv2 h27
    · rw [hmid hb1 hs1]
      have hv2 : 1 / 2 ^ 500 ≤ B := by
        rw [cm500, F64UpperWord.float_lt_iff _ _ hb (hcf 523 (by norm_num) (by norm_num)),
          pow_value 523 (by norm_num) (by norm_num)] at hs1
        norm_num at hs1 ⊢; exact hs1
      exact case_mid a b ha hb hBA hv hv2

theorem inf_not_finite : ¬ Finite (0x7FF0000000000000 : UInt64) := by
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; decide

theorem max_finite : Finite (0x7FEFFFFFFFFFFFFF : UInt64) := by
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; decide

/-- The largest finite double lies within one step of a nonnegative number wherever `+∞` does. -/
theorem within_max (t : ℝ) (ht : 0 ≤ t)
    (h : F64SignedRounding.WithinSteps 1 t 0x7FF0000000000000) :
    F64SignedRounding.WithinSteps 1 t 0x7FEFFFFFFFFFFFFF := by
  have hr := F64SignedRounding.positive_reference_le t
  have href : F64SignedRounding.roundNearestEven t = F64PositiveRounding.roundNearestEven t :=
    ite_eq_left ht
  have hi : (0x7FF0000000000000 : UInt64).toNat = 0x7FF0000000000000 := rfl
  have hm : (0x7FEFFFFFFFFFFFFF : UInt64).toNat = 0x7FEFFFFFFFFFFFFF := rfl
  obtain ⟨-, h2⟩ := h
  rw [href, F64SignedRounding.position_of_lt _ (by rw [hi]; norm_num),
    F64SignedRounding.position_of_lt _ (by omega), abs_le, hi] at h2
  refine F64SignedRounding.within_of_nonneg 1 t ht _ (by rw [hm]; norm_num) ?_ ?_ <;> omega

/-- When `hypotCore a b` overflows, `√(a² + b²) > 2 ^ 1024 - 11 · 2 ^ 968`, so that `a` has
biased exponent 2046 and `b` is normal, and `belowTop a b` decides
`a² + b² < (2 ^ 1024 - 2 ^ 970)²`. -/
theorem core_top (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hsa : Wasm.IEEE64.sign a.toBits = false)
    (hsc : ¬ b * Float.ofBits 0x41A0000000000000 ≤ a)
    (hinf : (hypotCore a b).toBits = 0x7FF0000000000000) :
    (belowTop a b = true ↔
      value a.toBits ^ 2 + value b.toBits ^ 2 < ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2) := by
  have hg := pair_spec a b ha hb hB0 hBA hsa
  rw [ite_eq_right hsc] at hg
  have ht : 2 ^ 1024 - 11 * 2 ^ 968 < Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2) := by
    rcases hg.2.2 with hf | ⟨-, ht⟩
    · rw [hinf] at hf; exact absurd hf inf_not_finite
    · exact ht
  set A := value a.toBits
  set B := value b.toBits
  have h27 : A < 2 ^ 27 * B := not_shortcut a b ha hb hB0 hsc
  have hsq : ((2 : ℝ) ^ 1024 - 11 * 2 ^ 968) ^ 2 < A ^ 2 + B ^ 2 := by
    have h0 : (0 : ℝ) ≤ 2 ^ 1024 - 11 * 2 ^ 968 := by norm_num
    have := pow_lt_pow_left₀ ht h0 (by norm_num : (2 : ℕ) ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hA : 2 ^ 1023 < A := by
    by_contra hA
    push Not at hA
    have hB2 : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hB0 hBA 2
    have hA2 : A ^ 2 ≤ (2 ^ 1023) ^ 2 := pow_le_pow_left₀ (hB0.trans hBA) hA 2
    have : ((2 : ℝ) ^ 1024 - 11 * 2 ^ 968) ^ 2 ≥ 2 * (2 ^ 1023) ^ 2 := by norm_num
    linarith
  have hB : 2 ^ 996 < B := by
    have : (2 : ℝ) ^ 1023 = 2 ^ 27 * 2 ^ 996 := by norm_num
    nlinarith
  have hma : 2046 ≤ mexp a.toBits := by
    have := mexp_ge a.toBits 1023 (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    omega
  have hmb : 2019 ≤ mexp b.toBits := by
    have := mexp_ge b.toBits 996 (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    omega
  have hma' := mexp_le a.toBits ha
  have hea : Wasm.IEEE64.exponent a.toBits = 2046 := by
    unfold mexp at hma hma'; split_ifs at hma hma' <;> omega
  have heb : 1 ≤ Wasm.IEEE64.exponent b.toBits := by
    unfold mexp at hmb; split_ifs at hmb <;> omega
  have hsb : Wasm.IEEE64.sign b.toBits = false := F64Exact.sign_of_pos _ (by linarith)
  exact HypotTop.belowTop_iff a b hea heb hsa hsb

/-- The result `r` of `hypot` against `t = √(x² + y²)`: one step, positive for positive `t`, and
finite where the nearest-even rounding of `t` is finite. -/
def Final (t : ℝ) (r : Float) : Prop :=
  F64SignedRounding.WithinSteps 1 t r.toBits ∧ (0 < t → 0 < value r.toBits) ∧
    (Finite (F64SignedRounding.roundNearestEven t) → Finite r.toBits)

theorem max_bits : (Float.ofBits 0x7FEFFFFFFFFFFFFF).toBits = 0x7FEFFFFFFFFFFFFF := by
  rw [F64Bits.toBits_ofBits]; decide

/-- The body of `hypot` on ordered finite magnitudes `b ≤ a`: the shortcut, `hypotCore a b`, or
the largest finite double where `hypotCore a b` overflows and `belowTop a b` holds. -/
theorem pair_final (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hsa : Wasm.IEEE64.sign a.toBits = false) :
    Final (Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2))
      (if b * Float.ofBits 0x41A0000000000000 ≤ a then a
      else if ((hypotCore a b).toBits == 0x7FF0000000000000 && belowTop a b) = true then
        Float.ofBits 0x7FEFFFFFFFFFFFFF
      else hypotCore a b) := by
  have hg := pair_spec a b ha hb hB0 hBA hsa
  have ht0 := Real.sqrt_nonneg (value a.toBits ^ 2 + value b.toBits ^ 2)
  by_cases hsc : b * Float.ofBits 0x41A0000000000000 ≤ a
  · rw [ite_eq_left hsc] at hg ⊢
    exact ⟨hg.1, hg.2.1, fun _ => ha⟩
  rw [ite_eq_right hsc] at hg ⊢
  obtain ⟨hw, hp, hf⟩ := hg
  rcases hf with hf | ⟨hinf, -⟩
  · have hne : (hypotCore a b).toBits ≠ 0x7FF0000000000000 := fun h => by
      rw [h] at hf; exact absurd hf inf_not_finite
    rw [ite_eq_right (by simp [hne])]
    exact ⟨hw, hp, fun _ => hf⟩
  have hiff := core_top a b ha hb hB0 hBA hsa hsc hinf
  cases hbt : belowTop a b
  · rw [ite_eq_right (by simp)]
    refine ⟨hw, hp, fun hfin => absurd hfin ?_⟩
    have hge : ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2 ≤ value a.toBits ^ 2 + value b.toBits ^ 2 :=
      not_lt.mp fun h => by rw [hiff.mpr h] at hbt; exact absurd hbt (by decide)
    have hT : F64PositiveRounding.overflowThreshold ≤
        Real.sqrt (value a.toBits ^ 2 + value b.toBits ^ 2) :=
      Real.le_sqrt_of_sq_le hge
    rw [F64SignedRounding.roundNearestEven, ite_eq_left ht0,
      F64PositiveRounding.reference_overflow _ hT]
    exact inf_not_finite
  · rw [ite_eq_left (by simp [hinf]), Final, max_bits]
    rw [hinf] at hw
    refine ⟨within_max _ ht0 hw, fun _ => ?_, fun _ => max_finite⟩
    rw [F64PositiveRounding.largest_finite_value]
    norm_num

/-- On finite operands, both tests for infinities and NaNs of `hypot` fail. -/
theorem finite_tests (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits) :
    (x.abs.toBits == 0x7FF0000000000000 || y.abs.toBits == 0x7FF0000000000000) = false ∧
      ¬ (x.abs.toBits > 0x7FF0000000000000 ∨ y.abs.toBits > 0x7FF0000000000000) := by
  obtain ⟨-, -, -, hxl⟩ := abs_word x hx
  obtain ⟨-, -, -, hyl⟩ := abs_word y hy
  constructor
  · rw [Bool.or_eq_false_iff]
    constructor <;> rw [beq_eq_false_iff_ne] <;> intro h
    · rw [h] at hxl; exact absurd hxl (by decide)
    · rw [h] at hyl; exact absurd hyl (by decide)
  · rintro (h | h)
    · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; omega)
    · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; omega)

/-- `hypot` on finite operands: within one step of `√(x² + y²)`, positive where `√(x² + y²)` is,
and finite where its nearest-even rounding is. -/
theorem hypot_good (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits) :
    Final (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) (hypot x y) := by
  obtain ⟨hxf, hxv, hxs, hxl⟩ := abs_word x hx
  obtain ⟨hyf, hyv, hys, hyl⟩ := abs_word y hy
  obtain ⟨t1, t2⟩ := finite_tests x y hx hy
  simp only [hypot, t1, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by simpa [decide_eq_true_eq] using t2)]
  have hord : x.abs.toBits < y.abs.toBits ↔ |value x.toBits| < |value y.toBits| := by
    rw [UInt64.lt_iff_toNat_lt, ← hxv, ← hyv, ← not_le, ← not_le,
      F64PositiveOrder.value_le_iff (by omega) (by omega)]
  by_cases hlt : x.abs.toBits < y.abs.toBits
  · simp only [hlt, ite_true]
    have := pair_final y.abs x.abs hyf hxf (by rw [hxv]; exact abs_nonneg _)
      (by rw [hxv, hyv]; exact (hord.mp hlt).le) hys
    rwa [hxv, hyv, sq_abs, sq_abs, add_comm] at this
  · simp only [hlt, ite_false]
    have := pair_final x.abs y.abs hxf hyf (by rw [hyv]; exact abs_nonneg _)
      (by rw [hxv, hyv]; exact not_lt.mp (fun h => hlt (hord.mpr h))) hxs
    rwa [hxv, hyv, sq_abs, sq_abs] at this

/-- `hypot` on finite operands: within one step of `√(x² + y²)`. -/
theorem hypot_finite (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits) :
    F64SignedRounding.WithinSteps 1 (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2))
      (hypot x y).toBits :=
  (hypot_good x y hx hy).1

/-- No spurious underflow: on finite operands, the result is positive when the nearest-even
rounding of `√(x² + y²)` is nonzero. -/
theorem hypot_pos (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits)
    (h : F64SignedRounding.roundNearestEven (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) ≠ 0) :
    0 < value (hypot x y).toBits := by
  refine (hypot_good x y hx hy).2.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => h ?_)
  rw [← h0, F64SignedRounding.roundNearestEven, ite_eq_left le_rfl]
  exact F64SignedRounding.positive_reference_zero

/-- No spurious overflow: on finite operands, the result is finite when the nearest-even rounding
of `√(x² + y²)` is finite. -/
theorem hypot_finite_result (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits)
    (h : Finite (F64SignedRounding.roundNearestEven
      (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)))) :
    Finite (hypot x y).toBits :=
  (hypot_good x y hx hy).2.2 h

#print axioms hypot_finite
#print axioms hypot_pos
#print axioms hypot_finite_result

theorem infinite_not_finite' (w : UInt64) (h : Wasm.IEEE64.isInfinite w = true) : ¬ Finite w := by
  unfold Wasm.IEEE64.isInfinite at h; unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
  simp at h ⊢; exact h.1

theorem abs_cases (x : Float) :
    (Finite x.toBits ∧ x.abs.toBits.toNat < 0x7FF0000000000000) ∨
      (Wasm.IEEE64.isInfinite x.toBits = true ∧ x.abs.toBits = 0x7FF0000000000000) ∨
      (Wasm.IEEE64.isNaN x.toBits = true ∧ x.abs.toBits = 0x7FF8000000000000) := by
  by_cases hf : Finite x.toBits
  · exact Or.inl ⟨hf, (abs_word x hf).2.2.2⟩
  have h7 : Wasm.IEEE64.exponent x.toBits = 2047 := by
    by_contra h; apply hf; unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; simpa using h
  rw [F64Bits.toBits_abs]
  by_cases hfr : Wasm.IEEE64.fraction x.toBits = 0
  · refine Or.inr (Or.inl ⟨by unfold Wasm.IEEE64.isInfinite; simp [h7, hfr], ?_⟩)
    unfold Wasm.IEEE64.abs; rw [h7, hfr]; decide
  · have hn : Wasm.IEEE64.isNaN x.toBits = true := by unfold Wasm.IEEE64.isNaN; simp [h7, hfr]
    refine Or.inr (Or.inr ⟨hn, ?_⟩)
    have hc := F64Bits.toBits_canonical x
    rw [ite_eq_left hn] at hc
    rw [← hc]; decide

theorem hypot_spec (x y : Float) : Spec.Hypot x y (hypot x y) := by
  have hinfb : (Float.ofBits 0x7FF0000000000000).toBits = 0x7FF0000000000000 := by
    rw [F64Bits.toBits_ofBits]; decide
  have hnanb : (Float.ofBits 0x7FF8000000000000).toBits = Wasm.IEEE64.canonicalNaN := by
    rw [F64Bits.toBits_ofBits]; decide
  have cx := abs_cases x
  have cy := abs_cases y
  -- the two tests of `hypot` on the words of `|x|` and `|y|`
  have test1 : (x.abs.toBits == 0x7FF0000000000000 || y.abs.toBits == 0x7FF0000000000000) = true ↔
      (Wasm.IEEE64.isInfinite x.toBits = true ∨ Wasm.IEEE64.isInfinite y.toBits = true) := by
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro (h | h)
      · rcases cx with ⟨_, hl⟩ | ⟨hi, _⟩ | ⟨_, hn⟩
        · rw [h] at hl; exact absurd hl (by decide)
        · exact Or.inl hi
        · rw [h] at hn; exact absurd hn (by decide)
      · rcases cy with ⟨_, hl⟩ | ⟨hi, _⟩ | ⟨_, hn⟩
        · rw [h] at hl; exact absurd hl (by decide)
        · exact Or.inr hi
        · rw [h] at hn; exact absurd hn (by decide)
    · rintro (h | h)
      · rcases cx with ⟨hf, _⟩ | ⟨_, he⟩ | ⟨hn, _⟩
        · exact absurd hf (infinite_not_finite' _ h)
        · exact Or.inl he
        · exact absurd h (by unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite at *; simp at hn ⊢; omega)
      · rcases cy with ⟨hf, _⟩ | ⟨_, he⟩ | ⟨hn, _⟩
        · exact absurd hf (infinite_not_finite' _ h)
        · exact Or.inr he
        · exact absurd h (by unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite at *; simp at hn ⊢; omega)
  have test2 : Wasm.IEEE64.isInfinite x.toBits = false → Wasm.IEEE64.isInfinite y.toBits = false →
      ((x.abs.toBits > 0x7FF0000000000000 ∨ y.abs.toBits > 0x7FF0000000000000) ↔
        (Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isNaN y.toBits = true)) := by
    intro hix hiy
    constructor
    · rintro (h | h)
      · rcases cx with ⟨_, hl⟩ | ⟨hi, _⟩ | ⟨hn, _⟩
        · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; omega)
        · rw [hix] at hi; exact absurd hi (by decide)
        · exact Or.inl hn
      · rcases cy with ⟨_, hl⟩ | ⟨hi, _⟩ | ⟨hn, _⟩
        · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; omega)
        · rw [hiy] at hi; exact absurd hi (by decide)
        · exact Or.inr hn
    · rintro (h | h)
      · rcases cx with ⟨hf, _⟩ | ⟨hi, _⟩ | ⟨_, he⟩
        · exact absurd h (by rw [not_nan_of_finite hf]; decide)
        · rw [hix] at hi; exact absurd hi (by decide)
        · left; rw [he]; decide
      · rcases cy with ⟨hf, _⟩ | ⟨hi, _⟩ | ⟨_, he⟩
        · exact absurd h (by rw [not_nan_of_finite hf]; decide)
        · rw [hiy] at hi; exact absurd hi (by decide)
        · right; rw [he]; decide
  have hinf : (Wasm.IEEE64.isInfinite x.toBits = true ∨ Wasm.IEEE64.isInfinite y.toBits = true) →
      (hypot x y).toBits = 0x7FF0000000000000 := by
    intro h
    simp only [hypot, test1.mpr h, ite_true]
    exact hinfb
  have hnan : Wasm.IEEE64.isInfinite x.toBits = false → Wasm.IEEE64.isInfinite y.toBits = false →
      (Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isNaN y.toBits = true) →
      (hypot x y).toBits = Wasm.IEEE64.canonicalNaN := by
    intro hix hiy hn
    have t1 : (x.abs.toBits == 0x7FF0000000000000 || y.abs.toBits == 0x7FF0000000000000) = false := by
      have := mt test1.mp (by rintro (h | h) <;> simp_all)
      simpa using this
    simp only [hypot, t1, Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by simpa using (test2 hix hiy).mpr hn)]
    exact hnanb
  -- a zero operand: the shortcut returns the other magnitude
  have hzero : ∀ u v : Float, Finite u.toBits → Finite v.toBits → value v.toBits = 0 →
      v.abs.toBits = 0 ∧ (v.abs * Float.ofBits 0x41A0000000000000 ≤ u.abs) := by
    intro u v hu hv hv0
    obtain ⟨hvf, hvv, -, -⟩ := abs_word v hv
    obtain ⟨huf, huv, -, -⟩ := abs_word u hu
    have hm : Wasm.IEEE64.scaledMagnitude v.toBits = 0 :=
      (Library.Numerics.Float64.Rounding.RoundingWords.magnitude_zero_iff _).mpr hv0
    refine ⟨?_, ?_⟩
    · rw [F64Bits.toBits_abs]
      have := F64Convert.zero_encoding v.toBits hm
      rw [this]; cases Wasm.IEEE64.sign v.toBits <;> decide
    · rcases prod27 v.abs hvf with ⟨hpf, hpv⟩ | ⟨hb, -⟩
      · rw [float_le_iff _ _ hpf huf, hpv, hvv, hv0, abs_zero, zero_mul, huv]
        exact abs_nonneg _
      · rw [hvv, hv0, abs_zero, abs_zero] at hb; exact absurd hb (by norm_num)
  refine ⟨hypot_finite x y, hypot_pos x y, hypot_finite_result x y, hinf, hnan,
    fun hfy hy0 => ?_, fun hfx hx0 => ?_⟩
  · rcases cx with ⟨hfx, _⟩ | ⟨hi, he⟩ | ⟨hn, he⟩
    · obtain ⟨hyz, hle⟩ := hzero x y hfx hfy hy0
      have t1 : (x.abs.toBits == 0x7FF0000000000000 || y.abs.toBits == 0x7FF0000000000000) = false := by
        have := mt test1.mp (by
          rintro (h | h)
          · exact infinite_not_finite' _ h hfx
          · exact infinite_not_finite' _ h hfy)
        simpa using this
      have t2 : ¬ (x.abs.toBits > 0x7FF0000000000000 ∨ y.abs.toBits > 0x7FF0000000000000) := by
        rintro (h | h)
        · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; have := (abs_word x hfx).2.2.2; omega)
        · rw [hyz] at h; exact absurd h (by decide)
      simp only [hypot, t1, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by simpa using t2)]
      have hnl : ¬ x.abs.toBits < y.abs.toBits := by rw [hyz]; exact UInt64.not_lt_zero
      simp only [hnl, ite_false, hle, ite_true]
      exact F64Bits.toBits_abs x
    · rw [hinf (Or.inl hi), (F64Bits.toBits_abs x).symm.trans he]
    · have hiy : Wasm.IEEE64.isInfinite y.toBits = false := by
        simpa using fun h => infinite_not_finite' _ h hfy
      have hix : Wasm.IEEE64.isInfinite x.toBits = false := by
        unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite at *; simp at hn ⊢; omega
      rw [hnan hix hiy (Or.inl hn), (F64Bits.toBits_abs x).symm.trans he]; rfl
  · rcases cy with ⟨hfy, hyl⟩ | ⟨hi, he⟩ | ⟨hn, he⟩
    · obtain ⟨hxz, hle⟩ := hzero y x hfy hfx hx0
      have t1 : (x.abs.toBits == 0x7FF0000000000000 || y.abs.toBits == 0x7FF0000000000000) = false := by
        have := mt test1.mp (by
          rintro (h | h)
          · exact infinite_not_finite' _ h hfx
          · exact infinite_not_finite' _ h hfy)
        simpa using this
      have t2 : ¬ (x.abs.toBits > 0x7FF0000000000000 ∨ y.abs.toBits > 0x7FF0000000000000) := by
        rintro (h | h)
        · rw [hxz] at h; exact absurd h (by decide)
        · exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp; omega)
      simp only [hypot, t1, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by simpa using t2)]
      by_cases hl : x.abs.toBits < y.abs.toBits
      · simp only [hl, ite_true, hle]
        exact F64Bits.toBits_abs y
      · have hy0 : y.abs.toBits = 0 := by
          rw [hxz] at hl
          apply UInt64.toNat_inj.mp
          have := UInt64.lt_iff_toNat_lt.not.mp hl
          simp at this ⊢; omega
        have hle' := (hzero x y hfx hfy (by
          have hv := (abs_word y hfy).2.1
          rw [hy0] at hv
          have : value (0 : UInt64) = 0 := by
            simp [CodeLib.IEEE64.value, Wasm.IEEE64.scaledValue, Wasm.IEEE64.scaledMagnitude,
              Wasm.IEEE64.sign, Wasm.IEEE64.exponent, Wasm.IEEE64.fraction]
          rw [this] at hv
          exact abs_eq_zero.mp hv.symm)).2
        simp only [hl, ite_false, hle', ite_true]
        rw [hxz, ← hy0, F64Bits.toBits_abs]
    · rw [hinf (Or.inr hi), (F64Bits.toBits_abs y).symm.trans he]
    · have hix : Wasm.IEEE64.isInfinite x.toBits = false := by
        simpa using fun h => infinite_not_finite' _ h hfx
      have hiy : Wasm.IEEE64.isInfinite y.toBits = false := by
        unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite at *; simp at hn ⊢; omega
      rw [hnan hix hiy (Or.inr hn), (F64Bits.toBits_abs y).symm.trans he]; rfl

#print axioms hypot_spec

/-- `|-y| = |y|` on `Float`s: the negation changes only the sign, and a NaN is the canonical
one. -/
theorem abs_neg_eq (y : Float) : (-y).abs = y.abs := by
  rw [← F64Bits.ofBits_toBits (-y).abs, ← F64Bits.ofBits_toBits y.abs]
  congr 1
  rw [F64Bits.toBits_abs, F64Bits.toBits_abs, F64Bits.toBits_neg, F64Sign.sub_negZero]
  by_cases hn : Wasm.IEEE64.isNaN y.toBits = true
  · have hc := F64Bits.toBits_canonical y
    rw [ite_eq_left hn] at hc
    rw [ite_eq_left hn, ← hc]
  · rw [ite_eq_right hn]
    obtain ⟨he, hf, -⟩ := F64Sign.fields_negate y.toBits
    simp only [Wasm.IEEE64.abs, he, hf]

/-- C17 F.10.4.3: `hypot x (-y)` equals `hypot x y`. -/
theorem hypot_neg (x y : Float) : hypot x (-y) = hypot x y := by
  simp only [hypot, abs_neg_eq]

/-- C17 F.10.4.3: `hypot y x` equals `hypot x y`. -/
theorem hypot_comm (x y : Float) : hypot y x = hypot x y := by
  simp only [hypot]
  generalize x.abs = ax
  generalize y.abs = ay
  rw [Bool.or_comm (ay.toBits == _), Bool.or_comm (decide (ay.toBits > _))]
  by_cases h1 : ax.toBits < ay.toBits
  · have h2 : ¬ ay.toBits < ax.toBits := by
      rw [UInt64.lt_iff_toNat_lt] at h1 ⊢; omega
    simp only [h1, h2, ite_true, ite_false]
  · by_cases h2 : ay.toBits < ax.toBits
    · simp only [h1, h2, ite_true, ite_false]
    · have he : ax = ay := by
        rw [← F64Bits.ofBits_toBits ax, ← F64Bits.ofBits_toBits ay]
        congr 1
        rw [UInt64.lt_iff_toNat_lt] at h1 h2
        exact UInt64.toNat_inj.mp (by omega)
      subst he
      rfl

#print axioms hypot_neg
#print axioms hypot_comm

end Library.Numerics.Float64.Hypot.HypotTheorem
