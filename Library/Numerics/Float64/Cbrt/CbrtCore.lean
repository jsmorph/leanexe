module

public import Library.Numerics.Float64.Cbrt.Program
public import Library.Numerics.Float64.Cbrt.Spec
public import Library.Numerics.Float64.Hypot.HypotScale
public import Library.Numerics.Float64.Rounding.ExponentTheorem
public import Library.Numerics.Float64.Pow.PowTheoremPos
public import LeanExe.ProofKit.F64Compose
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
The cube root of `m` in `[1, 8)` corrected by one Newton step.  `pow(m, τ)` for `τ = 1/3 - δ`,
`δ = 2 ^ -54 / 3`, lies within one step of `m ^ τ`, which lies in `[1, 2)` and within `14 δ` of
`Y = m ^ (1/3)`, so `y` lies within `2 ^ -50` of `Y` (`approx_y`).  The residual `R = y³ - m`, below
`2 ^ -46`, is computed within `2 ^ -95` by two fused multiply-adds, and the Newton step
`y - R / (3 y²)` lies within `(y - Y)² (2 y + Y) / (3 y²)` of `Y`, so `y - c` for the computed
correction `c` lies within `2 ^ -90` of `Y` (`core_cbrt`).  The roundings use the helpers of
`HypotCore`.
-/

namespace Library.Numerics.Float64.Cbrt.CbrtCore

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx Library.Numerics.Arithmetic
  Library.Numerics.Float64 Library.Numerics.Float64.Hypot.HypotCore

set_option exponentiation.threshold 4096

/-- The word of `1/3` rounded down. -/
theorem third_value : value (Float.ofBits 0x3FD5555555555555).toBits = 6004799503160661 / 2 ^ 54 := by
  rw [Library.Numerics.Float64.Hypot.HypotScale.ofBits_word _ (by decide), ← PolyBound.ratOfWord_cast,
    show PolyBound.ratOfWord 0x3FD5555555555555 = 6004799503160661 / 2 ^ 54 by decide +kernel]
  norm_num

theorem third_finite : Finite (Float.ofBits 0x3FD5555555555555).toBits := by
  rw [Library.Numerics.Float64.Hypot.HypotScale.ofBits_word _ (by decide)]
  show Wasm.IEEE64.isFinite 0x3FD5555555555555 = true
  decide

/-- `m ^ (1/3)` lies in `[1, 2)` for `m` in `[1, 8)`, and its cube is `m`. -/
theorem cube_root (M : ℝ) (h1 : 1 ≤ M) (h8 : M < 8) :
    1 ≤ M ^ ((1 : ℝ) / 3) ∧ M ^ ((1 : ℝ) / 3) < 2 ∧ (M ^ ((1 : ℝ) / 3)) ^ 3 = M := by
  have hM0 : 0 ≤ M := by linarith
  have h3 : (M ^ ((1 : ℝ) / 3)) ^ 3 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
  refine ⟨Real.one_le_rpow h1 (by norm_num), ?_, h3⟩
  have h82 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [← h82]
  exact Real.rpow_lt_rpow hM0 h8 (by norm_num)

/-- `m ^ τ` for `τ = 1/3 - δ` lies in `[1, 2)` and within `14 δ` of `m ^ (1/3)`. -/
theorem tau_root (M : ℝ) (h1 : 1 ≤ M) (h8 : M < 8) :
    1 ≤ M ^ ((6004799503160661 : ℝ) / 2 ^ 54) ∧ M ^ ((6004799503160661 : ℝ) / 2 ^ 54) < 2 ∧
      |M ^ ((6004799503160661 : ℝ) / 2 ^ 54) - M ^ ((1 : ℝ) / 3)| ≤ 14 / (3 * 2 ^ 54) := by
  have hM0 : 0 ≤ M := by linarith
  set τ : ℝ := 6004799503160661 / 2 ^ 54
  set δ : ℝ := 1 / (3 * 2 ^ 54)
  have hτδ : (1 : ℝ) / 3 = τ + δ := by norm_num
  have hτ0 : 0 ≤ τ := by norm_num
  obtain ⟨y1, y2, -⟩ := cube_root M h1 h8
  have hP1 : 1 ≤ M ^ τ := Real.one_le_rpow h1 hτ0
  have hP2 : M ^ τ ≤ M ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hδ : M ^ δ ≤ 1 + δ * (M - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := M - 1) (by linarith) (p := δ) (by norm_num)
      (by norm_num)
    simpa using this
  have hδ1 : 1 ≤ M ^ δ := Real.one_le_rpow h1 (by norm_num)
  have hY : M ^ ((1 : ℝ) / 3) = M ^ τ * M ^ δ := by
    rw [hτδ, Real.rpow_add (by linarith)]
  refine ⟨hP1, lt_of_le_of_lt hP2 y2, ?_⟩
  rw [hY, abs_sub_comm, abs_of_nonneg (by nlinarith)]
  have hPlt : M ^ τ < 2 := lt_of_le_of_lt hP2 y2
  have : M ^ τ * M ^ δ - M ^ τ ≤ 2 * (δ * 7) := by
    have h1' : M ^ δ - 1 ≤ δ * 7 := by nlinarith [show (0 : ℝ) ≤ δ by norm_num]
    nlinarith [show (0 : ℝ) ≤ δ * 7 by norm_num]
  have k : 2 * (δ * 7) = 14 / (3 * 2 ^ 54) := by norm_num
  exact this.trans k.le

/-- `pow(m, τ)` lies within `2 ^ -50` of `m ^ (1/3)`. -/
theorem approx_y (m : Float) (hm : Finite m.toBits) (h1 : 1 ≤ value m.toBits) (h8 : value m.toBits < 8) :
    Finite (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits ∧
      |value (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits - value m.toBits ^ ((1 : ℝ) / 3)| ≤
        1 / 2 ^ 50 := by
  have hw := Pow.PowTheoremPos.pow_pos_within m _ hm (by linarith) third_finite
  rw [third_value] at hw
  obtain ⟨t1, t2, t3⟩ := tau_root _ h1 h8
  have he := (F64Compose.error_of_within _ _ hw 1023 (by norm_num) (by norm_num)
    (by rw [show (2 : ℝ) ^ (1023 + 51) / 2 ^ 1074 = 1 by norm_num]; exact t1)
    (by rw [show 2 * ((2 : ℝ) ^ (1023 + 51) / 2 ^ 1074) = 2 by norm_num]; exact t2)).1
  have hfin : Finite (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits := by
    have := hw.1
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
    have hlt : (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits.toNat % 2 ^ 63 <
        0x7FF0000000000000 := by
      rcases lt_or_eq_of_le this with h | h
      · exact h
      · exfalso
        have hv : |value (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits| = 2 ^ 1024 := by
          have hw2 := (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits.toNat_lt
          have : Wasm.IEEE64.scaledMagnitude (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits =
              2 ^ 52 * 2 ^ 2046 := by
            unfold Wasm.IEEE64.scaledMagnitude Wasm.IEEE64.exponent Wasm.IEEE64.fraction
            rw [show (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits.toNat / 2 ^ 52 % 2 ^ 11 = 2047
              by omega, show (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits.toNat % 2 ^ 52 = 0
              by omega]
            norm_num
          rw [Library.Numerics.Float64.Rounding.ExponentTheorem.abs_value, this]; norm_num
        have := abs_sub_abs_le_abs_sub (value (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits)
          (value m.toBits ^ ((6004799503160661 : ℝ) / 2 ^ 54))
        rw [hv, abs_of_nonneg (by linarith)] at this
        norm_num at he this; linarith
    unfold Wasm.IEEE64.exponent
    simp only [bne_iff_ne, ne_eq]
    omega
  refine ⟨hfin, ?_⟩
  have k : 5 / 2 * ((2 : ℝ) ^ (1023 - 1) / 2 ^ 1074) + 14 / (3 * 2 ^ 54) ≤ 1 / 2 ^ 50 := by norm_num
  calc |value (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits - value m.toBits ^ ((1 : ℝ) / 3)|
      ≤ |value (Pow.pow m (Float.ofBits 0x3FD5555555555555)).toBits -
            value m.toBits ^ ((6004799503160661 : ℝ) / 2 ^ 54)| +
          |value m.toBits ^ ((6004799503160661 : ℝ) / 2 ^ 54) - value m.toBits ^ ((1 : ℝ) / 3)| :=
        abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ 50 := by linarith

theorem three_value : value (3.0 : Float).toBits = 3 := by
  rw [show (3.0 : Float).toBits = 0x4008000000000000 by decide, ← PolyBound.ratOfWord_cast,
    show PolyBound.ratOfWord 0x4008000000000000 = 3 by decide +kernel]
  norm_num

set_option maxHeartbeats 2000000 in
/-- The real side of the Newton step: from the rounding errors of each operation, the correction
`C` and the corrected `y0 - C`.  `y0` approximates `Y` with `Y³ = M`; `P`, `E2`, `F`, `G`, `Res`,
`T3`, and `C` are the values of `y y`, `fma(y, y, -p)`, `fma(y, p, -m)`, `y e2`, `f + g`, `3 p`,
and `res / t3`. -/
theorem newton_real (M Y y0 P E2 F G Res T3 C : ℝ) (hY1 : 1 ≤ Y) (hY2 : Y < 2) (hY3 : Y ^ 3 = M)
    (hy : |y0 - Y| ≤ 1 / 2 ^ 50)
    (hp : |P - y0 * y0| ≤ 5 / 2 ^ 53 + 1 / 2 ^ 1075)
    (he2 : |E2 - (y0 * y0 + -P)| ≤ 6 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075)
    (hf : |F - (y0 * P + -M)| ≤ 1 / 2 ^ 45 / 2 ^ 53 + 1 / 2 ^ 1075)
    (hg : |G - y0 * E2| ≤ 19 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075)
    (hres : |Res - (F + G)| ≤ 1 / 2 ^ 44 / 2 ^ 53)
    (ht3 : |T3 - 3 * P| ≤ 16 / 2 ^ 53 + 1 / 2 ^ 1075)
    (hc : |C - Res / T3| ≤ 1 / 2 ^ 42 / 2 ^ 53 + 1 / 2 ^ 1075) :
    |C| ≤ 1 / 2 ^ 43 ∧ |y0 - C - Y| ≤ 1 / 2 ^ 90 := by
  have hyv' := abs_le.mp hy
  have hy1 : 1 / 2 ≤ y0 := by linarith only [hyv'.1, hY1]
  have hy2 : y0 ≤ 2 + 1 / 2 ^ 50 := by linarith only [hyv'.2, hY2]
  have hy0 : (0 : ℝ) < y0 := by linarith only [hy1]
  have hy3' : |y0| ≤ 3 := by rw [abs_of_pos hy0]; linarith only [hy2]
  have hp' := abs_le.mp hp
  have he2' := abs_le.mp he2
  have hf' := abs_le.mp hf
  have hg' := abs_le.mp hg
  have hres' := abs_le.mp hres
  have ht3' := abs_le.mp ht3
  have hR : |y0 ^ 3 - M| ≤ 1 / 2 ^ 46 := by
    rw [← hY3, show y0 ^ 3 - Y ^ 3 = (y0 - Y) * (y0 ^ 2 + y0 * Y + Y ^ 2) by ring, abs_mul]
    have hq : |y0 ^ 2 + y0 * Y + Y ^ 2| ≤ 13 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith only [hy1, hy2, hY1, hY2]
    calc |y0 - Y| * |y0 ^ 2 + y0 * Y + Y ^ 2| ≤ 1 / 2 ^ 50 * 13 :=
          mul_le_mul hy hq (abs_nonneg _) (by positivity)
      _ ≤ 1 / 2 ^ 46 := by norm_num
  have hR' := abs_le.mp hR
  have hy3e : |y0 * (E2 - (y0 * y0 + -P))| ≤ 3 * (6 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075) := by
    rw [abs_mul]; exact mul_le_mul hy3' he2 (abs_nonneg _) (by norm_num)
  have hy3e' := abs_le.mp hy3e
  have hE2 : |E2| ≤ 6 / 2 ^ 53 + 6 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075 := by
    rw [abs_le]; constructor <;> linarith only [he2'.1, he2'.2, hp'.1, hp'.2]
  -- the residual
  have e1 : y0 ^ 3 - M = (y0 * P + -M) + y0 * (y0 * y0 + -P) := by ring
  have e2 : y0 * (y0 * y0 + -P) = y0 * E2 - y0 * (E2 - (y0 * y0 + -P)) := by ring
  have hRR : |Res - (y0 ^ 3 - M)| ≤ 1 / 2 ^ 95 := by
    rw [e1, e2, abs_le]
    constructor <;> linarith only [hres'.1, hres'.2, hf'.1, hf'.2, hg'.1, hg'.2, hy3e'.1, hy3e'.2]
  have hRR' := abs_le.mp hRR
  have hRes : |Res| ≤ 1 / 2 ^ 45 := by
    rw [abs_le]; constructor <;> linarith only [hRR'.1, hRR'.2, hR'.1, hR'.2]
  have hyy : 1 / 4 ≤ y0 * y0 := by nlinarith only [hy1]
  have hT3lo : 2 / 3 ≤ T3 := by linarith only [ht3'.1, hp'.1, hyy]
  have hy3 : 3 / 4 ≤ 3 * y0 ^ 2 := by nlinarith only [hy1]
  have hq : |Res / T3| ≤ 3 / 2 / 2 ^ 45 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < T3 by linarith only [hT3lo]),
      div_le_iff₀ (show (0 : ℝ) < T3 by linarith only [hT3lo])]
    linarith only [hRes, hT3lo]
  constructor
  · have hq' := abs_le.mp hq
    have hc' := abs_le.mp hc
    rw [abs_le]; constructor <;> linarith only [hq'.1, hq'.2, hc'.1, hc'.2]
  have hid : y0 - C - Y = (y0 - Y) ^ 2 * (2 * y0 + Y) / (3 * y0 ^ 2) +
      ((y0 ^ 3 - M) - Res) / (3 * y0 ^ 2) + Res * (T3 - 3 * y0 ^ 2) / (3 * y0 ^ 2 * T3) +
      (Res / T3 - C) := by
    have : y0 ≠ 0 := ne_of_gt hy0
    have : T3 ≠ 0 := by intro h; rw [h] at hT3lo; norm_num at hT3lo
    rw [← hY3]; field_simp; ring
  rw [hid]
  have t1 : |(y0 - Y) ^ 2 * (2 * y0 + Y) / (3 * y0 ^ 2)| ≤ 1 / 2 ^ 92 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * y0 ^ 2),
      div_le_iff₀ (by positivity)]
    have h1' : |(y0 - Y) ^ 2| ≤ 1 / 2 ^ 100 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |y0 - Y| ^ 2 ≤ (1 / 2 ^ 50) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
        _ = 1 / 2 ^ 100 := by norm_num
    have h2' : |2 * y0 + Y| ≤ 7 := by
      rw [abs_of_pos (by linarith only [hy0, hY1])]; linarith only [hy2, hY2]
    calc |(y0 - Y) ^ 2| * |2 * y0 + Y| ≤ 1 / 2 ^ 100 * 7 :=
          mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
      _ ≤ 1 / 2 ^ 92 * (3 / 4) := by norm_num
      _ ≤ 1 / 2 ^ 92 * (3 * y0 ^ 2) := by gcongr
  have t2 : |((y0 ^ 3 - M) - Res) / (3 * y0 ^ 2)| ≤ 2 / 2 ^ 95 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * y0 ^ 2), div_le_iff₀ (by positivity),
      abs_sub_comm]
    calc |Res - (y0 ^ 3 - M)| ≤ 1 / 2 ^ 95 := hRR
      _ ≤ 2 / 2 ^ 95 * (3 / 4) := by norm_num
      _ ≤ 2 / 2 ^ 95 * (3 * y0 ^ 2) := by gcongr
  have t3 : |Res * (T3 - 3 * y0 ^ 2) / (3 * y0 ^ 2 * T3)| ≤ 1 / 2 ^ 92 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * y0 ^ 2 * T3),
      div_le_iff₀ (by positivity)]
    have hsq : y0 ^ 2 = y0 * y0 := by ring
    have k1 : |T3 - 3 * y0 ^ 2| ≤ 16 / 2 ^ 53 + 1 / 2 ^ 1075 + 15 / 2 ^ 53 + 3 / 2 ^ 1075 := by
      rw [hsq, abs_le]; constructor <;> linarith only [ht3'.1, ht3'.2, hp'.1, hp'.2]
    have k2 : |Res| * |T3 - 3 * y0 ^ 2| ≤ 1 / 2 ^ 45 * (16 / 2 ^ 53 + 1 / 2 ^ 1075 +
        15 / 2 ^ 53 + 3 / 2 ^ 1075) := mul_le_mul hRes k1 (abs_nonneg _) (by positivity)
    have k3 : 3 / 4 * (2 / 3) ≤ 3 * y0 ^ 2 * T3 := mul_le_mul hy3 hT3lo (by norm_num) (by positivity)
    have k4 : 1 / 2 ^ 45 * (16 / 2 ^ 53 + 1 / 2 ^ 1075 + 15 / 2 ^ 53 + 3 / 2 ^ 1075) ≤
        1 / 2 ^ 92 * (3 / 4 * (2 / 3)) := by norm_num
    have k5 : 1 / 2 ^ 92 * (3 / 4 * (2 / 3)) ≤ 1 / 2 ^ 92 * (3 * y0 ^ 2 * T3) :=
      mul_le_mul_of_nonneg_left k3 (by positivity)
    linarith only [k2, k4, k5]
  have t4 : |Res / T3 - C| ≤ 1 / 2 ^ 42 / 2 ^ 53 + 1 / 2 ^ 1075 := by
    rw [abs_sub_comm]; exact hc
  calc _ ≤ |(y0 - Y) ^ 2 * (2 * y0 + Y) / (3 * y0 ^ 2)| + |((y0 ^ 3 - M) - Res) / (3 * y0 ^ 2)| +
        |Res * (T3 - 3 * y0 ^ 2) / (3 * y0 ^ 2 * T3)| + |Res / T3 - C| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
    _ ≤ 1 / 2 ^ 90 := by
        have k : (1 : ℝ) / 2 ^ 92 + 2 / 2 ^ 95 + 1 / 2 ^ 92 + (1 / 2 ^ 42 / 2 ^ 53 + 1 / 2 ^ 1075) ≤
          1 / 2 ^ 90 := by norm_num
        linarith only [t1, t2, t3, t4, k]

set_option maxHeartbeats 2000000 in
/-- The corrected cube root of `m` in `[1, 8)`: `y` within `2 ^ -50` of `Y = m ^ (1/3)`, the
correction `c` below `2 ^ -43`, and `y - c` within `2 ^ -90` of `Y`. -/
theorem core_cbrt (m : Float) (hm : Finite m.toBits) (h1 : 1 ≤ value m.toBits)
    (h8 : value m.toBits < 8) :
    Finite (cbrtCoreWith Pow.powLogTable Exp.expTable m).1.toBits ∧
      Finite (cbrtCoreWith Pow.powLogTable Exp.expTable m).2.toBits ∧
      |value (cbrtCoreWith Pow.powLogTable Exp.expTable m).1.toBits -
        value m.toBits ^ ((1 : ℝ) / 3)| ≤ 1 / 2 ^ 50 ∧
      |value (cbrtCoreWith Pow.powLogTable Exp.expTable m).2.toBits| ≤ 1 / 2 ^ 43 ∧
      |value (cbrtCoreWith Pow.powLogTable Exp.expTable m).1.toBits -
          value (cbrtCoreWith Pow.powLogTable Exp.expTable m).2.toBits -
          value m.toBits ^ ((1 : ℝ) / 3)| ≤ 1 / 2 ^ 90 := by
  obtain ⟨hyf, hyv⟩ := approx_y m hm h1 h8
  obtain ⟨Y1, Y2, Y3⟩ := cube_root _ h1 h8
  have hdef : cbrtCoreWith Pow.powLogTable Exp.expTable m =
      (Pow.pow m (Float.ofBits 0x3FD5555555555555),
        (Fma.fma (Pow.pow m (Float.ofBits 0x3FD5555555555555))
            (Pow.pow m (Float.ofBits 0x3FD5555555555555) * Pow.pow m (Float.ofBits 0x3FD5555555555555))
            (-m) +
          Pow.pow m (Float.ofBits 0x3FD5555555555555) *
            Fma.fma (Pow.pow m (Float.ofBits 0x3FD5555555555555))
              (Pow.pow m (Float.ofBits 0x3FD5555555555555))
              (-(Pow.pow m (Float.ofBits 0x3FD5555555555555) *
                Pow.pow m (Float.ofBits 0x3FD5555555555555)))) /
          (3.0 * (Pow.pow m (Float.ofBits 0x3FD5555555555555) *
            Pow.pow m (Float.ofBits 0x3FD5555555555555)))) := rfl
  rw [hdef]
  clear hdef
  generalize Pow.pow m (Float.ofBits 0x3FD5555555555555) = y at hyf hyv ⊢
  have hyv' := abs_le.mp hyv
  have hy1 : 1 / 2 ≤ value y.toBits := by linarith only [hyv'.1, Y1]
  have hy2 : value y.toBits ≤ 2 + 1 / 2 ^ 50 := by linarith only [hyv'.2, Y2]
  have hy0 : (0 : ℝ) < value y.toBits := by linarith only [hy1]
  have hy3' : |value y.toBits| ≤ 3 := by rw [abs_of_pos hy0]; linarith only [hy2]
  obtain ⟨hpf, hp⟩ := rmul y y hyf hyf 5 (by rw [abs_mul_self]; nlinarith only [hy1, hy2])
    (by norm_num)
  have hp' := abs_le.mp hp
  obtain ⟨hnpf, hnp⟩ := rneg (y * y) hpf
  obtain ⟨he2f, he2⟩ := rfmaB y y (-(y * y)) hyf hyf hnpf (6 / 2 ^ 53)
    (by rw [hnp, abs_le]; constructor <;> linarith only [hp'.1, hp'.2]) (by norm_num)
  rw [hnp] at he2
  obtain ⟨hnmf, hnm⟩ := rneg m hm
  have hR : |value y.toBits ^ 3 - value m.toBits| ≤ 1 / 2 ^ 46 := by
    rw [← Y3, show value y.toBits ^ 3 - (value m.toBits ^ ((1 : ℝ) / 3)) ^ 3 =
      (value y.toBits - value m.toBits ^ ((1 : ℝ) / 3)) * (value y.toBits ^ 2 +
        value y.toBits * value m.toBits ^ ((1 : ℝ) / 3) + (value m.toBits ^ ((1 : ℝ) / 3)) ^ 2)
        by ring, abs_mul]
    have hq : |value y.toBits ^ 2 + value y.toBits * value m.toBits ^ ((1 : ℝ) / 3) +
        (value m.toBits ^ ((1 : ℝ) / 3)) ^ 2| ≤ 13 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith only [hy1, hy2, Y1, Y2]
    calc _ ≤ 1 / 2 ^ 50 * 13 := mul_le_mul hyv hq (abs_nonneg _) (by positivity)
      _ ≤ 1 / 2 ^ 46 := by norm_num
  have hR' := abs_le.mp hR
  have hb : |value y.toBits * (value y.toBits * value y.toBits - value (y * y).toBits)| ≤
      3 * (5 / 2 ^ 53 + 1 / 2 ^ 1075) := by
    rw [abs_mul]; exact mul_le_mul hy3' (by rw [abs_sub_comm]; exact hp) (abs_nonneg _) (by norm_num)
  have hb' := abs_le.mp hb
  have hfv : |value y.toBits * value (y * y).toBits + value (-m).toBits| ≤ 1 / 2 ^ 45 := by
    rw [hnm]
    have e : value y.toBits * value (y * y).toBits + -value m.toBits =
        (value y.toBits ^ 3 - value m.toBits) -
          value y.toBits * (value y.toBits * value y.toBits - value (y * y).toBits) := by ring
    rw [e, abs_le]
    constructor <;> linarith only [hR'.1, hR'.2, hb'.1, hb'.2]
  obtain ⟨hff, hf⟩ := rfmaB y (y * y) (-m) hyf hpf hnmf (1 / 2 ^ 45) hfv (by norm_num)
  rw [hnm] at hf
  have he2' := abs_le.mp he2
  have hE2 : |value (Fma.fma y y (-(y * y))).toBits| ≤
      6 / 2 ^ 53 + 6 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075 := by
    rw [abs_le]; constructor <;> linarith only [he2'.1, he2'.2, hp'.1, hp'.2]
  have hyE : |value y.toBits * value (Fma.fma y y (-(y * y))).toBits| ≤ 19 / 2 ^ 53 := by
    rw [abs_mul]
    calc |value y.toBits| * |value (Fma.fma y y (-(y * y))).toBits| ≤
          3 * (6 / 2 ^ 53 + 6 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 1075) :=
          mul_le_mul hy3' hE2 (abs_nonneg _) (by norm_num)
      _ ≤ 19 / 2 ^ 53 := by norm_num
  obtain ⟨hgf, hg⟩ := rmul y _ hyf he2f (19 / 2 ^ 53) hyE (by norm_num)
  have hf' := abs_le.mp hf
  have hg' := abs_le.mp hg
  have hFG : |value (Fma.fma y (y * y) (-m)).toBits + value (y * Fma.fma y y (-(y * y))).toBits| ≤
      1 / 2 ^ 44 := by
    have h1' := abs_le.mp hfv
    have h2' := abs_le.mp hyE
    rw [hnm] at h1'
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hf'.1, hf'.2, hg'.1, hg'.2]
  obtain ⟨hresf, hres⟩ := radd _ _ hff hgf (1 / 2 ^ 44) hFG (by norm_num)
  have h3f : Finite (3.0 : Float).toBits := by
    show Wasm.IEEE64.isFinite (3.0 : Float).toBits = true
    rw [show (3.0 : Float).toBits = 0x4008000000000000 by decide]; decide
  have hyy : value y.toBits * value y.toBits ≤ 5 := by nlinarith only [hy1, hy2]
  have hyy' : 1 / 4 ≤ value y.toBits * value y.toBits := by nlinarith only [hy1]
  have hP5 : |value (y * y).toBits| ≤ 5 + 5 / 2 ^ 53 + 1 / 2 ^ 1075 := by
    rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, hyy, hyy']
  obtain ⟨ht3f, ht3⟩ := rmul 3.0 (y * y) h3f hpf 16 (by
    rw [three_value, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hP5]) (by norm_num)
  rw [three_value] at ht3
  have ht3' := abs_le.mp ht3
  have hT3lo : 2 / 3 ≤ value (3.0 * (y * y)).toBits := by
    linarith only [ht3'.1, hp'.1, hyy']
  have hres' := abs_le.mp hres
  have hFG' := abs_le.mp hFG
  have hRes : |value (Fma.fma y (y * y) (-m) + y * Fma.fma y y (-(y * y))).toBits| ≤ 1 / 2 ^ 43 := by
    rw [abs_le]; constructor <;> linarith only [hres'.1, hres'.2, hFG'.1, hFG'.2]
  obtain ⟨hcf, hc⟩ := rdiv _ _ hresf ht3f (2 / 3) (by norm_num)
    (by rw [abs_of_pos (show (0 : ℝ) < value (3.0 * (y * y)).toBits by linarith only [hT3lo])]
        exact hT3lo) (1 / 2 ^ 42)
    (by rw [div_le_iff₀ (by norm_num)]; linarith only [hRes]) (by norm_num)
  obtain ⟨n1, n2⟩ := newton_real (value m.toBits) (value m.toBits ^ ((1 : ℝ) / 3)) (value y.toBits)
    (value (y * y).toBits) (value (Fma.fma y y (-(y * y))).toBits)
    (value (Fma.fma y (y * y) (-m)).toBits) (value (y * Fma.fma y y (-(y * y))).toBits)
    (value (Fma.fma y (y * y) (-m) + y * Fma.fma y y (-(y * y))).toBits)
    (value (3.0 * (y * y)).toBits)
    (value ((Fma.fma y (y * y) (-m) + y * Fma.fma y y (-(y * y))) / (3.0 * (y * y))).toBits)
    Y1 Y2 Y3 hyv hp he2 hf hg hres ht3 hc
  exact ⟨hyf, hcf, hyv, n1, n2⟩

#print axioms core_cbrt

end Library.Numerics.Float64.Cbrt.CbrtCore
