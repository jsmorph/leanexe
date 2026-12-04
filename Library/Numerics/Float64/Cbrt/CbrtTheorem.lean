module

public import Library.Numerics.Float64.Cbrt.CbrtCore
public import Library.Numerics.Float64.Remainder.RemainderWords
public import LeanExe.ProofKit.F64RoundedStep
public import Library.Numerics.Float64.Hypot.HypotTheorem

@[expose] public section

/-!
The accuracy theorem of `Cbrt.cbrt`.  A finite nonzero `|x|` is `n · 2 ^ (t - 2149)` with its
significand `n` shifted to `[2 ^ 52, 2 ^ 53)` and `t` from 1023 to 3120 (`reduce`), and the words
`m` and `s` of the program have the values `n 2 ^ (t mod 3) / 2 ^ 52` in `[1, 8)` and
`2 ^ (⌊t/3⌋ - 699)`, so `|x| = m s³` and `cbrtR |x| = m ^ (1/3) s`.  `y s` is exact, `c s` rounds
with an error below `2 ^ -96 s`, and their difference lies within `2 ^ -89 s` of `m ^ (1/3) s`, so
`F64RoundedStep.within_one_add` gives one step; the negation for a negative `x` keeps the step
(`F64SignedRounding.within_negate`).
-/

namespace Library.Numerics.Float64.Cbrt.CbrtTheorem

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx Library.Numerics.Arithmetic
  Library.Numerics.Arithmetic.Fma.FmaDecode Library.Numerics.Arithmetic.Fma.FmaWords
  Library.Numerics.Float64 Library.Numerics.Float64.Hypot.HypotCore
  Library.Numerics.Float64.Hypot.HypotScale Library.Numerics.Float64.Rounding.RoundingWords
  Library.Numerics.Float64.Rounding.ExponentTheorem CbrtCore Spec

set_option exponentiation.threshold 4096

/-- The word of a positive normal value from its exponent field `E` and fraction `g`. -/
theorem pos_word (E g : UInt64) (hE1 : 1 ≤ E.toNat) (hE2 : E.toNat ≤ 2046) (hg : g.toNat < 2 ^ 52) :
    Finite ((E <<< 52) ||| g) ∧ Wasm.IEEE64.isNaN ((E <<< 52) ||| g) = false ∧
      Wasm.IEEE64.sign ((E <<< 52) ||| g) = false ∧
      value ((E <<< 52) ||| g) = ((2 ^ 52 + g.toNat) * 2 ^ (E.toNat - 1) : ℕ) / 2 ^ 1074 := by
  have hEw : (E <<< 52).toNat = E.toNat * 2 ^ 52 := by
    rw [shl_toNat, show (52 : UInt64).toNat % 64 = 52 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hW : ((E <<< 52) ||| g).toNat = E.toNat * 2 ^ 52 + g.toNat := by
    rw [UInt64.toNat_or, hEw]; exact or_add _ _ 52 hg (by simp)
  have hEx : Wasm.IEEE64.exponent ((E <<< 52) ||| g) = E.toNat := by
    unfold Wasm.IEEE64.exponent; rw [hW]; omega
  have hFr : Wasm.IEEE64.fraction ((E <<< 52) ||| g) = g.toNat := by
    unfold Wasm.IEEE64.fraction; rw [hW]; omega
  have hfin : Finite ((E <<< 52) ||| g) := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; rw [hEx]; simp; omega
  refine ⟨hfin, not_nan_of_finite _ hfin, ?_, ?_⟩
  · unfold Wasm.IEEE64.sign; rw [hW]; simp; omega
  · have hm : Wasm.IEEE64.scaledMagnitude ((E <<< 52) ||| g) = (2 ^ 52 + g.toNat) * 2 ^ (E.toNat - 1) := by
      unfold Wasm.IEEE64.scaledMagnitude; rw [hEx, hFr, ite_eq_right (by simp; omega)]
    rw [value_sign_mag, hm]
    have : Wasm.IEEE64.sign ((E <<< 52) ||| g) = false := by
      unfold Wasm.IEEE64.sign; rw [hW]; simp; omega
    rw [this]; simp

/-- The reduction of a finite nonzero `x`: the significand `n` with its leading bit at 52 and the
exponent `t` of the program, with `|x| = n 2 ^ (t - 2149)`. -/
theorem reduce (x : Float) (hx : Finite x.toBits) (h0 : value x.toBits ≠ 0) :
    let w := x.toBits
    let e := (w >>> 52) &&& 0x7FF
    let f := w &&& 0xFFFFFFFFFFFFF
    let sh := if e == 0 then 52 - Fma.msb64 f else 0
    let n := if e == 0 then f <<< sh else f ||| 0x10000000000000
    let t := if e == 0 then 1075 - sh else e + 1074
    2 ^ 52 ≤ n.toNat ∧ n.toNat < 2 ^ 53 ∧ 1023 ≤ t.toNat ∧ t.toNat ≤ 3120 ∧
      |value x.toBits| = (n.toNat : ℝ) * 2 ^ ((t.toNat : ℤ) - 2149) := by
  intro w e f sh n t
  have he := exponent_bits w
  have hfb := fraction_bits w
  have hmz := magnitude_zero_iff w
  have hE2 := finite_ne w hx
  have hElt := exponent_lt w
  have hFlt := fraction_lt w
  have hmag0 : Wasm.IEEE64.scaledMagnitude w ≠ 0 := fun h => h0 (hmz.mp h)
  rw [abs_value]
  have hz : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℤ) - 2149) = 2 ^ k / 2 ^ 2149 := fun k => by
    rw [show ((k : ℤ) - 2149) = ((k : ℕ) : ℤ) - ((2149 : ℕ) : ℤ) by norm_num,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  by_cases h0e : Wasm.IEEE64.exponent w = 0
  · have hb0 : (e == 0) = true := by rw [exponent_beq]; simpa using h0e
    simp only [n, t, sh, hb0, ite_true]
    have hfnz : Wasm.IEEE64.fraction w ≠ 0 := by
      intro h; apply hmag0; unfold Wasm.IEEE64.scaledMagnitude; simp [h0e, h]
    obtain ⟨hp52, hp1, hp2⟩ := msb_fraction w hfnz
    generalize hpd : (Fma.msb64 (w &&& 0xFFFFFFFFFFFFF)).toNat = p at hp52 hp1 hp2
    have hpd' : (Fma.msb64 f).toNat = p := hpd
    have hsh : (52 - Fma.msb64 f).toNat = 52 - p := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp only [UInt64.reduceToNat]; omega
    have hn : (f <<< (52 - Fma.msb64 f)).toNat = Wasm.IEEE64.fraction w * 2 ^ (52 - p) := by
      rw [shl_toNat, hfb, hsh, show (52 - p) % 64 = 52 - p by omega]
      apply Nat.mod_eq_of_lt
      calc Wasm.IEEE64.fraction w * 2 ^ (52 - p) < 2 ^ (p + 1) * 2 ^ (52 - p) :=
            Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
        _ = 2 ^ 53 := by rw [← pow_add, show p + 1 + (52 - p) = 53 by omega]
        _ < 2 ^ 64 := by norm_num
    have ht : (1075 - (52 - Fma.msb64 f)).toNat = 1023 + p := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh]; simp; omega), hsh]
      simp only [UInt64.reduceToNat]; omega
    rw [hn, ht]
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · calc 2 ^ 52 = 2 ^ p * 2 ^ (52 - p) := by rw [← pow_add, show p + (52 - p) = 52 by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ hp1
    · calc Wasm.IEEE64.fraction w * 2 ^ (52 - p) < 2 ^ (p + 1) * 2 ^ (52 - p) :=
            Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
        _ = 2 ^ 53 := by rw [← pow_add, show p + 1 + (52 - p) = 53 by omega]
    · have hm : Wasm.IEEE64.scaledMagnitude w = Wasm.IEEE64.fraction w := by
        unfold Wasm.IEEE64.scaledMagnitude; simp [h0e]
      rw [hm, show ((1023 + p : ℕ) : ℤ) - 2149 = ((p : ℕ) : ℤ) - ((1126 : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have k : (2 : ℝ) ^ (52 - p) * 2 ^ p = 2 ^ 52 := by
        rw [← pow_add, show 52 - p + p = 52 by omega]
      calc (Wasm.IEEE64.fraction w : ℝ) / 2 ^ 1074 =
            (Wasm.IEEE64.fraction w : ℝ) * ((2 : ℝ) ^ (52 - p) * 2 ^ p) / (2 ^ 52 * 2 ^ 1074) := by
              rw [k, mul_comm (Wasm.IEEE64.fraction w : ℝ) (2 ^ 52),
                mul_div_mul_left _ _ (by positivity)]
        _ = (Wasm.IEEE64.fraction w : ℝ) * 2 ^ (52 - p) * ((2 : ℝ) ^ p / 2 ^ 1126) := by
              rw [show (2 : ℝ) ^ 1126 = 2 ^ 52 * 2 ^ 1074 by rw [← pow_add]]; ring
  · have hb0 : ¬ (e == 0) = true := by rw [exponent_beq]; simpa using h0e
    simp only [n, t, hb0, ite_false, Bool.false_eq_true]
    have hn : (f ||| 0x10000000000000).toNat = 2 ^ 52 + Wasm.IEEE64.fraction w := by
      rw [UInt64.toNat_or, hfb, show (0x10000000000000 : UInt64).toNat = 2 ^ 52 from rfl,
        Nat.or_comm, or_add _ _ 52 hFlt (by simp)]
    have ht : (e + 1074).toNat = Wasm.IEEE64.exponent w + 1074 := by
      rw [UInt64.toNat_add, he]; simp only [UInt64.reduceToNat]; omega
    rw [hn, ht]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have hm : Wasm.IEEE64.scaledMagnitude w = (2 ^ 52 + Wasm.IEEE64.fraction w) *
        2 ^ (Wasm.IEEE64.exponent w - 1) := by
      unfold Wasm.IEEE64.scaledMagnitude; rw [ite_eq_right (by simpa using h0e)]
    rw [hm, show ((Wasm.IEEE64.exponent w + 1074 : ℕ) : ℤ) - 2149 =
      (((Wasm.IEEE64.exponent w - 1 : ℕ) : ℕ) : ℤ) - 1074 by push_cast; omega,
      zpow_sub₀ two_ne_zero, zpow_natCast]
    push_cast
    rw [show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ (1074 : ℕ) by norm_num]
    ring

theorem neg_within (f : Float) (v : ℝ) (h : F64SignedRounding.WithinSteps 1 v f.toBits) :
    F64SignedRounding.WithinSteps 1 (-v) (-f).toBits := by
  have hn : Wasm.IEEE64.isNaN f.toBits = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have h1 := h.1
    simp only [Wasm.IEEE64.isNaN, Wasm.IEEE64.exponent, Wasm.IEEE64.fraction, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hc
    omega
  rw [F64Bits.toBits_neg, F64Sign.sub_negZero, hn]
  exact (F64SignedRounding.within_negate 1 v f.toBits).mpr h

/-- The cube root of `m s³` is `m ^ (1/3) s`. -/
theorem cube_scale (M S : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    (M * S ^ 3) ^ ((1 : ℝ) / 3) = M ^ ((1 : ℝ) / 3) * S := by
  rw [Real.mul_rpow hM (by positivity), show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hS (by norm_num)]

theorem exp_bounds (my t : ℕ) (h1 : 1022 ≤ my) (h2 : my ≤ 1025) (ht1 : 1023 ≤ t) (ht2 : t ≤ 3120) :
    1074 ≤ (my - 1) + (t / 3 + 324 + 51) ∧ (my - 1) + (t / 3 + 324 + 51) ≤ 1074 + 2043 ∧
      1 ≤ t / 3 + 324 ∧ t / 3 + 324 ≤ 2046 := by
  omega

/-- The program's `cbrt` for a finite nonzero `x`, before its sign: within one step of
`|x| ^ (1/3)`. -/
theorem cbrt_mag (x : Float) (hx : Finite x.toBits) (h0 : value x.toBits ≠ 0) :
    let w := x.toBits
    let e := (w >>> 52) &&& 0x7FF
    let f := w &&& 0xFFFFFFFFFFFFF
    let sh := if e == 0 then 52 - Fma.msb64 f else 0
    let n := if e == 0 then f <<< sh else f ||| 0x10000000000000
    let t := if e == 0 then 1075 - sh else e + 1074
    let m := Float.ofBits (((1023 + t % 3) <<< 52) ||| (n &&& 0xFFFFFFFFFFFFF))
    let s := Float.ofBits ((t / 3 + 324) <<< 52)
    F64SignedRounding.WithinSteps 1 (|value x.toBits| ^ ((1 : ℝ) / 3))
      ((cbrtCoreWith Pow.powLogTable Exp.expTable m).1 * s -
        (cbrtCoreWith Pow.powLogTable Exp.expTable m).2 * s).toBits := by
  intro w e f sh n t m s
  obtain ⟨hn1, hn2, ht1, ht2, hxv⟩ := reduce x hx h0
  have hn1 : 2 ^ 52 ≤ n.toNat := hn1
  have hn2 : n.toNat < 2 ^ 53 := hn2
  have ht1 : 1023 ≤ t.toNat := ht1
  have ht2 : t.toNat ≤ 3120 := ht2
  have hxv : |value x.toBits| = (n.toNat : ℝ) * 2 ^ ((t.toNat : ℤ) - 2149) := hxv
  -- the word of `m`
  have hr : (1023 + t % 3).toNat = 1023 + t.toNat % 3 := by
    rw [UInt64.toNat_add, UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
  have hg : (n &&& 0xFFFFFFFFFFFFF).toNat = n.toNat - 2 ^ 52 := by
    rw [UInt64.toNat_and, show (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨hmf, hmn, -, hmv⟩ := pos_word (1023 + t % 3) (n &&& 0xFFFFFFFFFFFFF) (by rw [hr]; omega)
    (by rw [hr]; omega) (by rw [hg]; omega)
  have hmw : m.toBits = ((1023 + t % 3) <<< 52) ||| (n &&& 0xFFFFFFFFFFFFF) := ofBits_word _ hmn
  have hM : value m.toBits = (n.toNat : ℝ) * 2 ^ (t.toNat % 3) / 2 ^ 52 := by
    rw [hmw, hmv, hg, hr, show 2 ^ 52 + (n.toNat - 2 ^ 52) = n.toNat by omega,
      show 1023 + t.toNat % 3 - 1 = 1022 + t.toNat % 3 by omega, Nat.cast_mul, Nat.cast_pow,
      pow_add]
    have : (2 : ℝ) ^ 1074 = 2 ^ 1022 * 2 ^ 52 := by rw [← pow_add]
    rw [this]; field_simp; ring
  have hm8 : value m.toBits < 8 := by
    rw [hM, div_lt_iff₀ (by positivity)]
    have h1 : (n.toNat : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
    have h3 : (2 : ℝ) ^ (t.toNat % 3) ≤ 4 := by
      have : t.toNat % 3 ≤ 2 := by omega
      calc (2 : ℝ) ^ (t.toNat % 3) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) this
        _ = 4 := by norm_num
    have h4 : (n.toNat : ℝ) * 2 ^ (t.toNat % 3) < 2 ^ 53 * 4 :=
      mul_lt_mul h1 h3 (by positivity) (by positivity)
    have h5 : (2 : ℝ) ^ 53 * 4 = 8 * 2 ^ 52 := by norm_num
    linarith only [h4, h5]
  have hm1 : 1 ≤ value m.toBits := by
    rw [hM, le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ 52 ≤ n.toNat := by exact_mod_cast hn1
    have h2 : (1 : ℝ) ≤ 2 ^ (t.toNat % 3) := one_le_pow₀ (by norm_num)
    have h4 : (2 : ℝ) ^ 52 * 1 ≤ (n.toNat : ℝ) * 2 ^ (t.toNat % 3) :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith only [h4]
  -- the word of `s`
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hsw : (t / 3 + 324) <<< 52 = UInt64.ofNat ((t.toNat / 3 + 324) * 2 ^ 52) := by
    apply UInt64.toNat_inj.mp
    rw [shl_toNat, show (52 : UInt64).toNat % 64 = 52 from rfl, UInt64.toNat_add, UInt64.toNat_div,
      UInt64.toNat_ofNat_of_lt' (by rw [hsz]; omega)]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega : t.toNat / 3 + 324 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hEs1 : 665 ≤ t.toNat / 3 + 324 := by omega
  have hEs2 : t.toNat / 3 + 324 ≤ 1364 := by omega
  have hs : s = Float.ofBits (UInt64.ofNat ((t.toNat / 3 + 324) * 2 ^ 52)) := by
    show Float.ofBits ((t / 3 + 324) <<< 52) = _; rw [hsw]
  set q : ℤ := (t.toNat / 3 : ℕ) - 699 with hq
  have hS : value s.toBits = (2 : ℝ) ^ q := by
    rw [hs, pow_value _ (by omega) (by omega), hq, zpow_sub₀ two_ne_zero, zpow_natCast]
    rw [show ((699 : ℤ)) = ((699 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [show t.toNat / 3 + 324 + 51 = t.toNat / 3 + 375 by omega, pow_add]
    have : (2 : ℝ) ^ 1074 = 2 ^ 375 * 2 ^ 699 := by rw [← pow_add]
    rw [this]; field_simp
  have hsf : Finite s.toBits := by rw [hs]; exact pow_finite _ (by omega) (by omega)
  have hS0 : 0 < value s.toBits := by rw [hS]; positivity
  have hSlo : 1 / 2 ^ 358 ≤ value s.toBits := by
    rw [hS, show (1 : ℝ) / 2 ^ 358 = 2 ^ (-358 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hShi : value s.toBits ≤ 2 ^ 341 := by
    rw [hS, show (2 : ℝ) ^ 341 = 2 ^ (341 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  -- `|x| = m s³`
  have hxs : |value x.toBits| = value m.toBits * value s.toBits ^ 3 := by
    have hq3 : ((2 : ℝ) ^ q) ^ 3 = 2 ^ (q * 3) := by
      rw [← zpow_natCast ((2 : ℝ) ^ q) 3, ← zpow_mul]; norm_num
    have e1 : (n.toNat : ℝ) * 2 ^ (t.toNat % 3) / 2 ^ 52 * ((2 : ℝ) ^ q) ^ 3 =
        n.toNat * 2 ^ ((((t.toNat % 3 : ℕ) : ℤ) - 52) + q * 3) := by
      rw [hq3, zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
        show ((2 : ℝ) ^ (52 : ℤ)) = 2 ^ (52 : ℕ) from zpow_ofNat _ _]
      ring
    rw [hxv, hM, hS, e1]
    congr 2
    rw [hq]; push_cast; omega
  -- the core
  obtain ⟨hyf, hcf, hyv, hcv, hzv⟩ := core_cbrt m (by rw [hmw]; exact hmf) hm1 hm8
  generalize cbrtCoreWith Pow.powLogTable Exp.expTable m = ycv at hyf hcf hyv hcv hzv ⊢
  obtain ⟨y, c⟩ := ycv
  simp only [] at hyf hcf hyv hcv hzv ⊢
  have hyv' := abs_le.mp hyv
  obtain ⟨Y1, Y2, -⟩ := cube_root _ hm1 hm8
  have hmf' : Finite m.toBits := by rw [hmw]; exact hmf
  have hy0 : 1 / 2 ≤ value y.toBits := by linarith only [hyv'.1, Y1]
  have hy4 : value y.toBits < 4 := by linarith only [hyv'.2, Y2]
  -- `y s` is exact
  have hmy1 : 1022 ≤ mexp y.toBits := by
    have := Library.Numerics.Float64.Hypot.HypotTheorem.mexp_ge y.toBits (-1)
      (by rw [abs_of_pos (by linarith only [hy0]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
          exact hy0)
    omega
  have hmy2 : mexp y.toBits ≤ 1025 := by
    have := Library.Numerics.Float64.Hypot.HypotTheorem.mexp_le' y.toBits 2 (by norm_num)
      (by rw [abs_of_pos (by linarith only [hy0]), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
          exact hy4)
    omega
  obtain ⟨hc1, hc2, hc3, hc4⟩ := exp_bounds _ _ hmy1 hmy2 ht1 ht2
  rw [hs]
  obtain ⟨hysf, hysv⟩ := mul_pow2 y (t.toNat / 3 + 324) hc3 hc4 hyf hc1 hc2
  rw [← hs, ← pow_value _ hc3 hc4, ← hs] at hysv
  rw [← hs] at hysf ⊢
  -- `c s` rounds
  have hcs : |value c.toBits * value s.toBits| ≤ 1 / 2 ^ 43 * value s.toBits := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_right hcv hS0.le
  obtain ⟨hcsf, hcse⟩ := rmul c s hcf hsf (1 / 2 ^ 43 * value s.toBits) hcs (by
    have : 1 / 2 ^ 43 * value s.toBits ≤ 1 / 2 ^ 43 * 2 ^ 341 :=
      mul_le_mul_of_nonneg_left hShi (by positivity)
    have : (1 : ℝ) / 2 ^ 43 * 2 ^ 341 < 2 ^ 1022 := by norm_num
    linarith)
  -- the final subtraction
  set Yt := |value x.toBits| ^ ((1 : ℝ) / 3) with hYt
  have hYts : Yt = value m.toBits ^ ((1 : ℝ) / 3) * value s.toBits := by
    rw [hYt, hxs, cube_scale _ _ (by linarith only [hm1]) hS0.le]
  rw [F64Bits.toBits_sub]
  show F64SignedRounding.WithinSteps 1 Yt
    (Wasm.IEEE64.add (y * s).toBits (Wasm.IEEE64.negate (c * s).toBits))
  obtain ⟨hnf, hnv⟩ := F64Magnitude.negate_value _ hcsf
  apply F64RoundedStep.within_one_add Yt _ _ hysf hnf
  · rw [abs_of_nonneg (by rw [hYts]; positivity), hYts]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 * (1 / 2 ^ 358) := by norm_num
    calc (1 : ℝ) / 2 ^ 1000 ≤ 1 * (1 / 2 ^ 358) := this
      _ ≤ _ := mul_le_mul Y1 hSlo (by positivity) (by linarith only [Y1])
  · rw [abs_of_nonneg (by rw [hYts]; positivity), hYts]
    calc _ ≤ 2 * 2 ^ 341 := mul_le_mul Y2.le hShi hS0.le (by norm_num)
      _ ≤ 2 ^ 1000 := by norm_num
  · have hYt0 : 0 ≤ Yt := by
      rw [hYts]; exact mul_nonneg (by linarith only [Y1]) hS0.le
    rw [hnv, hysv, abs_of_nonneg hYt0, hYts, show unitRoundoff64 = 1 / 2 ^ 53 from rfl]
    have hz' := abs_le.mp hzv
    have hcse' := abs_le.mp hcse
    have k1 : value y.toBits * value s.toBits - value c.toBits * value s.toBits -
        value m.toBits ^ ((1 : ℝ) / 3) * value s.toBits =
        (value y.toBits - value c.toBits - value m.toBits ^ ((1 : ℝ) / 3)) * value s.toBits := by ring
    have k2 : |(value y.toBits - value c.toBits - value m.toBits ^ ((1 : ℝ) / 3)) * value s.toBits| ≤
        1 / 2 ^ 90 * value s.toBits := by
      rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_right hzv hS0.le
    have k2' := abs_le.mp k2
    have heps : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 700 * value s.toBits := by
      have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 358) := by norm_num
      exact this.trans (mul_le_mul_of_nonneg_left hSlo (by positivity))
    have k3 : 63 / 64 * (1 / 2 ^ 53) * value s.toBits ≤
        63 / 64 * (1 / 2 ^ 53) * (value m.toBits ^ ((1 : ℝ) / 3) * value s.toBits) := by
      have := mul_le_mul_of_nonneg_right Y1 hS0.le
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    have k4 : 1 / 2 ^ 90 * value s.toBits + (1 / 2 ^ 43 * value s.toBits / 2 ^ 53 +
        1 / 2 ^ 700 * value s.toBits) ≤ 63 / 64 * (1 / 2 ^ 53) * value s.toBits := by
      have : (1 : ℝ) / 2 ^ 90 + (1 / 2 ^ 43 / 2 ^ 53 + 1 / 2 ^ 700) ≤ 63 / 64 * (1 / 2 ^ 53) := by
        norm_num
      have h' := mul_le_mul_of_nonneg_right this hS0.le
      linarith only [h']
    rw [abs_le]; constructor <;>
      linarith only [k1, k2'.1, k2'.2, hcse'.1, hcse'.2, heps, k3, k4]

theorem zero_within (w : UInt64) (h : w = 0 ∨ w = 0x8000000000000000) :
    F64SignedRounding.WithinSteps 1 0 w := by
  have hr : F64SignedRounding.roundNearestEven 0 = 0 := by
    simp only [F64SignedRounding.roundNearestEven, le_refl, ite_true,
      F64SignedRounding.positive_reference_zero]
  unfold F64SignedRounding.WithinSteps
  rw [hr]
  rcases h with rfl | rfl <;> decide

theorem cbrt_finite (x : Float) (hx : Finite x.toBits) :
    F64SignedRounding.WithinSteps 1 (cbrtR (value x.toBits)) (cbrt x).toBits := by
  have he := exponent_bits x.toBits
  have hz := zero_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  by_cases h0 : value x.toBits = 0
  · have hc : ((x.toBits >>> 52) &&& 0x7FF == 0x7FF || x.toBits <<< 1 == 0) = true := by
      rw [Bool.or_eq_true, hz]; right; simpa using hmz.mpr h0
    simp only [cbrt, cbrtWith, hc, ite_true]
    rw [h0, show cbrtR 0 = 0 by simp [cbrtR], F64Bits.toBits_add]
    have hm0 := hmz.mpr h0
    have hw := F64Convert.zero_encoding x.toBits hm0
    apply zero_within
    rw [hw]
    cases hs : Wasm.IEEE64.sign x.toBits <;> decide
  · have hc : ¬ ((x.toBits >>> 52) &&& 0x7FF == 0x7FF || x.toBits <<< 1 == 0) = true := by
      rw [Bool.or_eq_true, exponent_beq, hz]
      simp only [decide_eq_true_eq, not_or]
      exact ⟨finite_ne _ hx, fun h => h0 (hmz.mp h)⟩
    have hmag := cbrt_mag x hx h0
    simp only [cbrt, cbrtWith]
    rw [ite_eq_right hc]
    simp only [] at hmag ⊢
    have hsign := sign_bit x.toBits
    by_cases hs : Wasm.IEEE64.sign x.toBits
    · have hb : (x.toBits >>> 63 == 1) = true := by rw [beq_toNat, hsign, ite_eq_left hs]; rfl
      rw [ite_eq_left hb]
      have hneg : value x.toBits < 0 := by
        rw [value_sign_mag, ite_eq_left hs]
        have : 0 < (Wasm.IEEE64.scaledMagnitude x.toBits : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => h0 (hmz.mp h))
        have : 0 < (Wasm.IEEE64.scaledMagnitude x.toBits : ℝ) / 2 ^ 1074 := by positivity
        linarith
      have hr : cbrtR (value x.toBits) = -(|value x.toBits| ^ ((1 : ℝ) / 3)) := by
        simp [cbrtR, hneg]
      rw [hr]
      exact neg_within _ _ hmag
    · have hb : ¬ (x.toBits >>> 63 == 1) = true := by
        rw [beq_toNat, hsign, ite_eq_right hs]; decide
      rw [ite_eq_right hb]
      have hpos : 0 ≤ value x.toBits := by
        rw [value_sign_mag, ite_eq_right hs]; simp only [one_mul]; positivity
      have hr : cbrtR (value x.toBits) = |value x.toBits| ^ ((1 : ℝ) / 3) := by
        simp [cbrtR, not_lt.mpr hpos]
      rw [hr]
      exact hmag

theorem cbrt_spec (x : Float) : Cbrt x (cbrt x) := by
  have hz := zero_bits x.toBits
  have hmz := magnitude_zero_iff x.toBits
  have hspecial : ∀ h : ((x.toBits >>> 52) &&& 0x7FF == 0x7FF || x.toBits <<< 1 == 0) = true,
      (cbrt x).toBits = Wasm.IEEE64.add x.toBits x.toBits := by
    intro h
    simp only [cbrt, cbrtWith, h, ite_true]
    exact F64Bits.toBits_add x x
  refine ⟨cbrt_finite x, fun hx h0 => ?_, fun hi => ?_, fun hn => ?_⟩
  · rw [hspecial (by rw [Bool.or_eq_true, hz]; right; simpa using hmz.mpr h0)]
    have hw := F64Convert.zero_encoding x.toBits (hmz.mpr h0)
    rw [hw]
    cases Wasm.IEEE64.sign x.toBits <;> decide
  · have h7 : Wasm.IEEE64.exponent x.toBits = 2047 := by
      unfold Wasm.IEEE64.isInfinite at hi; simp at hi; exact hi.1
    rw [hspecial (by rw [Bool.or_eq_true, exponent_beq]; left; simpa using h7)]
    have hn : Wasm.IEEE64.isNaN x.toBits = false := by
      unfold Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite at *; simp at hi ⊢; omega
    unfold Wasm.IEEE64.add
    rw [hn, hi]
    simp
  · have h7 : Wasm.IEEE64.exponent x.toBits = 2047 := by
      unfold Wasm.IEEE64.isNaN at hn; simp at hn; exact hn.1
    rw [hspecial (by rw [Bool.or_eq_true, exponent_beq]; left; simpa using h7)]
    unfold Wasm.IEEE64.add
    rw [hn]
    simp

#print axioms cbrt_finite
#print axioms cbrt_spec

end Library.Numerics.Float64.Cbrt.CbrtTheorem
