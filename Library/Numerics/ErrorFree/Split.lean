module

public import Library.Numerics.ErrorFree.RoundingMul
public import Library.Numerics.ErrorFree.Exponent
public import Library.Numerics.ErrorFree.Program
public import LeanExe.ProofKit.F64Bits

@[expose] public section

/-!
Veltkamp's splitting.  For a finite `x` with `(2 ^ 27 + 1) |x|` below the overflow threshold, the
splitting computes `γ = C x` with `C = 2 ^ 27 + 1`, `δ = x - γ`, `hi = γ + δ`, and `lo = x - hi`.
With `λ` the position of the leading bit of `|x|` in units of `2 ^ -1074`, `2 ^ λ ≤ |x| < 2 ^ (λ + 1)`
in those units:

* `γ` and `δ` lie at or above `2 ^ (λ + 27)`.  For `γ` this follows from `C |x| ≥ 2 ^ (λ + 27)`.
  For `δ`, `|x - γ| ≥ 2 ^ 27 |x| - |γ - C x|`, and either `x` is a power of two, when `γ = C x`
  is exact, or `2 ^ 27 |x|` lies at least `2 ^ (λ - 25)` above `2 ^ (λ + 27)`, at least the
  rounding error of `γ`.  Both therefore lie on the grid `2 ^ (λ - 25)`.
* `γ + δ` is exact by Sterbenz's lemma, since `δ` is about `-2 ^ 27 x` and `γ` about `C x`, so
  `hi = x + ε`, where `ε` is the rounding error of `δ`, and `lo = -ε` is exact.  Hence
  `hi + lo = x`, `hi` lies on the grid `2 ^ (λ - 25)` with `|hi| ≤ 2 ^ (λ + 1)`, and
  `|lo| ≤ 2 ^ (λ - 26)` lies on the grid of `x`, so each has at most 26 significant bits.

`split_spec` states these facts on words, and `split_splits` the specification's `Splits` for the
program's `split`.
-/

namespace Library.Numerics.ErrorFree.SplitProof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid RoundingMul Spec

set_option exponentiation.threshold 4096

/-- The word of `2 ^ 27 + 1`. -/
def cWord : UInt64 := 0x41A0000002000000

theorem cWord_eq : (134217729.0 : Float).toBits = cWord := by decide +kernel

theorem cWord_finite : Finite cWord := by unfold CodeLib.IEEE64.Finite cWord; decide

theorem cWord_value : value cWord = 2 ^ 27 + 1 := by
  have h : Wasm.IEEE64.scaledValue cWord = (2 ^ 27 + 1) * 2 ^ 1074 := by decide +kernel
  rw [value, h]
  push_cast
  norm_num

/-- Veltkamp's splitting on words. -/
def splitW (x : UInt64) : UInt64 × UInt64 :=
  let g := Wasm.IEEE64.mul cWord x
  let d := Wasm.IEEE64.sub x g
  let hi := Wasm.IEEE64.add g d
  (hi, Wasm.IEEE64.sub x hi)

theorem split_bits (x : Float) :
    (split x).1.toBits = (splitW x.toBits).1 ∧ (split x).2.toBits = (splitW x.toBits).2 := by
  simp only [split, splitW, F64Bits.toBits_add, F64Bits.toBits_sub, F64Bits.toBits_mul, cWord_eq,
    and_self]

/-- A nearest word to `y` below `2 ^ (53 + g)` scaled units lies within half of `2 ^ g` units. -/
theorem nearest_half {c : UInt64} {y : ℝ} (hn : Nearest c y) (hT : |y| < T) (g : ℕ)
    (hg : g ≤ 2045) (hlt : |y| < 2 ^ (53 + g) / 2 ^ 1074) :
    |value c - y| ≤ 2 ^ g / 2 / 2 ^ 1074 := by
  obtain ⟨p, ⟨w, hw, hv⟩, hp⟩ := near_grid y g hg hlt hT
  have := hn w hw
  rw [hv] at this
  linarith

/-- A nearest word to a number on the grid of the least subnormal lies within the fraction
`2 ^ -53` of it. -/
theorem nearest_rel_grid {c : UInt64} {y : ℝ} (hn : Nearest c y) (hT : |y| < T)
    (hy : OnGrid y 0) : |value c - y| ≤ 1 / 2 ^ 53 * |y| := by
  by_cases hs : |y| < 2 ^ 53 / 2 ^ 1074
  · rw [eq_of_nearest hn (rep_of_grid hy (by norm_num) hs), sub_self, abs_zero]
    positivity
  · push Not at hs
    exact nearest_rel c y hn hT (le_trans (by gcongr <;> norm_num) hs)

theorem two_pow_le (j k : ℕ) (h : j ≤ k) : (2 : ℝ) ^ j / 2 ^ 1074 ≤ 2 ^ k / 2 ^ 1074 :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

/-- The leading bit of a word's magnitude in units of `2 ^ -1074`. -/
def lam (x : UInt64) : ℕ := Nat.log2 (Wasm.IEEE64.scaledMagnitude x)

theorem lam_bounds (x : UInt64) (hx : value x ≠ 0) :
    2 ^ lam x / 2 ^ 1074 ≤ |value x| ∧ |value x| < 2 ^ (lam x + 1) / 2 ^ 1074 := by
  have hm : Wasm.IEEE64.scaledMagnitude x ≠ 0 := by
    intro h0; apply hx
    have := F64RoundNearest.abs_value x
    rw [h0] at this
    simpa using this
  rw [F64RoundNearest.abs_value]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.log2_self_le hm
  · apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast (Nat.lt_log2_self : Wasm.IEEE64.scaledMagnitude x < 2 ^ (lam x + 1))

/-- The grid of a word is at least `2 ^ (λ - 52)`. -/
theorem lam_gx (x : UInt64) (hx : value x ≠ 0) : lam x - 52 ≤ gx x := by
  have h1 := (lam_bounds x hx).1
  have h2 := word_lt x
  have : lam x < 53 + gx x := by
    by_contra hc
    have : (2 : ℝ) ^ (53 + gx x) / 2 ^ 1074 ≤ 2 ^ lam x / 2 ^ 1074 := two_pow_le _ _ (by omega)
    linarith
  omega

theorem gx_le_lam (x : UInt64) (hx0 : value x ≠ 0) : gx x ≤ lam x - 25 := by
  by_cases he : Wasm.IEEE64.exponent x = 0
  · have h0 : gx x = 0 := by unfold gx; omega
    rw [h0]
    exact Nat.zero_le _
  · have h1 := word_ge x (by omega)
    have h2 := (lam_bounds x hx0).2
    have h3 : 52 + gx x < lam x + 1 := by
      by_contra hc
      have : (2 : ℝ) ^ (lam x + 1) / 2 ^ 1074 ≤ 2 ^ (52 + gx x) / 2 ^ 1074 :=
        two_pow_le _ _ (by omega)
      linarith
    omega

theorem step_le (x : UInt64) (hx0 : value x ≠ 0) :
    (2 : ℝ) ^ lam x / 2 ^ 52 / 2 ^ 1074 ≤ 2 ^ gx x / 2 ^ 1074 := by
  have hl := lam_gx x hx0
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- `|x|` lies at least one step of its grid below `2 ^ (λ + 1)`, and at least one step above
`2 ^ λ` unless it is `2 ^ λ`. -/
theorem steps_lam (x : UInt64) (hx0 : value x ≠ 0) :
    |value x| ≤ 2 ^ (lam x + 1) / 2 ^ 1074 - 2 ^ lam x / 2 ^ 52 / 2 ^ 1074 ∧
      (|value x| = 2 ^ lam x / 2 ^ 1074 ∨
        2 ^ lam x / 2 ^ 1074 + 2 ^ lam x / 2 ^ 52 / 2 ^ 1074 ≤ |value x|) := by
  obtain ⟨n, hn⟩ := onGrid_word x
  have hl := lam_gx x hx0
  obtain ⟨h1, h2⟩ := lam_bounds x hx0
  have h7 := step_le x hx0
  have hU : (0 : ℝ) < 2 ^ gx x / 2 ^ 1074 := by positivity
  have hv : |value x| = |(n : ℝ)| * (2 ^ gx x / 2 ^ 1074) := by
    rw [hn, show (n : ℝ) * 2 ^ gx x / 2 ^ 1074 = n * (2 ^ gx x / 2 ^ 1074) by ring, abs_mul,
      abs_of_pos hU]
  have hgl := gx_le_lam x hx0
  have hq1 : (2 : ℝ) ^ (lam x + 1) / 2 ^ 1074 = 2 ^ (lam x + 1 - gx x) * (2 ^ gx x / 2 ^ 1074) := by
    rw [← mul_div_assoc, ← pow_add, show lam x + 1 - gx x + gx x = lam x + 1 by omega]
  have hq0 : (2 : ℝ) ^ lam x / 2 ^ 1074 = 2 ^ (lam x - gx x) * (2 ^ gx x / 2 ^ 1074) := by
    have : gx x ≤ lam x := by omega
    rw [← mul_div_assoc, ← pow_add, show lam x - gx x + gx x = lam x by omega]
  rw [hv, hq1] at h2
  rw [hv, hq0] at h1
  have h3 : |(n : ℝ)| < 2 ^ (lam x + 1 - gx x) := lt_of_mul_lt_mul_right h2 hU.le
  have h4 : |n| < 2 ^ (lam x + 1 - gx x) := by exact_mod_cast h3
  have h5 : |(n : ℝ)| ≤ 2 ^ (lam x + 1 - gx x) - 1 := by
    have : |n| ≤ 2 ^ (lam x + 1 - gx x) - 1 := by omega
    exact_mod_cast this
  have h6 : (2 : ℝ) ^ (lam x - gx x) ≤ |(n : ℝ)| := le_of_mul_le_mul_right h1 hU
  refine ⟨?_, ?_⟩
  · rw [hv, hq1]; nlinarith
  · rcases lt_or_eq_of_le h6 with h | h
    · right
      have h8 : (2 : ℤ) ^ (lam x - gx x) < |n| := by exact_mod_cast h
      have h9 : (2 : ℝ) ^ (lam x - gx x) + 1 ≤ |(n : ℝ)| := by
        have : (2 : ℤ) ^ (lam x - gx x) + 1 ≤ |n| := by omega
        exact_mod_cast this
      rw [hv, hq0]; nlinarith
    · left
      rw [hv, hq0, ← h]

theorem step_bound (X G E P S : ℝ) (hlow : 2 ^ 27 * X - E ≤ G) (he : E ≤ 2 ^ 27 * S)
    (hs : P + S ≤ X) : 2 ^ 27 * P ≤ G := by linarith

/-- A number on the grid of the least subnormal and at most `2 ^ (L - 26)` units, for `L ≤ 25`,
is 0. -/
theorem zero_of_small (r : ℝ) (L : ℕ) (hL : L ≤ 25) (hg : OnGrid r 0)
    (hb : |r| * 2 ^ 26 ≤ 2 ^ L / 2 ^ 1074) : r = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := hg
  have hm0 : m ≠ 0 := by rintro rfl; apply h0; rw [hm]; simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  rw [hm, show (m : ℝ) * 2 ^ 0 / 2 ^ 1074 = m * (1 / 2 ^ 1074) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)] at hb
  have h2 : (2 : ℝ) ^ L ≤ 2 ^ 25 := pow_le_pow_right₀ (by norm_num) hL
  have h3 : (2 : ℝ) ^ 26 * (1 / 2 ^ 1074) ≤ |(m : ℝ)| * (1 / 2 ^ 1074) * 2 ^ 26 := by
    have : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    nlinarith
  have h4 : (2 : ℝ) ^ L / 2 ^ 1074 ≤ 2 ^ 25 * (1 / 2 ^ 1074) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : (2 : ℝ) ^ 26 * (1 / 2 ^ 1074) > 2 ^ 25 * (1 / 2 ^ 1074) := by norm_num
  linarith

/-- The high part lies at most `2 ^ (L + 1)` units, by its grid. -/
theorem hi_le (h v : ℝ) (L : ℕ) (hg : OnGrid h (L - 25)) (hv0 : OnGrid v 0)
    (hlo : |v - h| * 2 ^ 26 ≤ 2 ^ L / 2 ^ 1074) (hv : |v| < 2 ^ (L + 1) / 2 ^ 1074) :
    |h| ≤ 2 ^ (L + 1) / 2 ^ 1074 := by
  by_cases hL25 : 25 ≤ L
  · obtain ⟨n, hn⟩ := hg
    have hle : |h| ≤ 2 ^ (L + 1) / 2 ^ 1074 + 2 ^ L / 2 ^ 26 / 2 ^ 1074 := by
      have e : h = v - (v - h) := by ring
      have h0 := abs_sub v (v - h)
      rw [← e] at h0
      have h1 : |v - h| ≤ 2 ^ L / 2 ^ 26 / 2 ^ 1074 := by
        rw [div_div, mul_comm (2 ^ 26 : ℝ), ← div_div, le_div_iff₀ (by positivity)]
        exact hlo
      linarith
    have hU : (0 : ℝ) < 2 ^ (L - 25) / 2 ^ 1074 := by positivity
    have hv' : |h| = |(n : ℝ)| * (2 ^ (L - 25) / 2 ^ 1074) := by
      rw [hn, show (n : ℝ) * 2 ^ (L - 25) / 2 ^ 1074 = n * (2 ^ (L - 25) / 2 ^ 1074) by ring,
        abs_mul, abs_of_pos hU]
    have e1 : (2 : ℝ) ^ (L + 1) / 2 ^ 1074 = 2 ^ 26 * (2 ^ (L - 25) / 2 ^ 1074) := by
      rw [show L + 1 = 26 + (L - 25) by omega, pow_add]; ring
    have e2 : (2 : ℝ) ^ L / 2 ^ 26 / 2 ^ 1074 = 1 / 2 * (2 ^ (L - 25) / 2 ^ 1074) := by
      rw [show L = (L - 25) + 25 by omega, pow_add, show L - 25 + 25 - 25 = L - 25 by omega]
      ring
    rw [hv', e1, e2] at hle
    have h3 : |(n : ℝ)| ≤ 2 ^ 26 + 1 / 2 :=
      le_of_mul_le_mul_right (show |(n : ℝ)| * (2 ^ (L - 25) / 2 ^ 1074) ≤
        (2 ^ 26 + 1 / 2) * (2 ^ (L - 25) / 2 ^ 1074) by linarith) hU
    have h4 : |n| ≤ 2 ^ 26 := by
      have : |(n : ℝ)| < 2 ^ 26 + 1 := by linarith
      have : |n| < 2 ^ 26 + 1 := by exact_mod_cast this
      omega
    have h5 : |(n : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast h4
    rw [hv', e1]
    exact mul_le_mul_of_nonneg_right h5 hU.le
  · have h0 := zero_of_small (v - h) L (by omega)
      (onGrid_sub hv0 (onGrid_mono hg (Nat.zero_le _))) hlo
    rw [show h = v by linarith]
    exact hv.le

/-- The facts of Veltkamp's splitting on words: both parts are finite, `hi + lo = x`, `hi` lies on
the grid `2 ^ (λ - 25)` and at most `2 ^ (λ + 1)` scaled units, and `lo` lies on the grid of `x`
and at most `2 ^ (λ - 26)` scaled units. -/
theorem split_spec (x : UInt64) (hx : Finite x) (hx0 : value x ≠ 0)
    (hb : |value x| * (2 ^ 27 + 1) < T) :
    Finite (splitW x).1 ∧ Finite (splitW x).2 ∧
      value (splitW x).1 + value (splitW x).2 = value x ∧
      OnGrid (value (splitW x).1) (lam x - 25) ∧
      |value (splitW x).1| ≤ 2 ^ (lam x + 1) / 2 ^ 1074 ∧
      OnGrid (value (splitW x).2) (gx x) ∧
      |value (splitW x).2| * 2 ^ 26 ≤ 2 ^ lam x / 2 ^ 1074 := by
  unfold splitW
  dsimp only
  obtain ⟨hL1, hL2⟩ := lam_bounds x hx0
  have hLg := lam_gx x hx0
  have hgL := gx_le_lam x hx0
  obtain ⟨htop, hbot⟩ := steps_lam x hx0
  have hstep := step_le x hx0
  generalize hLd : lam x = L at hL1 hL2 hLg hgL htop hbot hstep ⊢
  have hPL : (0 : ℝ) < 2 ^ L / 2 ^ 1074 := by positivity
  have hL1' : (2 : ℝ) ^ (L + 1) / 2 ^ 1074 = 2 * (2 ^ L / 2 ^ 1074) := by rw [pow_succ]; ring
  have hLT : L ≤ 2070 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 2071 / 2 ^ 1074 ≤ 2 ^ L / 2 ^ 1074 := two_pow_le _ _ (by omega)
    have h2 : (2 : ℝ) ^ 2071 / 2 ^ 1074 * (2 ^ 27 + 1) ≥ T := by rw [T_eq]; norm_num
    nlinarith
  -- (1) `γ = C x`, nearest, within `u` and within `2 ^ (λ - 25)` units of `C x`
  have hCabs : |(2 ^ 27 + 1) * value x| = (2 ^ 27 + 1) * |value x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 27 + 1)]
  have hCvT : |(2 ^ 27 + 1) * value x| < T := by rw [hCabs]; linarith
  have hgf : Finite (Wasm.IEEE64.mul cWord x) :=
    (finite_mul_iff _ _ cWord_finite hx).mpr (by rwa [cWord_value])
  have hγn := (mul_nearest _ _ cWord_finite hx hgf).2
  rw [cWord_value] at hγn
  generalize hγd : Wasm.IEEE64.mul cWord x = γ at hgf hγn ⊢
  have hCgrid : OnGrid ((2 ^ 27 + 1) * value x) 0 := by
    obtain ⟨n, hn⟩ := onGrid_mono (onGrid_word x) (Nat.zero_le (gx x))
    exact ⟨(2 ^ 27 + 1) * n, by rw [hn]; push_cast; ring⟩
  have hε1h : |value γ - (2 ^ 27 + 1) * value x| ≤ 2 ^ L / 2 ^ 25 / 2 ^ 1074 := by
    by_cases hL24 : L < 24
    · have hsm : |(2 ^ 27 + 1) * value x| < 2 ^ 53 / 2 ^ 1074 := by
        rw [hCabs]
        have : (2 : ℝ) ^ (L + 1) / 2 ^ 1074 ≤ 2 ^ 25 / 2 ^ 1074 := two_pow_le _ _ (by omega)
        have h4 : (2 ^ 27 + 1 : ℝ) * (2 ^ 25 / 2 ^ 1074) < 2 ^ 53 / 2 ^ 1074 := by norm_num
        nlinarith
      rw [eq_of_nearest hγn (rep_of_grid hCgrid (by norm_num) hsm), sub_self, abs_zero]
      positivity
    · have h := nearest_half hγn hCvT (min (L - 24) 2045) (min_le_right _ _) (by
        rcases le_total (L - 24) 2045 with hm | hm
        · rw [min_eq_left hm, hCabs, show 53 + (L - 24) = 28 + (L + 1) by omega, pow_add,
            mul_div_assoc]
          have : (2 ^ 27 + 1 : ℝ) < 2 ^ 28 := by norm_num
          nlinarith
        · rw [min_eq_right hm]
          exact lt_of_lt_of_le hCvT (by rw [T_eq]; norm_num))
      refine h.trans ?_
      have h1 : (2 : ℝ) ^ min (L - 24) 2045 ≤ 2 ^ (L - 24) :=
        pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
      have e : (2 : ℝ) ^ L / 2 ^ 25 / 2 ^ 1074 = 2 ^ (L - 24) / 2 / 2 ^ 1074 := by
        rw [show L = (L - 24) + 24 by omega, pow_add, show L - 24 + 24 - 24 = L - 24 by omega]
        ring
      rw [e]
      gcongr
  have hL25 : (2 : ℝ) ^ L / 2 ^ 25 / 2 ^ 1074 = 2 ^ 27 * (2 ^ L / 2 ^ 52 / 2 ^ 1074) := by
    field_simp
  have hsmallε : (2 : ℝ) ^ L / 2 ^ 25 / 2 ^ 1074 ≤ |value x| := by
    have : (2 : ℝ) ^ L / 2 ^ 25 / 2 ^ 1074 ≤ 2 ^ L / 2 ^ 1074 := by
      rw [div_div, mul_comm, ← div_div]
      exact div_le_self hPL.le (by norm_num)
    linarith
  -- (2) `γ` lies at or above `2 ^ (λ + 27)`
  have hγge : 2 ^ (L + 27) / 2 ^ 1074 ≤ |value γ| := by
    have h1 : (2 ^ 27 + 1) * |value x| - |value γ| ≤ 2 ^ L / 2 ^ 25 / 2 ^ 1074 := by
      have := abs_sub_abs_le_abs_sub ((2 ^ 27 + 1) * value x) (value γ)
      rw [hCabs, abs_sub_comm] at this
      exact le_trans this hε1h
    have h2 : (2 : ℝ) ^ (L + 27) / 2 ^ 1074 = 2 ^ 27 * (2 ^ L / 2 ^ 1074) := by
      rw [pow_add]; ring
    nlinarith
  have hgxγ : L - 25 ≤ gx γ := by
    by_cases hL : L < 25
    · omega
    · apply gx_ge
      rw [show 52 + (L - 25) = L + 27 by omega]
      exact hγge
  -- (3) `δ = x - γ` is finite and nearest
  obtain ⟨hnγ, hnγv⟩ := F64Magnitude.negate_value γ hgf
  have e3 : value x - value γ = -(2 ^ 27 * value x) - (value γ - (2 ^ 27 + 1) * value x) := by ring
  have hxγb : |value x - value γ| ≤ 2 ^ 27 * |value x| + 2 ^ L / 2 ^ 25 / 2 ^ 1074 := by
    rw [e3]
    calc |-(2 ^ 27 * value x) - (value γ - (2 ^ 27 + 1) * value x)|
        ≤ |-(2 ^ 27 * value x)| + |value γ - (2 ^ 27 + 1) * value x| := abs_sub _ _
      _ ≤ 2 ^ 27 * |value x| + 2 ^ L / 2 ^ 25 / 2 ^ 1074 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 27)]; linarith
  have hxγT : |value x + value (Wasm.IEEE64.negate γ)| < T := by
    rw [hnγv, ← sub_eq_add_neg]; linarith
  have hdf : Finite (Wasm.IEEE64.sub x γ) := (Rounding.finite_add_iff _ _ hx hnγ).mpr hxγT
  have hdn : Nearest (Wasm.IEEE64.sub x γ) (value x - value γ) := by
    have := (add_nearest _ _ hx hnγ hdf).2
    rwa [hnγv, ← sub_eq_add_neg] at this
  have hrepε2 : Rep (value x - value γ - value (Wasm.IEEE64.sub x γ)) := by
    have := add_err x _ hx hnγ hdf
    rwa [hnγv, ← sub_eq_add_neg] at this
  have hxγT' : |value x - value γ| < T := by rwa [hnγv, ← sub_eq_add_neg] at hxγT
  generalize hδd : Wasm.IEEE64.sub x γ = δ at hdf hdn hrepε2 ⊢
  -- (4) `x - γ` lies at or above `2 ^ (λ + 27)`
  have h2L27 : (2 : ℝ) ^ (L + 27) / 2 ^ 1074 = 2 ^ 27 * (2 ^ L / 2 ^ 1074) := by
    rw [pow_add]; ring
  have hxγ : 2 ^ (L + 27) / 2 ^ 1074 ≤ |value x - value γ| := by
    have hlow : |-(2 ^ 27 * value x)| - |value γ - (2 ^ 27 + 1) * value x| ≤
        |value x - value γ| := by
      rw [e3]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 27)] at hlow
    rcases hbot with hpow | hstep'
    · -- `x` is a power of two, and `C x` is exact
      have hgv : OnGrid (value x) L := by
        rcases le_total 0 (value x) with hv | hv
        · rw [abs_of_nonneg hv] at hpow; exact ⟨1, by rw [hpow]; push_cast; ring⟩
        · rw [abs_of_nonpos hv] at hpow; exact ⟨-1, by push_cast; linarith⟩
      have hgC : OnGrid ((2 ^ 27 + 1) * value x) (L - 25) := by
        obtain ⟨n, hn⟩ := onGrid_mono hgv (Nat.sub_le L 25)
        exact ⟨(2 ^ 27 + 1) * n, by rw [hn]; push_cast; ring⟩
      have hrep : Rep ((2 ^ 27 + 1) * value x) := by
        apply rep_of_grid hgC (by omega)
        rw [hCabs, hpow]
        by_cases hL25' : 25 ≤ L
        · rw [show 53 + (L - 25) = 28 + L by omega, pow_add, mul_div_assoc]
          have : (2 ^ 27 + 1 : ℝ) < 2 ^ 28 := by norm_num
          nlinarith
        · rw [show L - 25 = 0 by omega]
          have : (2 : ℝ) ^ L / 2 ^ 1074 ≤ 2 ^ 24 / 2 ^ 1074 := two_pow_le _ _ (by omega)
          have h4 : (2 ^ 27 + 1 : ℝ) * (2 ^ 24 / 2 ^ 1074) < 2 ^ (53 + 0) / 2 ^ 1074 := by
            norm_num
          nlinarith
      rw [eq_of_nearest hγn hrep, show value x - (2 ^ 27 + 1) * value x = -(2 ^ 27 * value x) by
        ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 27), hpow, h2L27]
    · rw [h2L27]
      rw [hL25] at hε1h
      exact step_bound _ _ _ _ _ hlow hε1h hstep'
  -- (5) `δ` lies at or above `2 ^ (λ + 27)`
  have hLT2 : L + 27 ≤ 2097 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ 2 ^ (L + 27) / 2 ^ 1074 := two_pow_le _ _ (by omega)
    have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
    linarith
  have hδge : 2 ^ (L + 27) / 2 ^ 1074 ≤ |value δ| :=
    nearest_ge hdn (rep_pow _ hLT2) (by positivity) hxγ
  have hgxδ : L - 25 ≤ gx δ := by
    by_cases hL : L < 25
    · omega
    · apply gx_ge
      rw [show 52 + (L - 25) = L + 27 by omega]
      exact hδge
  -- (6) the error of `δ`, at most `2 ^ (λ - 26)` scaled units, 0 for `λ ≤ 25`
  have hxγtop : |value x - value γ| ≤ 2 ^ (L + 28) / 2 ^ 1074 := by
    have : (2 : ℝ) ^ (L + 28) / 2 ^ 1074 = 2 ^ 27 * (2 ^ (L + 1) / 2 ^ 1074) := by
      rw [show L + 28 = 27 + (L + 1) by ring, pow_add]; ring
    rw [this]
    nlinarith
  have hε2 : |value δ - (value x - value γ)| * 2 ^ 26 ≤ 2 ^ L / 2 ^ 1074 := by
    have hgrid0 : OnGrid (value x - value γ) 0 :=
      onGrid_sub (onGrid_mono (onGrid_word x) (Nat.zero_le _))
        (onGrid_mono (onGrid_word γ) (Nat.zero_le _))
    by_cases hL25' : L ≤ 25
    · have hrep := rep_of_grid_le hgrid0 (by norm_num) (by
        refine hxγtop.trans (two_pow_le _ _ (by omega)))
      rw [eq_of_nearest hdn hrep, sub_self, abs_zero, zero_mul]
      positivity
    · by_cases heq : |value x - value γ| = 2 ^ (L + 28) / 2 ^ 1074
      · have hLT3 : L + 28 ≤ 2097 := by
          by_contra hc
          have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ 2 ^ (L + 28) / 2 ^ 1074 := two_pow_le _ _ (by omega)
          have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
          linarith
        have hrep : Rep (value x - value γ) := by
          rcases le_total 0 (value x - value γ) with hv | hv
          · rw [abs_of_nonneg hv] at heq; rw [heq]; exact rep_pow _ (by omega)
          · rw [abs_of_nonpos hv] at heq
            rw [show value x - value γ = -(2 ^ (L + 28) / 2 ^ 1074) by linarith]
            exact rep_neg (rep_pow _ (by omega))
        rw [eq_of_nearest hdn hrep, sub_self, abs_zero, zero_mul]
        positivity
      · have hlt : |value x - value γ| < 2 ^ (53 + (L - 25)) / 2 ^ 1074 := by
          rw [show 53 + (L - 25) = L + 28 by omega]
          exact lt_of_le_of_ne hxγtop heq
        have h := nearest_half hdn hxγT' (L - 25) (by omega) hlt
        have e : (2 : ℝ) ^ (L - 25) / 2 / 2 ^ 1074 * 2 ^ 26 = 2 ^ L / 2 ^ 1074 := by
          rw [show L = (L - 25) + 25 by omega, pow_add, show L - 25 + 25 - 25 = L - 25 by omega]
          ring
        nlinarith
  -- (7) `hi = γ + δ` is exact by Sterbenz's lemma
  obtain ⟨hnδ, hnδv⟩ := F64Magnitude.negate_value δ hdf
  have hsmall : |value γ + value δ| ≤ 2 * |value x| := by
    have e : value γ + value δ = value x + (value δ - (value x - value γ)) := by ring
    rw [e]
    have := abs_add_le (value x) (value δ - (value x - value γ))
    have h1 : |value δ - (value x - value γ)| ≤ |value x| := by
      have : |value δ - (value x - value γ)| * 2 ^ 26 ≤ |value x| * 2 ^ 26 := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    linarith
  have h2L : 2 * |value x| ≤ 2 ^ (L + 27) / 2 ^ 1074 := by
    have : (2 : ℝ) ^ (L + 27) / 2 ^ 1074 = 2 ^ 26 * (2 ^ (L + 1) / 2 ^ 1074) := by
      rw [show L + 27 = 26 + (L + 1) by ring, pow_add]; ring
    rw [this]; nlinarith
  have hrephi : Rep (value γ + value δ) := by
    have := sub_rep γ _ hgf hnδ (by rw [hnδv, sub_neg_eq_add]; linarith)
      (by rw [hnδv, sub_neg_eq_add, abs_neg]; linarith)
    rwa [hnδv, sub_neg_eq_add] at this
  obtain ⟨hhf, hhv⟩ := add_exact γ δ hgf hdf hrephi
  have hgridhi : OnGrid (value (Wasm.IEEE64.add γ δ)) (L - 25) := by
    rw [hhv]
    exact onGrid_add (onGrid_mono (onGrid_word γ) hgxγ) (onGrid_mono (onGrid_word δ) hgxδ)
  generalize hhid : Wasm.IEEE64.add γ δ = hi at hhf hhv hgridhi ⊢
  -- (8) `lo = x - hi` is exact
  have hreplo : Rep (value x - value hi) := by
    rw [hhv, show value x - (value γ + value δ) = value x - value γ - value δ by ring]
    exact hrepε2
  obtain ⟨hlf, hlv⟩ := sub_exact x hi hx hhf hreplo
  have hlo : |value x - value hi| * 2 ^ 26 ≤ 2 ^ L / 2 ^ 1074 := by
    rw [hhv, show value x - (value γ + value δ) = -(value δ - (value x - value γ)) by ring, abs_neg]
    exact hε2
  have hsum2 : value hi + value (Wasm.IEEE64.sub x hi) = value x := by rw [hlv]; ring
  refine ⟨hhf, hlf, hsum2, hgridhi, ?_, ?_, by rw [hlv]; exact hlo⟩
  · exact hi_le _ _ L hgridhi (onGrid_mono (onGrid_word x) (Nat.zero_le _)) hlo hL2
  · rw [hlv]
    exact onGrid_sub (onGrid_word x) (onGrid_mono hgridhi hgL)

/-- A number on the grid `2 ^ g` and at most `2 ^ (g + 26)` units has at most 26 significant
bits. -/
theorem bits26_of (r : ℝ) (g : ℕ) (hg : OnGrid r g) (hb : |r| ≤ 2 ^ (g + 26) / 2 ^ 1074) :
    Bits 26 r := by
  obtain ⟨n, hn⟩ := hg
  have hU : (0 : ℝ) < 2 ^ g / 2 ^ 1074 := by positivity
  have hv : |r| = |(n : ℝ)| * (2 ^ g / 2 ^ 1074) := by
    rw [hn, show (n : ℝ) * 2 ^ g / 2 ^ 1074 = n * (2 ^ g / 2 ^ 1074) by ring, abs_mul,
      abs_of_pos hU]
  have e : (2 : ℝ) ^ (g + 26) / 2 ^ 1074 = 2 ^ 26 * (2 ^ g / 2 ^ 1074) := by
    rw [pow_add]; ring
  rw [hv, e] at hb
  have h1 : |(n : ℝ)| ≤ 2 ^ 26 := le_of_mul_le_mul_right hb hU
  have h2 : |n| ≤ 2 ^ 26 := by exact_mod_cast h1
  rcases lt_or_eq_of_le h2 with h | h
  · exact Exponent.bits_of_grid r g 26 n hn h
  · have hz : (2 : ℝ) ^ ((g : ℤ) + 26 - 1074) = 2 ^ (g + 26) / 2 ^ 1074 := by
      rw [Exponent.scaled_zpow]; push_cast; ring_nf
    rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 ^ 26) |>.mp h with h' | h'
    · refine ⟨1, (g : ℤ) + 26 - 1074, by norm_num, by omega, ?_⟩
      rw [hz, hn, h', pow_add]; push_cast; ring
    · refine ⟨-1, (g : ℤ) + 26 - 1074, by norm_num, by omega, ?_⟩
      rw [hz, hn, h', pow_add]; push_cast; ring

theorem split_zero (x : UInt64) (hx : Finite x) (hx0 : value x = 0) :
    Finite (splitW x).1 ∧ Finite (splitW x).2 ∧ value (splitW x).1 = 0 ∧
      value (splitW x).2 = 0 := by
  unfold splitW
  dsimp only
  obtain ⟨hgf, hgv⟩ := mul_exact cWord x cWord_finite hx (by rw [hx0, mul_zero]; exact rep_zero)
  rw [hx0, mul_zero] at hgv
  obtain ⟨hdf, hdv⟩ := sub_exact x _ hx hgf (by rw [hx0, hgv, sub_zero]; exact rep_zero)
  rw [hx0, hgv, sub_zero] at hdv
  obtain ⟨hhf, hhv⟩ := add_exact _ _ hgf hdf (by rw [hgv, hdv, add_zero]; exact rep_zero)
  rw [hgv, hdv, add_zero] at hhv
  obtain ⟨hlf, hlv⟩ := sub_exact x _ hx hhf (by rw [hx0, hhv, sub_zero]; exact rep_zero)
  rw [hx0, hhv, sub_zero] at hlv
  exact ⟨hhf, hlf, hhv, hlv⟩

theorem bits_zero : Bits 26 0 := ⟨0, -1074, by norm_num, le_rfl, by simp⟩

/-- Veltkamp's splitting of the program, for finite `x` with `(2 ^ 27 + 1) |x|` below the overflow
threshold: both parts are finite, `hi + lo = x`, each part has at most 26 significant bits, and
`|lo| ≤ 2 ^ -26 |x|`. -/
theorem split_splits (x : Float) (hx : Finite x.toBits) (hb : |val x| * (2 ^ 27 + 1) < overflow) :
    Splits (val x) (split x) := by
  obtain ⟨h1, h2⟩ := split_bits x
  unfold Splits val
  rw [h1, h2]
  by_cases hx0 : value x.toBits = 0
  · obtain ⟨hhf, hlf, hhv, hlv⟩ := split_zero x.toBits hx hx0
    refine ⟨hhf, hlf, by rw [hhv, hlv, hx0]; ring, ?_, ?_, by rw [hlv, hx0]; simp⟩
    · rw [hhv]; exact bits_zero
    · rw [hlv]; exact bits_zero
  · obtain ⟨hhf, hlf, hsum, hgh, hhb, hgl, hlb⟩ := split_spec x.toBits hx hx0 hb
    have hLg := lam_gx x.toBits hx0
    refine ⟨hhf, hlf, hsum, ?_, ?_, hlb.trans (lam_bounds x.toBits hx0).1⟩
    · by_cases hL : 25 ≤ lam x.toBits
      · exact bits26_of _ _ hgh (by rw [show lam x.toBits - 25 + 26 = lam x.toBits + 1 by omega]; exact hhb)
      · exact bits26_of _ _ hgh (hhb.trans (two_pow_le _ _ (by omega)))
    · apply bits26_of _ _ hgl
      have h3 : |value (splitW x.toBits).2| ≤ 2 ^ lam x.toBits / 2 ^ 26 / 2 ^ 1074 := by
        rw [div_div, mul_comm (2 ^ 26 : ℝ), ← div_div, le_div_iff₀ (by positivity)]
        exact hlb
      refine h3.trans ?_
      rw [div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms split_spec
#print axioms split_splits

end Library.Numerics.ErrorFree.SplitProof
