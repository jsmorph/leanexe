module

public import Library.Numerics.ErrorFree.Exponent
public import Library.Numerics.ErrorFree.Program
public import LeanExe.ProofKit.F64Bits
public import LeanExe.ProofKit.F64Source

@[expose] public section

/-!
The exactness of Fast2Sum and TwoSum, up to the overflow threshold.

`fast_two_sum`: when `a` lies on the grid of `b`, which holds when the exponent of `a` is at least
that of `b`, and the rounded sum `s` is finite, `z = s - a` and `t = b - z` are exact.  With `k` the
grid exponent of `b`, `a + b` lies on the grid `2 ^ k`.  Below `2 ^ (53 + k)` scaled units it is
exact, so `z = b` and `t = 0`.  Otherwise `s` lies on the grid `2 ^ (k + 1)`, and `s - a` is held
by a word: on that grid when `a` lies on it, with at most `2 |b|` in magnitude, and otherwise on the
grid `2 ^ k` with at most `|b| + 2 ^ k ≤ 2 ^ (53 + k)` scaled units, since then `a + b` lies below
`2 ^ (54 + k)` and `s` within `2 ^ k` of it.  `t` is the rounding error of `s`, which a word holds.

`two_sum`: Knuth's TwoSum is exact for finite `a` and `b` whose rounded sum `s` and difference
`s - b` are finite.  When `b` lies on the grid of `a`, its first steps are Fast2Sum of `b` and `a`.
Otherwise `|b| < |a|`; if `|s| < |b|` the sum is exact by Sterbenz's lemma, and otherwise Fast2Sum
of `s` and `-b` makes `s - a'` and `b - b'` exact, Sterbenz's lemma makes `a - a'` exact, and the sum
of the two corrections is the rounding error of `s`.  The finiteness of `s - b` is necessary: for
`a = 2 ^ 1024 - 2 ^ 971` and `b = -3 · 2 ^ 970`, `s = 2 ^ 1024 - 2 ^ 972` is finite and `s - b` is the
overflow threshold, so `a'` is infinite and the error NaN.  `two_sum_of_lt` derives it from
`|a| < 2 ^ 1024 - 2 ^ 971`.
-/

namespace Library.Numerics.ErrorFree.TwoSumProof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid Spec

set_option exponentiation.threshold 4096

theorem two_pow_le (j k : ℕ) (h : j ≤ k) : (2 : ℝ) ^ j / 2 ^ 1074 ≤ 2 ^ k / 2 ^ 1074 :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem rep_abs (w : UInt64) (hw : Finite w) : Rep |value w| := by
  rcases le_total 0 (value w) with h | h
  · rw [abs_of_nonneg h]; exact rep_word w hw
  · rw [abs_of_nonpos h]; exact rep_neg (rep_word w hw)

/-- A sum below the overflow threshold lies below `2 ^ 2098` scaled units, so a grid exponent `k`
with `2 ^ (53 + k)` scaled units at or below it is at most 2044. -/
theorem grid_top (y : ℝ) (k : ℕ) (hT : |y| < T) (h : 2 ^ (53 + k) / 2 ^ 1074 ≤ |y|) : k ≤ 2044 := by
  by_contra hc
  have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ 2 ^ (53 + k) / 2 ^ 1074 := two_pow_le _ _ (by omega)
  have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
  linarith

/-- Dekker's Fast2Sum on words: when `a` lies on the grid of `b` and `s = a + b` is finite,
`z = s - a` and `t = b - z` are exact, and `t` is the rounding error of `s`. -/
theorem fast_two_sum (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) (hg : OnGrid (value a) (gx b)) :
    Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) a) ∧
      value (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) a) = value (Wasm.IEEE64.add a b) - value a ∧
      Finite (Wasm.IEEE64.sub b (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) a)) ∧
      value (Wasm.IEEE64.sub b (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) a)) =
        value a + value b - value (Wasm.IEEE64.add a b) := by
  set s := Wasm.IEEE64.add a b with hsd
  obtain ⟨hT, hn⟩ := add_nearest a b ha hb hs
  have hgk := gx_le b hb
  have hsum : OnGrid (value a + value b) (gx b) := onGrid_add hg (onGrid_word b)
  have hδb : |value s - (value a + value b)| ≤ |value b| := by
    have h := hn a ha
    rwa [show value a - (value a + value b) = -value b by ring, abs_neg] at h
  have hz : Rep (value s - value a) := by
    by_cases hsmall : |value a + value b| < 2 ^ (53 + gx b) / 2 ^ 1074
    · rw [eq_of_nearest hn (rep_of_grid hsum hgk hsmall), add_sub_cancel_left]
      exact rep_word b hb
    · push Not at hsmall
      have hk := grid_top _ _ hT hsmall
      have hsge := nearest_ge hn (rep_pow (53 + gx b) (by omega)) (by positivity) hsmall
      have hgs : gx b + 1 ≤ gx s := gx_ge s (gx b + 1) (by rwa [show 52 + (gx b + 1) = 53 + gx b by ring])
      have hbl := word_lt b
      by_cases hga : gx b + 1 ≤ gx a
      · refine rep_of_grid (onGrid_sub (onGrid_mono (onGrid_word s) hgs)
          (onGrid_mono (onGrid_word a) hga)) (by omega) ?_
        have e : value s - value a = (value s - (value a + value b)) + value b := by ring
        rw [e]
        calc |(value s - (value a + value b)) + value b|
            ≤ |value s - (value a + value b)| + |value b| := abs_add_le _ _
          _ ≤ |value b| + |value b| := by linarith
          _ < 2 ^ (53 + gx b) / 2 ^ 1074 + 2 ^ (53 + gx b) / 2 ^ 1074 := by linarith
          _ = 2 ^ (53 + (gx b + 1)) / 2 ^ 1074 := by rw [show 53 + (gx b + 1) = 53 + gx b + 1 by ring, pow_succ]; ring
      · push Not at hga
        have hal : |value a| < 2 ^ (53 + gx b) / 2 ^ 1074 :=
          lt_of_lt_of_le (word_lt a) (two_pow_le _ _ (by omega))
        have hlt : |value a + value b| < 2 ^ (53 + (gx b + 1)) / 2 ^ 1074 := by
          calc |value a + value b| ≤ |value a| + |value b| := abs_add_le _ _
            _ < 2 ^ (53 + gx b) / 2 ^ 1074 + 2 ^ (53 + gx b) / 2 ^ 1074 := by linarith
            _ = 2 ^ (53 + (gx b + 1)) / 2 ^ 1074 := by rw [show 53 + (gx b + 1) = 53 + gx b + 1 by ring, pow_succ]; ring
        have hh := half_spacing a b ha hb hs (gx b + 1) (by omega) hlt
        refine rep_of_grid_le (onGrid_sub (onGrid_mono (onGrid_word s) (by omega)) hg) hk ?_
        have hbw := word_le b
        have e : value s - value a = (value s - (value a + value b)) + value b := by ring
        rw [e]
        calc |(value s - (value a + value b)) + value b|
            ≤ |value s - (value a + value b)| + |value b| := abs_add_le _ _
          _ ≤ 2 ^ (gx b + 1) / 2 / 2 ^ 1074 + (2 ^ 53 - 1) * 2 ^ gx b / 2 ^ 1074 := by linarith
          _ = 2 ^ (53 + gx b) / 2 ^ 1074 := by rw [pow_succ, pow_add]; ring
  obtain ⟨hzf, hzv⟩ := sub_exact s a hs ha hz
  have ht : Rep (value b - value (Wasm.IEEE64.sub s a)) := by
    rw [hzv, show value b - (value s - value a) = value a + value b - value s by ring]
    exact add_err a b ha hb hs
  obtain ⟨htf, htv⟩ := sub_exact b _ hb hzf ht
  refine ⟨hzf, hzv, htf, ?_⟩
  rw [htv, hzv]
  ring

/-- Knuth's TwoSum on words. -/
def twoSumW (a b : UInt64) : UInt64 × UInt64 :=
  let s := Wasm.IEEE64.add a b
  let a' := Wasm.IEEE64.sub s b
  let b' := Wasm.IEEE64.sub s a'
  let da := Wasm.IEEE64.sub a a'
  let db := Wasm.IEEE64.sub b b'
  (s, Wasm.IEEE64.add da db)

theorem gx_negate (b : UInt64) : gx (Wasm.IEEE64.negate b) = gx b := by
  unfold gx
  have he : Wasm.IEEE64.exponent b < 2 ^ 11 := Nat.mod_lt _ (by positivity)
  have hf : Wasm.IEEE64.fraction b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  rw [Wasm.IEEE64.negate, F64Source.exponent_encodeFinite _ _ _ he hf]

/-- Knuth's TwoSum on words: for finite `a` and `b` whose rounded sum `s` and difference `s - b`
are finite, the error is finite and `s + e = a + b`. -/
theorem two_sum (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b))
    (hs2 : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) b)) :
    Finite (twoSumW a b).2 ∧
      value (twoSumW a b).1 + value (twoSumW a b).2 = value a + value b := by
  unfold twoSumW
  dsimp only
  set s := Wasm.IEEE64.add a b with hsd
  set a' := Wasm.IEEE64.sub s b with ha'd
  have hδ := add_err a b ha hb hs
  by_cases hgb : OnGrid (value b) (gx a)
  · -- Fast2Sum of `b` and `a`
    have hsc : Wasm.IEEE64.add b a = s := F64NegateOps.add_comm b a
    obtain ⟨hzf, hzv, htf, htv⟩ := fast_two_sum b a hb ha (by rwa [hsc]) hgb
    rw [hsc] at hzf hzv htf htv
    -- `a' = s - b` exactly, `b' = b`, `da` is the error, `db = 0`
    obtain ⟨hbf, hbv⟩ := sub_exact s a' hs hzf (by rw [hzv, sub_sub_cancel]; exact rep_word b hb)
    rw [hzv, sub_sub_cancel] at hbv
    obtain ⟨hdbf, hdbv⟩ := sub_exact b _ hb hbf (by rw [hbv, sub_self]; exact rep_zero)
    rw [hbv, sub_self] at hdbv
    obtain ⟨hef, hev⟩ := add_exact _ _ htf hdbf (by rw [hdbv, add_zero]; exact rep_word _ htf)
    refine ⟨hef, ?_⟩
    rw [hev, hdbv, add_zero, htv]
    ring
  · -- `b` lies below the grid of `a`
    have hgba : gx b < gx a := by
      by_contra hc
      exact hgb (onGrid_mono (onGrid_word b) (by omega))
    have hga : OnGrid (value a) (gx b) := onGrid_mono (onGrid_word a) hgba.le
    have hea : 1 ≤ Wasm.IEEE64.exponent a := by unfold gx at hgba; omega
    have hba : |value b| < |value a| :=
      lt_of_lt_of_le (word_lt b) (le_trans (two_pow_le _ _ (by omega)) (word_ge a hea))
    obtain ⟨hT, hn⟩ := add_nearest a b ha hb hs
    by_cases hsb : |value s| < |value b|
    · -- the sum is exact by Sterbenz's lemma
      have hlt : |value a + value b| < |value b| := by
        by_contra hc
        push Not at hc
        exact absurd (nearest_ge hn (rep_abs b hb) (abs_nonneg _) hc) (not_le.mpr hsb)
      obtain ⟨hnb, hnbv⟩ := F64Magnitude.negate_value b hb
      have hrep : Rep (value a + value b) := by
        have := sub_rep a _ ha hnb (by rw [hnbv, sub_neg_eq_add]; linarith)
          (by rw [hnbv, sub_neg_eq_add, abs_neg]; linarith)
        rwa [hnbv, sub_neg_eq_add] at this
      have hsv : value s = value a + value b := eq_of_nearest hn hrep
      obtain ⟨haf, hav⟩ := sub_exact s b hs hb (by rw [hsv, add_sub_cancel_right]; exact rep_word a ha)
      rw [hsv, add_sub_cancel_right] at hav
      obtain ⟨hbf, hbv⟩ := sub_exact s a' hs haf (by rw [hsv, hav, add_sub_cancel_left]; exact rep_word b hb)
      rw [hsv, hav, add_sub_cancel_left] at hbv
      obtain ⟨hdaf, hdav⟩ := sub_exact a a' ha haf (by rw [hav, sub_self]; exact rep_zero)
      obtain ⟨hdbf, hdbv⟩ := sub_exact b _ hb hbf (by rw [hbv, sub_self]; exact rep_zero)
      rw [hav, sub_self] at hdav
      rw [hbv, sub_self] at hdbv
      obtain ⟨hef, hev⟩ := add_exact _ _ hdaf hdbf (by rw [hdav, hdbv, add_zero]; exact rep_zero)
      refine ⟨hef, ?_⟩
      rw [hev, hdav, hdbv, hsv]
      ring
    · -- Fast2Sum of `s` and `-b`
      push Not at hsb
      obtain ⟨hnb, hnbv⟩ := F64Magnitude.negate_value b hb
      have hgs : OnGrid (value s) (gx (Wasm.IEEE64.negate b)) := by
        rw [gx_negate b]
        exact onGrid_mono (onGrid_word s) (gx_le_of_abs s b hsb)
      obtain ⟨hzf, hzv, htf, htv⟩ := fast_two_sum s _ hs hnb hs2 hgs
      rw [← sub_eq, ← ha'd] at hzf hzv htf htv
      -- `b' = s - a'` exactly
      obtain ⟨hbf, hbv⟩ := sub_exact s a' hs hs2 (by
        rw [show value s - value a' = -(value (Wasm.IEEE64.sub a' s)) by rw [hzv]; ring]
        exact rep_neg (rep_word _ hzf))
      -- `db = b - b'` exactly
      have hdb : Rep (value b - value (Wasm.IEEE64.sub s a')) := by
        rw [hbv, show value b - (value s - value a') =
          -(value (Wasm.IEEE64.sub (Wasm.IEEE64.negate b) (Wasm.IEEE64.sub a' s))) by
            rw [htv, hnbv]; ring]
        exact rep_neg (rep_word _ htf)
      obtain ⟨hdbf, hdbv⟩ := sub_exact b _ hb hbf hdb
      -- `da = a - a'` exactly, by Sterbenz's lemma
      have hr1 := add_rel a b ha hb hs
      have hr2 := add_rel s _ hs hnb hs2
      rw [← hsd] at hr1
      rw [hnbv, ← sub_eq, ← ha'd] at hr2
      have hab2 : |value a + value b| ≤ 2 * |value a| := by
        have := abs_add_le (value a) (value b); linarith
      have hsb2 : |value s + -value b| ≤ 4 * |value a| := by
        have h1 := abs_add_le (value s) (-value b)
        rw [abs_neg] at h1
        have h2 : |value s| ≤ |value a + value b| + |value s - (value a + value b)| := by
          have := abs_add_le (value a + value b) (value s - (value a + value b))
          rwa [show value a + value b + (value s - (value a + value b)) = value s by ring] at this
        have h3 : 1 / 2 ^ 53 * |value a + value b| ≤ |value a + value b| := by
          have : (0 : ℝ) ≤ |value a + value b| := abs_nonneg _
          nlinarith [show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num]
        linarith
      have hd : |value a - value a'| ≤ 6 / 2 ^ 53 * |value a| := by
        have e : value a - value a' = (value a + value b - value s) +
            (value s + -value b - value a') := by ring
        rw [e]
        have hx := abs_add_le (value a + value b - value s) (value s + -value b - value a')
        rw [abs_sub_comm (value a + value b)] at hx
        rw [abs_sub_comm (value s + -value b)] at hx
        have h4 : 1 / 2 ^ 53 * |value a + value b| ≤ 2 / 2 ^ 53 * |value a| := by
          have := mul_le_mul_of_nonneg_left hab2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
          linarith
        have h5 : 1 / 2 ^ 53 * |value s + -value b| ≤ 4 / 2 ^ 53 * |value a| := by
          have := mul_le_mul_of_nonneg_left hsb2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
          linarith
        linarith
      have ha0 : 0 ≤ |value a| := abs_nonneg _
      have hsmall : 6 / 2 ^ 53 * |value a| ≤ |value a| / 2 := by
        have : (6 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
        nlinarith
      have ha'l : |value a| / 2 ≤ |value a'| := by
        have := abs_sub_abs_le_abs_sub (value a) (value a')
        linarith
      obtain ⟨hdaf, hdav⟩ := sub_exact a a' ha hs2
        (sub_rep a a' ha hs2 (by linarith) (by linarith))
      -- the error is the rounding error of `s`
      have hsum : value (Wasm.IEEE64.sub a a') + value (Wasm.IEEE64.sub b (Wasm.IEEE64.sub s a')) =
          value a + value b - value s := by
        rw [hdav, hdbv, hbv]; ring
      obtain ⟨hef, hev⟩ := add_exact _ _ hdaf hdbf (by rw [hsum]; exact hδ)
      refine ⟨hef, ?_⟩
      rw [hev, hsum]
      ring

/-- `twoSumW` needs no condition beyond the finiteness of `s` when `|a| < 2 ^ 1024 - 2 ^ 971`:
`s - b` then lies within `2 ^ 970` of `a`. -/
theorem sub_finite_of_lt (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) (hlt : |value a| < 2 ^ 1024 - 2 ^ 971) :
    Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add a b) b) := by
  obtain ⟨hnb, hnbv⟩ := F64Magnitude.negate_value b hb
  rw [sub_eq]
  apply (Rounding.finite_add_iff _ _ hs hnb).mpr
  obtain ⟨hT, -⟩ := add_nearest a b ha hb hs
  have hh := half_spacing a b ha hb hs 2045 le_rfl
    (lt_of_lt_of_le hT (by rw [T_eq]; norm_num))
  -- `a` lies at least one step below the largest finite value
  have hga := gx_le a ha
  have haM : |value a| ≤ 2 ^ 1024 - 2 ^ 972 := by
    by_cases h45 : gx a = 2045
    · obtain ⟨n, hn⟩ := onGrid_word a
      rw [h45] at hn
      have hU : (2 : ℝ) ^ 2045 / 2 ^ 1074 = 2 ^ 971 := by norm_num
      rw [mul_div_assoc, hU] at hn
      have hv : |value a| = |(n : ℝ)| * 2 ^ 971 := by
        rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 971)]
      have hn1 : |(n : ℝ)| < 2 ^ 53 - 1 := by
        have h' : |(n : ℝ)| * 2 ^ 971 < (2 ^ 53 - 1) * 2 ^ 971 := by
          rw [← hv]; linarith [show (2 : ℝ) ^ 1024 - 2 ^ 971 = (2 ^ 53 - 1) * 2 ^ 971 by norm_num]
        exact lt_of_mul_lt_mul_right h' (by positivity)
      have hn2 : |n| ≤ 2 ^ 53 - 2 := by
        have : |n| < 2 ^ 53 - 1 := by exact_mod_cast hn1
        omega
      have hn3 : |(n : ℝ)| ≤ 2 ^ 53 - 2 := by exact_mod_cast hn2
      rw [hv]
      calc |(n : ℝ)| * 2 ^ 971 ≤ (2 ^ 53 - 2) * 2 ^ 971 :=
            mul_le_mul_of_nonneg_right hn3 (by positivity)
        _ = 2 ^ 1024 - 2 ^ 972 := by norm_num
    · have := word_lt a
      have h2 : (2 : ℝ) ^ (53 + gx a) / 2 ^ 1074 ≤ 2 ^ (53 + 2044) / 2 ^ 1074 :=
        two_pow_le _ _ (by omega)
      have h3 : (2 : ℝ) ^ (53 + 2044) / 2 ^ 1074 ≤ 2 ^ 1024 - 2 ^ 972 := by norm_num
      linarith
  rw [hnbv]
  have e : value (Wasm.IEEE64.add a b) + -value b =
      value a + (value (Wasm.IEEE64.add a b) - (value a + value b)) := by ring
  rw [e, show F64PositiveRounding.overflowThreshold = 2 ^ 1024 - 2 ^ 970 from rfl]
  calc |value a + (value (Wasm.IEEE64.add a b) - (value a + value b))|
      ≤ |value a| + |value (Wasm.IEEE64.add a b) - (value a + value b)| := abs_add_le _ _
    _ ≤ (2 ^ 1024 - 2 ^ 972) + 2 ^ 2045 / 2 / 2 ^ 1074 := by linarith
    _ < 2 ^ 1024 - 2 ^ 970 := by norm_num

/-! ### The floats of the program -/

theorem twoSum_bits (a b : Float) :
    (twoSum a b).1.toBits = (twoSumW a.toBits b.toBits).1 ∧
      (twoSum a b).2.toBits = (twoSumW a.toBits b.toBits).2 := by
  simp only [twoSum, twoSumW, F64Bits.toBits_add, F64Bits.toBits_sub, and_self]

theorem val_add (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) :
    val (a + b) = rn (val a + val b) := by
  unfold val rn
  rw [F64Bits.toBits_add, Rounding.value_add _ _ ha hb]

/-- Knuth's TwoSum is an error-free transformation: for finite `a` and `b` whose rounded sum
`s = a + b` and difference `s - b` are finite, `s` is the nearest-even rounding of `a + b`, the
error `e` is finite, and `s + e = a + b`. -/
theorem twoSum_eft (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (hs2 : Finite (a + b - b).toBits) :
    Eft (val a + val b) (twoSum a b) := by
  obtain ⟨h1, h2⟩ := twoSum_bits a b
  rw [F64Bits.toBits_add] at hs
  rw [F64Bits.toBits_sub, F64Bits.toBits_add] at hs2
  obtain ⟨hef, hev⟩ := two_sum a.toBits b.toBits ha hb hs hs2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hs
  · show value (twoSum a b).1.toBits = _
    rw [h1]
    exact Rounding.value_add _ _ ha hb
  · rw [h2]; exact hef
  · unfold val; rw [h1, h2]; exact hev

/-- `twoSum_eft` for `|a|` below the largest finite value, with no condition on `s - b`. -/
theorem twoSum_eft_of_lt (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (hlt : |val a| < maxFinite) :
    Eft (val a + val b) (twoSum a b) := by
  refine twoSum_eft a b ha hb hs ?_
  rw [F64Bits.toBits_sub, F64Bits.toBits_add]
  rw [F64Bits.toBits_add] at hs
  exact sub_finite_of_lt _ _ ha hb hs hlt

theorem fastTwoSum_bits (a b : Float) :
    (fastTwoSum a b).1.toBits = Wasm.IEEE64.add a.toBits b.toBits ∧
      (fastTwoSum a b).2.toBits =
        Wasm.IEEE64.sub b.toBits (Wasm.IEEE64.sub (Wasm.IEEE64.add a.toBits b.toBits) a.toBits) := by
  simp only [fastTwoSum, F64Bits.toBits_add, F64Bits.toBits_sub, and_self]

/-- Dekker's Fast2Sum is an error-free transformation when `a` is an integer multiple of the
spacing of the binade of `b` and the rounded sum is finite. -/
theorem fastTwoSum_eft (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (hab : ∃ k : ℤ, val a = k * ulp (val b)) :
    Eft (val a + val b) (fastTwoSum a b) := by
  obtain ⟨h1, h2⟩ := fastTwoSum_bits a b
  rw [F64Bits.toBits_add] at hs
  have hg : OnGrid (value a.toBits) (gx b.toBits) := (Exponent.onGrid_iff _ _).mpr hab
  obtain ⟨-, -, htf, htv⟩ := fast_two_sum _ _ ha hb hs hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hs
  · show value (fastTwoSum a b).1.toBits = _
    rw [h1]
    exact Rounding.value_add _ _ ha hb
  · rw [h2]; exact htf
  · unfold val; rw [h1, h2, htv]; ring

/-- `fastTwoSum_eft` when the exponent of `a` is at least that of `b`. -/
theorem fastTwoSum_eft_of_expo (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (hab : expo (val b) ≤ expo (val a)) :
    Eft (val a + val b) (fastTwoSum a b) := by
  apply fastTwoSum_eft a b ha hb hs
  show ∃ k : ℤ, value a.toBits = k * ulp (value b.toBits)
  rw [← Exponent.onGrid_iff]
  unfold val at hab
  rw [Exponent.expo_value, Exponent.expo_value] at hab
  exact onGrid_mono (onGrid_word _) (by omega)

/-- `fastTwoSum_eft` when `|b| ≤ |a|`. -/
theorem fastTwoSum_eft_of_abs (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (hab : |val b| ≤ |val a|) :
    Eft (val a + val b) (fastTwoSum a b) := by
  apply fastTwoSum_eft a b ha hb hs
  show ∃ k : ℤ, value a.toBits = k * ulp (value b.toBits)
  rw [← Exponent.onGrid_iff]
  exact onGrid_mono (onGrid_word _) (gx_le_of_abs _ _ hab)

#print axioms fast_two_sum
#print axioms two_sum
#print axioms twoSum_eft
#print axioms twoSum_eft_of_lt
#print axioms fastTwoSum_eft
#print axioms fastTwoSum_eft_of_expo
#print axioms fastTwoSum_eft_of_abs

end Library.Numerics.ErrorFree.TwoSumProof
