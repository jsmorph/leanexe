module

public import Library.Numerics.ErrorFree.Split
public import Library.Numerics.ErrorFree.Product

@[expose] public section

/-!
Dekker's product.  With `a = ah + al` and `b = bh + bl` from Veltkamp's splitting, `λa` and `λb`
the leading bits of `|a|` and `|b|` in units of `2 ^ -1074`, and `P = 2 ^ (λa + λb)` units of
`2 ^ -2148`, the splitting places `ah` on the grid `2 ^ (λa - 25)`, `al` on the grid of `a` with
`|al| ≤ 2 ^ (λa - 26)`, and so for `b`.  Under the exponent condition `gx a + gx b ≥ 1074`, every
product of parts lies on a grid of at least `2 ^ 1074` units of `2 ^ -2148`, the least subnormal,
with fewer than `2 ^ 53` steps, so each is exact.  `p` is the nearest word to `a b`, at least `P`,
so it lies on the grid `2 ^ (λa + λb - 52)`, and `|a b - p| ≤ 2 ^ -52 P`.  The partial sums
`t1 = ah bh - p`, `t2 = t1 + ah bl = a b - p - al bh - al bl`, `t3 = t2 + al bh = a b - p - al bl`,
and `e = t3 + al bl = a b - p` then lie on the grids of their terms below `2 ^ 53` steps:
`|t1| ≤ (2 ^ -24 + 2 ^ -51) P` on `2 ^ (λa + λb - 52)`, `|t2| ≤ (2 ^ -25 + 2 ^ -51) P` and
`|t3| ≤ 2 ^ -51 P` on `2 ^ (λa + λb - 77)` at least, and `|e| ≤ 2 ^ -52 P` on
`2 ^ (gx a + gx b)`, at least `2 ^ (λa + λb - 104)`.  So every sum is exact and `p + e = a b`.
-/

namespace Library.Numerics.ErrorFree.TwoProductProof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid RoundingMul Product SplitProof Spec

set_option exponentiation.threshold 4096

/-- Dekker's product on words. -/
def twoProductW (a b : UInt64) : UInt64 × UInt64 :=
  let p := Wasm.IEEE64.mul a b
  let ah := (splitW a).1
  let al := (splitW a).2
  let bh := (splitW b).1
  let bl := (splitW b).2
  let t1 := Wasm.IEEE64.sub (Wasm.IEEE64.mul ah bh) p
  let t2 := Wasm.IEEE64.add t1 (Wasm.IEEE64.mul ah bl)
  let t3 := Wasm.IEEE64.add t2 (Wasm.IEEE64.mul al bh)
  (p, Wasm.IEEE64.add t3 (Wasm.IEEE64.mul al bl))

theorem twoProduct_bits (a b : Float) :
    (twoProduct a b).1.toBits = (twoProductW a.toBits b.toBits).1 ∧
      (twoProduct a b).2.toBits = (twoProductW a.toBits b.toBits).2 := by
  obtain ⟨ha1, ha2⟩ := split_bits a
  obtain ⟨hb1, hb2⟩ := split_bits b
  unfold twoProduct twoProductW
  simp only [F64Bits.toBits_add, F64Bits.toBits_sub, F64Bits.toBits_mul, ha1, ha2, hb1, hb2,
    and_self]

theorem pow_lt2 {n m : ℕ} (h : n < m) : (2 : ℝ) ^ n / 2 ^ 2148 < 2 ^ m / 2 ^ 2148 :=
  div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) h) (by positivity)

theorem pow_le2 {n m : ℕ} (h : n ≤ m) : (2 : ℝ) ^ n / 2 ^ 2148 ≤ 2 ^ m / 2 ^ 2148 :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem scaled_mul (i j : ℕ) :
    (2 : ℝ) ^ i / 2 ^ 1074 * (2 ^ j / 2 ^ 1074) = 2 ^ (i + j) / 2 ^ 2148 := by
  rw [pow_add, show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add]]
  ring

/-- A product of finite words on grids whose exponents sum to at least 1074, below `2 ^ 53` steps
of the product grid and below the threshold, is exact. -/
theorem mul_exact_grid (x y : UInt64) (hx : Finite x) (hy : Finite y) (i j : ℕ)
    (hgx : OnGrid (value x) i) (hgy : OnGrid (value y) j) (hj : 1074 ≤ i + j)
    (hb : |value x * value y| < 2 ^ (53 + (i + j)) / 2 ^ 2148) (hT : |value x * value y| < T) :
    Finite (Wasm.IEEE64.mul x y) ∧ value (Wasm.IEEE64.mul x y) = value x * value y :=
  mul_exact x y hx hy (rep_of_grid2 (onGrid2_mul hgx hgy) hj hb hT)

/-- A sum of finite words on a grid of at least `2 ^ 1074` units of `2 ^ -2148` with fewer than
`2 ^ 53` steps, below the threshold, is exact. -/
theorem add_exact_grid (x y : UInt64) (hx : Finite x) (hy : Finite y) (j : ℕ)
    (hg : OnGrid2 (value x + value y) j) (hj : 1074 ≤ j)
    (hb : |value x + value y| < 2 ^ (53 + j) / 2 ^ 2148) (hT : |value x + value y| < T) :
    Finite (Wasm.IEEE64.add x y) ∧ value (Wasm.IEEE64.add x y) = value x + value y :=
  add_exact x y hx hy (rep_of_grid2 hg hj hb hT)

theorem sub_exact_grid (x y : UInt64) (hx : Finite x) (hy : Finite y) (j : ℕ)
    (hg : OnGrid2 (value x - value y) j) (hj : 1074 ≤ j)
    (hb : |value x - value y| < 2 ^ (53 + j) / 2 ^ 2148) (hT : |value x - value y| < T) :
    Finite (Wasm.IEEE64.sub x y) ∧ value (Wasm.IEEE64.sub x y) = value x - value y :=
  sub_exact x y hx hy (rep_of_grid2 hg hj hb hT)

/-- The leading bit of a normal word's magnitude is `52 + gx`. -/
theorem lam_normal (x : UInt64) (he : 1 ≤ Wasm.IEEE64.exponent x) : lam x = 52 + gx x := by
  have h1 := word_ge x he
  have h2 := word_lt x
  rw [F64RoundNearest.abs_value] at h1 h2
  have h1' : 2 ^ (52 + gx x) ≤ Wasm.IEEE64.scaledMagnitude x := by
    have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 1074)).mp h1
    exact_mod_cast this
  have h2' : Wasm.IEEE64.scaledMagnitude x < 2 ^ (52 + gx x + 1) := by
    have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 1074)).mp h2
    rw [show 52 + gx x + 1 = 53 + gx x by ring]
    exact_mod_cast this
  exact log2_eq _ _ h1' h2'

/-- Under the exponent condition, the leading bits of nonzero operands sum to at least 1126. -/
theorem lam_sum (a b : UInt64) (hab : 1074 ≤ gx a + gx b) : 1126 ≤ lam a + lam b := by
  have ea : gx a = 0 ∨ 1 ≤ Wasm.IEEE64.exponent a := by unfold gx; omega
  have eb : gx b = 0 ∨ 1 ≤ Wasm.IEEE64.exponent b := by unfold gx; omega
  rcases ea with ha | ha
  · have hb' : 1 ≤ Wasm.IEEE64.exponent b := by unfold gx at hab ha; omega
    rw [lam_normal b hb']; omega
  · rcases eb with hb | hb
    · rw [lam_normal a ha]; omega
    · rw [lam_normal a ha, lam_normal b hb]; omega

/-- The magnitudes of the products of the parts, in units of `P = Pa Pb`. -/
theorem part_bounds (ah al bh bl Pa Pb : ℝ) (hah : |ah| ≤ 2 * Pa) (hal : |al| * 2 ^ 26 ≤ Pa)
    (hbh : |bh| ≤ 2 * Pb) (hbl : |bl| * 2 ^ 26 ≤ Pb) (hPa : 0 < Pa) (_hPb : 0 < Pb) :
    |ah * bh| ≤ 4 * (Pa * Pb) ∧ |ah * bl| ≤ 2 / 2 ^ 26 * (Pa * Pb) ∧
      |al * bh| ≤ 2 / 2 ^ 26 * (Pa * Pb) ∧ |al * bl| ≤ 1 / 2 ^ 52 * (Pa * Pb) := by
  have hal' : |al| ≤ Pa / 2 ^ 26 := by rw [le_div_iff₀ (by positivity)]; exact hal
  have hbl' : |bl| ≤ Pb / 2 ^ 26 := by rw [le_div_iff₀ (by positivity)]; exact hbl
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |ah| * |bh| ≤ (2 * Pa) * (2 * Pb) :=
          mul_le_mul hah hbh (abs_nonneg _) (by positivity)
      _ = 4 * (Pa * Pb) := by ring
  · calc |ah| * |bl| ≤ (2 * Pa) * (Pb / 2 ^ 26) :=
          mul_le_mul hah hbl' (abs_nonneg _) (by positivity)
      _ = 2 / 2 ^ 26 * (Pa * Pb) := by ring
  · calc |al| * |bh| ≤ (Pa / 2 ^ 26) * (2 * Pb) :=
          mul_le_mul hal' hbh (abs_nonneg _) (by positivity)
      _ = 2 / 2 ^ 26 * (Pa * Pb) := by ring
  · calc |al| * |bl| ≤ (Pa / 2 ^ 26) * (Pb / 2 ^ 26) :=
          mul_le_mul hal' hbl' (abs_nonneg _) (by positivity)
      _ = 1 / 2 ^ 52 * (Pa * Pb) := by ring

/-- `2 ^ n` units of `2 ^ -2148` as a multiple of `P = 2 ^ m` units. -/
theorem pow_rel (n m : ℕ) (k : ℕ) (h : n + k = m) :
    (2 : ℝ) ^ n / 2 ^ 2148 = 1 / 2 ^ k * (2 ^ m / 2 ^ 2148) := by
  rw [← h, pow_add]; field_simp

theorem pow_rel_up (n m : ℕ) (k : ℕ) (h : m + k = n) :
    (2 : ℝ) ^ n / 2 ^ 2148 = 2 ^ k * (2 ^ m / 2 ^ 2148) := by
  rw [← h, pow_add]; ring

theorem pow2148_eq (n : ℕ) (h : 1074 ≤ n) : (2 : ℝ) ^ n / 2 ^ 2148 = 2 ^ (n - 1074) / 2 ^ 1074 := by
  rw [show (2 : ℝ) ^ n = 2 ^ (n - 1074) * 2 ^ 1074 by rw [← pow_add, Nat.sub_add_cancel h],
    show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add]]
  field_simp

theorem abs_sub3 (x y z w : ℝ) : |x - (y + z + w)| ≤ |x| + |y| + |z| + |w| := by
  have h1 := abs_sub x (y + z + w)
  have h2 := abs_add_le (y + z) w
  have h3 := abs_add_le y z
  linarith

theorem abs_sub2 (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  have h1 := abs_sub (x - y) z
  have h2 := abs_sub x y
  linarith

theorem scale_le (c d P : ℝ) (hP : 0 ≤ P) (h : c ≤ d) : c * P ≤ d * P :=
  mul_le_mul_of_nonneg_right h hP

theorem scale_lt (c d P : ℝ) (hP : 0 < P) (h : c < d) : c * P < d * P :=
  mul_lt_mul_of_pos_right h hP

/-- The partial sums of Dekker's product: with `X = a b - p`, `hh - p = X - (hl + lh + ll)`, the
bounds of the products in units of `P`, and grids of at least `2 ^ 1074` units of `2 ^ -2148` whose
`2 ^ 53` steps exceed the bounds, `((hh - p) + hl) + lh) + ll` is computed exactly and equals `X`. -/
theorem dekker_tail (hh hl lh ll p : UInt64) (fhh : Finite hh) (fhl : Finite hl) (flh : Finite lh)
    (fll : Finite ll) (fp : Finite p) (P X : ℝ) (hP : 0 < P) (hT : P < T)
    (e1 : value hh - value p = X - (value hl + value lh + value ll))
    (bX : |X| ≤ 1 / 2 ^ 52 * P) (bhl : |value hl| ≤ 2 / 2 ^ 26 * P)
    (blh : |value lh| ≤ 2 / 2 ^ 26 * P) (bll : |value ll| ≤ 1 / 2 ^ 52 * P)
    (j1 j2 j3 j4 : ℕ) (g1 : OnGrid2 (value hh - value p) j1) (g2 : OnGrid2 (value hl) j2)
    (g3 : OnGrid2 (value lh) j3) (g4 : OnGrid2 X j4)
    (k1 : 1074 ≤ j1) (k2 : 1074 ≤ j2) (k3 : 1074 ≤ j3) (k4 : 1074 ≤ j4)
    (t1 : 2 * P ≤ 2 ^ (53 + j1) / 2 ^ 2148)
    (t2 : 1 / 2 ^ 24 * P ≤ 2 ^ (53 + min j1 j2) / 2 ^ 2148)
    (t3 : 1 / 2 ^ 24 * P ≤ 2 ^ (53 + min (min j1 j2) j3) / 2 ^ 2148)
    (t4 : 1 / 2 ^ 51 * P ≤ 2 ^ (53 + j4) / 2 ^ 2148) :
    Finite (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) ∧
      value (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) =
        X := by
  have hlowT : ∀ r : ℝ, |r| ≤ P → |r| < T := fun r hr => by linarith
  -- `t1`
  have bt1 : |value hh - value p| ≤ (2 / 2 ^ 52 + 4 / 2 ^ 26) * P := by
    rw [e1]
    have := abs_sub3 X (value hl) (value lh) (value ll)
    linarith
  have c1 : (2 / 2 ^ 52 + 4 / 2 ^ 26) * P ≤ 1 * P := scale_le _ _ P hP.le (by norm_num)
  have c1' : (2 / 2 ^ 52 + 4 / 2 ^ 26) * P < 2 * P := scale_lt _ _ P hP (by norm_num)
  obtain ⟨ft1, vt1⟩ := sub_exact_grid hh p fhh fp j1 g1 k1 (lt_of_le_of_lt bt1 (lt_of_lt_of_le c1' t1))
    (hlowT _ (by linarith))
  generalize Wasm.IEEE64.sub hh p = w1 at ft1 vt1
  -- `t2`
  have e2 : value w1 + value hl = X - value lh - value ll := by rw [vt1, e1]; ring
  have bt2 : |X - value lh - value ll| ≤ (2 / 2 ^ 52 + 2 / 2 ^ 26) * P := by
    have := abs_sub2 X (value lh) (value ll)
    linarith
  have c2 : (2 / 2 ^ 52 + 2 / 2 ^ 26) * P ≤ 1 * P := scale_le _ _ P hP.le (by norm_num)
  have c2' : (2 / 2 ^ 52 + 2 / 2 ^ 26) * P < 1 / 2 ^ 24 * P := scale_lt _ _ P hP (by norm_num)
  have gw1 : OnGrid2 (value w1) j1 := by rw [vt1]; exact g1
  have gs2 : OnGrid2 (value w1 + value hl) (min j1 j2) :=
    onGrid2_add (onGrid2_mono gw1 (min_le_left _ _)) (onGrid2_mono g2 (min_le_right _ _))
  obtain ⟨ft2, vt2⟩ := add_exact_grid w1 hl ft1 fhl (min j1 j2) gs2 (le_min k1 k2)
    (by rw [e2]; exact lt_of_le_of_lt bt2 (lt_of_lt_of_le c2' t2))
    (by rw [e2]; exact hlowT _ (by linarith))
  have gw2 : OnGrid2 (value (Wasm.IEEE64.add w1 hl)) (min j1 j2) := by rw [vt2]; exact gs2
  rw [e2] at vt2
  generalize Wasm.IEEE64.add w1 hl = w2 at ft2 vt2 gw2
  -- `t3`
  have e3 : value w2 + value lh = X - value ll := by rw [vt2]; ring
  have bt3 : |X - value ll| ≤ (2 / 2 ^ 52) * P := by
    have := abs_sub X (value ll)
    linarith
  have c3 : (2 / 2 ^ 52) * P ≤ 1 * P := scale_le _ _ P hP.le (by norm_num)
  have c3' : (2 / 2 ^ 52) * P < 1 / 2 ^ 24 * P := scale_lt _ _ P hP (by norm_num)
  have gs3 : OnGrid2 (value w2 + value lh) (min (min j1 j2) j3) :=
    onGrid2_add (onGrid2_mono gw2 (min_le_left _ _)) (onGrid2_mono g3 (min_le_right _ _))
  obtain ⟨ft3, vt3⟩ := add_exact_grid w2 lh ft2 flh (min (min j1 j2) j3) gs3
    (le_min (le_min k1 k2) k3)
    (by rw [e3]; exact lt_of_le_of_lt bt3 (lt_of_lt_of_le c3' t3))
    (by rw [e3]; exact hlowT _ (by linarith))
  rw [e3] at vt3
  generalize Wasm.IEEE64.add w2 lh = w3 at ft3 vt3
  -- `e`
  have e4 : value w3 + value ll = X := by rw [vt3]; ring
  have c4 : 1 / 2 ^ 52 * P ≤ 1 * P := scale_le _ _ P hP.le (by norm_num)
  have c4' : 1 / 2 ^ 52 * P < 1 / 2 ^ 51 * P := scale_lt _ _ P hP (by norm_num)
  obtain ⟨fe, ve⟩ := add_exact_grid w3 ll ft3 fll j4 (by rw [e4]; exact g4) k4
    (by rw [e4]; exact lt_of_le_of_lt bX (lt_of_lt_of_le c4' t4))
    (by rw [e4]; exact hlowT _ (by linarith))
  exact ⟨fe, by rw [ve, e4]⟩

/-- Dekker's product on words is exact under the exponent condition, for nonzero finite operands
whose splittings and products of high parts stay below the overflow threshold. -/
theorem two_product (a b : UInt64) (ha : Finite a) (hb : Finite b) (ha0 : value a ≠ 0)
    (hb0 : value b ≠ 0) (hsa : |value a| * (2 ^ 27 + 1) < T) (hsb : |value b| * (2 ^ 27 + 1) < T)
    (hprod : |value a * value b| * (1 + 1 / 2 ^ 26) ^ 2 < T) (hexp : 1074 ≤ gx a + gx b) :
    Finite (twoProductW a b).1 ∧ Finite (twoProductW a b).2 ∧
      value (twoProductW a b).1 + value (twoProductW a b).2 = value a * value b := by
  unfold twoProductW
  dsimp only
  obtain ⟨fah, fal, sa, gah, bah, gal, bal⟩ := split_spec a ha ha0 hsa
  obtain ⟨fbh, fbl, sb, gbh, bbh, gbl, bbl⟩ := split_spec b hb hb0 hsb
  obtain ⟨hA1, hA2⟩ := lam_bounds a ha0
  obtain ⟨hB1, hB2⟩ := lam_bounds b hb0
  have hLa := lam_gx a ha0
  have hLb := lam_gx b hb0
  have hGa := gx_le_lam a ha0
  have hGb := gx_le_lam b hb0
  have hAB := lam_sum a b hexp
  have hNa : gx a = 0 ∨ lam a = 52 + gx a := by
    by_cases he : Wasm.IEEE64.exponent a = 0
    · left; unfold gx; omega
    · right; exact lam_normal a (by omega)
  have hNb : gx b = 0 ∨ lam b = 52 + gx b := by
    by_cases he : Wasm.IEEE64.exponent b = 0
    · left; unfold gx; omega
    · right; exact lam_normal b (by omega)
  generalize (splitW a).1 = ah at fah sa gah bah ⊢
  generalize (splitW a).2 = al at fal sa gal bal ⊢
  generalize (splitW b).1 = bh at fbh sb gbh bbh ⊢
  generalize (splitW b).2 = bl at fbl sb gbl bbl ⊢
  generalize lam a = A at hA1 hA2 hLa hGa hAB hNa gah bah bal
  generalize lam b = B at hB1 hB2 hLb hGb hAB hNb gbh bbh bbl
  -- units
  obtain ⟨Pa, hPad⟩ : ∃ Pa : ℝ, Pa = 2 ^ A / 2 ^ 1074 := ⟨_, rfl⟩
  obtain ⟨Pb, hPbd⟩ : ∃ Pb : ℝ, Pb = 2 ^ B / 2 ^ 1074 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 2 ^ (A + B) / 2 ^ 2148 := ⟨_, rfl⟩
  have hPa : 0 < Pa := by rw [hPad]; positivity
  have hPb : 0 < Pb := by rw [hPbd]; positivity
  have hPp : 0 < P := by rw [hPd]; positivity
  have hP : Pa * Pb = P := by rw [hPad, hPbd, hPd]; exact scaled_mul A B
  rw [← hPad] at hA1 bal
  rw [← hPbd] at hB1 bbl
  rw [show (2 : ℝ) ^ (A + 1) / 2 ^ 1074 = 2 * Pa by rw [hPad, pow_succ]; ring] at bah hA2
  rw [show (2 : ℝ) ^ (B + 1) / 2 ^ 1074 = 2 * Pb by rw [hPbd, pow_succ]; ring] at bbh hB2
  obtain ⟨phh, phl, plh, pll⟩ := part_bounds _ _ _ _ Pa Pb bah bal bbh bbl hPa hPb
  rw [hP] at phh phl plh pll
  have hexpand : value a * value b = value ah * value bh + value ah * value bl +
      value al * value bh + value al * value bl := by rw [← sa, ← sb]; ring
  -- the exact product
  have hab1 : P ≤ |value a * value b| := by
    rw [abs_mul, ← hP]; exact mul_le_mul hA1 hB1 hPb.le (abs_nonneg _)
  have hab2 : |value a * value b| < 4 * P := by
    rw [abs_mul, ← hP]
    calc |value a| * |value b| < (2 * Pa) * (2 * Pb) :=
          mul_lt_mul'' hA2 hB2 (abs_nonneg _) (abs_nonneg _)
      _ = 4 * (Pa * Pb) := by ring
  have hTab : |value a * value b| < T := by
    have : |value a * value b| ≤ |value a * value b| * (1 + 1 / 2 ^ 26) ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg _) (by norm_num)
    linarith
  -- `|ah| ≤ (1 + 2 ^ -26) |a|`, and so for `b`
  have hahA : |value ah| ≤ (1 + 1 / 2 ^ 26) * |value a| := by
    have h1 : |value ah| ≤ |value a| + |value al| := by
      have := abs_sub (value a) (value al)
      rwa [show value a - value al = value ah by rw [← sa]; ring] at this
    have h2 : |value al| ≤ |value a| / 2 ^ 26 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hbhB : |value bh| ≤ (1 + 1 / 2 ^ 26) * |value b| := by
    have h1 : |value bh| ≤ |value b| + |value bl| := by
      have := abs_sub (value b) (value bl)
      rwa [show value b - value bl = value bh by rw [← sb]; ring] at this
    have h2 : |value bl| ≤ |value b| / 2 ^ 26 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hhhT : |value ah * value bh| < T := by
    rw [abs_mul]
    calc |value ah| * |value bh| ≤ ((1 + 1 / 2 ^ 26) * |value a|) * ((1 + 1 / 2 ^ 26) * |value b|) :=
          mul_le_mul hahA hbhB (abs_nonneg _) (by positivity)
      _ = |value a * value b| * (1 + 1 / 2 ^ 26) ^ 2 := by rw [abs_mul]; ring
      _ < T := hprod
  have hlowT : ∀ r : ℝ, |r| ≤ P → |r| < T := fun r hr => by linarith
  -- thresholds as multiples of `P`
  have thr : ∀ G c : ℕ, c ≤ A + B → A + B - c ≤ 53 + G → P / 2 ^ c ≤ 2 ^ (53 + G) / 2 ^ 2148 := by
    intro G c hc hG
    rw [show P / 2 ^ c = 2 ^ (A + B - c) / 2 ^ 2148 by
      rw [pow_rel (A + B - c) (A + B) c (by omega), hPd]; ring]
    exact pow_le2 hG
  have c24 : 2 / 2 ^ 26 * P < P / 2 ^ 24 := by
    have : (2 : ℝ) / 2 ^ 26 < 1 / 2 ^ 24 := by norm_num
    calc 2 / 2 ^ 26 * P < 1 / 2 ^ 24 * P := mul_lt_mul_of_pos_right this hPp
      _ = P / 2 ^ 24 := by ring
  -- the products of the parts are exact
  obtain ⟨fhh, vhh⟩ := mul_exact_grid ah bh fah fbh (A - 25) (B - 25) gah gbh (by omega)
    (lt_of_le_of_lt phh (by
      rw [show 4 * P = 2 ^ (A + B + 2) / 2 ^ 2148 by
        rw [pow_rel_up (A + B + 2) (A + B) 2 rfl, hPd]; ring]
      exact pow_lt2 (by omega))) hhhT
  obtain ⟨fhl, vhl⟩ := mul_exact_grid ah bl fah fbl (A - 25) (gx b) gah gbl (by omega)
    (lt_of_le_of_lt phl (lt_of_lt_of_le c24 (thr _ 24 (by omega) (by omega))))
    (hlowT _ (phl.trans (by nlinarith)))
  obtain ⟨flh, vlh⟩ := mul_exact_grid al bh fal fbh (gx a) (B - 25) gal gbh (by omega)
    (lt_of_le_of_lt plh (lt_of_lt_of_le c24 (thr _ 24 (by omega) (by omega))))
    (hlowT _ (plh.trans (by nlinarith)))
  obtain ⟨fll, vll⟩ := mul_exact_grid al bl fal fbl (gx a) (gx b) gal gbl hexp
    (lt_of_le_of_lt pll (lt_of_lt_of_le (by
      have : (1 : ℝ) / 2 ^ 52 < 1 / 2 ^ 51 := by norm_num
      calc 1 / 2 ^ 52 * P < 1 / 2 ^ 51 * P := mul_lt_mul_of_pos_right this hPp
        _ = P / 2 ^ 51 := by ring) (thr _ 51 (by omega) (by omega))))
    (hlowT _ (pll.trans (by nlinarith)))
  -- `p`: finite, nearest, on the grid `2 ^ (λa + λb - 52)`, within `2 ^ -52 P` of `a b`
  have hpf : Finite (Wasm.IEEE64.mul a b) := (finite_mul_iff a b ha hb).mpr hTab
  have hpn := (mul_nearest a b ha hb hpf).2
  have hP1 : P = 2 ^ (A + B - 1074) / 2 ^ 1074 := by rw [hPd, pow2148_eq _ (by omega)]
  have hAB2 : A + B - 1074 ≤ 2097 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ P := by
      rw [hP1]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
    linarith
  have hpge : P ≤ |value (Wasm.IEEE64.mul a b)| :=
    nearest_ge hpn (by rw [hP1]; exact rep_pow _ hAB2) hPp.le hab1
  have hgp : A + B - 1126 ≤ gx (Wasm.IEEE64.mul a b) := by
    apply gx_ge
    rw [show 52 + (A + B - 1126) = A + B - 1074 by omega, ← hP1]
    exact hpge
  have gp : OnGrid2 (value (Wasm.IEEE64.mul a b)) (A + B - 52) := by
    have := onGrid2_of (onGrid_mono (onGrid_word (Wasm.IEEE64.mul a b)) hgp)
    rwa [show A + B - 1126 + 1074 = A + B - 52 by omega] at this
  have hperr : |value a * value b - value (Wasm.IEEE64.mul a b)| ≤ P / 2 ^ 52 := by
    have hg := nearest_half hpn hTab (min (A + B - 1125) 2045) (min_le_right _ _) (by
      rcases le_total (A + B - 1125) 2045 with hm | hm
      · rw [min_eq_left hm, show 53 + (A + B - 1125) = (A + B + 2) - 1074 by omega,
          ← pow2148_eq _ (by omega), pow_rel_up (A + B + 2) (A + B) 2 rfl, ← hPd]
        linarith
      · rw [min_eq_right hm]
        exact lt_of_lt_of_le hTab (by rw [T_eq]; norm_num))
    rw [abs_sub_comm]
    refine hg.trans ?_
    have h1 : (2 : ℝ) ^ min (A + B - 1125) 2045 ≤ 2 ^ (A + B - 1125) :=
      pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
    have e : P / 2 ^ 52 = 2 ^ (A + B - 1125) / 2 / 2 ^ 1074 := by
      have e0 : P / 2 ^ 52 = 2 ^ (A + B - 52) / 2 ^ 2148 := by
        rw [pow_rel (A + B - 52) (A + B) 52 (by omega), hPd]; ring
      rw [e0, pow2148_eq _ (by omega), show A + B - 52 - 1074 = A + B - 1126 by omega,
        show A + B - 1125 = (A + B - 1126) + 1 by omega, pow_succ]
      ring
    rw [e]
    gcongr
  -- the error `X = a b - p` and the partial sums
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = value a * value b - value (Wasm.IEEE64.mul a b) := ⟨_, rfl⟩
  rw [← hXd] at hperr
  have e1 : value ah * value bh - value (Wasm.IEEE64.mul a b) =
      X - (value ah * value bl + value al * value bh + value al * value bl) := by
    rw [hXd, hexpand]; ring
  have nP52 : P / 2 ^ 52 = 1 / 2 ^ 52 * P := by ring
  -- the partial sums
  have hNP : ∀ c : ℕ, c ≤ A + B → P / 2 ^ c = 1 / 2 ^ c * P := fun c _ => by ring
  have thr' : ∀ G c : ℕ, c ≤ A + B → A + B - c ≤ 53 + G →
      1 / 2 ^ c * P ≤ 2 ^ (53 + G) / 2 ^ 2148 := fun G c hc hG => by
    rw [← hNP c hc]; exact thr G c hc hG
  have gX : OnGrid2 X (gx a + gx b) := by
    rw [hXd]
    exact onGrid2_sub (onGrid2_mul (onGrid_word a) (onGrid_word b)) (onGrid2_mono gp (by omega))
  obtain ⟨fe, ve⟩ := dekker_tail _ _ _ _ _ fhh fhl flh fll hpf P X hPp (by linarith)
    (by rw [vhh, vhl, vlh, vll]; exact e1) (by rw [← hNP 52 (by omega)]; exact hperr)
    (by rw [vhl]; exact phl) (by rw [vlh]; exact plh) (by rw [vll]; exact pll)
    (A + B - 52) ((A - 25) + gx b) (gx a + (B - 25)) (gx a + gx b)
    (by rw [vhh]; exact onGrid2_sub (onGrid2_mono (onGrid2_mul gah gbh) (by omega)) gp)
    (by rw [vhl]; exact onGrid2_mul gah gbl) (by rw [vlh]; exact onGrid2_mul gal gbh) gX
    (by omega) (by omega) (by omega) hexp
    (by rw [show 53 + (A + B - 52) = (A + B) + 1 by omega, pow_succ, hPd]; apply le_of_eq; ring)
    (thr' _ 24 (by omega) (by omega)) (thr' _ 24 (by omega) (by omega))
    (thr' _ 51 (by omega) (by omega))
  refine ⟨hpf, fe, ?_⟩
  rw [ve, hXd]
  ring

#print axioms two_product

/-- Both parts of a splitting are finite and sum to the input, zero or not. -/
theorem split_fin (x : UInt64) (hx : Finite x) (hs : |value x| * (2 ^ 27 + 1) < T) :
    Finite (splitW x).1 ∧ Finite (splitW x).2 ∧ value (splitW x).1 + value (splitW x).2 = value x := by
  by_cases hx0 : value x = 0
  · obtain ⟨h1, h2, h3, h4⟩ := split_zero x hx hx0
    exact ⟨h1, h2, by rw [h3, h4, hx0]; ring⟩
  · obtain ⟨h1, h2, h3, -⟩ := split_spec x hx hx0 hs
    exact ⟨h1, h2, h3⟩

theorem mul_zero_left (x y : UInt64) (hx : Finite x) (hy : Finite y) (h0 : value x = 0) :
    Finite (Wasm.IEEE64.mul x y) ∧ value (Wasm.IEEE64.mul x y) = 0 := by
  obtain ⟨h1, h2⟩ := mul_exact x y hx hy (by rw [h0, zero_mul]; exact rep_zero)
  exact ⟨h1, by rw [h2, h0, zero_mul]⟩

theorem mul_zero_right (x y : UInt64) (hx : Finite x) (hy : Finite y) (h0 : value y = 0) :
    Finite (Wasm.IEEE64.mul x y) ∧ value (Wasm.IEEE64.mul x y) = 0 := by
  obtain ⟨h1, h2⟩ := mul_exact x y hx hy (by rw [h0, mul_zero]; exact rep_zero)
  exact ⟨h1, by rw [h2, h0, mul_zero]⟩

/-- Dekker's product with a zero factor: `p` and `e` are finite zeros. -/
theorem two_product_zero (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hsa : |value a| * (2 ^ 27 + 1) < T) (hsb : |value b| * (2 ^ 27 + 1) < T)
    (h0 : value a = 0 ∨ value b = 0) :
    Finite (twoProductW a b).1 ∧ Finite (twoProductW a b).2 ∧
      value (twoProductW a b).1 = 0 ∧ value (twoProductW a b).2 = 0 := by
  unfold twoProductW
  dsimp only
  obtain ⟨fah, fal, sa⟩ := split_fin a ha hsa
  obtain ⟨fbh, fbl, sb⟩ := split_fin b hb hsb
  -- every product has a zero factor
  have hz : ∀ x y : UInt64, Finite x → Finite y →
      (value x = 0 ∨ value y = 0) → Finite (Wasm.IEEE64.mul x y) ∧ value (Wasm.IEEE64.mul x y) = 0 :=
    fun x y hx hy h => h.elim (mul_zero_left x y hx hy) (mul_zero_right x y hx hy)
  have hparts : (value (splitW a).1 = 0 ∧ value (splitW a).2 = 0) ∨
      (value (splitW b).1 = 0 ∧ value (splitW b).2 = 0) := by
    rcases h0 with h | h
    · left; obtain ⟨-, -, h1, h2⟩ := split_zero a ha h; exact ⟨h1, h2⟩
    · right; obtain ⟨-, -, h1, h2⟩ := split_zero b hb h; exact ⟨h1, h2⟩
  obtain ⟨fp, vp⟩ := hz a b ha hb h0
  obtain ⟨fhh, vhh⟩ := hz _ _ fah fbh (hparts.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  obtain ⟨fhl, vhl⟩ := hz _ _ fah fbl (hparts.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  obtain ⟨flh, vlh⟩ := hz _ _ fal fbh (hparts.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))
  obtain ⟨fll, vll⟩ := hz _ _ fal fbl (hparts.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
  obtain ⟨f1, v1⟩ := sub_exact _ _ fhh fp (by rw [vhh, vp, sub_zero]; exact rep_zero)
  rw [vhh, vp, sub_zero] at v1
  obtain ⟨f2, v2⟩ := add_exact _ _ f1 fhl (by rw [v1, vhl, add_zero]; exact rep_zero)
  rw [v1, vhl, add_zero] at v2
  obtain ⟨f3, v3⟩ := add_exact _ _ f2 flh (by rw [v2, vlh, add_zero]; exact rep_zero)
  rw [v2, vlh, add_zero] at v3
  obtain ⟨f4, v4⟩ := add_exact _ _ f3 fll (by rw [v3, vll, add_zero]; exact rep_zero)
  rw [v3, vll, add_zero] at v4
  exact ⟨fp, f4, vp, v4⟩

/-- Dekker's product is an error-free transformation: for finite `a` and `b` whose splittings do
not overflow, `(2 ^ 27 + 1) |a|` and `(2 ^ 27 + 1) |b|` below the overflow threshold, whose product
times `(1 + 2 ^ -26) ^ 2` lies below it, and with a zero factor or `expo a + expo b ≥ -970`, `p` is
the nearest-even rounding of `a b`, `e` is finite, and `p + e = a b`. -/
theorem twoProduct_eft (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hsa : |val a| * (2 ^ 27 + 1) < overflow) (hsb : |val b| * (2 ^ 27 + 1) < overflow)
    (hprod : |val a * val b| * (1 + 1 / 2 ^ 26) ^ 2 < overflow)
    (hexp : val a * val b = 0 ∨ -970 ≤ expo (val a) + expo (val b)) :
    Eft (val a * val b) (twoProduct a b) := by
  obtain ⟨h1, h2⟩ := twoProduct_bits a b
  unfold Eft val rn
  rw [h1, h2]
  have hp : (twoProductW a.toBits b.toBits).1 = Wasm.IEEE64.mul a.toBits b.toBits := rfl
  have hpv : value (twoProductW a.toBits b.toBits).1 =
      value (F64SignedRounding.roundNearestEven (value a.toBits * value b.toBits)) := by
    rw [hp]; exact value_mul _ _ ha hb
  by_cases h0 : value a.toBits * value b.toBits = 0
  · obtain ⟨f1, f2, v1, v2⟩ := two_product_zero _ _ ha hb hsa hsb (mul_eq_zero.mp h0)
    refine ⟨f1, hpv, f2, ?_⟩
    rw [v1, v2, h0]; ring
  · have hc : 1074 ≤ gx a.toBits + gx b.toBits := by
      rcases hexp with h | h
      · exact absurd h h0
      · exact (expo_cond _ _).mp h
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp h0
    obtain ⟨f1, f2, hs⟩ := two_product _ _ ha hb ha0 hb0 hsa hsb hprod hc
    exact ⟨f1, hpv, f2, hs⟩

#print axioms twoProduct_eft

end Library.Numerics.ErrorFree.TwoProductProof
