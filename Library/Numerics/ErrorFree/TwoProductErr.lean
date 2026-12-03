module

public import Library.Numerics.ErrorFree.TwoProduct

@[expose] public section

/-!
Dekker's product without the exponent condition.  When `gx a + gx b < 1074`, a product of parts
whose grid lies below the least subnormal is below `2 ^ 53` units of `2 ^ -1074`, so its rounding
errs by at most half a unit, `ν = 2 ^ -1075`, and a product on a coarser grid is exact
(`prod_round`).  The rounded products lie on the grids of the exact ones or on the grid of the
least subnormal, and so do `p` and the partial sums, so the bounds of the exact proof, increased
by a few units, still keep each partial sum below `2 ^ 53` steps of its grid: every sum is exact
(`four_sums`).  Hence `e = (a b - p) + Σ (P̂ - P)` over the four products, and
`|p + e - a b| ≤ 4 ν = 2 ^ -1073` (`two_product_err`).
-/

namespace Library.Numerics.ErrorFree.TwoProductErrProof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid RoundingMul Product SplitProof TwoProductProof Spec

set_option exponentiation.threshold 4096

/-- Four exact sums: when each partial sum of `((hh - p) + hl) + lh) + ll` lies on a grid at or
above the least subnormal with fewer than `2 ^ 53` steps and below the threshold, the result is
the exact sum. -/
theorem four_sums (hh hl lh ll p : UInt64) (fhh : Finite hh) (fhl : Finite hl) (flh : Finite lh)
    (fll : Finite ll) (fp : Finite p) (j1 j2 j3 j4 : ℕ)
    (g1 : OnGrid2 (value hh - value p) j1)
    (g2 : OnGrid2 (value hh - value p + value hl) j2)
    (g3 : OnGrid2 (value hh - value p + value hl + value lh) j3)
    (g4 : OnGrid2 (value hh - value p + value hl + value lh + value ll) j4)
    (k1 : 1074 ≤ j1) (k2 : 1074 ≤ j2) (k3 : 1074 ≤ j3) (k4 : 1074 ≤ j4)
    (b1 : |value hh - value p| < 2 ^ (53 + j1) / 2 ^ 2148)
    (b2 : |value hh - value p + value hl| < 2 ^ (53 + j2) / 2 ^ 2148)
    (b3 : |value hh - value p + value hl + value lh| < 2 ^ (53 + j3) / 2 ^ 2148)
    (b4 : |value hh - value p + value hl + value lh + value ll| < 2 ^ (53 + j4) / 2 ^ 2148)
    (c1 : |value hh - value p| < T) (c2 : |value hh - value p + value hl| < T)
    (c3 : |value hh - value p + value hl + value lh| < T)
    (c4 : |value hh - value p + value hl + value lh + value ll| < T) :
    Finite (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) ∧
      value (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) =
        value hh - value p + value hl + value lh + value ll := by
  obtain ⟨f1, v1⟩ := sub_exact_grid hh p fhh fp j1 g1 k1 b1 c1
  obtain ⟨f2, v2⟩ := add_exact_grid _ hl f1 fhl j2 (by rw [v1]; exact g2) k2 (by rw [v1]; exact b2)
    (by rw [v1]; exact c2)
  rw [v1] at v2
  obtain ⟨f3, v3⟩ := add_exact_grid _ lh f2 flh j3 (by rw [v2]; exact g3) k3 (by rw [v2]; exact b3)
    (by rw [v2]; exact c3)
  rw [v2] at v3
  obtain ⟨f4, v4⟩ := add_exact_grid _ ll f3 fll j4 (by rw [v3]; exact g4) k4 (by rw [v3]; exact b4)
    (by rw [v3]; exact c4)
  rw [v3] at v4
  exact ⟨f4, v4⟩

theorem onGrid2_word (w : UInt64) : OnGrid2 (value w) 1074 := by
  have := onGrid2_of (onGrid_mono (onGrid_word w) (Nat.zero_le (gx w)))
  simpa using this

/-- The rounding of a product of parts: on the grid `max g 1074`, exact when `g ≥ 1074`, and within
half a unit of `2 ^ -1074` otherwise. -/
theorem prod_round (c : UInt64) (y : ℝ) (g : ℕ) (hn : Nearest c y) (hT : |y| < T)
    (hg : OnGrid2 y g) (hb : |y| < 2 ^ (53 + g) / 2 ^ 2148) :
    |value c - y| ≤ 1 / 2 ^ 1075 ∧ OnGrid2 (value c) (max g 1074) ∧
      (1074 ≤ g → value c = y) := by
  by_cases hg1 : 1074 ≤ g
  · have hr := rep_of_grid2 hg hg1 hb hT
    have hv := eq_of_nearest hn hr
    refine ⟨by rw [hv, sub_self, abs_zero]; positivity, by rw [max_eq_left hg1, hv]; exact hg,
      fun _ => hv⟩
  · refine ⟨?_, by rw [max_eq_right (by omega)]; exact onGrid2_word c, fun h => absurd h hg1⟩
    have hsmall : |y| < 2 ^ (53 + 0) / 2 ^ 1074 := by
      refine lt_of_lt_of_le hb ?_
      rw [show (2 : ℝ) ^ (53 + 0) / 2 ^ 1074 = 2 ^ (53 + 1074) / 2 ^ 2148 by
        rw [show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add], pow_add]; field_simp]
      exact pow_le2 (by omega)
    obtain ⟨q, ⟨w, hw, hwv⟩, hq⟩ := near_grid y 0 (by norm_num) hsmall hT
    have := hn w hw
    rw [hwv] at this
    norm_num at hq ⊢
    linarith

theorem add_le_max (x y : ℝ) : x + y ≤ max (2 * x) (2 * y) := by
  rcases le_total x y with h | h
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)

/-- A bound `c P + k U` lies below `max (c' P) (2 ^ 53 U)` when `2 c < c'` and `2 k < 2 ^ 53`. -/
theorem lt_max (c c' k P U : ℝ) (hP : 0 < P) (hU : 0 < U) (hc : 2 * c < c') (hk : 2 * k < 2 ^ 53)
    (hc0 : 0 ≤ c) (hk0 : 0 ≤ k) : c * P + k * U < max (c' * P) (2 ^ 53 * U) := by
  refine lt_of_le_of_lt (add_le_max _ _) ?_
  rcases le_total (2 * (c * P)) (2 * (k * U)) with h | h
  · rw [max_eq_right h]
    exact lt_of_lt_of_le (by nlinarith) (le_max_right _ _)
  · rw [max_eq_left h]
    exact lt_of_lt_of_le (by nlinarith) (le_max_left _ _)

/-- A bound `c P + k U` lies below `max (c' P) (2 ^ 53 U)` when `c < c'` and
`k c' < 2 ^ 53 (c' - c)`. -/
theorem lt_max2 (c c' k P U : ℝ) (hP : 0 < P) (hU : 0 < U) (hc0 : 0 ≤ c) (hc : c < c')
    (hk0 : 0 ≤ k) (hk : k * c' < 2 ^ 53 * (c' - c)) :
    c * P + k * U < max (c' * P) (2 ^ 53 * U) := by
  by_cases h : k * U < (c' - c) * P
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · push Not at h
    have hd : 0 < c' - c := by linarith
    have h0 : (c' - c) * (c * P) ≤ c * (k * U) := by
      calc (c' - c) * (c * P) = c * ((c' - c) * P) := by ring
        _ ≤ c * (k * U) := mul_le_mul_of_nonneg_left h hc0
    have h1 : (c' - c) * (c * P + k * U) ≤ k * c' * U := by linarith
    have h2 : k * c' * U < 2 ^ 53 * (c' - c) * U := mul_lt_mul_of_pos_right hk hU
    have h3 : (c' - c) * (c * P + k * U) < (c' - c) * (2 ^ 53 * U) := by linarith
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h3 hd.le) (le_max_right _ _)

/-- The threshold of the grid `max G 1074` is at least `2 ^ (53 + G)` units of `2 ^ -2148` and
`2 ^ 53` units of `2 ^ -1074`. -/
theorem thr_max (G : ℕ) :
    max ((2 : ℝ) ^ (53 + G) / 2 ^ 2148) (2 ^ 53 * (1 / 2 ^ 1074)) ≤
      2 ^ (53 + max G 1074) / 2 ^ 2148 := by
  apply max_le
  · exact pow_le2 (by omega)
  · rw [show (2 : ℝ) ^ 53 * (1 / 2 ^ 1074) = 2 ^ (53 + 1074) / 2 ^ 2148 by
      rw [show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add], pow_add]; field_simp]
    exact pow_le2 (by omega)

/-- `2 ^ c / 2 ^ k` times `P = 2 ^ (A + B)` units of `2 ^ -2148` lies below `2 ^ (53 + g)` units when
`A + B + c < k + 53 + g`. -/
theorem mulP_lt (A B c k g : ℕ) (P : ℝ) (hP : P = 2 ^ (A + B) / 2 ^ 2148)
    (h : A + B + c < k + 53 + g) : 2 ^ c / 2 ^ k * P < 2 ^ (53 + g) / 2 ^ 2148 := by
  rw [hP]
  have h1 : (2 : ℝ) ^ (A + B + c) < 2 ^ (k + 53 + g) := pow_lt_pow_right₀ (by norm_num) h
  rw [show (2 : ℝ) ^ c / 2 ^ k * (2 ^ (A + B) / 2 ^ 2148) = 2 ^ (A + B + c) / 2 ^ k / 2 ^ 2148 by
    rw [pow_add]; ring]
  rw [show (2 : ℝ) ^ (53 + g) / 2 ^ 2148 = 2 ^ (k + 53 + g) / 2 ^ k / 2 ^ 2148 by
    rw [show k + 53 + g = k + (53 + g) by ring, pow_add]; field_simp; ring]
  gcongr

theorem P_div_le (A B c G : ℕ) (P : ℝ) (hP : P = 2 ^ (A + B) / 2 ^ 2148)
    (h : A + B ≤ c + (53 + G)) : 1 / 2 ^ c * P ≤ 2 ^ (53 + G) / 2 ^ 2148 := by
  rw [hP, show (1 : ℝ) / 2 ^ c * (2 ^ (A + B) / 2 ^ 2148) = 2 ^ (A + B) / 2 ^ c / 2 ^ 2148 by ring,
    show (2 : ℝ) ^ (53 + G) / 2 ^ 2148 = 2 ^ (c + (53 + G)) / 2 ^ c / 2 ^ 2148 by
      rw [pow_add]; field_simp; ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

/-- The partial sums of Dekker's product in the underflow regime: with `X = a b - p` and the
rounded products within half a unit of the exact ones, on the grids of the exact products or of
the least subnormal, every partial sum is exact, and the result is `X` plus the four rounding errors
of the products. -/
theorem under_sums (hh hl lh ll p : UInt64) (fhh : Finite hh) (fhl : Finite hl) (flh : Finite lh)
    (fll : Finite ll) (fp : Finite p) (A B g2 g3 : ℕ) (P X Phh Phl Plh Pll : ℝ)
    (hPd : P = 2 ^ (A + B) / 2 ^ 2148) (hPU : P ≤ 2 ^ 103 * (1 / 2 ^ 1074))
    (e1 : Phh - value p = X - (Phl + Plh + Pll))
    (bX : |X| ≤ 1 / 2 ^ 52 * P + 1 / 2 ^ 1075) (bhl : |Phl| ≤ 2 / 2 ^ 26 * P)
    (blh : |Plh| ≤ 2 / 2 ^ 26 * P) (bll : |Pll| ≤ 1 / 2 ^ 52 * P)
    (ehh : |value hh - Phh| ≤ 1 / 2 ^ 1075) (ehl : |value hl - Phl| ≤ 1 / 2 ^ 1075)
    (elh : |value lh - Plh| ≤ 1 / 2 ^ 1075) (ell : |value ll - Pll| ≤ 1 / 2 ^ 1075)
    (ghh : OnGrid2 (value hh) (max (A + B - 52) 1074)) (gp : OnGrid2 (value p) (max (A + B - 52) 1074))
    (ghl : OnGrid2 (value hl) (max g2 1074)) (glh : OnGrid2 (value lh) (max g3 1074))
    (hg2 : A + B ≤ 77 + g2) (hg3 : A + B ≤ 77 + g3) :
    Finite (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) ∧
      value (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.add (Wasm.IEEE64.sub hh p) hl) lh) ll) =
        X + (value hh - Phh) + (value hl - Phl) + (value lh - Plh) + (value ll - Pll) := by
  set U : ℝ := 1 / 2 ^ 1074 with hUd
  have hU : 0 < U := by positivity
  have hP0 : 0 < P := by rw [hPd]; positivity
  have hν : (1 : ℝ) / 2 ^ 1075 = 1 / 2 * U := by rw [hUd]; ring
  rw [hν] at bX ehh ehl elh ell
  have hsmallT : ∀ r : ℝ, |r| ≤ 2 ^ 120 * U → |r| < T := fun r hr => by
    refine lt_of_le_of_lt hr ?_
    rw [hUd, T_eq]; norm_num
  have hPP : ∀ c : ℝ, 0 ≤ c → c ≤ 4 → c * P ≤ 2 ^ 105 * U := fun c h0 h4 => by nlinarith
  -- the values of the partial sums
  have v1 : value hh - value p = X - (Phl + Plh + Pll) + (value hh - Phh) := by linarith
  have b1 : |value hh - value p| ≤ (2 / 2 ^ 52 + 4 / 2 ^ 26) * P + 1 * U := by
    rw [v1]
    have h1 := abs_add_le (X - (Phl + Plh + Pll)) (value hh - Phh)
    have h2 := abs_sub3 X Phl Plh Pll
    linarith
  have b2 : |value hh - value p + value hl| ≤ (2 / 2 ^ 52 + 2 / 2 ^ 26) * P + (3 / 2) * U := by
    have e : value hh - value p + value hl =
        (X - Plh - Pll) + ((value hh - Phh) + (value hl - Phl)) := by linarith
    rw [e]
    have h1 := abs_add_le (X - Plh - Pll) ((value hh - Phh) + (value hl - Phl))
    have h2 := abs_sub2 X Plh Pll
    have h3 := abs_add_le (value hh - Phh) (value hl - Phl)
    linarith
  have b3 : |value hh - value p + value hl + value lh| ≤ (2 / 2 ^ 52) * P + 2 * U := by
    have e : value hh - value p + value hl + value lh =
        (X - Pll) + ((value hh - Phh) + (value hl - Phl) + (value lh - Plh)) := by linarith
    rw [e]
    have h1 := abs_add_le (X - Pll) ((value hh - Phh) + (value hl - Phl) + (value lh - Plh))
    have h2 := abs_sub X Pll
    have h3 := abs_add_le ((value hh - Phh) + (value hl - Phl)) (value lh - Plh)
    have h4 := abs_add_le (value hh - Phh) (value hl - Phl)
    linarith
  have e4 : value hh - value p + value hl + value lh + value ll =
      X + (value hh - Phh) + (value hl - Phl) + (value lh - Plh) + (value ll - Pll) := by linarith
  have b4 : |value hh - value p + value hl + value lh + value ll| ≤ 1 / 2 ^ 52 * P + (5 / 2) * U := by
    rw [e4]
    have h1 := abs_add_le (X + (value hh - Phh) + (value hl - Phl) + (value lh - Plh))
      (value ll - Pll)
    have h2 := abs_add_le (X + (value hh - Phh) + (value hl - Phl)) (value lh - Plh)
    have h3 := abs_add_le (X + (value hh - Phh)) (value hl - Phl)
    have h4 := abs_add_le X (value hh - Phh)
    linarith
  -- thresholds
  have t1 : (2 / 2 ^ 52 + 4 / 2 ^ 26) * P + 1 * U < 2 ^ (53 + max (A + B - 52) 1074) / 2 ^ 2148 := by
    refine lt_of_lt_of_le (lt_max2 _ 2 _ P U hP0 hU (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (le_trans (max_le_max ?_ le_rfl) (thr_max _))
    rw [hPd, show (2 : ℝ) ^ (53 + (A + B - 52)) / 2 ^ 2148 = 2 ^ (53 + (A + B - 52)) / 2 ^ 2148 from rfl]
    rw [show 2 * ((2 : ℝ) ^ (A + B) / 2 ^ 2148) = 2 ^ (A + B + 1) / 2 ^ 2148 by rw [pow_succ]; ring]
    exact pow_le2 (by omega)
  have t2 : (2 / 2 ^ 52 + 2 / 2 ^ 26) * P + (3 / 2) * U <
      2 ^ (53 + max (min (A + B - 52) g2) 1074) / 2 ^ 2148 := by
    refine lt_of_lt_of_le (lt_max2 _ (1 / 2 ^ 24) _ P U hP0 hU (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (le_trans (max_le_max ?_ le_rfl) (thr_max _))
    exact P_div_le A B 24 (min (A + B - 52) g2) P hPd (by omega)
  have t3 : (2 / 2 ^ 52) * P + 2 * U <
      2 ^ (53 + max (min (min (A + B - 52) g2) g3) 1074) / 2 ^ 2148 := by
    refine lt_of_lt_of_le (lt_max2 _ (1 / 2 ^ 24) _ P U hP0 hU (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (le_trans (max_le_max ?_ le_rfl) (thr_max _))
    exact P_div_le A B 24 (min (min (A + B - 52) g2) g3) P hPd (by omega)
  have t4 : 1 / 2 ^ 52 * P + (5 / 2) * U < 2 ^ (53 + 1074) / 2 ^ 2148 := by
    rw [show (2 : ℝ) ^ (53 + 1074) / 2 ^ 2148 = 2 ^ 53 * U by
      rw [hUd, show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add], pow_add]; field_simp]
    have : 1 / 2 ^ 52 * P ≤ 1 / 2 ^ 52 * (2 ^ 103 * U) := mul_le_mul_of_nonneg_left hPU (by positivity)
    nlinarith
  -- grids
  have gm : ∀ i j : ℕ, OnGrid2 (value hh - value p) (max (A + B - 52) 1074) := fun _ _ => onGrid2_sub ghh gp
  refine four_sums hh hl lh ll p fhh fhl flh fll fp (max (A + B - 52) 1074)
    (max (min (A + B - 52) g2) 1074) (max (min (min (A + B - 52) g2) g3) 1074) 1074
    (gm 0 0) ?_ ?_ ?_ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl
    (lt_of_le_of_lt b1 t1) (lt_of_le_of_lt b2 t2) (lt_of_le_of_lt b3 t3) (lt_of_le_of_lt b4 t4)
    (hsmallT _ (b1.trans (by nlinarith))) (hsmallT _ (b2.trans (by nlinarith)))
    (hsmallT _ (b3.trans (by nlinarith))) (hsmallT _ (b4.trans (by nlinarith))) |>.imp id
    (fun h => h.trans e4)
  · exact onGrid2_add (onGrid2_mono (gm 0 0) (by omega)) (onGrid2_mono ghl (by omega))
  · exact onGrid2_add (onGrid2_add (onGrid2_mono (gm 0 0) (by omega)) (onGrid2_mono ghl (by omega)))
      (onGrid2_mono glh (by omega))
  · exact onGrid2_add (onGrid2_add (onGrid2_add (onGrid2_mono (gm 0 0) (by omega))
      (onGrid2_mono ghl (by omega))) (onGrid2_mono glh (by omega))) (onGrid2_word ll)

/-- Dekker's product in the underflow regime `gx a + gx b < 1074`, for nonzero finite operands
whose splittings and products of high parts stay below the overflow threshold: both results are
finite and `p + e` lies within `2 ^ -1073` of `a b`. -/
theorem two_product_under (a b : UInt64) (ha : Finite a) (hb : Finite b) (ha0 : value a ≠ 0)
    (hb0 : value b ≠ 0) (hsa : |value a| * (2 ^ 27 + 1) < T) (hsb : |value b| * (2 ^ 27 + 1) < T)
    (hprod : |value a * value b| * (1 + 1 / 2 ^ 26) ^ 2 < T) (hreg : gx a + gx b < 1074) :
    Finite (twoProductW a b).1 ∧ Finite (twoProductW a b).2 ∧
      |value (twoProductW a b).1 + value (twoProductW a b).2 - value a * value b| ≤
        4 / 2 ^ 1075 := by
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
  generalize (splitW a).1 = ah at fah sa gah bah ⊢
  generalize (splitW a).2 = al at fal sa gal bal ⊢
  generalize (splitW b).1 = bh at fbh sb gbh bbh ⊢
  generalize (splitW b).2 = bl at fbl sb gbl bbl ⊢
  generalize lam a = A at hA1 hA2 hLa hGa gah bah bal
  generalize lam b = B at hB1 hB2 hLb hGb gbh bbh bbl
  have hAB : A + B ≤ 1177 := by omega
  -- units
  obtain ⟨Pa, hPad⟩ : ∃ Pa : ℝ, Pa = 2 ^ A / 2 ^ 1074 := ⟨_, rfl⟩
  obtain ⟨Pb, hPbd⟩ : ∃ Pb : ℝ, Pb = 2 ^ B / 2 ^ 1074 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 2 ^ (A + B) / 2 ^ 2148 := ⟨_, rfl⟩
  set U : ℝ := 1 / 2 ^ 1074 with hUd
  have hU : 0 < U := by positivity
  have hPa : 0 < Pa := by rw [hPad]; positivity
  have hPb : 0 < Pb := by rw [hPbd]; positivity
  have hPp : 0 < P := by rw [hPd]; positivity
  have hP : Pa * Pb = P := by rw [hPad, hPbd, hPd]; exact scaled_mul A B
  have hPU : P ≤ 2 ^ 103 * U := by
    rw [hPd, hUd, show (2 : ℝ) ^ 103 * (1 / 2 ^ 1074) = 2 ^ 1177 / 2 ^ 2148 by
      rw [show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add],
        show (2 : ℝ) ^ 1177 = 2 ^ 103 * 2 ^ 1074 by rw [← pow_add]]; field_simp]
    exact pow_le2 hAB
  rw [← hPad] at hA1 bal
  rw [← hPbd] at hB1 bbl
  rw [show (2 : ℝ) ^ (A + 1) / 2 ^ 1074 = 2 * Pa by rw [hPad, pow_succ]; ring] at bah hA2
  rw [show (2 : ℝ) ^ (B + 1) / 2 ^ 1074 = 2 * Pb by rw [hPbd, pow_succ]; ring] at bbh hB2
  obtain ⟨phh, phl, plh, pll⟩ := part_bounds _ _ _ _ Pa Pb bah bal bbh bbl hPa hPb
  rw [hP] at phh phl plh pll
  have hexpand : value a * value b = value ah * value bh + value ah * value bl +
      value al * value bh + value al * value bl := by rw [← sa, ← sb]; ring
  have hab1 : P ≤ |value a * value b| := by
    rw [abs_mul, ← hP]; exact mul_le_mul hA1 hB1 hPb.le (abs_nonneg _)
  have hab2 : |value a * value b| < 4 * P := by
    rw [abs_mul, ← hP]
    calc |value a| * |value b| < (2 * Pa) * (2 * Pb) :=
          mul_lt_mul'' hA2 hB2 (abs_nonneg _) (abs_nonneg _)
      _ = 4 * (Pa * Pb) := by ring
  have hsmallT : ∀ r : ℝ, |r| ≤ 2 ^ 120 * U → |r| < T := fun r hr => by
    refine lt_of_le_of_lt hr ?_
    rw [hUd, T_eq]; norm_num
  have hTab : |value a * value b| < T := hsmallT _ (by linarith)
  -- the high products stay below the threshold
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
  have hT4 : ∀ r : ℝ, |r| ≤ 4 * P → |r| < T := fun r hr => hsmallT _ (by linarith)
  -- the rounded products
  have nP : ∀ x y : UInt64, Finite x → Finite y → |value x * value y| < T →
      Finite (Wasm.IEEE64.mul x y) ∧ Nearest (Wasm.IEEE64.mul x y) (value x * value y) :=
    fun x y hx hy hT => ⟨(finite_mul_iff x y hx hy).mpr hT,
      (mul_nearest x y hx hy ((finite_mul_iff x y hx hy).mpr hT)).2⟩
  obtain ⟨fhh, nhh⟩ := nP ah bh fah fbh hhhT
  obtain ⟨fhl, nhl⟩ := nP ah bl fah fbl (hT4 _ (phl.trans (by linarith)))
  obtain ⟨flh, nlh⟩ := nP al bh fal fbh (hT4 _ (plh.trans (by linarith)))
  obtain ⟨fll, nll⟩ := nP al bl fal fbl (hT4 _ (pll.trans (by linarith)))
  obtain ⟨ehh, ghh, -⟩ := prod_round _ _ _ nhh hhhT (onGrid2_mul gah gbh) (lt_of_le_of_lt phh (by
    have := mulP_lt A B 2 0 ((A - 25) + (B - 25)) P hPd (by omega)
    norm_num at this ⊢; linarith))
  obtain ⟨ehl, ghl, -⟩ := prod_round _ _ _ nhl (hT4 _ (phl.trans (by linarith)))
    (onGrid2_mul gah gbl) (lt_of_le_of_lt phl (by
      have := mulP_lt A B 1 26 ((A - 25) + gx b) P hPd (by omega); rwa [pow_one] at this))
  obtain ⟨elh, glh, -⟩ := prod_round _ _ _ nlh (hT4 _ (plh.trans (by linarith)))
    (onGrid2_mul gal gbh) (lt_of_le_of_lt plh (by
      have := mulP_lt A B 1 26 (gx a + (B - 25)) P hPd (by omega); rwa [pow_one] at this))
  obtain ⟨ell, gll, -⟩ := prod_round _ _ _ nll (hT4 _ (pll.trans (by linarith)))
    (onGrid2_mul gal gbl) (lt_of_le_of_lt pll (by
      have := mulP_lt A B 0 52 (gx a + gx b) P hPd (by omega)
      norm_num at this ⊢; linarith))
  -- `p`
  have hpf : Finite (Wasm.IEEE64.mul a b) := (finite_mul_iff a b ha hb).mpr hTab
  have hpn := (mul_nearest a b ha hb hpf).2
  have gp : OnGrid2 (value (Wasm.IEEE64.mul a b)) (max (A + B - 52) 1074) := by
    by_cases h1126 : 1126 ≤ A + B
    · have hP1 : P = 2 ^ (A + B - 1074) / 2 ^ 1074 := by rw [hPd, pow2148_eq _ (by omega)]
      have hpge : P ≤ |value (Wasm.IEEE64.mul a b)| :=
        nearest_ge hpn (by rw [hP1]; exact rep_pow _ (by omega)) hPp.le hab1
      have hgp : A + B - 1126 ≤ gx (Wasm.IEEE64.mul a b) := by
        apply gx_ge
        rw [show 52 + (A + B - 1126) = A + B - 1074 by omega, ← hP1]
        exact hpge
      have := onGrid2_of (onGrid_mono (onGrid_word (Wasm.IEEE64.mul a b)) hgp)
      rwa [show A + B - 1126 + 1074 = A + B - 52 by omega,
        ← max_eq_left (show 1074 ≤ A + B - 52 by omega)] at this
    · rw [max_eq_right (by omega)]
      exact onGrid2_word _
  have hX : |value a * value b - value (Wasm.IEEE64.mul a b)| ≤ 1 / 2 ^ 52 * P + 1 / 2 ^ 1075 := by
    rw [abs_sub_comm]
    by_cases h1126 : 1126 ≤ A + B
    · have hg := nearest_half hpn hTab (A + B - 1125) (by omega) (by
        rw [show 53 + (A + B - 1125) = (A + B + 2) - 1074 by omega,
          ← pow2148_eq _ (by omega), pow_rel_up (A + B + 2) (A + B) 2 rfl, ← hPd]
        linarith)
      have e : (2 : ℝ) ^ (A + B - 1125) / 2 / 2 ^ 1074 = 1 / 2 ^ 52 * P := by
        rw [hPd, ← pow_rel (A + B - 52) (A + B) 52 (by omega), pow2148_eq _ (by omega),
          show A + B - 52 - 1074 = A + B - 1126 by omega,
          show A + B - 1125 = (A + B - 1126) + 1 by omega, pow_succ]
        ring
      have : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by positivity
      linarith
    · have hsm : |value a * value b| < 2 ^ (53 + 0) / 2 ^ 1074 := by
        refine lt_of_lt_of_le hab2 ?_
        rw [show 4 * P = 2 ^ (A + B + 2) / 2 ^ 2148 by
          rw [pow_rel_up (A + B + 2) (A + B) 2 rfl, hPd]; ring,
          show (2 : ℝ) ^ (53 + 0) / 2 ^ 1074 = 2 ^ (53 + 1074) / 2 ^ 2148 by
            rw [show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add], pow_add]; field_simp]
        exact pow_le2 (by omega)
      obtain ⟨q, ⟨w, hw, hwv⟩, hq⟩ := near_grid _ 0 (by norm_num) hsm hTab
      have := hpn w hw
      rw [hwv] at this
      have : (0 : ℝ) ≤ 1 / 2 ^ 52 * P := by positivity
      norm_num at hq ⊢
      linarith
  -- the partial sums
  obtain ⟨fe, ve⟩ := under_sums _ _ _ _ _ fhh fhl flh fll hpf A B ((A - 25) + gx b) (gx a + (B - 25))
    P (value a * value b - value (Wasm.IEEE64.mul a b)) (value ah * value bh) (value ah * value bl)
    (value al * value bh) (value al * value bl) hPd hPU (by rw [hexpand]; ring) hX phl plh pll
    ehh ehl elh ell (onGrid2_mono ghh (max_le_max (by omega) le_rfl)) gp ghl glh (by omega)
    (by omega)
  refine ⟨hpf, fe, ?_⟩
  rw [ve]
  have e : value (Wasm.IEEE64.mul a b) + (value a * value b - value (Wasm.IEEE64.mul a b) +
      (value (Wasm.IEEE64.mul ah bh) - value ah * value bh) +
      (value (Wasm.IEEE64.mul ah bl) - value ah * value bl) +
      (value (Wasm.IEEE64.mul al bh) - value al * value bh) +
      (value (Wasm.IEEE64.mul al bl) - value al * value bl)) - value a * value b =
      (value (Wasm.IEEE64.mul ah bh) - value ah * value bh) +
      (value (Wasm.IEEE64.mul ah bl) - value ah * value bl) +
      (value (Wasm.IEEE64.mul al bh) - value al * value bh) +
      (value (Wasm.IEEE64.mul al bl) - value al * value bl) := by ring
  rw [e]
  have h1 := abs_add_le ((value (Wasm.IEEE64.mul ah bh) - value ah * value bh) +
      (value (Wasm.IEEE64.mul ah bl) - value ah * value bl) +
      (value (Wasm.IEEE64.mul al bh) - value al * value bh))
    (value (Wasm.IEEE64.mul al bl) - value al * value bl)
  have h2 := abs_add_le ((value (Wasm.IEEE64.mul ah bh) - value ah * value bh) +
      (value (Wasm.IEEE64.mul ah bl) - value ah * value bl))
    (value (Wasm.IEEE64.mul al bh) - value al * value bh)
  have h3 := abs_add_le (value (Wasm.IEEE64.mul ah bh) - value ah * value bh)
    (value (Wasm.IEEE64.mul ah bl) - value ah * value bl)
  linarith

#print axioms two_product_under

/-- Dekker's product for finite operands whose splittings and products of high parts stay below
the overflow threshold: both results are finite and `p + e` lies within `2 ^ -1073` of `a b`, and
`p + e = a b` under the exponent condition or with a zero factor (`two_product`,
`two_product_zero`). -/
theorem two_product_err (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hsa : |value a| * (2 ^ 27 + 1) < T) (hsb : |value b| * (2 ^ 27 + 1) < T)
    (hprod : |value a * value b| * (1 + 1 / 2 ^ 26) ^ 2 < T) :
    Finite (twoProductW a b).1 ∧ Finite (twoProductW a b).2 ∧
      |value (twoProductW a b).1 + value (twoProductW a b).2 - value a * value b| ≤
        1 / 2 ^ 1073 := by
  by_cases h0 : value a = 0 ∨ value b = 0
  · obtain ⟨f1, f2, v1, v2⟩ := two_product_zero a b ha hb hsa hsb h0
    refine ⟨f1, f2, ?_⟩
    rw [v1, v2, show value a * value b = 0 from mul_eq_zero.mpr h0]
    norm_num
  · push Not at h0
    by_cases hc : 1074 ≤ gx a + gx b
    · obtain ⟨f1, f2, hs⟩ := two_product a b ha hb h0.1 h0.2 hsa hsb hprod hc
      refine ⟨f1, f2, ?_⟩
      rw [hs, sub_self, abs_zero]
      positivity
    · obtain ⟨f1, f2, hs⟩ := two_product_under a b ha hb h0.1 h0.2 hsa hsb hprod (by omega)
      exact ⟨f1, f2, hs.trans (by norm_num)⟩

/-- Dekker's product of the program without the exponent condition: for finite `a` and `b`
whose splittings do not overflow and whose product times `(1 + 2 ^ -26) ^ 2` lies below the
overflow threshold, `p` is the nearest-even rounding of `a b`, `e` is finite, and `p + e` lies
within `2 ^ -1073` of `a b`. -/
theorem twoProduct_err (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hsa : |val a| * (2 ^ 27 + 1) < overflow) (hsb : |val b| * (2 ^ 27 + 1) < overflow)
    (hprod : |val a * val b| * (1 + 1 / 2 ^ 26) ^ 2 < overflow) :
    Finite (twoProduct a b).1.toBits ∧ val (twoProduct a b).1 = rn (val a * val b) ∧
      Finite (twoProduct a b).2.toBits ∧
      |val (twoProduct a b).1 + val (twoProduct a b).2 - val a * val b| ≤ 1 / 2 ^ 1073 := by
  obtain ⟨h1, h2⟩ := twoProduct_bits a b
  unfold val rn
  rw [h1, h2]
  obtain ⟨f1, f2, he⟩ := two_product_err _ _ ha hb hsa hsb hprod
  exact ⟨f1, value_mul _ _ ha hb, f2, he⟩

#print axioms two_product_err
#print axioms twoProduct_err

end Library.Numerics.ErrorFree.TwoProductErrProof
