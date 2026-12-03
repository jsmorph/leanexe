module

public import Library.Numerics.ErrorFree.RoundingMul
public import Library.Numerics.ErrorFree.Exponent

@[expose] public section

/-!
Grids of products.  A product of numbers on the grids `2 ^ i` and `2 ^ j` scaled units lies on the
grid `2 ^ (i + j)` in units of `2 ^ -2148` (`OnGrid2`, `onGrid2_mul`).  Such a number with fewer
than `2 ^ 53` steps, at or above the grid of the least subnormal and below the overflow threshold,
is held by a word (`rep_of_grid2`).  The nearest word to a number on a grid lies on that grid
(`nearest_grid`).  `expo_cond` reads the Handbook's exponent condition `e_a + e_b ≥ -970` of the
specification as `gx a + gx b ≥ 1074` on words.
-/

namespace Library.Numerics.ErrorFree.Product

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid RoundingMul

set_option exponentiation.threshold 4096

/-- `r` is a multiple of `2 ^ j` units of `2 ^ -2148`. -/
def OnGrid2 (r : ℝ) (j : ℕ) : Prop := ∃ n : ℤ, r = (n : ℝ) * 2 ^ j / 2 ^ 2148

theorem onGrid2_mul {x y : ℝ} {i j : ℕ} (hx : OnGrid x i) (hy : OnGrid y j) :
    OnGrid2 (x * y) (i + j) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n * m, by rw [hn, hm]; push_cast; rw [pow_add]; field_simp⟩

theorem onGrid2_of {x : ℝ} {i : ℕ} (hx : OnGrid x i) : OnGrid2 x (i + 1074) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [hn, pow_add]; field_simp⟩

theorem onGrid2_mono {r : ℝ} {k j : ℕ} (h : OnGrid2 r k) (hjk : j ≤ k) : OnGrid2 r j := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n * 2 ^ (k - j), ?_⟩
  rw [hn]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]

theorem onGrid2_add {r q : ℝ} {k : ℕ} (hr : OnGrid2 r k) (hq : OnGrid2 q k) :
    OnGrid2 (r + q) k := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hq
  exact ⟨n + m, by rw [hn, hm]; push_cast; ring⟩

theorem onGrid2_sub {r q : ℝ} {k : ℕ} (hr : OnGrid2 r k) (hq : OnGrid2 q k) :
    OnGrid2 (r - q) k := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hq
  exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩

theorem onGrid_of_grid2 {r : ℝ} {j : ℕ} (h : OnGrid2 r j) (hj : 1074 ≤ j) : OnGrid r (j - 1074) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [hn, show j = (j - 1074) + 1074 by omega, pow_add, show j - 1074 + 1074 - 1074 = j - 1074 by
    omega]
  field_simp

/-- A grid number below `2 ^ (53 + k)` scaled units and below the threshold is held by a word. -/
theorem rep_of_grid_T {r : ℝ} {k : ℕ} (h : OnGrid r k) (hb : |r| < 2 ^ (53 + k) / 2 ^ 1074)
    (hT : |r| < T) : Rep r := by
  by_cases hk : k ≤ 2045
  · exact rep_of_grid h hk hb
  · obtain ⟨n, hn⟩ := h
    have hU : (0 : ℝ) < 2 ^ 2045 / 2 ^ 1074 := by positivity
    have e : (n : ℝ) * 2 ^ k / 2 ^ 1074 = ((n * 2 ^ (k - 2045) : ℤ) : ℝ) * 2 ^ 2045 / 2 ^ 1074 := by
      push_cast
      rw [mul_assoc, ← pow_add, show k - 2045 + 2045 = k by omega]
    rw [hn, e] at hT ⊢
    apply rep_grid _ 2045 _ le_rfl
    have h1 : |((n * 2 ^ (k - 2045) : ℤ) : ℝ)| * (2 ^ 2045 / 2 ^ 1074) < 2 ^ 53 * (2 ^ 2045 / 2 ^ 1074) := by
      rw [show ((n * 2 ^ (k - 2045) : ℤ) : ℝ) * 2 ^ 2045 / 2 ^ 1074 =
        ((n * 2 ^ (k - 2045) : ℤ) : ℝ) * (2 ^ 2045 / 2 ^ 1074) by ring, abs_mul, abs_of_pos hU] at hT
      refine lt_of_lt_of_le hT ?_
      rw [T_eq]; norm_num
    have h2 := lt_of_mul_lt_mul_right h1 hU.le
    exact_mod_cast h2

/-- A number on the grid `2 ^ j`, `j ≥ 1074`, in units of `2 ^ -2148`, with fewer than `2 ^ 53` steps
and below the threshold, is held by a word. -/
theorem rep_of_grid2 {r : ℝ} {j : ℕ} (h : OnGrid2 r j) (hj : 1074 ≤ j)
    (hb : |r| < 2 ^ (53 + j) / 2 ^ 2148) (hT : |r| < T) : Rep r := by
  apply rep_of_grid_T (onGrid_of_grid2 h hj) _ hT
  rw [show (2 : ℝ) ^ (53 + (j - 1074)) / 2 ^ 1074 = 2 ^ (53 + j) / 2 ^ 2148 by
    rw [show 53 + j = (53 + (j - 1074)) + 1074 by omega, pow_add,
      show (2 : ℝ) ^ 2148 = 2 ^ 1074 * 2 ^ 1074 by rw [← pow_add]]
    field_simp
    ring]
  exact hb

/-- The nearest word to a number on a grid lies on that grid. -/
theorem nearest_grid {c : UInt64} {y : ℝ} {j : ℕ} (hn : Nearest c y) (hT : |y| < T)
    (hg : OnGrid y j) : OnGrid (value c) j := by
  by_cases hs : |y| < 2 ^ (53 + j) / 2 ^ 1074
  · rw [eq_of_nearest hn (rep_of_grid_T hg hs hT)]; exact hg
  · push Not at hs
    have hj : 53 + j ≤ 2097 := by
      by_contra hc
      have h1 : (2 : ℝ) ^ 2098 / 2 ^ 1074 ≤ 2 ^ (53 + j) / 2 ^ 1074 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have h2 : T < 2 ^ 2098 / 2 ^ 1074 := by rw [T_eq]; norm_num
      linarith
    have hge := nearest_ge hn (rep_pow _ hj) (by positivity) hs
    exact onGrid_mono (onGrid_word c) (gx_ge c j (le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) hge))

/-- The Handbook's exponent condition `e_a + e_b ≥ -970` on words. -/
theorem expo_cond (a b : UInt64) :
    -970 ≤ Spec.expo (value a) + Spec.expo (value b) ↔ 1074 ≤ gx a + gx b := by
  rw [Exponent.expo_value, Exponent.expo_value]
  omega

#print axioms rep_of_grid2
#print axioms nearest_grid

end Library.Numerics.ErrorFree.Product
