module

public import Library.Numerics.ErrorFree.Rounding
public import LeanExe.ProofKit.F64TopTwoSum
public import LeanExe.ProofKit.F64TopPack
public import LeanExe.ProofKit.F64SignedNearestSum

@[expose] public section

/-!
Exact rounded sums of binary64 words up to the overflow threshold.  A word's scaled value, its value
times `2 ^ 1074`, is a multiple of `2 ^ gx w`, where `gx w` is its exponent field less one, 0 for
the subnormal words (`onGrid_word`).  A real number on the grid `2 ^ k` with fewer than `2 ^ 53`
steps, or with `2 ^ 53` steps for `k ≤ 2044`, is held by a finite word (`rep_of_grid`,
`rep_of_grid_le`), up to the top binade.  The rounded sum of finite words is nearest among the
finite words below the threshold (`add_nearest`), so a sum that a word holds is exact
(`add_exact`), the rounding error of a sum is held by a word (`add_err`), a difference no larger than
either operand is exact (`sub_rep`, Sterbenz's lemma), and a sum below `2 ^ (53 + g)` scaled units
lies within half of `2 ^ g` units of its rounding (`half_spacing`).  The definitions `Rep`, `OnGrid`,
and `gx` restate those of the Erfc family's `ErfcEft`, so that this family imports no numerical
function's proof.
-/

namespace Library.Numerics.ErrorFree.Grid

open CodeLib.IEEE64 LeanExe.ProofKit

set_option exponentiation.threshold 4096

/-- The overflow threshold `2 ^ 1024 - 2 ^ 970`. -/
noncomputable abbrev T : ℝ := F64PositiveRounding.overflowThreshold

theorem T_eq : T = 2 ^ 1024 - 2 ^ 970 := rfl

/-- A real number that some finite word holds. -/
def Rep (r : ℝ) : Prop := ∃ w : UInt64, Finite w ∧ value w = r

theorem rep_word (w : UInt64) (h : Finite w) : Rep (value w) := ⟨w, h, rfl⟩

theorem rep_neg {r : ℝ} (h : Rep r) : Rep (-r) := by
  obtain ⟨w, hw, hv⟩ := h
  obtain ⟨hf, hn⟩ := F64Magnitude.negate_value w hw
  exact ⟨_, hf, by rw [hn, hv]⟩

theorem rep_zero : Rep 0 := ⟨0, by unfold CodeLib.IEEE64.Finite; decide, F64Magnitude.value_zero⟩

/-- `r` is a multiple of `2 ^ k` scaled units. -/
def OnGrid (r : ℝ) (k : ℕ) : Prop := ∃ n : ℤ, r = (n : ℝ) * 2 ^ k / 2 ^ 1074

theorem onGrid_mono {r : ℝ} {k j : ℕ} (h : OnGrid r k) (hjk : j ≤ k) : OnGrid r j := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n * 2 ^ (k - j), ?_⟩
  rw [hn]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]

theorem onGrid_add {r q : ℝ} {k : ℕ} (hr : OnGrid r k) (hq : OnGrid q k) :
    OnGrid (r + q) k := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hq
  exact ⟨n + m, by rw [hn, hm]; push_cast; ring⟩

theorem onGrid_sub {r q : ℝ} {k : ℕ} (hr : OnGrid r k) (hq : OnGrid q k) :
    OnGrid (r - q) k := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨m, hm⟩ := hq
  exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩

theorem onGrid_neg {r : ℝ} {k : ℕ} (hr : OnGrid r k) : OnGrid (-r) k := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨-n, by rw [hn]; push_cast; ring⟩

theorem onGrid_zero (k : ℕ) : OnGrid 0 k := ⟨0, by simp⟩

/-- The grid exponent of a word: its exponent field less one, and 0 for the subnormals. -/
def gx (w : UInt64) : ℕ := Wasm.IEEE64.exponent w - 1

theorem onGrid_word (w : UInt64) : OnGrid (value w) (gx w) := by
  obtain ⟨n, hn⟩ := F64SignedNearestSum.grid_dvd w
  refine ⟨n, ?_⟩
  unfold gx
  rw [value, hn]
  push_cast
  ring

theorem word_lt (w : UInt64) : |value w| < 2 ^ (53 + gx w) / 2 ^ 1074 :=
  F64SignedNearestSum.grid_bound w

theorem word_ge (w : UInt64) (h : 1 ≤ Wasm.IEEE64.exponent w) :
    2 ^ (52 + gx w) / 2 ^ 1074 ≤ |value w| := F64SignedNearestSum.grid_lower w h

/-- A word of grid exponent `g` is at most `(2 ^ 53 - 1) 2 ^ g` scaled units. -/
theorem word_le (w : UInt64) : |value w| ≤ (2 ^ 53 - 1) * 2 ^ gx w / 2 ^ 1074 := by
  obtain ⟨n, hn⟩ := onGrid_word w
  have h := word_lt w
  have hpos : (0 : ℝ) < 2 ^ gx w / 2 ^ 1074 := by positivity
  rw [hn, show (n : ℝ) * 2 ^ gx w / 2 ^ 1074 = (n : ℝ) * (2 ^ gx w / 2 ^ 1074) by ring, abs_mul,
    abs_of_pos hpos] at h ⊢
  rw [show (2 : ℝ) ^ (53 + gx w) / 2 ^ 1074 = 2 ^ 53 * (2 ^ gx w / 2 ^ 1074) by
    rw [pow_add]; ring] at h
  have h1 : |(n : ℝ)| < 2 ^ 53 := lt_of_mul_lt_mul_right h hpos.le
  have h2 : |n| < 2 ^ 53 := by exact_mod_cast h1
  have h3 : |n| ≤ 2 ^ 53 - 1 := by omega
  have h4 : |(n : ℝ)| ≤ 2 ^ 53 - 1 := by exact_mod_cast h3
  rw [show (2 ^ 53 - 1 : ℝ) * 2 ^ gx w / 2 ^ 1074 = (2 ^ 53 - 1) * (2 ^ gx w / 2 ^ 1074) by ring]
  exact mul_le_mul_of_nonneg_right h4 hpos.le

/-- A word of magnitude at least `2 ^ (52 + k)` scaled units has grid exponent at least `k`. -/
theorem gx_ge (w : UInt64) (k : ℕ) (h : 2 ^ (52 + k) / 2 ^ 1074 ≤ |value w|) : k ≤ gx w := by
  by_contra hc
  have h1 := word_lt w
  have h2 : (2 : ℝ) ^ (53 + gx w) ≤ 2 ^ (52 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ (53 + gx w) / 2 ^ 1074 ≤ 2 ^ (52 + k) / 2 ^ 1074 :=
    div_le_div_of_nonneg_right h2 (by positivity)
  linarith

/-- A word no larger than another has no larger grid exponent. -/
theorem gx_le_of_abs (a b : UInt64) (hab : |value b| ≤ |value a|) : gx b ≤ gx a := by
  by_contra h
  have hbe : 1 ≤ Wasm.IEEE64.exponent b := by unfold gx at h; omega
  have h1 := word_ge b hbe
  have h2 := word_lt a
  have h3 : (2 : ℝ) ^ (53 + gx a) ≤ 2 ^ (52 + gx b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ 1074)
  linarith

/-- The grid exponent of a finite word is at most 2045. -/
theorem gx_le (w : UInt64) (hw : Finite w) : gx w ≤ 2045 := by
  have he : Wasm.IEEE64.exponent w < 2048 := Nat.mod_lt _ (by norm_num)
  have hne : Wasm.IEEE64.exponent w ≠ 2047 := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hw
    simpa using hw
  unfold gx
  omega

/-- A finite word lies below the overflow threshold, at most `2 ^ 1024 - 2 ^ 971`. -/
theorem abs_le_max (w : UInt64) (hw : Finite w) : |value w| ≤ 2 ^ 1024 - 2 ^ 971 := by
  have h := word_le w
  have hg := gx_le w hw
  have h2 : (2 ^ 53 - 1 : ℝ) * 2 ^ gx w / 2 ^ 1074 ≤ (2 ^ 53 - 1) * 2 ^ 2045 / 2 ^ 1074 := by
    gcongr
    norm_num
  have h3 : (2 ^ 53 - 1 : ℝ) * 2 ^ 2045 / 2 ^ 1074 = 2 ^ 1024 - 2 ^ 971 := by norm_num
  linarith

theorem abs_lt_T (w : UInt64) (hw : Finite w) : |value w| < T := by
  have := abs_le_max w hw
  rw [T_eq]
  linarith [show (2 : ℝ) ^ 1024 - 2 ^ 971 < 2 ^ 1024 - 2 ^ 970 by norm_num]

/-- A number on the grid `2 ^ k`, `k ≤ 2045`, with fewer than `2 ^ 53` steps is held by a word. -/
theorem rep_grid (z : ℤ) (k : ℕ) (hz : |z| < 2 ^ 53) (hk : k ≤ 2045) :
    Rep ((z : ℝ) * 2 ^ k / 2 ^ 1074) := by
  have hz' : z.natAbs ≤ 2 ^ 53 - 1 := by
    have : ((z.natAbs : ℕ) : ℤ) < 2 ^ 53 := by rw [Int.natCast_natAbs]; exact hz
    omega
  have hmax : z.natAbs * 2 ^ k + 2 ^ 2044 < 2 ^ 2098 := by
    calc z.natAbs * 2 ^ k + 2 ^ 2044 ≤ (2 ^ 53 - 1) * 2 ^ 2045 + 2 ^ 2044 := by
          gcongr
      _ < 2 ^ 2098 := by norm_num
  obtain ⟨hf, hv⟩ := F64TopTwoSum.signed_grid_packing_top z k (by omega) hmax
  exact ⟨_, hf, by rw [value, hv]; push_cast; ring⟩

/-- A number on the grid `2 ^ k`, `k ≤ 2044`, with at most `2 ^ 53` steps is held by a word. -/
theorem rep_grid_le (z : ℤ) (k : ℕ) (hz : |z| ≤ 2 ^ 53) (hk : k ≤ 2044) :
    Rep ((z : ℝ) * 2 ^ k / 2 ^ 1074) := by
  have hz' : z.natAbs ≤ 2 ^ 53 := by
    have : ((z.natAbs : ℕ) : ℤ) ≤ 2 ^ 53 := by rw [Int.natCast_natAbs]; exact hz
    omega
  have hmax : z.natAbs * 2 ^ k + 2 ^ 2044 < 2 ^ 2098 := by
    calc z.natAbs * 2 ^ k + 2 ^ 2044 ≤ 2 ^ 53 * 2 ^ 2044 + 2 ^ 2044 := by
          gcongr
      _ < 2 ^ 2098 := by norm_num
  obtain ⟨hf, hv⟩ := F64TopTwoSum.signed_grid_packing_top z k hz' hmax
  exact ⟨_, hf, by rw [value, hv]; push_cast; ring⟩

theorem steps_lt {r : ℝ} {k : ℕ} {n : ℤ} (hn : r = (n : ℝ) * 2 ^ k / 2 ^ 1074)
    (hb : |r| < 2 ^ (53 + k) / 2 ^ 1074) : |n| < 2 ^ 53 := by
  have hpos : (0 : ℝ) < 2 ^ k / 2 ^ 1074 := by positivity
  rw [hn, show (n : ℝ) * 2 ^ k / 2 ^ 1074 = (n : ℝ) * (2 ^ k / 2 ^ 1074) by ring, abs_mul,
    abs_of_pos hpos, show (2 : ℝ) ^ (53 + k) / 2 ^ 1074 = 2 ^ 53 * (2 ^ k / 2 ^ 1074) by
      rw [pow_add]; ring] at hb
  have h1 : |(n : ℝ)| < 2 ^ 53 := lt_of_mul_lt_mul_right hb hpos.le
  exact_mod_cast h1

theorem steps_le {r : ℝ} {k : ℕ} {n : ℤ} (hn : r = (n : ℝ) * 2 ^ k / 2 ^ 1074)
    (hb : |r| ≤ 2 ^ (53 + k) / 2 ^ 1074) : |n| ≤ 2 ^ 53 := by
  have hpos : (0 : ℝ) < 2 ^ k / 2 ^ 1074 := by positivity
  rw [hn, show (n : ℝ) * 2 ^ k / 2 ^ 1074 = (n : ℝ) * (2 ^ k / 2 ^ 1074) by ring, abs_mul,
    abs_of_pos hpos, show (2 : ℝ) ^ (53 + k) / 2 ^ 1074 = 2 ^ 53 * (2 ^ k / 2 ^ 1074) by
      rw [pow_add]; ring] at hb
  have h1 : |(n : ℝ)| ≤ 2 ^ 53 := le_of_mul_le_mul_right hb hpos
  exact_mod_cast h1

/-- A grid number below `2 ^ (53 + k)` scaled units is held by a word, for `k ≤ 2045`. -/
theorem rep_of_grid {r : ℝ} {k : ℕ} (h : OnGrid r k) (hk : k ≤ 2045)
    (hb : |r| < 2 ^ (53 + k) / 2 ^ 1074) : Rep r := by
  obtain ⟨n, hn⟩ := h
  rw [hn]
  exact rep_grid n k (steps_lt hn hb) hk

/-- A grid number at most `2 ^ (53 + k)` scaled units is held by a word, for `k ≤ 2044`. -/
theorem rep_of_grid_le {r : ℝ} {k : ℕ} (h : OnGrid r k) (hk : k ≤ 2044)
    (hb : |r| ≤ 2 ^ (53 + k) / 2 ^ 1074) : Rep r := by
  obtain ⟨n, hn⟩ := h
  rw [hn]
  exact rep_grid_le n k (steps_le hn hb) hk

/-- A power of two up to `2 ^ 2097` scaled units is held by a word. -/
theorem rep_pow (n : ℕ) (hn : n ≤ 2097) : Rep (2 ^ n / 2 ^ 1074) := by
  by_cases h : n ≤ 2044
  · have := rep_grid_le 1 n (by norm_num) h
    simpa using this
  · have := rep_grid (2 ^ (n - 2045)) 2045
      (by rw [abs_of_nonneg (by positivity)]; exact pow_lt_pow_right₀ (by norm_num) (by omega))
      le_rfl
    convert this using 1
    push_cast
    rw [← pow_add, Nat.sub_add_cancel (by omega)]

/-- `c` is no farther from `t` than any finite word. -/
def Nearest (c : UInt64) (t : ℝ) : Prop := ∀ v : UInt64, Finite v → |value c - t| ≤ |value v - t|

/-- A nearest word to a held number holds it. -/
theorem eq_of_nearest {c : UInt64} {r : ℝ} (hn : Nearest c r) (hr : Rep r) : value c = r := by
  obtain ⟨w, hw, hv⟩ := hr
  have h := hn w hw
  rw [hv, sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- A nearest word to `t` is at least any held `P ≤ |t|` in magnitude. -/
theorem nearest_ge {c : UInt64} {t P : ℝ} (hn : Nearest c t) (hP : Rep P) (_hP0 : 0 ≤ P)
    (htP : P ≤ |t|) : P ≤ |value c| := by
  have h3 := abs_sub_abs_le_abs_sub t (value c)
  rw [abs_sub_comm t] at h3
  rcases le_total 0 t with ht | ht
  · obtain ⟨w, hw, hv⟩ := hP
    have h := hn w hw
    rw [hv, abs_of_nonpos (show P - t ≤ 0 by rw [abs_of_nonneg ht] at htP; linarith)] at h
    rw [abs_of_nonneg ht] at h3 htP
    linarith
  · obtain ⟨w, hw, hv⟩ := rep_neg hP
    have h := hn w hw
    rw [hv, abs_of_nonneg (show 0 ≤ -P - t by rw [abs_of_nonpos ht] at htP; linarith)] at h
    rw [abs_of_nonpos ht] at h3 htP
    linarith

/-- A nearest word to `t` is at most any held `P ≥ |t|` in magnitude. -/
theorem nearest_le {c : UInt64} {t P : ℝ} (hn : Nearest c t) (hP : Rep P) (htP : |t| ≤ P) :
    |value c| ≤ P := by
  have h3 := abs_sub_abs_le_abs_sub (value c) t
  rcases le_total 0 t with ht | ht
  · obtain ⟨w, hw, hv⟩ := hP
    have h := hn w hw
    rw [hv, abs_of_nonneg (show 0 ≤ P - t by rw [abs_of_nonneg ht] at htP; linarith)] at h
    rw [abs_of_nonneg ht] at h3 htP
    linarith
  · obtain ⟨w, hw, hv⟩ := rep_neg hP
    have h := hn w hw
    rw [hv, abs_of_nonpos (show -P - t ≤ 0 by rw [abs_of_nonpos ht] at htP; linarith)] at h
    rw [abs_of_nonpos ht] at h3 htP
    linarith

/-- A finite rounded sum lies below the threshold and is nearest. -/
theorem add_nearest (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) :
    |value a + value b| < T ∧ Nearest (Wasm.IEEE64.add a b) (value a + value b) := by
  have hT := (Rounding.finite_add_iff a b ha hb).mp hs
  refine ⟨hT, fun v hv => ?_⟩
  rw [Rounding.value_add a b ha hb]
  exact (Rounding.reference_nearest _ hT v hv).2

/-- A sum that a word holds is computed exactly. -/
theorem add_exact (a b : UInt64) (ha : Finite a) (hb : Finite b) (hr : Rep (value a + value b)) :
    Finite (Wasm.IEEE64.add a b) ∧ value (Wasm.IEEE64.add a b) = value a + value b := by
  obtain ⟨w, hw, hv⟩ := hr
  have hT : |value a + value b| < T := by rw [← hv]; exact abs_lt_T w hw
  have hs : Finite (Wasm.IEEE64.add a b) := (Rounding.finite_add_iff a b ha hb).mpr hT
  exact ⟨hs, eq_of_nearest (add_nearest a b ha hb hs).2 ⟨w, hw, hv⟩⟩

theorem sub_eq (a b : UInt64) : Wasm.IEEE64.sub a b = Wasm.IEEE64.add a (Wasm.IEEE64.negate b) :=
  rfl

/-- A difference that a word holds is computed exactly. -/
theorem sub_exact (a b : UInt64) (ha : Finite a) (hb : Finite b) (hr : Rep (value a - value b)) :
    Finite (Wasm.IEEE64.sub a b) ∧ value (Wasm.IEEE64.sub a b) = value a - value b := by
  obtain ⟨hnb, hnv⟩ := F64Magnitude.negate_value b hb
  rw [sub_eq]
  rw [sub_eq_add_neg, ← hnv] at hr ⊢
  exact add_exact a _ ha hnb hr

/-- The rounding error of a finite sum is held by a word. -/
theorem add_err (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) :
    Rep (value a + value b - value (Wasm.IEEE64.add a b)) := by
  obtain ⟨hT, hn⟩ := add_nearest a b ha hb hs
  -- the operand of the finer grid bounds the error
  have key : ∀ x y : UInt64, Finite x → Finite y → gx y ≤ gx x →
      Nearest (Wasm.IEEE64.add a b) (value x + value y) →
      value x + value y = value a + value b →
      Rep (value x + value y - value (Wasm.IEEE64.add a b)) := by
    intro x y hx hy hxy hn' heq
    have hgx : OnGrid (value x) (gx y) := onGrid_mono (onGrid_word x) hxy
    have hsum : OnGrid (value x + value y) (gx y) := onGrid_add hgx (onGrid_word y)
    have hgy := gx_le y hy
    by_cases hsmall : |value x + value y| < 2 ^ (53 + gx y) / 2 ^ 1074
    · have hr := rep_of_grid hsum hgy hsmall
      rw [eq_of_nearest hn' hr, sub_self]
      exact rep_zero
    · push Not at hsmall
      have hP : Rep (2 ^ (52 + gx y) / 2 ^ 1074) := rep_pow _ (by omega)
      have hle : (2 : ℝ) ^ (52 + gx y) / 2 ^ 1074 ≤ 2 ^ (53 + gx y) / 2 ^ 1074 := by
        gcongr
        · norm_num
        · omega
      have hsge := nearest_ge hn' hP (by positivity) (le_trans hle hsmall)
      have hgs := gx_ge _ _ hsge
      have hgrid : OnGrid (value x + value y - value (Wasm.IEEE64.add a b)) (gx y) :=
        onGrid_sub hsum (onGrid_mono (onGrid_word _) hgs)
      have hey : |value x + value y - value (Wasm.IEEE64.add a b)| ≤ |value y| := by
        have h := hn' x hx
        rw [show value x - (value x + value y) = -value y by ring, abs_neg, abs_sub_comm] at h
        exact h
      exact rep_of_grid hgrid hgy (lt_of_le_of_lt hey (word_lt y))
  rcases le_total (gx b) (gx a) with hab | hab
  · exact key a b ha hb hab hn rfl
  · have := key b a hb ha hab (by rw [add_comm]; exact hn) (add_comm _ _)
    rwa [add_comm (value b)] at this

/-- Sterbenz's lemma up to the overflow threshold: a difference of finite words no larger than
either is held by a word. -/
theorem sub_rep (x y : UInt64) (hx : Finite x) (hy : Finite y)
    (h1 : |value x - value y| ≤ |value x|) (h2 : |value x - value y| ≤ |value y|) :
    Rep (value x - value y) := by
  rcases le_total (gx x) (gx y) with h | h
  · exact rep_of_grid (onGrid_sub (onGrid_word x) (onGrid_mono (onGrid_word y) h)) (gx_le x hx)
      (lt_of_le_of_lt h1 (word_lt x))
  · exact rep_of_grid (onGrid_sub (onGrid_mono (onGrid_word x) h) (onGrid_word y)) (gx_le y hy)
      (lt_of_le_of_lt h2 (word_lt y))

/-- A number below `2 ^ (53 + g)` scaled units and below the threshold lies within half of
`2 ^ g` units of a held grid number. -/
theorem near_grid (y : ℝ) (g : ℕ) (hg : g ≤ 2045) (hb : |y| < 2 ^ (53 + g) / 2 ^ 1074)
    (hT : |y| < T) : ∃ p, Rep p ∧ |p - y| ≤ 2 ^ g / 2 / 2 ^ 1074 := by
  set U : ℝ := 2 ^ g / 2 ^ 1074 with hU
  have hUp : 0 < U := by positivity
  set m : ℤ := ⌊y / U + 1 / 2⌋ with hm
  have hm1 : (m : ℝ) ≤ y / U + 1 / 2 := Int.floor_le _
  have hm2 : y / U + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  have hyU : |y / U| < 2 ^ 53 := by
    rw [abs_div, abs_of_pos hUp, div_lt_iff₀ hUp]
    rw [hU, show (2 : ℝ) ^ 53 * (2 ^ g / 2 ^ 1074) = 2 ^ (53 + g) / 2 ^ 1074 by rw [pow_add]; ring]
    exact hb
  have hmz : |m| ≤ 2 ^ 53 := by
    obtain ⟨l, r⟩ := abs_lt.mp hyU
    have h1 : (m : ℝ) < 2 ^ 53 + 1 := by linarith
    have h2 : (-2 ^ 53 - 1 : ℝ) < m := by linarith
    have h1' : m < 2 ^ 53 + 1 := by exact_mod_cast h1
    have h2' : -2 ^ 53 - 1 < m := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> omega
  have hdist : |(m : ℝ) * U - y| ≤ U / 2 := by
    have e : (m : ℝ) * U - y = U * ((m : ℝ) - y / U) := by field_simp
    rw [e, abs_mul, abs_of_pos hUp]
    have : |(m : ℝ) - y / U| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  refine ⟨(m : ℝ) * 2 ^ g / 2 ^ 1074, ?_, ?_⟩
  · by_cases hgl : g ≤ 2044
    · exact rep_grid_le m g hmz hgl
    · have hg2 : g = 2045 := by omega
      by_cases hlt : |m| < 2 ^ 53
      · exact rep_grid m g hlt hg
      · exfalso
        have hme : |(m : ℝ)| = 2 ^ 53 := by
          have : |m| = 2 ^ 53 := by omega
          exact_mod_cast this
        -- then |y| ≥ (2 ^ 53 - 1 / 2) U = T
        have h1 : |(m : ℝ) * U| - |y| ≤ U / 2 := by
          have := abs_sub_abs_le_abs_sub ((m : ℝ) * U) y
          linarith
        rw [abs_mul, hme, abs_of_pos hUp] at h1
        have hTv : T = (2 ^ 53 - 1 / 2) * U := by
          rw [hU, hg2, T_eq]; norm_num
        linarith
  · rw [show (m : ℝ) * 2 ^ g / 2 ^ 1074 = (m : ℝ) * U by rw [hU]; ring, hU]
    rw [hU] at hdist
    linarith

/-- A finite rounded sum below `2 ^ (53 + g)` scaled units lies within half of `2 ^ g` units of the
exact sum. -/
theorem half_spacing (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) (g : ℕ) (hg : g ≤ 2045)
    (hlt : |value a + value b| < 2 ^ (53 + g) / 2 ^ 1074) :
    |value (Wasm.IEEE64.add a b) - (value a + value b)| ≤ 2 ^ g / 2 / 2 ^ 1074 := by
  obtain ⟨hT, hn⟩ := add_nearest a b ha hb hs
  obtain ⟨p, ⟨w, hw, hv⟩, hp⟩ := near_grid _ g hg hlt hT
  have := hn w hw
  rw [hv] at this
  linarith

/-- The relative error of a finite rounded sum. -/
theorem add_rel (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hs : Finite (Wasm.IEEE64.add a b)) :
    |value (Wasm.IEEE64.add a b) - (value a + value b)| ≤ 1 / 2 ^ 53 * |value a + value b| := by
  have hT := (add_nearest a b ha hb hs).1
  have := (F64TopPack.add_real_relative_top a b ha hb hT).2
  simpa [unitRoundoff64] using this

#print axioms rep_of_grid
#print axioms add_exact
#print axioms add_err
#print axioms sub_rep
#print axioms half_spacing
#print axioms add_rel

end Library.Numerics.ErrorFree.Grid
