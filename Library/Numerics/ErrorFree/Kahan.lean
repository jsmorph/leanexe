module

public import Library.Numerics.ErrorFree.KahanStep
public import Library.Numerics.ErrorFree.Sum2

@[expose] public section

/-!
The error bound of Kahan's summation with the leading constant 5/2.

Over a prefix of `k` elements with exact sum `T` and magnitude sum `A`, the state `(s, c)` keeps the
invariant `KInv`: both words finite, `InvC s c`, the invariant of `inv_step`, `|c| ≤ 2 u |s|`, and
`|s - c - T| ≤ G` with `G ≤ ((3/2) u (1 + u) + 5 k u²) A`.  A step adds `β - ε` to `s - c - T`,
and `step_err` bounds `|β| + |ε|` by `(3/2) u (1 + u) |x - c| + u |δ|`.  The final sum
satisfies `s' - T' = (s - c - T) + β - δ`, so `|s' - T'| ≤ G + |β| + |δ|`, whose first-order part is
`(3/2) u A + u |x| + u A' ≤ (5/2) u A'`.  With `n u ≤ 1/10` the second-order terms stay below
`7 n u² A`: `kahan_bound` states `|ŝ - Σ x| ≤ (5/2 u + 7 n u²) Σ |x|`.  The check's
`kahan_family` gives inputs whose error exceeds `2.49 u Σ |x|`, and five terms give
`2.2499999999999984 u Σ |x|`, so the form `(2u + c n u²) Σ |x|` that the request gives fails for
this algorithm in binary64 with ties to even unless `c` exceeds `4.5 · 10^14`.
-/

namespace Library.Numerics.ErrorFree.KahanProof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Grid Spec

set_option exponentiation.threshold 4096

/-- One step in real numbers: from the invariant's bound `G ≤ (a + q) A`, with `a = (3/2) u (1 + u)`,
`q ≤ u / 2`, and the bounds of one step, the new bound `G + |β| + |ε|` meets the invariant with
`q + 5 u²`, the old sum stays below `(1 + 5u) A`, and the final error `G + |β| + |δ|` lies below
`((5/2) u + (7/5) q + 7 u²) A'`. -/
theorem step_real (A X G S Cc V B Dl Ep W q : ℝ) (hA : 0 ≤ A) (hX : 0 ≤ X) (hG0 : 0 ≤ G)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2 ^ 53 / 2)
    (hG : G ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * A + q * A)
    (hS : S ≤ A + G + Cc) (hC : Cc ≤ 2 * (1 / 2 ^ 53) * S) (hV : V ≤ X + Cc)
    (hB : B ≤ 1 / 2 ^ 53 * V) (hW : W ≤ G + (A + X) + B) (hDl : Dl ≤ 1 / 2 ^ 53 * W)
    (hstep : B + Ep ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * V + 1 / 2 ^ 53 * Dl) :
    S ≤ (1 + 5 * (1 / 2 ^ 53)) * A ∧
      G + B + Ep ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * (A + X) +
        (q + 5 * (1 / 2 ^ 53) ^ 2) * (A + X) ∧
      G + B + Dl ≤ (5 / 2 * (1 / 2 ^ 53) + 7 / 5 * q + 7 * (1 / 2 ^ 53) ^ 2) * (A + X) := by
  have hqA : q * A ≤ 1 / 2 ^ 53 / 2 * A := mul_le_mul_of_nonneg_right hq hA
  have hqX : 0 ≤ q * X := mul_nonneg hq0 hX
  have hqA0 : 0 ≤ q * A := mul_nonneg hq0 hA
  have hS1 : S ≤ (1 + 5 * (1 / 2 ^ 53)) * A := by linarith
  refine ⟨hS1, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The old sum lies below `(1 + 5 u) A`. -/
theorem s_bound (S A G Cc q : ℝ) (hA : 0 ≤ A) (hS : S ≤ A + G + Cc)
    (hC : Cc ≤ 2 * (1 / 2 ^ 53) * S)
    (hG : G ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * A + q * A)
    (hqA : q * A ≤ 1 / 2 ^ 53 / 2 * A) : S ≤ (1 + 5 * (1 / 2 ^ 53)) * A := by
  linarith

/-- The magnitudes of `x - c`, `s + y`, and `y - δ` lie below the no-overflow bound. -/
theorem mag_bounds (X A S Cc V G q M : ℝ) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hV : V ≤ X + Cc) (hC : Cc ≤ 2 * (1 / 2 ^ 53) * S) (hS : S ≤ (1 + 5 * (1 / 2 ^ 53)) * A)
    (hG : G ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * A + q * A)
    (hqA : q * A ≤ 1 / 2 ^ 53 / 2 * A) (hov : (1 + 8 * (1 / 2 ^ 53)) * (A + X) < M) :
    V < M ∧ ∀ B W Dl : ℝ, B ≤ 1 / 2 ^ 53 * V → W ≤ G + (A + X) + B → W < M ∧
      (Dl ≤ 1 / 2 ^ 53 * W → V + B + Dl < M) := by
  have hV' : V ≤ X + 2 * (1 / 2 ^ 53) * ((1 + 5 * (1 / 2 ^ 53)) * A) := by
    have : 2 * (1 / 2 ^ 53) * S ≤ 2 * (1 / 2 ^ 53) * ((1 + 5 * (1 / 2 ^ 53)) * A) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  refine ⟨by linarith, fun B W Dl hB hW => ⟨by linarith, fun hD => by linarith⟩⟩

theorem step_bits (s c x : Float) :
    (kahanStep (s, c) x).1.toBits =
        Wasm.IEEE64.add s.toBits (Wasm.IEEE64.sub x.toBits c.toBits) ∧
      (kahanStep (s, c) x).2.toBits =
        Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add s.toBits
          (Wasm.IEEE64.sub x.toBits c.toBits)) s.toBits) (Wasm.IEEE64.sub x.toBits c.toBits) := by
  simp only [kahanStep, F64Bits.toBits_add, F64Bits.toBits_sub, and_self]

/-- Kahan's summation of a list, folded from `(0, 0)`. -/
def run (l : List Float) : Float × Float := l.foldl kahanStep (0.0, 0.0)

theorem run_append (l : List Float) (x : Float) : run (l ++ [x]) = kahanStep (run l) x := by
  unfold run; rw [List.foldl_append]; rfl

theorem kahan_run (xs : Array Float) : kahanSum xs = (run xs.toList).1 := by
  unfold kahanSum run; rw [Array.foldl_toList]

/-- The correction lies within `2 u |t|`. -/
theorem corr_le (t c : UInt64) (hinv : InvC t c) (hsub : Wasm.IEEE64.exponent t = 0 → value c = 0) :
    |value c| ≤ 2 * (1 / 2 ^ 53) * |value t| := by
  by_cases he : Wasm.IEEE64.exponent t = 0
  · rw [hsub he, abs_zero]; positivity
  · have hge := word_ge t (by omega)
    have h2 : |value c| ≤ 2 * hu t := by
      rcases hinv with h | ⟨-, h⟩
      · linarith [hu_pos t]
      · exact h
    have e : 2 * hu t = 2 * (1 / 2 ^ 53) * (2 ^ (52 + gx t) / 2 ^ 1074) := by
      unfold hu; rw [pow_add]; ring
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hge (by positivity))

/-- The invariant of a prefix `l` and the state `st` after it. -/
def KInv (l : List Float) (st : Float × Float) : Prop :=
  Finite st.1.toBits ∧ Finite st.2.toBits ∧ InvC st.1.toBits st.2.toBits ∧
    |val st.2| ≤ 2 * (1 / 2 ^ 53) * |val st.1| ∧
    ∃ G : ℝ, 0 ≤ G ∧ |val st.1 - val st.2 - (l.map val).sum| ≤ G ∧
      G ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * (l.map fun x => |val x|).sum +
        (5 * l.length * (1 / 2 ^ 53) ^ 2) * (l.map fun x => |val x|).sum

theorem kinv_nil : KInv [] (run []) := by
  have h0 : (0.0 : Float).toBits = 0 := rfl
  refine ⟨Sum2Proof.finite_zero, Sum2Proof.finite_zero, ?_, ?_, 0, le_rfl, ?_, ?_⟩
  · show InvC (0.0 : Float).toBits (0.0 : Float).toBits
    rw [h0]; exact invC_zero
  · show |val 0.0| ≤ _
    rw [Sum2Proof.val_zero, abs_zero]; positivity
  · show |val 0.0 - val 0.0 - _| ≤ 0
    simp [Sum2Proof.val_zero]
  · simp

theorem abs_sum_le (l : List Float) : |(l.map val).sum| ≤ (l.map fun x => |val x|).sum :=
  Library.Numerics.Reductions.SumError.abs_sum_le l val

theorem sum_abs_nonneg (l : List Float) : 0 ≤ (l.map fun x => |val x|).sum :=
  Library.Numerics.Reductions.SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)

/-- One step keeps the invariant and bounds the error of the new sum. -/
theorem kinv_step (l : List Float) (st : Float × Float) (x : Float) (hI : KInv l st)
    (hx : Finite x.toBits) (hk : ((l.length + 1 : ℕ) : ℝ) * (1 / 2 ^ 53) ≤ 1 / 10)
    (hov : (1 + 8 * (1 / 2 ^ 53)) * ((l ++ [x]).map fun x => |val x|).sum < maxFinite) :
    KInv (l ++ [x]) (kahanStep st x) ∧
      |val (kahanStep st x).1 - ((l ++ [x]).map val).sum| ≤
        (5 / 2 * (1 / 2 ^ 53) + 7 * ((l.length + 1 : ℕ) : ℝ) * (1 / 2 ^ 53) ^ 2) *
          ((l ++ [x]).map fun x => |val x|).sum := by
  obtain ⟨s, c⟩ := st
  obtain ⟨fs, fc, hinv, hcs, G, hG0, hD, hGb⟩ := hI
  dsimp only at fs fc hinv hcs hD
  obtain ⟨hb1, hb2⟩ := step_bits s c x
  unfold KInv
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, List.length_append, List.length_cons, List.length_nil, zero_add] at hov ⊢
  unfold val at hD hcs hGb hov ⊢
  rw [hb1, hb2]
  generalize hTd : (l.map fun x => value x.toBits).sum = Tl at hD ⊢
  have hTl : |Tl| ≤ (l.map fun x => |value x.toBits|).sum := by rw [← hTd]; exact abs_sum_le l
  have hA0 : 0 ≤ (l.map fun x => |value x.toBits|).sum := sum_abs_nonneg l
  generalize (l.map fun x => |value x.toBits|).sum = A at hTl hA0 hGb hov ⊢
  generalize s.toBits = sw at fs hinv hcs hD ⊢
  generalize c.toBits = cw at fc hinv hcs hD ⊢
  generalize x.toBits = xw at hx hov ⊢
  have hX0 : 0 ≤ |value xw| := abs_nonneg _
  have hTo : maxFinite < T := by rw [T_eq]; unfold maxFinite; norm_num
  have hw0 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  -- the bound on `q = 5 k u²`
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = 5 * (l.length : ℝ) * (1 / 2 ^ 53) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqd]; positivity
  have hk' : (l.length : ℝ) * (1 / 2 ^ 53) ≤ 1 / 10 - 1 / 2 ^ 53 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hk; linarith
  have hq : q ≤ 1 / 2 ^ 53 / 2 := by
    rw [hqd]
    have : 5 * (l.length : ℝ) * (1 / 2 ^ 53) ^ 2 = 5 * ((l.length : ℝ) * (1 / 2 ^ 53)) * (1 / 2 ^ 53) := by
      ring
    rw [this]
    have h2 : 5 * ((l.length : ℝ) * (1 / 2 ^ 53)) ≤ 1 / 2 := by linarith
    nlinarith
  have hGb' : G ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + 1 / 2 ^ 53) * A + q * A := by rw [hqd]; linarith
  have hqA : q * A ≤ 1 / 2 ^ 53 / 2 * A := mul_le_mul_of_nonneg_right hq hA0
  -- the old sum
  have hS : |value sw| ≤ A + G + |value cw| := by
    have := abs_add_le (value sw - value cw - Tl) (Tl + value cw)
    rw [show value sw - value cw - Tl + (Tl + value cw) = value sw by ring] at this
    have := abs_add_le Tl (value cw)
    linarith
  have hS1 : |value sw| ≤ (1 + 5 * (1 / 2 ^ 53)) * A := s_bound _ _ _ _ q hA0 hS hcs hGb' hqA
  -- `y = x - c`
  obtain ⟨hnc, hncv⟩ := F64Magnitude.negate_value cw fc
  have hV : |value xw - value cw| ≤ |value xw| + |value cw| := abs_sub _ _
  have hmag := mag_bounds _ _ _ _ _ G q maxFinite hA0 hX0 hV hcs hS1 hGb' hqA hov
  have hyT : |value xw + value (Wasm.IEEE64.negate cw)| < T := by
    rw [hncv, ← sub_eq_add_neg]
    exact lt_trans hmag.1 hTo
  have fy : Finite (Wasm.IEEE64.sub xw cw) := (Rounding.finite_add_iff _ _ hx hnc).mpr hyT
  have hβ1 : |value (Wasm.IEEE64.sub xw cw) - (value xw - value cw)| ≤
      1 / 2 ^ 53 * |value xw - value cw| := by
    have := add_rel _ _ hx hnc fy
    rwa [hncv, ← sub_eq_add_neg] at this
  have hβ2 : |value (Wasm.IEEE64.sub xw cw) - (value xw - value cw)| ≤ |value cw| := by
    have := (add_nearest _ _ hx hnc fy).2 xw hx
    rwa [hncv, ← sub_eq_add_neg, show value xw - (value xw - value cw) = value cw by ring] at this
  generalize Wasm.IEEE64.sub xw cw = yw at fy hβ1 hβ2 ⊢
  -- `t = s + y`
  have hW : |value sw + value yw| ≤ G + (A + |value xw|) +
      |value yw - (value xw - value cw)| := by
    have e : value sw + value yw = (value sw - value cw - Tl) + (Tl + value xw) +
        (value yw - (value xw - value cw)) := by ring
    rw [e]
    have h1 := abs_add_le ((value sw - value cw - Tl) + (Tl + value xw))
      (value yw - (value xw - value cw))
    have h2 := abs_add_le (value sw - value cw - Tl) (Tl + value xw)
    have h3 := abs_add_le Tl (value xw)
    linarith
  have htT : |value sw + value yw| < T := lt_trans ((hmag.2 _ _ 0 hβ1 hW).1) hTo
  have ft : Finite (Wasm.IEEE64.add sw yw) := (Rounding.finite_add_iff _ _ fs fy).mpr htT
  -- `z = t - s` is finite
  have hδ : |value sw + value yw - value (Wasm.IEEE64.add sw yw)| ≤
      1 / 2 ^ 53 * |value sw + value yw| := by
    rw [abs_sub_comm]; exact add_rel sw yw fs fy ft
  obtain ⟨hns, hnsv⟩ := F64Magnitude.negate_value sw fs
  have hzT : |value (Wasm.IEEE64.add sw yw) + value (Wasm.IEEE64.negate sw)| < T := by
    rw [hnsv, ← sub_eq_add_neg]
    have h1 : |value yw| ≤ |value xw - value cw| + |value yw - (value xw - value cw)| := by
      have := abs_add_le (value xw - value cw) (value yw - (value xw - value cw))
      rwa [show value xw - value cw + (value yw - (value xw - value cw)) = value yw by ring] at this
    have h2 : |value (Wasm.IEEE64.add sw yw) - value sw| ≤
        |value yw| + |value sw + value yw - value (Wasm.IEEE64.add sw yw)| := by
      have := abs_sub (value yw) (value sw + value yw - value (Wasm.IEEE64.add sw yw))
      rwa [show value yw - (value sw + value yw - value (Wasm.IEEE64.add sw yw)) =
        value (Wasm.IEEE64.add sw yw) - value sw by ring] at this
    have := (hmag.2 _ _ _ hβ1 hW).2 hδ
    exact lt_trans (by linarith) hTo
  have fz : Finite (Wasm.IEEE64.sub (Wasm.IEEE64.add sw yw) sw) :=
    (Rounding.finite_add_iff _ _ ft hns).mpr hzT
  -- the step lemmas
  obtain ⟨fc', hinv', hsub'⟩ := inv_step sw yw fs fy ft fz
  have hcs' := corr_le _ _ hinv' hsub'
  have hstep := step_err sw cw yw (value xw - value cw) fs fy ft fz hinv hβ1 hβ2
  obtain ⟨-, hG', hE'⟩ := step_real A (|value xw|) G (|value sw|) (|value cw|)
    (|value xw - value cw|) (|value yw - (value xw - value cw)|)
    (|value sw + value yw - value (Wasm.IEEE64.add sw yw)|)
    (|value (Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add sw yw) sw) yw) +
      (value sw + value yw - value (Wasm.IEEE64.add sw yw))|) (|value sw + value yw|) q
    hA0 hX0 hG0 hq0 hq hGb' hS hcs hV hβ1 hW hδ hstep
  generalize Wasm.IEEE64.sub (Wasm.IEEE64.sub (Wasm.IEEE64.add sw yw) sw) yw = cw' at *
  generalize Wasm.IEEE64.add sw yw = tw at *
  refine ⟨⟨ft, fc', hinv', hcs', G + |value yw - (value xw - value cw)| +
    |value cw' + (value sw + value yw - value tw)|, by positivity, ?_, ?_⟩, ?_⟩
  · -- the compensated error
    have e : value tw - value cw' - (Tl + value xw) = (value sw - value cw - Tl) +
        (value yw - (value xw - value cw)) - (value cw' + (value sw + value yw - value tw)) := by ring
    rw [e]
    have h1 := abs_sub ((value sw - value cw - Tl) + (value yw - (value xw - value cw)))
      (value cw' + (value sw + value yw - value tw))
    have h2 := abs_add_le (value sw - value cw - Tl) (value yw - (value xw - value cw))
    linarith
  · refine hG'.trans (le_of_eq ?_)
    rw [hqd]; push_cast; ring
  · -- the error of the new sum
    have e : value tw - (Tl + value xw) = (value sw - value cw - Tl) +
        (value yw - (value xw - value cw)) - (value sw + value yw - value tw) := by ring
    rw [e]
    have h1 := abs_sub ((value sw - value cw - Tl) + (value yw - (value xw - value cw)))
      (value sw + value yw - value tw)
    have h2 := abs_add_le (value sw - value cw - Tl) (value yw - (value xw - value cw))
    refine le_trans (by linarith) (hE'.trans (le_of_eq ?_))
    rw [hqd]; push_cast; ring

/-- The invariant holds after every prefix. -/
theorem run_kinv (l : List Float) (hf : ∀ x ∈ l, Finite x.toBits)
    (hk : (l.length : ℝ) * (1 / 2 ^ 53) ≤ 1 / 10)
    (hov : (1 + 8 * (1 / 2 ^ 53)) * (l.map fun x => |val x|).sum < maxFinite) :
    KInv l (run l) := by
  induction l using List.reverseRecOn with
  | nil => exact kinv_nil
  | append_singleton l x ih =>
    rw [run_append]
    have hlen : ((l ++ [x]).length : ℝ) = ((l.length + 1 : ℕ) : ℝ) := by simp
    rw [hlen] at hk
    refine (kinv_step l _ x (ih (fun y hy => hf y (by simp [hy])) ?_ ?_) (hf x (by simp)) hk hov).1
    · have : (l.length : ℝ) ≤ ((l.length + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    · have hA : (l.map fun x => |val x|).sum ≤ ((l ++ [x]).map fun x => |val x|).sum := by
        simp [abs_nonneg]
      have : (1 + 8 * (1 / 2 ^ 53) : ℝ) * (l.map fun x => |val x|).sum ≤
          (1 + 8 * (1 / 2 ^ 53)) * ((l ++ [x]).map fun x => |val x|).sum :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      linarith

/-- Kahan's compensated summation: for an array of `n` finite floats with `n u ≤ 1/10` and
`(1 + 8 u) Σ |x_i|` below the largest finite value, the result is finite and lies within
`(5/2 u + 7 n u²) Σ |x_i|` of the exact sum `Σ x_i`. -/
theorem kahan_bound (xs : Array Float) (hf : ∀ x ∈ xs, Finite x.toBits) (hn : xs.size * u ≤ 1 / 10)
    (hov : (1 + 8 * u) * absTotal xs < maxFinite) :
    Finite (kahanSum xs).toBits ∧
      |val (kahanSum xs) - total xs| ≤ (5 / 2 * u + 7 * xs.size * u ^ 2) * absTotal xs := by
  rw [kahan_run]
  unfold total absTotal at *
  rw [Sum2Proof.fin_sum xs val, Sum2Proof.fin_sum xs (fun x => |val x|)]
  rw [Sum2Proof.fin_sum xs (fun x => |val x|)] at hov
  have hlen : (xs.size : ℝ) = (xs.toList.length : ℝ) := by simp
  rw [hlen] at hn ⊢
  have hf' : ∀ x ∈ xs.toList, Finite x.toBits := fun x hx => hf x (Array.mem_toList_iff.mp hx)
  unfold u at hn hov ⊢
  generalize xs.toList = l at hf' hn hov ⊢
  rcases List.eq_nil_or_concat l with h | ⟨L, b, rfl⟩
  · subst h
    refine ⟨Sum2Proof.finite_zero, ?_⟩
    show |val 0.0 - _| ≤ _
    simp [Sum2Proof.val_zero]
  · simp only [List.concat_eq_append] at hf' hn hov ⊢
    rw [run_append]
    have hlen' : ((L ++ [b]).length : ℝ) = ((L.length + 1 : ℕ) : ℝ) := by simp
    rw [hlen'] at hn ⊢
    have hfL : ∀ y ∈ L, Finite y.toBits := fun y hy => hf' y (by simp [hy])
    have hkL : (L.length : ℝ) * (1 / 2 ^ 53) ≤ 1 / 10 := by
      have : (L.length : ℝ) ≤ ((L.length + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hovL : (1 + 8 * (1 / 2 ^ 53)) * (L.map fun x => |val x|).sum < maxFinite := by
      have hA : (L.map fun x => |val x|).sum ≤ ((L ++ [b]).map fun x => |val x|).sum := by
        simp [abs_nonneg]
      have : (1 + 8 * (1 / 2 ^ 53) : ℝ) * (L.map fun x => |val x|).sum ≤
          (1 + 8 * (1 / 2 ^ 53)) * ((L ++ [b]).map fun x => |val x|).sum :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      linarith
    obtain ⟨hI, hE⟩ := kinv_step L _ b (run_kinv L hfL hkL hovL) (hf' b (by simp)) hn hov
    exact ⟨hI.1, hE⟩

#print axioms kinv_step
#print axioms kahan_bound

end Library.Numerics.ErrorFree.KahanProof
