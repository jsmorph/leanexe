module

public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Float64.Atan.AtanTwoTheorem
public import Library.Numerics.Float64.Atan.AtanTwoSpecial
public import LeanExe.ProofKit.F64Exact
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
Enclosure of `atan2`.  Mathlib has no real `atan2`, so `atan2 y x` is the argument of the complex
number `x + y i`, the angle of the point `(x, y)` in `(-π, π]`, which the accuracy theorem of the
library's `atan2` names.  The quadrant lemmas relate it to `Real.arctan`: `arctan (y / x)` for
`x > 0`, `arctan (y / x) + π` for `x < 0 ≤ y`, `arctan (y / x) - π` for `x < 0` and `y < 0`, and
`±π/2` on the y-axis; `π/2 - arctan (x / y)` for `y > 0` and `-π/2 - arctan (x / y)` for `y < 0`
give the monotonicity on each part of the plane.  The lemmas `right_lower` to `lower_upper` place
the least and the greatest angle over a box at the corners that `atan2I` reads.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps)
open CodeLib.IEEE64 (value Finite)

/-! ### The real `atan2` -/

/-- The angle of the point `(x, y)`: the argument of `x + y i`, in `(-π, π]`, and 0 at the
origin. -/
noncomputable def atan2 (y x : ℝ) : ℝ := Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)

theorem point_re (y x : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
theorem point_im (y x : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

/-- Right of the y-axis, the angle is `arctan (y / x)`. -/
theorem atan2_of_pos {y x : ℝ} (hx : 0 < x) : atan2 y x = Real.arctan (y / x) := by
  unfold atan2
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hre : z.re = x := point_re y x
  have him : z.im = y := point_im y x
  have hb := (Complex.abs_arg_lt_pi_div_two_iff (z := z)).mpr (Or.inl (by rw [hre]; exact hx))
  have ht := Complex.tan_arg z
  rw [hre, him] at ht
  rw [← ht, Real.arctan_tan (by linarith [(abs_lt.mp hb).1]) (abs_lt.mp hb).2]

theorem ne_zero_of_im {y x : ℝ} (hy : y ≠ 0) : ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hy this

/-- Above the x-axis, the angle is `π/2 - arctan (x / y)`. -/
theorem atan2_of_y_pos {y x : ℝ} (hy : 0 < y) :
    atan2 y x = Real.pi / 2 - Real.arctan (x / y) := by
  unfold atan2
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hre : z.re = x := point_re y x
  have him : z.im = y := point_im y x
  have hz : z ≠ 0 := ne_zero_of_im hy.ne'
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0 : 0 < Complex.arg z := by
    rcases (Complex.arg_nonneg_iff.mpr (by rw [him]; exact hy.le)).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.mp h.symm).2 (by rw [him]; exact hy.ne')
  have hp : Complex.arg z < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [him]; exact hy.ne'))
  have hs := Complex.sin_arg z
  have hc := Complex.cos_arg hz
  rw [him] at hs
  rw [hre] at hc
  have ht : Real.tan (Complex.arg z - Real.pi / 2) = -(x / y) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, hs, hc]
    field_simp
  have := Real.arctan_tan (x := Complex.arg z - Real.pi / 2) (by linarith) (by linarith)
  rw [ht, Real.arctan_neg] at this
  linarith

/-- Below the x-axis, the angle is `-π/2 - arctan (x / y)`. -/
theorem atan2_of_y_neg {y x : ℝ} (hy : y < 0) :
    atan2 y x = -(Real.pi / 2) - Real.arctan (x / y) := by
  unfold atan2
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hre : z.re = x := point_re y x
  have him : z.im = y := point_im y x
  have hz : z ≠ 0 := ne_zero_of_im hy.ne
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h0 : Complex.arg z < 0 := Complex.arg_neg_iff.mpr (by rw [him]; exact hy)
  have hp : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hs := Complex.sin_arg z
  have hc := Complex.cos_arg hz
  rw [him] at hs
  rw [hre] at hc
  have ht : Real.tan (Complex.arg z + Real.pi / 2) = -(x / y) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, hs, hc]
    field_simp
  have := Real.arctan_tan (x := Complex.arg z + Real.pi / 2) (by linarith) (by linarith)
  rw [ht, Real.arctan_neg] at this
  linarith

/-- Left of the y-axis, on or above the x-axis, the angle is `arctan (y / x) + π`. -/
theorem atan2_of_neg_of_nonneg {y x : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    atan2 y x = Real.arctan (y / x) + Real.pi := by
  rcases hy.lt_or_eq with hy | hy
  · rw [atan2_of_y_pos hy]
    have hq : x / y < 0 := div_neg_of_neg_of_pos hx hy
    have := Real.arctan_inv_of_neg hq
    rw [inv_div] at this
    linarith
  · subst hy
    unfold atan2
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_div, Real.arctan_zero, zero_add]
    exact Complex.arg_ofReal_of_neg hx

/-- Left of the y-axis and below the x-axis, the angle is `arctan (y / x) - π`. -/
theorem atan2_of_neg_of_neg {y x : ℝ} (hx : x < 0) (hy : y < 0) :
    atan2 y x = Real.arctan (y / x) - Real.pi := by
  rw [atan2_of_y_neg hy]
  have hq : 0 < x / y := div_pos_of_neg_of_neg hx hy
  have := Real.arctan_inv_of_pos hq
  rw [inv_div] at this
  linarith

/-- On the positive y-axis, the angle is `π/2`. -/
theorem atan2_zero_left_pos {y : ℝ} (hy : 0 < y) : atan2 y 0 = Real.pi / 2 := by
  rw [atan2_of_y_pos hy, zero_div, Real.arctan_zero, sub_zero]

/-- On the negative y-axis, the angle is `-π/2`. -/
theorem atan2_zero_left_neg {y : ℝ} (hy : y < 0) : atan2 y 0 = -(Real.pi / 2) := by
  rw [atan2_of_y_neg hy, zero_div, Real.arctan_zero, sub_zero]

theorem div_le_div_pos {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := (div_le_div_iff₀ hb hd).mpr h

theorem div_le_div_neg {a b c d : ℝ} (hb : b < 0) (hd : d < 0) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [← neg_div_neg_eq a b, ← neg_div_neg_eq c d]
  exact div_le_div_pos (by linarith) (by linarith) (by nlinarith)

/-- Right of the y-axis: the least angle over the box. -/
theorem right_lower {xl xh yl x y : ℝ} (hxl : 0 < xl) (hx1 : xl ≤ x) (hx2 : x ≤ xh)
    (hy1 : yl ≤ y) : (0 ≤ yl → atan2 yl xh ≤ atan2 y x) ∧ (yl < 0 → atan2 yl xl ≤ atan2 y x) := by
  have hx : 0 < x := hxl.trans_le hx1
  have hxh : 0 < xh := hx.trans_le hx2
  rw [atan2_of_pos hx]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [atan2_of_pos hxh]
    exact Real.arctan_mono (div_le_div_pos hxh hx (by nlinarith))
  · rw [atan2_of_pos hxl]
    exact Real.arctan_mono (div_le_div_pos hxl hx (by nlinarith))

/-- Right of the y-axis: the greatest angle over the box. -/
theorem right_upper {xl xh yh x y : ℝ} (hxl : 0 < xl) (hx1 : xl ≤ x) (hx2 : x ≤ xh)
    (hy2 : y ≤ yh) : (0 ≤ yh → atan2 y x ≤ atan2 yh xl) ∧ (yh < 0 → atan2 y x ≤ atan2 yh xh) := by
  have hx : 0 < x := hxl.trans_le hx1
  have hxh : 0 < xh := hx.trans_le hx2
  rw [atan2_of_pos hx]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [atan2_of_pos hxl]
    exact Real.arctan_mono (div_le_div_pos hx hxl (by nlinarith))
  · rw [atan2_of_pos hxh]
    exact Real.arctan_mono (div_le_div_pos hx hxh (by nlinarith))

/-- Above the x-axis: the least angle over the box. -/
theorem upper_lower {xh yl yh x y : ℝ} (hyl : 0 < yl) (hx2 : x ≤ xh) (hy1 : yl ≤ y)
    (hy2 : y ≤ yh) : (0 ≤ xh → atan2 yl xh ≤ atan2 y x) ∧ (xh < 0 → atan2 yh xh ≤ atan2 y x) := by
  have hy : 0 < y := hyl.trans_le hy1
  have hyh : 0 < yh := hy.trans_le hy2
  rw [atan2_of_y_pos hy]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [atan2_of_y_pos hyl]
    have := Real.arctan_mono (div_le_div_pos hy hyl (by nlinarith) : x / y ≤ xh / yl)
    linarith
  · rw [atan2_of_y_pos hyh]
    have := Real.arctan_mono (div_le_div_pos hy hyh (by nlinarith) : x / y ≤ xh / yh)
    linarith

/-- Above the x-axis, with the box reaching the y-axis or beyond: the greatest angle. -/
theorem upper_upper {xl yl x y : ℝ} (hyl : 0 < yl) (hxl : xl ≤ 0) (hx1 : xl ≤ x) (hy1 : yl ≤ y) :
    atan2 y x ≤ atan2 yl xl := by
  have hy : 0 < y := hyl.trans_le hy1
  rw [atan2_of_y_pos hy, atan2_of_y_pos hyl]
  have := Real.arctan_mono (div_le_div_pos hyl hy (by nlinarith) : xl / yl ≤ x / y)
  linarith

/-- Below the x-axis, with the box reaching the y-axis or beyond: the least angle. -/
theorem lower_lower {xl yh x y : ℝ} (hyh : yh < 0) (hxl : xl ≤ 0) (hx1 : xl ≤ x) (hy2 : y ≤ yh) :
    atan2 yh xl ≤ atan2 y x := by
  have hy : y < 0 := hy2.trans_lt hyh
  rw [atan2_of_y_neg hy, atan2_of_y_neg hyh]
  have := Real.arctan_mono (div_le_div_neg hy hyh (by nlinarith) : x / y ≤ xl / yh)
  linarith

/-- Below the x-axis: the greatest angle over the box. -/
theorem lower_upper {xh yl yh x y : ℝ} (hyh : yh < 0) (hx2 : x ≤ xh) (hy1 : yl ≤ y)
    (hy2 : y ≤ yh) : (0 ≤ xh → atan2 y x ≤ atan2 yh xh) ∧ (xh < 0 → atan2 y x ≤ atan2 yl xh) := by
  have hy : y < 0 := hy2.trans_lt hyh
  have hyl : yl < 0 := hy1.trans_lt hy
  rw [atan2_of_y_neg hy]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [atan2_of_y_neg hyh]
    have := Real.arctan_mono (div_le_div_neg hyh hy (by nlinarith) : xh / yh ≤ x / y)
    linarith
  · rw [atan2_of_y_neg hyl]
    have := Real.arctan_mono (div_le_div_neg hyl hy (by nlinarith) : xh / yl ≤ x / y)
    linarith

/-! ### The interval `atan2` -/

theorem within_zero_word (n : ℕ) (w : UInt64) (hw : w = 0 ∨ w = 0x8000000000000000) :
    WithinSteps n 0 w := by
  have h0 : F64SignedRounding.roundNearestEven 0 = 0 := by
    simp [F64SignedRounding.roundNearestEven, F64SignedRounding.positive_reference_zero]
  have p0 : position 0 = 0 := by decide
  unfold WithinSteps
  rw [h0, p0]
  rcases hw with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rw [p0]; simp
  · have p1 : position 0x8000000000000000 = 0 := by decide
    refine ⟨by decide, ?_⟩
    rw [p1]; simp

/-- The library's `atan2` at a corner that is not on the closed negative x-axis is within two
steps of the nearest-even rounding of the angle. -/
theorem atan2_corner_within (yc xc : Float) (fy : Finite yc.toBits) (fx : Finite xc.toBits)
    (h : value yc.toBits ≠ 0 ∨ 0 < value xc.toBits) :
    WithinSteps 2 (atan2 (value yc.toBits) (value xc.toBits)) (Atan.atan2 yc xc).toBits := by
  by_cases hy0 : value yc.toBits = 0
  · have hx := h.resolve_left (not_not.mpr hy0)
    have hz := (Atan.AtanTwoBits.value_eq_zero_iff yc.toBits).mp hy0
    have hw : yc.toBits = 0 ∨ yc.toBits = 0x8000000000000000 := by
      have := yc.toBits.toNat_lt
      rcases (show yc.toBits.toNat = 0 ∨ yc.toBits.toNat = 2 ^ 63 by omega) with e | e
      · exact Or.inl (UInt64.toNat_inj.mp (by rw [e]; rfl))
      · exact Or.inr (UInt64.toNat_inj.mp (by rw [e]; rfl))
    rw [Atan.AtanTwoSpecial.atan2_zero yc xc hw (CodeLib.IEEE64.not_nan_of_finite fx),
      F64Exact.sign_of_pos _ hx]
    simp only [Bool.false_eq_true, ite_false]
    have ha : atan2 (value yc.toBits) (value xc.toBits) = 0 := by
      rw [atan2_of_pos hx, hy0, zero_div, Real.arctan_zero]
    rw [ha]
    exact within_zero_word 2 _ hw
  · exact Atan.AtanTwoTheorem.atan2_within_two yc xc fy fx hy0

/-- An accepted `atan2I` comes from accepted operands whose points `(t, s)` lie off the origin
and the negative x-axis, and it contains the angle of each such point. -/
theorem atan2I_sound {y x : Interval} (h : (atan2I y x).status = 0) :
    y.status = 0 ∧ x.status = 0 ∧ ∀ s t, Contains y s → Contains x t →
      (0 < t ∨ s ≠ 0) ∧ Contains (atan2I y x) (atan2 s t) := by
  unfold atan2I at h ⊢
  by_cases hs : (y.status == 0 && x.status == 0) = true
  · rw [ite_eq_left hs] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    refine ⟨hs.1, hs.2, fun s t hys hxt => ?_⟩
    obtain ⟨-, fy1, fy2, y1, y2⟩ := hys
    obtain ⟨-, fx1, fx2, x1, x2⟩ := hxt
    by_cases c1 : 0 < x.lo
    · rw [ite_eq_left c1] at h ⊢
      dsimp only at h ⊢
      have xl0 := (pos_iff_value fx1).mp c1
      have xh0 : 0 < value x.hi.toBits := by linarith
      obtain ⟨-, hl, hh, he⟩ := join_accepted h
      rw [he]
      refine ⟨Or.inl (by linarith), rfl, ?_, ?_, ?_, ?_⟩
      · by_cases d : 0 ≤ y.lo
        · rw [ite_eq_left d] at hl ⊢; exact (outward3_lower (atan2_corner_within _ _ fy1 fx2
            (Or.inr xh0)) hl).1
        · rw [ite_eq_right d] at hl ⊢; exact (outward3_lower (atan2_corner_within _ _ fy1 fx1
            (Or.inr xl0)) hl).1
      · by_cases d : 0 ≤ y.hi
        · rw [ite_eq_left d] at hh ⊢; exact (outward3_upper (atan2_corner_within _ _ fy2 fx1
            (Or.inr xl0)) hh).1
        · rw [ite_eq_right d] at hh ⊢; exact (outward3_upper (atan2_corner_within _ _ fy2 fx2
            (Or.inr xh0)) hh).1
      · have r := right_lower xl0 x1 x2 y1
        by_cases d : 0 ≤ y.lo
        · rw [ite_eq_left d] at hl ⊢
          exact (outward3_lower (atan2_corner_within _ _ fy1 fx2 (Or.inr xh0)) hl).2.trans
            (r.1 ((nonneg_iff_value fy1).mp d))
        · rw [ite_eq_right d] at hl ⊢
          exact (outward3_lower (atan2_corner_within _ _ fy1 fx1 (Or.inr xl0)) hl).2.trans
            (r.2 (lt_of_not_ge fun e => d ((nonneg_iff_value fy1).mpr e)))
      · have r := right_upper xl0 x1 x2 y2
        by_cases d : 0 ≤ y.hi
        · rw [ite_eq_left d] at hh ⊢
          exact (r.1 ((nonneg_iff_value fy2).mp d)).trans
            (outward3_upper (atan2_corner_within _ _ fy2 fx1 (Or.inr xl0)) hh).2
        · rw [ite_eq_right d] at hh ⊢
          exact (r.2 (lt_of_not_ge fun e => d ((nonneg_iff_value fy2).mpr e))).trans
            (outward3_upper (atan2_corner_within _ _ fy2 fx2 (Or.inr xh0)) hh).2
    · rw [ite_eq_right c1] at h ⊢
      have xl0 : value x.lo.toBits ≤ 0 := le_of_not_gt fun e => c1 ((pos_iff_value fx1).mpr e)
      by_cases c2 : 0 < y.lo
      · rw [ite_eq_left c2] at h ⊢
        dsimp only at h ⊢
        have yl0 := (pos_iff_value fy1).mp c2
        have yh0 : 0 < value y.hi.toBits := by linarith
        obtain ⟨-, hl, hh, he⟩ := join_accepted h
        rw [he]
        have wu := atan2_corner_within _ _ fy1 fx1 (Or.inl yl0.ne')
        refine ⟨Or.inr (by linarith), rfl, ?_, (outward3_upper wu hh).1, ?_,
          (upper_upper yl0 xl0 x1 y1).trans (outward3_upper wu hh).2⟩
        · by_cases d : 0 ≤ x.hi
          · rw [ite_eq_left d] at hl ⊢; exact (outward3_lower (atan2_corner_within _ _ fy1 fx2
              (Or.inl yl0.ne')) hl).1
          · rw [ite_eq_right d] at hl ⊢; exact (outward3_lower (atan2_corner_within _ _ fy2 fx2
              (Or.inl yh0.ne')) hl).1
        · have r := upper_lower yl0 x2 y1 y2
          by_cases d : 0 ≤ x.hi
          · rw [ite_eq_left d] at hl ⊢
            exact (outward3_lower (atan2_corner_within _ _ fy1 fx2 (Or.inl yl0.ne')) hl).2.trans
              (r.1 ((nonneg_iff_value fx2).mp d))
          · rw [ite_eq_right d] at hl ⊢
            exact (outward3_lower (atan2_corner_within _ _ fy2 fx2 (Or.inl yh0.ne')) hl).2.trans
              (r.2 (lt_of_not_ge fun e => d ((nonneg_iff_value fx2).mpr e)))
      · rw [ite_eq_right c2] at h ⊢
        by_cases c3 : y.hi < 0
        · rw [ite_eq_left c3] at h ⊢
          dsimp only at h ⊢
          have yh0 := (neg_iff_value fy2).mp c3
          have yl0 : value y.lo.toBits < 0 := by linarith
          obtain ⟨-, hl, hh, he⟩ := join_accepted h
          rw [he]
          have wl := atan2_corner_within _ _ fy2 fx1 (Or.inl yh0.ne)
          refine ⟨Or.inr (by linarith), rfl, (outward3_lower wl hl).1, ?_,
            (outward3_lower wl hl).2.trans (lower_lower yh0 xl0 x1 y2), ?_⟩
          · by_cases d : 0 ≤ x.hi
            · rw [ite_eq_left d] at hh ⊢; exact (outward3_upper (atan2_corner_within _ _ fy2 fx2
                (Or.inl yh0.ne)) hh).1
            · rw [ite_eq_right d] at hh ⊢; exact (outward3_upper (atan2_corner_within _ _ fy1 fx2
                (Or.inl yl0.ne)) hh).1
          · have r := lower_upper yh0 x2 y1 y2
            by_cases d : 0 ≤ x.hi
            · rw [ite_eq_left d] at hh ⊢
              exact (r.1 ((nonneg_iff_value fx2).mp d)).trans
                (outward3_upper (atan2_corner_within _ _ fy2 fx2 (Or.inl yh0.ne)) hh).2
            · rw [ite_eq_right d] at hh ⊢
              exact (r.2 (lt_of_not_ge fun e => d ((nonneg_iff_value fx2).mpr e))).trans
                (outward3_upper (atan2_corner_within _ _ fy1 fx2 (Or.inl yl0.ne)) hh).2
        · rw [ite_eq_right c3] at h
          exact absurd h (by decide)
  · rw [ite_eq_right hs] at h
    exact absurd h (by decide)

theorem encloses_atan2I {y x : Interval} {s t : ℝ} (hy : Encloses y s) (hx : Encloses x t) :
    Encloses (atan2I y x) (atan2 s t) := fun h => by
  obtain ⟨sy, sx, hc⟩ := atan2I_sound h
  exact (hc s t (hy sy) (hx sx)).2

/-! ### Acceptance -/

theorem abs_atan2_le (s t : ℝ) : |atan2 s t| ≤ 4 := by
  unfold atan2
  have h1 := Complex.abs_arg_le_pi ((t : ℂ) + (s : ℂ) * Complex.I)
  have h2 := Real.pi_le_four
  linarith

/-- `atan2I` accepts every box that contains a point and lies right of the y-axis, above the
x-axis, or below it. -/
theorem atan2I_accepted {y x : Interval} {s t : ℝ} (hy : Contains y s) (hx : Contains x t)
    (hd : 0 < value x.lo.toBits ∨ 0 < value y.lo.toBits ∨ value y.hi.toBits < 0) :
    (atan2I y x).status = 0 := by
  obtain ⟨sy, fy1, fy2, y1, y2⟩ := hy
  obtain ⟨sx, fx1, fx2, x1, x2⟩ := hx
  have bnd : ∀ u v : ℝ, |atan2 u v| ≤ 2 ^ 1023 := fun u v => small_le_top (abs_atan2_le u v)
  unfold atan2I
  rw [ite_eq_left (by simp [sy, sx])]
  by_cases c1 : 0 < x.lo
  · rw [ite_eq_left c1]
    dsimp only
    have p1 := (pos_iff_value fx1).mp c1
    have p2 : 0 < value x.hi.toBits := by linarith
    refine join_accepted_of rfl ?_ ?_ <;> split_ifs <;>
      first
      | exact outward3_accepted_of (atan2_corner_within _ _ fy1 fx1 (Or.inr p1)) (bnd _ _)
      | exact outward3_accepted_of (atan2_corner_within _ _ fy1 fx2 (Or.inr p2)) (bnd _ _)
      | exact outward3_accepted_of (atan2_corner_within _ _ fy2 fx1 (Or.inr p1)) (bnd _ _)
      | exact outward3_accepted_of (atan2_corner_within _ _ fy2 fx2 (Or.inr p2)) (bnd _ _)
  · rw [ite_eq_right c1]
    have c1' : ¬ 0 < value x.lo.toBits := fun h => c1 ((pos_iff_value fx1).mpr h)
    by_cases c2 : 0 < y.lo
    · rw [ite_eq_left c2]
      dsimp only
      have p1 := (pos_iff_value fy1).mp c2
      have p2 : 0 < value y.hi.toBits := by linarith
      refine join_accepted_of rfl ?_ ?_ <;> (try split_ifs) <;>
        first
        | exact outward3_accepted_of (atan2_corner_within _ _ fy1 fx1 (Or.inl p1.ne')) (bnd _ _)
        | exact outward3_accepted_of (atan2_corner_within _ _ fy1 fx2 (Or.inl p1.ne')) (bnd _ _)
        | exact outward3_accepted_of (atan2_corner_within _ _ fy2 fx2 (Or.inl p2.ne')) (bnd _ _)
    · rw [ite_eq_right c2]
      have c2' : ¬ 0 < value y.lo.toBits := fun h => c2 ((pos_iff_value fy1).mpr h)
      have n2 : value y.hi.toBits < 0 := by
        rcases hd with h | h | h
        · exact absurd h c1'
        · exact absurd h c2'
        · exact h
      have n1 : value y.lo.toBits < 0 := by linarith
      rw [ite_eq_left ((neg_iff_value fy2).mpr n2)]
      dsimp only
      refine join_accepted_of rfl ?_ ?_ <;> (try split_ifs) <;>
        first
        | exact outward3_accepted_of (atan2_corner_within _ _ fy1 fx2 (Or.inl n1.ne)) (bnd _ _)
        | exact outward3_accepted_of (atan2_corner_within _ _ fy2 fx1 (Or.inl n2.ne)) (bnd _ _)
        | exact outward3_accepted_of (atan2_corner_within _ _ fy2 fx2 (Or.inl n2.ne)) (bnd _ _)

/-! ### Statuses -/

theorem atan2I_status (y x : Interval) : (atan2I y x).status = 0 ∨ (atan2I y x).status = 1 := by
  unfold atan2I
  split_ifs <;> first | exact join_status_01 _ _ _ | exact Or.inr rfl

#print axioms atan2_of_pos
#print axioms atan2_of_neg_of_nonneg
#print axioms atan2_of_neg_of_neg
#print axioms atan2_zero_left_pos
#print axioms atan2_zero_left_neg
#print axioms atan2I_sound
#print axioms encloses_atan2I
#print axioms atan2I_accepted

end Library.Numerics.Interval
