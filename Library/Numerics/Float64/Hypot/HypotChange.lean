module

public import Library.Numerics.Float64.Hypot.HypotTheorem

@[expose] public section

/-!
`hypotPrev` is `hypot` without the exact comparison `belowTop`: it returns `hypotCore a b` also
where that overflows.  `hypot_change` shows that `hypot` and `hypotPrev` agree on every pair of
operands except where `hypotPrev` returns `+∞` and `hypot` returns the largest finite double.
`hypot_top` shows that on finite operands where `hypotPrev` returns `+∞`, `hypot` returns the
largest finite double when `x² + y² < (2 ^ 1024 - 2 ^ 970)²` and `+∞` otherwise.
-/

namespace Library.Numerics.Float64.Hypot.HypotChange

open CodeLib.IEEE64 LeanExe.ProofKit HypotTheorem

/-- `hypot` without the exact comparison: `hypotCore a b` also where it overflows. -/
def hypotPrev (x y : Float) : Float :=
  let ax := x.abs
  let ay := y.abs
  let wa := ax.toBits
  let wb := ay.toBits
  if wa == 0x7FF0000000000000 || wb == 0x7FF0000000000000 then Float.ofBits 0x7FF0000000000000
  else if wa > 0x7FF0000000000000 || wb > 0x7FF0000000000000 then Float.ofBits 0x7FF8000000000000
  else
    let a := if wa < wb then ay else ax
    let b := if wa < wb then ax else ay
    if b * Float.ofBits 0x41A0000000000000 ≤ a then a
    else hypotCore a b

/-- `hypot` returns what `hypotPrev` returns, except the largest finite double where `hypotPrev`
returns `+∞`. -/
theorem hypot_change (x y : Float) :
    hypot x y = hypotPrev x y ∨
      ((hypotPrev x y).toBits = 0x7FF0000000000000 ∧ (hypot x y).toBits = 0x7FEFFFFFFFFFFFFF) := by
  simp only [hypot, hypotPrev]
  split_ifs
  all_goals first
    | exact Or.inl rfl
    | (right; refine ⟨?_, max_bits⟩; simp_all)

/-- The body of `hypot` on ordered finite magnitudes where `hypotPrev`'s body returns `+∞`. -/
theorem pair_top (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hB0 : 0 ≤ value b.toBits) (hBA : value b.toBits ≤ value a.toBits)
    (hsa : Wasm.IEEE64.sign a.toBits = false)
    (h : (if b * Float.ofBits 0x41A0000000000000 ≤ a then a else hypotCore a b).toBits =
      0x7FF0000000000000) :
    (if b * Float.ofBits 0x41A0000000000000 ≤ a then a
      else if ((hypotCore a b).toBits == 0x7FF0000000000000 && belowTop a b) = true then
        Float.ofBits 0x7FEFFFFFFFFFFFFF
      else hypotCore a b).toBits =
      if value a.toBits ^ 2 + value b.toBits ^ 2 < ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2 then
        0x7FEFFFFFFFFFFFFF
      else 0x7FF0000000000000 := by
  by_cases hsc : b * Float.ofBits 0x41A0000000000000 ≤ a
  · rw [ite_eq_left hsc] at h
    rw [h] at ha
    exact absurd ha inf_not_finite
  rw [ite_eq_right hsc] at h ⊢
  have hiff := core_top a b ha hb hB0 hBA hsa hsc h
  by_cases hlt : value a.toBits ^ 2 + value b.toBits ^ 2 < ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2
  · rw [ite_eq_left hlt, ite_eq_left (by simp [h, hiff.mpr hlt]), max_bits]
  · have hbt : belowTop a b = false := by
      cases hb' : belowTop a b
      · rfl
      · exact absurd (hiff.mp hb') hlt
    rw [ite_eq_right hlt, ite_eq_right (by simp [hbt]), h]

/-- On finite operands where `hypotPrev` returns `+∞`, `hypot` returns the largest finite double
when `x² + y² < (2 ^ 1024 - 2 ^ 970)²` and `+∞` otherwise. -/
theorem hypot_top (x y : Float) (hx : Finite x.toBits) (hy : Finite y.toBits)
    (h : (hypotPrev x y).toBits = 0x7FF0000000000000) :
    (hypot x y).toBits =
      if value x.toBits ^ 2 + value y.toBits ^ 2 < ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2 then
        0x7FEFFFFFFFFFFFFF
      else 0x7FF0000000000000 := by
  obtain ⟨hxf, hxv, hxs, hxl⟩ := abs_word x hx
  obtain ⟨hyf, hyv, hys, hyl⟩ := abs_word y hy
  obtain ⟨t1, t2⟩ := finite_tests x y hx hy
  simp only [hypot, hypotPrev, t1, Bool.false_eq_true, ite_false] at h ⊢
  rw [ite_eq_right (by simpa [decide_eq_true_eq] using t2)] at h ⊢
  have hord : x.abs.toBits < y.abs.toBits ↔ |value x.toBits| < |value y.toBits| := by
    rw [UInt64.lt_iff_toNat_lt, ← hxv, ← hyv, ← not_le, ← not_le,
      F64PositiveOrder.value_le_iff (by omega) (by omega)]
  by_cases hlt : x.abs.toBits < y.abs.toBits
  · simp only [hlt, ite_true] at h ⊢
    have := pair_top y.abs x.abs hyf hxf (by rw [hxv]; exact abs_nonneg _)
      (by rw [hxv, hyv]; exact (hord.mp hlt).le) hys h
    rwa [hxv, hyv, sq_abs, sq_abs, add_comm] at this
  · simp only [hlt, ite_false] at h ⊢
    have := pair_top x.abs y.abs hxf hyf (by rw [hyv]; exact abs_nonneg _)
      (by rw [hxv, hyv]; exact not_lt.mp (fun h => hlt (hord.mpr h))) hxs h
    rwa [hxv, hyv, sq_abs, sq_abs] at this

#print axioms hypot_change
#print axioms hypot_top

end Library.Numerics.Float64.Hypot.HypotChange
