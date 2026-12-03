module

public import Library.Numerics.Interval.Elementary.Accept

@[expose] public section

/-!
Enclosure of `hypot x y = √(x² + y²)`.  `hypotCore` adds the interval squares of the operands,
clamps the sum at 0, and takes the interval square root, so its enclosure follows from those of
`add`, `mul`, `abs`, `clamp`, and `sqrt`.  `hypotI` scales both operands by `2 ^ -600` or
`2 ^ 600` and the result by the inverse power, which `hypot_scale` shows leaves the real value
unchanged, so the enclosure holds on every branch, whichever the comparisons select.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem encloses_hypotCore {a b : Interval} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (hypotCore a b) (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hq := encloses_add (encloses_sq_abs ha) (encloses_sq_abs hb)
  unfold hypotCore
  dsimp only
  generalize add (sq a) (sq b) = q at hq ⊢
  have hc : Encloses (clamp q 0 q.hi) (x * x + y * y) := fun h => by
    obtain ⟨s, hc⟩ := clamp_sound h
    have c := hq s
    exact hc _ c (by rw [zero_value.2]; exact add_nonneg (mul_self_nonneg x) (mul_self_nonneg y))
      c.2.2.2.2
  have := encloses_sqrt hc
  rwa [show x * x + y * y = x ^ 2 + y ^ 2 by ring] at this

theorem hypotCore_operands {a b : Interval} (h : (hypotCore a b).status = 0) :
    a.status = 0 ∧ b.status = 0 := by
  unfold hypotCore at h
  dsimp only at h
  obtain ⟨s1, -⟩ := sqrt_sound h
  obtain ⟨s2, -⟩ := clamp_sound s1
  obtain ⟨s3, s4, -⟩ := add_sound s2
  unfold sq at s3 s4
  dsimp only at s3 s4
  exact ⟨(abs_sound (mul_sound s3).1).1, (abs_sound (mul_sound s4).1).1⟩

/-- The point interval of a finite float contains its value. -/
theorem point_literal_encloses {w : Float} (f : Finite w.toBits) :
    Encloses (⟨0, w, w⟩ : Interval) (value w.toBits) :=
  fun _ => ⟨rfl, f, f, le_rfl, le_rfl⟩

theorem scaleUp_encloses : Encloses scaleUp (2 ^ 600) := by
  have hb : (Float.ofBits 0x6570000000000000).toBits = 0x6570000000000000 :=
    toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x6570000000000000 = 2 ^ 1674 := by decide +kernel
  have f : Finite (Float.ofBits 0x6570000000000000).toBits := by
    rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  have v : value (Float.ofBits 0x6570000000000000).toBits = 2 ^ 600 := by
    simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num
  rw [← v]
  exact point_literal_encloses f

theorem scaleDown_encloses : Encloses scaleDown (1 / 2 ^ 600) := by
  have hb : (Float.ofBits 0x1A70000000000000).toBits = 0x1A70000000000000 :=
    toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x1A70000000000000 = 2 ^ 474 := by decide +kernel
  have f : Finite (Float.ofBits 0x1A70000000000000).toBits := by
    rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  have v : value (Float.ofBits 0x1A70000000000000).toBits = 1 / 2 ^ 600 := by
    simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num
  rw [← v]
  exact point_literal_encloses f

/-- Scaling both arguments by `s > 0` and the result by `1 / s` leaves `√(x² + y²)` unchanged. -/
theorem hypot_scale (x y s : ℝ) (hs : 0 < s) :
    Real.sqrt ((x * s) ^ 2 + (y * s) ^ 2) * (1 / s) = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [show (x * s) ^ 2 + (y * s) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  field_simp

theorem encloses_hypotScaled {a b S T : Interval} {x y s : ℝ} (hs : 0 < s) (ha : Encloses a x)
    (hb : Encloses b y) (hS : Encloses S s) (hT : Encloses T (1 / s)) :
    Encloses (mul (hypotCore (mul a S) (mul b S)) T) (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have h := encloses_mul (encloses_hypotCore (encloses_mul ha hS) (encloses_mul hb hS)) hT
  rwa [hypot_scale x y s hs] at h

theorem encloses_hypotI {a b : Interval} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (hypotI a b) (Real.sqrt (x ^ 2 + y ^ 2)) := by
  unfold hypotI
  dsimp only
  split_ifs
  · exact encloses_hypotCore ha hb
  · exact encloses_hypotScaled (by positivity) ha hb scaleUp_encloses scaleDown_encloses
  · have hT : Encloses scaleUp (1 / (1 / 2 ^ 600)) := by
      rw [one_div_one_div]; exact scaleUp_encloses
    exact encloses_hypotScaled (by positivity) ha hb scaleDown_encloses hT

/-- An accepted `hypotI` comes from accepted operands and contains `√(x² + y²)` for every `x` and
`y` of the operands. -/
theorem hypotI_sound {a b : Interval} (h : (hypotI a b).status = 0) :
    a.status = 0 ∧ b.status = 0 ∧ ∀ x y, Contains a x → Contains b y →
      Contains (hypotI a b) (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hs : a.status = 0 ∧ b.status = 0 := by
    unfold hypotI at h
    dsimp only at h
    split_ifs at h
    · exact hypotCore_operands h
    · obtain ⟨s1, -, -⟩ := mul_sound h
      obtain ⟨s2, s3⟩ := hypotCore_operands s1
      exact ⟨(mul_sound s2).1, (mul_sound s3).1⟩
    · obtain ⟨s1, -, -⟩ := mul_sound h
      obtain ⟨s2, s3⟩ := hypotCore_operands s1
      exact ⟨(mul_sound s2).1, (mul_sound s3).1⟩
  exact ⟨hs.1, hs.2, fun x y hx hy => encloses_hypotI (fun _ => hx) (fun _ => hy) h⟩

/-! ### Statuses -/

theorem hypotI_status (a b : Interval) : (hypotI a b).status = 0 ∨ (hypotI a b).status = 1 := by
  unfold hypotI hypotCore
  dsimp only
  split_ifs <;> exact join_status_01 _ _ _

theorem hypotCore_status (a b : Interval) :
    (hypotCore a b).status = 0 ∨ (hypotCore a b).status = 1 := by
  unfold hypotCore sqrt; exact join_status_01 _ _ _

#print axioms encloses_hypotCore
#print axioms hypot_scale
#print axioms encloses_hypotI
#print axioms hypotI_sound

end Library.Numerics.Interval
