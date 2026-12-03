module

public import Library.Numerics.Interval.Elementary.Outward

@[expose] public section

/-!
Acceptance of `increasing`, `decreasing`, and `increasing4`.  The nearest-even reference of a
real of magnitude at most `2 ^ 1023` lies within one position of `±2 ^ 1023`'s word
(`reference_position_le`), so a word within a few steps of it, and the words a few steps beyond,
lie far below the position of infinity and are finite (`finite_of_position`).  The theorems
`increasing_accepted`, `decreasing_accepted`, and `increasing4_accepted` therefore accept an
accepted operand whose function values at the ends have magnitude at most `2 ^ 1023`, which
leaves rejection to the operands whose values reach the top binade, within a factor 2 of the
overflow threshold.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps)
open LeanExe.ProofKit.F64Adjacent (nextUp nextDown)
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-- A word whose position lies below that of infinity in magnitude is finite. -/
theorem finite_of_position {u : UInt64} (h : |position u| < 0x7FF0000000000000) : Finite u := by
  rw [← F64Order.finiteBits_iff]
  simp only [F64Order.finiteBits, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    F64Order.absBits_toNat]
  have hn := u.toNat_lt
  by_cases hs : Wasm.IEEE64.sign u = true
  · have hge : 2 ^ 63 ≤ u.toNat := by
      simp only [Wasm.IEEE64.sign, decide_eq_true_eq] at hs; exact hs
    simp only [position, hs, ite_true] at h
    rw [abs_neg, Nat.abs_cast] at h
    have : u.toNat % 2 ^ 63 = u.toNat - 2 ^ 63 := by omega
    rw [this]
    exact_mod_cast h
  · have hlt : u.toNat < 2 ^ 63 := by
      simp only [Wasm.IEEE64.sign, decide_eq_true_eq] at hs; omega
    simp only [position, hs, Bool.false_eq_true, ite_false, Nat.abs_cast] at h
    rw [Nat.mod_eq_of_lt hlt]
    exact_mod_cast h

theorem value_top : value (0x7FE0000000000001 : UInt64) = 2 ^ 1023 + 2 ^ 971 := by
  have hs : Wasm.IEEE64.scaledValue 0x7FE0000000000001 = (2 ^ 52 + 1) * 2 ^ 2045 := by
    decide +kernel
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem value_bottom : value (0xFFE0000000000001 : UInt64) = -(2 ^ 1023 + 2 ^ 971) := by
  have hs : Wasm.IEEE64.scaledValue 0xFFE0000000000001 = -((2 ^ 52 + 1) * 2 ^ 2045) := by
    decide +kernel
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

/-- The reference of a real of magnitude at most `2 ^ 1023` lies at most one position beyond the
word of `±2 ^ 1023`. -/
theorem reference_position_le {y : ℝ} (hy : |y| ≤ 2 ^ 1023) :
    |position (F64SignedRounding.roundNearestEven y)| ≤ 0x7FE0000000000001 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  have pt : position (0x7FE0000000000001 : UInt64) = 0x7FE0000000000001 := by decide
  have pb : position (0xFFE0000000000001 : UInt64) = -0x7FE0000000000001 := by decide
  have ft : Finite (0x7FE0000000000001 : UInt64) := by unfold CodeLib.IEEE64.Finite; decide
  have fb : Finite (0xFFE0000000000001 : UInt64) := by unfold CodeLib.IEEE64.Finite; decide
  rw [abs_le]
  constructor
  · by_contra hc
    have := Steps.upper_of_position y _ fb (by rw [pb]; omega)
    rw [value_bottom] at this
    linarith
  · by_contra hc
    have := Steps.lower_of_position y _ ft (by rw [pt]; omega)
    rw [value_top] at this
    linarith

/-- A word within `n` steps of the reference of a real of magnitude at most `2 ^ 1023`, moved `k`
positions, lies at most `0x7FE0000000000001 + n + k` positions from 0. -/
theorem position_bound {n : ℕ} {y : ℝ} {w : UInt64} (hw : WithinSteps n y w)
    (hy : |y| ≤ 2 ^ 1023) : |position w| ≤ 0x7FE0000000000001 + n := by
  have h1 := reference_position_le hy
  have h2 := hw.2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> omega

theorem endpoint_accepted_of {up : Bool} {r : Float} (f1 : Finite r.toBits)
    (f2 : Finite (F64Outward.neighbor up r.toBits)) : (endpoint up r).status = 0 := by
  have hw := endpoint_word up r
  have hs : (endpoint up r).status = (F64Outward.endpoint up r.toBits).status :=
    congrArg F64Outward.Checked.status hw
  rw [hs]
  unfold F64Outward.endpoint
  rw [(F64Order.finiteBits_iff _).mpr f1]
  simp only [ite_true]
  rw [(F64Order.finiteBits_iff _).mpr f2]
  rfl

/-- A word at most four positions from a word near the reference of a real of magnitude at most
`2 ^ 1023` is finite. -/
theorem finite_near {w u : UInt64} (hp : |position w| ≤ 0x7FE0000000000001 + 3)
    (hu : |position u - position w| ≤ 4) : Finite u := by
  refine finite_of_position ?_
  rw [abs_le] at hp hu
  rw [abs_lt]
  constructor <;> omega

/-- The position of a neighbor differs by one. -/
theorem neighbor_step (up : Bool) {w : UInt64} (hw : Finite w) :
    -1 ≤ position (F64Outward.neighbor up w) - position w ∧
      position (F64Outward.neighbor up w) - position w ≤ 1 := by
  rw [position_neighbor up hw]
  cases up <;> simp

/-- `outward2` accepts a finite word whose next two words in its direction are finite. -/
theorem outward2_accepted_of_finite {up : Bool} {w : Float} (f0 : Finite w.toBits)
    (f1 : Finite (F64Outward.neighbor up w.toBits))
    (f2 : Finite (F64Outward.neighbor up (F64Outward.neighbor up w.toBits))) :
    (outward2 up w).status = 0 := by
  have e1 : (endpoint up w).status = 0 := endpoint_accepted_of f0 f1
  obtain ⟨-, -, v1⟩ := endpoint_bits e1
  unfold outward2
  simp only [beq_iff_eq.mpr e1, ite_true]
  exact endpoint_accepted_of (by rw [v1]; exact f1) (by rw [v1]; exact f2)

/-- `outward2` accepts a word within `n ≤ 3` steps of the reference of a real of magnitude at
most `2 ^ 1023`. -/
theorem outward2_accepted_of {n : ℕ} (hn : n ≤ 3) {up : Bool} {w : Float} {y : ℝ}
    (hw : WithinSteps n y w.toBits) (hy : |y| ≤ 2 ^ 1023) : (outward2 up w).status = 0 := by
  have hp : |position w.toBits| ≤ 0x7FE0000000000001 + 3 := by
    have := position_bound hw hy
    rw [abs_le] at this ⊢
    constructor <;> omega
  have f0 : Finite w.toBits := finite_near hp (by simp)
  obtain ⟨a1, b1⟩ := neighbor_step up f0
  have f1 : Finite (F64Outward.neighbor up w.toBits) :=
    finite_near hp (abs_le.mpr ⟨by omega, by omega⟩)
  obtain ⟨a2, b2⟩ := neighbor_step up f1
  have f2 : Finite (F64Outward.neighbor up (F64Outward.neighbor up w.toBits)) :=
    finite_near hp (abs_le.mpr ⟨by omega, by omega⟩)
  exact outward2_accepted_of_finite f0 f1 f2

/-- `outward4` accepts a word within three steps of the reference of a real of magnitude at most
`2 ^ 1023`. -/
theorem outward4_accepted_of {up : Bool} {w : Float} {y : ℝ} (hw : WithinSteps 3 y w.toBits)
    (hy : |y| ≤ 2 ^ 1023) : (outward4 up w).status = 0 := by
  have hp : |position w.toBits| ≤ 0x7FE0000000000001 + 3 := position_bound hw hy
  have e1 := outward2_accepted_of (le_refl 3) (up := up) hw hy
  obtain ⟨f0, f1, f2, v⟩ := outward2_bits e1
  obtain ⟨a1, b1⟩ := neighbor_step up f0
  obtain ⟨a2, b2⟩ := neighbor_step up f1
  have g0 : Finite (outward2 up w).value.toBits := by rw [v]; exact f2
  obtain ⟨a3, b3⟩ := neighbor_step up g0
  rw [v] at a3 b3
  have g1 : Finite (F64Outward.neighbor up (outward2 up w).value.toBits) :=
    finite_near hp (by rw [v]; exact abs_le.mpr ⟨by omega, by omega⟩)
  obtain ⟨a4, b4⟩ := neighbor_step up g1
  rw [v] at a4 b4
  have g2 : Finite (F64Outward.neighbor up (F64Outward.neighbor up
      (outward2 up w).value.toBits)) :=
    finite_near hp (by rw [v]; exact abs_le.mpr ⟨by omega, by omega⟩)
  have h4 : outward4 up w = outward2 up (outward2 up w).value := by
    unfold outward4
    simp only [beq_iff_eq.mpr e1, ite_true]
  rw [h4]
  exact outward2_accepted_of_finite g0 g1 g2

/-- `join` returns status 0 or 1. -/
theorem join_status_01 (ok : Bool) (l h : Checked) :
    (join ok l h).status = 0 ∨ (join ok l h).status = 1 := by
  unfold join
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `endpoint`, `outward2`, and `outward3` return status 0 or 1. -/
theorem endpoint_status_01 (up : Bool) (r : Float) :
    (endpoint up r).status = 0 ∨ (endpoint up r).status = 1 := by
  unfold endpoint
  dsimp only
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem outward2_status_01 (up : Bool) (w : Float) :
    (outward2 up w).status = 0 ∨ (outward2 up w).status = 1 := by
  unfold outward2
  dsimp only
  split_ifs
  · exact endpoint_status_01 _ _
  · exact Or.inr rfl

theorem outward3_status (up : Bool) (w : Float) :
    (outward3 up w).status = 0 ∨ (outward3 up w).status = 1 := by
  unfold outward3
  dsimp only
  split_ifs
  · exact endpoint_status_01 _ _
  · exact Or.inr rfl

theorem increasing4_status_01 (a : Interval) (flo fhi : Float) :
    (increasing4 a flo fhi).status = 0 ∨ (increasing4 a flo fhi).status = 1 := by
  unfold increasing4; exact join_status_01 _ _ _

theorem join_accepted_of {ok : Bool} {l h : Checked} (hok : ok = true) (hl : l.status = 0)
    (hh : h.status = 0) : (join ok l h).status = 0 := by
  unfold join
  rw [hok, beq_iff_eq.mpr hl, beq_iff_eq.mpr hh]
  rfl

/-- `increasing` accepts an accepted operand when the computed values at its ends lie within one
step of function values of magnitude at most `2 ^ 1023`. -/
theorem increasing_accepted {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} (sa : a.status = 0)
    (hlo : WithinSteps 1 (f (value a.lo.toBits)) flo.toBits)
    (hhi : WithinSteps 1 (f (value a.hi.toBits)) fhi.toBits)
    (blo : |f (value a.lo.toBits)| ≤ 2 ^ 1023) (bhi : |f (value a.hi.toBits)| ≤ 2 ^ 1023) :
    (increasing a flo fhi).status = 0 := by
  unfold increasing join
  rw [beq_iff_eq.mpr sa, beq_iff_eq.mpr (outward2_accepted_of (by norm_num) hlo blo),
    beq_iff_eq.mpr (outward2_accepted_of (by norm_num) hhi bhi)]
  rfl

/-- `decreasing` accepts an accepted operand when the computed values at its ends lie within one
step of function values of magnitude at most `2 ^ 1023`. -/
theorem decreasing_accepted {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} (sa : a.status = 0)
    (hlo : WithinSteps 1 (f (value a.lo.toBits)) flo.toBits)
    (hhi : WithinSteps 1 (f (value a.hi.toBits)) fhi.toBits)
    (blo : |f (value a.lo.toBits)| ≤ 2 ^ 1023) (bhi : |f (value a.hi.toBits)| ≤ 2 ^ 1023) :
    (decreasing a flo fhi).status = 0 := by
  unfold decreasing join
  rw [beq_iff_eq.mpr sa, beq_iff_eq.mpr (outward2_accepted_of (by norm_num) hhi bhi),
    beq_iff_eq.mpr (outward2_accepted_of (by norm_num) hlo blo)]
  rfl

/-- `increasing4` accepts an accepted operand when the computed values at its ends lie within
three steps of function values of magnitude at most `2 ^ 1023`. -/
theorem increasing4_accepted {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} (sa : a.status = 0)
    (hlo : WithinSteps 3 (f (value a.lo.toBits)) flo.toBits)
    (hhi : WithinSteps 3 (f (value a.hi.toBits)) fhi.toBits)
    (blo : |f (value a.lo.toBits)| ≤ 2 ^ 1023) (bhi : |f (value a.hi.toBits)| ≤ 2 ^ 1023) :
    (increasing4 a flo fhi).status = 0 := by
  unfold increasing4 join
  rw [beq_iff_eq.mpr sa, beq_iff_eq.mpr (outward4_accepted_of hlo blo),
    beq_iff_eq.mpr (outward4_accepted_of hhi bhi)]
  rfl

/-- `increasing` accepts an operand that contains a point, when the computed values are those of
`increasing_sound` and the function has magnitude at most `2 ^ 1023` on the operand. -/
theorem increasing_accepted_on {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} {x : ℝ}
    (hx : Contains a x)
    (hlo : Finite a.lo.toBits → WithinSteps 1 (f (value a.lo.toBits)) flo.toBits)
    (hhi : Finite a.hi.toBits → WithinSteps 1 (f (value a.hi.toBits)) fhi.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |f t| ≤ 2 ^ 1023) :
    (increasing a flo fhi).status = 0 := by
  obtain ⟨sa, f1, f2, x1, x2⟩ := hx
  exact increasing_accepted sa (hlo f1) (hhi f2) (hb _ le_rfl (x1.trans x2))
    (hb _ (x1.trans x2) le_rfl)

/-- `decreasing` accepts an operand that contains a point, as `increasing_accepted_on`. -/
theorem decreasing_accepted_on {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} {x : ℝ}
    (hx : Contains a x)
    (hlo : Finite a.lo.toBits → WithinSteps 1 (f (value a.lo.toBits)) flo.toBits)
    (hhi : Finite a.hi.toBits → WithinSteps 1 (f (value a.hi.toBits)) fhi.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |f t| ≤ 2 ^ 1023) :
    (decreasing a flo fhi).status = 0 := by
  obtain ⟨sa, f1, f2, x1, x2⟩ := hx
  exact decreasing_accepted sa (hlo f1) (hhi f2) (hb _ le_rfl (x1.trans x2))
    (hb _ (x1.trans x2) le_rfl)

/-- `increasing4` accepts an operand that contains a point, as `increasing_accepted_on`. -/
theorem increasing4_accepted_on {a : Interval} {flo fhi : Float} {f : ℝ → ℝ} {x : ℝ}
    (hx : Contains a x)
    (hlo : Finite a.lo.toBits → WithinSteps 3 (f (value a.lo.toBits)) flo.toBits)
    (hhi : Finite a.hi.toBits → WithinSteps 3 (f (value a.hi.toBits)) fhi.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |f t| ≤ 2 ^ 1023) :
    (increasing4 a flo fhi).status = 0 := by
  obtain ⟨sa, f1, f2, x1, x2⟩ := hx
  exact increasing4_accepted sa (hlo f1) (hhi f2) (hb _ le_rfl (x1.trans x2))
    (hb _ (x1.trans x2) le_rfl)

/-- A real of magnitude at most 4 has magnitude at most `2 ^ 1023`. -/
theorem small_le_top {y : ℝ} (h : |y| ≤ 4) : |y| ≤ 2 ^ 1023 := h.trans (by norm_num)

/-- `outward3` accepts a word within two steps of the reference of a real of magnitude at most
`2 ^ 1023`. -/
theorem outward3_accepted_of {up : Bool} {w : Float} {y : ℝ} (hw : WithinSteps 2 y w.toBits)
    (hy : |y| ≤ 2 ^ 1023) : (outward3 up w).status = 0 := by
  have hp : |position w.toBits| ≤ 0x7FE0000000000001 + 3 := by
    have := position_bound hw hy
    rw [abs_le] at this ⊢
    constructor <;> omega
  have e1 := outward2_accepted_of (by norm_num) (up := up) hw hy
  obtain ⟨f0, f1, f2, v⟩ := outward2_bits e1
  obtain ⟨a1, b1⟩ := neighbor_step up f0
  obtain ⟨a2, b2⟩ := neighbor_step up f1
  have g0 : Finite (outward2 up w).value.toBits := by rw [v]; exact f2
  obtain ⟨a3, b3⟩ := neighbor_step up g0
  rw [v] at a3 b3
  have g1 : Finite (F64Outward.neighbor up (outward2 up w).value.toBits) :=
    finite_near hp (by rw [v]; exact abs_le.mpr ⟨by omega, by omega⟩)
  unfold outward3
  simp only [beq_iff_eq.mpr e1, ite_true]
  exact endpoint_accepted_of g0 g1

theorem abs_accepted {a : Interval} (h : a.status = 0) : (abs a).status = 0 := by
  unfold abs
  rw [ite_eq_left (beq_iff_eq.mpr h)]
  split_ifs
  · exact h
  · rfl
  · rfl

/-- Each point of the interval `abs a` is the absolute value of a point of `a`. -/
theorem abs_preimage {a : Interval} {x : ℝ} (hx : Contains a x) :
    ∀ t, value (abs a).lo.toBits ≤ t → t ≤ value (abs a).hi.toBits →
      ∃ s, value a.lo.toBits ≤ s ∧ s ≤ value a.hi.toBits ∧ |s| = t := by
  obtain ⟨sa, f1, f2, x1, x2⟩ := hx
  intro t t1 t2
  unfold abs at t1 t2
  rw [ite_eq_left (beq_iff_eq.mpr sa)] at t1 t2
  by_cases h1 : 0 ≤ a.lo
  · rw [ite_eq_left h1] at t1 t2
    have l0 : 0 ≤ value a.lo.toBits := by
      rw [← zero_value.2]; exact (le_iff_value zero_value.1 f1).mp h1
    exact ⟨t, t1, t2, abs_of_nonneg (l0.trans t1)⟩
  · rw [ite_eq_right h1] at t1 t2
    by_cases h2 : a.hi ≤ 0
    · rw [ite_eq_left h2] at t1 t2
      have h0 : value a.hi.toBits ≤ 0 := by
        rw [← zero_value.2]; exact (le_iff_value f2 zero_value.1).mp h2
      change value (-a.hi).toBits ≤ t at t1
      change t ≤ value (-a.lo).toBits at t2
      rw [(neg_value f2).2] at t1
      rw [(neg_value f1).2] at t2
      exact ⟨-t, by linarith, by linarith, by rw [abs_neg]; exact abs_of_nonneg (by linarith)⟩
    · rw [ite_eq_right h2] at t1 t2
      change value (0 : Float).toBits ≤ t at t1
      change t ≤ value (fmax (-a.lo) a.hi).toBits at t2
      rw [zero_value.2] at t1
      have l0 : value a.lo.toBits < 0 := by
        rw [← zero_value.2]
        exact lt_of_not_ge fun e => h1 ((le_iff_value zero_value.1 f1).mpr e)
      have h0 : 0 < value a.hi.toBits := by
        rw [← zero_value.2]
        exact lt_of_not_ge fun e => h2 ((le_iff_value f2 zero_value.1).mpr e)
      obtain ⟨-, vm⟩ := fmax_value (neg_value f1).1 f2
      rw [vm, (neg_value f1).2] at t2
      rcases le_or_gt t (value a.hi.toBits) with ht | ht
      · exact ⟨t, by linarith, ht, abs_of_nonneg t1⟩
      · have : t ≤ -value a.lo.toBits := by
          rcases le_total (-value a.lo.toBits) (value a.hi.toBits) with hm | hm
          · rw [max_eq_right hm] at t2; linarith
          · rw [max_eq_left hm] at t2; exact t2
        exact ⟨-t, by linarith, by linarith, by rw [abs_neg]; exact abs_of_nonneg t1⟩

/-- On finite words, the order of positions is the order of values. -/
theorem value_le_of_position {u v : UInt64} (hu : Finite u) (hv : Finite v)
    (h : position u ≤ position v) : value u ≤ value v := by
  have bu := u.toNat_lt
  have bv := v.toNat_lt
  by_cases su : u.toNat < 2 ^ 63
  · by_cases sv : v.toNat < 2 ^ 63
    · rw [F64SignedRounding.position_of_lt u su, F64SignedRounding.position_of_lt v sv] at h
      exact (F64PositiveOrder.value_le_iff su sv).mpr (by exact_mod_cast h)
    · have hs : Wasm.IEEE64.sign v = true := by
        simp only [Wasm.IEEE64.sign, decide_eq_true_eq]; omega
      have hp : position v = -((v.toNat - 2 ^ 63 : ℕ) : ℤ) := by simp only [position, hs, ite_true]
      rw [F64SignedRounding.position_of_lt u su, hp] at h
      have hu0 : u.toNat = 0 := by omega
      have hv0 : v.toNat = 2 ^ 63 := by omega
      have e1 : u = 0 := UInt64.toNat_inj.mp (by rw [hu0]; rfl)
      have e2 : v = 0x8000000000000000 := UInt64.toNat_inj.mp (by rw [hv0]; rfl)
      subst e1; subst e2
      have : value (0 : UInt64) = 0 := by
        have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
        simp [CodeLib.IEEE64.value, hs]
      have h2 : value (0x8000000000000000 : UInt64) = 0 := by
        have hs : Wasm.IEEE64.scaledValue 0x8000000000000000 = 0 := by decide +kernel
        simp [CodeLib.IEEE64.value, hs]
      rw [this, h2]
  · obtain ⟨fn, vn⟩ := F64Magnitude.negate_value u hu
    obtain ⟨gn, wn⟩ := F64Magnitude.negate_value v hv
    have key : value (Wasm.IEEE64.negate v) ≤ value (Wasm.IEEE64.negate u) := by
      have pu := F64SignedRounding.position_negate u
      have pv := F64SignedRounding.position_negate v
      have nu : (Wasm.IEEE64.negate u).toNat < 2 ^ 63 := by
        rw [F64SignedRounding.negate_toNat]
        simp only [Wasm.IEEE64.sign, decide_eq_true_eq]
        split_ifs <;> omega
      by_cases sv : v.toNat < 2 ^ 63
      · have hv' : 0 ≤ value v := Library.Numerics.Interval.Steps.nonneg_value v sv
        have : value u ≤ 0 := by
          have := Library.Numerics.Interval.Steps.nonneg_value _ nu
          linarith
        linarith
      · have nv : (Wasm.IEEE64.negate v).toNat < 2 ^ 63 := by
          rw [F64SignedRounding.negate_toNat]
          simp only [Wasm.IEEE64.sign, decide_eq_true_eq]
          split_ifs <;> omega
        rw [F64SignedRounding.position_of_lt _ nu] at pu
        rw [F64SignedRounding.position_of_lt _ nv] at pv
        exact (F64PositiveOrder.value_le_iff nv nu).mpr (by omega)
    linarith

set_option exponentiation.threshold 4096

/-- A finite word lies below infinity's position in magnitude. -/
theorem position_lt_of_finite {u : UInt64} (hu : Finite u) : |position u| < 0x7FF0000000000000 := by
  have hb := F64Adjacent.finite_word_bound u hu
  have hn := u.toNat_lt
  by_cases hs : Wasm.IEEE64.sign u = true
  · have hge : 2 ^ 63 ≤ u.toNat := by
      simp only [Wasm.IEEE64.sign, decide_eq_true_eq] at hs; exact hs
    simp only [position, hs, ite_true, abs_neg, Nat.abs_cast]
    have : u.toNat % 2 ^ 63 = u.toNat - 2 ^ 63 := by omega
    exact_mod_cast (show u.toNat - 2 ^ 63 < 0x7FF0000000000000 by omega)
  · have hlt : u.toNat < 2 ^ 63 := by simp only [Wasm.IEEE64.sign, decide_eq_true_eq] at hs; omega
    simp only [position, hs, Bool.false_eq_true, ite_false, Nat.abs_cast]
    exact_mod_cast (show u.toNat < 0x7FF0000000000000 by rw [Nat.mod_eq_of_lt hlt] at hb; exact hb)

end Library.Numerics.Interval
