module

public import Library.Numerics.Interval.Elementary.Accept
public import LeanExe.ProofKit.F64ErrorTrack
public import Library.Numerics.Float64.Tan.TanWith
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational

@[expose] public section

/-!
Enclosure of the tangent.  `Real.tan` increases on each interval between consecutive poles
`π/2 + kπ` (`tan_monotoneOn`), and no finite float is a pole, since `π` is irrational
(`not_pole_value`).  `tanI` accepts an operand only after one of two tests excludes a pole from
it.  The first takes an operand of width at most 1.5 whose result has its ends in order: a pole
inside such an operand puts the tangent above `0.07` at the lower end and below `-0.07` at the
upper end, and words within three steps of those values have the signs of the values
(`near_no_pole`).  The second takes an operand of width less than `π` whose tangent at the lower
end lies at or below its tangent at the upper end, which a pole inside excludes, since the tangent
has period `π` and increases between poles (`far_no_pole`).
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps)
open LeanExe.ProofKit.F64Adjacent (nextUp nextDown)
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### Poles of the tangent -/

/-- `t` is a pole of the tangent: `t = π/2 + kπ` for an integer `k`. -/
def IsPole (t : ℝ) : Prop := ∃ k : ℤ, t = Real.pi / 2 + k * Real.pi

/-- The tangent increases on an interval without a pole. -/
theorem tan_monotoneOn {l h : ℝ} (hp : ∀ t, l ≤ t → t ≤ h → ¬ IsPole t) :
    MonotoneOn Real.tan (Set.Icc l h) := by
  have hpi := Real.pi_pos
  set k := ⌈(l - Real.pi / 2) / Real.pi⌉ with hk
  have k1 : (l - Real.pi / 2) / Real.pi ≤ k := Int.le_ceil _
  have k2 : (k : ℝ) - 1 < (l - Real.pi / 2) / Real.pi := by
    have := Int.ceil_lt_add_one ((l - Real.pi / 2) / Real.pi); linarith
  rw [div_le_iff₀ hpi] at k1
  rw [lt_div_iff₀ hpi] at k2
  have hpole : h < Real.pi / 2 + k * Real.pi := by
    by_contra hc
    exact hp _ (by linarith) (not_lt.mp hc) ⟨k, rfl⟩
  intro u hu v hv huv
  rw [← Real.tan_sub_int_mul_pi u k, ← Real.tan_sub_int_mul_pi v k]
  refine Real.strictMonoOn_tan.monotoneOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by linarith) <;>
    nlinarith [hu.1, hu.2, hv.1, hv.2]

/-- The value of a word is a rational number. -/
theorem value_rat (u : UInt64) : ∃ q : ℚ, value u = q :=
  ⟨(Wasm.IEEE64.scaledValue u : ℚ) / 2 ^ 1074, by simp [CodeLib.IEEE64.value]⟩

/-- No float is a pole of the tangent. -/
theorem not_pole_value (u : UInt64) : ¬ IsPole (value u) := by
  rintro ⟨k, hk⟩
  obtain ⟨q, hq⟩ := value_rat u
  have hne : (k : ℝ) + 1 / 2 ≠ 0 := by
    intro h0
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 0)
    omega
  refine irrational_pi ⟨q / (k + 1 / 2), ?_⟩
  push_cast
  rw [← hq, hk, show Real.pi / 2 + k * Real.pi = Real.pi * (k + 1 / 2) by ring, mul_div_assoc,
    div_self hne, mul_one]

/-- A pole of the tangent strictly between the ends of an operand of width less than `π` makes
the tangent at the upper end lie below its value at the lower end. -/
theorem far_no_pole {l h : ℝ} (hw : h - l < Real.pi) (hle : Real.tan l ≤ Real.tan h)
    (hl : ¬ IsPole l) (hh : ¬ IsPole h) : ∀ t, l ≤ t → t ≤ h → ¬ IsPole t := by
  rintro t lt th ⟨k, rfl⟩
  have l1 : l < Real.pi / 2 + k * Real.pi := lt_of_le_of_ne lt fun e => hl ⟨k, e⟩
  have h1 : Real.pi / 2 + k * Real.pi < h := lt_of_le_of_ne th fun e => hh ⟨k, e.symm⟩
  have e : Real.tan h = Real.tan (h - Real.pi - k * Real.pi) := by
    rw [← Real.tan_sub_int_mul_pi h (k + 1)]
    congr 1
    push_cast
    ring
  have e2 : Real.tan l = Real.tan (l - k * Real.pi) := (Real.tan_sub_int_mul_pi l k).symm
  have hlt := Real.strictMonoOn_tan (a := h - Real.pi - k * Real.pi) (b := l - k * Real.pi)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-! ### Signs of words near the rounding of a value -/

theorem value_four : value (4 : UInt64) = 4 / 2 ^ 1074 := by
  have hs : Wasm.IEEE64.scaledValue 4 = 4 := by decide +kernel
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  ring

theorem finite_four : Finite (4 : UInt64) := by
  unfold CodeLib.IEEE64.Finite; decide +kernel

theorem value_word_zero : value (0 : UInt64) = 0 := by
  have hs : Wasm.IEEE64.scaledValue 0 = 0 := by decide +kernel
  simp only [CodeLib.IEEE64.value, hs]
  norm_num

/-- The reference of a value above four times the smallest subnormal lies at position 4 or
above. -/
theorem four_le_position {y : ℝ} (hy : 4 / 2 ^ 1074 < y) :
    4 ≤ position (F64SignedRounding.roundNearestEven y) := by
  by_contra hc
  have h4 : position (4 : UInt64) = 4 := F64SignedRounding.position_of_lt _ (by decide)
  have := Steps.upper_of_position y 4 finite_four (by omega)
  rw [value_four] at this
  linarith

/-- A finite word at a positive position has a positive value. -/
theorem value_pos_of_position {u : UInt64} (hp : 1 ≤ position u) :
    0 < value u := by
  have hs : u.toNat < 2 ^ 63 := by
    by_contra hc
    have : Wasm.IEEE64.sign u = true := by
      simp only [Wasm.IEEE64.sign, decide_eq_true_eq]; omega
    simp only [position, this, ite_true] at hp
    omega
  rw [F64SignedRounding.position_of_lt u hs] at hp
  rw [← value_word_zero]
  exact F64PositiveOrder.value_strict hs (by simp; omega)

/-- A word no more than three positions below the reference of a value above `4 / 2 ^ 1074` is
positive. -/
theorem pos_near {y : ℝ} {u : UInt64} (hy : 4 / 2 ^ 1074 < y)
    (hp : position (F64SignedRounding.roundNearestEven y) ≤ position u + 3) : 0 < value u :=
  value_pos_of_position (by have := four_le_position hy; omega)

/-- A word no more than three positions above the reference of a value below `-4 / 2 ^ 1074` is
negative. -/
theorem neg_near {y : ℝ} {u : UInt64} (hu : Finite u) (hy : y < -(4 / 2 ^ 1074))
    (hp : position u ≤ position (F64SignedRounding.roundNearestEven y) + 3) : value u < 0 := by
  obtain ⟨fn, vn⟩ := F64Magnitude.negate_value u hu
  have h4 := four_le_position (y := -y) (by linarith)
  rw [Steps.position_reference_negate] at h4
  have := value_pos_of_position (u := Wasm.IEEE64.negate u)
    (by rw [F64SignedRounding.position_negate]; omega)
  linarith

/-- A pole inside an operand of width at most 3/2 puts words within three steps of the tangent
at the ends in the wrong order. -/
theorem near_no_pole {l h : ℝ} {lo hi : UInt64} (hw : h - l ≤ 3 / 2) (fhi : Finite hi)
    (plo : position (F64SignedRounding.roundNearestEven (Real.tan l)) ≤ position lo + 3)
    (phi : position hi ≤ position (F64SignedRounding.roundNearestEven (Real.tan h)) + 3)
    (hle : value lo ≤ value hi) (hl : ¬ IsPole l) (hh : ¬ IsPole h) :
    ∀ t, l ≤ t → t ≤ h → ¬ IsPole t := by
  rintro t lt th ⟨k, rfl⟩
  have l1 : l < Real.pi / 2 + k * Real.pi := lt_of_le_of_ne lt fun e => hl ⟨k, e⟩
  have h1 : Real.pi / 2 + k * Real.pi < h := lt_of_le_of_ne th fun e => hh ⟨k, e.symm⟩
  have pi1 := Real.pi_gt_d2
  have tiny : (4 : ℝ) / 2 ^ 1074 < 1 / 20 := by norm_num
  have sl : 1 / 20 < Real.tan l := by
    rw [← Real.tan_sub_int_mul_pi l k]
    have := Real.le_tan (x := l - k * Real.pi) (by linarith) (by linarith)
    linarith
  have sh : Real.tan h < -(1 / 20) := by
    rw [← Real.tan_sub_int_mul_pi h (k + 1)]
    have := Real.le_tan (x := (k + 1 : ℤ) * Real.pi - h) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [show ((k + 1 : ℤ) : ℝ) * Real.pi - h = -(h - ((k + 1 : ℤ) : ℝ) * Real.pi) by ring,
      Real.tan_neg] at this
    push_cast at this ⊢
    linarith
  have a := pos_near (u := lo) (by linarith) plo
  have b := neg_near fhi (by linarith) phi
  linarith

/-! ### The interval tangent -/

theorem lit_three_halves : Finite (1.5 : Float).toBits ∧ value (1.5 : Float).toBits = 3 / 2 := by
  have hb : (1.5 : Float).toBits = 0x3FF8000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF8000000000000 = 3 * 2 ^ 1073 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [hb, CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

/-- The double below `π / 2`, whose value is `7074237752028440 / 2 ^ 52`. -/
theorem lit_half_pi_below : Finite (Float.ofBits 0x3FF921FB54442D18).toBits ∧
    value (Float.ofBits 0x3FF921FB54442D18).toBits = 7074237752028440 / 2 ^ 52 := by
  have hb : (Float.ofBits 0x3FF921FB54442D18).toBits = 0x3FF921FB54442D18 :=
    toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x3FF921FB54442D18 = 7074237752028440 * 2 ^ 1022 := by
    decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [hb, CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem half_pi_below_lt : (7074237752028440 / 2 ^ 52 : ℝ) < Real.pi / 2 := by
  have h1 := Real.pi_gt_d20
  norm_num at h1 ⊢
  linarith

/-- An interval within `[-c, c]` for `c < π / 2` holds no pole. -/
theorem principal_no_pole {l h : ℝ} (hl : -(7074237752028440 / 2 ^ 52) ≤ l)
    (hh : h ≤ 7074237752028440 / 2 ^ 52) : ∀ t, l ≤ t → t ≤ h → ¬ IsPole t := by
  rintro t lt th ⟨k, rfl⟩
  have hc := half_pi_below_lt
  have hpi := Real.pi_pos
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith

/-- The double below `π`. -/
theorem lit_pi_below : Finite (Float.ofBits 0x400921FB54442D18).toBits ∧
    value (Float.ofBits 0x400921FB54442D18).toBits < Real.pi := by
  have hb : (Float.ofBits 0x400921FB54442D18).toBits = 0x400921FB54442D18 :=
    toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x400921FB54442D18 = 7074237752028440 * 2 ^ 1023 := by
    decide +kernel
  have h1 := Real.pi_gt_d20
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [hb, CodeLib.IEEE64.value, hs]
  push_cast
  norm_num at h1 ⊢
  linarith

/-- An accepted `tanI` comes from an operand that holds no pole of the tangent, and it contains
the tangent of each of its points. -/
theorem tanI_sound {a : Interval} (h : (tanI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → (¬ IsPole x) ∧ Contains (tanI a) (Real.tan x) := by
  simp only [tanI, tanIWith] at h ⊢
  generalize ht : Tan.tanWith Trig.invPi Trig.halfPi a.lo = tl at h ⊢
  generalize hth : Tan.tanWith Trig.invPi Trig.halfPi a.hi = th at h ⊢
  have wl : Finite a.lo.toBits → WithinSteps 1 (Real.tan (value a.lo.toBits)) tl.toBits := by
    intro f; rw [← ht]; exact Tan.TanWith.tan_within _ f
  have wh : Finite a.hi.toBits → WithinSteps 1 (Real.tan (value a.hi.toBits)) th.toBits := by
    intro f; rw [← hth]; exact Tan.TanWith.tan_within _ f
  by_cases hc : ((increasing a tl th).status == 0 && (outSub true a.hi a.lo).status == 0) = true
  · rw [ite_eq_left hc] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hr, hw⟩ := hc
    have sa := increasing_status hr
    refine ⟨sa, fun x hx => ?_⟩
    obtain ⟨-, f1, f2, x1, x2⟩ := id hx
    obtain ⟨-, -, sw⟩ := outSub_accepted hw
    obtain ⟨fw, bw⟩ := upper sw
    have hw' : value a.hi.toBits - value a.lo.toBits ≤ value (outSub true a.hi a.lo).value.toBits :=
      bw
    have nolo := not_pole_value a.lo.toBits
    have nohi := not_pole_value a.hi.toBits
    have nopole : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → ¬ IsPole t := by
      by_cases t1 : ((outSub true a.hi a.lo).value ≤ 1.5 &&
          (increasing a tl th).lo ≤ (increasing a tl th).hi) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at t1
        have w15 := (le_iff_value fw lit_three_halves.1).mp t1.1
        rw [lit_three_halves.2] at w15
        unfold increasing at hr t1
        obtain ⟨-, sl, sh, he⟩ := join_accepted hr
        rw [he] at t1
        obtain ⟨g0, g1, g2, gv⟩ := outward2_bits sl
        obtain ⟨k0, k1, k2, kv⟩ := outward2_bits sh
        have pl := wl f1
        have ph := wh f2
        refine near_no_pole (lo := (outward2 false tl).value.toBits)
          (hi := (outward2 true th).value.toBits) (by linarith) (by rw [kv]; exact k2) ?_ ?_
          ((le_iff_value (by rw [gv]; exact g2) (by rw [kv]; exact k2)).mp t1.2) nolo nohi
        · rw [gv, position_neighbor false g1, position_neighbor false g0]
          have := abs_le.mp pl.2
          simp only [Bool.false_eq_true, ite_false]
          omega
        · rw [kv, position_neighbor true k1, position_neighbor true k0]
          have := abs_le.mp ph.2
          simp only [ite_true]
          omega
      · by_cases tp : (-Float.ofBits 0x3FF921FB54442D18 ≤ a.lo &&
            a.hi ≤ Float.ofBits 0x3FF921FB54442D18) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at tp
          have l1 := (le_iff_value (neg_value lit_half_pi_below.1).1 f1).mp tp.1
          rw [(neg_value lit_half_pi_below.1).2, lit_half_pi_below.2] at l1
          have h1 := (le_iff_value f2 lit_half_pi_below.1).mp tp.2
          rw [lit_half_pi_below.2] at h1
          exact principal_no_pole l1 h1
        · by_cases t2 : ((outSub true a.hi a.lo).value ≤ Float.ofBits 0x400921FB54442D18 &&
              (outward2 true tl).status == 0 && (outward2 false th).status == 0 &&
              (outward2 true tl).value ≤ (outward2 false th).value) = true
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t2
            obtain ⟨⟨⟨t3, su⟩, sd⟩, tle⟩ := t2
            have w3 := (le_iff_value fw lit_pi_below.1).mp t3
            have wp := lit_pi_below.2
            obtain ⟨fu, bu⟩ := outward2_upper (wl f1) su
            obtain ⟨fd, bd⟩ := outward2_lower (wh f2) sd
            have vle := (le_iff_value fu fd).mp tle
            exact far_no_pole (by linarith) (by linarith) nolo nohi
          · rw [ite_eq_right t1, ite_eq_right tp, ite_eq_right t2] at h
            exact absurd h (by decide)
    have hmono := tan_monotoneOn nopole
    refine ⟨nopole x x1 x2, ?_⟩
    have hres := (increasing_sound hr hmono wl wh).2 x hx
    split_ifs at h ⊢ <;> first | exact hres | exact absurd h (by decide)
  · rw [ite_eq_right hc] at h
    exact absurd h (by decide)

theorem encloses_tanI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (tanI a) (Real.tan x) := fun h => by
  obtain ⟨sa, hc⟩ := tanI_sound h
  exact (hc x (ha sa)).2

/-! ### Acceptance -/

theorem word_three_halves : Finite (0x3FF8000000000000 : UInt64) ∧
    value (0x3FF8000000000000 : UInt64) = 3 / 2 := by
  have hs : Wasm.IEEE64.scaledValue 0x3FF8000000000000 = 3 * 2 ^ 1073 := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_eight : Finite (0x4020000000000000 : UInt64) ∧
    value (0x4020000000000000 : UInt64) = 8 := by
  have hs : Wasm.IEEE64.scaledValue 0x4020000000000000 = 2 ^ 1077 := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  norm_num

/-- `outSub` accepts the upper bound of a difference of finite floats between 0 and 4. -/
theorem outSub_up_accepted {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h0 : 0 ≤ value a.toBits - value b.toBits) (h1 : value a.toBits - value b.toBits ≤ 4) :
    (outSub true a b).status = 0 ∧ Finite (outSub true a b).value.toBits := by
  have hw := outSub_word true a b
  have hs : (outSub true a b).status = (F64Outward.sub true a.toBits b.toBits).status :=
    congrArg F64Outward.Checked.status hw
  have hv : (outSub true a b).value.toBits = (F64Outward.sub true a.toBits b.toBits).value :=
    congrArg F64Outward.Checked.value hw
  obtain ⟨fs, es⟩ := F64ErrorTrack.sub_approx (a := a.toBits) (b := b.toBits)
    (A := value a.toBits) (B := value b.toBits) (ea := 0) (eb := 0) ⟨fa, by simp⟩ ⟨fb, by simp⟩
    4 (by rw [abs_of_nonneg h0]; linarith) (by norm_num)
  set s := Wasm.IEEE64.sub a.toBits b.toBits with hsdef
  have hu : CodeLib.IEEE64.unitRoundoff64 ≤ 1 / 4 := by norm_num [CodeLib.IEEE64.unitRoundoff64]
  have vs : value s ≤ 5 := by
    have := (abs_le.mp es).2; nlinarith
  obtain ⟨f8, v8⟩ := word_eight
  have plt : position s < position (0x4020000000000000 : UInt64) := by
    by_contra hc
    have := value_le_of_position f8 fs (not_lt.mp hc)
    rw [v8] at this
    linarith
  have ps := position_lt_of_finite fs
  have p8 : position (0x4020000000000000 : UInt64) = 0x4020000000000000 := by decide
  have fn : Finite (F64Outward.neighbor true s) := finite_of_position (by
    rw [position_neighbor true fs]; simp only [ite_true]
    rw [abs_lt] at ps ⊢; constructor <;> omega)
  have hsub : F64Outward.sub true a.toBits b.toBits = ⟨0, F64Outward.neighbor true s⟩ := by
    unfold F64Outward.sub F64Outward.endpoint
    rw [(F64Order.finiteBits_iff _).mpr fa, (F64Order.finiteBits_iff _).mpr fb]
    simp only [Bool.and_self, ite_true]
    rw [(F64Order.finiteBits_iff _).mpr fs]
    simp only [ite_true]
    rw [(F64Order.finiteBits_iff _).mpr fn]
    rfl
  rw [hsub] at hs hv
  exact ⟨hs, by rw [hv]; exact fn⟩

/-- The upper bound of a difference of at most 1 that `outSub` returns is accepted and at most
3/2. -/
theorem outSub_up_small {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h0 : 0 ≤ value a.toBits - value b.toBits) (h1 : value a.toBits - value b.toBits ≤ 1) :
    (outSub true a b).status = 0 ∧ Finite (outSub true a b).value.toBits ∧
      value (outSub true a b).value.toBits ≤ 3 / 2 := by
  have hw := outSub_word true a b
  have hs : (outSub true a b).status = (F64Outward.sub true a.toBits b.toBits).status :=
    congrArg F64Outward.Checked.status hw
  have hv : (outSub true a b).value.toBits = (F64Outward.sub true a.toBits b.toBits).value :=
    congrArg F64Outward.Checked.value hw
  obtain ⟨fs, es⟩ := F64ErrorTrack.sub_approx (a := a.toBits) (b := b.toBits)
    (A := value a.toBits) (B := value b.toBits) (ea := 0) (eb := 0) ⟨fa, by simp⟩ ⟨fb, by simp⟩
    1 (by rw [abs_of_nonneg h0]; linarith) (by norm_num)
  set s := Wasm.IEEE64.sub a.toBits b.toBits with hsdef
  have hu : CodeLib.IEEE64.unitRoundoff64 ≤ 1 / 4 := by norm_num [CodeLib.IEEE64.unitRoundoff64]
  have vs : value s ≤ 5 / 4 := by
    have := (abs_le.mp es).2; linarith
  obtain ⟨f15, v15⟩ := word_three_halves
  have plt : position s < position (0x3FF8000000000000 : UInt64) := by
    by_contra hc
    have := value_le_of_position f15 fs (not_lt.mp hc)
    rw [v15] at this
    linarith
  have ps := position_lt_of_finite fs
  have p15 : position (0x3FF8000000000000 : UInt64) = 0x3FF8000000000000 := by decide
  have fn : Finite (F64Outward.neighbor true s) := finite_of_position (by
    rw [position_neighbor true fs]; simp only [ite_true]
    rw [abs_lt] at ps ⊢; constructor <;> omega)
  have vn : value (F64Outward.neighbor true s) ≤ 3 / 2 := by
    rw [← v15]
    refine value_le_of_position fn f15 ?_
    rw [position_neighbor true fs]; simp only [ite_true]; omega
  have hsub : F64Outward.sub true a.toBits b.toBits = ⟨0, F64Outward.neighbor true s⟩ := by
    unfold F64Outward.sub F64Outward.endpoint
    rw [(F64Order.finiteBits_iff _).mpr fa, (F64Order.finiteBits_iff _).mpr fb]
    simp only [Bool.and_self, ite_true]
    rw [(F64Order.finiteBits_iff _).mpr fs]
    simp only [ite_true]
    rw [(F64Order.finiteBits_iff _).mpr fn]
    rfl
  rw [hsub] at hs hv
  exact ⟨hs, by rw [hv]; exact fn, by rw [hv]; exact vn⟩

/-- `tanI` accepts an operand that contains a point, holds no pole, has width at most 1 or lies
within `[-c, c]` for the double `c = 7074237752028440 / 2 ^ 52` below `π / 2`, and keeps the tangent
within `2 ^ 1023` in magnitude. -/
theorem tanI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hw : value a.hi.toBits - value a.lo.toBits ≤ 1 ∨
      (-(7074237752028440 / 2 ^ 52) ≤ value a.lo.toBits ∧
        value a.hi.toBits ≤ 7074237752028440 / 2 ^ 52))
    (hp : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → ¬ IsPole t)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.tan t| ≤ 2 ^ 1023) :
    (tanI a).status = 0 := by
  simp only [tanI, tanIWith]
  generalize ht : Tan.tanWith Trig.invPi Trig.halfPi a.lo = tl
  generalize hth : Tan.tanWith Trig.invPi Trig.halfPi a.hi = th
  have wl : Finite a.lo.toBits → WithinSteps 1 (Real.tan (value a.lo.toBits)) tl.toBits := by
    intro f; rw [← ht]; exact Tan.TanWith.tan_within _ f
  have wh : Finite a.hi.toBits → WithinSteps 1 (Real.tan (value a.hi.toBits)) th.toBits := by
    intro f; rw [← hth]; exact Tan.TanWith.tan_within _ f
  obtain ⟨sa, f1, f2, x1, x2⟩ := id hx
  have hr : (increasing a tl th).status = 0 :=
    increasing_accepted_on (f := Real.tan) hx wl wh hb
  have hw4 : value a.hi.toBits - value a.lo.toBits ≤ 4 := by
    rcases hw with hw | hw
    · linarith
    · have := half_pi_below_lt; have := Real.pi_lt_d2; linarith
  obtain ⟨sw, -⟩ := outSub_up_accepted f2 f1 (by linarith) hw4
  rw [ite_eq_left (by simp [hr, sw])]
  have c := (increasing_sound hr (tan_monotoneOn hp) wl wh).2 x hx
  rcases hw with hw | hw
  · obtain ⟨-, fw', vw'⟩ := outSub_up_small (a := a.hi) (b := a.lo) f2 f1 (by linarith) hw
    have near : ((outSub true a.hi a.lo).value ≤ 1.5 &&
        (increasing a tl th).lo ≤ (increasing a tl th).hi) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(le_iff_value fw' lit_three_halves.1).mpr (by rw [lit_three_halves.2]; exact vw'),
        (le_iff_value c.2.1 c.2.2.1).mpr (c.2.2.2.1.trans c.2.2.2.2)⟩
    rw [ite_eq_left near]
    exact hr
  · have tp : (-Float.ofBits 0x3FF921FB54442D18 ≤ a.lo &&
        a.hi ≤ Float.ofBits 0x3FF921FB54442D18) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(le_iff_value (neg_value lit_half_pi_below.1).1 f1).mpr ?_,
        (le_iff_value f2 lit_half_pi_below.1).mpr ?_⟩
      · rw [(neg_value lit_half_pi_below.1).2, lit_half_pi_below.2]; exact hw.1
      · rw [lit_half_pi_below.2]; exact hw.2
    by_cases near : ((outSub true a.hi a.lo).value ≤ 1.5 &&
        (increasing a tl th).lo ≤ (increasing a tl th).hi) = true
    · rw [ite_eq_left near]; exact hr
    · rw [ite_eq_right near, ite_eq_left tp]; exact hr

/-! ### Statuses -/

theorem tanI_status (a : Interval) : (tanI a).status = 0 ∨ (tanI a).status = 1 := by
  simp only [tanI, tanIWith]
  split_ifs <;> first | (unfold increasing; exact join_status_01 _ _ _) | exact Or.inr rfl

#print axioms tan_monotoneOn
#print axioms not_pole_value
#print axioms far_no_pole
#print axioms near_no_pole
#print axioms tanI_sound
#print axioms encloses_tanI
#print axioms outSub_up_small
#print axioms tanI_accepted
#print axioms principal_no_pole
#print axioms outSub_up_accepted

end Library.Numerics.Interval
