module

public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Float64.Sinh.CoshTheorem
public import Library.Numerics.Float64.Pow.PowTheorem
public import LeanExe.ProofKit.Signed64Value
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
Enclosures of the hyperbolic cosine, the integer power, and the real power.  `coshI` and the even
powers evaluate on `abs a`, since `cosh x = cosh |x|` and `x ^ n = |x| ^ n` for even `n`.  The
odd powers are monotone on each side of 0, and the real power `x ^ y`, for `x > 0`, or `x = 0`
with `y > 0`, is monotone in each argument, so its extremes over a box lie at the corners
(`rpow_corners`).
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

/-! ### The absolute value -/

/-- The lower end of an accepted `abs` is not negative. -/
theorem abs_lo_nonneg {a : Interval} {x : ℝ} (h : (abs a).status = 0) (hx : Contains a x) :
    0 ≤ value (abs a).lo.toBits := by
  obtain ⟨-, f1, f2, -, -⟩ := hx
  unfold abs at h ⊢
  by_cases hs : (a.status == 0) = true
  · rw [ite_eq_left hs]
    by_cases h1 : 0 ≤ a.lo
    · rw [ite_eq_left h1]
      rw [← zero_value.2]; exact (le_iff_value zero_value.1 f1).mp h1
    · rw [ite_eq_right h1]
      by_cases h2 : a.hi ≤ 0
      · rw [ite_eq_left h2]
        show 0 ≤ value (-a.hi).toBits
        rw [(neg_value f2).2]
        have := (le_iff_value f2 zero_value.1).mp h2
        rw [zero_value.2] at this
        linarith
      · rw [ite_eq_right h2]
        show 0 ≤ value (0 : Float).toBits
        rw [zero_value.2]
  · rw [ite_eq_right hs] at h
    exact absurd h (by decide)

/-! ### Hyperbolic cosine -/

theorem coshI_sound {a : Interval} (h : (coshI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (coshI a) (Real.cosh x) := by
  simp only [coshI, coshIWith] at h ⊢
  have hb := increasing_status h
  obtain ⟨sa, hab⟩ := abs_sound hb
  refine ⟨sa, fun x hx => ?_⟩
  have l0 := abs_lo_nonneg hb hx
  have hmono : MonotoneOn Real.cosh
      (Set.Icc (value (abs a).lo.toBits) (value (abs a).hi.toBits)) := by
    intro u hu v hv huv
    refine Real.cosh_le_cosh.mpr ?_
    rw [abs_of_nonneg (l0.trans hu.1), abs_of_nonneg (l0.trans hv.1)]
    exact huv
  have r := (increasing_sound h hmono (Sinh.CoshTheorem.cosh_within_one _)
    (Sinh.CoshTheorem.cosh_within_one _)).2 |x| (hab x hx)
  rwa [Real.cosh_abs] at r

theorem encloses_coshI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (coshI a) (Real.cosh x) := fun h => by
  obtain ⟨sa, hc⟩ := coshI_sound h
  exact hc x (ha sa)

/-! ### Integer powers -/

theorem zpow_anti_of_neg {n : ℤ} (hn : n < 0) {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    v ^ n ≤ u ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = -k := ⟨-n, by ring⟩
  rw [zpow_neg, zpow_neg]
  exact inv_anti₀ (zpow_pos hu _) (zpow_le_zpow_left₀ (by omega) hu.le h)

theorem zpow_mono_odd {n : ℤ} (hn : 0 < n) (ho : Odd n) {u v : ℝ} (h : u ≤ v) :
    u ^ n ≤ v ^ n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  rw [zpow_natCast, zpow_natCast]
  exact (Odd.strictMono_pow ((Int.odd_natCast m).mp ho)).monotone h

theorem zpow_anti_odd_neg {n : ℤ} (hn : n < 0) (ho : Odd n) {u v : ℝ} (hv : v < 0)
    (h : u ≤ v) : v ^ n ≤ u ^ n := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  have e : n = -(m : ℤ) := by omega
  subst e
  have hom : Odd m := (Int.odd_natCast m).mp (by simpa using ho.neg)
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact (inv_le_inv_of_neg (hom.pow_neg_iff.mpr hv)
    (hom.pow_neg_iff.mpr (lt_of_le_of_lt h hv))).mpr ((Odd.strictMono_pow hom).monotone h)

/-- `pow` at a finite `e` and the float `y` of an integer `n`, when `e` is 0 only for `n ≥ 0`, is
within one step of the nearest-even rounding of `e ^ n`. -/
theorem pown_within (e y : Float) (n : ℤ) (fy : Finite y.toBits) (vy : value y.toBits = n)
    (h0 : value e.toBits = 0 → 0 ≤ n) (fe : Finite e.toBits) :
    F64SignedRounding.WithinSteps 1 (value e.toBits ^ n) (Float64.Pow.pow e y).toBits := by
  have hd : 0 < value e.toBits ∨ (value e.toBits < 0 ∧ ∃ k : ℤ, value y.toBits = k) ∨
      (value e.toBits = 0 ∧ 0 ≤ value y.toBits) := by
    rcases lt_trichotomy (value e.toBits) 0 with hl | he | hg
    · exact Or.inr (Or.inl ⟨hl, n, vy⟩)
    · exact Or.inr (Or.inr ⟨he, by rw [vy]; exact_mod_cast h0 he⟩)
    · exact Or.inl hg
  have := Pow.PowTheorem.pow_within e y fe fy hd
  rwa [vy, Real.rpow_intCast] at this

theorem int64_toInt_lit_lo : (-9007199254740992 : Int64).toInt = -9007199254740992 := by decide

theorem int64_toInt_lit_hi : (9007199254740992 : Int64).toInt = 9007199254740992 := by decide

theorem even_of_low_bit {n : Int64} (h : (n.toUInt64 &&& 1) = 0) : Even n.toInt := by
  have hw := Signed64Value.toNat_toUInt64 n
  have hb : (n.toUInt64 &&& 1).toNat = n.toUInt64.toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [h] at hb
  rw [Int.even_iff]
  have : (0 : UInt64).toNat = 0 := rfl
  omega

theorem odd_of_low_bit {n : Int64} (h : ¬ (n.toUInt64 &&& 1) = 0) : Odd n.toInt := by
  have hw := Signed64Value.toNat_toUInt64 n
  have hb : (n.toUInt64 &&& 1).toNat = n.toUInt64.toNat % 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hne : (n.toUInt64 &&& 1).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [Int.odd_iff]
  omega

/-- An accepted `pownSmall` comes from an accepted operand and an exponent of magnitude at most
`2 ^ 53`, and a negative exponent from an operand without 0. -/
theorem pownSmall_sound {a : Interval} {n : Int64}
    (h : (pownSmall Pow.powLogTable Exp.expTable a n).status = 0) :
    a.status = 0 ∧ n.toInt.natAbs ≤ 2 ^ 53 ∧
      ∀ x, Contains a x → (n.toInt < 0 → x ≠ 0) ∧
        Contains (pownSmall Pow.powLogTable Exp.expTable a n) (x ^ n.toInt) := by
  simp only [pownSmall] at h ⊢
  by_cases hc : (a.status == 0 && decide (-9007199254740992 ≤ n) &&
      decide (n ≤ 9007199254740992)) = true
  · rw [ite_eq_left hc] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨sa, r1⟩, r2⟩ := hc
    rw [Int64.le_iff_toInt_le, int64_toInt_lit_lo] at r1
    rw [Int64.le_iff_toInt_le, int64_toInt_lit_hi] at r2
    have hn : n.toInt.natAbs ≤ 2 ^ 53 := by omega
    obtain ⟨fy, vy⟩ := Signed64Value.toFloat_exact n hn
    refine ⟨sa, hn, fun x hx => ?_⟩
    have pos_iff : (0 < n) ↔ 0 < n.toInt := by
      rw [Int64.lt_iff_toInt_lt]; rfl
    by_cases hz : (n == 0) = true
    · rw [ite_eq_left hz]
      have h0 : n.toInt = 0 := by rw [beq_iff_eq.mp hz]; rfl
      rw [h0]
      refine ⟨fun h => absurd h (by omega), rfl, one_value.1, one_value.1, ?_, ?_⟩ <;>
        simp [one_value.2]
    · rw [ite_eq_right hz] at h ⊢
      have hz' : n.toInt ≠ 0 := fun e => hz (beq_iff_eq.mpr (Int64.toInt_inj.mp (by rw [e]; rfl)))
      by_cases hp : ((n.toUInt64 &&& 1) == 0) = true
      · rw [ite_eq_left hp] at h ⊢
        have he := even_of_low_bit (beq_iff_eq.mp hp)
        have hb := (by
          split_ifs at h
          · exact increasing_status h
          · exact decreasing_status h
          · exact absurd h (by decide) : (abs a).status = 0)
        obtain ⟨-, hab⟩ := abs_sound hb
        have hxb := hab x hx
        have l0 := abs_lo_nonneg hb hx
        obtain ⟨-, fl, fhb, xl, xh⟩ := hxb
        rw [← Even.zpow_abs he x]
        by_cases hpos : 0 < n
        · rw [ite_eq_left hpos] at h ⊢
          have np := pos_iff.mp hpos
          refine ⟨fun h => absurd h (by omega), (increasing_sound (f := fun t => t ^ n.toInt) h
            ?_ (pown_within _ _ _ fy vy fun _ => np.le) (pown_within _ _ _ fy vy fun _ => np.le)).2
            |x| (hab x hx)⟩
          intro u hu v _ huv
          exact zpow_le_zpow_left₀ np.le (l0.trans hu.1) huv
        · rw [ite_eq_right hpos] at h ⊢
          have nn : n.toInt < 0 := by
            have := mt pos_iff.mpr hpos; omega
          by_cases hl : 0 < (abs a).lo
          · rw [ite_eq_left hl] at h ⊢
            have lp := pos_of_lo hl fl
            refine ⟨fun _ e => by rw [e, abs_zero] at xl; linarith, (decreasing_sound
              (f := fun t => t ^ n.toInt) h ?_
              (pown_within _ _ _ fy vy fun e => absurd e (by linarith))
              (pown_within _ _ _ fy vy fun e => absurd e (by linarith))).2 |x| (hab x hx)⟩
            intro u hu v _ huv
            exact zpow_anti_of_neg nn (lp.trans_le hu.1) huv
          · rw [ite_eq_right hl] at h
            exact absurd h (by decide)
      · rw [ite_eq_right hp] at h ⊢
        have ho := odd_of_low_bit (fun e => hp (beq_iff_eq.mpr e))
        obtain ⟨-, fl, fh, xl, xh⟩ := id hx
        by_cases hpos : 0 < n
        · rw [ite_eq_left hpos] at h ⊢
          have np := pos_iff.mp hpos
          refine ⟨fun h => absurd h (by omega), (increasing_sound (f := fun t => t ^ n.toInt) h
            ?_ (pown_within _ _ _ fy vy fun _ => np.le)
            (pown_within _ _ _ fy vy fun _ => np.le)).2 x hx⟩
          intro u _ v _ huv
          exact zpow_mono_odd np ho huv
        · rw [ite_eq_right hpos] at h ⊢
          have nn : n.toInt < 0 := by
            have := mt pos_iff.mpr hpos; omega
          by_cases hs : (0 < a.lo || a.hi < 0) = true
          · rw [ite_eq_left hs] at h ⊢
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
            rcases hs with hs | hs
            · have lp := pos_of_lo hs fl
              refine ⟨fun _ e => by linarith, (decreasing_sound (f := fun t => t ^ n.toInt) h ?_
                (pown_within _ _ _ fy vy fun e => absurd e (by linarith))
                (pown_within _ _ _ fy vy fun e => absurd e (by linarith))).2 x hx⟩
              intro u hu v _ huv
              exact zpow_anti_of_neg nn (lp.trans_le hu.1) huv
            · have hn' : value a.hi.toBits < 0 := by
                rw [← zero_value.2]; exact (lt_iff_value fh zero_value.1).mp hs
              refine ⟨fun _ e => by linarith, (decreasing_sound (f := fun t => t ^ n.toInt) h ?_
                (pown_within _ _ _ fy vy fun e => absurd e (by linarith))
                (pown_within _ _ _ fy vy fun e => absurd e (by linarith))).2 x hx⟩
              intro u _ v hv huv
              exact zpow_anti_odd_neg nn ho (lt_of_le_of_lt hv.2 hn') huv
          · rw [ite_eq_right hs] at h
            exact absurd h (by decide)
  · rw [ite_eq_right hc] at h
    exact absurd h (by decide)

theorem sq_status {a : Interval} (h : (sq a).status = 0) : a.status = 0 := by
  unfold sq at h
  exact (abs_sound (mul_sound h).1).1

theorem sq2048_status {a : Interval} (h : (sq2048 a).status = 0) : a.status = 0 := by
  unfold sq2048 at h
  exact sq_status (sq_status (sq_status (sq_status (sq_status (sq_status (sq_status
    (sq_status (sq_status (sq_status (sq_status h))))))))))

theorem encloses_sq_pow {a : Interval} {v : ℝ} {m : ℕ} (ha : Encloses a (v ^ m)) :
    Encloses (sq a) (v ^ (2 * m)) := by
  have h := encloses_sq_abs ha
  rwa [← pow_add, ← two_mul] at h

theorem encloses_sq2048 {a : Interval} {v : ℝ} (ha : Encloses a v) :
    Encloses (sq2048 a) (v ^ 2048) := by
  have h0 : Encloses a (v ^ 1) := by rwa [pow_one]
  unfold sq2048
  exact encloses_sq_pow (encloses_sq_pow (encloses_sq_pow (encloses_sq_pow (encloses_sq_pow
    (encloses_sq_pow (encloses_sq_pow (encloses_sq_pow (encloses_sq_pow (encloses_sq_pow
      (encloses_sq_pow h0))))))))))

/-- The exponent split of `pownI`: `n = 2048 (n / 2048) + n % 2048` with truncated division. -/
theorem split_exponent (n : Int64) :
    n.toInt = 2048 * (n / 2048).toInt + (n % 2048).toInt := by
  rw [Int64.toInt_div_of_ne_right n 2048 (by decide), Int64.toInt_mod]
  have h2048 : (2048 : Int64).toInt = 2048 := by decide
  rw [h2048]
  exact (Int.mul_tdiv_add_tmod n.toInt 2048).symm

/-- An accepted `pownI` comes from an accepted operand, and a negative exponent from an operand
without 0, and it contains `x ^ n` for every point `x` of the operand. -/
theorem pownI_sound {a : Interval} {n : Int64} (h : (pownI a n).status = 0) :
    a.status = 0 ∧
      ∀ x, Contains a x → (n.toInt < 0 → x ≠ 0) ∧ Contains (pownI a n) (x ^ n.toInt) := by
  simp only [pownI, pownIWith] at h ⊢
  by_cases hs : (decide (-9007199254740992 ≤ n) && decide (n ≤ 9007199254740992)) = true
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨sa, -, hc⟩ := pownSmall_sound h
    exact ⟨sa, hc⟩
  · rw [ite_eq_right hs] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, Int64.le_iff_toInt_le,
      int64_toInt_lit_lo, int64_toInt_lit_hi] at hs
    obtain ⟨s1, s2, hm⟩ := mul_sound h
    obtain ⟨sa, -, hk⟩ := pownSmall_sound (sq2048_status s1)
    obtain ⟨-, -, hl⟩ := pownSmall_sound s2
    have hsplit := split_exponent n
    have kk : (n / 2048).toInt = n.toInt.tdiv 2048 := by
      rw [Int64.toInt_div_of_ne_right n 2048 (by decide)]; rfl
    have ll : (n % 2048).toInt = n.toInt.tmod 2048 := by
      rw [Int64.toInt_mod]; rfl
    refine ⟨sa, fun x hx => ?_⟩
    obtain ⟨nzk, ck⟩ := hk x hx
    obtain ⟨-, cl⟩ := hl x hx
    have c2048 := encloses_sq2048 (fun _ => ck) s1
    have cm := hm _ _ c2048 cl
    have lb := Int.lt_tmod_of_pos n.toInt (by norm_num : (0 : ℤ) < 2048)
    have ub := Int.tmod_lt_of_pos n.toInt (by norm_num : (0 : ℤ) < 2048)
    rw [← ll] at lb ub
    have heq : x ^ n.toInt = (x ^ (n / 2048).toInt) ^ 2048 * x ^ (n % 2048).toInt := by
      by_cases hx0 : x = 0
      · subst hx0
        rcases hs with hs | hs
        · exact absurd rfl (nzk (by omega))
        · have lnn : 0 ≤ (n % 2048).toInt := by rw [ll]; exact Int.tmod_nonneg _ (by omega)
          rw [zero_zpow _ (by omega), zero_zpow _ (by omega), zero_pow (by norm_num), zero_mul]
      · rw [hsplit, zpow_add₀ hx0, mul_comm (2048 : ℤ), zpow_mul,
          show (2048 : ℤ) = ((2048 : ℕ) : ℤ) from rfl, zpow_natCast]
    refine ⟨fun hn => nzk (by omega), ?_⟩
    rw [heq]
    exact cm

theorem encloses_pownI {a : Interval} {n : Int64} {x : ℝ} (ha : Encloses a x) :
    Encloses (pownI a n) (x ^ n.toInt) := fun h => by
  obtain ⟨sa, hc⟩ := pownI_sound h
  exact (hc x (ha sa)).2

/-! ### Real powers -/

/-- For a fixed exponent, `t ^ y` over `[x0, x1]` lies between its values at the ends. -/
theorem rpow_between_base {x0 x1 x y : ℝ} (h0 : 0 ≤ x0) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hd : 0 < x0 ∨ 0 < y) :
    min (x0 ^ y) (x1 ^ y) ≤ x ^ y ∧ x ^ y ≤ max (x0 ^ y) (x1 ^ y) := by
  rcases le_or_gt 0 y with hy | hy
  · have a1 := Real.rpow_le_rpow h0 hx0 hy
    have a2 := Real.rpow_le_rpow (h0.trans hx0) hx1 hy
    exact ⟨(min_le_left _ _).trans a1, a2.trans (le_max_right _ _)⟩
  · have hp : 0 < x0 := hd.resolve_right (not_lt.mpr hy.le)
    have a1 := Real.rpow_le_rpow_of_nonpos hp hx0 hy.le
    have a2 := Real.rpow_le_rpow_of_nonpos (hp.trans_le hx0) hx1 hy.le
    exact ⟨(min_le_right _ _).trans a2, a1.trans (le_max_left _ _)⟩

/-- For a fixed base, `x ^ t` over `[y0, y1]` lies between its values at the ends. -/
theorem rpow_between_exponent {x y0 y1 y : ℝ} (h0 : 0 ≤ x) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (hd : 0 < x ∨ 0 < y0) :
    min (x ^ y0) (x ^ y1) ≤ x ^ y ∧ x ^ y ≤ max (x ^ y0) (x ^ y1) := by
  rcases le_or_gt 1 x with h1 | h1
  · have a1 := Real.rpow_le_rpow_of_exponent_le h1 hy0
    have a2 := Real.rpow_le_rpow_of_exponent_le h1 hy1
    exact ⟨(min_le_left _ _).trans a1, a2.trans (le_max_right _ _)⟩
  · rcases h0.lt_or_eq with hp | hz
    · have a1 := Real.rpow_le_rpow_of_exponent_ge hp h1.le hy0
      have a2 := Real.rpow_le_rpow_of_exponent_ge hp h1.le hy1
      exact ⟨(min_le_right _ _).trans a2, a1.trans (le_max_left _ _)⟩
    · subst hz
      have hy : 0 < y0 := hd.resolve_left (lt_irrefl 0)
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simp

/-- The real power over a box of bases at or above 0, with bases above 0 or exponents above 0,
lies between the smallest and the largest of its values at the four corners. -/
theorem rpow_corners {x0 x1 y0 y1 x y : ℝ} (h0 : 0 ≤ x0) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) (hd : 0 < x0 ∨ 0 < y0) :
    min (min (x0 ^ y0) (x0 ^ y1)) (min (x1 ^ y0) (x1 ^ y1)) ≤ x ^ y ∧
      x ^ y ≤ max (max (x0 ^ y0) (x0 ^ y1)) (max (x1 ^ y0) (x1 ^ y1)) := by
  have hdy : 0 < x0 ∨ 0 < y := hd.imp_right fun h => h.trans_le hy0
  obtain ⟨b1, b2⟩ := rpow_between_base h0 hx0 hx1 hdy
  obtain ⟨c1, c2⟩ := rpow_between_exponent h0 hy0 hy1 hd
  have hd1 : 0 < x1 ∨ 0 < y0 := hd.imp_left fun h => h.trans_le (hx0.trans hx1)
  obtain ⟨d1, d2⟩ := rpow_between_exponent (h0.trans (hx0.trans hx1)) hy0 hy1 hd1
  constructor
  · refine le_trans ?_ b1
    exact le_min ((min_le_left _ _).trans c1) ((min_le_right _ _).trans d1)
  · refine b2.trans ?_
    exact max_le (c2.trans (le_max_left _ _)) (d2.trans (le_max_right _ _))

/-- The real power at a corner of a box that passes the test of `powI`. -/
theorem pow_corner_within (e d : Float) (fe : Finite e.toBits) (fd : Finite d.toBits)
    (he : 0 ≤ value e.toBits) (hd : value e.toBits = 0 → 0 ≤ value d.toBits) :
    F64SignedRounding.WithinSteps 1 (value e.toBits ^ value d.toBits)
      (Float64.Pow.pow e d).toBits := by
  refine Pow.PowTheorem.pow_within e d fe fd ?_
  rcases he.lt_or_eq with hp | hz
  · exact Or.inl hp
  · exact Or.inr (Or.inr ⟨hz.symm, hd hz.symm⟩)

/-- An accepted `powI` comes from accepted operands whose points `x` and `y` satisfy `x ≥ 0` and
`x > 0` or `y > 0`. -/
theorem powI_sound {a b : Interval} (h : (powI a b).status = 0) :
    a.status = 0 ∧ b.status = 0 ∧ ∀ x y, Contains a x → Contains b y →
      (0 ≤ x ∧ (0 < x ∨ 0 < y)) ∧ Contains (powI a b) (x ^ y) := by
  simp only [powI, powIWith] at h ⊢
  by_cases hd : (0 < a.lo || (0 ≤ a.lo && 0 < b.lo)) = true
  · rw [ite_eq_left hd] at h ⊢
    obtain ⟨hok, hl, hh, he⟩ := join_accepted h
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨hok.1, hok.2, fun x y hx hy => ?_⟩
    obtain ⟨-, fa1, fa2, x1, x2⟩ := hx
    obtain ⟨-, fb1, fb2, y1, y2⟩ := hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have hdom : 0 ≤ value a.lo.toBits ∧ (0 < value a.lo.toBits ∨ 0 < value b.lo.toBits) := by
      rcases hd with hp | ⟨hz, hp⟩
      · have := pos_of_lo hp fa1
        exact ⟨this.le, Or.inl this⟩
      · refine ⟨?_, Or.inr ?_⟩
        · rw [← zero_value.2]; exact (le_iff_value zero_value.1 fa1).mp hz
        · rw [← zero_value.2]; exact (lt_iff_value zero_value.1 fb1).mp hp
    obtain ⟨l0, lz⟩ := hdom
    have zcase : ∀ v : ℝ, value a.lo.toBits ≤ v → v = 0 → ∀ w, value b.lo.toBits ≤ w → 0 ≤ w := by
      intro v hv hz w hw
      rcases lz with lz | lz
      · linarith
      · linarith
    have w11 := pow_corner_within a.lo b.lo fa1 fb1 l0 fun e => zcase _ le_rfl e _ le_rfl
    have w12 := pow_corner_within a.lo b.hi fa1 fb2 l0 fun e => zcase _ le_rfl e _ (y1.trans y2)
    have w21 := pow_corner_within a.hi b.lo fa2 fb1 (l0.trans (x1.trans x2))
      fun e => zcase _ (x1.trans x2) e _ le_rfl
    have w22 := pow_corner_within a.hi b.hi fa2 fb2 (l0.trans (x1.trans x2))
      fun e => zcase _ (x1.trans x2) e _ (y1.trans y2)
    obtain ⟨s1, s2, s3, s4⟩ := extreme_accepted hl
    obtain ⟨t1, t2, t3, t4⟩ := extreme_accepted hh
    obtain ⟨g1, k1⟩ := outward2_lower w11 s1
    obtain ⟨g2, k2⟩ := outward2_lower w12 s2
    obtain ⟨g3, k3⟩ := outward2_lower w21 s3
    obtain ⟨g4, k4⟩ := outward2_lower w22 s4
    obtain ⟨u1, m1⟩ := outward2_upper w11 t1
    obtain ⟨u2, m2⟩ := outward2_upper w12 t2
    obtain ⟨u3, m3⟩ := outward2_upper w21 t3
    obtain ⟨u4, m4⟩ := outward2_upper w22 t4
    obtain ⟨fl, vl⟩ := extreme_lower hl g1 g2 g3 g4
    obtain ⟨fh, vh⟩ := extreme_upper hh u1 u2 u3 u4
    have hdx : 0 < value a.lo.toBits ∨ 0 < y := lz.imp_right fun h => h.trans_le y1
    obtain ⟨c1, c2⟩ := rpow_corners l0 x1 x2 y1 y2 lz
    refine ⟨⟨l0.trans x1, hdx.imp_left fun h => h.trans_le x1⟩, ?_⟩
    rw [he]
    refine ⟨rfl, fl, fh, ?_, ?_⟩
    · rw [vl]
      refine le_trans ?_ c1
      exact min_le_min (min_le_min k1 k2) (min_le_min k3 k4)
    · rw [vh]
      refine c2.trans ?_
      exact max_le_max (max_le_max m1 m2) (max_le_max m3 m4)
  · rw [ite_eq_right hd] at h
    exact absurd h (by decide)

theorem encloses_powI {a b : Interval} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (powI a b) (x ^ y) := fun h => by
  obtain ⟨sa, sb, hc⟩ := powI_sound h
  exact (hc x y (ha sa) (hb sb)).2

/-! ### Acceptance -/

/-- `coshI` accepts an operand that contains a point and on which `cosh` stays at most
`2 ^ 1023`. -/
theorem coshI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.cosh t| ≤ 2 ^ 1023) :
    (coshI a).status = 0 := by
  simp only [coshI, coshIWith]
  obtain ⟨-, hab⟩ := abs_sound (abs_accepted hx.1)
  exact increasing_accepted_on (f := Real.cosh) (hab x hx) (Sinh.CoshTheorem.cosh_within_one _)
    (Sinh.CoshTheorem.cosh_within_one _) fun t t1 t2 => by
      obtain ⟨s, s1, s2, rfl⟩ := abs_preimage hx t t1 t2
      rw [Real.cosh_abs]
      exact hb s s1 s2

/-- The lower end of `abs a` lies above 0 when `a` lies above or below 0. -/
theorem abs_lo_pos {a : Interval} {x : ℝ} (hx : Contains a x)
    (hz : 0 < value a.lo.toBits ∨ value a.hi.toBits < 0) : 0 < (abs a).lo := by
  obtain ⟨sa, f1, f2, x1, x2⟩ := hx
  unfold abs
  rw [ite_eq_left (beq_iff_eq.mpr sa)]
  by_cases h1 : 0 ≤ a.lo
  · rw [ite_eq_left h1]
    rcases hz with hz | hz
    · exact (pos_iff_value f1).mpr hz
    · have := (nonneg_iff_value f1).mp h1; linarith
  · rw [ite_eq_right h1]
    by_cases h2 : a.hi ≤ 0
    · rw [ite_eq_left h2]
      show 0 < -a.hi
      rw [pos_iff_value (neg_value f2).1, (neg_value f2).2]
      rcases hz with hz | hz
      · have := (le_iff_value f2 zero_value.1).mp h2; rw [zero_value.2] at this; linarith
      · linarith
    · exfalso
      have l := lt_of_not_ge fun e => h1 ((nonneg_iff_value f1).mpr e)
      have h := lt_of_not_ge fun e => h2 ((le_iff_value f2 zero_value.1).mpr
        (by rw [zero_value.2]; exact e))
      rcases hz with hz | hz <;> linarith

/-- `pownSmall` accepts an operand that contains a point, for an exponent of magnitude at most
`2 ^ 53`, a negative exponent only on an operand without 0, and a power that stays at most
`2 ^ 1023` in magnitude on the operand. -/
theorem pownSmall_accepted {a : Interval} {n : Int64} {x : ℝ} (hx : Contains a x)
    (hn : n.toInt.natAbs ≤ 2 ^ 53)
    (hz : n.toInt < 0 → 0 < value a.lo.toBits ∨ value a.hi.toBits < 0)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |t ^ n.toInt| ≤ 2 ^ 1023) :
    (pownSmall Pow.powLogTable Exp.expTable a n).status = 0 := by
  simp only [pownSmall]
  obtain ⟨sa, f1, f2, x1, x2⟩ := id hx
  have hc : (a.status == 0 && decide (-9007199254740992 ≤ n) &&
      decide (n ≤ 9007199254740992)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨sa, ?_⟩, ?_⟩
    · rw [Int64.le_iff_toInt_le, int64_toInt_lit_lo]; omega
    · rw [Int64.le_iff_toInt_le, int64_toInt_lit_hi]; omega
  rw [ite_eq_left hc]
  obtain ⟨fy, vy⟩ := Signed64Value.toFloat_exact n hn
  have pos_iff : (0 < n) ↔ 0 < n.toInt := by
    rw [Int64.lt_iff_toInt_lt]; rfl
  by_cases hz0 : (n == 0) = true
  · rw [ite_eq_left hz0]
  · rw [ite_eq_right hz0]
    by_cases hp : ((n.toUInt64 &&& 1) == 0) = true
    · rw [ite_eq_left hp]
      have he := even_of_low_bit (beq_iff_eq.mp hp)
      obtain ⟨-, hab⟩ := abs_sound (abs_accepted sa)
      have hxb := hab x hx
      have l0 := abs_lo_nonneg (abs_accepted sa) hx
      have bnd : ∀ t, value (abs a).lo.toBits ≤ t → t ≤ value (abs a).hi.toBits →
          |t ^ n.toInt| ≤ 2 ^ 1023 := fun t t1 t2 => by
        obtain ⟨s, s1, s2, rfl⟩ := abs_preimage hx t t1 t2
        rw [Even.zpow_abs he]
        exact hb s s1 s2
      by_cases hpos : 0 < n
      · rw [ite_eq_left hpos]
        have np := pos_iff.mp hpos
        exact increasing_accepted_on (f := fun t => t ^ n.toInt) hxb
          (pown_within _ _ _ fy vy fun _ => np.le) (pown_within _ _ _ fy vy fun _ => np.le) bnd
      · rw [ite_eq_right hpos]
        have nn : n.toInt < 0 := by
          have := mt pos_iff.mpr hpos
          have : n.toInt ≠ 0 := fun e => hz0 (beq_iff_eq.mpr (Int64.toInt_inj.mp (by rw [e]; rfl)))
          omega
        have hl := abs_lo_pos hx (hz nn)
        rw [ite_eq_left hl]
        have lp := pos_of_lo hl hxb.2.1
        have hp2 : 0 < value (abs a).hi.toBits := lp.trans_le (hxb.2.2.2.1.trans hxb.2.2.2.2)
        exact decreasing_accepted_on (f := fun t => t ^ n.toInt) hxb
          (pown_within _ _ _ fy vy fun e => absurd e (by linarith))
          (pown_within _ _ _ fy vy fun e => absurd e (by linarith)) bnd
    · rw [ite_eq_right hp]
      by_cases hpos : 0 < n
      · rw [ite_eq_left hpos]
        have np := pos_iff.mp hpos
        exact increasing_accepted_on (f := fun t => t ^ n.toInt) hx
          (pown_within _ _ _ fy vy fun _ => np.le) (pown_within _ _ _ fy vy fun _ => np.le) hb
      · rw [ite_eq_right hpos]
        have nn : n.toInt < 0 := by
          have := mt pos_iff.mpr hpos
          have : n.toInt ≠ 0 := fun e => hz0 (beq_iff_eq.mpr (Int64.toInt_inj.mp (by rw [e]; rfl)))
          omega
        have hs : (0 < a.lo || a.hi < 0) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hz nn with h | h
          · exact Or.inl ((pos_iff_value f1).mpr h)
          · exact Or.inr ((neg_iff_value f2).mpr h)
        rw [ite_eq_left hs]
        have ne_lo : value a.lo.toBits ≠ 0 := by rcases hz nn with h | h <;> intro e <;> linarith
        have ne_hi : value a.hi.toBits ≠ 0 := by rcases hz nn with h | h <;> intro e <;> linarith
        exact decreasing_accepted_on (f := fun t => t ^ n.toInt) hx
          (pown_within _ _ _ fy vy fun e => absurd e ne_lo)
          (pown_within _ _ _ fy vy fun e => absurd e ne_hi) hb

/-- `pownI` accepts an operand that contains a point, for an exponent of magnitude at most
`2 ^ 53`, a negative exponent only on an operand without 0, and a power that stays at most
`2 ^ 1023` in magnitude on the operand. -/
theorem pownI_accepted {a : Interval} {n : Int64} {x : ℝ} (hx : Contains a x)
    (hn : n.toInt.natAbs ≤ 2 ^ 53)
    (hz : n.toInt < 0 → 0 < value a.lo.toBits ∨ value a.hi.toBits < 0)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |t ^ n.toInt| ≤ 2 ^ 1023) :
    (pownI a n).status = 0 := by
  simp only [pownI, pownIWith]
  have hc : (decide (-9007199254740992 ≤ n) && decide (n ≤ 9007199254740992)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [Int64.le_iff_toInt_le, int64_toInt_lit_lo]; omega
    · rw [Int64.le_iff_toInt_le, int64_toInt_lit_hi]; omega
  rw [ite_eq_left hc]
  exact pownSmall_accepted hx hn hz hb

theorem extreme_accepted_of {up : Bool} {p q r s : Checked} (h1 : p.status = 0)
    (h2 : q.status = 0) (h3 : r.status = 0) (h4 : s.status = 0) :
    (extreme up p q r s).status = 0 := by
  unfold extreme
  rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2, beq_iff_eq.mpr h3, beq_iff_eq.mpr h4]
  cases up <;> rfl

/-- `powI` accepts a box that contains a point, of bases at or above 0 and with bases above 0 or
exponents above 0, on which the power stays at most `2 ^ 1023`. -/
theorem powI_accepted {a b : Interval} {x y : ℝ} (hx : Contains a x) (hy : Contains b y)
    (hd : 0 < value a.lo.toBits ∨ (0 ≤ value a.lo.toBits ∧ 0 < value b.lo.toBits))
    (hb : ∀ s t, value a.lo.toBits ≤ s → s ≤ value a.hi.toBits → value b.lo.toBits ≤ t →
      t ≤ value b.hi.toBits → |s ^ t| ≤ 2 ^ 1023) :
    (powI a b).status = 0 := by
  obtain ⟨sa, fa1, fa2, x1, x2⟩ := hx
  obtain ⟨sb, fb1, fb2, y1, y2⟩ := hy
  have ht : (0 < a.lo || (0 ≤ a.lo && 0 < b.lo)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hd with h | ⟨h1, h2⟩
    · exact Or.inl ((pos_iff_value fa1).mpr h)
    · exact Or.inr ⟨(nonneg_iff_value fa1).mpr h1, (pos_iff_value fb1).mpr h2⟩
  simp only [powI, powIWith]
  rw [ite_eq_left ht]
  have l0 : 0 ≤ value a.lo.toBits := by rcases hd with h | h; exact h.le; exact h.1
  have zc : ∀ v : ℝ, value a.lo.toBits ≤ v → v = 0 → ∀ w, value b.lo.toBits ≤ w → 0 ≤ w := by
    intro v hv hz w hw
    rcases hd with h | h
    · linarith
    · linarith [h.2]
  have xx := x1.trans x2
  have yy := y1.trans y2
  have w11 := pow_corner_within a.lo b.lo fa1 fb1 l0 fun e => zc _ le_rfl e _ le_rfl
  have w12 := pow_corner_within a.lo b.hi fa1 fb2 l0 fun e => zc _ le_rfl e _ yy
  have w21 := pow_corner_within a.hi b.lo fa2 fb1 (l0.trans xx) fun e => zc _ xx e _ le_rfl
  have w22 := pow_corner_within a.hi b.hi fa2 fb2 (l0.trans xx) fun e => zc _ xx e _ yy
  have k11 := hb _ _ le_rfl xx le_rfl yy
  have k12 := hb _ _ le_rfl xx yy le_rfl
  have k21 := hb _ _ xx le_rfl le_rfl yy
  have k22 := hb _ _ xx le_rfl yy le_rfl
  exact join_accepted_of (by simp [sa, sb])
    (extreme_accepted_of (outward2_accepted_of (by norm_num) w11 k11)
      (outward2_accepted_of (by norm_num) w12 k12) (outward2_accepted_of (by norm_num) w21 k21)
      (outward2_accepted_of (by norm_num) w22 k22))
    (extreme_accepted_of (outward2_accepted_of (by norm_num) w11 k11)
      (outward2_accepted_of (by norm_num) w12 k12) (outward2_accepted_of (by norm_num) w21 k21)
      (outward2_accepted_of (by norm_num) w22 k22))

/-! ### Statuses -/

theorem coshI_status (a : Interval) : (coshI a).status = 0 ∨ (coshI a).status = 1 := by
  simp only [coshI, coshIWith, increasing]; exact join_status_01 _ _ _

theorem pownSmall_status (a : Interval) (n : Int64) :
    (pownSmall Pow.powLogTable Exp.expTable a n).status = 0 ∨
      (pownSmall Pow.powLogTable Exp.expTable a n).status = 1 := by
  simp only [pownSmall, increasing, decreasing]
  split_ifs <;> first | exact join_status_01 _ _ _ | exact Or.inr rfl | exact Or.inl rfl

theorem pownI_status (a : Interval) (n : Int64) :
    (pownI a n).status = 0 ∨ (pownI a n).status = 1 := by
  simp only [pownI, pownIWith]
  split_ifs
  · exact pownSmall_status a n
  · unfold mul; exact join_status_01 _ _ _

theorem powI_status (a b : Interval) : (powI a b).status = 0 ∨ (powI a b).status = 1 := by
  simp only [powI, powIWith]
  split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

#print axioms coshI_sound
#print axioms encloses_coshI
#print axioms pownSmall_sound
#print axioms pownI_sound
#print axioms encloses_pownI
#print axioms rpow_corners
#print axioms powI_sound
#print axioms encloses_powI
#print axioms coshI_accepted
#print axioms pownSmall_accepted
#print axioms pownI_accepted
#print axioms powI_accepted

end Library.Numerics.Interval
