module

public import Library.Numerics.Polynomial.IntervalProof
public import Library.Numerics.Interval.Master
public import LeanExe.ProofKit.F64AdjacentSigned
public import LeanExe.ProofKit.F64Exact

@[expose] public section

/-!
Acceptance of the interval forms.  `Bounded I B` states that `I` is accepted with finite ends of
magnitude at most `B`.  An outward step moves a finite word by at most `|w| 2^-52 + 2^-1074`
(`nextUp_dist`, `nextDown_dist`, from the gaps of `F64Adjacent`), and the step stays finite below
`2^900` (`neighbors_finite`, from `F64Exact.exponent_le_of_value`).  With the characterizations of
acceptance in `Interval.Master` (`mul_status`, `join_endpoints` with `Bounds.outAdd_outward`),
`mul_bounded`, `add_bounded`, and `sub_bounded` state that an operation on bounded operands is
accepted and bounded when the rounded results stay below `2^900`.  The states of the interval
recurrences then grow at most by `ρ² = ((1 + 2^-53)(1 + 2^-52))²` per step with the coefficients'
magnitudes raised by `2^-1072`, which gives the acceptance of `hornerI` (`hornerI_accepts`) and of
the centered form (`centered_accepts`) under a bound on `Σᵢ (|aᵢ| + 2^-1072) w^i`.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds Rounding
open LeanExe.ProofKit LeanExe.ProofKit.F64Order LeanExe.ProofKit.F64Adjacent

set_option exponentiation.threshold 4096

/-! ### Outward steps -/

theorem exp_spacing_le (n : ℕ) :
    (2 : ℝ) ^ (n / 2 ^ 52 - 1) ≤ (unsignedScaled n : ℝ) / 2 ^ 52 + 1 := by
  unfold unsignedScaled
  split_ifs with h
  · rw [h]
    have : (0 : ℝ) ≤ ((n % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52 := by positivity
    simp only [Nat.zero_sub, pow_zero]
    linarith
  · have hle : (2 : ℝ) ^ 52 * 2 ^ (n / 2 ^ 52 - 1) ≤
        (((2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1) : ℕ) : ℝ) := by
      push_cast
      gcongr
      linarith [show (0 : ℝ) ≤ ((n % 2 ^ 52 : ℕ) : ℝ) from by positivity]
    have : (2 : ℝ) ^ (n / 2 ^ 52 - 1) ≤
        (((2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1) : ℕ) : ℝ) / 2 ^ 52 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem gap_le_value {m n : ℕ} (hm : m ≤ n) :
    (2 : ℝ) ^ (m / 2 ^ 52 - 1) / 2 ^ 1074 ≤
      (unsignedScaled n : ℝ) / 2 ^ 1074 / 2 ^ 52 + 1 / 2 ^ 1074 := by
  have h1 : (2 : ℝ) ^ (m / 2 ^ 52 - 1) ≤ 2 ^ (n / 2 ^ 52 - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (Nat.div_le_div_right hm) 1)
  calc (2 : ℝ) ^ (m / 2 ^ 52 - 1) / 2 ^ 1074
      ≤ ((unsignedScaled n : ℝ) / 2 ^ 52 + 1) / 2 ^ 1074 := by
        gcongr
        exact h1.trans (exp_spacing_le n)
    _ = _ := by ring

/-- The word above a finite word lies within `|w| 2^-52 + 2^-1074` of it. -/
theorem nextUp_dist {w : UInt64} (hw : Finite w) :
    |value (nextUp w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  have hb := finite_word_bound w hw
  have hn := w.toNat_lt
  rw [abs_of_pos (sub_pos.mpr (nextUp_lt w hw))]
  by_cases hz : w = 0x8000000000000000
  · subst hz
    rw [zero_endpoints.2.1, unsigned_word_value 1 (by decide),
      negative_word_value 0x8000000000000000 (by decide),
      show unsignedScaled ((0x8000000000000000 : UInt64).toNat - 2 ^ 63) = 0 by decide +kernel,
      show unsignedScaled (1 : UInt64).toNat = 1 by decide +kernel]
    simp
  by_cases hs : w.toNat < 2 ^ 63
  · rw [nextUp_nonnegative_eq w hs, positive_successor_gap w (by omega),
      unsigned_word_value w hs, abs_of_nonneg (by positivity)]
    exact gap_le_value le_rfl
  · have hne : w.toNat ≠ 2 ^ 63 := fun he => hz (UInt64.toNat_inj.mp he)
    have hw' : ¬w < 0x8000000000000000 := fun h => hs (UInt64.lt_iff_toNat_lt.mp h)
    have hup : nextUp w = w - 1 := by simp only [nextUp, hz, ite_false, hw']
    rw [hup, negative_successor_gap w (by omega),
      negative_word_value w (by omega), neg_div, abs_neg,
      abs_of_nonneg (by positivity)]
    exact gap_le_value (by omega)

/-- The word below a finite word lies within `|w| 2^-52 + 2^-1074` of it. -/
theorem nextDown_dist {w : UInt64} (hw : Finite w) :
    |value (nextDown w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  have hb := finite_word_bound w hw
  have hn := w.toNat_lt
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (nextDown_lt w hw))]
  by_cases hz : w = 0
  · subst hz
    rw [zero_endpoints.2.2.1, unsigned_word_value 0 (by decide),
      negative_word_value 0x8000000000000001 (by decide),
      show unsignedScaled ((0 : UInt64).toNat) = 0 by decide +kernel,
      show unsignedScaled ((0x8000000000000001 : UInt64).toNat - 2 ^ 63) = 1 by decide +kernel]
    norm_num
  by_cases hs : w.toNat < 2 ^ 63
  · have hpos : 0 < w.toNat := by
      rcases Nat.eq_zero_or_pos w.toNat with h | h
      · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hz
      · exact h
    have hlt : w < 0x8000000000000000 := UInt64.lt_iff_toNat_lt.mpr hs
    have hdown : nextDown w = w - 1 := by simp only [nextDown, hz, ite_false, hlt, ite_true]
    rw [hdown, positive_predecessor_gap w ⟨hpos, hs⟩,
      unsigned_word_value w hs, abs_of_nonneg (by positivity)]
    exact gap_le_value (by omega)
  · have hw' : ¬w < 0x8000000000000000 := fun h => hs (UInt64.lt_iff_toNat_lt.mp h)
    have hdown : nextDown w = w + 1 := by simp only [nextDown, hz, ite_false, hw']
    rw [hdown, negative_predecessor_gap w ⟨by omega, by omega⟩,
      negative_word_value w (by omega), neg_div, abs_neg,
      abs_of_nonneg (by positivity)]
    exact gap_le_value le_rfl

theorem finite_of_abs (w : UInt64) (h : w.toNat % 2 ^ 63 < 0x7FF0000000000000) : Finite w := by
  rw [← finiteBits_iff]
  simp only [finiteBits, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, absBits_toNat]
  exact h

/-- Both neighbors of a finite word below `2^900` in magnitude are finite. -/
theorem neighbors_finite {w : UInt64} (hw : Finite w) (h : |value w| < 2 ^ 900) :
    Finite (nextUp w) ∧ Finite (nextDown w) := by
  have he := F64Exact.exponent_le_of_value w h
  have hn := w.toNat_lt
  have he' : w.toNat / 2 ^ 52 % 2 ^ 11 ≤ 2040 := he
  have hw2 : w.toNat % 2 ^ 63 < 2041 * 2 ^ 52 := by omega
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  refine ⟨finite_of_abs _ ?_, finite_of_abs _ ?_⟩
  · unfold nextUp
    split_ifs with h1 h2
    · decide
    · rw [UInt64.toNat_add]
      have : w.toNat < 2 ^ 63 := UInt64.lt_iff_toNat_lt.mp h2
      simp only [UInt64.toNat_one]
      omega
    · have hne : w.toNat ≠ 2 ^ 63 := fun he => h1 (UInt64.toNat_inj.mp he)
      have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_pred_nat w (by omega)]
      omega
  · unfold nextDown
    split_ifs with h1 h2
    · decide
    · have hp : 0 < w.toNat := by
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) h1
        · exact h
      have : w.toNat < 2 ^ 63 := by
        have := UInt64.lt_iff_toNat_lt.mp h2; rw [h63] at this; exact this
      rw [word_pred_nat w hp]
      omega
    · have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_succ_nat w (by omega)]
      omega

/-- An outward step from a finite word of magnitude at most `A < 2^900` is finite and at most
`A (1 + 2^-52) + 2^-1074` in magnitude. -/
theorem neighbor_bound (up : Bool) {w : UInt64} {A : ℝ} (hw : Finite w) (hA : |value w| ≤ A)
    (h : A < 2 ^ 900) :
    Finite (F64Outward.neighbor up w) ∧
      |value (F64Outward.neighbor up w)| ≤ A * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
  obtain ⟨fu, fd⟩ := neighbors_finite hw (hA.trans_lt h)
  have key : ∀ z : UInt64, |value z - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 →
      |value z| ≤ A * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
    intro z hz
    have := abs_sub_abs_le_abs_sub (value z) (value w)
    have : |value w| / 2 ^ 52 ≤ A / 2 ^ 52 := by gcongr
    nlinarith
  cases up
  · exact ⟨fd, key _ (nextDown_dist hw)⟩
  · exact ⟨fu, key _ (nextUp_dist hw)⟩

/-! ### Bounded intervals -/

/-- `I` is accepted, and its ends are finite and at most `B` in magnitude. -/
def Bounded (I : Interval) (B : ℝ) : Prop :=
  I.status = 0 ∧ Finite I.lo.toBits ∧ Finite I.hi.toBits ∧ |value I.lo.toBits| ≤ B ∧
    |value I.hi.toBits| ≤ B

theorem Bounded.mono {I : Interval} {B B' : ℝ} (h : Bounded I B) (hB : B ≤ B') : Bounded I B' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hB, h.2.2.2.2.trans hB⟩

theorem point_bounded {f : Float} (hf : Finite f.toBits) : Bounded (point f) |value f.toBits| := by
  rw [point_eq_of hf]
  exact ⟨rfl, hf, hf, le_rfl, le_rfl⟩

theorem abs_min4 {a b c d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |min (min a b) (min c d)| ≤ M := by
  rw [abs_le] at *
  constructor
  · exact le_min (le_min ha.1 hb.1) (le_min hc.1 hd.1)
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans ha.2)

theorem abs_max4 {a b c d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |max (max a b) (max c d)| ≤ M := by
  rw [abs_le] at *
  constructor
  · exact (ha.1.trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact max_le (max_le ha.2 hb.2) (max_le hc.2 hd.2)

/-- The product of two bounded intervals is accepted and bounded when the rounded corner products
stay below `2^900`. -/
theorem mul_bounded {X R : Interval} {W B : ℝ} (hX : Bounded X W) (hR : Bounded R B)
    (h : (1 + u) * (W * B) + η < 2 ^ 900) :
    Bounded (mul X R) (((1 + u) * (W * B) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
  obtain ⟨sX, fXl, fXh, bXl, bXh⟩ := hX
  obtain ⟨sR, fRl, fRh, bRl, bRh⟩ := hR
  have hu := u_nonneg
  have hη := η_nonneg
  have hW : 0 ≤ W := (abs_nonneg _).trans bXl
  have hB : 0 ≤ B := (abs_nonneg _).trans bRl
  have corner : ∀ p q : Float, Finite p.toBits → Finite q.toBits → |value p.toBits| ≤ W →
      |value q.toBits| ≤ B →
      Finite (Wasm.IEEE64.mul p.toBits q.toBits) ∧
        (∀ up, Finite (F64Outward.neighbor up (Wasm.IEEE64.mul p.toBits q.toBits)) ∧
          |value (F64Outward.neighbor up (Wasm.IEEE64.mul p.toBits q.toBits))| ≤
            ((1 + u) * (W * B) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
    intro p q fp fq bp bq
    have hpq : |value p.toBits * value q.toBits| ≤ W * B := by
      rw [abs_mul]; exact mul_le_mul bp bq (abs_nonneg _) hW
    have hT : |value p.toBits * value q.toBits| < 2 ^ 1024 - 2 ^ 970 := by
      have : (1 + u) * (W * B) ≥ W * B := by nlinarith [mul_nonneg hW hB]
      linarith [show (2 : ℝ) ^ 900 < 2 ^ 1024 - 2 ^ 970 by norm_num]
    obtain ⟨fm, em⟩ := F64TopMul.mul_real_top _ _ fp fq hT
    have hm : |value (Wasm.IEEE64.mul p.toBits q.toBits)| ≤ (1 + u) * (W * B) + η := by
      have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.mul p.toBits q.toBits))
        (value p.toBits * value q.toBits)
      have := mul_le_mul_of_nonneg_left hpq hu
      simp only [u, η] at *
      linarith
    exact ⟨fm, fun up => neighbor_bound up fm hm h⟩
  have c1 := corner X.lo R.lo fXl fRl bXl bRl
  have c2 := corner X.lo R.hi fXl fRh bXl bRh
  have c3 := corner X.hi R.lo fXh fRl bXh bRl
  have c4 := corner X.hi R.hi fXh fRh bXh bRh
  have hs : (mul X R).status = 0 := by
    rw [mul_status]
    refine ⟨sX, sR, fXl, fXh, fRl, fRh, ?_⟩
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    exact ⟨⟨⟨c1.1, (c1.2 false).1, (c1.2 true).1⟩, ⟨c2.1, (c2.2 false).1, (c2.2 true).1⟩⟩,
      ⟨⟨c3.1, (c3.2 false).1, (c3.2 true).1⟩, ⟨c4.1, (c4.2 false).1, (c4.2 true).1⟩⟩⟩
  obtain ⟨-, hl, hh⟩ := (join_status _ _ _).mp hs
  obtain ⟨el, eh⟩ := join_fields hs
  obtain ⟨fl, vl, -⟩ := mulEnd_lower hl
  obtain ⟨fh, vh, -⟩ := mulEnd_upper hh
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [show (mul X R).lo = (mulEnd false X R).value from el]; exact fl
  · rw [show (mul X R).hi = (mulEnd true X R).value from eh]; exact fh
  · rw [show (mul X R).lo = (mulEnd false X R).value from el, vl]
    exact abs_min4 (c1.2 false).2 (c2.2 false).2 (c3.2 false).2 (c4.2 false).2
  · rw [show (mul X R).hi = (mulEnd true X R).value from eh, vh]
    exact abs_max4 (c1.2 true).2 (c2.2 true).2 (c3.2 true).2 (c4.2 true).2

/-- The rounded sum or difference of two values at most `A` and `B` in magnitude, moved one step
outward, is finite and bounded when `(1 + u) (A + B) < 2^900`. -/
theorem out_sum_bound (up : Bool) {w : UInt64} {s A B : ℝ} (hs : |s| ≤ A + B) (hw : Finite w) (hr : |value w - s| ≤ u * |s|)
    (h : (1 + u) * (A + B) < 2 ^ 900) :
    Finite (F64Outward.neighbor up w) ∧
      |value (F64Outward.neighbor up w)| ≤ (1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
  have hu := u_nonneg
  have hwv : |value w| ≤ (1 + u) * (A + B) := by
    have := abs_sub_abs_le_abs_sub (value w) s
    have := mul_le_mul_of_nonneg_left hs hu
    nlinarith
  exact neighbor_bound up hw hwv h

/-- The sum of two bounded intervals is accepted and bounded when `(1 + u) (A + B) < 2^900`. -/
theorem add_bounded {P Q : Interval} {A B : ℝ} (hP : Bounded P A) (hQ : Bounded Q B)
    (h : (1 + u) * (A + B) < 2 ^ 900) :
    Bounded (add P Q) ((1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
  obtain ⟨sP, fPl, fPh, bPl, bPh⟩ := hP
  obtain ⟨sQ, fQl, fQh, bQl, bQh⟩ := hQ
  have hA0 : 0 ≤ A := (abs_nonneg _).trans bPl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans bQl
  have hu := u_nonneg
  have hT : (1 + u) * (A + B) < 2 ^ 1024 - 2 ^ 970 :=
    h.trans (by norm_num)
  have sum : ∀ p q : Float, Finite p.toBits → Finite q.toBits → |value p.toBits| ≤ A →
      |value q.toBits| ≤ B →
      Finite (Wasm.IEEE64.add p.toBits q.toBits) ∧
        ∀ up, Finite (F64Outward.neighbor up (Wasm.IEEE64.add p.toBits q.toBits)) ∧
          |value (F64Outward.neighbor up (Wasm.IEEE64.add p.toBits q.toBits))| ≤
            (1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
    intro p q fp fq bp bq
    have hs : |value p.toBits + value q.toBits| ≤ A + B := (abs_add_le _ _).trans (add_le_add bp bq)
    have hs' : |value p.toBits + value q.toBits| < 2 ^ 1024 - 2 ^ 970 := by nlinarith
    obtain ⟨fw, ew⟩ := F64TopPack.add_real_relative_top _ _ fp fq hs'
    exact ⟨fw, fun up => out_sum_bound up hs fw ew h⟩
  have cl := sum P.lo Q.lo fPl fQl bPl bQl
  have ch := sum P.hi Q.hi fPh fQh bPh bQh
  obtain ⟨hst, hv⟩ := join_endpoints (ok := P.status == 0 && Q.status == 0)
    (outAdd_outward false P.lo Q.lo).lower.1 (outAdd_outward true P.hi Q.hi).upper.1
  have hs : (add P Q).status = 0 := by
    show (join _ _ _).status = 0
    rw [hst]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨sP, sQ⟩, ⟨⟨fPl, fQl⟩, cl.1, (cl.2 false).1⟩, ⟨fPh, fQh⟩, ch.1, (ch.2 true).1⟩
  obtain ⟨el, eh⟩ := hv hs
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · show Finite (join _ _ _).lo.toBits
    rw [el]; exact (cl.2 false).1
  · show Finite (join _ _ _).hi.toBits
    rw [eh]; exact (ch.2 true).1
  · show |value (join _ _ _).lo.toBits| ≤ _
    rw [el]; exact (cl.2 false).2
  · show |value (join _ _ _).hi.toBits| ≤ _
    rw [eh]; exact (ch.2 true).2

/-- The difference of two bounded intervals is accepted and bounded when
`(1 + u) (A + B) < 2^900`. -/
theorem sub_bounded {P Q : Interval} {A B : ℝ} (hP : Bounded P A) (hQ : Bounded Q B)
    (h : (1 + u) * (A + B) < 2 ^ 900) :
    Bounded (sub P Q) ((1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
  obtain ⟨sP, fPl, fPh, bPl, bPh⟩ := hP
  obtain ⟨sQ, fQl, fQh, bQl, bQh⟩ := hQ
  have hA0 : 0 ≤ A := (abs_nonneg _).trans bPl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans bQl
  have hu := u_nonneg
  have dif : ∀ p q : Float, Finite p.toBits → Finite q.toBits → |value p.toBits| ≤ A →
      |value q.toBits| ≤ B →
      Finite (Wasm.IEEE64.sub p.toBits q.toBits) ∧
        ∀ up, Finite (F64Outward.neighbor up (Wasm.IEEE64.sub p.toBits q.toBits)) ∧
          |value (F64Outward.neighbor up (Wasm.IEEE64.sub p.toBits q.toBits))| ≤
            (1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
    intro p q fp fq bp bq
    have hs : |value p.toBits - value q.toBits| ≤ A + B := (abs_sub _ _).trans (add_le_add bp bq)
    have hs' : |value p.toBits - value q.toBits| < 2 ^ 1024 - 2 ^ 970 := by
      have : (1 + u) * (A + B) ≥ A + B := by nlinarith
      linarith [show (2 : ℝ) ^ 900 < 2 ^ 1024 - 2 ^ 970 by norm_num]
    obtain ⟨fw, ew⟩ := F64TopPack.sub_real_relative_top _ _ fp fq hs'
    exact ⟨fw, fun up => out_sum_bound up hs fw ew h⟩
  have cl := dif P.lo Q.hi fPl fQh bPl bQh
  have ch := dif P.hi Q.lo fPh fQl bPh bQl
  obtain ⟨hst, hv⟩ := join_endpoints (ok := P.status == 0 && Q.status == 0)
    (outSub_outward false P.lo Q.hi).lower.1 (outSub_outward true P.hi Q.lo).upper.1
  have hs : (sub P Q).status = 0 := by
    show (join _ _ _).status = 0
    rw [hst]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨sP, sQ⟩, ⟨⟨fPl, fQh⟩, cl.1, (cl.2 false).1⟩, ⟨fPh, fQl⟩, ch.1, (ch.2 true).1⟩
  obtain ⟨el, eh⟩ := hv hs
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · show Finite (join _ _ _).lo.toBits
    rw [el]; exact (cl.2 false).1
  · show Finite (join _ _ _).hi.toBits
    rw [eh]; exact (ch.2 true).1
  · show |value (join _ _ _).lo.toBits| ≤ _
    rw [el]; exact (cl.2 false).2
  · show |value (join _ _ _).hi.toBits| ≤ _
    rw [eh]; exact (ch.2 true).2

/-! ### The recurrences -/

/-- The growth of a bound in one outward-rounded operation, `(1 + 2^-53) (1 + 2^-52)`. -/
noncomputable def rho : ℝ := (1 + u) * (1 + 1 / 2 ^ 52)

theorem one_le_rho : 1 ≤ rho := by
  unfold rho; have := u_nonneg; nlinarith

theorem one_add_u_le_rho : 1 + u ≤ rho := by
  unfold rho; have := u_nonneg; nlinarith

theorem rho_le : rho ≤ 1 + 1 / 2 ^ 51 := by
  unfold rho; rw [u_eq]; norm_num

theorem mulB_le {W B : ℝ} (h : 0 ≤ W * B) :
    ((1 + u) * (W * B) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 ≤ rho * (W * B) + 1 / 2 ^ 1073 := by
  unfold rho; rw [η_eq]; nlinarith

/-- The raised magnitudes of the coefficients, `|aᵢ| + 2^-1072`. -/
noncomputable def raised (a : Array Float) (i : ℕ) : ℝ := |coeffs a i| + 1 / 2 ^ 1072

theorem raised_pos (a : Array Float) (i : ℕ) : 1 / 2 ^ 1072 ≤ raised a i := by
  unfold raised; have := abs_nonneg (coeffs a i); linarith

theorem hseq_raised_ge (a : Array Float) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    1 / 2 ^ 1072 ≤ hseq (raised a) n W k := by
  unfold hseq
  rw [Finset.sum_range_succ']
  have h0 : 0 ≤ ∑ j ∈ Finset.range k, raised a (n - k + (j + 1)) * W ^ (j + 1) :=
    Finset.sum_nonneg fun j _ => mul_nonneg ((raised_pos a _).trans' (by positivity)) (by positivity)
  simp only [pow_zero, mul_one, add_zero]
  linarith [raised_pos a (n - k)]

theorem hseq_raised_nonneg (a : Array Float) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    0 ≤ hseq (raised a) n W k :=
  (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1072).trans (hseq_raised_ge a n hW k)

theorem dseq_raised_nonneg (a : Array Float) (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    0 ≤ dseq (raised a) n W k :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg j) ((raised_pos a _).trans' (by positivity)))
      (by positivity)

/-- The states of `hornerI` stay accepted with ends at most `ρ^(2k) Σ_{j ≤ k} a'(n - k + j) W^j`
while that bound stays below `2^899`. -/
theorem hIstate_bounded (a : Array Float) (X : Interval) {n : ℕ} {W : ℝ} (hX : Bounded X W)
    (ha : ∀ i ≤ n, Finite a[i]!.toBits)
    (hT : ∀ k ≤ n, rho ^ (2 * k) * hseq (raised a) n W k ≤ 2 ^ 899) (k : ℕ) (hk : k ≤ n) :
    Bounded (hIstate a X n k) (rho ^ (2 * k) * hseq (raised a) n W k) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρu := one_add_u_le_rho
  have hρρ : rho ≤ rho ^ 2 := le_self_pow₀ hρ (by norm_num)
  have hc : (0 : ℝ) ≤ 1 / 2 ^ 1072 := by positivity
  induction k with
  | zero =>
    rw [hseq_zero, pow_zero, one_mul]
    refine (point_bounded (ha n le_rfl)).mono ?_
    unfold raised coeffs; linarith
  | succ k ih =>
    have ih := ih (by omega)
    have hsucc := hseq_succ (raised a) n W (show k < n by omega)
    have hTk := hT (k + 1) hk
    rw [hsucc] at hTk ⊢
    have hh0 := hseq_raised_nonneg a n hW k
    obtain ⟨h, hh⟩ : ∃ h, h = hseq (raised a) n W k := ⟨_, rfl⟩
    rw [← hh] at ih hTk hh0 ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = |coeffs a (n - 1 - k)| := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := hm ▸ abs_nonneg _
    have hraise : raised a (n - 1 - k) = m + 1 / 2 ^ 1072 := by rw [hm]; try rfl
    rw [hraise] at hTk ⊢
    obtain ⟨P, hPdef⟩ : ∃ P, P = rho ^ (2 * k) := ⟨_, rfl⟩
    have hP2 : rho ^ (2 * (k + 1)) = rho ^ 2 * P := by rw [hPdef, ← pow_add]; ring_nf
    rw [← hPdef] at ih
    rw [hP2] at hTk ⊢
    have hPk : 1 ≤ P := hPdef ▸ one_le_pow₀ hρ
    have hX1 : 0 ≤ W * (P * h) := by positivity
    have key : W * (P * h) + m + 1 / 2 ^ 1072 ≤ P * (W * h + (m + 1 / 2 ^ 1072)) := by
      have : m + 1 / 2 ^ 1072 ≤ P * (m + 1 / 2 ^ 1072) := le_mul_of_one_le_left (by positivity) hPk
      linarith
    have key2 : rho ^ 2 * (W * (P * h) + m + 1 / 2 ^ 1072) ≤
        rho ^ 2 * (P * (W * h + (m + 1 / 2 ^ 1072))) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have a1 := mul_le_mul_of_nonneg_right hρu hX1
    have a2 := mul_le_mul_of_nonneg_right hρρ hX1
    have hM := mul_bounded hX ih (by rw [η_eq]; nlinarith)
    have hM' := hM.mono (mulB_le hX1)
    have hpb := point_bounded (ha (n - 1 - k) (by omega))
    have hpm : |value a[n - 1 - k]!.toBits| = m := by rw [hm]; try rfl
    rw [hpm] at hpb
    have b1 := mul_le_mul_of_nonneg_right hρρ hm0
    have b2 := mul_le_mul_of_nonneg_right hρρ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1073)
    have b3 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) ≤
        rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) :=
      mul_le_mul_of_nonneg_right hρu (by positivity)
    have hA := add_bounded hM' hpb (by nlinarith)
    simp only [hIstate]
    refine hA.mono ?_
    have e2 : (1 + u) * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 = rho * (rho * (W * (P * h)) + 1 / 2 ^ 1073 + m) + 1 / 2 ^ 1074 := by
      unfold rho; ring
    rw [e2]
    have b4 : rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ rho ^ 2 * (1 / 2 ^ 1072) := by nlinarith
    nlinarith

/-- The derivative states of `hornerDerivI` stay accepted with ends at most
`2 ρ^(2k) dseq a' n W k` while that bound stays below `2^898`. -/
theorem pIstate_bounded (a : Array Float) (X : Interval) {n : ℕ} {W : ℝ} (hX : Bounded X W)
    (ha : ∀ i ≤ n, Finite a[i]!.toBits)
    (hT : ∀ k ≤ n, rho ^ (2 * k) * hseq (raised a) n W k ≤ 2 ^ 899)
    (hD : ∀ k ≤ n, 2 * rho ^ (2 * k) * dseq (raised a) n W k ≤ 2 ^ 898) (k : ℕ) (hk : k ≤ n) :
    Bounded (pIstate a X n k).2 (2 * rho ^ (2 * k) * dseq (raised a) n W k) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hu := u_nonneg
  have hρ := one_le_rho
  have hρu := one_add_u_le_rho
  have hρρ : rho ≤ rho ^ 2 := le_self_pow₀ hρ (by norm_num)
  induction k with
  | zero =>
    rw [dseq_zero, mul_zero]
    have hb := point_bounded (f := 0.0) (by
      rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide)
    have hv : value (0.0 : Float).toBits = 0 := v_zero
    rw [hv, abs_zero] at hb
    exact hb
  | succ k ih =>
    have ih := ih (by omega)
    have hPk := hIstate_bounded a X hX ha hT k (by omega)
    rw [← pIstate_fst] at hPk
    have hsucc := dseq_succ (raised a) n W (show k < n by omega)
    have hDk := hD (k + 1) hk
    rw [hsucc] at hDk ⊢
    have hd0 := dseq_raised_nonneg a n hW k
    have hh1 := hseq_raised_ge a n hW k
    obtain ⟨d, hd⟩ : ∃ d, d = dseq (raised a) n W k := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h, h = hseq (raised a) n W k := ⟨_, rfl⟩
    rw [← hd, ← hh] at hDk ⊢
    rw [← hd] at ih hd0
    rw [← hh] at hPk hh1
    obtain ⟨P, hPdef⟩ : ∃ P, P = rho ^ (2 * k) := ⟨_, rfl⟩
    have hP2 : rho ^ (2 * (k + 1)) = rho ^ 2 * P := by rw [hPdef, ← pow_add]; ring_nf
    rw [← hPdef] at ih hPk
    rw [hP2] at hDk ⊢
    have hPk1 : 1 ≤ P := hPdef ▸ one_le_pow₀ hρ
    have hX1 : 0 ≤ W * (2 * P * d) := by positivity
    have hY : 1 / 2 ^ 1072 ≤ P * h := by nlinarith
    have a1 := mul_le_mul_of_nonneg_right hρu hX1
    have a2 := mul_le_mul_of_nonneg_right hρρ hX1
    have hWd : 0 ≤ P * (W * d) := by positivity
    have hX1le : W * (2 * P * d) ≤ 2 * (rho ^ 2 * P) * (W * d + h) := by
      have : W * (2 * P * d) = 2 * (P * (W * d)) := by ring
      rw [this]
      have c1 := mul_le_mul_of_nonneg_right hρρ hWd
      have c2 : rho * (P * (W * d)) ≥ P * (W * d) := le_mul_of_one_le_left hWd hρ
      have c3 : 0 ≤ rho ^ 2 * P * h := by positivity
      nlinarith
    have hM := mul_bounded hX ih (by rw [η_eq]; nlinarith)
    have hM' := hM.mono (mulB_le hX1)
    have b1 := mul_le_mul_of_nonneg_right hρρ (by positivity : (0 : ℝ) ≤ P * h)
    have b2 : rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074 ≤ rho * (P * h) := by nlinarith
    have b3 : (1 + u) * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) ≤
        rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) :=
      mul_le_mul_of_nonneg_right hρu (by positivity)
    have key : rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 ≤
        2 * (rho ^ 2 * P) * (W * d + h) := by
      have e : rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 =
          rho ^ 2 * (2 * (P * (W * d))) + rho * (P * h) +
            (rho * (1 / 2 ^ 1073) + 1 / 2 ^ 1074) := by ring
      rw [e]
      nlinarith
    have hA := add_bounded hM' hPk (by nlinarith)
    simp only [pIstate]
    refine hA.mono ?_
    have e2 : (1 + u) * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 = rho * (rho * (W * (2 * P * d)) + 1 / 2 ^ 1073 + P * h) + 1 / 2 ^ 1074 := by
      unfold rho; ring
    rw [e2]
    exact key

theorem hseq_raised_le (a : Array Float) (h0 : 0 < a.size) {W : ℝ} (hW : 0 ≤ W) {k : ℕ}
    (hk : k ≤ a.size - 1) :
    hseq (raised a) (a.size - 1) W k ≤ raisedSum a (max 1 W) := by
  have e : hseq (raised a) (a.size - 1) W k =
      hseq (fun i => |raised a i|) (a.size - 1) |W| k := by
    unfold hseq
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [abs_of_nonneg ((raised_pos a _).trans' (by positivity)), abs_of_nonneg hW]
  rw [e]
  refine (hseq_le_wsum (raised a) (a.size - 1) W hk).trans (le_of_eq ?_)
  rw [Nat.sub_add_cancel h0, abs_of_nonneg hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg ((raised_pos a _).trans' (by positivity))]
  rfl

theorem dseq_raised_le (a : Array Float) (h0 : 0 < a.size) {W : ℝ} (hW : 0 ≤ W) {k : ℕ}
    (hk : k ≤ a.size - 1) :
    dseq (raised a) (a.size - 1) W k ≤ raisedDerivSum a (max 1 W) := by
  have e : dseq (raised a) (a.size - 1) W k =
      dseq (fun i => |raised a i|) (a.size - 1) |W| k := by
    unfold dseq
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [abs_of_nonneg ((raised_pos a _).trans' (by positivity)), abs_of_nonneg hW]
  rw [e]
  refine (dseq_le_wsum (raised a) (a.size - 1) W hk).trans ?_
  rw [Nat.sub_add_cancel h0, abs_of_nonneg hW]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_of_nonneg ((raised_pos a _).trans' (by positivity))]
  have : 0 ≤ raised a i * max 1 W ^ i := mul_nonneg ((raised_pos a _).trans' (by positivity))
    (by positivity)
  show (i : ℝ) * raised a i * max 1 W ^ i ≤ ((i : ℝ) + 1) * raised a i * max 1 W ^ i
  nlinarith

theorem raisedSum_le (a : Array Float) {w : ℝ} (hw : 1 ≤ w) :
    raisedSum a w ≤ raisedDerivSum a w :=
  Finset.sum_le_sum fun i _ => by
    have : 0 ≤ (|value a[i]!.toBits| + 1 / 2 ^ 1072) * w ^ i := by positivity
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith

theorem rho_pow_le (n : ℕ) : rho ^ n ≤ (1 + 1 / 2 ^ 51) ^ n :=
  pow_le_pow_left₀ (by linarith [one_le_rho]) rho_le n

/-- **Acceptance of `hornerI`.**  For an accepted `X` with finite ends, finite coefficients, and
`(1 + 2^-51)^(2n) Σᵢ (|aᵢ| + 2^-1072) w^i ≤ 2^899`, where `w = max(1, |X.lo|, |X.hi|)`,
`hornerI a X` is accepted. -/
theorem hornerI_accepts (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (hX : X.status = 0) (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (ha : ∀ w ∈ a, Finite w.toBits)
    (hT : (1 + 1 / 2 ^ 51) ^ (2 * degree a) *
      raisedSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|)) ≤ 2 ^ 899) :
    (hornerI a X).status = 0 := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
    simp only [hornerI, hX', hz, beq_self_eq_true, ite_true]
    exact (point_bounded (f := 0.0) (by
      rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide)).1
  set W := max |value X.lo.toBits| |value X.hi.toBits|
  have hW : 0 ≤ W := (abs_nonneg _).trans (le_max_left _ _)
  have hXb : Bounded X W := ⟨hX, hlo, hhi, le_max_left _ _, le_max_right _ _⟩
  have hget : ∀ i ≤ a.size - 1, Finite a[i]!.toBits := fun i hi => by
    rw [getElem!_pos a i (by omega)]; exact ha _ (Array.getElem_mem (by omega))
  rw [hornerI_eq a X hX h0 hs]
  refine (hIstate_bounded a X hXb hget (fun k hk => ?_) _ le_rfl).1
  have h1 := hseq_raised_le a h0 hW hk
  have h2 : rho ^ (2 * k) ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree a) :=
    (pow_le_pow_right₀ one_le_rho (by unfold degree; omega)).trans (rho_pow_le _)
  have h3 := hseq_raised_nonneg a (a.size - 1) hW k
  have h4 : 0 ≤ raisedSum a (max 1 W) := le_trans h3 h1
  calc rho ^ (2 * k) * hseq (raised a) (a.size - 1) W k
      ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedSum a (max 1 W) :=
        mul_le_mul h2 h1 h3 (by positivity)
    _ ≤ 2 ^ 899 := hT

theorem rho_bounds (k : ℕ) (n : ℕ) (hk : k ≤ n) :
    rho ^ (2 * k) ≤ (1 + 1 / 2 ^ 51) ^ (2 * n) :=
  (pow_le_pow_right₀ one_le_rho (by omega)).trans (rho_pow_le _)

/-- The value and derivative states of `hornerDerivI` are bounded for an accepted `X` with finite
ends, finite coefficients, and `2 (1 + 2^-51)^(2n) Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i ≤ 2^898`. -/
theorem pIstate_final (a : Array Float) (X : Interval) (h0 : 0 < a.size) {W : ℝ}
    (hX : Bounded X W) (ha : ∀ w ∈ a, Finite w.toBits)
    (hT : 2 * (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W) ≤ 2 ^ 898) :
    Bounded (pIstate a X (a.size - 1) (a.size - 1)).1
        ((1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W)) ∧
      Bounded (pIstate a X (a.size - 1) (a.size - 1)).2
        (2 * (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hget : ∀ i ≤ a.size - 1, Finite a[i]!.toBits := fun i hi => by
    rw [getElem!_pos a i (by omega)]; exact ha _ (Array.getElem_mem (by omega))
  have hR0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree a) := by positivity
  have hS := raisedSum_le a (le_max_left 1 W)
  have hH : ∀ k ≤ a.size - 1, rho ^ (2 * k) * hseq (raised a) (a.size - 1) W k ≤
      (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W) := fun k hk =>
    mul_le_mul (rho_bounds k _ (by unfold degree; omega))
      ((hseq_raised_le a h0 hW hk).trans hS) (hseq_raised_nonneg a _ hW k) hR0
  have hDk : ∀ k ≤ a.size - 1, 2 * rho ^ (2 * k) * dseq (raised a) (a.size - 1) W k ≤
      2 * (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W) := fun k hk => by
    have := mul_le_mul (rho_bounds k _ (by unfold degree; omega)) (dseq_raised_le a h0 hW hk)
      (dseq_raised_nonneg a _ hW k) hR0
    linarith
  have hT1 : ∀ k ≤ a.size - 1, rho ^ (2 * k) * hseq (raised a) (a.size - 1) W k ≤ 2 ^ 899 :=
    fun k hk => by
      have := hH k hk
      have : 0 ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedDerivSum a (max 1 W) :=
        (mul_nonneg (pow_nonneg (zero_le_one.trans one_le_rho) _) (hseq_raised_nonneg a _ hW k)).trans this
      linarith
  refine ⟨?_, ?_⟩
  · rw [pIstate_fst]
    exact (hIstate_bounded a X hX hget hT1 _ le_rfl).mono (hH _ le_rfl)
  · exact (pIstate_bounded a X hX hget hT1 (fun k hk => (hDk k hk).trans hT) _ le_rfl).mono
      (hDk _ le_rfl)

/-- **Acceptance of `hornerDerivI`.**  For an accepted `X` with finite ends, finite coefficients,
and `2 (1 + 2^-51)^(2n) Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i ≤ 2^898`, where
`w = max(1, |X.lo|, |X.hi|)`, both intervals of `hornerDerivI a X` are accepted. -/
theorem hornerDerivI_accepts (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (hX : X.status = 0) (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (ha : ∀ w ∈ a, Finite w.toBits)
    (hT : 2 * (1 + 1 / 2 ^ 51) ^ (2 * degree a) *
      raisedDerivSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|)) ≤ 2 ^ 898) :
    (hornerDerivI a X).1.status = 0 ∧ (hornerDerivI a X).2.status = 0 := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
    simp only [hornerDerivI, hX', hz, beq_self_eq_true, ite_true]
    have := (point_bounded (f := 0.0) (by
      rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide)).1
    exact ⟨this, this⟩
  have hXb : Bounded X (max |value X.lo.toBits| |value X.hi.toBits|) :=
    ⟨hX, hlo, hhi, le_max_left _ _, le_max_right _ _⟩
  rw [hornerDerivI_eq a X hX h0 hs]
  obtain ⟨h1, h2⟩ := pIstate_final a X h0 hXb ha hT
  exact ⟨h1.1, h2.1⟩

theorem half_value : Finite (0.5 : Float).toBits ∧ value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

/-- `center X` is finite and lies in `X` for finite ends `lo ≤ hi` below `2^1000`. -/
theorem center_bounded {X : Interval} (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (hle : value X.lo.toBits ≤ value X.hi.toBits)
    (hW : max |value X.lo.toBits| |value X.hi.toBits| ≤ 2 ^ 1000) :
    Finite (center X).toBits ∧ |value (center X).toBits| ≤
      max |value X.lo.toBits| |value X.hi.toBits| := by
  obtain ⟨fh, vh⟩ := half_value
  have hu := u_nonneg
  have hη := η_nonneg
  have hT : (2 : ℝ) ^ 1000 < 2 ^ 1023 := by norm_num
  have hl : |value X.lo.toBits| ≤ 2 ^ 1000 := (le_max_left _ _).trans hW
  have hh : |value X.hi.toBits| ≤ 2 ^ 1000 := (le_max_right _ _).trans hW
  have m1 : Finite (0.5 * X.lo).toBits := fmul_finite fh hlo (by
    simp only [v]; rw [vh, abs_mul]; norm_num; linarith)
  have m2 : Finite (0.5 * X.hi).toBits := fmul_finite fh hhi (by
    simp only [v]; rw [vh, abs_mul]; norm_num; linarith)
  have e1 := fmul_rel fh hlo m1
  have e2 := fmul_rel fh hhi m2
  simp only [v] at e1 e2
  rw [vh] at e1 e2
  have b1 : |value (0.5 * X.lo).toBits| ≤ 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (value (0.5 * X.lo).toBits) (1 / 2 * value X.lo.toBits)
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at this e1
    rw [η_eq] at e1
    rw [u_eq] at e1
    nlinarith
  have b2 : |value (0.5 * X.hi).toBits| ≤ 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (value (0.5 * X.hi).toBits) (1 / 2 * value X.hi.toBits)
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at this e2
    rw [η_eq] at e2
    rw [u_eq] at e2
    nlinarith
  have mf : Finite (0.5 * X.lo + 0.5 * X.hi).toBits := fadd_finite m1 m2 (by
    simp only [v]
    have := abs_add_le (value (0.5 * X.lo).toBits) (value (0.5 * X.hi).toBits)
    linarith [show (2 : ℝ) ^ 1000 + 2 ^ 1000 < 2 ^ 1024 - 2 ^ 970 by norm_num])
  have hc : Finite (center X).toBits := by
    unfold center
    generalize 0.5 * X.lo + 0.5 * X.hi = m at mf
    unfold fmin fmax
    by_cases h1 : X.lo ≤ m
    · simp only [h1, ite_true]
      by_cases h2 : m ≤ X.hi
      · simp only [h2, ite_true]; exact mf
      · simp only [h2, ite_false]; exact hhi
    · simp only [h1, ite_false]
      by_cases h2 : X.lo ≤ X.hi
      · simp only [h2, ite_true]; exact hlo
      · simp only [h2, ite_false]; exact hhi
  exact ⟨hc, by
    obtain ⟨c1, c2⟩ := center_mem hlo hhi hle hc
    rw [abs_le]
    constructor
    · have := neg_abs_le (value X.lo.toBits)
      have := le_max_left |value X.lo.toBits| |value X.hi.toBits|
      linarith
    · have := le_abs_self (value X.hi.toBits)
      have := le_max_right |value X.lo.toBits| |value X.hi.toBits|
      linarith⟩

/-- **Acceptance of the centered form.**  For an accepted `X` with finite ends `lo ≤ hi`, finite
coefficients, `w ≤ 2^890`, and `(1 + 2^-51)^(2n) w Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i ≤ 2^890`, where
`w = max(1, |X.lo|, |X.hi|)`, `centered a X` is accepted. -/
theorem centered_accepts (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (hX : X.status = 0) (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (hle : value X.lo.toBits ≤ value X.hi.toBits) (ha : ∀ w ∈ a, Finite w.toBits)
    (hw : max 1 (max |value X.lo.toBits| |value X.hi.toBits|) ≤ 2 ^ 890)
    (hT : (1 + 1 / 2 ^ 51) ^ (2 * degree a) *
      (max 1 (max |value X.lo.toBits| |value X.hi.toBits|) *
        raisedDerivSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|))) ≤ 2 ^ 890) :
    (centered a X).status = 0 := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = max |value X.lo.toBits| |value X.hi.toBits| := ⟨_, rfl⟩
  rw [← hWdef] at hw hT
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (1 + 1 / 2 ^ 51) ^ (2 * degree a) := ⟨_, rfl⟩
  rw [← hRdef] at hT
  obtain ⟨S2, hS2def⟩ : ∃ S2, S2 = raisedDerivSum a (max 1 W) := ⟨_, rfl⟩
  rw [← hS2def] at hT
  have hW0 : 0 ≤ W := hWdef ▸ (abs_nonneg _).trans (le_max_left _ _)
  have hw1 : 1 ≤ max 1 W := le_max_left _ _
  have hWw : W ≤ max 1 W := le_max_right _ _
  have hu := u_nonneg
  have hη := η_nonneg
  have hρ := one_le_rho
  have hρ2 : rho ≤ 2 := rho_le.trans (by norm_num)
  have hu2 : 1 + u ≤ 2 := by rw [u_eq]; norm_num
  have hXb : Bounded X W := hWdef ▸ ⟨hX, hlo, hhi, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨hcf, hcb⟩ := center_bounded hlo hhi hle (by rw [← hWdef]; linarith [show (2 : ℝ) ^ 890 ≤ 2 ^ 1000 by norm_num])
  rw [← hWdef] at hcb
  have hCb : Bounded (point (center X)) W := (point_bounded hcf).mono hcb
  have hR1 : 1 ≤ R := hRdef ▸ one_le_pow₀ (by norm_num)
  have hS2 : 0 ≤ S2 := hS2def ▸ Finset.sum_nonneg fun i _ => by positivity
  have hRS : R * S2 ≤ 2 ^ 890 := by
    have h1 : S2 ≤ max 1 W * S2 := le_mul_of_one_le_left hS2 hw1
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ R)
    linarith
  have hsubc : (1 + u) * (W + W) < 2 ^ 900 := by
    have := mul_le_mul hu2 (show W + W ≤ 2 * 2 ^ 890 by linarith) (by positivity) (by norm_num)
    linarith [show (2 : ℝ) * (2 * 2 ^ 890) < 2 ^ 900 by norm_num]
  have hS := sub_bounded hXb hCb hsubc
  obtain ⟨SB, hSBdef⟩ : ∃ SB, SB = (1 + u) * (W + W) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 :=
    ⟨_, rfl⟩
  rw [← hSBdef] at hS
  have hSB0 : 0 ≤ SB := hSBdef ▸ by positivity
  have hSB : SB ≤ 3 * max 1 W := by
    rw [hSBdef]
    have k1 : (1 + u) * (1 + 1 / 2 ^ 52) ≤ 1 + 1 / 2 ^ 51 := by rw [u_eq]; norm_num
    have k2 : (1 + u) * (W + W) * (1 + 1 / 2 ^ 52) ≤ (1 + 1 / 2 ^ 51) * (W + W) := by
      have : (1 + u) * (W + W) * (1 + 1 / 2 ^ 52) = (1 + u) * (1 + 1 / 2 ^ 52) * (W + W) := by
        ring
      rw [this]; exact mul_le_mul_of_nonneg_right k1 (by positivity)
    have k3 : (1 : ℝ) / 2 ^ 1074 ≤ max 1 W := le_trans (by norm_num) hw1
    nlinarith
  unfold centered
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
    have hC' : ((point (center X)).status == 0) = true := beq_iff_eq.mpr hCb.1
    simp only [hornerI, hornerDerivI, hX', hC', hz, beq_self_eq_true, ite_true]
    have hz0 : Bounded (point 0.0) 0 := by
      have hb := point_bounded (f := 0.0) (by
        rw [show (0.0 : Float).toBits = 0 from rfl]; unfold CodeLib.IEEE64.Finite; decide)
      have hv : value (0.0 : Float).toBits = 0 := v_zero
      rw [hv, abs_zero] at hb
      exact hb
    have hM := mul_bounded hz0 hS (by rw [zero_mul, mul_zero, zero_add, η_eq]; norm_num)
    refine (add_bounded hz0 hM ?_).1
    rw [zero_mul, mul_zero, zero_add, η_eq, u_eq]
    norm_num
  have hP := pIstate_final a (point (center X)) h0 hCb ha (by
    rw [← hRdef, ← hS2def]; linarith [show (2 : ℝ) * 2 ^ 890 ≤ 2 ^ 898 by norm_num])
  rw [pIstate_fst, ← hRdef, ← hS2def] at hP
  have hG : Bounded (hornerI a (point (center X))) (R * S2) := by
    rw [hornerI_eq a _ hCb.1 h0 hs]; exact hP.1
  have hD : Bounded (hornerDerivI a X).2 (2 * R * S2) := by
    rw [hornerDerivI_eq a X hX h0 hs]
    have := (pIstate_final a X h0 hXb ha (by
      rw [← hRdef, ← hS2def]; linarith [show (2 : ℝ) * 2 ^ 890 ≤ 2 ^ 898 by norm_num])).2
    rw [← hRdef, ← hS2def] at this
    exact this
  have hDS : 2 * R * S2 * SB ≤ 6 * (R * (max 1 W * S2)) := by
    have := mul_le_mul_of_nonneg_left hSB (by positivity : (0 : ℝ) ≤ 2 * R * S2)
    nlinarith
  have hmulc : (1 + u) * (2 * R * S2 * SB) + η < 2 ^ 900 := by
    have := mul_le_mul hu2 hDS (by positivity) (by norm_num)
    rw [η_eq]
    linarith [show (2 : ℝ) * (6 * 2 ^ 890) + 1 / 2 ^ 1075 < 2 ^ 900 by norm_num]
  have hM := mul_bounded hD hS hmulc
  have hMB := mulB_le (W := 2 * R * S2) (B := SB) (by positivity)
  refine (add_bounded hG (hM.mono hMB) ?_).1
  have h1 : rho * (2 * R * S2 * SB) ≤ 2 * (6 * (R * (max 1 W * S2))) :=
    mul_le_mul hρ2 hDS (by positivity) (by norm_num)
  have h2 : (1 + u) * (R * S2 + (rho * (2 * R * S2 * SB) + 1 / 2 ^ 1073)) ≤
      2 * (R * S2 + (rho * (2 * R * S2 * SB) + 1 / 2 ^ 1073)) :=
    mul_le_mul_of_nonneg_right hu2 (by positivity)
  linarith [show (2 : ℝ) * (2 ^ 890 + (2 * (6 * 2 ^ 890) + 1 / 2 ^ 1073)) < 2 ^ 900 by norm_num]

end Library.Numerics.Polynomial
