module

public import Demos.Scheme.Refinement.NumProofBase

@[expose] public section

/-! Part R5, the numeric layer: `numSim` proves `NumSim`, that `Numeric.compute` on the machine's
argument list of a numeric procedure gives the word of the reference's result or the status of
its fault.

`ops` treats each numeric procedure on a list of fixnums, and `numSim` adds the type predicates
and the lists with an argument that is no number, for which both sides report a wrong type before
any other check.  On fixnums the machine computes over `Int64`, and no sum, difference, product,
or quotient that it forms wraps around, so that each `toInt` is the operation on `Int`.  The sum
keeps a two-word accumulator (`sum_fold`), the product stops at a partial product whose magnitude
exceeds `2^60` and checks the range at its end (`mul_fold`), and `lcm` sets a flag of an
overflow, after which the least common multiple is 0 or at least `2^60` (`LcmInv`). -/

namespace Demos.Scheme.Refinement.NumProof

open Demos.Scheme.Machine
open Demos.Scheme.Refinement
open Demos.Scheme.Semantics (Val Fault applyNumeric numResult)
open Demos.Scheme.Semantics.Numeric (Op Result fixnum fixnumMin fixnumMax)

variable {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w n : UInt64}

/-! ## Type predicates and comparisons -/

/-- Reduces `Numeric.compute` on the code of a numeric procedure to the procedure's branch, given
the fact `Ints.all` that every argument is a number and the facts `hs` about the arguments. -/
syntax "reduce_compute" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| reduce_compute [$hs,*]) => `(tactic|
      simp (config := {decide := true}) only [Numeric.compute, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, $hs,*])

theorem op_isExact {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_ISEXACT w n)
      (refOf (Semantics.Numeric.eval .isExact zs.reverse)) := by
  reduce_compute [hz.all]
  exact agrees_bool true

theorem op_isInexact {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_ISINEXACT w n)
      (refOf (Semantics.Numeric.eval .isInexact zs.reverse)) := by
  reduce_compute [hz.all]
  exact agrees_bool false

theorem op_eq {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_EQ w n)
      (refOf (Semantics.Numeric.eval .eq zs.reverse)) := by
  reduce_compute [hz.all]
  rw [chainHolds_eq hz N_EQ (· == ·) (fun y x hy hx => by
    simp (config := {decide := true}) only [ite_true]; exact beq_ofInt hy hx)]
  exact agrees_bool _

theorem op_lt {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_LT w n)
      (refOf (Semantics.Numeric.eval .lt zs.reverse)) := by
  reduce_compute [hz.all]
  rw [chainHolds_eq hz N_LT (fun a b => decide (a < b)) (fun y x hy hx => by
    simp (config := {decide := true}) only [ite_true, ite_false]
    exact lt_ofInt hy hx)]
  exact agrees_bool _

theorem op_gt {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_GT w n)
      (refOf (Semantics.Numeric.eval .gt zs.reverse)) := by
  reduce_compute [hz.all]
  rw [chainHolds_eq hz N_GT (fun a b => decide (a > b)) (fun y x hy hx => by
    simp (config := {decide := true}) only [ite_true, ite_false]
    exact lt_ofInt hx hy)]
  exact agrees_bool _

theorem op_le {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_LE w n)
      (refOf (Semantics.Numeric.eval .le zs.reverse)) := by
  reduce_compute [hz.all]
  rw [chainHolds_eq hz N_LE (fun a b => decide (a ≤ b)) (fun y x hy hx => by
    simp (config := {decide := true}) only [ite_true, ite_false]
    exact le_ofInt hy hx)]
  exact agrees_bool _

theorem op_ge {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_GE w n)
      (refOf (Semantics.Numeric.eval .ge zs.reverse)) := by
  reduce_compute [hz.all]
  rw [chainHolds_eq hz N_GE (fun a b => decide (a ≥ b)) (fun y x hy hx => by
    simp (config := {decide := true}) only [ite_false]
    exact le_ofInt hx hy)]
  exact agrees_bool _

/-! ## Procedures of one argument -/

theorem op_isZero {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ISZERO w n)
      (refOf (Semantics.Numeric.eval .isZero [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  rw [show (0 : Int64) = Int64.ofInt 0 from rfl, beq_ofInt hr InR.zero]
  exact agrees_bool _

theorem op_isPositive {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ISPOSITIVE w n)
      (refOf (Semantics.Numeric.eval .isPositive [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  show Agrees φ h t T (0, boolV (decide (Int64.ofInt 0 < Int64.ofInt z))) _
  rw [lt_ofInt InR.zero hr]
  exact agrees_bool _

theorem op_isNegative {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ISNEGATIVE w n)
      (refOf (Semantics.Numeric.eval .isNegative [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  rw [show (0 : Int64) = Int64.ofInt 0 from rfl, lt_ofInt hr InR.zero]
  exact agrees_bool _

theorem mod_two {z : Int} (hz : InR z) : ((Int64.ofInt z % 2).toInt = 0) ↔ z % 2 = 0 := by
  rw [Int64.toInt_mod, hz.toInt, show (2 : Int64).toInt = 2 from rfl, ← Int.dvd_iff_tmod_eq_zero,
    Int.dvd_iff_emod_eq_zero]

theorem op_isOdd {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ISODD w n)
      (refOf (Semantics.Numeric.eval .isOdd [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  have e : (Int64.ofInt z % 2 != 0) = (Int.emod z 2 == 1) := by
    have := mod_two hr
    have := Int.emod_two_eq z
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, beq_iff_eq, ← Int64.toInt_inj, Int64.toInt_zero]
    show _ ↔ z % 2 = 1
    omega
  rw [e]
  exact agrees_bool _

theorem op_isEven {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ISEVEN w n)
      (refOf (Semantics.Numeric.eval .isEven [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  have e : (Int64.ofInt z % 2 == 0) = (Int.emod z 2 == 0) := by
    have := mod_two hr
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, ← Int64.toInt_inj, Int64.toInt_zero]
    exact this
  rw [e]
  exact agrees_bool _

theorem op_abs {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_ABS w n)
      (refOf (Semantics.Numeric.eval .abs [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  have hb := hr.bounds
  have e : (if Int64.ofInt z < 0 then 0 - Int64.ofInt z else Int64.ofInt z).toInt =
      (z.natAbs : Int) := by
    split
    · rename_i hneg
      rw [Int64.lt_iff_toInt_lt, hr.toInt, Int64.toInt_zero] at hneg
      rw [toInt_sub] <;> rw [Int64.toInt_zero, hr.toInt] <;> omega
    · rename_i hneg
      rw [Int64.lt_iff_toInt_lt, hr.toInt, Int64.toInt_zero] at hneg
      rw [hr.toInt]; omega
  have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T)
    (if Int64.ofInt z < 0 then 0 - Int64.ofInt z else Int64.ofInt z)
  rw [e] at this
  exact this

theorem op_round {z : Int} (hz : Ints h w [z]) {code : UInt64}
    (hc : code = N_FLOOR ∨ code = N_CEILING ∨ code = N_TRUNCATE ∨ code = N_ROUND) {op : Op}
    (he : Semantics.Numeric.eval op [z] = .int z) :
    Agrees φ h t T (Numeric.compute h code w n)
      (refOf (Semantics.Numeric.eval op [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  have e : Numeric.compute h code w n = (0, fixWord z) := by
    rcases hc with rfl | rfl | rfl | rfl <;> reduce_compute [hz.all, hp, hfa, InR.fixVal hr] <;> rfl
  rw [e, List.reverse_singleton, he]
  exact agrees_int hr

/-! ## `max` and `min` -/

theorem inR_of {z : Int} (h1 : -1152921504606846976 ≤ z) (h2 : z ≤ 1152921504606846975) : InR z :=
  ⟨h1, h2⟩

theorem max_fold : ∀ (rest : List Int) (a : Int), InR a → (∀ z ∈ rest, InR z) →
    foldWhile (fun _ => true) (fun x acc => if fixVal x > acc then fixVal x else acc)
      (Int64.ofInt a) (rest.map fixWord) = Int64.ofInt (rest.foldl max a)
  | [], _, _, _ => rfl
  | z :: rest, a, ha, hz => by
    have hz0 := hz z (by simp)
    rw [List.map_cons, foldWhile_true, List.foldl_cons]
    have e : (if fixVal (fixWord z) > Int64.ofInt a then fixVal (fixWord z) else Int64.ofInt a) =
        Int64.ofInt (max a z) := by
      rw [InR.fixVal hz0]
      split
      · rename_i hgt
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt, ha.toInt, hz0.toInt] at hgt
        rw [max_eq_right hgt.le]
      · rename_i hgt
        rw [gt_iff_lt, Int64.lt_iff_toInt_lt, ha.toInt, hz0.toInt] at hgt
        rw [max_eq_left (not_lt.mp hgt)]
    rw [e]
    exact max_fold rest (max a z) (by rcases max_choice a z with e | e <;> rw [e] <;> assumption)
      (fun y hy => hz y (List.mem_cons_of_mem _ hy))

theorem min_fold : ∀ (rest : List Int) (a : Int), InR a → (∀ z ∈ rest, InR z) →
    foldWhile (fun _ => true) (fun x acc => if fixVal x < acc then fixVal x else acc)
      (Int64.ofInt a) (rest.map fixWord) = Int64.ofInt (rest.foldl min a)
  | [], _, _, _ => rfl
  | z :: rest, a, ha, hz => by
    have hz0 := hz z (by simp)
    rw [List.map_cons, foldWhile_true, List.foldl_cons]
    have e : (if fixVal (fixWord z) < Int64.ofInt a then fixVal (fixWord z) else Int64.ofInt a) =
        Int64.ofInt (min a z) := by
      rw [InR.fixVal hz0]
      split
      · rename_i hlt
        rw [Int64.lt_iff_toInt_lt, ha.toInt, hz0.toInt] at hlt
        rw [min_eq_right hlt.le]
      · rename_i hlt
        rw [Int64.lt_iff_toInt_lt, ha.toInt, hz0.toInt] at hlt
        rw [min_eq_left (not_lt.mp hlt)]
    rw [e]
    exact min_fold rest (min a z) (by rcases min_choice a z with e | e <;> rw [e] <;> assumption)
      (fun y hy => hz y (List.mem_cons_of_mem _ hy))

theorem Ints.cons {z : Int} {rest : List Int} (hz : Ints h w (z :: rest)) :
    isPair h w = true ∧ fa h w = fixWord z ∧ Cells h (fb h w) (rest.map fixWord) ∧ InR z ∧
      (∀ y ∈ rest, InR y) ∧ (rest.map fixWord).length ≤ (16777216 : UInt64).toNat :=
  ⟨hz.cells.1, hz.cells.2.1, hz.cells.2.2, hz.range z (by simp),
    fun y hy => hz.range y (List.mem_cons_of_mem _ hy),
    by have := hz.len; rw [List.length_map]; exact fuel_le (by simp at this; omega)⟩

theorem reverse_cons_eq (z : Int) (rest : List Int) :
    ∃ x xs, (z :: rest).reverse = x :: xs ∧ ∀ y, y ∈ z :: rest ↔ y ∈ x :: xs := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (l := (z :: rest).reverse) (by simp)
  exact ⟨x, xs, hx, fun y => by rw [← hx, List.mem_reverse]⟩

theorem op_max {z : Int} {rest : List Int} (hz : Ints h w (z :: rest)) :
    Agrees φ h t T (Numeric.compute h N_MAX w n)
      (refOf (Semantics.Numeric.eval .max (z :: rest).reverse)) := by
  obtain ⟨hp, hfa, hc, hr, hrest, hk⟩ := hz.cons
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  rw [fold_loop_all (fun x acc => if fixVal x > acc then fixVal x else acc) (fun _ => rfl)
    (fun _ => rfl) hc hk, max_fold rest z hr hrest]
  obtain ⟨x, xs, hx, hm⟩ := reverse_cons_eq z rest
  rw [hx]
  simp only [Semantics.Numeric.eval]
  rw [foldl_max_eq (a := x) (l := xs) (a' := z) (l' := rest) (fun y => (hm y).symm)]
  have := (foldl_max_spec rest z).2.2
  rcases List.mem_cons.mp this with e | e
  · exact agrees_int (by rw [e]; exact hr)
  · exact agrees_int (hrest _ e)

theorem op_min {z : Int} {rest : List Int} (hz : Ints h w (z :: rest)) :
    Agrees φ h t T (Numeric.compute h N_MIN w n)
      (refOf (Semantics.Numeric.eval .min (z :: rest).reverse)) := by
  obtain ⟨hp, hfa, hc, hr, hrest, hk⟩ := hz.cons
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr]
  rw [fold_loop_all (fun x acc => if fixVal x < acc then fixVal x else acc) (fun _ => rfl)
    (fun _ => rfl) hc hk, min_fold rest z hr hrest]
  obtain ⟨x, xs, hx, hm⟩ := reverse_cons_eq z rest
  rw [hx]
  simp only [Semantics.Numeric.eval]
  rw [foldl_min_eq (a := x) (l := xs) (a' := z) (l' := rest) (fun y => (hm y).symm)]
  have := (foldl_min_spec rest z).2.2
  rcases List.mem_cons.mp this with e | e
  · exact agrees_int (by rw [e]; exact hr)
  · exact agrees_int (hrest _ e)

/-! ## `+` -/

/-- One step of the machine's sum: the accumulator `hi · 2^61 + lo` and the fixnum `x`. -/
def sumStep (x : UInt64) (s : Int64 × Int64) : Int64 × Int64 :=
  let lo := s.2 + fixVal x
  if lo < 0 then (s.1 - 1, lo + 2305843009213693952)
  else if lo ≥ 2305843009213693952 then (s.1 + 1, lo - 2305843009213693952)
  else (s.1, lo)

theorem sumStep_spec {hi lo : Int64} {z : Int} (hz : InR z) (h2 : 0 ≤ lo.toInt)
    (h3 : lo.toInt < 2 ^ 61) (h4 : -2 ^ 30 ≤ hi.toInt) (h5 : hi.toInt ≤ 2 ^ 30) :
    (sumStep (fixWord z) (hi, lo)).1.toInt * 2 ^ 61 + (sumStep (fixWord z) (hi, lo)).2.toInt =
        hi.toInt * 2 ^ 61 + lo.toInt + z ∧ 0 ≤ (sumStep (fixWord z) (hi, lo)).2.toInt ∧
      (sumStep (fixWord z) (hi, lo)).2.toInt < 2 ^ 61 ∧
      hi.toInt - 1 ≤ (sumStep (fixWord z) (hi, lo)).1.toInt ∧
      (sumStep (fixWord z) (hi, lo)).1.toInt ≤ hi.toInt + 1 := by
  have hb := hz.bounds
  have elo : (lo + Int64.ofInt z).toInt = lo.toInt + z := by
    rw [toInt_add] <;> rw [hz.toInt] <;> omega
  have eK : (2305843009213693952 : Int64).toInt = 2305843009213693952 := by decide
  have e1 : (1 : Int64).toInt = 1 := by decide
  unfold sumStep
  simp only [InR.fixVal hz]
  split_ifs with c1 c2
  · rw [Int64.lt_iff_toInt_lt, elo, Int64.toInt_zero] at c1
    rw [toInt_sub (by rw [e1]; omega) (by rw [e1]; omega),
      toInt_add (by rw [elo, eK]; omega) (by rw [elo, eK]; omega), elo, eK, e1]
    omega
  · rw [Int64.lt_iff_toInt_lt, elo, Int64.toInt_zero] at c1
    rw [ge_iff_le, Int64.le_iff_toInt_le, elo, eK] at c2
    rw [toInt_add (by rw [e1]; omega) (by rw [e1]; omega),
      toInt_sub (by rw [elo, eK]; omega) (by rw [elo, eK]; omega), elo, eK, e1]
    omega
  · rw [Int64.lt_iff_toInt_lt, elo, Int64.toInt_zero] at c1
    rw [ge_iff_le, Int64.le_iff_toInt_le, elo, eK] at c2
    dsimp only
    rw [elo]
    omega

/-- Over the list, the sum's accumulator `hi · 2^61 + lo` equals the sum so far, with `lo` from 0
below `2^61`. -/
theorem sum_fold : ∀ (zs : List Int) (hi lo : Int64) (k : Nat), (∀ z ∈ zs, InR z) →
    0 ≤ lo.toInt → lo.toInt < 2 ^ 61 → -(k : Int) ≤ hi.toInt → hi.toInt ≤ k →
    k + zs.length ≤ 2 ^ 24 →
    (foldWhile (fun _ => true) sumStep (hi, lo) (zs.map fixWord)).1.toInt * 2 ^ 61 +
        (foldWhile (fun _ => true) sumStep (hi, lo) (zs.map fixWord)).2.toInt =
      zs.foldl (· + ·) (hi.toInt * 2 ^ 61 + lo.toInt) ∧
    0 ≤ (foldWhile (fun _ => true) sumStep (hi, lo) (zs.map fixWord)).2.toInt ∧
    (foldWhile (fun _ => true) sumStep (hi, lo) (zs.map fixWord)).2.toInt < 2 ^ 61
  | [], _, _, _, _, h2, h3, _, _, _ => ⟨rfl, h2, h3⟩
  | z :: zs, hi, lo, k, hz, h2, h3, h4, h5, h6 => by
    have hz0 := hz z (by simp)
    simp only [List.length_cons] at h6
    obtain ⟨s1, s2, s3, s4, s5⟩ := sumStep_spec (hi := hi) (lo := lo) hz0 h2 h3 (by omega)
      (by omega)
    have ih := sum_fold zs (sumStep (fixWord z) (hi, lo)).1 (sumStep (fixWord z) (hi, lo)).2
      (k + 1) (fun y hy => hz y (List.mem_cons_of_mem _ hy)) s2 s3 (by omega) (by omega)
      (by omega)
    rw [List.map_cons, foldWhile_true, List.foldl_cons]
    rw [s1] at ih
    exact ih

theorem op_add {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_ADD w n)
      (refOf (Semantics.Numeric.eval .add zs.reverse)) := by
  reduce_compute [hz.all]
  unfold Numeric.sum
  dsimp only
  rw [fold_loop_all sumStep (fun _ => rfl) ?step hz.cells hz.fuel]
  case step => intro s; simp only [sumStep]; split_ifs <;> rfl
  obtain ⟨e, l0, l1⟩ := sum_fold zs 0 0 0 hz.range (by decide) (by decide) (by decide)
    (by decide) (by have := hz.len; omega)
  simp only [Int64.toInt_zero, zero_mul, add_zero] at e
  simp only [Semantics.Numeric.eval]
  rw [foldl_reverse_rcomm (· + ·) (fun b x y => Int.add_right_comm b x y) zs 0]
  generalize foldWhile (fun _ => true) sumStep (0, 0) (zs.map fixWord) = r at e l0 l1 ⊢
  have eM : (1152921504606846975 : Int64).toInt = 1152921504606846975 := by decide
  have eM' : (1152921504606846976 : Int64).toInt = 1152921504606846976 := by decide
  have eK : (2305843009213693952 : Int64).toInt = 2305843009213693952 := by decide
  have em1 : (-1 : Int64).toInt = -1 := by decide
  split_ifs with c1 c2
  · simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, Int64.le_iff_toInt_le,
      Int64.toInt_zero, eM] at c1
    rw [mkFix_eq, show r.2.toInt = zs.foldl (· + ·) 0 by omega]
    exact agrees_int (inR_of (by omega) (by omega))
  · simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, Int64.le_iff_toInt_le,
      Int64.toInt_zero, eM] at c1
    simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, ge_iff_le, Int64.le_iff_toInt_le,
      em1, eM'] at c2
    rw [mkFix_eq, toInt_sub (by rw [eK]; omega) (by rw [eK]; omega), eK,
      show r.2.toInt - 2305843009213693952 = zs.foldl (· + ·) 0 by omega]
    exact agrees_int (inR_of (by omega) (by omega))
  · simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, Int64.le_iff_toInt_le,
      Int64.toInt_zero, eM] at c1
    simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, ge_iff_le, Int64.le_iff_toInt_le,
      em1, eM'] at c2
    exact agrees_range (fun hi => by have := hi.bounds; omega)

/-! ## `*` -/

/-- One step of the machine's product: the partial product and the flag of an overflow, and the
fixnum `x`. -/
def mulStep (x : UInt64) (s : Int64 × Bool) : Int64 × Bool :=
  if Numeric.mag s.1 > 9223372036854775807 / Numeric.mag (fixVal x) then (s.1, true)
  else (s.1 * fixVal x, decide (Numeric.mag (s.1 * fixVal x) > Numeric.LIMIT))

theorem mulStep_spec {p : Int64} {P z : Int} (hp : p.toInt = P) (hP : P.natAbs ≤ 2 ^ 60)
    (hz : InR z) (hz0 : z ≠ 0) :
    ((mulStep (fixWord z) (p, false)).2 = false →
      (mulStep (fixWord z) (p, false)).1.toInt = P * z ∧ (P * z).natAbs ≤ 2 ^ 60) ∧
    ((mulStep (fixWord z) (p, false)).2 = true → 2 ^ 60 < (P * z).natAbs) := by
  have hb := hz.bounds
  have mx : (Numeric.mag (Int64.ofInt z)).toNat = z.natAbs := by
    rw [mag_toNat (by rw [hz.toInt]; omega), hz.toInt]
  have mp : (Numeric.mag p).toNat = P.natAbs := by
    rw [mag_toNat (by rw [hp]; omega), hp]
  have eM : (9223372036854775807 : UInt64).toNat = 2 ^ 63 - 1 := rfl
  have zpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  unfold mulStep
  simp only [InR.fixVal hz]
  split_ifs with c
  · rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, mp, mx, eM] at c
    have := (Nat.div_lt_iff_lt_mul zpos).mp c
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    rw [Int.natAbs_mul]
    omega
  · rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, mp, mx, eM, not_lt] at c
    have hle := (Nat.le_div_iff_mul_le zpos).mp c
    have habs : (P * z).natAbs ≤ 2 ^ 63 - 1 := by rw [Int.natAbs_mul]; exact hle
    have eq : (p * Int64.ofInt z).toInt = P * z := by
      rw [toInt_mul] <;> rw [hp, hz.toInt] <;> omega
    have mq : (Numeric.mag (p * Int64.ofInt z)).toNat = (P * z).natAbs := by
      rw [mag_toNat (by rw [eq]; omega), eq]
    have eL : Numeric.LIMIT.toNat = 2 ^ 60 := rfl
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, mq,
      eL, not_lt]
    exact ⟨fun h => ⟨eq, h⟩, fun h => h⟩

theorem natAbs_foldl_mul : ∀ (zs : List Int) (Q : Int), (∀ z ∈ zs, z ≠ 0) →
    Q.natAbs ≤ (zs.foldl (· * ·) Q).natAbs
  | [], _, _ => le_rfl
  | z :: zs, Q, hz => by
    rw [List.foldl_cons]
    refine le_trans ?_ (natAbs_foldl_mul zs (Q * z) (fun y hy => hz y (List.mem_cons_of_mem _ hy)))
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (hz z (by simp)))

/-- Without its flag the product's accumulator is the exact product, at most `2^60` in magnitude,
and with the flag the product exceeds `2^60` in magnitude. -/
theorem mul_fold : ∀ (zs : List Int) (p : Int64) (P : Int), (∀ z ∈ zs, InR z) →
    (∀ z ∈ zs, z ≠ 0) → p.toInt = P → P.natAbs ≤ 2 ^ 60 →
    ((foldWhile (fun s => !s.2) mulStep (p, false) (zs.map fixWord)).2 = false →
      (foldWhile (fun s => !s.2) mulStep (p, false) (zs.map fixWord)).1.toInt =
        zs.foldl (· * ·) P ∧ (zs.foldl (· * ·) P).natAbs ≤ 2 ^ 60) ∧
    ((foldWhile (fun s => !s.2) mulStep (p, false) (zs.map fixWord)).2 = true →
      2 ^ 60 < (zs.foldl (· * ·) P).natAbs)
  | [], _, _, _, _, hp, hP => ⟨fun _ => ⟨hp, hP⟩, fun h => absurd h (by simp [foldWhile])⟩
  | z :: zs, p, P, hz, hz0, hp, hP => by
    have hr : ∀ y ∈ zs, InR y := fun y hy => hz y (List.mem_cons_of_mem _ hy)
    have hr0 : ∀ y ∈ zs, y ≠ 0 := fun y hy => hz0 y (List.mem_cons_of_mem _ hy)
    obtain ⟨s1, s2⟩ := mulStep_spec hp hP (hz z (by simp)) (hz0 z (by simp))
    have e : foldWhile (fun s => !s.2) mulStep (p, false) ((z :: zs).map fixWord) =
        foldWhile (fun s => !s.2) mulStep (mulStep (fixWord z) (p, false)) (zs.map fixWord) := by
      simp [foldWhile]
    rw [e, List.foldl_cons]
    cases hs : (mulStep (fixWord z) (p, false)).2
    · obtain ⟨q1, q2⟩ := s1 hs
      have ih := mul_fold zs (mulStep (fixWord z) (p, false)).1 (P * z) hr hr0 q1 q2
      rw [show mulStep (fixWord z) (p, false) = ((mulStep (fixWord z) (p, false)).1, false) from
        Prod.ext rfl hs]
      exact ih
    · have big := s2 hs
      rw [foldWhile_stop _ (by simp [hs])]
      refine ⟨fun h => absurd (h.symm.trans hs) (by simp), fun _ => ?_⟩
      exact lt_of_lt_of_le big (natAbs_foldl_mul zs (P * z) hr0)

theorem foldl_mul_zero : ∀ (zs : List Int) (Q : Int), (0 : Int) ∈ zs → zs.foldl (· * ·) Q = 0
  | [], _, h => absurd h (by simp)
  | z :: zs, Q, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with e | e
    · rw [← e, Int.mul_zero]
      clear e h
      induction zs with
      | nil => rfl
      | cons y ys ih => rw [List.foldl_cons, Int.zero_mul]; exact ih
    · exact foldl_mul_zero zs (Q * z) e

theorem op_mul {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_MUL w n)
      (refOf (Semantics.Numeric.eval .mul zs.reverse)) := by
  reduce_compute [hz.all]
  unfold Numeric.product
  dsimp only
  have hzero : (LeanExe.repeatWhile 16777216 w (fun l => isPair h l && fa h l != mkFix 0)
      (fun l => fb h l) != NILV) = decide ((0 : Int) ∈ zs) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq,
      all_loop (fun x => x != mkFix 0) (fun _ => rfl) (fun _ => rfl) hz.cells hz.fuel,
      decide_eq_true_eq, List.all_map, List.all_eq_true]
    constructor
    · intro hn
      by_contra h0
      apply hn
      intro z hzm
      have := hz.range z hzm
      simp only [Function.comp, bne_iff_ne, ne_eq]
      rw [show mkFix 0 = fixWord 0 from rfl, fixWord_inj this.1 this.2 InR.zero.1 InR.zero.2]
      rintro rfl
      exact h0 hzm
    · intro h0 hall
      have := hall 0 h0
      simp [Function.comp] at this
      exact this rfl
  rw [hzero]
  simp only [Semantics.Numeric.eval]
  rw [foldl_reverse_rcomm (· * ·) (fun b x y => Int.mul_right_comm b x y) zs 1]
  by_cases h0 : (0 : Int) ∈ zs
  · simp only [h0, decide_true, ite_true]
    rw [foldl_mul_zero zs 1 h0]
    exact agrees_int InR.zero
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    rw [fold_loop (fun s => !s.2) mulStep ?c1 ?c2 hz.cells hz.fuel]
    case c1 => intro s; rfl
    case c2 => intro s; simp only [mulStep]; split_ifs <;> rfl
    have hnz : ∀ z ∈ zs, z ≠ 0 := fun z hzm e => h0 (e ▸ hzm)
    obtain ⟨m1, m2⟩ := mul_fold zs 1 1 hz.range hnz (by decide) (by decide)
    cases hs : (foldWhile (fun s => !s.2) mulStep (1, false) (zs.map fixWord)).2
    · obtain ⟨q1, -⟩ := m1 hs
      simp only [Bool.false_eq_true, ite_false]
      have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T)
        (foldWhile (fun s => !s.2) mulStep (1, false) (zs.map fixWord)).1
      rw [q1] at this
      exact this
    · have big := m2 hs
      simp only [ite_true]
      exact agrees_range (fun hi => by have := hi.bounds; omega)

/-! ## `-`, `/`, `quotient`, `remainder`, and `modulo` -/

theorem op_sub1 {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_SUB w (UInt64.ofNat [z].length))
      (refOf (Semantics.Numeric.eval .sub [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  have hb := hr.bounds
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr, List.length_singleton]
  have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T) (0 - Int64.ofInt z)
  rw [toInt_sub (by rw [Int64.toInt_zero, hr.toInt]; omega)
    (by rw [Int64.toInt_zero, hr.toInt]; omega), Int64.toInt_zero, hr.toInt, Int.zero_sub] at this
  exact this

theorem op_sub2 {a b : Int} (hz : Ints h w [a, b]) :
    Agrees φ h t T (Numeric.compute h N_SUB w (UInt64.ofNat [a, b].length))
      (refOf (Semantics.Numeric.eval .sub [a, b].reverse)) := by
  obtain ⟨hp, hfa, hp', hfa', ha, hb⟩ := hz.two
  have ba := ha.bounds
  have bb := hb.bounds
  reduce_compute [hz.all, hp, hfa, hp', hfa', InR.fixVal ha, InR.fixVal hb, List.length_cons,
    List.length_nil]
  have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T) (Int64.ofInt b - Int64.ofInt a)
  rw [toInt_sub (by rw [ha.toInt, hb.toInt]; omega) (by rw [ha.toInt, hb.toInt]; omega),
    ha.toInt, hb.toInt] at this
  exact this

theorem agrees_divide {x y : Int64} (hx : -2 ^ 62 ≤ x.toInt) :
    Agrees φ h t T (Numeric.divide x y) (refOf (Semantics.Numeric.divide x.toInt y.toInt)) := by
  unfold Numeric.divide Semantics.Numeric.divide
  have hxm : x ≠ Int64.minValue := by
    intro e; rw [e] at hx; exact absurd hx (by decide)
  by_cases hy : y.toInt = 0
  · simp only [beq_eq, Int64.toInt_zero, hy, decide_true, ite_true, beq_self_eq_true]
    exact agrees_divZero
  · simp only [beq_eq, Int64.toInt_zero, hy, decide_false, Bool.false_eq_true, ite_false]
    rw [Int64.toInt_mod]
    by_cases hm : Int.tmod x.toInt y.toInt = 0
    · simp only [hm, hy, beq_iff_eq, decide_true, ite_true, ite_false]
      have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T) (x / y)
      rw [Int64.toInt_div_of_ne_left _ _ hxm] at this
      exact this
    · simp only [hm, hy, decide_false, Bool.false_eq_true, ite_false, beq_iff_eq]
      exact agrees_notInt

theorem op_div1 {z : Int} (hz : Ints h w [z]) :
    Agrees φ h t T (Numeric.compute h N_DIV w (UInt64.ofNat [z].length))
      (refOf (Semantics.Numeric.eval .div [z].reverse)) := by
  obtain ⟨hp, hfa, hr⟩ := hz.one
  reduce_compute [hz.all, hp, hfa, InR.fixVal hr, List.length_singleton]
  have := agrees_divide (φ := φ) (h := h) (t := t) (T := T) (x := 1) (y := Int64.ofInt z)
    (by decide)
  rw [hr.toInt, show (1 : Int64).toInt = 1 by decide] at this
  exact this

theorem op_div2 {a b : Int} (hz : Ints h w [a, b]) :
    Agrees φ h t T (Numeric.compute h N_DIV w (UInt64.ofNat [a, b].length))
      (refOf (Semantics.Numeric.eval .div [a, b].reverse)) := by
  obtain ⟨hp, hfa, hp', hfa', ha, hb⟩ := hz.two
  have bb := hb.bounds
  reduce_compute [hz.all, hp, hfa, hp', hfa', InR.fixVal ha, InR.fixVal hb, List.length_cons,
    List.length_nil]
  have := agrees_divide (φ := φ) (h := h) (t := t) (T := T) (x := Int64.ofInt b)
    (y := Int64.ofInt a) (by rw [hb.toInt]; omega)
  rw [ha.toInt, hb.toInt] at this
  exact this

theorem op_quotient {a b : Int} (hz : Ints h w [a, b]) :
    Agrees φ h t T (Numeric.compute h N_QUOTIENT w n)
      (refOf (Semantics.Numeric.eval .quotient [a, b].reverse)) := by
  obtain ⟨hp, hfa, hp', hfa', ha, hb⟩ := hz.two
  have bb := hb.bounds
  reduce_compute [hz.all, hp, hfa, hp', hfa', InR.fixVal ha, InR.fixVal hb]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Semantics.Numeric.eval]
  rw [show (0 : Int64) = Int64.ofInt 0 from rfl, beq_ofInt ha InR.zero]
  split
  · exact agrees_divZero
  · have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T) (Int64.ofInt b / Int64.ofInt a)
    rw [Int64.toInt_div_of_ne_left _ _ (by
      intro e; have := congrArg Int64.toInt e; rw [hb.toInt] at this
      exact absurd this (by rw [show Int64.minValue.toInt = -2 ^ 63 by decide]; omega)),
      ha.toInt, hb.toInt] at this
    exact this

theorem op_remainder {a b : Int} (hz : Ints h w [a, b]) :
    Agrees φ h t T (Numeric.compute h N_REMAINDER w n)
      (refOf (Semantics.Numeric.eval .remainder [a, b].reverse)) := by
  obtain ⟨hp, hfa, hp', hfa', ha, hb⟩ := hz.two
  reduce_compute [hz.all, hp, hfa, hp', hfa', InR.fixVal ha, InR.fixVal hb]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Semantics.Numeric.eval]
  rw [show (0 : Int64) = Int64.ofInt 0 from rfl, beq_ofInt ha InR.zero]
  split
  · exact agrees_divZero
  · have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T) (Int64.ofInt b % Int64.ofInt a)
    rw [Int64.toInt_mod, ha.toInt, hb.toInt] at this
    exact this

/-- `Int.fmod` from `Int.tmod`, as the machine computes `modulo`. -/
theorem fmod_eq_tmod {a b : Int} (hb : b ≠ 0) :
    Int.fmod a b = if Int.tmod a b ≠ 0 ∧ (Int.tmod a b < 0 ↔ ¬ b < 0) then Int.tmod a b + b
      else Int.tmod a b := by
  rw [Int.fmod_eq_emod, Int.tmod_eq_emod]
  have h1 := Int.emod_nonneg a hb
  have h2 := Int.emod_lt a hb
  have hd : b ∣ a ↔ a % b = 0 := Int.dvd_iff_emod_eq_zero
  rcases lt_or_gt_of_ne hb with hn | hp
  · have e : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos hn.le
    rw [e] at h2
    simp only [hd, Nat.cast_ite, Nat.cast_zero, e]
    split_ifs <;> omega
  · have e : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hp.le
    rw [e] at h2
    simp only [hd, Nat.cast_ite, Nat.cast_zero, e]
    split_ifs <;> omega

theorem op_modulo {a b : Int} (hz : Ints h w [a, b]) :
    Agrees φ h t T (Numeric.compute h N_MODULO w n)
      (refOf (Semantics.Numeric.eval .modulo [a, b].reverse)) := by
  obtain ⟨hp, hfa, hp', hfa', ha, hb⟩ := hz.two
  have ba := ha.bounds
  have bb := hb.bounds
  reduce_compute [hz.all, hp, hfa, hp', hfa', InR.fixVal ha, InR.fixVal hb]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Semantics.Numeric.eval]
  rw [show (0 : Int64) = Int64.ofInt 0 from rfl, beq_ofInt ha InR.zero]
  split
  · exact agrees_divZero
  · rename_i ha0
    have ha0 : a ≠ 0 := by simpa using ha0
    have hrt : (Int64.ofInt b % Int64.ofInt a).toInt = Int.tmod b a := by
      rw [Int64.toInt_mod, ha.toInt, hb.toInt]
    have hra : Int.tmod b a < a.natAbs ∧ -(a.natAbs : Int) < Int.tmod b a := by
      rcases lt_or_gt_of_ne ha0 with hn | hp
      · have := Int.tmod_lt_of_pos b (b := -a) (by omega)
        have := Int.lt_tmod_of_pos b (b := -a) (by omega)
        rw [Int.tmod_neg] at *
        omega
      · have := Int.tmod_lt_of_pos b hp
        have := Int.lt_tmod_of_pos b hp
        omega
    have e : (if (Int64.ofInt b % Int64.ofInt a != 0 &&
          decide (Int64.ofInt b % Int64.ofInt a < 0) != decide (Int64.ofInt a < 0)) = true then
        Int64.ofInt b % Int64.ofInt a + Int64.ofInt a else Int64.ofInt b % Int64.ofInt a).toInt =
        Int.fmod b a := by
      rw [fmod_eq_tmod ha0]
      have c : (Int64.ofInt b % Int64.ofInt a != 0 &&
          decide (Int64.ofInt b % Int64.ofInt a < 0) != decide (Int64.ofInt a < 0)) =
          decide (Int.tmod b a ≠ 0 ∧ (Int.tmod b a < 0 ↔ ¬ a < 0)) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← Int64.toInt_inj, Int64.toInt_zero, hrt,
          decide_eq_decide, Int64.lt_iff_toInt_lt, ha.toInt, decide_eq_true_eq]
        tauto
      rw [c]
      by_cases cc : Int.tmod b a ≠ 0 ∧ (Int.tmod b a < 0 ↔ ¬ a < 0)
      · rw [ite_eq_left (decide_eq_true cc), ite_eq_left cc,
          toInt_add (by rw [hrt, ha.toInt]; omega) (by rw [hrt, ha.toInt]; omega), hrt, ha.toInt]
      · rw [ite_eq_right (by simpa using cc), ite_eq_right cc, hrt]
    have := agrees_ofInt (φ := φ) (h := h) (t := t) (T := T)
      (if (Int64.ofInt b % Int64.ofInt a != 0 &&
          decide (Int64.ofInt b % Int64.ofInt a < 0) != decide (Int64.ofInt a < 0)) = true then
        Int64.ofInt b % Int64.ofInt a + Int64.ofInt a else Int64.ofInt b % Int64.ofInt a)
    rw [e] at this
    exact this

/-! ## `gcd` and `lcm` -/

theorem mag_word {z : Int} (hz : InR z) : (Numeric.mag (fixVal (fixWord z))).toNat = z.natAbs := by
  have hb := hz.bounds
  rw [InR.fixVal hz, mag_toNat (by rw [hz.toInt]; omega), hz.toInt]

theorem gcd_fold : ∀ (zs : List Int) (g : UInt64), (∀ z ∈ zs, InR z) → g.toNat ≤ 2 ^ 60 →
    (foldWhile (fun _ => true) (fun x g => Numeric.gcdWord g (Numeric.mag (fixVal x))) g
        (zs.map fixWord)).toNat = zs.foldl (fun G z => Nat.gcd G z.natAbs) g.toNat ∧
      zs.foldl (fun G z => Nat.gcd G z.natAbs) g.toNat ≤ 2 ^ 60
  | [], _, _, hg => ⟨rfl, hg⟩
  | z :: zs, g, hz, hg => by
    have hz0 := hz z (by simp)
    have hb := hz0.bounds
    have mx := mag_word hz0
    have eg : (Numeric.gcdWord g (Numeric.mag (fixVal (fixWord z)))).toNat =
        Nat.gcd g.toNat z.natAbs := by
      rw [gcdWord_toNat (by rw [mx]; omega), mx]
    have hle : Nat.gcd g.toNat z.natAbs ≤ 2 ^ 60 := by
      rcases Nat.eq_zero_or_pos g.toNat with h0 | hpos
      · rw [h0, Nat.gcd_zero_left]; omega
      · exact le_trans (Nat.gcd_le_left _ hpos) hg
    rw [List.map_cons, foldWhile_true, List.foldl_cons]
    have ih := gcd_fold zs _ (fun y hy => hz y (List.mem_cons_of_mem _ hy)) (by rw [eg]; exact hle)
    rw [eg] at ih
    exact ih

theorem gcd_rcomm (b x y : Int) :
    (Int.gcd (Int.gcd b x : Int) y : Int) = (Int.gcd (Int.gcd b y : Int) x : Int) := by
  simp only [Int.gcd_def, Int.natAbs_natCast]
  rw [Nat.gcd_assoc, Nat.gcd_comm x.natAbs, ← Nat.gcd_assoc]

theorem gcd_foldl_nat : ∀ (zs : List Int) (G : Nat),
    zs.foldl (fun g x => (Int.gcd g x : Int)) (G : Int) =
      ((zs.foldl (fun G z => Nat.gcd G z.natAbs) G : Nat) : Int)
  | [], _ => rfl
  | z :: zs, G => by
    simp only [List.foldl_cons, Int.gcd_def, Int.natAbs_natCast]
    exact gcd_foldl_nat zs _

theorem op_gcd {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_GCD w n)
      (refOf (Semantics.Numeric.eval .gcd zs.reverse)) := by
  reduce_compute [hz.all]
  rw [fold_loop_all (fun x g => Numeric.gcdWord g (Numeric.mag (fixVal x))) (fun _ => rfl)
    (fun _ => rfl) hz.cells hz.fuel]
  obtain ⟨e, hle⟩ := gcd_fold zs 0 hz.range (by decide)
  simp only [Semantics.Numeric.eval]
  rw [foldl_reverse_rcomm _ gcd_rcomm zs 0, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    gcd_foldl_nat]
  generalize foldWhile (fun _ => true) (fun x g => Numeric.gcdWord g (Numeric.mag (fixVal x))) 0
    (zs.map fixWord) = g at e ⊢
  rw [show (0 : UInt64).toNat = 0 from rfl] at e hle
  have eM : (1152921504606846975 : UInt64).toNat = 1152921504606846975 := rfl
  split_ifs with c
  · rw [UInt64.le_iff_toNat_le, eM] at c
    rw [mkFix_eq, toInt64_toInt (by omega), e]
    exact agrees_int (inR_of (by omega) (by omega))
  · rw [UInt64.le_iff_toNat_le, eM] at c
    exact agrees_range (fun hi => by have := hi.bounds; omega)

/-- One step of the machine's `lcm`: the accumulator and the flag of an overflow, and the fixnum
`x`. -/
def lcmStep (x : UInt64) (s : UInt64 × Bool) : UInt64 × Bool :=
  let m := Numeric.mag (fixVal x)
  if m == 0 || s.1 == 0 then (0, s.2)
  else
    let q := s.1 / Numeric.gcdWord s.1 m
    if q > 1152921504606846975 / m then (s.1, true) else (q * m, s.2)

/-- The invariant of the machine's `lcm` over the magnitudes whose least common multiple is `L`:
the accumulator `acc` is at most `2^60 - 1` and 0 only when `L` is, it is `L` unless the flag
`ovf` is set, and the flag implies that `L` is 0 or at least `2^60`. -/
def LcmInv (acc : UInt64) (ovf : Bool) (L : Nat) : Prop :=
  acc.toNat ≤ 2 ^ 60 - 1 ∧ (acc.toNat = 0 ↔ L = 0) ∧ (ovf = false → acc.toNat = L) ∧
    (ovf = true → L = 0 ∨ 2 ^ 60 ≤ L)

theorem lcm_le_lcm {L x : Nat} (hL : L ≠ 0) (hx : x ≠ 0) : L ≤ Nat.lcm L x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hL hx)) (Nat.dvd_lcm_left _ _)

theorem lcmStep_inv {acc : UInt64} {ovf : Bool} {L : Nat} {z : Int} (hz : InR z)
    (hI : LcmInv acc ovf L) :
    LcmInv (lcmStep (fixWord z) (acc, ovf)).1 (lcmStep (fixWord z) (acc, ovf)).2
      (Nat.lcm L z.natAbs) := by
  obtain ⟨i1, i2, i3, i4⟩ := hI
  have hb := hz.bounds
  have mx := mag_word hz
  have eM : (1152921504606846975 : UInt64).toNat = 2 ^ 60 - 1 := rfl
  unfold lcmStep
  dsimp only
  by_cases c1 : (Numeric.mag (fixVal (fixWord z)) == 0 || acc == 0) = true
  · rw [ite_eq_left c1]
    simp only [Bool.or_eq_true, beq_iff_eq] at c1
    have hL : Nat.lcm L z.natAbs = 0 := by
      rcases c1 with c | c
      · have : z.natAbs = 0 := by rw [← mx, c]; rfl
        rw [this, Nat.lcm_zero_right]
      · have : L = 0 := i2.mp (by rw [c]; rfl)
        rw [this, Nat.lcm_zero_left]
    exact ⟨Nat.zero_le _, by simp [hL], fun _ => by simp [hL], fun _ => Or.inl hL⟩
  rw [ite_eq_right c1]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at c1
  obtain ⟨cx, ca⟩ := c1
  have xpos : 0 < z.natAbs := by
    have : (Numeric.mag (fixVal (fixWord z))).toNat ≠ 0 :=
      fun e => cx (UInt64.toNat_inj.mp (by rw [e]; rfl))
    omega
  have apos : 0 < acc.toNat := by
    have : acc.toNat ≠ 0 := fun e => ca (UInt64.toNat_inj.mp (by rw [e]; rfl))
    omega
  have hL0 : L ≠ 0 := fun e => by have := i2.mpr e; omega
  have hne : Nat.lcm L z.natAbs ≠ 0 := Nat.lcm_ne_zero hL0 (by omega)
  have eg : (Numeric.gcdWord acc (Numeric.mag (fixVal (fixWord z)))).toNat =
      Nat.gcd acc.toNat z.natAbs := by
    rw [gcdWord_toNat (by rw [mx]; omega), mx]
  have hlcm : acc.toNat / Nat.gcd acc.toNat z.natAbs * z.natAbs = Nat.lcm acc.toNat z.natAbs :=
    Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _) _
  split_ifs with c2 <;> dsimp only <;>
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_div, eg, mx, eM] at c2
  · have big : 2 ^ 60 ≤ Nat.lcm L z.natAbs := by
      cases ovf
      · rw [← i3 rfl, Nat.lcm, ← Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _)]
        have := (Nat.div_lt_iff_lt_mul xpos).mp c2
        omega
      · rcases i4 rfl with h0 | h0
        · exact absurd h0 hL0
        · exact le_trans h0 (lcm_le_lcm hL0 (by omega))
    exact ⟨i1, ⟨fun e => by omega, fun e => absurd e hne⟩, fun h => absurd h (by simp),
      fun _ => Or.inr big⟩
  · have hle := (Nat.le_div_iff_mul_le xpos).mp (not_lt.mp c2)
    have qpos : 0 < acc.toNat / Nat.gcd acc.toNat z.natAbs :=
      Nat.div_pos (Nat.gcd_le_left _ apos) (Nat.gcd_pos_of_pos_left _ apos)
    have eq : (acc / Numeric.gcdWord acc (Numeric.mag (fixVal (fixWord z))) *
        Numeric.mag (fixVal (fixWord z))).toNat =
        acc.toNat / Nat.gcd acc.toNat z.natAbs * z.natAbs := by
      rw [UInt64.toNat_mul, UInt64.toNat_div, eg, mx, Nat.mod_eq_of_lt (by omega)]
    have pos : 0 < acc.toNat / Nat.gcd acc.toNat z.natAbs * z.natAbs := Nat.mul_pos qpos xpos
    refine ⟨by rw [eq]; exact hle, ⟨fun e => by omega, fun e => absurd e hne⟩, fun h => ?_,
      fun h => ?_⟩
    · rw [eq, hlcm, i3 h]
    · rcases i4 h with h0 | h0
      · exact absurd h0 hL0
      · exact Or.inr (le_trans h0 (lcm_le_lcm hL0 (by omega)))

/-- The fold of `lcmStep` over the list keeps `LcmInv` for the least common multiple of the
magnitudes. -/
theorem lcm_fold : ∀ (zs : List Int) (acc : UInt64) (ovf : Bool) (L : Nat), (∀ z ∈ zs, InR z) →
    LcmInv acc ovf L →
    LcmInv (foldWhile (fun _ => true) lcmStep (acc, ovf) (zs.map fixWord)).1
      (foldWhile (fun _ => true) lcmStep (acc, ovf) (zs.map fixWord)).2
      (zs.foldl (fun L z => Nat.lcm L z.natAbs) L)
  | [], _, _, _, _, hI => hI
  | z :: zs, acc, ovf, L, hz, hI => by
    rw [List.map_cons, foldWhile_true, List.foldl_cons]
    exact lcm_fold zs _ _ _ (fun y hy => hz y (List.mem_cons_of_mem _ hy))
      (lcmStep_inv (hz z (by simp)) hI)

theorem lcm_rcomm (b x y : Int) :
    (Int.lcm (Int.lcm b x : Int) y : Int) = (Int.lcm (Int.lcm b y : Int) x : Int) := by
  simp only [Int.lcm, Int.natAbs_natCast]
  rw [Nat.lcm_assoc, Nat.lcm_comm x.natAbs, ← Nat.lcm_assoc]

theorem lcm_foldl_nat : ∀ (zs : List Int) (L : Nat),
    zs.foldl (fun l x => (Int.lcm l x : Int)) (L : Int) =
      ((zs.foldl (fun L z => Nat.lcm L z.natAbs) L : Nat) : Int)
  | [], _ => rfl
  | z :: zs, L => by
    simp only [List.foldl_cons, Int.lcm, Int.natAbs_natCast]
    exact lcm_foldl_nat zs _

theorem op_lcm {zs : List Int} (hz : Ints h w zs) :
    Agrees φ h t T (Numeric.compute h N_LCM w n)
      (refOf (Semantics.Numeric.eval .lcm zs.reverse)) := by
  reduce_compute [hz.all]
  rw [fold_loop_all lcmStep (fun _ => rfl) ?c hz.cells hz.fuel]
  case c => intro s; simp only [lcmStep]; split_ifs <;> rfl
  have hI := lcm_fold zs 1 false 1 hz.range
    ⟨by decide, by decide, fun _ => rfl, fun h => absurd h (by decide)⟩
  simp only [Semantics.Numeric.eval]
  rw [foldl_reverse_rcomm _ lcm_rcomm zs 1, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    lcm_foldl_nat]
  generalize foldWhile (fun _ => true) lcmStep (1, false) (zs.map fixWord) = r at hI ⊢
  generalize zs.foldl (fun L z => Nat.lcm L z.natAbs) 1 = L at hI ⊢
  obtain ⟨i1, i2, i3, i4⟩ := hI
  have eM : (1152921504606846975 : UInt64).toNat = 1152921504606846975 := rfl
  split_ifs with c1 c2
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c1
    have hr0 : r.1.toNat ≠ 0 := fun e => c1.2 (UInt64.toNat_inj.mp (by rw [e]; rfl))
    have : 2 ^ 60 ≤ L := by
      rcases i4 c1.1 with h0 | h0
      · exact absurd (i2.mpr h0) hr0
      · exact h0
    exact agrees_range (fun hi => by have := hi.bounds; omega)
  · rw [UInt64.le_iff_toNat_le, eM] at c2
    have hrL : r.1.toNat = L := by
      cases hr2 : r.2
      · exact i3 hr2
      · simp only [hr2, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at c1
        rw [c1]; exact (i2.mp (by rw [c1]; rfl)).symm
    rw [mkFix_eq, toInt64_toInt (by omega), hrL]
    exact agrees_int (inR_of (by omega) (by omega))
  · rw [UInt64.le_iff_toNat_le, eM] at c2
    omega

/-! ## Dispatch -/

theorem len_one {zs : List Int} (h : zs.length = 1) : ∃ z, zs = [z] := by
  match zs, h with
  | [z], _ => exact ⟨z, rfl⟩

theorem len_two {zs : List Int} (h : zs.length = 2) : ∃ a b, zs = [a, b] := by
  match zs, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem len_pos {zs : List Int} (h : 1 ≤ zs.length) : ∃ z rest, zs = z :: rest := by
  match zs, h with
  | z :: rest, _ => exact ⟨z, rest, rfl⟩

/-- `Numeric.compute` agrees with the reference on every numeric procedure but the type
predicates, on a list of fixnums that the procedure's arity accepts. -/
theorem ops (op : Op) (hp : op.isPredicate = false) {zs : List Int} (hz : Ints h w zs)
    (har : op.arity.accepts zs.length = true) :
    Agrees φ h t T (Numeric.compute h (numCode op) w (UInt64.ofNat zs.length))
      (refOf (Semantics.Numeric.eval op zs.reverse)) := by
  have one : op.arity = .exact 1 → ∃ z, zs = [z] := fun e => len_one (by
    rw [e] at har; simpa [Semantics.Numeric.Arity.accepts] using har)
  have two : op.arity = .exact 2 → ∃ a b, zs = [a, b] := fun e => len_two (by
    rw [e] at har; simpa [Semantics.Numeric.Arity.accepts] using har)
  have pos : op.arity = .atLeast 1 → ∃ z rest, zs = z :: rest := fun e => len_pos (by
    rw [e] at har; simpa [Semantics.Numeric.Arity.accepts] using har)
  cases op with
  | isNumber | isComplex | isReal | isRational | isInteger => simp [Op.isPredicate] at hp
  | isExact => exact op_isExact hz
  | isInexact => exact op_isInexact hz
  | eq => exact op_eq hz
  | lt => exact op_lt hz
  | gt => exact op_gt hz
  | le => exact op_le hz
  | ge => exact op_ge hz
  | isZero => obtain ⟨z, rfl⟩ := one rfl; exact op_isZero hz
  | isPositive => obtain ⟨z, rfl⟩ := one rfl; exact op_isPositive hz
  | isNegative => obtain ⟨z, rfl⟩ := one rfl; exact op_isNegative hz
  | isOdd => obtain ⟨z, rfl⟩ := one rfl; exact op_isOdd hz
  | isEven => obtain ⟨z, rfl⟩ := one rfl; exact op_isEven hz
  | max => obtain ⟨z, rest, rfl⟩ := pos rfl; exact op_max hz
  | min => obtain ⟨z, rest, rfl⟩ := pos rfl; exact op_min hz
  | add => exact op_add hz
  | mul => exact op_mul hz
  | sub =>
    have : zs.length = 1 ∨ zs.length = 2 := by
      simp [Op.arity, Semantics.Numeric.Arity.accepts] at har; omega
    rcases this with e | e
    · obtain ⟨z, rfl⟩ := len_one e; exact op_sub1 hz
    · obtain ⟨a, b, rfl⟩ := len_two e; exact op_sub2 hz
  | div =>
    have : zs.length = 1 ∨ zs.length = 2 := by
      simp [Op.arity, Semantics.Numeric.Arity.accepts] at har; omega
    rcases this with e | e
    · obtain ⟨z, rfl⟩ := len_one e; exact op_div1 hz
    · obtain ⟨a, b, rfl⟩ := len_two e; exact op_div2 hz
  | abs => obtain ⟨z, rfl⟩ := one rfl; exact op_abs hz
  | quotient => obtain ⟨a, b, rfl⟩ := two rfl; exact op_quotient hz
  | remainder => obtain ⟨a, b, rfl⟩ := two rfl; exact op_remainder hz
  | modulo => obtain ⟨a, b, rfl⟩ := two rfl; exact op_modulo hz
  | gcd => exact op_gcd hz
  | lcm => exact op_lcm hz
  | floor => obtain ⟨z, rfl⟩ := one rfl; exact op_round hz (Or.inl rfl) rfl
  | ceiling => obtain ⟨z, rfl⟩ := one rfl; exact op_round hz (Or.inr (Or.inl rfl)) rfl
  | truncate => obtain ⟨z, rfl⟩ := one rfl; exact op_round hz (Or.inr (Or.inr (Or.inl rfl))) rfl
  | round => obtain ⟨z, rfl⟩ := one rfl; exact op_round hz (Or.inr (Or.inr (Or.inr rfl))) rfl

/-! ## Arguments of any kind -/

theorem forall2_isFix : ∀ {ws : List UInt64} {vs : List Val}, List.Forall₂ (ValRep φ h t T) ws vs →
      ws.all isFix = vs.all isInt
  | _, _, .nil => rfl
  | _, _, .cons hv hr => by
    rw [List.all_cons, List.all_cons, ValRep.isFix_eq hv, forall2_isFix hr]

theorem forall2_ints :
    ∀ {ws : List UInt64} {zs : List Int}, List.Forall₂ (ValRep φ h t T) ws (zs.map Val.int) →
      ws = zs.map fixWord ∧ ∀ z ∈ zs, InR z
  | [], [], _ => ⟨rfl, by simp⟩
  | x :: ws, z :: zs, .cons hv hr => by
    obtain ⟨e, hz⟩ := ValRep.int_inv hv
    obtain ⟨e', hzs⟩ := forall2_ints hr
    refine ⟨by rw [e, e']; rfl, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact hzs y hy

theorem all_int_eq :
    ∀ args : List Val, args.all isInt = true → ∃ zs : List Int, args = zs.map Val.int
  | [], _ => ⟨[], rfl⟩
  | .int z :: args, h => by
    obtain ⟨zs, e⟩ := all_int_eq args (by simpa [isInt] using h)
    exact ⟨z :: zs, by rw [e]; rfl⟩
  | .bool _ :: _, h | .char _ :: _, h | .sym _ :: _, h | .nil :: _, h | .unspecified :: _, h
  | .undefined :: _, h | .eof :: _, h | .pair .. :: _, h | .vec .. :: _, h | .str .. :: _, h
  | .proc .. :: _, h => by simp [isInt] at h

theorem compute_pred {op : Op} (hp : op.isPredicate = true) :
    Numeric.compute h (numCode op) w n = (0, boolV (isFix (fa h w))) := by
  cases op <;> simp [Op.isPredicate] at hp <;>
    (unfold Numeric.compute; rw [ite_eq_left (by decide)])

theorem compute_type {op : Op} (hp : op.isPredicate = false) (ha : Numeric.allNumbers h w = false) :
    Numeric.compute h (numCode op) w n = (S_ERROR + M_TYPE, 0) := by
  have hc : ¬ numCode op ≤ N_ISINTEGER := by
    cases op <;> first | decide | simp [Op.isPredicate] at hp
  unfold Numeric.compute
  rw [ite_eq_right hc]
  simp [ha]

end Demos.Scheme.Refinement.NumProof

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open NumProof

/-- Part R5: on every list of arguments that its arity accepts, a numeric procedure of the machine
gives the word of the reference's value or the status of the reference's fault. -/
theorem numSim : NumSim := by
  intro φ h t T op c args w hp ha hlen har
  have hc : c = numCode op := (hp.code rfl).1
  subst hc
  obtain ⟨ws, hcells, hrep⟩ := argList_cells ha
  show Agrees φ h t T (Numeric.compute h (numCode op) w (UInt64.ofNat args.length))
    (Demos.Scheme.Semantics.applyNumeric Demos.Scheme.Semantics.Numeric.fixnum op args)
  cases hpr : op.isPredicate
  · cases hall : args.all isInt
    · have hn : Numeric.allNumbers h w = false := by
        rw [allNumbers_eq hcells (by rw [hrep.length_eq, List.length_reverse]; exact hlen),
          forall2_isFix hrep, List.all_reverse, hall]
      rw [compute_type hpr hn, applyNumeric_type hpr hall]
      exact ⟨by decide, rfl⟩
    · obtain ⟨zs', rfl⟩ := all_int_eq args hall
      rw [← List.map_reverse] at hrep
      obtain ⟨hws, hr⟩ := forall2_ints hrep
      subst hws
      have hz : Ints h w zs'.reverse :=
        ⟨hcells, hr, by rw [List.length_reverse]; simpa using hlen⟩
      rw [applyNumeric_ints hpr, List.length_map, ← List.length_reverse]
      have := ops (φ := φ) (t := t) (T := T) op hpr hz
        (by rw [List.length_reverse]; simpa using har)
      rw [List.reverse_reverse] at this
      exact this
  · have hone : args.length = 1 := by
      cases op <;> simp [Semantics.Numeric.Op.isPredicate] at hpr <;>
        simpa [Semantics.Numeric.Op.arity, Semantics.Numeric.Arity.accepts] using har
    obtain ⟨v, rfl⟩ : ∃ v, args = [v] := by
      match args, hone with
      | [v], _ => exact ⟨v, rfl⟩
    rw [List.reverse_singleton] at hrep
    obtain ⟨x, rfl, hv⟩ : ∃ x, ws = [x] ∧ ValRep φ h t T x v := by
      cases hrep with
      | cons hv hn => cases hn; exact ⟨_, rfl, hv⟩
    rw [compute_pred hpr, applyNumeric_pred hpr, hcells.2.1, ValRep.isFix_eq hv]
    exact agrees_bool _

end Demos.Scheme.Refinement
