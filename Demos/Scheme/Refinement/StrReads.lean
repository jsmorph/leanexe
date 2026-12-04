module

public import Demos.Scheme.Refinement.StrBase
public import Demos.Scheme.Refinement.StrText

@[expose] public section

/-! The procedures of strings that read a string or write one of its characters (§6.7): `StrSim`
for `string-length`, `string-ref`, `string-set!`, and the ten comparisons `stringCompare ci r`.
`string?` is in `StrChars.lean`.

The machine's `applyStringReads` tests the kinds of the arguments, then the index, then the flag of
a string that `string-set!` writes, in the reference's order of the errors.  `string-length` reads
the length in the header, and `string-ref` reads the byte of the index with `stringByte`, which
`ValRep.strRead` relates to the character at the index's location.  `string-set!` walks the chunks
with `chunkAt` and writes the byte of the index with `setChunkByte`, which `EvalOk.writeByte`
relates to the reference's store write at the index's location, since a mutable string's chunks
carry the flag.  A comparison is `compareStrings` of the two strings, the order `compareBytes` of
their characters (`compareStrings_eq`), which `holds` tests as `Order.holds` does
(`holds_ordCode`).  None of them allocates. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

namespace StrReads

/-- A length below `2 ^ 32` is an exact integer of the profile. -/
theorem count32_int {n : Nat} (hn : n < 2 ^ 32) :
    Demos.Scheme.Semantics.Numeric.fixnumMin ≤ (n : Int) ∧
      (n : Int) ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin Demos.Scheme.Semantics.Numeric.fixnumMax
  omega

/-- The content of the location of character `j` of a string is that character. -/
theorem read_getD {s : State} {ls : List Loc}
    (hmap : ls.map s.read = (Demos.Scheme.Semantics.Strings.chars s ls).map Val.char) {j : Nat}
    (hj : j < ls.length) :
    s.read (ls.getD j 0) = .char (Demos.Scheme.Semantics.Strings.chars s ls)[j]! := by
  have e := List.getElem_of_eq hmap (i := j) (by simpa using hj)
  rw [List.getElem_map, List.getElem_map] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    getElem!_pos _ j (by rw [chars_length]; exact hj)]
  exact e

/-- The location at an index inside a list. -/
theorem getD_eq {l : List Loc} {j : Nat} (hj : j < l.length) : l.getD j 0 = l[j]! := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    getElem!_pos l j hj]

/-- The machine's test of an index `n` of the profile against a length `len` below `2 ^ 32` is the
reference's test. -/
theorem index_test {n : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) {len : Nat} (h32 : len < 2 ^ 32) :
    (decide (Int64.ofInt n < 0) || decide ((Int64.ofInt n).toUInt64 ≥ UInt64.ofNat len)) =
      !decide (0 ≤ n ∧ n < len) := by
  have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
    rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2, Int64.toInt_zero]
  have h2' := h2
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2'
  by_cases hn0 : n < 0
  · simp [hneg.mpr hn0, show ¬ (0 ≤ n) by omega]
  · have h0 : 0 ≤ n := by omega
    rw [int64_ofInt_toUInt64 h0 h2]
    have e : (UInt64.ofNat n.toNat ≥ UInt64.ofNat len) ↔ ¬ (n < len) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, toNat_ofNat32 h32,
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      omega
    simp only [show ¬ Int64.ofInt n < 0 from fun h => hn0 (hneg.mp h), decide_false,
      Bool.false_or, h0, true_and]
    by_cases hl : n < len
    · simp [hl, e]
    · simp [hl, e.mpr hl]

end StrReads

open StrReads

/-! ## `string-length` -/

theorem str_stringLength : StrSim .stringLength := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm : Strings.stringsApply names m (strCode .stringLength) =
      if isKind m.heap (fa m.heap m.args) K_STRING then
        { m with
          val := mkFix (if isKind m.heap (fa m.heap m.args) K_STRING then
            fa m.heap (fa m.heap m.args) else 0).toInt64
          mode := RETURN }
      else fail m (S_ERROR + M_TYPE) 0 := rfl
  rw [hm]
  generalize fa m.heap m.args = wx at hx
  rw [Str.isString_eq hx]
  cases v with
  | str tag' ls mu =>
    obtain ⟨_, _, _, -, -, hrd, -, -⟩ := hx.strRead he.store
    simp only [Str.isStrVal, ite_true]
    have h32 := hrd.lt
    rw [chars_length] at h32
    rw [hrd.len, chars_length, mkFix_count]
    exact Str.ret hk he (.int (count32_int h32).1 (count32_int h32).2) hw
  | proc _ p =>
    cases p <;> exact Str.wrongType he hw
  | _ => exact Str.wrongType he hw

/-! ## `string-ref` -/

/-- `string-ref` of arguments other than a string and an exact integer is an error of type. -/
theorem stringRef_wrong (k : List Frame) (s : State) :
    ∀ a b : Val, (Str.isStrVal a && Str.isIntVal b) = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .stringRef [a, b]
        k s = .fault (.error .wrongType) := by
  intro a b hab
  cases a <;> cases b <;> first | rfl | simp [Str.isStrVal, Str.isIntVal] at hab

theorem str_stringRef : StrSim .stringRef := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨a, b, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hy, hx⟩ := Str.args2 ha
  have h2 : m.nargs ≥ 2 := by rw [hn]; show UInt64.ofNat 2 ≥ 2; decide
  have hm : Strings.stringsApply names m (strCode .stringRef) =
      if !(isKind m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) K_STRING &&
          isFix (fa m.heap m.args)) then fail m (S_ERROR + M_TYPE) 0
      else if fixVal (fa m.heap m.args) < 0 || (fixVal (fa m.heap m.args)).toUInt64 ≥
          (if isKind m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) K_STRING &&
              isFix (fa m.heap m.args) then
            fa m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) else 0) then
        fail m (S_ERROR + M_INDEX) 0
      else
        { m with
          val := mkChar (stringByte m.heap
            (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)
            (fixVal (fa m.heap m.args)).toUInt64)
          mode := RETURN } := rfl
  rw [hm, ite_eq_left h2]
  generalize fa m.heap (fb m.heap m.args) = wy at hy
  generalize fa m.heap m.args = wx at hx
  rw [Str.isString_eq hy, Str.isFix_eq hx]
  cases hab : Str.isStrVal a && Str.isIntVal b with
  | false =>
    rw [stringRef_wrong k s a b hab]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tag', ls, mu, rfl⟩ : ∃ tag' ls mu, a = .str tag' ls mu := by
      cases a <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hab
    obtain ⟨n, rfl⟩ : ∃ n, b = .int n := by
      cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hab
    obtain ⟨hxw, h1, h2'⟩ := Str.int_inv hx
    subst hxw
    obtain ⟨_, _, _, -, -, hrd, hasc, hmap⟩ := hy.strRead he.store
    have h32 := hrd.lt
    rw [chars_length] at h32
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [fixVal_fixWord h1 h2', hrd.len, chars_length, index_test h1 h2' h32]
    have hs2 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringRef [.str tag' ls mu, .int n] k s =
        match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .stringRef [.str tag' ls mu, .int n] s with
        | .ok (v, s) => .ret v k s
        | .error f => .fault f := rfl
    have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .stringRef [.str tag' ls mu, .int n] s =
        if 0 ≤ n ∧ n < ls.length then .ok (s.read (ls.getD n.toNat 0), s)
        else .error (.error .index) := rfl
    rw [hs2, hsim]
    by_cases hin : 0 ≤ n ∧ n < ls.length
    · rw [ite_eq_left hin]
      simp only [decide_eq_true hin, Bool.not_true, Bool.false_eq_true, ite_false]
      have hj : n.toNat < ls.length := by omega
      have hj' : n.toNat < (Demos.Scheme.Semantics.Strings.chars s ls).length := by
        rw [chars_length]; exact hj
      rw [int64_ofInt_toUInt64 hin.1 h2', hrd.stringByte hj', read_getD hmap hj]
      have hmem : (Demos.Scheme.Semantics.Strings.chars s ls)[n.toNat]! ∈
          Demos.Scheme.Semantics.Strings.chars s ls := by
        rw [getElem!_pos (Demos.Scheme.Semantics.Strings.chars s ls) n.toNat hj']
        exact List.getElem_mem _
      exact Str.ret hk he (.char (hasc _ hmem)) hw
    · rw [ite_eq_right hin]
      simp only [decide_eq_false hin, Bool.not_false, ite_true]
      exact Str.index he hw

/-! ## `string-set!` -/

/-- `string-set!` of arguments other than a string, an exact integer, and a character is an error
of type. -/
theorem stringSet_wrong (k : List Frame) (s : State) :
    ∀ a b c : Val, (Str.isStrVal a && Str.isIntVal b && Str.isCharVal c) = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .stringSet
        [a, b, c] k s = .fault (.error .wrongType) := by
  intro a b c habc
  cases a <;> try rfl
  cases b <;> try rfl
  cases c <;> first | rfl | simp [Str.isStrVal, Str.isIntVal, Str.isCharVal] at habc

theorem str_stringSet : StrSim .stringSet := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨a, b, c, rfl⟩ := Str.three rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hz, hy, hx⟩ := Str.args3 ha
  have h2 : m.nargs ≥ 2 := by rw [hn]; show UInt64.ofNat 3 ≥ 2; decide
  have h3 : (m.nargs == 3) = true := by rw [hn]; show (UInt64.ofNat 3 == 3) = true; decide
  have hm : Strings.stringsApply names m (strCode .stringSet) =
      if !(isKind m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
          K_STRING && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) &&
          isChar (fa m.heap m.args)) then
        fail m (S_ERROR + M_TYPE) 0
      else if fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) < 0 ||
          (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 ≥
          (if isKind m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
              K_STRING && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) &&
              isChar (fa m.heap m.args) then
            fa m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
          else 0) then
        fail m (S_ERROR + M_INDEX) 0
      else if !isMutable m.heap
          (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0) then
        fail m (S_ERROR + M_IMMUTABLE) 0
      else
        { Strings.setChunkByte m
            (Strings.chunkAt m.heap
              (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
              (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64)
            ((fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 % 24)
            (charCode (fa m.heap m.args)) with
          val := UNSPEC
          mode := RETURN } := rfl
  rw [hm, ite_eq_left h2, h3, ite_eq_left rfl]
  generalize fa m.heap (fb m.heap (fb m.heap m.args)) = wz at hz
  generalize fa m.heap (fb m.heap m.args) = wy at hy
  generalize fa m.heap m.args = wx at hx
  rw [Str.isString_eq hz, Str.isFix_eq hy, Str.isChar_eq hx]
  cases habc : Str.isStrVal a && Str.isIntVal b && Str.isCharVal c with
  | false =>
    rw [stringSet_wrong k s a b c habc]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tag', ls, mu, rfl⟩ : ∃ tag' ls mu, a = .str tag' ls mu := by
      cases a <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at habc
    obtain ⟨n, rfl⟩ : ∃ n, b = .int n := by
      cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at habc
    obtain ⟨ch, rfl⟩ : ∃ ch, c = .char ch := by
      cases c <;> first | exact ⟨_, rfl⟩ | simp [Str.isCharVal] at habc
    obtain ⟨hyw, h1, h2'⟩ := Str.int_inv hy
    subst hyw
    obtain ⟨hxw, hch⟩ := Str.char_inv hx
    subst hxw
    obtain ⟨i, cs, hs, -, hls, hrd, -, -⟩ := hz.strRead he.store
    have h32 := hrd.lt
    rw [chars_length] at h32
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [fixVal_fixWord h1 h2', hrd.len, chars_length, index_test h1 h2' h32, hs.isMutable]
    have hs2 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringSet [.str tag' ls mu, .int n, .char ch] k s =
        match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .stringSet [.str tag' ls mu, .int n, .char ch] s with
        | .ok (v, s) => .ret v k s
        | .error f => .fault f := rfl
    have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .stringSet [.str tag' ls mu, .int n, .char ch] s =
        if 0 ≤ n ∧ n < ls.length then
          (if mu then .ok (.unspecified, s.write (ls.getD n.toNat 0) (.char ch))
           else .error (.error .immutable))
        else .error (.error .index) := rfl
    rw [hs2, hsim]
    by_cases hin : 0 ≤ n ∧ n < ls.length
    · rw [ite_eq_left hin]
      simp only [decide_eq_true hin, Bool.not_true, Bool.false_eq_true, ite_false]
      cases mu with
      | false =>
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact Str.immutable he hw
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        have hj : n.toNat < ls.length := by omega
        have hcs : n.toNat / 24 < cs.length := by rw [hs.2.2.2.2.1]; omega
        have hmem : cs[n.toNat / 24]! ∈ cs := by
          rw [getElem!_pos cs _ hcs]; exact List.getElem_mem _
        obtain ⟨hct, hkind⟩ := hs.chunk hmem
        rw [strFlag_true] at hkind
        have hlt : cs[n.toNat / 24]! < 2 ^ 61 := by
          have := hs.1.2.2.2; have := hrd.chain.get_lt hcs; omega
        rw [int64_ofInt_toUInt64 hin.1 h2', chunkAt_eq hrd.chain hrd.first
            (by have := hrd.fits; rw [chars_length] at this; omega) (by omega),
          ofNat_mod24 (by omega), Str.charCode_charWord, getD_eq hj]
        have hl := hls n.toNat hj
        have hkp := keep_setChunkByte (t := m.top.toNat) hl (by omega) hlt hkind ch.toUInt64
        have hev := he.writeByte hT hl hkind hch
        exact StepEnd.io hw ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩,
          Or.inr ⟨⟨rfl, .unspecified, hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp
            (Grows.refl φ m.heap _) le_rfl hr) hkp (Grows.refl φ m.heap _) le_rfl,
            hev.of_regs _ _⟩, by show room m ≤ room m + _; omega,
            StepNew.of_set_pad (he.map.below _ _ _ hl rfl)
              (by rw [setChunkByte_eq m hlt (by omega)]) rfl
              (SymsAssigned.of_set_kind (by rw [setChunkByte_eq m hlt (by omega)])
                (Slot.set_kind _ _ _))
              (VecPadAll.of_set_str he.links ⟨hs.1.2.1, hs.1.2.2.1⟩
                (by rw [hs.2.1]; exact kindByte_flagged _ _ (by decide)) hs.2.2.2.2.2 hcs
                (by rw [setChunkByte_eq m hlt (by omega)]) rfl
                ⟨Slot.set_kind _ _ _, Slot.set_a _ (by simp) _⟩)⟩⟩
    · rw [ite_eq_right hin]
      simp only [decide_eq_false hin, Bool.not_false, ite_true]
      exact Str.index he hw

/-! ## Comparisons of strings -/

/-- A comparison of arguments other than two strings is an error of type. -/
theorem stringCompare_wrong (ci : Bool) (r : Demos.Scheme.Semantics.Strings.Order)
    (k : List Frame) (s : State) :
    ∀ a b : Val, (Str.isStrVal a && Str.isStrVal b) = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        (.stringCompare ci r) [a, b] k s = .fault (.error .wrongType) := by
  intro a b hab
  cases a <;> try rfl
  cases b <;> first | rfl | simp [Str.isStrVal] at hab

theorem str_stringCompare (ci : Bool) (r : Demos.Scheme.Semantics.Strings.Order) :
    StrSim (.stringCompare ci r) := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨a, b, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hy, hx⟩ := Str.args2 ha
  have h2 : m.nargs ≥ 2 := by rw [hn]; show UInt64.ofNat 2 ≥ 2; decide
  have hm : Strings.stringsApply names m (strCode (.stringCompare ci r)) =
      if !isKind m.heap (fa m.heap m.args) K_STRING ||
          !isKind m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) K_STRING then
        fail m (S_ERROR + M_TYPE) 0
      else
        { m with
          val := boolV (Strings.holds (orderCode r)
            (Strings.compareStrings m.heap
              (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) (fa m.heap m.args) ci))
          mode := RETURN } := by
    cases ci <;> cases r <;> rfl
  rw [hm, ite_eq_left h2]
  generalize fa m.heap (fb m.heap m.args) = wy at hy
  generalize fa m.heap m.args = wx at hx
  rw [Str.isString_eq hy, Str.isString_eq hx]
  cases hab : Str.isStrVal a && Str.isStrVal b with
  | false =>
    have hc : (!Str.isStrVal b || !Str.isStrVal a) = true := by
      rcases Bool.and_eq_false_iff.mp hab with h | h <;> simp [h]
    rw [stringCompare_wrong ci r k s a b hab, ite_eq_left hc]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨t1, l1, m1, rfl⟩ : ∃ t1 l1 m1, a = .str t1 l1 m1 := by
      cases a <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hab
    obtain ⟨t2, l2, m2, rfl⟩ : ∃ t2 l2 m2, b = .str t2 l2 m2 := by
      cases b <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hab
    obtain ⟨_, _, _, -, -, hr1, -, -⟩ := hy.strRead he.store
    obtain ⟨_, _, _, -, -, hr2, -, -⟩ := hx.strRead he.store
    rw [compareStrings_eq hr1 hr2 ci, holds_ordCode]
    simp only [Str.isStrVal, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
    exact Str.retBool hk he hw _

end Demos.Scheme.Refinement
