module

public import Demos.Scheme.Refinement.StrBase

@[expose] public section

/-! The procedures of characters (§6.6) and the predicates `symbol?` (§6.4) and `string?` (§6.7):
`StrSim` for each.  They read their arguments and allocate nothing: the machine's `applyChars`,
`applySymbols`, and `applyStringReads` test the kind of an argument's word and return a boolean, a
character, or a fixnum, or signal an error of type.  The machine's tests and conversions of bytes
agree with the reference's on the ASCII bytes, which a kernel check of the 128 bytes states. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Bytes -/

/-- The machine's tests and conversions of an ASCII byte against the reference's. -/
theorem char_table : ∀ n, n < 128 →
    isLetterB (UInt8.ofNat n).toUInt64 = Demos.Scheme.Semantics.isLetter (UInt8.ofNat n) ∧
    isDigitB (UInt8.ofNat n).toUInt64 = Demos.Scheme.Semantics.isDigit (UInt8.ofNat n) ∧
    Demos.Scheme.Machine.isWhite (UInt8.ofNat n).toUInt64 =
      Demos.Scheme.Semantics.isWhite (UInt8.ofNat n) ∧
    (65 ≤ (UInt8.ofNat n).toUInt64 && (UInt8.ofNat n).toUInt64 ≤ 90) =
      (65 ≤ UInt8.ofNat n && UInt8.ofNat n ≤ 90) ∧
    (97 ≤ (UInt8.ofNat n).toUInt64 && (UInt8.ofNat n).toUInt64 ≤ 122) =
      (97 ≤ UInt8.ofNat n && UInt8.ofNat n ≤ 122) ∧
    mkFix (UInt8.ofNat n).toUInt64.toInt64 = fixWord ((UInt8.ofNat n).toNat : Int) ∧
    (if 97 ≤ (UInt8.ofNat n).toUInt64 && (UInt8.ofNat n).toUInt64 ≤ 122 then
        (UInt8.ofNat n).toUInt64 - 32 else (UInt8.ofNat n).toUInt64) =
      (Demos.Scheme.Semantics.Strings.upcase (UInt8.ofNat n)).toUInt64 ∧
    Demos.Scheme.Semantics.Strings.upcase (UInt8.ofNat n) < 128 ∧
    foldByte (UInt8.ofNat n).toUInt64 = (Demos.Scheme.Semantics.fold (UInt8.ofNat n)).toUInt64 ∧
    Demos.Scheme.Semantics.fold (UInt8.ofNat n) < 128 := by
  decide +kernel

theorem char_facts (c : UInt8) (hc : c < 128) :
    isLetterB c.toUInt64 = Demos.Scheme.Semantics.isLetter c ∧
    isDigitB c.toUInt64 = Demos.Scheme.Semantics.isDigit c ∧
    Demos.Scheme.Machine.isWhite c.toUInt64 = Demos.Scheme.Semantics.isWhite c ∧
    (65 ≤ c.toUInt64 && c.toUInt64 ≤ 90) = (65 ≤ c && c ≤ 90) ∧
    (97 ≤ c.toUInt64 && c.toUInt64 ≤ 122) = (97 ≤ c && c ≤ 122) ∧
    mkFix c.toUInt64.toInt64 = fixWord (c.toNat : Int) ∧
    (if 97 ≤ c.toUInt64 && c.toUInt64 ≤ 122 then c.toUInt64 - 32 else c.toUInt64) =
      (Demos.Scheme.Semantics.Strings.upcase c).toUInt64 ∧
    Demos.Scheme.Semantics.Strings.upcase c < 128 ∧
    foldByte c.toUInt64 = (Demos.Scheme.Semantics.fold c).toUInt64 ∧
    Demos.Scheme.Semantics.fold c < 128 := by
  have := char_table c.toNat (UInt8.lt_iff_toNat_lt.mp hc)
  simp only [UInt8.ofNat_toNat] at this
  exact this

/-- The characters below `n` that `integer->char` returns for an exact integer `n` from 0 below
128. -/
theorem int_char_table : ∀ n : Nat, n < 128 →
    mkChar (Int64.ofInt (n : Int)).toUInt64 = charWord (n : Int).toNat.toUInt8 ∧
      (n : Int).toNat.toUInt8 < 128 := by
  decide +kernel

/-- The machine's order of two bytes, 0, 1, or 2 for `.lt`, `.eq`, and `.gt`. -/
def ordCode : Ordering → UInt64
  | .lt => 0 | .eq => 1 | .gt => 2

theorem cmp_bytes (a b : UInt8) :
    (if a.toUInt64 < b.toUInt64 then (0 : UInt64) else if a.toUInt64 == b.toUInt64 then 1 else 2) =
      ordCode (Demos.Scheme.Semantics.Strings.compareByte a b) := by
  unfold Demos.Scheme.Semantics.Strings.compareByte
  have e1 : a.toUInt64 < b.toUInt64 ↔ a < b := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  have e2 : (a.toUInt64 == b.toUInt64) = (a == b) := by
    by_cases h : a = b
    · subst h; simp
    · have : a.toUInt64 ≠ b.toUInt64 := fun e => h (UInt8.toUInt64_inj.mp e)
      simp [h, this]
  by_cases h1 : a < b
  · simp only [e1, h1, ite_true]; rfl
  · simp only [e1, h1, ite_false, e2]
    cases a == b <;> rfl

theorem holds_ordCode (r : Demos.Scheme.Semantics.Strings.Order) (o : Ordering) :
    Strings.holds (orderCode r) (ordCode o) = r.holds o := by
  cases r <;> cases o <;> rfl

/-! ## One character -/

/-- A procedure of one character: the machine signals an error of type unless the argument is a
character, and otherwise returns the word `F` of its byte, which represents the reference's value
`G` of the character. -/
theorem str_char1 {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {tag : Loc}
    {op : Demos.Scheme.Semantics.Strings.Op} {v : Val} {k : List Frame} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World} (F : UInt64 → UInt64) (G : UInt8 → Val)
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim (.strings op))) [v] k s))
    (hw : WorldRep src m w)
    (hm : Strings.stringsApply names m (strCode op) =
      if !isChar (fa m.heap m.args) then fail m (S_ERROR + M_TYPE) 0
      else { m with val := F (charCode (fa m.heap m.args)), mode := RETURN })
    (hr : ∀ c, Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op
      [.char c] k s = .ret (G c) k s)
    (hr' : ∀ v, Str.isCharVal v = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op [v] k s =
        .fault (.error .wrongType))
    (hFG : ∀ c : UInt8, c < 128 → ValRep φ m.heap m.top.toNat T (F c.toUInt64) (G c)) :
    StepEndIO strCost T src φ m (Strings.stringsApply names m (strCode op))
      (.apply (.proc tag (.prim (.strings op))) [v] k s) w
      (Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op [v] k s,
        w) := by
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  rw [hm]
  cases hv : Str.isCharVal v with
  | true =>
    obtain ⟨c, rfl⟩ : ∃ c, v = .char c := by
      cases v <;> first | exact ⟨_, rfl⟩ | simp [Str.isCharVal] at hv
    obtain ⟨hxw, hc128⟩ := Str.char_inv hx
    rw [hxw, Str.isChar_charWord, Str.charCode_charWord, hr]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact Str.ret hk he (hFG c hc128) hw
  | false =>
    rw [Str.isChar_eq hx, hv, hr' v hv]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw

theorem str_isAlphabetic : StrSim .isAlphabetic := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => boolV (isLetterB c))
    (fun c => .bool (Demos.Scheme.Semantics.isLetter c))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).1]; exact .bool _)

theorem str_isNumeric : StrSim .isNumeric := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => boolV (isDigitB c)) (fun c => .bool (Demos.Scheme.Semantics.isDigit c))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.1]; exact .bool _)

theorem str_isWhitespace : StrSim .isWhitespace := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => boolV (Demos.Scheme.Machine.isWhite c))
    (fun c => .bool (Demos.Scheme.Semantics.isWhite c))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.1]; exact .bool _)

theorem str_isUpperCase : StrSim .isUpperCase := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => boolV (65 ≤ c && c ≤ 90)) (fun c => .bool (65 ≤ c && c ≤ 90))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.2.1]; exact .bool _)

theorem str_isLowerCase : StrSim .isLowerCase := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => boolV (97 ≤ c && c ≤ 122)) (fun c => .bool (97 ≤ c && c ≤ 122))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.2.2.1]; exact .bool _)

theorem str_charToInteger : StrSim .charToInteger := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => mkFix c.toInt64) (fun c => .int c.toNat)
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.2.2.2.1]
      have := count_int (n := c.toNat) (by have := UInt8.lt_iff_toNat_lt.mp hc; simp at this; omega)
      exact .int this.1 this.2)

theorem str_charUpcase : StrSim .charUpcase := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => mkChar (if 97 ≤ c && c ≤ 122 then c - 32 else c))
    (fun c => .char (Demos.Scheme.Semantics.Strings.upcase c))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.2.2.2.2.1]
      exact .char (char_facts c hc).2.2.2.2.2.2.2.1)

theorem str_charDowncase : StrSim .charDowncase := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  exact str_char1 (fun c => mkChar (foldByte c))
    (fun c => .char (Demos.Scheme.Semantics.fold c))
    hc hw rfl (fun _ => rfl)
    (fun v hv => by cases v <;> first | rfl | simp [Str.isCharVal] at hv)
    (fun c hc => by
      rw [(char_facts c hc).2.2.2.2.2.2.2.2.1]
      exact .char (char_facts c hc).2.2.2.2.2.2.2.2.2)

/-! ## Predicates -/

theorem str_isChar : StrSim .isChar := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .isChar) =
      { m with val := boolV (isChar (fa m.heap m.args)), mode := RETURN } := rfl
  have hr : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .isChar
      [v] k s = .ret (.bool (Str.isCharVal v)) k s := by
    cases v <;> rfl
  rw [hm, Str.isChar_eq (Str.arg1 ha), hr]
  exact Str.retBool hk he hw _

theorem str_isSymbol : StrSim .isSymbol := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .isSymbol) =
      { m with val := boolV (isKind m.heap (fa m.heap m.args) K_SYMBOL), mode := RETURN } := rfl
  have hr : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .isSymbol
      [v] k s = .ret (.bool (Str.isSymVal v)) k s := by
    cases v <;> rfl
  rw [hm, Str.isSymbol_eq (Str.arg1 ha), hr]
  exact Str.retBool hk he hw _

theorem str_isString : StrSim .isString := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .isString) =
      { m with val := boolV (isKind m.heap (fa m.heap m.args) K_STRING), mode := RETURN } := rfl
  have hr : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .isString
      [v] k s = .ret (.bool (Str.isStrVal v)) k s := by
    cases v <;> rfl
  rw [hm, Str.isString_eq (Str.arg1 ha), hr]
  exact Str.retBool hk he hw _

/-! ## `integer->char` -/

theorem toInt_ofInt_fix {n : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) : (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  simp only [Int.bmod, Int64.size]
  split_ifs <;> omega

theorem str_integerToChar : StrSim .integerToChar := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm : Strings.stringsApply names m (strCode .integerToChar) =
      if isFix (fa m.heap m.args) && 0 ≤ fixVal (fa m.heap m.args) &&
          fixVal (fa m.heap m.args) < 128 then
        { m with val := mkChar (fixVal (fa m.heap m.args)).toUInt64, mode := RETURN }
      else fail m (S_ERROR + M_TYPE) 0 := rfl
  rw [hm]
  cases hv : Str.isIntVal v with
  | true =>
    obtain ⟨n, rfl⟩ : ∃ n, v = .int n := by
      cases v <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hv
    obtain ⟨hxw, h1, h2⟩ := Str.int_inv hx
    have hfix : isFix (fixWord n) = true := by unfold isFix; rw [tag_fixWord]; rfl
    have ht := toInt_ofInt_fix h1 h2
    rw [hxw, hfix, fixVal_fixWord h1 h2]
    have e0 : (0 ≤ Int64.ofInt n) ↔ 0 ≤ n := by
      rw [Int64.le_iff_toInt_le, ht]; exact Iff.rfl
    have e1 : (Int64.ofInt n < 128) ↔ n < 128 := by
      rw [Int64.lt_iff_toInt_lt, ht]; exact Iff.rfl
    have hs : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .integerToChar [.int n] k s =
        match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .integerToChar [.int n] s with
        | .ok (v, s) => .ret v k s
        | .error f => .fault f := rfl
    have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .integerToChar [.int n] s =
        if 0 ≤ n ∧ n < 128 then .ok (.char n.toNat.toUInt8, s)
        else .error (.error .wrongType) := rfl
    rw [hs, hsim]
    by_cases hr : 0 ≤ n ∧ n < 128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      simp only [decide_eq_true (e0.mpr hr.1), decide_eq_true (e1.mpr hr.2), Bool.and_self,
        ite_true]
      obtain ⟨j, rfl⟩ : ∃ j : Nat, n = j := ⟨n.toNat, (Int.toNat_of_nonneg hr.1).symm⟩
      obtain ⟨hw', hlt⟩ := int_char_table j (by omega)
      rw [hw']
      exact Str.ret hk he (.char hlt) hw
    · have hb : (decide (0 ≤ Int64.ofInt n) && decide (Int64.ofInt n < 128)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h0 : 0 ≤ n
        · exact Or.inr (decide_eq_false fun h => hr ⟨h0, e1.mp h⟩)
        · exact Or.inl (decide_eq_false fun h => h0 (e0.mp h))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      simp only [Bool.true_and, hb, Bool.false_eq_true, ite_false]
      exact Str.wrongType he hw
  | false =>
    rw [Str.isFix_eq hx, hv]
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .integerToChar [v] k s = .fault (.error .wrongType) := by
      cases v <;> first | rfl | simp [Str.isIntVal] at hv
    rw [href]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    exact Str.wrongType he hw

/-! ## Comparisons of characters -/

theorem str_charCompare (ci : Bool) (r : Demos.Scheme.Semantics.Strings.Order) :
    StrSim (.charCompare ci r) := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨a, b, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hy, hx⟩ := Str.args2 ha
  have hm : Strings.stringsApply names m (strCode (.charCompare ci r)) =
      if !isChar (fa m.heap m.args) ||
          !isChar (if m.nargs == 2 then fa m.heap (fb m.heap m.args) else 0) then
        fail m (S_ERROR + M_TYPE) 0
      else
        { m with
          val := boolV (Strings.holds (orderCode r)
            (if (if ci then foldByte (charCode (if m.nargs == 2 then fa m.heap (fb m.heap m.args)
                  else 0)) else charCode (if m.nargs == 2 then fa m.heap (fb m.heap m.args)
                  else 0)) <
                (if ci then foldByte (charCode (fa m.heap m.args))
                  else charCode (fa m.heap m.args)) then 0
             else if (if ci then foldByte (charCode (if m.nargs == 2 then
                  fa m.heap (fb m.heap m.args) else 0)) else charCode (if m.nargs == 2 then
                  fa m.heap (fb m.heap m.args) else 0)) ==
                (if ci then foldByte (charCode (fa m.heap m.args))
                  else charCode (fa m.heap m.args)) then 1
             else 2))
          mode := RETURN } := by
    cases ci <;> cases r <;> rfl
  have h2 : (m.nargs == 2) = true := by rw [hn]; rfl
  rw [hm]
  simp only [h2, ite_true]
  cases hva : Str.isCharVal a with
  | true =>
    cases hvb : Str.isCharVal b with
    | true =>
      obtain ⟨ca, rfl⟩ : ∃ c, a = .char c := by
        cases a <;> first | exact ⟨_, rfl⟩ | simp [Str.isCharVal] at hva
      obtain ⟨cb, rfl⟩ : ∃ c, b = .char c := by
        cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isCharVal] at hvb
      obtain ⟨hxa, ha128⟩ := Str.char_inv hy
      obtain ⟨hxb, hb128⟩ := Str.char_inv hx
      rw [hxa, hxb, Str.isChar_charWord, Str.isChar_charWord, Str.charCode_charWord,
        Str.charCode_charWord]
      have hkey : ∀ c : UInt8, c < 128 →
          (if ci then foldByte c.toUInt64 else c.toUInt64) =
            (Demos.Scheme.Semantics.Strings.key ci c).toUInt64 := by
        intro c hc
        cases ci
        · rfl
        · exact (char_facts c hc).2.2.2.2.2.2.2.2.1
      rw [hkey ca ha128, hkey cb hb128, cmp_bytes, holds_ordCode]
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
      exact Str.retBool hk he hw _
    | false =>
      rw [Str.isChar_eq hx, hvb]
      have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
          (.charCompare ci r) [a, b] k s = .fault (.error .wrongType) := by
        cases a <;> try rfl
        cases b <;> first | rfl | simp [Str.isCharVal] at hvb
      rw [href]
      simp only [Bool.not_false, Bool.true_or, ite_true]
      exact Str.wrongType he hw
  | false =>
    rw [Str.isChar_eq hy, hva]
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        (.charCompare ci r) [a, b] k s = .fault (.error .wrongType) := by
      cases a <;> first | rfl | simp [Str.isCharVal] at hva
    rw [href]
    simp only [Bool.not_false, Bool.or_true, ite_true]
    exact Str.wrongType he hw

end Demos.Scheme.Refinement
