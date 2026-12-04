module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The special form `case` (§4.2.1, §7.3).  `expandCase` checks that the form has clauses and
that no atom occurs twice among their data (`caseDuplicate`, which `caseDuplicate_eq` and
`caseDupRef_eq` equate with the reference's `hasDupAtom` of the atoms of `caseData`), allocates a
cell for the chain of the clauses' thunks and a frame `X_CASE`, and expands the key.  `retCase`
receives the key's code and starts the walk of the clauses in mode `CASECL` under a frame
`X_CASEWALK` (`clause_walk`): `caseClause` checks each clause, allocates its thunk's node and its
cell in the chain, and walks its body with `list_walk`.  At the end of the walk `retCase` builds the
`cond` of §7.3 with `memv` (`caseBody_spec`) and the call of the `lambda` of the temporaries on the
key and the thunks (`case_final`).  `formSpec_case` states that the run reaches the end that the
reference's `expand` gives.  The code's literals are the clauses' data, which the `cond` quotes
(`dataFoot`), the key's literals, and the literals of the clauses' bodies in the thunks
(`seqFoot`).  These take disjoint slots of the form's representation (`clauses_within`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw)

namespace XCase

open scoped List

/-! ## The reference -/

/-- The elements of a datum's chain of pairs, up to the first tail that is no pair. -/
def cars : Datum → List Datum
  | .pair a d => a :: cars d
  | _ => []

/-- The first tail of a datum's chain of pairs that is no pair. -/
def tailOf : Datum → Datum
  | .pair _ d => tailOf d
  | d => d

theorem toList?_eq : ∀ X : Datum, X.toList? = if tailOf X = .nil then some (cars X) else none
  | .pair a d => by
    have ih := toList?_eq d
    rw [Datum.toList?, ih]
    by_cases h : tailOf d = .nil <;> simp [tailOf, cars, h]
  | .nil => rfl
  | .bool _ => rfl
  | .int _ => rfl
  | .char _ => rfl
  | .str _ => rfl
  | .sym _ => rfl
  | .vec _ => rfl

theorem cars_length_lt : ∀ X : Datum, (cars X).length < datumSize X
  | .pair a d => by
    have := cars_length_lt d; have := datumSize_pos a
    simp only [cars, datumSize, List.length_cons]; omega
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => by
    simp [cars, datumSize]

/-- Whether the test holds of some element of the chain and the tail after it. -/
def anySuffix (tst : Datum → Datum → Bool) : Datum → Bool
  | .pair a d => tst a d || anySuffix tst d
  | _ => false

/-- Whether the test holds of some clause `(d . s)` of the chain and the clauses after it; the
search stops at the first element that is no pair. -/
def anyClause (tst : Datum → Datum → Datum → Bool) : Datum → Bool
  | .pair (.pair d s) more => tst d s more || anyClause tst more
  | _ => false

/-- Whether an atom of the list occurs again later in it or in `later`. -/
def dupIn (later : List Datum) : List Datum → Bool
  | [] => false
  | a :: ys => (!a.compound && (ys.contains a || later.contains a)) || dupIn later ys

/-- The machine's duplicate check stated on data: a clause before the first element that is no
pair has a proper list of data in which an atom occurs again later or among the later clauses'
data. -/
def caseDupRef (R : Datum) : Bool :=
  anyClause (fun d _ more => (d.toList?).isSome && dupIn (Demos.Scheme.Semantics.caseData more)
    (cars d)) R

theorem anySuffix_eq_contains (a : Datum) :
    ∀ X : Datum, anySuffix (fun e _ => e == a) X = (cars X).contains a
  | .pair e d => by
    simp only [anySuffix, cars, List.contains_cons, anySuffix_eq_contains a d]
    by_cases h : e = a
    · subst h; simp
    · have h1 : (e == a) = false := by simp [h]
      have h2 : (a == e) = false := by simp [Ne.symm h]
      rw [h1, h2]
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => rfl

theorem anySuffix_eq_dupIn (L : List Datum) :
    ∀ X : Datum, anySuffix (fun a Y => !a.compound && ((cars Y).contains a || L.contains a)) X =
      dupIn L (cars X)
  | .pair e d => by simp only [anySuffix, cars, dupIn, anySuffix_eq_dupIn L d]
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => rfl

theorem getD_toList (d : Datum) :
    (d.toList?).getD [] = if (d.toList?).isSome then cars d else [] := by
  rw [toList?_eq d]; split <;> rfl

theorem anyClause_eq_caseData (a : Datum) :
    ∀ R : Datum, anyClause (fun d _ _ => (d.toList?).isSome && (cars d).contains a) R =
      (Demos.Scheme.Semantics.caseData R).contains a
  | .pair (.pair d s) more => by
    simp only [anyClause, Demos.Scheme.Semantics.caseData, List.contains_append,
      anyClause_eq_caseData a more, getD_toList d]
    split <;> simp_all
  | .pair .nil _ | .pair (.bool _) _ | .pair (.int _) _ | .pair (.char _) _ | .pair (.str _) _
  | .pair (.sym _) _ | .pair (.vec _) _ => rfl
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => rfl

theorem contains_atomsOf {a : Datum} (ha : a.compound = false) (l : List Datum) :
    (Demos.Scheme.Semantics.atomsOf l).contains a = l.contains a := by
  unfold Demos.Scheme.Semantics.atomsOf
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [ha]⟩⟩

theorem hasDup_append (L : List Datum) : ∀ D : List Datum,
    Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf (D ++ L)) =
      (dupIn L D || Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf L))
  | [] => by simp [dupIn]
  | a :: D => by
    have ih := hasDup_append L D
    cases hc : a.compound
    · have hf : Demos.Scheme.Semantics.atomsOf (a :: D ++ L) =
          a :: Demos.Scheme.Semantics.atomsOf (D ++ L) := by
        simp [Demos.Scheme.Semantics.atomsOf, hc]
      rw [hf, Demos.Scheme.Semantics.hasDupAtom, ih, contains_atomsOf hc, List.contains_append]
      simp only [dupIn, hc, Bool.not_false, Bool.true_and, Bool.or_assoc]
    · have hf : Demos.Scheme.Semantics.atomsOf (a :: D ++ L) =
          Demos.Scheme.Semantics.atomsOf (D ++ L) := by
        simp [Demos.Scheme.Semantics.atomsOf, hc]
      rw [hf, ih]
      simp only [dupIn, hc, Bool.not_true, Bool.false_and, Bool.false_or]

theorem caseDupRef_eq : ∀ R : Datum, caseDupRef R =
    Demos.Scheme.Semantics.hasDupAtom
      (Demos.Scheme.Semantics.atomsOf (Demos.Scheme.Semantics.caseData R))
  | .pair (.pair d s) more => by
    have ih := caseDupRef_eq more
    unfold caseDupRef at ih ⊢
    simp only [anyClause, Demos.Scheme.Semantics.caseData, hasDup_append, ih, getD_toList d]
    split <;> simp_all [dupIn]
  | .pair .nil _ | .pair (.bool _) _ | .pair (.int _) _ | .pair (.char _) _ | .pair (.str _) _
  | .pair (.sym _) _ | .pair (.vec _) _ => rfl
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => rfl

/-- The reference's expansion of `(case . rest)`. -/
def caseRef (rest : Datum) : Except SyntaxError Expr :=
  match rest with
  | .pair key clauses =>
    if clauses == .nil then .error (.badForm (kw "case"))
    else if Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf
        (Demos.Scheme.Semantics.caseData clauses)) then .error .duplicateDatum else
    match Demos.Scheme.Semantics.expand key, Demos.Scheme.Semantics.expandCase 1 clauses with
    | .ok k, .ok (thunks, body) =>
      .ok (Demos.Scheme.Semantics.letCore
        (.temp 0 :: (List.range thunks.length).map (fun i => .temp (i + 1))) (k :: thunks) [] body)
    | .error e, _ => .error e
    | _, .error e => .error e
  | _ => .error (.badForm (kw "case"))

theorem expand_case (rest : Datum) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "case")) rest) = caseRef rest := by
  have h1 : ¬ ((!Demos.Scheme.Semantics.isKeyword (kw "case")) = true) := by decide +kernel
  have h2 : ¬ ((kw "case" == kw "quote") = true) := by decide +kernel
  have h3 : ¬ ((kw "case" == kw "lambda") = true) := by decide +kernel
  have h4 : ¬ ((kw "case" == kw "if") = true) := by decide +kernel
  have h5 : ¬ ((kw "case" == kw "set!") = true) := by decide +kernel
  have h6 : ¬ ((kw "case" == kw "begin") = true) := by decide +kernel
  have h7 : ¬ ((kw "case" == kw "let") = true) := by decide +kernel
  have h8 : ¬ ((kw "case" == kw "letrec") = true) := by decide +kernel
  have h9 : ¬ ((kw "case" == kw "and") = true) := by decide +kernel
  have h10 : ¬ ((kw "case" == kw "or") = true) := by decide +kernel
  have h11 : ¬ ((kw "case" == kw "cond") = true) := by decide +kernel
  have h12 : (kw "case" == kw "case") = true := by decide +kernel
  rw [Demos.Scheme.Semantics.expand.eq_def]
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10,
    ite_eq_right h11, ite_eq_left h12]
  rfl

theorem kwCode_case : kwCode (kw "case") = KW_CASE := by decide +kernel

theorem kwCode_else {s : Sym} : kwCode s = KW_ELSE ↔ s = kw "else" := by
  constructor
  · intro h
    unfold kwCode at h
    cases hf : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
    | none => rw [hf] at h; exact absurd h (by decide)
    | some i =>
      rw [hf] at h
      have hi := List.findIdx?_eq_some_iff_findIdx_eq.mp hf
      have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
      have h8 : i = 8 := by
        have := congrArg UInt64.toNat h
        simp only [Option.map_some, Option.getD_some] at this
        rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
        exact by simpa [KW_ELSE] using this
      subst h8
      have hlt : Demos.Scheme.Semantics.keywords.findIdx (· == s) <
          Demos.Scheme.Semantics.keywords.length := by rw [hi.2]; exact hi.1
      have hp : (Demos.Scheme.Semantics.keywords[8]'(by decide) == s) = true := by
        have := List.findIdx_getElem (w := hlt)
        simpa [hi.2] using this
      have e8 : Demos.Scheme.Semantics.keywords[8]'(by decide) = kw "else" := by decide +kernel
      simp only [beq_iff_eq] at hp
      rw [← hp, e8]
  · rintro rfl; decide +kernel

/-- The data of a clause. -/
def clauseData : Datum → Datum
  | .pair d _ => d
  | _ => .nil

/-- The call of the thunk in temporary `i`, as `(begin (thunk))`. -/
def callThunk (i : Nat) : Expr :=
  Demos.Scheme.Semantics.beginCore [] (.app (Demos.Scheme.Semantics.tempVar i) [])

/-- The `cond` of a `case` with the clauses `cs` from the clause `i` (§7.3). -/
def caseCond (i : Nat) : List Datum → Expr
  | [] => .const .unspecified
  | c :: cs =>
    if clauseData c == .sym (kw "else") then callThunk i
    else .ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
      Demos.Scheme.Semantics.quoteCore (clauseData c)]) (callThunk i) (caseCond (i + 1) cs)

theorem expandCase_nil (i : Nat) :
    Demos.Scheme.Semantics.expandCase i .nil = .ok ([], .const .unspecified) := by
  simp [Demos.Scheme.Semantics.expandCase]

theorem expandCase_clause (i : Nat) (data seq more : Datum) :
    Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) =
      if data == .sym (kw "else") then
        if more == .nil then
          match Demos.Scheme.Semantics.expandBody (kw "case") seq with
          | .ok (cs, l) => .ok ([.lam [] none cs l], callThunk i)
          | .error e => .error e
        else .error (.badForm (kw "case"))
      else if data.toList?.isNone then .error (.badForm (kw "case"))
      else match Demos.Scheme.Semantics.expandBody (kw "case") seq,
          Demos.Scheme.Semantics.expandCase (i + 1) more with
        | .ok (cs, l), .ok (ts, rest) =>
          .ok (.lam [] none cs l :: ts,
            .ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
              Demos.Scheme.Semantics.quoteCore data]) (callThunk i) rest)
        | .error e, _ => .error e
        | _, .error e => .error e := by
  rw [Demos.Scheme.Semantics.expandCase.eq_def]
  rfl

theorem expandCase_other (i : Nat) (R : Datum) (h1 : R ≠ .nil)
    (h2 : ∀ d s more, R ≠ .pair (.pair d s) more) :
    Demos.Scheme.Semantics.expandCase i R = .error (.badForm (kw "case")) := by
  rw [Demos.Scheme.Semantics.expandCase.eq_def]
  rcases R with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | ⟨d, s⟩ | _, more⟩ | _
  all_goals first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)

/-- When the reference expands the clauses `R`: the `cond` is `caseCond`, there is one thunk for
each clause, `R` is a proper list, and each clause is a pair. -/
theorem expandCase_ok : ∀ (R : Datum) (i : Nat) (ts : List Expr) (body : Expr),
    Demos.Scheme.Semantics.expandCase i R = .ok (ts, body) →
    body = caseCond i (cars R) ∧ ts.length = (cars R).length ∧ tailOf R = .nil ∧
      ∀ c ∈ cars R, ∃ d s, c = .pair d s
  | .nil, i, ts, body, h => by
    rw [expandCase_nil] at h; cases h; simp [caseCond, cars, tailOf]
  | .pair (.pair data seq) more, i, ts, body, h => by
    rw [expandCase_clause] at h
    by_cases he : data = .sym (kw "else")
    · have he' : (data == .sym (kw "else")) = true := by simp [he]
      rw [ite_eq_left he'] at h
      by_cases hm : more = .nil
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases hb : Demos.Scheme.Semantics.expandBody (kw "case") seq with
        | error e => rw [hb] at h; cases h
        | ok p =>
          obtain ⟨cs, l⟩ := p
          rw [hb] at h; cases h
          refine ⟨?_, rfl, rfl, ?_⟩
          · simp [caseCond, cars, clauseData, he']
          · intro c hc; simp only [cars, List.mem_singleton] at hc; exact ⟨_, _, hc⟩
      · rw [ite_eq_right (by simpa using hm)] at h; cases h
    · have he' : (data == .sym (kw "else")) = false := by simp [he]
      rw [ite_eq_right (by simp [he'])] at h
      by_cases hl : data.toList?.isNone
      · rw [ite_eq_left hl] at h; cases h
      · rw [ite_eq_right hl] at h
        cases hb : Demos.Scheme.Semantics.expandBody (kw "case") seq with
        | error e => rw [hb] at h; cases h
        | ok p =>
          obtain ⟨cs, l⟩ := p
          cases hr : Demos.Scheme.Semantics.expandCase (i + 1) more with
          | error e => rw [hb, hr] at h; cases h
          | ok q =>
            obtain ⟨ts', rest⟩ := q
            rw [hb, hr] at h; cases h
            obtain ⟨h1, h2, h3, h4⟩ := expandCase_ok more (i + 1) ts' rest hr
            refine ⟨?_, by simp [cars, h2], by simpa [tailOf] using h3, ?_⟩
            · simp [caseCond, cars, clauseData, he', h1]
            · intro c hc
              simp only [cars, List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact ⟨_, _, rfl⟩
              · exact h4 c hc
  | .pair .nil _, i, ts, body, h | .pair (.bool _) _, i, ts, body, h
  | .pair (.int _) _, i, ts, body, h | .pair (.char _) _, i, ts, body, h
  | .pair (.str _) _, i, ts, body, h | .pair (.sym _) _, i, ts, body, h
  | .pair (.vec _) _, i, ts, body, h | .bool _, i, ts, body, h | .int _, i, ts, body, h
  | .char _, i, ts, body, h | .str _, i, ts, body, h | .sym _, i, ts, body, h
  | .vec _, i, ts, body, h => by
    rw [expandCase_other _ _ (by simp) (by simp)] at h; cases h

/-- The reference's body against `expandList`: the first error, the error `badForm` of a list that
is no proper list, or the commands and the last expression of the list's codes. -/
theorem expandBody_list (k : Sym) : ∀ (a rest : Datum),
    (∀ e, expandList (.pair a rest) = .error e →
      Demos.Scheme.Semantics.expandBody k (.pair a rest) = .error e) ∧
    (∀ es, expandList (.pair a rest) = .ok (es, false) →
      Demos.Scheme.Semantics.expandBody k (.pair a rest) = .error (.badForm k)) ∧
    (∀ es, expandList (.pair a rest) = .ok (es, true) →
      ∃ cs l, Demos.Scheme.Semantics.expandBody k (.pair a rest) = .ok (cs, l) ∧ cs ++ [l] = es)
  | a, .nil => by
    refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩ <;>
      cases ha : Demos.Scheme.Semantics.expand a <;>
      simp_all [expandList, Demos.Scheme.Semantics.expandBody]
  | a, .pair b r => by
    obtain ⟨i1, i2, i3⟩ := expandBody_list k b r
    have hb : Demos.Scheme.Semantics.expandBody k (.pair a (.pair b r)) =
        match Demos.Scheme.Semantics.expand a, Demos.Scheme.Semantics.expandBody k (.pair b r) with
        | .ok x, .ok (cs, l) => .ok (x :: cs, l)
        | .error err, _ => .error err
        | _, .error err => .error err := by
      rw [Demos.Scheme.Semantics.expandBody.eq_def]
      rfl
    have hl : expandList (.pair a (.pair b r)) =
        match Demos.Scheme.Semantics.expand a, expandList (.pair b r) with
        | .ok x, .ok (xs, p) => .ok (x :: xs, p)
        | .error e, _ => .error e
        | _, .error e => .error e := by
      rw [expandList]
      rfl
    rw [hb, hl]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e' => simp
    | ok x =>
      cases hr : expandList (.pair b r) with
      | error e' => simp [i1 _ hr]
      | ok q =>
        obtain ⟨xs, p⟩ := q
        cases p
        · simp [i2 _ hr]
        · obtain ⟨cs, l, hcs, hes⟩ := i3 _ hr
          simp [hcs, ← hes]
  | a, .bool _ | a, .int _ | a, .char _ | a, .str _ | a, .sym _ | a, .vec _ => by
    refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩ <;>
      cases ha : Demos.Scheme.Semantics.expand a <;>
      simp_all [expandList, Demos.Scheme.Semantics.expandBody]

/-! ## The machine's walks over data -/

/-- The tag of a datum's word. -/
def datumTag : Datum → UInt64
  | .bool _ => 2
  | .int _ => 0
  | .char _ => 3
  | .nil => 2
  | _ => 1

theorem tag_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d) :
    w &&& 7 = datumTag d := by
  cases hd with
  | bool b => exact tag_boolV b
  | int _ _ => exact tag_fixWord _
  | char _ => exact tag_charWord _
  | nil => rfl
  | sym hs => obtain ⟨i, ho, _⟩ := hs; rw [ho.1]; exact tag_ref ho.lt
  | str hs _ => rw [hs.1.1]; exact tag_ref hs.1.lt
  | pair ho _ _ _ => rw [ho.1]; exact tag_ref ho.lt
  | vec hs _ => rw [hs.1.1]; exact tag_ref hs.1.lt

theorem isAtom_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d) :
    isAtomDatum h w = !d.compound := by
  unfold isAtomDatum isRef
  rw [tag_datum hd, isKind_datum hd]
  cases d <;> rfl

theorem symLift {h : Array Slot} {t T : Nat} {w : UInt64} {s : Sym} (hs : SymObj h t w s)
    (ht : t ≤ T) : SymObj h T w s :=
  hs.keep (Keep.refl (fun _ => none) _ _) ht

/-- A word that represents an atom represents no other datum. -/
theorem atom_inj {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T) {w w' : UInt64}
    {a e : Datum} (ha : DatumRep h t w a) (hac : a.compound = false) (he : DatumRep h t w' e)
    (hw : w' = w) : e = a := by
  have ht : datumTag e = datumTag a := by rw [← tag_datum he, ← tag_datum ha, hw]
  have hk : datumKind e = datumKind a := by rw [← he.kindAt, ← ha.kindAt, hw]
  cases a with
  | bool b =>
    cases e with
    | bool b' =>
      cases ha; cases he
      cases b <;> cases b' <;> simp_all [boolV] <;> exact absurd hw (by decide)
    | nil => cases ha; cases he; cases b <;> exact absurd hw (by decide)
    | _ => simp [datumTag] at ht
  | int n =>
    cases e with
    | int n' =>
      cases ha with
      | int h1 h2 => cases he with
        | int h1' h2' => rw [(fixWord_inj h1' h2' h1 h2).mp hw]
    | _ => simp [datumTag] at ht
  | char c =>
    cases e with
    | char c' => cases ha; cases he; rw [charWord_inj.mp hw]
    | _ => simp [datumTag] at ht
  | nil =>
    cases e with
    | nil => rfl
    | bool b' => cases ha; cases he; cases b' <;> exact absurd hw (by decide)
    | _ => simp [datumTag] at ht
  | sym s =>
    cases e with
    | sym s' =>
      cases ha with
      | sym hs => cases he with
        | sym hs' => rw [((symLift hs' htT).eq_iff hu (symLift hs htT)).mp hw]
    | str _ | pair _ _ | vec _ => simp [datumKind, K_SYMBOL, K_STRING, K_PAIR, K_VECTOR] at hk
    | _ => simp [datumTag] at ht
  | str _ | pair _ _ | vec _ => simp [Datum.compound] at hac

/-- Two words of one atom are one word. -/
theorem atom_det {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T) {w w' : UInt64}
    {a : Datum} (ha : DatumRep h t w a) (hac : a.compound = false) (he : DatumRep h t w' a) :
    w' = w := by
  cases a with
  | bool b => cases ha; cases he; rfl
  | int n => cases ha; cases he; rfl
  | char c => cases ha; cases he; rfl
  | nil => cases ha; cases he; rfl
  | sym s =>
    cases ha with
    | sym hs => cases he with
      | sym hs' => exact ((symLift hs' htT).eq_iff hu (symLift hs htT)).mpr rfl
  | str _ | pair _ _ | vec _ => simp [Datum.compound] at hac

theorem atom_word {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T) {w w' : UInt64}
    {a e : Datum} (ha : DatumRep h t w a) (hac : a.compound = false) (he : DatumRep h t w' e) :
    (w' == w) = (e == a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨atom_inj hu htT ha hac he, fun e' => by subst e'; exact atom_det hu htT ha hac he⟩

theorem fa_pair {h : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) : DatumRep h t (fa h w) a ∧ DatumRep h t (fb h w) d := by
  obtain ⟨i, n, ho, _, ha, hb⟩ := hd.pair_inv
  rw [ho.1, fa_at h ho.lt, fb_at h ho.lt]
  exact ⟨ha, hb⟩

theorem go_found {P : UInt64 → Bool} {step : UInt64 × Bool → UInt64 × Bool} :
    ∀ (F : Nat) (w : UInt64),
      (LeanExe.repeatWhile.go (fun u : UInt64 × Bool => !u.2 && P u.1) step F (w, true)).2 = true
  | 0, _ => rfl
  | _ + 1, _ => by simp [LeanExe.repeatWhile.go]

theorem go_found2 {P Q : UInt64 → Bool} {step : UInt64 × Bool → UInt64 × Bool} :
    ∀ (F : Nat) (w : UInt64),
      (LeanExe.repeatWhile.go (fun u : UInt64 × Bool => !u.2 && P u.1 && Q u.1) step F
        (w, true)).2 = true
  | 0, _ => rfl
  | _ + 1, _ => by simp [LeanExe.repeatWhile.go]

/-- The machine's search along a chain of pairs, against `anySuffix`. -/
theorem search_go {h : Array Slot} {t : Nat} (test : UInt64 → Bool)
    (tst : Datum → Datum → Bool) (B : Nat)
    (htest : ∀ w' a Y, DatumRep h t w' (.pair a Y) → datumSize (.pair a Y) ≤ B →
      test w' = tst a Y) :
    ∀ (X : Datum) (w : UInt64) (F : Nat), DatumRep h t w X → datumSize X ≤ B →
      (cars X).length ≤ F →
      (LeanExe.repeatWhile.go (fun u : UInt64 × Bool => !u.2 && isPair h u.1)
        (fun u => (fb h u.1, test u.1)) F (w, false)).2 = anySuffix tst X := by
  intro X
  induction X with
  | pair a Y _ ihY =>
    intro w F hd hB hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp [cars] at hF; omega⟩
    have hp : isPair h w = true := by rw [isPair_datum hd]; rfl
    have hT := htest w a Y hd hB
    have hY := (fa_pair hd).2
    rw [LeanExe.repeatWhile.go]
    simp only [Bool.not_false, Bool.true_and, hp, ↓reduceIte, hT, anySuffix]
    cases hts : tst a Y
    · simp only [Bool.false_or]
      exact ihY _ F hY (by simp only [datumSize] at hB; omega) (by simp [cars] at hF; omega)
    · simp only [Bool.true_or]; exact go_found F _
  | _ =>
    intro w F hd _ _
    have hp : isPair h w = false := by rw [isPair_datum hd]; rfl
    cases F <;> simp [LeanExe.repeatWhile.go, hp, anySuffix]

/-- The machine's search along a chain of clauses, against `anyClause`. -/
theorem clause_go {h : Array Slot} {t : Nat} (test : UInt64 → Bool)
    (tst : Datum → Datum → Datum → Bool) (B : Nat)
    (htest : ∀ w' d s more, DatumRep h t w' (.pair (.pair d s) more) →
      datumSize (.pair (.pair d s) more) ≤ B → test w' = tst d s more) :
    ∀ (R : Datum) (w : UInt64) (F : Nat), DatumRep h t w R → datumSize R ≤ B →
      (cars R).length ≤ F →
      (LeanExe.repeatWhile.go
        (fun u : UInt64 × Bool => !u.2 && isPair h u.1 && isPair h (fa h u.1))
        (fun u => (fb h u.1, test u.1)) F (w, false)).2 = anyClause tst R := by
  intro R
  induction R with
  | pair c more _ ihm =>
    intro w F hd hB hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp [cars] at hF; omega⟩
    have hp : isPair h w = true := by rw [isPair_datum hd]; rfl
    obtain ⟨hc, hm⟩ := fa_pair hd
    by_cases hcp : ∃ d s, c = .pair d s
    · obtain ⟨d, s, rfl⟩ := hcp
      have hp' : isPair h (fa h w) = true := by rw [isPair_datum hc]; rfl
      have hT := htest w d s more hd hB
      rw [LeanExe.repeatWhile.go]
      simp only [Bool.not_false, hp, hp', Bool.and_self, ↓reduceIte, hT, anyClause]
      cases hts : tst d s more
      · simp only [Bool.false_or]
        exact ihm _ F hm (by simp only [datumSize] at hB; omega) (by simp [cars] at hF; omega)
      · simp only [Bool.true_or]
        exact go_found2 (P := fun v => isPair h v) (Q := fun v => isPair h (fa h v)) F _
    · have hp' : isPair h (fa h w) = false := by
        rw [isPair_datum hc]
        cases c <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
      have hac : anyClause tst (.pair c more) = false := by
        cases c <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hcp
      rw [hac, LeanExe.repeatWhile.go]
      simp [hp, hp']
  | _ =>
    intro w F hd _ _
    have hp : isPair h w = false := by rw [isPair_datum hd]; rfl
    cases F <;> simp [LeanExe.repeatWhile.go, hp, anyClause]

theorem fuel_toNat : (16777216 : UInt64).toNat = 16777216 := rfl

theorem memList_eq {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T)
    {w d : UInt64} {X a : Datum} (hX : DatumRep h t w X) (ha : DatumRep h t d a)
    (hac : a.compound = false) (hs : datumSize X < 2 ^ 24) :
    memList h w d = (cars X).contains a := by
  unfold memList LeanExe.repeatWhile
  rw [fuel_toNat, ← anySuffix_eq_contains]
  refine search_go (fun v => fa h v == d) (fun e _ => e == a) (datumSize X) ?_ X w _ hX le_rfl
    (by have := cars_length_lt X; omega)
  intro w' a' Y hd _
  exact atom_word hu htT ha hac (fa_pair hd).1

theorem tail_go {h : Array Slot} {t : Nat} :
    ∀ (X : Datum) (w : UInt64) (F : Nat), DatumRep h t w X → (cars X).length ≤ F →
      DatumRep h t (LeanExe.repeatWhile.go (fun l => isPair h l) (fun l => fb h l) F w) (tailOf X)
  | .pair a Y, w, F, hd, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp [cars] at hF; omega⟩
    have hp : isPair h w = true := by rw [isPair_datum hd]; rfl
    rw [LeanExe.repeatWhile.go, ite_eq_left hp]
    exact tail_go Y _ F (fa_pair hd).2 (by simp [cars] at hF; omega)
  | .nil, w, F, hd, _ | .bool _, w, F, hd, _ | .int _, w, F, hd, _ | .char _, w, F, hd, _
  | .str _, w, F, hd, _ | .sym _, w, F, hd, _ | .vec _, w, F, hd, _ => by
    have hp : isPair h w = false := by rw [isPair_datum hd]; rfl
    cases F <;> simp [LeanExe.repeatWhile.go, hp, tailOf, hd]

theorem isProperList_eq {h : Array Slot} {t : Nat} {w : UInt64} {X : Datum}
    (hX : DatumRep h t w X) (hs : datumSize X < 2 ^ 24) :
    isProperList h w = (X.toList?).isSome := by
  unfold isProperList LeanExe.repeatWhile
  rw [fuel_toNat]
  have ht := tail_go X w 16777216 hX (by have := cars_length_lt X; omega)
  rw [toList?_eq X]
  by_cases e : tailOf X = .nil
  · rw [ite_eq_left e]; rw [e] at ht; simp [ht.eq_nil.mpr rfl]
  · rw [ite_eq_right e]
    have : (LeanExe.repeatWhile.go (fun l => isPair h l) (fun l => fb h l) 16777216 w == NILV) =
        false := by
      rw [beq_eq_false_iff_ne]; intro h'; exact e (ht.eq_nil.mp h')
    rw [this]; rfl

theorem inLater_eq {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T)
    {w d : UInt64} {R a : Datum} (hR : DatumRep h t w R) (ha : DatumRep h t d a)
    (hac : a.compound = false) (hs : datumSize R < 2 ^ 24) :
    inLaterClauses h w d = (Demos.Scheme.Semantics.caseData R).contains a := by
  unfold inLaterClauses LeanExe.repeatWhile
  rw [fuel_toNat, ← anyClause_eq_caseData]
  refine clause_go (fun v => isProperList h (fa h (fa h v)) && memList h (fa h (fa h v)) d)
    (fun d' _ _ => (d'.toList?).isSome && (cars d').contains a) (datumSize R) ?_ R w _ hR le_rfl
    (by have := cars_length_lt R; omega)
  intro w' d' s more hd hB
  have hd' := (fa_pair (fa_pair hd).1).1
  have hsz : datumSize d' < 2 ^ 24 := by simp only [datumSize] at hB; omega
  show (isProperList h (fa h (fa h w')) && memList h (fa h (fa h w')) d) = _
  rw [isProperList_eq hd' hsz, memList_eq hu htT hd' ha hac hsz]

theorem caseDuplicate_eq {h : Array Slot} {t T : Nat} (hu : SymsUnique h T) (htT : t ≤ T)
    {w : UInt64} {R : Datum} (hR : DatumRep h t w R) (hs : datumSize R < 2 ^ 24) :
    caseDuplicate h w = caseDupRef R := by
  unfold caseDuplicate LeanExe.repeatWhile caseDupRef
  rw [fuel_toNat]
  refine clause_go (fun v => isProperList h (fa h (fa h v)) &&
      (LeanExe.repeatWhile.go (fun u : UInt64 × Bool => !u.2 && isPair h u.1)
        (fun u => (fb h u.1, isAtomDatum h (fa h u.1) &&
          (memList h (fb h u.1) (fa h u.1) || inLaterClauses h (fb h v) (fa h u.1))))
        16777216 (fa h (fa h v), false)).2)
    _ (datumSize R) ?_ R w _ hR le_rfl (by have := cars_length_lt R; omega)
  intro w' d s more hd hB
  obtain ⟨hcl, hm⟩ := fa_pair hd
  have hd' := (fa_pair hcl).1
  have hsz : datumSize d < 2 ^ 24 := by simp only [datumSize] at hB; omega
  have hmz : datumSize more < 2 ^ 24 := by simp only [datumSize] at hB; omega
  rw [isProperList_eq hd' hsz, ← anySuffix_eq_dupIn]
  congr 1
  refine search_go (fun v => isAtomDatum h (fa h v) &&
      (memList h (fb h v) (fa h v) || inLaterClauses h (fb h w') (fa h v)))
    (fun a Y => !a.compound && ((cars Y).contains a ||
      (Demos.Scheme.Semantics.caseData more).contains a))
    (datumSize d) ?_ d _ 16777216 hd' le_rfl (by have := cars_length_lt d; omega)
  intro w'' a Y hY hY2
  obtain ⟨ha, hYw⟩ := fa_pair hY
  rw [isAtom_datum ha]
  cases hac : a.compound
  · have hYs : datumSize Y < 2 ^ 24 := by simp only [datumSize] at hY2; omega
    simp only [Bool.not_false, Bool.true_and]
    rw [memList_eq hu htT hYw ha hac hYs, inLater_eq hu htT hm ha hac hmz]
  · rfl

/-- The tail of a chain after `q` pairs. -/
def dropTail : Datum → Nat → Datum
  | X, 0 => X
  | .pair _ d, q + 1 => dropTail d q
  | X, _ + 1 => X

theorem dropTail_go {h : Array Slot} {t : Nat} :
    ∀ (X : Datum) (w : UInt64) (q : Nat), DatumRep h t w X → q ≤ (cars X).length →
      DatumRep h t (LeanExe.repeatWhile.go (fun _ => true) (fun l => fb h l) q w) (dropTail X q)
  | X, w, 0, hd, _ => by simpa [LeanExe.repeatWhile.go, dropTail] using hd
  | .pair a Y, w, q + 1, hd, hq => by
    rw [LeanExe.repeatWhile.go, ite_eq_left rfl]
    exact dropTail_go Y _ q (fa_pair hd).2 (by simp [cars] at hq; omega)
  | .nil, _, _ + 1, _, hq | .bool _, _, _ + 1, _, hq | .int _, _, _ + 1, _, hq
  | .char _, _, _ + 1, _, hq | .str _, _, _ + 1, _, hq | .sym _, _, _ + 1, _, hq
  | .vec _, _, _ + 1, _, hq => by simp [cars] at hq

theorem dropTail_pair : ∀ (X : Datum) (q : Nat) (hq : q < (cars X).length),
    ∃ d, dropTail X q = .pair ((cars X)[q]) d
  | .pair a Y, 0, _ => ⟨Y, rfl⟩
  | .pair a Y, q + 1, hq => by
    obtain ⟨d, hd⟩ := dropTail_pair Y q (by simp [cars] at hq; omega)
    exact ⟨d, by simpa [dropTail, cars] using hd⟩
  | .nil, _, hq | .bool _, _, hq | .int _, _, hq | .char _, _, hq | .str _, _, hq | .sym _, _, hq
  | .vec _, _, hq => by simp [cars] at hq

/-- `listAt` reads the element at a position of a chain. -/
theorem listAt_rep {h : Array Slot} {t : Nat} {w : UInt64} {X : Datum} (hX : DatumRep h t w X)
    {q : Nat} (hq : q < (cars X).length) (hq64 : q < 2 ^ 64) :
    DatumRep h t (listAt h w (UInt64.ofNat q)) ((cars X)[q]) := by
  unfold listAt LeanExe.repeatWhile
  rw [UInt64.toNat_ofNat_of_lt' hq64]
  have := dropTail_go X w q hX (by omega)
  obtain ⟨d, hd⟩ := dropTail_pair X q hq
  rw [hd] at this
  exact (fa_pair this).1

theorem listLength_go {h : Array Slot} {t : Nat} :
    ∀ (X : Datum) (w : UInt64) (F c : Nat), DatumRep h t w X → (cars X).length ≤ F →
      c + (cars X).length < 2 ^ 64 →
      (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => isPair h s.1)
        (fun s => (fb h s.1, s.2 + 1)) F (w, UInt64.ofNat c)).2 =
        UInt64.ofNat (c + (cars X).length)
  | .pair a Y, w, F, c, hd, hF, hc => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp [cars] at hF; omega⟩
    have hp : isPair h w = true := by rw [isPair_datum hd]; rfl
    rw [LeanExe.repeatWhile.go, ite_eq_left hp]
    simp only [cars, List.length_cons] at hF hc ⊢
    have hadd : UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      simp only [show (1 : UInt64).toNat = 1 from rfl]; omega
    rw [hadd, listLength_go Y _ F (c + 1) (fa_pair hd).2 (by omega) (by omega)]
    congr 1; omega
  | .nil, w, F, c, hd, _, _ | .bool _, w, F, c, hd, _, _ | .int _, w, F, c, hd, _, _
  | .char _, w, F, c, hd, _, _ | .str _, w, F, c, hd, _, _ | .sym _, w, F, c, hd, _, _
  | .vec _, w, F, c, hd, _, _ => by
    have hp : isPair h w = false := by rw [isPair_datum hd]; rfl
    cases F <;> simp [LeanExe.repeatWhile.go, hp, cars]

theorem listLength_eq {h : Array Slot} {t : Nat} {w : UInt64} {X : Datum} (hX : DatumRep h t w X)
    (hs : datumSize X < 2 ^ 24) : listLength h w = UInt64.ofNat (cars X).length := by
  unfold listLength LeanExe.repeatWhile
  rw [fuel_toNat]
  have := listLength_go X w 16777216 0 hX (by have := cars_length_lt X; omega)
    (by have := cars_length_lt X; omega)
  rw [Nat.zero_add] at this
  exact this

theorem keywordOf_else {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : (keywordOf h w == KW_ELSE) = (d == .sym (kw "else")) := by
  by_cases hs : ∃ s, d = .sym s
  · obtain ⟨s, rfl⟩ := hs
    rw [hd.sym_inv.keywordOf, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, kwCode_else]
    exact ⟨fun e => by rw [e], fun e => by cases e; rfl⟩
  · have hk : keywordOf h w = 0 := by
      unfold keywordOf isKind
      rw [hd.kindAt]
      cases d <;> simp_all [datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
    rw [hk]
    cases d <;> simp_all [KW_ELSE]

/-! ## Allocations -/

/-- `M'` differs from `M` only in the registers that an allocation changes. -/
def Shape (M M' : Machine) : Prop :=
  ∃ H T V F N, M' = { M with heap := H, top := T, val := V, free := F, nfree := N }

theorem Shape.refl (M : Machine) : Shape M M := ⟨M.heap, M.top, M.val, M.free, M.nfree, rfl⟩

theorem Shape.trans {M M' M'' : Machine} (h1 : Shape M M') (h2 : Shape M' M'') : Shape M M'' := by
  obtain ⟨H, T, V, F, N, rfl⟩ := h1
  obtain ⟨H', T', V', F', N', rfl⟩ := h2
  exact ⟨H', T', V', F', N', rfl⟩

theorem Shape.val (M : Machine) (v : UInt64) : Shape M { M with val := v } :=
  ⟨M.heap, M.top, v, M.free, M.nfree, rfl⟩

theorem Shape.k {M M' : Machine} (h : Shape M M') : M'.k = M.k := by
  obtain ⟨H, T, V, F, N, rfl⟩ := h; rfl

/-- A successful allocation of the code node `⟨sub, a, b, c⟩` at slot `x`. -/
structure NodeOk (m0 M M' : Machine) (x : Nat) (sub a b c : UInt64) : Prop where
  ext0 : XExt m0 M'
  ext : XExt M M'
  val : M'.val = ref x
  slot : M'.heap[x]! = ⟨codeKind sub, a, b, c, 0⟩
  room : room M' + 1 = room M
  code : CodeAt M'.heap (NewIn m0 M') (ref x) x sub
  shape : Shape M M'
  fresh : x = Fresh M 0

theorem node_ok {m0 M : Machine} (hx : XExt m0 M) (h : 0 < room M) (sub a b c : UInt64)
    (hf : FixedSlot M.heap M.top.toNat ⟨codeKind sub, a, b, c, 0⟩)
    (hsub : sub < 65536 := by decide) : NodeOk m0 M (node M sub a b c) (Fresh M 0) sub a b c := by
  have hM := hx.inv
  obtain ⟨_, hval, hslot, _, _, _, hnew, hroom, _⟩ := node_end hM h sub a b c hsub
  have hxx : XExt M (node M sub a b c) :=
    (XExt.refl hM hx.live).alloc h (NewKind.code sub hsub) a b c 0 hf
  refine ⟨hx.trans hxx, hxx, hval, hslot, by rw [hroom]; omega,
    ⟨rfl, fresh_pos hM 0, ⟨fun hu => fresh_not_used hM 0 (hx.used hu), ((hnew _).mpr rfl).2⟩,
      by have := fresh_lt_cap hM h; have := hM.cap_le; omega, 0, by rw [hslot]; rfl⟩, ?_, rfl⟩
  unfold node; rw [allocSlot_ok hM h]
  exact ⟨_, _, _, _, _, rfl⟩

/-- A node `C_LREF` is fixed: it traces no field. -/
theorem fixed_lref {h : Array Slot} {t : Nat} (a b c : UInt64) :
    FixedSlot h t ⟨codeKind C_LREF, a, b, c, 0⟩ :=
  FixedSlot.mk' (FixedKind.code _) (fun h' => absurd h' (by unfold Traced; decide))
    (fun h' => absurd h' (by unfold Traced; decide))
    (fun h' => absurd h' (by unfold Traced; decide)) (fun _ => Anchored.zero)

/-- A node `C_LAMBDA` is fixed when its body refers to no slot or to a slot in use: it traces only
the body. -/
theorem fixed_lam {h : Array Slot} {t : Nat} (a b : UInt64) {c : UInt64} (hc : Anchored h t c) :
    FixedSlot h t ⟨codeKind C_LAMBDA, a, b, c, 0⟩ :=
  FixedSlot.mk' (FixedKind.code _) (fun h' => absurd h' (by unfold Traced; decide))
    (fun h' => absurd h' (by unfold Traced; decide)) (fun _ => hc) (fun _ => Anchored.zero)

/-- A code of the expansion from `m0` in the machine `M`, its nodes allocated since `m0`. -/
abbrev Rep (m0 : Machine) (tc : Nat) (M : Machine) (σ : List Var) (w : UInt64) (e : Expr) : Prop :=
  CodeRep M.heap m0.top.toNat (NewIn m0 M) (ExpConst M.heap tc) σ w e

abbrev Chn (m0 : Machine) (tc : Nat) (M : Machine) (σ : List Var) (w : UInt64) (es : List Expr) :
    Prop :=
  ChainRep M.heap m0.top.toNat (NewIn m0 M) (ExpConst M.heap tc) σ w es

theorem Rep.ext {m0 M M' : Machine} {tc : Nat} {σ : List Var} {w : UInt64} {e : Expr}
    (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M) (hx : XExt M M') (hc : Rep m0 tc M σ w e) :
    Rep m0 tc M' σ w e :=
  CodeRep.move (fun _ hi => ⟨hi.1, hx.used hi.2⟩) (fun i _ hi _ => hx.agree i hi.2)
    (fun _ _ hs => hs.same (DataSame.of_agree fun i hi => hx.agree i (hi.mono hx0.top)))
    (DataSame.of_agree fun i hi => hx.agree i (hi.mono (le_trans htc hx0.top))) hc

theorem Chn.ext {m0 M M' : Machine} {tc : Nat} {σ : List Var} {w : UInt64} {es : List Expr}
    (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M) (hx : XExt M M') (hc : Chn m0 tc M σ w es) :
    Chn m0 tc M' σ w es :=
  ChainRep.move (fun _ hi => ⟨hi.1, hx.used hi.2⟩) (fun i _ hi _ => hx.agree i hi.2)
    (fun _ _ hs => hs.same (DataSame.of_agree fun i hi => hx.agree i (hi.mono hx0.top)))
    (DataSame.of_agree fun i hi => hx.agree i (hi.mono (le_trans htc hx0.top))) hc

namespace NodeOk

variable {m0 M M' : Machine} {x : Nat} {tc : Nat} {σ : List Var}

theorem aref {sub a b c : UInt64} (hn : NodeOk m0 M M' x sub a b c) :
    Anchored M'.heap M'.top.toNat (ref x) :=
  anchored_ref hn.code.2.2.1.2 (by have := hn.code.2.2.2.1; omega)

theorem aval {sub a b c : UInt64} (hn : NodeOk m0 M M' x sub a b c) :
    Anchored M'.heap M'.top.toNat M'.val := by
  rw [hn.val]; exact hn.aref

theorem lref {a b c : UInt64} (hn : NodeOk m0 M M' x C_LREF a b c) {n : Nat} {v : Var}
    (ha : a = UInt64.ofNat n) (hn24 : n < 2 ^ 24) (hs : scopeIndex σ v = some n) :
    Rep m0 tc M' σ (ref x) (.var v) :=
  .lref hn.code (by rw [hn.slot, ha]) hn24 hs

theorem const {a b c : UInt64} (hn : NodeOk m0 M M' x C_CONST a b c) {k : Const}
    (hk : ExpConst M'.heap tc x a k) : Rep m0 tc M' σ (ref x) (.const k) :=
  .const hn.code (by rw [hn.slot]; exact hk)

theorem app {wf wa c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_APP wf wa c) {f : Expr} {args : List Expr}
    (hf : Rep m0 tc M σ wf f) (ha : Chn m0 tc M σ wa args) (hlen : args.length < 2 ^ 24) :
    Rep m0 tc M' σ (ref x) (.app f args) :=
  .app hn.code (by rw [hn.slot]; exact hf.ext htc hx0 hn.ext)
    (by rw [hn.slot]; exact ha.ext htc hx0 hn.ext) hlen

theorem chain {we wn c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_CHAIN we wn c) {e : Expr} {es : List Expr}
    (he : Rep m0 tc M σ we e) (hes : Chn m0 tc M σ wn es) : Chn m0 tc M' σ (ref x) (e :: es) :=
  .cons hn.code (by rw [hn.slot]; exact he.ext htc hx0 hn.ext)
    (by rw [hn.slot]; exact hes.ext htc hx0 hn.ext)

theorem lam {a b wc : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_LAMBDA a b wc) {fs : List Var} {r : Option Var} {body : List Expr}
    {last : Expr} (ha : a = UInt64.ofNat fs.length) (hlen : fs.length < 2 ^ 24)
    (hb : b = if r.isSome then 1 else 0)
    (hc : Chn m0 tc M (fs ++ r.toList ++ σ) wc (body ++ [last])) :
    Rep m0 tc M' σ (ref x) (.lam fs r body last) :=
  .lam hn.code (by rw [hn.slot, ha]) hlen (by rw [hn.slot, hb])
    (by rw [hn.slot]; exact hc.ext htc hx0 hn.ext)

theorem ite {wc b c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_IF wc b c) {e1 e2 e3 : Expr}
    (hc : Chn m0 tc M σ wc [e1, e2, e3]) : Rep m0 tc M' σ (ref x) (.ite e1 e2 e3) :=
  .ite hn.code (by rw [hn.slot]; exact hc.ext htc hx0 hn.ext)

end NodeOk

/-- After `j` of the allocations from a machine with `r` free slots: out of space after more
allocations than free slots, or an extension of the start (`XExtK`) with the free slots counted. -/
def Track (t0 : Nat) (m0 M : Machine) (r j : Nat) : Prop :=
  (Spent t0 m0 M ∧ r < j) ∨ (XExtK m0 M ∧ room M + j = r)

namespace Track

variable {t0 : Nat} {m0 M : Machine} {r j : Nat}

theorem start (hx : XExt m0 M) : Track t0 m0 M (room M) 0 := Or.inr ⟨hx.weak, rfl⟩

theorem node (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (h : Track t0 m0 M r j) (sub a b c : UInt64) (hsub : sub < 65536 := by decide) :
    Track t0 m0 (Machine.node M sub a b c) r (j + 1) := by
  rcases h with ⟨hs, hr⟩ | ⟨hx, hr⟩
  · exact Or.inl ⟨hs.node _ _ _ _, by omega⟩
  · by_cases h0 : 0 < room M
    · refine Or.inr ⟨hx.alloc h0 (NewKind.code sub hsub) a b c 0, ?_⟩
      have := allocSlot_room hx.inv h0 (codeKind sub) a b c 0
      show room (allocSlot M _ _ _ _ _) + _ = _
      omega
    · exact Or.inl ⟨Spent.of_fullK hx ht0 hns (by omega) _ _ _ _ _, by omega⟩

theorem val (h : Track t0 m0 M r j) (v : UInt64) : Track t0 m0 { M with val := v } r j := by
  rcases h with ⟨hs, hr⟩ | ⟨hx, hr⟩
  · exact Or.inl ⟨hs.upd M.x M.env v M.nargs M.mode M.k, hr⟩
  · exact Or.inr ⟨hx.upd M.x M.env v M.nargs M.mode M.k, hr⟩

theorem spent (h : Track t0 m0 M r j) (hr : r < j) : Spent t0 m0 M := by
  rcases h with ⟨hs, _⟩ | ⟨_, h2⟩
  · exact hs
  · omega

theorem ok (h : Track t0 m0 M r j) (hr : j ≤ r) : XExtK m0 M ∧ room M + j = r := by
  rcases h with ⟨_, h2⟩ | h
  · omega
  · exact h

end Track

/-! ## The literals of the code -/

/-- The list `l` has no repeats and lies in `L`.  `LitsIn h w e (FootIn h0 w0 d)` is
`Within (codeFoot h w e) (footList h0 w0 d)`. -/
def Within (l L : List Nat) : Prop := l.Nodup ∧ ∀ j ∈ l, j ∈ L

theorem Within.nil (L : List Nat) : Within [] L := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Within.self {L : List Nat} (h : L.Nodup) : Within L L := ⟨h, fun _ h => h⟩

theorem Within.of_sublist {l L : List Nat} (hs : l <+ L) (hn : L.Nodup) : Within l L :=
  ⟨hs.nodup hn, fun _ hj => hs.subset hj⟩

theorem Within.mono {l L L' : List Nat} (h : Within l L) (hs : ∀ j ∈ L, j ∈ L') : Within l L' :=
  ⟨h.1, fun j hj => hs j (h.2 j hj)⟩

theorem Within.perm {l l' L : List Nat} (h : Within l L) (hp : l.Perm l') : Within l' L :=
  ⟨hp.nodup_iff.mp h.1, fun j hj => h.2 j (hp.mem_iff.mpr hj)⟩

theorem Within.append {A B P Q : List Nat} (hA : Within A P) (hB : Within B Q)
    (hPQ : (P ++ Q).Nodup) : Within (A ++ B) (P ++ Q) := by
  refine ⟨nodup_append_of_parts hA.1 hB.1 hA.2 hB.2 hPQ, fun j hj => ?_⟩
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append_left _ (hA.2 j h)
  · exact List.mem_append_right _ (hB.2 j h)

/-- After a failed allocation the status is not 0, so every clause for the status 0 holds. -/
theorem Spent.lits {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) {P : Prop} (h0 : M.status = 0) :
    P := absurd (hs.status.symm.trans h0) (by decide)

/-- The outcome *out of space* as an end of the expansion, with any clause on its code. -/
theorem Spent.xendL {t0 tc cost : Nat} {m M : Machine} {σ : List Var}
    {r : Except SyntaxError Expr} {P : Expr → Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ ∀ e, r = .ok e → M.status = 0 → P e :=
  ⟨hs.xend hroom, fun _ _ h0 => Spent.lits hs h0⟩

theorem Spent.xendS {t0 tc cost : Nat} {m M : Machine} {σ : List Var}
    {r : Except SyntaxError Expr} {P : Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ (M.status = 0 → P) :=
  ⟨hs.xend hroom, fun h0 => Spent.lits hs h0⟩

/-- The literals' footprint of code in a later machine that extends the one where it was built. -/
theorem Rep.foot_ext {m0 M M' : Machine} {tc : Nat} {σ : List Var} {w : UInt64} {e : Expr}
    (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M) (hx : XExt M M') (hc : Rep m0 tc M σ w e) :
    codeFoot M'.heap w e = codeFoot M.heap w e :=
  hc.codeFoot_ext hx (fun _ hi => hi.2) (le_trans htc hx0.top)

theorem Chn.foot_ext {m0 M M' : Machine} {tc : Nat} {σ : List Var} {w : UInt64}
    {es : List Expr} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M) (hx : XExt M M')
    (hc : Chn m0 tc M σ w es) : chainFoot M'.heap w es = chainFoot M.heap w es :=
  hc.chainFoot_ext hx (fun _ hi => hi.2) (le_trans htc hx0.top)

namespace NodeOk

variable {m0 M M' : Machine} {x : Nat} {tc : Nat} {σ : List Var}

theorem lt61 {sub a b c : UInt64} (hn : NodeOk m0 M M' x sub a b c) : x < 2 ^ 61 := by
  have := hn.code.2.2.2.1; omega

theorem foot_app {wf wa c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_APP wf wa c) {f : Expr} {args : List Expr}
    (hf : Rep m0 tc M σ wf f) (ha : Chn m0 tc M σ wa args) :
    codeFoot M'.heap (ref x) (.app f args) = codeFoot M.heap wf f ++ chainFoot M.heap wa args := by
  rw [codeFoot_app_ref _ hn.lt61, hn.slot]; dsimp only
  rw [hf.foot_ext htc hx0 hn.ext, ha.foot_ext htc hx0 hn.ext]

theorem foot_chain {we wn c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_CHAIN we wn c) {e : Expr} {es : List Expr}
    (he : Rep m0 tc M σ we e) (hes : Chn m0 tc M σ wn es) :
    chainFoot M'.heap (ref x) (e :: es) = codeFoot M.heap we e ++ chainFoot M.heap wn es := by
  rw [chainFoot_cons_ref _ hn.lt61, hn.slot]; dsimp only
  rw [he.foot_ext htc hx0 hn.ext, hes.foot_ext htc hx0 hn.ext]

theorem foot_lam {a b wc : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_LAMBDA a b wc) {fs : List Var} {r : Option Var} {body : List Expr}
    {last : Expr} (hc : Chn m0 tc M (fs ++ r.toList ++ σ) wc (body ++ [last])) :
    codeFoot M'.heap (ref x) (.lam fs r body last) = chainFoot M.heap wc (body ++ [last]) := by
  rw [codeFoot_lam_ref _ hn.lt61, hn.slot]; dsimp only
  rw [hc.foot_ext htc hx0 hn.ext]

theorem foot_ite {wc b c : UInt64} (htc : tc ≤ m0.top.toNat) (hx0 : XExt m0 M)
    (hn : NodeOk m0 M M' x C_IF wc b c) {e1 e2 e3 : Expr} (hc : Chn m0 tc M σ wc [e1, e2, e3]) :
    codeFoot M'.heap (ref x) (.ite e1 e2 e3) = chainFoot M.heap wc [e1, e2, e3] := by
  rw [codeFoot_ite_ref _ hn.lt61, hn.slot]; dsimp only
  rw [hc.foot_ext htc hx0 hn.ext]

theorem foot_const {a b c : UInt64} (hn : NodeOk m0 M M' x C_CONST a b c) (d : Datum) :
    codeFoot M'.heap (ref x) (.const (.datum d)) =
      if d.compound then footList M'.heap a d else [] := by
  rw [codeFoot_const_ref _ hn.lt61, hn.slot]

end NodeOk

/-- The call of a thunk has no literals. -/
theorem codeFoot_callThunk (h : Array Slot) (w : UInt64) (n : Nat) :
    codeFoot h w (callThunk n) = [] := by
  simp only [callThunk, Demos.Scheme.Semantics.beginCore, codeFoot_app, codeFoot_lam,
    chainFoot_cons, chainFoot_nil, codeFoot_var, Demos.Scheme.Semantics.tempVar, List.nil_append,
    List.append_nil]

/-- The slots of the data of the clauses `R` at the word `w`, clause by clause. -/
def dataFoot (h : Array Slot) : UInt64 → Datum → List Nat
  | w, .pair (.pair d _) more => footList h (fa h (fa h w)) d ++ dataFoot h (fb h w) more
  | _, _ => []

/-- The slots of the sequences of the clauses `R` at the word `w`, clause by clause. -/
def seqFoot (h : Array Slot) : UInt64 → Datum → List Nat
  | w, .pair (.pair _ s) more => footList h (fb h (fa h w)) s ++ seqFoot h (fb h w) more
  | _, _ => []

/-- The data and the sequences of the clauses take disjoint slots of the clauses' representation
when it has no repeats. -/
theorem clauses_within (h : Array Slot) :
    ∀ (R : Datum) (w : UInt64), (footList h w R).Nodup →
      Within (dataFoot h w R ++ seqFoot h w R) (footList h w R) := by
  intro R
  induction R with
  | pair c more _ ihm =>
    intro w hn
    cases c with
    | pair d s =>
      have hsub : footList h (fa h (fa h w)) d ++ (footList h (fb h (fa h w)) s ++
          footList h (fb h w) more) <+ footList h w (.pair (.pair d s) more) := by
        rw [← List.append_assoc]
        exact ((footList_parts_sublist h (fa h w) d s).append (List.Sublist.refl _)).trans
          (footList_parts_sublist h w _ more)
      have hn3 := hsub.nodup hn
      have hBC := (List.nodup_append.mp hn3).2.1
      have ih := ihm (fb h w) (List.nodup_append.mp hBC).2.1
      have w1 := (Within.self (List.nodup_append.mp hn3).1).append
        ((Within.self (List.nodup_append.mp hBC).1).append ih hBC) hn3
      have hp : (footList h (fa h (fa h w)) d ++ (footList h (fb h (fa h w)) s ++
          (dataFoot h (fb h w) more ++ seqFoot h (fb h w) more))).Perm
          (footList h (fa h (fa h w)) d ++ (dataFoot h (fb h w) more ++
            (footList h (fb h (fa h w)) s ++ seqFoot h (fb h w) more))) :=
        (List.perm_append_comm_assoc _ _ _).append_left _
      have w2 := (w1.perm hp).mono fun j hj => hsub.subset hj
      simp only [dataFoot, seqFoot]
      rw [List.append_assoc]
      exact w2
    | _ => exact Within.nil _
  | _ => intro w _; exact Within.nil _

/-- The words of a pair's car and cdr in an arena that keeps the data below `t`. -/
theorem pair_same {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) {w : UInt64} {a d : Datum}
    (hp : DatumRep h t w (.pair a d)) : fa h' w = fa h w ∧ fb h' w = fb h w := by
  obtain ⟨i, n, ho, hk, -, -⟩ := hp.pair_inv
  have hkb : kindByte (h[i]!).kind = K_PAIR := by
    rw [hk]; exact kindByte_mkKind (by decide) (by decide)
  have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
  rw [ho.1, fa_ref_eq _ ho.lt, fa_ref_eq _ ho.lt, fb_ref_eq _ ho.lt, fb_ref_eq _ ho.lt, e]
  exact ⟨rfl, rfl⟩

/-- The footprints of the clauses' data and sequences in an arena that keeps the data below
`t`. -/
theorem clausesFoot_same {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) :
    ∀ (R : Datum) {w : UInt64}, DatumRep h t w R →
      dataFoot h' w R = dataFoot h w R ∧ seqFoot h' w R = seqFoot h w R := by
  intro R
  induction R with
  | pair c more _ ihm =>
    intro w hR
    obtain ⟨e1, e2⟩ := pair_same hd hR
    obtain ⟨hc, hm⟩ := fa_pair hR
    cases c with
    | pair d s =>
      obtain ⟨e3, e4⟩ := pair_same hd hc
      obtain ⟨hdd, hss⟩ := fa_pair hc
      obtain ⟨ih1, ih2⟩ := ihm hm
      simp only [dataFoot, seqFoot]
      rw [e1, e2, e3, e4, hdd.footList_same hd, hss.footList_same hd, ih1, ih2]
      exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => intro w _; exact ⟨rfl, rfl⟩

/-- The word after `q` links through field `b` from `w`. -/
abbrev goW (h : Array Slot) (q : Nat) (w : UInt64) : UInt64 :=
  LeanExe.repeatWhile.go (fun _ => true) (fun l => fb h l) q w

theorem goW_succ (h : Array Slot) : ∀ (q : Nat) (w : UInt64), goW h (q + 1) w = fb h (goW h q w)
  | 0, _ => rfl
  | q + 1, w => by
    rw [show goW h (q + 1 + 1) w = goW h (q + 1) (fb h w) from rfl, goW_succ h q (fb h w)]
    rfl

theorem goW_same {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) :
    ∀ (q : Nat) (X : Datum) (w : UInt64), DatumRep h t w X → q ≤ (cars X).length →
      goW h' q w = goW h q w
  | 0, _, _, _, _ => rfl
  | q + 1, .pair a Y, w, hX, hq => by
    rw [show goW h' (q + 1) w = goW h' q (fb h' w) from rfl,
      show goW h (q + 1) w = goW h q (fb h w) from rfl, (pair_same hd hX).2]
    exact goW_same hd q Y (fb h w) (fa_pair hX).2 (by simp [cars] at hq; omega)
  | _ + 1, .nil, _, _, hq | _ + 1, .bool _, _, _, hq | _ + 1, .int _, _, _, hq
  | _ + 1, .char _, _, _, hq | _ + 1, .str _, _, _, hq | _ + 1, .sym _, _, _, hq
  | _ + 1, .vec _, _, _, hq => by simp [cars] at hq

theorem listAt_eq (h : Array Slot) {q : Nat} (hq : q < 2 ^ 64) (w : UInt64) :
    listAt h w (UInt64.ofNat q) = fa h (goW h q w) := by
  unfold listAt LeanExe.repeatWhile
  rw [UInt64.toNat_ofNat_of_lt' hq]

theorem dropTail_zero (X : Datum) : dropTail X 0 = X := by cases X <;> rfl

theorem dropTail_succ : ∀ (X : Datum) (q : Nat) {a d : Datum}, dropTail X q = .pair a d →
    dropTail X (q + 1) = d
  | .pair _ _, 0, _, _, h => by simp only [dropTail] at h ⊢; cases h; rfl
  | .pair _ Y, q + 1, _, _, h => by simp only [dropTail] at h ⊢; exact dropTail_succ Y q h
  | .nil, 0, _, _, h | .bool _, 0, _, _, h | .int _, 0, _, _, h | .char _, 0, _, _, h
  | .str _, 0, _, _, h | .sym _, 0, _, _, h | .vec _, 0, _, _, h => by simp [dropTail] at h
  | .nil, _ + 1, _, _, h | .bool _, _ + 1, _, _, h | .int _, _ + 1, _, _, h
  | .char _, _ + 1, _, _, h | .str _, _ + 1, _, _, h | .sym _, _ + 1, _, _, h
  | .vec _, _ + 1, _, _, h => by simp [dropTail] at h


theorem expandForm_case (m : Machine) (d : UInt64) : expandForm m KW_CASE d = expandCase m d := by
  unfold expandForm; rfl

theorem expandStep_case {m : Machine} {t : Nat} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym (kw "case")) rest)) :
    ∃ L, expandStep m = expandCase { m with loc := L } m.x := by
  have hp : isPair m.heap m.x = true := by rw [isPair_datum hd]; rfl
  have hk : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hf := (fa_pair hd).1
  have hfk : isKind m.heap (fa m.heap m.x) K_SYMBOL = true := by rw [isKind_datum hf]; rfl
  have hkw : keywordOf m.heap (fa m.heap m.x) = KW_CASE := by
    rw [hf.sym_inv.keywordOf, kwCode_case]
  have hne : (KW_CASE != 0) = true := by decide
  unfold expandStep
  simp only [hp, ↓reduceIte]
  split
  · refine ⟨countOf (slotAt m.heap m.x).kind, ?_⟩
    simp only [hk, hkw, hne, Bool.false_eq_true, ↓reduceIte]
    exact expandForm_case _ _
  · refine ⟨m.loc, ?_⟩
    simp only [hk, hkw, hne, Bool.false_eq_true, ↓reduceIte]
    exact expandForm_case _ _

theorem step_CASECL (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = CASECL) : step names src m = caseClause m := by
  unfold step
  simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ, CASECL]

theorem expandReturn_case {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_CASE) : expandReturn M = retCase M := by
  have hsl : slotAt M.heap M.k = s := by rw [hk, slotAt_ref _ hf61, hs]
  unfold expandReturn
  simp only [hsl, hsub]
  rfl

theorem expandReturn_casewalk {M : Machine} {g : Nat} {s : Slot} (hk : M.k = ref g)
    (hg61 : g < 2 ^ 61) (hs : M.heap[g]! = s) (hsub : subOf s.kind = X_CASEWALK) :
    expandReturn M =
      if M.val == LISTIMPROPER then syntaxError M M_BADFORM KW_CASE
      else { M with mode := CASECL } := by
  have hsl : slotAt M.heap M.k = s := by rw [hk, slotAt_ref _ hg61, hs]
  unfold expandReturn
  simp only [hsl, hsub]
  rfl

/-! ## The `cond` of the clauses -/

theorem codeOf_memv : codeOfName (Demos.Scheme.Semantics.bytes "memv") = some P_MEMV := by
  decide +kernel

theorem primRep_memv : PrimRep .memv P_MEMV :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "memv", by decide +kernel, codeOf_memv, by decide,
    by decide⟩

/-- The call of the thunk in temporary `i`: `((lambda () (thunk)))`. -/
def callNodes (m : Machine) (i : UInt64) : Machine :=
  let m := node m C_LREF i 0 0
  let m := node m C_APP m.val NONE 0
  let m := node m C_CHAIN m.val NONE 0
  beginCore m m.val

/-- The clause `((memv key '(data …)) call)` before the code `rest` of the later clauses, or
before the unspecified value when `rest` is 0. -/
def testNodes (m : Machine) (rest call data : UInt64) : Machine :=
  let m := if rest == 0 then node m C_CONST UNSPEC 0 0 else { m with val := rest }
  let rest := m.val
  let m := node m C_LREF 0 0 0
  let key := m.val
  let m := node m C_CONST data 0 0
  let m := callPrim2 m P_MEMV key m.val
  let test := m.val
  let m := node m C_CHAIN rest NONE 0
  let m := node m C_CHAIN call m.val 0
  let m := node m C_CHAIN test m.val 0
  node m C_IF m.val 0 0

/-- One step of the loop of `caseBody`. -/
def caseStep (clauses n j : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let M := callNodes st.1 (n - j)
  let data := fa st.1.heap (listAt st.1.heap clauses (n - j - 1))
  if keywordOf M.heap data == KW_ELSE then (M, M.val)
  else (testNodes M st.2 M.val data, (testNodes M st.2 M.val data).val)

theorem caseBody_eq (m : Machine) (clauses n : UInt64) :
    caseBody m clauses n =
      let st := LeanExe.loop n (m, 0) (caseStep clauses n)
      if st.2 == 0 then node st.1 C_CONST UNSPEC 0 0 else { st.1 with val := st.2 } := rfl

theorem spentVal {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (v : UInt64) :
    Spent t0 m { M with val := v } := hs.upd M.x M.env v M.nargs M.mode M.k

theorem callNodes_spent {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (i : UInt64) :
    Spent t0 m (callNodes M i) :=
  (((hs.node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _ _ |>.node _ _ _ _

theorem testNodes_spent {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (rest call data : UInt64) :
    Spent t0 m (testNodes M rest call data) := by
  have h6 : Spent t0 m (if rest == 0 then node M C_CONST UNSPEC 0 0 else { M with val := rest }) :=
    Spent.ite (fun _ => hs.node _ _ _ _) (fun _ => spentVal hs _)
  exact ((((((((h6.node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _
    _).node _ _ _ _).node _ _ _ _).node _ _ _ _ |>.node _ _ _ _

theorem ref_ne_zero {i : Nat} (hi : i < 2 ^ 61) : ref i ≠ 0 := by
  intro e; have := congrArg UInt64.toNat e; rw [ref_toNat hi] at this; simp at this

/-- `testNodes` as a sequence of named machines. -/
theorem testNodes_eq (M : Machine) (rest call data : UInt64) :
    ∃ M6 M7 M8 M9 M10 M11 M12 M13 M14 M15 : Machine,
      M6 = (if rest == 0 then node M C_CONST UNSPEC 0 0 else { M with val := rest }) ∧
      M7 = node M6 C_LREF 0 0 0 ∧ M8 = node M7 C_CONST data 0 0 ∧
      M9 = node M8 C_CONST (mkPrim P_MEMV) 0 0 ∧ M10 = node M9 C_CHAIN M8.val NONE 0 ∧
      M11 = node M10 C_CHAIN M7.val M10.val 0 ∧ M12 = node M11 C_APP M9.val M11.val 0 ∧
      M13 = node M12 C_CHAIN M6.val NONE 0 ∧ M14 = node M13 C_CHAIN call M13.val 0 ∧
      M15 = node M14 C_CHAIN M12.val M14.val 0 ∧
      testNodes M rest call data = node M15 C_IF M15.val 0 0 := by
  unfold testNodes
  extract_lets M6 r M7 key M8 M12 test M13 M14 M15
  exact ⟨M6, M7, M8, _, _, _, M12, M13, M14, M15, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

section Builders

variable {t0 tc : Nat} {m0 : Machine}

theorem callNodes_spec (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (htc : tc ≤ m0.top.toNat) {M : Machine} (hx : XExt m0 M) {σ : List Var} {n : Nat}
    (hn : n < 2 ^ 24) (hs : scopeIndex σ (.temp n) = some n) :
    Track t0 m0 (callNodes M (UInt64.ofNat n)) (room M) 5 ∧
      (5 ≤ room M → XExt M (callNodes M (UInt64.ofNat n)) ∧
        Shape M (callNodes M (UInt64.ofNat n)) ∧
        Rep m0 tc (callNodes M (UInt64.ofNat n)) σ (callNodes M (UInt64.ofNat n)).val
          (callThunk n)) := by
  obtain ⟨M1, e1⟩ : ∃ M', M' = node M C_LREF (UInt64.ofNat n) 0 0 := ⟨_, rfl⟩
  obtain ⟨M2, e2⟩ : ∃ M', M' = node M1 C_APP M1.val NONE 0 := ⟨_, rfl⟩
  obtain ⟨M3, e3⟩ : ∃ M', M' = node M2 C_CHAIN M2.val NONE 0 := ⟨_, rfl⟩
  obtain ⟨M4, e4⟩ : ∃ M', M' = node M3 C_LAMBDA 0 0 M3.val := ⟨_, rfl⟩
  obtain ⟨M5, e5⟩ : ∃ M', M' = node M4 C_APP M4.val NONE 0 := ⟨_, rfl⟩
  have hc : callNodes M (UInt64.ofNat n) = M5 := by subst e1 e2 e3 e4 e5; rfl
  rw [hc]
  have T1 : Track t0 m0 M1 (room M) 1 := e1 ▸ (Track.start hx).node ht0 hns _ _ _ _
  have T2 : Track t0 m0 M2 (room M) 2 := e2 ▸ T1.node ht0 hns _ _ _ _
  have T3 : Track t0 m0 M3 (room M) 3 := e3 ▸ T2.node ht0 hns _ _ _ _
  have T4 : Track t0 m0 M4 (room M) 4 := e4 ▸ T3.node ht0 hns _ _ _ _
  have T5 : Track t0 m0 M5 (room M) 5 := e5 ▸ T4.node ht0 hns _ _ _ _
  refine ⟨T5, fun hr => ?_⟩
  have N1 := node_ok hx (by omega) C_LREF (UInt64.ofNat n) 0 0 (fixed_lref _ _ _)
  rw [← e1] at N1
  have N2 := node_ok N1.ext0 (by have := N1.room; omega) C_APP M1.val NONE 0
    (FixedSlot.code (by decide) N1.aval Anchored.none Anchored.zero)
  rw [← e2] at N2
  have N3 := node_ok N2.ext0 (by have := N1.room; have := N2.room; omega) C_CHAIN M2.val NONE 0
    (FixedSlot.code (by decide) N2.aval Anchored.none Anchored.zero)
  rw [← e3] at N3
  have N4 := node_ok N3.ext0 (by have := N1.room; have := N2.room; have := N3.room; omega)
    C_LAMBDA 0 0 M3.val (FixedSlot.code (by decide) Anchored.zero Anchored.zero N3.aval)
  rw [← e4] at N4
  have N5 := node_ok N4.ext0
    (by have := N1.room; have := N2.room; have := N3.room; have := N4.room; omega)
    C_APP M4.val NONE 0 (FixedSlot.code (by decide) N4.aval Anchored.none Anchored.zero)
  rw [← e5] at N5
  have R1 : Rep m0 tc M1 σ M1.val (.var (.temp n)) := by
    rw [N1.val]; exact N1.lref rfl hn hs
  have R2 : Rep m0 tc M2 σ M2.val (.app (.var (.temp n)) []) := by
    rw [N2.val]; exact N2.app htc N1.ext0 R1 .nil (by decide)
  have R3 : Chn m0 tc M3 σ M3.val [.app (.var (.temp n)) []] := by
    rw [N3.val]; exact N3.chain htc N2.ext0 R2 .nil
  have R4 : Rep m0 tc M4 σ M4.val (.lam [] none [] (.app (.var (.temp n)) [])) := by
    rw [N4.val]; exact N4.lam htc N3.ext0 rfl (by decide) rfl (by simpa using R3)
  have R5 : Rep m0 tc M5 σ M5.val (callThunk n) := by
    rw [N5.val]; exact N5.app htc N4.ext0 R4 .nil (by decide)
  exact ⟨N1.ext.trans (N2.ext.trans (N3.ext.trans (N4.ext.trans N5.ext))),
    N1.shape.trans (N2.shape.trans (N3.shape.trans (N4.shape.trans N5.shape))), R5⟩

theorem testNodes_spec (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (htc : tc ≤ m0.top.toNat) {M : Machine} (hx : XExt m0 M) {σ : List Var}
    (hs0 : scopeIndex σ (.temp 0) = some 0) {rest call data : UInt64} {restE callE : Expr}
    {d : Datum} (hrest : (rest = 0 ∧ restE = .const .unspecified) ∨
      (rest ≠ 0 ∧ Rep m0 tc M σ rest restE))
    (hcall : Rep m0 tc M σ call callE) (hd : DatumRep M.heap tc data d) :
    let k := if rest = 0 then 11 else 10
    Track t0 m0 (testNodes M rest call data) (room M) k ∧
      (k ≤ room M → XExt M (testNodes M rest call data) ∧
        Shape M (testNodes M rest call data) ∧
        Rep m0 tc (testNodes M rest call data) σ (testNodes M rest call data).val
          (.ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
            Demos.Scheme.Semantics.quoteCore d]) callE restE) ∧
        codeFoot (testNodes M rest call data).heap (testNodes M rest call data).val
            (.ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
              Demos.Scheme.Semantics.quoteCore d]) callE restE) =
          (if d.compound then footList M.heap data d else []) ++
            (codeFoot M.heap call callE ++ codeFoot M.heap rest restE)) := by
  intro k
  obtain ⟨M6, M7, M8, M9, M10, M11, M12, M13, M14, M15, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15, hc⟩ := testNodes_eq M rest call data
  obtain ⟨M16, e16⟩ : ∃ M', M' = node M15 C_IF M15.val 0 0 := ⟨_, rfl⟩
  rw [← e16] at hc
  rw [hc]
  -- the first node, or none
  have T6 : Track t0 m0 M6 (room M) (k - 10) := by
    rw [e6]
    rcases hrest with ⟨h0, -⟩ | ⟨h0, -⟩
    · have : (rest == 0) = true := by simp [h0]
      rw [ite_eq_left this, show k - 10 = 0 + 1 by simp [k, h0]]
      exact (Track.start hx).node ht0 hns _ _ _ _
    · have : ¬ ((rest == 0) = true) := by simp [h0]
      rw [ite_eq_right this, show k - 10 = 0 by simp [k, h0]]
      exact (Track.start hx).val _
  have hk10 : k = (k - 10) + 10 := by simp only [k]; split <;> omega
  have T16 : Track t0 m0 M16 (room M) k := by
    rw [hk10, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7]
    exact (((((((((T6.node ht0 hns _ _ _ _).node ht0 hns _ _ _ _).node ht0 hns _ _ _ _).node ht0 hns
      _ _ _ _).node ht0 hns _ _ _ _).node ht0 hns _ _ _ _).node ht0 hns _ _ _ _).node ht0 hns _ _
      _ _).node ht0 hns _ _ _ _).node ht0 hns _ _ _ _
  refine ⟨T16, fun hr => ?_⟩
  -- the successful allocations
  obtain ⟨X6, R6, S6, Y6⟩ : XExt M M6 ∧ Rep m0 tc M6 σ M6.val restE ∧ Shape M M6 ∧
      room M6 + (k - 10) = room M := by
    rcases hrest with ⟨h0, hE⟩ | ⟨h0, hR⟩
    · have : (rest == 0) = true := by simp [h0]
      rw [ite_eq_left this] at e6
      have N6 := node_ok hx (by simp only [k, h0, ite_eq_left] at hr; omega) C_CONST UNSPEC 0 0
        (FixedSlot.code (by decide) (Anchored.of_tag (by decide)) Anchored.zero Anchored.zero)
      rw [← e6] at N6
      refine ⟨N6.ext, ?_, N6.shape, by have := N6.room; simp only [k, h0, ite_eq_left]; omega⟩
      rw [N6.val, hE]; exact N6.const rfl
    · have : ¬ ((rest == 0) = true) := by simp [h0]
      rw [ite_eq_right this] at e6
      subst e6
      exact ⟨(XExt.refl hx.inv hx.live).upd M.x M.env rest M.nargs M.mode M.k, hR, Shape.val M rest,
        by simp only [k, h0]; rfl⟩
  have hx6 : XExt m0 M6 := hx.trans X6
  have N7 := node_ok hx6 (by omega) C_LREF 0 0 0 (fixed_lref _ _ _)
  rw [← e7] at N7
  have N8 := node_ok N7.ext0 (by have := N7.room; omega) C_CONST data 0 0
    (FixedSlot.code (by decide) ((X6.trans N7.ext).anchored
      (hd.anchored.mono fun _ hj => hj.mono (le_trans htc hx.top))) Anchored.zero Anchored.zero)
  rw [← e8] at N8
  have N9 := node_ok N8.ext0 (by have := N7.room; have := N8.room; omega)
    C_CONST (mkPrim P_MEMV) 0 0
    (FixedSlot.code (by decide) (Anchored.of_tag (by decide)) Anchored.zero Anchored.zero)
  rw [← e9] at N9
  have N10 := node_ok N9.ext0 (by have := N7.room; have := N8.room; have := N9.room; omega)
    C_CHAIN M8.val NONE 0
    (FixedSlot.code (by decide) (N9.ext.anchored N8.aval) Anchored.none Anchored.zero)
  rw [← e10] at N10
  have N11 := node_ok N10.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; omega)
    C_CHAIN M7.val M10.val 0
    (FixedSlot.code (by decide) ((N8.ext.trans (N9.ext.trans N10.ext)).anchored N7.aval)
      N10.aval Anchored.zero)
  rw [← e11] at N11
  have N12 := node_ok N11.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; have := N11.room; omega)
    C_APP M9.val M11.val 0
    (FixedSlot.code (by decide) ((N10.ext.trans N11.ext).anchored N9.aval) N11.aval Anchored.zero)
  rw [← e12] at N12
  have N13 := node_ok N12.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; have := N11.room
    have := N12.room; omega) C_CHAIN M6.val NONE 0
    (FixedSlot.code (by decide) ((N7.ext.trans (N8.ext.trans (N9.ext.trans (N10.ext.trans
      (N11.ext.trans N12.ext))))).anchored (R6.anchored fun _ hi => hi.2)) Anchored.none
      Anchored.zero)
  rw [← e13] at N13
  have N14 := node_ok N13.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; have := N11.room
    have := N12.room; have := N13.room; omega) C_CHAIN call M13.val 0
    (FixedSlot.code (by decide) ((X6.trans (N7.ext.trans (N8.ext.trans (N9.ext.trans
      (N10.ext.trans (N11.ext.trans (N12.ext.trans N13.ext))))))).anchored
      (hcall.anchored fun _ hi => hi.2)) N13.aval Anchored.zero)
  rw [← e14] at N14
  have N15 := node_ok N14.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; have := N11.room
    have := N12.room; have := N13.room; have := N14.room; omega) C_CHAIN M12.val M14.val 0
    (FixedSlot.code (by decide) ((N13.ext.trans N14.ext).anchored N12.aval) N14.aval Anchored.zero)
  rw [← e15] at N15
  have N16 := node_ok N15.ext0 (by
    have := N7.room; have := N8.room; have := N9.room; have := N10.room; have := N11.room
    have := N12.room; have := N13.room; have := N14.room; have := N15.room; omega)
    C_IF M15.val 0 0 (FixedSlot.code (by decide) N15.aval Anchored.zero Anchored.zero)
  rw [← e16] at N16
  -- the codes
  have R7 : Rep m0 tc M7 σ M7.val (.var (.temp 0)) := by
    rw [N7.val]; exact N7.lref rfl (by decide) hs0
  have R8 : Rep m0 tc M8 σ M8.val (.const (.datum d)) := by
    rw [N8.val]
    exact N8.const (hd.ext (X6.trans (N7.ext.trans N8.ext)) (le_trans htc hx.top))
  have R9 : Rep m0 tc M9 σ M9.val (.const (.prim .memv)) := by
    rw [N9.val]; exact N9.const ⟨P_MEMV, primRep_memv, rfl⟩
  have R10 : Chn m0 tc M10 σ M10.val [.const (.datum d)] := by
    rw [N10.val]; exact N10.chain htc N9.ext0 (R8.ext htc N8.ext0 N9.ext) .nil
  have R11 : Chn m0 tc M11 σ M11.val [.var (.temp 0), .const (.datum d)] := by
    rw [N11.val]
    exact N11.chain htc N10.ext0 (R7.ext htc N7.ext0 (N8.ext.trans (N9.ext.trans N10.ext))) R10
  have R12 : Rep m0 tc M12 σ M12.val (Demos.Scheme.Semantics.callPrim .memv
      [Demos.Scheme.Semantics.tempVar 0, Demos.Scheme.Semantics.quoteCore d]) := by
    rw [N12.val]
    exact N12.app htc N11.ext0 (R9.ext htc N9.ext0 (N10.ext.trans N11.ext)) R11 (by simp)
  have R13 : Chn m0 tc M13 σ M13.val [restE] := by
    rw [N13.val]
    exact N13.chain htc N12.ext0 (R6.ext htc hx6
      (N7.ext.trans (N8.ext.trans (N9.ext.trans (N10.ext.trans (N11.ext.trans N12.ext)))))) .nil
  have R14 : Chn m0 tc M14 σ M14.val [callE, restE] := by
    rw [N14.val]
    exact N14.chain htc N13.ext0 (hcall.ext htc hx (X6.trans (N7.ext.trans (N8.ext.trans
      (N9.ext.trans (N10.ext.trans (N11.ext.trans (N12.ext.trans N13.ext)))))))) R13
  have R15 : Chn m0 tc M15 σ M15.val
      [Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
        Demos.Scheme.Semantics.quoteCore d], callE, restE] := by
    rw [N15.val]
    exact N15.chain htc N14.ext0 (R12.ext htc N12.ext0 (N13.ext.trans N14.ext)) R14
  have R16 := N16.ite htc N15.ext0 R15
  -- the literals: the data's, the call's, and the later clauses'
  have f6 : codeFoot M6.heap M6.val restE = codeFoot M.heap rest restE := by
    rcases hrest with ⟨h0, hE⟩ | ⟨h0, -⟩
    · rw [hE, codeFoot_const_other _ _ (fun _ h => by cases h),
        codeFoot_const_other _ _ (fun _ h => by cases h)]
    · have : ¬ ((rest == 0) = true) := by simp [h0]
      rw [e6, ite_eq_right this]
  have X7_12 : XExt M7 M12 := N8.ext.trans (N9.ext.trans (N10.ext.trans (N11.ext.trans N12.ext)))
  have F10 : chainFoot M10.heap M10.val [.const (.datum d)] =
      if d.compound then footList M.heap data d else [] := by
    rw [N10.val, N10.foot_chain htc N9.ext0 (R8.ext htc N8.ext0 N9.ext) .nil, chainFoot_nil,
      List.append_nil, R8.foot_ext htc N8.ext0 N9.ext, N8.val, N8.foot_const,
      hd.footList_ext (X6.trans (N7.ext.trans N8.ext)) (le_trans htc hx.top)]
  have F11 : chainFoot M11.heap M11.val [.var (.temp 0), .const (.datum d)] =
      if d.compound then footList M.heap data d else [] := by
    rw [N11.val, N11.foot_chain htc N10.ext0
      (R7.ext htc N7.ext0 (N8.ext.trans (N9.ext.trans N10.ext))) R10, codeFoot_var,
      List.nil_append, F10]
  have F12 : codeFoot M12.heap M12.val (Demos.Scheme.Semantics.callPrim .memv
      [Demos.Scheme.Semantics.tempVar 0, Demos.Scheme.Semantics.quoteCore d]) =
      if d.compound then footList M.heap data d else [] := by
    show codeFoot M12.heap M12.val
      (.app (.const (.prim .memv)) [.var (.temp 0), .const (.datum d)]) = _
    rw [N12.val, N12.foot_app htc N11.ext0 (R9.ext htc N9.ext0 (N10.ext.trans N11.ext)) R11,
      codeFoot_const_other _ _ (fun _ h => by cases h), List.nil_append, F11]
  have F13 : chainFoot M13.heap M13.val [restE] = codeFoot M.heap rest restE := by
    rw [N13.val, N13.foot_chain htc N12.ext0 (R6.ext htc hx6 (N7.ext.trans X7_12)) .nil,
      chainFoot_nil, List.append_nil, R6.foot_ext htc hx6 (N7.ext.trans X7_12), f6]
  have X6_13 : XExt M M13 := X6.trans (N7.ext.trans (X7_12.trans N13.ext))
  have F14 : chainFoot M14.heap M14.val [callE, restE] =
      codeFoot M.heap call callE ++ codeFoot M.heap rest restE := by
    rw [N14.val, N14.foot_chain htc N13.ext0 (hcall.ext htc hx X6_13) R13,
      hcall.foot_ext htc hx X6_13, F13]
  have F16 : codeFoot M16.heap M16.val
      (.ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
        Demos.Scheme.Semantics.quoteCore d]) callE restE) =
      (if d.compound then footList M.heap data d else []) ++
        (codeFoot M.heap call callE ++ codeFoot M.heap rest restE) := by
    rw [N16.val, N16.foot_ite htc N15.ext0 R15, N15.val,
      N15.foot_chain htc N14.ext0 (R12.ext htc N12.ext0 (N13.ext.trans N14.ext)) R14,
      R12.foot_ext htc N12.ext0 (N13.ext.trans N14.ext), F12, F14]
  refine ⟨X6.trans (N7.ext.trans (N8.ext.trans (N9.ext.trans (N10.ext.trans (N11.ext.trans
    (N12.ext.trans (N13.ext.trans (N14.ext.trans (N15.ext.trans N16.ext))))))))),
    S6.trans (N7.shape.trans (N8.shape.trans (N9.shape.trans (N10.shape.trans (N11.shape.trans
      (N12.shape.trans (N13.shape.trans (N14.shape.trans (N15.shape.trans N16.shape))))))))),
    ?_, F16⟩
  rw [N16.val]; exact R16

end Builders

theorem ofNat_sub {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    UInt64.ofNat b - UInt64.ofNat a = UInt64.ofNat (b - a) := by
  apply UInt64.toNat_inj.mp
  have ha' : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hb' : (UInt64.ofNat b).toNat = b :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha', hb']; exact hab), ha', hb',
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]

theorem codeAt_ne_zero {h : Array Slot} {N : Nat → Prop} {w : UInt64} {i : Nat} {sub : UInt64}
    (ha : CodeAt h N w i sub) : w ≠ 0 := by
  rw [ha.1]; exact ref_ne_zero (by have := ha.2.2.2.1; omega)

theorem codeRep_ne_zero {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h t N K σ w e) : w ≠ 0 := by
  cases hc with
  | const ha _ => exact codeAt_ne_zero ha
  | lref ha _ _ _ => exact codeAt_ne_zero ha
  | gref ha _ _ => exact codeAt_ne_zero ha
  | lset ha _ _ _ _ => exact codeAt_ne_zero ha
  | gset ha _ _ _ => exact codeAt_ne_zero ha
  | ite ha _ => exact codeAt_ne_zero ha
  | lam ha _ _ _ _ => exact codeAt_ne_zero ha
  | app ha _ _ _ => exact codeAt_ne_zero ha

theorem caseCond_drop {cls : List Datum} {q : Nat} (hq : q < cls.length) (i : Nat) :
    caseCond i (cls.drop q) =
      if clauseData cls[q] == .sym (kw "else") then callThunk i
      else .ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
        Demos.Scheme.Semantics.quoteCore (clauseData cls[q])]) (callThunk i)
        (caseCond (i + 1) (cls.drop (q + 1))) := by
  rw [List.drop_eq_getElem_cons hq, caseCond]

/-- The invariant of the loop of `caseBody` after `j` clauses from the last, with the literals of
the code among the data of those clauses. -/
def caseInv (t0 tc : Nat) (m0 ME : Machine) (σ : List Var) (N : Nat) (C : Datum) (cw : UInt64)
    (j : Nat) (st : Machine × UInt64) : Prop :=
  (Spent t0 m0 st.1 ∧ room ME < 16 * j) ∨
    (XExt ME st.1 ∧ Shape ME st.1 ∧ room ME ≤ room st.1 + 16 * j ∧ (j = 0 → st.2 = 0) ∧
      (0 < j → st.2 ≠ 0 ∧ Rep m0 tc st.1 σ st.2 (caseCond (N - j + 1) ((cars C).drop (N - j))) ∧
        codeFoot st.1.heap st.2 (caseCond (N - j + 1) ((cars C).drop (N - j))) <+
          dataFoot ME.heap (goW ME.heap (N - j) cw) (dropTail C (N - j))))

/-- The loop of `caseBody` over `N` clauses: out of space, or the code of the `cond`, after at most
16 allocations for each clause. -/
theorem caseBody_spec {t0 tc : Nat} {m0 : Machine} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (htc : tc ≤ m0.top.toNat) {ME : Machine} (hx : XExt m0 ME) {σ : List Var} {N : Nat}
    (hN1 : 1 ≤ N) (hN : N < 2 ^ 24) (hσ : ∀ q ≤ N, scopeIndex σ (.temp q) = some q)
    {cw : UInt64} {C : Datum} (hC : DatumRep ME.heap tc cw C) (hlen : (cars C).length = N)
    (hpair : ∀ c ∈ cars C, ∃ d s, c = .pair d s) :
    (Spent t0 m0 (caseBody ME cw (UInt64.ofNat N)) ∧ room ME < 16 * N) ∨
      (XExt ME (caseBody ME cw (UInt64.ofNat N)) ∧ Shape ME (caseBody ME cw (UInt64.ofNat N)) ∧
        room ME ≤ room (caseBody ME cw (UInt64.ofNat N)) + 16 * N ∧
        Rep m0 tc (caseBody ME cw (UInt64.ofNat N)) σ (caseBody ME cw (UInt64.ofNat N)).val
          (caseCond 1 (cars C)) ∧
        codeFoot (caseBody ME cw (UInt64.ofNat N)).heap (caseBody ME cw (UInt64.ofNat N)).val
          (caseCond 1 (cars C)) <+ dataFoot ME.heap cw C) := by
  have htcE : tc ≤ ME.top.toNat := le_trans htc hx.top
  let P := caseInv t0 tc m0 ME σ N C cw
  have h0 : P 0 (ME, 0) := Or.inr ⟨XExt.refl hx.inv hx.live, Shape.refl ME,
    by show room ME ≤ room ME + 16 * 0; omega, fun _ => rfl, fun h => absurd h (by omega)⟩
  have hNN : (UInt64.ofNat N).toNat = N :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hstep : ∀ j st, j < (UInt64.ofNat N).toNat → P j st →
      P (j + 1) (caseStep cw (UInt64.ofNat N) (UInt64.ofNat j) st) := by
    rintro j ⟨m, v⟩ hj hP
    rw [hNN] at hj
    obtain ⟨q, hq⟩ : ∃ q, N - j = q + 1 := ⟨N - j - 1, by omega⟩
    have hi : UInt64.ofNat N - UInt64.ofNat j = UInt64.ofNat (q + 1) := by
      rw [ofNat_sub (by omega) (by omega), hq]
    have hi1 : UInt64.ofNat (q + 1) - 1 = UInt64.ofNat q := by
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ofNat_sub (by omega) (by omega)]; rfl
    have hcs : caseStep cw (UInt64.ofNat N) (UInt64.ofNat j) (m, v) =
        if keywordOf (callNodes m (UInt64.ofNat (q + 1))).heap
            (fa m.heap (listAt m.heap cw (UInt64.ofNat q))) == KW_ELSE then
          (callNodes m (UInt64.ofNat (q + 1)), (callNodes m (UInt64.ofNat (q + 1))).val)
        else (testNodes (callNodes m (UInt64.ofNat (q + 1))) v
            (callNodes m (UInt64.ofNat (q + 1))).val (fa m.heap (listAt m.heap cw (UInt64.ofNat q))),
          (testNodes (callNodes m (UInt64.ofNat (q + 1))) v
            (callNodes m (UInt64.ofNat (q + 1))).val
            (fa m.heap (listAt m.heap cw (UInt64.ofNat q)))).val) := by
      unfold caseStep; rw [hi, hi1]
    rw [hcs]
    have hdrop : N - (j + 1) = q := by omega
    simp only [P, caseInv] at hP
    rcases hP with ⟨hs, hr⟩ | ⟨hxm, hsh, hrm, hv0, hvr⟩
    · have hs5 := callNodes_spent hs (UInt64.ofNat (q + 1))
      generalize callNodes m (UInt64.ofNat (q + 1)) = M5 at hs5 ⊢
      generalize fa m.heap (listAt m.heap cw (UInt64.ofNat q)) = dataW
      by_cases hc : (keywordOf M5.heap dataW == KW_ELSE) = true
      · rw [ite_eq_left hc]; simp only [P, caseInv]; exact Or.inl ⟨hs5, by omega⟩
      · rw [ite_eq_right hc]
        have hs16 := testNodes_spent hs5 v M5.val dataW
        generalize testNodes M5 v M5.val dataW = M16 at hs16 ⊢
        simp only [P, caseInv]
        exact Or.inl ⟨hs16, by omega⟩
    -- the clause `q`
    have hqN : q < (cars C).length := by omega
    have hcl := listAt_rep (hC.ext hxm htcE) hqN (by omega)
    obtain ⟨d, s', hcq⟩ := hpair _ (List.getElem_mem hqN)
    rw [hcq] at hcl
    have hdw := (fa_pair hcl).1
    have hcc := caseCond_drop hqN (q + 1)
    rw [hcq] at hcc
    simp only [clauseData] at hcc
    -- the clause's words in `ME`, and the data of the clauses from `q`
    have hdsME : DataSame ME.heap m.heap tc :=
      DataSame.of_agree fun i hi => hxm.agree i (hi.mono htcE)
    have hgo : DatumRep ME.heap tc (goW ME.heap q cw) (dropTail C q) :=
      dropTail_go C cw q hC (by omega)
    obtain ⟨rest', hdt⟩ := dropTail_pair C q hqN
    rw [hdt, hcq] at hgo
    have hW : fa m.heap (listAt m.heap cw (UInt64.ofNat q)) =
        fa ME.heap (fa ME.heap (goW ME.heap q cw)) := by
      rw [listAt_eq m.heap (q := q) (by omega) cw, goW_same hdsME q C cw hC (by omega),
        (pair_same hdsME hgo).1, (pair_same hdsME (fa_pair hgo).1).1]
    have hdME := (fa_pair (fa_pair hgo).1).1
    have hDF : dataFoot ME.heap (goW ME.heap q cw) (dropTail C q) =
        footList ME.heap (fa ME.heap (fa ME.heap (goW ME.heap q cw))) d ++
          dataFoot ME.heap (goW ME.heap (q + 1) cw) (dropTail C (q + 1)) := by
      rw [dropTail_succ C q hdt, goW_succ, hdt, hcq]; rfl
    obtain ⟨T5, hS5⟩ := callNodes_spec (t0 := t0) (tc := tc) ht0 hns htc (hx.trans hxm) (σ := σ)
      (n := q + 1) (by omega) (hσ (q + 1) (by omega))
    generalize callNodes m (UInt64.ofNat (q + 1)) = M5 at T5 hS5 ⊢
    generalize hgw : fa m.heap (listAt m.heap cw (UInt64.ofNat q)) = dataW at hdw ⊢
    have hdW : dataW = fa ME.heap (fa ME.heap (goW ME.heap q cw)) := hgw.symm.trans hW
    by_cases h5 : 5 ≤ room m
    · obtain ⟨X5, S5, R5⟩ := hS5 h5
      have Y5 := (T5.ok h5).2
      have hx5 : XExt m0 M5 := (hx.trans hxm).trans X5
      have hd5 := hdw.ext X5 (le_trans htcE hxm.top)
      have hkw := keywordOf_else hd5
      by_cases he : d = .sym (kw "else")
      · have hc1 : (keywordOf M5.heap dataW == KW_ELSE) = true := by rw [hkw]; simp [he]
        rw [ite_eq_left hc1]
        simp only [P, caseInv]
        have hbe : (d == Datum.sym (kw "else")) = true := by simp [he]
        have hce :
            caseCond (N - (j + 1) + 1) ((cars C).drop (N - (j + 1))) = callThunk (q + 1) := by
          rw [hdrop, hcc]
          simp only [hbe, ↓reduceIte]
        refine Or.inr ⟨hxm.trans X5, hsh.trans S5, by omega, fun h => absurd h (by omega),
          fun _ => ⟨codeRep_ne_zero R5, by rw [hce]; exact R5, ?_⟩⟩
        rw [hce, codeFoot_callThunk]
        exact List.nil_sublist _
      · have hc1 : ¬ ((keywordOf M5.heap dataW == KW_ELSE) = true) := by rw [hkw]; simp [he]
        rw [ite_eq_right hc1]
        have hrest : (v = 0 ∧ caseCond (q + 1 + 1) ((cars C).drop (q + 1)) = .const .unspecified) ∨
            (v ≠ 0 ∧ Rep m0 tc M5 σ v (caseCond (q + 1 + 1) ((cars C).drop (q + 1)))) := by
          by_cases hj0 : j = 0
          · subst hj0
            refine Or.inl ⟨hv0 rfl, ?_⟩
            rw [List.drop_eq_nil_of_le (by omega), caseCond]
          · obtain ⟨hv, hR, -⟩ := hvr (by omega)
            refine Or.inr ⟨hv, ?_⟩
            rw [show q + 1 + 1 = N - j + 1 by omega, show q + 1 = N - j by omega]
            exact hR.ext htc (hx.trans hxm) X5
        have hrestF : codeFoot M5.heap v (caseCond (q + 1 + 1) ((cars C).drop (q + 1))) <+
            dataFoot ME.heap (goW ME.heap (q + 1) cw) (dropTail C (q + 1)) := by
          by_cases hj0 : j = 0
          · subst hj0
            rw [hv0 rfl, List.drop_eq_nil_of_le (by omega), caseCond,
              codeFoot_const_other _ _ (fun _ h => by cases h)]
            exact List.nil_sublist _
          · obtain ⟨hv, hR, hS⟩ := hvr (by omega)
            rw [show q + 1 + 1 = N - j + 1 by omega, show q + 1 = N - j by omega,
              hR.foot_ext htc (hx.trans hxm) X5]
            exact hS
        obtain ⟨T16, hS16⟩ := testNodes_spec (t0 := t0) ht0 hns htc hx5 (hσ 0 (by omega)) hrest R5
          hd5
        generalize testNodes M5 v M5.val dataW = M16 at T16 hS16 ⊢
        have hk11 : (if v = 0 then 11 else 10) ≤ 11 := by split <;> omega
        by_cases hk : (if v = 0 then 11 else 10) ≤ room M5
        · obtain ⟨X16, S16, R16, F16⟩ := hS16 hk
          have Y16 := (T16.ok hk).2
          have hbe : (d == Datum.sym (kw "else")) = false := by simp [he]
          have hce : caseCond (N - (j + 1) + 1) ((cars C).drop (N - (j + 1))) =
              .ite (Demos.Scheme.Semantics.callPrim .memv [Demos.Scheme.Semantics.tempVar 0,
                Demos.Scheme.Semantics.quoteCore d]) (callThunk (q + 1))
                (caseCond (q + 1 + 1) ((cars C).drop (q + 1))) := by
            rw [hdrop, hcc]
            simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          simp only [P, caseInv]
          refine Or.inr ⟨hxm.trans (X5.trans X16), hsh.trans (S5.trans S16), by omega,
            fun h => absurd h (by omega),
            fun _ => ⟨codeRep_ne_zero R16, by rw [hce]; exact R16, ?_⟩⟩
          rw [hce, F16, codeFoot_callThunk, List.nil_append, hdrop, hDF, hdW,
            hdME.footList_ext (hxm.trans X5) htcE]
          refine List.Sublist.append ?_ hrestF
          split
          · exact List.Sublist.refl _
          · exact List.nil_sublist _
        · simp only [P, caseInv]
          exact Or.inl ⟨T16.spent (by omega), by omega⟩
    · have hs5 := T5.spent (by omega)
      by_cases hc : (keywordOf M5.heap dataW == KW_ELSE) = true
      · rw [ite_eq_left hc]; simp only [P, caseInv]; exact Or.inl ⟨hs5, by omega⟩
      · rw [ite_eq_right hc]
        have hs16 := testNodes_spent hs5 v M5.val dataW
        generalize testNodes M5 v M5.val dataW = M16 at hs16 ⊢
        simp only [P, caseInv]
        exact Or.inl ⟨hs16, by omega⟩
  have hfin := LeanExe.Dialect.loop_induction P h0 hstep
  rw [hNN] at hfin
  simp only [P, caseInv] at hfin
  rw [caseBody_eq]
  simp only []
  generalize LeanExe.loop (UInt64.ofNat N) (ME, 0) (caseStep cw (UInt64.ofNat N)) = st at hfin ⊢
  rcases hfin with ⟨hs, hr⟩ | ⟨hxm, hsh, hrm, _, hvr⟩
  · refine Or.inl ⟨?_, hr⟩
    split
    · exact hs.node _ _ _ _
    · exact spentVal hs _
  · obtain ⟨hv, hR, hS⟩ := hvr (by omega)
    have hv' : ¬ ((st.2 == 0) = true) := by simp [hv]
    rw [ite_eq_right hv']
    refine Or.inr ⟨hxm.upd st.1.x st.1.env st.2 st.1.nargs st.1.mode st.1.k,
      hsh.trans (Shape.val _ _), hrm, ?_, ?_⟩
    · rw [show N - N + 1 = 1 by omega, show N - N = 0 by omega, List.drop_zero] at hR
      exact hR
    · rw [show N - N + 1 = 1 by omega, show N - N = 0 by omega, List.drop_zero, dropTail_zero,
        show goW ME.heap 0 cw = cw from rfl] at hS
      exact hS

/-! ## The walk of the clauses -/

/-- The slots that the walk of the clauses `R` may allocate: each body at the rate of a datum's
expansion. -/
def wcost : Datum → Nat
  | .pair (.pair _ seq) more => 32 * datumCost seq + wcost more
  | _ => 0

theorem datumCost_ge : ∀ X : Datum, 2 * (cars X).length < datumCost X + 1
  | .pair a d => by
    have := datumCost_ge d; have := datumCost_pos a
    simp only [cars, datumCost, List.length_cons]; omega
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => by
    simp [cars, datumCost]

theorem wcost_le : ∀ R : Datum, wcost R + 64 * (cars R).length ≤ 32 * datumCost R
  | .pair (.pair d s) more => by
    have := wcost_le more; have := datumCost_pos d
    simp only [wcost, cars, datumCost, List.length_cons]; omega
  | .pair .nil more | .pair (.bool _) more | .pair (.int _) more | .pair (.char _) more
  | .pair (.str _) more | .pair (.sym _) more | .pair (.vec _) more => by
    have := datumCost_ge more
    simp only [wcost, cars, datumCost, List.length_cons]; omega
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ | .vec _ => by simp [wcost, cars]

/-- The walk at the clauses `R`: mode `CASECL` under the frame `X_CASEWALK` at slot `g`, which holds
the frame `X_CASE` at slot `f` below it, the clauses' word `wl`, the last cell `L` of the chain of
the thunks so far, and the scope. -/
structure ClauseAt (tc : Nat) (m0 W : Machine) (g L f : Nat) (wl scope : UInt64) (R : Datum)
    (σ : List Var) : Prop where
  ext : XExt m0 W
  mode : W.mode = CASECL
  k : W.k = ref g
  frame : W.heap[g]! = ⟨mkKind K_FRAME X_CASEWALK 1, ref f, wl, ref L, scope⟩
  rest : DatumRep W.heap tc wl R
  scope : ScopeRep W.heap W.top.toNat scope σ
  cell : (W.heap[L]!).kind = codeKind C_CHAIN
  cellb : (W.heap[L]!).b = NONE
  g_new : NewIn m0 W g
  L_new : NewIn m0 W L
  gL : g ≠ L
  tree : (seqFoot W.heap wl R).Nodup

/-- The end of the walk: out of space, the first error, or the token `LISTDONE` returned to the
frame `X_CASE` with the chain of the thunks from field `b` of the cell `L`, its literals on
disjoint slots of `S`, and every other slot in use at the walk's start unchanged but the frame
`g`.  At the first error every slot that the steps from `m0` allocated is fixed. -/
structure CEnd (t0 tc : Nat) (m0 W W' : Machine) (g L f : Nat) (σ : List Var) (cost : Nat)
    (S : List Nat) (r : Except SyntaxError (List Expr × Expr)) : Prop where
  inv : Inv W'
  regs : ExpRegs m0 W'
  top_le : m0.top.toNat ≤ W'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < W'.top.toNat → kindByte (W'.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m0 W'
  out : (W'.status = S_SPACE ∧ room W < cost) ∨
    (∃ ts body, r = .ok (ts, body) ∧ XExt m0 W' ∧ W'.mode = EXPANDED ∧ W'.k = ref f ∧
      W'.val = LISTDONE ∧ W.top.toNat ≤ W'.top.toNat ∧ room W ≤ room W' + cost ∧
      (∀ i, Used W.heap W.top.toNat i → i ≠ L → i ≠ g → W'.heap[i]! = W.heap[i]!) ∧
      (W'.heap[L]!).kind = (W.heap[L]!).kind ∧ (W'.heap[L]!).a = (W.heap[L]!).a ∧
      Chn m0 tc W' σ (W'.heap[L]!).b ts ∧ Within (chainFoot W'.heap (W'.heap[L]!).b ts) S) ∨
    (∃ err, r = .error err ∧ room W ≤ room W' + cost ∧
      (∀ i, Used m0.heap m0.top.toNat i → W'.heap[i]! = m0.heap[i]!) ∧
      (∀ i, NewIn m0 W' i → SlotFixed W'.heap W'.top.toNat i) ∧ SynEnd W' err)

theorem CEnd.spent {t0 tc : Nat} {m0 W M : Machine} {g L f : Nat} {σ : List Var} {cost : Nat}
    {S : List Nat} {r : Except SyntaxError (List Expr × Expr)} (hs : Spent t0 m0 M)
    (hr : room W < cost) : CEnd t0 tc m0 W M g L f σ cost S r :=
  ⟨hs.inv, hs.regs, hs.top_le, hs.noSyms, hs.plain, Or.inl ⟨hs.status, hr⟩⟩

theorem CEnd.error {t0 tc : Nat} {m0 W M : Machine} {g L f : Nat} {σ : List Var} {cost : Nat}
    {S : List Nat} {err : SyntaxError} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err)
    (hroom : room W ≤ room M + cost) :
    CEnd t0 tc m0 W (syntaxError M entry detail) g L f σ cost S (.error err) := by
  obtain ⟨v, st, md, e, hend⟩ := syntaxError_end hx.live entry detail hne he
  rw [e] at hend ⊢
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms ht0 hns i h1 h2, hx.plain,
    Or.inr (Or.inr ⟨err, rfl, hroom, hx.agree, hx.fixed, hend⟩)⟩

theorem spent_startList {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (cell l : UInt64) :
    Spent t0 m (startList M cell l) := by
  unfold startList
  exact Spent.ite (fun _ => (hs.pushFrame _ _ _ _).upd _ _ _ _ _ _) (fun _ => hs.upd _ _ _ _ _ _)

theorem spent_startBody {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (lam body kw : UInt64) :
    Spent t0 m (startBody M lam body kw) := by
  unfold startBody
  exact Spent.ite (fun _ => spent_startList ((hs.node _ _ _ _).setC _ _) _ _)
    (fun _ => hs.syntaxError _ _)

/-- The part of `caseClause` after the allocation of the thunk's node. -/
def clauseRest (M1 : Machine) (wL fr more scope seq : UInt64) : Machine :=
  let lam := M1.val
  let m := node M1 C_CHAIN lam NONE 0
  let cell := m.val
  let m := setB (setC (setB m wL cell) fr cell) fr more
  startBody { m with env := scope } lam seq KW_CASE

theorem caseClause_eq {M : Machine} {g : Nat} (hk : M.k = ref g) (hg : g < 2 ^ 61)
    {kind fa' wl wL scope : UInt64} (hs : M.heap[g]! = ⟨kind, fa', wl, wL, scope⟩) :
    caseClause M =
      if wl == NILV then expanded { M with k := fa' } LISTDONE
      else if isPair M.heap wl && isPair M.heap (fa M.heap wl) then
        if (keywordOf M.heap (fa M.heap (fa M.heap wl)) == KW_ELSE) && (fb M.heap wl != NILV) then
          syntaxError M M_BADFORM KW_CASE
        else if !(keywordOf M.heap (fa M.heap (fa M.heap wl)) == KW_ELSE) &&
            !isProperList M.heap (fa M.heap (fa M.heap wl)) then
          syntaxError M M_BADFORM KW_CASE
        else clauseRest (node M C_LAMBDA 0 0 NONE) wL (ref g) (fb M.heap wl) scope
          (fb M.heap (fa M.heap wl))
      else syntaxError M M_BADFORM KW_CASE := by
  have hsl : slotAt M.heap M.k = ⟨kind, fa', wl, wL, scope⟩ := by rw [hk, slotAt_ref _ hg, hs]
  unfold caseClause clauseRest
  simp only [hsl]
  rw [hk]

/-- A write of field `b` or `c` of a slot that the steps allocated keeps the extension when the
word written refers to no slot or to a slot in use. -/
theorem extSetB {m M : Machine} (hx : XExt m M) {i : Nat} (hi : NewIn m M i)
    (hi61 : i < 2 ^ 61) (hk : NewKind (M.heap[i]!).kind) (w : UInt64)
    (hw : Anchored M.heap M.top.toNat w) : XExt m (setB M (ref i) w) := by
  rw [setB_eq _ hi61]; exact hx.write hi _ hk (FixedSlot.setB ((hx.fixed i hi).of_eq rfl) hw)

theorem extSetC {m M : Machine} (hx : XExt m M) {i : Nat} (hi : NewIn m M i)
    (hi61 : i < 2 ^ 61) (hk : NewKind (M.heap[i]!).kind) (w : UInt64)
    (hw : Anchored M.heap M.top.toNat w) : XExt m (setC M (ref i) w) := by
  rw [setC_eq _ hi61]; exact hx.write hi _ hk (FixedSlot.setC ((hx.fixed i hi).of_eq rfl) hw)

theorem setB_get {M : Machine} {i : Nat} (hi61 : i < 2 ^ 61) (hsz : i < M.heap.size) (w : UInt64)
    (j : Nat) : (setB M (ref i) w).heap[j]! =
      if j = i then ⟨(M.heap[i]!).kind, (M.heap[i]!).a, w, (M.heap[i]!).c, (M.heap[i]!).d⟩
      else M.heap[j]! := by
  rw [setB_eq _ hi61]; exact set_get hsz _ j

theorem setC_get {M : Machine} {i : Nat} (hi61 : i < 2 ^ 61) (hsz : i < M.heap.size) (w : UInt64)
    (j : Nat) : (setC M (ref i) w).heap[j]! =
      if j = i then ⟨(M.heap[i]!).kind, (M.heap[i]!).a, (M.heap[i]!).b, w, (M.heap[i]!).d⟩
      else M.heap[j]! := by
  rw [setC_eq _ hi61]; exact set_get hsz _ j

theorem ExpRegs.of_both {m A B : Machine} (h1 : ExpRegs m A) (h2 : ExpRegs m B) : ExpRegs A B := by
  rw [ExpRegs.iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
    b21, b22⟩ := h2
  exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm, b5.trans a5.symm,
    b6.trans a6.symm, b7.trans a7.symm, b8.trans a8.symm, b9.trans a9.symm, b10.trans a10.symm,
    b11.trans a11.symm, b12.trans a12.symm, b13.trans a13.symm, b14.trans a14.symm,
    b15.trans a15.symm, b16.trans a16.symm, b17.trans a17.symm, b18.trans a18.symm,
    b19.trans a19.symm, b20.trans a20.symm, b21.trans a21.symm, b22.trans a22.symm⟩

theorem synErr_badForm {h : Array Slot} {t : Nat} :
    SynErr h t (S_SYNTAX + M_BADFORM) KW_CASE (.badForm (kw "case")) := ⟨rfl, kwCode_case.symm⟩

theorem noGc_of {M : Machine} {md : UInt64} (hm : M.mode = md) (h1 : md ≠ EVAL)
    (h2 : md ≠ RETURN) (h3 : md ≠ APPLY) : NoGc M :=
  ⟨by rw [hm]; exact h1, by rw [hm]; exact h2, by rw [hm]; exact h3⟩

theorem expandBody_other (k : Sym) (X : Datum) (h : ∀ a d, X ≠ .pair a d) :
    Demos.Scheme.Semantics.expandBody k X = .error (.badForm k) := by
  cases X with
  | pair a d => exact absurd rfl (h a d)
  | _ => simp [Demos.Scheme.Semantics.expandBody]

/-- The reference's clause of `case` that passes the checks of its form: the body's error, then
the later clauses' error, or a thunk before the later thunks. -/
theorem expandCase_main {i : Nat} {data seq more : Datum}
    (h1 : ¬ (data = .sym (kw "else") ∧ more ≠ .nil))
    (h2 : ¬ (data ≠ .sym (kw "else") ∧ data.toList?.isNone)) :
    (∀ e, Demos.Scheme.Semantics.expandBody (kw "case") seq = .error e →
      Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) = .error e) ∧
    (∀ cs l, Demos.Scheme.Semantics.expandBody (kw "case") seq = .ok (cs, l) →
      ∀ e, Demos.Scheme.Semantics.expandCase (i + 1) more = .error e →
        Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) = .error e) ∧
    (∀ cs l, Demos.Scheme.Semantics.expandBody (kw "case") seq = .ok (cs, l) →
      ∀ ts b, Demos.Scheme.Semantics.expandCase (i + 1) more = .ok (ts, b) →
        ∃ body, Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) =
          .ok (.lam [] none cs l :: ts, body)) := by
  rw [expandCase_clause]
  by_cases he : data = .sym (kw "else")
  · have hm : more = .nil := by by_contra hm; exact h1 ⟨he, hm⟩
    subst hm
    have he' : (data == .sym (kw "else")) = true := by simp [he]
    simp only [he', beq_self_eq_true, ↓reduceIte, expandCase_nil]
    refine ⟨fun e h => by rw [h], fun _ _ _ e h => by simp at h, fun cs l h ts b hr => ?_⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    rw [h, ← hr.1]
    exact ⟨_, rfl⟩
  · have he' : (data == .sym (kw "else")) = false := by simp [he]
    have hl : data.toList?.isNone = false := by
      by_contra hl; exact h2 ⟨he, by simpa using hl⟩
    simp only [he', Bool.false_eq_true, ↓reduceIte, hl]
    refine ⟨fun e h => by rw [h], fun cs l h e hr => by rw [h, hr], fun cs l h ts b hr => ?_⟩
    rw [h, hr]
    exact ⟨_, rfl⟩

theorem startBody_pair {M : Machine} {lam body kw : UInt64} (hp : isPair M.heap body = true) :
    startBody M lam body kw =
      startList (setC (node M C_CHAIN 0 NONE 0) lam (node M C_CHAIN 0 NONE 0).val)
        (node M C_CHAIN 0 NONE 0).val body := by
  unfold startBody; rw [ite_eq_left hp]

theorem startBody_bad {M : Machine} {lam body kw : UInt64} (hp : ¬ isPair M.heap body = true) :
    startBody M lam body kw = syntaxError M M_BADFORM kw := by
  unfold startBody; rw [ite_eq_right hp]

theorem startList_pair {M : Machine} {cell l : UInt64} (hp : isPair M.heap l = true) :
    startList M cell l =
      { pushFrame M X_LIST (fb M.heap l) cell M.env with
        x := fa (pushFrame M X_LIST (fb M.heap l) cell M.env).heap l, mode := EXPAND } := by
  unfold startList; rw [ite_eq_left hp]

theorem spent_pushFrame {t0 : Nat} {m M : Machine} (hx : XExt m M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M = 0) (sub b c d : UInt64) : Spent t0 m (pushFrame M sub b c d) := by
  rw [pushFrame_eq]; exact (Spent.of_full hx ht0 hns h _ _ _ _ _).upd _ _ _ _ _ _

theorem clauseRest_eq (M1 : Machine) (wL fr more scope seq : UInt64) :
    ∃ W2 W5 : Machine, W2 = node M1 C_CHAIN M1.val NONE 0 ∧
      W5 = setB (setC (setB W2 wL W2.val) fr W2.val) fr more ∧
      clauseRest M1 wL fr more scope seq = startBody { W5 with env := scope } M1.val seq KW_CASE :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- Data and scopes survive writes of a code node `L` and of a frame `g` that is no scope entry. -/
theorem dataSame_gen {h h' : Array Slot} {t L g : Nat} (hL : kindByte (h[L]!).kind = K_CODE)
    (hg1 : kindByte (h[g]!).kind = K_FRAME) (hg2 : (h[g]!).kind ≠ mkKind K_FRAME X_SCOPE 0)
    (hag : ∀ j, Used h t j → j ≠ L → j ≠ g → h'[j]! = h[j]!) : DataSame h h' t := by
  intro j hj hk
  refine hag j hj ?_ ?_
  · rintro rfl
    rcases hk with ⟨h1, _⟩ | h2
    · exact h1 hL
    · rw [h2] at hL; exact absurd hL (by decide)
  · rintro rfl
    rcases hk with ⟨_, h2⟩ | h2
    · exact h2 hg1
    · exact hg2 h2

/-- Data and scopes survive writes of a code cell `L` and of the frame `X_CASEWALK` at `g`. -/
theorem dataSame_of {h h' : Array Slot} {t L g : Nat} (hL : kindByte (h[L]!).kind = K_CODE)
    (hg : (h[g]!).kind = mkKind K_FRAME X_CASEWALK 1)
    (hag : ∀ j, Used h t j → j ≠ L → j ≠ g → h'[j]! = h[j]!) : DataSame h h' t :=
  dataSame_gen hL (by rw [hg]; exact kindByte_frame _ _ (by decide)) (by rw [hg]; decide) hag

/-- The machine `Y` is `M` with the slot `i`, which the steps from `m` allocated, rewritten to `s`.
The slots that the steps from `m` allocated are fixed at a later machine `W` that agrees with `Y`,
keeps the slots in use at `Y` in use, and fixes the slots that it allocated, when `s` is fixed at
`W`. -/
theorem fixed_unset {m M Y W : Machine} {i : Nat} {s : Slot} (hx : XExt m M) (hi : NewIn m M i)
    (hYh : Y.heap = M.heap.set! i s) (hYt : Y.top = M.top) (hsk : kindByte s.kind ≠ 0)
    (hag : ∀ j, Used Y.heap Y.top.toNat j → W.heap[j]! = Y.heap[j]!)
    (hUW : ∀ j, Used Y.heap Y.top.toNat j → Used W.heap W.top.toNat j)
    (hfix : ∀ j, NewIn Y W j → SlotFixed W.heap W.top.toNat j)
    (hs : FixedSlot W.heap W.top.toNat s) : ∀ j, NewIn m W j → SlotFixed W.heap W.top.toNat j := by
  have hsz : i < M.heap.size := lt_size_of_kind hi.2.2.2
  have hg : ∀ j, Y.heap[j]! = if j = i then s else M.heap[j]! := fun j => by
    rw [hYh]; exact set_get hsz s j
  have hMY : ∀ j, Used M.heap M.top.toNat j → Used Y.heap Y.top.toNat j := fun j hj =>
    ⟨hj.1, by rw [hYt]; exact hj.2.1, by
      rw [hg]
      by_cases e : j = i
      · rw [ite_eq_left e]; exact hsk
      · rw [ite_eq_right e]; exact hj.2.2⟩
  intro j hj
  by_cases hY : Used Y.heap Y.top.toNat j
  · by_cases e : j = i
    · show FixedSlot W.heap W.top.toNat W.heap[j]!
      rw [hag j hY, hg, ite_eq_left e]; exact hs
    · have hM : Used M.heap M.top.toNat j :=
        ⟨hY.1, by rw [← hYt]; exact hY.2.1, by have := hY.2.2; rwa [hg, ite_eq_right e] at this⟩
      exact SlotFixed.mono (fun k hk => hUW k (hMY k hk)) (by rw [hag j hY, hg, ite_eq_right e])
        (hx.fixed j ⟨hj.1, hM⟩)
  · exact hfix j ⟨hY, hj.2⟩

/-- An extension `W` of the machine `Y`, which is `M` with the slot `i` that the steps from `m`
allocated rewritten to `s`, extends `m` when `s` has a new kind and is fixed at `W`. -/
theorem XExt.unset {m M Y W : Machine} {i : Nat} {s : Slot} (hx : XExt m M) (hi : NewIn m M i)
    (hYh : Y.heap = M.heap.set! i s) (hYt : Y.top = M.top) (hYr : ExpRegs M Y)
    (hk : NewKind s.kind) (hW : XExt Y W) (hs : FixedSlot W.heap W.top.toNat s) : XExt m W := by
  have hsz : i < M.heap.size := lt_size_of_kind hi.2.2.2
  have hg : ∀ j, Y.heap[j]! = if j = i then s else M.heap[j]! := fun j => by
    rw [hYh]; exact set_get hsz s j
  have hfix := fixed_unset hx hi hYh hYt hk.ne_zero hW.agree (fun _ hj => hW.used hj) hW.fixed hs
  refine ⟨hW.inv, hW.live, ?_, fun j hj => ?_, fun j hj => ⟨?_, hfix j hj⟩,
    hx.regs.trans (hYr.trans hW.regs)⟩
  · have h1 := hx.top; have h2 := hW.top; rw [hYt] at h2; omega
  · have hne : j ≠ i := fun e => hi.1 (e ▸ hj)
    have hM := hx.used hj
    have hY : Used Y.heap Y.top.toNat j :=
      ⟨hM.1, by rw [hYt]; exact hM.2.1, by rw [hg, ite_eq_right hne]; exact hM.2.2⟩
    rw [hW.agree j hY, hg, ite_eq_right hne, hx.agree j hj]
  · by_cases hY : Used Y.heap Y.top.toNat j
    · rw [hW.agree j hY, hg]
      by_cases e : j = i
      · rw [ite_eq_left e]; exact hk
      · rw [ite_eq_right e]
        have hM : Used M.heap M.top.toNat j :=
          ⟨hY.1, by rw [← hYt]; exact hY.2.1, by have := hY.2.2; rwa [hg, ite_eq_right e] at this⟩
        exact (hx.kinds j ⟨hj.1, hM⟩).1
    · exact (hW.kinds j ⟨hY, hj.2⟩).1

/-- A datum or a list of pairs in an arena with the same data. -/
theorem MixRep.same {h h' : Array Slot} {tc t : Nat} (hd : DataSame h h' t) (htc : tc ≤ t) :
    ∀ {w : UInt64} {d : Datum}, MixRep h tc t w d → MixRep h' tc t w d
  | _, _, .dat hd' => .dat (hd'.same (hd.mono htc))
  | _, _, .pair ho hk ha hm => by
    have e := hd _ (ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide))
      (Or.inl ⟨by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide,
        by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide⟩)
    exact .pair ho (by rw [e]; exact hk) (by rw [e]; exact ha.same (hd.mono htc))
      (by rw [e]; exact MixRep.same hd htc hm)

/-- A start survives a write of a code node that keeps its kind and is no slot of the datum's
representation. -/
theorem XStart.setCode {t0 tc : Nat} {M Y : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc M d σ) (hinv : Inv Y) {i : Nat} {s : Slot}
    (hYh : Y.heap = M.heap.set! i s) (hi : kindByte (M.heap[i]!).kind = K_CODE)
    (hk : s.kind = (M.heap[i]!).kind) (hfi : i ∉ footList M.heap M.x d) (hYt : Y.top = M.top)
    (hst : Y.status = M.status) (hYx : Y.x = M.x) (hYe : Y.env = M.env) (hYm : Y.mode = M.mode)
    (hYn : Y.nargs = M.nargs) (hYk : Y.k = M.k) : XStart t0 tc Y d σ := by
  have hsz : i < M.heap.size := lt_size_of_kind (by rw [hi]; decide)
  have hg : ∀ j, Y.heap[j]! = if j = i then s else M.heap[j]! := fun j => by
    rw [hYh]; exact set_get hsz s j
  have hks : kindByte s.kind = K_CODE := by rw [hk]; exact hi
  have hU : ∀ j, Used M.heap M.top.toNat j → Used Y.heap Y.top.toNat j := fun j hj =>
    ⟨hj.1, by rw [hYt]; exact hj.2.1, by
      rw [hg]
      by_cases e : j = i
      · rw [ite_eq_left e, hks]; decide
      · rw [ite_eq_right e]; exact hj.2.2⟩
  have hds : ∀ t, DataSame M.heap Y.heap t := fun t j _ hkd => by
    rw [hg, ite_eq_right]
    rintro rfl
    rcases hkd with ⟨h1, -⟩ | h2
    · exact h1 hi
    · rw [h2] at hi; exact absurd hi (by decide)
  have hds' : ∀ t, DataSame Y.heap M.heap t := fun t j _ hkd => by
    have e : j ≠ i := by
      rintro rfl
      rw [hg, ite_eq_left rfl] at hkd
      rcases hkd with ⟨h1, -⟩ | h2
      · exact h1 hks
      · rw [h2] at hks; exact absurd hks (by decide)
    rw [hg, ite_eq_right e]
  refine ⟨hinv, by rw [hst]; exact hs.live, hs.t0_pos, hs.t0_le, by rw [hYt]; exact hs.tc_le,
    fun j h1 h2 => ?_, fun a b sy ha hb => ?_, ?_, fun hm => ?_, ?_, hs.len, ?_, ?_, ?_⟩
  · by_cases e : j = i
    · rw [hg, ite_eq_left e, hks]; decide
    · rw [hg, ite_eq_right e]; exact hs.noSyms j h1 (by rw [← hYt]; exact h2)
  · rw [hYt] at ha hb
    exact hs.syms a b sy (ha.same (hds' _)) (hb.same (hds' _))
  · rw [hYx, hYt]; exact MixRep.same (hds _) hs.tc_le hs.data
  · rw [hYx]; exact (hs.datum (by rw [← hYm]; exact hm)).same (hds tc)
  · rw [hYe, hYt]; exact hs.scope.same (hds _)
  · rw [hYm, hYn]; exact hs.depth
  · rw [hYx, hs.data.footList_congr fun j hj => by rw [hg, ite_eq_right fun (e : j = i) => hfi (e ▸ hj)]]
    exact hs.tree
  · rw [hYk]; exact hs.k.mono hU

set_option maxHeartbeats 1000000 in
/-- One clause of the walk: its checks, its thunk, the walk of its body, and the walk of the later
clauses. -/
theorem clause_one {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0)
    {data seq more : Datum} {i : Nat} {W : Machine} {g L f : Nat} {wl scope : UInt64}
    {σ : List Var} (hN : datumSize (.pair (.pair data seq) more) < N)
    (hlen : σ.length + datumSize (.pair (.pair data seq) more) < 2 ^ 24)
    (hc : ClauseAt tc m0 W g L f wl scope (.pair (.pair data seq) more) σ)
    (hrec : ∀ (W' : Machine) (L' : Nat) (wl' : UInt64),
      ClauseAt tc m0 W' g L' f wl' scope more σ →
      ∃ n W'', ReachOff names src n W' W'' ∧
        CEnd t0 tc m0 W' W'' g L' f σ (wcost more) (seqFoot W'.heap wl' more)
          (Demos.Scheme.Semantics.expandCase (i + 1) more)) :
    ∃ n W', ReachOff names src n W W' ∧
      CEnd t0 tc m0 W W' g L f σ (wcost (.pair (.pair data seq) more))
        (seqFoot W.heap wl (.pair (.pair data seq) more))
        (Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more)) := by
  have hx := hc.ext
  have hW := hx.inv
  have ht0 := hs0.t0_pos
  have hns := hs0.noSyms
  have htc := hs0.tc_le
  have htcW : tc ≤ W.top.toNat := le_trans htc hx.top
  have hWt := hW.top_lt
  have hdc := datumCost_pos seq
  have hcost : 32 ≤ wcost (.pair (.pair data seq) more) := by simp only [wcost]; omega
  obtain ⟨hclw, hmorew⟩ := fa_pair hc.rest
  obtain ⟨hdataw, hseqw⟩ := fa_pair hclw
  have hLW := hc.L_new.2
  have hgW := hc.g_new.2
  have hg61 : g < 2 ^ 61 := by have := hgW.2.1; omega
  have hL61 : L < 2 ^ 61 := by have := hLW.2.1; omega
  have hcc := caseClause_eq hc.k hg61 hc.frame
  have hreach1 : ReachOff names src 1 W (caseClause W) := by
    rw [← step_CASECL names src hc.mode]
    exact ReachOff.one hx.live (by rw [hc.mode]; decide)
      (noGc_of hc.mode (by decide) (by decide) (by decide))
  have hwl_nil : (wl == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact absurd (hc.rest.eq_nil.mp h) (by simp)
  have hwl_pair : (isPair W.heap wl && isPair W.heap (fa W.heap wl)) = true := by
    rw [isPair_datum hc.rest, isPair_datum hclw]; rfl
  have hkw := keywordOf_else hdataw
  have hpl := isProperList_eq hdataw (by simp only [datumSize] at hlen; omega)
  have hmn : (fb W.heap wl == NILV) = (more == .nil) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact hmorew.eq_nil
  simp only [hwl_nil, Bool.false_eq_true, ↓reduceIte, hwl_pair, hkw, hpl, bne, hmn] at hcc
  by_cases hA : data = .sym (kw "else") ∧ more ≠ .nil
  · have c1 : ((data == .sym (kw "else")) && !(more == .nil)) = true := by simp [hA.1, hA.2]
    rw [ite_eq_left c1] at hcc
    refine ⟨1, _, hreach1, ?_⟩
    have hr : Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) =
        .error (.badForm (kw "case")) := by
      rw [expandCase_clause]; simp [hA.1, hA.2]
    rw [hcc, hr]
    exact CEnd.error ht0 hns hx _ _ (by decide) synErr_badForm (Nat.le_add_right _ _)
  have c1 : ¬ (((data == .sym (kw "else")) && !(more == .nil)) = true) := by
    intro h; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact hA h
  rw [ite_eq_right c1] at hcc
  by_cases hB : data ≠ .sym (kw "else") ∧ data.toList?.isNone
  · have c2 : (!(data == .sym (kw "else")) && !(data.toList?.isSome)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨hB.1, by simpa using hB.2⟩
    rw [ite_eq_left c2] at hcc
    refine ⟨1, _, hreach1, ?_⟩
    have hr : Demos.Scheme.Semantics.expandCase i (.pair (.pair data seq) more) =
        .error (.badForm (kw "case")) := by
      rw [expandCase_clause]
      have : (data == .sym (kw "else")) = false := by simp [hB.1]
      simp [this, hB.2]
    rw [hcc, hr]
    exact CEnd.error ht0 hns hx _ _ (by decide) synErr_badForm (Nat.le_add_right _ _)
  have c2 : ¬ ((!(data == .sym (kw "else")) && !(data.toList?.isSome)) = true) := by
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact hB ⟨h.1, by simpa using h.2⟩
  rw [ite_eq_right c2] at hcc
  obtain ⟨hrE, hrE2, hrOk⟩ := expandCase_main (i := i) (seq := seq) hA hB
  obtain ⟨W2, W5, e2, e5, hcr⟩ := clauseRest_eq (node W C_LAMBDA 0 0 NONE) (ref L) (ref g)
    (fb W.heap wl) scope (fb W.heap (fa W.heap wl))
  rw [hcr] at hcc
  generalize hW1 : node W C_LAMBDA 0 0 NONE = W1 at hcc e2
  -- out of space at the thunk's node
  by_cases h1 : 0 < room W
  swap
  · have hs1 : Spent t0 m0 W1 := hW1 ▸ Spent.of_full hx ht0 hns (by omega) _ _ _ _ _
    have hs5 : Spent t0 m0 W5 := by
      rw [e5, e2]; exact (((hs1.node _ _ _ _).setB _ _).setC _ _).setB _ _
    refine ⟨1, _, hreach1, ?_⟩
    rw [hcc]
    exact CEnd.spent (spent_startBody (hs5.upd _ _ _ _ _ _) _ _ _) (by omega)
  have N1 := node_ok hx h1 C_LAMBDA 0 0 NONE
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.none)
  rw [hW1] at N1
  obtain ⟨lam, hlam⟩ : ∃ x, x = Fresh W 0 := ⟨_, rfl⟩
  rw [← hlam] at N1
  -- out of space at the cell
  by_cases h2 : 0 < room W1
  swap
  · have hs2 : Spent t0 m0 W2 := e2 ▸ Spent.of_full N1.ext0 ht0 hns (by omega) _ _ _ _ _
    have hs5 : Spent t0 m0 W5 := by rw [e5]; exact ((hs2.setB _ _).setC _ _).setB _ _
    refine ⟨1, _, hreach1, ?_⟩
    rw [hcc]
    exact CEnd.spent (spent_startBody (hs5.upd _ _ _ _ _ _) _ _ _) (by have := N1.room; omega)
  have N2 := node_ok N1.ext0 h2 C_CHAIN W1.val NONE 0
    (FixedSlot.code (by decide) N1.aval Anchored.none Anchored.zero)
  rw [← e2, N1.val] at N2
  obtain ⟨cell, hcell⟩ : ∃ x, x = Fresh W1 0 := ⟨_, rfl⟩
  rw [← hcell] at N2
  -- the slots so far
  have hW1i := N1.ext0.inv
  have hlamW : ¬ Used W.heap W.top.toNat lam := hlam ▸ fresh_not_used hW 0
  have hcellW1 : ¬ Used W1.heap W1.top.toNat cell := hcell ▸ fresh_not_used hW1i 0
  have hlamU1 : Used W1.heap W1.top.toNat lam := N1.code.2.2.1.2
  have hcellU2 : Used W2.heap W2.top.toNat cell := N2.code.2.2.1.2
  have hLW1 : Used W1.heap W1.top.toNat L := N1.ext.used hLW
  have hgW1 : Used W1.heap W1.top.toNat g := N1.ext.used hgW
  have hlamL : lam ≠ L := fun e => hlamW (e ▸ hLW)
  have hlamg : lam ≠ g := fun e => hlamW (e ▸ hgW)
  have hcellL : cell ≠ L := fun e => hcellW1 (e ▸ hLW1)
  have hcellg : cell ≠ g := fun e => hcellW1 (e ▸ hgW1)
  have hcelllam : cell ≠ lam := fun e => hcellW1 (e ▸ hlamU1)
  have hlam61 : lam < 2 ^ 61 := by have := N1.code.2.2.2.1; omega
  have hcell61 : cell < 2 ^ 61 := by have := N2.code.2.2.2.1; omega
  have g1 : ∀ j, W1.heap[j]! =
      if j = lam then ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ else W.heap[j]! := by
    intro j; rw [← hW1, hlam]; exact allocSlot_get hW h1 _ _ _ _ _ j
  have g2 : ∀ j, W2.heap[j]! =
      if j = cell then ⟨codeKind C_CHAIN, ref lam, NONE, 0, 0⟩ else W1.heap[j]! := by
    intro j; rw [e2, N1.val, hcell]; exact allocSlot_get hW1i h2 _ _ _ _ _ j
  have hL2 : W2.heap[L]! = W.heap[L]! := by
    rw [g2, ite_eq_right (Ne.symm hcellL), g1, ite_eq_right (Ne.symm hlamL)]
  have hg2 : W2.heap[g]! = W.heap[g]! := by
    rw [g2, ite_eq_right (Ne.symm hcellg), g1, ite_eq_right (Ne.symm hlamg)]
  -- the writes of the cell `L` and the frame
  have hLsz : L < W2.heap.size :=
    lt_size_of_kind (by rw [hL2, hc.cell, kindByte_codeKind _ (by decide)]; decide)
  have hgsz : g < W2.heap.size :=
    lt_size_of_kind (by rw [hg2, hc.frame]; exact (NewKind.frame _ _).ne_zero)
  obtain ⟨W3, e3⟩ : ∃ M, M = setB W2 (ref L) W2.val := ⟨_, rfl⟩
  obtain ⟨W4, e4⟩ : ∃ M, M = setC W3 (ref g) W2.val := ⟨_, rfl⟩
  rw [← e3, ← e4] at e5
  have g3 : ∀ j, W3.heap[j]! = if j = L then
      ⟨(W.heap[L]!).kind, (W.heap[L]!).a, ref cell, (W.heap[L]!).c, (W.heap[L]!).d⟩
      else W2.heap[j]! := by
    intro j; rw [e3, setB_get hL61 hLsz, N2.val, hL2]
  have hsz3 : W3.heap.size = W2.heap.size := by rw [e3, setB_eq _ hL61]; simp
  have hg3 : W3.heap[g]! = W.heap[g]! := by rw [g3, ite_eq_right hc.gL, hg2]
  have g4 : ∀ j, W4.heap[j]! = if j = g then
      ⟨mkKind K_FRAME X_CASEWALK 1, ref f, wl, ref cell, scope⟩ else W3.heap[j]! := by
    intro j; rw [e4, setC_get hg61 (by rw [hsz3]; exact hgsz), N2.val, hg3, hc.frame]
  have hsz4 : W4.heap.size = W2.heap.size := by rw [e4, setC_eq _ hg61]; simp [hsz3]
  have hg4 : W4.heap[g]! = ⟨mkKind K_FRAME X_CASEWALK 1, ref f, wl, ref cell, scope⟩ := by
    rw [g4, ite_eq_left rfl]
  have g5 : ∀ j, W5.heap[j]! = if j = g then
      ⟨mkKind K_FRAME X_CASEWALK 1, ref f, fb W.heap wl, ref cell, scope⟩ else W4.heap[j]! := by
    intro j; rw [e5, setB_get hg61 (by rw [hsz4]; exact hgsz), hg4]
  have hW5 : ∀ j, W5.heap[j]! =
      if j = g then ⟨mkKind K_FRAME X_CASEWALK 1, ref f, fb W.heap wl, ref cell, scope⟩
      else if j = L then
        ⟨(W.heap[L]!).kind, (W.heap[L]!).a, ref cell, (W.heap[L]!).c, (W.heap[L]!).d⟩
      else if j = cell then ⟨codeKind C_CHAIN, ref lam, NONE, 0, 0⟩
      else if j = lam then ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ else W.heap[j]! := by
    intro j
    rw [g5]; split
    · rfl
    · rw [g4, ite_eq_right (by assumption), g3]; split
      · rfl
      · rw [g2]; split
        · rfl
        · rw [g1]
  -- the extension through the writes
  have X3 : XExt m0 W3 := by
    rw [e3, N2.val]
    exact extSetB N2.ext0 ⟨hc.L_new.1, (N1.ext.trans N2.ext).used hLW⟩ hL61
      (by rw [hL2, hc.cell]; exact NewKind.code _) _ N2.aref
  have hW2top : W.top.toNat ≤ W2.top.toNat := (N1.ext.trans N2.ext).top
  have hW3top : W3.top = W2.top := by rw [e3]; rfl
  have hW4top : W4.top = W2.top := by rw [e4, ← hW3top]; rfl
  have hW5top : W5.top = W2.top := by rw [e5, ← hW4top]; rfl
  have X4 : XExt m0 W4 := by
    rw [e4, N2.val]
    refine extSetC X3 ⟨hc.g_new.1, ?_⟩ hg61 (by rw [hg3, hc.frame]; exact NewKind.frame _ _) _
      (anchored_used X3.inv ⟨hcellU2.1, by rw [hW3top]; exact hcellU2.2.1,
        by rw [g3, ite_eq_right hcellL]; exact hcellU2.2.2⟩)
    exact ⟨hgW.1, by rw [hW3top]; have := hgW.2.1; omega, by rw [hg3]; exact hgW.2.2⟩
  have hUW4 : ∀ j, Used W.heap W.top.toNat j → Used W4.heap W4.top.toNat j := fun j hj => by
    have h2 := (N1.ext.trans N2.ext).used hj
    refine ⟨h2.1, by rw [hW4top]; exact h2.2.1, ?_⟩
    rw [g4]
    split
    · exact (NewKind.frame _ _).ne_zero
    · rw [g3]
      split
      · exact hLW.2.2
      · exact h2.2.2
  have X5 : XExt m0 W5 := by
    rw [e5]
    refine extSetB X4 ⟨hc.g_new.1, ?_⟩ hg61 (by rw [hg4]; exact NewKind.frame _ _) _
      (hmorew.anchored.mono fun _ hj => hUW4 _ (hj.mono htcW))
    exact ⟨hgW.1, by rw [hW4top]; have := hgW.2.1; omega,
      by rw [hg4]; exact (NewKind.frame _ _).ne_zero⟩
  -- the slots of the later allocations
  have hX2 := (N1.ext.trans N2.ext)
  have hFr1 : ∀ q, Fresh W1 q = Fresh W (q + 1) := by
    intro q; rw [← hW1]; exact allocSlot_fresh hW h1 _ _ _ _ _ q
  have hFr2 : ∀ q, Fresh W2 q = Fresh W1 (q + 1) := by
    intro q; rw [e2]; exact allocSlot_fresh hW1i h2 _ _ _ _ _ q
  have hW2i := N2.ext0.inv
  have hLnf : L ∉ freeSlots W2 := not_free_of_kind hW2i (by
    rw [hL2, hc.cell, kindByte_codeKind _ (by decide)]; decide)
  have hgnf : ∀ M : Machine, Inv M → M.heap[g]! = W.heap[g]! → g ∉ freeSlots M :=
    fun M hM he =>
    not_free_of_kind hM (by rw [he, hc.frame]; exact (NewKind.frame _ _).ne_zero)
  have hFr3 : ∀ q, Fresh W3 q = Fresh W2 q := by
    intro q; rw [e3, setB_eq _ hL61]; exact fresh_set hW2i hLnf _ q
  have hFr4 : ∀ q, Fresh W4 q = Fresh W3 q := by
    intro q; rw [e4, setC_eq _ hg61]; exact fresh_set X3.inv (hgnf W3 X3.inv hg3) _ q
  have hFr5 : ∀ q, Fresh W5 q = Fresh W4 q := by
    intro q; rw [e5, setB_eq _ hg61]
    exact fresh_set X4.inv
      (not_free_of_kind X4.inv (by rw [hg4]; exact (NewKind.frame _ _).ne_zero)) _ q
  have hcellF : cell = Fresh W 1 := by rw [hcell, hFr1]
  have hfreshW : ∀ q, ¬ Used W.heap W.top.toNat (Fresh W q) := fun q => fresh_not_used hW q
  have hU2 : ∀ j, Used W2.heap W2.top.toNat j →
      Used W.heap W.top.toNat j ∨ j = lam ∨ j = cell := by
    intro j hj
    rw [e2] at hj
    rcases (allocSlot_used hW1i h2 (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ j).mp hj
      with hj | hj
    · rw [← hW1] at hj
      rcases (allocSlot_used hW h1 (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ j).mp hj
        with hj | hj
      · exact Or.inl hj
      · exact Or.inr (Or.inl (hj.trans hlam.symm))
    · exact Or.inr (Or.inr (hj.trans hcell.symm))
  have hW5W2 : ∀ j, j ≠ g → j ≠ L → W5.heap[j]! = W2.heap[j]! := by
    intro j hjg hjL; rw [g5, ite_eq_right hjg, g4, ite_eq_right hjg, g3, ite_eq_right hjL]
  have hU5 : ∀ j, Used W5.heap W5.top.toNat j →
      Used W.heap W.top.toNat j ∨ j = lam ∨ j = cell := by
    intro j hj
    by_cases hjg : j = g
    · exact Or.inl (hjg ▸ hgW)
    by_cases hjL : j = L
    · exact Or.inl (hjL ▸ hLW)
    refine hU2 j ⟨hj.1, by rw [← hW5top]; exact hj.2.1, ?_⟩
    rw [← hW5W2 j hjg hjL]; exact hj.2.2
  have hU5' : ∀ j, Used W2.heap W2.top.toNat j → Used W5.heap W5.top.toNat j := by
    intro j hj
    refine ⟨hj.1, by rw [hW5top]; exact hj.2.1, ?_⟩
    by_cases hjg : j = g
    · subst hjg; rw [g5, ite_eq_left rfl]; exact (NewKind.frame _ _).ne_zero
    by_cases hjL : j = L
    · subst hjL; rw [hW5 j, ite_eq_right hjg, ite_eq_left rfl]
      rw [hc.cell, kindByte_codeKind _ (by decide)]; decide
    · rw [hW5W2 j hjg hjL]; exact hj.2.2
  -- the agreement with `W`
  have hag5 : ∀ j, Used W.heap W.top.toNat j → j ≠ L → j ≠ g →
      W5.heap[j]! = W.heap[j]! := by
    intro j hj hjL hjg
    have hjc : j ≠ cell := by rw [hcellF]; exact fun e => hfreshW 1 (e ▸ hj)
    have hjl : j ≠ lam := by rw [hlam]; exact fun e => hfreshW 0 (e ▸ hj)
    rw [hW5, ite_eq_right hjg, ite_eq_right hjL, ite_eq_right hjc, ite_eq_right hjl]
  have hcode5 : kindByte (W.heap[L]!).kind = K_CODE := by
    rw [hc.cell]; exact kindByte_codeKind _ (by decide)
  have hds5 : DataSame W.heap W5.heap W.top.toNat := dataSame_of hcode5 (by rw [hc.frame]) hag5
  have hseq5 : DatumRep W5.heap tc (fb W.heap (fa W.heap wl)) seq := hseqw.same (hds5.mono htcW)
  obtain ⟨W5', e5'⟩ : ∃ M, M = { W5 with env := scope } := ⟨_, rfl⟩
  have X5' : XExt m0 W5' := by rw [e5']; exact X5.upd W5.x scope W5.val W5.nargs W5.mode W5.k
  rw [N1.val, ← e5'] at hcc
  -- a body that is no pair
  by_cases hsp : ∃ a rest, seq = .pair a rest
  swap
  · have hnp : ¬ isPair W5'.heap (fb W.heap (fa W.heap wl)) = true := by
      rw [e5']; show ¬ isPair W5.heap _ = true
      rw [isPair_datum hseq5]
      cases seq <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
    rw [startBody_bad hnp] at hcc
    refine ⟨1, _, hreach1, ?_⟩
    rw [hcc, hrE _ (expandBody_other _ _ (fun a d e => hsp ⟨a, d, e⟩))]
    refine CEnd.error ht0 hns X5' _ _ (by decide) synErr_badForm ?_
    have : room W5' = room W2 := by rw [e5', e5, e4, e3]; rfl
    have := N1.room; have := N2.room; omega
  obtain ⟨a, rest, rfl⟩ := hsp
  have hp5 : isPair W5'.heap (fb W.heap (fa W.heap wl)) = true := by
    rw [e5']; show isPair W5.heap _ = true
    rw [isPair_datum hseq5]; rfl
  rw [startBody_pair hp5] at hcc
  generalize hW6 : node W5' C_CHAIN 0 NONE 0 = W6 at hcc
  -- out of space at the body's first cell
  by_cases h3 : 0 < room W5'
  swap
  · have hs6 : Spent t0 m0 W6 := hW6 ▸ Spent.of_full X5' ht0 hns (by omega) _ _ _ _ _
    refine ⟨1, _, hreach1, ?_⟩
    rw [hcc]
    refine CEnd.spent (spent_startList (hs6.setC _ _) _ _) ?_
    have : room W5' = room W2 := by rw [e5', e5, e4, e3]; rfl
    have := N1.room; have := N2.room; omega
  have N6 := node_ok X5' h3 C_CHAIN 0 NONE 0
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  rw [hW6] at N6
  obtain ⟨bc, hbc⟩ : ∃ x, x = Fresh W5' 0 := ⟨_, rfl⟩
  rw [← hbc] at N6
  have hbcF : bc = Fresh W 2 := by
    rw [hbc, show Fresh W5' 0 = Fresh W5 0 by rw [e5']; rfl, hFr5, hFr4, hFr3, hFr2, hFr1]
  have hlamF : lam = Fresh W 0 := hlam
  have hW6i := N6.ext0.inv
  have hlam5' : Used W5'.heap W5'.top.toNat lam := by
    rw [e5']; exact hU5' lam (N2.ext.used hlamU1)
  have hlam6 : Used W6.heap W6.top.toNat lam := N6.ext.used hlam5'
  have g6 : ∀ j, W6.heap[j]! =
      if j = bc then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ else W5.heap[j]! := by
    intro j; rw [← hW6, hbc]
    have := allocSlot_get X5'.inv h3 (codeKind C_CHAIN) 0 NONE 0 0 j
    rw [e5'] at this ⊢; exact this
  have hbclam : bc ≠ lam := by
    rw [hbcF, hlamF]; exact fun e => absurd (fresh_inj hW e) (by decide)
  have hlamslot6 : W6.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ := by
    rw [g6, ite_eq_right (Ne.symm hbclam), hW5, ite_eq_right hlamg, ite_eq_right hlamL,
      ite_eq_right (Ne.symm hcelllam), ite_eq_left rfl]
  obtain ⟨W7, e7⟩ : ∃ M, M = setC W6 (ref lam) (ref bc) := ⟨_, rfl⟩
  rw [N6.val, ← e7] at hcc
  have hlamsz6 : lam < W6.heap.size := lt_size_of_kind (by
    rw [hlamslot6, kindByte_codeKind _ (by decide)]; decide)
  have g7 : ∀ j, W7.heap[j]! =
      if j = lam then ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩ else W6.heap[j]! := by
    intro j; rw [e7, setC_get hlam61 hlamsz6, hlamslot6]
  have X7 : XExt m0 W7 := by
    rw [e7]
    exact extSetC N6.ext0 ⟨fun hu => hlamW (hx.used hu), hlam6⟩ hlam61
      (by rw [hlamslot6]; exact NewKind.code _) _ N6.aref
  have hk7 : W7.k = ref g := by
    rw [e7]; show W6.k = ref g
    rw [N6.shape.k, e5']; show W5.k = ref g
    rw [e5, e4, e3]; show W2.k = ref g
    rw [N2.shape.k, N1.shape.k]; exact hc.k
  have henv7 : W7.env = scope := by
    rw [e7]; show W6.env = scope
    obtain ⟨H, T, V, F, Nf, he⟩ := N6.shape; rw [he, e5']
  have hag7 : ∀ j, Used W.heap W.top.toNat j → j ≠ L → j ≠ g →
      W7.heap[j]! = W.heap[j]! := by
    intro j hj hjL hjg
    have hjb : j ≠ bc := by rw [hbcF]; exact fun e => hfreshW 2 (e ▸ hj)
    have hjl : j ≠ lam := by rw [hlam]; exact fun e => hfreshW 0 (e ▸ hj)
    rw [g7, ite_eq_right hjl, g6, ite_eq_right hjb, hag5 j hj hjL hjg]
  have hds7 : DataSame W.heap W7.heap W.top.toNat := dataSame_of hcode5 (by rw [hc.frame]) hag7
  have hseq7 : DatumRep W7.heap tc (fb W.heap (fa W.heap wl)) (.pair a rest) :=
    hseqw.same (hds7.mono htcW)
  have hp7 : isPair W7.heap (fb W.heap (fa W.heap wl)) = true := by rw [isPair_datum hseq7]; rfl
  rw [startList_pair hp7] at hcc
  -- out of space at the frame of the body
  by_cases h4 : 0 < room W7
  swap
  · refine ⟨1, _, hreach1, ?_⟩
    rw [hcc]
    refine CEnd.spent ((spent_pushFrame X7 ht0 hns (by omega) _ _ _ _).upd _ _ _ _ _ _) ?_
    have : room W5' = room W2 := by rw [e5', e5, e4, e3]; rfl
    have : room W7 = room W6 := by rw [e7]; rfl
    have := N1.room; have := N2.room; have := N6.room; omega
  -- the frame of the body
  have hW7i := X7.inv
  have hUW7 : ∀ j, Used W2.heap W2.top.toNat j → Used W7.heap W7.top.toNat j := fun j hj => by
    have h6 : Used W6.heap W6.top.toNat j := N6.ext.used (by rw [e5']; exact hU5' j hj)
    refine ⟨h6.1, by rw [e7]; exact h6.2.1, ?_⟩
    rw [g7]
    split
    · exact (NewKind.code C_LAMBDA).ne_zero
    · exact h6.2.2
  have hW7top : W.top.toNat ≤ W7.top.toNat := by
    have h1 := N6.ext.top
    have h2 : W5'.top.toNat = W5.top.toNat := by rw [e5']
    have h3 : W7.top.toNat = W6.top.toNat := by rw [e7]; rfl
    have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
    omega
  have hbcW7 : Used W7.heap W7.top.toNat bc :=
    ⟨N6.code.2.2.1.2.1, by rw [e7]; exact N6.code.2.2.1.2.2.1, by
      rw [g7, ite_eq_right hbclam]; exact N6.code.2.2.1.2.2.2⟩
  have hf8 : FixedSlot W7.heap W7.top.toNat ⟨mkKind K_FRAME X_LIST 0, W7.k,
      fb W7.heap (fb W.heap (fa W.heap wl)), ref bc, W7.env⟩ :=
    FixedSlot.frame (by decide)
      (by rw [hk7]; exact anchored_used hW7i (hUW7 g ((N1.ext.trans N2.ext).used hgW)))
      ((fa_pair hseq7).2.anchored.mono fun _ hj => hj.mono (le_trans htcW hW7top))
      (anchored_used hW7i hbcW7)
      (by
        rw [henv7]
        exact hc.scope.anchored.mono fun j hj => hUW7 j ((N1.ext.trans N2.ext).used hj))
  have hFr6 : ∀ q, Fresh W6 q = Fresh W5' (q + 1) := by
    intro q; rw [← hW6]; exact allocSlot_fresh X5'.inv h3 _ _ _ _ _ q
  have hFr7 : ∀ q, Fresh W7 q = Fresh W6 q := by
    intro q; rw [e7, setC_eq _ hlam61]
    exact fresh_set hW6i (not_free_of_kind hW6i (by
      rw [hlamslot6, kindByte_codeKind _ (by decide)]; decide)) _ q
  obtain ⟨fl, hfl⟩ : ∃ x, x = Fresh W7 0 := ⟨_, rfl⟩
  have hflF : fl = Fresh W 3 := by
    rw [hfl, hFr7, hFr6, show Fresh W5' 1 = Fresh W5 1 by rw [e5']; rfl, hFr5, hFr4, hFr3, hFr2,
      hFr1]
  have hW8 : pushFrame W7 X_LIST (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc) W7.env =
      { W7 with heap := W7.heap.set! fl ⟨mkKind K_FRAME X_LIST 0, W7.k,
                  fb W7.heap (fb W.heap (fa W.heap wl)), ref bc, W7.env⟩,
                val := ref fl, top := allocTop W7, free := allocFree W7, nfree := allocNfree W7,
                k := ref fl } := by
    rw [hfl]; exact pushFrame_ok hW7i h4 _ _ _ _
  obtain ⟨XA, XW78⟩ : XExt m0 (pushFrame W7 X_LIST (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc)
      W7.env) ∧ XExt W7 (pushFrame W7 X_LIST (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc)
      W7.env) := by
    rw [pushFrame_eq]
    have A := X7.alloc h4 (NewKind.frame X_LIST 0) W7.k (fb W7.heap (fb W.heap (fa W.heap wl)))
      (ref bc) W7.env hf8
    have B := (XExt.refl hW7i X7.live).alloc h4 (NewKind.frame X_LIST 0) W7.k
      (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc) W7.env hf8
    exact ⟨A.upd _ _ _ _ _ _, B.upd _ _ _ _ _ _⟩
  have hflsz : fl < W7.heap.size := by rw [hW7i.size, hfl]; exact fresh_lt_cap hW7i h4
  have hflU8 : NewIn W7 (pushFrame W7 X_LIST (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc)
      W7.env) fl := by
    refine ⟨hfl ▸ fresh_not_used hW7i 0, ?_⟩
    rw [pushFrame_eq]
    exact (allocSlot_used hW7i h4 (show kindByte (mkKind K_FRAME X_LIST 0) ≠ 0 by
      rw [kindByte_frame X_LIST 0 (by decide)]; decide) _ _ _ _ fl).mpr (Or.inr hfl)
  generalize hW8e : pushFrame W7 X_LIST (fb W7.heap (fb W.heap (fa W.heap wl))) (ref bc) W7.env
    = W8 at hcc hW8 XA XW78 hflU8
  have g8 : ∀ j, W8.heap[j]! = if j = fl then ⟨mkKind K_FRAME X_LIST 0, ref g,
      fb W7.heap (fb W.heap (fa W.heap wl)), ref bc, scope⟩ else W7.heap[j]! := by
    intro j; rw [hW8]; show (W7.heap.set! fl _)[j]! = _
    rw [set_get hflsz, hk7, henv7]
  obtain ⟨W9, e9⟩ : ∃ M : Machine,
      M = { W8 with x := fa W8.heap (fb W.heap (fa W.heap wl)), mode := EXPAND } :=
    ⟨_, rfl⟩
  rw [← e9] at hcc
  have X9 : XExt m0 W9 := by rw [e9]; exact XA.upd _ W8.env W8.val W8.nargs EXPAND W8.k
  have XW79 : XExt W7 W9 := by rw [e9]; exact XW78.upd _ W8.env W8.val W8.nargs EXPAND W8.k
  have g9 : ∀ j : Nat, W9.heap[j]! = W8.heap[j]! := fun j => by rw [e9]
  -- the slots of the clause, all distinct and none in use at `W`
  have hd01 : Fresh W 0 ≠ Fresh W 1 := fun e => absurd (fresh_inj hW e) (by decide)
  have hd02 : Fresh W 0 ≠ Fresh W 2 := fun e => absurd (fresh_inj hW e) (by decide)
  have hd03 : Fresh W 0 ≠ Fresh W 3 := fun e => absurd (fresh_inj hW e) (by decide)
  have hd12 : Fresh W 1 ≠ Fresh W 2 := fun e => absurd (fresh_inj hW e) (by decide)
  have hd13 : Fresh W 1 ≠ Fresh W 3 := fun e => absurd (fresh_inj hW e) (by decide)
  have hd23 : Fresh W 2 ≠ Fresh W 3 := fun e => absurd (fresh_inj hW e) (by decide)
  have hnW : ∀ j q, Used W.heap W.top.toNat j → j ≠ Fresh W q :=
    fun j q hj e => hfreshW q (e ▸ hj)
  rw [← hlamF] at hd01 hd02 hd03
  rw [← hcellF] at hd01 hd12 hd13
  rw [← hbcF] at hd02 hd12 hd23
  rw [← hflF] at hd03 hd13 hd23
  have hW9fl : W9.heap[fl]! = ⟨mkKind K_FRAME X_LIST 0, ref g,
      fb W7.heap (fb W.heap (fa W.heap wl)), ref bc, scope⟩ := by rw [g9, g8, ite_eq_left rfl]
  have hW9lam : W9.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩ := by
    rw [g9, g8, ite_eq_right hd03, g7, ite_eq_left rfl]
  have hW9bc : W9.heap[bc]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [g9, g8, ite_eq_right hd23, g7, ite_eq_right (Ne.symm hd02), g6, ite_eq_left rfl]
  have hW9cell : W9.heap[cell]! = ⟨codeKind C_CHAIN, ref lam, NONE, 0, 0⟩ := by
    rw [g9, g8, ite_eq_right hd13, g7, ite_eq_right (Ne.symm hd01), g6, ite_eq_right hd12, hW5,
      ite_eq_right hcellg, ite_eq_right hcellL, ite_eq_left rfl]
  have hgfl : g ≠ fl := by rw [hflF]; exact hnW g 3 hgW
  have hgbc : g ≠ bc := by rw [hbcF]; exact hnW g 2 hgW
  have hLfl : L ≠ fl := by rw [hflF]; exact hnW L 3 hLW
  have hLbc : L ≠ bc := by rw [hbcF]; exact hnW L 2 hLW
  have hW9g : W9.heap[g]! =
      ⟨mkKind K_FRAME X_CASEWALK 1, ref f, fb W.heap wl, ref cell, scope⟩ := by
    rw [g9, g8, ite_eq_right hgfl, g7, ite_eq_right (Ne.symm hlamg), g6, ite_eq_right hgbc, hW5,
      ite_eq_left rfl]
  have hW9L : W9.heap[L]! =
      ⟨(W.heap[L]!).kind, (W.heap[L]!).a, ref cell, (W.heap[L]!).c, (W.heap[L]!).d⟩ := by
    rw [g9, g8, ite_eq_right hLfl, g7, ite_eq_right (Ne.symm hlamL), g6, ite_eq_right hLbc, hW5,
      ite_eq_right (Ne.symm hc.gL), ite_eq_left rfl]
  have hag9 : ∀ j, Used W.heap W.top.toNat j → j ≠ L → j ≠ g →
      W9.heap[j]! = W.heap[j]! := by
    intro j hj hjL hjg
    rw [g9, g8, ite_eq_right (by rw [hflF]; exact hnW j 3 hj), hag7 j hj hjL hjg]
  have hds9 : DataSame W.heap W9.heap W.top.toNat := dataSame_of hcode5 (by rw [hc.frame]) hag9
  have hW59top : W5.top.toNat ≤ W9.top.toNat := by
    have h2 := N6.ext.top; have h3 := XW79.top
    have h4 : W5'.top.toNat = W5.top.toNat := by rw [e5']
    have h5 : W7.top.toNat = W6.top.toNat := by rw [e7]; rfl
    omega
  have hW9top : W.top.toNat ≤ W9.top.toNat := by
    have h1 := hX2.top; have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
    omega
  -- the start `Y` of the body's walk, with the thunk's node complete
  have hlam5 : W5.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ := by
    rw [hW5, ite_eq_right hlamg, ite_eq_right hlamL, ite_eq_right (Ne.symm hcelllam),
      ite_eq_left rfl]
  have hlamsz5 : lam < W5.heap.size := lt_size_of_kind (by
    rw [hlam5, kindByte_codeKind _ (by decide)]; decide)
  obtain ⟨Y, eY⟩ : ∃ M : Machine, M =
      { W5 with heap := (W5.heap.set! lam ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩), x := m0.x,
                env := m0.env, mode := m0.mode, nargs := m0.nargs } := ⟨_, rfl⟩
  have hYh : ∀ j, Y.heap[j]! = if j = lam then ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩
      else W5.heap[j]! := fun j => by rw [eY]; exact set_get hlamsz5 _ j
  have hYtop : Y.top = W5.top := by rw [eY]
  have hlamm0 : ¬ Used m0.heap m0.top.toNat lam := N1.code.2.2.1.1
  have hUY : ∀ j, Used Y.heap Y.top.toNat j → Used W5.heap W5.top.toNat j := by
    intro j hj
    refine ⟨hj.1, by rw [← hYtop]; exact hj.2.1, ?_⟩
    have := hj.2.2; rw [hYh] at this
    by_cases e : j = lam
    · rw [e, hlam5, kindByte_codeKind _ (by decide)]; decide
    · rwa [ite_eq_right e] at this
  -- `Y` refers to the slot `bc`, which it does not use: it extends `m0` only as `XExtK`
  have hinvY : Inv Y := by
    rw [eY]
    exact (inv_set X5.inv (not_free_of_kind X5.inv (by
      rw [hlam5, kindByte_codeKind _ (by decide)]; decide))
      (fun _ => mkKind_and_marked (by decide) (by decide))).of_eq rfl rfl rfl rfl rfl rfl
  have hYx : XExtK m0 Y := by
    refine ⟨hinvY, by rw [eY]; exact X5.live, by rw [hYtop]; exact X5.top, fun j hj => ?_,
      fun j hj => ?_, by rw [eY]; exact X5.regs.trans rfl⟩
    · rw [hYh, ite_eq_right (fun (e : j = lam) => hlamm0 (e ▸ hj))]; exact X5.agree j hj
    · by_cases e : j = lam
      · rw [hYh, ite_eq_left e]; exact NewKind.code _
      · rw [hYh, ite_eq_right e]; exact (X5.kinds j ⟨hj.1, hUY j hj.2⟩).1
  have hlamN5 : NewIn m0 W5 lam := ⟨hlamm0, hU5' lam (N2.ext.used hlamU1)⟩
  have hYhW5 : Y.heap = W5.heap.set! lam ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩ := by rw [eY]
  have hYrW5 : ExpRegs W5 Y := by rw [eY]; exact rfl
  obtain ⟨Y0, eY0⟩ : ∃ M : Machine,
      M = { W5 with x := m0.x, env := m0.env, mode := m0.mode, nargs := m0.nargs } := ⟨_, rfl⟩
  have hY0x : XExt m0 Y0 := by rw [eY0]; exact X5.upd m0.x m0.env W5.val m0.nargs m0.mode W5.k
  have hY0xx : Y0.x = m0.x := by rw [eY0]
  have hY0env : Y0.env = m0.env := by rw [eY0]
  have hY0mode : Y0.mode = m0.mode := by rw [eY0]
  have hY0nargs : Y0.nargs = m0.nargs := by rw [eY0]
  have hY0k : Y0.k = ref g := by
    rw [eY0]; show W5.k = ref g
    rw [e5, e4, e3]; show W2.k = ref g
    rw [N2.shape.k, N1.shape.k]; exact hc.k
  have hsY0 : XStart t0 tc Y0 d0 σ0 := by
    refine XStart.sub hs0 hY0x ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hY0xx]; exact hs0.data.ext hY0x htc
    · rw [hY0xx, hY0mode]; exact fun hm => (hs0.datum hm).ext hY0x htc
    · rw [hY0env]; exact hs0.scope.ext hY0x
    · exact hs0.len
    · rw [hY0mode, hY0nargs]; exact hs0.depth
    · rw [hY0xx, hs0.footList_ext hY0x]
    · rw [hY0k]
      exact anchored_used hY0x.inv (by rw [eY0]; exact hU5' g ((N1.ext.trans N2.ext).used hgW))
  have hsY : XStart t0 tc Y d0 σ0 :=
    XStart.setCode hsY0 hinvY (i := lam) (s := ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩)
      (by rw [eY, eY0])
      (by
        rw [eY0]; show kindByte (W5.heap[lam]!).kind = _
        rw [hlam5, kindByte_codeKind _ (by decide)])
      (by rw [eY0]; show _ = (W5.heap[lam]!).kind; rw [hlam5])
      (fun hm => by
        rw [hY0xx, hs0.footList_ext hY0x] at hm
        exact hlamm0 (hs0.data.foot_used htc lam hm))
      (by rw [eY, eY0]) (by rw [eY, eY0]) (by rw [eY, eY0]) (by rw [eY, eY0]) (by rw [eY, eY0])
      (by rw [eY, eY0]) (by rw [eY, eY0])
  have hbcY : ¬ Used Y.heap Y.top.toNat bc := fun hu => by
    rcases hU5 bc (hUY bc hu) with h | h | h
    · exact hnW bc 2 h (by rw [hbcF])
    · exact hd02 h.symm
    · exact hd12 h.symm
  have hflY : ¬ Used Y.heap Y.top.toNat fl := fun hu => by
    rcases hU5 fl (hUY fl hu) with h | h | h
    · exact hnW fl 3 h (by rw [hflF])
    · exact hd03 h.symm
    · exact hd13 h.symm
  have hYW9 : XExt Y W9 := by
    refine ⟨X9.inv, X9.live, by rw [hYtop]; exact hW59top, fun j hj => ?_,
      fun j hj => X9.kinds j ⟨fun hu => hj.1 (hYx.used hu), hj.2⟩,
      ExpRegs.of_both hYx.regs X9.regs⟩
    · have hjb : j ≠ bc := fun e => hbcY (e ▸ hj)
      have hjf : j ≠ fl := fun e => hflY (e ▸ hj)
      rw [g9, g8, ite_eq_right hjf, g7, hYh]
      by_cases e : j = lam
      · rw [ite_eq_left e, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e, g6, ite_eq_right hjb]
  -- the walk of the body
  have hseq8 : DatumRep W9.heap tc (fb W.heap (fa W.heap wl)) (.pair a rest) :=
    hseq7.ext XW79 (le_trans htcW (by
      have := hX2.top; have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
      have h5 : W7.top.toNat = W6.top.toNat := by rw [e7]; rfl
      have h6 := N6.ext.top; have h7 : W5'.top.toNat = W5.top.toNat := by rw [e5']
      omega))
  have hx9 : W9.x = fa W9.heap (fb W.heap (fa W.heap wl)) := by rw [e9]
  have hk9 : W9.k = ref fl := by rw [e9, hW8]
  have henv9 : W9.env = scope := by rw [e9, hW8]; exact henv7
  have hrest9 : DatumRep W9.heap tc (fb W7.heap (fb W.heap (fa W.heap wl))) rest := by
    have := (fa_pair hseq7).2
    exact this.ext XW79 (le_trans htcW (by
      have := hX2.top; have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
      have h5 : W7.top.toNat = W6.top.toNat := by rw [e7]; rfl
      have h6 := N6.ext.top; have h7 : W5'.top.toNat = W5.top.toNat := by rw [e5']
      omega))
  have hsc9 : ScopeRep W9.heap W9.top.toNat W9.env σ := by
    rw [henv9]; exact (hc.scope.same hds9).keep (Keep.refl (fun _ => none) _ _) hW9top
  have hbcU9 : Used W9.heap W9.top.toNat bc := XW79.used (by
    have := N6.code.2.2.1.2
    exact ⟨this.1, by rw [e7]; exact this.2.1, by
      rw [g7, ite_eq_right (Ne.symm hd02)]; exact this.2.2⟩)
  have hflU9 : Used W9.heap W9.top.toNat fl := by
    have := hflU8.2; exact ⟨this.1, by rw [e9]; exact this.2.1, by rw [g9]; exact this.2.2⟩
  -- the representation of the body inside the clauses' sequences
  have hds9t : DataSame W.heap W9.heap tc := hds9.mono htcW
  have hds7t : DataSame W.heap W7.heap tc := hds7.mono htcW
  have hfe9 : footList W9.heap W9.x a ++
        footList W9.heap (fb W7.heap (fb W.heap (fa W.heap wl))) rest =
      footList W.heap (fa W.heap (fb W.heap (fa W.heap wl))) a ++
        footList W.heap (fb W.heap (fb W.heap (fa W.heap wl))) rest := by
    rw [hx9, (pair_same hds9t hseqw).1, (pair_same hds7t hseqw).2,
      (fa_pair hseqw).1.footList_same hds9t, (fa_pair hseqw).2.footList_same hds9t]
  have htreeW : seqFoot W.heap wl (.pair (.pair data (.pair a rest)) more) =
      footList W.heap (fb W.heap (fa W.heap wl)) (.pair a rest) ++
        seqFoot W.heap (fb W.heap wl) more := by
    simp only [seqFoot]
  have htr0 := hc.tree
  rw [htreeW] at htr0
  have hwalk : WalkAt tc Y W9 fl bc (ref g) (fb W7.heap (fb W.heap (fa W.heap wl))) a rest σ :=
    ⟨hYW9, by rw [e9], by rw [hx9]; exact (fa_pair hseq8).1, hrest9, hsc9, hk9,
      by rw [hW9fl, henv9], by rw [hW9bc], by rw [hW9bc], ⟨hflY, hflU9⟩, ⟨hbcY, hbcU9⟩,
      Ne.symm hd23, by rw [hfe9]; exact footList_parts_nodup (List.nodup_append.mp htr0).1⟩
  have hsz1 : datumSize (.pair a rest) < N := by simp only [datumSize] at hN ⊢; omega
  have hsz2 : σ.length + datumSize (.pair a rest) < 2 ^ 24 := by
    simp only [datumSize] at hlen ⊢; omega
  obtain ⟨n1, W', hr1, hwe⟩ := list_walk IH hsY rest a W9 fl bc (ref g) _ σ hsz1 hsz2 hwalk
  have hreach9 : ReachOff names src 1 W W9 := hcc ▸ hreach1
  have hroom9 : room W = room W9 + 4 := by
    have r1 := N1.room; have r2 := N2.room; have r6 := N6.room
    have r5 : room W5' = room W2 := by rw [e5', e5, e4, e3]; rfl
    have r7 : room W7 = room W6 := by rw [e7]; rfl
    have r8 : room W9 + 1 = room W7 := by
      rw [e9]; show room W8 + 1 = room W7
      rw [← hW8e, pushFrame_eq]; show room (allocSlot W7 _ _ _ _ _) + 1 = room W7
      rw [allocSlot_room hW7i h4]; omega
    omega
  have hdcs : datumCost (.pair a rest) = datumCost a + datumCost rest + 1 := rfl
  have hwc : wcost (.pair (.pair data (.pair a rest)) more) =
      32 * datumCost (.pair a rest) + wcost more := rfl
  rcases hwe.out with ⟨hst, hlt⟩ |
      ⟨es, p, hres, hxW', hmode', hk', hv', htop', hroom', hag', hch', hnd', hsub'⟩ |
      ⟨err, hres, hroomE, hag', hfixE', hUE', hsyn'⟩
  · exact ⟨1 + n1, W', hreach9.trans hr1, hwe.inv, hYx.regs.trans hwe.regs,
      le_trans hYx.top hwe.top_le, hwe.noSyms, hYx.plain_trans hwe.plain,
      Or.inl ⟨hst, by rw [hroom9, hwc, hdcs]; omega⟩⟩
  rotate_left
  · refine ⟨1 + n1, W', hreach9.trans hr1, hwe.inv, hYx.regs.trans hwe.regs,
      le_trans hYx.top hwe.top_le, hwe.noSyms, hYx.plain_trans hwe.plain,
      Or.inr (Or.inr ⟨err, hrE _ ((expandBody_list _ a rest).1 _ hres),
        by rw [hroom9, hwc, hdcs]; omega, fun j hj => ?_,
        fixed_unset X5 hlamN5 hYhW5 hYtop (NewKind.code C_LAMBDA).ne_zero hag'
          (fun j hj => hUE' j (hYW9.used hj)) hfixE'
          (FixedSlot.code (by decide) Anchored.zero Anchored.zero
            (anchored_used hwe.inv (hUE' bc hbcU9))), hsyn'⟩)⟩
    rw [hag' j (hYx.used hj), hYx.agree j hj]
  -- the token of the body's end returns to the frame `X_CASEWALK`
  have hxW0 : XExt m0 W' := XExt.unset X5 hlamN5 hYhW5 hYtop hYrW5 (NewKind.code C_LAMBDA) hxW'
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero (hch'.anchored fun _ hi => hi.2))
  have hgW9 : Used W9.heap W9.top.toNat g := by
    refine ⟨hgW.1, by have := hgW.2.1; omega, by rw [hW9g]; exact (NewKind.frame _ _).ne_zero⟩
  have hW'g : W'.heap[g]! =
      ⟨mkKind K_FRAME X_CASEWALK 1, ref f, fb W.heap wl, ref cell, scope⟩ := by
    rw [hag' g hgW9 hgbc hgfl, hW9g]
  have hret : expandReturn W' =
      if W'.val == LISTIMPROPER then syntaxError W' M_BADFORM KW_CASE
      else { W' with mode := CASECL } :=
    expandReturn_casewalk hk' hg61 hW'g (subOf_frame _ _)
  have hreachW' : ReachOff names src 1 W' (expandReturn W') := by
    rw [← step_EXPANDED names src hmode']
    exact ReachOff.one hxW0.live (by rw [hmode']; decide)
      (noGc_of hmode' (by decide) (by decide) (by decide))
  cases p with
  | false =>
    have hv : (W'.val == LISTIMPROPER) = true := by rw [hv']; rfl
    rw [hret, ite_eq_left hv] at hreachW'
    refine ⟨1 + n1 + 1, _, (hreach9.trans hr1).trans hreachW', ?_⟩
    rw [hrE _ ((expandBody_list _ a rest).2.1 _ hres)]
    exact CEnd.error ht0 hns hxW0 _ _ (by decide) synErr_badForm
      (by rw [hroom9, hwc, hdcs]; omega)
  | true =>
  have hv : ¬ ((W'.val == LISTIMPROPER) = true) := by rw [hv']; decide
  rw [hret, ite_eq_right hv] at hreachW'
  obtain ⟨cs, l, hbody, hcsl⟩ := (expandBody_list (kw "case") a rest).2.2 _ hres
  -- the later clauses
  obtain ⟨X', eX'⟩ : ∃ M : Machine, M = { W' with mode := CASECL } := ⟨_, rfl⟩
  rw [← eX'] at hreachW'
  have hX'x : XExt m0 X' := by rw [eX']; exact hxW0.upd W'.x W'.env W'.val W'.nargs CASECL W'.k
  have hagW' : ∀ j, Used W.heap W.top.toNat j → j ≠ L → j ≠ g →
      W'.heap[j]! = W.heap[j]! := by
    intro j hj hjL hjg
    have hj9 : Used W9.heap W9.top.toNat j :=
      ⟨hj.1, by have := hj.2.1; omega, by rw [hag9 j hj hjL hjg]; exact hj.2.2⟩
    rw [hag' j hj9 (by rw [hbcF]; exact hnW j 2 hj) (by rw [hflF]; exact hnW j 3 hj),
      hag9 j hj hjL hjg]
  have hdsW' : DataSame W.heap W'.heap W.top.toNat := dataSame_of hcode5 (by rw [hc.frame]) hagW'
  have hcellU9 : Used W9.heap W9.top.toNat cell := by
    have h1 := hcellU2.2.1
    have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
    have h5 := hW59top
    refine ⟨hcellU2.1, by omega, ?_⟩
    rw [hW9cell, kindByte_codeKind _ (by decide)]; decide
  have hW'cell : W'.heap[cell]! = ⟨codeKind C_CHAIN, ref lam, NONE, 0, 0⟩ := by
    rw [hag' cell hcellU9 hd12 hd13, hW9cell]
  have htopW' : W.top.toNat ≤ W'.top.toNat := le_trans hW9top htop'
  have hclause : ClauseAt tc m0 X' g cell f (fb W.heap wl) scope more σ := by
    refine ⟨hX'x, by rw [eX'], by rw [eX']; exact hk', by rw [eX']; exact hW'g,
      by rw [eX']; exact hmorew.same (hdsW'.mono htcW),
      by rw [eX']; exact (hc.scope.same hdsW').keep (Keep.refl (fun _ => none) _ _) htopW',
      by rw [eX', hW'cell], by rw [eX', hW'cell], ⟨hc.g_new.1, ?_⟩, ⟨N2.code.2.2.1.1, ?_⟩,
      fun e => hcellg e.symm, ?_⟩
    · rw [eX']
      exact ⟨hgW.1, show g < W'.top.toNat by have := hgW.2.1; omega,
        by rw [hW'g]; exact (NewKind.frame _ _).ne_zero⟩
    · rw [eX']
      exact ⟨hcellU9.1, show cell < W'.top.toNat by have := hcellU9.2.1; omega, by
        rw [hW'cell, kindByte_codeKind _ (by decide)]; decide⟩
    · rw [eX']
      show (seqFoot W'.heap (fb W.heap wl) more).Nodup
      rw [(clausesFoot_same (hdsW'.mono htcW) more hmorew).2]
      exact (List.nodup_append.mp htr0).2.1
  obtain ⟨n2, W'', hr2, hce⟩ := hrec X' cell (fb W.heap wl) hclause
  have hreachAll : ReachOff names src (1 + n1 + 1 + n2) W W'' :=
    ((hreach9.trans hr1).trans hreachW').trans hr2
  refine ⟨1 + n1 + 1 + n2, W'', hreachAll, hce.inv, hce.regs, hce.top_le, hce.noSyms, hce.plain,
    ?_⟩
  have hroomX' : room X' = room W' := by rw [eX']; rfl
  have hX'top : X'.top.toNat = W'.top.toNat := by rw [eX']
  have htopW'' := hce.top_le
  rcases hce.out with ⟨hst2, hlt2⟩ |
      ⟨ts', body', hres2, hx'', hm'', hk'', hv'', htop'', hroom'', hag'',
      hkL'', haL'', hch'', hw''⟩ | ⟨err, hres2, hroomE2, hag2, hfix2, hsyn2⟩
  · exact Or.inl ⟨hst2, by rw [hroom9, hwc, hdcs]; rw [hroomX'] at hlt2; omega⟩
  rotate_left
  · refine Or.inr (Or.inr ⟨err, hrE2 cs l hbody err hres2, ?_, hag2, hfix2, hsyn2⟩)
    rw [hroom9, hwc, hdcs]; rw [hroomX'] at hroomE2; omega
  obtain ⟨body, hres3⟩ := hrOk cs l hbody ts' body' hres2
  -- the cell `L` and the thunk
  have hX'used : ∀ j, Used W'.heap W'.top.toNat j → Used X'.heap X'.top.toNat j :=
    fun j hj => by
    rw [eX']; exact hj
  have hagX : ∀ j, Used W'.heap W'.top.toNat j → j ≠ cell → j ≠ g →
      W''.heap[j]! = W'.heap[j]! :=
    fun j hj h1 h2 => by rw [hag'' j (hX'used j hj) h1 h2, eX']
  have hLU' : Used W'.heap W'.top.toNat L := by
    refine ⟨hLW.1, by have := hLW.2.1; omega, ?_⟩
    rw [hag' L ⟨hLW.1, by have := hLW.2.1; omega, by rw [hW9L]; exact hLW.2.2⟩ hLbc hLfl, hW9L]
    exact hLW.2.2
  have hW''L : W''.heap[L]! =
      ⟨(W.heap[L]!).kind, (W.heap[L]!).a, ref cell, (W.heap[L]!).c, (W.heap[L]!).d⟩ := by
    rw [hagX L hLU' (Ne.symm hcellL) (Ne.symm hc.gL),
      hag' L ⟨hLW.1, by have := hLW.2.1; omega, by rw [hW9L]; exact hLW.2.2⟩ hLbc hLfl, hW9L]
  have hlamU9 : Used W9.heap W9.top.toNat lam := by
    have h1 := hlamU1.2.1; have h2 := N2.ext.top; have h3 := hW59top
    have h4 : W5.top.toNat = W2.top.toNat := congrArg UInt64.toNat hW5top
    refine ⟨hlamU1.1, by omega, ?_⟩
    rw [hW9lam, kindByte_codeKind _ (by decide)]; decide
  have hW'lam : W'.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, ref bc, 0⟩ := by
    rw [hag' lam hlamU9 hd02 hd03, hW9lam]
  have hlamU' : Used W'.heap W'.top.toNat lam :=
    ⟨hlamU9.1, by have := hlamU9.2.1; omega, by
      rw [hW'lam, kindByte_codeKind _ (by decide)]; decide⟩
  have hcellY : Used Y.heap Y.top.toNat cell := by
    refine ⟨hcellU2.1, by rw [hYtop, hW5top]; exact hcellU2.2.1, ?_⟩
    rw [hYh, ite_eq_right hcelllam, hW5, ite_eq_right hcellg, ite_eq_right hcellL, ite_eq_left rfl,
      kindByte_codeKind _ (by decide)]; decide
  have hgY : Used Y.heap Y.top.toNat g := by
    refine ⟨hgW.1, by rw [hYtop, hW5top]; have := hgW.2.1; have := hX2.top; omega, ?_⟩
    rw [hYh, ite_eq_right (Ne.symm hlamg), hW5, ite_eq_left rfl]
    exact (NewKind.frame _ _).ne_zero
  -- the thunk's code survives the later clauses
  let NT : Nat → Prop := fun j => NewIn Y W' j ∨ j = lam
  have hNT : ∀ j, NT j → Used W'.heap W'.top.toNat j ∧ j ≠ cell ∧ j ≠ g := by
    rintro j (hj | rfl)
    · exact ⟨hj.2, fun e => hj.1 (e ▸ hcellY), fun e => hj.1 (e ▸ hgY)⟩
    · exact ⟨hlamU', hcelllam.symm, hlamg⟩
  have hsymW' : ∀ w s, SymObj W'.heap Y.top.toNat w s → SymObj W'.heap m0.top.toNat w s :=
    fun w s hs => ((symLift hs (le_trans hYW9.top htop')).back hxW0).ext hxW0 le_rfl
  have hthunk' : CodeRep W'.heap m0.top.toNat NT (ExpConst W'.heap tc) σ (ref lam)
      (.lam [] none cs l) := by
    refine .lam ⟨rfl, hlamU1.1, Or.inr rfl, N1.code.2.2.2.1, 0, by rw [hW'lam]; rfl⟩
      (by rw [hW'lam]; rfl) (by decide) (by rw [hW'lam]; rfl) ?_
    rw [hW'lam]
    show ChainRep _ _ _ _ ([] ++ [] ++ σ) (ref bc) (cs ++ [l])
    rw [List.nil_append, List.nil_append, hcsl]
    exact hch'.widen (fun j hj => Or.inl hj) hsymW'
  have hcodeS : CodeSame W'.heap W''.heap NT := fun j _ hj _ => by
    obtain ⟨hu, hc1, hc2⟩ := hNT j hj
    exact hagX j hu hc1 hc2
  have hdatS : DataSame W'.heap W''.heap tc := by
    refine dataSame_of (L := cell) (g := g) (by rw [hW'cell]; exact kindByte_codeKind _ (by decide))
      (by rw [hW'g]) fun j hj h1 h2 => hagX j ?_ h1 h2
    exact ⟨hj.1, by have := hj.2.1; have := htopW'; omega, hj.2.2⟩
  have hthunk : Rep m0 tc W'' σ (ref lam) (.lam [] none cs l) := by
    refine hthunk'.move (fun j hj => ?_) hcodeS (fun w s hs => ?_) hdatS
    · obtain ⟨hu, hc1, hc2⟩ := hNT j hj
      have hut := hu.2.1
      refine ⟨fun hm => ?_, ⟨hu.1, by omega, by rw [hagX j hu hc1 hc2]; exact hu.2.2⟩⟩
      rcases hj with hj | rfl
      · exact hj.1 (hYx.used hm)
      · exact hlamm0 hm
    · exact ((symLift hs (le_trans hYx.top (le_trans hYW9.top htop'))).back hxW0).ext hx'' le_rfl
  refine Or.inr (Or.inl ⟨_, body, hres3, hx'', hm'', hk'', hv'', by omega,
    by rw [hroom9, hwc, hdcs]; rw [hroomX'] at hroom''; omega, fun j hj hjL hjg => ?_, ?_, ?_, ?_,
    ?_⟩)
  · have hjU : Used W'.heap W'.top.toNat j :=
      ⟨hj.1, by have := hj.2.1; omega, by rw [hagW' j hj hjL hjg]; exact hj.2.2⟩
    rw [hagX j hjU (by rw [hcellF]; exact hnW j 1 hj) hjg, hagW' j hj hjL hjg]
  · rw [hW''L]
  · rw [hW''L]
  · rw [hW''L]
    have hcellk : (W''.heap[cell]!).kind = codeKind C_CHAIN := by
      rw [hkL'', eX', hW'cell]
    have hcella : (W''.heap[cell]!).a = ref lam := by rw [haL'', eX', hW'cell]
    refine .cons ⟨rfl, hcellU2.1, ⟨N2.code.2.2.1.1, ⟨hcellU2.1, ?_, ?_⟩⟩, N2.code.2.2.2.1, 0,
      hcellk⟩ (by rw [hcella]; exact hthunk) hch''
    · have := hcellU9.2.1; omega
    · rw [hcellk, kindByte_codeKind _ (by decide)]; decide
  · -- the literals of the thunks: the body's, then the later clauses'
    rw [hW''L]; dsimp only
    have hca : (W''.heap[cell]!).a = ref lam := by rw [haL'', eX', hW'cell]
    rw [chainFoot_cons_ref _ hcell61, hca, hthunk'.codeFoot_same hcodeS hdatS,
      codeFoot_lam_ref _ hlam61, hW'lam]
    dsimp only
    rw [hcsl, htreeW]
    refine Within.append ⟨hnd', fun j hj => ?_⟩ ?_ htr0
    · have h1 := hsub' j hj
      rw [hfe9] at h1
      exact (footList_parts_sublist W.heap _ a rest).subset h1
    · have hX'h : X'.heap = W'.heap := by rw [eX']
      have h2 := hw''
      rw [hX'h, (clausesFoot_same (hdsW'.mono htcW) more hmorew).2] at h2
      exact h2

/-- The walk of the clauses: from mode `CASECL` at the clauses `R` from the clause `i`, the run ends
out of space, with the reference's first error, or with the thunks of the clauses. -/
theorem clause_walk {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0) {g f : Nat}
    {scope : UInt64} {σ : List Var} :
    ∀ (R : Datum) (i : Nat) (W : Machine) (L : Nat) (wl : UInt64), datumSize R < N →
      σ.length + datumSize R < 2 ^ 24 → ClauseAt tc m0 W g L f wl scope R σ →
      ∃ n W', ReachOff names src n W W' ∧
        CEnd t0 tc m0 W W' g L f σ (wcost R) (seqFoot W.heap wl R)
          (Demos.Scheme.Semantics.expandCase i R) := by
  intro R
  induction R with
  | pair c more _ ihm =>
    intro i W L wl hN hlen hc
    by_cases hcp : ∃ d s, c = .pair d s
    · obtain ⟨d, s, rfl⟩ := hcp
      exact clause_one IH hs0 hN hlen hc fun W' L' wl' hc' =>
        ihm (i + 1) W' L' wl' (by simp only [datumSize] at hN; omega)
          (by simp only [datumSize] at hlen; omega) hc'
    · have hx := hc.ext
      have hg61 : g < 2 ^ 61 := by have := hc.g_new.2.2.1; have := hx.inv.top_lt; omega
      have hcc := caseClause_eq hc.k hg61 hc.frame
      obtain ⟨hcw, _⟩ := fa_pair hc.rest
      have hwl_nil : (wl == NILV) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact absurd (hc.rest.eq_nil.mp h) (by simp)
      have hnp : ¬ ((isPair W.heap wl && isPair W.heap (fa W.heap wl)) = true) := by
        rw [isPair_datum hc.rest, isPair_datum hcw]
        cases c <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
      rw [hwl_nil, ite_eq_right (by decide), ite_eq_right hnp] at hcc
      refine ⟨1, caseClause W, ?_, ?_⟩
      · rw [← step_CASECL names src hc.mode]
        exact ReachOff.one hx.live (by rw [hc.mode]; decide)
          (noGc_of hc.mode (by decide) (by decide) (by decide))
      · rw [hcc, expandCase_other _ _ (by simp)
          (fun d s m e => by cases e; exact hcp ⟨d, s, rfl⟩)]
        exact CEnd.error hs0.t0_pos hs0.noSyms hx _ _ (by decide) synErr_badForm
          (Nat.le_add_right _ _)
  | nil =>
    intro i W L wl hN hlen hc
    have hx := hc.ext
    have hg61 : g < 2 ^ 61 := by have := hc.g_new.2.2.1; have := hx.inv.top_lt; omega
    have hcc := caseClause_eq hc.k hg61 hc.frame
    have hwl : (wl == NILV) = true := by rw [beq_iff_eq]; exact hc.rest.eq_nil.mpr rfl
    rw [ite_eq_left hwl] at hcc
    have hX : XExt m0 (expanded { W with k := ref f } LISTDONE) :=
      hx.upd W.x W.env LISTDONE W.nargs EXPANDED (ref f)
    refine ⟨1, _, ?_, hX.inv, hX.regs, hX.top, hX.noSyms hs0.t0_pos hs0.noSyms, hX.plain,
      Or.inr (Or.inl ⟨[], _, expandCase_nil i, hX, rfl, rfl, rfl, le_rfl, le_rfl,
        fun _ _ _ _ => rfl, rfl, rfl, ?_, by rw [chainFoot_nil]; exact Within.nil _⟩)⟩
    · rw [← hcc, ← step_CASECL names src hc.mode]
      exact ReachOff.one hx.live (by rw [hc.mode]; decide)
        (noGc_of hc.mode (by decide) (by decide) (by decide))
    · show ChainRep W.heap _ _ _ σ (W.heap[L]!).b []
      rw [hc.cellb]; exact .nil
  | _ =>
    intro i W L wl hN hlen hc
    have hx := hc.ext
    have hg61 : g < 2 ^ 61 := by have := hc.g_new.2.2.1; have := hx.inv.top_lt; omega
    have hcc := caseClause_eq hc.k hg61 hc.frame
    have hwl_nil : (wl == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact absurd (hc.rest.eq_nil.mp h) (by simp)
    have hnp : ¬ ((isPair W.heap wl && isPair W.heap (fa W.heap wl)) = true) := by
      rw [isPair_datum hc.rest]; simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
    rw [hwl_nil, ite_eq_right (by decide), ite_eq_right hnp] at hcc
    refine ⟨1, caseClause W, ?_, ?_⟩
    · rw [← step_CASECL names src hc.mode]
      exact ReachOff.one hx.live (by rw [hc.mode]; decide)
        (noGc_of hc.mode (by decide) (by decide) (by decide))
    · rw [hcc, expandCase_other _ _ (by simp) (by simp)]
      exact CEnd.error hs0.t0_pos hs0.noSyms hx _ _ (by decide) synErr_badForm
        (Nat.le_add_right _ _)

/-! ## The end of the form -/

theorem retCase_done {M : Machine} (hv : M.val = LISTDONE) :
    ∃ MB MH MI MJ : Machine,
      MB = caseBody { M with k := (slotAt M.heap M.k).a }
        (fb M.heap (fb M.heap (slotAt M.heap M.k).b))
        (listLength M.heap (fb M.heap (fb M.heap (slotAt M.heap M.k).b))) ∧
      MH = node MB C_CHAIN MB.val NONE 0 ∧
      MI = node MH C_LAMBDA (listLength M.heap (fb M.heap (fb M.heap (slotAt M.heap M.k).b)) + 1) 0
        MH.val ∧
      MJ = node MI C_CHAIN (slotAt M.heap M.k).c (fb M.heap (slotAt M.heap M.k).d) 0 ∧
      retCase M = expanded (node MJ C_APP MI.val MJ.val 0) (node MJ C_APP MI.val MJ.val 0).val := by
  unfold retCase
  extract_lets fr s clauses n thunks scope MB MH MI lam MJ MK M1 M2
  rw [ite_eq_left (by rw [hv]; rfl)]
  exact ⟨MB, MH, MI, MJ, rfl, rfl, rfl, rfl, rfl⟩

theorem retCase_key {M : Machine} (hv : ¬ (M.val == LISTDONE) = true) :
    retCase M =
      { pushFrameN (setC M M.k M.val) X_CASEWALK 1 (fb M.heap (fb M.heap (slotAt M.heap M.k).b))
          (slotAt M.heap M.k).d (fc M.heap (slotAt M.heap M.k).d) with mode := CASECL } := by
  unfold retCase
  rw [ite_eq_right hv]

/-- The scope of the temporaries `a` to `a + K - 1` before `σ`. -/
theorem scopeIndex_temps (σ : List Var) :
    ∀ (q a K : Nat), q < K →
      scopeIndex ((List.range K).map (fun j => Var.temp (a + j)) ++ σ) (.temp (a + q)) = some q
  | q, a, 0, h => absurd h (by omega)
  | 0, a, K + 1, _ => by simp [List.range_succ_eq_map, scopeIndex]
  | q + 1, a, K + 1, h => by
    have ih := scopeIndex_temps σ q (a + 1) K (by omega)
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append, scopeIndex]
    rw [ite_eq_right (by simp)]
    have e : ((fun j => Var.temp (a + j)) ∘ Nat.succ) = fun j => Var.temp (a + 1 + j) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e, show a + (q + 1) = a + 1 + q by omega, ih]; rfl

theorem temps_eq (K : Nat) :
    (Var.temp 0 :: (List.range K).map (fun i => Var.temp (i + 1))) =
      (List.range (K + 1)).map (fun j => Var.temp (0 + j)) := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.zero_add]
  congr 1

theorem ofNat_succ {n : Nat} (hn : n + 1 < 2 ^ 64) :
    UInt64.ofNat n + 1 = UInt64.ofNat (n + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp only [show (1 : UInt64).toNat = 1 from rfl]; omega

set_option maxHeartbeats 1000000 in
/-- The return of `LISTDONE` to the frame `X_CASE`: the `cond` of the clauses, its `lambda` of the
temporaries, and the call of it on the key and the thunks. -/
theorem case_final {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc : Nat} {m1 : Machine}
    {d : Datum} {σ0 σ : List Var} (hs1 : XStart t0 tc m1 d σ0) {MW : Machine} (hxW : XExt m1 MW)
    {f h0 : Nat} {kc : UInt64} (hkW : MW.k = ref f) (hvW : MW.val = LISTDONE)
    (hmW : MW.mode = EXPANDED)
    (hfW : MW.heap[f]! = ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, kc, ref h0⟩)
    (hh0 : h0 < 2 ^ 61) {clauses : Datum}
    (hcl : DatumRep MW.heap tc (fb MW.heap (fb MW.heap m1.x)) clauses)
    (hsz : datumSize clauses < 2 ^ 24) (hσ : σ.length + datumSize clauses < 2 ^ 24)
    {ts : List Expr} {body : Expr}
    (hok : Demos.Scheme.Semantics.expandCase 1 clauses = .ok (ts, body)) (hne : clauses ≠ .nil)
    (hth : Chn m1 tc MW σ (MW.heap[h0]!).b ts) {ek : Expr} (hkc : Rep m1 tc MW σ kc ek)
    {c cost : Nat} (hroom : room m1 ≤ room MW + c)
    (hcost : c + 16 * (cars clauses).length + 4 ≤ cost) :
    ∃ n m', ReachOff names src n MW m' ∧ XEnd t0 tc m1 m' σ cost
      (.ok (Demos.Scheme.Semantics.letCore
        (.temp 0 :: (List.range ts.length).map (fun i => .temp (i + 1))) (ek :: ts) [] body)) ∧
      (m'.status = 0 → ∃ B, B <+ dataFoot MW.heap (fb MW.heap (fb MW.heap m1.x)) clauses ∧
        codeFoot m'.heap m'.val (Demos.Scheme.Semantics.letCore
          (.temp 0 :: (List.range ts.length).map (fun i => .temp (i + 1))) (ek :: ts) [] body) =
          B ++ (codeFoot MW.heap kc ek ++ chainFoot MW.heap (MW.heap[h0]!).b ts)) := by
  have ht0 := hs1.t0_pos
  have hns := hs1.noSyms
  have htc := hs1.tc_le
  obtain ⟨hbody, hlen, htail, hpair⟩ := XCase.expandCase_ok clauses 1 ts body hok
  have hfsz : f < MW.heap.size := lt_size_of_kind (by rw [hfW]; exact (NewKind.frame _ _).ne_zero)
  have hf61 : f < 2 ^ 61 := by have := hxW.inv.size; have := hxW.inv.cap_le; omega
  have hsl : slotAt MW.heap MW.k = MW.heap[f]! := by rw [hkW, slotAt_ref _ hf61]
  have hreach : ReachOff names src 1 MW (retCase MW) := by
    rw [← expandReturn_case hkW hf61 hfW (subOf_frame _ _), ← step_EXPANDED names src hmW]
    exact ReachOff.one hxW.live (by rw [hmW]; decide)
      (noGc_of hmW (by decide) (by decide) (by decide))
  obtain ⟨MB, MH, MI, MJ, eB, eH, eI, eJ, hrc⟩ := retCase_done hvW
  rw [hsl, hfW] at eB eI eJ
  simp only at eB eI eJ
  rw [hrc] at hreach
  -- the number of clauses
  obtain ⟨Ncl, hNcl⟩ : ∃ k, k = (cars clauses).length := ⟨_, rfl⟩
  have hN24 : Ncl < 2 ^ 24 := by have := cars_length_lt clauses; omega
  have hN24' : Ncl + 1 < 2 ^ 24 := by have := cars_length_lt clauses; omega
  have hN1 : 1 ≤ Ncl := by
    rw [hNcl]
    cases clauses with
    | pair _ _ => simp [cars]
    | nil => exact absurd rfl hne
    | _ => simp [tailOf] at htail
  rw [listLength_eq hcl hsz, ← hNcl] at eB eI
  have hts : ts.length = Ncl := by rw [hlen, hNcl]
  -- the scope of the temporaries
  let vars : List Var := .temp 0 :: (List.range ts.length).map (fun i => .temp (i + 1))
  have hvars : vars = (List.range (Ncl + 1)).map (fun j => Var.temp (0 + j)) := by
    show (Var.temp 0 :: _) = _; rw [hts, temps_eq]
  have hσ' : ∀ q ≤ Ncl, scopeIndex (vars ++ σ) (.temp q) = some q := by
    intro q hq; rw [hvars]; have := scopeIndex_temps σ q 0 (Ncl + 1) (by omega)
    simpa using this
  have hvl : vars.length = Ncl + 1 := by rw [hvars]; simp
  -- the `cond`
  obtain ⟨ME, eME⟩ : ∃ M : Machine, M = { MW with k := m1.k } := ⟨_, rfl⟩
  rw [← eME] at eB
  have hxE : XExt m1 ME := by rw [eME]; exact hxW.upd MW.x MW.env MW.val MW.nargs MW.mode m1.k
  have hclE : DatumRep ME.heap tc (fb MW.heap (fb MW.heap m1.x)) clauses := by rw [eME]; exact hcl
  have hroomE : room ME = room MW := by rw [eME]; rfl
  have hcb := caseBody_spec ht0 hns htc hxE (σ := vars ++ σ) hN1 hN24 hσ' hclE hNcl.symm hpair
  rw [← eB] at hcb
  have hNN : (UInt64.ofNat Ncl + 1) = UInt64.ofNat (Ncl + 1) := ofNat_succ (by omega)
  rw [hNN] at eI
  rcases hcb with ⟨hsB, hrB⟩ | ⟨hxB, hshB, hrB, hRB, hFB⟩
  · have hsK : Spent t0 m1
        (expanded (node MJ C_APP MI.val MJ.val 0) (node MJ C_APP MI.val MJ.val 0).val) := by
      rw [eJ, eI, eH]
      exact ((((hsB.node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _ _).upd _ _ _ _ _ _
    exact ⟨1, _, hreach, Spent.xendS hsK (by omega)⟩
  have hx1B : XExt m1 MB := hxE.trans hxB
  have TH : Track t0 m1 MH (room MB) 1 := eH ▸ (Track.start hx1B).node ht0 hns _ _ _ _
  have TI : Track t0 m1 MI (room MB) 2 := eI ▸ TH.node ht0 hns _ _ _ _
  have TJ : Track t0 m1 MJ (room MB) 3 := eJ ▸ TI.node ht0 hns _ _ _ _
  have TK := TJ.node ht0 hns C_APP MI.val MJ.val 0
  by_cases h4 : 4 ≤ room MB
  swap
  · exact ⟨1, _, hreach, Spent.xendS ((TK.spent (by omega)).upd _ _ _ _ _ _) (by omega)⟩
  have rK := (TK.ok h4).2
  have rJ := (TJ.ok (by omega)).2
  have rI := (TI.ok (by omega)).2
  have rH := (TH.ok (by omega)).2
  have NH := node_ok hx1B (by omega) C_CHAIN MB.val NONE 0
    (FixedSlot.code (by decide) (hRB.anchored fun _ hi => hi.2) Anchored.none Anchored.zero)
  rw [← eH] at NH
  have NI := node_ok NH.ext0 (by omega) C_LAMBDA (UInt64.ofNat (Ncl + 1)) 0 MH.val
    (fixed_lam _ _ NH.aval)
  rw [← eI] at NI
  have hxWJ : XExt MW MI := by
    have : XExt MW ME := by rw [eME]; exact (XExt.refl hxW.inv hxW.live).upd _ _ _ _ _ _
    exact this.trans (hxB.trans (NH.ext.trans NI.ext))
  have hthW : Chn m1 tc MW σ (fb MW.heap (ref h0)) ts := by rw [fb_at _ hh0]; exact hth
  have NJ := node_ok NI.ext0 (by omega) C_CHAIN kc (fb MW.heap (ref h0)) 0
    (FixedSlot.code (by decide) (hxWJ.anchored (hkc.anchored fun _ hi => hi.2))
      (hxWJ.anchored (hthW.anchored fun _ hi => hi.2)) Anchored.zero)
  rw [← eJ] at NJ
  have NK := node_ok NJ.ext0 (by omega) C_APP MI.val MJ.val 0
    (FixedSlot.code (by decide) (NJ.ext.anchored NI.aval) NJ.aval Anchored.zero)
  -- the codes
  have RH : Chn m1 tc MH (vars ++ σ) MH.val [body] := by
    rw [NH.val]; exact NH.chain htc hx1B (by rw [hbody]; exact hRB) .nil
  have RI : Rep m1 tc MI σ MI.val (.lam vars none [] body) := by
    rw [NI.val]
    exact NI.lam htc NH.ext0 (by rw [hvl]) (by rw [hvl]; omega) rfl (by simpa using RH)
  have RJ : Chn m1 tc MJ σ MJ.val (ek :: ts) := by
    rw [NJ.val]; exact NJ.chain htc NI.ext0 (hkc.ext htc hxW hxWJ) (hthW.ext htc hxW hxWJ)
  have RK := NK.app htc NJ.ext0 (RI.ext htc NI.ext0 NJ.ext) RJ (by simp; omega)
  have hxK : XExt m1 (node MJ C_APP MI.val MJ.val 0) := NK.ext0
  have hkK : (node MJ C_APP MI.val MJ.val 0).k = m1.k := by
    rw [NK.shape.k, NJ.shape.k, NI.shape.k, NH.shape.k, hshB.k, eME]
  refine ⟨1, _, hreach, XEnd.ok ht0 hns (hxK.upd _ _ _ _ _ _) rfl hkK ?_ ?_, fun _ => ?_⟩
  · show room m1 ≤ room (node MJ C_APP MI.val MJ.val 0) + cost
    have := NH.room; have := NI.room; have := NJ.room; have := NK.room; omega
  · show Rep m1 tc (node MJ C_APP MI.val MJ.val 0) σ (node MJ C_APP MI.val MJ.val 0).val _
    rw [NK.val]; exact RK
  · -- the literals: the `cond`'s, the key's, and the thunks'
    refine ⟨codeFoot MB.heap MB.val body, by rw [hbody]; rw [eME] at hFB; exact hFB, ?_⟩
    show codeFoot (node MJ C_APP MI.val MJ.val 0).heap (node MJ C_APP MI.val MJ.val 0).val
      (.app (.lam vars none [] body) (ek :: ts)) = _
    have hRB' : Rep m1 tc MB (vars ++ σ) MB.val body := by rw [hbody]; exact hRB
    rw [NK.val, NK.foot_app htc NJ.ext0 (RI.ext htc NI.ext0 NJ.ext) RJ,
      RI.foot_ext htc NI.ext0 NJ.ext, NI.val,
      NI.foot_lam (fs := vars) (r := none) (body := []) (last := body) htc NH.ext0
        (by simpa using RH), List.nil_append, NH.val,
      NH.foot_chain htc hx1B hRB' .nil, chainFoot_nil, List.append_nil,
      NJ.val, NJ.foot_chain htc NI.ext0 (hkc.ext htc hxW hxWJ) (hthW.ext htc hxW hxWJ),
      hkc.foot_ext htc hxW hxWJ, hthW.foot_ext htc hxW hxWJ, fb_ref_eq _ hh0]

theorem caseRef_main {key clauses : Datum} (h1 : clauses ≠ .nil)
    (h2 : Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf
      (Demos.Scheme.Semantics.caseData clauses)) = false) :
    caseRef (.pair key clauses) =
      match Demos.Scheme.Semantics.expand key, Demos.Scheme.Semantics.expandCase 1 clauses with
      | .ok k, .ok (thunks, body) =>
        .ok (Demos.Scheme.Semantics.letCore
          (.temp 0 :: (List.range thunks.length).map (fun i => .temp (i + 1))) (k :: thunks) [] body)
      | .error e, _ => .error e
      | _, .error e => .error e := by
  have h1' : ¬ ((clauses == .nil) = true) := by simp [h1]
  unfold caseRef
  dsimp only
  rw [ite_eq_right h1', ite_eq_right (by simp [h2])]

theorem codeRep_ne_listdone {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h t N K σ w e) : w ≠ LISTDONE := by
  have : ∃ i, w = ref i ∧ i < 2 ^ 24 := by
    cases hc with
    | const ha _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lref ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | gref ha _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lset ha _ _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | gset ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | ite ha _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lam ha _ _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | app ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
  obtain ⟨i, rfl, hi⟩ := this
  intro e
  have := congrArg UInt64.toNat e
  rw [ref_toNat (by omega), show LISTDONE.toNat = 6 from rfl] at this
  omega

set_option maxHeartbeats 1000000 in
/-- The return of the key's code to the frame `X_CASE`, the walk of the clauses, and the end of
the form. -/
theorem case_key {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m1 : Machine}
    {key clauses : Datum} {σ : List Var} (IH : XBelow N)
    (hN : datumSize (.pair (.sym (kw "case")) (.pair key clauses)) = N)
    (hs1 : XStart t0 tc m1 (.pair (.sym (kw "case")) (.pair key clauses)) σ)
    (hd : DatumRep m1.heap tc m1.x (.pair (.sym (kw "case")) (.pair key clauses)))
    (hne : clauses ≠ .nil)
    (hdup : Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf
      (Demos.Scheme.Semantics.caseData clauses)) = false)
    {MC : Machine} (hxC : XExt m1 MC) {f h0 : Nat} (hkC : MC.k = ref f)
    (hfC : MC.heap[f]! = ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, 0, ref h0⟩)
    (hhC : MC.heap[h0]! = ⟨codeKind C_CHAIN, 0, NONE, m1.env, 0⟩) (hfn : NewIn m1 MC f)
    (hhn : NewIn m1 MC h0) (hroomC : room m1 = room MC + 2) {e : Expr} {M' : Machine}
    (hkey : Demos.Scheme.Semantics.expand key = .ok e) (hm' : M'.mode = EXPANDED)
    (hk' : M'.k = MC.k) (hx' : XExt m1 M') (htop' : MC.top.toNat ≤ M'.top.toNat)
    (hag' : ∀ i, Used MC.heap MC.top.toNat i → M'.heap[i]! = MC.heap[i]!)
    (hroom' : room MC ≤ room M' + expCost key)
    (hcode : CodeRep M'.heap MC.top.toNat (NewIn MC M') (ExpConst M'.heap tc) σ M'.val e)
    (hlk : Within (codeFoot M'.heap M'.val e)
      (footList m1.heap (fa m1.heap (fb m1.heap m1.x)) key)) :
    ∃ n m'', ReachOff names src n M' m'' ∧
      XEnd t0 tc m1 m'' σ (expCost (.pair (.sym (kw "case")) (.pair key clauses)))
        (caseRef (.pair key clauses)) ∧
      ∀ e', caseRef (.pair key clauses) = .ok e' → m''.status = 0 →
        LitsIn m''.heap m''.val e'
          (FootIn m1.heap m1.x (.pair (.sym (kw "case")) (.pair key clauses))) := by
  have ht0 := hs1.t0_pos
  have hns := hs1.noSyms
  have htc := hs1.tc_le
  have hcostF : expCost (.pair (.sym (kw "case")) (.pair key clauses)) =
      32 * (datumCost key + datumCost clauses + 3) := by
    simp only [expCost, datumCost]; ring
  have hwle := wcost_le clauses
  have hfU := hfn.2
  have hhU := hhn.2
  have hMt := hx'.inv.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfU.2.1; omega
  have hh61 : h0 < 2 ^ 61 := by have := hhU.2.1; omega
  have hf' : M'.heap[f]! = ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, 0, ref h0⟩ := by
    rw [hag' f hfU, hfC]
  have hh' : M'.heap[h0]! = ⟨codeKind C_CHAIN, 0, NONE, m1.env, 0⟩ := by rw [hag' h0 hhU, hhC]
  have hkM' : M'.k = ref f := hk'.trans hkC
  have hfU' : Used M'.heap M'.top.toNat f :=
    ⟨hfU.1, by have := hfU.2.1; omega, by rw [hf']; exact (NewKind.frame _ _).ne_zero⟩
  have hhU' : Used M'.heap M'.top.toNat h0 :=
    ⟨hhU.1, by have := hhU.2.1; omega, by
      rw [hh', kindByte_codeKind _ (by decide)]; decide⟩
  have hv' : ¬ (M'.val == LISTDONE) = true := by simpa using codeRep_ne_listdone hcode
  have hret : expandReturn M' = retCase M' := expandReturn_case hkM' hf61 hf' (subOf_frame _ _)
  have hsl : slotAt M'.heap M'.k = M'.heap[f]! := by rw [hkM', slotAt_ref _ hf61]
  rw [retCase_key hv', hsl, hf'] at hret
  simp only at hret
  have hfc : fc M'.heap (ref h0) = m1.env := by rw [fc_at _ hh61, hh']
  rw [hfc, hkM'] at hret
  have hreach1 : ReachOff names src 1 M' (expandReturn M') := by
    rw [← step_EXPANDED names src hm']
    exact ReachOff.one hx'.live (by rw [hm']; decide)
      (noGc_of hm' (by decide) (by decide) (by decide))
  rw [hret] at hreach1
  -- the frame `X_CASE` holds the key's code
  obtain ⟨MD, eMD⟩ : ∃ M : Machine, M = setC M' (ref f) M'.val := ⟨_, rfl⟩
  rw [← eMD] at hreach1
  have hfsz : f < M'.heap.size := lt_size_of_kind hfU'.2.2
  have gD : ∀ j, MD.heap[j]! =
      if j = f then ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, M'.val, ref h0⟩ else M'.heap[j]! := by
    intro j; rw [eMD, setC_get hf61 hfsz, hf']
  have XMD : XExt m1 MD := by
    rw [eMD]
    exact extSetC hx' ⟨hfn.1, hfU'⟩ hf61 (by rw [hf']; exact NewKind.frame _ _) _
      (hcode.anchored fun _ hi => hi.2)
  have hroomD : room MD = room M' := by rw [eMD]; rfl
  have hkD : MD.k = ref f := by rw [eMD]; exact hkM'
  have hUD : ∀ j, Used M'.heap M'.top.toNat j → Used MD.heap MD.top.toNat j := by
    intro j hj
    refine ⟨hj.1, by rw [eMD]; exact hj.2.1, ?_⟩
    rw [gD]; split
    · exact (NewKind.frame _ _).ne_zero
    · exact hj.2.2
  -- the clauses' word
  obtain ⟨_, hrw⟩ := fa_pair hd
  obtain ⟨hkw, hclw⟩ := fa_pair hrw
  have hwcl : ∀ M : Machine, XExt m1 M →
      fb M.heap (fb M.heap m1.x) = fb m1.heap (fb m1.heap m1.x) := by
    intro M hM
    obtain ⟨i, n, ho, hk, _, hb⟩ := hd.pair_inv
    have hu : Used m1.heap m1.top.toNat i :=
      (ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
    obtain ⟨i', n', ho', hk', _, _⟩ := hb.pair_inv
    have hu' : Used m1.heap m1.top.toNat i' :=
      (ho'.used (by rw [hk', kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
    have e1 : fb M.heap m1.x = fb m1.heap m1.x := by
      rw [ho.1, fb_at _ ho.lt, fb_at _ ho.lt, hM.agree i hu]
    rw [e1]
    have e2 : fb m1.heap m1.x = ref i' := by rw [ho.1, fb_at _ ho.lt]; exact ho'.1
    rw [e2, fb_at _ ho'.lt, fb_at _ ho'.lt, hM.agree i' hu']
  rw [hwcl M' hx'] at hreach1
  have hsizes : datumSize clauses < N ∧ datumSize key < N := by
    rw [← hN]; simp only [datumSize]; omega
  have hlen := hs1.len
  simp only [datumSize] at hlen
  -- out of space at the frame `X_CASEWALK`
  by_cases hr : 0 < room MD
  swap
  · have hs : Spent t0 m1
        (pushFrameN MD X_CASEWALK 1 (fb m1.heap (fb m1.heap m1.x)) (ref h0) m1.env) :=
      (Spent.of_full XMD ht0 hns (by omega) _ _ _ _ _).upd _ _ _ _ _ _
    exact ⟨1, _, hreach1, Spent.xendL (hs.upd _ _ _ _ _ _) (by
      rw [hcostF]; unfold expCost at hroom'; omega)⟩
  obtain ⟨g, hg⟩ : ∃ x, x = Fresh MD 0 := ⟨_, rfl⟩
  have hE := pushFrameN_ok XMD.inv hr X_CASEWALK 1 (fb m1.heap (fb m1.heap m1.x)) (ref h0) m1.env
  rw [← hg] at hE
  generalize hEe : pushFrameN MD X_CASEWALK 1 (fb m1.heap (fb m1.heap m1.x)) (ref h0) m1.env = ME'
    at hreach1 hE
  obtain ⟨MF, eMF⟩ : ∃ M : Machine, M = { ME' with mode := CASECL } := ⟨_, rfl⟩
  rw [← eMF] at hreach1
  have XME : XExt m1 ME' := by
    rw [← hEe]; unfold pushFrameN
    exact (XMD.alloc hr (NewKind.frame X_CASEWALK 1) MD.k (fb m1.heap (fb m1.heap m1.x)) (ref h0)
      m1.env (FixedSlot.frame (by decide) (by rw [hkD]; exact anchored_used XMD.inv (hUD f hfU'))
        (XMD.anchored (hclw.anchored.mono fun _ hj => hj.mono htc))
        (anchored_used XMD.inv (hUD h0 hhU')) (XMD.anchored hs1.scope.anchored))).upd _ _ _ _ _ _
  have XMF : XExt m1 MF := by rw [eMF]; exact XME.upd _ _ _ _ CASECL _
  have hgsz : g < MD.heap.size := by rw [XMD.inv.size, hg]; exact fresh_lt_cap XMD.inv hr
  -- the footprints of the form's parts
  have hsubR : footList m1.heap (fb m1.heap m1.x) (.pair key clauses) <+
      footList m1.heap m1.x (.pair (.sym (kw "case")) (.pair key clauses)) :=
    footList_cdr_sublist m1.heap m1.x _ _
  have hndR := hsubR.nodup hs1.tree
  have hndKC := footList_parts_nodup hndR
  have hcw := clauses_within m1.heap clauses (fb m1.heap (fb m1.heap m1.x))
    (List.nodup_append.mp hndKC).2.1
  have hds1 : ∀ M : Machine, XExt m1 M → DataSame m1.heap M.heap tc := fun M hM =>
    DataSame.of_agree fun i hi => hM.agree i (hi.mono htc)
  have gF : ∀ j, MF.heap[j]! = if j = g then ⟨mkKind K_FRAME X_CASEWALK 1, ref f,
      fb m1.heap (fb m1.heap m1.x), ref h0, m1.env⟩ else MD.heap[j]! := by
    intro j; rw [eMF, hE]; show (MD.heap.set! g _)[j]! = _; rw [set_get hgsz, hkD]
  have hroomF : room MF + 1 = room MD := by
    rw [eMF, ← hEe]; unfold pushFrameN; show room (allocSlot MD _ _ _ _ _) + 1 = room MD
    rw [allocSlot_room XMD.inv hr]; omega
  have hgD : ¬ Used MD.heap MD.top.toNat g := hg ▸ fresh_not_used XMD.inv 0
  have hgf : g ≠ f := fun e => hgD (e ▸ hUD f hfU')
  have hgh : g ≠ h0 := fun e => hgD (e ▸ hUD h0 hhU')
  have hfh : f ≠ h0 := fun e => by rw [e] at hf'; rw [hf'] at hh'; cases hh'
  have hMFtop : MD.top.toNat ≤ MF.top.toNat := by
    rw [eMF, hE]; show MD.top.toNat ≤ (allocTop MD).toNat
    have := allocSlot_top_le XMD.inv (mkKind K_FRAME X_CASEWALK 1) MD.k
      (fb m1.heap (fb m1.heap m1.x)) (ref h0) m1.env
    rw [allocSlot_ok XMD.inv hr] at this; exact this
  have hDtop : M'.top.toNat = MD.top.toNat := by rw [eMD]; rfl
  have hhF : MF.heap[h0]! = ⟨codeKind C_CHAIN, 0, NONE, m1.env, 0⟩ := by
    rw [gF, ite_eq_right (Ne.symm hgh), gD, ite_eq_right (Ne.symm hfh), hh']
  have hgF : MF.heap[g]! = ⟨mkKind K_FRAME X_CASEWALK 1, ref f, fb m1.heap (fb m1.heap m1.x),
      ref h0, m1.env⟩ := by rw [gF, ite_eq_left rfl]
  have hca : ClauseAt tc m1 MF g h0 f (fb m1.heap (fb m1.heap m1.x)) m1.env clauses σ := by
    refine ⟨XMF, by rw [eMF], by rw [eMF, hE], hgF, ?_, hs1.scope.ext XMF, by rw [hhF], by rw [hhF],
      ⟨fun hu => hgD (XMD.used hu), ?_⟩, ⟨hhn.1, ?_⟩, hgh, ?_⟩
    · have := (fa_pair (fa_pair (hd.ext XMF htc)).2).2
      rw [hwcl MF XMF] at this; exact this
    · refine ⟨hg ▸ fresh_pos XMD.inv 0, ?_, by rw [hgF]; exact (NewKind.frame _ _).ne_zero⟩
      have := allocSlot_used XMD.inv hr (show kindByte (mkKind K_FRAME X_CASEWALK 1) ≠ 0 by
        rw [kindByte_frame _ _ (by decide)]; decide) MD.k (fb m1.heap (fb m1.heap m1.x)) (ref h0)
        m1.env g
      have h2 := (this.mpr (Or.inr hg)).2.1
      rw [eMF, hE]; rw [allocSlot_ok XMD.inv hr] at h2; exact h2
    · exact ⟨hhU'.1, by have := hhU'.2.1; omega, by
        rw [hhF, kindByte_codeKind _ (by decide)]; decide⟩
    · rw [(clausesFoot_same (hds1 MF XMF) clauses hclw).2]
      exact (List.nodup_append.mp hcw.1).2.1
  obtain ⟨n2, MW, hr2, hce⟩ := clause_walk (names := names) (src := src) IH hs1 clauses 1 MF h0
    (fb m1.heap (fb m1.heap m1.x)) (by have := hsizes.1; omega) (by omega) hca
  have hreach : ReachOff names src (1 + n2) M' MW := hreach1.trans hr2
  rcases hce.out with ⟨hst, hlt⟩ |
      ⟨ts, body, hres, hxW, hmW, hkW, hvW, htopW, hroomW, hagW, -, -,
      hth, hwT⟩ | ⟨err, hres, hroomE, hagE, hfixE, hsyn⟩
  · exact ⟨1 + n2, MW, hreach, ⟨hce.inv, hce.regs, hce.top_le, hce.noSyms, hce.plain,
      Or.inl ⟨hst, by rw [hcostF]; unfold expCost at hroom'; omega⟩⟩,
      fun _ _ h0 => absurd (hst.symm.trans h0) (by decide)⟩
  rotate_left
  · refine ⟨1 + n2, MW, hreach, ⟨hce.inv, hce.regs, hce.top_le, hce.noSyms, hce.plain,
      Or.inr (Or.inr ⟨err, ?_, ?_, hagE, hfixE, hsyn⟩)⟩, fun _ he _ => ?_⟩
    · rw [caseRef_main hne hdup, hkey, hres]
    · rw [hcostF]; unfold expCost at hroom'; omega
    · rw [caseRef_main hne hdup, hkey, hres] at he; cases he
  -- the end of the form
  have hfF : Used MF.heap MF.top.toNat f := by
    have := hUD f hfU'
    exact ⟨this.1, by have := this.2.1; omega,
      by rw [gF, ite_eq_right (Ne.symm hgf)]; exact this.2.2⟩
  have hfW : MW.heap[f]! = ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, M'.val, ref h0⟩ := by
    rw [hagW f hfF hfh (Ne.symm hgf), gF, ite_eq_right (Ne.symm hgf), gD, ite_eq_left rfl]
  have hagMW : ∀ j, Used M'.heap M'.top.toNat j → j ≠ h0 → j ≠ f →
      MW.heap[j]! = M'.heap[j]! := by
    intro j hj hjh hjf
    have hjD := hUD j hj
    have hjg : j ≠ g := fun e => hgD (e ▸ hjD)
    have hjF : Used MF.heap MF.top.toNat j :=
      ⟨hjD.1, by have := hjD.2.1; omega, by rw [gF, ite_eq_right hjg]; exact hjD.2.2⟩
    rw [hagW j hjF hjh hjg, gF, ite_eq_right hjg, gD, ite_eq_right hjf]
  have hcodeK : CodeSame M'.heap MW.heap (NewIn MC M') := fun j _ hj _ =>
    hagMW j hj.2 (fun e => hj.1 (e ▸ hhU)) (fun e => hj.1 (e ▸ hfU))
  have hdatK : DataSame M'.heap MW.heap tc := by
    refine dataSame_gen (L := h0) (g := f) (by rw [hh']; exact kindByte_codeKind _ (by decide))
      (by rw [hf']; exact kindByte_frame _ _ (by decide))
      (by rw [hf']; exact (by decide : mkKind K_FRAME X_CASE 0 ≠ mkKind K_FRAME X_SCOPE 0))
      fun j hj h1 h2 => ?_
    exact hagMW j ⟨hj.1, by have := hj.2.1; have := le_trans htc (le_trans hxC.top htop'); omega,
      hj.2.2⟩ h1 h2
  have hkc : Rep m1 tc MW σ M'.val e := by
    refine hcode.move (fun j hj => ?_) hcodeK (fun w s hs => ?_) hdatK
    · have hjf : j ≠ f := fun e => hj.1 (e ▸ hfU)
      have hjh : j ≠ h0 := fun e => hj.1 (e ▸ hhU)
      refine ⟨fun hu => hj.1 (hxC.used hu), ⟨hj.2.1, ?_, ?_⟩⟩
      · have := hj.2.2.1; have := htopW; have := hMFtop; omega
      · rw [hagMW j hj.2 hjh hjf]; exact hj.2.2.2
    · exact ((symLift hs htop').back hx').ext hxW le_rfl
  have hclW := (fa_pair (fa_pair (hd.ext hxW htc)).2).2
  obtain ⟨n3, m', hr3, hend, hfoot⟩ := case_final (names := names) (src := src) hs1 hxW hkW hvW
    hmW hfW hh61 hclW (by have := hsizes.1; omega) (by omega) hres hne hth hkc
    (c := 3 + expCost key + wcost clauses)
    (cost := expCost (.pair (.sym (kw "case")) (.pair key clauses)))
    (by omega) (by rw [hcostF]; unfold expCost; omega)
  refine ⟨1 + n2 + n3, m', hreach.trans hr3, ?_⟩
  rw [caseRef_main hne hdup, hkey, hres]
  refine ⟨hend, fun e' he' h0' => ?_⟩
  simp only [Except.ok.injEq] at he'
  subst he'
  obtain ⟨B, hB, hBe⟩ := hfoot h0'
  -- the parts in the start's arena
  rw [hwcl MW hxW, (clausesFoot_same (hds1 MW hxW) clauses hclw).1] at hB
  have hT := hwT
  rw [(clausesFoot_same (hds1 MF XMF) clauses hclw).2] at hT
  have hK : Within (codeFoot MW.heap M'.val e)
      (footList m1.heap (fa m1.heap (fb m1.heap m1.x)) key) := by
    rw [hcode.codeFoot_same hcodeK hdatK]; exact hlk
  have hkc0 := (Within.self (List.nodup_append.mp hndKC).1).append hcw hndKC
  have hkc1 := hkc0.perm (List.perm_append_comm_assoc _ _ _)
  have hn2 := hkc1.1
  have hW := (Within.of_sublist hB (List.nodup_append.mp hn2).1).append
    (hK.append hT (List.nodup_append.mp hn2).2.1) hn2
  show Within (codeFoot m'.heap m'.val _) (footList m1.heap m1.x _)
  rw [hBe]
  exact hW.mono fun j hj => hsubR.subset ((footList_parts_sublist m1.heap _ key clauses).subset
    (hkc1.2 j hj))

/-- An end from the machine with the source location `L` is an end from the machine before. -/
theorem xend_loc {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} {L : UInt64} (h : XEnd t0 tc { m with loc := L } M σ cost r) :
    XEnd t0 tc m M σ cost r :=
  ⟨h.inv, (show ExpRegs m { m with loc := L } from rfl).trans h.regs, h.top_le, h.noSyms, h.plain,
    h.out⟩

theorem expandCase_eq (m : Machine) (form : UInt64) :
    expandCase m form =
      if isPair m.heap (fb m.heap form) then
        if fb m.heap (fb m.heap form) == NILV then syntaxError m M_BADFORM KW_CASE
        else if caseDuplicate m.heap (fb m.heap (fb m.heap form)) then syntaxError m M_DUPDATUM 0
        else { pushFrameN (node m C_CHAIN 0 NONE m.env) X_CASE 0 form 0
                 (node m C_CHAIN 0 NONE m.env).val with
               x := fa (pushFrameN (node m C_CHAIN 0 NONE m.env) X_CASE 0 form 0
                 (node m C_CHAIN 0 NONE m.env).val).heap (fb m.heap form),
               mode := EXPAND }
      else syntaxError m M_BADFORM KW_CASE := by
  unfold expandCase; rfl

set_option maxHeartbeats 1000000 in
/-- The form `(case key . clauses)` from the machine `m1` that `expandStep` passes to
`expandCase`. -/
theorem case_run {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m1 : Machine}
    {key clauses : Datum} {σ : List Var} (IH : XBelow N)
    (hN : datumSize (.pair (.sym (kw "case")) (.pair key clauses)) = N)
    (hs1 : XStart t0 tc m1 (.pair (.sym (kw "case")) (.pair key clauses)) σ)
    (hd : DatumRep m1.heap tc m1.x (.pair (.sym (kw "case")) (.pair key clauses))) :
    ∃ n m', ReachOff names src n (expandCase m1 m1.x) m' ∧
      XEnd t0 tc m1 m' σ (expCost (.pair (.sym (kw "case")) (.pair key clauses)))
        (caseRef (.pair key clauses)) ∧
      ∀ e', caseRef (.pair key clauses) = .ok e' → m'.status = 0 →
        LitsIn m'.heap m'.val e'
          (FootIn m1.heap m1.x (.pair (.sym (kw "case")) (.pair key clauses))) := by
  have ht0 := hs1.t0_pos
  have hns := hs1.noSyms
  have htc := hs1.tc_le
  have hx1 : XExt m1 m1 := XExt.refl hs1.inv hs1.live
  have hcostF : expCost (.pair (.sym (kw "case")) (.pair key clauses)) =
      32 * (datumCost key + datumCost clauses + 3) := by
    simp only [expCost, datumCost]; ring
  have hlen := hs1.len
  simp only [datumSize] at hlen
  obtain ⟨_, hrw⟩ := fa_pair hd
  obtain ⟨hkw, hclw⟩ := fa_pair hrw
  have hp : isPair m1.heap (fb m1.heap m1.x) = true := by rw [isPair_datum hrw]; rfl
  rw [expandCase_eq, ite_eq_left hp]
  -- no clauses
  by_cases hne : clauses = .nil
  · have h1 : (fb m1.heap (fb m1.heap m1.x) == NILV) = true := by
      rw [beq_iff_eq]; exact hclw.eq_nil.mpr hne
    rw [ite_eq_left h1]
    have hr : caseRef (.pair key clauses) = .error (.badForm (kw "case")) := by
      unfold caseRef; dsimp only; rw [ite_eq_left (by simp [hne])]
    rw [hr]
    exact ⟨0, _, .refl _, XEnd.error ht0 hns hx1 _ _ (by decide) synErr_badForm
      (Nat.le_add_right _ _), fun _ he _ => by cases he⟩
  have h1 : ¬ ((fb m1.heap (fb m1.heap m1.x) == NILV) = true) := by
    rw [beq_iff_eq]; intro h; exact hne (hclw.eq_nil.mp h)
  rw [ite_eq_right h1]
  -- a datum twice
  have hdupE := caseDuplicate_eq hs1.syms htc hclw (by omega)
  rw [caseDupRef_eq] at hdupE
  by_cases hdup : Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf
      (Demos.Scheme.Semantics.caseData clauses)) = true
  · rw [hdupE, ite_eq_left hdup]
    have hr : caseRef (.pair key clauses) = .error .duplicateDatum := by
      unfold caseRef; dsimp only; rw [ite_eq_right (by simp [hne]), ite_eq_left hdup]
    rw [hr]
    exact ⟨0, _, .refl _, XEnd.error ht0 hns hx1 _ _ (by decide) rfl (Nat.le_add_right _ _),
      fun _ he _ => by cases he⟩
  have hdup' : Demos.Scheme.Semantics.hasDupAtom (Demos.Scheme.Semantics.atomsOf
      (Demos.Scheme.Semantics.caseData clauses)) = false := by simpa using hdup
  rw [hdupE, ite_eq_right hdup]
  -- the cell of the thunks and the frame `X_CASE`
  generalize hMA : node m1 C_CHAIN 0 NONE m1.env = MA
  by_cases hr1 : 0 < room m1
  swap
  · have hsA : Spent t0 m1 MA := hMA ▸ Spent.of_full hx1 ht0 hns (by omega) _ _ _ _ _
    exact ⟨0, _, .refl _, Spent.xendL ((hsA.pushFrameN _ _ _ _ _).upd _ _ _ _ _ _) (by omega)⟩
  have NA := node_ok hx1 hr1 C_CHAIN 0 NONE m1.env
    (FixedSlot.code (by decide) Anchored.zero Anchored.none hs1.scope.anchored)
  rw [hMA] at NA
  obtain ⟨h0, hh0⟩ : ∃ x, x = Fresh m1 0 := ⟨_, rfl⟩
  rw [← hh0] at NA
  by_cases hr2 : 0 < room MA
  swap
  · have hsB : Spent t0 m1 (pushFrameN MA X_CASE 0 m1.x 0 MA.val) := by
      unfold pushFrameN; exact (Spent.of_full NA.ext0 ht0 hns (by omega) _ _ _ _ _).upd _ _ _ _ _ _
    exact ⟨0, _, .refl _, Spent.xendL (hsB.upd _ _ _ _ _ _) (by have := NA.room; omega)⟩
  obtain ⟨f, hf⟩ : ∃ x, x = Fresh MA 0 := ⟨_, rfl⟩
  have hB := pushFrameN_ok NA.ext0.inv hr2 X_CASE 0 m1.x 0 MA.val
  rw [← hf, NA.val] at hB
  rw [NA.val]
  generalize hMBe : pushFrameN MA X_CASE 0 m1.x 0 (ref h0) = MB at hB
  obtain ⟨MC, eMC⟩ : ∃ M : Machine,
      M = { MB with x := fa MB.heap (fb m1.heap m1.x), mode := EXPAND } := ⟨_, rfl⟩
  rw [← eMC]
  have XB : XExt m1 MB := by
    rw [← hMBe]; unfold pushFrameN
    exact (NA.ext0.alloc hr2 (NewKind.frame X_CASE 0) MA.k m1.x 0 (ref h0)
      (FixedSlot.frame (by decide) (by rw [NA.shape.k]; exact NA.ext0.anchored hs1.k)
        (NA.ext0.anchored (hd.anchored.mono fun _ hj => hj.mono htc)) Anchored.zero
        NA.aref)).upd _ _ _ _ _ _
  have XC : XExt m1 MC := by rw [eMC]; exact XB.upd _ _ _ _ EXPAND _
  have hfsz : f < MA.heap.size := by rw [NA.ext0.inv.size, hf]; exact fresh_lt_cap NA.ext0.inv hr2
  have gC : ∀ j, MC.heap[j]! = if j = f then ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, 0, ref h0⟩
      else MA.heap[j]! := by
    intro j; rw [eMC, hB]; show (MA.heap.set! f _)[j]! = _
    rw [set_get hfsz, NA.shape.k]
  have hfA : ¬ Used MA.heap MA.top.toNat f := hf ▸ fresh_not_used NA.ext0.inv 0
  have hhA : Used MA.heap MA.top.toNat h0 := NA.code.2.2.1.2
  have hfh : f ≠ h0 := fun e => hfA (e ▸ hhA)
  have hfC : MC.heap[f]! = ⟨mkKind K_FRAME X_CASE 0, m1.k, m1.x, 0, ref h0⟩ := by
    rw [gC, ite_eq_left rfl]
  have hhC : MC.heap[h0]! = ⟨codeKind C_CHAIN, 0, NONE, m1.env, 0⟩ := by
    rw [gC, ite_eq_right (Ne.symm hfh), NA.slot]
  have hAtop : MA.top.toNat ≤ MC.top.toNat := by
    rw [eMC, hB]; show MA.top.toNat ≤ (allocTop MA).toNat
    have := allocSlot_top_le NA.ext0.inv (mkKind K_FRAME X_CASE 0) MA.k m1.x 0 (ref h0)
    rw [allocSlot_ok NA.ext0.inv hr2] at this; exact this
  have hfC' : NewIn m1 MC f := by
    refine ⟨fun hu => hfA (NA.ext0.used hu), hf ▸ fresh_pos NA.ext0.inv 0, ?_,
      by rw [hfC]; exact (NewKind.frame _ _).ne_zero⟩
    have := allocSlot_used NA.ext0.inv hr2 (show kindByte (mkKind K_FRAME X_CASE 0) ≠ 0 by
      rw [kindByte_frame _ _ (by decide)]; decide) MA.k m1.x 0 (ref h0) f
    have h2 := (this.mpr (Or.inr hf)).2.1
    rw [eMC, hB]; rw [allocSlot_ok NA.ext0.inv hr2] at h2; exact h2
  have hhC' : NewIn m1 MC h0 :=
    ⟨NA.code.2.2.1.1, hhA.1, by have := hhA.2.1; omega, by
      rw [hhC, kindByte_codeKind _ (by decide)]; decide⟩
  have hroomC : room m1 = room MC + 2 := by
    have r1 := NA.room
    have r2 : room MC + 1 = room MA := by
      rw [eMC, ← hMBe]; unfold pushFrameN; show room (allocSlot MA _ _ _ _ _) + 1 = room MA
      rw [allocSlot_room NA.ext0.inv hr2]; omega
    omega
  have hkC : MC.k = ref f := by rw [eMC, hB]
  -- the key
  have hmC : MC.mode = EXPAND := by rw [eMC]
  have hMCx : MC.x = fa m1.heap (fb m1.heap m1.x) := by
    have : MC.x = fa MB.heap (fb m1.heap m1.x) := by rw [eMC]
    rw [this]
    obtain ⟨i, n, ho, hk, _, _⟩ := hrw.pair_inv
    have hu : Used m1.heap m1.top.toNat i :=
      (ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
    rw [ho.1, fa_at _ ho.lt, fa_at _ ho.lt, XB.agree i hu]
  have hkey : DatumRep MC.heap tc MC.x key := by
    rw [hMCx]; exact hkw.ext XC htc
  have hfk : footList MC.heap MC.x key = footList m1.heap (fa m1.heap (fb m1.heap m1.x)) key := by
    rw [hMCx]; exact hkw.footList_ext XC htc
  have hsC : XStart t0 tc MC key σ := by
    refine XStart.sub hs1 XC (.dat hkey) (fun _ => hkey) ?_ (by omega)
      (fun h => absurd (hmC.symm.trans h) (by decide)) ?_
      (by rw [hkC]; exact anchored_used XC.inv hfC'.2)
    swap
    · rw [hfk]
      exact (footList_car_sublist m1.heap (fb m1.heap m1.x) key clauses).trans
        (footList_cdr_sublist m1.heap m1.x _ _)
    have : MC.env = m1.env := by
      rw [eMC, hB]; obtain ⟨H, T, V, F, Nf, he⟩ := NA.shape; rw [he]
    rw [this]; exact hs1.scope.ext XC
  have hksz : datumSize key < N := by rw [← hN]; simp only [datumSize]; omega
  obtain ⟨n1, M', hr1, he, hl⟩ := IH key hksz names src t0 tc MC σ _ hsC
    (modeResult_expand hmC key)
  rcases he.out with ⟨hst, hlt⟩ | ⟨e, hres, hst, hmode', hk', hroom', hag', hkinds', hcode'⟩ |
      ⟨err, hres, hroomE, hag', hfixE, hsyn⟩
  · exact ⟨n1, M', hr1, ⟨he.inv, XC.regs.trans he.regs, le_trans XC.top he.top_le, he.noSyms,
      XC.plain_trans he.plain, Or.inl ⟨hst, by rw [hcostF]; unfold expCost at hlt; omega⟩⟩,
      fun _ _ h0 => absurd (hst.symm.trans h0) (by decide)⟩
  · have hx' : XExt m1 M' := XC.trans ⟨he.inv, hst, he.top_le, hag', hkinds', he.regs⟩
    have hlk : Within (codeFoot M'.heap M'.val e)
        (footList m1.heap (fa m1.heap (fb m1.heap m1.x)) key) := by
      rw [← hfk]; exact hl e hres hst
    obtain ⟨n2, m'', hr2, hend, hlit⟩ := case_key (names := names) (src := src) IH hN hs1 hd hne
      hdup' XC hkC hfC hhC hfC' hhC' hroomC hres hmode' hk' hx' he.top_le hag' hroom' hcode' hlk
    exact ⟨n1 + n2, m'', hr1.trans hr2, hend, hlit⟩
  · refine ⟨n1, M', hr1, ⟨he.inv, XC.regs.trans he.regs, le_trans XC.top he.top_le, he.noSyms,
      XC.plain_trans he.plain, Or.inr (Or.inr ⟨err, ?_, ?_, fun i hi => ?_,
        XC.fixed_end he.top_le hag' hfixE, hsyn⟩)⟩,
      fun _ he' _ => ?_⟩
    · rw [caseRef_main hne hdup', hres]
    · rw [hcostF]; unfold expCost at hroomE; omega
    · rw [hag' i (XC.used hi), XC.agree i hi]
    · rw [caseRef_main hne hdup', hres] at he'; cases he'

end XCase

open XCase in
/-- The special form `case` (§4.2.1, §7.3): from every start in mode `EXPAND` of a datum
`(case . rest)` of size `N`, under the hypothesis of the induction for smaller data, the run reaches
the end that the reference's `expand` gives. -/
theorem formSpec_case : FormSpec (kw "case") := by
  intro N rest IH hsize names src t0 tc m σ r hmode hs hr
  rw [modeResult_expand hmode] at hr
  cases hr
  rw [expand_case]
  have hd : DatumRep m.heap tc m.x (.pair (.sym (kw "case")) rest) :=
    hs.datum (by rw [hmode]; decide)
  obtain ⟨Lc, hstep⟩ := expandStep_case hd
  have hreach0 : ReachOff names src 1 m (expandCase { m with loc := Lc } m.x) := by
    rw [← hstep, ← step_EXPAND names src hmode]
    exact ReachOff.one hs.live (by rw [hmode]; decide)
      (noGc_of hmode (by decide) (by decide) (by decide))
  have hx01 : XExt m { m with loc := Lc } :=
    ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, hs.live, le_rfl, fun _ _ => rfl,
      fun _ hi => absurd hi.2 hi.1, rfl⟩
  have hs1 : XStart t0 tc { m with loc := Lc } (.pair (.sym (kw "case")) rest) σ :=
    XStart.sub hs hx01 hs.data hs.datum hs.scope hs.len hs.depth (List.Sublist.refl _) hs.k
  suffices H : ∃ n m', ReachOff names src n (expandCase { m with loc := Lc } m.x) m' ∧
      XEnd t0 tc { m with loc := Lc } m' σ (expCost (.pair (.sym (kw "case")) rest))
        (caseRef rest) ∧
      ∀ e, caseRef rest = .ok e → m'.status = 0 →
        LitsIn m'.heap m'.val e (FootIn m.heap m.x (.pair (.sym (kw "case")) rest)) by
    obtain ⟨n, m', hr, he, hl⟩ := H
    exact ⟨1 + n, m', hreach0.trans hr, xend_loc he, hl⟩
  by_cases hrp : ∃ key clauses, rest = .pair key clauses
  · obtain ⟨key, clauses, rfl⟩ := hrp
    exact case_run IH hsize hs1 hd
  · have hnp : ¬ isPair m.heap (fb m.heap m.x) = true := by
      rw [isPair_datum (fa_pair hd).2]
      cases rest <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
    have hr : caseRef rest = .error (.badForm (kw "case")) := by
      cases rest with
      | pair a d => exact absurd ⟨a, d, rfl⟩ hrp
      | _ => rfl
    rw [expandCase_eq, ite_eq_right hnp, hr]
    exact ⟨0, _, .refl _, XEnd.error hs1.t0_pos hs1.noSyms (XExt.refl hs1.inv hs1.live) _ _
      (by decide) synErr_badForm (Nat.le_add_right _ _), fun _ he _ => by cases he⟩

end Demos.Scheme.Refinement
