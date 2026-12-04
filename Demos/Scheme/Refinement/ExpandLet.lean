module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The special forms `let` and `letrec` of part R2.  The machine walks the bindings under a frame
`X_BIND` above the form's frame `X_LET` or `X_LETREC` (`startBindings`, `bindNext`), against the
reference's `expandBindings`: the initializers of `let` in the outer scope, those of `letrec` in
the scope of the group's variables.  It then walks the body under a frame `X_LIST` in the scope of
the variables, and the form's frame checks for a duplicate variable and builds the code of
`letCore` or `letrecCore` (`retLet`, `retLetrec`).  `formSpec_let` and `formSpec_letrec` state the
two forms against `expand`.  The literals of the code are those of the initializers' and the body's
codes, which take disjoint slots of the representations of the bindings and of the body, two
disjoint parts of the form's representation. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw expand expandBindings expandBody letCore letrecCore firstDup isKeyword)

namespace XLet

/-! ## The reference -/

theorem kwCode_let : kwCode (kw "let") = KW_LET := by decide +kernel

theorem kwCode_letrec : kwCode (kw "letrec") = KW_LETREC := by decide +kernel

theorem isKeyword_let : isKeyword (kw "let") = true := by decide +kernel

theorem isKeyword_letrec : isKeyword (kw "letrec") = true := by decide +kernel

/-- The result of `let` or `letrec` from the results of its bindings and its body, with `core` the
code of the form: the first error, then a duplicate variable. -/
def letCase (rb : Except SyntaxError (List Sym × List Expr))
    (rbody : Except SyntaxError (List Expr × Expr))
    (core : List Sym → List Expr → List Expr → Expr → Expr) : Except SyntaxError Expr :=
  match rb, rbody with
  | .ok (vs, inits), .ok (cs, l) =>
    match firstDup vs with
    | some v => .error (.duplicate v)
    | none => .ok (core vs inits cs l)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- The comparisons that `expand` makes on a keyword before the case of `let`. -/
theorem kw_let_ne : (kw "let" == kw "quote") = false ∧ (kw "let" == kw "lambda") = false ∧
    (kw "let" == kw "if") = false ∧ (kw "let" == kw "set!") = false ∧
    (kw "let" == kw "begin") = false := by decide +kernel

/-- The comparisons that `expand` makes on a keyword before the case of `letrec`. -/
theorem kw_letrec_ne : (kw "letrec" == kw "quote") = false ∧ (kw "letrec" == kw "lambda") = false ∧
    (kw "letrec" == kw "if") = false ∧ (kw "letrec" == kw "set!") = false ∧
    (kw "letrec" == kw "begin") = false ∧ (kw "letrec" == kw "let") = false := by decide +kernel

theorem expand_let_sym (v : Sym) (more : Datum) :
    expand (.pair (.sym (kw "let")) (.pair (.sym v) more)) = .error (.unsupported (kw "let")) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := kw_let_ne
  rw [expand.eq_def]
  simp only [isKeyword_let, h1, h2, h3, h4, h5, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]

theorem expand_let_pair {b : Datum} (body : Datum) (hb : ∀ v, b ≠ .sym v) :
    expand (.pair (.sym (kw "let")) (.pair b body)) =
      letCase (expandBindings (kw "let") b) (expandBody (kw "let") body)
        (fun vs inits cs l => letCore (vs.map .id) inits cs l) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := kw_let_ne
  cases b with
  | sym v => exact absurd rfl (hb v)
  | _ =>
    rw [expand.eq_def]
    simp only [isKeyword_let, h1, h2, h3, h4, h5, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true]
    rcases expandBindings (kw "let") _ with e | ⟨vs, inits⟩ <;>
      rcases expandBody (kw "let") body with e' | ⟨cs, l⟩ <;> rfl

theorem expand_let_bad {rest : Datum} (h : ∀ a d, rest ≠ .pair a d) :
    expand (.pair (.sym (kw "let")) rest) = .error (.badForm (kw "let")) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := kw_let_ne
  cases rest with
  | pair a d => exact absurd rfl (h a d)
  | _ =>
    rw [expand.eq_def]
    simp only [isKeyword_let, h1, h2, h3, h4, h5, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true]

theorem expand_letrec_pair (b body : Datum) :
    expand (.pair (.sym (kw "letrec")) (.pair b body)) =
      letCase (expandBindings (kw "letrec") b) (expandBody (kw "letrec") body) letrecCore := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kw_letrec_ne
  rw [expand.eq_def]
  simp only [isKeyword_letrec, h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]
  rcases expandBindings (kw "letrec") b with e | ⟨vs, inits⟩ <;>
    rcases expandBody (kw "letrec") body with e' | ⟨cs, l⟩ <;> rfl

theorem expand_letrec_bad {rest : Datum} (h : ∀ a d, rest ≠ .pair a d) :
    expand (.pair (.sym (kw "letrec")) rest) = .error (.badForm (kw "letrec")) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kw_letrec_ne
  cases rest with
  | pair a d => exact absurd rfl (h a d)
  | _ =>
    rw [expand.eq_def]
    simp only [isKeyword_letrec, h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true]

/-! ## Bindings and bodies as data -/

/-- The variables of the bindings of the form `(v init)` before the first of another form. -/
def bindVars : Datum → List Sym
  | .pair (.pair (.sym v) (.pair _ .nil)) more => v :: bindVars more
  | _ => []

/-- The number of pairs of a list before its first object that is no pair. -/
def pairLen : Datum → Nat
  | .pair _ d => pairLen d + 1
  | _ => 0

theorem bindVars_cons (v : Sym) (a more : Datum) :
    bindVars (.pair (.pair (.sym v) (.pair a .nil)) more) = v :: bindVars more := rfl

theorem expandBindings_bad {k : Sym} {d : Datum} (h0 : d ≠ .nil)
    (h1 : ∀ v a more, d ≠ .pair (.pair (.sym v) (.pair a .nil)) more) :
    expandBindings k d = .error (.badForm k) := by
  unfold expandBindings; split
  · exact absurd rfl h0
  · exact absurd rfl (h1 _ _ _)
  · rfl

theorem bindVars_bad {d : Datum} (h1 : ∀ v a more, d ≠ .pair (.pair (.sym v) (.pair a .nil)) more) :
    bindVars d = [] := by
  unfold bindVars; split
  · exact absurd rfl (h1 _ _ _)
  · rfl

theorem bindings_kw {k v : Sym} {a more : Datum} (hv : isKeyword v = true) :
    expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) more) = .error (.keyword v) := by
  rw [expandBindings]; simp [hv]

theorem bindings_err {k v : Sym} {a more : Datum} {e : SyntaxError} (hv : isKeyword v = false)
    (h1 : expand a = .error e) :
    expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) more) = .error e := by
  rw [expandBindings]; simp [hv, h1]

theorem bindings_err2 {k v : Sym} {a more : Datum} {x : Expr} {e : SyntaxError}
    (hv : isKeyword v = false) (h1 : expand a = .ok x) (h2 : expandBindings k more = .error e) :
    expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) more) = .error e := by
  rw [expandBindings]; simp [hv, h1, h2]

theorem bindings_cons {k v : Sym} {a more : Datum} {x : Expr} {vs : List Sym} {xs : List Expr}
    (hv : isKeyword v = false) (h1 : expand a = .ok x) (h2 : expandBindings k more = .ok (vs, xs)) :
    expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) more) = .ok (v :: vs, x :: xs) := by
  rw [expandBindings]; simp [hv, h1, h2]

theorem expandBindings_ok {k : Sym} {bs : Datum} : ∀ {vs : List Sym} {es : List Expr},
    expandBindings k bs = .ok (vs, es) →
      vs = bindVars bs ∧ es.length = vs.length ∧ pairLen bs = vs.length := by
  induction bs with
  | nil =>
    intro vs es h
    simp only [expandBindings, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | pair x more _ ihm =>
    intro vs es h
    by_cases hg : ∃ v a, x = .pair (.sym v) (.pair a .nil)
    · obtain ⟨v, a, rfl⟩ := hg
      by_cases hv : isKeyword v = true
      · rw [bindings_kw hv] at h; cases h
      · have hv' : isKeyword v = false := by simpa using hv
        rcases h1 : expand a with e | x
        · rw [bindings_err hv' h1] at h; cases h
        rcases h2 : expandBindings k more with e | ⟨vs', xs⟩
        · rw [bindings_err2 hv' h1 h2] at h; cases h
        rw [bindings_cons hv' h1 h2] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2, e4⟩ := ihm h2
        exact ⟨by rw [e1]; rfl, by simp [e2], by simp [pairLen, e4]⟩
    · rw [expandBindings_bad (by simp) (fun v a more' e => hg ⟨v, a, by cases e; rfl⟩)] at h
      cases h
  | _ =>
    intro vs es h
    rw [expandBindings_bad (by simp) (by simp)] at h
    cases h

theorem expandBody_bad {k : Sym} {body : Datum} (h : ∀ a d, body ≠ .pair a d) :
    expandBody k body = .error (.badForm k) :=
  Demos.Scheme.Semantics.expandBody.eq_3 k body (fun e he => h e _ he) (fun e m he => h e m he)

theorem expandList_head_error {a d : Datum} {e : SyntaxError} (h1 : expand a = .error e) :
    expandList (.pair a d) = .error e := by
  rw [expandList.eq_2, h1]

theorem expandBody_atom {k : Sym} {a d : Datum} (h0 : d ≠ .nil) (hp : ∀ x y, d ≠ .pair x y) :
    (∀ e, expandList (.pair a d) = .error e → expandBody k (.pair a d) = .error e) ∧
    (∀ xs, expandList (.pair a d) = .ok (xs, false) → expandBody k (.pair a d) = .error (.badForm
        k)) ∧
    (∀ xs, expandList (.pair a d) = .ok (xs, true) →
      ∃ cs l, xs = cs ++ [l] ∧ expandBody k (.pair a d) = .ok (cs, l)) := by
  have hb := Demos.Scheme.Semantics.expandBody.eq_2 k a d h0
  rw [expandBody_bad hp] at hb
  have hl : expandList d = .ok ([], false) := by
    cases d with
    | nil => exact absurd rfl h0
    | pair x y => exact absurd rfl (hp x y)
    | _ => rfl
  refine ⟨fun e he => ?_, fun xs hx => ?_, fun xs hx => ?_⟩
  · rcases h1 : expand a with e' | x
    · rw [expandList_head_error h1] at he; cases he; rw [hb, h1]
    · rw [expandList_cons h1 hl] at he; cases he
  · rw [hb]; rcases h1 : expand a with e' | x
    · rw [expandList_head_error h1] at hx; cases hx
    · rfl
  · rcases h1 : expand a with e' | x
    · rw [expandList_head_error h1] at hx; cases hx
    · rw [expandList_cons h1 hl] at hx; cases hx

/-- A body that is a pair: `expandBody` from the walk of its expressions. -/
theorem expandBody_of_list {k : Sym} : ∀ {d a : Datum},
    (∀ e, expandList (.pair a d) = .error e → expandBody k (.pair a d) = .error e) ∧
    (∀ xs, expandList (.pair a d) = .ok (xs, false) → expandBody k (.pair a d) = .error (.badForm
        k)) ∧
    (∀ xs, expandList (.pair a d) = .ok (xs, true) →
      ∃ cs l, xs = cs ++ [l] ∧ expandBody k (.pair a d) = .ok (cs, l)) := by
  intro d
  induction d with
  | nil =>
    intro a
    have hb := Demos.Scheme.Semantics.expandBody.eq_1 k a
    refine ⟨fun e he => ?_, fun xs hx => ?_, fun xs hx => ?_⟩
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at he; cases he; rw [hb, h1]
      · rw [expandList_cons h1 rfl] at he; cases he
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at hx; cases hx
      · rw [expandList_cons h1 rfl] at hx; cases hx
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at hx; cases hx
      · rw [expandList_cons h1 rfl] at hx
        simp only [Except.ok.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        exact ⟨[], x, rfl, by rw [hb, h1]⟩
  | pair b r _ ihr =>
    intro a
    obtain ⟨i1, i2, i3⟩ := ihr (a := b)
    have hb := Demos.Scheme.Semantics.expandBody.eq_2 k a (.pair b r) (by simp)
    refine ⟨fun e he => ?_, fun xs hx => ?_, fun xs hx => ?_⟩
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at he; cases he; rw [hb, h1]
      · rcases h2 : expandList (.pair b r) with e' | ⟨ys, p⟩
        · rw [expandList_error h1 h2] at he; cases he; rw [hb, h1, i1 _ h2]
        · rw [expandList_cons h1 h2] at he; cases he
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at hx; cases hx
      · rcases h2 : expandList (.pair b r) with e' | ⟨ys, p⟩
        · rw [expandList_error h1 h2] at hx; cases hx
        · rw [expandList_cons h1 h2] at hx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          rw [hb, h1, i2 _ h2]
    · rcases h1 : expand a with e' | x
      · rw [expandList_head_error h1] at hx; cases hx
      · rcases h2 : expandList (.pair b r) with e' | ⟨ys, p⟩
        · rw [expandList_error h1 h2] at hx; cases hx
        · rw [expandList_cons h1 h2] at hx
          simp only [Except.ok.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          obtain ⟨cs, l, rfl, hc⟩ := i3 _ h2
          exact ⟨x :: cs, l, rfl, by rw [hb, h1, hc]⟩
  | _ => intro a; exact expandBody_atom (by simp) (by simp)

/-! ## Bindings in the arena -/

/-- Whether a datum has the form `(v init)` of a binding. -/
def isBinding : Datum → Bool
  | .pair (.sym _) (.pair _ .nil) => true
  | _ => false

/-- Whether a list's first element is a binding `(v init)`. -/
def isGood : Datum → Bool
  | .pair b _ => isBinding b
  | _ => false

theorem pair_words {h : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) :
    DatumRep h t (fa h w) a ∧ DatumRep h t (fb h w) d ∧ isPair h w = true := by
  refine ⟨?_, ?_, by rw [isPair_datum hd]; rfl⟩ <;>
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv
  · rw [ho.1, fa_at _ ho.lt]; exact ha
  · rw [ho.1, fb_at _ ho.lt]; exact hb

theorem bindingShape_eq {h : Array Slot} {t : Nat} {wb : UInt64} {db : Datum}
    (hd : DatumRep h t wb db) : bindingShape h wb = isBinding db := by
  unfold bindingShape
  cases db with
  | pair x y =>
    obtain ⟨hx, hy, hp⟩ := pair_words hd
    have e1 : isKind h (fa h wb) K_SYMBOL = (datumKind x == K_SYMBOL) := isKind_datum hx _
    have e2 : isPair h (fb h wb) = (datumKind y == K_PAIR) := isPair_datum hy
    rw [hp, e1, e2]
    cases y with
    | pair z u =>
      have hu := (pair_words hy).2.1.eq_nil
      by_cases e : u = .nil
      · subst e
        rw [hu.mpr rfl]
        cases x <;> simp [isBinding, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
      · have e3 : (fb h (fb h wb) == NILV) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h' => e (hu.mp h')
        rw [e3]
        cases x <;> cases u <;> simp_all [isBinding, datumKind, K_SYMBOL, K_PAIR, K_STRING,
            K_VECTOR]
    | _ => cases x <;> simp [isBinding, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
  | _ => simp [isPair_datum hd, isBinding, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

theorem goodHead_eq {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d) :
    (isPair h w && bindingShape h (fa h w)) = isGood d := by
  cases d with
  | pair b r =>
    obtain ⟨hb, -, hp⟩ := pair_words hd
    rw [hp, bindingShape_eq hb]; rfl
  | _ => simp [isPair_datum hd, isGood, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

theorem isGood_iff {d : Datum} :
    isGood d = true ↔ ∃ v a more, d = .pair (.pair (.sym v) (.pair a .nil)) more := by
  constructor
  · intro h
    match d, h with
    | .pair (.pair (.sym v) (.pair a .nil)) more, _ => exact ⟨v, a, more, rfl⟩
  · rintro ⟨v, a, more, rfl⟩; rfl

theorem good_words {h : Array Slot} {t : Nat} {w : UInt64} {v : Sym} {a more : Datum}
    (hd : DatumRep h t w (.pair (.pair (.sym v) (.pair a .nil)) more)) :
    SymObj h t (fa h (fa h w)) v ∧ DatumRep h t (fa h (fb h (fa h w))) a ∧
      DatumRep h t (fb h w) more := by
  obtain ⟨hb, hm, -⟩ := pair_words hd
  obtain ⟨hv, hr, -⟩ := pair_words hb
  exact ⟨hv.sym_inv, (pair_words hr).1, hm⟩

/-! ## Footprints -/

/-- A chain of expressions without literals has none. -/
theorem chainFoot_eq_nil (h : Array Slot) :
    ∀ (es : List Expr) (w : UInt64), (∀ e ∈ es, ∀ w, codeFoot h w e = []) → chainFoot h w es = []
  | [], w, _ => chainFoot_nil h w
  | e :: es, w, he => by
    rw [chainFoot_cons, he e (List.mem_cons_self ..), chainFoot_eq_nil h es _
      (fun e' h' => he e' (List.mem_cons_of_mem _ h')), List.append_nil]

/-- The fields of a pair of a datum after writes that keep the data. -/
theorem pair_same {h h' : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) (hs : DataSame h h' t) :
    fa h' w = fa h w ∧ fb h' w = fb h w := by
  obtain ⟨i, n, ho, hk, -, -⟩ := hd.pair_inv
  have hkb : kindByte (h[i]!).kind = K_PAIR := by rw [hk, kindByte_mkKind (by decide) (by decide)]
  have e := hs.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
  rw [ho.1, fa_at _ ho.lt, fa_at _ ho.lt, fb_at _ ho.lt, fb_at _ ho.lt, e]
  exact ⟨rfl, rfl⟩

/-- The footprint of a binding list: the initializer's and the rest's footprints in order. -/
theorem binding_foot (h : Array Slot) (w : UInt64) (v : Sym) (a more : Datum) :
    (footList h (fa h (fb h (fa h w))) a ++ footList h (fb h w) more).Sublist
      (footList h w (.pair (.pair (.sym v) (.pair a .nil)) more)) := by
  rw [footList_pair, footList_pair, footList_atom h _ (d := .sym v) rfl, footList_pair,
    footList_atom h _ (d := .nil) rfl, List.nil_append, List.append_nil]
  exact List.Sublist.cons _ (List.Sublist.append_right
    (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _)

theorem ofNat_succ {c : Nat} (hc : c + 1 < 2 ^ 64) : UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp only [show (1 : UInt64).toNat = 1 from rfl]; omega

theorem listLength_go {h : Array Slot} {t : Nat} : ∀ {d : Datum} {w : UInt64} (c F : Nat),
    DatumRep h t w d → pairLen d < F → c + pairLen d < 2 ^ 64 →
    (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => isPair h s.1)
      (fun s => (fb h s.1, s.2 + 1)) F (w, UInt64.ofNat c)).2 = UInt64.ofNat (c + pairLen d) := by
  intro d
  induction d with
  | pair a r _ ihr =>
    intro w c F hd hF hc
    obtain ⟨-, hr, hp⟩ := pair_words hd
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [pairLen] at hF hc ⊢
    rw [LeanExe.repeatWhile.go, ite_eq_left hp, ofNat_succ
        (by omega), ihr (c + 1) F hr (by omega) (by omega)]
    congr 1; omega
  | _ =>
    intro w c F hd hF hc
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [LeanExe.repeatWhile.go, ite_eq_right
        (by simp [isPair_datum hd, datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR])]
    rfl

theorem listLength_eq {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hl : pairLen d < 2 ^ 24) : listLength h w = UInt64.ofNat (pairLen d) := by
  unfold listLength LeanExe.repeatWhile
  have := listLength_go 0 16777216 hd (by omega) (by omega)
  rw [Nat.zero_add] at this
  exact this

theorem bindingPrefix_go {h : Array Slot} {t : Nat} : ∀ {d : Datum} {w : UInt64} (c F : Nat),
    DatumRep h t w d → (bindVars d).length < F → c + (bindVars d).length < 2 ^ 64 →
    (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => isPair h s.1 && bindingShape h (fa h s.1))
      (fun s => (fb h s.1, s.2 + 1)) F (w, UInt64.ofNat c)).2 =
      UInt64.ofNat (c + (bindVars d).length) := by
  intro d
  induction d with
  | pair b r _ ihr =>
    intro w c F hd hF hc
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [LeanExe.repeatWhile.go]
    by_cases hg : isGood (.pair b r) = true
    · obtain ⟨v, a, more, e⟩ := isGood_iff.mp hg
      cases e
      have hr := (pair_words hd).2.1
      simp only [bindVars_cons, List.length_cons] at hF hc ⊢
      rw [ite_eq_left (by rw [goodHead_eq hd]; exact hg), ofNat_succ (by omega),
        ihr (c + 1) F hr (by omega) (by omega)]
      congr 1; omega
    · have hb : bindVars (.pair b r) = [] :=
        bindVars_bad fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)
      rw [ite_eq_right (by rw [goodHead_eq hd]; exact hg), hb]; rfl
  | _ =>
    intro w c F hd hF hc
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [LeanExe.repeatWhile.go, ite_eq_right (by rw [goodHead_eq hd]; simp [isGood])]
    rfl

theorem bindingPrefix_eq {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hl : (bindVars d).length < 2 ^ 24) :
    bindingPrefix h w = UInt64.ofNat (bindVars d).length := by
  unfold bindingPrefix LeanExe.repeatWhile
  have := bindingPrefix_go 0 16777216 hd (by omega) (by omega)
  rw [Nat.zero_add] at this
  exact this

/-- The word of the variable of binding `i`, as `scopeWithBindings` and `firstDuplicate` read it. -/
def varWord (h : Array Slot) (l : UInt64) (i : Nat) : UInt64 :=
  fa h (fa h (LeanExe.repeatWhile.go (fun _ => true) (fun l => fb h l) i l))

theorem listAt_var (h : Array Slot) (l : UInt64) {i : Nat} (hi : i < 2 ^ 64) :
    fa h (listAt h l (UInt64.ofNat i)) = varWord h l i := by
  unfold listAt varWord LeanExe.repeatWhile
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]

theorem varWord_sym {h : Array Slot} {t : Nat} : ∀ (i : Nat) {w : UInt64} {d : Datum},
    DatumRep h t w d → (hi : i < (bindVars d).length) → SymObj h t (varWord h w i) (bindVars
        d)[i] := by
  intro i
  induction i with
  | zero =>
    intro w d hd hi
    have hg : isGood d = true := by
      cases d with
      | pair b r =>
        by_cases hg : isGood (.pair b r) = true
        · exact hg
        · rw [bindVars_bad fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)] at hi
          simp at hi
      | _ => simp [bindVars] at hi
    obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
    unfold varWord
    rw [LeanExe.repeatWhile.go]
    exact (good_words hd).1
  | succ i ih =>
    intro w d hd hi
    have hg : isGood d = true := by
      cases d with
      | pair b r =>
        by_cases hg : isGood (.pair b r) = true
        · exact hg
        · rw [bindVars_bad fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)] at hi
          simp at hi
      | _ => simp [bindVars] at hi
    obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
    simp only [bindVars_cons, List.length_cons, List.getElem_cons_succ] at hi ⊢
    unfold varWord
    rw [LeanExe.repeatWhile.go, ite_eq_left rfl]
    exact ih (good_words hd).2.2 (by omega)

/-! ## The duplicate check -/

theorem firstDup_none : ∀ {vs : List Sym}, firstDup vs = none →
    ∀ i j (hi : i < j) (hj : j < vs.length), vs[i] ≠ vs[j]
  | [], _, _, _, _, hj => absurd hj (by simp)
  | s :: rest, h, i, j, hi, hj => by
    simp only [firstDup] at h
    split at h
    · cases h
    · rename_i hc
      have hn : s ∉ rest := fun hm => hc (List.contains_iff_mem.mpr hm)
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.getElem_cons_succ]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact fun e => hn (e ▸ List.getElem_mem _)
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact firstDup_none h i j (by omega) (by simp at hj; omega)

theorem firstDup_some : ∀ {vs : List Sym} {v : Sym}, firstDup vs = some v →
    ∃ i, ∃ hi : i < vs.length, vs[i] = v ∧ (∃ j, ∃ hj : j < vs.length, i < j ∧ vs[j] = v) ∧
      ∀ i' j (hi' : i' < i) (hj : j < vs.length), i' < j → vs[j] ≠ vs[i']
  | [], _, h => by simp [firstDup] at h
  | s :: rest, v, h => by
    simp only [firstDup] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (List.contains_iff_mem.mp hc)
      exact ⟨0, by simp, rfl, ⟨j + 1, by simp; omega, by omega, by simp [e]⟩,
        fun i' _ hi' _ _ => absurd hi' (by omega)⟩
    · rename_i hc
      have hn : s ∉ rest := fun hm => hc (List.contains_iff_mem.mpr hm)
      obtain ⟨i, hi, e1, ⟨j, hj, hij, e2⟩, hmin⟩ := firstDup_some h
      refine ⟨i + 1,
          by simp; omega, by simpa using e1, ⟨j + 1, by simp; omega, by omega, by simpa using e2⟩,
        fun i' j' hi' hj' hij' => ?_⟩
      obtain ⟨j', rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
      simp only [List.getElem_cons_succ]
      cases i' with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact fun e => hn (e ▸ List.getElem_mem _)
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact hmin i' j' (by omega) (by simp at hj'; omega) (by omega)

/-- A search loop over the indices from `j0` below `n`: the first index whose test fails, or `n`. -/
theorem search_spec {n : Nat} (hn : n < 2 ^ 24) (C : UInt64 → Bool) {j0 : Nat} (hj0 : j0 ≤ n) :
    let r := LeanExe.repeatWhile (UInt64.ofNat n) (UInt64.ofNat j0)
      (fun j => j < UInt64.ofNat n && C j) (fun j => j + 1)
    j0 ≤ r.toNat ∧ r.toNat ≤ n ∧ (∀ k, j0 ≤ k → k < r.toNat → C (UInt64.ofNat k) = true) ∧
      (r.toNat < n → C r = false) := by
  have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  have hJ : (UInt64.ofNat j0).toNat = j0 := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  obtain ⟨hP, hc⟩ := LeanExe.Dialect.repeatWhile_induction_stop (fuel := UInt64.ofNat n)
    (init := UInt64.ofNat j0) (cond := fun j => j < UInt64.ofNat n && C j) (step := fun j => j + 1)
    (fun j : UInt64 => j0 ≤ j.toNat ∧ j.toNat ≤ n ∧
      ∀ k, j0 ≤ k → k < j.toNat → C (UInt64.ofNat k) = true)
    (fun j => n - j.toNat) ⟨by omega, by omega, fun k h1 h2 => absurd h2 (by omega)⟩
    (by rw [hN, hJ]; omega) (fun j ⟨h1, h2, h3⟩ hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : j.toNat < n := by rw [← hN]; exact hc.1
      have hs : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [hs]
      refine ⟨⟨by omega, by omega, fun k hk1 hk2 => ?_⟩, by omega⟩
      by_cases e : k = j.toNat
      · subst e; rw [UInt64.ofNat_toNat]; exact hc.2
      · exact h3 k hk1 (by omega))
  refine ⟨hP.1, hP.2.1, hP.2.2, fun hlt => ?_⟩
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
  rcases hc with hc | hc
  · exact absurd (show _ < UInt64.ofNat n from by rw [UInt64.lt_iff_toNat_lt, hN]; exact hlt) hc
  · exact hc

/-- `firstDuplicate` on the first `n` variables that `listAt` reads (`varWord`): `NONE` when no
variable occurs twice, and otherwise the variable of least index that occurs again. -/
theorem firstDuplicate_spec {h : Array Slot} {l : UInt64} {n : Nat} (hn : n < 2 ^ 24) :
    ((∀ i j, i < j → j < n → varWord h l j ≠ varWord h l i) →
      firstDuplicate h l (UInt64.ofNat n) = NONE) ∧
    (∀ i0, i0 < n → (∃ j, i0 < j ∧ j < n ∧ varWord h l j = varWord h l i0) →
      (∀ i j, i < i0 → i < j → j < n → varWord h l j ≠ varWord h l i) →
      firstDuplicate h l (UInt64.ofNat n) = varWord h l i0) := by
  have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  have hG : ∀ j : UInt64, j.toNat < 2 ^ 24 → fa h (listAt h l j) = varWord h l j.toNat := fun j hj
      => by
    rw [← listAt_var h l (by omega), UInt64.ofNat_toNat]
  -- the inner search from `i + 1`: whether a later variable equals variable `i`
  have hin : ∀ i : UInt64, i.toNat < n →
      (LeanExe.repeatWhile (UInt64.ofNat n) (i + 1)
        (fun j => j < UInt64.ofNat n && fa h (listAt h l j) != fa h (listAt h l i))
        (fun j => j + 1) < UInt64.ofNat n ↔
      ∃ j, i.toNat < j ∧ j < n ∧ varWord h l j = varWord h l i.toNat) := by
    intro i hi
    have hi1 : i + 1 = UInt64.ofNat (i.toNat + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega), Nat.mod_eq_of_lt (by omega)]
    rw [hi1]
    obtain ⟨r1, r2, r3, r4⟩ := search_spec hn
      (fun j => fa h (listAt h l j) != fa h (listAt h l i)) (j0 := i.toNat + 1) (by omega)
    generalize LeanExe.repeatWhile _ _ _ _ = r at r1 r2 r3 r4
    rw [hG i (by omega)] at r3 r4
    rw [UInt64.lt_iff_toNat_lt, hN]
    by_cases hr : r.toNat < n
    · have e := r4 hr
      rw [hG r (by omega)] at e
      simp only [bne_eq_false_iff_eq] at e
      exact ⟨fun _ => ⟨r.toNat, by omega, hr, e⟩, fun _ => hr⟩
    · refine ⟨fun h' => absurd h' hr, fun ⟨j, hj1, hj2, e⟩ => ?_⟩
      have := r3 j (by omega) (by omega)
      rw [hG _ (by rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega), e] at this
      simp at this
  -- the outer search: the first variable with a later equal one
  obtain ⟨o1, o2, o3, o4⟩ := search_spec hn (fun i => !(LeanExe.repeatWhile (UInt64.ofNat n) (i + 1)
      (fun j => j < UInt64.ofNat n && fa h (listAt h l j) != fa h (listAt h l i))
      (fun j => j + 1) < UInt64.ofNat n)) (j0 := 0) (Nat.zero_le _)
  have hfd : firstDuplicate h l (UInt64.ofNat n) =
      let i := LeanExe.repeatWhile (UInt64.ofNat n) (UInt64.ofNat 0) (fun i => i < UInt64.ofNat n &&
        !(LeanExe.repeatWhile (UInt64.ofNat n) (i + 1)
          (fun j => j < UInt64.ofNat n && fa h (listAt h l j) != fa h (listAt h l i))
          (fun j => j + 1) < UInt64.ofNat n)) fun i => i + 1
      if i < UInt64.ofNat n then fa h (listAt h l i) else NONE := rfl
  rw [hfd]
  generalize LeanExe.repeatWhile _ _ _ _ = r at o1 o2 o3 o4 ⊢
  refine ⟨fun hnd => ?_, fun i0 hi0 hdup hmin => ?_⟩
  · by_cases hr : r.toNat < n
    · have e := o4 hr
      simp only [Bool.not_eq_false', decide_eq_true_eq] at e
      obtain ⟨j, hj1, hj2, e'⟩ := (hin r hr).mp e
      exact absurd e' (hnd _ _ hj1 hj2)
    · simp only []
      rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hN]; exact hr)]
  · have hr : r.toNat = i0 := by
      rcases Nat.lt_trichotomy r.toNat i0 with h1 | h1 | h1
      · have e := o4 (by omega)
        simp only [Bool.not_eq_false', decide_eq_true_eq] at e
        obtain ⟨j, hj1, hj2, e'⟩ := (hin r (by omega)).mp e
        exact absurd e' (hmin _ _ h1 hj1 hj2)
      · exact h1
      · have e := o3 i0 (Nat.zero_le _) h1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at e
        have hi0' : (UInt64.ofNat i0).toNat = i0 :=
          UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
        exact absurd ((hin _ (by omega)).mpr (by rw [hi0']; exact hdup)) e
    simp only []
    rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hN]; omega), hG r (by omega), hr]

/-! ## Steps of the machine -/

theorem XExt.loc {m M : Machine} (hx : XExt m M) (l : UInt64) : XExt m { M with loc := l } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

/-- The first step of a special form: the form's location, then `expandForm` with the keyword's
code. -/
theorem expandStep_form {m : Machine} {t : Nat} {s : Sym} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym s) rest)) (hkw : isKeyword s = true) :
    ∃ m1 : Machine, expandStep m = expandForm m1 (kwCode s) m.x ∧ m1 = { m with loc := m1.loc } :=
        by
  obtain ⟨hs, -, hp⟩ := pair_words hd
  have hsym : SymObj m.heap t (fa m.heap m.x) s := hs.sym_inv
  have hk : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hfk : isKind m.heap (fa m.heap m.x) K_SYMBOL = true := by rw [isKind_datum hs]; rfl
  have hne : (keywordOf m.heap (fa m.heap m.x) != 0) = true := by
    rw [hsym.keywordOf]; simp [kwCode_keyword hkw]
  unfold expandStep
  simp only [hp, ite_true]
  split
  · simp only [hk, Bool.false_eq_true, ite_false, hsym.keywordOf]
    exact ⟨_, rfl, rfl⟩
  · simp only [hk, Bool.false_eq_true, ite_false, hsym.keywordOf]
    exact ⟨_, rfl, rfl⟩

theorem expandForm_let (m : Machine) (form : UInt64) : expandForm m KW_LET form = expandLet m
    form := by
  unfold expandForm; simp [KW_LET, KW_QUOTE, KW_LAMBDA, KW_IF, KW_SET, KW_BEGIN]

theorem expandForm_letrec (m : Machine) (form : UInt64) :
    expandForm m KW_LETREC form = expandLetrec m form := by
  unfold expandForm; simp [KW_LET, KW_LETREC, KW_QUOTE, KW_LAMBDA, KW_IF, KW_SET, KW_BEGIN]

/-! ## The walk of the bindings -/

/-- The walk of the bindings at the expansion of the initializer `a` before the bindings `r` at
`wrest`: the frame `X_BIND` at slot `f` with the owner's frame `K` below it and the keyword's code
in its count, and the current cell `c`, both allocated since the owner's start.  The
representations of `a` and `r` share no slot. -/
structure BindAt (tc : Nat) (m0 W : Machine) (f c : Nat) (K wrest kwc : UInt64) (a r : Datum)
    (σ : List Var) : Prop where
  ext : XExt m0 W
  mode : W.mode = EXPAND
  x : DatumRep W.heap tc W.x a
  rest : DatumRep W.heap tc wrest r
  scope : ScopeRep W.heap W.top.toNat W.env σ
  k : W.k = ref f
  frame : W.heap[f]! = ⟨mkKind K_FRAME X_BIND kwc, K, wrest, ref c, W.env⟩
  cell : (W.heap[c]!).kind = codeKind C_CHAIN
  cellb : (W.heap[c]!).b = NONE
  f_new : NewIn m0 W f
  c_new : NewIn m0 W c
  fc : f ≠ c
  tree : (footList W.heap W.x a ++ footList W.heap wrest r).Nodup

/-- The end of the walk of the bindings: out of space, the first error, or `LISTDONE` returned to
the owner's frame `K` with the chain of the initializers' codes from the cell `c`, every other slot
in use at the walk's start unchanged but the frame `f`, and the literals of the chain on disjoint
slots of the representations of the initializer `a` and the bindings `rest` at `wrest`.  At every
end but out of space the walk has allocated at most `cost` slots, less eight for each of the `nb`
bindings, and every slot allocated since the owner's start is fixed. -/
structure BEnd (t0 tc : Nat) (m0 W W' : Machine) (f c : Nat) (K wrest : UInt64) (a rest : Datum)
    (σ : List Var) (cost nb : Nat) (r : Except SyntaxError (List Sym × List Expr)) : Prop where
  inv : Inv W'
  regs : ExpRegs m0 W'
  top_le : m0.top.toNat ≤ W'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < W'.top.toNat → kindByte (W'.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m0 W'
  out : (W'.status = S_SPACE ∧ room W + 8 * nb < cost) ∨
    (∃ vs es, r = .ok (vs, es) ∧ XExt m0 W' ∧ W'.mode = EXPANDED ∧ W'.k = K ∧
      W'.val = LISTDONE ∧ W.top.toNat ≤ W'.top.toNat ∧ room W + 8 * es.length ≤ room W' + cost ∧
      (∀ i, Used W.heap W.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W.heap[i]!) ∧
      ChainRep W'.heap m0.top.toNat (NewIn m0 W') (ExpConst W'.heap tc) σ (ref c) es ∧
      (chainFoot W'.heap (ref c) es).Nodup ∧
      ∀ j ∈ chainFoot W'.heap (ref c) es, j ∈ footList W.heap W.x a ++ footList W.heap wrest rest) ∨
    (∃ err, r = .error err ∧ room W + 8 * nb ≤ room W' + cost ∧
      (∀ i, Used m0.heap m0.top.toNat i → W'.heap[i]! = m0.heap[i]!) ∧
      (∀ i, NewIn m0 W' i → SlotFixed W'.heap W'.top.toNat i) ∧ SynEnd W' err)

theorem bindNext_eq {M : Machine} {f c : Nat} {K wrest envw kwc : UInt64} (hk : M.k = ref f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME X_BIND kwc, K, wrest, ref c, envw⟩) (hfc : f ≠ c)
    (hf61 : f < 2 ^ 61) (hc61 : c < 2 ^ 61) (hcsz : c < M.heap.size) (hkwc : kwc < 4294967296) :
    bindNext M =
      if wrest == NILV then { cellSet M c with k := K, val := LISTDONE, mode := EXPANDED }
      else if isPair (cellSet M c).heap wrest &&
          bindingShape (cellSet M c).heap (fa (cellSet M c).heap wrest) then
        if keywordOf (cellSet M c).heap (fa (cellSet M c).heap (fa (cellSet M c).heap wrest)) != 0
        then syntaxError (cellSet M c) M_KEYWORD
          (keywordOf (cellSet M c).heap (fa (cellSet M c).heap (fa (cellSet M c).heap wrest)))
        else
          let m := node (cellSet M c) C_CHAIN 0 NONE 0
          let next := m.val
          let m := setB m (ref c) next
          let m := setC (setB m (ref f) (fb m.heap wrest)) (ref f) next
          { m with x := fa m.heap (fb m.heap (fa (cellSet M c).heap wrest)),
                   env := fd m.heap (ref f), mode := EXPAND }
      else syntaxError (cellSet M c) M_BADFORM kwc := by
  have hrd : ∀ S : Slot, (M.heap.set! c S)[f]! = M.heap[f]! := fun S => by
    rw [set_get hcsz, ite_eq_right hfc]
  have hkw : countOf (mkKind K_FRAME X_BIND kwc) = kwc := countOf_frame _ _ (by decide) hkwc
  unfold bindNext cellSet
  simp only [hk, fc_at _ hf61, hf, setA_eq _ hc61, fb_at _ hf61, hrd, popFrame, expanded,
    fa_at _ hf61, slotAt_ref _ hf61, hkw]

/-- `bindNext` before a further binding `(v a)` with a variable that is no keyword, with a slot for
its cell, the next allocation. -/
theorem bindNext_pair {m0 W1 : Machine} {tc f c : Nat} {K wrest envw kwc : UInt64} {v : Sym}
    {a r : Datum} (hx : XExt m0 W1) (hk : W1.k = ref f)
    (hf : W1.heap[f]! = ⟨mkKind K_FRAME X_BIND kwc, K, wrest, ref c, envw⟩) (hkwc : kwc < 65536)
    (hc : (W1.heap[c]!).kind = codeKind C_CHAIN) (hfc : f ≠ c) (hfn : NewIn m0 W1 f)
    (hcn : NewIn m0 W1 c) (htc : tc ≤ W1.top.toNat)
    (hrest : DatumRep (cellSet W1 c).heap tc wrest (.pair (.pair (.sym v) (.pair a .nil)) r))
    (hv : isKeyword v = false) (hsp : 0 < room W1) (hval : Anchored W1.heap W1.top.toNat W1.val) :
    ∃ W2, bindNext W1 = W2 ∧ XExt m0 W2 ∧ W1.top.toNat ≤ W2.top.toNat ∧
      room W2 = room W1 - 1 ∧ NewIn m0 W2 (Fresh W1 0) ∧
      W2.mode = EXPAND ∧ W2.k = ref f ∧ W2.env = envw ∧
      W2.heap[f]! = ⟨mkKind K_FRAME X_BIND kwc, K, fb (cellSet W1 c).heap wrest, ref (Fresh W1 0),
        envw⟩ ∧
      W2.heap[c]! = ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0), (W1.heap[c]!).c, (W1.heap[c]!).d⟩ ∧
      W2.heap[Fresh W1 0]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ ∧
      (∀ i, i ≠ f → i ≠ c → i ≠ Fresh W1 0 → W2.heap[i]! = W1.heap[i]!) ∧
      DatumRep W2.heap tc W2.x a ∧ DatumRep W2.heap tc (fb (cellSet W1 c).heap wrest) r ∧
      W2.x = fa (cellSet W1 c).heap (fb (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest)) := by
  have hm := hx.inv
  have htl := hm.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; omega
  have hc61 : c < 2 ^ 61 := by have := hcn.2.2.1; omega
  have hcsz : c < W1.heap.size := lt_size_of_kind hcn.2.2.2
  have hfsz : f < W1.heap.size := lt_size_of_kind hfn.2.2.2
  have hTn : ¬ Used W1.heap W1.top.toNat (Fresh W1 0) := fresh_not_used hm 0
  have hfT : f ≠ Fresh W1 0 := fun e => hTn (e ▸ hfn.2)
  have hcT : c ≠ Fresh W1 0 := fun e => hTn (e ▸ hcn.2)
  have hkw : kwc < 4294967296 := by
    have : kwc.toNat < 65536 := hkwc; show kwc.toNat < 4294967296; omega
  obtain ⟨hbw, hrw, hpw⟩ := pair_words hrest
  have hgood : (isPair (cellSet W1 c).heap wrest &&
      bindingShape (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest)) = true := by
    rw [goodHead_eq hrest]; rfl
  obtain ⟨hvs, haw, -⟩ := good_words hrest
  have hkwv : (keywordOf (cellSet W1 c).heap (fa (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest))
      != 0) = false := by
    rw [hvs.keywordOf]; simp [(kwCode_eq_zero v).mpr hv]
  have hne : (wrest == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact absurd (hrest.eq_nil.mp h) (by simp)
  -- the machines of the steps
  obtain ⟨M1, hM1⟩ : ∃ M, M = cellSet W1 c := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = node M1 C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = setB M2 (ref c) M2.val := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = setB M3 (ref f) (fb M3.heap wrest) := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = setC M4 (ref f) M2.val := ⟨_, rfl⟩
  have hL : bindNext W1 =
      { M5 with x := fa M5.heap (fb M5.heap (fa M1.heap wrest)), env := fd M5.heap (ref f),
                mode := EXPAND } := by
    rw [bindNext_eq hk hf hfc hf61 hc61 hcsz hkw, hne, hgood, hkwv]
    subst hM5 hM4 hM3 hM2 hM1; rfl
  -- the cell's code
  have X1 : XExt m0 M1 := hM1 ▸ hx.cellSet hcn (by rw [hc]; exact NewKind.code _) hval
  have hM1h : M1.heap = W1.heap.set! c ⟨(W1.heap[c]!).kind, W1.val, (W1.heap[c]!).b,
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ := by rw [hM1]; rfl
  have hM1t : M1.top = W1.top := by rw [hM1]; rfl
  have hroom1 : room M1 = room W1 := by rw [hM1]; rfl
  have hF1 : Fresh M1 0 = Fresh W1 0 := by
    rw [hM1]; exact fresh_set hm (not_free_of_kind hm hcn.2.2.2) _ 0
  have hg1 : ∀ i, M1.heap[i]! = if i = c then ⟨codeKind C_CHAIN, W1.val, (W1.heap[c]!).b,
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ else W1.heap[i]! := fun i => by
    rw [hM1h, set_get hcsz, hc]
  -- the next cell
  have hsp1 : 0 < room M1 := by rw [hroom1]; exact hsp
  have X2 : XExt m0 M2 := by
    rw [hM2]; exact X1.alloc hsp1 (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
  have hg2 : ∀ i, M2.heap[i]! = if i = Fresh W1 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
      else M1.heap[i]! := fun i => by
    rw [hM2, ← hF1]; exact allocSlot_get X1.inv hsp1 _ _ _ _ _ i
  have hM2v : M2.val = ref (Fresh W1 0) := by
    rw [hM2, ← hF1]; exact allocSlot_val X1.inv hsp1 _ _ _ _ _
  have hM2t : W1.top.toNat ≤ M2.top.toNat := by
    rw [hM2, ← hM1t]; exact allocSlot_top_le X1.inv _ _ _ _ _
  have hroom2 : room M2 = room W1 - 1 := by
    rw [hM2, ← hroom1]; exact allocSlot_room X1.inv hsp1 _ _ _ _ _
  have hsz2 : M2.heap.size = W1.heap.size := by
    rw [X2.inv.size, hx.inv.size, hM2]; unfold node; rw [allocSlot_cap X1.inv, hM1]; rfl
  have hT2 : NewIn m0 M2 (Fresh W1 0) := by
    refine ⟨fun hu => hTn (hx.used hu), ?_⟩
    rw [hM2, ← hF1]
    exact (allocSlot_used X1.inv hsp1 (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have hc2 : M2.heap[c]! = ⟨codeKind C_CHAIN, W1.val, (W1.heap[c]!).b, (W1.heap[c]!).c,
      (W1.heap[c]!).d⟩ := by rw [hg2, ite_eq_right hcT, hg1, ite_eq_left rfl]
  have hf2 : M2.heap[f]! = W1.heap[f]! := by
    rw [hg2, ite_eq_right hfT, hg1, ite_eq_right hfc]
  -- the link of the cell to the next
  have hcn2 : NewIn m0 M2 c := hcn.mono hM2t (by rw [hc2, hc])
  have hM3e : M3 = { M2 with heap := M2.heap.set! c ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0),
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ } := by
    rw [hM3, setB_eq _ hc61, hc2, hM2v]
  have X3 : XExt m0 M3 := by
    rw [hM3e]
    exact X2.write hcn2 _ (NewKind.code _)
      (FixedSlot.setB ((X2.fixed c hcn2).of_eq hc2) (anchored_used X2.inv hT2.2))
  have hcsz2 : c < M2.heap.size := by rw [hsz2]; exact hcsz
  have hg3 : ∀ i, M3.heap[i]! = if i = c then ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0),
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ else M2.heap[i]! := fun i => by
    rw [hM3e]; exact set_get hcsz2 _ i
  have hM3t : M3.top = M2.top := by rw [hM3e]
  have hroom3 : room M3 = room M2 := by rw [hM3e]; rfl
  have hsz3 : M3.heap.size = W1.heap.size := by rw [hM3e]; simp [hsz2]
  -- the rest of the bindings in the frame
  have hag3 : ∀ i, i ≠ f → i ≠ c → i ≠ Fresh W1 0 → M3.heap[i]! = W1.heap[i]! := fun i h1 h2 h3 =>
      by
    rw [hg3, ite_eq_right h2, hg2, ite_eq_right h3, hg1, ite_eq_right h2]
  -- the data below `tc` keep their slots through the steps
  have hdata : ∀ (H : Array Slot), (∀ i, i ≠ f → i ≠ c → i ≠ Fresh W1 0 → H[i]! = W1.heap[i]!) →
      DataSame (cellSet W1 c).heap H tc := by
    intro H hH i hi hk'
    have hic : i ≠ c := by
      intro e
      rw [e] at hk'
      have : kindByte ((cellSet W1 c).heap[c]!).kind = K_CODE := by
        rw [cellSet_heap hcsz, ite_eq_left rfl, hc]; exact kindByte_codeKind _ (by decide)
      rw [this] at hk'
      rcases hk' with ⟨h1, _⟩ | h2
      · exact h1 rfl
      · have := congrArg kindByte h2
        rw [cellSet_heap hcsz, ite_eq_left rfl, hc, kindByte_codeKind _ (by decide),
          kindByte_frame _ _ (by decide)] at this
        exact absurd this (by decide)
    have hif : i ≠ f := by
      intro e
      rw [e, cellSet_heap hcsz, ite_eq_right hfc, hf] at hk'
      rcases hk' with ⟨_, h2⟩ | h2
      · exact h2 (kindByte_frame _ _ (by decide))
      · have := congrArg subOf h2
        rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
        exact absurd this (by decide)
    have hiT : i ≠ Fresh W1 0 := by
      intro e
      apply hTn
      have h1 := hi.1; have h2 := hi.2.1; have h3 := hi.2.2
      rw [e, cellSet_heap hcsz, ite_eq_right (fun e' => hcT e'.symm)] at h3
      exact ⟨e ▸ h1, by omega, h3⟩
    rw [hH i hif hic hiT, cellSet_heap hcsz, ite_eq_right hic]
  have hds3 := hdata M3.heap hag3
  have hfb : fb M3.heap wrest = fb (cellSet W1 c).heap wrest := by
    obtain ⟨j, nj, hoj, hkj, -, -⟩ := hrest.pair_inv
    have hu : Used (cellSet W1 c).heap tc j := hoj.used (by
      rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)
    rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt,
      hds3 j hu (Or.inl ⟨by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide,
        by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide⟩)]
  have hf3 : M3.heap[f]! = W1.heap[f]! := by rw [hg3, ite_eq_right hfc, hf2]
  have hfn3 : NewIn m0 M3 f := hfn.mono (by rw [hM3t]; exact hM2t) (by rw [hf3])
  have hfsz3 : f < M3.heap.size := by rw [hsz3]; exact hfsz
  have hM4e : M4 = { M3 with heap := M3.heap.set! f ⟨mkKind K_FRAME X_BIND kwc, K,
      fb (cellSet W1 c).heap wrest, ref c, envw⟩ } := by
    rw [hM4, hfb, setB_eq _ hf61, hf3, hf]
  have X4 : XExt m0 M4 := by
    rw [hM4e]
    exact X3.write hfn3 _ (NewKind.frame _ _)
      (FixedSlot.setB ((X3.fixed f hfn3).of_eq (hf3.trans hf))
        ((hrw.same hds3).anchored.mono fun j hj => hj.mono (by rw [hM3t]; omega)))
  have hg4 : ∀ i, M4.heap[i]! = if i = f then ⟨mkKind K_FRAME X_BIND kwc, K,
      fb (cellSet W1 c).heap wrest, ref c, envw⟩ else M3.heap[i]! := fun i => by
    rw [hM4e]; exact set_get hfsz3 _ i
  have hM4t : M4.top = M2.top := by rw [hM4e, hM3t]
  have hroom4 : room M4 = room M2 := by rw [hM4e]; exact hroom3
  have hsz4 : M4.heap.size = W1.heap.size := by rw [hM4e]; simp [hsz3]
  -- the next cell in the frame
  have hf4 : M4.heap[f]! = ⟨mkKind K_FRAME X_BIND kwc, K, fb (cellSet W1 c).heap wrest, ref c,
      envw⟩ := by rw [hg4, ite_eq_left rfl]
  have hfn4 : NewIn m0 M4 f := hfn3.mono (by rw [hM4t, hM3t]) (by rw [hf4, hf3, hf])
  have hfsz4 : f < M4.heap.size := by rw [hsz4]; exact hfsz
  have hM5e : M5 = { M4 with heap := M4.heap.set! f ⟨mkKind K_FRAME X_BIND kwc, K,
      fb (cellSet W1 c).heap wrest, ref (Fresh W1 0), envw⟩ } := by
    rw [hM5, setC_eq _ hf61, hf4, hM2v]
  have hTU4 : Used M4.heap M4.top.toNat (Fresh W1 0) :=
    ⟨hT2.2.1, by rw [hM4t]; exact hT2.2.2.1, by
      rw [hg4, ite_eq_right (Ne.symm hfT), hg3, ite_eq_right (Ne.symm hcT)]; exact hT2.2.2.2⟩
  have X5 : XExt m0 M5 := by
    rw [hM5e]
    exact X4.write hfn4 _ (NewKind.frame _ _)
      (FixedSlot.setC ((X4.fixed f hfn4).of_eq hf4) (anchored_used X4.inv hTU4))
  have hg5 : ∀ i, M5.heap[i]! = if i = f then ⟨mkKind K_FRAME X_BIND kwc, K,
      fb (cellSet W1 c).heap wrest, ref (Fresh W1 0), envw⟩ else M4.heap[i]! := fun i => by
    rw [hM5e]; exact set_get hfsz4 _ i
  have hM5t : M5.top = M2.top := by rw [hM5e, hM4t]
  have hroom5 : room M5 = room M2 := by rw [hM5e]; exact hroom4
  -- the heap after the step
  have hgW : ∀ i, M5.heap[i]! = if i = f then ⟨mkKind K_FRAME X_BIND kwc, K,
      fb (cellSet W1 c).heap wrest, ref (Fresh W1 0), envw⟩ else if i = c then
      ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0), (W1.heap[c]!).c, (W1.heap[c]!).d⟩
      else if i = Fresh W1 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ else W1.heap[i]! := fun i => by
    rw [hg5]
    by_cases e1 : i = f
    · rw [ite_eq_left e1, ite_eq_left e1]
    · rw [ite_eq_right e1, ite_eq_right e1, hg4, ite_eq_right e1, hg3]
      by_cases e2 : i = c
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2, hg2]
        by_cases e3 : i = Fresh W1 0
        · rw [ite_eq_left e3, ite_eq_left e3]
        · rw [ite_eq_right e3, ite_eq_right e3, hg1, ite_eq_right e2]
  have hag5 : ∀ i, i ≠ f → i ≠ c → i ≠ Fresh W1 0 → M5.heap[i]! = W1.heap[i]! :=
    fun i e1 e2 e3 => by rw [hgW, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  have hds5 := hdata M5.heap hag5
  have hx5 : fa M5.heap (fb M5.heap (fa M1.heap wrest)) =
      fa (cellSet W1 c).heap (fb (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest)) := by
    have hM1c : M1 = cellSet W1 c := hM1
    rw [hM1c]
    obtain ⟨j, nj, hoj, hkj, hbj, -⟩ := hrest.pair_inv
    obtain ⟨jb, nb, hob, hkb, -, hrb⟩ := hbj.pair_inv
    obtain ⟨jr, nr, hor, hkr, -, -⟩ := hrb.pair_inv
    have hdat : ∀ {i : Nat} {n : UInt64}, ((cellSet W1 c).heap[i]!).kind = mkKind K_PAIR 0 n →
        Used (cellSet W1 c).heap tc i → M5.heap[i]! = (cellSet W1 c).heap[i]! := fun hk hu =>
      hds5 _ hu (Or.inl ⟨by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide,
        by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide⟩)
    have e1 := hdat hkb (hob.used (by rw [hkb, kindByte_mkKind (by decide) (by decide)]; decide))
    have e2 := hdat hkr (hor.used (by rw [hkr, kindByte_mkKind (by decide) (by decide)]; decide))
    rw [hoj.1, fa_at _ hoj.lt, hob.1, fb_at _ hob.lt, fb_at _ hob.lt, e1, hor.1, fa_at _ hor.lt,
      fa_at _ hor.lt, e2]
  refine ⟨_, hL, X5.upd _ _ M5.val M5.nargs EXPAND M5.k, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hx5⟩
  · show W1.top.toNat ≤ M5.top.toNat
    rw [hM5t]; exact hM2t
  · show room M5 = _
    rw [hroom5, hroom2]
  · refine hT2.mono (by rw [hM5t]) ?_
    show kindByte (M5.heap[Fresh W1 0]!).kind = _
    rw [hgW, ite_eq_right (Ne.symm hfT), ite_eq_right (Ne.symm hcT), ite_eq_left rfl, hg2,
      ite_eq_left rfl]
  · show M5.k = ref f
    rw [hM5e, hM4e, hM3e, hM2]; unfold node; rw [allocSlot_ok X1.inv hsp1, hM1]; exact hk
  · show fd M5.heap (ref f) = _
    rw [fd_at _ hf61, hgW, ite_eq_left rfl]
  · show M5.heap[f]! = _
    rw [hgW, ite_eq_left rfl]
  · show M5.heap[c]! = _
    rw [hgW, ite_eq_right (Ne.symm hfc), ite_eq_left rfl]
  · show M5.heap[Fresh W1 0]! = _
    rw [hgW, ite_eq_right (Ne.symm hfT), ite_eq_right (Ne.symm hcT), ite_eq_left rfl]
  · exact hag5
  · show DatumRep M5.heap tc (fa M5.heap (fb M5.heap (fa M1.heap wrest))) a
    rw [hx5]; exact haw.same hds5
  · exact hrw.same hds5

theorem expandReturn_bind {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_BIND) : expandReturn M = bindNext M := by
  have hx : (X_BIND == X_ARGS || X_BIND == X_LAMBDA || X_BIND == X_BEGIN || X_BIND == X_LET ||
      X_BIND == X_LETREC) = false := by decide
  unfold expandReturn
  simp only [hk, slotAt_ref _ hf61, hs, hsub, hx, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    beq_self_eq_true, show (X_BIND == X_LIST) = false from rfl]

theorem datumSize_le_cost : ∀ d : Datum, datumSize d ≤ datumCost d
  | .pair a d => by
    have := datumSize_le_cost a; have := datumSize_le_cost d
    simp only [datumSize, datumCost]; omega
  | .vec e => by have := datumSize_le_cost e; simp only [datumSize, datumCost]; omega
  | .nil | .bool _ | .int _ | .char _ | .str _ | .sym _ => by simp [datumSize, datumCost]

theorem bindVars_five : ∀ d : Datum, 5 * (bindVars d).length ≤ datumSize d
  | .pair (.pair (.sym v) (.pair a .nil)) more => by
    have := bindVars_five more
    have := datumSize_pos a
    simp only [bindVars_cons, List.length_cons, datumSize]; omega
  | d => by
    by_cases hg : isGood d = true
    · obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
      have := bindVars_five more
      have := datumSize_pos a
      simp only [bindVars_cons, List.length_cons, datumSize]; omega
    · rw [bindVars_bad fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)]; simp

theorem bindVars_lt : ∀ d : Datum, (bindVars d).length < datumSize d
  | .pair (.pair (.sym v) (.pair a .nil)) more => by
    have := bindVars_lt more
    simp only [bindVars_cons, List.length_cons, datumSize]; omega
  | d => by
    by_cases hg : isGood d = true
    · obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
      have := bindVars_lt more
      simp only [bindVars_cons, List.length_cons, datumSize]; omega
    · rw [bindVars_bad fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)]
      exact datumSize_pos d

/-- The recursion of the walk of the bindings: the statement for the bindings after `rest`'s
first. -/
def BindSpec (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc N : Nat) (m0 : Machine) (k : Sym)
    (rest : Datum) : Prop :=
  ∀ (v : Sym) (a : Datum) (W : Machine) (f c : Nat) (K wrest : UInt64) (σ : List Var),
    isKeyword v = false → datumSize (.pair a rest) < N →
    σ.length + datumSize a + datumSize rest < 2 ^ 24 + (bindVars rest).length →
    BindAt tc m0 W f c K wrest (kwCode k) a rest σ →
    ∃ n W', ReachOff names src n W W' ∧
      BEnd t0 tc m0 W W' f c K wrest a rest σ (32 * (datumCost a + datumCost rest))
        ((bindVars rest).length + 1)
        (expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) rest))

theorem bend_error {t0 tc : Nat} {m0 W M : Machine} {f c : Nat} {K wrest : UInt64} {a rest : Datum}
    {σ : List Var}
    {cost nb : Nat} {r : Except SyntaxError (List Sym × List Expr)} {err : SyntaxError} (ht0 : 1 ≤
        t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err) (hr : r = .error err)
    (hroom : room W + 8 * nb ≤ room M + cost) :
    BEnd t0 tc m0 W (syntaxError M entry detail) f c K wrest a rest σ cost nb r := by
  obtain ⟨v, st, md, e, hend⟩ := syntaxError_end hx.live entry detail hne he
  rw [e] at hend ⊢
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms ht0 hns i h1 h2, hx.plain,
    Or.inr (Or.inr ⟨err, hr, hroom, hx.agree, hx.fixed, hend⟩)⟩

/-- One binding of the walk: the expansion of its initializer, then `bindNext`. -/
theorem bind_one {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} {k : Sym} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0)
    {v : Sym} {rest a : Datum} {W : Machine} {f c : Nat} {K wrest : UInt64} {σ : List Var}
    (hv : isKeyword v = false) (hN : datumSize (.pair a rest) < N)
    (hlen : σ.length + datumSize a + datumSize rest < 2 ^ 24 + (bindVars rest).length)
    (hw : BindAt tc m0 W f c K wrest (kwCode k) a rest σ)
    (hrec : ∀ b r, rest = .pair b r → BindSpec names src t0 tc N m0 k r) :
    ∃ n W', ReachOff names src n W W' ∧
      BEnd t0 tc m0 W W' f c K wrest a rest σ (32 * (datumCost a + datumCost rest))
        ((bindVars rest).length + 1)
        (expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) rest)) := by
  have hx := hw.ext
  have hW := hx.inv
  have ht0 := hs0.t0_pos
  have htc := hs0.tc_le
  have hdc := datumCost_pos rest
  have hxt := hx.top
  have hbl := bindVars_lt rest
  have hb5 := bindVars_five rest
  have hscr := datumSize_le_cost rest
  have hkwc : kwCode k < 65536 := kwCode_lt k
  have hstart : XStart t0 tc W a σ := hs0.subNodup hx (.dat hw.x) (fun _ => hw.x) hw.scope
    (by omega) (fun h => absurd (hw.mode.symm.trans h) (by decide))
    (hw.tree.sublist (List.sublist_append_left _ _))
    (by rw [hw.k]; exact anchored_used hW hw.f_new.2)
  obtain ⟨n1, W1, hr1, he1, hlit1⟩ := IH a (by simp only [datumSize] at hN; omega) names src t0 tc
    W σ _ hstart (modeResult_expand hw.mode a)
  have htle := he1.top_le
  rcases he1.out with ⟨hst, hlt⟩ | ⟨e, hea, hst, hmode, hk1, hroom1, hag1, hkinds1, hcode⟩ |
      ⟨err, hea, hroomE, hag1, hfix, hsyn⟩
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      hx.plain_trans he1.plain, Or.inl ⟨hst, ?_⟩⟩
    unfold expCost at hlt; omega
  rotate_left
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      hx.plain_trans he1.plain,
      Or.inr (Or.inr ⟨err, bindings_err hv hea, ?_, fun i hi => ?_,
        hx.fixed_end he1.top_le hag1 hfix, hsyn⟩)⟩
    · unfold expCost at hroomE; omega
    · rw [hag1 i (hx.used hi), hx.agree i hi]
  -- the code of `a` returns to the frame `X_BIND`
  have hL1 := hlit1 e hea hst
  have hx1W : XExt W W1 := ⟨he1.inv, hst, he1.top_le, hag1, hkinds1, he1.regs⟩
  have hx1 : XExt m0 W1 := hx.trans hx1W
  have hW1 := he1.inv
  have hfW := hw.f_new.2
  have hcW := hw.c_new.2
  have hWt := hW.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfW.2.1; omega
  have hc61 : c < 2 ^ 61 := by have := hcW.2.1; omega
  have hk1' : W1.k = ref f := by rw [hk1, hw.k]
  have hf1 : W1.heap[f]! = ⟨mkKind K_FRAME X_BIND (kwCode k), K, wrest, ref c, W.env⟩ := by
    rw [hag1 f hfW]; exact hw.frame
  have hc1 : W1.heap[c]! = W.heap[c]! := hag1 c hcW
  have hfn1 : NewIn m0 W1 f := hw.f_new.mono htle (by rw [hag1 f hfW])
  have hcn1 : NewIn m0 W1 c := hw.c_new.mono htle (by rw [hc1])
  have hcsz : c < W1.heap.size := lt_size_of_kind hcn1.2.2.2
  have hstep : step names src W1 = bindNext W1 :=
    (step_EXPANDED names src hmode).trans (expandReturn_bind hk1' hf61 hf1 (subOf_frame _ _))
  have hng1 : NoGc W1 := ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩
  have hreach1 : ReachOff names src (n1 + 1) W (bindNext W1) :=
    hr1.trans (by rw [← hstep]; exact ReachOff.one hst (by rw [hmode]; decide) hng1)
  -- the cell and the frame are no data
  have hcode_c : kindByte (W1.heap[c]!).kind = K_CODE := by
    rw [hc1, hw.cell]; exact kindByte_codeKind _ (by decide)
  have hframe_f : (W1.heap[f]!).kind = mkKind K_FRAME X_BIND (kwCode k) := by rw [hf1]
  have hdata : ∀ {H : Array Slot} {i : Nat}, H[c]! = W1.heap[c]! → H[f]! = W1.heap[f]! →
      ((kindByte (H[i]!).kind ≠ K_CODE ∧ kindByte (H[i]!).kind ≠ K_FRAME) ∨
        (H[i]!).kind = mkKind K_FRAME X_SCOPE 0) → i ≠ c ∧ i ≠ f := by
    intro H i ec ef hk
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; rw [ec] at hk
      rcases hk with ⟨h1, _⟩ | h2
      · exact h1 hcode_c
      · rw [h2] at hcode_c; exact absurd hcode_c (by decide)
    · subst e; rw [ef, hframe_f] at hk
      rcases hk with ⟨_, h2⟩ | h2
      · exact h2 (kindByte_frame _ _ (by decide))
      · have := congrArg subOf h2
        rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
        exact absurd this (by decide)
  have hdsc : DataSame W.heap (cellSet W1 c).heap tc := fun i hi hk => by
    have hcf := hdata (H := W.heap) (i := i) hc1.symm (by rw [hag1 f hfW]) hk
    rw [cellSet_heap hcsz, ite_eq_right hcf.1, hag1 i (hi.mono (by omega))]
  have hrest1 : DatumRep (cellSet W1 c).heap tc wrest rest := hw.rest.same hdsc
  -- the code of `a` in a later arena
  have hnew : ∀ i, NewIn W W1 i → i ≠ c ∧ i ≠ f := fun i hi =>
    ⟨fun e => hi.1 (e ▸ hcW), fun e => hi.1 (e ▸ hfW)⟩
  have hsame' : ∀ W' : Machine,
      (∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W1.heap[i]!) →
      CodeSame W1.heap W'.heap (NewIn W W1) ∧ DataSame W1.heap W'.heap tc := fun W' hag' =>
    ⟨fun i _ hi _ => hag' i hi.2 (hnew i hi).1 (hnew i hi).2, fun i hi hk => by
      have hcf := hdata (H := W1.heap) (i := i) rfl rfl hk
      exact hag' i (hi.mono (by omega)) hcf.1 hcf.2⟩
  have hcode' : ∀ W' : Machine, XExt m0 W' →
      (∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W1.heap[i]!) →
      W1.top.toNat ≤ W'.top.toNat →
      CodeRep W'.heap m0.top.toNat (NewIn m0 W') (ExpConst W'.heap tc) σ W1.val e := by
    intro W' hx' hag' hle
    refine hcode.move (fun i hi => ?_) (hsame' W' hag').1
      (fun w s hs => (((hs.keep (Keep.refl (fun _ => none) _ _) htle).back hx1W).back hx).ext hx'
        le_rfl) (hsame' W' hag').2
    refine ⟨fun hu => hi.1 (hx.used hu), hi.2.1, by have := hi.2.2.1; omega, ?_⟩
    rw [hag' i hi.2 (hnew i hi).1 (hnew i hi).2]; exact hi.2.2.2
  have hfoot' : ∀ W' : Machine,
      (∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W1.heap[i]!) →
      codeFoot W'.heap W1.val e = codeFoot W1.heap W1.val e := fun W' hag' =>
    hcode.codeFoot_same (hsame' W' hag').1 (hsame' W' hag').2
  have hv1 : Anchored W1.heap W1.top.toNat W1.val := hcode.anchored fun i hi => hi.2
  have hcx : XExt m0 (cellSet W1 c) :=
    hx1.cellSet hcn1 (by rw [hc1, hw.cell]; exact NewKind.code _) hv1
  have hS : (cellSet W1 c).heap[c]! = ⟨(W.heap[c]!).kind, W1.val, NONE, (W.heap[c]!).c,
      (W.heap[c]!).d⟩ := by rw [cellSet_heap hcsz, ite_eq_left rfl, hc1, hw.cellb]
  have hS' : ∀ i, i ≠ c → (cellSet W1 c).heap[i]! = W1.heap[i]! := fun i hi => by
    rw [cellSet_heap hcsz, ite_eq_right hi]
  have hc24 : c < 2 ^ 24 := by have := hcW.2.1; omega
  have hbeq := bindNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz
    (by have : (kwCode k).toNat < 65536 := hkwc; show (kwCode k).toNat < 4294967296; omega)
  -- an error of `bindNext` after the cell's code
  have herr : ∀ (entry detail : UInt64) (err : SyntaxError),
      bindNext W1 = syntaxError (cellSet W1 c) entry detail → S_SYNTAX + entry ≠ 0 →
      SynErr (cellSet W1 c).heap (cellSet W1 c).top.toNat (S_SYNTAX + entry) detail err →
      expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) rest) = .error err →
      ∃ n W', ReachOff names src n W W' ∧ BEnd t0 tc m0 W W' f c K wrest a rest σ
        (32 * (datumCost a + datumCost rest)) ((bindVars rest).length + 1)
        (expandBindings k (.pair (.pair (.sym v) (.pair a .nil)) rest)) :=
    fun entry detail err hb hne hse hres =>
      ⟨n1 + 1, _, hb ▸ hreach1, bend_error ht0 hs0.noSyms hcx entry detail hne hse hres
        (show room W + _ ≤ room W1 + _ by unfold expCost at hroom1; omega)⟩
  by_cases hnil : rest = .nil
  · subst hnil
    have hw0 : wrest = NILV := hw.rest.eq_nil.mpr rfl
    have hln : bindNext W1 = { cellSet W1 c with k := K, val := LISTDONE, mode := EXPANDED } := by
      rw [hbeq, hw0]; rfl
    rw [hln] at hreach1
    have X' : XExt m0 { cellSet W1 c with k := K, val := LISTDONE, mode := EXPANDED } :=
      hcx.upd _ _ _ _ _ _
    have hcnX : NewIn m0 { cellSet W1 c with k := K, val := LISTDONE, mode := EXPANDED } c :=
      hcn1.mono le_rfl (by
        show kindByte ((cellSet W1 c).heap[c]!).kind = _
        rw [hS, hc1])
    have hcf : chainFoot (cellSet W1 c).heap (ref c) [e] = codeFoot W1.heap W1.val e := by
      rw [chainFoot_cons, fa_at _ hc61, hS, chainFoot, List.append_nil]
      exact hfoot' _ (fun i _ hic _ => hS' i hic)
    refine ⟨n1 + 1, _, hreach1, X'.inv, X'.regs, X'.top, X'.noSyms ht0 hs0.noSyms, X'.plain,
      Or.inr (Or.inl ⟨[v], [e], bindings_cons hv hea rfl, X', rfl, rfl, rfl, htle, ?_, ?_, ?_, ?_,
        ?_⟩)⟩
    rotate_left 3
    · show (chainFoot (cellSet W1 c).heap (ref c) [e]).Nodup
      rw [hcf]; exact hL1.1
    · show ∀ j ∈ chainFoot (cellSet W1 c).heap (ref c) [e], j ∈ footList W.heap W.x a ++ _
      rw [hcf]; exact fun j hj => List.mem_append_left _ (hL1.2 j hj)
    · show room W + 8 * 1 ≤ room (cellSet W1 c) + _
      have : room (cellSet W1 c) = room W1 := rfl
      unfold expCost at hroom1; simp only [datumCost]; omega
    · intro i hi hic _
      show (cellSet W1 c).heap[i]! = _
      rw [hS' i hic, hag1 i hi]
    · refine .cons ⟨rfl, hcW.1, hcnX, hc24, 0, by
          show ((cellSet W1 c).heap[c]!).kind = mkKind K_CODE C_CHAIN 0; rw [hS]; exact hw.cell⟩
        ?_ (by show ChainRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).b _; rw [hS]; exact .nil)
      show CodeRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).a _
      rw [hS]
      exact hcode' _ X' (fun i _ hic _ => hS' i hic) le_rfl
  have hne : (wrest == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hnil (hw.rest.eq_nil.mp h)
  by_cases hg : isGood rest = true
  · obtain ⟨v', b, r, rfl⟩ := isGood_iff.mp hg
    have hgood : (isPair (cellSet W1 c).heap wrest &&
        bindingShape (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest)) = true := by
      rw [goodHead_eq hrest1]; rfl
    obtain ⟨hvs, -, -⟩ := good_words hrest1
    by_cases hv' : isKeyword v' = true
    · have hkn : (keywordOf (cellSet W1 c).heap (fa (cellSet W1 c).heap (fa (cellSet W1 c).heap
        wrest))
          != 0) = true := by
        rw [hvs.keywordOf]; simp [kwCode_keyword hv']
      refine herr M_KEYWORD (kwCode v') (.keyword v') ?_ (by decide) ⟨rfl, rfl⟩
        (bindings_err2 hv hea (bindings_kw hv'))
      rw [hbeq, hne, hgood, hkn, hvs.keywordOf]; rfl
    have hv'' : isKeyword v' = false := by simpa using hv'
    have hkwv : (keywordOf (cellSet W1 c).heap (fa (cellSet W1 c).heap (fa (cellSet W1 c).heap
        wrest))
        != 0) = false := by
      rw [hvs.keywordOf]; simp [(kwCode_eq_zero v').mpr hv'']
    by_cases hsp : 0 < room W1
    · obtain ⟨W2, hln, hx2, htop2, hroom2, hT2, hmode2, hk2, henv2, hf2, hc2, hT2h, hoth2, hx2x,
          hr2, hW2x⟩ := bindNext_pair hx1 hk1' hf1 hkwc (by rw [hc1]; exact hw.cell) hw.fc hfn1 hcn1
          (by omega) hrest1 hv'' hsp hv1
      rw [hln] at hreach1
      have hTn : ¬ Used W1.heap W1.top.toNat (Fresh W1 0) := fresh_not_used hW1 0
      have hagW : ∀ i, Used W.heap W.top.toNat i → i ≠ c → i ≠ f → W2.heap[i]! = W.heap[i]! :=
        fun i hi hic hif => by
          rw [hoth2 i hif hic (fun e => hTn (e ▸ hx1W.used hi)), hag1 i hi]
      have hds : ∀ t, t ≤ W.top.toNat → DataSame W.heap W2.heap t := fun t ht i hi hk => by
        have hcf := hdata (H := W.heap) (i := i) hc1.symm (by rw [hag1 f hfW]) hk
        exact hagW i (hi.mono ht) hcf.1 hcf.2
      have hsc2 : ScopeRep W2.heap W2.top.toNat W2.env σ := by
        rw [henv2]
        exact (hw.scope.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _) (by omega)
      have hfT : f ≠ Fresh W1 0 := fun e => hTn (e ▸ hfn1.2)
      have hcT : c ≠ Fresh W1 0 := fun e => hTn (e ▸ hcn1.2)
      -- the footprints of the next initializer and of the bindings after it
      obtain ⟨-, hbW, hrW⟩ := good_words hw.rest
      have hdsW2 : DataSame W.heap W2.heap tc := hds tc (by omega)
      have hpw := pair_same hw.rest hdsc
      obtain ⟨hbind, -, -⟩ := pair_words hw.rest
      have hpb := pair_same hbind hdsc
      obtain ⟨-, hbn, -⟩ := pair_words hbind
      have hpn := pair_same hbn hdsc
      have hx2w : W2.x = fa W.heap (fb W.heap (fa W.heap wrest)) := by
        rw [hW2x, hpw.1, hpb.2, hpn.1]
      have hsub2 : (footList W2.heap W2.x b ++
          footList W2.heap (fb (cellSet W1 c).heap wrest) r).Sublist
          (footList W.heap wrest (.pair (.pair (.sym v') (.pair b .nil)) r)) := by
        rw [hx2w, hpw.2, hbW.footList_same hdsW2, hrW.footList_same hdsW2]
        exact binding_foot _ _ _ _ _
      have hw2 : BindAt tc m0 W2 f (Fresh W1 0) K (fb (cellSet W1 c).heap wrest) (kwCode k) b r σ :=
        ⟨hx2, hmode2, hx2x, hr2, hsc2, hk2, by rw [hf2, henv2], by rw [hT2h], by rw [hT2h],
          hfn1.mono htop2 (by rw [hf2, hf1]), hT2, hfT,
          hw.tree.sublist (hsub2.trans (List.sublist_append_right _ _))⟩
      have hszs : datumSize (.pair (.pair (.sym v') (.pair b .nil)) r) = datumSize b + datumSize r
          + 5 := by
        simp only [datumSize]; omega
      have hbvs : (bindVars (.pair (.pair (.sym v') (.pair b .nil)) r)).length =
          (bindVars r).length + 1 := by rw [bindVars_cons]; rfl
      obtain ⟨n2, W', hr2', hwe⟩ := hrec _ r rfl v' b W2 f (Fresh W1 0) K _ σ hv''
        (by simp only [datumSize] at hN ⊢; omega) (by omega) hw2
      have hdcs : datumCost (.pair (.pair (.sym v') (.pair b .nil)) r) =
          datumCost b + datumCost r + 5 := by simp only [datumCost]; omega
      refine ⟨n1 + 1 + n2, W', hreach1.trans hr2', hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms,
        hwe.plain, ?_⟩
      rcases hwe.out with ⟨hst', hlt'⟩ |
          ⟨vs, es, hres, hx', hm', hk', hv', htop', hroom', hun', hch', hfN', hfS'⟩ |
          ⟨err, hres, hroomE, hag', hfix', hsyn'⟩
      · refine Or.inl ⟨hst', ?_⟩
        rw [hroom2] at hlt'; unfold expCost at hroom1; rw [hdcs]; omega
      · have hU2 : ∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f →
            Used W2.heap W2.top.toNat i ∧ i ≠ Fresh W1 0 := fun i hi hic hif => by
          have hiT : i ≠ Fresh W1 0 := fun e => hTn (e ▸ hi)
          refine ⟨⟨hi.1, by have := hi.2.1; omega, ?_⟩, hiT⟩
          rw [hoth2 i hif hic hiT]; exact hi.2.2
        have hun1 : ∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f →
            W'.heap[i]! = W1.heap[i]! := fun i hi hic hif => by
          obtain ⟨hu2, hiT⟩ := hU2 i hi hic hif
          rw [hun' i hu2 hiT hif, hoth2 i hif hic hiT]
        have hcU2 : Used W2.heap W2.top.toNat c :=
          ⟨hcn1.2.1, by have := hcn1.2.2.1; omega, by
            rw [hc2]; exact (NewKind.code C_CHAIN).ne_zero⟩
        have hWc : W'.heap[c]! = W2.heap[c]! := hun' c hcU2 hcT (Ne.symm hw.fc)
        have hcf : chainFoot W'.heap (ref c) (e :: es) =
            codeFoot W1.heap W1.val e ++ chainFoot W'.heap (ref (Fresh W1 0)) es := by
          rw [chainFoot_cons, fa_at _ hc61, fb_at _ hc61, hWc, hc2]
          show codeFoot W'.heap W1.val e ++ _ = _
          rw [hfoot' W' hun1]
        have s2 : ∀ j ∈ chainFoot W'.heap (ref (Fresh W1 0)) es,
            j ∈ footList W.heap wrest (.pair (.pair (.sym v') (.pair b .nil)) r) :=
          fun j hj => hsub2.subset (hfS' j hj)
        refine Or.inr (Or.inl ⟨v :: vs, e :: es, bindings_cons hv hea hres, hx', hm', hk', hv',
          by omega, ?_, fun i hi hic hif => by rw [hun1 i (hx1W.used hi) hic hif, hag1 i hi], ?_,
          by rw [hcf]; exact nodup_append_of_parts hL1.1 hfN' hL1.2 s2 hw.tree, fun j hj => ?_⟩)
        · rw [hroom2] at hroom'; unfold expCost at hroom1; rw [hdcs]; simp only [List.length_cons]
          omega
        · have hcn' : NewIn m0 W' c :=
            hcn1.mono (by omega) (by rw [hWc, hc2, hc1, hw.cell])
          refine .cons ⟨rfl, hcW.1, hcn', hc24, 0, by rw [hWc, hc2]; rfl⟩ ?_
            (by rw [hWc, hc2]; exact hch')
          rw [hWc, hc2]
          exact hcode' W' hx' hun1 (by omega)
        · rw [hcf, List.mem_append] at hj
          rcases hj with hj | hj
          · exact List.mem_append_left _ (hL1.2 j hj)
          · exact List.mem_append_right _ (s2 j hj)
      · refine Or.inr (Or.inr ⟨err, bindings_err2 hv hea hres, ?_, hag', hfix', hsyn'⟩)
        rw [hroom2] at hroomE; unfold expCost at hroom1; rw [hdcs, hbvs]; omega
    · have hsp0 : Spent t0 m0 (node (cellSet W1 c) C_CHAIN 0 NONE 0) :=
        Spent.of_full hcx ht0 hs0.noSyms (by show room W1 = 0; omega) _ _ _ _ _
      have hspent : Spent t0 m0 (bindNext W1) := by
        rw [hbeq, hne, hgood, hkwv]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact (((hsp0.setB _ _).setB _ _).setC _ _).upd _ _ _ _ _ _
      refine ⟨n1 + 1, _, hreach1, hspent.inv, hspent.regs, hspent.top_le, hspent.noSyms,
        hspent.plain, Or.inl ⟨hspent.status, ?_⟩⟩
      unfold expCost at hroom1; omega
  · have hbad : (isPair (cellSet W1 c).heap wrest &&
        bindingShape (cellSet W1 c).heap (fa (cellSet W1 c).heap wrest)) = false := by
      rw [goodHead_eq hrest1]; simpa using hg
    refine herr M_BADFORM (kwCode k) (.badForm k) ?_ (by decide) ⟨rfl, rfl⟩
      (bindings_err2 hv hea (expandBindings_bad hnil
        fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)))
    rw [hbeq, hne, hbad]; rfl

/-- The walk of the bindings: from the expansion of an initializer under the frame `X_BIND`, the run
ends with the first error, out of space, or `LISTDONE` above the owner's frame, with the chain of
the initializers' codes from the current cell, whose literals take disjoint slots of the
representations of the walk's initializers. -/
theorem bind_walk {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} {k : Sym} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0) :
    ∀ rest, BindSpec names src t0 tc N m0 k rest := by
  intro rest
  induction rest with
  | pair b r _ ihr =>
    exact fun _ _ _ _ _ _ _ _ hv hN hlen hw => bind_one IH hs0 hv hN hlen hw fun _ _ e => by
      cases e; exact ihr
  | _ =>
    exact fun _ _ _ _ _ _ _ _ hv hN hlen hw => bind_one IH hs0 hv hN hlen hw fun _ _ e => by cases e

/-! ## Machines that keep the slots in use -/

/-- `M'` keeps every slot in use in `M` and its allocation index is at least `M`'s. -/
def Agree (M M' : Machine) : Prop :=
  (∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) ∧ M.top.toNat ≤ M'.top.toNat

theorem Agree.refl (M : Machine) : Agree M M := ⟨fun _ _ => rfl, le_rfl⟩

theorem Agree.used {M M' : Machine} (ha : Agree M M') {i : Nat} (hi : Used M.heap M.top.toNat i) :
    Used M'.heap M'.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := ha.2; omega, by rw [ha.1 i hi]; exact hi.2.2⟩

theorem Agree.trans {M M' M'' : Machine} (h1 : Agree M M') (h2 : Agree M' M'') : Agree M M'' :=
  ⟨fun i hi => by rw [h2.1 i (h1.used hi), h1.1 i hi], le_trans h1.2 h2.2⟩

theorem Agree.keep {M M' : Machine} (ha : Agree M M') :
    Keep (fun _ => none) M.heap M.top.toNat M'.heap := keep_of_agree _ ha.1

theorem Agree.scope {M M' : Machine} (ha : Agree M M') {w : UInt64} {σ : List Var}
    (hs : ScopeRep M.heap M.top.toNat w σ) : ScopeRep M'.heap M'.top.toNat w σ :=
  hs.keep ha.keep ha.2

theorem Agree.sym {M M' : Machine} (ha : Agree M M') {w : UInt64} {s : Sym}
    (hs : SymObj M.heap M.top.toNat w s) : SymObj M'.heap M'.top.toNat w s :=
  hs.keep ha.keep ha.2

theorem Agree.datum {M M' : Machine} (ha : Agree M M') {tc : Nat} (htc : tc ≤ M.top.toNat)
    {w : UInt64} {d : Datum} (hd : DatumRep M.heap tc w d) : DatumRep M'.heap tc w d :=
  hd.same (DataSame.of_agree fun i hi => ha.1 i (hi.mono htc))

/-- `M'` is `M` but for the arena, the allocation index, the value, and the free list. -/
def Regs (M M' : Machine) : Prop :=
  ∃ H T V F NF, M' = { M with heap := H, top := T, val := V, free := F, nfree := NF }

theorem Regs.refl (M : Machine) : Regs M M := ⟨_, _, _, _, _, rfl⟩

theorem Regs.trans {M M' M'' : Machine} (h1 : Regs M M') (h2 : Regs M' M'') : Regs M M'' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h1
  obtain ⟨_, _, _, _, _, rfl⟩ := h2
  exact ⟨_, _, _, _, _, rfl⟩

theorem Regs.alloc {M : Machine} (hm : Inv M) (h : 0 < room M) (kind a b c d : UInt64) :
    Regs M (allocSlot M kind a b c d) := by
  rw [allocSlot_ok hm h]; exact ⟨_, _, _, _, _, rfl⟩

theorem sym_lift {h : Array Slot} {t t' : Nat} (ht : t ≤ t') {w : UInt64} {s : Sym}
    (hs : SymObj h t w s) : SymObj h t' w s :=
  hs.keep (Keep.refl (fun _ => none) _ _) ht

/-! ## The scope of the variables -/

theorem scope_alloc {m0 M : Machine} {w key : UInt64} {σ : List Var} {s : Sym} (hx : XExt m0 M)
    (h : 0 < room M) (hsc : ScopeRep M.heap M.top.toNat w σ)
    (hs : SymObj M.heap M.top.toNat key s) :
    XExt m0 (scopeWith M w key) ∧ room (scopeWith M w key) + 1 = room M ∧
      ScopeRep (scopeWith M w key).heap (scopeWith M w key).top.toNat (scopeWith M w key).val
        (.id s :: σ) ∧ Agree M (scopeWith M w key) ∧ Regs M (scopeWith M w key) := by
  have hm := hx.inv
  have e : scopeWith M w key = allocSlot M (mkKind K_FRAME X_SCOPE 0) w key 0 0 := rfl
  have hag : Agree M (scopeWith M w key) := by
    rw [e]; exact ⟨fun i hi => allocSlot_get_used hm _ _ _ _ _ hi, allocSlot_top_le hm _ _ _ _ _⟩
  have hkb : kindByte (mkKind K_FRAME X_SCOPE 0) ≠ 0 :=
      by rw [kindByte_frame _ _ (by decide)]; decide
  refine ⟨by
    rw [e]
    exact hx.alloc h (NewKind.frame _ _) _ _ _ _
      (FixedSlot.frame (by decide) hsc.anchored hs.anchored Anchored.zero Anchored.zero), by
    rw [e, allocSlot_room hm h]; omega, ?_, hag, by rw [e]; exact Regs.alloc hm h _ _ _ _ _⟩
  have hU := (allocSlot_used hm h hkb w key 0 0 (Fresh M 0)).mpr (Or.inr rfl)
  have hF := allocSlot_get hm h (mkKind K_FRAME X_SCOPE 0) w key 0 0 (Fresh M 0)
  rw [ite_eq_left rfl] at hF
  rw [e, allocSlot_val hm h]
  refine .cons ⟨rfl, fresh_pos hm 0, hU.2.1, by have := fresh_lt_cap hm h; have := hm.cap_le; omega⟩
    (by rw [hF]) (by rw [hF]; rw [e] at hag; exact hag.sym hs)
        (by rw [hF]; rw [e] at hag; exact hag.scope hsc)

theorem ofNat_pred_sub {p k : Nat} (hk : k < p) (hp : p < 2 ^ 64) :
    UInt64.ofNat p - 1 - UInt64.ofNat k = UInt64.ofNat (p - 1 - k) := by
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  have h2 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  have h3 : (UInt64.ofNat (p - 1 - k)).toNat = p - 1 - k :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have h4 : (UInt64.ofNat p - 1).toNat = p - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ p; omega), h1]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h4, h2]; omega), h4, h2, h3]

theorem scope_spec {t0 tc : Nat} {m0 M : Machine} {wl env : UInt64} {bs : Datum} {σ : List Var}
    {p : Nat} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (htc : tc ≤ M.top.toNat) (hd : DatumRep M.heap tc wl bs)
    (hp : p ≤ (bindVars bs).length) (hp24 : p < 2 ^ 24)
    (hsc : ScopeRep M.heap M.top.toNat env σ) :
    (room M < p ∧ Spent t0 m0 (scopeWithBindings M env wl (UInt64.ofNat p))) ∨
    (p ≤ room M ∧ XExt m0 (scopeWithBindings M env wl (UInt64.ofNat p)) ∧
      room (scopeWithBindings M env wl (UInt64.ofNat p)) + p = room M ∧
      Agree M (scopeWithBindings M env wl (UInt64.ofNat p)) ∧
      ScopeRep (scopeWithBindings M env wl (UInt64.ofNat p)).heap
        (scopeWithBindings M env wl (UInt64.ofNat p)).top.toNat
        (scopeWithBindings M env wl (UInt64.ofNat p)).val (((bindVars bs).take p).map Var.id ++ σ) ∧
      Regs M (scopeWithBindings M env wl (UInt64.ofNat p))) := by
  have hP : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  have hlen : ((bindVars bs).take p).length = p := by simp; omega
  let P : Nat → Machine × UInt64 → Prop := fun k st =>
    (room M < k ∧ Spent t0 m0 st.1) ∨
    (k ≤ room M ∧ XExt m0 st.1 ∧ room st.1 + k = room M ∧ Agree M st.1 ∧
      ScopeRep st.1.heap st.1.top.toNat st.2 ((((bindVars bs).take p).drop (p - k)).map Var.id ++
          σ) ∧
      Regs M st.1)
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat p) (init := (M, env))
    (f := fun j st =>
      let m := scopeWith st.1 st.2 (fa st.1.heap (listAt st.1.heap wl (UInt64.ofNat p - 1 - j)))
      let v := m.val
      (m, v)) P
    (Or.inr ⟨Nat.zero_le _, hx, rfl, Agree.refl M, by
      rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [hlen])]; exact hsc, Regs.refl M⟩)
    (fun k st hk hPk => by
      rw [hP] at hk
      rcases hPk with ⟨hlt, hsp⟩ | ⟨hle, hxs, hroom, hag, hscs, hregs⟩
      · exact Or.inl ⟨by omega, hsp.alloc _ _ _ _ _⟩
      · by_cases h0 : room st.1 = 0
        · exact Or.inl ⟨by omega, Spent.of_full hxs ht0 hns h0 _ _ _ _ _⟩
        · have hdk : DatumRep st.1.heap tc wl bs := hag.datum htc hd
          have hi : p - 1 - k < (bindVars bs).length := by omega
          have hkey : fa st.1.heap (listAt st.1.heap wl (UInt64.ofNat p - 1 - UInt64.ofNat k)) =
              varWord st.1.heap wl (p - 1 - k) := by
            rw [ofNat_pred_sub hk (by omega), listAt_var _ _ (by omega)]
          have hsym := sym_lift (t' := st.1.top.toNat) (by have := hag.2; omega)
            (varWord_sym (p - 1 - k) hdk hi)
          obtain ⟨X', hr', hsc', hag', hreg'⟩ := scope_alloc hxs (by omega) hscs hsym
          refine Or.inr ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [hkey]; exact X'
          · simp only [hkey]; omega
          · simp only [hkey]; exact hag.trans hag'
          · simp only [hkey]
            have hd' : ((bindVars bs).take p).drop (p - (k + 1)) =
                (bindVars bs)[p - 1 - k] :: ((bindVars bs).take p).drop (p - k) := by
              rw [List.drop_eq_getElem_cons (by rw [hlen]; omega), List.getElem_take]
              congr 2 <;> omega
            rw [hd']; exact hsc'
          · simp only [hkey]; exact hregs.trans hreg')
  rw [hP] at hfin
  unfold scopeWithBindings
  rcases hfin with ⟨hlt, hsp⟩ | ⟨hle, hxs, hroom, hag, hscs, hregs⟩
  · exact Or.inl ⟨hlt, hsp.upd _ _ _ _ _ _⟩
  · refine Or.inr ⟨hle, hxs.upd _ _ _ _ _ _, hroom, hag, ?_, ?_⟩
    · rw [Nat.sub_self, List.drop_zero] at hscs; exact hscs
    · exact hregs.trans ⟨_, _, _, _, _, rfl⟩

/-! ## The start of the bindings -/

theorem startBindings_nil {M : Machine} {tc : Nat} {wb kwc : UInt64}
    (hd : DatumRep M.heap tc wb .nil) :
    startBindings M wb kwc = { M with val := LISTDONE, mode := EXPANDED } := by
  have : (wb == NILV) = true := by rw [beq_iff_eq]; exact hd.eq_nil.mpr rfl
  unfold startBindings; rw [this]; rfl

theorem startBindings_kw {M : Machine} {tc : Nat} {wb kwc : UInt64} {v : Sym} {a more : Datum}
    (hd : DatumRep M.heap tc wb (.pair (.pair (.sym v) (.pair a .nil)) more))
    (hv : isKeyword v = true) :
    startBindings M wb kwc = syntaxError M M_KEYWORD (kwCode v) := by
  have hn : (wb == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact absurd (hd.eq_nil.mp h) (by simp)
  have hg : (isPair M.heap wb && bindingShape M.heap (fa M.heap wb)) = true := by
    rw [goodHead_eq hd]; rfl
  have hvs := (good_words hd).1
  have hkn : (kwCode v != 0) = true := by simp [kwCode_keyword hv]
  unfold startBindings
  simp only [hn, hg, hvs.keywordOf, hkn, Bool.false_eq_true, ite_false, ite_true]

theorem startBindings_bad {M : Machine} {tc : Nat} {wb kwc : UInt64} {bs : Datum}
    (hd : DatumRep M.heap tc wb bs) (hnil : bs ≠ .nil) (hg : isGood bs = false) :
    startBindings M wb kwc = syntaxError M M_BADFORM kwc := by
  have hn : (wb == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hnil (hd.eq_nil.mp h)
  have hb : (isPair M.heap wb && bindingShape M.heap (fa M.heap wb)) = false := by
    rw [goodHead_eq hd, hg]
  unfold startBindings
  simp only [hn, hb, Bool.false_eq_true, ite_false]

theorem startBindings_eq {M : Machine} {tc : Nat} {wb kwc : UInt64} {v : Sym} {a more : Datum}
    (hd : DatumRep M.heap tc wb (.pair (.pair (.sym v) (.pair a .nil)) more))
    (hv : isKeyword v = false) :
    startBindings M wb kwc =
      let m := node M C_CHAIN 0 NONE 0
      let cell := m.val
      let m := setC m m.k cell
      let m := pushFrameN m X_BIND kwc (fb m.heap wb) cell m.env
      { m with x := fa m.heap (fb m.heap (fa M.heap wb)), mode := EXPAND } := by
  have hn : (wb == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact absurd (hd.eq_nil.mp h) (by simp)
  have hg : (isPair M.heap wb && bindingShape M.heap (fa M.heap wb)) = true := by
    rw [goodHead_eq hd]; rfl
  have hvs := (good_words hd).1
  have hkn : (keywordOf M.heap (fa M.heap (fa M.heap wb)) != 0) = false := by
    rw [hvs.keywordOf]; simp [(kwCode_eq_zero v).mpr hv]
  unfold startBindings
  simp only [hn, hg, hkn, Bool.false_eq_true, ite_false, ite_true]

/-- The first binding `(v a)` of a list whose owner's frame `f` is on top: a cell for the chain of
the initializers in field `c` of the owner's frame, a frame `X_BIND` above it, and the expansion of
`a`.  The representations of `a` and of the bindings after it form a sublist of the list's. -/
theorem startBindings_good {tc : Nat} {m0 M : Machine} {f : Nat} {sub a1 b1 c1 d1 wb kwc : UInt64}
    {v : Sym} {a more : Datum} {σ : List Var}
    (hx : XExt m0 M) (hk : M.k = ref f) (hfn : NewIn m0 M f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME sub 0, a1, b1, c1, d1⟩) (hsub : sub < 256)
    (hsubs : sub ≠ X_SCOPE) (htc : tc ≤ M.top.toNat)
    (hd : DatumRep M.heap tc wb (.pair (.pair (.sym v) (.pair a .nil)) more))
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hv : isKeyword v = false) (hroom : 2 ≤ room M)
    (htree : (footList M.heap wb (.pair (.pair (.sym v) (.pair a .nil)) more)).Nodup) :
    ∃ W, startBindings M wb kwc = W ∧
      BindAt tc m0 W (Fresh M 1) (Fresh M 0) (ref f) (fb M.heap wb) kwc a more σ ∧
      W.heap[f]! = ⟨mkKind K_FRAME sub 0, a1, b1, ref (Fresh M 0), d1⟩ ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ f → W.heap[i]! = M.heap[i]!) ∧
      M.top.toNat ≤ W.top.toNat ∧ room W + 2 = room M ∧ W.env = M.env ∧ f ≠ Fresh M 0 ∧
      f ≠ Fresh M 1 ∧
      (footList W.heap W.x a ++ footList W.heap (fb M.heap wb) more).Sublist
        (footList M.heap wb (.pair (.pair (.sym v) (.pair a .nil)) more)) := by
  have hm := hx.inv
  have htl := hm.top_lt
  have hKf : NewKind (mkKind K_FRAME sub 0) := NewKind.frame _ _ (by
    have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega)
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; omega
  have hfsz : f < M.heap.size := lt_size_of_kind hfn.2.2.2
  have hsp : 0 < room M := by omega
  have hTn : ¬ Used M.heap M.top.toNat (Fresh M 0) := fresh_not_used hm 0
  have hfT : f ≠ Fresh M 0 := fun e => hTn (e ▸ hfn.2)
  obtain ⟨M1, hM1⟩ : ∃ M', M' = node M C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M', M' = setC M1 M1.k M1.val := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M', M' = pushFrameN M2 X_BIND kwc (fb M2.heap wb) M1.val M2.env := ⟨_, rfl⟩
  have hL : startBindings M wb kwc =
      { M3 with x := fa M3.heap (fb M3.heap (fa M.heap wb)), mode := EXPAND } := by
    rw [startBindings_eq hd hv]; subst hM3 hM2 hM1; rfl
  -- the cell
  have X1 : XExt m0 M1 := by
    rw [hM1]
    exact hx.alloc hsp (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
  have hg1 : ∀ i, M1.heap[i]! = if i = Fresh M 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
      else M.heap[i]! := fun i => by rw [hM1]; exact allocSlot_get hm hsp _ _ _ _ _ i
  have hM1v : M1.val = ref (Fresh M 0) := by rw [hM1]; exact allocSlot_val hm hsp _ _ _ _ _
  have hR1 : Regs M M1 := by rw [hM1]; exact Regs.alloc hm hsp _ _ _ _ _
  obtain ⟨H1, T1, V1, F1, N1, hM1e⟩ := hR1
  have hM1k : M1.k = ref f := by rw [hM1e]; exact hk
  have hM1env : M1.env = M.env := by rw [hM1e]
  have hroom1 : room M1 = room M - 1 := by rw [hM1]; exact allocSlot_room hm hsp _ _ _ _ _
  have hF1 : Fresh M1 0 = Fresh M 1 := by rw [hM1]; exact allocSlot_fresh hm hsp _ _ _ _ _ 0
  have hT1 : NewIn m0 M1 (Fresh M 0) := by
    refine ⟨fun hu => hTn (hx.used hu), ?_⟩
    rw [hM1]
    exact (allocSlot_used hm hsp (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have htop1 : M.top.toNat ≤ M1.top.toNat := by rw [hM1]; exact allocSlot_top_le hm _ _ _ _ _
  have hf1 : M1.heap[f]! = ⟨mkKind K_FRAME sub 0, a1, b1, c1, d1⟩ :=
      by rw [hg1, ite_eq_right hfT, hf]
  have hfn1 : NewIn m0 M1 f := hfn.mono htop1 (by rw [hf1, hf])
  have hsz1 : M1.heap.size = M.heap.size := by
    rw [X1.inv.size, hm.size, hM1]; unfold node; rw [allocSlot_cap hm]
  -- the owner's field `c`
  have hM2e : M2 = { M1 with heap := M1.heap.set! f ⟨mkKind K_FRAME sub 0, a1, b1, M1.val, d1⟩ } :=
      by
    have : M2 = setC M1 (ref f) M1.val := by rw [hM2, hM1k]
    rw [this, setC_eq _ hf61, hf1]
  have X2 : XExt m0 M2 := by
    rw [hM2e]
    exact X1.write hfn1 _ hKf (FixedSlot.setC ((X1.fixed f hfn1).of_eq hf1)
      (by rw [hM1v]; exact anchored_used X1.inv hT1.2))
  have hfsz1 : f < M1.heap.size := by rw [hsz1]; exact hfsz
  have hg2 : ∀ i, M2.heap[i]! = if i = f then ⟨mkKind K_FRAME sub 0, a1, b1, ref (Fresh M 0), d1⟩
      else M1.heap[i]! := fun i => by rw [hM2e, set_get hfsz1, hM1v]
  have hroom2 : room M2 = room M1 := by rw [hM2e]; rfl
  have hM2k : M2.k = ref f := by rw [hM2e]; exact hM1k
  have hM2env : M2.env = M.env := by rw [hM2e]; exact hM1env
  have hM2t : M2.top = M1.top := by rw [hM2e]
  have hF2 : Fresh M2 0 = Fresh M 1 := by
    rw [hM2e, fresh_set X1.inv (not_free_of_kind X1.inv hfn1.2.2.2) _ 0, hF1]
  -- the frame `X_BIND`
  have hsp2 : 0 < room M2 := by rw [hroom2, hroom1]; omega
  have hTn2 : ¬ Used M2.heap M2.top.toNat (Fresh M2 0) := fresh_not_used X2.inv 0
  have hM3e : M3 = { allocSlot M2 (mkKind K_FRAME X_BIND kwc) (ref f) (fb M2.heap wb)
      (ref (Fresh M 0)) M.env with k := ref (Fresh M 1) } := by
    rw [hM3, hM1v, hM2env]; unfold pushFrameN; simp only [hM2k]
    rw [allocSlot_val X2.inv hsp2, hF2]
  have hg3 : ∀ i, M3.heap[i]! = if i = Fresh M 1 then
      ⟨mkKind K_FRAME X_BIND kwc, ref f, fb M2.heap wb, ref (Fresh M 0), M.env⟩
      else M2.heap[i]! := fun i => by
    rw [hM3e, ← hF2]; exact allocSlot_get X2.inv hsp2 _ _ _ _ _ i
  have hR3 : Regs M2 (allocSlot M2 (mkKind K_FRAME X_BIND kwc) (ref f) (fb M2.heap wb)
      (ref (Fresh M 0)) M.env) := Regs.alloc X2.inv hsp2 _ _ _ _ _
  obtain ⟨H3, T3, V3, F3, N3, hM3a⟩ := hR3
  have hroom3 : room M3 = room M2 - 1 := by
    rw [hM3e]; exact allocSlot_room X2.inv hsp2 _ _ _ _ _
  have htop3 : M2.top.toNat ≤ M3.top.toNat := by
    rw [hM3e]; exact allocSlot_top_le X2.inv _ _ _ _ _
  have hT3 : NewIn m0 M3 (Fresh M 1) := by
    refine ⟨fun hu => hTn2 (by rw [hF2]; exact X2.used hu), ?_⟩
    rw [hM3e, ← hF2]
    exact (allocSlot_used X2.inv hsp2 (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have hT01 : Fresh M 0 ≠ Fresh M 1 := fun e => absurd (fresh_inj hm e) (by decide)
  have hfT1 : f ≠ Fresh M 1 := fun e => hTn2 (by
    rw [hF2, ← e]
    exact ⟨hfn.2.1, by rw [hM2t]; have := hfn1.2.2.1; omega, by
      rw [hg2, ite_eq_left rfl]; exact hKf.ne_zero⟩)
  -- the heap after the step
  have hgW : ∀ i, M3.heap[i]! = if i = Fresh M 1 then
      ⟨mkKind K_FRAME X_BIND kwc, ref f, fb M2.heap wb, ref (Fresh M 0), M.env⟩
      else if i = f then ⟨mkKind K_FRAME sub 0, a1, b1, ref (Fresh M 0), d1⟩
      else if i = Fresh M 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ else M.heap[i]! := fun i => by
    rw [hg3]
    by_cases e1 : i = Fresh M 1
    · rw [ite_eq_left e1, ite_eq_left e1]
    · rw [ite_eq_right e1, ite_eq_right e1, hg2]
      by_cases e2 : i = f
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2, hg1]
  have hag : ∀ i, Used M.heap M.top.toNat i → i ≠ f → M3.heap[i]! = M.heap[i]! := fun i hi hif => by
    have h0 : i ≠ Fresh M 0 := fun e => hTn (e ▸ hi)
    have h1 : i ≠ Fresh M 1 := by
      intro e; apply hTn2; rw [hF2, ← e]
      refine ⟨hi.1, by have := hi.2.1; rw [hM2t]; omega, ?_⟩
      rw [hg2, ite_eq_right hif, hg1, ite_eq_right h0]; exact hi.2.2
    rw [hgW, ite_eq_right h1, ite_eq_right hif, ite_eq_right h0]
  -- the data and the scope
  have hnf : ∀ i, ((kindByte (M.heap[i]!).kind ≠ K_CODE ∧ kindByte (M.heap[i]!).kind ≠ K_FRAME) ∨
      (M.heap[i]!).kind = mkKind K_FRAME X_SCOPE 0) → i ≠ f := by
    intro i hk' e
    rw [e, hf] at hk'
    rcases hk' with ⟨_, h2⟩ | h2
    · exact h2 (kindByte_mkKind
        (by decide) (by have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega))
    · have := congrArg subOf h2
      rw [subOf_frame _ _ hsub, subOf_frame _ _ (by decide)] at this
      exact hsubs this
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap M3.heap t := fun t ht i hi hk' =>
    hag i (hi.mono ht) (hnf i hk')
  have hd3 : DatumRep M3.heap tc wb (.pair (.pair (.sym v) (.pair a .nil)) more) := hd.same (hds _
      htc)
  obtain ⟨-, ha3, hm3⟩ := good_words hd3
  obtain ⟨j, nj, hoj, hkj, -, -⟩ := hd.pair_inv
  have hj : M3.heap[j]! = M.heap[j]! := hag j ((hoj.used (by
    rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc)
    (hnf j (Or.inl ⟨by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide,
      by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide⟩))
  have hfa : fa M3.heap wb = fa M.heap wb := by rw [hoj.1, fa_at _ hoj.lt, fa_at _ hoj.lt, hj]
  have hfb : fb M3.heap wb = fb M.heap wb := by rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hj]
  have hj2 : M2.heap[j]! = M.heap[j]! := by
    have hjf := hnf j (Or.inl ⟨by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide,
      by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide⟩)
    have hj0 : j ≠ Fresh M 0 := fun e => hTn (e ▸ (hoj.used (by
      rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc)
    rw [hg2, ite_eq_right hjf, hg1, ite_eq_right hj0]
  have hfb2 : fb M2.heap wb = fb M.heap wb := by rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hj2]
  -- the frame `X_BIND` is fixed
  have hU2 : ∀ j, Used M.heap M.top.toNat j → Used M2.heap M2.top.toNat j := fun j hj =>
    ⟨hj.1, by rw [hM2t]; have := hj.2.1; omega, by
      rw [hg2]
      by_cases e : j = f
      · rw [ite_eq_left e]; exact hKf.ne_zero
      · rw [ite_eq_right e, hg1, ite_eq_right (fun (e' : j = Fresh M 0) => hTn (e' ▸ hj))]
        exact hj.2.2⟩
  have hfU2 : Used M2.heap M2.top.toNat f := hU2 f hfn.2
  have hTU2 : Used M2.heap M2.top.toNat (Fresh M 0) :=
    ⟨hT1.2.1, by rw [hM2t]; exact hT1.2.2.1, by
      rw [hg2, ite_eq_right (Ne.symm hfT)]; exact hT1.2.2.2⟩
  have X3' : XExt m0 (allocSlot M2 (mkKind K_FRAME X_BIND kwc) (ref f) (fb M2.heap wb)
      (ref (Fresh M 0)) M.env) :=
    X2.alloc hsp2 (NewKind.frame _ _) _ _ _ _ (FixedSlot.frame (by decide)
      (anchored_used X2.inv hfU2)
      (by rw [hfb2]; exact (pair_words hd).2.1.anchored.mono fun j hj => hU2 j (hj.mono htc))
      (anchored_used X2.inv hTU2) (hsc.anchored.mono hU2))
  have X3 : XExt m0 M3 := by rw [hM3e]; exact X3'.upd _ _ _ _ _ _
  have hM3env : M3.env = M.env := by
    rw [hM3e]; show (allocSlot M2 _ _ _ _ _).env = _; rw [allocSlot_ok X2.inv hsp2]; exact hM2env
  have hM3k : M3.k = ref (Fresh M 1) := by rw [hM3e]
  have hroomW : room M3 + 2 = room M := by rw [hroom3, hroom2, hroom1]; omega
  have htopW : M.top.toNat ≤ M3.top.toNat := by have := htop3; rw [hM2t] at this; omega
  -- the footprints of the first initializer and of the bindings after it
  have hdsM : DataSame M.heap M3.heap tc := hds _ htc
  obtain ⟨-, haM, hmM⟩ := good_words hd
  obtain ⟨hbM, -, -⟩ := pair_words hd
  obtain ⟨-, hnM, -⟩ := pair_words hbM
  have hsubW : (footList M3.heap (fa M3.heap (fb M3.heap (fa M.heap wb))) a ++
      footList M3.heap (fb M.heap wb) more).Sublist
      (footList M.heap wb (.pair (.pair (.sym v) (.pair a .nil)) more)) := by
    rw [(pair_same hbM hdsM).2, (pair_same hnM hdsM).1, haM.footList_same hdsM,
      hmM.footList_same hdsM]
    exact binding_foot _ _ _ _ _
  refine ⟨_, hL, ⟨X3.upd _ _ _ _ _ _, rfl, ?_, ?_, ?_, hM3k, ?_, ?_, ?_, ?_, ?_, Ne.symm hT01,
    htree.sublist hsubW⟩, ?_, fun i hi hif => hag i hi hif, htopW, hroomW, hM3env, hfT, hfT1,
    hsubW⟩
  · show DatumRep M3.heap tc (fa M3.heap (fb M3.heap (fa M.heap wb))) a
    rw [← hfa]; exact ha3
  · show DatumRep M3.heap tc (fb M.heap wb) more
    rw [← hfb]; exact hm3
  · show ScopeRep M3.heap M3.top.toNat M3.env σ
    rw [hM3env]; exact (hsc.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _) htopW
  · show M3.heap[Fresh M 1]! = _
    rw [hgW, ite_eq_left rfl, hfb2, hM3env]
  · show (M3.heap[Fresh M 0]!).kind = _
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hfT), ite_eq_left rfl]
  · show (M3.heap[Fresh M 0]!).b = _
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hfT), ite_eq_left rfl]
  · show NewIn m0 M3 (Fresh M 1)
    exact hT3
  · show NewIn m0 M3 (Fresh M 0)
    refine hT1.mono (by rw [← hM2t]; exact htop3) ?_
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hfT), ite_eq_left rfl, hg1, ite_eq_left rfl]
  · show M3.heap[f]! = _
    rw [hgW, ite_eq_right hfT1, ite_eq_left rfl]

theorem spent_pushFrameN {t0 : Nat} {m0 M : Machine} (hx : XExt m0 M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M = 0) (sub n b c d : UInt64) : Spent t0 m0 (pushFrameN M sub n b c d) :=
  (Spent.of_full hx ht0 hns h _ _ _ _ _).upd _ _ _ _ _ _

theorem spent_pushFrame {t0 : Nat} {m0 M : Machine} (hx : XExt m0 M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M = 0) (sub b c d : UInt64) : Spent t0 m0 (pushFrame M sub b c d) := by
  rw [pushFrame_eq]; exact (Spent.of_full hx ht0 hns h _ _ _ _ _).upd _ _ _ _ _ _

theorem startBindings_full {t0 tc : Nat} {m0 M : Machine} {f : Nat} {Kf a1 b1 c1 d1 wb kwc : UInt64}
    {v : Sym} {a more : Datum} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (hk : M.k = ref f) (hfn : NewIn m0 M f)
    (hf : M.heap[f]! = ⟨Kf, a1, b1, c1, d1⟩) (hKf : NewKind Kf)
    (hd : DatumRep M.heap tc wb (.pair (.pair (.sym v) (.pair a .nil)) more))
    (hv : isKeyword v = false) (hroom : room M < 2) : Spent t0 m0 (startBindings M wb kwc) := by
  have hm := hx.inv
  rw [startBindings_eq hd hv]
  by_cases h0 : room M = 0
  · exact (((Spent.of_full hx ht0 hns h0 _ _ _ _ _).setC _ _).pushFrameN _ _ _ _ _).upd _ _ _ _ _ _
  · have hsp : 0 < room M := by omega
    have X1 : XExt m0 (node M C_CHAIN 0 NONE 0) := hx.alloc hsp (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
    have hTn : ¬ Used M.heap M.top.toNat (Fresh M 0) := fresh_not_used hm 0
    have hT1 : Used (node M C_CHAIN 0 NONE 0).heap (node M C_CHAIN 0 NONE 0).top.toNat
        (Fresh M 0) :=
      (allocSlot_used hm hsp (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ _).mpr
        (Or.inr rfl)
    have hv1 : Anchored (node M C_CHAIN 0 NONE 0).heap (node M C_CHAIN 0 NONE 0).top.toNat
        (node M C_CHAIN 0 NONE 0).val := by
      rw [show (node M C_CHAIN 0 NONE 0).val = ref (Fresh M 0) from allocSlot_val hm hsp _ _ _ _ _]
      exact anchored_used X1.inv hT1
    have hfT : f ≠ Fresh M 0 := fun e => hTn (e ▸ hfn.2)
    have hf1 : (node M C_CHAIN 0 NONE 0).heap[f]! = ⟨Kf, a1, b1, c1, d1⟩ := by
      unfold node; rw [allocSlot_get hm hsp, ite_eq_right hfT, hf]
    have hfn1 : NewIn m0 (node M C_CHAIN 0 NONE 0) f :=
      hfn.mono (allocSlot_top_le hm _ _ _ _ _) (by rw [hf1, hf])
    have hk1 : (node M C_CHAIN 0 NONE 0).k = ref f :=
        by unfold node; rw [allocSlot_ok hm hsp]; exact hk
    have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; have := hm.top_lt; omega
    have X2 : XExt m0 (setC (node M C_CHAIN 0 NONE 0) (node M C_CHAIN 0 NONE 0).k
        (node M C_CHAIN 0 NONE 0).val) := by
      rw [hk1, setC_eq _ hf61, hf1]
      exact X1.write hfn1 _ hKf (FixedSlot.setC ((X1.fixed f hfn1).of_eq hf1) hv1)
    have hr2 : room (setC (node M C_CHAIN 0 NONE 0) (node M C_CHAIN 0 NONE 0).k
        (node M C_CHAIN 0 NONE 0).val) = 0 := by
      rw [hk1, setC_eq _ hf61]; show room (node M C_CHAIN 0 NONE 0) = 0
      unfold node; rw [allocSlot_room hm hsp]; omega
    exact (spent_pushFrameN X2 ht0 hns hr2 _ _ _ _ _).upd _ _ _ _ _ _

theorem spent_startList {t0 : Nat} {m0 M : Machine} (hs : Spent t0 m0 M) (cell l : UInt64) :
    Spent t0 m0 (startList M cell l) := by
  unfold startList; split
  · exact (hs.pushFrame _ _ _ _).upd _ _ _ _ _ _
  · exact hs.upd _ _ _ _ _ _

theorem spent_startBody {t0 : Nat} {m0 M : Machine} (hs : Spent t0 m0 M) (lam body kw : UInt64) :
    Spent t0 m0 (startBody M lam body kw) := by
  unfold startBody; split
  · exact spent_startList ((hs.node _ _ _ _).setC _ _) _ _
  · exact hs.syntaxError _ _

theorem spent_startBindings {t0 : Nat} {m0 M : Machine} (hs : Spent t0 m0 M) (bs kw : UInt64) :
    Spent t0 m0 (startBindings M bs kw) := by
  unfold startBindings; split
  · exact hs.upd _ _ _ _ _ _
  · split
    · dsimp only
      split
      · exact hs.syntaxError _ _
      · exact (((hs.node _ _ _ _).setC _ _).pushFrameN _ _ _ _ _).upd _ _ _ _ _ _
    · exact hs.syntaxError _ _

/-! ## The start of a body -/

theorem startBody_bad {M : Machine} {tc : Nat} {lam wbody kw : UInt64} {body : Datum}
    (hd : DatumRep M.heap tc wbody body) (hp : ∀ a d, body ≠ .pair a d) :
    startBody M lam wbody kw = syntaxError M M_BADFORM kw := by
  have : isPair M.heap wbody = false := by
    rw [isPair_datum hd]; cases body with
    | pair a d => exact absurd rfl (hp a d)
    | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
  unfold startBody; rw [this]; rfl

/-- A body `(e . more)` into the chain of the lambda node at slot `L`, with the owner's frame `f`
in use on top: a cell for the chain in field `c` of the node, a frame `X_LIST` above the owner's,
and the expansion of `e`.  The representations of `e` and `more` form a sublist of the body's. -/
theorem startBody_good {tc : Nat} {m0 M : Machine} {f L : Nat} {la lb lc ld wbody kwc : UInt64}
    {e more : Datum} {σ : List Var}
    (hx : XExt m0 M) (hk : M.k = ref f) (hfU : Used M.heap M.top.toNat f) (hLn : NewIn m0 M L)
    (hL : M.heap[L]! = ⟨codeKind C_LAMBDA, la, lb, lc, ld⟩) (htc : tc ≤ M.top.toNat)
    (hd : DatumRep M.heap tc wbody (.pair e more))
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hroom : 2 ≤ room M)
    (htree : (footList M.heap wbody (.pair e more)).Nodup) :
    ∃ W, startBody M (ref L) wbody kwc = W ∧
      WalkAt tc m0 W (Fresh M 1) (Fresh M 0) (ref f) (fb M.heap wbody) e more σ ∧
      W.heap[L]! = ⟨codeKind C_LAMBDA, la, lb, ref (Fresh M 0), ld⟩ ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ L → W.heap[i]! = M.heap[i]!) ∧
      M.top.toNat ≤ W.top.toNat ∧ room W + 2 = room M ∧ W.env = M.env ∧ L ≠ Fresh M 0 ∧
      L ≠ Fresh M 1 ∧
      (footList W.heap W.x e ++ footList W.heap (fb M.heap wbody) more).Sublist
        (footList M.heap wbody (.pair e more)) := by
  have hm := hx.inv
  have htl := hm.top_lt
  have hKL : NewKind (codeKind C_LAMBDA) := NewKind.code _
  have hL61 : L < 2 ^ 61 := by have := hLn.2.2.1; omega
  have hLsz : L < M.heap.size := lt_size_of_kind hLn.2.2.2
  have hsp : 0 < room M := by omega
  have hTn : ¬ Used M.heap M.top.toNat (Fresh M 0) := fresh_not_used hm 0
  have hLT : L ≠ Fresh M 0 := fun e => hTn (e ▸ hLn.2)
  obtain ⟨-, -, hpb⟩ := pair_words hd
  obtain ⟨M1, hM1⟩ : ∃ M', M' = node M C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M', M' = setC M1 (ref L) M1.val := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M', M' = pushFrame M2 X_LIST (fb M2.heap wbody) M1.val M2.env := ⟨_, rfl⟩
  -- the cell
  have X1 : XExt m0 M1 := by
    rw [hM1]
    exact hx.alloc hsp (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
  have hg1 : ∀ i, M1.heap[i]! = if i = Fresh M 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
      else M.heap[i]! := fun i => by rw [hM1]; exact allocSlot_get hm hsp _ _ _ _ _ i
  have hM1v : M1.val = ref (Fresh M 0) := by rw [hM1]; exact allocSlot_val hm hsp _ _ _ _ _
  obtain ⟨H1, T1, V1, F1, N1, hM1e⟩ := (show Regs M M1
      by rw [hM1]; exact Regs.alloc hm hsp _ _ _ _ _)
  have hM1k : M1.k = ref f := by rw [hM1e]; exact hk
  have hM1env : M1.env = M.env := by rw [hM1e]
  have hroom1 : room M1 = room M - 1 := by rw [hM1]; exact allocSlot_room hm hsp _ _ _ _ _
  have hF1 : Fresh M1 0 = Fresh M 1 := by rw [hM1]; exact allocSlot_fresh hm hsp _ _ _ _ _ 0
  have hT1 : NewIn m0 M1 (Fresh M 0) := by
    refine ⟨fun hu => hTn (hx.used hu), ?_⟩
    rw [hM1]
    exact (allocSlot_used hm hsp (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have htop1 : M.top.toNat ≤ M1.top.toNat := by rw [hM1]; exact allocSlot_top_le hm _ _ _ _ _
  have hL1 : M1.heap[L]! = ⟨codeKind C_LAMBDA, la, lb, lc, ld⟩ := by rw [hg1, ite_eq_right hLT, hL]
  have hLn1 : NewIn m0 M1 L := hLn.mono htop1 (by rw [hL1, hL])
  have hsz1 : M1.heap.size = M.heap.size := by
    rw [X1.inv.size, hm.size, hM1]; unfold node; rw [allocSlot_cap hm]
  -- the node's field `c`
  have hM2e : M2 = { M1 with heap := M1.heap.set! L ⟨codeKind C_LAMBDA, la, lb, M1.val, ld⟩ } := by
    rw [hM2, setC_eq _ hL61, hL1]
  have X2 : XExt m0 M2 := by
    rw [hM2e]
    exact X1.write hLn1 _ hKL (FixedSlot.setC ((X1.fixed L hLn1).of_eq hL1)
      (by rw [hM1v]; exact anchored_used X1.inv hT1.2))
  have hLsz1 : L < M1.heap.size := by rw [hsz1]; exact hLsz
  have hg2 : ∀ i, M2.heap[i]! = if i = L then ⟨codeKind C_LAMBDA, la, lb, ref (Fresh M 0), ld⟩
      else M1.heap[i]! := fun i => by rw [hM2e, set_get hLsz1, hM1v]
  have hroom2 : room M2 = room M1 := by rw [hM2e]; rfl
  have hM2k : M2.k = ref f := by rw [hM2e]; exact hM1k
  have hM2env : M2.env = M.env := by rw [hM2e]; exact hM1env
  have hM2t : M2.top = M1.top := by rw [hM2e]
  have hF2 : Fresh M2 0 = Fresh M 1 := by
    rw [hM2e, fresh_set X1.inv (not_free_of_kind X1.inv hLn1.2.2.2) _ 0, hF1]
  -- the frame `X_LIST`
  have hsp2 : 0 < room M2 := by rw [hroom2, hroom1]; omega
  have hTn2 : ¬ Used M2.heap M2.top.toNat (Fresh M2 0) := fresh_not_used X2.inv 0
  have hM3e : M3 = { allocSlot M2 (mkKind K_FRAME X_LIST 0) (ref f) (fb M2.heap wbody)
      (ref (Fresh M 0)) M.env with k := ref (Fresh M 1) } := by
    rw [hM3, hM1v, hM2env, pushFrame_eq]; simp only [hM2k]
    rw [allocSlot_val X2.inv hsp2, hF2]
  have hg3 : ∀ i, M3.heap[i]! = if i = Fresh M 1 then
      ⟨mkKind K_FRAME X_LIST 0, ref f, fb M2.heap wbody, ref (Fresh M 0), M.env⟩
      else M2.heap[i]! := fun i => by
    rw [hM3e, ← hF2]; exact allocSlot_get X2.inv hsp2 _ _ _ _ _ i
  have hroom3 : room M3 = room M2 - 1 := by
    rw [hM3e]; exact allocSlot_room X2.inv hsp2 _ _ _ _ _
  have htop3 : M2.top.toNat ≤ M3.top.toNat := by
    rw [hM3e]; exact allocSlot_top_le X2.inv _ _ _ _ _
  have hT3 : NewIn m0 M3 (Fresh M 1) := by
    refine ⟨fun hu => hTn2 (by rw [hF2]; exact X2.used hu), ?_⟩
    rw [hM3e, ← hF2]
    exact (allocSlot_used X2.inv hsp2 (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have hT01 : Fresh M 0 ≠ Fresh M 1 := fun e => absurd (fresh_inj hm e) (by decide)
  have hLT1 : L ≠ Fresh M 1 := fun e => hTn2 (by
    rw [hF2, ← e]
    exact ⟨hLn.2.1, by rw [hM2t]; have := hLn1.2.2.1; omega, by
      rw [hg2, ite_eq_left rfl]; exact hKL.ne_zero⟩)
  have hgW : ∀ i, M3.heap[i]! = if i = Fresh M 1 then
      ⟨mkKind K_FRAME X_LIST 0, ref f, fb M2.heap wbody, ref (Fresh M 0), M.env⟩
      else if i = L then ⟨codeKind C_LAMBDA, la, lb, ref (Fresh M 0), ld⟩
      else if i = Fresh M 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ else M.heap[i]! := fun i => by
    rw [hg3]
    by_cases e1 : i = Fresh M 1
    · rw [ite_eq_left e1, ite_eq_left e1]
    · rw [ite_eq_right e1, ite_eq_right e1, hg2]
      by_cases e2 : i = L
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2, hg1]
  have hag : ∀ i, Used M.heap M.top.toNat i → i ≠ L → M3.heap[i]! = M.heap[i]! := fun i hi hiL => by
    have h0 : i ≠ Fresh M 0 := fun e => hTn (e ▸ hi)
    have h1 : i ≠ Fresh M 1 := by
      intro e; apply hTn2; rw [hF2, ← e]
      refine ⟨hi.1, by have := hi.2.1; rw [hM2t]; omega, ?_⟩
      rw [hg2, ite_eq_right hiL, hg1, ite_eq_right h0]; exact hi.2.2
    rw [hgW, ite_eq_right h1, ite_eq_right hiL, ite_eq_right h0]
  -- the data and the scope
  have hnL : ∀ i, ((kindByte (M.heap[i]!).kind ≠ K_CODE ∧ kindByte (M.heap[i]!).kind ≠ K_FRAME) ∨
      (M.heap[i]!).kind = mkKind K_FRAME X_SCOPE 0) → i ≠ L := by
    intro i hk' e
    rw [e, hL] at hk'
    rcases hk' with ⟨h1, _⟩ | h2
    · exact h1 (kindByte_codeKind _ (by decide))
    · have := congrArg kindByte h2
      rw [kindByte_codeKind _ (by decide), kindByte_frame _ _ (by decide)] at this
      exact absurd this (by decide)
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap M3.heap t := fun t ht i hi hk' =>
    hag i (hi.mono ht) (hnL i hk')
  have hd3 : DatumRep M3.heap tc wbody (.pair e more) := hd.same (hds _ htc)
  obtain ⟨he3, hm3, -⟩ := pair_words hd3
  obtain ⟨j, nj, hoj, hkj, -, -⟩ := hd.pair_inv
  have hjp : ((kindByte (M.heap[j]!).kind ≠ K_CODE ∧ kindByte (M.heap[j]!).kind ≠ K_FRAME) ∨
      (M.heap[j]!).kind = mkKind K_FRAME X_SCOPE 0) :=
    Or.inl ⟨by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide,
      by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide⟩
  have hju : Used M.heap M.top.toNat j := (hoj.used (by
    rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
  have hj2 : M2.heap[j]! = M.heap[j]! := by
    have hj0 : j ≠ Fresh M 0 := fun e => hTn (e ▸ hju)
    rw [hg2, ite_eq_right (hnL j hjp), hg1, ite_eq_right hj0]
  have hfb2 : fb M2.heap wbody = fb M.heap wbody :=
      by rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hj2]
  -- the frame `X_LIST` is fixed
  have hU2 : ∀ j, Used M.heap M.top.toNat j → Used M2.heap M2.top.toNat j := fun j hj =>
    ⟨hj.1, by rw [hM2t]; have := hj.2.1; omega, by
      rw [hg2]
      by_cases e : j = L
      · rw [ite_eq_left e]; exact hKL.ne_zero
      · rw [ite_eq_right e, hg1, ite_eq_right (fun (e' : j = Fresh M 0) => hTn (e' ▸ hj))]
        exact hj.2.2⟩
  have hTU2 : Used M2.heap M2.top.toNat (Fresh M 0) :=
    ⟨hT1.2.1, by rw [hM2t]; exact hT1.2.2.1, by
      rw [hg2, ite_eq_right (Ne.symm hLT)]; exact hT1.2.2.2⟩
  have X3' : XExt m0 (allocSlot M2 (mkKind K_FRAME X_LIST 0) (ref f) (fb M2.heap wbody)
      (ref (Fresh M 0)) M.env) :=
    X2.alloc hsp2 (NewKind.frame _ _) _ _ _ _ (FixedSlot.frame (by decide)
      (anchored_used X2.inv (hU2 f hfU))
      (by rw [hfb2]; exact (pair_words hd).2.1.anchored.mono fun j hj => hU2 j (hj.mono htc))
      (anchored_used X2.inv hTU2) (hsc.anchored.mono hU2))
  have X3 : XExt m0 M3 := by rw [hM3e]; exact X3'.upd _ _ _ _ _ _
  have hfb3 : fb M3.heap wbody = fb M.heap wbody := by
    rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hag j hju (hnL j hjp)]
  have hM3env : M3.env = M.env := by
    rw [hM3e]; show (allocSlot M2 _ _ _ _ _).env = _; rw [allocSlot_ok X2.inv hsp2]; exact hM2env
  have hM3k : M3.k = ref (Fresh M 1) := by rw [hM3e]
  have hroomW : room M3 + 2 = room M := by rw [hroom3, hroom2, hroom1]; omega
  have htopW : M.top.toNat ≤ M3.top.toNat := by have := htop3; rw [hM2t] at this; omega
  have hpb3 : isPair M2.heap wbody = true := by
    rw [hoj.1] at hpb ⊢; unfold isPair isKind kindAt at hpb ⊢
    rw [slotAt_ref _ hoj.lt] at hpb ⊢
    rw [hj2]; exact hpb
  have hSB : startBody M (ref L) wbody kwc = { M3 with x := fa M3.heap wbody, mode := EXPAND } := by
    subst hM3 hM2 hM1
    unfold startBody
    rw [ite_eq_left hpb]
    dsimp only
    unfold startList
    rw [ite_eq_left hpb3]
  have hdsM : DataSame M.heap M3.heap tc := hds _ htc
  obtain ⟨heM, hmM, -⟩ := pair_words hd
  have hsubW : (footList M3.heap (fa M3.heap wbody) e ++
      footList M3.heap (fb M.heap wbody) more).Sublist
      (footList M.heap wbody (.pair e more)) := by
    rw [(pair_same hd hdsM).1, heM.footList_same hdsM, hmM.footList_same hdsM]
    exact footList_parts_sublist _ _ _ _
  refine ⟨_, hSB, ⟨X3.upd _ _ _ _ _ _, rfl, ?_, ?_, ?_, hM3k, ?_, ?_, ?_, ?_, ?_, Ne.symm hT01,
    htree.sublist hsubW⟩, ?_, fun i hi hiL => hag i hi hiL, htopW, hroomW, hM3env, hLT, hLT1,
    hsubW⟩
  · exact he3
  · show DatumRep M3.heap tc (fb M.heap wbody) more
    rw [← hfb3]; exact hm3
  · show ScopeRep M3.heap M3.top.toNat M3.env σ
    rw [hM3env]; exact (hsc.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _) htopW
  · show M3.heap[Fresh M 1]! = _
    rw [hgW, ite_eq_left rfl, hfb2, hM3env]
  · show (M3.heap[Fresh M 0]!).kind = _
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hLT), ite_eq_left rfl]
  · show (M3.heap[Fresh M 0]!).b = _
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hLT), ite_eq_left rfl]
  · exact hT3
  · refine hT1.mono (by rw [← hM2t]; exact htop3) ?_
    show kindByte (M3.heap[Fresh M 0]!).kind = _
    rw [hgW, ite_eq_right hT01, ite_eq_right (Ne.symm hLT), ite_eq_left rfl, hg1, ite_eq_left rfl]
  · show M3.heap[L]! = _
    rw [hgW, ite_eq_right hLT1, ite_eq_left rfl]

theorem startBody_full {t0 tc : Nat} {m0 M : Machine} {L : Nat} {la lb lc ld wbody kwc : UInt64}
    {e more : Datum} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (hLn : NewIn m0 M L) (hL : M.heap[L]! = ⟨codeKind C_LAMBDA, la, lb, lc, ld⟩)
    (htc : tc ≤ M.top.toNat) (hd : DatumRep M.heap tc wbody (.pair e more)) (hroom : room M < 2) :
    Spent t0 m0 (startBody M (ref L) wbody kwc) := by
  have hm := hx.inv
  obtain ⟨-, -, hpb⟩ := pair_words hd
  unfold startBody
  rw [ite_eq_left hpb]
  dsimp only
  by_cases h0 : room M = 0
  · exact spent_startList ((Spent.of_full hx ht0 hns h0 _ _ _ _ _).setC _ _) _ _
  · have hsp : 0 < room M := by omega
    have hL61 : L < 2 ^ 61 := by have := hLn.2.2.1; have := hm.top_lt; omega
    have X1 : XExt m0 (node M C_CHAIN 0 NONE 0) := hx.alloc hsp (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
    have hTn : ¬ Used M.heap M.top.toNat (Fresh M 0) := fresh_not_used hm 0
    have hT1 : Used (node M C_CHAIN 0 NONE 0).heap (node M C_CHAIN 0 NONE 0).top.toNat
        (Fresh M 0) :=
      (allocSlot_used hm hsp (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ _).mpr
        (Or.inr rfl)
    have hv1 : Anchored (node M C_CHAIN 0 NONE 0).heap (node M C_CHAIN 0 NONE 0).top.toNat
        (node M C_CHAIN 0 NONE 0).val := by
      rw [show (node M C_CHAIN 0 NONE 0).val = ref (Fresh M 0) from allocSlot_val hm hsp _ _ _ _ _]
      exact anchored_used X1.inv hT1
    have hLT : L ≠ Fresh M 0 := fun e => hTn (e ▸ hLn.2)
    have hL1 : (node M C_CHAIN 0 NONE 0).heap[L]! = ⟨codeKind C_LAMBDA, la, lb, lc, ld⟩ := by
      unfold node; rw [allocSlot_get hm hsp, ite_eq_right hLT, hL]
    have hLn1 : NewIn m0 (node M C_CHAIN 0 NONE 0) L :=
      hLn.mono (allocSlot_top_le hm _ _ _ _ _) (by rw [hL1, hL])
    have X2 : XExt m0 (setC (node M C_CHAIN 0 NONE 0) (ref L) (node M C_CHAIN 0 NONE 0).val) := by
      rw [setC_eq _ hL61, hL1]
      exact X1.write hLn1 _ (NewKind.code _) (FixedSlot.setC ((X1.fixed L hLn1).of_eq hL1) hv1)
    have hr2 : room (setC (node M C_CHAIN 0 NONE 0) (ref L) (node M C_CHAIN 0 NONE 0).val) = 0 := by
      rw [setC_eq _ hL61]; show room (node M C_CHAIN 0 NONE 0) = 0
      unfold node; rw [allocSlot_room hm hsp]; omega
    unfold startList
    split
    · exact (spent_pushFrame X2 ht0 hns hr2 _ _ _ _).upd _ _ _ _ _ _
    · rename_i hnp
      exfalso; apply hnp
      have hLsz : L < (node M C_CHAIN 0 NONE 0).heap.size := lt_size_of_kind hLn1.2.2.2
      have hds : DataSame M.heap (setC (node M C_CHAIN 0 NONE 0) (ref L)
          (node M C_CHAIN 0 NONE 0).val).heap tc := fun i hi hk' => by
        have hiu := hi.mono htc
        have hiL : i ≠ L := fun e => by
          rw [e, hL, kindByte_codeKind _ (by decide)] at hk'
          rcases hk' with ⟨h1, _⟩ | h2
          · exact h1 rfl
          · have := congrArg kindByte h2
            rw [kindByte_codeKind _ (by decide), kindByte_frame _ _ (by decide)] at this
            exact absurd this (by decide)
        have hi0 : i ≠ Fresh M 0 := fun e => hTn (e ▸ hiu)
        rw [setC_eq _ hL61]
        show ((node M C_CHAIN 0 NONE 0).heap.set! L _)[i]! = _
        rw [set_get hLsz, ite_eq_right hiL]
        unfold node; rw [allocSlot_get hm hsp, ite_eq_right hi0]
      rw [isPair_datum (hd.same hds)]; rfl

/-! ## The lambda node of a body -/

/-- A lambda node whose field `c`, its one traced field, refers to no slot or to a slot in use. -/
theorem lam_fixed {h : Array Slot} {t : Nat} {na c : UInt64} (hc : Anchored h t c) :
    FixedSlot h t ⟨codeKind C_LAMBDA, na, 0, c, 0⟩ :=
  FixedSlot.mk' (FixedKind.code _) (fun ht => absurd ht (by unfold Traced; decide))
    (fun _ => Anchored.zero) (fun _ => hc) (fun _ => Anchored.zero)

/-- A successful allocation of a code node, a fixed slot. -/
theorem node_spec {m0 M : Machine} (hx : XExt m0 M) (h : 0 < room M) (sub a b c : UInt64)
    (hsub : sub < 256) (hf : FixedSlot M.heap M.top.toNat ⟨codeKind sub, a, b, c, 0⟩) :
    XExt m0 (node M sub a b c) ∧ (node M sub a b c).val = ref (Fresh M 0) ∧
      (node M sub a b c).heap[Fresh M 0]! = ⟨codeKind sub, a, b, c, 0⟩ ∧
      NewIn m0 (node M sub a b c) (Fresh M 0) ∧ Agree M (node M sub a b c) ∧
      Regs M (node M sub a b c) ∧ room (node M sub a b c) + 1 = room M ∧
      ¬ Used M.heap M.top.toNat (Fresh M 0) ∧
      (∀ i, i ≠ Fresh M 0 → (node M sub a b c).heap[i]! = M.heap[i]!) ∧
      1 ≤ Fresh M 0 ∧ Fresh M 0 < 2 ^ 24 := by
  have hm := hx.inv
  have hs' : sub < 65536 := by have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega
  have hkb : kindByte (codeKind sub) ≠ 0 := by rw [kindByte_codeKind _ hs']; decide
  refine ⟨hx.alloc h (NewKind.code _ hs') _ _ _ _ hf, allocSlot_val hm h _ _ _ _ _, by
    show (allocSlot M _ _ _ _ _).heap[Fresh M 0]! = _; rw [allocSlot_get hm h, ite_eq_left rfl],
    ⟨fun hu => fresh_not_used hm 0 (hx.used hu), (allocSlot_used hm h hkb _ _ _ _ _).mpr (Or.inr
        rfl)⟩,
    ⟨fun i hi => allocSlot_get_used hm _ _ _ _ _ hi, allocSlot_top_le hm _ _ _ _ _⟩,
    Regs.alloc hm h _ _ _ _ _, by
    show room (allocSlot M _ _ _ _ _) + 1 = _; rw [allocSlot_room hm h]; omega,
    fresh_not_used hm 0, fun i hi => by
    show (allocSlot M _ _ _ _ _).heap[i]! = _; rw [allocSlot_get hm h, ite_eq_right hi],
    fresh_pos hm 0, by have := fresh_lt_cap hm h; have := hm.cap_le; omega⟩

/-- The writes of the frame `X_LETREC` at the end of the bindings. -/
theorem frame_writes {M : Machine} {f : Nat} {kind0 a1 b1 c1 d1 sub cw' dw' : UInt64}
    (hf61 : f < 2 ^ 61) (hsz : f < M.heap.size) (hf : M.heap[f]! = ⟨kind0, a1, b1, c1, d1⟩) :
    setD (setC (setCount M (ref f) sub 1) (ref f) cw') (ref f) dw' =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, cw', dw'⟩ } := by
  have h1 : setCount M (ref f) sub 1 =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, c1, d1⟩ } := by
    rw [setCount_eq _ hf61, hf]
  have h2 : setC { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, c1, d1⟩ } (ref f)
      cw' =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, cw', d1⟩ } := by
    rw [setC_eq _ hf61]
    show { M with heap := (M.heap.set! f _).set! f ⟨((M.heap.set! f _)[f]!).kind,
      ((M.heap.set! f _)[f]!).a, ((M.heap.set! f _)[f]!).b, cw', ((M.heap.set! f _)[f]!).d⟩ } = _
    rw [set_get hsz, ite_eq_left rfl]
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
  have h3 : setD { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, cw', d1⟩ } (ref f)
      dw' =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, cw', dw'⟩ } := by
    rw [setD_eq _ hf61]
    show { M with heap := (M.heap.set! f _).set! f ⟨((M.heap.set! f _)[f]!).kind,
      ((M.heap.set! f _)[f]!).a, ((M.heap.set! f _)[f]!).b, ((M.heap.set! f _)[f]!).c, dw'⟩ } = _
    rw [set_get hsz, ite_eq_left rfl]
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
  rw [h1, h2, h3]

/-- The writes of the frame `X_LET` at the end of the bindings. -/
theorem frame_writes_d {M : Machine} {f : Nat} {kind0 a1 b1 c1 d1 sub dw' : UInt64}
    (hf61 : f < 2 ^ 61) (hsz : f < M.heap.size) (hf : M.heap[f]! = ⟨kind0, a1, b1, c1, d1⟩) :
    setD (setCount M (ref f) sub 1) (ref f) dw' =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, c1, dw'⟩ } := by
  have h1 : setCount M (ref f) sub 1 =
      { M with heap := M.heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, c1, d1⟩ } := by
    rw [setCount_eq _ hf61, hf]
  rw [h1, setD_eq _ hf61]
  show { M with heap := (M.heap.set! f _).set! f ⟨((M.heap.set! f _)[f]!).kind,
    ((M.heap.set! f _)[f]!).a, ((M.heap.set! f _)[f]!).b, ((M.heap.set! f _)[f]!).c, dw'⟩ } = _
  rw [set_get hsz, ite_eq_left rfl]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

theorem ExpRegs.of_common {m P W : Machine} (h1 : ExpRegs m P) (h2 : ExpRegs m W) : ExpRegs P W :=
    by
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

/-- A walk restated from a later start `P` of the same expansion, which holds every slot in use
that the walk keeps and none of the walk's two slots. -/
theorem walkAt_rebase {tc : Nat} {m0 P W : Machine} {g C : Nat} {K wrest : UInt64} {e more : Datum}
    {σ : List Var} (hw : WalkAt tc m0 W g C K wrest e more σ) (hxP : XExtK m0 P)
    (hag : ∀ i, Used P.heap P.top.toNat i → W.heap[i]! = P.heap[i]!)
    (htop : P.top.toNat ≤ W.top.toNat) (hgP : ¬ Used P.heap P.top.toNat g)
    (hCP : ¬ Used P.heap P.top.toNat C) : WalkAt tc P W g C K wrest e more σ :=
  ⟨⟨hw.ext.inv, hw.ext.live, htop, hag,
    fun i hi => hw.ext.kinds i ⟨fun hu => hi.1 (hxP.used hu), hi.2⟩,
    ExpRegs.of_common hxP.regs hw.ext.regs⟩, hw.mode, hw.x, hw.rest, hw.scope, hw.k, hw.frame,
    hw.cell, hw.cellb, ⟨hgP, hw.f_new.2⟩, ⟨hCP, hw.c_new.2⟩, hw.fc, hw.tree⟩

/-- The start `M` with the slot `L` replaced and the registers `x` and `env` set. -/
def rebaseM (M : Machine) (L : Nat) (s : Slot) (X E : UInt64) : Machine :=
  { M with heap := M.heap.set! L s, x := X, env := E }

/-- The rebased start `P` of a walk extends `m` along successful steps but for the lambda node at
slot `L`, whose field `c` refers to the walk's first cell `C`, which is not in use at `P`: the
other slots allocated since `m` are fixed, and the lambda node is fixed in every arena in which `C`
is in use. -/
structure RebaseExt (m P : Machine) (L C : Nat) : Prop where
  ext : XExtK m P
  fixed : ∀ i, NewIn m P i → i ≠ L → SlotFixed P.heap P.top.toNat i
  lam : ∀ h t, Used h t C → FixedSlot h t P.heap[L]!

/-- The slots allocated since `m` at a machine `W` after the rebased start `P` are fixed when `W`
keeps the slots in use at `P`, its own new slots are fixed, and `C` is in use. -/
theorem RebaseExt.fixed_end {m P W : Machine} {L C : Nat} (hr : RebaseExt m P L C)
    (htop : P.top.toNat ≤ W.top.toNat)
    (hag : ∀ i, Used P.heap P.top.toNat i → W.heap[i]! = P.heap[i]!)
    (hfix : ∀ i, NewIn P W i → SlotFixed W.heap W.top.toNat i) (hC : Used W.heap W.top.toNat C) :
    ∀ i, NewIn m W i → SlotFixed W.heap W.top.toNat i := by
  have hU : ∀ j, Used P.heap P.top.toNat j → Used W.heap W.top.toNat j := fun j hj =>
    ⟨hj.1, by have := hj.2.1; omega, by rw [hag j hj]; exact hj.2.2⟩
  intro i hi
  by_cases hP : Used P.heap P.top.toNat i
  · by_cases e : i = L
    · subst e
      show FixedSlot _ _ _
      rw [hag i hP]; exact hr.lam _ _ hC
    · exact (hr.fixed i ⟨hi.1, hP⟩ e).mono hU (hag i hP)
  · exact hfix i ⟨hP, hi.2⟩

/-- A machine that extends the rebased start `P` along successful steps, with `C` in use, extends
`m`. -/
theorem RebaseExt.trans {m P W : Machine} {L C : Nat} (hr : RebaseExt m P L C) (hx : XExt P W)
    (hC : Used W.heap W.top.toNat C) : XExt m W := by
  refine ⟨hx.inv, hx.live, le_trans hr.ext.top hx.top, fun i hi => ?_, fun i hi => ⟨?_,
    hr.fixed_end hx.top hx.agree hx.fixed hC i hi⟩, hr.ext.regs.trans hx.regs⟩
  · rw [hx.agree i (hr.ext.used hi), hr.ext.agree i hi]
  · by_cases hP : Used P.heap P.top.toNat i
    · rw [hx.agree i hP]; exact hr.ext.kinds i ⟨hi.1, hP⟩
    · exact (hx.kinds i ⟨hP, hi.2⟩).1

/-- A slot in use in `M` that has no new kind was in use at the start, with the same contents. -/
theorem backUsedK {m M : Machine} (hx : XExtK m M) {i : Nat} (hU : Used M.heap M.top.toNat i)
    (hk : ¬ NewKind (M.heap[i]!).kind) : Used m.heap m.top.toNat i ∧ M.heap[i]! = m.heap[i]! := by
  by_cases hu : Used m.heap m.top.toNat i
  · exact ⟨hu, hx.agree i hu⟩
  · exact absurd (hx.kinds i ⟨hu, hU⟩) hk

/-- A symbol in use after steps that extend `m` (`XExtK`) was in use at `m`. -/
theorem symAt_backK {m M : Machine} (hx : XExtK m M) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt M.heap M.top.toNat w i s) : SymAt m.heap m.top.toNat w i s := by
  obtain ⟨hu, e⟩ := backUsedK hx hs.used
    (not_newKind hs.2.1.kindByte (by decide) (by decide) (by decide))
  refine hs.transfer ⟨hu.2.1, by rw [e], by rw [← e]; exact hs.2.1⟩ fun k hk hkk => ?_
  obtain ⟨hu', e'⟩ := backUsedK hx hk (by
    rcases hkk with hkk | hkk
    · exact not_newKind hkk (by decide) (by decide) (by decide)
    · exact not_newKind (k := K_CHUNK)
        (by rw [hkk]; exact kindByte_mkKind (by decide) (by decide)) (by decide) (by decide)
        (by decide))
  exact ⟨hu'.2.1, e'.symm⟩

/-- `SymsUnique.ext` for steps that extend `m` in the sense of `XExtK`. -/
theorem symsUnique_extK {m M : Machine} (hu : SymsUnique m.heap m.top.toNat) (hx : XExtK m M) :
    SymsUnique M.heap M.top.toNat :=
  fun i j s hi hj => hu i j s (symAt_backK hx hi) (symAt_backK hx hj)

/-- The lambda node of a body at the slot of the next allocation, the frame `f` with the count 1
and the fields `c'` and `d'`, which refer to no slot or to slots in use after the node, the scope
`e'`, then the start of the body, whose representation has no repeats. -/
theorem lam_body {t0 tc : Nat} {m0 M1 : Machine} {f : Nat}
    {sub a1 b1 c1 d1 c' d' na e' wbody kwc : UInt64} {body : Datum} {σ' : List Var} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M1) (hk : M1.k = ref f) (hfn : NewIn m0 M1 f)
    (hf : M1.heap[f]! = ⟨mkKind K_FRAME sub 0, a1, b1, c1, d1⟩) (hsub : sub < 256)
    (hsubs : sub ≠ X_SCOPE) (htc : tc ≤ M1.top.toNat) (hwbody : DatumRep M1.heap tc wbody body)
    (hsc : ScopeRep M1.heap M1.top.toNat e' σ') (hsp1 : 0 < room M1)
    (hc' : Anchored (node M1 C_LAMBDA na 0 NONE).heap (node M1 C_LAMBDA na 0 NONE).top.toNat c')
    (hd' : Anchored (node M1 C_LAMBDA na 0 NONE).heap (node M1 C_LAMBDA na 0 NONE).top.toNat d')
    (M3 : Machine) (hM3 : M3 = { node M1 C_LAMBDA na 0 NONE with
      heap := (node M1 C_LAMBDA na 0 NONE).heap.set! f ⟨mkKind K_FRAME sub 1, a1, b1, c', d'⟩ })
    (htree : (footList M1.heap wbody body).Nodup) :
    (Spent t0 m0 (startBody { M3 with env := e' } (ref (Fresh M1 0)) wbody kwc) ∧ room M1 < 3) ∨
    (∃ Mx, startBody { M3 with env := e' } (ref (Fresh M1 0)) wbody kwc =
      syntaxError Mx M_BADFORM kwc ∧ XExt m0 Mx ∧ (∀ a d, body ≠ .pair a d) ∧
      room Mx + 1 = room M1) ∨
    (∃ e more W g C, body = .pair e more ∧
      startBody { M3 with env := e' } (ref (Fresh M1 0)) wbody kwc = W ∧
      WalkAt tc m0 W g C (ref f) (fb M1.heap wbody) e more σ' ∧
      (footList W.heap W.x e ++ footList W.heap (fb M1.heap wbody) more).Sublist
        (footList M1.heap wbody (.pair e more)) ∧
      W.heap[f]! = ⟨mkKind K_FRAME sub 1, a1, b1, c', d'⟩ ∧
      W.heap[Fresh M1 0]! = ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ ∧ NewIn m0 W (Fresh M1 0) ∧
      Fresh M1 0 ≠ C ∧ Fresh M1 0 ≠ g ∧ Fresh M1 0 ≠ f ∧
      (∀ i, Used M1.heap M1.top.toNat i → i ≠ f → W.heap[i]! = M1.heap[i]!) ∧
      (∀ i, Used M1.heap M1.top.toNat i → i ≠ C ∧ i ≠ g ∧ i ≠ Fresh M1 0) ∧
      M1.top.toNat ≤ W.top.toNat ∧ room W + 3 = room M1 ∧
      ∀ X E, RebaseExt m0 (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ X E)
          (Fresh M1 0) C ∧
        Anchored (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ X E).heap
          (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ X E).top.toNat
          (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ X E).k ∧
        WalkAt tc (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref C, 0⟩ X E) W g C (ref f)
          (fb M1.heap wbody) e more σ') := by
  have hm1 := hx.inv
  have hsub' : sub < 65536 := by have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; have := hm1.top_lt; omega
  have hTn : ¬ Used M1.heap M1.top.toNat (Fresh M1 0) := fresh_not_used hm1 0
  have hfT : f ≠ Fresh M1 0 := fun e => hTn (e ▸ hfn.2)
  obtain ⟨X2, hM2v, hg2L, hL2, hag12, hrg12, hroom2, -, hoth2, hLpos, hL24⟩ :=
    node_spec hx hsp1 C_LAMBDA na 0 NONE (by decide) (lam_fixed Anchored.none)
  generalize hM2 : node M1 C_LAMBDA na 0 NONE = M2 at *
  have hf2 : M2.heap[f]! = ⟨mkKind K_FRAME sub 0, a1, b1, c1, d1⟩ := by rw [hoth2 f hfT, hf]
  have hfn2 : NewIn m0 M2 f := hfn.mono hag12.2 (by rw [hf2, hf])
  have hfsz2 : f < M2.heap.size := lt_size_of_kind hfn2.2.2.2
  have X3 : XExt m0 M3 := by
    rw [hM3]
    exact X2.write hfn2 _ (NewKind.frame _ _ hsub') (FixedSlot.setD (FixedSlot.setC
      (FixedSlot.recount (by decide) hsub (by decide) (FixedKind.frame _ _ hsub')
        ((X2.fixed f hfn2).of_eq hf2)) hc') hd')
  have hg3 : ∀ i, M3.heap[i]! = if i = f then ⟨mkKind K_FRAME sub 1, a1, b1, c', d'⟩
      else M2.heap[i]! := fun i => by rw [hM3]; exact set_get hfsz2 _ i
  have hroom3 : room M3 = room M2 := by rw [hM3]; rfl
  have htop3 : M3.top = M2.top := by rw [hM3]
  obtain ⟨H2, T2, V2, F2, N2, hM2e⟩ := hrg12
  have hM3k : M3.k = ref f := by rw [hM3, hM2e]; exact hk
  -- the machine of the body
  obtain ⟨M5, hM5⟩ : ∃ M', M' = { M3 with env := e' } := ⟨_, rfl⟩
  rw [← hM5]
  have X5 : XExt m0 M5 := by rw [hM5]; exact X3.upd _ _ _ _ _ _
  have hM5k : M5.k = ref f := by rw [hM5]; exact hM3k
  have hM5h : M5.heap = M3.heap := by rw [hM5]
  have hM5t : M5.top = M2.top := by rw [hM5, htop3]
  have hroom5 : room M5 = room M2 := by rw [hM5]; exact hroom3
  have hL5 : M5.heap[Fresh M1 0]! = ⟨codeKind C_LAMBDA, na, 0, NONE, 0⟩ := by
    rw [hM5h, hg3, ite_eq_right (Ne.symm hfT), hg2L]
  have hLn5 : NewIn m0 M5 (Fresh M1 0) := hL2.mono (by rw [hM5t]) (by rw [hL5, hg2L])
  have hagM5 : ∀ i, Used M1.heap M1.top.toNat i → i ≠ f → M5.heap[i]! = M1.heap[i]! :=
    fun i hi hif => by
      have hiL : i ≠ Fresh M1 0 := fun e => hTn (e ▸ hi)
      rw [hM5h, hg3, ite_eq_right hif, hoth2 i hiL]
  have hnf : ∀ i, ((kindByte (M1.heap[i]!).kind ≠ K_CODE ∧ kindByte (M1.heap[i]!).kind ≠ K_FRAME) ∨
      (M1.heap[i]!).kind = mkKind K_FRAME X_SCOPE 0) → i ≠ f := by
    intro i hk' e
    rw [e, hf] at hk'
    rcases hk' with ⟨_, h2⟩ | h2
    · exact h2 (kindByte_frame _ _ hsub')
    · have := congrArg subOf h2
      rw [subOf_frame _ _ hsub, subOf_frame _ _ (by decide)] at this
      exact hsubs this
  have hds : ∀ t, t ≤ M1.top.toNat → DataSame M1.heap M5.heap t := fun t ht i hi hk' =>
    hagM5 i (hi.mono ht) (hnf i hk')
  have hsc5 : ScopeRep M5.heap M5.top.toNat M5.env σ' := by
    rw [show M5.env = e' by rw [hM5]]
    exact (hsc.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _)
      (by rw [hM5t]; exact hag12.2)
  have hwbody5 : DatumRep M5.heap tc wbody body := hwbody.same (hds _ htc)
  have htc5 : tc ≤ M5.top.toNat := by rw [hM5t]; have := hag12.2; omega
  have hfu5 : Used M5.heap M5.top.toNat f :=
    ⟨hfn.2.1, by rw [hM5t]; have := hfn2.2.2.1; omega, by
      rw [hM5h, hg3, ite_eq_left rfl, kindByte_frame _ _ hsub']; decide⟩
  by_cases hbp : ∃ e more, body = .pair e more
  · obtain ⟨e, more, rfl⟩ := hbp
    have hfb5 : fb M5.heap wbody = fb M1.heap wbody := by
      obtain ⟨j, nj, hoj, hkj, -, -⟩ := hwbody.pair_inv
      have hjp : ((kindByte (M1.heap[j]!).kind ≠ K_CODE ∧ kindByte (M1.heap[j]!).kind ≠ K_FRAME) ∨
          (M1.heap[j]!).kind = mkKind K_FRAME X_SCOPE 0) :=
        Or.inl ⟨by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide,
          by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide⟩
      have hju : Used M1.heap M1.top.toNat j := (hoj.used (by
        rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
      rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hagM5 j hju (hnf j hjp)]
    have hfoot5 : footList M5.heap wbody (.pair e more) = footList M1.heap wbody (.pair e more) :=
      hwbody.footList_same (hds _ htc)
    by_cases hr5 : 2 ≤ room M5
    · obtain ⟨W, hW, hwalk, hWL, hagW, htopW, hroomW, henvW, hLC, hLg, hsubW⟩ :=
        startBody_good (kwc := kwc) X5 hM5k hfu5 hLn5 hL5 htc5 hwbody5 hsc5 hr5
          (by rw [hfoot5]; exact htree)
      have hfr : ∀ i, Used M1.heap M1.top.toNat i → i ≠ Fresh M5 0 ∧ i ≠ Fresh M5 1 ∧
          i ≠ Fresh M1 0 := by
        intro i hi
        have hiL : i ≠ Fresh M1 0 := fun e => hTn (e ▸ hi)
        by_cases hif : i = f
        · subst hif
          refine ⟨fun e => ?_, fun e => ?_, hiL⟩
          · have h1 := hwalk.cell
            rw [← e, hagW _ hfu5 hfT, hM5h, hg3, ite_eq_left rfl] at h1
            have := congrArg kindByte h1
            rw [kindByte_codeKind _ (by decide), kindByte_frame _ _ hsub'] at this
            exact absurd this (by decide)
          · have h1 := hwalk.frame
            rw [← e, hagW _ hfu5 hfT, hM5h, hg3, ite_eq_left rfl] at h1
            have h3 := congrArg (fun s : Slot => countOf s.kind) h1
            simp only [countOf_frame sub 1 hsub', countOf_frame X_LIST 0] at h3
            exact absurd h3 (by decide)
        · have hi5 : Used M5.heap M5.top.toNat i :=
            ⟨hi.1, by rw [hM5t]; have := hi.2.1; have := hag12.2; omega, by
              rw [hagM5 i hi hif]; exact hi.2.2⟩
          exact ⟨fun e => fresh_not_used X5.inv 0 (e ▸ hi5), fun e => fresh_not_used X5.inv 1 (e ▸
              hi5),
            hiL⟩
      refine Or.inr (Or.inr ⟨e, more, W, _, _, rfl, hW, hfb5 ▸ hwalk,
        by rw [← hfb5, ← hfoot5]; exact hsubW, ?_, hWL,
        hLn5.mono htopW (by rw [hWL, hL5]), hLC, hLg, Ne.symm hfT, fun i hi hif => ?_, hfr,
        by have := hag12.2; rw [hM5t] at htopW; omega, by omega, fun X E => ?_⟩)
      rotate_right
      · -- the walk from the start with the lambda node in its final state
        have hL3 : M3.heap[Fresh M1 0]! = ⟨codeKind C_LAMBDA, na, 0, NONE, 0⟩ := by
          rw [← hM5h]; exact hL5
        have hLsz : Fresh M1 0 < M3.heap.size := lt_size_of_kind (by rw [hL3]; exact
          (NewKind.code C_LAMBDA).ne_zero)
        have hgP : ∀ i, (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩
            X E).heap[i]! = if i = Fresh M1 0 then ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩
            else M5.heap[i]! := fun i => by
          show (M3.heap.set! _ _)[i]! = _
          rw [set_get hLsz, hM5h]
        have hPt : (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩
            X E).top = M5.top := by rw [hM5]; rfl
        have hL3n : NewIn m0 M3 (Fresh M1 0) := by
          have := hLn5; unfold NewIn at this ⊢; rw [hM5h, hM5t] at this; rw [htop3]; exact this
        have hxP : XExtK m0 (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩
            X E) := by
          refine ⟨(inv_set X3.inv (not_free_of_kind X3.inv hL3n.2.2.2)
            (fun _ => (NewKind.code C_LAMBDA).2)).of_eq rfl rfl rfl rfl rfl rfl, X3.live,
            X3.top, fun i hi => ?_, fun i hi => ?_, X3.regs.trans rfl⟩
          · have hiL : i ≠ Fresh M1 0 := fun e => hL3n.1 (e ▸ hi)
            show (M3.heap.set! _ _)[i]! = _
            rw [set_get hLsz, ite_eq_right hiL]; exact X3.agree i hi
          · show NewKind ((M3.heap.set! _ _)[i]!).kind
            rw [set_get hLsz]
            by_cases e : i = Fresh M1 0
            · rw [ite_eq_left e]; exact NewKind.code C_LAMBDA
            · rw [ite_eq_right e]
              refine (X3.kinds i ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩).1
              have := hi.2.2.2
              change kindByte ((M3.heap.set! _ _)[i]!).kind ≠ 0 at this
              rwa [set_get hLsz, ite_eq_right e] at this
        have hC61 : Fresh M5 0 < 2 ^ 61 := by
          have := hwalk.c_new.2.2.1; have := hwalk.ext.inv.top_lt; omega
        have hU3 : ∀ j, Used M3.heap M3.top.toNat j → Used (rebaseM M3 (Fresh M1 0)
            ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩ X E).heap (rebaseM M3 (Fresh M1 0)
            ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩ X E).top.toNat j := fun j hj => by
          refine ⟨hj.1, hj.2.1, ?_⟩
          show kindByte ((M3.heap.set! _ _)[j]!).kind ≠ 0
          rw [set_get hLsz]
          by_cases e : j = Fresh M1 0
          · rw [ite_eq_left e]; exact (NewKind.code C_LAMBDA).ne_zero
          · rw [ite_eq_right e]; exact hj.2.2
        have hrP : RebaseExt m0
            (rebaseM M3 (Fresh M1 0) ⟨codeKind C_LAMBDA, na, 0, ref (Fresh M5 0), 0⟩ X E)
            (Fresh M1 0) (Fresh M5 0) := by
          refine ⟨hxP, fun i hi hiL => ?_, fun h t hu => ?_⟩
          · have h3 := hi.2.2.2
            change kindByte ((M3.heap.set! _ _)[i]!).kind ≠ 0 at h3
            rw [set_get hLsz, ite_eq_right hiL] at h3
            exact (X3.fixed i ⟨hi.1, hi.2.1, hi.2.2.1, h3⟩).mono hU3
              (by show (M3.heap.set! _ _)[i]! = _; rw [set_get hLsz, ite_eq_right hiL])
          · show FixedSlot h t ((M3.heap.set! _ _)[Fresh M1 0]!)
            rw [set_get hLsz, ite_eq_left rfl]
            exact lam_fixed (anchored_ref hu hC61)
        have hfu3 : Used M3.heap M3.top.toNat f :=
          ⟨hfn.2.1, by rw [htop3]; have := hfn2.2.2.1; omega, by
            rw [hg3, ite_eq_left rfl, kindByte_frame _ _ hsub']; decide⟩
        refine ⟨hrP, by show Anchored _ _ M3.k; rw [hM3k]; exact anchored_used hxP.inv (hU3 f hfu3),
          walkAt_rebase (hfb5 ▸ hwalk) hxP (fun i hi => ?_) (by rw [hPt]; exact htopW)
          (fun hu => ?_) (fun hu => ?_)⟩
        · by_cases e : i = Fresh M1 0
          · rw [e, hWL, hgP, ite_eq_left rfl]
          · have hi5 : Used M5.heap M5.top.toNat i := by
              have h3 := hi.2.2
              rw [hgP, ite_eq_right e] at h3
              exact ⟨hi.1, by rw [← hPt]; exact hi.2.1, h3⟩
            rw [hagW i hi5 e, hgP, ite_eq_right e]
        · have e : Fresh M5 1 ≠ Fresh M1 0 := fun e' => hLg e'.symm
          have h3 := hu.2.2
          rw [hgP, ite_eq_right e] at h3
          exact fresh_not_used X5.inv 1 ⟨hu.1, by rw [← hPt]; exact hu.2.1, h3⟩
        · have e : Fresh M5 0 ≠ Fresh M1 0 := fun e' => hLC e'.symm
          have h3 := hu.2.2
          rw [hgP, ite_eq_right e] at h3
          exact fresh_not_used X5.inv 0 ⟨hu.1, by rw [← hPt]; exact hu.2.1, h3⟩
      · rw [hagW f hfu5 hfT, hM5h, hg3, ite_eq_left rfl]
      · have hi5 : Used M5.heap M5.top.toNat i :=
          ⟨hi.1, by rw [hM5t]; have := hi.2.1; have := hag12.2; omega, by
            rw [hagM5 i hi hif]; exact hi.2.2⟩
        have hiL : i ≠ Fresh M1 0 := fun e => hTn (e ▸ hi)
        rw [hagW i hi5 hiL, hagM5 i hi hif]
    · exact Or.inl ⟨startBody_full ht0 hns X5 hLn5 hL5 htc5 hwbody5 (by omega), by omega⟩
  · exact Or.inr (Or.inl ⟨M5, startBody_bad hwbody5 fun a d e => hbp ⟨a, d, e⟩, X5,
      fun a d e => hbp ⟨a, d, e⟩, by omega⟩)

/-! ## The frame `X_LET` after the bindings -/

theorem retLet_zero_eq {M : Machine} {f : Nat} {link form cw env0 : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LET 0, link, form, cw, env0⟩) :
    retLet M =
      let n := listLength M.heap (fa M.heap (fb M.heap form))
      let m := scopeWithBindings M env0 (fa M.heap (fb M.heap form)) n
      let scope := m.val
      let m := node m C_LAMBDA n 0 NONE
      let lam := m.val
      let m := setD (setCount m (ref f) X_LET 1) (ref f) lam
      startBody { m with env := scope } lam (fb M.heap (fb M.heap form)) KW_LET := by
  have hc : countOf (mkKind K_FRAME X_LET 0) = 0 := countOf_frame _ _
  unfold retLet
  simp only [hk, slotAt_ref _ hf61, hf, hc, beq_self_eq_true, ite_true]

/-- `retLet` after the bindings: the scope of the variables, the lambda node of the body at slot
`L`, the frame's count 1 and the node in its field `d`, then the start of the body, whose
representation is a part of the form's. -/
theorem retLet_zero {t0 tc : Nat} {m0 M : Machine} {f : Nat} {link form cw env0 : UInt64}
    {s : Sym} {bs body : Datum} {σ : List Var} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (hk : M.k = ref f) (hfn : NewIn m0 M f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LET 0, link, form, cw, env0⟩) (htc : tc ≤ M.top.toNat)
    (hform : DatumRep M.heap tc form (.pair (.sym s) (.pair bs body)))
    (hpl : pairLen bs = (bindVars bs).length) (hn24 : (bindVars bs).length < 2 ^ 24)
    (hsc : ScopeRep M.heap M.top.toNat env0 σ)
    (htree : (footList M.heap form (.pair (.sym s) (.pair bs body))).Nodup) :
    (Spent t0 m0 (retLet M) ∧ room M < (bindVars bs).length + 3) ∨
    (∃ Mx, retLet M = syntaxError Mx M_BADFORM KW_LET ∧ XExt m0 Mx ∧ (∀ a d, body ≠ .pair a d) ∧
      room Mx + (bindVars bs).length + 1 = room M) ∨
    (∃ e more W L g C wmore, body = .pair e more ∧ retLet M = W ∧
      WalkAt tc m0 W g C (ref f) wmore e more ((bindVars bs).map Var.id ++ σ) ∧
      (footList W.heap W.x e ++ footList W.heap wmore more).Sublist
        (footList M.heap (fb M.heap (fb M.heap form)) (.pair e more)) ∧
      W.heap[f]! = ⟨mkKind K_FRAME X_LET 1, link, form, cw, ref L⟩ ∧
      W.heap[L]! = ⟨codeKind C_LAMBDA, UInt64.ofNat (bindVars bs).length, 0, ref C, 0⟩ ∧
      NewIn m0 W L ∧ L ≠ C ∧ L ≠ g ∧ L ≠ f ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ f → W.heap[i]! = M.heap[i]!) ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ C ∧ i ≠ g ∧ i ≠ L) ∧
      M.top.toNat ≤ W.top.toNat ∧ room W + (bindVars bs).length + 3 = room M) := by
  have hm := hx.inv
  have htl := hm.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; omega
  obtain ⟨-, hrb, -⟩ := pair_words hform
  obtain ⟨hwbs, hwbody, -⟩ := pair_words hrb
  have hlen : listLength M.heap (fa M.heap (fb M.heap form)) = UInt64.ofNat (bindVars bs).length :=
      by
    rw [listLength_eq hwbs (by omega), hpl]
  rw [retLet_zero_eq hk hf61 hf, hlen]
  dsimp only
  generalize hwb : fa M.heap (fb M.heap form) = wbs at hwbs
  have htreeB : (footList M.heap (fb M.heap (fb M.heap form)) body).Nodup :=
    htree.sublist ((footList_cdr_sublist _ _ _ _).trans (footList_cdr_sublist _ _ _ _))
  generalize hwy : fb M.heap (fb M.heap form) = wbody at hwbody htreeB
  rcases scope_spec ht0 hns hx htc hwbs (le_refl _) hn24 hsc with ⟨hlt, hsp⟩ |
    ⟨hle, X1, hroom1, hag1, hsc1, hR1⟩
  · exact Or.inl ⟨spent_startBody (((hsp.node _ _ _ _).setCount _ _ _).setD _ _ |>.upd
      _ _ _ _ _ _) _ _ _, by omega⟩
  generalize hM1 : scopeWithBindings M env0 wbs (UInt64.ofNat (bindVars bs).length) = M1 at *
  rw [List.take_length] at hsc1
  have hm1 := X1.inv
  have hTn : ¬ Used M1.heap M1.top.toNat (Fresh M1 0) := fresh_not_used hm1 0
  have hf1 : M1.heap[f]! = M.heap[f]! := hag1.1 f hfn.2
  have hfn1 : NewIn m0 M1 f := hfn.mono hag1.2 (by rw [hf1])
  have hfT : f ≠ Fresh M1 0 := fun e => hTn (e ▸ hfn1.2)
  by_cases h0 : room M1 = 0
  · exact Or.inl ⟨spent_startBody (((Spent.of_full X1 ht0 hns h0 _ _ _ _ _).setCount _ _ _).setD
      _ _ |>.upd _ _ _ _ _ _) _ _ _, by omega⟩
  have hsp1 : 0 < room M1 := by omega
  have hM1k : M1.k = ref f := by obtain ⟨_, _, _, _, _, e⟩ := hR1; rw [e]; exact hk
  -- the lambda node and the frame's count and field `d`
  obtain ⟨X2, hM2v, -, hnL2, hag2, -, -, -, hoth2, -, -⟩ :=
    node_spec X1 hsp1 C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 NONE (by decide)
      (lam_fixed Anchored.none)
  have hf2 : (node M1 C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 NONE).heap[f]! =
      ⟨mkKind K_FRAME X_LET 0, link, form, cw, env0⟩ := by rw [hoth2 f hfT, hf1, hf]
  have hfsz : f < (node M1 C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 NONE).heap.size :=
    lt_size_of_kind (by rw [hf2, kindByte_frame _ _ (by decide)]; decide)
  rw [hM2v, frame_writes_d hf61 hfsz hf2]
  have hwbody1 : DatumRep M1.heap tc wbody body := hag1.datum htc hwbody
  have hfoot1 : footList M1.heap wbody body = footList M.heap wbody body :=
    hwbody.footList_same (DataSame.of_agree fun i hi => hag1.1 i (hi.mono htc))
  have hf1' : M1.heap[f]! = ⟨mkKind K_FRAME X_LET 0, link, form, cw, env0⟩ := by rw [hf1]; exact hf
  have hcw1 : Anchored M1.heap M1.top.toNat cw :=
    ((X1.fixed f hfn1).of_eq hf1').2 2
      (show Traced (mkKind K_FRAME X_LET 0) 2 by unfold Traced; decide)
      (fun h => absurd h.2 (by decide))
  rcases lam_body (kwc := KW_LET) (na := UInt64.ofNat (bindVars bs).length) (c' := cw)
      (d' := ref (Fresh M1 0)) ht0 hns X1 hM1k hfn1 hf1' (by decide) (by decide)
      (by have := hag1.2; omega) hwbody1 hsc1 hsp1 (hcw1.mono fun _ hj => hag2.used hj)
      (anchored_used X2.inv hnL2.2) _ rfl (by rw [hfoot1]; exact htreeB) with
      ⟨hsp5, hlt⟩ | ⟨Mx, hMx, hxx, hnp, hrx⟩ |
      ⟨e, more, W, g, C, rfl, hW, hwalk, hsubW, hWf, hWL, hLn, hLC, hLg, hLf, hagW, hfrW, htopW,
        hroomW, -⟩
  · exact Or.inl ⟨hsp5, by omega⟩
  · exact Or.inr (Or.inl ⟨Mx, hMx, hxx, hnp, by omega⟩)
  refine Or.inr (Or.inr ⟨e, more, W, _, g, C, _, rfl, hW, hwalk, by rw [← hfoot1]; exact hsubW,
    hWf, hWL, hLn, hLC, hLg, hLf, fun i hi hif => ?_, fun i hi => hfrW i (hag1.used hi),
    le_trans hag1.2 htopW, by omega⟩)
  rw [hagW i (hag1.used hi) hif, hag1.1 i hi]

theorem expandReturn_let {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_LET) :
    ∃ M' : Machine, expandReturn M = retLet M' ∧ M' = { M with loc := M'.loc } := by
  have hsl : slotAt M.heap M.k = s := by rw [hk, slotAt_ref _ hf61, hs]
  unfold expandReturn
  simp only [hsl, hsub, ite_true,
    show (X_LET == X_LIST) = false from rfl, show (X_LET == X_BIND) = false from rfl,
    show (X_LET == X_APPOP) = false from rfl, show (X_LET == X_ARGS) = false from rfl,
    show (X_LET == X_LAMBDA) = false from rfl, show (X_LET == X_BEGIN) = false from rfl,
    show (X_LET == X_IF) = false from rfl, show (X_LET == X_SET) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ite_false, Bool.false_or, Bool.true_or, Bool.or_true]
  by_cases hc : (countOf (slotAt M.heap s.b).kind != 0) = true
  · rw [ite_eq_left hc]; exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right hc]; exact ⟨_, rfl, rfl⟩

theorem expandReturn_letrec {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_LETREC) :
    ∃ M' : Machine, expandReturn M = retLetrec M' ∧ M' = { M with loc := M'.loc } := by
  have hsl : slotAt M.heap M.k = s := by rw [hk, slotAt_ref _ hf61, hs]
  unfold expandReturn
  simp only [hsl, hsub, ite_true,
    show (X_LETREC == X_LIST) = false from rfl, show (X_LETREC == X_BIND) = false from rfl,
    show (X_LETREC == X_APPOP) = false from rfl, show (X_LETREC == X_ARGS) = false from rfl,
    show (X_LETREC == X_LAMBDA) = false from rfl, show (X_LETREC == X_BEGIN) = false from rfl,
    show (X_LETREC == X_IF) = false from rfl, show (X_LETREC == X_SET) = false from rfl,
    show (X_LETREC == X_LET) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false,
    Bool.false_or, Bool.or_true]
  by_cases hc : (countOf (slotAt M.heap s.b).kind != 0) = true
  · rw [ite_eq_left hc]; exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right hc]; exact ⟨_, rfl, rfl⟩

theorem retLet_one_eq {M : Machine} {f : Nat} {link form cw lam : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LET 1, link, form, cw, lam⟩) :
    retLet M =
      if M.val == LISTIMPROPER then syntaxError M M_BADFORM KW_LET
      else if firstDuplicate M.heap (fa M.heap (fb M.heap form))
          (listLength M.heap (fa M.heap (fb M.heap form))) != NONE then
        syntaxError M M_DUPLICATE (firstDuplicate M.heap (fa M.heap (fb M.heap form))
          (listLength M.heap (fa M.heap (fb M.heap form))))
      else expanded (node { M with k := link } C_APP lam cw 0)
        (node { M with k := link } C_APP lam cw 0).val := by
  have hc : countOf (mkKind K_FRAME X_LET 1) = 1 := countOf_frame _ _
  unfold retLet
  simp only [hk, slotAt_ref _ hf61, hf, hc, show ((1 : UInt64) == 0) = false from rfl,
    Bool.false_eq_true, ite_false]

theorem chain_move {m0 M M' : Machine} {tc f : Nat} (hx : XExt m0 M) (hx' : XExt m0 M')
    (htc : tc ≤ m0.top.toNat)
    (hag : ∀ i, Used M.heap M.top.toNat i → i ≠ f → M'.heap[i]! = M.heap[i]!)
    (htop : M.top.toNat ≤ M'.top.toNat) (hfk : kindByte (M.heap[f]!).kind = K_FRAME)
    (hfs : (M.heap[f]!).kind ≠ mkKind K_FRAME X_SCOPE 0) (hfk' : kindByte (M'.heap[f]!).kind =
        K_FRAME)
    {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep M.heap m0.top.toNat (NewIn m0 M) (ExpConst M.heap tc) σ w es) :
    ChainRep M'.heap m0.top.toNat (NewIn m0 M') (ExpConst M'.heap tc) σ w es := by
  refine hc.move (fun i hi => ?_) (fun i _ hi hk => ?_)
    (fun w s hs => ((hs.keep (Keep.refl (fun _ => none) _ _) hx.top).back hx).ext hx' le_rfl)
    (fun i hi hk => ?_)
  · by_cases e : i = f
    · subst e
      exact ⟨hi.1, hi.2.1, by have := hi.2.2.1; omega, by rw [hfk']; decide⟩
    · exact ⟨hi.1, hi.2.1, by have := hi.2.2.1; omega, by rw [hag i hi.2 e]; exact hi.2.2.2⟩
  · exact hag i hi.2 fun e => by rw [e, hfk] at hk; exact absurd hk (by decide)
  · refine hag i (hi.mono (by have := hx.top; omega)) fun e => ?_
    rw [e] at hk
    rcases hk with ⟨_, h2⟩ | h2
    · exact h2 hfk
    · exact hfs h2

/-- The literals' footprint of a chain under the hypotheses of `chain_move`. -/
theorem chainFoot_move {m0 M M' : Machine} {tc f : Nat} (hx : XExt m0 M)
    (htc : tc ≤ m0.top.toNat)
    (hag : ∀ i, Used M.heap M.top.toNat i → i ≠ f → M'.heap[i]! = M.heap[i]!)
    (hfk : kindByte (M.heap[f]!).kind = K_FRAME)
    (hfs : (M.heap[f]!).kind ≠ mkKind K_FRAME X_SCOPE 0)
    {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep M.heap m0.top.toNat (NewIn m0 M) (ExpConst M.heap tc) σ w es) :
    chainFoot M'.heap w es = chainFoot M.heap w es := by
  refine hc.chainFoot_same (fun i _ hi hk => ?_) (fun i hi hk => ?_)
  · exact hag i hi.2 fun e => by rw [e, hfk] at hk; exact absurd hk (by decide)
  · refine hag i (hi.mono (by have := hx.top; omega)) fun e => ?_
    rw [e] at hk
    rcases hk with ⟨_, h2⟩ | h2
    · exact h2 hfk
    · exact hfs h2

/-- The duplicate check of the variables of a list of bindings against `firstDup`. -/
theorem dup_check {h : Array Slot} {t T : Nat} {wbs : UInt64} {bs : Datum} (hsu : SymsUnique h T)
    (htT : t ≤ T) (hd : DatumRep h t wbs bs) (hn : (bindVars bs).length < 2 ^ 24) :
    (firstDup (bindVars bs) = none →
      firstDuplicate h wbs (UInt64.ofNat (bindVars bs).length) = NONE) ∧
    (∀ v, firstDup (bindVars bs) = some v →
      firstDuplicate h wbs (UInt64.ofNat (bindVars bs).length) ≠ NONE ∧
      SymObj h t (firstDuplicate h wbs (UInt64.ofNat (bindVars bs).length)) v) := by
  have hsym : ∀ i (hi : i < (bindVars bs).length), SymObj h t (varWord h wbs i) (bindVars bs)[i] :=
    fun i hi => varWord_sym i hd hi
  have heq : ∀ i j (hi : i < (bindVars bs).length) (hj : j < (bindVars bs).length),
      varWord h wbs j = varWord h wbs i ↔ (bindVars bs)[j] = (bindVars bs)[i] := fun i j hi hj =>
    SymObj.eq_iff hsu (sym_lift htT (hsym j hj)) (sym_lift htT (hsym i hi))
  obtain ⟨s1, s2⟩ := firstDuplicate_spec (h := h) (l := wbs) hn
  refine ⟨fun hnd => s1 fun i j hij hj e => ?_, fun v hv => ?_⟩
  · exact firstDup_none hnd i j hij hj ((heq i j (by omega) hj).mp e).symm
  · obtain ⟨i0, hi0, e1, ⟨j, hj, hij, e2⟩, hmin⟩ := firstDup_some hv
    have e : firstDuplicate h wbs (UInt64.ofNat (bindVars bs).length) = varWord h wbs i0 :=
      s2 i0 hi0 ⟨j, hij, hj, (heq i0 j hi0 hj).mpr (by rw [e1, e2])⟩
        fun i j' hi hij' hj' e' => hmin i j' hi hj' hij' ((heq i j' (by omega) hj').mp e')
    rw [e]
    have hs := hsym i0 hi0
    rw [e1] at hs
    obtain ⟨k, hk⟩ := hs
    exact ⟨hk.1.ne_none, ⟨k, hk⟩⟩

/-! ## `let` after its bindings -/

/-- The clause of the literals at an end whose status is not 0. -/
theorem lits_fail {m' : Machine} {r : Except SyntaxError Expr} {U : Nat → Prop}
    (h : m'.status ≠ 0) : ∀ e, r = .ok e → m'.status = 0 → LitsIn m'.heap m'.val e U :=
  fun _ _ h0 => absurd h0 h

/-- The clause of the literals at a syntax error. -/
theorem lits_error {m' : Machine} {err : SyntaxError} {U : Nat → Prop} :
    ∀ e, (.error err : Except SyntaxError Expr) = .ok e → m'.status = 0 →
      LitsIn m'.heap m'.val e U :=
  fun _ h => nomatch h

/-- The clause of the literals after an allocation failed. -/
theorem spent_lits {t0 : Nat} {m M : Machine} {r : Except SyntaxError Expr} {U : Nat → Prop}
    (hs : Spent t0 m M) : ∀ e, r = .ok e → M.status = 0 → LitsIn M.heap M.val e U :=
  lits_fail (by rw [hs.status]; decide)

/-- The end *out of space* with the clause of the literals. -/
theorem spent_xendL {t0 tc cost : Nat} {m M : Machine} {σ : List Var} {r : Except SyntaxError Expr}
    {U : Nat → Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ ∀ e, r = .ok e → M.status = 0 → LitsIn M.heap M.val e U :=
  ⟨hs.xend hroom, spent_lits hs⟩

/-- The footprints of the bindings and of the body of a form `(s bs . body)` in order, inside the
form's. -/
theorem form_parts (h : Array Slot) (w : UInt64) (s : Sym) (bs body : Datum) :
    (footList h (fa h (fb h w)) bs ++ footList h (fb h (fb h w)) body).Sublist
      (footList h w (.pair (.sym s) (.pair bs body))) :=
  (footList_parts_sublist h (fb h w) bs body).trans (footList_cdr_sublist h w _ _)

/-- The end of an expansion from the end of a walk with an error. -/
theorem xend_of_wend_error {t0 tc : Nat} {m W W' : Machine} {f c : Nat} {K wr : UInt64}
    {a0 r0 : Datum} {σ σ' : List Var} {cost cost' : Nat} {r : Except SyntaxError (List Expr × Bool)}
    {R : Except SyntaxError Expr} (hwe : WEnd t0 tc m W W' f c K σ' cost' r wr a0 r0)
    {err : SyntaxError}
    (hR : R = .error err) (hroom : room m ≤ room W' + cost)
    (hag : ∀ i, Used m.heap m.top.toNat i → W'.heap[i]! = m.heap[i]!)
    (hfix : ∀ i, NewIn m W' i → SlotFixed W'.heap W'.top.toNat i) (hsyn : SynEnd W' err) :
    XEnd t0 tc m W' σ cost R :=
  ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
    Or.inr (Or.inr ⟨err, hR, hroom, hag, hfix, hsyn⟩)⟩

/-- `let` after its bindings: the frame `X_LET` at slot `f` receives `LISTDONE`, with the chain of
the initializers' codes `cw` in its field `c`, whose literals take disjoint slots of the
representation of the bindings `bs`. -/
theorem let_tail {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m Wb : Machine}
    {σ : List Var} {bs body : Datum} {f : Nat} {cw : UInt64} {vs : List Sym} {inits : List Expr}
    {n0 : Nat} (IH : XBelow N) (hs : XStart t0 tc m (.pair (.sym (kw "let")) (.pair bs body)) σ)
    (hN : datumSize (.pair (.sym (kw "let")) (.pair bs body)) = N) (hmode0 : m.mode = EXPAND)
    (hreach : ReachOff names src n0 m Wb) (hxb : XExt m Wb) (hmb : Wb.mode = EXPANDED)
    (hkb : Wb.k = ref f) (hfn : NewIn m Wb f)
    (hf : Wb.heap[f]! = ⟨mkKind K_FRAME X_LET 0, m.k, m.x, cw, m.env⟩)
    (hbind : expandBindings (kw "let") bs = .ok (vs, inits))
    (hinits : ChainRep Wb.heap m.top.toNat (NewIn m Wb) (ExpConst Wb.heap tc) σ cw inits)
    (hinN : (chainFoot Wb.heap cw inits).Nodup)
    (hinIn : ∀ j ∈ chainFoot Wb.heap cw inits, j ∈ footList m.heap (fa m.heap (fb m.heap m.x)) bs)
    (hcost : room m + inits.length + 32 * datumCost body + 4 ≤
      room Wb + expCost (.pair (.sym (kw "let")) (.pair bs body))) :
    ∃ n m', ReachOff names src n m m' ∧
      XEnd t0 tc m m' σ (expCost (.pair (.sym (kw "let")) (.pair bs body)))
        (letCase (.ok (vs, inits)) (expandBody (kw "let") body)
          (fun vs inits cs l => letCore (vs.map .id) inits cs l)) ∧
      ∀ e, letCase (.ok (vs, inits)) (expandBody (kw "let") body)
          (fun vs inits cs l => letCore (vs.map .id) inits cs l) = .ok e → m'.status = 0 →
        LitsIn m'.heap m'.val e (FootIn m.heap m.x (.pair (.sym (kw "let")) (.pair bs body))) := by
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hm := hs.inv
  have hlen0 := hs.len
  obtain ⟨hvs, hil, hpl⟩ := expandBindings_ok hbind
  subst hvs
  have hbl := bindVars_lt bs
  have hszd : datumSize (.pair (.sym (kw "let")) (.pair bs body)) =
      datumSize bs + datumSize body + 3 := by simp only [datumSize]; omega
  have hdcd : datumCost (.pair (.sym (kw "let")) (.pair bs body)) =
      datumCost bs + datumCost body + 3 := by simp only [datumCost]; omega
  have hn24 : (bindVars bs).length < 2 ^ 24 := by omega
  have hdat : DatumRep m.heap tc m.x (.pair (.sym (kw "let")) (.pair bs body)) :=
    hs.datum (by rw [hmode0]; decide)
  have hWbt := hxb.inv.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; omega
  -- the step of the frame `X_LET`
  obtain ⟨Wb', hret, hWb'⟩ := expandReturn_let hkb hf61 hf (subOf_frame _ _)
  have hxb' : XExt m Wb' := by rw [hWb']; exact XExt.loc hxb _
  have hWb'h : Wb'.heap = Wb.heap := by rw [hWb']
  have hWb't : Wb'.top = Wb.top := by rw [hWb']
  have hWb'k : Wb'.k = ref f := by rw [hWb']; exact hkb
  have hroomb' : room Wb' = room Wb := by rw [hWb']; rfl
  have hreach1 : ReachOff names src (n0 + 1) m (retLet Wb') := by
    refine hreach.trans ?_
    rw [← hret, ← step_EXPANDED names src hmb]
    exact ReachOff.one hxb.live (by rw [hmb]; decide)
      ⟨by rw [hmb]; decide, by rw [hmb]; decide, by rw [hmb]; decide⟩
  have hsc0 : ScopeRep Wb'.heap Wb'.top.toNat m.env σ := hs.scope.ext hxb'
  have hdat' : DatumRep Wb'.heap tc m.x (.pair (.sym (kw "let")) (.pair bs body)) :=
    hdat.ext hxb' htc
  -- the footprint of the body
  have hdsb : DataSame m.heap Wb'.heap tc :=
    DataSame.of_agree fun i hi => hxb'.agree i (hi.mono htc)
  obtain ⟨-, hrb0, -⟩ := pair_words hdat
  obtain ⟨-, hwb0, -⟩ := pair_words hrb0
  have hbodyW : footList Wb'.heap (fb Wb'.heap (fb Wb'.heap m.x)) body =
      footList m.heap (fb m.heap (fb m.heap m.x)) body := by
    rw [(pair_same hdat hdsb).2, (pair_same hrb0 hdsb).2, hwb0.footList_same hdsb]
  have hparts := form_parts m.heap m.x (kw "let") bs body
  rcases retLet_zero ht0 hns hxb' hWb'k (hfn.mono (by rw [hWb't]) (by rw [hWb'h]))
      (by rw [hWb'h]; exact hf)
      (by have := hxb'.top; omega) hdat' hpl hn24 hsc0 (by rw [hs.footList_ext hxb']; exact hs.tree)
      with ⟨hsp, hlt⟩ | ⟨Mx, hMx, hxx, hnp, hrx⟩ |
      ⟨e, more, W, L, g, C, wmore, rfl, hW, hwalk, hsubW, hWf, hWL, hLn, hLC, hLg, hLf, hagW, hfrW,
        htopW, hroomW⟩
  · refine ⟨n0 + 1, _, hreach1, hsp.xend ?_, spent_lits hsp⟩
    unfold expCost at hcost ⊢; omega
  · refine ⟨n0 + 1, _, hreach1, ?_⟩
    rw [hMx, expandBody_bad hnp]
    exact ⟨XEnd.error ht0 hns hxx M_BADFORM KW_LET (by decide) ⟨rfl, by rw [kwCode_let]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  -- the walk of the body
  rw [hW] at hreach1
  have hdcb : datumCost (.pair e more) = datumCost e + datumCost more + 1 := rfl
  have hszb : datumSize (.pair e more) = datumSize e + datumSize more + 1 := rfl
  obtain ⟨n2, W3, hr2, hwe⟩ := list_walk IH hs more e W g C (ref f) wmore _ (by omega)
    (by simp only [List.length_append, List.length_map]; omega) hwalk
  rcases hwe.out with ⟨hst, hlt⟩ |
      ⟨es, p, hres, hx3, hm3, hk3, hv3, ht3, hroom3, hun3, hch3, hfN3, hfS3⟩ |
      ⟨err, hres, hroomE, hag3, hfix3, -, hsyn⟩
  · refine ⟨_, W3, hreach1.trans hr2, ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
      Or.inl ⟨hst, ?_⟩⟩, lits_fail (by rw [hst]; decide)⟩
    unfold expCost at hcost ⊢; omega
  rotate_left
  · exact ⟨_, W3, hreach1.trans hr2, xend_of_wend_error hwe
      (by rw [expandBody_of_list.1 err hres]; rfl) (by unfold expCost at hcost ⊢; omega) hag3 hfix3
      hsyn,
      fun _ h => by rw [expandBody_of_list.1 err hres] at h; cases h⟩
  -- the frame and the lambda node after the body
  have hfWb' : Used Wb'.heap Wb'.top.toNat f := by rw [hWb'h, hWb't]; exact hfn.2
  obtain ⟨hfC, hfg, -⟩ := hfrW f hfWb'
  have hfW : Used W.heap W.top.toNat f :=
    ⟨hfn.2.1, by have := hfWb'.2.1; omega, by rw [hWf, kindByte_frame _ _ (by decide)]; decide⟩
  have hf3 : W3.heap[f]! = ⟨mkKind K_FRAME X_LET 1, m.k, m.x, cw, ref L⟩ := by
    rw [hun3 f hfW hfC hfg, hWf]
  have hL3 : W3.heap[L]! = ⟨codeKind C_LAMBDA, UInt64.ofNat (bindVars bs).length, 0, ref C, 0⟩ := by
    rw [hun3 L hLn.2 hLC hLg, hWL]
  -- the step of the frame `X_LET`
  obtain ⟨W4, hret4, hW4⟩ := expandReturn_let hk3 hf61 hf3 (subOf_frame _ _)
  have hx4 : XExt m W4 := by rw [hW4]; exact XExt.loc hx3 _
  have hW4h : W4.heap = W3.heap := by rw [hW4]
  have hW4t : W4.top = W3.top := by rw [hW4]
  have hW4k : W4.k = ref f := by rw [hW4]; exact hk3
  have hW4v : W4.val = W3.val := by rw [hW4]
  have hroom4 : room W4 = room W3 := by rw [hW4]; rfl
  have hreach4 : ReachOff names src (n0 + 1 + n2 + 1) m (retLet W4) := by
    refine (hreach1.trans hr2).trans ?_
    rw [← hret4, ← step_EXPANDED names src hm3]
    exact ReachOff.one hx3.live (by rw [hm3]; decide)
      ⟨by rw [hm3]; decide, by rw [hm3]; decide, by rw [hm3]; decide⟩
  rw [retLet_one_eq hW4k hf61 (by rw [hW4h]; exact hf3)] at hreach4
  have hdat4 : DatumRep W4.heap tc m.x (.pair (.sym (kw "let")) (.pair bs (.pair e more))) :=
    hdat.ext hx4 htc
  obtain ⟨-, hrb4, -⟩ := pair_words hdat4
  obtain ⟨hwbs4, -, -⟩ := pair_words hrb4
  rw [listLength_eq hwbs4 (by omega), hpl] at hreach4
  cases p with
  | false =>
    have hb : (W4.val == LISTIMPROPER) = true := by rw [hW4v, hv3]; rfl
    rw [hb] at hreach4
    simp only [ite_true] at hreach4
    refine ⟨_, _, hreach4, ?_⟩
    rw [expandBody_of_list.2.1 es hres]
    exact ⟨XEnd.error ht0 hns hx4 M_BADFORM KW_LET (by decide) ⟨rfl, by rw [kwCode_let]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  | true =>
    have hb : (W4.val == LISTIMPROPER) = false := by rw [hW4v, hv3]; rfl
    obtain ⟨cs, l, hes, hbody⟩ := expandBody_of_list.2.2 es hres
    rw [hbody]
    obtain ⟨d1, d2⟩ := dup_check (hs.syms.ext hx4) (by have := hx4.top; omega) hwbs4 hn24
    rcases hfd : firstDup (bindVars bs) with _ | v
    rotate_left
    · obtain ⟨hne, hsv⟩ := d2 v hfd
      have hnd : (firstDuplicate W4.heap (fa W4.heap (fb W4.heap m.x))
          (UInt64.ofNat (bindVars bs).length) != NONE) = true := by simp [hne]
      rw [hb, hnd] at hreach4
      simp only [Bool.false_eq_true, ite_false, ite_true] at hreach4
      refine ⟨_, _, hreach4, ?_⟩
      have hres' : letCase (.ok (bindVars bs, inits)) (.ok (cs, l))
          (fun vs inits cs l => letCore (vs.map .id) inits cs l) = .error (.duplicate v) := by
        simp [letCase, hfd]
      rw [hres']
      exact ⟨XEnd.error ht0 hns hx4 M_DUPLICATE _ (by decide)
        ⟨rfl, sym_lift (by have := hx4.top; omega) hsv⟩ (by unfold expCost at hcost ⊢; omega),
        lits_error⟩
    have hnd : (firstDuplicate W4.heap (fa W4.heap (fb W4.heap m.x))
        (UInt64.ofNat (bindVars bs).length) != NONE) = false := by rw [d1 hfd]; rfl
    rw [hb, hnd] at hreach4
    simp only [Bool.false_eq_true, ite_false] at hreach4
    have hres' : letCase (.ok (bindVars bs, inits)) (.ok (cs, l))
        (fun vs inits cs l => letCore (vs.map .id) inits cs l) =
        .ok (letCore ((bindVars bs).map .id) inits cs l) := by simp [letCase, hfd]
    rw [hres']
    -- the application node
    have hx5 : XExt m { W4 with k := m.k } := hx4.upd W4.x W4.env W4.val W4.nargs W4.mode m.k
    have hroom5 : room { W4 with k := m.k } = room W3 := by rw [← hroom4]; rfl
    by_cases h0 : room { W4 with k := m.k } = 0
    · have hsp := (Spent.of_full hx5 ht0 hns h0 (codeKind C_APP) (ref L) cw 0 0).upd
        ((node { W4 with k := m.k } C_APP (ref L) cw 0).x) ((node { W4 with k := m.k } C_APP (ref
            L) cw 0).env)
        ((node { W4 with k := m.k } C_APP (ref L) cw 0).val) ((node { W4 with k := m.k } C_APP (ref
            L) cw 0).nargs)
        EXPANDED ((node { W4 with k := m.k } C_APP (ref L) cw 0).k)
      refine ⟨_, _, hreach4, hsp.xend ?_, spent_lits hsp⟩
      unfold expCost at hcost ⊢; omega
    have hsp : 0 < room { W4 with k := m.k } := by omega
    have hm5 := hx5.inv
    generalize hW5 : { W4 with k := m.k } = W5 at hx5 hroom5 hsp hm5 hreach4
    have hW5h : W5.heap = W3.heap := by rw [← hW5, hW4h]
    have hW5t : W5.top = W3.top := by rw [← hW5, hW4t]
    have hW5k : W5.k = m.k := by rw [← hW5]
    -- the code
    have hTn5 : ¬ Used W5.heap W5.top.toNat (Fresh W5 0) := fresh_not_used hm5 0
    have hgF : ∀ i, (expanded (node W5 C_APP (ref L) cw 0) (node W5 C_APP (ref L) cw
        0).val).heap[i]! =
        if i = Fresh W5 0 then ⟨codeKind C_APP, ref L, cw, 0, 0⟩ else W3.heap[i]! := fun i => by
      show (allocSlot W5 _ _ _ _ _).heap[i]! = _
      rw [allocSlot_get hm5 hsp, hW5h]
    have hvalF : (expanded (node W5 C_APP (ref L) cw 0) (node W5 C_APP (ref L) cw 0).val).val =
        ref (Fresh W5 0) := by
      show (allocSlot W5 _ _ _ _ _).val = _
      exact allocSlot_val hm5 hsp _ _ _ _ _
    have htopF : W3.top.toNat ≤ (expanded (node W5 C_APP (ref L) cw 0)
        (node W5 C_APP (ref L) cw 0).val).top.toNat := by
      show W3.top.toNat ≤ (allocSlot W5 _ _ _ _ _).top.toNat
      rw [← hW5t]; exact allocSlot_top_le hm5 _ _ _ _ _
    have hag3F : ∀ i, Used W3.heap W3.top.toNat i → (expanded (node W5 C_APP (ref L) cw 0)
        (node W5 C_APP (ref L) cw 0).val).heap[i]! = W3.heap[i]! := fun i hi => by
      rw [hgF, ite_eq_right (fun e => hTn5 (by rw [hW5h, hW5t, ← e]; exact hi))]
    have hL3u : Used W3.heap W3.top.toNat L :=
      ⟨hLn.2.1, by have := hLn.2.2.1; omega, by rw [hL3]; exact (NewKind.code C_LAMBDA).ne_zero⟩
    have hf3u : Used W3.heap W3.top.toNat f :=
      ⟨hfn.2.1, by have := hfW.2.1; omega, by rw [hf3, kindByte_frame _ _ (by decide)]; decide⟩
    have hgL := hag3F L hL3u
    rw [hL3] at hgL
    have hgf := hag3F f hf3u
    rw [hf3] at hgf
    have hAF : NewIn m (expanded (node W5 C_APP (ref L) cw 0) (node W5 C_APP (ref L) cw 0).val)
        (Fresh W5 0) := by
      refine ⟨fun hu => hTn5 ?_, ?_⟩
      · rw [hW5h, hW5t]; exact (hx3.used hu)
      · exact (allocSlot_used hm5 hsp (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _
          _).mpr (Or.inr rfl)
    have hLF : NewIn m (expanded (node W5 C_APP (ref L) cw 0) (node W5 C_APP (ref L) cw 0).val) L :=
      ⟨hLn.1, hL3u.1,
          by have := hL3u.2.1; omega, by rw [hgL]; exact (NewKind.code C_LAMBDA).ne_zero⟩
    have hA24 : Fresh W5 0 < 2 ^ 24 := by
      have := fresh_lt_cap hm5 hsp; have := hm5.cap_le; omega
    -- the slots in use after the bindings keep their contents but the frame
    have hagF : ∀ i, Used Wb.heap Wb.top.toNat i → i ≠ f → (expanded (node W5 C_APP (ref L) cw 0)
        (node W5 C_APP (ref L) cw 0).val).heap[i]! = Wb.heap[i]! := fun i hi hif => by
      have hi' : Used Wb'.heap Wb'.top.toNat i := by rw [hWb'h, hWb't]; exact hi
      obtain ⟨hiC, hig, -⟩ := hfrW i hi'
      have hiW : Used W.heap W.top.toNat i :=
        ⟨hi.1, by have := hi'.2.1; omega, by rw [hagW i hi' hif]; exact hi'.2.2⟩
      have hi3 : Used W3.heap W3.top.toNat i :=
        ⟨hi.1, by have := hiW.2.1; omega, by rw [hun3 i hiW hiC hig]; exact hiW.2.2⟩
      rw [hag3F i hi3, hun3 i hiW hiC hig, hagW i hi' hif, hWb'h]
    have hag3F' : ∀ i, Used W3.heap W3.top.toNat i → i ≠ f → (expanded (node W5 C_APP (ref L) cw 0)
        (node W5 C_APP (ref L) cw 0).val).heap[i]! = W3.heap[i]! := fun i hi _ => hag3F i hi
    -- the application node is fixed
    have hUb3 : ∀ j, Used Wb.heap Wb.top.toNat j → Used W3.heap W3.top.toNat j := fun j hj => by
      by_cases hjf : j = f
      · rw [hjf]; exact hf3u
      · have hj' : Used Wb'.heap Wb'.top.toNat j := by rw [hWb'h, hWb't]; exact hj
        obtain ⟨hjC, hjg, -⟩ := hfrW j hj'
        have hjW : Used W.heap W.top.toNat j :=
          ⟨hj.1, by have := hj'.2.1; omega, by rw [hagW j hj' hjf]; exact hj'.2.2⟩
        exact ⟨hj.1, by have := hjW.2.1; omega, by rw [hun3 j hjW hjC hjg]; exact hjW.2.2⟩
    have hxn : XExt m (node W5 C_APP (ref L) cw 0) :=
      hx5.alloc hsp (NewKind.code C_APP) _ _ _ _ (by
        rw [hW5h, hW5t]
        exact FixedSlot.code (by decide) (anchored_used hx3.inv hL3u)
          ((hinits.anchored fun i hi => hi.2).mono hUb3) Anchored.zero)
    have hxf : XExt m (expanded (node W5 C_APP (ref L) cw 0) (node W5 C_APP (ref L) cw 0).val) :=
      hxn.upd _ _ _ _ _ _
    have hfk : kindByte (mkKind K_FRAME X_LET 1) = K_FRAME := kindByte_frame _ _ (by decide)
    have hfks : mkKind K_FRAME X_LET 1 ≠ mkKind K_FRAME X_SCOPE 0 := fun e => by
      have := congrArg subOf e
      rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
      exact absurd this (by decide)
    refine ⟨_, _, hreach4, XEnd.ok ht0 hns hxf rfl ?_ ?_ ?_, ?_⟩
    · show (node W5 C_APP (ref L) cw 0).k = m.k
      unfold node; rw [allocSlot_ok hm5 hsp]; exact hW5k
    · show room m ≤ room (node W5 C_APP (ref L) cw 0) + _
      unfold node; rw [allocSlot_room hm5 hsp]; unfold expCost at hcost ⊢; omega
    · rw [hvalF]
      refine .app ⟨rfl, fresh_pos hm5 0, hAF, hA24, 0, by rw [hgF, ite_eq_left rfl]; rfl⟩ ?_ ?_
        (by omega)
      · rw [hgF, ite_eq_left rfl]
        refine .lam ⟨rfl, hLn.2.1, hLF, by have := hLn.2.2.1; have := hx3.inv.top_lt; omega, 0,
          by rw [hgL]; rfl⟩ (by rw [hgL]; simp) (by simp; omega) (by rw [hgL]; rfl) ?_
        rw [hgL]
        simp only [Option.toList_none, List.append_nil]
        rw [← hes]
        exact chain_move hx3 hxf htc hag3F' htopF (by rw [hf3]; exact hfk) (by rw [hf3]; exact hfks)
          (by rw [hgf]; exact hfk) hch3
      · rw [hgF, ite_eq_left rfl]
        exact chain_move hxb hxf htc hagF (by
            have h1 := htopW; have h2 := ht3; have h3 := htopF; rw [hWb't] at h1; omega)
          (by rw [hf]; exact kindByte_frame _ _ (by decide))
          (by rw [hf]; intro e; have := congrArg subOf e
              rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
              exact absurd this (by decide))
          (by rw [hgf]; exact hfk) hinits
    -- the literals: those of the body's chain, then those of the initializers' chain
    intro e' he' _
    cases he'
    rw [hvalF]
    have hA61 : Fresh W5 0 < 2 ^ 61 := by omega
    have hL61 : L < 2 ^ 61 := by have := hLn.2.2.1; have := hx3.inv.top_lt; omega
    have hfs0 : (Wb.heap[f]!).kind ≠ mkKind K_FRAME X_SCOPE 0 := by
      rw [hf]; intro e; have := congrArg subOf e
      rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
      exact absurd this (by decide)
    refine LitsIn.append (A := chainFoot W3.heap (ref C) es) (B := chainFoot Wb.heap cw inits)
      (X := footList m.heap (fb m.heap (fb m.heap m.x)) (.pair e more))
      (Y := footList m.heap (fa m.heap (fb m.heap m.x)) bs) ?_ hfN3 hinN
      (fun j hj => by have := hsubW.subset (hfS3 j hj); rwa [hbodyW] at this) hinIn
      (List.perm_append_comm.nodup_iff.mp (hparts.nodup hs.tree))
      (fun j hj => hparts.subset (List.perm_append_comm.mem_iff.mp hj))
    unfold letCore
    rw [codeFoot_app_ref _ hA61, hgF, ite_eq_left rfl]
    show codeFoot _ (ref L) _ ++ chainFoot _ cw inits = _
    rw [codeFoot_lam_ref _ hL61, hgL]
    show chainFoot _ (ref C) (cs ++ [l]) ++ _ = _
    rw [← hes,
      chainFoot_move hx3 htc hag3F' (by rw [hf3]; exact hfk) (by rw [hf3]; exact hfks) hch3,
      chainFoot_move hxb htc hagF (by rw [hf]; exact kindByte_frame _ _ (by decide)) hfs0 hinits]

/-! ## The first step of `let` -/

theorem expandLet_sym {M : Machine} {tc : Nat} {form : UInt64} {v : Sym} {more : Datum}
    (hd : DatumRep M.heap tc (fb M.heap form) (.pair (.sym v) more)) :
    expandLet M form = syntaxError M M_UNSUPPORTED KW_LET := by
  obtain ⟨hv, -, hp⟩ := pair_words hd
  have hk : isKind M.heap (fa M.heap (fb M.heap form)) K_SYMBOL = true := by
    rw [isKind_datum hv]; rfl
  unfold expandLet; simp only [hp, hk, Bool.and_self, ite_true]

theorem expandLet_bad {M : Machine} {tc : Nat} {form : UInt64} {rest : Datum}
    (hd : DatumRep M.heap tc (fb M.heap form) rest) (h : ∀ a d, rest ≠ .pair a d) :
    expandLet M form = syntaxError M M_BADFORM KW_LET := by
  have hp : isPair M.heap (fb M.heap form) = false := by
    rw [isPair_datum hd]; cases rest with
    | pair a d => exact absurd rfl (h a d)
    | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
  unfold expandLet; simp only [hp, Bool.false_and, Bool.false_eq_true, ite_false]

theorem expandLet_pair {M : Machine} {tc : Nat} {form : UInt64} {b body : Datum}
    (hd : DatumRep M.heap tc (fb M.heap form) (.pair b body)) (hb : ∀ v, b ≠ .sym v) :
    expandLet M form = startBindings (pushFrameN M X_LET 0 form NONE M.env)
      (fa (pushFrameN M X_LET 0 form NONE M.env).heap (fb M.heap form)) KW_LET := by
  obtain ⟨hbw, -, hp⟩ := pair_words hd
  have hk : isKind M.heap (fa M.heap (fb M.heap form)) K_SYMBOL = false := by
    rw [isKind_datum hbw]; cases b with
    | sym v => exact absurd rfl (hb v)
    | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
  unfold expandLet; simp only [hp, hk, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]

/-- The frame of a form pushed by its first step, a fixed slot: the frame's slot and contents. -/
theorem push_spec {m0 M : Machine} (hx : XExt m0 M) (h : 0 < room M) (sub n b c d : UInt64)
    (hs : sub < 256) (hf : FixedSlot M.heap M.top.toNat ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩) :
    XExt m0 (pushFrameN M sub n b c d) ∧ (pushFrameN M sub n b c d).k = ref (Fresh M 0) ∧
      (pushFrameN M sub n b c d).heap[Fresh M 0]! = ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩ ∧
      NewIn m0 (pushFrameN M sub n b c d) (Fresh M 0) ∧ room (pushFrameN M sub n b c d) + 1 = room
          M ∧
      Agree M (pushFrameN M sub n b c d) ∧ (pushFrameN M sub n b c d).env = M.env ∧
      (pushFrameN M sub n b c d).mode = M.mode ∧ (pushFrameN M sub n b c d).status = M.status := by
  have hm := hx.inv
  have hs' : sub < 65536 := by have : sub.toNat < 256 := hs; show sub.toNat < 65536; omega
  have hkb : kindByte (mkKind K_FRAME sub n) ≠ 0 := by rw [kindByte_frame _ _ hs']; decide
  have X : XExt m0 (allocSlot M (mkKind K_FRAME sub n) M.k b c d) :=
    hx.alloc h (NewKind.frame _ _ hs') _ _ _ _ hf
  have e : pushFrameN M sub n b c d =
      { allocSlot M (mkKind K_FRAME sub n) M.k b c d with k := ref (Fresh M 0) } := by
    unfold pushFrameN; dsimp only; rw [allocSlot_val hm h]
  rw [e]
  refine ⟨X.upd _ _ _ _ _ _, rfl, by
    show (allocSlot M _ _ _ _ _).heap[Fresh M 0]! = _; rw [allocSlot_get hm h, ite_eq_left rfl],
    ⟨fun hu => fresh_not_used hm 0 (hx.used hu), (allocSlot_used hm h hkb _ _ _ _ _).mpr (Or.inr
        rfl)⟩,
    by show room (allocSlot M _ _ _ _ _) + 1 = _; rw [allocSlot_room hm h]; omega,
    ⟨fun i hi => allocSlot_get_used hm _ _ _ _ _ hi, allocSlot_top_le hm _ _ _ _ _⟩, ?_, ?_, ?_⟩
  · show (allocSlot M _ _ _ _ _).env = _; rw [allocSlot_ok hm h]
  · show (allocSlot M _ _ _ _ _).mode = _; rw [allocSlot_ok hm h]
  · show (allocSlot M _ _ _ _ _).status = _; rw [allocSlot_ok hm h]

theorem get_set_ne {h : Array Slot} {i j : Nat} (hji : j ≠ i) (s : Slot) : (h.set! i s)[j]! =
    h[j]! := by
  by_cases hi : i < h.size
  · rw [set_get hi, ite_eq_right hji]
  · rw [set_get_out hi]

/-! ## Nodes of `letrec` -/

theorem codeAt_new {m0 M : Machine} {F : Nat} {sub a b c : UInt64} (hn : NewIn m0 M F)
    (hF : M.heap[F]! = ⟨codeKind sub, a, b, c, 0⟩) (h24 : F < 2 ^ 24) :
    CodeAt M.heap (NewIn m0 M) (ref F) F sub :=
  ⟨rfl, hn.2.1, hn, h24, 0, by rw [hF]; rfl⟩

/-- Code moved to a later machine that keeps every slot in use. -/
theorem chain_agree {m0 M M' : Machine} {tc : Nat} (hx : XExt m0 M) (hx' : XExt m0 M')
    (htc : tc ≤ m0.top.toNat) (hag : Agree M M') {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep M.heap m0.top.toNat (NewIn m0 M) (ExpConst M.heap tc) σ w es) :
    ChainRep M'.heap m0.top.toNat (NewIn m0 M') (ExpConst M'.heap tc) σ w es :=
  hc.move (fun i hi => ⟨hi.1, hag.used hi.2⟩) (fun i _ hi _ => hag.1 i hi.2)
    (fun w s hs => ((hs.keep (Keep.refl (fun _ => none) _ _) hx.top).back hx).ext hx' le_rfl)
    (fun i hi _ => hag.1 i (hi.mono (by have := hx.top; omega)))

/-! ## Scopes of `letrec`'s rule -/

theorem scopeIndex_append_some {A B : List Var} {x : Var} {k : Nat} (h : scopeIndex A x = some k) :
    scopeIndex (A ++ B) x = some k := by
  induction A generalizing k with
  | nil => simp [scopeIndex] at h
  | cons y A ih =>
    simp only [List.cons_append, scopeIndex] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact h
    · rw [ite_eq_right ‹_›]
      cases e : scopeIndex A x with
      | none => rw [e] at h; simp at h
      | some k' => rw [e] at h; simp at h; rw [ih e]; simp [h]

theorem scopeIndex_append_none {A B : List Var} {x : Var} (h : scopeIndex A x = none) :
    scopeIndex (A ++ B) x = (scopeIndex B x).map (· + A.length) := by
  induction A with
  | nil => simp
  | cons y A ih =>
    simp only [List.cons_append, scopeIndex] at h ⊢
    split at h
    · simp at h
    · rw [ite_eq_right ‹_›]
      cases e : scopeIndex A x with
      | none =>
        rw [ih e]; cases scopeIndex B x <;> simp [List.length_cons]; omega
      | some k' => rw [e] at h; simp at h

theorem scopeIndex_none {l : List Var} {x : Var} (h : x ∉ l) : scopeIndex l x = none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [scopeIndex, ite_eq_right (Ne.symm h.1), ih h.2, Option.map_none]

theorem scopeIndex_temps : ∀ {n i : Nat}, i < n →
    scopeIndex ((List.range n).map Var.temp) (.temp i) = some i
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    rw [List.range_succ, List.map_append]
    by_cases hi : i < n
    · exact scopeIndex_append_some (scopeIndex_temps hi)
    · have e : i = n := by omega
      subst e
      rw [scopeIndex_append_none (scopeIndex_none (by simp))]
      simp [scopeIndex]

theorem scopeIndex_temps_id (n : Nat) (v : Sym) :
    scopeIndex ((List.range n).map Var.temp) (.id v) = none :=
  scopeIndex_none (by simp)

theorem scopeIndex_ids : ∀ {vs : List Sym} {i : Nat} (hi : i < vs.length),
    (∀ j (hj : j < i), vs[j] ≠ vs[i]) → scopeIndex (vs.map Var.id) (.id vs[i]) = some i
  | [], _, hi, _ => absurd hi (by simp)
  | v :: vs, 0, _, _ => by simp [scopeIndex]
  | v :: vs, i + 1, hi, h => by
    have hi' : i < vs.length := by simp at hi; omega
    have hne : v ≠ vs[i] := by
      have := h 0 (by omega); simpa using this
    simp only [List.map_cons, scopeIndex, List.getElem_cons_succ]
    rw [ite_eq_right (by simpa using hne), scopeIndex_ids hi' fun j hj => by
      have := h (j + 1) (by omega); simpa using this]
    rfl

/-- The assignments of `letrec`'s rule, `(set! v temp)` for each variable and its temporary. -/
def setsOf (vs : List Sym) : List Expr :=
  (vs.zip ((List.range vs.length).map Var.temp)).map fun (v, t) => Expr.set (.id v) (.var t)

theorem setsOf_length (vs : List Sym) : (setsOf vs).length = vs.length := by simp [setsOf]

theorem setsOf_getElem (vs : List Sym) {i : Nat} (hi : i < (setsOf vs).length) :
    (setsOf vs)[i] = .set (.id (vs[i]'(by rw [setsOf_length] at hi; exact hi))) (.var (.temp i)) :=
        by
  simp [setsOf]

/-- The assignments of `letrecCore` have no literals. -/
theorem chainFoot_setsOf (h : Array Slot) (vs : List Sym) (w : UInt64) :
    chainFoot h w (setsOf vs) = [] :=
  chainFoot_eq_nil h _ w fun e he w' => by
    unfold setsOf at he
    obtain ⟨⟨v, t⟩, -, rfl⟩ := List.mem_map.mp he
    show codeFoot h w' (.set (.id v) (.var t)) = []
    rw [codeFoot_set, codeFoot_var]

/-- The initial values `<undefined>` of `letrecCore` have no literals. -/
theorem chainFoot_undefs (h : Array Slot) (vs : List Sym) (w : UInt64) :
    chainFoot h w (vs.map fun _ => Expr.const .undefined) = [] :=
  chainFoot_eq_nil h _ w fun e he w' => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he
    exact codeFoot_const_other h w' fun d e => by cases e

theorem ofNat_add' {a b : Nat} (h : a + b < 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  omega

/-- The step of the loop of `letrec`'s assignments. -/
def setStep (n : UInt64) (j : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let i := n - 1 - j
  let m := node st.1 C_LREF i 0 0
  let m := node m C_LSET (n + i) m.val 0
  let m := node m C_CHAIN m.val st.2 0
  let v := m.val
  (m, v)

/-- The loop of `letrec`'s assignments: a chain of `(set! v temp)` for the `n` variables, from the
last, whose word refers to no slot or to a slot in use. -/
theorem sets_spec {t0 tc : Nat} {m0 M : Machine} {vs : List Sym} {σ : List Var} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (htc : tc ≤ m0.top.toNat) (hn : vs.length < 2 ^ 23) :
    (room M < 3 * vs.length ∧
      Spent t0 m0 (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat
          vs.length))).1) ∨
    (3 * vs.length ≤ room M ∧
      XExt m0 (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat
          vs.length))).1 ∧
      room (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).1 +
        3 * vs.length = room M ∧
      Agree M (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat
          vs.length))).1 ∧
      Regs M (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).1
          ∧
      Anchored
        (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).1.heap
        (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE)
          (setStep (UInt64.ofNat vs.length))).1.top.toNat
        (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).2 ∧
      (firstDup vs = none → ChainRep
        (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).1.heap
        m0.top.toNat (NewIn m0 (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE)
          (setStep (UInt64.ofNat vs.length))).1)
        (ExpConst (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE)
          (setStep (UInt64.ofNat vs.length))).1.heap tc)
        ((List.range vs.length).map Var.temp ++ (vs.map Var.id ++ σ))
        (LeanExe.loop (UInt64.ofNat vs.length) (M, NONE) (setStep (UInt64.ofNat vs.length))).2
        (setsOf vs))) := by
  have hN : (UInt64.ofNat vs.length).toNat = vs.length :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hsl := setsOf_length vs
  let n := vs.length
  let P : Nat → Machine × UInt64 → Prop := fun k st =>
    (room M < 3 * k ∧ Spent t0 m0 st.1) ∨
    (3 * k ≤ room M ∧ XExt m0 st.1 ∧ room st.1 + 3 * k = room M ∧ Agree M st.1 ∧ Regs M st.1 ∧
      Anchored st.1.heap st.1.top.toNat st.2 ∧
      (firstDup vs = none → ChainRep st.1.heap m0.top.toNat (NewIn m0 st.1) (ExpConst st.1.heap tc)
        ((List.range vs.length).map Var.temp ++ (vs.map Var.id ++ σ)) st.2
        ((setsOf vs).drop (vs.length - k))))
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat vs.length) (init := (M, NONE))
    (f := setStep (UInt64.ofNat vs.length)) P
    (Or.inr ⟨Nat.zero_le _, hx, rfl, Agree.refl M, Regs.refl M, Anchored.none, fun _ => by
      rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [hsl])]; exact .nil⟩)
    (fun k st hk hPk => by
      rw [hN] at hk
      have hi : UInt64.ofNat vs.length - 1 - UInt64.ofNat k = UInt64.ofNat (vs.length - 1 - k) :=
        ofNat_pred_sub hk (by omega)
      have hni : UInt64.ofNat vs.length + UInt64.ofNat (vs.length - 1 - k) =
          UInt64.ofNat ((vs.length - 1 - k) + vs.length) := by
        rw [ofNat_add' (by omega)]; congr 1; omega
      unfold setStep
      simp only [hi, hni]
      rcases hPk with ⟨hlt, hsp⟩ | ⟨hle, hxs, hroom, hag, hreg, han, hch⟩
      · exact Or.inl ⟨by omega, ((hsp.node _ _ _ _).node _ _ _ _).node _ _ _ _⟩
      by_cases h0 : room st.1 = 0
      · exact Or.inl
          ⟨by omega, (((Spent.of_full hxs ht0 hns h0 _ _ _ _ _).node _ _ _ _).node _ _ _ _)⟩
      obtain ⟨Xa, hva, hga, hna, haga, hrga, hra, hfa, hoa, hpa, hlta⟩ :=
        node_spec hxs (by omega) C_LREF (UInt64.ofNat (vs.length - 1 - k)) 0 0 (by decide)
          (FixedSlot.mk' (FixedKind.code _) (fun ht => absurd ht (by unfold Traced; decide))
            (fun _ => Anchored.zero) (fun _ => Anchored.zero) (fun _ => Anchored.zero))
      generalize hMa : node st.1 C_LREF (UInt64.ofNat (vs.length - 1 - k)) 0 0 = Ma at *
      by_cases h1 : room Ma = 0
      · exact Or.inl ⟨by omega, ((Spent.of_full Xa ht0 hns h1 _ _ _ _ _).node _ _ _ _)⟩
      obtain ⟨Xb, hvb, hgb, hnb, hagb, hrgb, hrb, hfb, hob, hpb, hltb⟩ :=
        node_spec Xa (by omega) C_LSET (UInt64.ofNat ((vs.length - 1 - k) + vs.length)) Ma.val 0
          (by decide) (FixedSlot.mk' (FixedKind.code _)
            (fun ht => absurd ht (by unfold Traced; decide))
            (fun _ => by rw [hva]; exact anchored_used Xa.inv hna.2) (fun _ => Anchored.zero)
            (fun _ => Anchored.zero))
      generalize hMb : node Ma C_LSET (UInt64.ofNat ((vs.length - 1 - k) + vs.length)) Ma.val 0 =
          Mb at *
      by_cases h2 : room Mb = 0
      · exact Or.inl ⟨by omega, Spent.of_full Xb ht0 hns h2 _ _ _ _ _⟩
      obtain ⟨Xc, hvc, hgc, hnc, hagc, hrgc, hrc, hfc, hoc, hpc, hltc⟩ :=
        node_spec Xb (by omega) C_CHAIN Mb.val st.2 0 (by decide)
          (FixedSlot.code (by decide) (by rw [hvb]; exact anchored_used Xb.inv hnb.2)
            (han.mono fun _ hj => hagb.used (haga.used hj)) Anchored.zero)
      generalize hMc : node Mb C_CHAIN Mb.val st.2 0 = Mc at *
      show (room M < 3 * (k + 1) ∧ Spent t0 m0 Mc) ∨ (3 * (k + 1) ≤ room M ∧ XExt m0 Mc ∧
        room Mc + 3 * (k + 1) = room M ∧ Agree M Mc ∧ Regs M Mc ∧
        Anchored Mc.heap Mc.top.toNat Mc.val ∧
        (firstDup vs = none → ChainRep Mc.heap m0.top.toNat (NewIn m0 Mc) (ExpConst Mc.heap tc)
          ((List.range vs.length).map Var.temp ++ (vs.map Var.id ++ σ)) Mc.val
          ((setsOf vs).drop (vs.length - (k + 1)))))
      refine Or.inr ⟨by omega, Xc, by omega, (hag.trans haga).trans (hagb.trans hagc),
        (hreg.trans hrga).trans (hrgb.trans hrgc), by rw [hvc]; exact anchored_used Xc.inv hnc.2,
        fun hnd => ?_⟩
      -- the slots of the three nodes in the last machine
      have hRu : Used Ma.heap Ma.top.toNat (Fresh st.1 0) := hna.2
      have hSu : Used Mb.heap Mb.top.toNat (Fresh Ma 0) := hnb.2
      have hR : Mc.heap[Fresh st.1 0]! = ⟨codeKind C_LREF, UInt64.ofNat (vs.length - 1 - k), 0, 0,
          0⟩ := by
        rw [(hagb.trans hagc).1 _ hRu, hga]
      have hS : Mc.heap[Fresh Ma 0]! =
          ⟨codeKind C_LSET, UInt64.ofNat ((vs.length - 1 - k) + vs.length), ref (Fresh st.1 0), 0,
              0⟩ := by
        rw [hagc.1 _ hSu, hgb, hva]
      have hRn : NewIn m0 Mc (Fresh st.1 0) := ⟨hna.1, (hagb.trans hagc).used hRu⟩
      have hSn : NewIn m0 Mc (Fresh Ma 0) := ⟨hnb.1, hagc.used hSu⟩
      have hik : vs.length - 1 - k < vs.length := by omega
      have hdrop : (setsOf vs).drop (vs.length - (k + 1)) =
          (setsOf vs)[vs.length - 1 - k]'(by omega) :: (setsOf vs).drop (vs.length - k) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2 <;> omega
      rw [hdrop, setsOf_getElem, hvc]
      refine .cons (codeAt_new hnc hgc hltc) ?_ ?_
      · rw [hgc, hvb]
        refine .lset (codeAt_new hSn hS hltb) (by rw [hS]) (by omega) ?_ ?_
        · rw [scopeIndex_append_none (scopeIndex_temps_id _ _), scopeIndex_append_some
            (scopeIndex_ids hik fun j hj => firstDup_none hnd j _ hj hik)]
          simp
        · rw [hS]
          exact .lref (codeAt_new hRn hR hlta) (by rw [hR]) (by omega)
            (scopeIndex_append_some (scopeIndex_temps (by omega)))
      · rw [hgc]
        exact chain_agree hxs Xc htc ((haga.trans hagb).trans hagc) (hch hnd))
  rw [hN] at hfin
  rcases hfin with h | h
  · exact Or.inl h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact Or.inr ⟨h1, h2, h3, h4, h5, h6, fun hnd => by
      have := h7 hnd; rwa [Nat.sub_self, List.drop_zero] at this⟩

/-- The step of the loop of `letrec`'s undefined values. -/
def undefStep (_j : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let m := node st.1 C_CONST UNDEF 0 0
  let m := node m C_CHAIN m.val st.2 0
  let v := m.val
  (m, v)

/-- The loop of `letrec`'s undefined values: a chain of `n` constants `<undefined>`. -/
theorem undefs_spec {t0 tc : Nat} {m0 M : Machine} {n : Nat} {σ : List Var} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m0 M) (htc : tc ≤ m0.top.toNat) (hn : n < 2 ^ 24) :
    (room M < 2 * n ∧ Spent t0 m0 (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1) ∨
    (2 * n ≤ room M ∧ XExt m0 (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1 ∧
      room (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1 + 2 * n = room M ∧
      Agree M (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1 ∧
      Regs M (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1 ∧
      ChainRep (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1.heap m0.top.toNat
        (NewIn m0 (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1)
        (ExpConst (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).1.heap tc) σ
        (LeanExe.loop (UInt64.ofNat n) (M, NONE) undefStep).2 (List.replicate n (.const
            .undefined))) := by
  have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt'
      (by simp only [UInt64.size]; omega)
  let P : Nat → Machine × UInt64 → Prop := fun k st =>
    (room M < 2 * k ∧ Spent t0 m0 st.1) ∨
    (2 * k ≤ room M ∧ XExt m0 st.1 ∧ room st.1 + 2 * k = room M ∧ Agree M st.1 ∧ Regs M st.1 ∧
      ChainRep st.1.heap m0.top.toNat (NewIn m0 st.1) (ExpConst st.1.heap tc) σ st.2
        (List.replicate k (.const .undefined)))
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat n) (init := (M, NONE))
    (f := undefStep) P (Or.inr ⟨Nat.zero_le _, hx, rfl, Agree.refl M, Regs.refl M, .nil⟩)
    (fun k st hk hPk => by
      unfold undefStep
      dsimp only
      rcases hPk with ⟨hlt, hsp⟩ | ⟨hle, hxs, hroom, hag, hreg, hch⟩
      · exact Or.inl ⟨by omega, (hsp.node _ _ _ _).node _ _ _ _⟩
      by_cases h0 : room st.1 = 0
      · exact Or.inl ⟨by omega, (Spent.of_full hxs ht0 hns h0 _ _ _ _ _).node _ _ _ _⟩
      obtain ⟨Xa, hva, hga, hna, haga, hrga, hra, hfa, hoa, hpa, hlta⟩ :=
        node_spec hxs (by omega) C_CONST UNDEF 0 0 (by decide)
          (FixedSlot.code (by decide) (Anchored.of_tag (by decide)) Anchored.zero Anchored.zero)
      generalize hMa : node st.1 C_CONST UNDEF 0 0 = Ma at *
      by_cases h1 : room Ma = 0
      · exact Or.inl ⟨by omega, Spent.of_full Xa ht0 hns h1 _ _ _ _ _⟩
      obtain ⟨Xb, hvb, hgb, hnb, hagb, hrgb, hrb, hfb, hob, hpb, hltb⟩ :=
        node_spec Xa (by omega) C_CHAIN Ma.val st.2 0 (by decide)
          (FixedSlot.code (by decide) (by rw [hva]; exact anchored_used Xa.inv hna.2)
            ((hch.anchored fun _ hi => hi.2).mono fun _ hj => haga.used hj) Anchored.zero)
      generalize hMb : node Ma C_CHAIN Ma.val st.2 0 = Mb at *
      show (room M < 2 * (k + 1) ∧ Spent t0 m0 Mb) ∨ (2 * (k + 1) ≤ room M ∧ XExt m0 Mb ∧
        room Mb + 2 * (k + 1) = room M ∧ Agree M Mb ∧ Regs M Mb ∧
        ChainRep Mb.heap m0.top.toNat (NewIn m0 Mb) (ExpConst Mb.heap tc) σ Mb.val
          (List.replicate (k + 1) (.const .undefined)))
      refine Or.inr
          ⟨by omega, Xb, by omega, hag.trans (haga.trans hagb), hreg.trans (hrga.trans hrgb),
        ?_⟩
      have hKu : Used Ma.heap Ma.top.toNat (Fresh st.1 0) := hna.2
      have hK : Mb.heap[Fresh st.1 0]! = ⟨codeKind C_CONST, UNDEF, 0, 0, 0⟩ := by
        rw [hagb.1 _ hKu, hga]
      rw [List.replicate_succ, hvb]
      refine .cons (codeAt_new hnb hgb hltb) ?_ ?_
      · rw [hgb, hva]
        exact .const (codeAt_new ⟨hna.1, hagb.used hKu⟩ hK hlta) (by rw [hK]; rfl)
      · rw [hgb]
        exact chain_agree hxs Xb htc (haga.trans hagb) hch)
  rw [hN] at hfin
  rcases hfin with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## The frame `X_LETREC` -/

theorem retLetrec_zero_eq {M : Machine} {f : Nat} {link form cw scope : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, link, form, cw, scope⟩) :
    retLetrec M =
      let n := listLength M.heap (fa M.heap (fb M.heap form))
      if n == 0 then
        let m := node M C_LAMBDA 0 0 NONE
        let lam := m.val
        let m := setD (setC (setCount m (ref f) X_LETREC 1) (ref f) lam) (ref f) lam
        startBody { m with env := scope } lam (fb M.heap (fb M.heap form)) KW_LETREC
      else
        let st := LeanExe.loop n (M, NONE) (setStep n)
        let m := node st.1 C_LAMBDA n 0 st.2
        let m := node m C_APP m.val cw 0
        let m := node m C_CHAIN m.val NONE 0
        let m := node m C_LAMBDA n 0 m.val
        let outer := m.val
        let m := node m C_LAMBDA 0 0 NONE
        let holder := m.val
        let m := setD (setC (setCount m (ref f) X_LETREC 1) (ref f) holder) (ref f) outer
        startBody { m with env := scope } holder (fb M.heap (fb M.heap form)) KW_LETREC := by
  have hc : countOf (mkKind K_FRAME X_LETREC 0) = 0 := countOf_frame _ _
  unfold retLetrec
  simp only [hk, slotAt_ref _ hf61, hf, hc, beq_self_eq_true, ite_true]
  rfl

theorem retLetrec_one_eq {M : Machine} {f : Nat} {link form hw ow : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LETREC 1, link, form, hw, ow⟩) :
    retLetrec M =
      let n := listLength M.heap (fa M.heap (fb M.heap form))
      if M.val == LISTIMPROPER then syntaxError M M_BADFORM KW_LETREC
      else if firstDuplicate M.heap (fa M.heap (fb M.heap form)) n != NONE then
        syntaxError M M_DUPLICATE (firstDuplicate M.heap (fa M.heap (fb M.heap form)) n)
      else if n == 0 then
        expanded (node { M with k := link } C_APP ow NONE 0)
          (node { M with k := link } C_APP ow NONE 0).val
      else
        let m := setB { M with k := link } (fc M.heap ow) (fc M.heap hw)
        let st := LeanExe.loop n (m, NONE) undefStep
        let m := node st.1 C_APP ow st.2 0
        expanded m m.val := by
  have hc : countOf (mkKind K_FRAME X_LETREC 1) = 1 := countOf_frame _ _
  unfold retLetrec
  simp only [hk, slotAt_ref _ hf61, hf, hc, show ((1 : UInt64) == 0) = false from rfl,
    Bool.false_eq_true, ite_false]
  rfl

/-! ## Helpers of `letrec` -/

/-- `M'` keeps every slot in use in `M` but the frame `f`. -/
def KeepEx (M M' : Machine) (f : Nat) : Prop :=
  (∀ i, Used M.heap M.top.toNat i → i ≠ f → M'.heap[i]! = M.heap[i]!) ∧ M.top.toNat ≤ M'.top.toNat

theorem KeepEx.trans {M M' M'' : Machine} {f : Nat} (h1 : KeepEx M M' f) (h2 : KeepEx M' M'' f) :
    KeepEx M M'' f :=
  ⟨fun i hi hif => by
    have hi' : Used M'.heap M'.top.toNat i :=
      ⟨hi.1, by have := hi.2.1; have := h1.2; omega, by rw [h1.1 i hi hif]; exact hi.2.2⟩
    rw [h2.1 i hi' hif, h1.1 i hi hif], le_trans h1.2 h2.2⟩

theorem KeepEx.of_agree {M M' : Machine} {f : Nat} (h : Agree M M') : KeepEx M M' f :=
  ⟨fun i hi _ => h.1 i hi, h.2⟩

theorem KeepEx.used {M M' : Machine} {f : Nat} (h : KeepEx M M' f) {i : Nat}
    (hi : Used M.heap M.top.toNat i) (hif : i ≠ f) : Used M'.heap M'.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := h.2; omega, by rw [h.1 i hi hif]; exact hi.2.2⟩

/-- Code moved from the end of a walk rebased on `P` to a later machine of the expansion from `m`,
which keeps the code slots of the walk's nodes. -/
theorem chain_rebase {m P W W' : Machine} {tc : Nat} (hxW : XExt m W)
    (htP : P.top.toNat ≤ W.top.toNat) (hx' : XExt m W')
    (hcode : ∀ i, NewIn P W i → kindByte (W.heap[i]!).kind = K_CODE → W'.heap[i]! = W.heap[i]!)
    (hdat : DataSame W.heap W'.heap tc) (hN : ∀ i, NewIn P W i → NewIn m W' i)
    {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep W.heap P.top.toNat (NewIn P W) (ExpConst W.heap tc) σ w es) :
    ChainRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc) σ w es :=
  ChainRep.frame hN (fun i _ hi hk => hcode i hi hk)
    (fun _ _ hs => ((hs.keep (Keep.refl (fun _ => none) _ _) htP).back hxW).ext hx' le_rfl)
    (fun _ _ _ _ hk => hk.same hdat) hc

/-- The end of an expansion from `m` from the end of a walk rebased on `P`. -/
theorem xend_of_wend {t0 tc : Nat} {m P W W' : Machine} {g C : Nat} {K wr : UInt64}
    {a0 r0 : Datum} {σ σ' : List Var} {cost cost' : Nat} {r : Except SyntaxError (List Expr × Bool)}
    {R : Except SyntaxError Expr} (hxP : XExtK m P)
    (hwe : WEnd t0 tc P W W' g C K σ' cost' r wr a0 r0)
    (hout : (W'.status = S_SPACE ∧ room m < cost) ∨
      (∃ err, R = .error err ∧ room m ≤ room W' + cost ∧
        (∀ i, Used P.heap P.top.toNat i → W'.heap[i]! = P.heap[i]!) ∧
        (∀ i, NewIn m W' i → SlotFixed W'.heap W'.top.toNat i) ∧ SynEnd W' err)) :
    XEnd t0 tc m W' σ cost R := by
  refine ⟨hwe.inv, hxP.regs.trans hwe.regs, le_trans hxP.top hwe.top_le, hwe.noSyms,
    hxP.plain_trans hwe.plain, ?_⟩
  rcases hout with h | ⟨err, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨err, h1, h2, fun i hi => by rw [h3 i (hxP.used hi), hxP.agree i hi], h4,
      h5⟩)

/-- A count of allocations from `M0`: out of space with fewer than `j` slots at `M0`, or every
allocation served. -/
def Cnt (t0 : Nat) (m0 M0 M : Machine) (j : Nat) : Prop :=
  (Spent t0 m0 M ∧ room M0 < j) ∨ (XExtK m0 M ∧ room M + j = room M0)

theorem Cnt.node {t0 : Nat} {m0 M0 M : Machine} {j : Nat} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (h : Cnt t0 m0 M0 M j) (sub a b c : UInt64) (hsub : sub < 256) :
    Cnt t0 m0 M0 (node M sub a b c) (j + 1) := by
  rcases h with ⟨hs, hlt⟩ | ⟨hx, hr⟩
  · exact Or.inl ⟨hs.node _ _ _ _, by omega⟩
  · by_cases h0 : room M = 0
    · exact Or.inl ⟨Spent.of_fullK hx ht0 hns h0 _ _ _ _ _, by omega⟩
    · have hs' : sub < 65536 := by have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega
      refine Or.inr ⟨hx.alloc (by omega) (NewKind.code _ hs') _ _ _ _, ?_⟩
      show room (allocSlot M _ _ _ _ _) + _ = _
      rw [allocSlot_room hx.inv (by omega)]; omega

theorem Cnt.spent {t0 : Nat} {m0 M0 M : Machine} {j : Nat} (h : Cnt t0 m0 M0 M j)
    (hlt : room M0 < j) : Spent t0 m0 M := by
  rcases h with ⟨hs, -⟩ | ⟨-, hr⟩
  · exact hs
  · omega

theorem dropLast_getLastD {α : Type} {l : List α} (h : l ≠ []) (d : α) :
    l.dropLast ++ [l.getLastD d] = l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.dropLast_append_getLast h

theorem letrecCore_cons {vs : List Sym} (h : vs ≠ []) (inits : List Expr) (cs : List Expr)
    (l : Expr) :
    letrecCore vs inits cs l =
      .app (.lam (vs.map .id) none
        (.app (.lam ((List.range vs.length).map Var.temp) none (setsOf vs).dropLast
          ((setsOf vs).getLastD (.const .unspecified))) inits :: cs) l)
        (vs.map fun _ => .const .undefined) := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => rfl

/-- The walk of a body under the frame `X_LETREC` at slot `f`, rebased on `P`, and the step of
the frame after it: the walk's out of space and its errors end the expansion, and its end, with
the body's chain and the footprint of its literals, continues with `retLetrec`. -/
theorem letrec_body {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N n0 cost : Nat}
    {m P W : Machine} {σ σ' : List Var} {d e more : Datum} {g C f L : Nat} {wmore : UInt64}
    {Ff : Slot} {R : Except SyntaxError Expr} {U : Nat → Prop}
    (IH : XBelow N) (hsP : XStart t0 tc P d σ) (hrP : RebaseExt m P L C)
    (hN' : datumSize (.pair e more) < N)
    (hlen' : σ'.length + datumSize (.pair e more) < 2 ^ 24) (hreach : ReachOff names src n0 m W)
    (hwalk : WalkAt tc P W g C (ref f) wmore e more σ') (hfW : W.heap[f]! = Ff)
    (hfC : f ≠ C) (hfg : f ≠ g) (hfu : Used W.heap W.top.toNat f) (hsubf : subOf Ff.kind = X_LETREC)
    (hcostW : room m + 32 * (datumCost e + datumCost more) ≤ room W + cost)
    (herr : ∀ err, expandList (.pair e more) = .error err → R = .error err)
    (hok : ∀ W4 es p n4, ReachOff names src n4 m (retLetrec W4) →
      expandList (.pair e more) = .ok (es, p) → XExt m W4 → XExt P W4 →
      Used W4.heap W4.top.toNat C →
      W4.val = (if p then LISTDONE else LISTIMPROPER) → W4.k = ref f → W4.heap[f]! = Ff →
      (∀ i, Used W.heap W.top.toNat i → i ≠ C → i ≠ g → W4.heap[i]! = W.heap[i]!) →
      W.top.toNat ≤ W4.top.toNat → room W ≤ room W4 + 32 * (datumCost e + datumCost more) →
      ChainRep W4.heap P.top.toNat (NewIn P W4) (ExpConst W4.heap tc) σ' (ref C) es →
      (chainFoot W4.heap (ref C) es).Nodup →
      (∀ j ∈ chainFoot W4.heap (ref C) es,
        j ∈ footList W.heap W.x e ++ footList W.heap wmore more) →
      ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ cost R ∧
        ∀ e', R = .ok e' → m'.status = 0 → LitsIn m'.heap m'.val e' U) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ cost R ∧
      ∀ e', R = .ok e' → m'.status = 0 → LitsIn m'.heap m'.val e' U := by
  have hf61 : f < 2 ^ 61 := by have := hfu.2.1; have := hwalk.ext.inv.top_lt; omega
  have hC61 : C < 2 ^ 61 := by have := hwalk.c_new.2.2.1; have := hwalk.ext.inv.top_lt; omega
  obtain ⟨n2, W3, hr2, hwe⟩ := list_walk IH hsP more e W g C (ref f) wmore σ' hN' hlen' hwalk
  rcases hwe.out with ⟨hst, hlt⟩ |
      ⟨es, p, hres, hx3, hm3, hk3, hv3, ht3, hroom3, hun3, hch3, hfN3, hfS3⟩ |
      ⟨err, hres, hroomE, hag3, hfix3, hU3, hsyn⟩
  · exact ⟨_, W3, hreach.trans hr2, xend_of_wend hrP.ext hwe (Or.inl ⟨hst, by omega⟩),
      lits_fail (by rw [hst]; decide)⟩
  rotate_left
  · exact ⟨_, W3, hreach.trans hr2, xend_of_wend hrP.ext hwe (Or.inr ⟨err, herr err hres, by omega,
      hag3, hrP.fixed_end hwe.top_le hag3 hfix3 (hU3 C hwalk.c_new.2), hsyn⟩),
      fun _ h => nomatch (herr err hres).symm.trans h⟩
  have hf3 : W3.heap[f]! = Ff := by rw [hun3 f hfu hfC hfg, hfW]
  obtain ⟨W4, hret4, hW4⟩ := expandReturn_letrec hk3 hf61 hf3 hsubf
  have hx4P : XExt P W4 := by rw [hW4]; exact XExt.loc hx3 _
  have hC4 : Used W4.heap W4.top.toNat C := by
    rw [hW4]; exact (hch3.anchored fun _ hi => hi.2) C hwalk.c_new.2.1 hC61 rfl
  have hreach4 : ReachOff names src (n0 + n2 + 1) m (retLetrec W4) := by
    refine (hreach.trans hr2).trans ?_
    rw [← hret4, ← step_EXPANDED names src hm3]
    exact ReachOff.one hx3.live (by rw [hm3]; decide)
      ⟨by rw [hm3]; decide, by rw [hm3]; decide, by rw [hm3]; decide⟩
  exact hok W4 es p _ hreach4 hres (hrP.trans hx4P hC4) hx4P hC4 (by rw [hW4]; exact hv3)
      (by rw [hW4]; exact hk3)
    (by rw [hW4]; exact hf3) (fun i hi hiC hig => by rw [hW4]; exact hun3 i hi hiC hig)
    (by rw [hW4]; exact ht3) (by rw [show room W4 = room W3 by rw [hW4]; rfl]; exact hroom3)
    (by rw [hW4]; exact hch3) (by rw [hW4]; exact hfN3) (by rw [hW4]; exact hfS3)

/-- The start of a rebased walk: the form's datum in `x` and the scope in `env`. -/
theorem xstart_rebase {t0 tc : Nat} {m P : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (hmode0 : m.mode = EXPAND) (hxP : XExtK m P) (hPx : P.x = m.x)
    (hPe : P.env = m.env) (hPm : P.mode ≠ EXP_QQ) (hPk : Anchored P.heap P.top.toNat P.k) :
    XStart t0 tc P d σ := by
  have hdat : DatumRep m.heap tc m.x d := hs.datum (by rw [hmode0]; decide)
  have hdatP : DatumRep P.heap tc P.x d := by
    rw [hPx]; exact hdat.same (DataSame.of_agree fun i hi => hxP.agree i (hi.mono hs.tc_le))
  refine ⟨hxP.inv, hxP.live, hs.t0_pos, hs.t0_le, le_trans hs.tc_le hxP.top,
    hxP.noSyms hs.t0_pos hs.noSyms, symsUnique_extK hs.syms hxP, .dat hdatP, fun _ => hdatP, ?_,
    hs.len, fun h => absurd h hPm, ?_, hPk⟩
  · rw [hPe]
    exact (hs.scope.same (DataSame.of_agree hxP.agree)).keep (Keep.refl (fun _ => none) _ _)
      hxP.top
  · rw [hPx, hs.data.footList_congr fun j hj => hxP.agree j (hs.data.foot_used hs.tc_le j hj)]
    exact hs.tree

/-- `letrec` without bindings after its bindings: the frame `X_LETREC` at slot `f` receives
`LISTDONE`. -/
theorem letrec_nil {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N n0 : Nat} {m M : Machine}
    {σ : List Var} {body : Datum} {f : Nat} {cw scope : UInt64}
    (IH : XBelow N) (hs : XStart t0 tc m (.pair (.sym (kw "letrec")) (.pair .nil body)) σ)
    (hN : datumSize (.pair (.sym (kw "letrec")) (.pair .nil body)) = N) (hmode0 : m.mode = EXPAND)
    (hreach : ReachOff names src n0 m (retLetrec M)) (hx : XExt m M) (hmM : M.mode = EXPANDED)
    (hk : M.k = ref f) (hfn : NewIn m M f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, cw, scope⟩)
    (hscope : ScopeRep M.heap M.top.toNat scope σ)
    (hcost : room m + 8 + 32 * datumCost body ≤
      room M + expCost (.pair (.sym (kw "letrec")) (.pair .nil body))) :
    ∃ n m', ReachOff names src n m m' ∧
      XEnd t0 tc m m' σ (expCost (.pair (.sym (kw "letrec")) (.pair .nil body)))
        (letCase (.ok ([], [])) (expandBody (kw "letrec") body) letrecCore) ∧
      ∀ e, letCase (.ok ([], [])) (expandBody (kw "letrec") body) letrecCore = .ok e →
        m'.status = 0 →
        LitsIn m'.heap m'.val e
          (FootIn m.heap m.x (.pair (.sym (kw "letrec")) (.pair .nil body))) := by
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hlen0 := hs.len
  have hm := hx.inv
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; have := hm.top_lt; omega
  have hszd : datumSize (.pair (.sym (kw "letrec")) (.pair .nil body)) = datumSize body + 4 := by
    simp only [datumSize]; omega
  have hdcd : datumCost (.pair (.sym (kw "letrec")) (.pair .nil body)) = datumCost body + 4 := by
    simp only [datumCost]; omega
  have hdat : DatumRep M.heap tc m.x (.pair (.sym (kw "letrec")) (.pair .nil body)) :=
    (hs.datum (by rw [hmode0]; decide)).ext hx htc
  obtain ⟨-, hrb, -⟩ := pair_words hdat
  obtain ⟨hwbs, hwbody, -⟩ := pair_words hrb
  -- the footprint of the body inside the form's
  have hfootM : footList M.heap m.x (.pair (.sym (kw "letrec")) (.pair .nil body)) =
      footList m.heap m.x (.pair (.sym (kw "letrec")) (.pair .nil body)) := hs.footList_ext hx
  have hbsub : (footList M.heap (fb M.heap (fb M.heap m.x)) body).Sublist
      (footList M.heap m.x (.pair (.sym (kw "letrec")) (.pair .nil body))) :=
    (footList_cdr_sublist _ _ _ _).trans (footList_cdr_sublist _ _ _ _)
  rw [retLetrec_zero_eq hk hf61 hf, listLength_eq hwbs (by decide)] at hreach
  simp only [pairLen, show (UInt64.ofNat 0 == 0) = true from rfl, ite_true] at hreach
  by_cases h0 : room M = 0
  · exact ⟨_, _, hreach, spent_xendL (spent_startBody ((((Spent.of_full hx ht0 hns h0 _ _ _ _
      _).setCount _ _ _).setC _ _).setD _ _ |>.upd _ _ _ _ _ _) _ _ _)
      (by unfold expCost at hcost ⊢; omega)⟩
  have hsp : 0 < room M := by omega
  obtain ⟨X2, hM2v, hg2L, hL2, hag12, -, -, hfr2, hoth2, -, -⟩ :=
    node_spec hx hsp C_LAMBDA 0 0 NONE (by decide) (lam_fixed Anchored.none)
  have hfT : f ≠ Fresh M 0 := fun e => hfr2 (e ▸ hfn.2)
  have hf2 : (node M C_LAMBDA 0 0 NONE).heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, cw,
      scope⟩ := by
    rw [hoth2 f hfT, hf]
  rw [hM2v, frame_writes hf61 (lt_size_of_kind
      (by rw [hf2, kindByte_frame _ _ (by decide)]; decide))
    hf2] at hreach
  rcases lam_body (kwc := KW_LETREC) (na := 0) (c' := ref (Fresh M 0)) (d' := ref (Fresh M 0))
      ht0 hns hx hk hfn hf (by decide) (by decide)
      (by have := hx.top; omega) hwbody hscope hsp (anchored_used X2.inv hL2.2)
      (anchored_used X2.inv hL2.2) _ rfl
      (hs.tree.sublist (by rw [← hfootM]; exact hbsub)) with ⟨hsp5, hlt⟩ |
      ⟨Mx, hMx, hxx, hnp, hrx⟩ |
      ⟨e, more, W, g, C, rfl, hW, -, hsubB, hWf, hWL, hLn, hLC, hLg, hLf, hagW, hfrW, htopW,
        hroomW, hreb⟩
  · exact ⟨_, _, hreach, spent_xendL hsp5 (by unfold expCost at hcost ⊢; omega)⟩
  · refine ⟨_, _, hMx ▸ hreach, ?_⟩
    rw [expandBody_bad hnp]
    exact ⟨XEnd.error ht0 hns hxx M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  rw [hW] at hreach
  obtain ⟨hrP, hkP, hwalkP⟩ := hreb m.x m.env
  have hxP := hrP.ext
  have hfu : Used W.heap W.top.toNat f :=
    ⟨hfn.2.1, by have := hfn.2.2.1; omega, by rw [hWf, kindByte_frame _ _ (by decide)]; decide⟩
  have hfC : f ≠ C := fun e => (hfrW f hfn.2).1 e
  have hfg : f ≠ g := fun e => (hfrW f hfn.2).2.1 e
  have hdcb : datumCost (.pair e more) = datumCost e + datumCost more + 1 := rfl
  have hszb : datumSize (.pair e more) = datumSize e + datumSize more + 1 := rfl
  refine letrec_body IH (xstart_rebase hs hmode0 hxP rfl rfl (by
      show (node M C_LAMBDA 0 0 NONE).mode ≠ EXP_QQ
      unfold node; rw [allocSlot_ok hm hsp, hmM]; decide) hkP) hrP (by omega)
    (by omega) hreach hwalkP hWf hfC hfg hfu
    (subOf_frame _ _) (by unfold expCost at hcost ⊢; omega)
    (fun err hres => by rw [expandBody_of_list.1 err hres]; rfl) ?_
  intro W4 es p n4 hreach4 hres hx4 hx4P hC4 hv4 hk4 hf4 hun4 ht4 hroom4 hch4 hfN4 hfS4
  have hdat4 : DatumRep W4.heap tc m.x (.pair (.sym (kw "letrec")) (.pair .nil (.pair e more))) :=
    (hs.datum (by rw [hmode0]; decide)).ext hx4 htc
  obtain ⟨-, hrb4, -⟩ := pair_words hdat4
  obtain ⟨hwbs4, -, -⟩ := pair_words hrb4
  rw [retLetrec_one_eq hk4 hf61 hf4, listLength_eq hwbs4 (by decide)] at hreach4
  simp only [pairLen] at hreach4
  cases p with
  | false =>
    have hb : (W4.val == LISTIMPROPER) = true := by rw [hv4]; rfl
    simp only [hb, ite_true] at hreach4
    refine ⟨_, _, hreach4, ?_⟩
    rw [expandBody_of_list.2.1 es hres]
    exact ⟨XEnd.error ht0 hns hx4 M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  | true =>
    have hb : (W4.val == LISTIMPROPER) = false := by rw [hv4]; rfl
    obtain ⟨cs, l, hes, hbody⟩ := expandBody_of_list.2.2 es hres
    rw [hbody]
    have hnd : (firstDuplicate W4.heap (fa W4.heap (fb W4.heap m.x)) (UInt64.ofNat 0) != NONE) =
        false := by
      have hd0 := (dup_check (hs.syms.ext hx4) (by have := hx4.top; omega) hwbs4 (by decide)).1 rfl
      rw [show (bindVars Datum.nil).length = 0 from rfl] at hd0
      rw [hd0]; rfl
    simp only [hb, hnd, Bool.false_eq_true, ite_false, show (UInt64.ofNat 0 == 0) = true from rfl,
      ite_true] at hreach4
    have hres' : letCase (.ok ([], [])) (.ok (cs, l)) letrecCore =
        .ok (.app (.lam [] none cs l) []) := rfl
    rw [hres']
    have hx5 : XExt m { W4 with k := m.k } := hx4.upd W4.x W4.env W4.val W4.nargs W4.mode m.k
    by_cases h0 : room { W4 with k := m.k } = 0
    · refine ⟨_, _, hreach4, spent_xendL ((Spent.of_full hx5 ht0 hns h0 _ _ _ _ _).upd _ _ _ _ _ _)
        ?_⟩
      have : room { W4 with k := m.k } = room W4 := rfl
      unfold expCost at hcost ⊢; omega
    have hsp5 : 0 < room { W4 with k := m.k } := by omega
    have hm5 := hx5.inv
    generalize hW5 : { W4 with k := m.k } = W5 at hx5 h0 hsp5 hm5 hreach4
    have hW5h : W5.heap = W4.heap := by rw [← hW5]
    have hW5t : W5.top = W4.top := by rw [← hW5]
    have hroom5 : room W5 = room W4 := by rw [← hW5]; rfl
    have hLu : Used W4.heap W4.top.toNat (Fresh M 0) :=
      ⟨hLn.2.1, by have := hLn.2.2.1; omega, by
        rw [hun4 _ hLn.2 hLC hLg, hWL]; exact (NewKind.code C_LAMBDA).ne_zero⟩
    obtain ⟨Xn, hvn, hgA, hAn, hagn, hrgn, hrn, hAf, hothn, hApos, hA24⟩ :=
      node_spec hx5 hsp5 C_APP (ref (Fresh M 0)) NONE 0 (by decide)
        (FixedSlot.code (by decide) (by rw [hW5h, hW5t]; exact anchored_used hx4.inv hLu)
          Anchored.none Anchored.zero)
    have hxf := Xn.upd (node W5 C_APP (ref (Fresh M 0)) NONE 0).x (node W5 C_APP (ref (Fresh M 0))
        NONE 0).env
      (node W5 C_APP (ref (Fresh M 0)) NONE 0).val (node W5 C_APP (ref (Fresh M 0)) NONE 0).nargs
          EXPANDED
      (node W5 C_APP (ref (Fresh M 0)) NONE 0).k
    -- the code
    have hFh : (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap = (node W5 C_APP (ref (Fresh M 0)) NONE
            0).heap := rfl
    have hFt : (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).top = (node W5 C_APP (ref (Fresh M 0)) NONE
            0).top := rfl
    have hag4F : ∀ i, Used W4.heap W4.top.toNat i → (expanded (node W5 C_APP (ref (Fresh M 0)) NONE
        0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap[i]! = W4.heap[i]! := fun i hi => by
      rw [hFh, ← hW5h]; refine hagn.1 i ?_; rw [hW5h, hW5t]; exact hi
    have hgA' : (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap[Fresh W5 0]! =
        ⟨codeKind C_APP, ref (Fresh M 0), NONE, 0, 0⟩ := by rw [hFh]; exact hgA
    have hgL : (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap[Fresh M 0]! =
        ⟨codeKind C_LAMBDA, 0, 0, ref C, 0⟩ := by rw [hag4F _ hLu, hun4 _ hLn.2 hLC hLg, hWL]
    have husedF : ∀ i, Used W4.heap W4.top.toNat i → Used (expanded (node W5 C_APP (ref (Fresh M
        0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap (expanded (node W5 C_APP (ref (Fresh M
            0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).top.toNat i := fun i hi => by
      rw [hFh, hFt]; exact hagn.used (by rw [hW5h, hW5t]; exact hi)
    have hLF : NewIn m (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val) (Fresh M 0) := ⟨hLn.1, husedF _ hLu⟩
    have hAF : NewIn m (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val) (Fresh W5 0) := hAn
    have hvalF : (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).val = ref (Fresh W5 0) := hvn
    refine ⟨_, _, hreach4, XEnd.ok ht0 hns hxf rfl ?_ ?_ ?_, ?_⟩
    · show (node W5 C_APP (ref (Fresh M 0)) NONE 0).k = m.k
      obtain ⟨_, _, _, _, _, e⟩ := hrgn; rw [e, ← hW5]
    · show room m ≤ room (node W5 C_APP (ref (Fresh M 0)) NONE 0) + _
      unfold expCost at hcost ⊢; omega
    · rw [hvalF]
      refine .app (codeAt_new hAF hgA' hA24) ?_ (by rw [hgA']; exact .nil) (by simp)
      rw [hgA']
      refine .lam (codeAt_new hLF hgL (by have := fresh_lt_cap hm hsp; have := hm.cap_le; omega))
        (by rw [hgL]; rfl) (by simp) (by rw [hgL]; rfl) ?_
      rw [hgL]
      simp only [List.nil_append, Option.toList_none]
      rw [← hes]
      exact chain_rebase hx4 hx4P.top hxf (fun i hi _ => hag4F i hi.2) (fun i hi _ => hag4F i
        (hi.mono (by have := hx4.top; omega))) (fun i hi => ⟨fun hu => hi.1 (hxP.used hu),
          husedF i hi.2⟩) hch4
    -- the literals: those of the body's chain
    intro e' he' _
    cases he'
    rw [hvalF]
    have hL61 : Fresh M 0 < 2 ^ 61 := by have := fresh_lt_cap hm hsp; have := hm.cap_le; omega
    have hcf : codeFoot (expanded (node W5 C_APP (ref (Fresh M 0)) NONE 0)
        (node W5 C_APP (ref (Fresh M 0)) NONE 0).val).heap (ref (Fresh W5 0))
        (.app (.lam [] none cs l) []) = chainFoot W4.heap (ref C) es := by
      rw [codeFoot_app_ref _ (by omega), hgA']
      show codeFoot _ (ref (Fresh M 0)) _ ++ chainFoot _ NONE [] = _
      rw [codeFoot_lam_ref _ hL61, hgL, chainFoot_nil, List.append_nil]
      show chainFoot _ (ref C) (cs ++ [l]) = _
      rw [← hes]
      exact hch4.chainFoot_same (fun i _ hi _ => hag4F i hi.2)
        (fun i hi _ => hag4F i (hi.mono (by have := hx4.top; omega)))
    refine ⟨by rw [hcf]; exact hfN4, fun j hj => ?_⟩
    rw [hcf] at hj
    show j ∈ footList m.heap m.x _
    rw [← hfootM]
    exact hbsub.subset (hsubB.subset (hfS4 j hj))

/-- `letrec` with bindings after its bindings: the frame `X_LETREC` at slot `f` receives
`LISTDONE`, with the chain of the initializers' codes `cw` in its field `c`, whose literals take
disjoint slots of the representation of the bindings `bs`. -/
theorem letrec_cons {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N n0 : Nat} {m M : Machine}
    {σ : List Var} {bs body : Datum} {f : Nat} {cw scope : UInt64} {inits : List Expr}
    (IH : XBelow N) (hs : XStart t0 tc m (.pair (.sym (kw "letrec")) (.pair bs body)) σ)
    (hN : datumSize (.pair (.sym (kw "letrec")) (.pair bs body)) = N) (hmode0 : m.mode = EXPAND)
    (hreach : ReachOff names src n0 m (retLetrec M)) (hx : XExt m M) (hmM : M.mode = EXPANDED)
    (hk : M.k = ref f) (hfn : NewIn m M f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, cw, scope⟩)
    (hne : bindVars bs ≠ []) (hpl : pairLen bs = (bindVars bs).length)
    (hil : inits.length = (bindVars bs).length)
    (hscope : ScopeRep M.heap M.top.toNat scope ((bindVars bs).map Var.id ++ σ))
    (hinits : ChainRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc)
      ((bindVars bs).map Var.id ++ σ) cw inits)
    (hinN : (chainFoot M.heap cw inits).Nodup)
    (hinIn : ∀ j ∈ chainFoot M.heap cw inits, j ∈ footList m.heap (fa m.heap (fb m.heap m.x)) bs)
    (hcost : room m + 5 * inits.length + 8 + 32 * datumCost body ≤
      room M + expCost (.pair (.sym (kw "letrec")) (.pair bs body))) :
    ∃ n m', ReachOff names src n m m' ∧
      XEnd t0 tc m m' σ (expCost (.pair (.sym (kw "letrec")) (.pair bs body)))
        (letCase (.ok (bindVars bs, inits)) (expandBody (kw "letrec") body) letrecCore) ∧
      ∀ e, letCase (.ok (bindVars bs, inits)) (expandBody (kw "letrec") body) letrecCore = .ok e →
        m'.status = 0 →
        LitsIn m'.heap m'.val e (FootIn m.heap m.x (.pair (.sym (kw "letrec")) (.pair bs body))) :=
    by
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hlen0 := hs.len
  have hm := hx.inv
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; have := hm.top_lt; omega
  have hszd : datumSize (.pair (.sym (kw "letrec")) (.pair bs body)) =
      datumSize bs + datumSize body + 3 := by simp only [datumSize]; omega
  have hdcd : datumCost (.pair (.sym (kw "letrec")) (.pair bs body)) =
      datumCost bs + datumCost body + 3 := by simp only [datumCost]; omega
  have h5 := bindVars_five bs
  have hnpos : 0 < (bindVars bs).length := List.length_pos_iff.mpr hne
  have hn23 : (bindVars bs).length < 2 ^ 23 := by omega
  have hdat : DatumRep M.heap tc m.x (.pair (.sym (kw "letrec")) (.pair bs body)) :=
    (hs.datum (by rw [hmode0]; decide)).ext hx htc
  obtain ⟨-, hrb, -⟩ := pair_words hdat
  obtain ⟨hwbs, hwbody, -⟩ := pair_words hrb
  -- the footprints of the bindings and of the body inside the form's
  have hfootM : footList M.heap m.x (.pair (.sym (kw "letrec")) (.pair bs body)) =
      footList m.heap m.x (.pair (.sym (kw "letrec")) (.pair bs body)) := hs.footList_ext hx
  have hdsM : DataSame m.heap M.heap tc := DataSame.of_agree fun i hi => hx.agree i (hi.mono htc)
  have hdat0 : DatumRep m.heap tc m.x (.pair (.sym (kw "letrec")) (.pair bs body)) :=
    hs.datum (by rw [hmode0]; decide)
  obtain ⟨-, hrb0, -⟩ := pair_words hdat0
  have hwM : fb M.heap (fb M.heap m.x) = fb m.heap (fb m.heap m.x) := by
    rw [(pair_same hdat0 hdsM).2, (pair_same hrb0 hdsM).2]
  have hparts := form_parts m.heap m.x (kw "letrec") bs body
  have hbsub : (footList M.heap (fb M.heap (fb M.heap m.x)) body).Sublist
      (footList M.heap m.x (.pair (.sym (kw "letrec")) (.pair bs body))) :=
    (footList_cdr_sublist _ _ _ _).trans (footList_cdr_sublist _ _ _ _)
  have hn0 : (UInt64.ofNat (bindVars bs).length == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
      show (0 : UInt64).toNat = 0 from rfl] at this
    omega
  rw [retLetrec_zero_eq hk hf61 hf, listLength_eq hwbs (by omega), hpl] at hreach
  simp only [hn0, Bool.false_eq_true, ite_false] at hreach
  -- the assignments
  have hsets := sets_spec (σ := σ) (tc := tc) ht0 hns hx htc hn23
  generalize hST : LeanExe.loop (UInt64.ofNat (bindVars bs).length) (M, NONE)
    (setStep (UInt64.ofNat (bindVars bs).length)) = ST at hreach hsets
  rcases hsets with ⟨hlt, hsp⟩ | ⟨hle, X1, hroom1, hag1, hrg1, hST2, hch1⟩
  · exact ⟨_, _, hreach, spent_xendL (spent_startBody ((((((((hsp.node _ _ _ _).node _ _ _
      _).node _ _ _ _).node _ _ _ _).node _ _ _ _).setCount _ _ _).setC _ _).setD _ _ |>.upd _ _ _
      _ _ _) _ _ _) (by unfold expCost at hcost ⊢; omega)⟩
  -- the inner lambda, the inner call, its cell, and the outer lambda
  generalize hIL : node ST.1 C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 ST.2 = MIL at hreach
  generalize hIA : node MIL C_APP MIL.val cw 0 = MIA at hreach
  generalize hC0 : node MIA C_CHAIN MIA.val NONE 0 = MC0 at hreach
  generalize hO : node MC0 C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 MC0.val = MO at hreach
  have k0 : Cnt t0 m ST.1 ST.1 0 := Or.inr ⟨X1.weak, rfl⟩
  have k1 : Cnt t0 m ST.1 MIL 1 := hIL ▸ k0.node ht0 hns _ _ _ _ (by decide)
  have k2 : Cnt t0 m ST.1 MIA 2 := hIA ▸ k1.node ht0 hns _ _ _ _ (by decide)
  have k3 : Cnt t0 m ST.1 MC0 3 := hC0 ▸ k2.node ht0 hns _ _ _ _ (by decide)
  have k4 : Cnt t0 m ST.1 MO 4 := hO ▸ k3.node ht0 hns _ _ _ _ (by decide)
  by_cases h4 : room ST.1 < 4
  · exact ⟨_, _, hreach, spent_xendL (spent_startBody ((((k4.spent h4).node _ _ _ _).setCount _ _
      _).setC _ _ |>.setD _ _ |>.upd _ _ _ _ _ _) _ _ _) (by unfold expCost at hcost ⊢; omega)⟩
  obtain ⟨XIL, hvIL, hgIL, hnIL, hagIL, hrgIL, hrIL, hfrIL, hoIL, hpIL, hltIL⟩ :=
    node_spec X1 (by omega) C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 ST.2 (by decide)
      (lam_fixed hST2)
  rw [hIL] at XIL hvIL hgIL hnIL hagIL hrgIL hrIL hoIL
  obtain ⟨XIA, hvIA, hgIA, hnIA, hagIA, hrgIA, hrIA, hfrIA, hoIA, hpIA, hltIA⟩ :=
    node_spec XIL (by omega) C_APP MIL.val cw 0 (by decide)
      (FixedSlot.code (by decide) (by rw [hvIL]; exact anchored_used XIL.inv hnIL.2)
        ((hinits.anchored fun _ hi => hi.2).mono fun _ hj => hagIL.used (hag1.used hj))
        Anchored.zero)
  rw [hIA] at XIA hvIA hgIA hnIA hagIA hrgIA hrIA hoIA
  obtain ⟨XC0, hvC0, hgC0, hnC0, hagC0, hrgC0, hrC0, hfrC0, hoC0, hpC0, hltC0⟩ :=
    node_spec XIA (by omega) C_CHAIN MIA.val NONE 0 (by decide)
      (FixedSlot.code (by decide) (by rw [hvIA]; exact anchored_used XIA.inv hnIA.2) Anchored.none
        Anchored.zero)
  rw [hC0] at XC0 hvC0 hgC0 hnC0 hagC0 hrgC0 hrC0 hoC0
  obtain ⟨XO, hvO, hgO, hnO, hagO, hrgO, hrO, hfrO, hoO, hpO, hltO⟩ :=
    node_spec XC0 (by omega) C_LAMBDA (UInt64.ofNat (bindVars bs).length) 0 MC0.val (by decide)
      (lam_fixed (by rw [hvC0]; exact anchored_used XC0.inv hnC0.2))
  rw [hO] at XO hvO hgO hnO hagO hrgO hrO hoO
  have hagMO : Agree M MO := hag1.trans (hagIL.trans (hagIA.trans (hagC0.trans hagO)))
  have hfO : MO.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, cw, scope⟩ := by
    rw [hagMO.1 f hfn.2, hf]
  have hfnO : NewIn m MO f := hfn.mono hagMO.2 (by rw [hfO, hf])
  have hkO : MO.k = ref f := by
    obtain ⟨_, _, _, _, _, e⟩ := (hrg1.trans (hrgIL.trans (hrgIA.trans (hrgC0.trans
        hrgO)))); rw [e]; exact hk
  have hmO : MO.mode = EXPANDED := by
    obtain ⟨_, _, _, _, _, e⟩ := (hrg1.trans (hrgIL.trans (hrgIA.trans (hrgC0.trans
        hrgO)))); rw [e]; exact hmM
  -- the holder of the body
  by_cases hO0 : room MO = 0
  · exact ⟨_, _, hreach, spent_xendL (spent_startBody ((((Spent.of_full XO ht0 hns hO0 _ _ _ _
      _).setCount _ _ _).setC _ _).setD _ _ |>.upd _ _ _ _ _ _) _ _ _)
      (by unfold expCost at hcost ⊢; omega)⟩
  have hspO : 0 < room MO := by omega
  obtain ⟨XH, hvH, -, hnH, hagH, -, -, hfrH, hoH, -, -⟩ :=
    node_spec XO hspO C_LAMBDA 0 0 NONE (by decide) (lam_fixed Anchored.none)
  have hfH : f ≠ Fresh MO 0 := fun e => hfrH (e ▸ hfnO.2)
  have hfH2 : (node MO C_LAMBDA 0 0 NONE).heap[f]! =
      ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, cw, scope⟩ := by rw [hoH f hfH, hfO]
  rw [hvH, hvO, frame_writes hf61 (lt_size_of_kind
      (by rw [hfH2, kindByte_frame _ _ (by decide)]; decide))
    hfH2] at hreach
  have hscO : ScopeRep MO.heap MO.top.toNat scope ((bindVars bs).map Var.id ++ σ) := hagMO.scope
      hscope
  have hwbodyO : DatumRep MO.heap tc (fb M.heap (fb M.heap m.x)) body := hagMO.datum (by
    have := hx.top; omega) hwbody
  have hfootO : footList MO.heap (fb M.heap (fb M.heap m.x)) body =
      footList M.heap (fb M.heap (fb M.heap m.x)) body :=
    hwbody.footList_same (DataSame.of_agree fun i hi => hagMO.1 i (hi.mono (by
      have := hx.top; omega)))
  rcases lam_body (kwc := KW_LETREC) (na := 0) (c' := ref (Fresh MO 0)) (d' := ref (Fresh MC0 0))
      ht0 hns XO hkO hfnO hfO (by decide) (by decide)
      (by have := hx.top; have := hagMO.2; omega) hwbodyO hscO hspO (anchored_used XH.inv hnH.2)
      (anchored_used XH.inv (hagH.used hnO.2)) _ rfl
      (by rw [hfootO]; exact hs.tree.sublist (by rw [← hfootM]; exact hbsub)) with ⟨hsp5, hlt⟩ |
      ⟨Mx, hMx, hxx, hnp, hrx⟩ |
      ⟨e, more, W, g, C, rfl, hW, -, hsubB, hWf, hWL, hLn, hLC, hLg, hLf, hagW, hfrW, htopW, hroomW,
        hreb⟩
  · exact ⟨_, _, hreach, spent_xendL hsp5 (by unfold expCost at hcost ⊢; omega)⟩
  · refine ⟨_, _, hMx ▸ hreach, ?_⟩
    rw [expandBody_bad hnp]
    exact ⟨XEnd.error ht0 hns hxx M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  rw [hW] at hreach
  obtain ⟨hrP, hkP, hwalkP⟩ := hreb m.x m.env
  have hxP := hrP.ext
  have hfu : Used W.heap W.top.toNat f :=
    ⟨hfn.2.1, by have := hfnO.2.2.1; omega, by rw [hWf, kindByte_frame _ _ (by decide)]; decide⟩
  have hfC : f ≠ C := fun e => (hfrW f hfnO.2).1 e
  have hfg : f ≠ g := fun e => (hfrW f hfnO.2).2.1 e
  have hdcb : datumCost (.pair e more) = datumCost e + datumCost more + 1 := rfl
  have hszb : datumSize (.pair e more) = datumSize e + datumSize more + 1 := rfl
  have hbl := bindVars_lt bs
  refine letrec_body IH (xstart_rebase hs hmode0 hxP rfl rfl (by
      show (node MO C_LAMBDA 0 0 NONE).mode ≠ EXP_QQ
      unfold node; rw [allocSlot_ok XO.inv hspO, hmO]; decide) hkP) hrP (by omega)
    (by simp only [List.length_append, List.length_map]; omega) hreach hwalkP hWf hfC hfg hfu
    (subOf_frame _ _) (by unfold expCost at hcost ⊢; omega)
    (fun err hres => by rw [expandBody_of_list.1 err hres]; rfl) ?_
  intro W4 es p n4 hreach4 hres hx4 hx4P hC4 hv4 hk4 hf4 hun4 ht4 hroom4 hch4 hfN4 hfS4
  have hdat4 : DatumRep W4.heap tc m.x (.pair (.sym (kw "letrec")) (.pair bs (.pair e more))) :=
    (hs.datum (by rw [hmode0]; decide)).ext hx4 htc
  obtain ⟨-, hrb4, -⟩ := pair_words hdat4
  obtain ⟨hwbs4, -, -⟩ := pair_words hrb4
  rw [retLetrec_one_eq hk4 hf61 hf4, listLength_eq hwbs4 (by omega), hpl] at hreach4
  simp only [] at hreach4
  -- the slots kept from before the body
  have hkeepW4 : ∀ X : Machine, Agree X MO → ∀ i, Used X.heap X.top.toNat i → i ≠ f →
      W4.heap[i]! = X.heap[i]! := fun X hXO i hi hif => by
    have hiO := hXO.used hi
    have hiW : Used W.heap W.top.toNat i :=
      ⟨hi.1, by have := hiO.2.1; omega, by rw [hagW i hiO hif]; exact hiO.2.2⟩
    obtain ⟨hiC, hig, -⟩ := hfrW i hiO
    rw [hun4 i hiW hiC hig, hagW i hiO hif, hXO.1 i hi]
  have hHu : Used W.heap W.top.toNat (Fresh MO 0) :=
    ⟨hLn.2.1, hLn.2.2.1, by rw [hWL]; exact (NewKind.code C_LAMBDA).ne_zero⟩
  have hH4 : W4.heap[Fresh MO 0]! = ⟨codeKind C_LAMBDA, 0, 0, ref C, 0⟩ := by
    rw [hun4 _ hHu hLC hLg, hWL]
  have hO4 : W4.heap[Fresh MC0 0]! =
      ⟨codeKind C_LAMBDA, UInt64.ofNat (bindVars bs).length, 0, ref (Fresh MIA 0), 0⟩ := by
    rw [hkeepW4 MO (Agree.refl _) _ hnO.2 (fun e => hfrO (e ▸ (hagC0.used (hagIA.used (hagIL.used
      (hag1.used hfn.2)))))), hgO, hvC0]
  have hc04 : W4.heap[Fresh MIA 0]! = ⟨codeKind C_CHAIN, ref (Fresh MIL 0), NONE, 0, 0⟩ := by
    rw [hkeepW4 MC0 hagO _ hnC0.2 (fun e => hfrC0 (e ▸ (hagIA.used (hagIL.used (hag1.used
        hfn.2))))),
      hgC0, hvIA]
  have hfcO : fc W4.heap (ref (Fresh MC0 0)) = ref (Fresh MIA 0) := by
    rw [fc_at _ (by omega), hO4]
  have hfcH : fc W4.heap (ref (Fresh MO 0)) = ref C := by
    rw [fc_at _ (by have := fresh_lt_cap XO.inv hspO; have := XO.inv.cap_le; omega), hH4]
  rw [hfcO, hfcH] at hreach4
  cases p
  · have hb : (W4.val == LISTIMPROPER) = true := by rw [hv4]; rfl
    simp only [hb, ite_true] at hreach4
    refine ⟨_, _, hreach4, ?_⟩
    rw [expandBody_of_list.2.1 es hres]
    exact ⟨XEnd.error ht0 hns hx4 M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by unfold expCost at hcost ⊢; omega), lits_error⟩
  have hb : (W4.val == LISTIMPROPER) = false := by rw [hv4]; rfl
  obtain ⟨cs, l, hes, hbody⟩ := expandBody_of_list.2.2 es hres
  rw [hbody]
  obtain ⟨d1, d2⟩ := dup_check (hs.syms.ext hx4) (by have := hx4.top; omega) hwbs4 (by omega)
  rcases hfd : firstDup (bindVars bs) with _ | v
  rotate_left
  · obtain ⟨hne', hsv⟩ := d2 v hfd
    have hnd : (firstDuplicate W4.heap (fa W4.heap (fb W4.heap m.x))
        (UInt64.ofNat (bindVars bs).length) != NONE) = true := by simp [hne']
    simp only [hb, hnd, Bool.false_eq_true, ite_false, ite_true] at hreach4
    refine ⟨_, _, hreach4, ?_⟩
    have hres' : letCase (.ok (bindVars bs, inits)) (.ok (cs, l)) letrecCore =
        .error (.duplicate v) := by simp [letCase, hfd]
    rw [hres']
    exact ⟨XEnd.error ht0 hns hx4 M_DUPLICATE _ (by decide)
      ⟨rfl, sym_lift (by have := hx4.top; omega) hsv⟩ (by unfold expCost at hcost ⊢; omega),
      lits_error⟩
  have hnd : (firstDuplicate W4.heap (fa W4.heap (fb W4.heap m.x))
      (UInt64.ofNat (bindVars bs).length) != NONE) = false := by rw [d1 hfd]; rfl
  simp only [hb, hnd, hn0, Bool.false_eq_true, ite_false] at hreach4
  have hres' : letCase (.ok (bindVars bs, inits)) (.ok (cs, l)) letrecCore =
      .ok (letrecCore (bindVars bs) inits cs l) := by simp [letCase, hfd]
  rw [hres', letrecCore_cons hne]
  -- the link of the inner call's cell to the body
  have hc0u4 : Used W4.heap W4.top.toNat (Fresh MIA 0) :=
    ⟨hnC0.2.1, by have := hnC0.2.2.1; have := hagO.2; have := htopW; have := ht4; omega, by
      rw [hc04]; exact (NewKind.code C_CHAIN).ne_zero⟩
  have hc061 : Fresh MIA 0 < 2 ^ 61 := by have := hltC0; omega
  have hc0sz : Fresh MIA 0 < W4.heap.size := lt_size_of_kind hc0u4.2.2
  obtain ⟨S0, hS0⟩ : ∃ s : Slot, s = ⟨codeKind C_CHAIN, ref (Fresh MIL 0), ref C, 0, 0⟩ := ⟨_, rfl⟩
  have hMb : setB { W4 with k := m.k } (ref (Fresh MIA 0)) (ref C) =
      { W4 with k := m.k, heap := W4.heap.set! (Fresh MIA 0) S0 } := by
    rw [setB_eq _ hc061, hS0]; show { W4 with k := m.k, heap := W4.heap.set! _ _ } = _; rw [hc04]
  rw [hMb] at hreach4
  have hx5 : XExt m { W4 with k := m.k } := hx4.upd W4.x W4.env W4.val W4.nargs W4.mode m.k
  have XMb : XExt m { W4 with k := m.k, heap := W4.heap.set! (Fresh MIA 0) S0 } :=
    hx5.write (i := Fresh MIA 0) ⟨hnC0.1, hc0u4⟩ _ (by rw [hS0]; exact NewKind.code C_CHAIN)
      (by
        rw [hS0]
        exact FixedSlot.setB ((hx5.fixed _ ⟨hnC0.1, hc0u4⟩).of_eq hc04) (anchored_used hx5.inv hC4))
  generalize hMbg : ({ W4 with k := m.k, heap := W4.heap.set! (Fresh MIA 0) S0 } : Machine) = Mb
    at hreach4 XMb
  have hMbh : ∀ i, Mb.heap[i]! = if i = Fresh MIA 0 then S0 else W4.heap[i]! := fun i => by
    rw [← hMbg]; exact set_get hc0sz _ i
  have hMbt : Mb.top = W4.top := by rw [← hMbg]
  have hMbk : Mb.k = m.k := by rw [← hMbg]
  have hroomMb : room Mb = room W4 := by rw [← hMbg]; rfl
  -- the undefined values
  have hundef := undefs_spec (σ := σ) (tc := tc) ht0 hns XMb htc (n := (bindVars bs).length)
      (by omega)
  generalize hU : LeanExe.loop (UInt64.ofNat (bindVars bs).length) (Mb, NONE) undefStep = U
    at hreach4 hundef
  rcases hundef with ⟨hltU, hspU⟩ | ⟨hleU, XU, hroomU, hagU, hrgU, hchU⟩
  · exact ⟨_, _, hreach4, spent_xendL ((hspU.node _ _ _ _).upd _ _ _ _ _ _)
      (by unfold expCost at hcost ⊢; omega)⟩
  by_cases hU0 : room U.1 = 0
  · exact ⟨_, _, hreach4, spent_xendL ((Spent.of_full XU ht0 hns hU0 _ _ _ _ _).upd _ _ _ _ _ _)
      (by unfold expCost at hcost ⊢; omega)⟩
  have hspU : 0 < room U.1 := by omega
  have hOuU : Used U.1.heap U.1.top.toNat (Fresh MC0 0) := by
    refine hagU.used ⟨hnO.2.1, ?_, ?_⟩
    · rw [hMbt]; have := hnO.2.2.1; have := htopW; have := ht4; omega
    · rw [hMbh, ite_eq_right (fun (e : Fresh MC0 0 = Fresh MIA 0) => hfrO (e ▸ hnC0.2)), hO4]
      exact (NewKind.code C_LAMBDA).ne_zero
  obtain ⟨XA, hvA, hgA, hnA, hagA, hrgA, hrA, hfrA, hoA, hpA, hltA⟩ :=
    node_spec XU hspU C_APP (ref (Fresh MC0 0)) U.2 0 (by decide)
      (FixedSlot.code (by decide) (anchored_used XU.inv hOuU)
        (hchU.anchored fun _ hi => hi.2) Anchored.zero)
  have hxf : XExt m (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val) := XA.upd _ _ _ _ _ _
  -- the slots of the code in the last machine
  have hFh : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap =
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).heap := rfl
  have hFt : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).top =
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).top := rfl
  have hc0Mb : Used Mb.heap Mb.top.toNat (Fresh MIA 0) :=
    ⟨hc0u4.1, by rw [hMbt]; exact hc0u4.2.1, by
      rw [hMbh, ite_eq_left rfl, hS0]; exact (NewKind.code C_CHAIN).ne_zero⟩
  have hMbU : ∀ i, Used W4.heap W4.top.toNat i → Used Mb.heap Mb.top.toNat i := fun i hi => by
    by_cases e : i = Fresh MIA 0
    · rw [e]; exact hc0Mb
    · exact ⟨hi.1, by rw [hMbt]; exact hi.2.1, by rw [hMbh, ite_eq_right e]; exact hi.2.2⟩
  have husedF : ∀ i, Used W4.heap W4.top.toNat i → Used (expanded (node U.1 C_APP (ref (Fresh MC0
      0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap (expanded (node U.1 C_APP (ref (Fresh
          MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).top.toNat i := fun i hi => by
    rw [hFh, hFt]; exact hagA.used (hagU.used (hMbU i hi))
  have hkeepF : ∀ i, Used W4.heap W4.top.toNat i → i ≠ Fresh MIA 0 →
      (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[i]! = W4.heap[i]! := fun i hi hic => by
    rw [hFh, hagA.1 i (hagU.used (hMbU i hi)), hagU.1 i (hMbU i hi), hMbh, ite_eq_right hic]
  have hc0F : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[Fresh MIA 0]! = S0 := by
    rw [hFh, hagA.1 _ (hagU.used hc0Mb), hagU.1 _ hc0Mb, hMbh, ite_eq_left rfl]
  have hAF : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[Fresh U.1 0]! =
      ⟨codeKind C_APP, ref (Fresh MC0 0), U.2, 0, 0⟩ := by rw [hFh]; exact hgA
  -- the slots of the nodes before the body
  have hc0MIA : ∀ i, Used MIA.heap MIA.top.toNat i → i ≠ Fresh MIA 0 := fun i hi e => hfrC0 (e ▸ hi)
  have hagMIAO : Agree MIA MO := hagC0.trans hagO
  have hkeepX : ∀ X : Machine, Agree X MIA → ∀ i, Used X.heap X.top.toNat i → i ≠ f →
      (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[i]! = X.heap[i]! := fun X hX i hi hif =>
          by
    have h4 := hkeepW4 X (hX.trans hagMIAO) i hi hif
    have hi4 : Used W4.heap W4.top.toNat i :=
      ⟨hi.1, by have := hi.2.1; have := (hX.trans hagMIAO).2; have := htopW; have := ht4; omega, by
        rw [h4]; exact hi.2.2⟩
    rw [hkeepF i hi4 (hc0MIA i (hX.used hi)), h4]
  have hIAu : Used MIA.heap MIA.top.toNat (Fresh MIL 0) := hnIA.2
  have hILu : Used MIL.heap MIL.top.toNat (Fresh ST.1 0) := hnIL.2
  have hfST : ∀ i, Used ST.1.heap ST.1.top.toNat i → i ≠ Fresh ST.1 0 := fun i hi e => hfrIL (e ▸
      hi)
  have hfMIL : ∀ i, Used MIL.heap MIL.top.toNat i → i ≠ Fresh MIL 0 := fun i hi e => hfrIA (e ▸ hi)
  have hfuM : Used M.heap M.top.toNat f := hfn.2
  have hIAf : Fresh MIL 0 ≠ f := fun e => hfMIL f (hagIL.used (hag1.used hfuM)) e.symm
  have hILf : Fresh ST.1 0 ≠ f := fun e => hfST f (hag1.used hfuM) e.symm
  have hIAF : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[Fresh MIL 0]! =
      ⟨codeKind C_APP, ref (Fresh ST.1 0), cw, 0, 0⟩ := by
    rw [hkeepX MIA (Agree.refl _) _ hIAu hIAf, hgIA, hvIL]
  have hILF : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[Fresh ST.1 0]! =
      ⟨codeKind C_LAMBDA, UInt64.ofNat (bindVars bs).length, 0, ST.2, 0⟩ := by
    rw [hkeepX MIL hagIA _ hILu hILf, hgIL]
  have hOu4 : Used W4.heap W4.top.toNat (Fresh MC0 0) :=
    ⟨hnO.2.1, by have := hnO.2.2.1; have := htopW; have := ht4; omega, by
      rw [hO4]; exact (NewKind.code C_LAMBDA).ne_zero⟩
  have hOc0 : Fresh MC0 0 ≠ Fresh MIA 0 := fun e => hfrO (e ▸ hnC0.2)
  have hOF : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[Fresh MC0 0]! =
      ⟨codeKind C_LAMBDA, UInt64.ofNat (bindVars bs).length, 0, ref (Fresh MIA 0), 0⟩ := by
    rw [hkeepF _ hOu4 hOc0, hO4]
  have hnF : ∀ X i, NewIn m X i → Agree X MO → NewIn m (expanded (node U.1 C_APP (ref (Fresh MC0
      0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val) i := fun X i hi hX => by
    refine ⟨hi.1, husedF i ?_⟩
    by_cases hif : i = f
    · rw [hif]; exact ⟨hfn.2.1, by have := hfnO.2.2.1; have := htopW; have := ht4; omega, by
        rw [hf4, kindByte_frame _ _ (by decide)]; decide⟩
    · have hiO := hX.used hi.2
      have hiW : Used W.heap W.top.toNat i :=
        ⟨hi.2.1, by have := hiO.2.1; omega, by rw [hagW i hiO hif]; exact hiO.2.2⟩
      obtain ⟨hiC, hig, -⟩ := hfrW i hiO
      exact ⟨hi.2.1, by have := hiW.2.1; omega, by rw [hun4 i hiW hiC hig]; exact hiW.2.2⟩
  have hfF : (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).heap[f]! =
      ⟨mkKind K_FRAME X_LETREC 1, m.k, m.x, ref (Fresh MO 0), ref (Fresh MC0 0)⟩ := by
    rw [hkeepF f ⟨hfn.2.1, by have := hfnO.2.2.1; have := htopW; have := ht4; omega, by
      rw [hf4, kindByte_frame _ _ (by decide)]; decide⟩
      (fun e => hc0MIA f (hagIA.used (hagIL.used (hag1.used hfuM))) e), hf4]
  have hfk : kindByte (mkKind K_FRAME X_LETREC 1) = K_FRAME := kindByte_frame _ _ (by decide)
  have hfks0 : mkKind K_FRAME X_LETREC 0 ≠ mkKind K_FRAME X_SCOPE 0 := fun e => by
    have := congrArg subOf e
    rw [subOf_frame _ _ (by decide), subOf_frame _ _ (by decide)] at this
    exact absurd this (by decide)
  have htopF : MO.top.toNat ≤ (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).top.toNat := by
    have h1 := htopW; have h2 := ht4; have h3 := hagU.2; have h4 := hagA.2
    rw [hMbt] at h3; rw [hFt]; omega
  have hsetsne : setsOf (bindVars bs) ≠ [] := by
    intro e; have := congrArg List.length e; rw [setsOf_length, List.length_nil] at this; omega
  have hfkF : kindByte ((node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).heap[f]!).kind = K_FRAME := by
    rw [← hFh, hfF]; exact hfk
  -- the cell of the inner call is in use at the walk's start
  have hc0node : Used (node MO C_LAMBDA 0 0 NONE).heap (node MO C_LAMBDA 0 0 NONE).top.toNat
      (Fresh MIA 0) := by
    exact hagH.used (hagO.used hnC0.2)
  have hc0f : Fresh MIA 0 ≠ f := fun e => hc0MIA f (hagIA.used (hagIL.used (hag1.used hfuM))) e.symm
  have hc0H : Fresh MIA 0 ≠ Fresh MO 0 := fun e => hfrH (e ▸ hagO.used hnC0.2)
  have hc0P : ∀ (F' s : Slot) (X E : UInt64), Used (rebaseM { node MO C_LAMBDA 0 0 NONE with
      heap := (node MO C_LAMBDA 0 0 NONE).heap.set! f F' } (Fresh MO 0) s X E).heap
      (rebaseM { node MO C_LAMBDA 0 0 NONE with heap := (node MO C_LAMBDA 0 0 NONE).heap.set! f F' }
        (Fresh MO 0) s X E).top.toNat (Fresh MIA 0) := fun F' s X E => by
    refine ⟨hc0node.1, hc0node.2.1, ?_⟩
    show kindByte ((((node MO C_LAMBDA 0 0 NONE).heap.set! f F').set! (Fresh MO 0) s)[Fresh MIA
        0]!).kind ≠ 0
    rw [get_set_ne hc0H, get_set_ne hc0f]
    exact hc0node.2.2
  refine ⟨_, _, hreach4, XEnd.ok ht0 hns hxf rfl ?_ ?_ ?_, ?_⟩
  · show (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).k = m.k
    obtain ⟨_, _, _, _, _, e1⟩ := hrgA; obtain ⟨_, _, _, _, _, e2⟩ := hrgU
    rw [e1, e2, hMbk]
  · show room m ≤ room (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0) + _
    unfold expCost at hcost ⊢; omega
  · rw [show (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
      (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).val = ref (Fresh U.1 0) from hvA]
    refine .app (codeAt_new hnA hAF hltA) ?_ ?_ (by simp; omega)
    · rw [hAF]
      refine .lam (codeAt_new (hnF _ _ hnO (Agree.refl _)) hOF hltO) (by rw [hOF]; simp)
        (by simp; omega) (by rw [hOF]; rfl) ?_
      rw [hOF]
      simp only [Option.toList_none, List.append_nil, List.cons_append]
      rw [hS0] at hc0F
      refine .cons (codeAt_new (hnF _ _ hnC0 hagO) hc0F hltC0) ?_ ?_
      · rw [hc0F]
        refine .app (codeAt_new (hnF _ _ hnIA hagMIAO) hIAF hltIA) ?_ ?_ (by omega)
        · rw [hIAF]
          refine .lam (codeAt_new (hnF _ _ hnIL (hagIA.trans hagMIAO)) hILF hltIL)
            (by rw [hILF]; simp) (by simp; omega) (by rw [hILF]; rfl) ?_
          rw [hILF, dropLast_getLastD hsetsne]
          simp only [Option.toList_none, List.append_nil]
          exact chain_move X1 hxf htc (hkeepX ST.1 (hagIL.trans hagIA))
            (by have := htopF; have := hagIL.2; have := hagIA.2; have := hagMIAO.2; omega)
            (by rw [hag1.1 f hfuM, hf]; exact kindByte_frame _ _ (by decide))
            (by rw [hag1.1 f hfuM, hf]; exact hfks0) hfkF (hch1 hfd)
        · rw [hIAF]
          exact chain_move hx hxf htc (hkeepX M (hag1.trans (hagIL.trans hagIA)))
            (by have := hagMO.2; have := htopF; omega)
                (by rw [hf]; exact kindByte_frame _ _ (by decide))
            (by rw [hf]; exact hfks0) hfkF hinits
      · rw [hc0F, ← hes]
        exact chain_rebase hx4 hx4P.top hxf
          (fun i hi _ => hkeepF i hi.2 (fun e => hi.1 (e ▸ hc0P _ _ _ _)))
          (fun i hi hk' => hkeepF i (hi.mono (by have := hx4.top; omega)) (fun e => by
            rw [e, hc04, kindByte_codeKind _ (by decide)] at hk'
            rcases hk' with ⟨h1, _⟩ | h2
            · exact h1 rfl
            · have := congrArg kindByte h2
              rw [kindByte_codeKind _ (by decide), kindByte_frame _ _ (by decide)] at this
              exact absurd this (by decide)))
          (fun i hi => ⟨fun hu => hi.1 (hxP.used hu), husedF i hi.2⟩) hch4
    · rw [hAF, List.map_const']
      exact chain_agree XU hxf htc hagA hchU
  -- the literals: those of the initializers' chain, then those of the body's chain
  intro e' he' _
  cases he'
  rw [show (expanded (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0)
    (node U.1 C_APP (ref (Fresh MC0 0)) U.2 0).val).val = ref (Fresh U.1 0) from hvA]
  obtain ⟨-, hwb0, -⟩ := pair_words hrb0
  have hbodyM : footList M.heap (fb M.heap (fb M.heap m.x)) (.pair e more) =
      footList m.heap (fb m.heap (fb m.heap m.x)) (.pair e more) := by
    rw [hwM]; exact hwb0.footList_same hdsM
  refine LitsIn.append (A := chainFoot M.heap cw inits) (B := chainFoot W4.heap (ref C) es)
    (X := footList m.heap (fa m.heap (fb m.heap m.x)) bs)
    (Y := footList m.heap (fb m.heap (fb m.heap m.x)) (.pair e more)) ?_ hinN hfN4 hinIn
    (fun j hj => by have h1 := hsubB.subset (hfS4 j hj); rw [hfootO, hbodyM] at h1; exact h1)
    (hparts.nodup hs.tree) (fun j hj => hparts.subset hj)
  rw [codeFoot_app_ref _ (by omega), hAF]
  dsimp only
  rw [codeFoot_lam_ref _ (by omega), hOF]
  dsimp only
  rw [List.cons_append, chainFoot_cons_ref _ (by omega), hc0F, hS0]
  dsimp only
  rw [codeFoot_app_ref _ (by omega), hIAF]
  dsimp only
  rw [codeFoot_lam_ref _ (by omega), hILF]
  dsimp only
  rw [dropLast_getLastD hsetsne, chainFoot_setsOf, chainFoot_undefs, List.nil_append,
    List.append_nil, ← hes,
    chainFoot_move hx htc (hkeepX M (hag1.trans (hagIL.trans hagIA)))
      (by rw [hf]; exact kindByte_frame _ _ (by decide)) (by rw [hf]; exact hfks0) hinits,
    hch4.chainFoot_same (fun i _ hi _ => hkeepF i hi.2 (fun e => hi.1 (e ▸ hc0P _ _ _ _)))
      (fun i hi hk' => hkeepF i (hi.mono (by have := hx4.top; omega)) (fun e => by
        rw [e, hc04, kindByte_codeKind _ (by decide)] at hk'
        rcases hk' with ⟨h1, _⟩ | h2
        · exact h1 rfl
        · have := congrArg kindByte h2
          rw [kindByte_codeKind _ (by decide), kindByte_frame _ _ (by decide)] at this
          exact absurd this (by decide)))]

/-! ## The first step of `letrec` -/

theorem expandLetrec_bad {M : Machine} {tc : Nat} {form : UInt64} {rest : Datum}
    (hd : DatumRep M.heap tc (fb M.heap form) rest) (h : ∀ a d, rest ≠ .pair a d) :
    expandLetrec M form = syntaxError M M_BADFORM KW_LETREC := by
  have hp : isPair M.heap (fb M.heap form) = false := by
    rw [isPair_datum hd]; cases rest with
    | pair a d => exact absurd rfl (h a d)
    | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
  unfold expandLetrec; simp only [hp, Bool.false_eq_true, ite_false]

theorem expandLetrec_pair {M : Machine} {tc : Nat} {form : UInt64} {b body : Datum}
    (hd : DatumRep M.heap tc (fb M.heap form) (.pair b body)) :
    expandLetrec M form = startBindings (pushFrameN
      { scopeWithBindings M M.env (fa M.heap (fb M.heap form))
          (bindingPrefix M.heap (fa M.heap (fb M.heap form))) with
        env := (scopeWithBindings M M.env (fa M.heap (fb M.heap form))
          (bindingPrefix M.heap (fa M.heap (fb M.heap form)))).val }
      X_LETREC 0 form NONE (scopeWithBindings M M.env (fa M.heap (fb M.heap form))
        (bindingPrefix M.heap (fa M.heap (fb M.heap form)))).val)
      (fa M.heap (fb M.heap form)) KW_LETREC := by
  obtain ⟨-, -, hp⟩ := pair_words hd
  unfold expandLetrec; simp only [hp, ite_true]

/-- The step of the frame `X_LETREC` after the bindings. -/
theorem letrec_step {names : Array UInt64} {src : LeanExe.Bytes} {n0 : Nat} {m Wb : Machine}
    {f : Nat} {s : Slot} (hreach : ReachOff names src n0 m Wb) (hxb : XExt m Wb)
    (hmb : Wb.mode = EXPANDED) (hkb : Wb.k = ref f) (hf61 : f < 2 ^ 61) (hf : Wb.heap[f]! = s)
    (hsub : subOf s.kind = X_LETREC) :
    ∃ Wb', ReachOff names src (n0 + 1) m (retLetrec Wb') ∧ XExt m Wb' ∧ Wb'.heap = Wb.heap ∧
      Wb'.top = Wb.top ∧ Wb'.k = Wb.k ∧ Wb'.mode = Wb.mode ∧ room Wb' = room Wb := by
  obtain ⟨Wb', hret, hWb'⟩ := expandReturn_letrec hkb hf61 hf hsub
  refine ⟨Wb', ?_, by rw [hWb']; exact XExt.loc hxb _, by rw [hWb'], by rw [hWb'], by rw [hWb'],
    by rw [hWb'], by rw [hWb']; rfl⟩
  refine hreach.trans ?_
  rw [← hret, ← step_EXPANDED names src hmb]
  exact ReachOff.one hxb.live (by rw [hmb]; decide)
    ⟨by rw [hmb]; decide, by rw [hmb]; decide, by rw [hmb]; decide⟩

end XLet

open XLet in
/-- `let` (§4.2.2) from mode `EXPAND`: the run reaches the end that the reference's `expand` gives,
through steps from the expander's modes, with the literals of the code on disjoint slots of the
form's representation. -/
theorem formSpec_let : FormSpec (kw "let") := by
  intro N rest IH hN names src t0 tc m σ r hmode hs hr
  rw [modeResult_expand hmode] at hr
  cases hr
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hm := hs.inv
  have hlen0 := hs.len
  have hdat : DatumRep m.heap tc m.x (.pair (.sym (kw "let")) rest) := hs.datum
      (by rw [hmode]; decide)
  obtain ⟨m1, hstep, hm1⟩ := expandStep_form hdat isKeyword_let
  rw [kwCode_let, expandForm_let] at hstep
  have hx1 : XExt m m1 := by rw [hm1]; exact XExt.loc (XExt.refl hm hs.live) _
  have hreach1 : ReachOff names src 1 m (expandLet m1 m.x) := by
    rw [← hstep, ← step_EXPAND names src hmode]
    exact ReachOff.one hs.live (by rw [hmode]; decide)
      ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩
  have hm1h : m1.heap = m.heap := by rw [hm1]
  have hm1k : m1.k = m.k := by rw [hm1]
  have hm1e : m1.env = m.env := by rw [hm1]
  have hroom1 : room m1 = room m := by rw [hm1]; rfl
  obtain ⟨-, hrest, -⟩ := pair_words hdat
  rw [← hm1h] at hrest
  -- the form `(let v ...)` and a form that is no list
  by_cases hsym : ∃ v more, rest = .pair (.sym v) more
  · obtain ⟨v, more, rfl⟩ := hsym
    rw [expandLet_sym hrest] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [expand_let_sym]
    exact ⟨XEnd.error ht0 hns hx1 M_UNSUPPORTED KW_LET (by decide) ⟨rfl, by rw [kwCode_let]⟩
      (by omega), lits_error⟩
  by_cases hpr : ∃ b body, rest = .pair b body
  rotate_left
  · rw [expandLet_bad hrest fun a d e => hpr ⟨a, d, e⟩] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [expand_let_bad fun a d e => hpr ⟨a, d, e⟩]
    exact ⟨XEnd.error ht0 hns hx1 M_BADFORM KW_LET (by decide) ⟨rfl, by rw [kwCode_let]⟩
      (by omega), lits_error⟩
  obtain ⟨b, body, rfl⟩ := hpr
  have hb : ∀ v, b ≠ .sym v := fun v e => hsym ⟨v, body, by rw [e]⟩
  rw [expandLet_pair hrest hb] at hreach1
  rw [expand_let_pair body hb]
  have hdcd : datumCost (.pair (.sym (kw "let")) (.pair b body)) =
      datumCost b + datumCost body + 3 := by simp only [datumCost]; omega
  have hszd : datumSize (.pair (.sym (kw "let")) (.pair b body)) =
      datumSize b + datumSize body + 3 := by simp only [datumSize]; omega
  -- the frame `X_LET`
  by_cases h0 : room m1 = 0
  · exact ⟨1, _, hreach1, spent_xendL (spent_startBindings (spent_pushFrameN hx1 ht0 hns h0 _ _ _ _
      _) _ _) (by unfold expCost; omega)⟩
  obtain ⟨X2, hk2, hf2, hfn2, hroom2, hag2, henv2, -, -⟩ :=
    push_spec hx1 (by omega) X_LET 0 m.x NONE m1.env (by decide)
      (FixedSlot.frame (by decide) (by rw [hm1k]; exact hx1.anchored hs.k)
        (hx1.anchored (hdat.anchored.mono fun _ hj => hj.mono htc)) Anchored.none
        (by rw [hm1e]; exact hx1.anchored hs.scope.anchored))
  generalize hM2 : pushFrameN m1 X_LET 0 m.x NONE m1.env = M2 at *
  generalize hf : Fresh m1 0 = f at *
  have hm1t : m1.top = m.top := by rw [hm1]
  obtain ⟨hbs2, hbody2, -⟩ := pair_words (hag2.datum (by rw [hm1t]; exact htc) hrest)
  have hsc2 : ScopeRep M2.heap M2.top.toNat M2.env σ := by rw [henv2, hm1e]; exact hs.scope.ext X2
  have htc2 : tc ≤ M2.top.toNat := by have := hag2.2; rw [hm1t] at this; omega
  have hf2' : M2.heap[f]! = ⟨mkKind K_FRAME X_LET 0, m.k, m.x, NONE, m.env⟩ := by
    rw [hf2, hm1k, hm1e]
  -- the footprint of the bindings
  have hdsm2 : DataSame m.heap M2.heap tc := DataSame.of_agree fun i hi => X2.agree i (hi.mono htc)
  obtain ⟨-, hrest0, -⟩ := pair_words hdat
  obtain ⟨hbs0, -, -⟩ := pair_words hrest0
  have hfootbs : footList M2.heap (fa M2.heap (fb m1.heap m.x)) b =
      footList m.heap (fa m.heap (fb m.heap m.x)) b := by
    rw [hm1h, (pair_same hrest0 hdsm2).1]; exact hbs0.footList_same hdsm2
  have htreebs : (footList m.heap (fa m.heap (fb m.heap m.x)) b).Nodup :=
    hs.tree.sublist ((List.sublist_append_left _ _).trans (form_parts m.heap m.x _ b body))
  by_cases hbn : b = .nil
  · subst hbn
    rw [startBindings_nil hbs2] at hreach1
    exact let_tail IH hs hN hmode hreach1 (X2.upd _ _ _ _ _ _) rfl hk2 hfn2 hf2' rfl .nil
      (by rw [chainFoot_nil]; exact List.nodup_nil) (by rw [chainFoot_nil]; intro j hj; cases hj)
      (by show room m + 0 + _ + 4 ≤ room M2 + _; unfold expCost; simp only [datumCost] at hdcd ⊢
          omega)
  by_cases hg : isGood b = true
  rotate_left
  · have hg' : isGood b = false := by simpa using hg
    rw [startBindings_bad hbs2 hbn hg'] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [expandBindings_bad hbn fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)]
    exact ⟨XEnd.error ht0 hns X2 M_BADFORM KW_LET (by decide) ⟨rfl, by rw [kwCode_let]⟩
      (by unfold expCost; omega), lits_error⟩
  obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
  by_cases hv : isKeyword v = true
  · rw [startBindings_kw hbs2 hv] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [bindings_kw hv]
    exact ⟨XEnd.error ht0 hns X2 M_KEYWORD (kwCode v) (by decide) ⟨rfl, rfl⟩
      (by unfold expCost; omega), lits_error⟩
  have hv' : isKeyword v = false := by simpa using hv
  have hdcb : datumCost (.pair (.pair (.sym v) (.pair a .nil)) more) =
      datumCost a + datumCost more + 5 := by simp only [datumCost]; omega
  have hszb : datumSize (.pair (.pair (.sym v) (.pair a .nil)) more) =
      datumSize a + datumSize more + 5 := by simp only [datumSize]; omega
  by_cases hr2 : 2 ≤ room M2
  rotate_left
  · exact ⟨1, _, hreach1, spent_xendL (startBindings_full ht0 hns X2 hk2 hfn2 hf2'
      (NewKind.frame X_LET 0) hbs2 hv' (by omega)) (by unfold expCost; omega)⟩
  obtain ⟨W, hW, hbat, hWf, hagW, htopW, hroomW, henvW, hfc, hfg, hsubW⟩ :=
    startBindings_good (sub := X_LET) X2 hk2 hfn2 hf2' (by decide) (by decide) htc2 hbs2 hsc2 hv'
        hr2 (by rw [hfootbs]; exact htreebs)
  rw [hW] at hreach1
  rw [← kwCode_let] at hbat
  have hbl := bindVars_lt more
  obtain ⟨n2, Wb, hr2', hbe⟩ := bind_walk (k := kw "let") IH hs more v a W _ _ _ _ σ hv'
    (by simp only [datumSize] at hN ⊢; omega) (by omega) hbat
  rcases hbe.out with ⟨hst, hlt⟩ |
      ⟨vs, es, hres, hxb, hmb, hkb, hvb, htb, hroomb, hunb, hchb, hfNb, hfSb⟩ |
      ⟨err, hres, hroomE, hagb, hfixb, hsyn⟩
  · exact ⟨_, Wb, hreach1.trans hr2', ⟨hbe.inv, hbe.regs, hbe.top_le, hbe.noSyms, hbe.plain,
      Or.inl ⟨hst, by unfold expCost; omega⟩⟩, lits_fail (by rw [hst]; decide)⟩
  · have hfW : Used W.heap W.top.toNat f :=
      ⟨hfn2.2.1, by have := hfn2.2.2.1; omega, by
        rw [hWf, kindByte_frame _ _ (by decide)]; decide⟩
    rw [hres]
    exact let_tail IH hs hN hmode (hreach1.trans hr2') hxb hmb hkb
      (hfn2.mono (by omega) (by rw [hunb f hfW hfc hfg, hWf, hf2']))
          (by rw [hunb f hfW hfc hfg, hWf])
      hres hchb hfNb (fun j hj => by have := hsubW.subset (hfSb j hj); rwa [hfootbs] at this)
      (by unfold expCost; omega)
  · refine ⟨_, Wb, hreach1.trans hr2', ⟨hbe.inv, hbe.regs, hbe.top_le, hbe.noSyms, hbe.plain,
      Or.inr (Or.inr ⟨err, by rw [hres]; rfl, by unfold expCost; omega, hagb, hfixb, hsyn⟩)⟩,
      fun _ h => by rw [hres] at h; cases h⟩


open XLet in
/-- `letrec` (§4.2.2) from mode `EXPAND`: the run reaches the end that the reference's `expand`
gives, through steps from the expander's modes, with the literals of the code on disjoint slots of
the form's representation. -/
theorem formSpec_letrec : FormSpec (kw "letrec") := by
  intro N rest IH hN names src t0 tc m σ r hmode hs hr
  rw [modeResult_expand hmode] at hr
  cases hr
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hm := hs.inv
  have hlen0 := hs.len
  have hdat : DatumRep m.heap tc m.x (.pair (.sym (kw "letrec")) rest) :=
    hs.datum (by rw [hmode]; decide)
  obtain ⟨m1, hstep, hm1⟩ := expandStep_form hdat isKeyword_letrec
  rw [kwCode_letrec, expandForm_letrec] at hstep
  have hx1 : XExt m m1 := by rw [hm1]; exact XExt.loc (XExt.refl hm hs.live) _
  have hreach1 : ReachOff names src 1 m (expandLetrec m1 m.x) := by
    rw [← hstep, ← step_EXPAND names src hmode]
    exact ReachOff.one hs.live (by rw [hmode]; decide)
      ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩
  have hm1h : m1.heap = m.heap := by rw [hm1]
  have hm1k : m1.k = m.k := by rw [hm1]
  have hm1e : m1.env = m.env := by rw [hm1]
  have hm1t : m1.top = m.top := by rw [hm1]
  have hm1m : m1.mode = m.mode := by rw [hm1]
  have hroom1 : room m1 = room m := by rw [hm1]; rfl
  obtain ⟨-, hrest, -⟩ := pair_words hdat
  rw [← hm1h] at hrest
  by_cases hpr : ∃ b body, rest = .pair b body
  rotate_left
  · rw [expandLetrec_bad hrest fun a d e => hpr ⟨a, d, e⟩] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [expand_letrec_bad fun a d e => hpr ⟨a, d, e⟩]
    exact ⟨XEnd.error ht0 hns hx1 M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by omega), lits_error⟩
  obtain ⟨b, body, rfl⟩ := hpr
  rw [expandLetrec_pair hrest] at hreach1
  rw [expand_letrec_pair]
  have hdcd : datumCost (.pair (.sym (kw "letrec")) (.pair b body)) =
      datumCost b + datumCost body + 3 := by simp only [datumCost]; omega
  have hszd : datumSize (.pair (.sym (kw "letrec")) (.pair b body)) =
      datumSize b + datumSize body + 3 := by simp only [datumSize]; omega
  obtain ⟨hbs1, hbody1, -⟩ := pair_words hrest
  have hbl := bindVars_lt b
  have h5 := bindVars_five b
  have hsc := datumSize_le_cost b
  rw [bindingPrefix_eq hbs1 (by omega)] at hreach1
  have htc1 : tc ≤ m1.top.toNat := by rw [hm1t]; exact htc
  have hsc1' : ScopeRep m1.heap m1.top.toNat m1.env σ := by rw [hm1e]; exact hs.scope.ext hx1
  -- the scope of the variables
  rcases scope_spec ht0 hns hx1 htc1 hbs1 (le_refl _) (by omega) hsc1' with ⟨hlt, hsp⟩ |
    ⟨hle, X1, hroomS, hag1, hsc1, hR1⟩
  · exact ⟨1, _, hreach1, spent_xendL (spent_startBindings ((hsp.upd _ _ _ _ _ _).pushFrameN _ _ _
      _ _) _ _) (by unfold expCost; omega)⟩
  generalize hM1 : scopeWithBindings m1 m1.env (fa m1.heap (fb m1.heap m.x))
    (UInt64.ofNat (bindVars b).length) = M1 at hreach1 X1 hroomS hag1 hsc1 hR1
  rw [List.take_length] at hsc1
  have hM1k : M1.k = m.k := by obtain ⟨_, _, _, _, _, e⟩ := hR1; rw [e, hm1k]
  have X1' : XExt m { M1 with env := M1.val } := X1.upd M1.x M1.val M1.val M1.nargs M1.mode M1.k
  have hroomM1' : room { M1 with env := M1.val } = room M1 := rfl
  by_cases h0 : room M1 = 0
  · exact ⟨1, _, hreach1, spent_xendL (spent_startBindings (spent_pushFrameN X1' ht0 hns h0 _ _ _ _
      _) _ _) (by unfold expCost; omega)⟩
  obtain ⟨X2, hk2, hf2, hfn2, hroom2, hag2, henv2, -, -⟩ :=
    push_spec X1' (by show 0 < room M1; omega) X_LETREC 0 m.x NONE M1.val (by decide)
      (FixedSlot.frame (by decide) (by show Anchored _ _ M1.k; rw [hM1k]; exact X1.anchored hs.k)
        (X1.anchored (hdat.anchored.mono fun _ hj => hj.mono htc)) Anchored.none hsc1.anchored)
  generalize hM2 : pushFrameN { M1 with env := M1.val } X_LETREC 0 m.x NONE M1.val = M2 at *
  generalize hf : Fresh { M1 with env := M1.val } 0 = f at *
  have hag2' : Agree M1 M2 := hag2
  have hroom2' : room M2 + 1 = room M1 := hroom2
  have hf2' : M2.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, NONE, M1.val⟩ := by
    rw [hf2]; show (⟨_, M1.k, _, _, _⟩ : Slot) = _; rw [hM1k]
  have hbs2 : DatumRep M2.heap tc (fa m1.heap (fb m1.heap m.x)) b :=
    hag2'.datum (by have := hag1.2; omega) (hag1.datum htc1 hbs1)
  have hsc2 : ScopeRep M2.heap M2.top.toNat M2.env ((bindVars b).map Var.id ++ σ) := by
    rw [henv2]; exact hag2'.scope hsc1
  have htc2 : tc ≤ M2.top.toNat := by have := hag1.2; have := hag2'.2; omega
  have hfM1 : ∀ i, Used M1.heap M1.top.toNat i → i ≠ f := fun i hi e => by
    rw [← hf] at e; exact fresh_not_used X1'.inv 0 (e ▸ hi)
  -- the footprint of the bindings
  have hdsm2 : DataSame m.heap M2.heap tc := DataSame.of_agree fun i hi => X2.agree i (hi.mono htc)
  have hbs0 : DatumRep m.heap tc (fa m.heap (fb m.heap m.x)) b := by rw [← hm1h]; exact hbs1
  have hfootbs : footList M2.heap (fa m1.heap (fb m1.heap m.x)) b =
      footList m.heap (fa m.heap (fb m.heap m.x)) b := by
    rw [hm1h]; exact hbs0.footList_same hdsm2
  have htreebs : (footList m.heap (fa m.heap (fb m.heap m.x)) b).Nodup :=
    hs.tree.sublist ((List.sublist_append_left _ _).trans (form_parts m.heap m.x _ b body))
  by_cases hbn : b = .nil
  · subst hbn
    have hb0 : (bindVars Datum.nil).length = 0 := rfl
    rw [startBindings_nil hbs2] at hreach1
    obtain ⟨Wb', hreach', hxb', hWh, hWt, hWk, hWm, hWr⟩ := letrec_step hreach1 (X2.upd _ _ _ _ _ _)
      rfl hk2 (by have := hfn2.2.2.1; have := X2.inv.top_lt; omega) hf2' (subOf_frame _ _)
    exact letrec_nil IH hs hN hmode hreach' hxb' (by rw [hWm]) (by rw [hWk]; exact hk2)
      (hfn2.mono (by rw [hWt]) (by rw [hWh])) (by rw [hWh]; exact hf2')
      (by rw [hWh, hWt]; exact hag2'.scope hsc1)
      (by rw [hWr]; show room m + 8 + _ ≤ room M2 + _; unfold expCost
          simp only [datumCost] at hdcd ⊢; omega)
  by_cases hg : isGood b = true
  rotate_left
  · have hg' : isGood b = false := by simpa using hg
    rw [startBindings_bad hbs2 hbn hg'] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [expandBindings_bad hbn fun v a more e => hg (isGood_iff.mpr ⟨v, a, more, e⟩)]
    exact ⟨XEnd.error ht0 hns X2 M_BADFORM KW_LETREC (by decide) ⟨rfl, by rw [kwCode_letrec]⟩
      (by unfold expCost; omega), lits_error⟩
  obtain ⟨v, a, more, rfl⟩ := isGood_iff.mp hg
  by_cases hv : isKeyword v = true
  · rw [startBindings_kw hbs2 hv] at hreach1
    refine ⟨1, _, hreach1, ?_⟩
    rw [bindings_kw hv]
    exact ⟨XEnd.error ht0 hns X2 M_KEYWORD (kwCode v) (by decide) ⟨rfl, rfl⟩
      (by unfold expCost; omega), lits_error⟩
  have hv' : isKeyword v = false := by simpa using hv
  have hdcb : datumCost (.pair (.pair (.sym v) (.pair a .nil)) more) =
      datumCost a + datumCost more + 5 := by simp only [datumCost]; omega
  have hszb : datumSize (.pair (.pair (.sym v) (.pair a .nil)) more) =
      datumSize a + datumSize more + 5 := by simp only [datumSize]; omega
  have hbvl : (bindVars (.pair (.pair (.sym v) (.pair a .nil)) more)).length =
      (bindVars more).length + 1 := by rw [bindVars_cons]; rfl
  by_cases hr2 : 2 ≤ room M2
  rotate_left
  · exact ⟨1, _, hreach1, spent_xendL (startBindings_full ht0 hns X2 hk2 hfn2 hf2'
      (NewKind.frame X_LETREC 0) hbs2 hv' (by omega)) (by unfold expCost; omega)⟩
  obtain ⟨W, hW, hbat, hWf, hagW, htopW, hroomW, henvW, hfc, hfg, hsubW⟩ :=
    startBindings_good (sub := X_LETREC) X2 hk2 hfn2 hf2' (by decide) (by decide) htc2 hbs2 hsc2
        hv' hr2 (by rw [hfootbs]; exact htreebs)
  rw [hW] at hreach1
  rw [← kwCode_letrec] at hbat
  have hblm := bindVars_lt more
  obtain ⟨n2, Wb, hr2', hbe⟩ := bind_walk (k := kw "letrec") IH hs more v a W _ _ _ _ _ hv'
    (by simp only [datumSize] at hN ⊢; omega)
    (by simp only [List.length_append, List.length_map]; omega) hbat
  rcases hbe.out with ⟨hst, hlt⟩ |
      ⟨vs, es, hres, hxb, hmb, hkb, hvb, htb, hroomb, hunb, hchb, hfNb, hfSb⟩ |
      ⟨err, hres, hroomE, hagb, hfixb, hsyn⟩
  · exact ⟨_, Wb, hreach1.trans hr2', ⟨hbe.inv, hbe.regs, hbe.top_le, hbe.noSyms, hbe.plain,
      Or.inl ⟨hst, by unfold expCost; omega⟩⟩, lits_fail (by rw [hst]; decide)⟩
  rotate_left
  · refine ⟨_, Wb, hreach1.trans hr2', ⟨hbe.inv, hbe.regs, hbe.top_le, hbe.noSyms, hbe.plain,
      Or.inr (Or.inr ⟨err, by rw [hres]; rfl, by unfold expCost; omega, hagb, hfixb, hsyn⟩)⟩,
      fun _ h => by rw [hres] at h; cases h⟩
  obtain ⟨hvs, hil, hpl⟩ := expandBindings_ok hres
  subst hvs
  have hfW : Used W.heap W.top.toNat f :=
    ⟨hfn2.2.1, by have := hfn2.2.2.1; omega, by rw [hWf, kindByte_frame _ _ (by decide)]; decide⟩
  have hfb : Wb.heap[f]! = ⟨mkKind K_FRAME X_LETREC 0, m.k, m.x, ref (Fresh M2 0), M1.val⟩ := by
    rw [hunb f hfW hfc hfg, hWf]
  obtain ⟨Wb', hreach', hxb', hWh, hWt, hWk, hWm, hWr⟩ := letrec_step (hreach1.trans hr2') hxb hmb
      hkb
    (by have := hfn2.2.2.1; have := X2.inv.top_lt; omega) hfb (subOf_frame _ _)
  -- the slots in use after the scope are kept
  have hagM1W : Agree M1 Wb := by
    refine ⟨fun i hi => ?_, by have := hag2'.2; have := htopW; have := htb; omega⟩
    have hif := hfM1 i hi
    have hi2 := hag2'.used hi
    have hiW : Used W.heap W.top.toNat i :=
      ⟨hi.1, by have := hi2.2.1; omega, by rw [hagW i hi2 hif]; exact hi2.2.2⟩
    have hic : i ≠ Fresh M2 0 := fun e => fresh_not_used X2.inv 0 (e ▸ hi2)
    have hig : i ≠ Fresh M2 1 := fun e => fresh_not_used X2.inv 1 (e ▸ hi2)
    rw [hunb i hiW hic hig, hagW i hi2 hif, hag2'.1 i hi]
  have hNW : NewIn m Wb' = NewIn m Wb := by funext i; unfold NewIn; rw [hWh, hWt]
  rw [hres]
  refine letrec_cons IH hs hN hmode hreach' hxb' (by rw [hWm]; exact hmb) (by rw [hWk]; exact hkb)
    ⟨hfn2.1, hfn2.2.1, by rw [hWt]; have := hfn2.2.2.1; have := htopW; have := htb; omega, by
      rw [hWh, hfb, kindByte_frame _ _ (by decide)]; decide⟩
    (by rw [hWh]; exact hfb) (by simp [bindVars_cons]) hpl hil
    (by rw [hWh, hWt]; exact hagM1W.scope hsc1) (by rw [hNW, hWh]; exact hchb)
    (by rw [hWh]; exact hfNb)
    (by rw [hWh]; exact fun j hj => by have := hsubW.subset (hfSb j hj); rwa [hfootbs] at this)
    (by rw [hWr]; unfold expCost; omega)

end Demos.Scheme.Refinement
