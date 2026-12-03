module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! Quasiquotation in part R2 (§4.2.6, §7.1.4).  The keyword `quasiquote` enters the mode `EXP_QQ`
with the template in `x` and the depth 1 in `nargs`, and each step of `EXP_QQ` follows the
reference's `qq`: an unquotation at depth 1 expands its expression in mode `EXPAND`; a deeper
unquotation and a quasiquotation expand their template at the depth one less or one more under a
frame `X_QQWRAP`, which builds the call of `list`; a pair expands its car, or the expression or
template of a splicing unquotation in its car, and then its cdr under a frame `X_QQCONS` or
`X_QQAPPEND`, which builds the call of `cons` or `append`; a vector builds a fresh list of its
elements and expands it under a frame `X_QQVEC`, which builds the call of `list->vector`; and an
atom is quoted.  `formSpec_quasiquote` and `modeSpec_qq` state the keyword and the mode as cases
of the induction of part R2. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw expand qq callPrim quoteCore isKeyword)

namespace XQQ

/-! ## The reference -/

theorem kwCode_quasiquote : kwCode (kw "quasiquote") = KW_QUASIQUOTE := by decide +kernel

theorem kwCode_unquote : kwCode (kw "unquote") = KW_UNQUOTE := by decide +kernel

theorem kwCode_splicing : kwCode (kw "unquote-splicing") = KW_UNQUOTE_SPLICING := by
  decide +kernel

theorem isKeyword_quasiquote : isKeyword (kw "quasiquote") = true := by decide +kernel

theorem isKeyword_unquote : isKeyword (kw "unquote") = true := by decide +kernel

theorem isKeyword_splicing : isKeyword (kw "unquote-splicing") = true := by decide +kernel

/-- A spelling has the keyword code of a keyword exactly when it is that keyword. -/
theorem kwCode_eq_iff {s s' : Sym} (h : isKeyword s' = true) : kwCode s = kwCode s' ↔ s = s' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have hne := kwCode_keyword h
  have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
  unfold kwCode at e hne
  cases h2 : Demos.Scheme.Semantics.keywords.findIdx? (· == s') with
  | none => rw [h2] at hne; exact absurd rfl hne
  | some j =>
    obtain ⟨hj, hpj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h2
    cases h1 : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
    | none =>
      rw [h1, h2] at e
      have := congrArg UInt64.toNat e
      simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none] at this
      rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
      omega
    | some i =>
      obtain ⟨hi, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h1
      rw [h1, h2] at e
      have := congrArg UInt64.toNat e
      simp only [Option.map_some, Option.getD_some] at this
      rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
        simp only [UInt64.size]; omega), UInt64.toNat_ofNat_of_lt' (by
        simp only [UInt64.size]; omega)] at this
      have eij : i = j := by omega
      subst eij
      simp only [beq_iff_eq] at hpi hpj
      exact hpi.symm.trans hpj

theorem kwCode_ne {s s' : Sym} (h : isKeyword s' = true) (hs : s ≠ s') : kwCode s ≠ kwCode s' :=
  fun e => hs ((kwCode_eq_iff h).mp e)

/-- The code of `p` applied to the results of two expansions, with the first error. -/
def pairRes (p : Prim) (r1 r2 : Except SyntaxError Expr) : Except SyntaxError Expr :=
  match r1, r2 with
  | .ok x, .ok y => .ok (callPrim p [x, y])
  | .error err, _ => .error err
  | _, .error err => .error err

/-- The code of `list` applied to the quoted symbol `s` and the result of an expansion. -/
def wrapRes (s : Sym) (r : Except SyntaxError Expr) : Except SyntaxError Expr :=
  match r with
  | .ok x => .ok (callPrim .list [quoteCore (.sym s), x])
  | .error err => .error err

/-- The code of `list->vector` applied to the result of an expansion. -/
def vecRes (r : Except SyntaxError Expr) : Except SyntaxError Expr :=
  match r with
  | .ok x => .ok (callPrim .listToVector [x])
  | .error err => .error err

theorem pairRes_error (p : Prim) (err : SyntaxError) (r : Except SyntaxError Expr) :
    pairRes p (.error err) r = .error err := by
  cases r <;> rfl

theorem qq_unquote_one (e : Datum) :
    qq 1 (.pair (.sym (kw "unquote")) (.pair e .nil)) = expand e := by
  rw [Demos.Scheme.Semantics.qq.eq_1]; simp

theorem qq_unquote_deep {D : Nat} (hD : D ≠ 1) (e : Datum) :
    qq D (.pair (.sym (kw "unquote")) (.pair e .nil)) = wrapRes (kw "unquote") (qq (D - 1) e) := by
  rw [Demos.Scheme.Semantics.qq.eq_1]
  simp only [beq_self_eq_true, ite_true, beq_eq_false_iff_ne.mpr hD, Bool.false_eq_true, ite_false]
  cases qq (D - 1) e <;> rfl

theorem qq_quasi (D : Nat) (e : Datum) :
    qq D (.pair (.sym (kw "quasiquote")) (.pair e .nil)) =
      wrapRes (kw "quasiquote") (qq (D + 1) e) := by
  have h1 : (kw "quasiquote" == kw "unquote") = false := by decide +kernel
  rw [Demos.Scheme.Semantics.qq.eq_1]
  simp only [h1, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
  cases qq (D + 1) e <;> rfl

/-- A template `(unquote . rest)` or `(quasiquote . rest)` whose `rest` is no list of one element
is a syntax error. -/
theorem qq_bad {D : Nat} {s : Sym} {rest : Datum} (hs : s = kw "unquote" ∨ s = kw "quasiquote")
    (h : ∀ e, rest ≠ .pair e .nil) : qq D (.pair (.sym s) rest) = .error .template := by
  rw [Demos.Scheme.Semantics.qq.eq_2 D rest s fun e he => h e he]
  rcases hs with rfl | rfl
  · simp
  · have h1 : (kw "quasiquote" == kw "unquote") = false := by decide +kernel
    simp [h1]

theorem qq_splicing_sym (D : Nat) (rest : Datum) :
    qq D (.pair (.sym (kw "unquote-splicing")) rest) = .error .template := by
  have h1 : (kw "unquote-splicing" == kw "unquote") = false := by decide +kernel
  have h2 : (kw "unquote-splicing" == kw "quasiquote") = false := by decide +kernel
  by_cases hr : ∃ e, rest = .pair e .nil
  · obtain ⟨e, rfl⟩ := hr
    rw [Demos.Scheme.Semantics.qq.eq_1]; simp [h1, h2]
  · rw [Demos.Scheme.Semantics.qq.eq_2 D rest _ fun e he => hr ⟨e, he⟩]; simp [h1, h2]

theorem qq_splice_one (e rest : Datum) :
    qq 1 (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) =
      pairRes .append (expand e) (qq 1 rest) := by
  rw [Demos.Scheme.Semantics.qq.eq_3]; simp only [beq_self_eq_true, ite_true]; rfl

theorem qq_splice_deep {D : Nat} (hD : D ≠ 1) (e rest : Datum) :
    qq D (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) =
      pairRes .cons (wrapRes (kw "unquote-splicing") (qq (D - 1) e)) (qq D rest) := by
  rw [Demos.Scheme.Semantics.qq.eq_3]
  simp only [beq_self_eq_true, ite_true, beq_eq_false_iff_ne.mpr hD, Bool.false_eq_true, ite_false]
  cases qq (D - 1) e <;> cases qq D rest <;> rfl

/-- A template pair whose car is no unquotation, quasiquotation, or splicing unquotation. -/
def Plain (a : Datum) : Prop :=
  (∀ s, a = .sym s → s ≠ kw "unquote" ∧ s ≠ kw "quasiquote" ∧ s ≠ kw "unquote-splicing") ∧
    ∀ s e, a = .pair (.sym s) (.pair e .nil) → s ≠ kw "unquote-splicing"

theorem qq_plain {D : Nat} {a : Datum} (ha : Plain a) (rest : Datum) :
    qq D (.pair a rest) = pairRes .cons (qq D a) (qq D rest) := by
  by_cases hs : ∃ s, a = .sym s
  · obtain ⟨s, rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := ha.1 s rfl
    have e1 : (s == kw "unquote") = false := beq_eq_false_iff_ne.mpr h1
    have e2 : (s == kw "quasiquote") = false := beq_eq_false_iff_ne.mpr h2
    have e3 : (s == kw "unquote-splicing") = false := beq_eq_false_iff_ne.mpr h3
    by_cases hr : ∃ e, rest = .pair e .nil
    · obtain ⟨e, rfl⟩ := hr
      rw [Demos.Scheme.Semantics.qq.eq_1]; simp only [e1, e2, e3, Bool.false_eq_true, ite_false]
      rfl
    · rw [Demos.Scheme.Semantics.qq.eq_2 D rest s fun e he => hr ⟨e, he⟩]
      simp only [e1, e2, e3, Bool.false_eq_true, ite_false]; rfl
  by_cases hp : ∃ s e, a = .pair (.sym s) (.pair e .nil)
  · obtain ⟨s, e, rfl⟩ := hp
    have e3 : (s == kw "unquote-splicing") = false := beq_eq_false_iff_ne.mpr (ha.2 s e rfl)
    rw [Demos.Scheme.Semantics.qq.eq_3]; simp only [e3, Bool.false_eq_true, ite_false]; rfl
  · rw [Demos.Scheme.Semantics.qq.eq_4 D a rest (fun s h => hs ⟨s, h⟩)
      (fun s e h => hp ⟨s, e, h⟩)]
    rfl

theorem qq_vec (D : Nat) (elems : Datum) : qq D (.vec elems) = vecRes (qq D elems) := by
  rw [Demos.Scheme.Semantics.qq.eq_5]; cases qq D elems <;> rfl

theorem qq_sym (D : Nat) (s : Sym) : qq D (.sym s) =
    if s = kw "quasiquote" ∨ s = kw "unquote" ∨ s = kw "unquote-splicing" then .error .template
    else .ok (quoteCore (.sym s)) := by
  rw [Demos.Scheme.Semantics.qq.eq_6]
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem qq_atom (D : Nat) {d : Datum} (h1 : ∀ a rest, d ≠ .pair a rest) (h2 : ∀ e, d ≠ .vec e)
    (h3 : ∀ s, d ≠ .sym s) : qq D d = .ok (quoteCore d) :=
  Demos.Scheme.Semantics.qq.eq_7 D d h1 h2 h3


/-! ## The words of a template -/

theorem pair_words {h : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) :
    DatumRep h t (fa h w) a ∧ DatumRep h t (fb h w) d ∧ isPair h w = true := by
  refine ⟨?_, ?_, by rw [isPair_datum hd]; rfl⟩ <;>
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv
  · rw [ho.1, fa_at _ ho.lt]; exact ha
  · rw [ho.1, fb_at _ ho.lt]; exact hb

theorem mix_words {h : Array Slot} {tc T : Nat} {w : UInt64} {a d : Datum} (htc : tc ≤ T)
    (hd : MixRep h tc T w (.pair a d)) :
    isPair h w = true ∧ DatumRep h tc (fa h w) a ∧ MixRep h tc T (fb h w) d := by
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv htc
  refine ⟨?_, by rw [ho.1, fa_at h ho.lt]; exact ha, by rw [ho.1, fb_at h ho.lt]; exact hb⟩
  unfold isPair isKind
  rw [kindAt_obj h ho, hk, kindByte_mkKind (by decide) (by decide)]
  exact beq_self_eq_true _

theorem mix_isPair {h : Array Slot} {tc T : Nat} {w : UInt64} {d : Datum}
    (hd : MixRep h tc T w d) : isPair h w = (datumKind d == K_PAIR) := by
  cases hd with
  | dat hd => exact isPair_datum hd
  | pair ho hk _ _ =>
    unfold isPair isKind
    rw [kindAt_obj h ho, hk, kindByte_mkKind (by decide) (by decide)]
    rfl

theorem mix_eq_nil {h : Array Slot} {tc T : Nat} {w : UInt64} {d : Datum}
    (hd : MixRep h tc T w d) : w = NILV ↔ d = .nil := by
  cases hd with
  | dat hd => exact hd.eq_nil
  | pair ho _ _ _ => exact ⟨fun e => absurd e (ref_ne_of_tag ho (by decide)), fun e => nomatch e⟩

theorem mix_datum {h : Array Slot} {tc T : Nat} {w : UInt64} {d : Datum}
    (hd : MixRep h tc T w d) (hp : ∀ a b, d ≠ .pair a b) : DatumRep h tc w d := by
  cases hd with
  | dat hd => exact hd
  | pair _ _ _ _ => exact absurd rfl (hp _ _)

/-- The keyword code that `keywordOf` reads from the word of a datum. -/
def qkw : Datum → UInt64
  | .sym s => kwCode s
  | _ => 0

theorem keywordOf_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : keywordOf h w = qkw d := by
  cases d with
  | sym s => exact hd.sym_inv.keywordOf
  | _ =>
    unfold keywordOf; rw [isKind_datum hd]
    simp [qkw, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

/-- Whether a list has exactly one element. -/
def isOne : Datum → Bool
  | .pair _ .nil => true
  | _ => false

theorem one_eq {h : Array Slot} {tc T : Nat} {w : UInt64} {d : Datum} (htc : tc ≤ T)
    (hd : MixRep h tc T w d) : (isPair h w && fb h w == NILV) = isOne d := by
  cases d with
  | pair a r =>
    obtain ⟨hp, -, hr⟩ := mix_words htc hd
    rw [hp, Bool.true_and]
    cases r with
    | nil => rw [(mix_eq_nil hr).mpr rfl]; rfl
    | _ => rw [beq_eq_false_iff_ne.mpr (fun e => nomatch (mix_eq_nil hr).mp e)]; rfl
  | _ =>
    rw [mix_isPair hd]
    simp [isOne, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

/-- Whether a datum is a splicing unquotation `(unquote-splicing e)`. -/
def isSplice : Datum → Bool
  | .pair (.sym s) (.pair _ .nil) => s == kw "unquote-splicing"
  | _ => false

theorem kwCode_splicing_beq (s : Sym) :
    (kwCode s == KW_UNQUOTE_SPLICING) = (s == kw "unquote-splicing") := by
  rw [← kwCode_splicing]
  cases e : (s == kw "unquote-splicing")
  · exact beq_eq_false_iff_ne.mpr (kwCode_ne isKeyword_splicing (by simpa using e))
  · rw [beq_iff_eq.mp e]; exact beq_self_eq_true _

/-- The test of `expandQQ` for a splicing unquotation, on the word of a datum `a`, is
`isSplice a`. -/
theorem splice_eq {h : Array Slot} {t : Nat} {w : UInt64} {a : Datum} (hd : DatumRep h t w a) :
    (isPair h w && keywordOf h (fa h w) == KW_UNQUOTE_SPLICING && isPair h (fb h w) &&
      fb h (fb h w) == NILV) = isSplice a := by
  cases a with
  | pair x y =>
    obtain ⟨hx, hy, hp⟩ := pair_words hd
    rw [hp, keywordOf_datum hx, isPair_datum hy]
    cases x with
    | sym s =>
      cases y with
      | pair z u =>
        obtain ⟨-, hu, -⟩ := pair_words hy
        simp only [qkw, kwCode_splicing_beq, datumKind, beq_self_eq_true, Bool.true_and,
          Bool.and_true]
        cases u with
        | nil => rw [hu.eq_nil.mpr rfl]; simp [isSplice]
        | _ =>
          rw [beq_eq_false_iff_ne.mpr (fun e => nomatch hu.eq_nil.mp e)]
          simp [isSplice]
      | _ => simp [qkw, isSplice, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
    | _ => simp [qkw, isSplice, KW_UNQUOTE_SPLICING]
  | _ => rw [isPair_datum hd]; simp [isSplice, datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

/-! ## The steps of `EXP_QQ` and of the frames of quasiquotation -/

theorem step_EXP_QQ (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXP_QQ) : step names src m = expandQQ m := by
  unfold step
  simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ]

theorem kw_codes : (KW_QUASIQUOTE == KW_UNQUOTE) = false ∧
    (KW_UNQUOTE_SPLICING == KW_UNQUOTE) = false ∧
    (KW_UNQUOTE_SPLICING == KW_QUASIQUOTE) = false := by decide

section Steps

variable {m : Machine}

theorem expandQQ_template (hp : isPair m.heap m.x = true)
    (hk : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE ∨
      keywordOf m.heap (fa m.heap m.x) = KW_QUASIQUOTE)
    (hone : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = false) :
    expandQQ m = syntaxError m M_TEMPLATE 0 := by
  obtain ⟨k1, -, -⟩ := kw_codes
  unfold expandQQ
  rcases hk with hk | hk <;> simp only [hp, hk, hone, k1, beq_self_eq_true, Bool.not_false,
    ite_true, ite_false, Bool.false_eq_true]

theorem expandQQ_unquote_one (hp : isPair m.heap m.x = true)
    (hk : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE)
    (hr : isPair m.heap (fb m.heap m.x) = true) (hn : fb m.heap (fb m.heap m.x) = NILV)
    (hD : m.nargs = 1) :
    expandQQ m = { m with x := fa m.heap (fb m.heap m.x), mode := EXPAND } := by
  unfold expandQQ
  simp only [hp, hk, hr, hn, hD, beq_self_eq_true, Bool.and_self, Bool.not_true, ite_true,
    ite_false, Bool.false_eq_true]

theorem expandQQ_unquote_deep (hp : isPair m.heap m.x = true)
    (hk : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE)
    (hr : isPair m.heap (fb m.heap m.x) = true) (hn : fb m.heap (fb m.heap m.x) = NILV)
    (hD : (m.nargs == 1) = false) :
    expandQQ m = { pushFrame m X_QQWRAP (fa m.heap m.x) 0 0 with
      x := fa m.heap (fb m.heap m.x), nargs := m.nargs - 1 } := by
  unfold expandQQ
  simp only [hp, hk, hr, hn, hD, beq_self_eq_true, Bool.and_self, Bool.not_true, ite_true,
    ite_false, Bool.false_eq_true]

theorem expandQQ_quasi (hp : isPair m.heap m.x = true)
    (hk : keywordOf m.heap (fa m.heap m.x) = KW_QUASIQUOTE)
    (hr : isPair m.heap (fb m.heap m.x) = true) (hn : fb m.heap (fb m.heap m.x) = NILV) :
    expandQQ m = { pushFrame m X_QQWRAP (fa m.heap m.x) 0 0 with
      x := fa m.heap (fb m.heap m.x), nargs := m.nargs + 1 } := by
  obtain ⟨k1, -, -⟩ := kw_codes
  unfold expandQQ
  simp only [hp, hk, hr, hn, k1, beq_self_eq_true, Bool.and_self, Bool.not_true, ite_true,
    ite_false, Bool.false_eq_true]

theorem expandQQ_splicing (hp : isPair m.heap m.x = true)
    (hk : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE_SPLICING) :
    expandQQ m = syntaxError m M_TEMPLATE 0 := by
  obtain ⟨-, k2, k3⟩ := kw_codes
  unfold expandQQ
  simp only [hp, hk, k2, k3, beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true]

/-- The tests of `expandQQ` on a pair whose car is no unquotation, quasiquotation, or splicing
unquotation symbol. -/
structure NoKw (m : Machine) : Prop where
  pair : isPair m.heap m.x = true
  k1 : (keywordOf m.heap (fa m.heap m.x) == KW_UNQUOTE) = false
  k2 : (keywordOf m.heap (fa m.heap m.x) == KW_QUASIQUOTE) = false
  k3 : (keywordOf m.heap (fa m.heap m.x) == KW_UNQUOTE_SPLICING) = false

theorem expandQQ_splice_one (hn : NoKw m)
    (hsp : (isPair m.heap (fa m.heap m.x) &&
      keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_UNQUOTE_SPLICING &&
      isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      fb m.heap (fb m.heap (fa m.heap m.x)) == NILV) = true) (hD : m.nargs = 1) :
    expandQQ m = { pushFrameN m X_QQAPPEND m.nargs (fb m.heap m.x) 0 m.env with
      x := fa m.heap (fb m.heap (fa m.heap m.x)), mode := EXPAND } := by
  unfold expandQQ
  simp only [hn.pair, hn.k1, hn.k2, hn.k3, hsp, hD, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true]

theorem expandQQ_splice_deep (hn : NoKw m)
    (hsp : (isPair m.heap (fa m.heap m.x) &&
      keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_UNQUOTE_SPLICING &&
      isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      fb m.heap (fb m.heap (fa m.heap m.x)) == NILV) = true) (hD : (m.nargs == 1) = false) :
    expandQQ m = { pushFrame (pushFrameN m X_QQCONS m.nargs (fb m.heap m.x) 0 m.env) X_QQWRAP
      (fa m.heap (fa m.heap m.x)) 0 0 with
      x := fa m.heap (fb m.heap (fa m.heap m.x)), nargs := m.nargs - 1 } := by
  unfold expandQQ
  simp only [hn.pair, hn.k1, hn.k2, hn.k3, hsp, hD, ite_true, ite_false,
    Bool.false_eq_true]

theorem expandQQ_cons (hn : NoKw m)
    (hsp : (isPair m.heap (fa m.heap m.x) &&
      keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_UNQUOTE_SPLICING &&
      isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      fb m.heap (fb m.heap (fa m.heap m.x)) == NILV) = false) :
    expandQQ m = { pushFrameN m X_QQCONS m.nargs (fb m.heap m.x) 0 m.env with
      x := fa m.heap m.x } := by
  unfold expandQQ
  simp only [hn.pair, hn.k1, hn.k2, hn.k3, hsp, ite_true, ite_false, Bool.false_eq_true]

/-- A step of the loop of `expandQQ` on a vector of `n` elements: a pair of the element
`n - 1 - j` before the list `st.2`. -/
def vecStep (m : Machine) (n j : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let M := allocSlot st.1 (mkKind K_PAIR 0 0) (vectorRef st.1.heap m.x (n - 1 - j)) st.2 0 0
  (M, M.val)

/-- The fresh list of a vector's elements that `expandQQ` builds, from the last element. -/
def vecList (m : Machine) : Machine × UInt64 :=
  LeanExe.loop (fa m.heap m.x) (m, NILV) (vecStep m (fa m.heap m.x))

theorem expandQQ_vec (hp : isPair m.heap m.x = false) (hv : isKind m.heap m.x K_VECTOR = true) :
    expandQQ m = { pushFrame (vecList m).1 X_QQVEC 0 0 0 with x := (vecList m).2 } := by
  unfold expandQQ vecList vecStep
  simp only [hp, hv, ite_true, ite_false, Bool.false_eq_true]

theorem expandQQ_atom (hp : isPair m.heap m.x = false) (hv : isKind m.heap m.x K_VECTOR = false)
    (hk : (keywordOf m.heap m.x == KW_QUASIQUOTE || keywordOf m.heap m.x == KW_UNQUOTE ||
      keywordOf m.heap m.x == KW_UNQUOTE_SPLICING) = false) :
    expandQQ m = expanded (node m C_CONST m.x 0 0) (node m C_CONST m.x 0 0).val := by
  unfold expandQQ
  simp only [hp, hv, hk, ite_false, Bool.false_eq_true]

theorem expandQQ_sym_bad (hp : isPair m.heap m.x = false) (hv : isKind m.heap m.x K_VECTOR = false)
    (hk : (keywordOf m.heap m.x == KW_QUASIQUOTE || keywordOf m.heap m.x == KW_UNQUOTE ||
      keywordOf m.heap m.x == KW_UNQUOTE_SPLICING) = true) :
    expandQQ m = syntaxError m M_TEMPLATE 0 := by
  unfold expandQQ
  simp only [hp, hv, hk, ite_true, ite_false, Bool.false_eq_true]

end Steps

section Returns

variable {M : Machine} {f : Nat}

theorem expandReturn_cons (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hsub : subOf (M.heap[f]!).kind = X_QQCONS) : expandReturn M = retQQPair M false := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hsub, X_QQCONS, X_LIST, X_BIND, X_APPOP, X_ARGS, X_LAMBDA,
    X_BEGIN, X_IF, X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE, X_CASEWALK]

theorem expandReturn_append (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hsub : subOf (M.heap[f]!).kind = X_QQAPPEND) : expandReturn M = retQQPair M true := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hsub, X_QQCONS, X_QQAPPEND, X_LIST, X_BIND, X_APPOP, X_ARGS,
    X_LAMBDA, X_BEGIN, X_IF, X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE, X_CASEWALK]

theorem expandReturn_wrap (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hsub : subOf (M.heap[f]!).kind = X_QQWRAP) :
    expandReturn M =
      expanded (callPrim2 (node { M with k := (M.heap[f]!).a } C_CONST (M.heap[f]!).b 0 0) P_LIST
        (node { M with k := (M.heap[f]!).a } C_CONST (M.heap[f]!).b 0 0).val M.val)
        (callPrim2 (node { M with k := (M.heap[f]!).a } C_CONST (M.heap[f]!).b 0 0) P_LIST
          (node { M with k := (M.heap[f]!).a } C_CONST (M.heap[f]!).b 0 0).val M.val).val := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hsub, X_QQCONS, X_QQAPPEND, X_QQWRAP, X_LIST, X_BIND, X_APPOP,
    X_ARGS, X_LAMBDA, X_BEGIN, X_IF, X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE, X_CASEWALK]

theorem expandReturn_vec (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hsub : subOf (M.heap[f]!).kind = X_QQVEC) :
    expandReturn M =
      expanded (callPrim1 { M with k := (M.heap[f]!).a } P_LISTTOVECTOR M.val)
        (callPrim1 { M with k := (M.heap[f]!).a } P_LISTTOVECTOR M.val).val := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hsub, X_QQCONS, X_QQAPPEND, X_QQWRAP, X_QQVEC, X_LIST, X_BIND,
    X_APPOP, X_ARGS, X_LAMBDA, X_BEGIN, X_IF, X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE,
    X_CASEWALK]

theorem retQQPair_first (hk : M.k = ref f) (hf61 : f < 2 ^ 61) (app : Bool)
    (hc : (M.heap[f]!).c = 0) :
    retQQPair M app = { (setC M (ref f) M.val) with
      x := (M.heap[f]!).b
      env := (M.heap[f]!).d
      nargs := countOf (M.heap[f]!).kind
      mode := EXP_QQ } := by
  unfold retQQPair
  simp only [hk, slotAt_ref _ hf61, hc, beq_self_eq_true, ite_true]

theorem retQQPair_second (hk : M.k = ref f) (hf61 : f < 2 ^ 61) (app : Bool)
    (hc : (M.heap[f]!).c ≠ 0) :
    retQQPair M app =
      expanded (callPrim2 { M with k := (M.heap[f]!).a } (if app then P_APPEND else P_CONS)
        (M.heap[f]!).c M.val)
        (callPrim2 { M with k := (M.heap[f]!).a } (if app then P_APPEND else P_CONS)
          (M.heap[f]!).c M.val).val := by
  unfold retQQPair
  simp only [hk, slotAt_ref _ hf61, beq_eq_false_iff_ne.mpr hc, ite_false, Bool.false_eq_true]

end Returns

/-! ## The procedures of the code -/

theorem primRep_cons : PrimRep .cons P_CONS :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "cons", by decide +kernel, by decide +kernel, by decide,
    by decide⟩

theorem primRep_append : PrimRep .append P_APPEND :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "append", by decide +kernel, by decide +kernel, by decide,
    by decide⟩

theorem primRep_list : PrimRep .list P_LIST :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "list", by decide +kernel, by decide +kernel, by decide,
    by decide⟩

theorem primRep_listToVector : PrimRep .listToVector P_LISTTOVECTOR :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "list->vector", by decide +kernel, by decide +kernel,
    by decide, by decide⟩

theorem codeAt_of {h : Array Slot} {N : Nat → Prop} {F : Nat} {sub : UInt64} (hN : N F)
    (h1 : 1 ≤ F) (h24 : F < 2 ^ 24) (hk : (h[F]!).kind = codeKind sub) :
    CodeAt h N (ref F) F sub :=
  ⟨rfl, h1, hN, h24, 0, hk⟩

/-- The code of `callPrim p [x, y]` from its four nodes. -/
theorem callPrim2_code {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {F0 F1 F2 F3 : Nat} {c wx wy : UInt64}
    {p : Prim} {x y : Expr}
    (hN : ∀ F, F = F0 ∨ F = F1 ∨ F = F2 ∨ F = F3 → N F ∧ 1 ≤ F ∧ F < 2 ^ 24)
    (h0 : h[F0]! = ⟨codeKind C_CONST, mkPrim c, 0, 0, 0⟩)
    (h1 : h[F1]! = ⟨codeKind C_CHAIN, wy, NONE, 0, 0⟩)
    (h2 : h[F2]! = ⟨codeKind C_CHAIN, wx, ref F1, 0, 0⟩)
    (h3 : h[F3]! = ⟨codeKind C_APP, ref F0, ref F2, 0, 0⟩)
    (hk : K F0 (mkPrim c) (.prim p)) (hx : CodeRep h t N K σ wx x)
    (hy : CodeRep h t N K σ wy y) : CodeRep h t N K σ (ref F3) (callPrim p [x, y]) := by
  have hA : ∀ F, F = F0 ∨ F = F1 ∨ F = F2 ∨ F = F3 → ∀ sub, (h[F]!).kind = codeKind sub →
      CodeAt h N (ref F) F sub := fun F hF _ hk =>
    let ⟨a, b, c⟩ := hN F hF; codeAt_of a b c hk
  show CodeRep h t N K σ (ref F3) (.app (.const (.prim p)) [x, y])
  refine .app (hA F3 (by simp) C_APP (by rw [h3])) ?_ ?_ (by simp)
  · rw [h3]; exact .const (hA F0 (by simp) C_CONST (by rw [h0])) (by rw [h0]; exact hk)
  · rw [h3]
    refine .cons (hA F2 (by simp) C_CHAIN (by rw [h2])) (by rw [h2]; exact hx) ?_
    rw [h2]
    exact .cons (hA F1 (by simp) C_CHAIN (by rw [h1])) (by rw [h1]; exact hy) (by rw [h1]; exact .nil)

/-- The code of `callPrim p [x]` from its three nodes. -/
theorem callPrim1_code {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {F0 F1 F2 : Nat} {c wx : UInt64}
    {p : Prim} {x : Expr}
    (hN : ∀ F, F = F0 ∨ F = F1 ∨ F = F2 → N F ∧ 1 ≤ F ∧ F < 2 ^ 24)
    (h0 : h[F0]! = ⟨codeKind C_CONST, mkPrim c, 0, 0, 0⟩)
    (h1 : h[F1]! = ⟨codeKind C_CHAIN, wx, NONE, 0, 0⟩)
    (h2 : h[F2]! = ⟨codeKind C_APP, ref F0, ref F1, 0, 0⟩)
    (hk : K F0 (mkPrim c) (.prim p)) (hx : CodeRep h t N K σ wx x) :
    CodeRep h t N K σ (ref F2) (callPrim p [x]) := by
  have hA : ∀ F, F = F0 ∨ F = F1 ∨ F = F2 → ∀ sub, (h[F]!).kind = codeKind sub →
      CodeAt h N (ref F) F sub := fun F hF _ hk =>
    let ⟨a, b, c⟩ := hN F hF; codeAt_of a b c hk
  show CodeRep h t N K σ (ref F2) (.app (.const (.prim p)) [x])
  refine .app (hA F2 (by simp) C_APP (by rw [h2])) ?_ ?_ (by simp)
  · rw [h2]; exact .const (hA F0 (by simp) C_CONST (by rw [h0])) (by rw [h0]; exact hk)
  · rw [h2]
    exact .cons (hA F1 (by simp) C_CHAIN (by rw [h1])) (by rw [h1]; exact hx) (by rw [h1]; exact .nil)

theorem code_ne_zero {h : Array Slot} {t : Nat} {N : Nat → Prop} {K : Nat → UInt64 → Const → Prop}
    {σ : List Var} {w : UInt64} {e : Expr} (hc : CodeRep h t N K σ w e) : w ≠ 0 := by
  obtain ⟨i, hw, hi⟩ : ∃ i, w = ref i ∧ i < 2 ^ 24 := by
    cases hc with
    | const ha _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lref ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | gref ha _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lset ha _ _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | gset ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | ite ha _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | lam ha _ _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
    | app ha _ _ _ => exact ⟨_, ha.1, ha.2.2.2.1⟩
  rw [hw]
  intro e
  have := tag_ref (i := i) (by omega)
  rw [e] at this
  exact absurd this (by decide)

/-! ## Allocations from a machine that extends the start -/

section Alloc

variable {t0 tc : Nat} {m : Machine} {d0 : Datum} {σ0 : List Var}

theorem newIn_ext {M M' : Machine} {i : Nat} (hi : NewIn m M i) (hx : XExt M M') :
    NewIn m M' i :=
  ⟨hi.1, hx.used hi.2⟩

/-- `M'` has the registers `k`, `mode`, `x`, `env`, and `nargs` of `M`. -/
def KeepRegs (M M' : Machine) : Prop :=
  M'.k = M.k ∧ M'.mode = M.mode ∧ M'.x = M.x ∧ M'.env = M.env ∧ M'.nargs = M.nargs

/-- An allocation of a slot of a new kind from a machine that extends the start: out of space
when no slot is left, and otherwise a fresh slot. -/
theorem alloc_or (hs0 : XStart t0 tc m d0 σ0) {M : Machine} (hx : XExt m M) {kind : UInt64}
    (hk : NewKind kind) (a b c d : UInt64) :
    (room M = 0 ∧ Spent t0 m (allocSlot M kind a b c d)) ∨
    (0 < room M ∧ XExt m (allocSlot M kind a b c d) ∧ XExt M (allocSlot M kind a b c d) ∧
      room (allocSlot M kind a b c d) + 1 = room M ∧
      (allocSlot M kind a b c d).val = ref (Fresh M 0) ∧
      (allocSlot M kind a b c d).heap[Fresh M 0]! = ⟨kind, a, b, c, d⟩ ∧
      NewIn m (allocSlot M kind a b c d) (Fresh M 0) ∧ 1 ≤ Fresh M 0 ∧ Fresh M 0 < 2 ^ 24 ∧
      KeepRegs M (allocSlot M kind a b c d)) := by
  have hM := hx.inv
  by_cases h : 0 < room M
  · refine Or.inr ⟨h, hx.alloc h hk a b c d, (XExt.refl hM hx.live).alloc h hk a b c d,
      by rw [allocSlot_room hM h]; omega, allocSlot_val hM h _ _ _ _ _,
      by rw [allocSlot_get hM h, ite_eq_left rfl], ⟨fun hu => fresh_not_used hM 0 (hx.used hu),
        (allocSlot_used hM h hk.ne_zero _ _ _ _ _).mpr (Or.inr rfl)⟩, fresh_pos hM 0,
      by have := fresh_lt_cap hM h; have := hM.cap_le; omega,
      by rw [allocSlot_ok hM h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact Or.inl ⟨by omega, Spent.of_full hx hs0.t0_pos hs0.noSyms (by omega) _ _ _ _ _⟩

theorem node_or (hs0 : XStart t0 tc m d0 σ0) {M : Machine} (hx : XExt m M) (sub a b c : UInt64)
    (hsub : sub < 65536 := by decide) :
    (room M = 0 ∧ Spent t0 m (node M sub a b c)) ∨
    (0 < room M ∧ XExt m (node M sub a b c) ∧ XExt M (node M sub a b c) ∧
      room (node M sub a b c) + 1 = room M ∧ (node M sub a b c).val = ref (Fresh M 0) ∧
      (node M sub a b c).heap[Fresh M 0]! = ⟨codeKind sub, a, b, c, 0⟩ ∧
      NewIn m (node M sub a b c) (Fresh M 0) ∧ 1 ≤ Fresh M 0 ∧ Fresh M 0 < 2 ^ 24 ∧
      (node M sub a b c).k = M.k ∧ (node M sub a b c).mode = M.mode) := by
  rcases alloc_or hs0 hx (NewKind.code sub hsub) a b c 0 with h |
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9.1, h9.2.1⟩

theorem push_or (hs0 : XStart t0 tc m d0 σ0) {M : Machine} (hx : XExt m M) (sub n b c d : UInt64)
    (hsub : sub < 65536 := by decide) :
    (room M = 0 ∧ Spent t0 m (pushFrameN M sub n b c d)) ∨
    (0 < room M ∧ XExt m (pushFrameN M sub n b c d) ∧ XExt M (pushFrameN M sub n b c d) ∧
      room (pushFrameN M sub n b c d) + 1 = room M ∧
      (pushFrameN M sub n b c d).k = ref (Fresh M 0) ∧
      (pushFrameN M sub n b c d).heap[Fresh M 0]! = ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩ ∧
      NewIn m (pushFrameN M sub n b c d) (Fresh M 0) ∧ Fresh M 0 < 2 ^ 24 ∧
      (pushFrameN M sub n b c d).x = M.x ∧ (pushFrameN M sub n b c d).env = M.env ∧
      (pushFrameN M sub n b c d).mode = M.mode ∧ (pushFrameN M sub n b c d).nargs = M.nargs) := by
  rcases alloc_or hs0 hx (NewKind.frame sub n hsub) M.k b c d with ⟨h0, hs⟩ |
    ⟨h0, h1, h2, h3, h4, h5, h6, -, h8, h9⟩
  · exact Or.inl ⟨h0, hs.upd _ _ _ _ _ _⟩
  · exact Or.inr ⟨h0, h1.upd _ _ _ _ _ _, h2.upd _ _ _ _ _ _, h3, h4, h5, h6, h8, h9.2.2.1,
      h9.2.2.2.1, h9.2.1, h9.2.2.2.2⟩

theorem spent_callPrim2 {M : Machine} (hs : Spent t0 m M) (p x y : UInt64) :
    Spent t0 m (callPrim2 M p x y) := by
  unfold callPrim2 chain2
  exact (((hs.node _ _ _ _).node _ _ _ _).node _ _ _ _).node _ _ _ _

theorem spent_expanded {M : Machine} (hs : Spent t0 m M) (v : UInt64) :
    Spent t0 m (expanded M v) :=
  hs.upd _ _ _ _ _ _

/-! ## Code in later machines -/

/-- Code moves to a later machine that keeps the kind of every slot in use and the contents of
every slot in use but a frame that is no scope entry. -/
theorem code_move {M M' : Machine} (htc : tc ≤ m.top.toNat) (hx : XExt m M)
    (hle : M.top.toNat ≤ M'.top.toNat)
    (hag : ∀ i, Used M.heap M.top.toNat i → (M'.heap[i]!).kind = (M.heap[i]!).kind ∧
      ((kindByte (M.heap[i]!).kind ≠ K_FRAME ∨ (M.heap[i]!).kind = mkKind K_FRAME X_SCOPE 0) →
        M'.heap[i]! = M.heap[i]!))
    {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w e) :
    CodeRep M'.heap m.top.toNat (NewIn m M') (ExpConst M'.heap tc) σ w e := by
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap M'.heap t := fun t ht i hi hk => by
    refine (hag i (hi.mono ht)).2 ?_
    rcases hk with ⟨-, h⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  refine hc.move (fun i hi => ⟨hi.1, hi.2.1, by have := hi.2.2.1; omega, by
      show kindByte (M'.heap[i]!).kind ≠ 0
      rw [(hag i hi.2).1]; exact hi.2.2.2⟩)
    (fun i _ hi hk => (hag i hi.2).2 (Or.inl (by rw [hk]; decide)))
    (fun _ _ hs => hs.same (hds _ hx.top)) (hds _ (le_trans htc hx.top))

theorem code_ext {M M' : Machine} (htc : tc ≤ m.top.toNat) (hx : XExt m M) (hx' : XExt M M')
    {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w e) :
    CodeRep M'.heap m.top.toNat (NewIn m M') (ExpConst M'.heap tc) σ w e :=
  code_move htc hx hx'.top (fun i hi => by rw [hx'.agree i hi]; exact ⟨rfl, fun _ => rfl⟩) hc

/-- The code of a subexpansion from `M`, which extends the start `m`, as code of the start. -/
theorem code_lower {M M' : Machine} (hx : XExt m M) (hx' : XExt m M')
    (hle : M.top.toNat ≤ M'.top.toNat) {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M'.heap M.top.toNat (NewIn M M') (ExpConst M'.heap tc) σ w e) :
    CodeRep M'.heap m.top.toNat (NewIn m M') (ExpConst M'.heap tc) σ w e :=
  hc.move (fun _ hi => ⟨fun hu => hi.1 (hx.used hu), hi.2⟩) (fun _ _ _ _ => rfl)
    (fun _ _ hs => ((hs.keep (Keep.refl (fun _ => none) _ _) hle).back hx').ext hx' le_rfl)
    (DataSame.refl _ _)

/-! ## The calls of the code -/

theorem callPrim2_spec (hs0 : XStart t0 tc m d0 σ0) {M : Machine} (hx : XExt m M)
    {σ : List Var} {p : Prim} {c : UInt64} (hp : PrimRep p c) {wx wy : UInt64} {x y : Expr}
    (hcx : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ wx x)
    (hcy : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ wy y) :
    (room M < 4 ∧ Spent t0 m (callPrim2 M c wx wy)) ∨
    (XExt m (callPrim2 M c wx wy) ∧ XExt M (callPrim2 M c wx wy) ∧
      room (callPrim2 M c wx wy) + 4 = room M ∧ (callPrim2 M c wx wy).k = M.k ∧
      CodeRep (callPrim2 M c wx wy).heap m.top.toNat (NewIn m (callPrim2 M c wx wy))
        (ExpConst (callPrim2 M c wx wy).heap tc) σ (callPrim2 M c wx wy).val
        (callPrim p [x, y])) := by
  have htc := hs0.tc_le
  obtain ⟨M1, hM1⟩ : ∃ M', M' = node M C_CONST (mkPrim c) 0 0 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M', M' = node M1 C_CHAIN wy NONE 0 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M', M' = node M2 C_CHAIN wx M2.val 0 := ⟨_, rfl⟩
  have he : callPrim2 M c wx wy = node M3 C_APP M1.val M3.val 0 := by subst hM1 hM2 hM3; rfl
  rw [he]
  rcases node_or hs0 hx C_CONST (mkPrim c) 0 0 with ⟨r0, s1⟩ |
    ⟨r0, X1, L1, R1, V1, G1, N1, P1, B1, K1, -⟩
  · left; refine ⟨by omega, ?_⟩
    subst hM1 hM2 hM3; exact ((s1.node _ _ _ _).node _ _ _ _).node _ _ _ _
  rw [← hM1] at X1 L1 R1 V1 G1 N1 K1
  rcases node_or hs0 X1 C_CHAIN wy NONE 0 with ⟨r1, s2⟩ |
    ⟨r1, X2, L2, R2, V2, G2, N2, P2, B2, K2, -⟩
  · left; refine ⟨by omega, ?_⟩
    rw [← hM2] at s2; subst hM3; exact (s2.node _ _ _ _).node _ _ _ _
  rw [← hM2] at X2 L2 R2 V2 G2 N2 K2
  rcases node_or hs0 X2 C_CHAIN wx M2.val 0 with ⟨r2, s3⟩ |
    ⟨r2, X3, L3, R3, V3, G3, N3, P3, B3, K3, -⟩
  · left; refine ⟨by omega, ?_⟩
    rw [← hM3] at s3; exact s3.node _ _ _ _
  rw [← hM3] at X3 L3 R3 V3 G3 N3 K3
  rcases node_or hs0 X3 C_APP M1.val M3.val 0 with ⟨r3, s4⟩ |
    ⟨r3, X4, L4, R4, V4, G4, N4, P4, B4, K4, -⟩
  · left; exact ⟨by omega, s4⟩
  right
  have L : XExt M (node M3 C_APP M1.val M3.val 0) := ((L1.trans L2).trans L3).trans L4
  refine ⟨X4, L, by omega, by rw [K4, K3, K2, K1], ?_⟩
  rw [V4]
  refine callPrim2_code (F0 := Fresh M 0) (F1 := Fresh M1 0) (F2 := Fresh M2 0) ?_ ?_ ?_ ?_ ?_
    ⟨c, hp, rfl⟩ (code_ext htc hx L hcx) (code_ext htc hx L hcy)
  · rintro F (rfl | rfl | rfl | rfl)
    · exact ⟨newIn_ext (newIn_ext (newIn_ext N1 L2) L3) L4, P1, B1⟩
    · exact ⟨newIn_ext (newIn_ext N2 L3) L4, P2, B2⟩
    · exact ⟨newIn_ext N3 L4, P3, B3⟩
    · exact ⟨N4, P4, B4⟩
  · rw [L4.agree _ (L3.used (L2.used N1.2)), L3.agree _ (L2.used N1.2), L2.agree _ N1.2, G1]
  · rw [L4.agree _ (L3.used N2.2), L3.agree _ N2.2, G2]
  · rw [L4.agree _ N3.2, G3, V2]
  · rw [G4, V1, V3]

theorem callPrim1_spec (hs0 : XStart t0 tc m d0 σ0) {M : Machine} (hx : XExt m M)
    {σ : List Var} {p : Prim} {c : UInt64} (hp : PrimRep p c) {wx : UInt64} {x : Expr}
    (hcx : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ wx x) :
    (room M < 3 ∧ Spent t0 m (callPrim1 M c wx)) ∨
    (XExt m (callPrim1 M c wx) ∧ room (callPrim1 M c wx) + 3 = room M ∧
      (callPrim1 M c wx).k = M.k ∧
      CodeRep (callPrim1 M c wx).heap m.top.toNat (NewIn m (callPrim1 M c wx))
        (ExpConst (callPrim1 M c wx).heap tc) σ (callPrim1 M c wx).val (callPrim p [x])) := by
  have htc := hs0.tc_le
  obtain ⟨M1, hM1⟩ : ∃ M', M' = node M C_CONST (mkPrim c) 0 0 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M', M' = node M1 C_CHAIN wx NONE 0 := ⟨_, rfl⟩
  have he : callPrim1 M c wx = node M2 C_APP M1.val M2.val 0 := by subst hM1 hM2; rfl
  rw [he]
  rcases node_or hs0 hx C_CONST (mkPrim c) 0 0 with ⟨r0, s1⟩ |
    ⟨r0, X1, L1, R1, V1, G1, N1, P1, B1, K1, -⟩
  · left; refine ⟨by omega, ?_⟩
    subst hM1 hM2; exact (s1.node _ _ _ _).node _ _ _ _
  rw [← hM1] at X1 L1 R1 V1 G1 N1 K1
  rcases node_or hs0 X1 C_CHAIN wx NONE 0 with ⟨r1, s2⟩ |
    ⟨r1, X2, L2, R2, V2, G2, N2, P2, B2, K2, -⟩
  · left; refine ⟨by omega, ?_⟩
    rw [← hM2] at s2; exact s2.node _ _ _ _
  rw [← hM2] at X2 L2 R2 V2 G2 N2 K2
  rcases node_or hs0 X2 C_APP M1.val M2.val 0 with ⟨r2, s3⟩ |
    ⟨r2, X3, L3, R3, V3, G3, N3, P3, B3, K3, -⟩
  · left; exact ⟨by omega, s3⟩
  right
  have L : XExt M (node M2 C_APP M1.val M2.val 0) := (L1.trans L2).trans L3
  refine ⟨X3, by omega, by rw [K3, K2, K1], ?_⟩
  rw [V3]
  refine callPrim1_code (F0 := Fresh M 0) (F1 := Fresh M1 0) ?_ ?_ ?_ ?_ ⟨c, hp, rfl⟩
    (code_ext htc hx L hcx)
  · rintro F (rfl | rfl | rfl)
    · exact ⟨newIn_ext (newIn_ext N1 L2) L3, P1, B1⟩
    · exact ⟨newIn_ext N2 L3, P2, B2⟩
    · exact ⟨N3, P3, B3⟩
  · rw [L3.agree _ (L2.used N1.2), L2.agree _ N1.2, G1]
  · rw [L3.agree _ N2.2, G2]
  · rw [G3, V1, V2]

end Alloc

/-! ## The frames of quasiquotation -/

theorem one_step (names : Array UInt64) (src : LeanExe.Bytes) {M : Machine} {md : UInt64}
    (hst : M.status = 0) (hm : M.mode = md)
    (h : md ≠ DONE ∧ md ≠ EVAL ∧ md ≠ RETURN ∧ md ≠ APPLY := by decide) :
    ReachOff names src 1 M (step names src M) :=
  ReachOff.one hst (by rw [hm]; exact h.1)
    ⟨by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2.1, by rw [hm]; exact h.2.2.2⟩

theorem modeResult_qq {M : Machine} (hm : M.mode = EXP_QQ) {D : Nat}
    (hn : M.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D) (hD : D < 2 ^ 32) (d : Datum) :
    modeResult M.mode M.nargs d = some (qq D d) := by
  have hD' : (UInt64.ofNat D).toNat = D :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hne : (UInt64.ofNat D != 0) = true := by
    rw [bne_iff_ne]; intro h
    have := congrArg UInt64.toNat h
    rw [hD'] at this; simp at this; omega
  unfold modeResult
  rw [hm, hn, hD']
  simp only [hne, show (EXP_QQ == EXPAND) = false by decide,
    show (EXP_QQ == EXP_OR) = false by decide, show (EXP_QQ == EXP_AND) = false by decide,
    show (EXP_QQ == EXP_COND) = false by decide, beq_self_eq_true, Bool.true_and, ite_true,
    ite_false, Bool.false_eq_true]

theorem frame_ne_scope {sub : UInt64} (hs : sub < 256) (hne : sub ≠ X_SCOPE) (n : UInt64) :
    mkKind K_FRAME sub n ≠ mkKind K_FRAME X_SCOPE 0 := fun h => by
  have := congrArg subOf h
  rw [subOf_frame _ _ hs, subOf_frame _ _ (by decide)] at this
  exact hne this

/-- The frame of a pair template: `X_QQCONS` builds the call of `cons`, `X_QQAPPEND` that of
`append`. -/
structure PairFrame (app : Bool) (sub pc : UInt64) (p : Prim) : Prop where
  sub_lt : sub < 256
  sub_lt' : sub < 65536
  sub_ne : sub ≠ X_SCOPE
  ret : ∀ {M : Machine} {f : Nat}, M.k = ref f → f < 2 ^ 61 → subOf (M.heap[f]!).kind = sub →
    expandReturn M = retQQPair M app
  code : (if app then P_APPEND else P_CONS) = pc
  prim : PrimRep p pc

theorem pairFrame_cons : PairFrame false X_QQCONS P_CONS .cons :=
  ⟨by decide, by decide, by decide, fun hk hf hs => expandReturn_cons hk hf hs, by simp,
    primRep_cons⟩

theorem pairFrame_append : PairFrame true X_QQAPPEND P_APPEND .append :=
  ⟨by decide, by decide, by decide, fun hk hf hs => expandReturn_append hk hf hs, by simp,
    primRep_append⟩

theorem room_expanded (M : Machine) (v : UInt64) : room (expanded M v) = room M := rfl

theorem room_k (M : Machine) (K : UInt64) : room { M with k := K } = room M := rfl

theorem expanded_code {m M : Machine} {t tc : Nat} {σ : List Var} {e : Expr}
    (hc : CodeRep M.heap t (NewIn m M) (ExpConst M.heap tc) σ M.val e) :
    CodeRep (expanded M M.val).heap t (NewIn m (expanded M M.val))
      (ExpConst (expanded M M.val).heap tc) σ (expanded M M.val).val e := hc

section Frames

variable {t0 tc : Nat} {m : Machine} {d0 : Datum} {σ0 : List Var}

/-- The frame `X_QQWRAP` receives the code `x` of a template and returns the call of `list` on the
quoted symbol of its field `b` and `x`. -/
theorem wrap_ret (names : Array UInt64) (src : LeanExe.Bytes) (hs0 : XStart t0 tc m d0 σ0)
    {W : Machine} {g : Nat} {K sw : UInt64} {s : Sym} {σ : List Var} {x : Expr}
    (hx : XExt m W) (hmode : W.mode = EXPANDED) (hk : W.k = ref g)
    (hg : W.heap[g]! = ⟨mkKind K_FRAME X_QQWRAP 0, K, sw, 0, 0⟩) (hgn : NewIn m W g)
    (hsw : DatumRep m.heap tc sw (.sym s))
    (hcx : CodeRep W.heap m.top.toNat (NewIn m W) (ExpConst W.heap tc) σ W.val x) :
    ReachOff names src 1 W (step names src W) ∧ ((room W < 5 ∧ Spent t0 m (step names src W)) ∨
      (XExt m (step names src W) ∧ XExt W (step names src W) ∧
        room (step names src W) + 5 = room W ∧ (step names src W).mode = EXPANDED ∧
        (step names src W).k = K ∧
        CodeRep (step names src W).heap m.top.toNat (NewIn m (step names src W))
          (ExpConst (step names src W).heap tc) σ (step names src W).val
          (callPrim .list [quoteCore (.sym s), x]))) := by
  have htc := hs0.tc_le
  have hg61 : g < 2 ^ 61 := by have := hgn.2.2.1; have := hx.inv.top_lt; omega
  refine ⟨one_step names src hx.live hmode, ?_⟩
  rw [step_EXPANDED names src hmode,
    expandReturn_wrap hk hg61 (by rw [hg]; exact subOf_frame _ _), hg]
  dsimp only
  have X0 : XExt m { W with k := K } := hx.upd _ _ _ _ _ _
  have L0 : XExt W { W with k := K } := (XExt.refl hx.inv hx.live).upd _ _ _ _ _ _
  have e0 := room_k W K
  rcases node_or hs0 X0 C_CONST sw 0 0 with ⟨r0, s1⟩ |
    ⟨r0, X1, L1, R1, V1, G1, N1, P1, B1, K1, -⟩
  · exact Or.inl ⟨by omega, spent_expanded (spent_callPrim2 s1 _ _ _) _⟩
  have hq : CodeRep (node { W with k := K } C_CONST sw 0 0).heap m.top.toNat
      (NewIn m (node { W with k := K } C_CONST sw 0 0))
      (ExpConst (node { W with k := K } C_CONST sw 0 0).heap tc) σ
      (node { W with k := K } C_CONST sw 0 0).val (quoteCore (.sym s)) := by
    rw [V1]; exact .const (codeAt_of N1 P1 B1 (by rw [G1])) (by rw [G1]; exact hsw.ext X1 htc)
  have H := callPrim2_spec hs0 X1 primRep_list hq (code_ext htc hx (L0.trans L1) hcx)
  generalize callPrim2 (node { W with k := K } C_CONST sw 0 0) P_LIST
    (node { W with k := K } C_CONST sw 0 0).val W.val = Y at H ⊢
  rcases H with ⟨r1, s2⟩ | ⟨X2, L2, R2, K2, C2⟩
  · exact Or.inl ⟨by omega, spent_expanded s2 _⟩
  · refine Or.inr ⟨X2.upd _ _ _ _ _ _, ((L0.trans L1).trans L2).upd _ _ _ _ _ _, ?_, rfl,
      K2.trans K1, expanded_code C2⟩
    rw [room_expanded]; omega

/-- The frame `X_QQVEC` receives the code `x` of a vector's list and returns the call of
`list->vector` on `x`. -/
theorem vec_ret (names : Array UInt64) (src : LeanExe.Bytes) (hs0 : XStart t0 tc m d0 σ0)
    {W : Machine} {g : Nat} {K : UInt64} {σ : List Var} {x : Expr}
    (hx : XExt m W) (hmode : W.mode = EXPANDED) (hk : W.k = ref g)
    (hg : W.heap[g]! = ⟨mkKind K_FRAME X_QQVEC 0, K, 0, 0, 0⟩) (hgn : NewIn m W g)
    (hcx : CodeRep W.heap m.top.toNat (NewIn m W) (ExpConst W.heap tc) σ W.val x) :
    ReachOff names src 1 W (step names src W) ∧ ((room W < 3 ∧ Spent t0 m (step names src W)) ∨
      (XExt m (step names src W) ∧ room (step names src W) + 3 = room W ∧
        (step names src W).mode = EXPANDED ∧ (step names src W).k = K ∧
        CodeRep (step names src W).heap m.top.toNat (NewIn m (step names src W))
          (ExpConst (step names src W).heap tc) σ (step names src W).val
          (callPrim .listToVector [x]))) := by
  have htc := hs0.tc_le
  have hg61 : g < 2 ^ 61 := by have := hgn.2.2.1; have := hx.inv.top_lt; omega
  refine ⟨one_step names src hx.live hmode, ?_⟩
  rw [step_EXPANDED names src hmode,
    expandReturn_vec hk hg61 (by rw [hg]; exact subOf_frame _ _), hg]
  dsimp only
  have X0 : XExt m { W with k := K } := hx.upd _ _ _ _ _ _
  have L0 : XExt W { W with k := K } := (XExt.refl hx.inv hx.live).upd _ _ _ _ _ _
  have e0 := room_k W K
  have H := callPrim1_spec hs0 X0 primRep_listToVector (code_ext htc hx L0 hcx)
  generalize callPrim1 { W with k := K } P_LISTTOVECTOR W.val = Y at H ⊢
  rcases H with ⟨r1, s1⟩ | ⟨X1, R1, K1, C1⟩
  · exact Or.inl ⟨by omega, spent_expanded s1 _⟩
  · exact Or.inr ⟨X1.upd _ _ _ _ _ _, by rw [room_expanded]; omega, rfl, K1, expanded_code C1⟩

/-- The second return to the frame of a pair template, which holds the car's code `x`: the call of
`cons` or `append` on `x` and the cdr's code `y`. -/
theorem pair_second (names : Array UInt64) (src : LeanExe.Bytes) {σ : List Var}
    (hs0 : XStart t0 tc m d0 σ0) {app : Bool} {sub pc : UInt64} {p : Prim}
    (hpf : PairFrame app sub pc p) {W : Machine} {f : Nat} {S : Slot} {x y : Expr} {cost : Nat}
    (hx : XExt m W) (hmode : W.mode = EXPANDED) (hk : W.k = ref f) (hf : W.heap[f]! = S)
    (hS : subOf S.kind = sub) (hf61 : f < 2 ^ 61) (hSc : S.c ≠ 0) (hSa : S.a = m.k)
    (hcx : CodeRep W.heap m.top.toNat (NewIn m W) (ExpConst W.heap tc) σ S.c x)
    (hcy : CodeRep W.heap m.top.toNat (NewIn m W) (ExpConst W.heap tc) σ W.val y)
    (hcost : room m + 4 ≤ room W + cost) :
    ∃ n m', ReachOff names src n W m' ∧ XEnd t0 tc m m' σ cost (.ok (callPrim p [x, y])) := by
  have hstep : step names src W = expanded (callPrim2 { W with k := m.k } pc S.c W.val)
      (callPrim2 { W with k := m.k } pc S.c W.val).val := by
    rw [step_EXPANDED names src hmode, hpf.ret hk hf61 (by rw [hf]; exact hS),
      retQQPair_second hk hf61 app (by rw [hf]; exact hSc), hf, hSa, hpf.code]
  refine ⟨1, _, one_step names src hx.live hmode, ?_⟩
  rw [hstep]
  have X5 : XExt m { W with k := m.k } := hx.upd _ _ _ _ _ _
  have e5 := room_k W m.k
  have H := callPrim2_spec hs0 X5 hpf.prim (σ := σ) hcx hcy
  generalize callPrim2 { W with k := m.k } pc S.c W.val = Y at H ⊢
  rcases H with ⟨r5, s5⟩ | ⟨X6, -, R6, K6, C6⟩
  · exact (spent_expanded s5 _).xend (by omega)
  · exact XEnd.ok hs0.t0_pos hs0.noSyms (X6.upd _ _ _ _ _ _) rfl K6
      (by rw [room_expanded]; omega) (expanded_code C6)

/-- A pair template after the code `x` of its car returned to its frame `f`: the cdr's expansion
at the depth of the frame, then the call of `cons` or `append` on the two codes. -/
theorem pair_tail {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {σ : List Var} (hs0 : XStart t0 tc m d0 σ) {app : Bool} {sub pc : UInt64} {p : Prim}
    (hpf : PairFrame app sub pc p) {W : Machine} {f : Nat} {wr : UInt64} {rest : Datum}
    {D : Nat} {x : Expr} {cost : Nat}
    (hx : XExt m W) (hmode : W.mode = EXPANDED) (hk : W.k = ref f)
    (hf : W.heap[f]! = ⟨mkKind K_FRAME sub (UInt64.ofNat D), m.k, wr, 0, m.env⟩)
    (hfn : NewIn m W f) (hrest : MixRep m.heap tc m.top.toNat wr rest) (hN : datumSize rest < N)
    (hD1 : 1 ≤ D) (hD : D + datumSize rest < 2 ^ 32) (hlen : σ.length + datumSize rest < 2 ^ 24)
    (hcx : CodeRep W.heap m.top.toNat (NewIn m W) (ExpConst W.heap tc) σ W.val x)
    (hcost : room m + expCost rest + 4 ≤ room W + cost) :
    ∃ n m', ReachOff names src n W m' ∧ XEnd t0 tc m m' σ cost (pairRes p (.ok x) (qq D rest)) := by
  have htc := hs0.tc_le
  have hW := hx.inv
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; have := hW.top_lt; omega
  have hsub : sub < 65536 := hpf.sub_lt'
  have hD' : (UInt64.ofNat D).toNat = D :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hcount : countOf (W.heap[f]!).kind = UInt64.ofNat D := by
    rw [hf]
    refine countOf_frame _ _ hsub ?_
    rw [UInt64.lt_iff_toNat_lt, hD']
    have : (4294967296 : UInt64).toNat = 4294967296 := rfl
    omega
  have hnot : ¬ (kindByte (mkKind K_FRAME sub (UInt64.ofNat D)) ≠ K_FRAME ∨
      mkKind K_FRAME sub (UInt64.ofNat D) = mkKind K_FRAME X_SCOPE 0) := by
    rintro (h | h)
    · exact h (kindByte_frame _ _ hsub)
    · exact frame_ne_scope hpf.sub_lt hpf.sub_ne _ h
  obtain ⟨S, hS⟩ : ∃ S : Slot,
      S = ⟨mkKind K_FRAME sub (UInt64.ofNat D), m.k, wr, W.val, m.env⟩ := ⟨_, rfl⟩
  have hset : setC W (ref f) W.val = { W with heap := W.heap.set! f S } := by
    rw [setC_eq _ hf61, hf, hS]
  have X3' : XExt m { W with heap := W.heap.set! f S } :=
    hx.write hfn S (by rw [hS]; exact NewKind.frame _ _ hsub)
  obtain ⟨W3, hW3⟩ : ∃ W3 : Machine, W3 = { W with
      heap := W.heap.set! f S
      x := wr
      env := m.env
      nargs := UInt64.ofNat D
      mode := EXP_QQ } := ⟨_, rfl⟩
  have hstep1 : step names src W = W3 := by
    rw [step_EXPANDED names src hmode, hpf.ret hk hf61 (by rw [hf]; exact subOf_frame _ _ hpf.sub_lt),
      retQQPair_first hk hf61 app (by rw [hf]), hcount, hset, hW3, hf]
  have X3 : XExt m W3 := by rw [hW3]; exact X3'.upd _ _ _ _ _ _
  have hW3t : W3.top = W.top := by rw [hW3]
  have hfsz : f < W.heap.size := lt_size_of_kind hfn.2.2.2
  have hg3 : ∀ i, W3.heap[i]! = if i = f then S else W.heap[i]! := fun i => by
    rw [hW3]; exact set_get hfsz S i
  have hroom3 : room W3 = room W := by rw [hW3]; rfl
  have hstart : XStart t0 tc W3 rest σ :=
    hs0.sub X3 (by rw [show W3.x = wr by rw [hW3]]; exact hrest.ext X3 htc)
      (fun h => absurd (show W3.mode = EXP_QQ by rw [hW3]) h)
      (by rw [show W3.env = m.env by rw [hW3]]; exact hs0.scope.ext X3) hlen
      (fun _ => by rw [show W3.nargs = UInt64.ofNat D by rw [hW3], hD']; omega)
  obtain ⟨n1, W4, hr1, he1⟩ := IH rest hN names src t0 tc W3 σ _ hstart
    (modeResult_qq (by rw [hW3]) (by rw [hW3]) hD1 (by omega) rest)
  have hW3k : W3.k = ref f := by rw [hW3]; exact hk
  have hf3 : W3.heap[f]! = S := by rw [hg3, ite_eq_left rfl]
  have hfU3 : Used W3.heap W3.top.toNat f :=
    ⟨hfn.2.1, by rw [hW3t]; exact hfn.2.2.1, by rw [hf3, hS]; rw [kindByte_frame _ _ hsub]; decide⟩
  have hcx3 : CodeRep W3.heap m.top.toNat (NewIn m W3) (ExpConst W3.heap tc) σ W.val x := by
    refine code_move htc hx (by rw [hW3t]) (fun i hi => ?_) hcx
    rw [hg3]
    by_cases e : i = f
    · rw [ite_eq_left e, e, hf, hS]
      exact ⟨rfl, fun h => absurd h hnot⟩
    · rw [ite_eq_right e]; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨n2, m'', hr2, hend⟩ := XEnd.bind (names := names) (src := src) (σ := σ) (R := pairRes p (.ok x) (qq D rest)) (cost := cost)
    X3 he1 (by rw [hroom3]; omega) (fun err h => by rw [h]; rfl)
    (fun y hy hst4 hmode4 hk4 X4 hag4 hroom4 hcode4 => by
      rw [hy]
      have hcx4 : CodeRep W4.heap m.top.toNat (NewIn m W4) (ExpConst W4.heap tc) σ S.c x := by
        rw [hS]
        exact code_move htc X3 he1.top_le
          (fun i hi => by rw [hag4 i hi]; exact ⟨rfl, fun _ => rfl⟩) hcx3
      exact pair_second names src hs0 hpf X4 hmode4 (hk4.trans hW3k) (by rw [hag4 f hfU3, hf3])
        (by rw [hS]; exact subOf_frame _ _ hpf.sub_lt) hf61 (by rw [hS]; exact code_ne_zero hcx)
        (by rw [hS]) hcx4 (code_lower X3 X4 he1.top_le hcode4) (by omega))
  refine ⟨1 + n1 + n2, m'', ?_, hend⟩
  have h1 := one_step names src hx.live hmode
  rw [hstep1] at h1
  exact (h1.trans hr1).trans hr2

end Frames

/-! ## The elements of a vector -/

theorem repeatWhile_true {α : Type} (n : UInt64) (init : α) (f : α → α) :
    LeanExe.repeatWhile n init (fun _ => true) f = f^[n.toNat] init := by
  unfold LeanExe.repeatWhile
  generalize n.toNat = k
  induction k generalizing init with
  | zero => rfl
  | succ k ih => rw [LeanExe.repeatWhile.go]; simp only [↓reduceIte]; rw [ih]; rfl

theorem chunk_walk {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ q < cs.length,
      (fa h)^[q] c = ref cs[q]!
  | _, [], _, q, hq => absurd hq (by simp)
  | c, i :: cs, ⟨ho, _, _, hr⟩, q, hq => by
    cases q with
    | zero => rw [Function.iterate_zero, id, ho.1]; rfl
    | succ q =>
      rw [Function.iterate_succ_apply, ho.1, fa_at h ho.lt, chunk_walk hr q (by simpa using hq)]
      rfl

theorem chunkList_obj {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ q < cs.length,
      Obj t (ref cs[q]!) cs[q]! ∧ kindByte (h[cs[q]!]!).kind = K_CHUNK ∧ ok (h[cs[q]!]!).kind
  | _, [], _, q, hq => absurd hq (by simp)
  | c, i :: cs, ⟨ho, hk, hok, hr⟩, q, hq => by
    cases q with
    | zero => simp only [List.getElem!_cons_zero]; exact ⟨⟨rfl, ho.2⟩, hk, hok⟩
    | succ q =>
      have := chunkList_obj hr q (by simpa using hq)
      simpa using this

/-- Element `j` of a vector is word `j` of the payload of its chunks. -/
theorem vectorRef_eq {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {w : UInt64} {i : Nat}
    {cs : List Nat} (hw : w = ref i) (hi : i < 2 ^ 61) (hcl : ChunkList h t ok (h[i]!).b cs)
    {j : Nat} (hj : j < 3 * cs.length) (hj32 : j < 2 ^ 32) :
    vectorRef h w (UInt64.ofNat j) = payload h cs j := by
  have hjn : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have hq : (UInt64.ofNat j / 3).toNat = j / 3 := by rw [UInt64.toNat_div, hjn]; rfl
  have hr : (UInt64.ofNat j % 3).toNat = j % 3 := by rw [UInt64.toNat_mod, hjn]; rfl
  have hwalk := chunk_walk hcl (j / 3) (by omega)
  have hobj := (chunkList_obj hcl (j / 3) (by omega)).1
  unfold vectorRef payload
  rw [hw, fb_at h hi, repeatWhile_true, hq, hwalk]
  simp only
  by_cases h0 : UInt64.ofNat j % 3 = 0
  · have : j % 3 = 0 := by rw [← hr, h0]; rfl
    rw [ite_eq_left (by rw [h0]; rfl), fb_at h hobj.lt]
    simp only [this]; rfl
  · rw [ite_eq_right (by simpa using h0)]
    by_cases h1 : UInt64.ofNat j % 3 = 1
    · have : j % 3 = 1 := by rw [← hr, h1]; rfl
      rw [ite_eq_left (by rw [h1]; rfl), fc_at h hobj.lt]
      simp only [this]; rfl
    · rw [ite_eq_right (by simpa using h1), fd_at h hobj.lt]
      have : j % 3 = 2 := by
        have h0' : (UInt64.ofNat j % 3).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have h1' : (UInt64.ofNat j % 3).toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
        rw [hr] at h0' h1'; omega
      simp only [this]; rfl

/-- Element `j` of a vector in a later arena that keeps the slots in use. -/
theorem vectorRef_payload {h H : Array Slot} {t : Nat} {w : UInt64} {i L : Nat} {cs : List Nat}
    (hvs : VecShape h t false w i L cs) (hag : ∀ k, Used h t k → H[k]! = h[k]!) {j : Nat}
    (hj : j < L) : vectorRef H w (UInt64.ofNat j) = payload h cs j := by
  obtain ⟨ho, hk, -, hL, hcl, hch⟩ := hvs
  have hiU : Used h t i := ho.used (by rw [hk, kindByte_flagged _ _ (by decide)]; decide)
  obtain ⟨hch', hsame⟩ := ChunkList.same (DataSame.of_agree hag) hch
  have hmem : cs[j / 3]! ∈ cs := by
    rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
  rw [vectorRef_eq ho.1 ho.lt (by rw [hag i hiU]; exact hch') (by omega) (by omega)]
  unfold payload; rw [hsame _ hmem]

theorem vec_inv {h : Array Slot} {t : Nat} {w : UInt64} {elems : Datum}
    (hd : DatumRep h t w (.vec elems)) : ∃ i cs es, elems = Datum.list es ∧
      VecShape h t false w i es.length cs ∧ ∀ j < es.length, DatumRep h t (payload h cs j) es[j]! := by
  cases hd with
  | vec hs he => exact ⟨_, _, _, rfl, hs, he⟩

theorem list_drop {es : List Datum} {k : Nat} (hk : k < es.length) :
    Datum.list (es.drop (es.length - (k + 1))) =
      .pair es[es.length - 1 - k]! (Datum.list (es.drop (es.length - k))) := by
  have e1 : es.length - (k + 1) = es.length - 1 - k := by omega
  have e2 : es.length - k = es.length - 1 - k + 1 := by omega
  rw [e1, e2, List.drop_eq_getElem_cons (by omega), getElem!_pos es _ (by omega)]
  rfl

theorem size_list : ∀ es : List Datum, es.length + 1 ≤ datumSize (Datum.list es)
  | [] => by simp [Datum.list, Datum.ofList, datumSize]
  | e :: es => by
    have h1 := size_list es
    have h2 := datumSize_pos e
    simp only [Datum.list, Datum.ofList, datumSize, List.length_cons] at *
    omega

theorem sub_index {L k : Nat} (hk : k < L) (hL : L < 2 ^ 32) :
    UInt64.ofNat L - 1 - UInt64.ofNat k = UInt64.ofNat (L - 1 - k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp
  omega

section Vec

variable {t0 tc : Nat} {m : Machine} {d0 : Datum} {σ0 : List Var}

/-- The loop of `expandQQ` on a vector: out of space when fewer slots than elements are free, and
otherwise a fresh list of the elements. -/
theorem vec_loop (hs0 : XStart t0 tc m d0 σ0) {i : Nat} {cs : List Nat} {es : List Datum}
    (hvs : VecShape m.heap tc false m.x i es.length cs)
    (hel : ∀ j < es.length, DatumRep m.heap tc (payload m.heap cs j) es[j]!) :
    (Spent t0 m (vecList m).1 ∧ room m < es.length) ∨
    (XExt m (vecList m).1 ∧ room (vecList m).1 + es.length = room m ∧ KeepRegs m (vecList m).1 ∧
      MixRep (vecList m).1.heap tc (vecList m).1.top.toNat (vecList m).2 (Datum.list es)) := by
  have htc := hs0.tc_le
  have hL : es.length < 2 ^ 32 := hvs.2.2.2.1
  have hfa : fa m.heap m.x = UInt64.ofNat es.length := by
    rw [hvs.1.1, fa_at _ hvs.1.lt]; exact hvs.2.2.1
  have hLn : (UInt64.ofNat es.length).toNat = es.length :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  unfold vecList
  rw [hfa]
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat es.length) (init := (m, NILV))
    (f := vecStep m (UInt64.ofNat es.length))
    (fun k st => (Spent t0 m st.1 ∧ room m < k) ∨
      (XExt m st.1 ∧ room st.1 + k = room m ∧ KeepRegs m st.1 ∧
        MixRep st.1.heap tc st.1.top.toNat st.2 (Datum.list (es.drop (es.length - k)))))
    (Or.inr ⟨XExt.refl hs0.inv hs0.live, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by
      rw [Nat.sub_zero, List.drop_length]; exact .dat .nil⟩)
    (fun k st hk ih => by
      rw [hLn] at hk
      obtain ⟨A, hA⟩ : ∃ A, A = allocSlot st.1 (mkKind K_PAIR 0 0) (vectorRef st.1.heap m.x
          (UInt64.ofNat es.length - 1 - UInt64.ofNat k)) st.2 0 0 := ⟨_, rfl⟩
      have hv : vecStep m (UInt64.ofNat es.length) (UInt64.ofNat k) st = (A, A.val) := by
        rw [hA]; rfl
      rw [hv]
      dsimp only
      rcases ih with ⟨hsp, hr⟩ | ⟨X, R, U, Mx⟩
      · exact Or.inl ⟨by rw [hA]; exact hsp.alloc _ _ _ _ _, by omega⟩
      · rcases alloc_or hs0 X (NewKind.pair 0) (vectorRef st.1.heap m.x
          (UInt64.ofNat es.length - 1 - UInt64.ofNat k)) st.2 0 0 with
          ⟨r0, hsp⟩ | ⟨r0, X1, L1, R1, V1, G1, N1, P1, B1, U1⟩
        · rw [← hA] at hsp
          exact Or.inl ⟨hsp, by omega⟩
        · rw [← hA] at X1 L1 R1 V1 G1 N1 U1
          refine Or.inr ⟨X1, by omega, ⟨U1.1.trans U.1, U1.2.1.trans U.2.1,
            U1.2.2.1.trans U.2.2.1, U1.2.2.2.1.trans U.2.2.2.1, U1.2.2.2.2.trans U.2.2.2.2⟩, ?_⟩
          rw [V1, list_drop hk]
          refine MixRep.pair (n := 0) ⟨rfl, P1, N1.2.2.1, B1⟩ (by rw [G1]) ?_ ?_
          · rw [G1]
            dsimp only
            rw [sub_index hk hL, vectorRef_payload hvs (fun j hj => X.agree j (hj.mono htc))
              (by omega)]
            exact (hel _ (by omega)).ext X1 htc
          · rw [G1]; exact Mx.ext L1 (le_trans htc X.top))
  rw [hLn, Nat.sub_self, List.drop_zero] at key
  exact key

end Vec

/-! ## Runs of the parts of a template -/

theorem xend_mono {t0 tc : Nat} {m m' : Machine} {σ : List Var} {c c' : Nat}
    {r : Except SyntaxError Expr} (he : XEnd t0 tc m m' σ c r) (hc : c ≤ c') :
    XEnd t0 tc m m' σ c' r := by
  refine ⟨he.inv, he.regs, he.top_le, he.noSyms, he.plain, ?_⟩
  rcases he.out with ⟨h1, h2⟩ | ⟨e, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr (Or.inl ⟨e, h1, h2, h3, h4, by omega, h6, h7, h8⟩)
  · exact Or.inr (Or.inr h)

/-- The end of a run from a machine that differs from `P` in `x`, `mode`, `nargs`, and `loc` only,
as the end of a run from `P`. -/
theorem xend_pre {t0 tc : Nat} {P W : Machine} {xw md nw lw : UInt64} {σ : List Var} {c : Nat}
    {r : Except SyntaxError Expr}
    (he : XEnd t0 tc { P with x := xw, mode := md, nargs := nw, loc := lw } W σ c r) :
    XEnd t0 tc P W σ c r :=
  ⟨he.inv, ExpRegs.trans (M := { P with x := xw, mode := md, nargs := nw, loc := lw }) rfl he.regs,
    he.top_le, he.noSyms, he.plain, he.out⟩

section Parts

variable {t0 tc : Nat} {m : Machine} {d0 : Datum} {σ0 : List Var}

theorem newIn_agree {M W : Machine} {i : Nat} (hi : NewIn m M i)
    (hag : ∀ j, Used M.heap M.top.toNat j → W.heap[j]! = M.heap[j]!)
    (hle : M.top.toNat ≤ W.top.toNat) : NewIn m W i :=
  ⟨hi.1, hi.2.1, by have := hi.2.2.1; omega, by
    show kindByte (W.heap[i]!).kind ≠ 0
    rw [hag i hi.2]; exact hi.2.2.2⟩

/-- An unquotation at a depth above 1, or a quasiquotation: from `M0`, the frame `X_QQWRAP`, the
template `e` at the depth `D'`, and the call of `list` on the quoted symbol `s` and the template's
code. -/
theorem wrap_case {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {M0 : Machine} {σ : List Var} (hs : XStart t0 tc M0 d0 σ) (hm : M0.mode = EXP_QQ)
    {s : Sym} {sw ew : UInt64} {e : Datum} {D' : Nat}
    (hsw : DatumRep M0.heap tc sw (.sym s)) (hew : DatumRep M0.heap tc ew e)
    (hN : datumSize e < N) (hD1 : 1 ≤ D') (hD : D' + datumSize e < 2 ^ 32)
    (hlen : σ.length + datumSize e < 2 ^ 24) :
    ∃ n W', ReachOff names src n
        { pushFrame M0 X_QQWRAP sw 0 0 with x := ew, nargs := UInt64.ofNat D' } W' ∧
      XEnd t0 tc M0 W' σ (expCost e + 6) (wrapRes s (qq D' e)) := by
  have htc := hs.tc_le
  have hD' : (UInt64.ofNat D').toNat = D' :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  rw [show pushFrame M0 X_QQWRAP sw 0 0 = pushFrameN M0 X_QQWRAP 0 sw 0 0 from rfl]
  have H := push_or hs (XExt.refl hs.inv hs.live) X_QQWRAP 0 sw 0 0
  generalize pushFrameN M0 X_QQWRAP 0 sw 0 0 = P at H ⊢
  rcases H with ⟨r0, hsp⟩ | ⟨r0, X1, -, R1, K1, G1, N1, B1, -, E1, D1m, -⟩
  · exact ⟨0, _, .refl _, (hsp.upd _ _ _ _ _ _).xend (by omega)⟩
  have X1' : XExt M0 { P with x := ew, nargs := UInt64.ofNat D' } := X1.upd _ _ _ _ _ _
  have hmP : P.mode = EXP_QQ := D1m.trans hm
  have eW1 : room { P with x := ew, nargs := UInt64.ofNat D' } = room P := rfl
  have hstart : XStart t0 tc { P with x := ew, nargs := UInt64.ofNat D' } e σ :=
    hs.sub X1' (.dat (hew.ext X1' htc)) (fun h => absurd hmP h)
      (by show ScopeRep P.heap P.top.toNat P.env σ; rw [E1]; exact hs.scope.ext X1) hlen
      (fun _ => by show (UInt64.ofNat D').toNat + _ < _; rw [hD']; omega)
  obtain ⟨n1, W2, hr1, he1⟩ := IH e hN names src t0 tc _ σ _ hstart
    (modeResult_qq (M := { P with x := ew, nargs := UInt64.ofNat D' }) hmP rfl hD1 (by omega) e)
  obtain ⟨n2, W', hr2, hend⟩ := XEnd.bind (names := names) (src := src) (σ := σ) (R := wrapRes s (qq D' e)) (cost := expCost e + 6)
    X1' he1 (by omega) (fun err h => by rw [h]; rfl)
    (fun x hx2 hst2 hmode2 hk2 X2 hag2 hroom2 hcode2 => by
      have hgU : Used P.heap P.top.toNat (Fresh M0 0) := N1.2
      have hg2 : W2.heap[Fresh M0 0]! = ⟨mkKind K_FRAME X_QQWRAP 0, M0.k, sw, 0, 0⟩ := by
        rw [hag2 _ hgU]; exact G1
      obtain ⟨hreach, hres⟩ := wrap_ret names src hs X2 hmode2 (hk2.trans K1) hg2
        (newIn_agree N1 hag2 he1.top_le) hsw (code_lower X1' X2 he1.top_le hcode2)
      refine ⟨1, _, hreach, ?_⟩
      rw [hx2]
      rcases hres with ⟨r3, s3⟩ | ⟨X3, -, R3, M3, K3, C3⟩
      · exact s3.xend (by omega)
      · exact XEnd.ok hs.t0_pos hs.noSyms X3 M3 K3 (by omega) C3)
  exact ⟨n1 + n2, W', hr1.trans hr2, hend⟩

/-- A pair template after its frame `f` was pushed from the start, giving `P`, and the run of its
car from `M1`: the cdr's expansion and the call of `cons` or `append`. -/
theorem pair_after_push {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {σ : List Var} (hs : XStart t0 tc m d0 σ) {app : Bool} {sub pc : UInt64} {p : Prim}
    (hpf : PairFrame app sub pc p) {P M1 : Machine} {f : Nat} {rest : Datum} {D : Nat}
    {r1 : Except SyntaxError Expr} {c1 cost : Nat}
    (hxP : XExt m P) (hkP : P.k = ref f)
    (hfP : P.heap[f]! = ⟨mkKind K_FRAME sub (UInt64.ofNat D), m.k, fb m.heap m.x, 0, m.env⟩)
    (hfn : NewIn m P f) (hrest : MixRep m.heap tc m.top.toNat (fb m.heap m.x) rest)
    (hN : datumSize rest < N) (hD1 : 1 ≤ D) (hD : D + datumSize rest < 2 ^ 32)
    (hlen : σ.length + datumSize rest < 2 ^ 24)
    (hcar : ∃ n W2, ReachOff names src n M1 W2 ∧ XEnd t0 tc P W2 σ c1 r1)
    (hcost : room m + c1 + expCost rest + 4 ≤ room P + cost) :
    ∃ n m', ReachOff names src n M1 m' ∧ XEnd t0 tc m m' σ cost (pairRes p r1 (qq D rest)) := by
  obtain ⟨n1, W2, hr1, he1⟩ := hcar
  obtain ⟨n2, m', hr2, hend⟩ := XEnd.bind (names := names) (src := src) (σ := σ) (R := pairRes p r1 (qq D rest)) (cost := cost) hxP he1
    (by omega) (fun err h => by rw [h, pairRes_error])
    (fun x hx2 hst2 hmode2 hk2 X2 hag2 hroom2 hcode2 => by
      rw [hx2]
      exact pair_tail IH hs hpf X2 hmode2 (hk2.trans hkP) (by rw [hag2 f hfn.2, hfP])
        (newIn_agree hfn hag2 he1.top_le) hrest hN hD1 hD hlen
        (code_lower hxP X2 he1.top_le hcode2) (by omega))
  exact ⟨n1 + n2, m', hr1.trans hr2, hend⟩

end Parts

/-! ## The cases of `EXP_QQ` -/

theorem ofNat_beq_one {D : Nat} (h : D ≠ 1) (hD : D < 2 ^ 32) : (UInt64.ofNat D == 1) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
  simp at this; omega

theorem ofNat_pred {D : Nat} (h1 : 1 ≤ D) (hD : D < 2 ^ 32) :
    UInt64.ofNat D - 1 = UInt64.ofNat (D - 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp; omega

theorem ofNat_succ' {D : Nat} (hD : D < 2 ^ 32) : UInt64.ofNat D + 1 = UInt64.ofNat (D + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp; omega

theorem qkw_ne_three {d : Datum}
    (h : ∀ s, d = .sym s → s ≠ kw "quasiquote" ∧ s ≠ kw "unquote" ∧ s ≠ kw "unquote-splicing") :
    (qkw d == KW_QUASIQUOTE) = false ∧ (qkw d == KW_UNQUOTE) = false ∧
      (qkw d == KW_UNQUOTE_SPLICING) = false := by
  cases d with
  | sym s =>
    obtain ⟨h1, h2, h3⟩ := h s rfl
    simp only [qkw]
    refine ⟨beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_⟩
    · rw [← kwCode_quasiquote]; exact kwCode_ne isKeyword_quasiquote h1
    · rw [← kwCode_unquote]; exact kwCode_ne isKeyword_unquote h2
    · rw [← kwCode_splicing]; exact kwCode_ne isKeyword_splicing h3
  | _ => simp [qkw, KW_QUASIQUOTE, KW_UNQUOTE, KW_UNQUOTE_SPLICING]

section Cases

variable {t0 tc : Nat} {m : Machine} {σ : List Var} {D : Nat}

theorem first_step {names : Array UInt64} {src : LeanExe.Bytes} {M1 : Machine}
    (hst : m.status = 0) (hm : m.mode = EXP_QQ) (hstep : expandQQ m = M1) {Q : Machine → Prop}
    (h : ∃ n m', ReachOff names src n M1 m' ∧ Q m') : ∃ n m', ReachOff names src n m m' ∧ Q m' := by
  obtain ⟨n, m', hr, hq⟩ := h
  have h1 := one_step names src hst hm
  rw [step_EXP_QQ names src hm, hstep] at h1
  exact ⟨1 + n, m', h1.trans hr, hq⟩

theorem xext_loc {M : Machine} (hx : XExt m M) (l : UInt64) : XExt m { M with loc := l } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

/-- An atom, a symbol, or the empty list as a template: its quotation, or the syntax error of a
quasiquotation, unquotation, or splicing unquotation symbol. -/
theorem case_atom {names : Array UInt64} {src : LeanExe.Bytes} {d : Datum}
    (hs : XStart t0 tc m d σ) (hm : m.mode = EXP_QQ) (hp : ∀ a b, d ≠ .pair a b)
    (hv : ∀ e, d ≠ .vec e) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ (expCost d) (qq D d) := by
  have htc := hs.tc_le
  have hdat := mix_datum hs.data hp
  have hP : isPair m.heap m.x = false := by
    rw [isPair_datum hdat]
    cases d <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING]
  have hV : isKind m.heap m.x K_VECTOR = false := by
    rw [isKind_datum hdat]
    cases d <;> simp_all [datumKind, K_SYMBOL, K_STRING, K_VECTOR]
  have hkw := keywordOf_datum hdat
  have hc1 : 1 ≤ expCost d := by unfold expCost; have := datumCost_pos d; omega
  by_cases hbad : ∃ s, d = .sym s ∧
      (s = kw "quasiquote" ∨ s = kw "unquote" ∨ s = kw "unquote-splicing")
  · obtain ⟨s, rfl, hs3⟩ := hbad
    have hk : (keywordOf m.heap m.x == KW_QUASIQUOTE || keywordOf m.heap m.x == KW_UNQUOTE ||
        keywordOf m.heap m.x == KW_UNQUOTE_SPLICING) = true := by
      rw [hkw]
      rcases hs3 with rfl | rfl | rfl <;>
        simp [qkw, kwCode_quasiquote, kwCode_unquote, kwCode_splicing]
    rw [qq_sym, ite_eq_left hs3]
    exact first_step hs.live hm (expandQQ_sym_bad hP hV hk)
      ⟨0, _, .refl _, XEnd.error hs.t0_pos hs.noSyms (XExt.refl hs.inv hs.live) _ _ (by decide) rfl⟩
  · have h3 : ∀ s, d = .sym s →
        s ≠ kw "quasiquote" ∧ s ≠ kw "unquote" ∧ s ≠ kw "unquote-splicing" := fun s e =>
      ⟨fun h => hbad ⟨s, e, Or.inl h⟩, fun h => hbad ⟨s, e, Or.inr (Or.inl h)⟩,
        fun h => hbad ⟨s, e, Or.inr (Or.inr h)⟩⟩
    obtain ⟨k1, k2, k3⟩ := qkw_ne_three h3
    have hk : (keywordOf m.heap m.x == KW_QUASIQUOTE || keywordOf m.heap m.x == KW_UNQUOTE ||
        keywordOf m.heap m.x == KW_UNQUOTE_SPLICING) = false := by
      rw [hkw, k1, k2, k3]; rfl
    have hq : qq D d = .ok (quoteCore d) := by
      by_cases hsym : ∃ s, d = .sym s
      · obtain ⟨s, rfl⟩ := hsym
        rw [qq_sym, ite_eq_right (fun h => hbad ⟨s, rfl, h⟩)]
      · exact qq_atom D hp hv (fun s e => hsym ⟨s, e⟩)
    rw [hq]
    refine first_step hs.live hm (expandQQ_atom hP hV hk) ?_
    have H := node_or hs (XExt.refl hs.inv hs.live) C_CONST m.x 0 0
    generalize node m C_CONST m.x 0 0 = Y at H ⊢
    rcases H with ⟨r0, hsp⟩ | ⟨r0, X1, -, R1, V1, G1, N1, P1, B1, K1, -⟩
    · exact ⟨0, _, .refl _, (spent_expanded hsp _).xend (by omega)⟩
    · refine ⟨0, _, .refl _, XEnd.ok hs.t0_pos hs.noSyms (X1.upd _ _ _ _ _ _) rfl K1
        (by rw [room_expanded]; omega) (expanded_code ?_)⟩
      rw [V1]
      exact .const (codeAt_of N1 P1 B1 (by rw [G1])) (by rw [G1]; exact hdat.ext X1 htc)

/-- A vector template: the fresh list of its elements, expanded under the frame `X_QQVEC`. -/
theorem case_vec {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {elems : Datum} (hs : XStart t0 tc m (.vec elems) σ) (hm : m.mode = EXP_QQ)
    (hn : m.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D) (hD : D + datumSize (.vec elems) < 2 ^ 32)
    (hN : datumSize (.vec elems) = N) :
    ∃ n m', ReachOff names src n m m' ∧
      XEnd t0 tc m m' σ (expCost (.vec elems)) (qq D (.vec elems)) := by
  have htc := hs.tc_le
  have hdat := mix_datum hs.data (fun a b h => nomatch h)
  obtain ⟨i, cs, es, rfl, hvs, hel⟩ := vec_inv hdat
  have hP : isPair m.heap m.x = false := by rw [isPair_datum hdat]; rfl
  have hV : isKind m.heap m.x K_VECTOR = true := by rw [isKind_datum hdat]; rfl
  have hsz := size_list es
  have hlen := hs.len
  simp only [datumSize] at hN hD hlen
  have hcost : es.length + 4 + expCost (Datum.list es) ≤ expCost (.vec (Datum.list es)) := by
    unfold expCost; simp only [datumCost]; omega
  rw [qq_vec]
  refine first_step hs.live hm (expandQQ_vec hP hV) ?_
  rcases vec_loop hs hvs hel with ⟨hsp, hr⟩ | ⟨XL, RL, UL, ML⟩
  · exact ⟨0, _, .refl _, ((hsp.pushFrame _ _ _ _).upd _ _ _ _ _ _).xend (by omega)⟩
  generalize (vecList m).2 = lw at ML ⊢
  generalize (vecList m).1 = L at XL RL UL ML ⊢
  rw [show pushFrame L X_QQVEC 0 0 0 = pushFrameN L X_QQVEC 0 0 0 0 from rfl]
  have H := push_or hs XL X_QQVEC 0 0 0 0
  generalize pushFrameN L X_QQVEC 0 0 0 0 = P at H ⊢
  rcases H with ⟨r0, hsp⟩ | ⟨r0, X1, L1, R1, K1, G1, N1, B1, -, E1, D1m, A1⟩
  · exact ⟨0, _, .refl _, (hsp.upd _ _ _ _ _ _).xend (by omega)⟩
  have X1' : XExt m { P with x := lw } := X1.upd _ _ _ _ _ _
  have hmP : P.mode = EXP_QQ := D1m.trans (UL.2.1.trans hm)
  have hnP : P.nargs = UInt64.ofNat D := A1.trans (UL.2.2.2.2.trans hn)
  have hD' : (UInt64.ofNat D).toNat = D :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have eW1 : room { P with x := lw } = room P := rfl
  have hstart : XStart t0 tc { P with x := lw } (Datum.list es) σ :=
    hs.sub X1' (ML.ext L1 (le_trans htc XL.top)) (fun h => absurd hmP h)
      (by show ScopeRep P.heap P.top.toNat P.env σ; rw [E1, UL.2.2.2.1]; exact hs.scope.ext X1)
      (by omega) (fun _ => by show P.nargs.toNat + _ < _; rw [hnP, hD']; omega)
  obtain ⟨n1, W2, hr1, he1⟩ := IH (Datum.list es) (by omega) names src t0 tc _ σ _ hstart
    (modeResult_qq (M := { P with x := lw }) hmP hnP hD1 (by omega) _)
  obtain ⟨n2, W', hr2, hend⟩ := XEnd.bind (names := names) (src := src) (σ := σ)
    (R := vecRes (qq D (Datum.list es))) (cost := expCost (.vec (Datum.list es))) X1' he1
    (by omega) (fun err h => by rw [h]; rfl)
    (fun x hx2 hst2 hmode2 hk2 X2 hag2 hroom2 hcode2 => by
      have hgU : Used P.heap P.top.toNat (Fresh L 0) := N1.2
      have hg2 : W2.heap[Fresh L 0]! = ⟨mkKind K_FRAME X_QQVEC 0, m.k, 0, 0, 0⟩ := by
        rw [hag2 _ hgU, G1, UL.1]
      obtain ⟨hreach, hres⟩ := vec_ret names src hs X2 hmode2 (hk2.trans K1) hg2
        (newIn_agree N1 hag2 he1.top_le) (code_lower X1' X2 he1.top_le hcode2)
      refine ⟨1, _, hreach, ?_⟩
      rw [hx2]
      rcases hres with ⟨r3, s3⟩ | ⟨X3, R3, M3, K3, C3⟩
      · exact s3.xend (by omega)
      · exact XEnd.ok hs.t0_pos hs.noSyms X3 M3 K3 (by omega) C3)
  exact ⟨n1 + n2, W', hr1.trans hr2, hend⟩

/-- An unquotation `(unquote e)`: `e` in mode `EXPAND` at depth 1, its template under a frame
`X_QQWRAP` at a greater depth, and the syntax error of another shape. -/
theorem case_unquote {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {rest : Datum} (hs : XStart t0 tc m (.pair (.sym (kw "unquote")) rest) σ)
    (hm : m.mode = EXP_QQ) (hn : m.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D)
    (hD : D + datumSize (.pair (.sym (kw "unquote")) rest) < 2 ^ 32)
    (hN : datumSize (.pair (.sym (kw "unquote")) rest) = N) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ
      (expCost (.pair (.sym (kw "unquote")) rest)) (qq D (.pair (.sym (kw "unquote")) rest)) := by
  have htc := hs.tc_le
  obtain ⟨hP, hA, hR⟩ := mix_words htc hs.data
  have hkw : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE := by
    rw [keywordOf_datum hA]; exact kwCode_unquote
  by_cases hone : ∃ e, rest = .pair e .nil
  · obtain ⟨e, rfl⟩ := hone
    obtain ⟨hP2, hE, hR2⟩ := mix_words htc hR
    have hnil : fb m.heap (fb m.heap m.x) = NILV := (mix_eq_nil hR2).mpr rfl
    have hlen := hs.len
    simp only [datumSize] at hN hD hlen
    by_cases h1 : D = 1
    · subst h1
      rw [qq_unquote_one]
      refine first_step hs.live hm (expandQQ_unquote_one hP hkw hP2 hnil hn) ?_
      have X1 : XExt m { m with x := fa m.heap (fb m.heap m.x), mode := EXPAND } :=
        (XExt.refl hs.inv hs.live).upd _ _ _ _ _ _
      have hstart : XStart t0 tc { m with x := fa m.heap (fb m.heap m.x), mode := EXPAND } e σ :=
        hs.sub X1 (.dat hE) (fun _ => hE) hs.scope (by omega)
          (fun h => absurd h (by show EXPAND ≠ EXP_QQ; decide))
      obtain ⟨n1, W, hr1, he1⟩ := IH e (by omega) names src t0 tc _ σ _ hstart
        (modeResult_expand (m := { m with x := fa m.heap (fb m.heap m.x), mode := EXPAND }) rfl e)
      exact ⟨n1, W, hr1, xend_mono (xend_pre he1) (by unfold expCost; simp only [datumCost]; omega)⟩
    · rw [qq_unquote_deep h1]
      refine first_step hs.live hm
        (expandQQ_unquote_deep hP hkw hP2 hnil (by rw [hn]; exact ofNat_beq_one h1 (by omega))) ?_
      rw [hn, ofNat_pred hD1 (by omega)]
      obtain ⟨n, W, hr, he⟩ := wrap_case IH hs hm hA hE (D' := D - 1) (by omega) (by omega)
        (by omega) (by omega)
      exact ⟨n, W, hr, xend_mono he (by unfold expCost; simp only [datumCost]; omega)⟩
  · have hone' : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = false := by
      rw [one_eq htc hR]
      cases rest with
      | pair e r =>
        cases r with
        | nil => exact absurd ⟨e, rfl⟩ hone
        | _ => rfl
      | _ => rfl
    rw [qq_bad (Or.inl rfl) (fun e he => hone ⟨e, he⟩)]
    exact first_step hs.live hm (expandQQ_template hP (Or.inl hkw) hone')
      ⟨0, _, .refl _, XEnd.error hs.t0_pos hs.noSyms (XExt.refl hs.inv hs.live) _ _ (by decide) rfl⟩

/-- A quasiquotation `(quasiquote e)` in a template: its template at the greater depth under a
frame `X_QQWRAP`, and the syntax error of another shape. -/
theorem case_quasi {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {rest : Datum} (hs : XStart t0 tc m (.pair (.sym (kw "quasiquote")) rest) σ)
    (hm : m.mode = EXP_QQ) (hn : m.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D)
    (hD : D + datumSize (.pair (.sym (kw "quasiquote")) rest) < 2 ^ 32)
    (hN : datumSize (.pair (.sym (kw "quasiquote")) rest) = N) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ
      (expCost (.pair (.sym (kw "quasiquote")) rest))
      (qq D (.pair (.sym (kw "quasiquote")) rest)) := by
  have htc := hs.tc_le
  obtain ⟨hP, hA, hR⟩ := mix_words htc hs.data
  have hkw : keywordOf m.heap (fa m.heap m.x) = KW_QUASIQUOTE := by
    rw [keywordOf_datum hA]; exact kwCode_quasiquote
  by_cases hone : ∃ e, rest = .pair e .nil
  · obtain ⟨e, rfl⟩ := hone
    obtain ⟨hP2, hE, hR2⟩ := mix_words htc hR
    have hnil : fb m.heap (fb m.heap m.x) = NILV := (mix_eq_nil hR2).mpr rfl
    have hlen := hs.len
    simp only [datumSize] at hN hD hlen
    rw [qq_quasi]
    refine first_step hs.live hm (expandQQ_quasi hP hkw hP2 hnil) ?_
    rw [hn, ofNat_succ' (by omega)]
    obtain ⟨n, W, hr, he⟩ := wrap_case IH hs hm hA hE (D' := D + 1) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨n, W, hr, xend_mono he (by unfold expCost; simp only [datumCost]; omega)⟩
  · have hone' : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = false := by
      rw [one_eq htc hR]
      cases rest with
      | pair e r =>
        cases r with
        | nil => exact absurd ⟨e, rfl⟩ hone
        | _ => rfl
      | _ => rfl
    rw [qq_bad (Or.inr rfl) (fun e he => hone ⟨e, he⟩)]
    exact first_step hs.live hm (expandQQ_template hP (Or.inr hkw) hone')
      ⟨0, _, .refl _, XEnd.error hs.t0_pos hs.noSyms (XExt.refl hs.inv hs.live) _ _ (by decide) rfl⟩

/-- The symbol `unquote-splicing` as the car of a template: a syntax error. -/
theorem case_splicing_sym {names : Array UInt64} {src : LeanExe.Bytes} {rest : Datum}
    (hs : XStart t0 tc m (.pair (.sym (kw "unquote-splicing")) rest) σ) (hm : m.mode = EXP_QQ) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ
      (expCost (.pair (.sym (kw "unquote-splicing")) rest))
      (qq D (.pair (.sym (kw "unquote-splicing")) rest)) := by
  obtain ⟨hP, hA, -⟩ := mix_words hs.tc_le hs.data
  have hkw : keywordOf m.heap (fa m.heap m.x) = KW_UNQUOTE_SPLICING := by
    rw [keywordOf_datum hA]; exact kwCode_splicing
  rw [qq_splicing_sym]
  exact first_step hs.live hm (expandQQ_splicing hP hkw)
    ⟨0, _, .refl _, XEnd.error hs.t0_pos hs.noSyms (XExt.refl hs.inv hs.live) _ _ (by decide) rfl⟩

/-- A splicing unquotation `(unquote-splicing e)` as the car of a template: `e` in mode `EXPAND`
under a frame `X_QQAPPEND` at depth 1, and its template under the frames `X_QQCONS` and `X_QQWRAP`
at a greater depth. -/
theorem case_splice {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {e rest : Datum}
    (hs : XStart t0 tc m (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) σ)
    (hm : m.mode = EXP_QQ) (hn : m.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D)
    (hD : D + datumSize (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) < 2 ^ 32)
    (hN : datumSize (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) = N) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ
      (expCost (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest))
      (qq D (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest)) := by
  have htc := hs.tc_le
  obtain ⟨hP, hA, hR⟩ := mix_words htc hs.data
  obtain ⟨hS, hE1, -⟩ := pair_words hA
  obtain ⟨hE, -, -⟩ := pair_words hE1
  have hnk : NoKw m := ⟨hP, by rw [keywordOf_datum hA]; rfl, by rw [keywordOf_datum hA]; rfl,
    by rw [keywordOf_datum hA]; rfl⟩
  have hsp : (isPair m.heap (fa m.heap m.x) &&
      keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_UNQUOTE_SPLICING &&
      isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      fb m.heap (fb m.heap (fa m.heap m.x)) == NILV) = true := by
    rw [splice_eq hA]; simp [isSplice]
  have hlen := hs.len
  simp only [datumSize] at hN hD hlen
  by_cases h1 : D = 1
  · subst h1
    rw [qq_splice_one]
    refine first_step hs.live hm (expandQQ_splice_one hnk hsp hn) ?_
    have H := push_or hs (XExt.refl hs.inv hs.live) X_QQAPPEND m.nargs (fb m.heap m.x) 0 m.env
    generalize pushFrameN m X_QQAPPEND m.nargs (fb m.heap m.x) 0 m.env = P at H ⊢
    rcases H with ⟨r0, hsp0⟩ | ⟨r0, X1, -, R1, K1, G1, N1, B1, -, E1, -, -⟩
    · exact ⟨0, _, .refl _, (hsp0.upd _ _ _ _ _ _).xend
        (by unfold expCost; simp only [datumCost]; omega)⟩
    have X1' : XExt m { P with x := fa m.heap (fb m.heap (fa m.heap m.x)), mode := EXPAND } :=
      X1.upd _ _ _ _ _ _
    have hstart : XStart t0 tc
        { P with x := fa m.heap (fb m.heap (fa m.heap m.x)), mode := EXPAND } e σ :=
      hs.sub X1' (.dat (hE.ext X1' htc)) (fun _ => hE.ext X1' htc)
        (by show ScopeRep P.heap P.top.toNat P.env σ; rw [E1]; exact hs.scope.ext X1) (by omega)
        (fun h => absurd h (by show EXPAND ≠ EXP_QQ; decide))
    obtain ⟨n1, W2, hr1, he1⟩ := IH e (by omega) names src t0 tc _ σ _ hstart
      (modeResult_expand
        (m := { P with x := fa m.heap (fb m.heap (fa m.heap m.x)), mode := EXPAND }) rfl e)
    exact pair_after_push IH hs pairFrame_append X1 K1 (by rw [G1, hn]) N1 hR (by omega)
      (le_refl 1) (by omega) (by omega) ⟨n1, W2, hr1, xend_pre he1⟩
      (by unfold expCost; simp only [datumCost]; omega)
  · rw [qq_splice_deep h1]
    refine first_step hs.live hm
      (expandQQ_splice_deep hnk hsp (by rw [hn]; exact ofNat_beq_one h1 (by omega))) ?_
    rw [show m.nargs - 1 = UInt64.ofNat (D - 1) by rw [hn]; exact ofNat_pred hD1 (by omega)]
    have H := push_or hs (XExt.refl hs.inv hs.live) X_QQCONS m.nargs (fb m.heap m.x) 0 m.env
    generalize pushFrameN m X_QQCONS m.nargs (fb m.heap m.x) 0 m.env = P at H ⊢
    rcases H with ⟨r0, hsp0⟩ | ⟨r0, X1, -, R1, K1, G1, N1, B1, Ex, E1, D1m, A1⟩
    · exact ⟨0, _, .refl _, ((hsp0.pushFrame _ _ _ _).upd _ _ _ _ _ _).xend
        (by unfold expCost; simp only [datumCost]; omega)⟩
    have hmP : P.mode = EXP_QQ := D1m.trans hm
    have hsP : XStart t0 tc P (.pair (.pair (.sym (kw "unquote-splicing")) (.pair e .nil)) rest) σ :=
      hs.sub X1 (by rw [Ex]; exact hs.data.ext X1 htc) (fun h => absurd hmP h)
        (by rw [E1]; exact hs.scope.ext X1) hs.len (fun _ => by rw [A1]; exact hs.depth hm)
    exact pair_after_push IH hs pairFrame_cons X1 K1 (by rw [G1, hn]) N1 hR (by omega) hD1
      (by omega) (by omega)
      (wrap_case IH hsP hmP (hS.ext X1 htc) (hE.ext X1 htc) (D' := D - 1) (by omega) (by omega)
        (by omega) (by omega))
      (by unfold expCost; simp only [datumCost]; omega)

/-- A pair template whose car is no unquotation, quasiquotation, or splicing unquotation: its car,
then its cdr, under a frame `X_QQCONS`. -/
theorem case_plain {names : Array UInt64} {src : LeanExe.Bytes} {N : Nat} (IH : XBelow N)
    {a rest : Datum} (ha : Plain a) (hs : XStart t0 tc m (.pair a rest) σ)
    (hm : m.mode = EXP_QQ) (hn : m.nargs = UInt64.ofNat D) (hD1 : 1 ≤ D)
    (hD : D + datumSize (.pair a rest) < 2 ^ 32) (hN : datumSize (.pair a rest) = N) :
    ∃ n m', ReachOff names src n m m' ∧
      XEnd t0 tc m m' σ (expCost (.pair a rest)) (qq D (.pair a rest)) := by
  have htc := hs.tc_le
  obtain ⟨hP, hA, hR⟩ := mix_words htc hs.data
  obtain ⟨k1, k2, k3⟩ := qkw_ne_three (d := a) fun s e =>
    let ⟨h1, h2, h3⟩ := ha.1 s e; ⟨h2, h1, h3⟩
  have hnk : NoKw m := ⟨hP, by rw [keywordOf_datum hA]; exact k2,
    by rw [keywordOf_datum hA]; exact k1, by rw [keywordOf_datum hA]; exact k3⟩
  have hsp : (isPair m.heap (fa m.heap m.x) &&
      keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_UNQUOTE_SPLICING &&
      isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      fb m.heap (fb m.heap (fa m.heap m.x)) == NILV) = false := by
    rw [splice_eq hA]
    cases a with
    | pair x y =>
      cases x with
      | sym s =>
        cases y with
        | pair z u =>
          cases u with
          | nil => exact beq_eq_false_iff_ne.mpr (ha.2 s z rfl)
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  have hlen := hs.len
  simp only [datumSize] at hN hD hlen
  rw [qq_plain ha]
  refine first_step hs.live hm (expandQQ_cons hnk hsp) ?_
  have H := push_or hs (XExt.refl hs.inv hs.live) X_QQCONS m.nargs (fb m.heap m.x) 0 m.env
  generalize pushFrameN m X_QQCONS m.nargs (fb m.heap m.x) 0 m.env = P at H ⊢
  rcases H with ⟨r0, hsp0⟩ | ⟨r0, X1, -, R1, K1, G1, N1, B1, -, E1, D1m, A1⟩
  · exact ⟨0, _, .refl _, (hsp0.upd _ _ _ _ _ _).xend
      (by unfold expCost; simp only [datumCost]; omega)⟩
  have X1' : XExt m { P with x := fa m.heap m.x } := X1.upd _ _ _ _ _ _
  have hmP : P.mode = EXP_QQ := D1m.trans hm
  have hnP : P.nargs = UInt64.ofNat D := A1.trans hn
  have hD' : (UInt64.ofNat D).toNat = D :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hstart : XStart t0 tc { P with x := fa m.heap m.x } a σ :=
    hs.sub X1' (.dat (hA.ext X1' htc)) (fun h => absurd hmP h)
      (by show ScopeRep P.heap P.top.toNat P.env σ; rw [E1]; exact hs.scope.ext X1) (by omega)
      (fun _ => by show P.nargs.toNat + _ < _; rw [hnP, hD']; omega)
  obtain ⟨n1, W2, hr1, he1⟩ := IH a (by omega) names src t0 tc _ σ _ hstart
    (modeResult_qq (M := { P with x := fa m.heap m.x }) hmP hnP hD1 (by omega) a)
  exact pair_after_push IH hs pairFrame_cons X1 K1 (by rw [G1, hn]) N1 hR (by omega) hD1
    (by omega) (by omega) ⟨n1, W2, hr1, xend_pre he1⟩
    (by unfold expCost; simp only [datumCost]; omega)

end Cases

/-! ## The keyword `quasiquote` -/

theorem expand_quasiquote (rest : Datum) :
    expand (.pair (.sym (kw "quasiquote")) rest) = match rest with
      | .pair t .nil => qq 1 t
      | _ => .error (.badForm (kw "quasiquote")) := by
  have h : (kw "quasiquote" == kw "quote") = false ∧ (kw "quasiquote" == kw "lambda") = false ∧
      (kw "quasiquote" == kw "if") = false ∧ (kw "quasiquote" == kw "set!") = false ∧
      (kw "quasiquote" == kw "begin") = false ∧ (kw "quasiquote" == kw "let") = false ∧
      (kw "quasiquote" == kw "letrec") = false ∧ (kw "quasiquote" == kw "and") = false ∧
      (kw "quasiquote" == kw "or") = false ∧ (kw "quasiquote" == kw "cond") = false ∧
      (kw "quasiquote" == kw "case") = false := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [isKeyword_quasiquote, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  cases rest with
  | pair t r => cases r <;> rfl
  | _ => rfl

theorem expandForm_qq (M : Machine) (form : UInt64) : expandForm M KW_QUASIQUOTE form =
    if isPair M.heap (fb M.heap form) && fb M.heap (fb M.heap form) == NILV then
      { M with x := fa M.heap (fb M.heap form), nargs := 1, mode := EXP_QQ }
    else syntaxError M M_BADFORM KW_QUASIQUOTE := by
  have h : (KW_QUASIQUOTE == KW_QUOTE) = false ∧ (KW_QUASIQUOTE == KW_LAMBDA) = false ∧
      (KW_QUASIQUOTE == KW_IF) = false ∧ (KW_QUASIQUOTE == KW_SET) = false ∧
      (KW_QUASIQUOTE == KW_BEGIN) = false ∧ (KW_QUASIQUOTE == KW_LET) = false ∧
      (KW_QUASIQUOTE == KW_LETREC) = false ∧ (KW_QUASIQUOTE == KW_AND) = false ∧
      (KW_QUASIQUOTE == KW_OR) = false ∧ (KW_QUASIQUOTE == KW_COND) = false ∧
      (KW_QUASIQUOTE == KW_CASE) = false := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  unfold expandForm
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, beq_self_eq_true, Bool.false_eq_true,
    ite_false, ite_true]

/-- The first step of a special form: the form's location, then `expandForm` with the keyword's
code. -/
theorem expandStep_form {m : Machine} {t : Nat} {s : Sym} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym s) rest)) (hkw : isKeyword s = true) :
    ∃ l, expandStep m = expandForm { m with loc := l } (kwCode s) m.x := by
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
    exact ⟨_, rfl⟩
  · simp only [hk, Bool.false_eq_true, ite_false, hsym.keywordOf]
    exact ⟨m.loc, rfl⟩

end XQQ

open XQQ in
/-- The keyword `quasiquote` (§4.2.6): the template in mode `EXP_QQ` at depth 1, or the syntax
error of a form with no single operand. -/
theorem formSpec_quasiquote : FormSpec (kw "quasiquote") := by
  intro N rest IH hN names src t0 tc m σ r hm hs hr
  rw [modeResult_expand hm] at hr
  cases hr
  have hd : DatumRep m.heap tc m.x (.pair (.sym (kw "quasiquote")) rest) :=
    hs.datum (by rw [hm]; decide)
  have htc := hs.tc_le
  obtain ⟨l, hstep⟩ := expandStep_form hd isKeyword_quasiquote
  rw [kwCode_quasiquote, expandForm_qq] at hstep
  obtain ⟨-, hR, -⟩ := pair_words hd
  have h1 := one_step names src hs.live hm
  rw [step_EXPAND names src hm, hstep] at h1
  have hlen := hs.len
  have X0 : XExt m { m with loc := l } := xext_loc (XExt.refl hs.inv hs.live) l
  by_cases hone : ∃ t, rest = .pair t .nil
  · obtain ⟨t, rfl⟩ := hone
    simp only [datumSize] at hN hlen
    obtain ⟨hT, hN2, hP2⟩ := pair_words hR
    have hnil : fb m.heap (fb m.heap m.x) = NILV := hN2.eq_nil.mpr rfl
    simp only [hP2, hnil, beq_self_eq_true, Bool.and_self, ite_true] at h1
    rw [expand_quasiquote]
    obtain ⟨M2, hM2⟩ : ∃ M2 : Machine, M2 = { m with
        loc := l
        x := fa m.heap (fb m.heap m.x)
        nargs := 1
        mode := EXP_QQ } := ⟨_, rfl⟩
    have X1 : XExt m M2 := by rw [hM2]; exact X0.upd _ _ _ _ _ _
    have hstart : XStart t0 tc M2 t σ := by
      rw [hM2]
      exact
        hs.sub (hM2 ▸ X1) (.dat hT) (fun h => absurd rfl h) hs.scope (by omega)
          (fun _ => by show (1 : UInt64).toNat + _ < _; simp only [UInt64.toNat_one]; omega)
    obtain ⟨n1, W, hr1, he1⟩ := IH t (by omega) names src t0 tc _ σ _ hstart
      (modeResult_qq (M := M2) (by rw [hM2]) (by rw [hM2]; rfl) (D := 1) (le_refl 1) (by decide) t)
    rw [hM2] at hr1 he1
    exact ⟨1 + n1, W, h1.trans hr1,
      xend_mono (xend_pre he1) (by unfold expCost; simp only [datumCost]; omega)⟩
  · have hone' : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = false := by
      rw [one_eq htc (.dat hR)]
      cases rest with
      | pair e r =>
        cases r with
        | nil => exact absurd ⟨e, rfl⟩ hone
        | _ => rfl
      | _ => rfl
    simp only [hone', Bool.false_eq_true, ite_false] at h1
    have hex : expand (.pair (.sym (kw "quasiquote")) rest) =
        .error (.badForm (kw "quasiquote")) := by
      rw [expand_quasiquote]
      cases rest with
      | pair e r =>
        cases r with
        | nil => exact absurd ⟨e, rfl⟩ hone
        | _ => rfl
      | _ => rfl
    rw [hex]
    exact ⟨1, _, h1, XEnd.error hs.t0_pos hs.noSyms X0 _ _ (by decide)
      ⟨rfl, kwCode_quasiquote.symm⟩⟩

open XQQ in
/-- The mode `EXP_QQ` (§4.2.6, §7.1.4): the template `x` at the depth `nargs` against the
reference's `qq`. -/
theorem modeSpec_qq : ModeSpec EXP_QQ := by
  intro N d IH hN names src t0 tc m σ r hm hs hr
  have hz : m.nargs ≠ 0 := by
    intro h
    unfold modeResult at hr
    rw [hm, h] at hr
    simp [EXP_QQ, EXPAND, EXP_OR, EXP_AND, EXP_COND] at hr
  have hr' : qq m.nargs.toNat d = r := by
    unfold modeResult at hr
    rw [hm] at hr
    simpa [EXP_QQ, EXPAND, EXP_OR, EXP_AND, EXP_COND, hz] using hr
  subst hr'
  have hn : m.nargs = UInt64.ofNat m.nargs.toNat := UInt64.ofNat_toNat.symm
  have hD1 : 1 ≤ m.nargs.toNat := by
    rcases Nat.eq_zero_or_pos m.nargs.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (h.trans rfl)) hz
    · exact h
  have hD := hs.depth hm
  generalize m.nargs.toNat = D at hn hD1 hD ⊢
  rcases d with b | i | c | str | s | _ | ⟨a, rest⟩ | elems
  · exact case_atom hs hm (by simp) (by simp)
  · exact case_atom hs hm (by simp) (by simp)
  · exact case_atom hs hm (by simp) (by simp)
  · exact case_atom hs hm (by simp) (by simp)
  · exact case_atom hs hm (by simp) (by simp)
  · exact case_atom hs hm (by simp) (by simp)
  · by_cases h1 : a = .sym (kw "unquote")
    · subst h1; exact case_unquote IH hs hm hn hD1 hD hN
    by_cases h2 : a = .sym (kw "quasiquote")
    · subst h2; exact case_quasi IH hs hm hn hD1 hD hN
    by_cases h3 : a = .sym (kw "unquote-splicing")
    · subst h3; exact case_splicing_sym hs hm
    by_cases h4 : ∃ e, a = .pair (.sym (kw "unquote-splicing")) (.pair e .nil)
    · obtain ⟨e, rfl⟩ := h4
      exact case_splice IH hs hm hn hD1 hD hN
    · refine case_plain IH ⟨fun s e => ⟨fun h => h1 (by rw [e, h]), fun h => h2 (by rw [e, h]),
        fun h => h3 (by rw [e, h])⟩, fun s e' ha hs' => h4 ⟨e', by rw [ha, hs']⟩⟩ hs hm hn hD1 hD hN
  · exact case_vec IH hs hm hn hD1 hD hN

end Demos.Scheme.Refinement
