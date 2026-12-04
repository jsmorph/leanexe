module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The case of `lambda` in part R2 (§4.1.4).  The machine's `expandLambda` takes one step: it
parses the formals (`parseFormals`), binds them in frames `X_SCOPE` before the scope
(`scopeLoop`), allocates the lambda node and the frame `X_LAMBDA`, and starts the body's walk.  The
walk (`list_walk`) expands the body in the extended scope, and the frame `X_LAMBDA` then receives
the walk's token: a tail that is no list is the error *bad form*, and `lambdaDone` searches the
formals for a variable bound twice (`dupIdx`) before it returns the lambda node.  The checks follow
the reference's order: the formals, the body, and the duplicate.  The literals of the lambda's code
are those of the body's chain, which lie in the representation of the body. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw lambdaFormals expandBody firstDup)

namespace XLam

/-! ## The reference's `lambda` -/

theorem kw_lambda : Demos.Scheme.Semantics.isKeyword (kw "lambda") = true := by decide +kernel

theorem kwCode_lambda : kwCode (kw "lambda") = KW_LAMBDA := by decide +kernel

theorem lambda_quote : (kw "lambda" == kw "quote") = false := by decide +kernel

theorem lambda_lambda : (kw "lambda" == kw "lambda") = true := by decide +kernel

/-- A `lambda` whose rest is no pair is the error *bad form*. -/
theorem expand_bad {R : Datum} (hR : ∀ F B, R ≠ .pair F B) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) R) =
      .error (.badForm (kw "lambda")) := by
  cases R <;> first | exact absurd rfl (hR _ _) |
    (rw [Demos.Scheme.Semantics.expand.eq_def]
     simp only [kw_lambda, lambda_quote, lambda_lambda, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte])

/-- Formals in error make the `lambda` that error, whatever the body. -/
theorem expand_formals {F B : Datum} {e : SyntaxError} (h : lambdaFormals F = .error e) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F B)) = .error e := by
  rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [kw_lambda, lambda_quote, lambda_lambda, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, h]

/-- With formals that parse, an error of the body is the `lambda`'s error. -/
theorem expand_body {F B : Datum} {fs : List Sym} {r : Option Sym} {e : SyntaxError}
    (h1 : lambdaFormals F = .ok (fs, r)) (h2 : expandBody (kw "lambda") B = .error e) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F B)) = .error e := by
  rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [kw_lambda, lambda_quote, lambda_lambda, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, h1, h2]

/-- With formals that parse and a body without error, the first variable bound twice is the
`lambda`'s error. -/
theorem expand_dup {F B : Datum} {fs : List Sym} {r : Option Sym} {cs : List Expr} {l : Expr}
    {v : Sym} (h1 : lambdaFormals F = .ok (fs, r)) (h2 : expandBody (kw "lambda") B = .ok (cs, l))
    (h3 : firstDup (fs ++ r.toList) = some v) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F B)) =
      .error (.duplicate v) := by
  rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [kw_lambda, lambda_quote, lambda_lambda, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, h1, h2, h3]

/-- A `lambda` without an error is the lambda expression of the formals and the body. -/
theorem expand_ok {F B : Datum} {fs : List Sym} {r : Option Sym} {cs : List Expr} {l : Expr}
    (h1 : lambdaFormals F = .ok (fs, r)) (h2 : expandBody (kw "lambda") B = .ok (cs, l))
    (h3 : firstDup (fs ++ r.toList) = none) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F B)) =
      .ok (.lam (fs.map .id) (r.map .id) cs l) := by
  rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [kw_lambda, lambda_quote, lambda_lambda, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, h1, h2, h3]

/-- A body and the walk of its list: the walk's first error, a tail that is no list, or the
commands and the last expression. -/
theorem body_of_list (k : Sym) : ∀ (b a : Datum),
    (∀ e, expandList (.pair a b) = .error e → expandBody k (.pair a b) = .error e) ∧
    (∀ es, expandList (.pair a b) = .ok (es, false) →
      expandBody k (.pair a b) = .error (.badForm k)) ∧
    (∀ es, expandList (.pair a b) = .ok (es, true) →
      ∃ cs l, expandBody k (.pair a b) = .ok (cs, l) ∧ es = cs ++ [l]) := by
  intro b
  induction b with
  | pair a' b' _ ih =>
    intro a
    obtain ⟨i1, i2, i3⟩ := ih a'
    rw [Demos.Scheme.Semantics.expandBody.eq_def]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e0 =>
      have hl : expandList (.pair a (.pair a' b')) = .error e0 := by simp only [expandList, ha]
      simp only [ha, hl]
      refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
      · cases h; rfl
      · cases h
      · cases h
    | ok x =>
      cases hl : expandList (.pair a' b') with
      | error e0 =>
        have hb := i1 e0 hl
        simp only [ha, hb, expandList_error ha hl]
        refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
        · cases h; rfl
        · cases h
        · cases h
      | ok xs =>
        obtain ⟨xs, p⟩ := xs
        cases p with
        | false =>
          have hb := i2 xs hl
          simp only [ha, hb, expandList_cons ha hl]
          refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
          · cases h
          · trivial
          · cases h
        | true =>
          obtain ⟨cs, l, hb, he⟩ := i3 xs hl
          simp only [ha, hb, expandList_cons ha hl]
          refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
          · cases h
          · cases h
          · cases h; exact ⟨x :: cs, l, rfl, by rw [he]; rfl⟩
  | nil =>
    intro a
    rw [Demos.Scheme.Semantics.expandBody.eq_def]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e0 =>
      simp only [expandList, ha]
      refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
      · cases h; rfl
      · cases h
      · cases h
    | ok x =>
      simp only [expandList, ha]
      refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
      · cases h
      · cases h
      · cases h; exact ⟨[], x, rfl, rfl⟩
  | _ =>
    intro a
    rw [Demos.Scheme.Semantics.expandBody.eq_def]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e0 =>
      simp only [expandList, ha, Demos.Scheme.Semantics.expandBody.eq_def]
      refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
      · cases h; rfl
      · cases h
      · cases h
    | ok x =>
      simp only [expandList, ha, Demos.Scheme.Semantics.expandBody.eq_def]
      refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
      · cases h
      · trivial
      · cases h

/-- A body that is no pair. -/
theorem expandBody_bad (k : Sym) {B : Datum} (hB : ∀ a b, B ≠ .pair a b) :
    expandBody k B = .error (.badForm k) := by
  rw [Demos.Scheme.Semantics.expandBody.eq_def]
  cases B <;> first | rfl | exact absurd rfl (hB _ _)

/-! ## The formals -/

theorem lf_nil : lambdaFormals .nil = .ok ([], none) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]

theorem lf_sym_key {s : Sym} (h : Demos.Scheme.Semantics.isKeyword s = true) :
    lambdaFormals (.sym s) = .error (.keyword s) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]; simp only [h, ↓reduceIte]

theorem lf_sym {s : Sym} (h : Demos.Scheme.Semantics.isKeyword s = false) :
    lambdaFormals (.sym s) = .ok ([], some s) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem lf_cons_key {s : Sym} {d : Datum} (h : Demos.Scheme.Semantics.isKeyword s = true) :
    lambdaFormals (.pair (.sym s) d) = .error (.keyword s) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]; simp only [h, ↓reduceIte]

theorem lf_cons_ok {s : Sym} {d : Datum} {fs : List Sym} {r : Option Sym}
    (h : Demos.Scheme.Semantics.isKeyword s = false) (hd : lambdaFormals d = .ok (fs, r)) :
    lambdaFormals (.pair (.sym s) d) = .ok (s :: fs, r) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]
  simp only [h, Bool.false_eq_true, ↓reduceIte, hd]

theorem lf_cons_err {s : Sym} {d : Datum} {e : SyntaxError}
    (h : Demos.Scheme.Semantics.isKeyword s = false) (hd : lambdaFormals d = .error e) :
    lambdaFormals (.pair (.sym s) d) = .error e := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]
  simp only [h, Bool.false_eq_true, ↓reduceIte, hd]

/-- Formals that are no list of symbols. -/
theorem lf_bad {F : Datum} (h1 : F ≠ .nil) (h2 : ∀ s, F ≠ .sym s)
    (h3 : ∀ s d, F ≠ .pair (.sym s) d) : lambdaFormals F = .error (.badForm (kw "lambda")) := by
  rw [Demos.Scheme.Semantics.lambdaFormals.eq_def]
  cases F with
  | nil => exact absurd rfl h1
  | sym s => exact absurd rfl (h2 s)
  | pair a d =>
    cases a with
    | sym s => exact absurd rfl (h3 s d)
    | _ => rfl
  | _ => rfl

theorem lf_cons_inv {F : Datum} {s : Sym} {fs : List Sym} {r : Option Sym}
    (h : lambdaFormals F = .ok (s :: fs, r)) :
    ∃ d, F = .pair (.sym s) d ∧ lambdaFormals d = .ok (fs, r) := by
  cases F with
  | nil => rw [lf_nil] at h; cases h
  | sym s' =>
    cases hk : Demos.Scheme.Semantics.isKeyword s'
    · rw [lf_sym hk] at h; cases h
    · rw [lf_sym_key hk] at h; cases h
  | pair a d =>
    cases a with
    | sym s' =>
      cases hk : Demos.Scheme.Semantics.isKeyword s'
      · cases hd : lambdaFormals d with
        | ok x =>
          rw [lf_cons_ok hk hd] at h; cases h; exact ⟨d, rfl, hd⟩
        | error e => rw [lf_cons_err hk hd] at h; cases h
      · rw [lf_cons_key hk] at h; cases h
    | _ => rw [lf_bad (by simp) (by simp) (by simp)] at h; cases h
  | _ => rw [lf_bad (by simp) (by simp) (by simp)] at h; cases h

theorem lf_nil_inv {F : Datum} {r : Option Sym} (h : lambdaFormals F = .ok ([], r)) :
    (F = .nil ∧ r = none) ∨ ∃ x, F = .sym x ∧ r = some x := by
  cases F with
  | nil => rw [lf_nil] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  | sym s' =>
    cases hk : Demos.Scheme.Semantics.isKeyword s'
    · rw [lf_sym hk] at h; cases h; exact Or.inr ⟨s', rfl, rfl⟩
    · rw [lf_sym_key hk] at h; cases h
  | pair a d =>
    cases a with
    | sym s' =>
      cases hk : Demos.Scheme.Semantics.isKeyword s'
      · cases hd : lambdaFormals d with
        | ok x => rw [lf_cons_ok hk hd] at h; cases h
        | error e => rw [lf_cons_err hk hd] at h; cases h
      · rw [lf_cons_key hk] at h; cases h
    | _ => rw [lf_bad (by simp) (by simp) (by simp)] at h; cases h
  | _ => rw [lf_bad (by simp) (by simp) (by simp)] at h; cases h

/-- The pairs of a list's spine. -/
def spine : Datum → Nat
  | .pair _ d => spine d + 1
  | _ => 0

theorem spine_lt (d : Datum) : spine d < datumSize d := by
  induction d with
  | pair a d _ ih => simp only [spine, datumSize]; omega
  | _ => simp [spine, datumSize]

/-- The variables of formals: as many as the spine's pairs, and the rest variable. -/
theorem lf_length {F : Datum} {fs : List Sym} {r : Option Sym} (h : lambdaFormals F = .ok (fs, r)) :
    fs.length = spine F ∧ fs.length + r.toList.length ≤ datumCost F := by
  induction fs generalizing F with
  | nil =>
    rcases lf_nil_inv h with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> simp [spine, datumCost]
  | cons s fs ih =>
    obtain ⟨d, rfl, hd⟩ := lf_cons_inv h
    have := ih hd
    simp only [spine, datumCost, List.length_cons]
    omega

/-- The condition of the parse's loop: no error yet, and a pair at the cursor. -/
def pcond (h : Array Slot) (s : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  s.2.2.1 == 0 && isPair h s.1

/-- One step of the parse's loop: a fixed variable, or the error of a keyword or of a formal that
is no symbol. -/
def pstep (h : Array Slot) (s : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if isKind h (fa h s.1) K_SYMBOL then
    if keywordOf h (fa h s.1) != 0 then (s.1, s.2.1, M_KEYWORD, keywordOf h (fa h s.1))
    else (fb h s.1, s.2.1 + 1, 0, 0)
  else (s.1, s.2.1, M_BADFORM, KW_LAMBDA)

/-- The end of the parse: the loop's error, no rest variable at `()`, a rest variable at a symbol
that is no keyword, or the error of any other tail. -/
def pfin (h : Array Slot) (r : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × Bool × UInt64 × UInt64 :=
  if r.2.2.1 != 0 then (r.2.1, false, r.2.2.1, r.2.2.2)
  else if r.1 == NILV then (r.2.1, false, 0, 0)
  else if isKind h r.1 K_SYMBOL then
    if keywordOf h r.1 != 0 then (r.2.1, true, M_KEYWORD, keywordOf h r.1)
    else (r.2.1, true, 0, 0)
  else (r.2.1, false, M_BADFORM, KW_LAMBDA)

theorem parseFormals_eq (h : Array Slot) (f : UInt64) :
    parseFormals h f = pfin h (LeanExe.repeatWhile.go (pcond h) (pstep h) 16777216 (f, 0, 0, 0)) :=
  rfl

/-- The parse of formals `F` from the count `c`: the count of the fixed variables and whether a
rest variable follows, or the reference's error. -/
def PRes (F : Datum) (c : Nat) (p : UInt64 × Bool × UInt64 × UInt64) : Prop :=
  match lambdaFormals F with
  | .ok (fs, r) => p = (UInt64.ofNat (c + fs.length), r.isSome, 0, 0)
  | .error e => p.2.2.1 ≠ 0 ∧ S_SYNTAX + p.2.2.1 ≠ 0 ∧
      ∀ (h : Array Slot) (t : Nat), SynErr h t (S_SYNTAX + p.2.2.1) p.2.2.2 e

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem go_stop {α : Type} {cond : α → Bool} {step : α → α} (k : Nat) {s : α}
    (h : cond s = false) : LeanExe.repeatWhile.go cond step k s = s := by
  cases k <;> simp [LeanExe.repeatWhile.go, h]

theorem ofNat_succ {c : Nat} (hc : c + 1 < 2 ^ 64) : UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp only [show (1 : UInt64).toNat = 1 from rfl]; omega

theorem PRes.bad {F : Datum} {c : Nat} (hl : lambdaFormals F = .error (.badForm (kw "lambda"))) :
    PRes F c (UInt64.ofNat c, false, M_BADFORM, KW_LAMBDA) := by
  unfold PRes; rw [hl]
  exact ⟨by show M_BADFORM ≠ 0; decide, by show S_SYNTAX + M_BADFORM ≠ 0; decide,
    fun _ _ => ⟨rfl, kwCode_lambda.symm⟩⟩

theorem PRes.key {F : Datum} {c : Nat} {s : Sym} (b : Bool)
    (hl : lambdaFormals F = .error (.keyword s)) :
    PRes F c (UInt64.ofNat c, b, M_KEYWORD, kwCode s) := by
  unfold PRes; rw [hl]
  exact ⟨by show M_KEYWORD ≠ 0; decide, by show S_SYNTAX + M_KEYWORD ≠ 0; decide,
    fun _ _ => ⟨rfl, rfl⟩⟩

theorem parse_go {h : Array Slot} {t : Nat} : ∀ (F : Datum) (w : UInt64) (c k : Nat),
    DatumRep h t w F → spine F < k → c + spine F < 2 ^ 24 →
    PRes F c (pfin h (LeanExe.repeatWhile.go (pcond h) (pstep h) k (w, UInt64.ofNat c, 0, 0))) := by
  intro F
  induction F with
  | pair a d _ ihd =>
    intro w c k hw hk hc
    obtain ⟨i, n, ho, hkind, ha, hd⟩ := hw.pair_inv
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [spine] at hk; omega⟩
    have hp : pcond h (w, UInt64.ofNat c, 0, 0) = true := by
      unfold pcond; rw [isPair_datum hw]; rfl
    rw [LeanExe.repeatWhile.go, ite_eq_left hp]
    have hfa : fa h w = (h[i]!).a := by rw [ho.1]; exact fa_at h ho.lt
    have hfb : fb h w = (h[i]!).b := by rw [ho.1]; exact fb_at h ho.lt
    cases a with
    | sym s =>
      have hsk : isKind h (h[i]!).a K_SYMBOL = true := by rw [isKind_datum ha]; rfl
      have hkw : keywordOf h (h[i]!).a = kwCode s := (DatumRep.sym_inv ha).keywordOf
      cases hkey : Demos.Scheme.Semantics.isKeyword s
      · have hz : (kwCode s != 0) = false := by simp [(kwCode_eq_zero s).mpr hkey]
        have hst : pstep h (w, UInt64.ofNat c, 0, 0) = ((h[i]!).b, UInt64.ofNat (c + 1), 0, 0) := by
          unfold pstep
          simp only [hfa, hfb, hsk, hkw, hz, Bool.false_eq_true, ↓reduceIte]
          rw [ofNat_succ (by omega)]
        rw [hst]
        have ih := ihd (h[i]!).b (c + 1) k hd (by simp only [spine] at hk; omega)
          (by simp only [spine] at hc; omega)
        generalize pfin h _ = p at ih ⊢
        unfold PRes at ih ⊢
        cases hl : lambdaFormals d with
        | ok x =>
          obtain ⟨fs, r⟩ := x
          rw [hl] at ih
          rw [lf_cons_ok hkey hl]
          rw [ih]; simp only [List.length_cons]; congr 2; omega
        | error e =>
          rw [hl] at ih
          rw [lf_cons_err hkey hl]
          exact ih
      · have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hkey]
        have hst : pstep h (w, UInt64.ofNat c, 0, 0) =
            (w, UInt64.ofNat c, M_KEYWORD, kwCode s) := by
          unfold pstep
          simp only [hfa, hsk, hkw, hne, ↓reduceIte]
        rw [hst, go_stop k (by unfold pcond; simp [M_KEYWORD])]
        have : pfin h (w, UInt64.ofNat c, M_KEYWORD, kwCode s) =
            (UInt64.ofNat c, false, M_KEYWORD, kwCode s) := by
          unfold pfin; simp [M_KEYWORD]
        rw [this]
        exact PRes.key false (lf_cons_key hkey)
    | _ =>
      have hsk : isKind h (h[i]!).a K_SYMBOL = false := by
        rw [isKind_datum ha]; simp [datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
      have hst : pstep h (w, UInt64.ofNat c, 0, 0) = (w, UInt64.ofNat c, M_BADFORM, KW_LAMBDA) := by
        unfold pstep; simp only [hfa, hsk, Bool.false_eq_true, ↓reduceIte]
      rw [hst, go_stop k (by unfold pcond; simp [M_BADFORM])]
      have : pfin h (w, UInt64.ofNat c, M_BADFORM, KW_LAMBDA) =
          (UInt64.ofNat c, false, M_BADFORM, KW_LAMBDA) := by
        unfold pfin; simp [M_BADFORM]
      rw [this]
      exact PRes.bad (lf_bad (by simp) (by simp) (by simp))
  | nil =>
    intro w c k hw hk hc
    have hw0 : w = NILV := hw.eq_nil.mpr rfl
    subst hw0
    rw [go_stop k (by unfold pcond; rw [isPair_datum hw]; rfl)]
    unfold PRes pfin; rw [lf_nil]; simp
  | sym s =>
    intro w c k hw hk hc
    rw [go_stop k (by unfold pcond; rw [isPair_datum hw]; rfl)]
    have hn : (w == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro e; exact absurd (hw.eq_nil.mp e) (by simp)
    have hsk : isKind h w K_SYMBOL = true := by rw [isKind_datum hw]; rfl
    have hkw : keywordOf h w = kwCode s := (DatumRep.sym_inv hw).keywordOf
    cases hkey : Demos.Scheme.Semantics.isKeyword s
    · have hz : (kwCode s != 0) = false := by simp [(kwCode_eq_zero s).mpr hkey]
      have : pfin h (w, UInt64.ofNat c, 0, 0) = (UInt64.ofNat c, true, 0, 0) := by
        unfold pfin
        simp only [hn, hsk, hkw, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [this]
      unfold PRes; rw [lf_sym hkey]; simp
    · have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hkey]
      have : pfin h (w, UInt64.ofNat c, 0, 0) = (UInt64.ofNat c, true, M_KEYWORD, kwCode s) := by
        unfold pfin
        simp only [hn, hsk, hkw, hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [this]
      exact PRes.key true (lf_sym_key hkey)
  | _ =>
    intro w c k hw hk hc
    rw [go_stop k (by
      unfold pcond; rw [isPair_datum hw]; simp [datumKind, K_PAIR, K_STRING, K_VECTOR])]
    have hn : (w == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro e; exact absurd (hw.eq_nil.mp e) (by simp)
    have hsk : isKind h w K_SYMBOL = false := by
      rw [isKind_datum hw]; simp [datumKind, K_SYMBOL, K_STRING, K_VECTOR]
    have : pfin h (w, UInt64.ofNat c, 0, 0) = (UInt64.ofNat c, false, M_BADFORM, KW_LAMBDA) := by
      unfold pfin; simp only [hn, hsk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    exact PRes.bad (lf_bad (by simp) (by simp) (by simp))

/-- The machine's parse of formals of fewer than `2^24` constructors. -/
theorem parse {h : Array Slot} {t : Nat} {w : UInt64} {F : Datum} (hw : DatumRep h t w F)
    (hF : datumSize F < 2 ^ 24) : PRes F 0 (parseFormals h w) := by
  have := parse_go F w 0 16777216 hw (by have := spine_lt F; omega) (by have := spine_lt F; omega)
  rw [parseFormals_eq]
  exact this

/-! ## The variables of the formals -/

theorem cdrs {h : Array Slot} {t : Nat} : ∀ (k : Nat) {F : Datum} {w : UInt64} {fs : List Sym}
    {r : Option Sym}, DatumRep h t w F → lambdaFormals F = .ok (fs, r) → k ≤ fs.length →
    ∃ F', DatumRep h t (LeanExe.repeatWhile.go (fun _ => true) (fun l => fb h l) k w) F' ∧
      lambdaFormals F' = .ok (fs.drop k, r)
  | 0, F, w, fs, r, hw, hl, _ => ⟨F, hw, by simpa using hl⟩
  | k + 1, F, w, fs, r, hw, hl, hk => by
    cases fs with
    | nil => simp at hk
    | cons s fs =>
      obtain ⟨d, rfl, hd⟩ := lf_cons_inv hl
      obtain ⟨i, n, ho, _, _, hdw⟩ := hw.pair_inv
      have hfb : fb h w = (h[i]!).b := by rw [ho.1]; exact fb_at h ho.lt
      obtain ⟨F', h1, h2⟩ := cdrs k hdw hd (by simp at hk; omega)
      refine ⟨F', ?_, by simpa using h2⟩
      rw [LeanExe.repeatWhile.go, ite_eq_left rfl, hfb]; exact h1

/-- The word of the formal at position `i`, the rest variable last, is the symbol of the
reference's variable there. -/
theorem formalAt_sym {h : Array Slot} {t : Nat} {w : UInt64} {F : Datum} {fs : List Sym}
    {r : Option Sym} (hw : DatumRep h t w F) (hl : lambdaFormals F = .ok (fs, r))
    (hT : fs.length + r.toList.length < 2 ^ 24) {i : Nat} (hi : i < fs.length + r.toList.length) :
    SymObj h t (formalAt h w (UInt64.ofNat fs.length) (UInt64.ofNat i)) (fs ++ r.toList)[i]! := by
  have hi' : (UInt64.ofNat i).toNat = i := toNat_ofNat (by omega)
  have hn' : (UInt64.ofNat fs.length).toNat = fs.length := toNat_ofNat (by omega)
  have hr1 : r.toList.length ≤ 1 := by cases r <;> simp
  obtain ⟨F', h1, h2⟩ := cdrs i hw hl (by omega)
  unfold formalAt LeanExe.repeatWhile
  rw [hi']
  by_cases hlt : i < fs.length
  · have hc : UInt64.ofNat i < UInt64.ofNat fs.length := by
      rw [UInt64.lt_iff_toNat_lt, hi', hn']; exact hlt
    rw [ite_eq_left hc]
    rw [List.drop_eq_getElem_cons hlt] at h2
    obtain ⟨d, rfl, -⟩ := lf_cons_inv h2
    obtain ⟨j, n, ho, _, ha, _⟩ := h1.pair_inv
    have hfa : fa h (LeanExe.repeatWhile.go (fun _ => true) (fun l => fb h l) i w) = (h[j]!).a := by
      rw [ho.1]; exact fa_at h ho.lt
    rw [hfa, getElem!_pos (fs ++ r.toList) i (by simp; omega), List.getElem_append_left hlt]
    exact ha.sym_inv
  · have hc : ¬ UInt64.ofNat i < UInt64.ofNat fs.length := by
      rw [UInt64.lt_iff_toNat_lt, hi', hn']; exact hlt
    rw [ite_eq_right hc]
    have he : i = fs.length := by omega
    subst he
    rw [List.drop_length] at h2
    rcases lf_nil_inv h2 with ⟨-, rfl⟩ | ⟨x, rfl, rfl⟩
    · simp at hi
    · rw [getElem!_pos (fs ++ (some x).toList) fs.length (by simp)]
      simp only [Option.toList_some, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact h1.sym_inv

/-! ## Searches -/

/-- A search from `s` below `T` for the first index where `Q` holds: the index found, or `T`. -/
theorem search {T s : UInt64} {C : UInt64 → Bool} (Q : Nat → Prop) (hT : T.toNat < 2 ^ 63)
    (hs : s.toNat ≤ T.toNat)
    (hC : ∀ j : UInt64, j.toNat ≤ T.toNat →
      (C j = true ↔ j.toNat < T.toNat ∧ ¬ Q j.toNat)) :
    s.toNat ≤ (LeanExe.repeatWhile T s C (· + 1)).toNat ∧
      (LeanExe.repeatWhile T s C (· + 1)).toNat ≤ T.toNat ∧
      (∀ j, s.toNat ≤ j → j < (LeanExe.repeatWhile T s C (· + 1)).toNat → ¬ Q j) ∧
      ((LeanExe.repeatWhile T s C (· + 1)).toNat < T.toNat →
        Q (LeanExe.repeatWhile T s C (· + 1)).toNat) := by
  have := LeanExe.Dialect.repeatWhile_induction_stop (fuel := T) (init := s) (cond := C)
    (step := (· + 1))
    (fun j => s.toNat ≤ j.toNat ∧ j.toNat ≤ T.toNat ∧
      ∀ k, s.toNat ≤ k → k < j.toNat → ¬ Q k)
    (fun j => T.toNat - j.toNat) ⟨le_rfl, hs, fun k h1 h2 => absurd h2 (by omega)⟩ (by omega)
    (fun j ⟨h1, h2, h3⟩ hc => by
      obtain ⟨hlt, hq⟩ := (hC j h2).mp hc
      have e : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add]; simp only [show (1 : UInt64).toNat = 1 from rfl]; omega
      refine ⟨⟨by omega, by omega, fun k hk1 hk2 => ?_⟩, by omega⟩
      rw [e] at hk2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk | rfl
      · exact h3 k hk1 hk
      · exact hq)
  obtain ⟨⟨h1, h2, h3⟩, hc⟩ := this
  refine ⟨h1, h2, h3, fun hlt => ?_⟩
  by_contra hq
  have := (hC _ h2).mpr ⟨hlt, hq⟩
  rw [hc] at this; exact absurd this (by decide)

/-! ## The first duplicate -/

/-- Position `i` of the list holds an element that occurs again after it. -/
def DupAt (l : List Sym) (i : Nat) : Prop := ∃ j, i < j ∧ j < l.length ∧ l[j]? = l[i]?

theorem dupAt_zero (s : Sym) (rest : List Sym) :
    DupAt (s :: rest) 0 ↔ rest.contains s = true := by
  rw [List.contains_iff_mem, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact ⟨j, by simpa using h3⟩
  · rintro ⟨j, hj⟩
    have hlt : j < rest.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨j + 1, by omega, by simp; omega, by simpa using hj⟩

theorem dupAt_succ (s : Sym) (rest : List Sym) (i : Nat) :
    DupAt (s :: rest) (i + 1) ↔ DupAt rest i := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact ⟨j, by omega, by simpa using h2, by simpa using h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j + 1, by omega, by simp; omega, by simpa using h3⟩

theorem firstDup_cons (s : Sym) (rest : List Sym) :
    firstDup (s :: rest) = if rest.contains s then some s else firstDup rest := rfl

theorem firstDup_none :
    ∀ l : List Sym, (∀ i, i < l.length → ¬ DupAt l i) → firstDup l = none
  | [], _ => rfl
  | s :: rest, h => by
    rw [firstDup_cons]
    have h0 : rest.contains s = false := by
      rw [Bool.eq_false_iff]; intro hc; exact h 0 (by simp) ((dupAt_zero s rest).mpr hc)
    rw [h0]
    exact firstDup_none rest fun i hi hd =>
      h (i + 1) (by simp; omega) ((dupAt_succ s rest i).mpr hd)

theorem firstDup_first : ∀ (l : List Sym) (i : Nat), i < l.length → DupAt l i →
    (∀ i', i' < i → ¬ DupAt l i') → firstDup l = l[i]?
  | [], i, hi, _, _ => absurd hi (by simp)
  | s :: rest, 0, _, hd, _ => by
    rw [firstDup_cons, (dupAt_zero s rest).mp hd]; rfl
  | s :: rest, i + 1, hi, hd, hf => by
    rw [firstDup_cons]
    have h0 : rest.contains s = false := by
      rw [Bool.eq_false_iff]; intro hc; exact hf 0 (by omega) ((dupAt_zero s rest).mpr hc)
    rw [h0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
    exact firstDup_first rest i (by simp at hi; omega) ((dupAt_succ s rest i).mp hd)
      fun i' hi' hd' => hf (i' + 1) (by omega) ((dupAt_succ s rest i').mpr hd')

/-! ## Steps of the machine -/

/-- The first step of a `lambda`: `expandStep` sets `loc` and calls `expandLambda`. -/
theorem step_lam (names : Array UInt64) (src : LeanExe.Bytes) {t0 tc : Nat} {m : Machine}
    {R : Datum} {σ : List Var} (hs : XStart t0 tc m (.pair (.sym (kw "lambda")) R) σ)
    (hmode : m.mode = EXPAND) :
    ∃ L, step names src m = expandLambda { m with loc := L } m.x := by
  rw [step_EXPAND names src hmode]
  have hd := hs.datum (by rw [hmode]; decide)
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv
  have hp : isPair m.heap m.x = true := by rw [isPair_datum hd]; rfl
  have hsym : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hfa : fa m.heap m.x = (m.heap[i]!).a := by rw [ho.1]; exact fa_at _ ho.lt
  have hf : isKind m.heap (m.heap[i]!).a K_SYMBOL = true := by rw [isKind_datum ha]; rfl
  have hkw : keywordOf m.heap (m.heap[i]!).a = KW_LAMBDA := by
    rw [(ha.sym_inv).keywordOf, kwCode_lambda]
  have hne : (KW_LAMBDA != 0) = true := by decide
  have hq : (KW_LAMBDA == KW_QUOTE) = false := by decide
  have hform : ∀ M : Machine, expandForm M KW_LAMBDA m.x = expandLambda M m.x := fun M => by
    unfold expandForm; simp only [hq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  unfold expandStep
  by_cases hl : (countOf (slotAt m.heap m.x).kind != 0) = true
  · refine ⟨countOf (slotAt m.heap m.x).kind, ?_⟩
    simp only [hp, hl, hsym, hfa, hf, hkw, hne, Bool.false_eq_true, ↓reduceIte]
    exact hform _
  · refine ⟨m.loc, ?_⟩
    simp only [hp, hl, hsym, hfa, hf, hkw, hne, Bool.false_eq_true, ↓reduceIte]
    exact hform _

/-- The return of a body's token to the frame `X_LAMBDA`: `loc` from the lambda node, then the
check of the token and of the formals. -/
theorem expandReturn_lam {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_LAMBDA) :
    ∃ L, expandReturn M = if M.val == LISTIMPROPER then
      syntaxError { M with loc := L } M_BADFORM KW_LAMBDA else lambdaDone { M with loc := L } := by
  have h2 : (X_LAMBDA == X_LIST) = false := by decide
  have h3 : (X_LAMBDA == X_BIND) = false := by decide
  have h4 : (X_LAMBDA == X_APPOP) = false := by decide
  have h5 : (X_LAMBDA == X_ARGS) = false := by decide
  have hsk : slotAt M.heap M.k = s := by rw [hk, slotAt_ref _ hf61, hs]
  unfold expandReturn
  by_cases hl : (countOf (slotAt M.heap s.b).kind != 0) = true
  · refine ⟨countOf (slotAt M.heap s.b).kind, ?_⟩
    simp only [hsk, hsub, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true,
      beq_self_eq_true, Bool.false_or, Bool.true_or, hl]
  · refine ⟨M.loc, ?_⟩
    simp only [hsk, hsub, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true,
      beq_self_eq_true, Bool.false_or, Bool.true_or, hl]

/-! ## Allocations -/

theorem XExt.loc {m M : Machine} (hx : XExt m M) (L : UInt64) : XExt m { M with loc := L } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

theorem NewIn.base {m S W : Machine} (hx : XExt m S) {i : Nat} (h : NewIn S W i) : NewIn m W i :=
  ⟨fun hu => h.1 (hx.used hu), h.2⟩

/-- A successful allocation of a slot of a new kind after steps that extend `b`. -/
theorem alloc {b M M' : Machine} (hx : XExt b M) (h : 0 < room M) {kind : UInt64}
    (hk : NewKind kind) {a1 a2 a3 a4 : UInt64} (hM' : M' = allocSlot M kind a1 a2 a3 a4)
    (hf : FixedSlot M.heap M.top.toNat ⟨kind, a1, a2, a3, a4⟩) :
    XExt b M' ∧ M'.heap[Fresh M 0]! = ⟨kind, a1, a2, a3, a4⟩ ∧
      (∀ j, j ≠ Fresh M 0 → M'.heap[j]! = M.heap[j]!) ∧ M'.val = ref (Fresh M 0) ∧
      room M' = room M - 1 ∧ (∀ q, Fresh M' q = Fresh M (q + 1)) ∧
      NewIn M M' (Fresh M 0) ∧ Fresh M 0 < 2 ^ 24 ∧
      M'.k = M.k ∧ M'.env = M.env ∧ M'.x = M.x ∧ M'.status = M.status ∧
      M.top.toNat ≤ M'.top.toNat := by
  have hm := hx.inv
  subst hM'
  refine ⟨hx.alloc h hk _ _ _ _ hf, ?_, fun j hj => ?_, allocSlot_val hm h _ _ _ _ _,
    allocSlot_room hm h _ _ _ _ _, allocSlot_fresh hm h _ _ _ _ _,
    ⟨fresh_not_used hm 0, (allocSlot_used hm h hk.ne_zero _ _ _ _ _).mpr (Or.inr rfl)⟩,
    by have := fresh_lt_cap hm h; have := hm.cap_le; omega, ?_, ?_, ?_, ?_,
    allocSlot_top_le hm _ _ _ _ _⟩
  · rw [allocSlot_get hm h, ite_eq_left rfl]
  · rw [allocSlot_get hm h, ite_eq_right hj]
  all_goals rw [allocSlot_ok hm h]

theorem Spent.startList {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (cell l : UInt64) :
    Spent t0 m (Demos.Scheme.Machine.startList M cell l) := by
  unfold Demos.Scheme.Machine.startList
  exact Spent.ite (fun _ => (hs.pushFrame _ _ _ _).upd _ _ _ _ _ _) (fun _ => hs.upd _ _ _ _ _ _)

theorem Spent.startBody {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (lam body kw : UInt64) :
    Spent t0 m (Demos.Scheme.Machine.startBody M lam body kw) := by
  unfold Demos.Scheme.Machine.startBody
  exact Spent.ite (fun _ => Spent.startList ((hs.node _ _ _ _).setC _ _) _ _)
    (fun _ => hs.syntaxError _ _)

/-- After a failed allocation, the outcome *out of space* is an end of the expansion, and the
clause of the literals holds, since the status is not 0. -/
theorem spent_end {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} {U : Nat → Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ ∀ e, r = .ok e → M.status = 0 → LitsIn M.heap M.val e U :=
  ⟨hs.xend hroom, fun _ _ h0 => absurd (hs.status.symm.trans h0) (by decide)⟩

/-- A syntax error is an end of the expansion, and the clause of the literals holds. -/
theorem error_end {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {err : SyntaxError}
    {U : Nat → Prop} (he : XEnd t0 tc m M σ cost (.error err)) :
    XEnd t0 tc m M σ cost (.error err) ∧
      ∀ e, (.error err : Except SyntaxError Expr) = .ok e → M.status = 0 →
        LitsIn M.heap M.val e U :=
  ⟨he, fun _ h => nomatch h⟩

/-! ## The scope of the formals -/

/-- One step of the loop of `expandLambda` that binds the formals: the frame `X_SCOPE` of the
formal at position `total - 1 - j`. -/
def scopeStep (wF n total j : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let m := scopeWith st.1 st.2 (formalAt st.1.heap wF n (total - 1 - j))
  (m, m.val)

/-- The loop of `expandLambda` that binds the formals before the scope `M.env`. -/
def scopeLoop (M : Machine) (wF n total : UInt64) : Machine × UInt64 :=
  LeanExe.loop total (M, M.env) (scopeStep wF n total)

theorem newKind_scope : NewKind (mkKind K_FRAME X_SCOPE 0) := NewKind.frame _ _

/-- The loop of `expandLambda` that binds the formals: a frame `X_SCOPE` for each variable, the
last first, so that the scope lists the variables in order before `σ`; or out of space. -/
theorem scopeLoop_spec {t0 tc : Nat} {m M : Machine} {σ : List Var} {wF : UInt64} {F : Datum}
    {fs : List Sym} {r : Option Sym} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (htc : tc ≤ m.top.toNat) (hx : XExt m M) (hk : M.k = m.k)
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hF : DatumRep m.heap tc wF F)
    (hl : lambdaFormals F = .ok (fs, r)) (hT : fs.length + r.toList.length < 2 ^ 24) :
    let st := scopeLoop M wF (UInt64.ofNat fs.length) (UInt64.ofNat (fs.length + r.toList.length))
    (XExt m st.1 ∧ st.1.k = m.k ∧ room st.1 + (fs.length + r.toList.length) = room M ∧
      ScopeRep st.1.heap st.1.top.toNat st.2 ((fs ++ r.toList).map Var.id ++ σ)) ∨
    (Spent t0 m st.1 ∧ room M < fs.length + r.toList.length) := by
  dsimp only
  generalize hTd : fs.length + r.toList.length = T at hT ⊢
  have hTn : (UInt64.ofNat T).toNat = T := toNat_ofNat (by omega)
  have hlen : ((fs ++ r.toList).map Var.id).length = T := by simp [← hTd]
  unfold scopeLoop
  have := LeanExe.Dialect.loop_induction (n := UInt64.ofNat T) (init := (M, M.env))
    (f := scopeStep wF (UInt64.ofNat fs.length) (UInt64.ofNat T))
    (fun k st => (XExt m st.1 ∧ st.1.k = m.k ∧ room st.1 + k = room M ∧
      ScopeRep st.1.heap st.1.top.toNat st.2 (((fs ++ r.toList).map Var.id).drop (T - k) ++ σ)) ∨
      (Spent t0 m st.1 ∧ room M < k))
    (Or.inl ⟨hx, hk, rfl,
      by rw [Nat.sub_zero, ← hlen, List.drop_length, List.nil_append]; exact hsc⟩)
    (fun k st hkT h => by
      rw [hTn] at hkT
      rcases h with ⟨hxs, hks, hrs, hscs⟩ | ⟨hsp, hlt⟩
      · by_cases hr : 0 < room st.1
        · left
          have hi : (UInt64.ofNat T - 1 - UInt64.ofNat k) = UInt64.ofNat (T - 1 - k) := by
            have h1 : (1 : UInt64).toNat = 1 := rfl
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, hTn, toNat_ofNat (by omega),
              toNat_ofNat (by omega)]
            · rfl
            · rw [UInt64.le_iff_toNat_le, hTn, h1]; omega
            · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, hTn, toNat_ofNat (by omega), h1]
              · omega
              · rw [UInt64.le_iff_toNat_le, hTn, h1]; omega
          have hsym : SymObj st.1.heap tc
              (formalAt st.1.heap wF (UInt64.ofNat fs.length) (UInt64.ofNat (T - 1 - k)))
              (fs ++ r.toList)[T - 1 - k]! :=
            formalAt_sym (hF.ext hxs htc) hl (by omega) (by omega)
          obtain ⟨M', hM'⟩ : ∃ M', M' = allocSlot st.1 (mkKind K_FRAME X_SCOPE 0) st.2
              (formalAt st.1.heap wF (UInt64.ofNat fs.length) (UInt64.ofNat (T - 1 - k))) 0 0 :=
            ⟨_, rfl⟩
          have hstep : scopeStep wF (UInt64.ofNat fs.length) (UInt64.ofNat T) (UInt64.ofNat k) st =
              (M', M'.val) := by
            unfold scopeStep scopeWith; rw [hi, hM']
          rw [hstep]
          have hfx : FixedSlot st.1.heap st.1.top.toNat ⟨mkKind K_FRAME X_SCOPE 0, st.2,
              formalAt st.1.heap wF (UInt64.ofNat fs.length) (UInt64.ofNat (T - 1 - k)), 0, 0⟩ :=
            FixedSlot.frame (by decide) hscs.anchored
              (hsym.anchored.mono fun _ hj => hj.mono (le_trans htc hxs.top)) Anchored.zero
              Anchored.zero
          obtain ⟨X1, hslot, -, hval, hroom, -, hnew, hlt24, hk1, -, -, -, -⟩ :=
            alloc hxs hr newKind_scope hM' hfx
          obtain ⟨X2, -⟩ := alloc (XExt.refl hxs.inv hxs.live) hr newKind_scope hM' hfx
          refine ⟨X1, by rw [hk1, hks], by show room M' + (k + 1) = room M; omega, ?_⟩
          have hd : ((fs ++ r.toList).map Var.id).drop (T - (k + 1)) =
              .id (fs ++ r.toList)[T - 1 - k]! :: ((fs ++ r.toList).map Var.id).drop (T - k) := by
            have e1 : T - (k + 1) = T - 1 - k := by omega
            have e2 : T - 1 - k + 1 = T - k := by omega
            have hlt : T - 1 - k < ((fs ++ r.toList).map Var.id).length := by rw [hlen]; omega
            rw [e1, List.drop_eq_getElem_cons hlt, e2, List.getElem_map,
              getElem!_pos (fs ++ r.toList) (T - 1 - k) (by simpa using hlt)]
          rw [hd, hval]
          refine .cons ⟨rfl, fresh_pos hxs.inv 0, hnew.2.2.1, hlt24⟩ (by rw [hslot]) ?_ ?_
          · rw [hslot]
            exact ((hsym.ext X2 (le_trans htc (le_trans hxs.top le_rfl))).keep
              (Keep.refl (fun _ => none) _ _) (le_trans htc (le_trans hxs.top X2.top)))
          · rw [hslot]; exact hscs.ext X2
        · right
          refine ⟨?_, by omega⟩
          exact Spent.of_full hxs ht0 hns (by omega) _ _ _ _ _
      · right
        exact ⟨hsp.alloc _ _ _ _ _, by omega⟩)
  rw [hTn, Nat.sub_self, List.drop_zero] at this
  exact this

/-! ## The node, the frame, and the start of the body -/

/-- The part of `expandLambda` after the scope: the lambda node, the frame `X_LAMBDA` in the scope
`env`, and the start of the body. -/
def lamBuild (S : Machine) (env l n flag wF wR : UInt64) : Machine :=
  let m := nodeAt S C_LAMBDA l n flag NONE
  let lam := m.val
  let m := pushFrame { m with env := env } X_LAMBDA lam wF 0
  startBody m lam (fb m.heap wR) KW_LAMBDA

/-- The frame `X_LAMBDA` at `fL` above the frames of the start, and the lambda node at `iL`, whose
chain starts at the cell `c`; the frame `X_LIST` of the body's walk is `f`. -/
structure LamAt (m W : Machine) (wF n flag l : UInt64) (iL fL c f : Nat) : Prop where
  frame : W.heap[fL]! = ⟨mkKind K_FRAME X_LAMBDA 0, m.k, ref iL, wF, 0⟩
  node : W.heap[iL]! = ⟨mkKind K_CODE C_LAMBDA l, n, flag, ref c, 0⟩
  iL_new : NewIn m W iL
  fL_new : NewIn m W fL
  iL24 : iL < 2 ^ 24
  iL_c : iL ≠ c
  iL_f : iL ≠ f
  fL_c : fL ≠ c
  fL_f : fL ≠ f

theorem newKind_lam (l : UInt64) : NewKind (mkKind K_CODE C_LAMBDA l) :=
  ⟨Or.inl (kindByte_mkKind (by decide) (by decide)), mkKind_and_marked (by decide) (by decide)⟩

theorem used_of {h h' : Array Slot} {t t' i : Nat} (hu : Used h t i) (ht : t ≤ t')
    (he : (h'[i]!).kind = (h[i]!).kind) : Used h' t' i :=
  ⟨hu.1, by have := hu.2.1; omega, by rw [he]; exact hu.2.2⟩

theorem lamBuild_spec {t0 tc : Nat} {m S : Machine} {σ' : List Var} {env l n flag wF wR : UInt64}
    {F B : Datum} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (htc : tc ≤ m.top.toNat) (hx : XExt m S) (hk : S.k = m.k)
    (hsc : ScopeRep S.heap S.top.toNat env σ') (hR : DatumRep m.heap tc wR (.pair F B))
    (htree : (footList m.heap wR (.pair F B)).Nodup) (hmk : Anchored m.heap m.top.toNat m.k)
    (hwF : Anchored m.heap m.top.toNat wF) :
    let W := lamBuild S env l n flag wF wR
    (Spent t0 m W ∧ room S < 4) ∨
    ((∀ a b, B ≠ .pair a b) ∧
      ∃ M3, XExt m M3 ∧ W = syntaxError M3 M_BADFORM KW_LAMBDA ∧ room M3 + 2 = room S) ∨
    (∃ a b wb iL fL c f, B = .pair a b ∧ WalkAt tc m W f c (ref fL) wb a b σ' ∧
      LamAt m W wF n flag l iL fL c f ∧ room W + 4 = room S ∧
      List.Sublist (footList W.heap W.x a ++ footList W.heap wb b)
        (footList m.heap wR (.pair F (.pair a b)))) := by
  dsimp only
  have hS := hx.inv
  have hSl := hx.live
  obtain ⟨i1, n1, ho1, hk1, -, hBd⟩ := hR.pair_inv
  have hu1 : Used m.heap m.top.toNat i1 :=
    (ho1.used (by rw [hk1, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
  have hfb1 : ∀ M : Machine, XExt m M → fb M.heap wR = (m.heap[i1]!).b := fun M hM => by
    rw [ho1.1, fb_at _ ho1.lt, hM.agree i1 hu1]
  -- the lambda node
  obtain ⟨M2, hM2⟩ : ∃ M, M = nodeAt S C_LAMBDA l n flag NONE := ⟨_, rfl⟩
  obtain ⟨M2', hM2'⟩ : ∃ M, M = { M2 with env := env } := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ M, M = allocSlot M2' (mkKind K_FRAME X_LAMBDA 0) M2'.k M2.val wF 0 :=
    ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = { A3 with k := A3.val } := ⟨_, rfl⟩
  have e0 : lamBuild S env l n flag wF wR =
      startBody M3 M2.val (fb M3.heap wR) KW_LAMBDA := by
    rw [hM3, hA3, hM2', hM2]; rfl
  rw [e0]
  by_cases h1 : 0 < room S
  swap
  · have sp : Spent t0 m M2 := by rw [hM2]; exact Spent.of_full hx ht0 hns (by omega) _ _ _ _ _
    have sp3 : Spent t0 m M3 := by
      rw [hM3, hA3, hM2']; exact ((sp.upd _ _ _ _ _ _).alloc _ _ _ _ _).upd _ _ _ _ _ _
    exact Or.inl ⟨Spent.startBody sp3 _ _ _, by omega⟩
  obtain ⟨X2, hs2, ho2, hv2, hr2, hf2, hn2, hlt2, hk2, he2, -, -, ht2⟩ :=
    alloc (XExt.refl hS hSl) h1 (newKind_lam l) (hM2 : M2 = allocSlot S _ n flag NONE 0)
      (FixedSlot.mk' (FixedKind.codeAt _ _ (by decide))
        (fun h => absurd ((traced_count (by decide) (by decide)).mp h) (by unfold Traced; decide))
        (fun h => absurd ((traced_count (by decide) (by decide)).mp h) (by unfold Traced; decide))
        (fun _ => Anchored.none) (fun _ => Anchored.zero))
  have X2' : XExt S M2' := by rw [hM2']; exact X2.upd _ _ _ _ _ _
  have hr2' : room M2' = room M2 := by rw [hM2']; rfl
  have hf2' : ∀ q, Fresh M2' q = Fresh S (q + 1) := fun q => by rw [hM2']; exact hf2 q
  have hh2' : M2'.heap = M2.heap := by rw [hM2']
  have ht2' : M2'.top = M2.top := by rw [hM2']
  have hk2' : M2'.k = m.k := by rw [hM2', ← hk, ← hk2]
  have he2' : M2'.env = env := by rw [hM2']
  -- the frame `X_LAMBDA`
  by_cases h2 : 0 < room M2'
  swap
  · have sp3 : Spent t0 m M3 := by
      rw [hM3, hA3]
      exact (Spent.of_full (hx.trans X2') ht0 hns (by omega) _ _ _ _ _).upd _ _ _ _ _ _
    exact Or.inl ⟨Spent.startBody sp3 _ _ _, by omega⟩
  obtain ⟨X3, hs3, ho3, hv3, hr3, hf3, hn3, hlt3, hk3, he3, -, -, ht3⟩ :=
    alloc X2' h2 (NewKind.frame X_LAMBDA 0) hA3
      (FixedSlot.frame (by decide) (by rw [hk2']; exact (hx.trans X2').anchored hmk)
        (by rw [hv2]; exact anchored_used X2'.inv (by rw [hh2', ht2']; exact hn2.2))
        ((hx.trans X2').anchored hwF) Anchored.zero)
  have X3' : XExt S M3 := by rw [hM3]; exact X3.upd _ _ _ _ _ _
  have hr3' : room M3 = room A3 := by rw [hM3]; rfl
  have hf3' : ∀ q, Fresh M3 q = Fresh S (q + 2) := fun q => by
    rw [hM3]; show Fresh A3 q = _; rw [hf3, hf2']
  have hh3' : M3.heap = A3.heap := by rw [hM3]
  have ht3' : M3.top = A3.top := by rw [hM3]
  have hk3' : M3.k = ref (Fresh S 1) := by rw [hM3]; show A3.val = _; rw [hv3, hf2']
  have he3' : M3.env = env := by rw [hM3]; show A3.env = _; rw [he3, he2']
  rw [hfb1 M3 (hx.trans X3')]
  have hBM3 : DatumRep M3.heap tc (m.heap[i1]!).b B := hBd.ext (hx.trans X3') htc
  by_cases hBp : ∃ a b, B = .pair a b
  swap
  · refine Or.inr (Or.inl ⟨fun a b e => hBp ⟨a, b, e⟩, M3, hx.trans X3', ?_, by omega⟩)
    have hnp : isPair M3.heap (m.heap[i1]!).b = false := by
      rw [isPair_datum hBM3]
      cases B with
      | pair a b => exact absurd ⟨a, b, rfl⟩ hBp
      | _ => rfl
    unfold Demos.Scheme.Machine.startBody
    rw [hnp]; rfl
  obtain ⟨a, b, rfl⟩ := hBp
  obtain ⟨iB, nB, hoB, hkB, haB, hbB⟩ := hBd.pair_inv
  have huB : Used m.heap m.top.toNat iB :=
    (hoB.used (by rw [hkB, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
  have hpB : isPair M3.heap (m.heap[i1]!).b = true := by rw [isPair_datum hBM3]; rfl
  obtain ⟨M4, hM4⟩ : ∃ M, M = node M3 C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  have e1 : startBody M3 M2.val (m.heap[i1]!).b KW_LAMBDA =
      startList (setC M4 M2.val M4.val) M4.val (m.heap[i1]!).b := by
    unfold Demos.Scheme.Machine.startBody; rw [hpB, hM4]; rfl
  rw [e1]
  -- the first cell
  by_cases h3 : 0 < room M3
  swap
  · have sp : Spent t0 m M4 := by
      rw [hM4]; exact Spent.of_full (hx.trans X3') ht0 hns (by omega) _ _ _ _ _
    exact Or.inl ⟨Spent.startList (sp.setC _ _) _ _, by omega⟩
  obtain ⟨X4, hs4, ho4, hv4, hr4, hf4, hn4, hlt4, hk4, he4, -, -, ht4⟩ :=
    alloc X3' h3 (NewKind.code C_CHAIN) (hM4 : M4 = allocSlot M3 (codeKind C_CHAIN) 0 NONE 0 0)
      (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  have hF2 : Fresh M3 0 = Fresh S 2 := hf3' 0
  rw [hF2] at hs4 ho4 hv4 hn4 hlt4
  have hiL61 : Fresh S 0 < 2 ^ 61 := by omega
  rw [hv2, hv4, setC_eq M4 hiL61]
  -- the lambda node's slot before the write
  have hd01 : Fresh S 0 ≠ Fresh S 1 := fun e => absurd (fresh_inj hS e) (by decide)
  have hd02 : Fresh S 0 ≠ Fresh S 2 := fun e => absurd (fresh_inj hS e) (by decide)
  have hd03 : Fresh S 0 ≠ Fresh S 3 := fun e => absurd (fresh_inj hS e) (by decide)
  have hd12 : Fresh S 1 ≠ Fresh S 2 := fun e => absurd (fresh_inj hS e) (by decide)
  have hd13 : Fresh S 1 ≠ Fresh S 3 := fun e => absurd (fresh_inj hS e) (by decide)
  have hd23 : Fresh S 2 ≠ Fresh S 3 := fun e => absurd (fresh_inj hS e) (by decide)
  have hF1 : Fresh M2' 0 = Fresh S 1 := hf2' 0
  rw [hF1] at hs3 ho3 hv3 hn3 hlt3
  have hL4 : M4.heap[Fresh S 0]! = ⟨mkKind K_CODE C_LAMBDA l, n, flag, NONE, 0⟩ := by
    rw [ho4 _ hd02, hh3', ho3 _ hd01, hh2', hs2]
  have hFr4 : M3.heap[Fresh S 1]! = ⟨mkKind K_FRAME X_LAMBDA 0, M2'.k, M2.val, wF, 0⟩ := by
    rw [hh3', hs3]
  obtain ⟨M5, hM5⟩ : ∃ M, M = { M4 with heap := (M4.heap.set! (Fresh S 0)
      ⟨(M4.heap[Fresh S 0]!).kind, (M4.heap[Fresh S 0]!).a, (M4.heap[Fresh S 0]!).b,
        ref (Fresh S 2), (M4.heap[Fresh S 0]!).d⟩) } := ⟨_, rfl⟩
  rw [← hM5]
  have hU4 : Used M4.heap M4.top.toNat (Fresh S 0) :=
    used_of hn2.2 (by rw [← ht2']; exact le_trans ht3 (by rw [← ht3']; exact ht4))
      (by rw [hL4, hs2])
  have hN4 : NewIn S M4 (Fresh S 0) := ⟨fresh_not_used hS 0, hU4⟩
  have X5 : XExt S M5 := by
    rw [hM5]
    exact X4.write hN4 _ (by rw [hL4]; exact newKind_lam l)
      (FixedSlot.setC (X4.fixed _ hN4) (anchored_used X4.inv hn4.2))
  have hsz4 : Fresh S 0 < M4.heap.size := lt_size_of_kind hU4.2.2
  have hg5 : ∀ j, M5.heap[j]! = if j = Fresh S 0 then
      ⟨mkKind K_CODE C_LAMBDA l, n, flag, ref (Fresh S 2), 0⟩ else M4.heap[j]! := fun j => by
    rw [hM5]; show (M4.heap.set! _ _)[j]! = _; rw [set_get hsz4, hL4]
  have hr5 : room M5 = room M4 := by rw [hM5]; rfl
  have ht5 : M5.top = M4.top := by rw [hM5]
  have hk5 : M5.k = ref (Fresh S 1) := by rw [hM5]; show M4.k = _; rw [hk4, hk3']
  have he5 : M5.env = env := by rw [hM5]; show M4.env = _; rw [he4, he3']
  have hf5 : Fresh M5 0 = Fresh S 3 := by
    rw [hM5, fresh_set X4.inv (not_free_of_kind X4.inv hU4.2.2) _ 0, hf4, hf3']
  -- the walk's frame
  have hpB5 : isPair M5.heap (m.heap[i1]!).b = true := by
    rw [isPair_datum (hBd.ext (hx.trans X5) htc)]; rfl
  obtain ⟨A6, hA6⟩ : ∃ M, M = allocSlot M5 (mkKind K_FRAME X_LIST 0) M5.k
      (fb M5.heap (m.heap[i1]!).b) (ref (Fresh S 2)) M5.env := ⟨_, rfl⟩
  have e2 : startList M5 (ref (Fresh S 2)) (m.heap[i1]!).b =
      { A6 with k := A6.val, x := fa A6.heap (m.heap[i1]!).b, mode := EXPAND } := by
    unfold Demos.Scheme.Machine.startList; rw [hpB5, hA6]; rfl
  rw [e2]
  by_cases h4 : 0 < room M5
  swap
  · have sp : Spent t0 m A6 := by
      rw [hA6]; exact Spent.of_full (hx.trans X5) ht0 hns (by omega) _ _ _ _ _
    exact Or.inl ⟨sp.upd _ _ _ _ _ _, by omega⟩
  obtain ⟨X6, hs6, ho6, hv6, hr6, hf6, hn6, hlt6, hk6, he6, -, -, ht6⟩ :=
    alloc X5 h4 (NewKind.frame X_LIST 0) hA6
      (FixedSlot.frame (by decide)
        (by
          rw [hk5]
          refine anchored_used X5.inv ⟨hn3.2.1, ?_, ?_⟩
          · rw [ht5]; have h1 := hn3.2.2.1; rw [← ht3'] at h1; exact lt_of_lt_of_le h1 ht4
          · show kindByte (M5.heap[Fresh S 1]!).kind ≠ 0
            rw [hg5, ite_eq_right (Ne.symm hd01), ho4 _ hd12, hh3', hs3,
              kindByte_frame _ _ (by decide)]; decide)
        (by
          rw [hoB.1, fb_at _ hoB.lt, (hx.trans X5).agree iB huB]
          exact hbB.anchored.mono fun _ hj => (hx.trans X5).used (hj.mono htc))
        (anchored_used X5.inv ⟨hn4.2.1, by rw [ht5]; exact hn4.2.2.1, by
          show kindByte (M5.heap[Fresh S 2]!).kind ≠ 0
          rw [hg5, ite_eq_right (Ne.symm hd02), hs4]; exact (NewKind.code C_CHAIN).ne_zero⟩)
        (by rw [he5]; exact X5.anchored hsc.anchored))
  rw [hf5] at hs6 ho6 hv6 hn6 hlt6
  have XW : XExt S { A6 with k := A6.val, x := fa A6.heap (m.heap[i1]!).b, mode := EXPAND } :=
    X6.upd _ _ _ _ _ _
  have XmW := hx.trans XW
  have hiB : (m.heap[i1]!).b = ref iB := hoB.1
  have hiB61 : iB < 2 ^ 61 := hoB.lt
  have hW_iB : A6.heap[iB]! = m.heap[iB]! := XmW.agree iB huB
  have hM5_iB : M5.heap[iB]! = m.heap[iB]! := (hx.trans X5).agree iB huB
  have hfbB : fb M5.heap (m.heap[i1]!).b = (m.heap[iB]!).b := by rw [hiB, fb_at _ hiB61, hM5_iB]
  have hx6 : XExt m A6 := hx.trans X6
  have hfbR : fb m.heap wR = (m.heap[i1]!).b := by rw [ho1.1, fb_at _ ho1.lt]
  have hpart : footList A6.heap (fa A6.heap (m.heap[i1]!).b) a ++
      footList A6.heap (fb M5.heap (m.heap[i1]!).b) b =
      footList m.heap (m.heap[iB]!).a a ++ footList m.heap (m.heap[iB]!).b b := by
    rw [hiB, fa_at _ hiB61, hW_iB, ← hiB, hfbB, haB.footList_ext hx6 htc, hbB.footList_ext hx6 htc]
  have hsub : List.Sublist (footList m.heap (m.heap[iB]!).a a ++ footList m.heap (m.heap[iB]!).b b)
      (footList m.heap wR (.pair F (.pair a b))) := by
    have h1 := (footList_parts_sublist m.heap (fb m.heap wR) a b).trans
      (footList_cdr_sublist m.heap wR F (.pair a b))
    rwa [hfbR, hiB, fa_ref_eq _ hiB61, fb_ref_eq _ hiB61] at h1
  have hc6 : A6.heap[Fresh S 2]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [ho6 _ hd23, hg5, ite_eq_right (Ne.symm hd02), hs4]
  have hcU : Used A6.heap A6.top.toNat (Fresh S 2) :=
    used_of hn4.2 (by rw [← ht5]; exact ht6) (by rw [hc6, hs4])
  refine Or.inr (Or.inr ⟨a, b, fb M5.heap (m.heap[i1]!).b, Fresh S 0, Fresh S 1, Fresh S 2,
    Fresh S 3, rfl, ⟨XmW, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, hlt2, hd02, hd03, hd12, hd13⟩, ?_, ?_⟩)
  · show DatumRep A6.heap tc (fa A6.heap (m.heap[i1]!).b) a
    rw [hiB, fa_at _ hiB61, hW_iB]; exact haB.ext XmW htc
  · show DatumRep A6.heap tc _ b
    rw [hfbB]; exact hbB.ext XmW htc
  · show ScopeRep A6.heap A6.top.toNat A6.env σ'
    rw [he6, he5]; exact hsc.ext X6
  · show A6.val = _; exact hv6
  · show A6.heap[Fresh S 3]! = _
    rw [hs6, hk5, he6]
  · show (A6.heap[Fresh S 2]!).kind = _; rw [hc6]
  · show (A6.heap[Fresh S 2]!).b = _; rw [hc6]
  · exact NewIn.base hx ⟨fun hu => hn6.1 (X5.used hu), hn6.2⟩
  · exact NewIn.base hx ⟨fun hu => hn4.1 (X3'.used hu), hcU⟩
  · exact Ne.symm hd23
  · show (footList A6.heap (fa A6.heap (m.heap[i1]!).b) a ++
      footList A6.heap (fb M5.heap (m.heap[i1]!).b) b).Nodup
    rw [hpart]; exact hsub.nodup htree
  · show A6.heap[Fresh S 1]! = _
    rw [ho6 _ hd13, hg5, ite_eq_right (Ne.symm hd01), ho4 _ hd12, hFr4, hk2', hv2]
  · show A6.heap[Fresh S 0]! = _
    rw [ho6 _ hd03, hg5, ite_eq_left rfl]
  · refine NewIn.base hx ⟨fresh_not_used hS 0, used_of hU4 (by rw [← ht5]; exact ht6) ?_⟩
    rw [ho6 _ hd03, hg5, ite_eq_left rfl, hL4]
  · refine NewIn.base hx ⟨fun hu => hn3.1 (X2'.used hu), used_of hn3.2 ?_ ?_⟩
    · rw [← ht3']; exact le_trans ht4 (by rw [← ht5]; exact ht6)
    · rw [ho6 _ hd13, hg5, ite_eq_right (Ne.symm hd01), ho4 _ hd12, hh3']
  · show room A6 + 4 = room S
    omega
  · show List.Sublist (footList A6.heap (fa A6.heap (m.heap[i1]!).b) a ++
      footList A6.heap (fb M5.heap (m.heap[i1]!).b) b) _
    rw [hpart]; exact hsub

/-! ## The step of `expandLambda` -/

theorem expandLambda_bad {M : Machine} {form : UInt64}
    (h : isPair M.heap (fb M.heap form) = false) :
    expandLambda M form = syntaxError M M_BADFORM KW_LAMBDA := by
  unfold expandLambda; simp only [h, Bool.not_false, ↓reduceIte]

theorem expandLambda_err {M : Machine} {form : UInt64} (h : isPair M.heap (fb M.heap form) = true)
    (hp : (parseFormals M.heap (fa M.heap (fb M.heap form))).2.2.1 ≠ 0) :
    expandLambda M form = syntaxError M (parseFormals M.heap (fa M.heap (fb M.heap form))).2.2.1
      (parseFormals M.heap (fa M.heap (fb M.heap form))).2.2.2 := by
  have hp' : ((parseFormals M.heap (fa M.heap (fb M.heap form))).2.2.1 != 0) = true := by
    simpa using hp
  unfold expandLambda; simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp']

theorem expandLambda_ok {M : Machine} {form n : UInt64} {b : Bool}
    (h : isPair M.heap (fb M.heap form) = true)
    (hp : parseFormals M.heap (fa M.heap (fb M.heap form)) = (n, b, 0, 0)) :
    expandLambda M form =
      lamBuild (scopeLoop M (fa M.heap (fb M.heap form)) n (if b then n + 1 else n)).1
        (scopeLoop M (fa M.heap (fb M.heap form)) n (if b then n + 1 else n)).2
        (countOf (slotAt M.heap form).kind) n (if b then 1 else 0) (fa M.heap (fb M.heap form))
        (fb M.heap form) := by
  unfold expandLambda; simp only [h, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bne_self_eq_false]; rfl

theorem total_eq (fs : List Sym) (r : Option Sym) (hT : fs.length + r.toList.length < 2 ^ 24) :
    (if r.isSome then UInt64.ofNat fs.length + 1 else UInt64.ofNat fs.length) =
      UInt64.ofNat (fs.length + r.toList.length) := by
  cases r with
  | none => simp
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte, Option.toList_some, List.length_singleton]
    exact ofNat_succ (by simp at hT; omega)

theorem map_id_append (fs : List Sym) (r : Option Sym) :
    (fs ++ r.toList).map Var.id = fs.map Var.id ++ (r.map Var.id).toList := by
  cases r <;> simp

/-- The first step of a `lambda`: the end of the expansion, or the start of the body's walk with
the frame `X_LAMBDA`, the lambda node, and the scope of the formals, the representation of the
body being part of the form's. -/
theorem lam_one (names : Array UInt64) (src : LeanExe.Bytes) {t0 tc : Nat} {m : Machine}
    {R : Datum} {σ : List Var} (hs : XStart t0 tc m (.pair (.sym (kw "lambda")) R) σ)
    (hmode : m.mode = EXPAND) :
    (XEnd t0 tc m (step names src m) σ (expCost (.pair (.sym (kw "lambda")) R))
      (Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) R)) ∧
      ∀ e, Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) R) = .ok e →
        (step names src m).status = 0 →
        LitsIn (step names src m).heap (step names src m).val e
          (FootIn m.heap m.x (.pair (.sym (kw "lambda")) R))) ∨
    ∃ F a b fs r wF wb iL fL c f l, R = .pair F (.pair a b) ∧ lambdaFormals F = .ok (fs, r) ∧
      DatumRep m.heap tc wF F ∧
      WalkAt tc m (step names src m) f c (ref fL) wb a b ((fs ++ r.toList).map Var.id ++ σ) ∧
      LamAt m (step names src m) wF (UInt64.ofNat fs.length) (if r.isSome then 1 else 0) l iL fL
        c f ∧
      room (step names src m) + (fs.length + r.toList.length + 4) = room m ∧
      List.Sublist (footList (step names src m).heap (step names src m).x a ++
          footList (step names src m).heap wb b)
        (footList m.heap m.x (.pair (.sym (kw "lambda")) (.pair F (.pair a b)))) := by
  obtain ⟨L, hstep⟩ := step_lam names src hs hmode
  rw [hstep]
  have X1 : XExt m { m with loc := L } := XExt.loc (XExt.refl hs.inv hs.live) L
  have hd := hs.datum (by rw [hmode]; decide)
  obtain ⟨i0, n0, ho0, -, -, hRd⟩ := hd.pair_inv
  have hfb0 : fb m.heap m.x = (m.heap[i0]!).b := by rw [ho0.1, fb_at _ ho0.lt]
  have hlen := hs.len
  have htc := hs.tc_le
  by_cases hRp : ∃ F B, R = .pair F B
  swap
  · left
    have hnp : isPair m.heap (fb m.heap m.x) = false := by
      rw [hfb0, isPair_datum hRd]
      cases R with
      | pair F B => exact absurd ⟨F, B, rfl⟩ hRp
      | _ => rfl
    rw [expandLambda_bad (M := { m with loc := L }) hnp,
      expand_bad (fun F B e => hRp ⟨F, B, e⟩)]
    exact error_end (XEnd.error hs.t0_pos hs.noSyms X1 _ _ (by decide) ⟨rfl, kwCode_lambda.symm⟩
      (Nat.le_add_right _ _))
  obtain ⟨F, B, rfl⟩ := hRp
  obtain ⟨i1, n1, ho1, hk1, hFd, hBd⟩ := hRd.pair_inv
  have hp : isPair m.heap (fb m.heap m.x) = true := by rw [hfb0, isPair_datum hRd]; rfl
  have hfa : fa m.heap (fb m.heap m.x) = (m.heap[i1]!).a := by
    rw [hfb0, ho1.1, fa_at _ ho1.lt]
  have hsize : datumSize F < 2 ^ 24 := by simp only [datumSize] at hlen; omega
  have hpar := parse hFd hsize
  have hcF := datumCost_pos F
  cases hl : lambdaFormals F with
  | error e =>
    left
    unfold PRes at hpar; rw [hl] at hpar
    obtain ⟨hne, hne', hsyn⟩ := hpar
    rw [expandLambda_err (M := { m with loc := L }) hp (by rw [hfa]; exact hne), expand_formals hl]
    refine error_end ?_
    show XEnd t0 tc m (syntaxError { m with loc := L }
      (parseFormals m.heap (fa m.heap (fb m.heap m.x))).2.2.1
      (parseFormals m.heap (fa m.heap (fb m.heap m.x))).2.2.2) σ _ _
    rw [hfa]
    exact XEnd.error hs.t0_pos hs.noSyms X1 _ _ hne' (hsyn _ _) (Nat.le_add_right _ _)
  | ok x =>
    obtain ⟨fs, r⟩ := x
    unfold PRes at hpar; rw [hl] at hpar; simp only [Nat.zero_add] at hpar
    obtain ⟨hfs, hT⟩ := lf_length hl
    have hT24 : fs.length + r.toList.length < 2 ^ 24 := by
      have := spine_lt F; have : r.toList.length ≤ 1 := by cases r <;> simp
      simp only [datumSize] at hlen; omega
    rw [expandLambda_ok (M := { m with loc := L }) hp (by rw [hfa]; exact hpar),
      total_eq fs r hT24]
    dsimp only
    rw [hfa]
    rcases scopeLoop_spec (M := { m with loc := L }) hs.t0_pos hs.noSyms htc X1 rfl hs.scope hFd hl
        hT24 with ⟨hxS, hkS, hrS, hscS⟩ | ⟨hsp, hlt⟩
    · rcases lamBuild_spec (l := countOf (slotAt m.heap m.x).kind) (n := UInt64.ofNat fs.length)
          (flag := if r.isSome then 1 else 0) (wF := (m.heap[i1]!).a)
          hs.t0_pos hs.noSyms htc hxS hkS hscS (show DatumRep m.heap tc (fb m.heap m.x) _ from
            by rw [hfb0]; exact hRd)
          ((footList_cdr_sublist m.heap m.x (.sym (kw "lambda")) _).nodup hs.tree) hs.k
          (hFd.anchored.mono fun _ hj => hj.mono htc) with
            ⟨hsp, hlt⟩ | ⟨hnp, M3, hx3, he3, hr3⟩ |
            ⟨a, b, wb, iL, fL, c, f, rfl, hw, hlam, hroom, hsub⟩
      · left
        refine spent_end hsp ?_
        have : room { m with loc := L } = room m := rfl
        unfold expCost; simp only [datumCost]; omega
      · left
        rw [he3, expand_body hl (expandBody_bad _ hnp)]
        refine error_end
          (XEnd.error hs.t0_pos hs.noSyms hx3 _ _ (by decide) ⟨rfl, kwCode_lambda.symm⟩ ?_)
        have : room { m with loc := L } = room m := rfl
        unfold expCost; simp only [datumCost]; omega
      · right
        refine ⟨F, a, b, fs, r, (m.heap[i1]!).a, wb, iL, fL, c, f,
          countOf (slotAt m.heap m.x).kind, rfl, hl, hFd, hw, hlam, ?_,
          hsub.trans (footList_cdr_sublist m.heap m.x (.sym (kw "lambda")) _)⟩
        have : room { m with loc := L } = room m := rfl
        omega
    · left
      refine spent_end ?_ ?_
      · unfold lamBuild
        exact Spent.startBody
          (((Spent.alloc hsp _ _ _ _ _).upd _ _ _ _ _ _).pushFrame _ _ _ _) _ _ _
      · have : room { m with loc := L } = room m := rfl
        unfold expCost; simp only [datumCost]; omega

/-! ## The duplicate check -/

/-- The index of the first formal that occurs again, as `lambdaDone` searches it. -/
def dupIdx (h : Array Slot) (wF n total : UInt64) : UInt64 :=
  LeanExe.repeatWhile total 0
    (fun i => i < total && !(LeanExe.repeatWhile total (i + 1)
      (fun j => j < total && formalAt h wF n j != formalAt h wF n i) (fun j => j + 1) < total))
    fun i => i + 1

/-- `lambdaDone` finds the reference's first duplicate among the formals. -/
theorem dupIdx_spec {h : Array Slot} {tc t : Nat} (hu : SymsUnique h t) (htc : tc ≤ t)
    {wF : UInt64} {F : Datum} {fs : List Sym} {r : Option Sym} (hw : DatumRep h tc wF F)
    (hl : lambdaFormals F = .ok (fs, r)) (hT : fs.length + r.toList.length < 2 ^ 24) :
    let d := dupIdx h wF (UInt64.ofNat fs.length) (UInt64.ofNat (fs.length + r.toList.length))
    (d.toNat < fs.length + r.toList.length → ∃ v, firstDup (fs ++ r.toList) = some v ∧
        SymObj h t (formalAt h wF (UInt64.ofNat fs.length) d) v) ∧
    (fs.length + r.toList.length ≤ d.toNat → firstDup (fs ++ r.toList) = none) := by
  dsimp only
  generalize hTd : fs.length + r.toList.length = T at hT ⊢
  have hTn : (UInt64.ofNat T).toNat = T := toNat_ofNat (by omega)
  have hll : (fs ++ r.toList).length = T := by simp [← hTd]
  have hsym : ∀ i, i < T → SymObj h t (formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat i))
      (fs ++ r.toList)[i]! := fun i hi =>
    (formalAt_sym hw hl (by omega) (by omega)).keep (Keep.refl (fun _ => none) _ _) htc
  have hget : ∀ i, i < T → (fs ++ r.toList)[i]? = some (fs ++ r.toList)[i]! := fun i hi => by
    rw [getElem!_pos _ i (by omega)]; exact List.getElem?_eq_getElem (by omega)
  have heq : ∀ i j, i < T → j < T →
      (formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat j) =
        formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat i) ↔
        (fs ++ r.toList)[j]? = (fs ++ r.toList)[i]?) := fun i j hi hj => by
    rw [(hsym j hj).eq_iff hu (hsym i hi), hget i hi, hget j hj, Option.some.injEq]
  have hofNat : ∀ j : UInt64, UInt64.ofNat j.toNat = j := fun j => UInt64.ofNat_toNat
  -- the inner search from `i + 1`
  have inner : ∀ i, i < T →
      ((LeanExe.repeatWhile (UInt64.ofNat T) (UInt64.ofNat i + 1)
        (fun j => j < UInt64.ofNat T && formalAt h wF (UInt64.ofNat fs.length) j !=
          formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat i)) (fun j => j + 1)).toNat < T ↔
        DupAt (fs ++ r.toList) i) := fun i hi => by
    have hs1 : (UInt64.ofNat i + 1).toNat = i + 1 := by
      rw [ofNat_succ (by omega)]; exact toNat_ofNat (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := search (T := UInt64.ofNat T) (s := UInt64.ofNat i + 1)
      (C := fun j => j < UInt64.ofNat T && formalAt h wF (UInt64.ofNat fs.length) j !=
          formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat i))
      (fun k => (fs ++ r.toList)[k]? = (fs ++ r.toList)[i]?) (by omega) (by omega)
      (fun j hj => by
        rw [hTn] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, UInt64.lt_iff_toNat_lt,
          hTn]
        constructor
        · rintro ⟨hlt, hne⟩
          exact ⟨hlt, fun hq => hne (by rw [← hofNat j]; exact (heq i _ hi hlt).mpr hq)⟩
        · rintro ⟨hlt, hq⟩
          exact ⟨hlt, fun he => hq ((heq i _ hi hlt).mp (by rw [hofNat j]; exact he))⟩)
    rw [hTn, hs1] at *
    constructor
    · intro hlt; exact ⟨_, by omega, by rw [hll]; exact hlt, h4 hlt⟩
    · rintro ⟨j, hj1, hj2, hj3⟩
      by_contra hge
      exact h3 j (by omega) (by rw [hll] at hj2; omega) hj3
  obtain ⟨h1, h2, h3, h4⟩ := search (T := UInt64.ofNat T) (s := 0)
    (C := fun i => i < UInt64.ofNat T && !(LeanExe.repeatWhile (UInt64.ofNat T) (i + 1)
      (fun j => j < UInt64.ofNat T && formalAt h wF (UInt64.ofNat fs.length) j !=
        formalAt h wF (UInt64.ofNat fs.length) i) (fun j => j + 1) < UInt64.ofNat T))
    (fun k => DupAt (fs ++ r.toList) k) (by omega) (by simp)
    (fun j hj => by
      rw [hTn] at hj
      have hin : ∀ hlt : j.toNat < T, ((LeanExe.repeatWhile (UInt64.ofNat T) (j + 1)
          (fun j' => j' < UInt64.ofNat T && formalAt h wF (UInt64.ofNat fs.length) j' !=
            formalAt h wF (UInt64.ofNat fs.length) j) (fun j => j + 1)).toNat < T ↔
          DupAt (fs ++ r.toList) j.toNat) := fun hlt => by
        have := inner _ hlt; rwa [hofNat j] at this
      simp only [UInt64.lt_iff_toNat_lt, hTn] at hin
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        UInt64.lt_iff_toNat_lt, hTn]
      constructor
      · rintro ⟨hlt, hne⟩
        exact ⟨hlt, fun hd => hne ((hin hlt).mpr hd)⟩
      · rintro ⟨hlt, hd⟩
        exact ⟨hlt, fun hc => hd ((hin hlt).mp hc)⟩)
  rw [hTn] at h2 h4
  have hD : dupIdx h wF (UInt64.ofNat fs.length) (UInt64.ofNat T) =
      LeanExe.repeatWhile (UInt64.ofNat T) 0
        (fun i => i < UInt64.ofNat T && !(LeanExe.repeatWhile (UInt64.ofNat T) (i + 1)
          (fun j => j < UInt64.ofNat T && formalAt h wF (UInt64.ofNat fs.length) j !=
            formalAt h wF (UInt64.ofNat fs.length) i) (fun j => j + 1) < UInt64.ofNat T))
        (· + 1) := rfl
  rw [← hD] at h2 h3 h4
  generalize dupIdx h wF (UInt64.ofNat fs.length) (UInt64.ofNat T) = d at h2 h3 h4 ⊢
  refine ⟨fun hlt => ⟨_, (firstDup_first _ _ (by rw [hll]; exact hlt) (h4 hlt)
      (fun i' hi' => h3 i' (Nat.zero_le _) hi')).trans (hget _ hlt), ?_⟩,
    fun hge => firstDup_none _ fun i hi hd => ?_⟩
  · have e : formalAt h wF (UInt64.ofNat fs.length) d =
        formalAt h wF (UInt64.ofNat fs.length) (UInt64.ofNat d.toNat) := by rw [hofNat d]
    rw [e]
    exact hsym _ hlt
  · exact h3 i (Nat.zero_le _) (by rw [hll] at hi; omega) hd

theorem lambdaDone_eq {M : Machine} {fL iL : Nat} {K wF n flag : UInt64} (hk : M.k = ref fL)
    (hfL : fL < 2 ^ 61) (hiL : iL < 2 ^ 61)
    (hfr : M.heap[fL]! = ⟨mkKind K_FRAME X_LAMBDA 0, K, ref iL, wF, 0⟩)
    (hna : (M.heap[iL]!).a = n) (hnb : (M.heap[iL]!).b = flag) :
    lambdaDone M =
      if dupIdx M.heap wF n (if flag == 1 then n + 1 else n) < (if flag == 1 then n + 1 else n) then
        syntaxError M M_DUPLICATE
          (formalAt M.heap wF n (dupIdx M.heap wF n (if flag == 1 then n + 1 else n)))
      else { M with k := K, val := ref iL, mode := EXPANDED } := by
  unfold lambdaDone popFrame expanded
  simp only [hk, fb_at _ hfL, fc_at _ hfL, fa_at _ hfL, hfr, fa_at _ hiL, fb_at _ hiL, hna, hnb]
  rfl

/-! ## The end of a `lambda` -/

/-- The step after the body's walk: the token of a tail that is no list, the duplicate check, and
the lambda node returned above the start's frames, whose literals are those of the body's chain. -/
theorem lam_two (names : Array UInt64) (src : LeanExe.Bytes) {t0 tc : Nat} {m W W' : Machine}
    {σ : List Var} {F a b : Datum} {fs : List Sym} {r : Option Sym} {wF l : UInt64}
    {iL fL c f : Nat} {es : List Expr} {p : Bool}
    (hs : XStart t0 tc m (.pair (.sym (kw "lambda")) (.pair F (.pair a b))) σ)
    (hl : lambdaFormals F = .ok (fs, r)) (hF : DatumRep m.heap tc wF F)
    (hlam : LamAt m W wF (UInt64.ofNat fs.length) (if r.isSome then 1 else 0) l iL fL c f)
    (hroom : room W + (fs.length + r.toList.length + 4) = room m)
    (hres : expandList (.pair a b) = .ok (es, p)) (hx : XExt m W') (hmode : W'.mode = EXPANDED)
    (hk : W'.k = ref fL) (hv : W'.val = if p then LISTDONE else LISTIMPROPER)
    (htop : W.top.toNat ≤ W'.top.toNat)
    (hroom' : room W ≤ room W' + 32 * (datumCost a + datumCost b))
    (hun : ∀ i, Used W.heap W.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W.heap[i]!)
    (hch : ChainRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc)
      ((fs ++ r.toList).map Var.id ++ σ) (ref c) es)
    (hnd : (chainFoot W'.heap (ref c) es).Nodup)
    (hsub : ∀ j ∈ chainFoot W'.heap (ref c) es,
      FootIn m.heap m.x (.pair (.sym (kw "lambda")) (.pair F (.pair a b))) j) :
    ∃ n m', ReachOff names src n W' m' ∧
      XEnd t0 tc m m' σ (expCost (.pair (.sym (kw "lambda")) (.pair F (.pair a b))))
        (Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F (.pair a b)))) ∧
      ∀ e, Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F (.pair a b))) =
        .ok e → m'.status = 0 → LitsIn m'.heap m'.val e
          (FootIn m.heap m.x (.pair (.sym (kw "lambda")) (.pair F (.pair a b)))) := by
  have hlen := hs.len
  obtain ⟨hfs, hTc⟩ := lf_length hl
  have hT24 : fs.length + r.toList.length < 2 ^ 24 := by
    have := spine_lt F; have : r.toList.length ≤ 1 := by cases r <;> simp
    simp only [datumSize] at hlen; omega
  have hfLW : W'.heap[fL]! = ⟨mkKind K_FRAME X_LAMBDA 0, m.k, ref iL, wF, 0⟩ := by
    rw [hun fL hlam.fL_new.2 hlam.fL_c hlam.fL_f]; exact hlam.frame
  have hiLW : W'.heap[iL]! = ⟨mkKind K_CODE C_LAMBDA l, UInt64.ofNat fs.length,
      if r.isSome then 1 else 0, ref c, 0⟩ := by
    rw [hun iL hlam.iL_new.2 hlam.iL_c hlam.iL_f]; exact hlam.node
  have hfL61 : fL < 2 ^ 61 := by
    have := hlam.fL_new.2.2.1; have := hx.inv.top_lt; omega
  have hiL61 : iL < 2 ^ 61 := by have := hlam.iL24; omega
  obtain ⟨L', hst⟩ := expandReturn_lam hk hfL61 hfLW (subOf_frame _ _)
  have hstep := (step_EXPANDED names src hmode).trans hst
  refine ⟨1, _, ReachOff.one hx.live (by rw [hmode]; decide)
    ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩, ?_⟩
  rw [hstep]
  have X' : XExt m { W' with loc := L' } := XExt.loc hx L'
  obtain ⟨-, b2, b3⟩ := body_of_list (kw "lambda") b a
  cases p with
  | false =>
    have hc : (W'.val == LISTIMPROPER) = true := by rw [hv]; rfl
    simp only [hc, ↓reduceIte]
    rw [expand_body hl (b2 es hres)]
    refine error_end
      (XEnd.error hs.t0_pos hs.noSyms X' _ _ (by decide) ⟨rfl, kwCode_lambda.symm⟩ ?_)
    show room m ≤ room W' + _
    unfold expCost; simp only [datumCost]; omega
  | true =>
    have hc : (W'.val == LISTIMPROPER) = false := by rw [hv]; decide
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cs, last, hbody, hes⟩ := b3 es hres
    rw [lambdaDone_eq (M := { W' with loc := L' }) hk hfL61 hiL61 hfLW
      (show (W'.heap[iL]!).a = _ by rw [hiLW]) (show (W'.heap[iL]!).b = _ by rw [hiLW])]
    have htot : (if (if r.isSome then (1 : UInt64) else 0) == 1 then UInt64.ofNat fs.length + 1
        else UInt64.ofNat fs.length) = UInt64.ofNat (fs.length + r.toList.length) := by
      rw [← total_eq fs r hT24]; cases r <;> rfl
    rw [htot]
    dsimp only
    have hTn : (UInt64.ofNat (fs.length + r.toList.length)).toNat = fs.length + r.toList.length :=
      toNat_ofNat (by omega)
    obtain ⟨d1, d2⟩ := dupIdx_spec (hs.syms.ext hx) (le_trans hs.tc_le hx.top)
      (hF.ext hx hs.tc_le) hl hT24
    by_cases hlt : dupIdx W'.heap wF (UInt64.ofNat fs.length)
        (UInt64.ofNat (fs.length + r.toList.length)) < UInt64.ofNat (fs.length + r.toList.length)
    · rw [ite_eq_left hlt]
      obtain ⟨v, hv1, hv2⟩ := d1 (by rwa [UInt64.lt_iff_toNat_lt, hTn] at hlt)
      rw [expand_dup hl hbody hv1]
      refine error_end (XEnd.error hs.t0_pos hs.noSyms X' _ _ (by decide) ⟨rfl, hv2⟩ ?_)
      show room m ≤ room W' + _
      unfold expCost; simp only [datumCost]; omega
    · rw [ite_eq_right hlt]
      rw [expand_ok hl hbody (d2 (by rw [UInt64.lt_iff_toNat_lt, hTn] at hlt; omega))]
      have hU : Used W'.heap W'.top.toNat iL := used_of hlam.iL_new.2 htop (by rw [hiLW, hlam.node])
      refine ⟨XEnd.ok hs.t0_pos hs.noSyms (X'.upd _ _ _ _ _ _) rfl rfl ?_ ?_, ?_⟩
      · show room m ≤ room W' + _
        unfold expCost; simp only [datumCost]; omega
      · refine .lam ⟨rfl, hlam.iL_new.2.1, ⟨hlam.iL_new.1, hU⟩, hlam.iL24, l, by
          show (W'.heap[iL]!).kind = _; rw [hiLW]⟩ (by show (W'.heap[iL]!).a = _; rw [hiLW]; simp)
          (by simp; omega) (by show (W'.heap[iL]!).b = _; rw [hiLW]; cases r <;> rfl) ?_
        show ChainRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc) _ (W'.heap[iL]!).c _
        rw [hiLW, ← map_id_append, ← hes]
        exact hch
      · intro e he _
        cases he
        show LitsIn W'.heap (ref iL) _ _
        unfold LitsIn
        rw [codeFoot_lam_ref _ hiL61, hiLW]
        dsimp only
        rw [← hes]
        exact ⟨hnd, hsub⟩

end XLam

/-- The expansion of `lambda` (§4.1.4) meets the reference's: the formals' parse, the body in the
scope that binds the formals, and the check for a variable bound twice, in the reference's
order. -/
theorem formSpec_lambda : FormSpec (kw "lambda") := by
  intro N R IH hN names src t0 tc m σ res hmode hs hres
  rw [modeResult_expand hmode] at hres
  obtain rfl := Option.some.inj hres
  have hng : NoGc m := ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩
  have hr1 := ReachOff.one (names := names) (src := src) hs.live (by rw [hmode]; decide) hng
  rcases XLam.lam_one names src hs hmode with hend |
    ⟨F, a, b, fs, r, wF, wb, iL, fL, c, f, l, rfl, hl, hF, hw, hlam, hroom, hsubL⟩
  · exact ⟨1, _, hr1, hend⟩
  obtain ⟨hfs, hTc⟩ := XLam.lf_length hl
  have hlen := hs.len
  have hr1' : r.toList.length ≤ 1 := by cases r <;> simp
  obtain ⟨n2, W', hr2, hwe⟩ := list_walk IH hs b a _ f c (ref fL) wb _
    (by rw [← hN]; simp only [datumSize]; omega)
    (by
      have := XLam.spine_lt F
      simp only [datumSize, List.length_append, List.length_map] at hlen ⊢
      omega) hw
  rcases hwe.out with ⟨hst, hlt⟩ |
      ⟨es, p, hres, hx', hm', hk', hv', htop', hroom', hun', hch', hnd', hsub'⟩ |
      ⟨err, hres, hroomE, hag, hfix, -, hsyn⟩
  · refine ⟨1 + n2, W', hr1.trans hr2, ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
      Or.inl ⟨hst, ?_⟩⟩, fun _ _ h0 => absurd (hst.symm.trans h0) (by decide)⟩
    unfold expCost; simp only [datumCost]; omega
  · obtain ⟨n3, m', hr3, hend⟩ :=
      XLam.lam_two names src hs hl hF hlam hroom hres hx' hm' hk' hv' htop' hroom' hun' hch' hnd'
        fun j hj => hsubL.subset (hsub' j hj)
    exact ⟨1 + n2 + n3, m', (hr1.trans hr2).trans hr3, hend⟩
  · have he : Demos.Scheme.Semantics.expand (.pair (.sym (kw "lambda")) (.pair F (.pair a b))) =
        .error err := XLam.expand_body hl ((XLam.body_of_list _ b a).1 err hres)
    refine ⟨1 + n2, W', hr1.trans hr2, ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
      Or.inr (Or.inr ⟨err, he, ?_, hag, hfix, hsyn⟩)⟩, fun _ h => ?_⟩
    · unfold expCost; simp only [datumCost]; omega
    · rw [he] at h
      cases h

end Demos.Scheme.Refinement
