module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The forms `and`, `or`, and `cond` of part R2, and the modes `EXP_AND`, `EXP_OR`, and
`EXP_COND` that continue them, against the reference's `expandAnd`, `expandOr`, and `expandCond`.
The first step of a form enters the mode of its keyword with the rest of the form (`form_mode`).
A test before further operands of `and` or `or`, and the test of a `cond` clause without a
sequence, is expanded under a frame `X_OR`; the frame's first return continues with the rest in the
mode of its flag, and its second return builds the code of the rule of `and` or `or` (`or_run`).
The last clause `(else . sequence)` walks its sequence under a frame `X_BEGIN` (`else_run`).  A
clause `(test . sequence)` allocates the three cells and the node of an `if`, expands the test
under a frame `X_CONDIF`, walks the sequence, and expands the remaining clauses in mode `EXP_COND`
(`condIf_run`).  Later steps rewrite the frame and the cells, so the code of each part moves to the
last machine through the slots that the steps keep (`Keeps`, `Moves`).  The walk of the sequence
starts from the machine with the node that holds the sequence cleared (`blank`), so that the nodes
of the walk's code, those allocated since its start, exclude the frame and the cells.  The literals
of each rule's code are those of its parts, which lie in disjoint parts of the datum's
representation (`Within`), and the moves of the parts' code keep their footprints
(`Moves.foot`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw expand expandOr expandAnd expandCond expandBody isKeyword)

namespace XCond

open scoped List

/-! ## The reference -/

theorem kwCode_and : kwCode (kw "and") = KW_AND := by decide +kernel
theorem kwCode_or : kwCode (kw "or") = KW_OR := by decide +kernel
theorem kwCode_cond : kwCode (kw "cond") = KW_COND := by decide +kernel
theorem kwCode_else : kwCode (kw "else") = KW_ELSE := by decide +kernel
theorem kwCode_arrow : kwCode (kw "=>") = KW_ARROW := by decide +kernel

theorem isKeyword_and : isKeyword (kw "and") = true := by decide +kernel
theorem isKeyword_or : isKeyword (kw "or") = true := by decide +kernel
theorem isKeyword_cond : isKeyword (kw "cond") = true := by decide +kernel

theorem kw_ne : (kw "and" == kw "quote") = false ∧ (kw "and" == kw "lambda") = false ∧
    (kw "and" == kw "if") = false ∧ (kw "and" == kw "set!") = false ∧
    (kw "and" == kw "begin") = false ∧ (kw "and" == kw "let") = false ∧
    (kw "and" == kw "letrec") = false ∧
    (kw "or" == kw "quote") = false ∧ (kw "or" == kw "lambda") = false ∧
    (kw "or" == kw "if") = false ∧ (kw "or" == kw "set!") = false ∧
    (kw "or" == kw "begin") = false ∧ (kw "or" == kw "let") = false ∧
    (kw "or" == kw "letrec") = false ∧ (kw "or" == kw "and") = false ∧
    (kw "cond" == kw "quote") = false ∧ (kw "cond" == kw "lambda") = false ∧
    (kw "cond" == kw "if") = false ∧ (kw "cond" == kw "set!") = false ∧
    (kw "cond" == kw "begin") = false ∧ (kw "cond" == kw "let") = false ∧
    (kw "cond" == kw "letrec") = false ∧ (kw "cond" == kw "and") = false ∧
    (kw "cond" == kw "or") = false := by decide +kernel

theorem expand_and (rest : Datum) : expand (.pair (.sym (kw "and")) rest) = expandAnd rest := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := kw_ne
  rw [expand.eq_def]
  simp only [isKeyword_and, h1, h2, h3, h4, h5, h6, h7, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]

theorem expand_or (rest : Datum) : expand (.pair (.sym (kw "or")) rest) = expandOr rest := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := kw_ne
  rw [expand.eq_def]
  simp only [isKeyword_or, h1, h2, h3, h4, h5, h6, h7, h8, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]

theorem expand_cond (rest : Datum) : expand (.pair (.sym (kw "cond")) rest) =
    match rest with
    | .pair _ _ => expandCond rest
    | _ => .error (.badForm (kw "cond")) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := kw_ne
  rw [expand.eq_def]
  simp only [isKeyword_cond, h1, h2, h3, h4, h5, h6, h7, h8, h9, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]
  cases rest <;> rfl

/-- A keyword code names one keyword. -/
theorem kwCode_some {s : Sym} (h : kwCode s ≠ 0) :
    ∃ i, ∃ hi : i < Demos.Scheme.Semantics.keywords.length,
      Demos.Scheme.Semantics.keywords[i] = s ∧ kwCode s = UInt64.ofNat (i + 1) := by
  unfold kwCode at h ⊢
  cases hf : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
  | none => rw [hf] at h; exact absurd rfl h
  | some i =>
    obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    exact ⟨i, hi, by simpa using hp, rfl⟩

theorem keywords_else : ∀ h : 8 < Demos.Scheme.Semantics.keywords.length,
    Demos.Scheme.Semantics.keywords[8] = kw "else" := by decide +kernel

theorem keywords_arrow : ∀ h : 0 < Demos.Scheme.Semantics.keywords.length,
    Demos.Scheme.Semantics.keywords[0] = kw "=>" := by decide +kernel

theorem kwCode_eq_else {s : Sym} (h : kwCode s = KW_ELSE) : s = kw "else" := by
  obtain ⟨i, hi, hs, hc⟩ := kwCode_some (by rw [h]; decide)
  have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide +kernel
  have : i = 8 := by
    rw [h] at hc
    have := congrArg UInt64.toNat hc
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
    exact (by simp [KW_ELSE] at this; omega)
  subst this
  rw [← hs]; exact keywords_else hi

theorem kwCode_eq_arrow {s : Sym} (h : kwCode s = KW_ARROW) : s = kw "=>" := by
  obtain ⟨i, hi, hs, hc⟩ := kwCode_some (by rw [h]; decide)
  have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide +kernel
  have : i = 0 := by
    rw [h] at hc
    have := congrArg UInt64.toNat hc
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
    exact (by simp [KW_ARROW] at this; omega)
  subst this
  rw [← hs]; exact keywords_arrow hi

/-! ## Words of data -/

theorem pair_words {h : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) :
    DatumRep h t (fa h w) a ∧ DatumRep h t (fb h w) d ∧ isPair h w = true := by
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv
  refine ⟨?_, ?_, by rw [isPair_datum hd]; rfl⟩
  · rw [ho.1, fa_at _ ho.lt]; exact ha
  · rw [ho.1, fb_at _ ho.lt]; exact hb

/-- The keyword code that `keywordOf` reads from the word of a datum. -/
def datumKw : Datum → UInt64
  | .sym s => kwCode s
  | _ => 0

theorem keywordOf_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : keywordOf h w = datumKw d := by
  cases d with
  | sym s => exact hd.sym_inv.keywordOf
  | _ =>
    unfold keywordOf
    rw [isKind_datum hd]
    simp [datumKind, datumKw, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

theorem isPair_not {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hp : ∀ a b, d ≠ .pair a b) : isPair h w = false := by
  rw [isPair_datum hd]
  cases d <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]

theorem nil_true {h : Array Slot} {t : Nat} {w : UInt64} (hd : DatumRep h t w .nil) :
    (w == NILV) = true := by
  rw [beq_iff_eq]; exact hd.eq_nil.mpr rfl

theorem nil_false {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hn : d ≠ .nil) : (w == NILV) = false := by
  rw [beq_eq_false_iff_ne]; exact fun e => hn (hd.eq_nil.mp e)

/-! ## Steps -/

theorem step_EXP_OR (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXP_OR) : step names src m = expandOrAnd m F_OR := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR]

theorem step_EXP_AND (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXP_AND) : step names src m = expandOrAnd m F_AND := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND]

theorem step_EXP_COND (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXP_COND) : step names src m = expandCondStep m := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND]

/-- The mode of the second operand of a frame `X_OR` with the flag `flag`. -/
def flagMode (flag : UInt64) : UInt64 :=
  if flag == F_AND then EXP_AND else if flag == F_COND then EXP_COND else EXP_OR

/-- The reference function of the mode `flagMode flag`. -/
def flagRes (flag : UInt64) (d : Datum) : Except SyntaxError Expr :=
  if flag == F_AND then expandAnd d else if flag == F_COND then expandCond d else expandOr d

/-- The machine's code of the rule of `and` for the flag `F_AND`, and of `or` otherwise. -/
def coreM (flag : UInt64) (M : Machine) (a b : UInt64) : Machine :=
  if flag == F_AND then Machine.andCore M a b else Machine.orCore M a b

/-- The reference's expression of the rule of `and` for the flag `F_AND`, and of `or`
otherwise. -/
def coreE (flag : UInt64) (x y : Expr) : Expr :=
  if flag == F_AND then Semantics.andCore x y else Semantics.orCore x y

/-- The result of a test and the rest of a form of `or`, `and`, or `cond`, with the first
error. -/
def pairRes (flag : UInt64) (rt rm : Except SyntaxError Expr) : Except SyntaxError Expr :=
  match rt, rm with
  | .ok x, .ok y => .ok (coreE flag x y)
  | .error e, _ => .error e
  | _, .error e => .error e

theorem modeResult_flag (flag n : UInt64) (d : Datum) :
    modeResult (flagMode flag) n d = some (flagRes flag d) := by
  unfold modeResult flagMode flagRes
  by_cases h1 : (flag == F_AND) = true <;> by_cases h2 : (flag == F_COND) = true <;>
    simp [h1, h2, EXPAND, EXP_OR, EXP_AND, EXP_COND]

theorem modeResult_cond {m : Machine} (hm : m.mode = EXP_COND) (d : Datum) :
    modeResult m.mode m.nargs d = some (expandCond d) := by
  unfold modeResult; rw [hm]; rfl

theorem expandForm_and (M : Machine) (w : UInt64) :
    expandForm M KW_AND w = { M with x := fb M.heap w, mode := EXP_AND } := by
  unfold expandForm
  simp (config := { decide := true }) only [↓reduceIte]

theorem expandForm_or (M : Machine) (w : UInt64) :
    expandForm M KW_OR w = { M with x := fb M.heap w, mode := EXP_OR } := by
  unfold expandForm
  simp (config := { decide := true }) only [↓reduceIte]

theorem expandForm_cond (M : Machine) (w : UInt64) :
    expandForm M KW_COND w = if isPair M.heap (fb M.heap w) then
      { M with x := fb M.heap w, mode := EXP_COND } else syntaxError M M_BADFORM KW_COND := by
  unfold expandForm
  simp (config := { decide := true }) only [↓reduceIte]

/-- The first step of a special form: `expandStep` sets `loc` and calls `expandForm`. -/
theorem expandStep_form {m : Machine} {t : Nat} {s : Sym} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym s) rest)) (hk : isKeyword s = true) :
    ∃ l, expandStep m = expandForm { m with loc := l } (kwCode s) m.x := by
  obtain ⟨ha, -, hp⟩ := pair_words hd
  have hks : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hkf : isKind m.heap (fa m.heap m.x) K_SYMBOL = true := by rw [isKind_datum ha]; rfl
  have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hk]
  have hkw := ha.sym_inv.keywordOf
  unfold expandStep
  by_cases hl : (countOf (slotAt m.heap m.x).kind != 0) = true
  · refine ⟨countOf (slotAt m.heap m.x).kind, ?_⟩
    simp only [hp, ↓reduceIte, hl, hks, hkf, hkw, hne, Bool.false_eq_true]
  · refine ⟨m.loc, ?_⟩
    simp only [hp, ↓reduceIte, hl, hks, hkf, hkw, hne, Bool.false_eq_true]

/-! ## Machines that change registers only -/

theorem xext_loc {m M : Machine} (hx : XExt m M) (l : UInt64) : XExt m { M with loc := l } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

/-- The start of an expansion from a machine that differs from the start `m` in registers only. -/
theorem xstart_regs {t0 tc : Nat} {m : Machine} {d d' : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (x mode loc : UInt64) (hd : DatumRep m.heap tc x d')
    (hq : mode ≠ EXP_QQ) (hlen : σ.length + datumSize d' < 2 ^ 24)
    (htr : footList m.heap x d' <+ footList m.heap m.x d) :
    XStart t0 tc { m with x := x, mode := mode, loc := loc } d' σ :=
  ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, hs.live, hs.t0_pos, hs.t0_le, hs.tc_le, hs.noSyms,
    hs.syms, .dat hd, fun _ => hd, hs.scope, hlen, fun h => absurd h hq, htr.nodup hs.tree, hs.k⟩

/-- An end from a machine that differs from the start `m` in registers only is an end from `m`. -/
theorem xend_pre {t0 tc : Nat} {m M' : Machine} {σ : List Var} {c cost : Nat}
    {r : Except SyntaxError Expr} (x mode loc : UInt64) (hc : c ≤ cost)
    (he : XEnd t0 tc { m with x := x, mode := mode, loc := loc } M' σ c r) :
    XEnd t0 tc m M' σ cost r := by
  obtain ⟨hinv, hregs, htop, hns, hpl, hout⟩ := he
  have hr : room { m with x := x, mode := mode, loc := loc } = room m := rfl
  refine ⟨hinv, ExpRegs.trans (show ExpRegs m { m with x := x, mode := mode, loc := loc } from rfl)
    hregs, htop, hns, hpl, ?_⟩
  rcases hout with ⟨h1, h2⟩ | ⟨e, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨err, h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr (Or.inl ⟨e, h1, h2, h3, h4, by omega, h6, h7, h8⟩)
  · exact Or.inr (Or.inr ⟨err, h1, by omega, h3, h4⟩)

/-! ## Allocations -/

/-- The word of code from the start `m` in `M` refers to a slot in use. -/
theorem code_anchored {tc : Nat} {m M : Machine} {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w e) :
    Anchored M.heap M.top.toNat w :=
  hc.anchored fun _ hi => hi.2

/-- The word of a chain of code from the start `m` in `M` refers to a slot in use or to none. -/
theorem chain_anchored {tc : Nat} {m M : Machine} {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w es) :
    Anchored M.heap M.top.toNat w :=
  hc.anchored fun _ hi => hi.2

/-- `M'` is `M` with a new code node of subkind `sub` and fields `a`, `b`, and `c` at the slot of
the next allocation, and both extend the start `m`. -/
structure NodeStep (m M M' : Machine) (sub a b c : UInt64) : Prop where
  ext : XExt m M'
  ext1 : XExt M M'
  val : M'.val = ref (Fresh M 0)
  slot : M'.heap[Fresh M 0]! = ⟨codeKind sub, a, b, c, 0⟩
  other : ∀ i, i ≠ Fresh M 0 → M'.heap[i]! = M.heap[i]!
  new : NewIn m M' (Fresh M 0)
  fresh : ¬ Used M.heap M.top.toNat (Fresh M 0)
  room : room M' + 1 = room M
  k : M'.k = M.k
  env : M'.env = M.env
  pos : 1 ≤ Fresh M 0
  lt : Fresh M 0 < 2 ^ 24

theorem node_step {m M M' : Machine} (hx : XExt m M) (h : 0 < room M) {sub a b c : UInt64}
    (hsub : sub < 65536) (e : node M sub a b c = M')
    (hf : FixedSlot M.heap M.top.toNat ⟨codeKind sub, a, b, c, 0⟩) : NodeStep m M M' sub a b c := by
  subst e
  have hM := hx.inv
  have X1 : XExt M (node M sub a b c) :=
    (XExt.refl hM hx.live).alloc h (NewKind.code sub hsub) a b c 0 hf
  have hN : node M sub a b c =
      { M with heap := M.heap.set! (Fresh M 0) ⟨codeKind sub, a, b, c, 0⟩, val := ref (Fresh M 0),
               top := allocTop M, free := allocFree M, nfree := allocNfree M } :=
    allocSlot_ok hM h _ _ _ _ _
  have hg := allocSlot_get hM h (codeKind sub) a b c 0
  refine ⟨hx.trans X1, X1, allocSlot_val hM h _ _ _ _ _, ?_, fun i hi => ?_, ?_,
    fresh_not_used hM 0, ?_, by rw [hN], by rw [hN], fresh_pos hM 0, ?_⟩
  · show (allocSlot M _ _ _ _ _).heap[Fresh M 0]! = _
    rw [hg, ite_eq_left rfl]
  · show (allocSlot M _ _ _ _ _).heap[i]! = _
    rw [hg, ite_eq_right hi]
  · refine ⟨fun hu => fresh_not_used hM 0 (hx.used hu), ?_⟩
    exact (allocSlot_used hM h (by rw [kindByte_codeKind sub hsub]; decide) a b c 0 _).mpr
      (Or.inr rfl)
  · have := allocSlot_room hM h (codeKind sub) a b c 0
    show room (allocSlot M _ _ _ _ _) + 1 = _
    omega
  · have := fresh_lt_cap hM h; have := hM.cap_le; omega

theorem NodeStep.aval {m M M' : Machine} {sub a b c : UInt64} (ns : NodeStep m M M' sub a b c) :
    Anchored M'.heap M'.top.toNat M'.val := by
  rw [ns.val]; exact anchored_used ns.ext.inv ns.new.2

theorem NodeStep.at {m M M' : Machine} {sub a b c : UInt64} (ns : NodeStep m M M' sub a b c) :
    CodeAt M'.heap (NewIn m M') M'.val (Fresh M 0) sub :=
  ⟨ns.val, ns.pos, ns.new, ns.lt, 0, by rw [ns.slot]; rfl⟩

theorem NodeStep.foot_app {m M M' : Machine} {sub a b c : UInt64} (ns : NodeStep m M M' sub a b c)
    (f : Expr) (args : List Expr) :
    codeFoot M'.heap M'.val (.app f args) = codeFoot M'.heap a f ++ chainFoot M'.heap b args := by
  rw [ns.val, codeFoot_app_ref _ (by have := ns.lt; omega), ns.slot]

theorem NodeStep.foot_lam {m M M' : Machine} {sub a b c : UInt64} (ns : NodeStep m M M' sub a b c)
    (fs : List Var) (r : Option Var) (body : List Expr) (last : Expr) :
    codeFoot M'.heap M'.val (.lam fs r body last) = chainFoot M'.heap c (body ++ [last]) := by
  rw [ns.val, codeFoot_lam_ref _ (by have := ns.lt; omega), ns.slot]

theorem NodeStep.foot_chain {m M M' : Machine} {sub a b c : UInt64}
    (ns : NodeStep m M M' sub a b c) (e : Expr) (es : List Expr) :
    chainFoot M'.heap M'.val (e :: es) = codeFoot M'.heap a e ++ chainFoot M'.heap b es := by
  rw [ns.val, chainFoot_cons_ref _ (by have := ns.lt; omega), ns.slot]

/-- `M'` is `M` with a new frame of subkind `sub` at the slot of the next allocation on top of the
frame chain `M.k`, and both extend the start `m`. -/
structure PushStep (m M M' : Machine) (sub n b c d : UInt64) : Prop where
  ext : XExt m M'
  ext1 : XExt M M'
  k : M'.k = ref (Fresh M 0)
  slot : M'.heap[Fresh M 0]! = ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩
  other : ∀ i, i ≠ Fresh M 0 → M'.heap[i]! = M.heap[i]!
  new : NewIn m M' (Fresh M 0)
  fresh : ¬ Used M.heap M.top.toNat (Fresh M 0)
  room : room M' + 1 = room M
  env : M'.env = M.env
  pos : 1 ≤ Fresh M 0
  lt : Fresh M 0 < 2 ^ 24

theorem push_step {m M M' : Machine} (hx : XExt m M) (h : 0 < room M) {sub n b c d : UInt64}
    (hsub : sub < 65536) (e : pushFrameN M sub n b c d = M')
    (hf : FixedSlot M.heap M.top.toNat ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩) :
    PushStep m M M' sub n b c d := by
  subst e
  have hM := hx.inv
  have X1 : XExt M (allocSlot M (mkKind K_FRAME sub n) M.k b c d) :=
    (XExt.refl hM hx.live).alloc h (NewKind.frame sub n hsub) M.k b c d hf
  have X1' : XExt M (pushFrameN M sub n b c d) := X1.upd _ _ _ _ _ _
  have hN := pushFrameN_ok hM h sub n b c d
  have hg := allocSlot_get hM h (mkKind K_FRAME sub n) M.k b c d
  refine ⟨hx.trans X1', X1', by rw [hN], ?_, fun i hi => ?_, ?_, fresh_not_used hM 0, ?_,
    by rw [hN], fresh_pos hM 0, ?_⟩
  · show (allocSlot M _ _ _ _ _).heap[Fresh M 0]! = _
    rw [hg, ite_eq_left rfl]
  · show (allocSlot M _ _ _ _ _).heap[i]! = _
    rw [hg, ite_eq_right hi]
  · refine ⟨fun hu => fresh_not_used hM 0 (hx.used hu), ?_⟩
    exact (allocSlot_used hM h (by rw [kindByte_frame sub n hsub]; decide) M.k b c d _).mpr
      (Or.inr rfl)
  · have := allocSlot_room hM h (mkKind K_FRAME sub n) M.k b c d
    show room (allocSlot M _ _ _ _ _) + 1 = _
    omega
  · have := fresh_lt_cap hM h; have := hM.cap_le; omega

/-- `n` allocations from `M` led to `M'`: all of them succeeded, or one failed. -/
def AllocsTo (t0 : Nat) (m M M' : Machine) (n : Nat) : Prop :=
  (XExtK m M' ∧ room M' + n = room M) ∨ (room M < n ∧ Spent t0 m M')

theorem AllocsTo.refl {t0 : Nat} {m M : Machine} (hx : XExt m M) : AllocsTo t0 m M M 0 :=
  Or.inl ⟨hx.weak, rfl⟩

theorem AllocsTo.node {t0 : Nat} {m M M' : Machine} {n : Nat} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : AllocsTo t0 m M M' n) (sub a b c : UInt64) (hsub : sub < 65536) :
    AllocsTo t0 m M (node M' sub a b c) (n + 1) := by
  rcases h with ⟨hx, hr⟩ | ⟨hr, hs⟩
  · by_cases h0 : 0 < room M'
    · refine Or.inl ⟨hx.alloc h0 (NewKind.code sub hsub) a b c 0, ?_⟩
      have := allocSlot_room hx.inv h0 (codeKind sub) a b c 0
      show room (allocSlot M' _ _ _ _ _) + _ = _
      omega
    · exact Or.inr ⟨by omega, Spent.of_fullK hx ht0 hns (by omega) _ _ _ _ _⟩
  · exact Or.inr ⟨by omega, hs.node _ _ _ _⟩

theorem AllocsTo.spent {t0 : Nat} {m M M' : Machine} {n : Nat} (h : AllocsTo t0 m M M' n)
    (hr : room M < n) : Spent t0 m M' := by
  rcases h with ⟨_, h'⟩ | ⟨_, hs⟩
  · omega
  · exact hs

/-! ## Code across later steps -/

/-- Code of the expansion from the start `m` in the machine `M`. -/
abbrev XCode (tc : Nat) (m M : Machine) (σ : List Var) (w : UInt64) (e : Expr) : Prop :=
  CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w e

/-- A chain of code of the expansion from the start `m` in the machine `M`. -/
abbrev XChain (tc : Nat) (m M : Machine) (σ : List Var) (w : UInt64) (es : List Expr) : Prop :=
  ChainRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ w es

/-- The conditions under which code in `M1` with the nodes `N` is code from the start `m` in a
later machine `M'`: `M'` keeps every slot of `M1` in use but the slots `S`, which are code nodes or
frames other than scope entries and hold no node of `N`. -/
structure Moves (m M1 M' : Machine) (T : Nat) (N S : Nat → Prop) : Prop where
  ext1 : XExt m M1
  ext' : XExt m M'
  top : M1.top.toNat ≤ M'.top.toNat
  sym : T ≤ M1.top.toNat
  nodes : ∀ i, N i → NewIn m M1 i ∧ ¬ S i
  kinds : ∀ i, S i → Used M1.heap M1.top.toNat i → kindByte (M1.heap[i]!).kind = K_CODE ∨
    (kindByte (M1.heap[i]!).kind = K_FRAME ∧ (M1.heap[i]!).kind ≠ mkKind K_FRAME X_SCOPE 0)
  agree : ∀ i, Used M1.heap M1.top.toNat i → ¬ S i → M'.heap[i]! = M1.heap[i]!

theorem Moves.parts {tc T : Nat} {m M1 M' : Machine} {N S : Nat → Prop}
    (hv : Moves m M1 M' T N S) (htc : tc ≤ m.top.toNat) :
    (∀ i, N i → NewIn m M' i) ∧ CodeSame M1.heap M'.heap N ∧
      (∀ w s, SymObj M1.heap T w s → SymObj M'.heap m.top.toNat w s) ∧
      DataSame M1.heap M'.heap tc := by
  have hag : ∀ i, N i → M'.heap[i]! = M1.heap[i]! := fun i hi =>
    hv.agree i (hv.nodes i hi).1.2 (hv.nodes i hi).2
  refine ⟨fun i hi => ?_, fun i _ hi _ => hag i hi, fun w s hs => ?_, fun i hi hk => ?_⟩
  · obtain ⟨⟨hn, h1, h2, h3⟩, _⟩ := hv.nodes i hi
    exact ⟨hn, h1, by have := hv.top; omega, by rw [hag i hi]; exact h3⟩
  · exact ((hs.keep (Keep.refl (fun _ => none) _ _) hv.sym).back hv.ext1).ext hv.ext' le_rfl
  · have hU : Used M1.heap M1.top.toNat i := hi.mono (by have := hv.ext1.top; omega)
    refine hv.agree i hU fun hS => ?_
    rcases hv.kinds i hS hU with h | ⟨h1, h2⟩
    · rcases hk with ⟨hk, -⟩ | hk
      · exact hk h
      · rw [hk] at h; exact absurd h (by decide)
    · rcases hk with ⟨-, hk⟩ | hk
      · exact hk h1
      · exact h2 hk

theorem Moves.code {tc T : Nat} {m M1 M' : Machine} {N S : Nat → Prop}
    (hv : Moves m M1 M' T N S) (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M1.heap T N (ExpConst M1.heap tc) σ w e) : XCode tc m M' σ w e := by
  obtain ⟨h1, h2, h3, h4⟩ := hv.parts htc
  exact hc.move h1 h2 h3 h4

theorem Moves.chain {tc T : Nat} {m M1 M' : Machine} {N S : Nat → Prop}
    (hv : Moves m M1 M' T N S) (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64}
    {es : List Expr} (hc : ChainRep M1.heap T N (ExpConst M1.heap tc) σ w es) :
    XChain tc m M' σ w es := by
  obtain ⟨h1, h2, h3, h4⟩ := hv.parts htc
  exact hc.move h1 h2 h3 h4

/-- The conditions of `Moves` for an extension `M'` of `M`, which keeps every slot. -/
theorem Moves.ext {m M M' : Machine} (hx : XExt m M) (h1 : XExt M M') :
    Moves m M M' m.top.toNat (NewIn m M) (fun _ => False) :=
  ⟨hx, hx.trans h1, h1.top, hx.top, fun _ hi => ⟨hi, id⟩, fun _ h => absurd h id,
    fun i hi _ => h1.agree i hi⟩

theorem xcode_up {tc : Nat} {m M M' : Machine} (hx : XExt m M) (h1 : XExt M M')
    (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {e : Expr} (hc : XCode tc m M σ w e) :
    XCode tc m M' σ w e := (Moves.ext hx h1).code htc hc

theorem xchain_up {tc : Nat} {m M M' : Machine} (hx : XExt m M) (h1 : XExt M M')
    (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : XChain tc m M σ w es) : XChain tc m M' σ w es := (Moves.ext hx h1).chain htc hc

/-! ## The literals of the code -/

/-- The list `l` has no repeats and lies in `L`.  `LitsIn h w e (FootIn h0 w0 d)` is
`Within (codeFoot h w e) (footList h0 w0 d)`. -/
def Within (l L : List Nat) : Prop := l.Nodup ∧ ∀ j ∈ l, j ∈ L

theorem Within.nil (L : List Nat) : Within [] L := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Within.mono {l L L' : List Nat} (h : Within l L) (hs : ∀ j ∈ L, j ∈ L') : Within l L' :=
  ⟨h.1, fun j hj => hs j (h.2 j hj)⟩

theorem Within.append {A B P Q : List Nat} (hA : Within A P) (hB : Within B Q)
    (hPQ : (P ++ Q).Nodup) : Within (A ++ B) (P ++ Q) := by
  refine ⟨nodup_append_of_parts hA.1 hB.1 hA.2 hB.2 hPQ, fun j hj => ?_⟩
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append_left _ (hA.2 j h)
  · exact List.mem_append_right _ (hB.2 j h)

theorem LitsIn.within {h h0 : Array Slot} {w w0 : UInt64} {e : Expr} {d : Datum}
    (hl : LitsIn h w e (FootIn h0 w0 d)) : Within (codeFoot h w e) (footList h0 w0 d) := hl

theorem Within.litsIn {h h0 : Array Slot} {w w0 : UInt64} {e : Expr} {d : Datum}
    (hl : Within (codeFoot h w e) (footList h0 w0 d)) : LitsIn h w e (FootIn h0 w0 d) := hl

/-- After a failed allocation the status is not 0, so every clause for the status 0 holds. -/
theorem Spent.lits {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) {P : Prop} (h0 : M.status = 0) :
    P := absurd (hs.status.symm.trans h0) (by decide)

/-- The outcome *out of space* as an end of the expansion, with any clause on its code. -/
theorem Spent.xendL {t0 tc cost : Nat} {m M : Machine} {σ : List Var}
    {r : Except SyntaxError Expr} {P : Expr → Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ ∀ e, r = .ok e → M.status = 0 → P e :=
  ⟨hs.xend hroom, fun _ _ h0 => Spent.lits hs h0⟩

theorem Moves.foot {tc T : Nat} {m M1 M' : Machine} {N S : Nat → Prop}
    (hv : Moves m M1 M' T N S) (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep M1.heap T N (ExpConst M1.heap tc) σ w e) :
    codeFoot M'.heap w e = codeFoot M1.heap w e := by
  obtain ⟨-, h2, -, h4⟩ := hv.parts htc
  exact hc.codeFoot_same h2 h4

theorem Moves.chainFoot {tc T : Nat} {m M1 M' : Machine} {N S : Nat → Prop}
    (hv : Moves m M1 M' T N S) (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64}
    {es : List Expr} (hc : ChainRep M1.heap T N (ExpConst M1.heap tc) σ w es) :
    chainFoot M'.heap w es = chainFoot M1.heap w es := by
  obtain ⟨-, h2, -, h4⟩ := hv.parts htc
  exact hc.chainFoot_same h2 h4

theorem xfoot_up {tc : Nat} {m M M' : Machine} (hx : XExt m M) (h1 : XExt M M')
    (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {e : Expr} (hc : XCode tc m M σ w e) :
    codeFoot M'.heap w e = codeFoot M.heap w e := (Moves.ext hx h1).foot htc hc

theorem xchainFoot_up {tc : Nat} {m M M' : Machine} (hx : XExt m M) (h1 : XExt M M')
    (htc : tc ≤ m.top.toNat) {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : XChain tc m M σ w es) : chainFoot M'.heap w es = chainFoot M.heap w es :=
  (Moves.ext hx h1).chainFoot htc hc

/-- The code `(if x x (thunk))` and `(if x (thunk) x)` of the rules of `or` and `and` has no
literals. -/
theorem codeFoot_orBody (h : Array Slot) (w : UInt64) :
    codeFoot h w (.ite (Semantics.tempVar 0) (Semantics.tempVar 0)
      (.app (Semantics.tempVar 1) [])) = [] := by
  simp only [codeFoot_ite, chainFoot_cons, chainFoot_nil, Semantics.tempVar, codeFoot_var,
    codeFoot_app, List.append_nil]

theorem codeFoot_andBody (h : Array Slot) (w : UInt64) :
    codeFoot h w (.ite (Semantics.tempVar 0) (.app (Semantics.tempVar 1) [])
      (Semantics.tempVar 0)) = [] := by
  simp only [codeFoot_ite, chainFoot_cons, chainFoot_nil, Semantics.tempVar, codeFoot_var,
    codeFoot_app, List.append_nil]


/-! ## The codes of the rules -/

/-- The scope of the body of the rules of `or` and `and`: the temporaries 0 and 1. -/
abbrev tscope (σ : List Var) : List Var := [.temp 0, .temp 1] ++ (none : Option Var).toList ++ σ

theorem nscope (σ : List Var) : ([] : List Var) ++ (none : Option Var).toList ++ σ = σ := by simp

theorem twoTempLet_ok {tc : Nat} {m M M' : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    (h : 7 ≤ room M) {σ : List Var} {wa wb wi : UInt64} {x y body : Expr}
    (ha : XCode tc m M σ wa x) (hb : XCode tc m M σ wb y) (hi : XCode tc m M (tscope σ) wi body)
    (e : twoTempLet M wa wb wi = M') :
    XExt m M' ∧ XExt M M' ∧ room M' + 7 = room M ∧ M'.k = M.k ∧
      XCode tc m M' σ M'.val
        (Semantics.letCore [.temp 0, .temp 1] [x, Semantics.thunkCore y] [] body) ∧
      codeFoot M'.heap M'.val
          (Semantics.letCore [.temp 0, .temp 1] [x, Semantics.thunkCore y] [] body) =
        codeFoot M.heap wi body ++ (codeFoot M.heap wa x ++ codeFoot M.heap wb y) := by
  dsimp only [twoTempLet, chain2] at e
  generalize e1 : node M C_CHAIN wb NONE 0 = M1 at e
  have n1 := node_step hx (by omega) (by decide) e1
    (FixedSlot.code (by decide) (code_anchored hb) Anchored.none Anchored.zero)
  have r1 := n1.room
  generalize e2 : node M1 C_LAMBDA 0 0 M1.val = M2 at e
  have n2 := node_step n1.ext (by omega) (by decide) e2
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero n1.aval)
  have r2 := n2.room
  generalize e3 : node M2 C_CHAIN M2.val NONE 0 = M3 at e
  have n3 := node_step n2.ext (by omega) (by decide) e3
    (FixedSlot.code (by decide) n2.aval Anchored.none Anchored.zero)
  have r3 := n3.room
  generalize e4 : node M3 C_CHAIN wa M3.val 0 = M4 at e
  have n4 := node_step n3.ext (by omega) (by decide) e4
    (FixedSlot.code (by decide)
      ((n1.ext1.trans (n2.ext1.trans n3.ext1)).anchored (code_anchored ha)) n3.aval Anchored.zero)
  have r4 := n4.room
  generalize e5 : node M4 C_CHAIN wi NONE 0 = M5 at e
  have n5 := node_step n4.ext (by omega) (by decide) e5
    (FixedSlot.code (by decide)
      ((n1.ext1.trans (n2.ext1.trans (n3.ext1.trans n4.ext1))).anchored (code_anchored hi))
      Anchored.none Anchored.zero)
  have r5 := n5.room
  generalize e6 : node M5 C_LAMBDA 2 0 M5.val = M6 at e
  have n6 := node_step n5.ext (by omega) (by decide) e6
    (FixedSlot.code (by decide) (Anchored.of_tag (by decide)) Anchored.zero n5.aval)
  have r6 := n6.room
  have n7 := node_step n6.ext (by omega) (by decide) e
    (FixedSlot.code (by decide) n6.aval ((n5.ext1.trans n6.ext1).anchored n4.aval) Anchored.zero)
  have r7 := n7.room
  have c1 : XChain tc m M1 σ M1.val [y] :=
    .cons n1.at (by rw [n1.slot]; exact xcode_up hx n1.ext1 htc hb) (by rw [n1.slot]; exact .nil)
  have c2 : XCode tc m M2 σ M2.val (Semantics.thunkCore y) :=
    .lam n2.at (by rw [n2.slot]; rfl) (by decide) (by rw [n2.slot]; rfl)
      (by rw [n2.slot, nscope]; exact xchain_up n1.ext n2.ext1 htc c1)
  have c3 : XChain tc m M3 σ M3.val [Semantics.thunkCore y] :=
    .cons n3.at (by rw [n3.slot]; exact xcode_up n2.ext n3.ext1 htc c2)
      (by rw [n3.slot]; exact .nil)
  have X4 : XExt M M4 := n1.ext1.trans (n2.ext1.trans (n3.ext1.trans n4.ext1))
  have c4 : XChain tc m M4 σ M4.val [x, Semantics.thunkCore y] :=
    .cons n4.at (by rw [n4.slot]; exact xcode_up hx X4 htc ha)
      (by rw [n4.slot]; exact xchain_up n3.ext n4.ext1 htc c3)
  have c5 : XChain tc m M5 (tscope σ) M5.val [body] :=
    .cons n5.at (by rw [n5.slot]; exact xcode_up hx (X4.trans n5.ext1) htc hi)
      (by rw [n5.slot]; exact .nil)
  have c6 : XCode tc m M6 σ M6.val (.lam [.temp 0, .temp 1] none [] body) :=
    .lam n6.at (by rw [n6.slot]; rfl) (by decide) (by rw [n6.slot]; rfl)
      (by rw [n6.slot]; exact xchain_up n5.ext n6.ext1 htc c5)
  have f1 : chainFoot M1.heap M1.val [y] = codeFoot M.heap wb y := by
    rw [n1.foot_chain, xfoot_up hx n1.ext1 htc hb, chainFoot_nil, List.append_nil]
  have f2 : codeFoot M2.heap M2.val (Semantics.thunkCore y) = codeFoot M.heap wb y := by
    rw [Semantics.thunkCore, n2.foot_lam, List.nil_append, xchainFoot_up n1.ext n2.ext1 htc c1, f1]
  have f3 : chainFoot M3.heap M3.val [Semantics.thunkCore y] = codeFoot M.heap wb y := by
    rw [n3.foot_chain, xfoot_up n2.ext n3.ext1 htc c2, f2, chainFoot_nil, List.append_nil]
  have f4 : chainFoot M4.heap M4.val [x, Semantics.thunkCore y] =
      codeFoot M.heap wa x ++ codeFoot M.heap wb y := by
    rw [n4.foot_chain, xfoot_up hx X4 htc ha, xchainFoot_up n3.ext n4.ext1 htc c3, f3]
  have f5 : chainFoot M5.heap M5.val [body] = codeFoot M.heap wi body := by
    rw [n5.foot_chain, xfoot_up hx (X4.trans n5.ext1) htc hi, chainFoot_nil, List.append_nil]
  have f6 : codeFoot M6.heap M6.val (.lam [.temp 0, .temp 1] none [] body) =
      codeFoot M.heap wi body := by
    rw [n6.foot_lam, List.nil_append, xchainFoot_up n5.ext n6.ext1 htc c5, f5]
  refine ⟨n7.ext, n1.ext1.trans (n2.ext1.trans (n3.ext1.trans (n4.ext1.trans (n5.ext1.trans
    (n6.ext1.trans n7.ext1))))), by omega, by rw [n7.k, n6.k, n5.k, n4.k, n3.k, n2.k, n1.k], ?_, ?_⟩
  · exact .app n7.at (by rw [n7.slot]; exact xcode_up n6.ext n7.ext1 htc c6)
      (by rw [n7.slot]; exact xchain_up n4.ext (n5.ext1.trans (n6.ext1.trans n7.ext1)) htc c4)
      (by simp)
  · rw [Semantics.letCore, n7.foot_app, xfoot_up n6.ext n7.ext1 htc c6, f6,
      xchainFoot_up n4.ext (n5.ext1.trans (n6.ext1.trans n7.ext1)) htc c4, f4]

theorem lref_code {tc : Nat} {m M M' : Machine} {σ : List Var} {n : Nat}
    (ns : NodeStep m M M' C_LREF (UInt64.ofNat n) 0 0) (hn : n < 2 ^ 24)
    (hσ : scopeIndex (tscope σ) (.temp n) = some n) :
    XCode tc m M' (tscope σ) M'.val (Semantics.tempVar n) :=
  .lref ns.at (by rw [ns.slot]) hn hσ

theorem orCore_ok {tc : Nat} {m M M' : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    (h : 15 ≤ room M) {σ : List Var} {wa wb : UInt64} {x y : Expr}
    (ha : XCode tc m M σ wa x) (hb : XCode tc m M σ wb y) (e : Machine.orCore M wa wb = M') :
    XExt m M' ∧ XExt M M' ∧ room M' + 15 = room M ∧ M'.k = M.k ∧
      XCode tc m M' σ M'.val (Semantics.orCore x y) ∧
      codeFoot M'.heap M'.val (Semantics.orCore x y) =
        codeFoot M.heap wa x ++ codeFoot M.heap wb y := by
  dsimp only [Machine.orCore] at e
  generalize e1 : node M C_LREF 1 0 0 = M1 at e
  have n1 := node_step hx (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.none Anchored.zero Anchored.zero)
  have r1 := n1.room
  generalize e2 : node M1 C_APP M1.val NONE 0 = M2 at e
  have n2 := node_step n1.ext (by omega) (by decide) e2
    (FixedSlot.code (by decide) n1.aval Anchored.none Anchored.zero)
  have r2 := n2.room
  generalize e3 : node M2 C_LREF 0 0 0 = M3 at e
  have n3 := node_step n2.ext (by omega) (by decide) e3
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.zero)
  have r3 := n3.room
  generalize e4 : node M3 C_LREF 0 0 0 = M4 at e
  have n4 := node_step n3.ext (by omega) (by decide) e4
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.zero)
  have r4 := n4.room
  generalize e5 : node M4 C_CHAIN M2.val NONE 0 = M5 at e
  have n5 := node_step n4.ext (by omega) (by decide) e5
    (FixedSlot.code (by decide) ((n3.ext1.trans n4.ext1).anchored n2.aval) Anchored.none
      Anchored.zero)
  have r5 := n5.room
  generalize e6 : node M5 C_CHAIN M4.val M5.val 0 = M6 at e
  have n6 := node_step n5.ext (by omega) (by decide) e6
    (FixedSlot.code (by decide) (n5.ext1.anchored n4.aval) n5.aval Anchored.zero)
  have r6 := n6.room
  generalize e7 : node M6 C_CHAIN M3.val M6.val 0 = M7 at e
  have n7 := node_step n6.ext (by omega) (by decide) e7
    (FixedSlot.code (by decide) ((n4.ext1.trans (n5.ext1.trans n6.ext1)).anchored n3.aval) n6.aval
      Anchored.zero)
  have r7 := n7.room
  generalize e8 : node M7 C_IF M7.val 0 0 = M8 at e
  have n8 := node_step n7.ext (by omega) (by decide) e8
    (FixedSlot.code (by decide) n7.aval Anchored.zero Anchored.zero)
  have r8 := n8.room
  have c1 : XCode tc m M1 (tscope σ) M1.val (Semantics.tempVar 1) :=
    lref_code (n := 1) n1 (by decide) (by simp [scopeIndex])
  have c2 : XCode tc m M2 (tscope σ) M2.val (.app (Semantics.tempVar 1) []) :=
    .app n2.at (by rw [n2.slot]; exact xcode_up n1.ext n2.ext1 htc c1) (by rw [n2.slot]; exact .nil)
      (by decide)
  have c3 : XCode tc m M3 (tscope σ) M3.val (Semantics.tempVar 0) :=
    lref_code (n := 0) n3 (by decide) (by simp [scopeIndex])
  have c4 : XCode tc m M4 (tscope σ) M4.val (Semantics.tempVar 0) :=
    lref_code (n := 0) n4 (by decide) (by simp [scopeIndex])
  have c5 : XChain tc m M5 (tscope σ) M5.val [.app (Semantics.tempVar 1) []] :=
    .cons n5.at
      (by rw [n5.slot]; exact xcode_up n2.ext (n3.ext1.trans (n4.ext1.trans n5.ext1)) htc c2)
      (by rw [n5.slot]; exact .nil)
  have c6 : XChain tc m M6 (tscope σ) M6.val
      [Semantics.tempVar 0, .app (Semantics.tempVar 1) []] :=
    .cons n6.at (by rw [n6.slot]; exact xcode_up n4.ext (n5.ext1.trans n6.ext1) htc c4)
      (by rw [n6.slot]; exact xchain_up n5.ext n6.ext1 htc c5)
  have c7 : XChain tc m M7 (tscope σ) M7.val
      [Semantics.tempVar 0, Semantics.tempVar 0, .app (Semantics.tempVar 1) []] :=
    .cons n7.at
      (by
        rw [n7.slot]
        exact xcode_up n3.ext (n4.ext1.trans (n5.ext1.trans (n6.ext1.trans n7.ext1))) htc c3)
      (by rw [n7.slot]; exact xchain_up n6.ext n7.ext1 htc c6)
  have c8 : XCode tc m M8 (tscope σ) M8.val
      (.ite (Semantics.tempVar 0) (Semantics.tempVar 0) (.app (Semantics.tempVar 1) [])) :=
    .ite n8.at (by rw [n8.slot]; exact xchain_up n7.ext n8.ext1 htc c7)
  have X8 : XExt M M8 := n1.ext1.trans (n2.ext1.trans (n3.ext1.trans (n4.ext1.trans
    (n5.ext1.trans (n6.ext1.trans (n7.ext1.trans n8.ext1))))))
  obtain ⟨Xe, Xe1, re, ke, ce, fe⟩ := twoTempLet_ok n8.ext htc (by omega)
    (xcode_up hx X8 htc ha) (xcode_up hx X8 htc hb) c8 e
  refine ⟨Xe, X8.trans Xe1, by omega,
    by rw [ke, n8.k, n7.k, n6.k, n5.k, n4.k, n3.k, n2.k, n1.k], ce, ?_⟩
  rw [Semantics.orCore, fe, codeFoot_orBody, xfoot_up hx X8 htc ha, xfoot_up hx X8 htc hb,
    List.nil_append]

theorem andCore_ok {tc : Nat} {m M M' : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    (h : 15 ≤ room M) {σ : List Var} {wa wb : UInt64} {x y : Expr}
    (ha : XCode tc m M σ wa x) (hb : XCode tc m M σ wb y) (e : Machine.andCore M wa wb = M') :
    XExt m M' ∧ XExt M M' ∧ room M' + 15 = room M ∧ M'.k = M.k ∧
      XCode tc m M' σ M'.val (Semantics.andCore x y) ∧
      codeFoot M'.heap M'.val (Semantics.andCore x y) =
        codeFoot M.heap wa x ++ codeFoot M.heap wb y := by
  dsimp only [Machine.andCore] at e
  generalize e1 : node M C_LREF 1 0 0 = M1 at e
  have n1 := node_step hx (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.none Anchored.zero Anchored.zero)
  have r1 := n1.room
  generalize e2 : node M1 C_APP M1.val NONE 0 = M2 at e
  have n2 := node_step n1.ext (by omega) (by decide) e2
    (FixedSlot.code (by decide) n1.aval Anchored.none Anchored.zero)
  have r2 := n2.room
  generalize e3 : node M2 C_LREF 0 0 0 = M3 at e
  have n3 := node_step n2.ext (by omega) (by decide) e3
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.zero)
  have r3 := n3.room
  generalize e4 : node M3 C_LREF 0 0 0 = M4 at e
  have n4 := node_step n3.ext (by omega) (by decide) e4
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.zero)
  have r4 := n4.room
  generalize e5 : node M4 C_CHAIN M4.val NONE 0 = M5 at e
  have n5 := node_step n4.ext (by omega) (by decide) e5
    (FixedSlot.code (by decide) n4.aval Anchored.none Anchored.zero)
  have r5 := n5.room
  generalize e6 : node M5 C_CHAIN M2.val M5.val 0 = M6 at e
  have n6 := node_step n5.ext (by omega) (by decide) e6
    (FixedSlot.code (by decide) ((n3.ext1.trans (n4.ext1.trans n5.ext1)).anchored n2.aval) n5.aval
      Anchored.zero)
  have r6 := n6.room
  generalize e7 : node M6 C_CHAIN M3.val M6.val 0 = M7 at e
  have n7 := node_step n6.ext (by omega) (by decide) e7
    (FixedSlot.code (by decide) ((n4.ext1.trans (n5.ext1.trans n6.ext1)).anchored n3.aval) n6.aval
      Anchored.zero)
  have r7 := n7.room
  generalize e8 : node M7 C_IF M7.val 0 0 = M8 at e
  have n8 := node_step n7.ext (by omega) (by decide) e8
    (FixedSlot.code (by decide) n7.aval Anchored.zero Anchored.zero)
  have r8 := n8.room
  have c1 : XCode tc m M1 (tscope σ) M1.val (Semantics.tempVar 1) :=
    lref_code (n := 1) n1 (by decide) (by simp [scopeIndex])
  have c2 : XCode tc m M2 (tscope σ) M2.val (.app (Semantics.tempVar 1) []) :=
    .app n2.at (by rw [n2.slot]; exact xcode_up n1.ext n2.ext1 htc c1) (by rw [n2.slot]; exact .nil)
      (by decide)
  have c3 : XCode tc m M3 (tscope σ) M3.val (Semantics.tempVar 0) :=
    lref_code (n := 0) n3 (by decide) (by simp [scopeIndex])
  have c4 : XCode tc m M4 (tscope σ) M4.val (Semantics.tempVar 0) :=
    lref_code (n := 0) n4 (by decide) (by simp [scopeIndex])
  have c5 : XChain tc m M5 (tscope σ) M5.val [Semantics.tempVar 0] :=
    .cons n5.at (by rw [n5.slot]; exact xcode_up n4.ext n5.ext1 htc c4)
      (by rw [n5.slot]; exact .nil)
  have c6 : XChain tc m M6 (tscope σ) M6.val
      [.app (Semantics.tempVar 1) [], Semantics.tempVar 0] :=
    .cons n6.at
      (by
        rw [n6.slot]
        exact xcode_up n2.ext (n3.ext1.trans (n4.ext1.trans (n5.ext1.trans n6.ext1))) htc c2)
      (by rw [n6.slot]; exact xchain_up n5.ext n6.ext1 htc c5)
  have c7 : XChain tc m M7 (tscope σ) M7.val
      [Semantics.tempVar 0, .app (Semantics.tempVar 1) [], Semantics.tempVar 0] :=
    .cons n7.at
      (by
        rw [n7.slot]
        exact xcode_up n3.ext (n4.ext1.trans (n5.ext1.trans (n6.ext1.trans n7.ext1))) htc c3)
      (by rw [n7.slot]; exact xchain_up n6.ext n7.ext1 htc c6)
  have c8 : XCode tc m M8 (tscope σ) M8.val
      (.ite (Semantics.tempVar 0) (.app (Semantics.tempVar 1) []) (Semantics.tempVar 0)) :=
    .ite n8.at (by rw [n8.slot]; exact xchain_up n7.ext n8.ext1 htc c7)
  have X8 : XExt M M8 := n1.ext1.trans (n2.ext1.trans (n3.ext1.trans (n4.ext1.trans
    (n5.ext1.trans (n6.ext1.trans (n7.ext1.trans n8.ext1))))))
  obtain ⟨Xe, Xe1, re, ke, ce, fe⟩ := twoTempLet_ok n8.ext htc (by omega)
    (xcode_up hx X8 htc ha) (xcode_up hx X8 htc hb) c8 e
  refine ⟨Xe, X8.trans Xe1, by omega,
    by rw [ke, n8.k, n7.k, n6.k, n5.k, n4.k, n3.k, n2.k, n1.k], ce, ?_⟩
  rw [Semantics.andCore, fe, codeFoot_andBody, xfoot_up hx X8 htc ha, xfoot_up hx X8 htc hb,
    List.nil_append]

theorem coreM_ok {tc : Nat} {m M M' : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    (h : 15 ≤ room M) {σ : List Var} {wa wb : UInt64} {x y : Expr}
    (ha : XCode tc m M σ wa x) (hb : XCode tc m M σ wb y) (flag : UInt64)
    (e : coreM flag M wa wb = M') :
    XExt m M' ∧ XExt M M' ∧ room M' + 15 = room M ∧ M'.k = M.k ∧
      XCode tc m M' σ M'.val (coreE flag x y) ∧
      codeFoot M'.heap M'.val (coreE flag x y) = codeFoot M.heap wa x ++ codeFoot M.heap wb y := by
  unfold coreM at e; unfold coreE
  by_cases hf : (flag == F_AND) = true
  · rw [ite_eq_left hf] at e; rw [ite_eq_left hf]; exact andCore_ok hx htc h ha hb e
  · rw [ite_eq_right hf] at e; rw [ite_eq_right hf]; exact orCore_ok hx htc h ha hb e

theorem coreM_spent {t0 : Nat} {m M : Machine} (hx : XExt m M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M < 15) (flag wa wb : UInt64) : Spent t0 m (coreM flag M wa wb) := by
  refine AllocsTo.spent (n := 15) ?_ h
  unfold coreM
  split
  · dsimp only [Machine.andCore, twoTempLet, chain2]
    iterate 15 refine AllocsTo.node ht0 hns ?_ _ _ _ _ ?_
    exact AllocsTo.refl hx
    all_goals decide
  · dsimp only [Machine.orCore, twoTempLet, chain2]
    iterate 15 refine AllocsTo.node ht0 hns ?_ _ _ _ _ ?_
    exact AllocsTo.refl hx
    all_goals decide

theorem begin_ok {tc : Nat} {m M M' : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    (h : 2 ≤ room M) {σ : List Var} {wb : UInt64} {cs : List Expr} {l : Expr}
    (hb : XChain tc m M σ wb (cs ++ [l])) (e : Machine.beginCore M wb = M') :
    XExt m M' ∧ XExt M M' ∧ room M' + 2 = room M ∧ M'.k = M.k ∧ M'.env = M.env ∧
      XCode tc m M' σ M'.val (Semantics.beginCore cs l) ∧
      codeFoot M'.heap M'.val (Semantics.beginCore cs l) = chainFoot M.heap wb (cs ++ [l]) := by
  dsimp only [Machine.beginCore] at e
  generalize e1 : node M C_LAMBDA 0 0 wb = M1 at e
  have n1 := node_step hx (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero (chain_anchored hb))
  have r1 := n1.room
  have n2 := node_step n1.ext (by omega) (by decide) e
    (FixedSlot.code (by decide) n1.aval Anchored.none Anchored.zero)
  have r2 := n2.room
  have c1 : XCode tc m M1 σ M1.val (.lam [] none cs l) :=
    .lam n1.at (by rw [n1.slot]; rfl) (by decide) (by rw [n1.slot]; rfl)
      (by rw [n1.slot, nscope]; exact xchain_up hx n1.ext1 htc hb)
  refine ⟨n2.ext, n1.ext1.trans n2.ext1, by omega, by rw [n2.k, n1.k], by rw [n2.env, n1.env],
    .app n2.at (by rw [n2.slot]; exact xcode_up n1.ext n2.ext1 htc c1) (by rw [n2.slot]; exact .nil)
      (by decide), ?_⟩
  rw [Semantics.beginCore, n2.foot_app, xfoot_up n1.ext n2.ext1 htc c1, chainFoot_nil,
    List.append_nil, n1.foot_lam, xchainFoot_up hx n1.ext1 htc hb]

theorem begin_spent {t0 : Nat} {m M : Machine} (hx : XExt m M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M < 2) (wb : UInt64) : Spent t0 m (Machine.beginCore M wb) := by
  refine AllocsTo.spent (n := 2) ?_ h
  dsimp only [Machine.beginCore]
  iterate 2 refine AllocsTo.node ht0 hns ?_ _ _ _ _ ?_
  exact AllocsTo.refl hx
  all_goals decide

/-- An expansion whose one step allocates a constant node of the word `w` and returns it. -/
theorem xend_const {t0 tc : Nat} {m : Machine} {d : Datum} {σ : List Var} {cost : Nat}
    {k : Const} (hs : XStart t0 tc m d σ) (w : UInt64) (hcost : 1 ≤ cost)
    (hk : ∀ (H : Array Slot) (i : Nat), ExpConst H tc i w k) (hw : Anchored m.heap m.top.toNat w) :
    XEnd t0 tc m (expanded (node m C_CONST w 0 0) (node m C_CONST w 0 0).val) σ cost
      (.ok (.const k)) := by
  have X0 := XExt.refl hs.inv hs.live
  by_cases h : 0 < room m
  · have n1 : NodeStep m m (node m C_CONST w 0 0) C_CONST w 0 0 := node_step X0 h (by decide) rfl
      (FixedSlot.code (by decide) hw Anchored.zero Anchored.zero)
    have r1 := n1.room
    exact XEnd.ok hs.t0_pos hs.noSyms (n1.ext.upd _ _ _ _ EXPANDED _) rfl n1.k
      (by show room m ≤ room (node m C_CONST w 0 0) + cost; omega)
      (.const n1.at (by
        show ExpConst _ tc _ ((node m C_CONST w 0 0).heap[Fresh m 0]!).a k
        rw [n1.slot]; exact hk _ _))
  · exact ((Spent.of_full X0 hs.t0_pos hs.noSyms (by omega) _ _ _ _ _).upd _ _ _ _ EXPANDED _).xend
      (by omega)


/-! ## The returns to the frames -/

theorem expandReturn_or0 {M : Machine} {f : Nat} {flag K wb wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_OR flag, K, wb, 0, wd⟩)
    (hflag : flag < 4294967296) :
    expandReturn M = { setC M (ref f) M.val with x := wb, env := wd, mode := flagMode flag } := by
  unfold expandReturn flagMode
  simp only [hk, slotAt_ref _ hf61, hs, subOf_frame X_OR flag,
    countOf_frame X_OR flag (by decide) hflag]
  simp (config := { decide := true }) only [↓reduceIte]

theorem expandReturn_or1 {M : Machine} {f : Nat} {flag K wb wc wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_OR flag, K, wb, wc, wd⟩)
    (hflag : flag < 4294967296) (hc : (wc == 0) = false) :
    expandReturn M = expanded (coreM flag { M with k := K } wc M.val)
      (coreM flag { M with k := K } wc M.val).val := by
  unfold expandReturn coreM
  simp only [hk, slotAt_ref _ hf61, hs, subOf_frame X_OR flag,
    countOf_frame X_OR flag (by decide) hflag, hc]
  simp (config := { decide := true }) only [↓reduceIte]

theorem expandReturn_begin {M : Machine} {f : Nat} {K wb wc wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_BEGIN 0, K, wb, wc, wd⟩)
    (hfl : countOf (slotAt M.heap wb).kind = 0) :
    expandReturn M = if M.val == LISTIMPROPER then syntaxError M M_BADFORM wc
      else expanded (Machine.beginCore { M with k := K } (fc M.heap wb))
        (Machine.beginCore { M with k := K } (fc M.heap wb)).val := by
  unfold expandReturn
  simp only [hk, slotAt_ref _ hf61, hs, subOf_frame X_BEGIN 0, hfl]
  simp (config := { decide := true }) only [↓reduceIte]

theorem expandReturn_condif {M : Machine} {f : Nat} {n K wb wc wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_CONDIF n, K, wb, wc, wd⟩) :
    expandReturn M = retCondIf M := by
  unfold expandReturn
  simp only [hk, slotAt_ref _ hf61, hs, subOf_frame X_CONDIF n]
  simp (config := { decide := true }) only [↓reduceIte]

theorem retCondIf_0 {M : Machine} {f : Nat} {K wl wi wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 0, K, wl, wi, wd⟩) :
    retCondIf M =
      startBody { setCount (setA (node (setA M (fa M.heap wi) M.val) C_LAMBDA 0 0 NONE)
          (fb M.heap (fa M.heap wi)) (node (setA M (fa M.heap wi) M.val) C_LAMBDA 0 0 NONE).val)
          (ref f) X_CONDIF 1 with env := wd }
        (node (setA M (fa M.heap wi) M.val) C_LAMBDA 0 0 NONE).val (fb M.heap (fa M.heap wl))
        KW_COND := by
  unfold retCondIf
  simp only [hk, slotAt_ref _ hf61, hs, countOf_frame X_CONDIF 0]
  simp (config := { decide := true }) only [↓reduceIte]

theorem retCondIf_1 {M : Machine} {f : Nat} {K wl wi wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 1, K, wl, wi, wd⟩) :
    retCondIf M = if M.val == LISTIMPROPER then syntaxError M M_BADFORM KW_COND else
      { setCount (setA (Machine.beginCore M (fc M.heap (fa M.heap (fb M.heap (fa M.heap wi)))))
          (fb M.heap (fa M.heap wi))
          (Machine.beginCore M (fc M.heap (fa M.heap (fb M.heap (fa M.heap wi))))).val)
          (ref f) X_CONDIF 2 with x := fb M.heap wl, env := wd, mode := EXP_COND } := by
  unfold retCondIf
  simp only [hk, slotAt_ref _ hf61, hs, countOf_frame X_CONDIF 1]
  simp (config := { decide := true }) only [↓reduceIte]

theorem retCondIf_2 {M : Machine} {f : Nat} {K wl wi wd : UInt64} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 2, K, wl, wi, wd⟩) :
    retCondIf M = expanded (setA { M with k := K } (fb M.heap (fb M.heap (fa M.heap wi))) M.val)
      wi := by
  unfold retCondIf
  simp only [hk, slotAt_ref _ hf61, hs, countOf_frame X_CONDIF 2]
  simp (config := { decide := true }) only [↓reduceIte]

/-! ## Bodies -/

theorem expandList_head_error {a d : Datum} {e : SyntaxError} (h1 : expand a = .error e) :
    expandList (.pair a d) = .error e := by
  rw [expandList.eq_2, h1]

theorem expandBody_bad {k : Sym} {body : Datum} (h : ∀ a d, body ≠ .pair a d) :
    expandBody k body = .error (.badForm k) :=
  Demos.Scheme.Semantics.expandBody.eq_3 k body (fun e he => h e _ he) (fun e m he => h e m he)

theorem expandBody_atom {k : Sym} {a d : Datum} (h0 : d ≠ .nil) (hp : ∀ x y, d ≠ .pair x y) :
    (∀ e, expandList (.pair a d) = .error e → expandBody k (.pair a d) = .error e) ∧
    (∀ xs, expandList (.pair a d) = .ok (xs, false) →
      expandBody k (.pair a d) = .error (.badForm k)) ∧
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
    (∀ xs, expandList (.pair a d) = .ok (xs, false) →
      expandBody k (.pair a d) = .error (.badForm k)) ∧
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

theorem pushFrame_n (M : Machine) (sub b c d : UInt64) :
    pushFrame M sub b c d = pushFrameN M sub 0 b c d := rfl

/-- The write of the first cell `Fresh M 0` into field `c` of the code node `lam`. -/
theorem write_lam_cell {m0 M M1 : Machine} (hx : XExt m0 M) {lam : Nat} (hlam : NewIn m0 M lam)
    (n1 : NodeStep m0 M M1 C_CHAIN 0 NONE 0) (hlam1 : NewIn m0 M1 lam) :
    XExt m0 { M1 with heap := M1.heap.set! lam ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a,
      (M.heap[lam]!).b, ref (Fresh M 0), (M.heap[lam]!).d⟩ } :=
  n1.ext.write hlam1 _ (hx.kinds lam hlam).1
    (FixedSlot.setC (FixedSlot.mono (fun _ hj => n1.ext1.used hj) (hx.fixed lam hlam))
      (by rw [← n1.val]; exact n1.aval))

/-- `startBody` on a body `(a . rest)` from an extension `M` of the start `m0`: the walk of the
body's first element under a new frame `X_LIST` above `M.k`, whose first cell the code node `lam`
holds. -/
theorem startBody_ok {tc : Nat} {m0 M : Machine} (hx : XExt m0 M) (h : 2 ≤ room M)
    (htc : tc ≤ M.top.toNat) {lam : Nat} (hlam : NewIn m0 M lam)
    (hlk : kindByte (M.heap[lam]!).kind = K_CODE) {wseq : UInt64} {a rest : Datum}
    {σ : List Var} (hseq : DatumRep M.heap tc wseq (.pair a rest))
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hMk : Anchored M.heap M.top.toNat M.k)
    (kwc : UInt64)
    (htr : (footList M.heap (fa M.heap wseq) a ++ footList M.heap (fb M.heap wseq) rest).Nodup) :
    ∃ W f c, startBody M (ref lam) wseq kwc = W ∧
      WalkAt tc m0 W f c M.k (fb M.heap wseq) a rest σ ∧
      footList W.heap W.x a ++ footList W.heap (fb M.heap wseq) rest =
        footList M.heap (fa M.heap wseq) a ++ footList M.heap (fb M.heap wseq) rest ∧
      room W + 2 = room M ∧
      M.top.toNat ≤ W.top.toNat ∧ ¬ Used M.heap M.top.toNat c ∧ ¬ Used M.heap M.top.toNat f ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ lam → W.heap[i]! = M.heap[i]!) ∧
      W.heap[lam]! = ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a, (M.heap[lam]!).b, ref c,
        (M.heap[lam]!).d⟩ := by
  obtain ⟨hda, hdr, hp⟩ := pair_words hseq
  obtain ⟨j, nj, hoj, hkj, -, -⟩ := hseq.pair_inv
  have hl61 : lam < 2 ^ 61 := by have := hlam.2.2.1; have := hx.inv.top_lt; omega
  have hjU : Used M.heap M.top.toNat j :=
    (hoj.used (by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
  have hjl : j ≠ lam := by
    rintro rfl; rw [hkj, kindByte_mkKind (by decide) (by decide)] at hlk
    exact absurd hlk (by decide)
  generalize e1 : node M C_CHAIN 0 NONE 0 = M1
  have n1 := node_step hx (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  have r1 := n1.room
  have hlc : lam ≠ Fresh M 0 := fun e => n1.fresh (e ▸ hlam.2)
  have hlam1 : NewIn m0 M1 lam := hlam.mono n1.ext1.top (by rw [n1.other lam hlc])
  generalize e2 : setC M1 (ref lam) M1.val = M2
  have hS2 : M2 = { M1 with heap := M1.heap.set! lam ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a,
      (M.heap[lam]!).b, ref (Fresh M 0), (M.heap[lam]!).d⟩ } := by
    rw [← e2, setC_eq _ hl61, n1.other lam hlc, n1.val]
  have X2 : XExt m0 M2 := by
    rw [hS2]; exact write_lam_cell hx hlam n1 hlam1
  have hsz1 : lam < M1.heap.size := lt_size_of_kind hlam1.2.2.2
  have hg2 : ∀ i, M2.heap[i]! = if i = lam then ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a,
      (M.heap[lam]!).b, ref (Fresh M 0), (M.heap[lam]!).d⟩ else M1.heap[i]! := fun i => by
    rw [hS2]; exact set_get hsz1 _ i
  have hroom2 : room M2 = room M1 := by rw [hS2]; rfl
  have htop2 : M2.top = M1.top := by rw [hS2]
  have hag2 : ∀ i, Used M.heap M.top.toNat i → i ≠ lam → M2.heap[i]! = M.heap[i]! :=
    fun i hi hil => by rw [hg2, ite_eq_right hil, n1.other i (fun e => n1.fresh (e ▸ hi))]
  have hj2 : M2.heap[j]! = M.heap[j]! := hag2 j hjU hjl
  have hp2 : isPair M2.heap wseq = true := by
    unfold isPair isKind kindAt
    rw [hoj.1, isRef_ref hoj.lt, slotAt_ref _ hoj.lt, hj2, hkj,
      kindByte_mkKind (by decide) (by decide)]
    rfl
  have hfb2 : fb M2.heap wseq = fb M.heap wseq := by rw [hoj.1, fb_at _ hoj.lt, fb_at _ hoj.lt, hj2]
  generalize e3 : pushFrameN M2 X_LIST 0 (fb M2.heap wseq) M1.val M2.env = M3
  have hcU2 : Used M2.heap M2.top.toNat (Fresh M 0) := by
    rw [htop2]
    refine ⟨n1.pos, by have := n1.new.2.2.1; omega, ?_⟩
    rw [hg2, ite_eq_right (Ne.symm hlc), n1.slot]; exact (NewKind.code C_CHAIN).ne_zero
  have hUl : Used M2.heap M2.top.toNat lam := by
    rw [htop2]
    refine ⟨hlam1.2.1, hlam1.2.2.1, ?_⟩
    rw [hg2, ite_eq_left rfl]; show kindByte (M.heap[lam]!).kind ≠ 0; rw [hlk]; decide
  have hU2 : ∀ i, Used M.heap M.top.toNat i → Used M2.heap M2.top.toNat i := fun i hi => by
    by_cases e : i = lam
    · rw [e]; exact hUl
    · refine ⟨hi.1, by rw [htop2]; have := n1.ext1.top; have := hi.2.1; omega, ?_⟩
      rw [hag2 i hi e]; exact hi.2.2
  have n3 := push_step X2 (by omega) (by decide) e3
    (FixedSlot.frame (by decide)
      (by rw [show M2.k = M.k by rw [hS2]; exact n1.k]; exact hMk.mono hU2)
      (by rw [hfb2]; exact hdr.anchored.mono fun _ hj => hU2 _ (hj.mono htc))
      (by rw [n1.val]; exact anchored_used X2.inv hcU2)
      (by rw [show M2.env = M.env by rw [hS2]; exact n1.env]; exact hsc.anchored.mono hU2))
  have r3 := n3.room
  have hfc : Fresh M2 0 ≠ Fresh M 0 := fun e => n3.fresh (e ▸ hcU2)
  have hag3 : ∀ i, Used M.heap M.top.toNat i → i ≠ lam → M3.heap[i]! = M.heap[i]! :=
    fun i hi hil => by rw [n3.other i (fun e => n3.fresh (e ▸ hU2 i hi)), hag2 i hi hil]
  have hl3 : M3.heap[lam]! = ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a, (M.heap[lam]!).b,
      ref (Fresh M 0), (M.heap[lam]!).d⟩ := by
    rw [n3.other lam (fun e => n3.fresh (e ▸ hUl)), hg2, ite_eq_left rfl]
  have hc3 : M3.heap[Fresh M 0]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [n3.other _ (Ne.symm hfc), hg2, ite_eq_right (Ne.symm hlc), n1.slot]
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap M3.heap t := fun t ht i hi hk => by
    refine hag3 i (hi.mono ht) fun e => ?_
    subst e
    rcases hk with ⟨hk, -⟩ | hk
    · exact hk hlk
    · rw [hk] at hlk; exact absurd hlk (by decide)
  have hfa3 : fa M3.heap wseq = fa M.heap wseq := by
    rw [hoj.1, fa_at _ hoj.lt, fa_at _ hoj.lt, hag3 j hjU hjl]
  have hk2 : M2.k = M.k := by rw [hS2]; exact n1.k
  have henv : M3.env = M.env := by rw [n3.env, hS2]; exact n1.env
  have htop3 : M.top.toNat ≤ M3.top.toNat := by
    have := n1.ext1.top; have := n3.ext1.top; rw [htop2] at this; omega
  have hfe : footList M3.heap (fa M3.heap wseq) a ++ footList M3.heap (fb M.heap wseq) rest =
      footList M.heap (fa M.heap wseq) a ++ footList M.heap (fb M.heap wseq) rest := by
    rw [hfa3, hda.footList_same (hds tc htc), hdr.footList_same (hds tc htc)]
  refine ⟨{ M3 with x := fa M3.heap wseq, mode := EXPAND }, Fresh M2 0, Fresh M 0, ?_,
    ⟨n3.ext.upd _ _ _ _ _ _, rfl, ?_, ?_, ?_, n3.k, ?_, ?_, ?_, n3.new, ?_, hfc,
      by show (footList M3.heap (fa M3.heap wseq) a ++ _).Nodup; rw [hfe]; exact htr⟩, hfe, ?_,
    htop3, n1.fresh, fun hU => n3.fresh (hU2 _ hU), hag3, hl3⟩
  · unfold startBody
    rw [ite_eq_left hp]
    dsimp only
    rw [e1, e2]
    unfold startList
    rw [ite_eq_left hp2]
    dsimp only
    rw [pushFrame_n, e3]
  · show DatumRep M3.heap tc (fa M3.heap wseq) a
    rw [hfa3]; exact hda.same (hds tc htc)
  · exact hdr.same (hds tc htc)
  · show ScopeRep M3.heap M3.top.toNat M3.env σ
    rw [henv]; exact (hsc.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _) htop3
  · show M3.heap[Fresh M2 0]! =
      ⟨mkKind K_FRAME X_LIST 0, M.k, fb M.heap wseq, ref (Fresh M 0), M3.env⟩
    rw [n3.slot, hk2, hfb2, n1.val, n3.env]
  · show (M3.heap[Fresh M 0]!).kind = _; rw [hc3]
  · show (M3.heap[Fresh M 0]!).b = _; rw [hc3]
  · exact n1.new.mono (by have := n3.ext1.top; rw [htop2] at this; exact this)
      (by show kindByte (M3.heap[Fresh M 0]!).kind = _; rw [hc3, n1.slot])
  · show room M3 + 2 = room M; omega

/-- `startBody` on a body that is a pair, with fewer than two free slots. -/
theorem startBody_spent {t0 tc : Nat} {m0 M : Machine} {d0 : Datum} {σ0 : List Var}
    (hs0 : XStart t0 tc m0 d0 σ0) (hx : XExt m0 M) (h : room M < 2) (htc : tc ≤ M.top.toNat)
    {lam : Nat} (hlam : NewIn m0 M lam) (hlk : kindByte (M.heap[lam]!).kind = K_CODE)
    {wseq : UInt64} {a rest : Datum} (hseq : DatumRep M.heap tc wseq (.pair a rest))
    (kwc : UInt64) : Spent t0 m0 (startBody M (ref lam) wseq kwc) := by
  obtain ⟨-, -, hp⟩ := pair_words hseq
  unfold startBody
  rw [ite_eq_left hp]
  dsimp only
  by_cases h0 : room M = 0
  · have hS := (Spent.of_full hx hs0.t0_pos hs0.noSyms h0 (codeKind C_CHAIN) 0 NONE 0 0).setC
      (ref lam) (node M C_CHAIN 0 NONE 0).val
    unfold startList
    exact Spent.ite (fun _ => (hS.pushFrame _ _ _ _).upd _ _ _ _ EXPAND _)
      (fun _ => hS.upd _ _ _ _ EXPANDED _)
  · obtain ⟨j, nj, hoj, hkj, -, -⟩ := hseq.pair_inv
    have hl61 : lam < 2 ^ 61 := by have := hlam.2.2.1; have := hx.inv.top_lt; omega
    have hjU : Used M.heap M.top.toNat j :=
      (hoj.used (by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
    have hjl : j ≠ lam := by
      rintro rfl; rw [hkj, kindByte_mkKind (by decide) (by decide)] at hlk
      exact absurd hlk (by decide)
    generalize e1 : node M C_CHAIN 0 NONE 0 = M1
    have n1 := node_step hx (by omega) (by decide) e1
      (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
    have r1 := n1.room
    have hlc : lam ≠ Fresh M 0 := fun e => n1.fresh (e ▸ hlam.2)
    have hlam1 : NewIn m0 M1 lam := hlam.mono n1.ext1.top (by rw [n1.other lam hlc])
    generalize e2 : setC M1 (ref lam) M1.val = M2
    have hS2 : M2 = { M1 with heap := M1.heap.set! lam ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a,
        (M.heap[lam]!).b, ref (Fresh M 0), (M.heap[lam]!).d⟩ } := by
      rw [← e2, setC_eq _ hl61, n1.other lam hlc, n1.val]
    have X2 : XExt m0 M2 := by
      rw [hS2]; exact write_lam_cell hx hlam n1 hlam1
    have hsz1 : lam < M1.heap.size := lt_size_of_kind hlam1.2.2.2
    have hj2 : M2.heap[j]! = M.heap[j]! := by
      rw [hS2]; show (M1.heap.set! lam _)[j]! = _
      rw [set_get hsz1, ite_eq_right hjl, n1.other j (fun e => n1.fresh (e ▸ hjU))]
    have hp2 : isPair M2.heap wseq = true := by
      unfold isPair isKind kindAt
      rw [hoj.1, isRef_ref hoj.lt, slotAt_ref _ hoj.lt, hj2, hkj,
        kindByte_mkKind (by decide) (by decide)]
      rfl
    have hroom2 : room M2 = 0 := by rw [hS2]; show room M1 = 0; omega
    unfold startList
    rw [ite_eq_left hp2]
    dsimp only
    rw [pushFrame_eq]
    exact (Spent.of_full X2 hs0.t0_pos hs0.noSyms hroom2 _ _ _ _ _).upd _ _ _ _ EXPAND _

/-- The end of the walk of a body from `M` under the start `m0`: out of space, the first error, or
the token of the list's end returned to the frame `M.k`, with the chain of the codes in field `c`
of the code node `lam`, its literals on disjoint slots of `L`, and every other slot in use at `M`
unchanged. -/
structure BodyEnd (t0 tc : Nat) (m0 M W' : Machine) (lam : Nat) (σ : List Var) (cost : Nat)
    (L : List Nat) (r : Except SyntaxError (List Expr × Bool)) : Prop where
  inv : Inv W'
  regs : ExpRegs m0 W'
  top_le : m0.top.toNat ≤ W'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < W'.top.toNat → kindByte (W'.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m0 W'
  out : (W'.status = S_SPACE ∧ room M < cost) ∨
    (∃ es p cw, r = .ok (es, p) ∧ XExt m0 W' ∧ W'.mode = EXPANDED ∧ W'.k = M.k ∧
      W'.val = (if p then LISTDONE else LISTIMPROPER) ∧ M.top.toNat ≤ W'.top.toNat ∧
      room M ≤ room W' + cost ∧
      (∀ i, Used M.heap M.top.toNat i → i ≠ lam → W'.heap[i]! = M.heap[i]!) ∧
      W'.heap[lam]! = ⟨(M.heap[lam]!).kind, (M.heap[lam]!).a, (M.heap[lam]!).b, cw,
        (M.heap[lam]!).d⟩ ∧
      ChainRep W'.heap m0.top.toNat (NewIn m0 W') (ExpConst W'.heap tc) σ cw es ∧
      Within (chainFoot W'.heap cw es) L) ∨
    (∃ err, r = .error err ∧ room M ≤ room W' + cost ∧
      (∀ i, Used m0.heap m0.top.toNat i → W'.heap[i]! = m0.heap[i]!) ∧
      (∀ i, NewIn m0 W' i → SlotFixed W'.heap W'.top.toNat i) ∧
      (∀ i, Used M.heap M.top.toNat i → Used W'.heap W'.top.toNat i) ∧ SynEnd W' err)

/-- The walk of a body `(a . rest)` from `startBody`. -/
theorem body_walk {names : Array UInt64} {src : LeanExe.Bytes} {N t0 tc : Nat} {m0 M : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0) (hx : XExt m0 M)
    {lam : Nat} (hlam : NewIn m0 M lam) (hlk : kindByte (M.heap[lam]!).kind = K_CODE)
    {wseq : UInt64} {a rest : Datum} {σ : List Var} (hseq : DatumRep M.heap tc wseq (.pair a rest))
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hMk : Anchored M.heap M.top.toNat M.k)
    (hN : datumSize (.pair a rest) < N)
    (hlen : σ.length + datumSize (.pair a rest) < 2 ^ 24) (kwc : UInt64)
    (htr : (footList M.heap (fa M.heap wseq) a ++ footList M.heap (fb M.heap wseq) rest).Nodup) :
    ∃ n W', ReachOff names src n (startBody M (ref lam) wseq kwc) W' ∧
      BodyEnd t0 tc m0 M W' lam σ (2 + 32 * (datumCost a + datumCost rest))
        (footList M.heap (fa M.heap wseq) a ++ footList M.heap (fb M.heap wseq) rest)
        (expandList (.pair a rest)) := by
  have htc : tc ≤ M.top.toNat := le_trans hs0.tc_le hx.top
  by_cases h : 2 ≤ room M
  · obtain ⟨W, f, c, eW, hw, hfe, hroom, htop, hcM, hfM, hag, hl⟩ :=
      startBody_ok hx h htc hlam hlk hseq hsc hMk kwc htr
    rw [eW]
    obtain ⟨n, W', hr, he⟩ := list_walk (names := names) (src := src) IH hs0 rest a W f c M.k
      (fb M.heap wseq) σ hN hlen hw
    refine ⟨n, W', hr, he.inv, he.regs, he.top_le, he.noSyms, he.plain, ?_⟩
    have hUW : ∀ i, Used M.heap M.top.toNat i → Used W.heap W.top.toNat i := fun i hi => by
      by_cases e : i = lam
      · refine ⟨hi.1, by have := hi.2.1; omega, ?_⟩
        rw [e, hl]; show kindByte (M.heap[lam]!).kind ≠ 0; rw [hlk]; decide
      · exact ⟨hi.1, by have := hi.2.1; omega, by rw [hag i hi e]; exact hi.2.2⟩
    rcases he.out with ⟨h1, h2⟩ |
        ⟨es, p, hres, hx', hm', hk', hv', htop', hroom', hun', hch', hnd', hsub'⟩ |
        ⟨err, h1, h2, h3, h5, h6, h4⟩
    · exact Or.inl ⟨h1, by omega⟩
    · have hlU : Used M.heap M.top.toNat lam := hlam.2
      refine Or.inr (Or.inl ⟨es, p, ref c, hres, hx', hm', hk', hv', by omega, by omega,
        fun i hi hil => ?_, ?_, hch', hnd', fun j hj => ?_⟩)
      · rw [hun' i (hUW i hi) (fun e => hcM (e ▸ hi)) (fun e => hfM (e ▸ hi)), hag i hi hil]
      · rw [hun' lam (hUW lam hlU) (fun e => hcM (e ▸ hlU)) (fun e => hfM (e ▸ hlU)), hl]
      · rw [← hfe]; exact hsub' j hj
    · exact Or.inr (Or.inr ⟨err, h1, by omega, h3, h5, fun i hi => h6 i (hUW i hi), h4⟩)
  · have hS := startBody_spent hs0 hx (by omega) htc hlam hlk hseq kwc
    exact ⟨0, _, .refl _, hS.inv, hS.regs, hS.top_le, hS.noSyms, hS.plain,
      Or.inl ⟨hS.status, by omega⟩⟩

/-! ## The rules of `or` and `and` against the reference -/

theorem expandOr_more {t more : Datum} (h : more ≠ .nil) :
    expandOr (.pair t more) = pairRes F_OR (expand t) (expandOr more) := by
  rw [Demos.Scheme.Semantics.expandOr.eq_3 t more h]
  unfold pairRes coreE
  rcases expand t with e | x <;> rcases expandOr more with e' | y <;> rfl

theorem expandAnd_more {t more : Datum} (h : more ≠ .nil) :
    expandAnd (.pair t more) = pairRes F_AND (expand t) (expandAnd more) := by
  rw [Demos.Scheme.Semantics.expandAnd.eq_3 t more h]
  unfold pairRes coreE
  rcases expand t with e | x <;> rcases expandAnd more with e' | y <;> rfl

theorem flagMode_ne {flag : UInt64} : flagMode flag ≠ EXP_QQ ∧ flagMode flag ≠ EXPANDED ∧
    flagMode flag ≠ DONE ∧ flagMode flag ≠ EVAL ∧ flagMode flag ≠ RETURN ∧
    flagMode flag ≠ APPLY := by
  unfold flagMode
  split
  · decide
  · split <;> decide

theorem code_ne_zero {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h t N K σ w e) : (w == 0) = false := by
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
  rw [beq_eq_false_iff_ne]
  intro e
  have := tag_ref (i := i) (by omega)
  rw [e] at this
  exact absurd this (by decide)

theorem frame_ne_scope (sub n : UInt64) (hs : sub < 256) (hne : sub ≠ X_SCOPE) :
    mkKind K_FRAME sub n ≠ mkKind K_FRAME X_SCOPE 0 := by
  intro e
  have := congrArg subOf e
  rw [subOf_frame sub n hs, subOf_frame X_SCOPE 0] at this
  exact hne this

/-- From the machine of the first step at the start `m` that pushes a frame `X_OR` with the flag
`flag` over the rest `more` and expands the test `test`, the run reaches the end of the result of
the test, of the rest in the mode of the flag, and of the code of the rule of `and` or `or`. -/
theorem or_run {names : Array UInt64} {src : LeanExe.Bytes} {N t0 tc : Nat} {m : Machine}
    {d test more : Datum} {σ : List Var} (IH : XBelow N) (hs : XStart t0 tc m d σ)
    (flag : UInt64) (hflag : flag < 4294967296) {wt wm : UInt64}
    (ht : DatumRep m.heap tc wt test) (hm : DatumRep m.heap tc wm more)
    (hNt : datumSize test < N) (hNm : datumSize more < N)
    (hlt : σ.length + datumSize test < 2 ^ 24) (hlm : σ.length + datumSize more < 2 ^ 24)
    (hcost : 16 + 32 * (datumCost test + datumCost more) ≤ expCost d)
    (htr : (footList m.heap wt test ++ footList m.heap wm more).Nodup) :
    ∃ n m', ReachOff names src n
      { pushFrameN m X_OR flag wm 0 m.env with x := wt, mode := EXPAND } m' ∧
      XEnd t0 tc m m' σ (expCost d) (pairRes flag (expand test) (flagRes flag more)) ∧
      ∀ e, pairRes flag (expand test) (flagRes flag more) = .ok e → m'.status = 0 →
        Within (codeFoot m'.heap m'.val e)
          (footList m.heap wt test ++ footList m.heap wm more) := by
  have ht0 := hs.t0_pos
  have htc := hs.tc_le
  have X0 : XExt m m := XExt.refl hs.inv hs.live
  by_cases hsp : 0 < room m
  swap
  · have hS : Spent t0 m (pushFrameN m X_OR flag wm 0 m.env) :=
      (Spent.of_full X0 ht0 hs.noSyms (by omega) _ _ _ _ _).upd _ _ _ _ _ _
    exact ⟨0, _, .refl _, Spent.xendL (hS.upd wt _ _ _ EXPAND _)
      (by unfold expCost at hcost ⊢; omega)⟩
  generalize eP : pushFrameN m X_OR flag wm 0 m.env = P
  have nP := push_step X0 hsp (by decide) eP
    (FixedSlot.frame (by decide) hs.k (hm.anchored.mono fun _ hj => hj.mono htc) Anchored.zero
      hs.scope.anchored)
  have rP := nP.room
  have hf61 : Fresh m 0 < 2 ^ 61 := by have := nP.lt; omega
  have X2 : XExt m { P with x := wt, mode := EXPAND } :=
    nP.ext.upd wt P.env P.val P.nargs EXPAND P.k
  have hft : footList P.heap wt test = footList m.heap wt test := ht.footList_ext nP.ext htc
  have hfm : ∀ M : Machine, XExt m M → footList M.heap wm more = footList m.heap wm more :=
    fun M hM => hm.footList_ext hM htc
  have hst2 : XStart t0 tc { P with x := wt, mode := EXPAND } test σ :=
    hs.subNodup X2 (.dat (ht.ext X2 htc)) (fun _ => ht.ext X2 htc)
      (by show ScopeRep P.heap P.top.toNat P.env σ; rw [nP.env]; exact hs.scope.ext nP.ext)
      hlt (fun h => absurd (show EXPAND = EXP_QQ from h) (by decide))
      (by show (footList P.heap wt test).Nodup; rw [hft]; exact (List.nodup_append.mp htr).1)
      (by show Anchored _ _ P.k; rw [nP.k]; exact anchored_used nP.ext.inv nP.new.2)
  obtain ⟨n1, M3, hr1, he1, hl1⟩ := IH test hNt names src t0 tc _ σ _ hst2
    (modeResult_expand rfl test)
  have hc1 : room m + expCost test ≤ room { P with x := wt, mode := EXPAND } + expCost d := by
    show room m + _ ≤ room P + _; unfold expCost at *; omega
  suffices hcont : ∃ n mf, ReachOff names src n M3 mf ∧
      XEnd t0 tc m mf σ (expCost d) (pairRes flag (expand test) (flagRes flag more)) ∧
      ∀ e, pairRes flag (expand test) (flagRes flag more) = .ok e → mf.status = 0 →
        Within (codeFoot mf.heap mf.val e) (footList m.heap wt test ++ footList m.heap wm more) by
    obtain ⟨n', mf, hr', he', hl'⟩ := hcont
    exact ⟨n1 + n', mf, hr1.trans hr', he', hl'⟩
  refine XEnd.bindWith X2 he1 hc1 (fun err h => by simp [pairRes, h])
    (fun h0 _ _ h0' => absurd h0' h0) (fun _ h _ he => nomatch h.symm.trans he) ?_
  intro x hx1 hst3 hmode3 hk3 X3 hag3 hroom3 hcode3
  have hk3' : M3.k = ref (Fresh m 0) := by rw [hk3]; exact nP.k
  have hfU2 : Used P.heap P.top.toNat (Fresh m 0) := nP.new.2
  have hf3 : M3.heap[Fresh m 0]! = ⟨mkKind K_FRAME X_OR flag, m.k, wm, 0, m.env⟩ := by
    rw [hag3 _ hfU2, nP.slot]
  have hstep3 : step names src M3 =
      { setC M3 (ref (Fresh m 0)) M3.val with x := wm, env := m.env, mode := flagMode flag } :=
    (step_EXPANDED names src hmode3).trans (expandReturn_or0 hk3' hf61 hf3 hflag)
  have hfn3 : NewIn m M3 (Fresh m 0) :=
    nP.new.mono he1.top_le (by rw [hag3 _ hfU2])
  have hS4 : setC M3 (ref (Fresh m 0)) M3.val = { M3 with
      heap := M3.heap.set! (Fresh m 0) ⟨mkKind K_FRAME X_OR flag, m.k, wm, M3.val, m.env⟩ } := by
    rw [setC_eq _ hf61, hf3]
  generalize eM4 :
    { setC M3 (ref (Fresh m 0)) M3.val with x := wm, env := m.env, mode := flagMode flag } = M4
    at hstep3
  have X4 : XExt m M4 := by
    rw [← eM4, hS4]
    exact (X3.write hfn3 _ (NewKind.frame X_OR flag)
      (FixedSlot.setC ((X3.fixed _ hfn3).of_eq hf3) (code_anchored hcode3))).upd _ _ _ _ _ _
  have hmode4 : M4.mode = flagMode flag := by rw [← eM4]
  have henv4 : M4.env = m.env := by rw [← eM4]
  have hx4 : M4.x = wm := by rw [← eM4]
  have hsz3 : Fresh m 0 < M3.heap.size := lt_size_of_kind hfn3.2.2.2
  have hg4 : ∀ i, M4.heap[i]! = if i = Fresh m 0 then ⟨mkKind K_FRAME X_OR flag, m.k, wm, M3.val,
      m.env⟩ else M3.heap[i]! := fun i => by
    rw [← eM4, hS4]; exact set_get hsz3 _ i
  have htop4 : M4.top = M3.top := by rw [← eM4, hS4]
  have hroom4 : room M4 = room M3 := by rw [← eM4, hS4]; rfl
  have hst4 : XStart t0 tc M4 more σ :=
    hs.subNodup X4 (.dat (by rw [hx4]; exact hm.ext X4 htc))
      (fun _ => by rw [hx4]; exact hm.ext X4 htc)
      (by rw [henv4]; exact hs.scope.ext X4) hlm
      (fun h => absurd (hmode4.symm.trans h) flagMode_ne.1)
      (by rw [hx4, hfm M4 X4]; exact (List.nodup_append.mp htr).2.1)
      (by
        rw [show M4.k = M3.k by rw [← eM4]; rfl, hk3']
        refine anchored_used X4.inv ⟨hfn3.2.1, by rw [htop4]; exact hfn3.2.2.1, ?_⟩
        rw [hg4, ite_eq_left rfl]; show kindByte (mkKind K_FRAME X_OR flag) ≠ 0
        rw [kindByte_frame _ _ (by decide)]; decide)
  obtain ⟨n2, M5, hr2, he2, hl2⟩ := IH more hNm names src t0 tc M4 σ _ hst4
    (by rw [hmode4]; exact modeResult_flag flag _ more)
  have hc2 : room m + expCost more ≤ room M4 + expCost d := by
    rw [hroom4]; unfold expCost at *
    have : room { P with x := wt, mode := EXPAND } = room P := rfl
    omega
  suffices hcont : ∃ n mg, ReachOff names src n M5 mg ∧
      XEnd t0 tc m mg σ (expCost d) (pairRes flag (expand test) (flagRes flag more)) ∧
      ∀ e, pairRes flag (expand test) (flagRes flag more) = .ok e → mg.status = 0 →
        Within (codeFoot mg.heap mg.val e) (footList m.heap wt test ++ footList m.heap wm more) by
    obtain ⟨n'', mg, hr'', he'', hl''⟩ := hcont
    have hng : NoGc M3 := ⟨by rw [hmode3]; decide, by rw [hmode3]; decide, by rw [hmode3]; decide⟩
    refine ⟨1 + n2 + n'', mg, ?_, he'', hl''⟩
    exact ((hstep3 ▸ ReachOff.one hst3 (by rw [hmode3]; decide) hng).trans hr2).trans hr''
  refine XEnd.bindWith X4 he2 hc2 (fun err h => by simp [pairRes, hx1, h])
    (fun h0 _ _ h0' => absurd h0' h0) (fun _ h _ he => nomatch h.symm.trans he) ?_
  intro y hy hst5 hmode5 hk5 X5 hag5 hroom5 hcode5
  have hfU4 : Used M4.heap M4.top.toNat (Fresh m 0) := by
    refine ⟨hfn3.2.1, by rw [htop4]; exact hfn3.2.2.1, ?_⟩
    rw [hg4, ite_eq_left rfl]; exact (NewKind.frame X_OR flag).ne_zero
  have hk5' : M5.k = ref (Fresh m 0) := by
    rw [hk5, ← eM4, hS4]; exact hk3'
  have hf5 : M5.heap[Fresh m 0]! = ⟨mkKind K_FRAME X_OR flag, m.k, wm, M3.val, m.env⟩ := by
    rw [hag5 _ hfU4, hg4, ite_eq_left rfl]
  have hv3 := code_ne_zero hcode3
  have hstep5 := (step_EXPANDED names src hmode5).trans (expandReturn_or1 hk5' hf61 hf5 hflag hv3)
  have X5k : XExt m { M5 with k := m.k } := X5.upd M5.x M5.env M5.val M5.nargs M5.mode m.k
  have mvx : Moves m M3 { M5 with k := m.k }
      ({ P with x := wt, mode := EXPAND } : Machine).top.toNat
      (NewIn { P with x := wt, mode := EXPAND } M3) (fun i => i = Fresh m 0) := by
    refine ⟨X3, X5k, ?_, he1.top_le,
        fun i hi => ⟨⟨fun hu => hi.1 (X2.used hu), hi.2⟩, fun e => hi.1 (e ▸ hfU2)⟩,
        fun i e _ => ?_, fun i hi hS => ?_⟩
    · show M3.top.toNat ≤ M5.top.toNat; rw [← htop4]; exact he2.top_le
    · subst e; rw [hf3]
      exact Or.inr ⟨kindByte_frame X_OR flag (by decide),
        frame_ne_scope X_OR flag (by decide) (by decide)⟩
    · have hU4 : Used M4.heap M4.top.toNat i :=
        ⟨hi.1, by rw [htop4]; exact hi.2.1, by rw [hg4, ite_eq_right hS]; exact hi.2.2⟩
      show M5.heap[i]! = _
      rw [hag5 i hU4, hg4, ite_eq_right hS]
  have cx : XCode tc m { M5 with k := m.k } σ M3.val x := mvx.code htc hcode3
  have fx : codeFoot M5.heap M3.val x = codeFoot M3.heap M3.val x := mvx.foot htc hcode3
  have cy : XCode tc m { M5 with k := m.k } σ M5.val y :=
    Moves.code (S := fun _ => False) ⟨X5, X5k, le_rfl, he2.top_le,
      fun i hi => ⟨⟨fun hu => hi.1 (X4.used hu), hi.2⟩, id⟩, fun _ h => absurd h id,
      fun _ _ _ => rfl⟩ htc hcode5
  have hng5 : NoGc M5 := ⟨by rw [hmode5]; decide, by rw [hmode5]; decide, by rw [hmode5]; decide⟩
  have hone := ReachOff.one (names := names) (src := src) hst5 (by rw [hmode5]; decide) hng5
  rw [hstep5] at hone
  have hroom3' : room P ≤ room M3 + expCost test := hroom3
  by_cases h15 : 15 ≤ room M5
  · obtain ⟨Xc, -, rc, kc, cc, fcr⟩ := coreM_ok X5k htc h15 cx cy flag rfl
    have hres : pairRes flag (expand test) (flagRes flag more) = .ok (coreE flag x y) := by
      rw [hx1, hy]; rfl
    rw [hres]
    refine ⟨1, _, hone, XEnd.ok ht0 hs.noSyms (Xc.upd _ _ _ _ EXPANDED _) rfl kc ?_ cc, ?_⟩
    · show room m ≤ room (coreM flag { M5 with k := m.k } M3.val M5.val) + expCost d
      have : room { M5 with k := m.k } = room M5 := rfl
      unfold expCost at *; omega
    · intro e he _
      simp only [Except.ok.injEq] at he
      subst he
      show Within (codeFoot (coreM flag { M5 with k := m.k } M3.val M5.val).heap
        (coreM flag { M5 with k := m.k } M3.val M5.val).val _) _
      rw [fcr]
      show Within (codeFoot M5.heap M3.val x ++ codeFoot M5.heap M5.val y) _
      rw [fx]
      have l1 : Within (codeFoot M3.heap M3.val x) (footList m.heap wt test) := by
        rw [← hft]; exact LitsIn.within (hl1 x hx1 hst3)
      have l2 : Within (codeFoot M5.heap M5.val y) (footList m.heap wm more) := by
        rw [← hfm M4 X4, ← hx4]; exact LitsIn.within (hl2 y hy hst5)
      exact l1.append l2 htr
  · refine ⟨1, _, hone, Spent.xendL ((coreM_spent X5k ht0 hs.noSyms (by show room M5 < 15; omega)
      flag _ _).upd _ _ _ _ EXPANDED _) ?_⟩
    unfold expCost at *; omega

/-! ## The modes `EXP_OR` and `EXP_AND` -/

theorem flagRes_nil {flag : UInt64} (hf : flag = F_OR ∨ flag = F_AND) :
    flagRes flag .nil = .ok (.const (.datum (.bool (flag == F_AND)))) := by
  rcases hf with rfl | rfl
  · simp [flagRes, F_OR, F_AND, F_COND, Demos.Scheme.Semantics.expandOr.eq_1,
      Semantics.quoteCore]
  · simp [flagRes, F_AND, Demos.Scheme.Semantics.expandAnd.eq_1, Semantics.quoteCore]

theorem flagRes_one {flag : UInt64} (hf : flag = F_OR ∨ flag = F_AND) (t : Datum) :
    flagRes flag (.pair t .nil) = expand t := by
  rcases hf with rfl | rfl
  · simp [flagRes, F_OR, F_AND, F_COND, Demos.Scheme.Semantics.expandOr.eq_2]
  · simp [flagRes, F_AND, Demos.Scheme.Semantics.expandAnd.eq_2]

theorem flagRes_more {flag : UInt64} (hf : flag = F_OR ∨ flag = F_AND) {t more : Datum}
    (h : more ≠ .nil) :
    flagRes flag (.pair t more) = pairRes flag (expand t) (flagRes flag more) := by
  rcases hf with rfl | rfl
  · have e : flagRes F_OR = expandOr := by funext d; simp [flagRes, F_OR, F_AND, F_COND]
    rw [e]; exact expandOr_more h
  · have e : flagRes F_AND = expandAnd := by funext d; simp [flagRes, F_AND]
    rw [e]; exact expandAnd_more h

theorem flagRes_other {flag : UInt64} (hf : flag = F_OR ∨ flag = F_AND) {d : Datum}
    (h0 : d ≠ .nil) (hp : ∀ a b, d ≠ .pair a b) : flagRes flag d = .error .improper := by
  rcases hf with rfl | rfl <;> cases d <;> simp_all [flagRes, F_OR, F_AND, F_COND,
    Demos.Scheme.Semantics.expandOr, Demos.Scheme.Semantics.expandAnd]

/-- The modes `EXP_OR` and `EXP_AND`, for the flags `F_OR` and `F_AND`. -/
theorem orAnd_spec (flag : UInt64) (hf : flag = F_OR ∨ flag = F_AND) {N : Nat} {d : Datum}
    (IH : XBelow N) (hN : datumSize d = N) : XSpecMode (flagMode flag) d := by
  intro names src t0 tc m σ r hm hs hr
  have hstep : step names src m = expandOrAnd m flag := by
    rcases hf with rfl | rfl
    · exact step_EXP_OR names src (hm.trans (by decide))
    · exact step_EXP_AND names src (hm.trans (by decide))
  have hres : r = flagRes flag d := by
    rw [hm, modeResult_flag] at hr; exact (Option.some.inj hr).symm
  subst hres
  have hd := hs.datum (by rw [hm]; exact flagMode_ne.1)
  have hng : NoGc m := ⟨by rw [hm]; exact flagMode_ne.2.2.2.1,
    by rw [hm]; exact flagMode_ne.2.2.2.2.1, by rw [hm]; exact flagMode_ne.2.2.2.2.2⟩
  have hone := ReachOff.one (names := names) (src := src) hs.live
    (by rw [hm]; exact flagMode_ne.2.2.1) hng
  rw [hstep] at hone
  have hflag : flag < 4294967296 := by rcases hf with rfl | rfl <;> decide
  by_cases h0 : d = .nil
  · subst h0
    have e : expandOrAnd m flag = expanded (node m C_CONST (if flag == F_AND then TRUE else FALSE)
        0 0) (node m C_CONST (if flag == F_AND then TRUE else FALSE) 0 0).val := by
      simp only [expandOrAnd, nil_true hd, ↓reduceIte]
    rw [e] at hone
    refine ⟨1, _, hone, ?_⟩
    rw [flagRes_nil hf]
    refine ⟨xend_const hs _ (by simp only [expCost, datumCost]; omega) (fun H i => DatumRep.bool _)
      (Anchored.of_tag (by split <;> decide)),
      fun e he _ => ?_⟩
    simp only [Except.ok.injEq] at he
    subst he
    exact LitsIn.of_nil (by rw [codeFoot_const]; simp [Datum.compound])
  by_cases hp : ∃ t more, d = .pair t more
  · obtain ⟨t, more, rfl⟩ := hp
    obtain ⟨ht, hmore, hpw⟩ := pair_words hd
    have hlen := hs.len
    simp only [datumSize] at hN hlen
    by_cases hmn : more = .nil
    · subst hmn
      have e : expandOrAnd m flag = { m with x := fa m.heap m.x, mode := EXPAND } := by
        simp only [expandOrAnd, nil_false hd h0, hpw, nil_true hmore, ↓reduceIte,
          Bool.false_eq_true]
      rw [e] at hone
      obtain ⟨n1, M', hr1, he1, hl1⟩ := IH t (by omega) names src t0 tc
        { m with x := fa m.heap m.x, mode := EXPAND, loc := m.loc } σ _
        (xstart_regs hs _ EXPAND m.loc ht (by decide) (by omega)
          (footList_car_sublist m.heap m.x t .nil)) (modeResult_expand rfl t)
      refine ⟨1 + n1, M', hone.trans hr1, ?_⟩
      rw [flagRes_one hf]
      exact ⟨xend_pre _ _ _ (by simp only [expCost, datumCost]; omega) he1,
        fun e he h0 => (hl1 e he h0).mono fun j hj =>
          (footList_car_sublist m.heap m.x t .nil).subset hj⟩
    · have e : expandOrAnd m flag = { pushFrameN m X_OR flag (fb m.heap m.x) 0 m.env with
          x := fa m.heap m.x, mode := EXPAND } := by
        simp only [expandOrAnd, nil_false hd h0, hpw, nil_false hmore hmn, ↓reduceIte,
          Bool.false_eq_true]
      rw [e] at hone
      obtain ⟨n1, M', hr1, he1, hl1⟩ := or_run (names := names) (src := src) IH hs flag hflag ht
        hmore (by omega) (by omega) (by omega) (by omega)
        (by simp only [expCost, datumCost]; omega) (footList_parts_nodup hs.tree)
      refine ⟨1 + n1, M', hone.trans hr1, ?_⟩
      rw [flagRes_more hf hmn]
      exact ⟨he1, fun e he h0 => ((hl1 e he h0).mono fun j hj =>
        (footList_parts_sublist m.heap m.x t more).subset hj).litsIn⟩
  · have hp' : ∀ a b, d ≠ .pair a b := fun a b e => hp ⟨a, b, e⟩
    have e : expandOrAnd m flag = syntaxError m M_IMPROPER 0 := by
      simp only [expandOrAnd, nil_false hd h0, isPair_not hd hp', ↓reduceIte, Bool.false_eq_true]
    rw [e] at hone
    refine ⟨1, _, hone, ?_⟩
    rw [flagRes_other hf h0 hp']
    exact ⟨XEnd.error hs.t0_pos hs.noSyms (XExt.refl hs.inv hs.live) M_IMPROPER 0 (by decide) rfl
      (Nat.le_add_right _ _), fun _ he _ => by cases he⟩

theorem flagMode_or : flagMode F_OR = EXP_OR := by decide

theorem flagMode_and : flagMode F_AND = EXP_AND := by decide

/-- The first step of the form of a keyword whose rule continues in a mode: `expandStep` sets
`loc` and enters the mode with the rest of the form. -/
theorem form_mode {names : Array UInt64} {src : LeanExe.Bytes} {N t0 tc : Nat} {m : Machine}
    {s : Sym} {rest : Datum} {σ : List Var} {r : Except SyntaxError Expr} (IH : XBelow N)
    (hN : datumSize (.pair (.sym s) rest) = N) (hs : XStart t0 tc m (.pair (.sym s) rest) σ)
    (hm : m.mode = EXPAND) (mode l : UInt64) (hq : mode ≠ EXP_QQ)
    (hstep : step names src m = { { m with loc := l } with x := fb m.heap m.x, mode := mode })
    (hres : modeResult mode m.nargs rest = some r) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ (expCost (.pair (.sym s) rest)) r ∧
      ∀ e, r = .ok e → m'.status = 0 →
        LitsIn m'.heap m'.val e (FootIn m.heap m.x (.pair (.sym s) rest)) := by
  have hd := hs.datum (by rw [hm]; decide)
  obtain ⟨-, hrest, -⟩ := pair_words hd
  have hlen := hs.len
  simp only [datumSize] at hN hlen
  have hng : NoGc m := ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩
  have hone := ReachOff.one (names := names) (src := src) hs.live (by rw [hm]; decide) hng
  rw [hstep] at hone
  obtain ⟨n1, M', hr1, he1, hl1⟩ := IH rest (by omega) names src t0 tc
    { m with x := fb m.heap m.x, mode := mode, loc := l } σ r
    (xstart_regs hs _ mode l hrest hq (by omega) (footList_cdr_sublist m.heap m.x (.sym s) rest))
    hres
  exact ⟨1 + n1, M', hone.trans hr1, xend_pre _ _ _ (by simp only [expCost, datumCost]; omega) he1,
    fun e he h0 => (hl1 e he h0).mono fun j hj =>
      (footList_cdr_sublist m.heap m.x (.sym s) rest).subset hj⟩


/-! ## Tools for `cond` -/

theorem AllocsTo.push {t0 : Nat} {m M M' : Machine} {k : Nat} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : AllocsTo t0 m M M' k) (sub n b c d : UInt64) (hsub : sub < 65536) :
    AllocsTo t0 m M (pushFrameN M' sub n b c d) (k + 1) := by
  rcases h with ⟨hx, hr⟩ | ⟨hr, hs⟩
  · by_cases h0 : 0 < room M'
    · refine Or.inl ⟨(hx.alloc h0 (NewKind.frame sub n hsub) M'.k b c d).upd _ _ _ _ _ _, ?_⟩
      have := allocSlot_room hx.inv h0 (mkKind K_FRAME sub n) M'.k b c d
      show room (allocSlot M' _ _ _ _ _) + _ = _
      omega
    · exact Or.inr ⟨by omega,
        (Spent.of_fullK hx ht0 hns (by omega) _ _ _ _ _).upd _ _ _ _ _ _⟩
  · exact Or.inr ⟨by omega, hs.pushFrameN _ _ _ _ _⟩

theorem Spent.startBody {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (lam body kwc : UInt64) :
    Spent t0 m (Machine.startBody M lam body kwc) := by
  unfold Machine.startBody startList
  refine Spent.ite (fun _ => ?_) (fun _ => hs.syntaxError _ _)
  have h1 := (hs.node C_CHAIN 0 NONE 0).setC lam (node M C_CHAIN 0 NONE 0).val
  exact Spent.ite (fun _ => (h1.pushFrame _ _ _ _).upd _ _ _ _ EXPAND _)
    (fun _ => h1.upd _ _ _ _ EXPANDED _)

/-- `M'` keeps every slot in use at `M` in use, with its contents unless it is one of `S`. -/
structure Keeps (S : Nat → Prop) (M M' : Machine) : Prop where
  top : M.top.toNat ≤ M'.top.toNat
  used : ∀ i, Used M.heap M.top.toNat i → Used M'.heap M'.top.toNat i
  agree : ∀ i, Used M.heap M.top.toNat i → ¬ S i → M'.heap[i]! = M.heap[i]!

theorem Keeps.of_ext {S : Nat → Prop} {A B : Machine} (hx : XExt A B) : Keeps S A B :=
  ⟨hx.top, fun _ hi => hx.used hi, fun i hi _ => hx.agree i hi⟩

/-- The machine `M` with the slot `lam` cleared and the datum `x` to expand: the start of a walk
under an owner whose node `lam` the walk's first step rewrites. -/
def blank (M : Machine) (lam : Nat) (x : UInt64) : Machine :=
  { M with heap := M.heap.set! lam ⟨0, 0, 0, 0, 0⟩, x := x, mode := EXPAND }

theorem blank_start {t0 tc : Nat} {m M : Machine} {d d' : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (hx : XExt m M) {lam : Nat} (hlam : NewIn m M lam)
    (hlk : kindByte (M.heap[lam]!).kind = K_CODE) {w : UInt64} (hd : DatumRep M.heap tc w d')
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hlen : σ.length + datumSize d' < 2 ^ 24)
    (htr : (footList M.heap w d').Nodup) {f : Nat} (hkf : M.k = ref f)
    (hfU : Used M.heap M.top.toNat f) (hfl : f ≠ lam) :
    XStart t0 tc (blank M lam w) d' σ ∧ XExt (blank M lam w) M ∧ XExtK m (blank M lam w) ∧
      NewIn (blank M lam w) M lam ∧
      ∀ i, Used M.heap M.top.toNat i → i ≠ lam → Used (blank M lam w).heap M.top.toNat i := by
  have hM := hx.inv
  have hsz : lam < M.heap.size := lt_size_of_kind hlam.2.2.2
  have hg : ∀ i, (blank M lam w).heap[i]! = if i = lam then ⟨0, 0, 0, 0, 0⟩ else M.heap[i]! :=
    fun i => set_get hsz _ i
  have hU : ∀ i, Used (blank M lam w).heap (blank M lam w).top.toNat i ↔
      Used M.heap M.top.toNat i ∧ i ≠ lam := fun i => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hne : i ≠ lam := fun e => h3 (by rw [hg, ite_eq_left e]; rfl)
      exact ⟨⟨h1, h2, by rw [hg, ite_eq_right hne] at h3; exact h3⟩, hne⟩
    · rintro ⟨⟨h1, h2, h3⟩, hne⟩
      exact ⟨h1, h2, by rw [hg, ite_eq_right hne]; exact h3⟩
  have hag : ∀ i, Used (blank M lam w).heap (blank M lam w).top.toNat i →
      M.heap[i]! = (blank M lam w).heap[i]! := fun i hi => by
    rw [hg, ite_eq_right ((hU i).mp hi).2]
  have hinv : Inv (blank M lam w) :=
    (inv_set hM (not_free_of_kind hM (by rw [hlk]; decide)) (fun _ => rfl)).of_eq rfl rfl rfl rfl
      rfl rfl
  have hlamb : ¬ Used (blank M lam w).heap (blank M lam w).top.toNat lam :=
    fun h => ((hU lam).mp h).2 rfl
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap (blank M lam w).heap t := fun t ht i hi hk => by
    rw [hg, ite_eq_right]
    rintro rfl
    rcases hk with ⟨hk, -⟩ | hk
    · exact hk hlk
    · rw [hk] at hlk; exact absurd hlk (by decide)
  have X1 : XExt (blank M lam w) M :=
    ⟨hM, hx.live, le_rfl, hag, fun i hi => by
      have e : i = lam := by
        by_contra hne; exact hi.1 ((hU i).mpr ⟨hi.2, hne⟩)
      subst e; exact hx.kinds _ hlam, rfl⟩
  have X0 : XExtK m (blank M lam w) := by
    refine ⟨hinv, hx.live, hx.top, fun i hi => ?_, fun i hi => ?_,
      hx.regs.trans (show ExpRegs M (blank M lam w) from rfl)⟩
    · have hne : i ≠ lam := fun e => hlam.1 (e ▸ hi)
      rw [hg, ite_eq_right hne, hx.agree i hi]
    · have h2 := (hU i).mp hi.2
      rw [hg, ite_eq_right h2.2]
      exact (hx.kinds i ⟨hi.1, h2.1⟩).1
  have htc : tc ≤ M.top.toNat := le_trans hs.tc_le hx.top
  have hd' : DatumRep (blank M lam w).heap tc w d' := hd.same (hds tc htc)
  refine ⟨⟨hinv, hx.live, hs.t0_pos, hs.t0_le, htc, fun i h1 h2 => ?_, ?_, .dat hd', fun _ => hd',
    (hsc.same (hds _ le_rfl)), hlen, fun h => absurd (show EXPAND = EXP_QQ from h) (by decide),
    by
      show (footList (blank M lam w).heap w d').Nodup
      rw [hd.footList_same (hds tc htc)]; exact htr,
    by show Anchored _ _ M.k; rw [hkf]; exact anchored_used hinv ((hU f).mpr ⟨hfU, hfl⟩)⟩,
    X1, X0, ⟨hlamb, hlam.2⟩, fun i hi hne => (hU i).mpr ⟨hi, hne⟩⟩
  · by_cases e : i = lam
    · rw [hg, ite_eq_left e]; decide
    · rw [hg, ite_eq_right e]; exact hx.noSyms hs.t0_pos hs.noSyms i h1 h2
  · intro i j s hi hj
    have hsu := hs.syms.ext hx
    have hi' : SymAt M.heap M.top.toNat (ref i) i s :=
      hi.same (DataSame.of_agree fun k hk => hag k hk)
    have hj' : SymAt M.heap M.top.toNat (ref j) j s :=
      hj.same (DataSame.of_agree fun k hk => hag k hk)
    exact hsu i j s hi' hj'

/-- An extension of the machine `blank M lam w` in which `lam` is in use extends the start `m` of
`M`. -/
theorem XExt.unblank {m M W : Machine} {lam : Nat} {w : UInt64} (hx : XExt m M)
    (hlam : NewIn m M lam) (hW : XExt (blank M lam w) W) (hlW : Used W.heap W.top.toNat lam) :
    XExt m W := by
  have hM := hx.inv
  have hsz : lam < M.heap.size := lt_size_of_kind hlam.2.2.2
  have hg : ∀ i, (blank M lam w).heap[i]! = if i = lam then ⟨0, 0, 0, 0, 0⟩ else M.heap[i]! :=
    fun i => set_get hsz _ i
  have hub : ∀ i, Used M.heap M.top.toNat i → i ≠ lam → Used (blank M lam w).heap
      (blank M lam w).top.toNat i := fun i hi hne =>
    ⟨hi.1, hi.2.1, by show kindByte ((blank M lam w).heap[i]!).kind ≠ 0; rw [hg, ite_eq_right hne]
                      exact hi.2.2⟩
  have hUW : ∀ j, Used M.heap M.top.toNat j → Used W.heap W.top.toNat j := fun j hj => by
    by_cases e : j = lam
    · rw [e]; exact hlW
    · exact hW.used (hub j hj e)
  refine ⟨hW.inv, hW.live, le_trans hx.top hW.top, fun i hi => ?_, fun i hi => ?_,
    hx.regs.trans ((show ExpRegs M (blank M lam w) from rfl).trans hW.regs)⟩
  · have hne : i ≠ lam := fun e => hlam.1 (e ▸ hi)
    rw [hW.agree i (hub i (hx.used hi) hne), hg, ite_eq_right hne, hx.agree i hi]
  · by_cases hb : Used (blank M lam w).heap (blank M lam w).top.toNat i
    · have hz : kindByte ((blank M lam w).heap[lam]!).kind = 0 := by
        rw [hg, ite_eq_left rfl]; rfl
      have hne : i ≠ lam := fun e => by rw [e] at hb; exact hb.2.2 hz
      have hiM : Used M.heap M.top.toNat i :=
        ⟨hb.1, hb.2.1, by have := hb.2.2; rw [show (blank M lam w).heap[i]! = M.heap[i]! by
          rw [hg, ite_eq_right hne]] at this; exact this⟩
      have he : W.heap[i]! = M.heap[i]! := by rw [hW.agree i hb, hg, ite_eq_right hne]
      exact (hx.kinds i ⟨hi.1, hiM⟩).mono hUW he
    · exact hW.kinds i ⟨hb, hi.2⟩

/-- The slots that the steps from `m` allocated are fixed at an end `W` of a run from
`blank M lam w` that leaves the slots in use at the blank machine unchanged, keeps the slots in use
at `M` in use, and fixes the slots that it allocated. -/
theorem fixed_unblank {m M W : Machine} {lam : Nat} {w : UInt64} (hx : XExt m M)
    (hag : ∀ i, Used (blank M lam w).heap (blank M lam w).top.toNat i →
      W.heap[i]! = (blank M lam w).heap[i]!)
    (hfix : ∀ i, NewIn (blank M lam w) W i → SlotFixed W.heap W.top.toNat i)
    (hUW : ∀ j, Used M.heap M.top.toNat j → Used W.heap W.top.toNat j) :
    ∀ i, NewIn m W i → SlotFixed W.heap W.top.toNat i := by
  have hM := hx.inv
  intro i hi
  by_cases hb : Used (blank M lam w).heap (blank M lam w).top.toNat i
  · have hne : i ≠ lam := fun e => by
      rw [e] at hb
      have hsz : lam < M.heap.size := lt_size_of_top hM hb.1 hb.2.1
      have hz : kindByte ((M.heap.set! lam ⟨0, 0, 0, 0, 0⟩)[lam]!).kind = 0 := by
        rw [set_get hsz, ite_eq_left rfl]; rfl
      exact hb.2.2 hz
    have he : (blank M lam w).heap[i]! = M.heap[i]! := by
      show (M.heap.set! lam _)[i]! = _
      by_cases hsz : lam < M.heap.size
      · rw [set_get hsz, ite_eq_right hne]
      · rw [set_get_out hsz]
    have hiM : Used M.heap M.top.toNat i :=
      ⟨hb.1, hb.2.1, by have := hb.2.2; rw [he] at this; exact this⟩
    have hn : ¬ Used m.heap m.top.toNat i := hi.1
    exact (hx.kinds i ⟨hn, hiM⟩).2.mono hUW (by rw [hag i hb, he])
  · exact hfix i ⟨hb, hi.2⟩

/-! ## `cond` against the reference -/

/-- The result of a clause `(test sequence)` before the clauses `more`: the first error, or
`(if test (begin sequence) (cond more))`. -/
def ifRes (rt : Except SyntaxError Expr) (rb : Except SyntaxError (List Expr × Expr))
    (rm : Except SyntaxError Expr) : Except SyntaxError Expr :=
  match rt, rb, rm with
  | .ok x, .ok (cs, l), .ok y => .ok (.ite x (Semantics.beginCore cs l) y)
  | .error e, _, _ => .error e
  | _, .error e, _ => .error e
  | _, _, .error e => .error e

/-- The result of the `else` clause, or of a `begin`, from its sequence. -/
def beginRes (rb : Except SyntaxError (List Expr × Expr)) : Except SyntaxError Expr :=
  match rb with
  | .ok (cs, l) => .ok (Semantics.beginCore cs l)
  | .error e => .error e

theorem expandCond_nil : expandCond .nil = .ok (.const .unspecified) := by
  rw [Demos.Scheme.Semantics.expandCond.eq_1]

theorem seq_cases (seq : Datum) : seq = .nil ∨ (∃ s r, seq = .pair (.sym s) r) ∨
    ((seq = .nil → False) ∧ ∀ s r, seq = .pair (.sym s) r → False) := by
  cases seq with
  | nil => exact Or.inl rfl
  | pair a r =>
    cases a with
    | sym s => exact Or.inr (Or.inl ⟨s, r, rfl⟩)
    | _ => exact Or.inr (Or.inr ⟨by simp, by simp⟩)
  | _ => exact Or.inr (Or.inr ⟨by simp, by simp⟩)

theorem expandCond_else_one (seq : Datum) :
    expandCond (.pair (.pair (.sym (kw "else")) seq) .nil) =
      beginRes (expandBody (kw "cond") seq) := by
  rcases seq_cases seq with rfl | ⟨s, r, rfl⟩ | ⟨h1, h2⟩
  · rw [Demos.Scheme.Semantics.expandCond.eq_2]
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold beginRes
    rcases expandBody (kw "cond") Datum.nil with e | ⟨cs, l⟩ <;> rfl
  · rw [Demos.Scheme.Semantics.expandCond.eq_3]
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold beginRes
    rcases expandBody (kw "cond") (.pair (.sym s) r) with e | ⟨cs, l⟩ <;> rfl
  · rw [Demos.Scheme.Semantics.expandCond.eq_4 _ _ _ h1 h2]
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold beginRes
    rcases expandBody (kw "cond") seq with e | ⟨cs, l⟩ <;> rfl

theorem expandCond_else_more {seq more : Datum} (h : more ≠ .nil) :
    expandCond (.pair (.pair (.sym (kw "else")) seq) more) = .error (.badForm (kw "cond")) := by
  have hm : (more == .nil) = false := by simpa using h
  rcases seq_cases seq with rfl | ⟨s, r, rfl⟩ | ⟨h1, h2⟩
  · rw [Demos.Scheme.Semantics.expandCond.eq_2]
    simp only [beq_self_eq_true, hm, Bool.false_eq_true, ↓reduceIte]
  · rw [Demos.Scheme.Semantics.expandCond.eq_3]
    simp only [beq_self_eq_true, hm, Bool.false_eq_true, ↓reduceIte]
  · rw [Demos.Scheme.Semantics.expandCond.eq_4 _ _ _ h1 h2]
    simp only [beq_self_eq_true, hm, Bool.false_eq_true, ↓reduceIte]

theorem expandCond_test_nil {test more : Datum} (ht : test ≠ .sym (kw "else")) :
    expandCond (.pair (.pair test .nil) more) = pairRes F_COND (expand test) (expandCond more) := by
  rw [Demos.Scheme.Semantics.expandCond.eq_2]
  have hte : (test == .sym (kw "else")) = false := by simpa using ht
  simp only [hte, Bool.false_eq_true, ↓reduceIte]
  unfold pairRes coreE
  rcases expand test with e | x <;> rcases expandCond more with e' | y <;> rfl

theorem expandCond_arrow {test rest more : Datum} (ht : test ≠ .sym (kw "else")) :
    expandCond (.pair (.pair test (.pair (.sym (kw "=>")) rest)) more) =
      .error (.unsupported (kw "=>")) := by
  rw [Demos.Scheme.Semantics.expandCond.eq_3]
  have hte : (test == .sym (kw "else")) = false := by simpa using ht
  simp only [hte, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

theorem expandCond_if {test seq more : Datum} (ht : test ≠ .sym (kw "else")) (h0 : seq ≠ .nil)
    (ha : ∀ r, seq ≠ .pair (.sym (kw "=>")) r) :
    expandCond (.pair (.pair test seq) more) =
      ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more) := by
  have hte : (test == .sym (kw "else")) = false := by simpa using ht
  rcases seq_cases seq with rfl | ⟨s, r, rfl⟩ | ⟨h1, h2⟩
  · exact absurd rfl h0
  · rw [Demos.Scheme.Semantics.expandCond.eq_3]
    have hs : (s == kw "=>") = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact ha r rfl
    simp only [hte, hs, Bool.false_eq_true, ↓reduceIte]
    unfold ifRes
    rcases expand test with e | x <;>
      rcases expandBody (kw "cond") (.pair (.sym s) r) with e' | ⟨cs, l⟩ <;>
      rcases expandCond more with e'' | y <;> rfl
  · rw [Demos.Scheme.Semantics.expandCond.eq_4 _ _ _ h1 h2]
    simp only [hte, Bool.false_eq_true, ↓reduceIte]
    unfold ifRes
    rcases expand test with e | x <;> rcases expandBody (kw "cond") seq with e' | ⟨cs, l⟩ <;>
      rcases expandCond more with e'' | y <;> rfl

theorem expandCond_bad {d : Datum} (h0 : d ≠ .nil)
    (hp : ∀ test seq more, d ≠ .pair (.pair test seq) more) :
    expandCond d = .error (.badForm (kw "cond")) :=
  Demos.Scheme.Semantics.expandCond.eq_5 d h0 (fun t s m e => hp t s m e)

theorem datumKw_else (d : Datum) : (datumKw d == KW_ELSE) = (d == .sym (kw "else")) := by
  cases d with
  | sym s =>
    simp only [datumKw]
    by_cases h : s = kw "else"
    · subst h; rw [kwCode_else]; simp
    · have h1 : (kwCode s == KW_ELSE) = false := by
        rw [beq_eq_false_iff_ne]; exact fun e => h (kwCode_eq_else e)
      rw [h1]; simp [h]
  | _ => simp [datumKw, KW_ELSE]

theorem arrow_test {h : Array Slot} {t : Nat} {w : UInt64} {seq : Datum} (hd : DatumRep h t w seq) :
    (isPair h w && keywordOf h (fa h w) == KW_ARROW) = true ↔
      ∃ r, seq = .pair (.sym (kw "=>")) r := by
  cases seq with
  | pair a r =>
    obtain ⟨ha, -, hp⟩ := pair_words hd
    rw [hp, keywordOf_datum ha, Bool.true_and]
    constructor
    · intro e
      cases a with
      | sym s =>
        simp only [datumKw, beq_iff_eq] at e
        exact ⟨r, by rw [kwCode_eq_arrow e]⟩
      | _ => simp [datumKw, KW_ARROW] at e
    · rintro ⟨r', e⟩
      cases e
      simp [datumKw, kwCode_arrow]
  | _ =>
    rw [isPair_not hd (by simp)]
    simp

/-- The words of a pair of the program's text stay in an extension. -/
theorem pair_ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat) {w : UInt64}
    {a d : Datum} (hd : DatumRep m.heap tc w (.pair a d)) :
    fa M.heap w = fa m.heap w ∧ fb M.heap w = fb m.heap w := by
  obtain ⟨j, nj, hoj, hkj, -, -⟩ := hd.pair_inv
  have hjU : Used m.heap m.top.toNat j :=
    (hoj.used (by rw [hkj, kindByte_mkKind (by decide) (by decide)]; decide)).mono htc
  rw [hoj.1, fa_at _ hoj.lt, fa_at _ hoj.lt, fb_at _ hoj.lt, fb_at _ hoj.lt, hx.agree j hjU]
  exact ⟨rfl, rfl⟩

/-! ## The `else` clause -/

/-- From the machine of the first step at the start `m` of a last clause `(else . seq)`, which
allocates a node `C_LAMBDA` to hold the sequence and a frame `X_BEGIN` and starts the walk of the
sequence, the run reaches the end of the result of `begin` with the sequence. -/
theorem else_run {names : Array UInt64} {src : LeanExe.Bytes} {N t0 tc : Nat} {m : Machine}
    {d seq : Datum} {σ : List Var} (IH : XBelow N) (hs : XStart t0 tc m d σ) {wseq : UInt64}
    (hseq : DatumRep m.heap tc wseq seq) (hN : datumSize seq < N)
    (hlen : σ.length + datumSize seq < 2 ^ 24) (hcost : 6 + 32 * datumCost seq ≤ expCost d)
    (htr : (footList m.heap wseq seq).Nodup) :
    ∃ n m', ReachOff names src n
      (startBody (pushFrame (node m C_LAMBDA 0 0 NONE) X_BEGIN (node m C_LAMBDA 0 0 NONE).val
        KW_COND 0) (node m C_LAMBDA 0 0 NONE).val wseq KW_COND) m' ∧
      XEnd t0 tc m m' σ (expCost d) (beginRes (expandBody (kw "cond") seq)) ∧
      ∀ e, beginRes (expandBody (kw "cond") seq) = .ok e → m'.status = 0 →
        Within (codeFoot m'.heap m'.val e) (footList m.heap wseq seq) := by
  have ht0 := hs.t0_pos
  have htc := hs.tc_le
  have X0 : XExt m m := XExt.refl hs.inv hs.live
  have hdc := datumCost_pos seq
  by_cases h2 : 2 ≤ room m
  swap
  · have hA : AllocsTo t0 m m (pushFrameN (node m C_LAMBDA 0 0 NONE) X_BEGIN 0
        (node m C_LAMBDA 0 0 NONE).val KW_COND 0) 2 :=
      ((AllocsTo.refl X0).node ht0 hs.noSyms C_LAMBDA 0 0 NONE (by decide)).push ht0 hs.noSyms
        X_BEGIN 0 _ KW_COND 0 (by decide)
    have hS : Spent t0 m (pushFrame (node m C_LAMBDA 0 0 NONE) X_BEGIN
        (node m C_LAMBDA 0 0 NONE).val KW_COND 0) := by
      rw [pushFrame_n]; exact hA.spent (by omega)
    exact ⟨0, _, .refl _, Spent.xendL (Spent.startBody hS _ _ _)
      (by unfold expCost at hcost ⊢; omega)⟩
  generalize e1 : node m C_LAMBDA 0 0 NONE = M1
  have n1 := node_step X0 (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.none)
  have r1 := n1.room
  generalize e2 : pushFrame M1 X_BEGIN M1.val KW_COND 0 = M2
  rw [pushFrame_n] at e2
  have n2 := push_step n1.ext (by omega) (by decide) e2
    (FixedSlot.mk' (FixedKind.frame _ _) (fun _ => by rw [n1.k]; exact n1.ext.anchored hs.k)
      (fun _ => n1.aval) (fun h => absurd h (by unfold Traced; decide)) (fun _ => Anchored.zero))
  have r2 := n2.room
  have hlam : NewIn m M2 (Fresh m 0) := n1.new.mono n2.ext1.top (by
    rw [n2.other _ (fun e => n2.fresh (e ▸ n1.new.2))])
  have hlamv : M1.val = ref (Fresh m 0) := n1.val
  have hl2 : M2.heap[Fresh m 0]! = ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ := by
    rw [n2.other _ (fun e => n2.fresh (e ▸ n1.new.2)), n1.slot]
  have hlk : kindByte (M2.heap[Fresh m 0]!).kind = K_CODE := by
    rw [hl2]; exact kindByte_codeKind _ (by decide)
  have hfb61 : Fresh M1 0 < 2 ^ 61 := by have := n2.lt; omega
  have hseq2 : DatumRep M2.heap tc wseq seq := hseq.ext n2.ext htc
  have hsc2 : ScopeRep M2.heap M2.top.toNat M2.env σ := by
    rw [n2.env, n1.env]; exact hs.scope.ext n2.ext
  rw [hlamv]
  by_cases hp : ∃ a r, seq = .pair a r
  swap
  · have hp' : ∀ a r, seq ≠ .pair a r := fun a r e => hp ⟨a, r, e⟩
    have e : startBody M2 (ref (Fresh m 0)) wseq KW_COND = syntaxError M2 M_BADFORM KW_COND := by
      unfold startBody; rw [isPair_not hseq2 hp']; rfl
    rw [e, expandBody_bad hp']
    exact ⟨0, _, .refl _, XEnd.error ht0 hs.noSyms n2.ext M_BADFORM KW_COND (by decide)
      ⟨rfl, kwCode_cond.symm⟩ (by omega), fun _ he _ => by simp [beginRes] at he⟩
  obtain ⟨a, r, rfl⟩ := hp
  obtain ⟨hda, hdr, -⟩ := pair_words hseq
  have hfe : footList M2.heap (fa M2.heap wseq) a ++ footList M2.heap (fb M2.heap wseq) r =
      footList m.heap (fa m.heap wseq) a ++ footList m.heap (fb m.heap wseq) r := by
    rw [(pair_ext n2.ext htc hseq).1, (pair_ext n2.ext htc hseq).2, hda.footList_ext n2.ext htc,
      hdr.footList_ext n2.ext htc]
  obtain ⟨nb, W', hrb, hb⟩ := body_walk (names := names) (src := src) IH hs n2.ext hlam hlk hseq2
    hsc2 (by rw [n2.k]; exact anchored_used n2.ext.inv n2.new.2) hN hlen KW_COND
    (by rw [hfe]; exact footList_parts_nodup htr)
  rcases hb.out with ⟨hst, hlt⟩ | ⟨es, p, cw, hres, hxW, hmW, hkW, hvW, htopW, hroomW, hagW, hlW,
      hchW, hfW⟩ | ⟨err, hres, hroomE, hag, hfixE, -, hsyn⟩
  · exact ⟨nb, W', hrb, ⟨hb.inv, hb.regs, hb.top_le, hb.noSyms, hb.plain,
      Or.inl ⟨hst, by unfold expCost at hcost ⊢; simp only [datumCost] at hcost; omega⟩⟩,
      fun _ _ h0 => absurd (hst.symm.trans h0) (by decide)⟩
  · have hfr : M2.k = ref (Fresh M1 0) := n2.k
    have hfU : Used M2.heap M2.top.toNat (Fresh M1 0) := n2.new.2
    have hlf : Fresh M1 0 ≠ Fresh m 0 := fun e => n2.fresh (by
      rw [e]; exact n1.new.2)
    have hfW : W'.heap[Fresh M1 0]! =
        ⟨mkKind K_FRAME X_BEGIN 0, m.k, ref (Fresh m 0), KW_COND, 0⟩ := by
      rw [hagW _ hfU hlf, n2.slot, n1.k, hlamv]
    have hl61 : Fresh m 0 < 2 ^ 61 := by have := n1.lt; omega
    have hcnt : countOf (slotAt W'.heap (ref (Fresh m 0))).kind = 0 := by
      rw [slotAt_ref _ hl61, hlW, hl2]; show countOf (codeKind C_LAMBDA) = 0; decide
    have hcw : fc W'.heap (ref (Fresh m 0)) = cw := by rw [fc_at _ hl61, hlW]
    have hstep := (step_EXPANDED names src hmW).trans
      (expandReturn_begin (hkW.trans hfr) hfb61 hfW hcnt)
    rw [hcw] at hstep
    have hng : NoGc W' := ⟨by rw [hmW]; decide, by rw [hmW]; decide, by rw [hmW]; decide⟩
    have hone := ReachOff.one (names := names) (src := src) hxW.live (by rw [hmW]; decide) hng
    rw [hstep] at hone
    have hrall := hrb.trans hone
    have hroomW' : room M2 ≤ room W' + (2 + 32 * (datumCost a + datumCost r)) := hroomW
    simp only [datumCost] at hcost
    cases p
    · have hv : (W'.val == LISTIMPROPER) = true := by rw [hvW]; rfl
      simp only [hv, ↓reduceIte] at hrall
      refine ⟨_, _, hrall, ?_⟩
      rw [(expandBody_of_list (k := kw "cond")).2.1 es hres]
      exact ⟨XEnd.error ht0 hs.noSyms hxW M_BADFORM KW_COND (by decide) ⟨rfl, kwCode_cond.symm⟩
        (by omega), fun _ he _ => by simp [beginRes] at he⟩
    · have hv : (W'.val == LISTIMPROPER) = false := by rw [hvW]; rfl
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hrall
      refine ⟨_, _, hrall, ?_⟩
      obtain ⟨cs, l, rfl, hbody⟩ := (expandBody_of_list (k := kw "cond")).2.2 es hres
      rw [hbody]
      have Xk : XExt m { W' with k := m.k } := hxW.upd W'.x W'.env W'.val W'.nargs W'.mode m.k
      by_cases hr2 : 2 ≤ room W'
      · obtain ⟨Xb, -, rb, kb, -, cb, fB⟩ := begin_ok Xk htc hr2 hchW rfl
        refine ⟨XEnd.ok ht0 hs.noSyms (Xb.upd _ _ _ _ EXPANDED _) rfl kb ?_ cb, ?_⟩
        · show room m ≤ room (Machine.beginCore { W' with k := m.k } cw) + _
          have : room { W' with k := m.k } = room W' := rfl
          unfold expCost at hcost ⊢; omega
        · intro e he _
          simp only [beginRes, Except.ok.injEq] at he
          subst he
          show Within (codeFoot (Machine.beginCore { W' with k := m.k } cw).heap
            (Machine.beginCore { W' with k := m.k } cw).val _) _
          rw [fB]
          have hfW' : Within (chainFoot W'.heap cw (cs ++ [l]))
              (footList m.heap (fa m.heap wseq) a ++ footList m.heap (fb m.heap wseq) r) := by
            rw [← hfe]; exact hfW
          exact hfW'.mono fun j hj => (footList_parts_sublist _ _ _ _).subset hj
      · exact Spent.xendL ((begin_spent Xk ht0 hs.noSyms (show room W' < 2 by omega) cw).upd _ _ _ _
          EXPANDED _) (by unfold expCost at hcost ⊢; omega)
  · refine ⟨nb, W', hrb, ⟨hb.inv, hb.regs, hb.top_le, hb.noSyms, hb.plain,
      Or.inr (Or.inr ⟨err, ?_, ?_, hag, hfixE, hsyn⟩)⟩, fun _ he _ => ?_⟩
    · rw [(expandBody_of_list (k := kw "cond")).1 err hres]; rfl
    · simp only [datumCost] at hcost; omega
    · rw [(expandBody_of_list (k := kw "cond")).1 err hres] at he; simp [beginRes] at he

/-! ## A clause with a sequence -/

theorem Keeps.comp {S : Nat → Prop} {A B C : Machine} (h1 : Keeps S A B) (h2 : Keeps S B C) :
    Keeps S A C :=
  ⟨le_trans h1.top h2.top, fun i hi => h2.used i (h1.used i hi), fun i hi hn => by
    rw [h2.agree i (h1.used i hi) hn, h1.agree i hi hn]⟩

theorem Keeps.same {S : Nat → Prop} {M M' : Machine} (hh : M'.heap = M.heap) (ht : M'.top = M.top) :
    Keeps S M M' :=
  ⟨by rw [ht], fun i hi => by rw [hh, ht]; exact hi, fun i _ _ => by rw [hh]⟩

theorem Keeps.of_sub {S : Nat → Prop} {M M' : Machine} (ht : M.top.toNat ≤ M'.top.toNat)
    (hag : ∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) : Keeps S M M' :=
  ⟨ht, fun i hi => ⟨hi.1, by have := hi.2.1; omega, by rw [hag i hi]; exact hi.2.2⟩,
    fun i hi _ => hag i hi⟩

/-- The machine after the first step of a clause `(test . seq)` with a sequence: three chain cells,
the node `C_IF`, and the frame `X_CONDIF` over the clauses, with the test to expand. -/
def condIfStart (m : Machine) : Machine :=
  let m1 := node m C_CHAIN 0 NONE 0
  let m2 := node m1 C_CHAIN 0 m1.val 0
  let m3 := node m2 C_CHAIN 0 m2.val 0
  let m4 := node m3 C_IF m3.val 0 0
  let m5 := pushFrameN m4 X_CONDIF 0 m.x m4.val m4.env
  { m5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND }

/-- From the machine of the first step at the start `m` of a clause `(test . seq)` with a
sequence, the run reaches the end of the result of the test, the `begin` of the sequence, and the
remaining clauses `more`. -/
theorem condIf_run {names : Array UInt64} {src : LeanExe.Bytes} {N t0 tc : Nat} {m : Machine}
    {test seq more : Datum} {σ : List Var} (IH : XBelow N)
    (hs : XStart t0 tc m (.pair (.pair test seq) more) σ)
    (hd : DatumRep m.heap tc m.x (.pair (.pair test seq) more))
    (hN : datumSize (.pair (.pair test seq) more) = N) (hseq0 : seq ≠ .nil) :
    ∃ n m', ReachOff names src n (condIfStart m) m' ∧
      XEnd t0 tc m m' σ (expCost (.pair (.pair test seq) more))
        (ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more)) ∧
      ∀ e, ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more) = .ok e →
        m'.status = 0 →
          LitsIn m'.heap m'.val e (FootIn m.heap m.x (.pair (.pair test seq) more)) := by
  have ht0 := hs.t0_pos
  have htc := hs.tc_le
  have X0 : XExt m m := XExt.refl hs.inv hs.live
  obtain ⟨hcl, hmore, hpl⟩ := pair_words hd
  obtain ⟨htest, hseqw, hpc⟩ := pair_words hcl
  have hlen := hs.len
  simp only [datumSize] at hN hlen
  have hcost : expCost (.pair (.pair test seq) more) =
      32 * (datumCost test + datumCost seq + datumCost more + 2) := by
    simp only [expCost, datumCost]; omega
  rw [hcost]
  have hdt := datumCost_pos test
  have hds := datumCost_pos seq
  have hdm := datumCost_pos more
  dsimp only [condIfStart]
  generalize e1 : node m C_CHAIN 0 NONE 0 = M1
  generalize e2 : node M1 C_CHAIN 0 M1.val 0 = M2
  generalize e3 : node M2 C_CHAIN 0 M2.val 0 = M3
  generalize e4 : node M3 C_IF M3.val 0 0 = M4
  generalize e5 : pushFrameN M4 X_CONDIF 0 m.x M4.val M4.env = M5
  by_cases h5 : 5 ≤ room m
  swap
  · have hA : AllocsTo t0 m m M5 5 := by
      rw [← e5, ← e4, ← e3, ← e2, ← e1]
      exact (((((AllocsTo.refl X0).node ht0 hs.noSyms C_CHAIN _ _ _ (by decide)).node ht0
        hs.noSyms C_CHAIN _ _ _ (by decide)).node ht0 hs.noSyms C_CHAIN _ _ _ (by decide)).node
        ht0 hs.noSyms C_IF _ _ _ (by decide)).push ht0 hs.noSyms X_CONDIF _ _ _ _ (by decide)
    exact ⟨0, _, .refl _, Spent.xendL ((hA.spent (by omega)).upd _ _ _ _ EXPAND _) (by omega)⟩
  have n1 := node_step X0 (by omega) (by decide) e1
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  have r1 := n1.room
  have n2 := node_step n1.ext (by omega) (by decide) e2
    (FixedSlot.code (by decide) Anchored.zero n1.aval Anchored.zero)
  have r2 := n2.room
  have n3 := node_step n2.ext (by omega) (by decide) e3
    (FixedSlot.code (by decide) Anchored.zero n2.aval Anchored.zero)
  have r3 := n3.room
  have n4 := node_step n3.ext (by omega) (by decide) e4
    (FixedSlot.code (by decide) n3.aval Anchored.zero Anchored.zero)
  have r4 := n4.room
  have n5 := push_step n4.ext (by omega) (by decide) e5
    (FixedSlot.frame (by decide) (by rw [n4.k, n3.k, n2.k, n1.k]; exact n4.ext.anchored hs.k)
      (n4.ext.anchored (hd.anchored.mono fun _ hj => hj.mono htc)) n4.aval
      (by rw [n4.env, n3.env, n2.env, n1.env]; exact n4.ext.anchored hs.scope.anchored))
  have r5 := n5.room
  set c3 := Fresh m 0 with hc3
  set c2 := Fresh M1 0 with hc2
  set c1 := Fresh M2 0 with hc1
  set fi := Fresh M3 0 with hfi
  set f := Fresh M4 0 with hf
  have u31 : Used M1.heap M1.top.toNat c3 := n1.new.2
  have u32 := n2.ext1.used u31
  have u33 := n3.ext1.used u32
  have u34 := n4.ext1.used u33
  have u22 : Used M2.heap M2.top.toNat c2 := n2.new.2
  have u23 := n3.ext1.used u22
  have u24 := n4.ext1.used u23
  have u13 : Used M3.heap M3.top.toNat c1 := n3.new.2
  have u14 := n4.ext1.used u13
  have ui4 : Used M4.heap M4.top.toNat fi := n4.new.2
  have d32 : c3 ≠ c2 := fun e => n2.fresh (by rw [← hc2, ← e]; exact u31)
  have d31 : c3 ≠ c1 := fun e => n3.fresh (by rw [← hc1, ← e]; exact u32)
  have d3i : c3 ≠ fi := fun e => n4.fresh (by rw [← hfi, ← e]; exact u33)
  have d3f : c3 ≠ f := fun e => n5.fresh (by rw [← hf, ← e]; exact u34)
  have d21 : c2 ≠ c1 := fun e => n3.fresh (by rw [← hc1, ← e]; exact u22)
  have d2i : c2 ≠ fi := fun e => n4.fresh (by rw [← hfi, ← e]; exact u23)
  have d2f : c2 ≠ f := fun e => n5.fresh (by rw [← hf, ← e]; exact u24)
  have d1i : c1 ≠ fi := fun e => n4.fresh (by rw [← hfi, ← e]; exact u13)
  have d1f : c1 ≠ f := fun e => n5.fresh (by rw [← hf, ← e]; exact u14)
  have dif : fi ≠ f := fun e => n5.fresh (by rw [← hf, ← e]; exact ui4)
  have g3 : M5.heap[c3]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [n5.other _ d3f, n4.other _ d3i, n3.other _ d31, n2.other _ d32, n1.slot]
  have g2 : M5.heap[c2]! = ⟨codeKind C_CHAIN, 0, ref c3, 0, 0⟩ := by
    rw [n5.other _ d2f, n4.other _ d2i, n3.other _ d21, n2.slot, n1.val]
  have g1 : M5.heap[c1]! = ⟨codeKind C_CHAIN, 0, ref c2, 0, 0⟩ := by
    rw [n5.other _ d1f, n4.other _ d1i, n3.slot, n2.val]
  have gi : M5.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by
    rw [n5.other _ dif, n4.slot, n3.val]
  have henv4 : M4.env = m.env := by rw [n4.env, n3.env, n2.env, n1.env]
  have gf : M5.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 0, m.k, m.x, ref fi, m.env⟩ := by
    rw [n5.slot, n4.k, n3.k, n2.k, n1.k, n4.val, henv4]
  have hk5 : M5.k = ref f := n5.k
  have v3 : NewIn m M5 c3 := n1.new.mono (le_trans n2.ext1.top (le_trans n3.ext1.top
    (le_trans n4.ext1.top n5.ext1.top))) (by rw [g3, n1.slot])
  have v2 : NewIn m M5 c2 := n2.new.mono (le_trans n3.ext1.top (le_trans n4.ext1.top
    n5.ext1.top)) (by rw [g2, n2.slot, n1.val])
  have v1 : NewIn m M5 c1 := n3.new.mono (le_trans n4.ext1.top n5.ext1.top)
    (by rw [g1, n3.slot, n2.val])
  have vi : NewIn m M5 fi := n4.new.mono n5.ext1.top (by rw [gi, n4.slot, n3.val])
  have vf : NewIn m M5 f := n5.new
  have l3 : c3 < 2 ^ 61 := by have := n1.lt; omega
  have l2 : c2 < 2 ^ 61 := by have := n2.lt; omega
  have l1 : c1 < 2 ^ 61 := by have := n3.lt; omega
  have li : fi < 2 ^ 61 := by have := n4.lt; omega
  have lf : f < 2 ^ 61 := by have := n5.lt; omega
  -- the test
  have X6 : XExt m { M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } :=
    n5.ext.upd _ M5.env M5.val M5.nargs EXPAND M5.k
  have hst6 : XStart t0 tc { M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } test σ :=
    hs.sub X6 (.dat (htest.ext X6 htc)) (fun _ => htest.ext X6 htc)
      (by
        show ScopeRep M5.heap M5.top.toNat M5.env σ
        rw [n5.env, henv4]; exact hs.scope.ext n5.ext)
      (by omega) (fun h => absurd (show EXPAND = EXP_QQ from h) (by decide))
      (by
        show footList M5.heap (fa m.heap (fa m.heap m.x)) test <+ _
        rw [htest.footList_ext n5.ext htc]
        exact (footList_car_sublist m.heap (fa m.heap m.x) test seq).trans
          (footList_car_sublist m.heap m.x _ more))
      (by show Anchored _ _ M5.k; rw [n5.k]; exact anchored_used n5.ext.inv n5.new.2)
  obtain ⟨n1', M7, hr1, he1, hl1⟩ := IH test (by omega) names src t0 tc _ σ _ hst6
    (modeResult_expand rfl test)
  have hc1 : room m + expCost test ≤
      room { M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } +
        32 * (datumCost test + datumCost seq + datumCost more + 2) := by
    show room m + _ ≤ room M5 + _; unfold expCost; omega
  suffices hcont : ∃ n mf, ReachOff names src n M7 mf ∧
      XEnd t0 tc m mf σ (32 * (datumCost test + datumCost seq + datumCost more + 2))
        (ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more)) ∧
      ∀ e, ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more) = .ok e →
        mf.status = 0 → LitsIn mf.heap mf.val e (FootIn m.heap m.x (.pair (.pair test seq) more)) by
    obtain ⟨n', mf, hr', he', hl'⟩ := hcont
    exact ⟨n1' + n', mf, hr1.trans hr', he', hl'⟩
  refine XEnd.bindWith X6 he1 hc1 (fun err h => by simp [ifRes, h])
    (fun h0 _ _ h0' => absurd h0' h0) (fun _ h _ he => nomatch h.symm.trans he) ?_
  intro x hx1 hst7 hmode7 hk7 X7 hag7 hroom7 hcode7
  have hk7' : M7.k = ref f := hk7.trans hk5
  have hU5 : ∀ i, Used M5.heap M5.top.toNat i → M7.heap[i]! = M5.heap[i]! := hag7
  have h7_3 : M7.heap[c3]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by rw [hU5 _ v3.2, g3]
  have h7_2 : M7.heap[c2]! = ⟨codeKind C_CHAIN, 0, ref c3, 0, 0⟩ := by rw [hU5 _ v2.2, g2]
  have h7_1 : M7.heap[c1]! = ⟨codeKind C_CHAIN, 0, ref c2, 0, 0⟩ := by rw [hU5 _ v1.2, g1]
  have h7_i : M7.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by rw [hU5 _ vi.2, gi]
  have h7_f : M7.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 0, m.k, m.x, ref fi, m.env⟩ := by
    rw [hU5 _ vf.2, gf]
  have htop57 : M5.top.toNat ≤ M7.top.toNat := he1.top_le
  have hv7 : ∀ {i : Nat}, NewIn m M5 i → NewIn m M7 i := fun hi =>
    hi.mono htop57 (by rw [hU5 _ hi.2])
  have hp7 := pair_ext X7 htc hd
  have hp7c := pair_ext X7 htc hcl
  have hstep := (step_EXPANDED names src hmode7).trans
    ((expandReturn_condif hk7' lf h7_f).trans (retCondIf_0 hk7' lf h7_f))
  have w1 : fa M7.heap (ref fi) = ref c1 := by rw [fa_at _ li, h7_i]
  have w2 : fb M7.heap (ref c1) = ref c2 := by rw [fb_at _ l1, h7_1]
  have w3 : fb M7.heap (fa M7.heap m.x) = fb m.heap (fa m.heap m.x) := by rw [hp7.1, hp7c.2]
  rw [w1, w2, w3] at hstep
  have hng7 : NoGc M7 := ⟨by rw [hmode7]; decide, by rw [hmode7]; decide, by rw [hmode7]; decide⟩
  have hone := ReachOff.one (names := names) (src := src) hst7 (by rw [hmode7]; decide) hng7
  rw [hstep] at hone
  generalize eQ1 : setA M7 (ref c1) M7.val = Q1 at hone
  generalize eQ2 : node Q1 C_LAMBDA 0 0 NONE = Q2 at hone
  generalize eQ3 : setA Q2 (ref c2) Q2.val = Q3 at hone
  generalize eQ4 : setCount Q3 (ref f) X_CONDIF 1 = Q4 at hone
  have hsz71 : c1 < M7.heap.size :=
    lt_size_of_kind (by rw [h7_1]; exact (NewKind.code C_CHAIN).ne_zero)
  have hQ1 : Q1 = { M7 with heap := M7.heap.set! c1 ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ } := by
    rw [← eQ1, setA_eq _ l1, h7_1]
  have XQ1 : XExt m Q1 := by
    rw [hQ1]
    exact X7.write (hv7 v1) _ (NewKind.code C_CHAIN)
      (FixedSlot.code (by decide) (code_anchored hcode7)
        (anchored_used X7.inv (hv7 v2).2) Anchored.zero)
  have hroomQ1 : room Q1 = room M7 := by rw [hQ1]; rfl
  have hroom6 : room { M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } = room M5 := rfl
  by_cases hq : 0 < room Q1
  swap
  · have h3 : Spent t0 m (setCount (setA (node Q1 C_LAMBDA 0 0 NONE) (ref c2)
        (node Q1 C_LAMBDA 0 0 NONE).val) (ref f) X_CONDIF 1) :=
      ((Spent.of_full XQ1 ht0 hs.noSyms (by omega) _ _ _ _ _).setA _ _).setCount _ _ _
    rw [← eQ4, ← eQ3, ← eQ2] at hone
    refine ⟨1, _, hone, Spent.xendL (Spent.startBody (h3.upd _ m.env _ _ _ _) _ _ _) ?_⟩
    unfold expCost at hroom7; omega
  have n6 := node_step XQ1 hq (by decide) eQ2
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.none)
  have r6 := n6.room
  set lam := Fresh Q1 0 with hlam_def
  have uQ1 : ∀ i, Used M7.heap M7.top.toNat i → Used Q1.heap Q1.top.toNat i := fun i hi => by
    rw [hQ1]
    refine ⟨hi.1, hi.2.1, ?_⟩
    show kindByte ((M7.heap.set! c1 _)[i]!).kind ≠ 0
    rw [set_get hsz71]
    by_cases e : i = c1
    · rw [ite_eq_left e]; exact (NewKind.code C_CHAIN).ne_zero
    · rw [ite_eq_right e]; exact hi.2.2
  have dl : ∀ {i : Nat}, Used M7.heap M7.top.toNat i → i ≠ lam := fun hi e =>
    n6.fresh (by rw [← hlam_def, ← e]; exact uQ1 _ hi)
  have dl1 := dl (hv7 v1).2
  have dl2 := dl (hv7 v2).2
  have dl3 := dl (hv7 v3).2
  have dli := dl (hv7 vi).2
  have dlf := dl (hv7 vf).2
  have hQ2c2 : Q2.heap[c2]! = ⟨codeKind C_CHAIN, 0, ref c3, 0, 0⟩ := by
    rw [n6.other _ dl2, hQ1]; show (M7.heap.set! c1 _)[c2]! = _
    rw [set_get hsz71, ite_eq_right d21, h7_2]
  have hsz22 : c2 < Q2.heap.size :=
    lt_size_of_kind (by rw [hQ2c2]; exact (NewKind.code C_CHAIN).ne_zero)
  have hQ3 : Q3 =
      { Q2 with heap := Q2.heap.set! c2 ⟨codeKind C_CHAIN, ref lam, ref c3, 0, 0⟩ } := by
    rw [← eQ3, setA_eq _ l2, hQ2c2, n6.val]
  have hQ3f : Q3.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 0, m.k, m.x, ref fi, m.env⟩ := by
    rw [hQ3]; show (Q2.heap.set! c2 _)[f]! = _
    rw [set_get hsz22, ite_eq_right (Ne.symm d2f), n6.other _ dlf, hQ1]
    show (M7.heap.set! c1 _)[f]! = _
    rw [set_get hsz71, ite_eq_right (Ne.symm d1f), h7_f]
  have hsz3f : f < Q3.heap.size :=
    lt_size_of_kind (by rw [hQ3f, kindByte_frame _ _ (by decide)]; decide)
  have hQ4 : Q4 =
      { Q3 with heap := Q3.heap.set! f ⟨mkKind K_FRAME X_CONDIF 1, m.k, m.x, ref fi, m.env⟩ } := by
    rw [← eQ4, setCount_eq _ lf, hQ3f]
  have hg4 : ∀ i, Q4.heap[i]! = if i = f then ⟨mkKind K_FRAME X_CONDIF 1, m.k, m.x, ref fi, m.env⟩
      else if i = c2 then ⟨codeKind C_CHAIN, ref lam, ref c3, 0, 0⟩
      else if i = lam then ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩
      else if i = c1 then ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ else M7.heap[i]! := fun i => by
    rw [hQ4]; show (Q3.heap.set! f _)[i]! = _
    rw [set_get hsz3f]
    by_cases e1 : i = f
    · rw [ite_eq_left e1, ite_eq_left e1]
    rw [ite_eq_right e1, ite_eq_right e1, hQ3]; show (Q2.heap.set! c2 _)[i]! = _
    rw [set_get hsz22]
    by_cases e2 : i = c2
    · rw [ite_eq_left e2, ite_eq_left e2]
    rw [ite_eq_right e2, ite_eq_right e2]
    by_cases e3 : i = lam
    · rw [ite_eq_left e3, e3, n6.slot]
    rw [ite_eq_right e3, n6.other _ e3, hQ1]; show (M7.heap.set! c1 _)[i]! = _
    rw [set_get hsz71]
  have hQ4t : Q4.top = Q2.top := by rw [hQ4, hQ3]
  have hQ4k : Q4.k = ref f := by rw [hQ4, hQ3, n6.k, hQ1]; exact hk7'
  have hQ4r : room Q4 = room Q2 := by rw [hQ4, hQ3]; rfl
  have vl : NewIn m Q2 lam := n6.new
  have hlamQ2 : Q2.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ := n6.slot
  have XQ3 : XExt m Q3 := by
    rw [hQ3]
    have hc2Q2 : NewIn m Q2 c2 := (hv7 v2).mono (le_trans (by rw [hQ1]) n6.ext1.top)
      (by rw [n6.other _ dl2, hQ1]; show kindByte ((M7.heap.set! c1 _)[c2]!).kind = _
          rw [set_get hsz71, ite_eq_right d21])
    exact n6.ext.write hc2Q2 _ (NewKind.code C_CHAIN)
      (FixedSlot.setA ((n6.ext.fixed c2 hc2Q2).of_eq hQ2c2) (anchored_used n6.ext.inv n6.new.2))
  have XQ4 : XExt m Q4 := by
    rw [hQ4]
    have hfQ3 : NewIn m Q3 f :=
      (hv7 vf).mono (by rw [hQ3]; exact le_trans (by rw [hQ1]) n6.ext1.top)
      (by rw [hQ3f, h7_f])
    refine XQ3.write hfQ3 _ (NewKind.frame X_CONDIF 1)
      (FixedSlot.recount (by decide) (by decide) (by decide) (FixedKind.frame _ _)
        ((XQ3.fixed f hfQ3).of_eq hQ3f))
  have XQ5 : XExt m { Q4 with env := m.env } := XQ4.upd Q4.x m.env Q4.val Q4.nargs Q4.mode Q4.k
  rw [n6.val] at hone
  have hQ5 : ({ Q4 with env := m.env } : Machine).heap = Q4.heap := rfl
  have htop7Q4 : M7.top.toNat ≤ Q4.top.toNat := by
    rw [hQ4t]; have := n6.ext1.top; rw [hQ1] at this; exact this
  have vl5 : NewIn m { Q4 with env := m.env } lam :=
    vl.mono (by show Q2.top.toNat ≤ Q4.top.toNat; rw [hQ4t])
      (by show kindByte (Q4.heap[lam]!).kind = _; rw [hg4, ite_eq_right (Ne.symm dlf),
        ite_eq_right (Ne.symm dl2), ite_eq_left rfl, hlamQ2])
  have hlk5 : kindByte (({ Q4 with env := m.env } : Machine).heap[lam]!).kind = K_CODE := by
    show kindByte (Q4.heap[lam]!).kind = _
    rw [hg4, ite_eq_right (Ne.symm dlf), ite_eq_right (Ne.symm dl2), ite_eq_left rfl]
    exact kindByte_codeKind _ (by decide)
  have hseq5 : DatumRep ({ Q4 with env := m.env } : Machine).heap tc
      (fb m.heap (fa m.heap m.x)) seq := hseqw.ext XQ5 htc
  have hsc5 : ScopeRep ({ Q4 with env := m.env } : Machine).heap
      ({ Q4 with env := m.env } : Machine).top.toNat ({ Q4 with env := m.env } : Machine).env σ :=
    hs.scope.ext XQ5
  by_cases hp : ∃ sa sr, seq = .pair sa sr
  swap
  · have hp' : ∀ a r, seq ≠ .pair a r := fun a r e => hp ⟨a, r, e⟩
    have e : startBody { Q4 with env := m.env } (ref lam) (fb m.heap (fa m.heap m.x)) KW_COND =
        syntaxError { Q4 with env := m.env } M_BADFORM KW_COND := by
      unfold startBody; rw [isPair_not hseq5 hp']; rfl
    rw [e] at hone
    refine ⟨1, _, hone, ?_⟩
    have hres : ifRes (expand test) (expandBody (kw "cond") seq) (expandCond more) =
        .error (.badForm (kw "cond")) := by rw [hx1, expandBody_bad hp']; rfl
    rw [hres]
    exact ⟨XEnd.error ht0 hs.noSyms XQ5 M_BADFORM KW_COND (by decide) ⟨rfl, kwCode_cond.symm⟩
      (show room m ≤ room Q4 + _ by rw [hQ4r]; unfold expCost at hroom7; omega),
      fun _ he _ => by cases he⟩
  obtain ⟨sa, sr, rfl⟩ := hp
  have hsubS : footList m.heap (fb m.heap (fa m.heap m.x)) (.pair sa sr) <+
      footList m.heap m.x (.pair (.pair test (.pair sa sr)) more) :=
    (footList_cdr_sublist m.heap (fa m.heap m.x) test _).trans
      (footList_car_sublist m.heap m.x _ more)
  obtain ⟨hda, hdr, -⟩ := pair_words hseqw
  have hfe : footList ({ Q4 with env := m.env } : Machine).heap
        (fa ({ Q4 with env := m.env } : Machine).heap (fb m.heap (fa m.heap m.x))) sa ++
      footList ({ Q4 with env := m.env } : Machine).heap
        (fb ({ Q4 with env := m.env } : Machine).heap (fb m.heap (fa m.heap m.x))) sr =
      footList m.heap (fa m.heap (fb m.heap (fa m.heap m.x))) sa ++
        footList m.heap (fb m.heap (fb m.heap (fa m.heap m.x))) sr := by
    rw [(pair_ext XQ5 htc hseqw).1, (pair_ext XQ5 htc hseqw).2, hda.footList_ext XQ5 htc,
      hdr.footList_ext XQ5 htc]
  have uf5 : Used ({ Q4 with env := m.env } : Machine).heap
      ({ Q4 with env := m.env } : Machine).top.toNat f :=
    ⟨(hv7 vf).2.1, lt_of_lt_of_le (hv7 vf).2.2.1 htop7Q4, by
      show kindByte (Q4.heap[f]!).kind ≠ 0
      rw [hg4, ite_eq_left rfl]; exact (NewKind.frame X_CONDIF 1).ne_zero⟩
  have hMk5 : Anchored ({ Q4 with env := m.env } : Machine).heap
      ({ Q4 with env := m.env } : Machine).top.toNat ({ Q4 with env := m.env } : Machine).k := by
    show Anchored _ _ Q4.k; rw [hQ4k]; exact anchored_used XQ5.inv uf5
  obtain ⟨hb0, XbQ, Xmb, hlamb, hUb⟩ := blank_start hs XQ5 vl5 hlk5 hseq5 hsc5 (by omega)
    (by rw [hseqw.footList_ext XQ5 htc]; exact hsubS.nodup hs.tree) hQ4k uf5 dlf
  obtain ⟨nb, W', hrb, hb⟩ := body_walk (names := names) (src := src) IH hb0 XbQ hlamb hlk5 hseq5
    hsc5 hMk5 (by omega) (by omega) KW_COND
    (by rw [hfe]; exact footList_parts_nodup (hsubS.nodup hs.tree))
  have hrW := hone.trans hrb
  have hroomQ5 : room ({ Q4 with env := m.env } : Machine) = room Q2 := hQ4r
  simp only [datumCost] at hds ⊢
  rcases hb.out with ⟨hst, hlt⟩ | ⟨es, p, cw, hres, hxW, hmW, hkW, hvW, htopW, hroomW, hagW, hlW,
      hchW, hfW⟩ | ⟨err, hres, hroomE, hag, hfixE, hUE, hsyn⟩
  · refine ⟨1 + nb, W', hrW, ⟨hb.inv, Xmb.regs.trans hb.regs, le_trans Xmb.top hb.top_le,
      hb.noSyms, Xmb.plain_trans hb.plain, Or.inl ⟨hst, ?_⟩⟩,
      fun _ _ h0 => absurd (hst.symm.trans h0) (by decide)⟩
    unfold expCost at hroom7; omega
  rotate_left
  · refine ⟨1 + nb, W', hrW, ⟨hb.inv, Xmb.regs.trans hb.regs, le_trans Xmb.top hb.top_le,
      hb.noSyms, Xmb.plain_trans hb.plain,
      Or.inr (Or.inr ⟨err, ?_, ?_, fun i hi => ?_, fixed_unblank XQ5 hag hfixE hUE,
        hsyn⟩)⟩, fun _ he _ => ?_⟩
    · rw [hx1, (expandBody_of_list (k := kw "cond")).1 err hres]; rfl
    · unfold expCost at hroom7; omega
    · rw [hag i (Xmb.used hi), Xmb.agree i hi]
    · rw [hx1, (expandBody_of_list (k := kw "cond")).1 err hres] at he; simp [ifRes] at he
  have hlWU : Used W'.heap W'.top.toNat lam :=
    ⟨vl5.2.1, lt_of_lt_of_le vl5.2.2.1 htopW, by rw [hlW]; exact vl5.2.2.2⟩
  have XW : XExt m W' := XExt.unblank XQ5 vl5 hxW hlWU
  have hkW' : W'.k = ref f := hkW.trans hQ4k
  have htopQ4W : Q4.top.toNat ≤ W'.top.toNat := htopW
  have uQ4 : ∀ {i : Nat}, NewIn m M5 i → i ≠ lam → kindByte (Q4.heap[i]!).kind ≠ 0 →
      Used Q4.heap Q4.top.toNat i := fun hi _ hk =>
    ⟨hi.2.1, by have := hi.2.2.1; have := htop57; have := htop7Q4; omega, hk⟩
  have hQ4_1 : Q4.heap[c1]! = ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ := by
    rw [hg4, ite_eq_right d1f, ite_eq_right d21.symm, ite_eq_right dl1, ite_eq_left rfl]
  have hQ4_2 : Q4.heap[c2]! = ⟨codeKind C_CHAIN, ref lam, ref c3, 0, 0⟩ := by
    rw [hg4, ite_eq_right d2f, ite_eq_left rfl]
  have hQ4_3 : Q4.heap[c3]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [hg4, ite_eq_right d3f, ite_eq_right d32, ite_eq_right dl3, ite_eq_right d31, h7_3]
  have hQ4_i : Q4.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by
    rw [hg4, ite_eq_right dif, ite_eq_right d2i.symm, ite_eq_right dli, ite_eq_right d1i.symm, h7_i]
  have hQ4_f : Q4.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 1, m.k, m.x, ref fi, m.env⟩ := by
    rw [hg4, ite_eq_left rfl]
  have hQ4_l : Q4.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, NONE, 0⟩ := by
    rw [hg4, ite_eq_right (Ne.symm dlf), ite_eq_right (Ne.symm dl2), ite_eq_left rfl]
  have kc : kindByte (codeKind C_CHAIN) ≠ 0 := (NewKind.code C_CHAIN).ne_zero
  have uq1 := uQ4 v1 dl1 (by rw [hQ4_1]; exact kc)
  have uq2 := uQ4 v2 dl2 (by rw [hQ4_2]; exact kc)
  have uq3 := uQ4 v3 dl3 (by rw [hQ4_3]; exact kc)
  have uqi := uQ4 vi dli (by rw [hQ4_i]; exact (NewKind.code C_IF).ne_zero)
  have uqf := uQ4 vf dlf (by rw [hQ4_f]; exact (NewKind.frame X_CONDIF 1).ne_zero)
  have hW1 : W'.heap[c1]! = ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ := by
    rw [hagW _ uq1 dl1]; exact hQ4_1
  have hW2 : W'.heap[c2]! = ⟨codeKind C_CHAIN, ref lam, ref c3, 0, 0⟩ := by
    rw [hagW _ uq2 dl2]; exact hQ4_2
  have hW3 : W'.heap[c3]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [hagW _ uq3 dl3]; exact hQ4_3
  have hWi : W'.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by
    rw [hagW _ uqi dli]; exact hQ4_i
  have hWf : W'.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 1, m.k, m.x, ref fi, m.env⟩ := by
    rw [hagW _ uqf dlf]; exact hQ4_f
  have hWl : W'.heap[lam]! = ⟨codeKind C_LAMBDA, 0, 0, cw, 0⟩ := by
    rw [hlW]; show (⟨(Q4.heap[lam]!).kind, (Q4.heap[lam]!).a, (Q4.heap[lam]!).b, cw,
      (Q4.heap[lam]!).d⟩ : Slot) = _
    rw [hQ4_l]
  have ll : lam < 2 ^ 61 := by have := n6.lt; omega
  have hstep2 := (step_EXPANDED names src hmW).trans
    ((expandReturn_condif hkW' lf hWf).trans (retCondIf_1 hkW' lf hWf))
  have x1 : fa W'.heap (ref fi) = ref c1 := by rw [fa_at _ li, hWi]
  have x2 : fb W'.heap (ref c1) = ref c2 := by rw [fb_at _ l1, hW1]
  have x3 : fa W'.heap (ref c2) = ref lam := by rw [fa_at _ l2, hW2]
  have x4 : fc W'.heap (ref lam) = cw := by rw [fc_at _ ll, hWl]
  have x5 : fb W'.heap m.x = fb m.heap m.x := (pair_ext XW htc hd).2
  rw [x1, x2, x3, x4, x5] at hstep2
  have hngW : NoGc W' := ⟨by rw [hmW]; decide, by rw [hmW]; decide, by rw [hmW]; decide⟩
  have hone2 := ReachOff.one (names := names) (src := src) hxW.live (by rw [hmW]; decide) hngW
  rw [hstep2] at hone2
  have hr2 := hrW.trans hone2
  have hroomW' : room Q4 ≤ room W' + (2 + 32 * (datumCost sa + datumCost sr)) := hroomW
  have hroom7' : room M5 ≤ room M7 + expCost test := hroom7
  cases p
  · have hv : (W'.val == LISTIMPROPER) = true := by rw [hvW]; rfl
    simp only [hv, ↓reduceIte] at hr2
    refine ⟨_, _, hr2, ?_⟩
    have hres' : ifRes (expand test) (expandBody (kw "cond") (.pair sa sr)) (expandCond more) =
        .error (.badForm (kw "cond")) := by
      rw [hx1, (expandBody_of_list (k := kw "cond")).2.1 es hres]; rfl
    rw [hres']
    exact ⟨XEnd.error ht0 hs.noSyms XW M_BADFORM KW_COND (by decide) ⟨rfl, kwCode_cond.symm⟩
      (by unfold expCost at hroom7; omega), fun _ he _ => by cases he⟩
  have hv : (W'.val == LISTIMPROPER) = false := by rw [hvW]; rfl
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at hr2
  obtain ⟨cs, l, rfl, hbody⟩ := (expandBody_of_list (k := kw "cond")).2.2 es hres
  by_cases hrW2 : 2 ≤ room W'
  swap
  · have hS : Spent t0 m (setCount (setA (Machine.beginCore W' cw) (ref c2)
        (Machine.beginCore W' cw).val) (ref f) X_CONDIF 2) :=
      ((begin_spent XW ht0 hs.noSyms (by omega) cw).setA _ _).setCount _ _ _
    refine ⟨_, _, hr2, Spent.xendL (hS.upd (fb m.heap m.x) m.env _ _ EXP_COND _) ?_⟩
    unfold expCost at hroom7'; omega
  have htc0 : tc ≤ (blank { Q4 with env := m.env } lam (fb m.heap (fa m.heap m.x))).top.toNat := by
    show tc ≤ Q4.top.toNat; have := htop57; have := htop7Q4; have := n5.ext.top; omega
  generalize eB : Machine.beginCore W' cw = B at hr2
  obtain ⟨XbB, XWB, rB, kB, envB, cB, fBg⟩ := begin_ok hxW htc0 hrW2 hchW eB
  have XB : XExt m B := XExt.unblank XQ5 vl5 XbB (XWB.used hlWU)
  have uW : ∀ {i : Nat}, NewIn m M5 i → kindByte (W'.heap[i]!).kind ≠ 0 →
      Used W'.heap W'.top.toNat i := fun hi hk =>
    ⟨hi.2.1, by have := hi.2.2.1; have := htop57; have := htop7Q4; omega, hk⟩
  have uw1 := uW v1 (by rw [hW1]; exact kc)
  have uw2 := uW v2 (by rw [hW2]; exact kc)
  have uw3 := uW v3 (by rw [hW3]; exact kc)
  have uwi := uW vi (by rw [hWi]; exact (NewKind.code C_IF).ne_zero)
  have uwf := uW vf (by rw [hWf]; exact (NewKind.frame X_CONDIF 1).ne_zero)
  have hB1 : B.heap[c1]! = _ := (XWB.agree _ uw1).trans hW1
  have hB2 : B.heap[c2]! = _ := (XWB.agree _ uw2).trans hW2
  have hB3 : B.heap[c3]! = _ := (XWB.agree _ uw3).trans hW3
  have hBi : B.heap[fi]! = _ := (XWB.agree _ uwi).trans hWi
  have hBf : B.heap[f]! = _ := (XWB.agree _ uwf).trans hWf
  have hszB2 : c2 < B.heap.size := lt_size_of_kind (by rw [hB2]; exact kc)
  have hszBf : f < B.heap.size :=
    lt_size_of_kind (by rw [hBf]; exact (NewKind.frame X_CONDIF 1).ne_zero)
  generalize eR1 : setA B (ref c2) B.val = R1 at hr2
  have hR1 : R1 = { B with heap := B.heap.set! c2 ⟨codeKind C_CHAIN, B.val, ref c3, 0, 0⟩ } := by
    rw [← eR1, setA_eq _ l2, hB2]
  have hR1f : R1.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 1, m.k, m.x, ref fi, m.env⟩ := by
    rw [hR1]; show (B.heap.set! c2 _)[f]! = _; rw [set_get hszB2, ite_eq_right (Ne.symm d2f), hBf]
  generalize eR2 : setCount R1 (ref f) X_CONDIF 2 = R2 at hr2
  have hR2 : R2 =
      { R1 with heap := R1.heap.set! f ⟨mkKind K_FRAME X_CONDIF 2, m.k, m.x, ref fi, m.env⟩ } := by
    rw [← eR2, setCount_eq _ lf, hR1f]
  have hszR1f : f < R1.heap.size := by rw [hR1]; simpa using hszBf
  have hg2 : ∀ i, R2.heap[i]! = if i = f then ⟨mkKind K_FRAME X_CONDIF 2, m.k, m.x, ref fi, m.env⟩
      else if i = c2 then ⟨codeKind C_CHAIN, B.val, ref c3, 0, 0⟩ else B.heap[i]! := fun i => by
    rw [hR2]; show (R1.heap.set! f _)[i]! = _
    rw [set_get hszR1f]
    by_cases e1 : i = f
    · rw [ite_eq_left e1, ite_eq_left e1]
    rw [ite_eq_right e1, ite_eq_right e1, hR1]; show (B.heap.set! c2 _)[i]! = _
    rw [set_get hszB2]
  have hR2t : R2.top = B.top := by rw [hR2, hR1]
  have hR2k : R2.k = ref f := by rw [hR2, hR1, kB]; exact hkW'
  have hR2r : room R2 = room B := by rw [hR2, hR1]; rfl
  have vB : ∀ {i : Nat}, NewIn m M5 i → kindByte (B.heap[i]!).kind = kindByte (M5.heap[i]!).kind →
      NewIn m B i := fun hi hk =>
    hi.mono (by have := htop57; have := htop7Q4; have := XWB.top; omega) hk
  have XR1 : XExt m R1 := by
    have hc2B : NewIn m B c2 := vB v2 (by rw [hB2, g2])
    rw [hR1]; exact XB.write hc2B _ (NewKind.code C_CHAIN)
      (FixedSlot.setA ((XB.fixed c2 hc2B).of_eq hB2) (code_anchored cB))
  have hfR1 : NewIn m R1 f := (vB vf (by rw [hBf, gf, kindByte_frame _ _ (by decide),
    kindByte_frame _ _ (by decide)])).mono (by rw [hR1]) (by rw [hR1f, hBf])
  have XR2 : XExt m R2 := by
    rw [hR2]
    exact XR1.write hfR1 _ (NewKind.frame X_CONDIF 2)
      (FixedSlot.recount (by decide) (by decide) (by decide) (FixedKind.frame _ _)
        ((XR1.fixed f hfR1).of_eq hR1f))
  have uR2f : Used R2.heap R2.top.toNat f :=
    ⟨hfR1.2.1, by rw [hR2t]; have := hfR1.2.2.1; rw [hR1] at this; exact this,
      by rw [hg2, ite_eq_left rfl]; exact (NewKind.frame X_CONDIF 2).ne_zero⟩
  have XR3 : XExt m { R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } :=
    XR2.upd _ m.env R2.val R2.nargs EXP_COND R2.k
  have hst8 : XStart t0 tc { R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } more σ :=
    hs.sub XR3 (.dat (hmore.ext XR3 htc)) (fun _ => hmore.ext XR3 htc) (hs.scope.ext XR3)
      (by omega) (fun h => absurd (show EXP_COND = EXP_QQ from h) (by decide))
      (by
        show footList R2.heap (fb m.heap m.x) more <+ _
        rw [hmore.footList_ext XR2 htc]
        exact footList_cdr_sublist m.heap m.x _ more)
      (by show Anchored _ _ R2.k; rw [hR2k]; exact anchored_used XR2.inv uR2f)
  obtain ⟨nm, R4, hrm, he2, hl2⟩ := IH more (by omega) names src t0 tc _ σ _ hst8 rfl
  have hroomB : room B + 2 = room W' := rB
  have hc2 : room m + expCost more ≤
      room { R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } +
        32 * (datumCost test + (datumCost sa + datumCost sr + 1) + datumCost more + 2) := by
    show room m + _ ≤ room R2 + _
    unfold expCost at hroom7' ⊢; omega
  suffices hcont : ∃ n mf, ReachOff names src n R4 mf ∧
      XEnd t0 tc m mf σ (32 * (datumCost test + (datumCost sa + datumCost sr + 1) +
        datumCost more + 2))
        (ifRes (expand test) (expandBody (kw "cond") (.pair sa sr)) (expandCond more)) ∧
      ∀ e, ifRes (expand test) (expandBody (kw "cond") (.pair sa sr)) (expandCond more) = .ok e →
        mf.status = 0 →
          LitsIn mf.heap mf.val e (FootIn m.heap m.x (.pair (.pair test (.pair sa sr)) more)) by
    obtain ⟨n', mf, hr', he', hl'⟩ := hcont
    exact ⟨_, mf, (hr2.trans hrm).trans hr', he', hl'⟩
  refine XEnd.bindWith XR3 he2 hc2 (fun err h => by rw [hx1, hbody, h]; rfl)
    (fun h0 _ _ h0' => absurd h0' h0) (fun _ h _ he => nomatch h.symm.trans he) ?_
  intro y hy hst9 hmode9 hk9 X9 hag9 hroom9 hcode9
  have hk9' : R4.k = ref f := hk9.trans hR2k
  have htop24 : R2.top.toNat ≤ R4.top.toNat := he2.top_le
  have htopB : M5.top.toNat ≤ B.top.toNat := by
    have := htop57; have := htop7Q4; have := XWB.top; omega
  have uR2 : ∀ {i : Nat}, NewIn m M5 i → kindByte (R2.heap[i]!).kind ≠ 0 →
      Used R2.heap R2.top.toNat i := fun hi hk =>
    ⟨hi.2.1, by rw [hR2t]; have := hi.2.2.1; omega, hk⟩
  have hR2_1 : R2.heap[c1]! = ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ := by
    rw [hg2, ite_eq_right d1f, ite_eq_right d21.symm, hB1]
  have hR2_2 : R2.heap[c2]! = ⟨codeKind C_CHAIN, B.val, ref c3, 0, 0⟩ := by
    rw [hg2, ite_eq_right d2f, ite_eq_left rfl]
  have hR2_3 : R2.heap[c3]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [hg2, ite_eq_right d3f, ite_eq_right d32, hB3]
  have hR2_i : R2.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by
    rw [hg2, ite_eq_right dif, ite_eq_right d2i.symm, hBi]
  have hR2_f : R2.heap[f]! = ⟨mkKind K_FRAME X_CONDIF 2, m.k, m.x, ref fi, m.env⟩ := by
    rw [hg2, ite_eq_left rfl]
  have ur1 := uR2 v1 (by rw [hR2_1]; exact kc)
  have ur2 := uR2 v2 (by rw [hR2_2]; exact kc)
  have ur3 := uR2 v3 (by rw [hR2_3]; exact kc)
  have uri := uR2 vi (by rw [hR2_i]; exact (NewKind.code C_IF).ne_zero)
  have urf := uR2 vf (by rw [hR2_f]; exact (NewKind.frame X_CONDIF 2).ne_zero)
  have hR4_1 : R4.heap[c1]! = _ := (hag9 _ ur1).trans hR2_1
  have hR4_2 : R4.heap[c2]! = _ := (hag9 _ ur2).trans hR2_2
  have hR4_3 : R4.heap[c3]! = _ := (hag9 _ ur3).trans hR2_3
  have hR4_i : R4.heap[fi]! = _ := (hag9 _ uri).trans hR2_i
  have hR4_f : R4.heap[f]! = _ := (hag9 _ urf).trans hR2_f
  have hstep3 := (step_EXPANDED names src hmode9).trans
    ((expandReturn_condif hk9' lf hR4_f).trans (retCondIf_2 hk9' lf hR4_f))
  have y1 : fa R4.heap (ref fi) = ref c1 := by rw [fa_at _ li, hR4_i]
  have y2 : fb R4.heap (ref c1) = ref c2 := by rw [fb_at _ l1, hR4_1]
  have y3 : fb R4.heap (ref c2) = ref c3 := by rw [fb_at _ l2, hR4_2]
  rw [y1, y2, y3] at hstep3
  have hF : setA { R4 with k := m.k } (ref c3) R4.val =
      { R4 with k := m.k, heap := R4.heap.set! c3 ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩ } := by
    rw [setA_eq _ l3]; dsimp only; rw [hR4_3]
  rw [hF] at hstep3
  have hng9 : NoGc R4 := ⟨by rw [hmode9]; decide, by rw [hmode9]; decide, by rw [hmode9]; decide⟩
  have hone3 := ReachOff.one (names := names) (src := src) hst9 (by rw [hmode9]; decide) hng9
  rw [hstep3] at hone3
  have hsz43 : c3 < R4.heap.size := lt_size_of_kind (by rw [hR4_3]; exact kc)
  have vR4 : ∀ {i : Nat}, NewIn m M5 i → kindByte (R4.heap[i]!).kind = kindByte (M5.heap[i]!).kind →
      NewIn m R4 i := fun hi hk =>
    hi.mono (by have := htop24; have : R2.top.toNat = B.top.toNat := by rw [hR2t]
                show M5.top.toNat ≤ R4.top.toNat; omega) hk
  have v34 : NewIn m R4 c3 := vR4 v3 (by rw [hR4_3, g3])
  have XFin0 : XExt m { R4 with heap := R4.heap.set! c3 ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩ } :=
    X9.write v34 _ (NewKind.code C_CHAIN)
      (FixedSlot.setA ((X9.fixed c3 v34).of_eq hR4_3) (code_anchored hcode9))
  generalize eFin :
    expanded { R4 with k := m.k, heap := R4.heap.set! c3 ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩ }
      (ref fi) = Fin at hone3
  have XFin : XExt m Fin := by
    rw [← eFin]; exact XFin0.upd _ _ (ref fi) _ EXPANDED m.k
  have hFh : Fin.heap = R4.heap.set! c3 ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩ := by
    rw [← eFin]; rfl
  have hFt : Fin.top = R4.top := by rw [← eFin]; rfl
  have hgF : ∀ i, Fin.heap[i]! = if i = c3 then ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩
      else R4.heap[i]! := fun i => by rw [hFh]; exact set_get hsz43 _ i
  -- the slots that the run keeps
  have K1 : ∀ S : Nat → Prop, S c1 → S c2 → S f → S lam → Keeps S M7 Q4 := fun S h1 h2 h3 h4 =>
    ⟨htop7Q4, fun i hi => ⟨hi.1, by have := hi.2.1; omega, by
      rw [hg4]; split_ifs
      · exact (NewKind.frame X_CONDIF 1).ne_zero
      · exact kc
      · exact (NewKind.code C_LAMBDA).ne_zero
      · exact kc
      · exact hi.2.2⟩, fun i hi hn => by
      rw [hg4, ite_eq_right (fun (e : i = f) => hn (e ▸ h3)),
        ite_eq_right (fun (e : i = c2) => hn (e ▸ h2)),
        ite_eq_right (fun (e : i = lam) => hn (e ▸ h4)),
        ite_eq_right (fun (e : i = c1) => hn (e ▸ h1))]⟩
  have K2 : ∀ S : Nat → Prop, S lam → Keeps S Q4 W' := fun S hl =>
    ⟨htopQ4W, fun i hi => by
      by_cases e : i = lam
      · subst e
        exact ⟨hi.1, by have := hi.2.1; omega, by rw [hWl]; exact (NewKind.code C_LAMBDA).ne_zero⟩
      · exact hxW.used (hUb i hi e), fun i hi hn => hagW i hi (fun (e : i = lam) => hn (e ▸ hl))⟩
  have K4 : ∀ S : Nat → Prop, S c2 → S f → Keeps S B R2 := fun S h2 h3 =>
    ⟨by rw [hR2t], fun i hi => ⟨hi.1, by rw [hR2t]; exact hi.2.1, by
      rw [hg2]; split_ifs
      · exact (NewKind.frame X_CONDIF 2).ne_zero
      · exact kc
      · exact hi.2.2⟩, fun i hi hn => by
      rw [hg2, ite_eq_right (fun (e : i = f) => hn (e ▸ h3)),
        ite_eq_right (fun (e : i = c2) => hn (e ▸ h2))]⟩
  have K5 : ∀ S : Nat → Prop,
      Keeps S R2 ({ R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } : Machine) :=
    fun S => Keeps.same rfl rfl
  have K6 : ∀ S : Nat → Prop, Keeps S
      ({ R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } : Machine) R4 :=
    fun S => Keeps.of_sub he2.top_le hag9
  have K7 : ∀ S : Nat → Prop, S c3 → Keeps S R4 Fin := fun S h3 =>
    ⟨by rw [hFt], fun i hi => ⟨hi.1, by rw [hFt]; exact hi.2.1, by
      rw [hgF]; split_ifs
      · exact kc
      · exact hi.2.2⟩, fun i hi hn => by rw [hgF, ite_eq_right (fun (e : i = c3) => hn (e ▸ h3))]⟩
  have KB : ∀ S : Nat → Prop, S c2 → S f → S c3 → Keeps S B Fin := fun S h2 h3 h4 =>
    (((K4 S h2 h3).comp (K5 S)).comp (K6 S)).comp (K7 S h4)
  have KM7 : Keeps (fun i => i = c1 ∨ i = c2 ∨ i = c3 ∨ i = f ∨ i = lam) M7 Fin := by
    have s1 : c1 = c1 ∨ c1 = c2 ∨ c1 = c3 ∨ c1 = f ∨ c1 = lam := Or.inl rfl
    have s2 : c2 = c1 ∨ c2 = c2 ∨ c2 = c3 ∨ c2 = f ∨ c2 = lam := Or.inr (Or.inl rfl)
    have s3 : c3 = c1 ∨ c3 = c2 ∨ c3 = c3 ∨ c3 = f ∨ c3 = lam := Or.inr (Or.inr (Or.inl rfl))
    have sf : f = c1 ∨ f = c2 ∨ f = c3 ∨ f = f ∨ f = lam := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have sl : lam = c1 ∨ lam = c2 ∨ lam = c3 ∨ lam = f ∨ lam = lam :=
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    exact (((K1 _ s1 s2 sf sl).comp (K2 _ sl)).comp (Keeps.of_ext XWB)).comp (KB _ s2 sf s3)
  -- the codes in the last machine
  have hU5 : ∀ {i : Nat}, NewIn m M5 i → Used M5.heap M5.top.toNat i := fun hi => hi.2
  have mvx : Moves m M7 Fin ({ M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } :
      Machine).top.toNat (NewIn { M5 with x := fa m.heap (fa m.heap m.x), mode := EXPAND } M7)
      (fun i => i = c1 ∨ i = c2 ∨ i = c3 ∨ i = f ∨ i = lam) := by
    refine ⟨X7, XFin, KM7.top, he1.top_le, fun i hi => ⟨⟨fun hu => hi.1 (X6.used hu), hi.2⟩, ?_⟩,
        fun i hS hU => ?_, fun i hi hn => KM7.agree i hi hn⟩
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact hi.1 v1.2
      · exact hi.1 v2.2
      · exact hi.1 v3.2
      · exact hi.1 vf.2
      · exact dl hi.2 rfl
    · rcases hS with rfl | rfl | rfl | rfl | rfl
      · rw [h7_1]; exact Or.inl (kindByte_codeKind _ (by decide))
      · rw [h7_2]; exact Or.inl (kindByte_codeKind _ (by decide))
      · rw [h7_3]; exact Or.inl (kindByte_codeKind _ (by decide))
      · rw [h7_f]; exact Or.inr ⟨kindByte_frame _ _ (by decide),
          frame_ne_scope X_CONDIF 0 (by decide) (by decide)⟩
      · exact absurd rfl (dl hU)
  have cx : XCode tc m Fin σ M7.val x := mvx.code htc hcode7
  have um0 : ∀ {i : Nat}, Used Q4.heap Q4.top.toNat i → i ≠ lam →
      Used (blank { Q4 with env := m.env } lam (fb m.heap (fa m.heap m.x))).heap
        (blank { Q4 with env := m.env } lam (fb m.heap (fa m.heap m.x))).top.toNat i :=
    fun hi hne => hUb _ hi hne
  have KBs : Keeps (fun i => i = c2 ∨ i = f ∨ i = c3) B Fin :=
    KB _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have K7s : Keeps (fun i => i = c3) R4 Fin := K7 _ rfl
  have mvb : Moves m B Fin
      (blank { Q4 with env := m.env } lam (fb m.heap (fa m.heap m.x))).top.toNat
      (NewIn (blank { Q4 with env := m.env } lam (fb m.heap (fa m.heap m.x))) B)
      (fun i => i = c2 ∨ i = f ∨ i = c3) := by
    refine ⟨XB, XFin, KBs.top, XbB.top, fun i hi => ⟨⟨fun hu => hi.1 (Xmb.used hu), hi.2⟩, ?_⟩,
        fun i hS hU => ?_, fun i hi hn => KBs.agree i hi hn⟩
    · rintro (rfl | rfl | rfl)
      · exact hi.1 (um0 uq2 dl2)
      · exact hi.1 (um0 uqf dlf)
      · exact hi.1 (um0 uq3 dl3)
    · rcases hS with rfl | rfl | rfl
      · rw [hB2]; exact Or.inl (kindByte_codeKind _ (by decide))
      · rw [hBf]; exact Or.inr ⟨kindByte_frame _ _ (by decide),
          frame_ne_scope X_CONDIF 1 (by decide) (by decide)⟩
      · rw [hB3]; exact Or.inl (kindByte_codeKind _ (by decide))
  have cb : XCode tc m Fin σ B.val (Semantics.beginCore cs l) := mvb.code htc cB
  have mvy : Moves m R4 Fin
      ({ R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } : Machine).top.toNat
      (NewIn { R2 with x := fb m.heap m.x, env := m.env, mode := EXP_COND } R4)
      (fun i => i = c3) := by
    refine ⟨X9, XFin, K7s.top, he2.top_le, fun i hi => ⟨⟨fun hu => hi.1 (XR3.used hu), hi.2⟩,
        fun e => hi.1 (by rw [e]; exact ur3)⟩, fun i hS hU => ?_,
        fun i hi hn => K7s.agree i hi hn⟩
    subst hS; rw [hR4_3]; exact Or.inl (kindByte_codeKind _ (by decide))
  have cy : XCode tc m Fin σ R4.val y := mvy.code htc hcode9
  have hF1 : Fin.heap[c1]! = ⟨codeKind C_CHAIN, M7.val, ref c2, 0, 0⟩ := by
    rw [hgF, ite_eq_right d31.symm, hR4_1]
  have hF2 : Fin.heap[c2]! = ⟨codeKind C_CHAIN, B.val, ref c3, 0, 0⟩ := by
    rw [hgF, ite_eq_right d32.symm, hR4_2]
  have hF3 : Fin.heap[c3]! = ⟨codeKind C_CHAIN, R4.val, NONE, 0, 0⟩ := by
    rw [hgF, ite_eq_left rfl]
  have hFi : Fin.heap[fi]! = ⟨codeKind C_IF, ref c1, 0, 0, 0⟩ := by
    rw [hgF, ite_eq_right d3i.symm, hR4_i]
  have htopF : M5.top.toNat ≤ Fin.top.toNat := by
    have := KM7.top; have := htop57; omega
  have vF : ∀ {i : Nat} {sub : UInt64}, NewIn m M5 i → i < 2 ^ 24 →
      (Fin.heap[i]!).kind = codeKind sub → (M5.heap[i]!).kind = codeKind sub →
      CodeAt Fin.heap (NewIn m Fin) (ref i) i sub := fun hi hlt hk hk5 =>
    ⟨rfl, hi.2.1, hi.mono htopF (by rw [hk, hk5]), hlt, 0, hk⟩
  have hc3lt : c3 < 2 ^ 24 := n1.lt
  have hc2lt : c2 < 2 ^ 24 := n2.lt
  have hc1lt : c1 < 2 ^ 24 := n3.lt
  have hfilt : fi < 2 ^ 24 := n4.lt
  have code : XCode tc m Fin σ (ref fi) (.ite x (Semantics.beginCore cs l) y) :=
    .ite (vF vi hfilt (by rw [hFi]) (by rw [gi]))
      (by
        rw [hFi]
        exact .cons (vF v1 hc1lt (by rw [hF1]) (by rw [g1])) (by rw [hF1]; exact cx)
          (by
            rw [hF1]
            exact .cons (vF v2 hc2lt (by rw [hF2]) (by rw [g2])) (by rw [hF2]; exact cb)
              (by
                rw [hF2]
                exact .cons (vF v3 hc3lt (by rw [hF3]) (by rw [g3])) (by rw [hF3]; exact cy)
                  (by rw [hF3]; exact .nil))))
  have hres' : ifRes (expand test) (expandBody (kw "cond") (.pair sa sr)) (expandCond more) =
      .ok (.ite x (Semantics.beginCore cs l) y) := by rw [hx1, hbody, hy]; rfl
  rw [hres']
  have hFv : Fin.val = ref fi := by rw [← eFin]; rfl
  have hFm : Fin.mode = EXPANDED := by rw [← eFin]; rfl
  have hFk : Fin.k = m.k := by rw [← eFin]; rfl
  have hFr : room Fin = room R4 := by rw [← eFin]; rfl
  refine ⟨1, Fin, hone3, XEnd.ok ht0 hs.noSyms XFin hFm hFk ?_ (by rw [hFv]; exact code), ?_⟩
  · have hroom9' : room R2 ≤ room R4 + expCost more := hroom9
    unfold expCost at hroom7' hroom9'; omega
  -- the literals: those of the test, of the sequence, and of the later clauses
  intro e he _
  simp only [Except.ok.injEq] at he
  subst he
  have hfoot : codeFoot Fin.heap Fin.val (.ite x (Semantics.beginCore cs l) y) =
      codeFoot M7.heap M7.val x ++ chainFoot W'.heap cw (cs ++ [l]) ++
        codeFoot R4.heap R4.val y := by
    rw [hFv, codeFoot_ite_ref _ li, hFi]; dsimp only
    rw [chainFoot_cons_ref _ l1, hF1]; dsimp only
    rw [chainFoot_cons_ref _ l2, hF2]; dsimp only
    rw [chainFoot_cons_ref _ l3, hF3]; dsimp only
    rw [chainFoot_nil, List.append_nil, mvx.foot htc hcode7, mvb.foot htc cB, fBg,
      mvy.foot htc hcode9, List.append_assoc]
  have w1 : Within (codeFoot M7.heap M7.val x)
      (footList m.heap (fa m.heap (fa m.heap m.x)) test) := by
    rw [← htest.footList_ext n5.ext htc]; exact LitsIn.within (hl1 x hx1 hst7)
  have w3 : Within (codeFoot R4.heap R4.val y) (footList m.heap (fb m.heap m.x) more) := by
    rw [← hmore.footList_ext XR2 htc]; exact LitsIn.within (hl2 y hy hst9)
  have w2 : Within (chainFoot W'.heap cw (cs ++ [l]))
      (footList m.heap (fa m.heap (fb m.heap (fa m.heap m.x))) sa ++
        footList m.heap (fb m.heap (fb m.heap (fa m.heap m.x))) sr) := by
    rw [← hfe]; exact hfW
  have w2' := w2.mono fun j hj => (footList_parts_sublist m.heap _ sa sr).subset hj
  have hsubAll : footList m.heap (fa m.heap (fa m.heap m.x)) test ++
      footList m.heap (fb m.heap (fa m.heap m.x)) (.pair sa sr) ++
      footList m.heap (fb m.heap m.x) more <+
      footList m.heap m.x (.pair (.pair test (.pair sa sr)) more) :=
    ((footList_parts_sublist m.heap (fa m.heap m.x) test _).append (List.Sublist.refl _)).trans
      (footList_parts_sublist m.heap m.x _ more)
  have hnd := hsubAll.nodup hs.tree
  refine Within.litsIn ?_
  rw [hfoot]
  exact ((w1.append w2' (List.nodup_append.mp hnd).1).append w3 hnd).mono
    fun j hj => hsubAll.subset hj

/-! ## The mode `EXP_COND` -/

/-- The mode `EXP_COND` for a datum of size `N`. -/
theorem cond_spec {N : Nat} {d : Datum} (IH : XBelow N) (hN : datumSize d = N) :
    XSpecMode EXP_COND d := by
  intro names src t0 tc m σ r hm hs hr
  have hres : r = expandCond d := by
    rw [modeResult_cond hm] at hr; exact (Option.some.inj hr).symm
  subst hres
  have hd := hs.datum (by rw [hm]; decide)
  have hng : NoGc m := ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩
  have hone := ReachOff.one (names := names) (src := src) hs.live (by rw [hm]; decide) hng
  rw [step_EXP_COND names src hm] at hone
  have X0 : XExt m m := XExt.refl hs.inv hs.live
  have hlen := hs.len
  by_cases h0 : d = .nil
  · subst h0
    have e : expandCondStep m = expanded (node m C_CONST UNSPEC 0 0)
        (node m C_CONST UNSPEC 0 0).val := by
      simp only [expandCondStep, nil_true hd, ↓reduceIte]
    rw [e] at hone
    rw [expandCond_nil]
    refine ⟨1, _, hone, xend_const hs UNSPEC (by simp only [expCost, datumCost]; omega)
      (fun _ _ => rfl) (Anchored.of_tag (by decide)), fun e he _ => ?_⟩
    simp only [Except.ok.injEq] at he
    subst he
    exact LitsIn.of_nil (codeFoot_const_other _ _ (fun _ h => by cases h))
  by_cases hp : ∃ test seq more, d = .pair (.pair test seq) more
  swap
  · have hp' : ∀ test seq more, d ≠ .pair (.pair test seq) more :=
      fun t s m e => hp ⟨t, s, m, e⟩
    have hc : (isPair m.heap m.x && isPair m.heap (fa m.heap m.x)) = false := by
      cases d with
      | pair a b =>
        obtain ⟨ha, -, hpa⟩ := pair_words hd
        rw [hpa, isPair_not ha (fun t s e => hp' t s b (by rw [e])), Bool.and_false]
      | _ => rw [isPair_not hd (by simp), Bool.false_and]
    have e : expandCondStep m = syntaxError m M_BADFORM KW_COND := by
      simp only [expandCondStep, nil_false hd h0, hc, Bool.false_eq_true, ↓reduceIte]
    rw [e] at hone
    rw [expandCond_bad h0 hp']
    exact ⟨1, _, hone, XEnd.error hs.t0_pos hs.noSyms X0 M_BADFORM KW_COND (by decide)
      ⟨rfl, kwCode_cond.symm⟩ (Nat.le_add_right _ _), fun _ he _ => by cases he⟩
  obtain ⟨test, seq, more, rfl⟩ := hp
  obtain ⟨hcl, hmore, hpl⟩ := pair_words hd
  obtain ⟨htest, hseqw, hpc⟩ := pair_words hcl
  simp only [datumSize] at hN hlen
  have hkt : keywordOf m.heap (fa m.heap (fa m.heap m.x)) = datumKw test := keywordOf_datum htest
  have hnil : (m.x == NILV) = false := nil_false hd (by simp)
  by_cases hte : test = .sym (kw "else")
  · have hke : (keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_ELSE) = true := by
      rw [hkt, datumKw_else, hte]; simp
    by_cases hmn : more = .nil
    · subst hmn hte
      have e : expandCondStep m = startBody (pushFrame (node m C_LAMBDA 0 0 NONE) X_BEGIN
          (node m C_LAMBDA 0 0 NONE).val KW_COND 0) (node m C_LAMBDA 0 0 NONE).val
          (fb m.heap (fa m.heap m.x)) KW_COND := by
        simp only [expandCondStep, hnil, hpl, hpc, Bool.and_self, hke, nil_true hmore,
          Bool.false_eq_true, ↓reduceIte]
      rw [e] at hone
      rw [expandCond_else_one]
      have hsub : footList m.heap (fb m.heap (fa m.heap m.x)) seq <+
          footList m.heap m.x (.pair (.pair (.sym (kw "else")) seq) .nil) :=
        (footList_cdr_sublist m.heap (fa m.heap m.x) (.sym (kw "else")) seq).trans
          (footList_car_sublist m.heap m.x _ .nil)
      obtain ⟨n, m', hr, he, hl⟩ := else_run (names := names) (src := src) IH hs hseqw (by omega)
        (by omega) (by simp only [expCost, datumCost]; omega) (hsub.nodup hs.tree)
      exact ⟨1 + n, m', hone.trans hr, he, fun e he' h0 =>
        ((hl e he' h0).mono fun j hj => hsub.subset hj).litsIn⟩
    · subst hte
      have e : expandCondStep m = syntaxError m M_BADFORM KW_COND := by
        simp only [expandCondStep, hnil, hpl, hpc, Bool.and_self, hke, nil_false hmore hmn,
          Bool.false_eq_true, ↓reduceIte]
      rw [e] at hone
      rw [expandCond_else_more hmn]
      exact ⟨1, _, hone, XEnd.error hs.t0_pos hs.noSyms X0 M_BADFORM KW_COND (by decide)
        ⟨rfl, kwCode_cond.symm⟩ (Nat.le_add_right _ _), fun _ he _ => by cases he⟩
  have hke : (keywordOf m.heap (fa m.heap (fa m.heap m.x)) == KW_ELSE) = false := by
    rw [hkt, datumKw_else]; simpa using hte
  by_cases hsn : seq = .nil
  · subst hsn
    have e : expandCondStep m = { pushFrameN m X_OR F_COND (fb m.heap m.x) 0 m.env with
        x := fa m.heap (fa m.heap m.x), mode := EXPAND } := by
      simp only [expandCondStep, hnil, hpl, hpc, Bool.and_self, hke, nil_true hseqw,
        Bool.false_eq_true, ↓reduceIte]
    rw [e] at hone
    have hsub : footList m.heap (fa m.heap (fa m.heap m.x)) test ++
        footList m.heap (fb m.heap m.x) more <+
          footList m.heap m.x (.pair (.pair test .nil) more) :=
      ((footList_car_sublist m.heap (fa m.heap m.x) test .nil).append (List.Sublist.refl _)).trans
        (footList_parts_sublist m.heap m.x _ more)
    obtain ⟨n, m', hr, he, hl⟩ := or_run (names := names) (src := src) IH hs F_COND (by decide)
      htest hmore (by omega) (by omega) (by omega) (by omega)
      (by simp only [expCost, datumCost]; omega) (hsub.nodup hs.tree)
    refine ⟨1 + n, m', hone.trans hr, ?_⟩
    have hf : flagRes F_COND more = expandCond more := by simp [flagRes, F_COND, F_AND]
    rw [expandCond_test_nil hte, ← hf]
    exact ⟨he, fun e he' h0 => ((hl e he' h0).mono fun j hj => hsub.subset hj).litsIn⟩
  by_cases ha : ∃ r, seq = .pair (.sym (kw "=>")) r
  · have hat : (isPair m.heap (fb m.heap (fa m.heap m.x)) &&
        keywordOf m.heap (fa m.heap (fb m.heap (fa m.heap m.x))) == KW_ARROW) = true :=
      (arrow_test hseqw).mpr ha
    have e : expandCondStep m = syntaxError m M_UNSUPPORTED KW_ARROW := by
      simp only [expandCondStep, hnil, hpl, hpc, Bool.and_self, hke, nil_false hseqw hsn, hat,
        Bool.false_eq_true, ↓reduceIte]
    rw [e] at hone
    obtain ⟨r, rfl⟩ := ha
    rw [expandCond_arrow hte]
    exact ⟨1, _, hone, XEnd.error hs.t0_pos hs.noSyms X0 M_UNSUPPORTED KW_ARROW (by decide)
      ⟨rfl, kwCode_arrow.symm⟩ (Nat.le_add_right _ _), fun _ he _ => by cases he⟩
  have hat : (isPair m.heap (fb m.heap (fa m.heap m.x)) &&
      keywordOf m.heap (fa m.heap (fb m.heap (fa m.heap m.x))) == KW_ARROW) = false := by
    rw [Bool.eq_false_iff]; exact fun h => ha ((arrow_test hseqw).mp h)
  have e : expandCondStep m = condIfStart m := by
    simp only [expandCondStep, condIfStart, hnil, hpl, hpc, Bool.and_self, hke,
      nil_false hseqw hsn, hat, Bool.false_eq_true, ↓reduceIte]
  rw [e] at hone
  rw [expandCond_if hte hsn (fun r e => ha ⟨r, e⟩)]
  obtain ⟨n, m', hr, he, hl⟩ := condIf_run (names := names) (src := src) IH hs hd
    (by simp only [datumSize]; omega) hsn
  exact ⟨1 + n, m', hone.trans hr, he, hl⟩

end XCond

open XCond

theorem modeSpec_or : ModeSpec EXP_OR := fun _ _ IH hN => by
  rw [← flagMode_or]; exact orAnd_spec F_OR (Or.inl rfl) IH hN

theorem modeSpec_and : ModeSpec EXP_AND := fun _ _ IH hN => by
  rw [← flagMode_and]; exact orAnd_spec F_AND (Or.inr rfl) IH hN

theorem formSpec_or : FormSpec (kw "or") := by
  intro N rest IH hN names src t0 tc m σ r hm hs hr
  have hd := hs.datum (by rw [hm]; decide)
  rw [modeResult_expand hm, expand_or] at hr
  obtain ⟨l, hl⟩ := expandStep_form hd isKeyword_or
  rw [kwCode_or, expandForm_or] at hl
  exact form_mode IH hN hs hm EXP_OR l (by decide) ((step_EXPAND names src hm).trans hl)
    (by rw [← hr]; rfl)

theorem formSpec_and : FormSpec (kw "and") := by
  intro N rest IH hN names src t0 tc m σ r hm hs hr
  have hd := hs.datum (by rw [hm]; decide)
  rw [modeResult_expand hm, expand_and] at hr
  obtain ⟨l, hl⟩ := expandStep_form hd isKeyword_and
  rw [kwCode_and, expandForm_and] at hl
  exact form_mode IH hN hs hm EXP_AND l (by decide) ((step_EXPAND names src hm).trans hl)
    (by rw [← hr]; rfl)

theorem modeSpec_cond : ModeSpec EXP_COND := fun _ _ IH hN => cond_spec IH hN

theorem formSpec_cond : FormSpec (kw "cond") := by
  intro N rest IH hN names src t0 tc m σ r hm hs hr
  have hd := hs.datum (by rw [hm]; decide)
  rw [modeResult_expand hm, expand_cond] at hr
  obtain ⟨l, hl⟩ := expandStep_form hd isKeyword_cond
  rw [kwCode_cond, expandForm_cond] at hl
  dsimp only at hl
  obtain ⟨-, hrest, -⟩ := pair_words hd
  by_cases hp : ∃ a b, rest = .pair a b
  · obtain ⟨a, b, rfl⟩ := hp
    rw [(pair_words hrest).2.2] at hl
    simp only [↓reduceIte] at hl
    exact form_mode IH hN hs hm EXP_COND l (by decide) ((step_EXPAND names src hm).trans hl)
      (by rw [← hr]; rfl)
  · have hp' : ∀ a b, rest ≠ .pair a b := fun a b e => hp ⟨a, b, e⟩
    rw [isPair_not hrest hp'] at hl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl
    have hng : NoGc m := ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩
    have hone := ReachOff.one (names := names) (src := src) hs.live (by rw [hm]; decide) hng
    rw [step_EXPAND names src hm, hl] at hone
    have hres : r = .error (.badForm (kw "cond")) := by
      cases rest with
      | pair a b => exact absurd rfl (hp' a b)
      | _ => exact (Option.some.inj hr).symm
    subst hres
    exact ⟨1, _, hone, XEnd.error hs.t0_pos hs.noSyms (xext_loc (XExt.refl hs.inv hs.live) l)
      M_BADFORM KW_COND (by decide) ⟨rfl, kwCode_cond.symm⟩ (Nat.le_add_right _ _),
      fun _ he _ => by cases he⟩


end Demos.Scheme.Refinement
