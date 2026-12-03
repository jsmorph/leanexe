module

public import Demos.Scheme.Refinement.ExpandApp
public import Demos.Scheme.Refinement.ExpandLambda
public import Demos.Scheme.Refinement.ExpandLet
public import Demos.Scheme.Refinement.ExpandCond
public import Demos.Scheme.Refinement.ExpandCase
public import Demos.Scheme.Refinement.ExpandQQ
public import Demos.Scheme.Refinement.ExpandTop

@[expose] public section

/-! The assembly of the induction of part R2 from its cases.  `xspec_of_parts` gives `XSpec` of
every datum from the statements of the atoms, of the applications whose operator is a variable or
no symbol, of the special forms of the keywords, and of the modes `EXP_AND`, `EXP_OR`, `EXP_COND`,
and `EXP_QQ`.  `keywordSpec_of` gives the statement of every keyword from those of the twenty
keywords of the reference's `keywords`.  With the cases of the modules `ExpandApp`, `ExpandLambda`,
`ExpandLet`, `ExpandCond`, `ExpandCase`, and `ExpandQQ`, they give `xspec_every`, and with it the
main statements of the part, `expanderSpec` and, through `topSpec_of` of `ExpandTop`, `topSpec`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw)

/-- `XSpec` of every datum from the cases of the induction: a datum in mode `EXPAND` is an atom, a
combination whose operator is a keyword, a variable, or no symbol, and the other four modes have
statements of their own. -/
theorem xspec_of_parts
    (hatom : ∀ d, (∀ a b, d ≠ .pair a b) → XSpecMode EXPAND d)
    (happSym : ∀ N s rest, XBelow N → datumSize (.pair (.sym s) rest) = N →
      Demos.Scheme.Semantics.isKeyword s = false → XSpecMode EXPAND (.pair (.sym s) rest))
    (happGen : ∀ N f rest, XBelow N → datumSize (.pair f rest) = N → (∀ s, f ≠ .sym s) →
      XSpecMode EXPAND (.pair f rest))
    (hforms : ∀ s, Demos.Scheme.Semantics.isKeyword s = true → FormSpec s)
    (hand : ModeSpec EXP_AND) (hor : ModeSpec EXP_OR) (hcond : ModeSpec EXP_COND)
    (hqq : ModeSpec EXP_QQ) : ∀ d, XSpec d := by
  refine xspec_all fun N d IH hN => xspec_of_modes ?_ (hor N d IH hN) (hand N d IH hN)
    (hcond N d IH hN) (hqq N d IH hN)
  by_cases hp : ∃ f rest, d = .pair f rest
  · obtain ⟨f, rest, rfl⟩ := hp
    by_cases hs : ∃ s, f = .sym s
    · obtain ⟨s, rfl⟩ := hs
      cases hk : Demos.Scheme.Semantics.isKeyword s
      · exact happSym N s rest IH hN hk
      · exact hforms s hk N rest IH hN
    · exact happGen N f rest IH hN fun s e => hs ⟨s, e⟩
  · exact hatom d fun a b e => hp ⟨a, b, e⟩

/-- The statement of every keyword from those of the twenty keywords, in the order of the
reference's `keywords`. -/
theorem keywordSpec_of (h1 : FormSpec (kw "=>")) (h2 : FormSpec (kw "and"))
    (h3 : FormSpec (kw "begin")) (h4 : FormSpec (kw "case")) (h5 : FormSpec (kw "cond"))
    (h6 : FormSpec (kw "define")) (h7 : FormSpec (kw "delay")) (h8 : FormSpec (kw "do"))
    (h9 : FormSpec (kw "else")) (h10 : FormSpec (kw "if")) (h11 : FormSpec (kw "lambda"))
    (h12 : FormSpec (kw "let")) (h13 : FormSpec (kw "let*")) (h14 : FormSpec (kw "letrec"))
    (h15 : FormSpec (kw "or")) (h16 : FormSpec (kw "quasiquote")) (h17 : FormSpec (kw "quote"))
    (h18 : FormSpec (kw "set!")) (h19 : FormSpec (kw "unquote"))
    (h20 : FormSpec (kw "unquote-splicing")) :
    ∀ s, Demos.Scheme.Semantics.isKeyword s = true → FormSpec s := by
  intro s hs
  unfold Demos.Scheme.Semantics.isKeyword at hs
  rw [List.contains_iff_mem] at hs
  simp only [Demos.Scheme.Semantics.keywords, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20]

/-- `XSpec` of every datum: the induction of part R2 with all its cases. -/
theorem xspec_every : ∀ d, XSpec d :=
  xspec_of_parts xspec_atom xspec_appSym xspec_appGen
    (keywordSpec_of formSpec_arrow formSpec_and formSpec_begin formSpec_case formSpec_cond
      formSpec_define formSpec_delay formSpec_do formSpec_else formSpec_if formSpec_lambda
      formSpec_let formSpec_letStar formSpec_letrec formSpec_or formSpec_quasiquote
      formSpec_quote formSpec_set formSpec_unquote formSpec_unquoteSplicing)
    modeSpec_and modeSpec_or modeSpec_cond modeSpec_qq

/-- The main statement of part R2 for expressions holds of the machine. -/
theorem expanderSpec : ExpanderSpec := expanderSpec_of xspec_every

/-- The main statement of part R2 for the top level holds of the machine. -/
theorem topSpec : TopSpec := topSpec_of xspec_every

end Demos.Scheme.Refinement
