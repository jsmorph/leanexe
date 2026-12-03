module

public import Demos.Scheme.Refinement.ExpandList

@[expose] public section

/-! The cases of the induction of part R2.  `XSpecMode mode d` is `XSpec d` for the starts in the
mode `mode`, `FormSpec s` the statement of the special form of the keyword `s` for every datum of
a given size under the hypothesis of the induction, and `ModeSpec mode` the same for every datum in
the mode `mode`, one of the modes `EXP_OR`, `EXP_AND`, `EXP_COND`, and `EXP_QQ`, which continue the
forms `or`, `and`, `cond`, and `quasiquote`.  `xspec_of_modes` gives `XSpec d` from the statements
of the five modes. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- `XSpec d` for the starts in the mode `mode`. -/
def XSpecMode (mode : UInt64) (d : Datum) : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc : Nat) (m : Machine) (σ : List Var)
    (r : Except SyntaxError Expr), m.mode = mode → XStart t0 tc m d σ →
    modeResult m.mode m.nargs d = some r →
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ (expCost d) r ∧
      ∀ e, r = .ok e → m'.status = 0 → LitsIn m'.heap m'.val e (FootIn m.heap m.x d)

/-- The special form of the keyword `s` in mode `EXPAND`, for every datum `(s . rest)` of the size
`N` under the hypothesis of the induction. -/
def FormSpec (s : Sym) : Prop :=
  ∀ (N : Nat) (rest : Datum), XBelow N → datumSize (.pair (.sym s) rest) = N →
    XSpecMode EXPAND (.pair (.sym s) rest)

/-- The mode `mode` for every datum of the size `N` under the hypothesis of the induction. -/
def ModeSpec (mode : UInt64) : Prop :=
  ∀ (N : Nat) (d : Datum), XBelow N → datumSize d = N → XSpecMode mode d

/-- Only the five modes of `modeResult` start an expansion. -/
theorem xspec_of_modes {d : Datum} (h1 : XSpecMode EXPAND d) (h2 : XSpecMode EXP_OR d)
    (h3 : XSpecMode EXP_AND d) (h4 : XSpecMode EXP_COND d) (h5 : XSpecMode EXP_QQ d) :
    XSpec d := by
  intro names src t0 tc m σ r hs hr
  by_cases e1 : m.mode = EXPAND
  · exact h1 names src t0 tc m σ r e1 hs hr
  by_cases e2 : m.mode = EXP_OR
  · exact h2 names src t0 tc m σ r e2 hs hr
  by_cases e3 : m.mode = EXP_AND
  · exact h3 names src t0 tc m σ r e3 hs hr
  by_cases e4 : m.mode = EXP_COND
  · exact h4 names src t0 tc m σ r e4 hs hr
  by_cases e5 : m.mode = EXP_QQ
  · exact h5 names src t0 tc m σ r e5 hs hr
  exfalso
  unfold modeResult at hr
  simp [e1, e2, e3, e4, e5] at hr

end Demos.Scheme.Refinement
