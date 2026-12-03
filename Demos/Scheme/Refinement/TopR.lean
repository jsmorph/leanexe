module

public import Demos.Scheme.Refinement.GcStable
public import Demos.Scheme.Refinement.ReadSpec

@[expose] public section

/-! The relation of the frame of the top level in mode 2, which part R7 gives the parameter `T` of
`KontRep`.

The machine expands every datum of the program before the evaluation, as the reference's `prepare`
does (question 31): each pair of the program's list then holds in field `a` the chain of its
datum's top-level forms, or the node `C_SYNERR` that records its syntax error.  At the bottom of
every continuation of a run in mode 2 lies the frame `E_TOP`, the reference's frame
`.top pending rest`: field `b` holds the chain of the current datum's pending forms and field `c`
the pairs of the prepared program that remain.  `TopR` relates such a frame to the reference's
frame: the pending forms and the remaining entries' forms are the code's forms under the
evaluator's constants (`RunConst`), and a remaining syntax error is its node's status and irritant.
`TopR` must survive the evolution of the arena (`TopRel.Stable`) and a collection
(`TopRel.StableGc`), and its frame is no frame of the printer (`TopRel.Bottom`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The chain of top-level forms of the evaluator's code at `w`, every node below `t`. -/
def RunTopChain (φ : LocMap) (h : Array Slot) (t : Nat) (w : UInt64) (fs : List TopForm) : Prop :=
  ∃ N : Nat → Prop, (∀ i, N i → i < t) ∧ TopChainRep h t N (RunConst φ h t) w fs

/-- The record of a datum's syntax error `e` at `w`: a node `C_SYNERR` with the error's status in
field `c` and its irritant in field `d`, `NONE` in field `b`, and in field `a`, which the
collector traces, the irritant of a duplicate (a symbol) and `NONE` for the other errors. -/
def SynNode (h : Array Slot) (t : Nat) (w : UInt64) (e : SyntaxError) : Prop :=
  ∃ i n, Obj t w i ∧ (h[i]!).kind = mkKind K_CODE C_SYNERR n ∧ (h[i]!).b = NONE ∧
    (h[i]!).a = (if (h[i]!).c = S_SYNTAX + M_DUPLICATE then (h[i]!).d else NONE) ∧
    SynErr h t (h[i]!).c (h[i]!).d e

/-- An entry of the prepared program at `w`: the chain of a datum's top-level forms under the
evaluator's constants, or the record of its syntax error. -/
def PrepEntry (φ : LocMap) (h : Array Slot) (t : Nat) (w : UInt64) :
    Except SyntaxError (List TopForm) → Prop
  | .ok fs => RunTopChain φ h t w fs
  | .error e => SynNode h t w e

/-- The prepared program from the pair `w`: the list of the program's pairs, ending at `NILV`, each
with the entry of its datum in field `a`. -/
inductive PrepRep (φ : LocMap) (h : Array Slot) (t : Nat) :
    UInt64 → List (Except SyntaxError (List TopForm)) → Prop
  | nil : PrepRep φ h t NILV []
  | cons {w : UInt64} {i : Nat} {n : UInt64} {x : Except SyntaxError (List TopForm)}
      {xs : List (Except SyntaxError (List TopForm))} : Obj t w i →
      (h[i]!).kind = mkKind K_PAIR 0 n → PrepEntry φ h t (h[i]!).a x →
      PrepRep φ h t (h[i]!).b xs → PrepRep φ h t w (x :: xs)

/-- The frame of the top level in mode 2: `E_TOP` at the bottom of the continuation, with `NONE` in
field `a`, the code of the pending forms in field `b`, and the prepared program that remains in
field `c`. -/
def TopR : TopRel := fun φ h t w pending rest =>
  ∃ i n, FrameAt h t w i E_TOP n ∧ (h[i]!).a = NONE ∧ RunTopChain φ h t (h[i]!).b pending ∧
    PrepRep φ h t (h[i]!).c rest

/-- The stability properties that part R7 must prove of `TopR`. -/
def TopRStable : Prop := TopR.Stable ∧ TopR.StableGc ∧ TopR.Bottom

end Demos.Scheme.Refinement
