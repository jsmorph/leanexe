module

public import Demos.Scheme.Refinement.GcStable
public import Demos.Scheme.Refinement.ReadSpec
public import Demos.Scheme.Refinement.Restrict

@[expose] public section

/-! The relation of the frames of the top level in mode 2, which part R7 gives the parameter `T` of
`KontRep`.

At the bottom of every continuation of a run in mode 2 lies one frame of the top level: `E_TOP`,
whose field `b` holds the chain of the program's cells that remain, or `E_TOPC`, whose field `b`
holds the chain of the code of the current datum's pending forms and field `c` the chain of the
cells that remain.  `TopR` relates such a frame to the reference's frame `.top pending rest`: the
pending forms are the code's forms under the evaluator's constants (`RunConst`), and the remaining
cells hold as many data of the reader as `rest` has expansions.  Which data they are, and how the
reference's `rest` follows from them, lies in the reference's state, which part R7's invariant
relates.  `TopR` survives the evolution of the arena (`TopRel.Stable`), a collection
(`TopRel.StableGc`), and the restriction of the map (`TopRel.StableRestrict`), and its frames are no
frames of the printer (`TopRel.Bottom`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The chain of top-level forms of the evaluator's code at `w`, every node below `t`. -/
def RunTopChain (φ : LocMap) (h : Array Slot) (t : Nat) (w : UInt64) (fs : List TopForm) : Prop :=
  ∃ N : Nat → Prop, (∀ i, N i → i < t) ∧ TopChainRep h t N (RunConst φ h t) w fs

/-- The frame of the top level in mode 2: `E_TOP` with no pending form and the remaining cells in
field `b`, or `E_TOPC` with the code of the pending forms in field `b` and the remaining cells in
field `c`; either at the bottom of the continuation, with `NONE` in field `a`, and with as many
remaining data as `rest` has entries. -/
def TopR : TopRel := fun φ h t w pending rest =>
  (pending = [] ∧ ∃ i ds, FrameAt h t w i E_TOP 0 ∧ (h[i]!).a = NONE ∧
      ProgRep h t (h[i]!).b ds ∧ rest.length = ds.length) ∨
    (∃ i n ds, FrameAt h t w i E_TOPC n ∧ (h[i]!).a = NONE ∧
      RunTopChain φ h t (h[i]!).b pending ∧ ProgRep h t (h[i]!).c ds ∧ rest.length = ds.length)

/-- The stability properties that part R7 must prove of `TopR`. -/
def TopRStable : Prop := TopR.Stable ∧ TopR.StableGc ∧ TopR.StableRestrict ∧ TopR.Bottom

end Demos.Scheme.Refinement
