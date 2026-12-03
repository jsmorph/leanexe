module

public import Demos.Scheme.Refinement.EvalSpec
public import Demos.Scheme.Refinement.Space

@[expose] public section

/-! Question 26: the relations survive dropping from the map the locations that the configuration
does not reach.

The reference's `prepare` allocates the literals of every datum before the first rule, and the
machine places a literal's locations only when it expands the datum, so part R7 must keep those
locations without a place until then.  `TopRel.Stable` and `StepEnd` admit every `Grows`, which
may give such a location a place.  `configRep_restrict` lets part R7 drop it: the restriction of
the map to the locations that the configuration reaches (`RLoc`), with the identities of the
standard procedures, keeps `ConfigRep`, since every relation of a configuration names only
locations that it reaches.  The top level's relation `T` must survive the same restriction when it
keeps the literals of the pending forms (`TopRel.StableRestrict`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The map `φ` on the locations that `R` admits and on the identities of the standard procedures,
and no place for the other locations. -/
noncomputable def LocMap.restrict (φ : LocMap) (R : Loc → Prop) : LocMap := fun l =>
  match φ l with
  | some (.prim c) => some (.prim c)
  | some p => open Classical in if R l then some p else none
  | none => none

/-- The relation of the frames of the top level survives the restriction of the map to any set of
locations that holds the literals of the pending forms. -/
def TopRel.StableRestrict (T : TopRel) : Prop :=
  ∀ (φ : LocMap) (R : Loc → Prop) (h : Array Slot) (t : Nat) (w : UInt64)
    (pending : List TopForm) (rest : List (Except SyntaxError (List TopForm))),
    (∀ l ∈ topsLits pending, R l) → T φ h t w pending rest → T (φ.restrict R) h t w pending rest

/-- Question 26: a machine that represents a configuration represents it under the map restricted
to the locations that the configuration reaches.  As stated it is false: `KontRep.branch` relates
the condition of an `if`, which the reference's frame does not hold (see the devnotes). -/
def ConfigRepRestrict : Prop :=
  ∀ (T : TopRel) (φ : LocMap) (m : Machine) (c : Config), T.StableRestrict →
    ConfigRep φ T m c → ConfigRep (φ.restrict (RLoc c)) T m c

end Demos.Scheme.Refinement
