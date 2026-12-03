module

public import Demos.Scheme.Refinement.Foot

@[expose] public section

/-! The slots of the literals of the expander's code.  `codeFoot h w e` lists, for the code at the
word `w` of the expression `e`, the slots of the representation of each constant datum that is a
pair, a string, or a vector, in the order in which the reference's `allocExpr` allocates the
literals' locations, read through the fields that `CodeRep` reads.  `topChainFoot` does the same
for the chain of a datum's top-level forms, in the order of `allocTops`.  When the list has no
repeats, the literals take disjoint slots, which part R7 needs to place each literal's locations of
the reference on slots of its own. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Expr Const TopForm)

mutual

/-- The slots of the literals of the code at `w` for `e`. -/
def codeFoot (h : Array Slot) : UInt64 → Expr → List Nat
  | w, .const (.datum d) => if d.compound then footList h (h[refIdx w]!).a d else []
  | _, .const _ => []
  | _, .var _ => []
  | w, .set _ e => codeFoot h (h[refIdx w]!).b e
  | w, .ite c a b =>
    let c1 := (h[refIdx w]!).a
    let c2 := (h[refIdx c1]!).b
    let c3 := (h[refIdx c2]!).b
    codeFoot h (h[refIdx c1]!).a c ++ codeFoot h (h[refIdx c2]!).a a ++
      codeFoot h (h[refIdx c3]!).a b
  | w, .lam _ _ body last => chainLastFoot h (h[refIdx w]!).c body last
  | w, .app f args => codeFoot h (h[refIdx w]!).a f ++ chainFoot h (h[refIdx w]!).b args
termination_by _ e => sizeOf e

/-- The slots of the literals of the chain of code cells at `w` for the expressions `es`. -/
def chainFoot (h : Array Slot) : UInt64 → List Expr → List Nat
  | _, [] => []
  | w, e :: es => codeFoot h (h[refIdx w]!).a e ++ chainFoot h (h[refIdx w]!).b es
termination_by _ es => sizeOf es

/-- The slots of the literals of the chain of code cells at `w` for the expressions `es` followed
by `last`, the chain of a body. -/
def chainLastFoot (h : Array Slot) : UInt64 → List Expr → Expr → List Nat
  | w, [], last => codeFoot h (h[refIdx w]!).a last
  | w, e :: es, last => codeFoot h (h[refIdx w]!).a e ++ chainLastFoot h (h[refIdx w]!).b es last
termination_by _ es last => sizeOf es + sizeOf last

end

/-- The slots of the literals of a top-level form at `w`: an expression's code, or the code of a
definition's expression in field `b` of its node. -/
def topFoot (h : Array Slot) (w : UInt64) : TopForm → List Nat
  | .expr e => codeFoot h w e
  | .define _ e => codeFoot h (h[refIdx w]!).b e

/-- The slots of the literals of the chain of top-level forms at `w`. -/
def topChainFoot (h : Array Slot) : UInt64 → List TopForm → List Nat
  | _, [] => []
  | w, f :: fs => topFoot h (h[refIdx w]!).a f ++ topChainFoot h (h[refIdx w]!).b fs

/-- The literals of the code at `w` for `e` take disjoint slots, all of them in `U`. -/
def LitsIn (h : Array Slot) (w : UInt64) (e : Expr) (U : Nat → Prop) : Prop :=
  (codeFoot h w e).Nodup ∧ ∀ j ∈ codeFoot h w e, U j

/-- The literals of the chain of top-level forms at `w` take disjoint slots, all of them in `U`. -/
def TopLitsIn (h : Array Slot) (w : UInt64) (fs : List TopForm) (U : Nat → Prop) : Prop :=
  (topChainFoot h w fs).Nodup ∧ ∀ j ∈ topChainFoot h w fs, U j

end Demos.Scheme.Refinement
