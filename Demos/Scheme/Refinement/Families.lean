module

public import Demos.Scheme.Refinement.StrSim
public import Demos.Scheme.Refinement.PortsSim

@[expose] public section

/-! The families' hypotheses together: the share `familyCost` of the strings family and the family
of ports, `FamilySim familyCost c` for every configuration, and `StepSpec` without the families'
hypotheses.  The strings family's hypothesis rests on `StrSim` of `memberNext` and `assocNext`,
which question 14 of the development journal leaves open, so both theorems take them. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val Frame State Loc Prim Config)

/-- The share of the families: that of the strings family and that of the family of ports, each
0 outside its family. -/
def familyCost (p : Prim) (args : List Val) (s : State) : Nat :=
  strCost p args s + portsCost p args s

/-- Every configuration's families' hypotheses hold for the share `familyCost`. -/
theorem familySim_of_next (hm : StrSim .memberNext) (ha : StrSim .assocNext) (c : Config) :
    FamilySim familyCost c := by
  match c with
  | .apply (.proc _ (.prim (.strings _))) _ _ _ =>
    exact PrimSim.mono (fun _ _ _ _ => Nat.le_add_right _ _) (strings_sim_of_next hm ha)
  | .apply (.proc _ (.prim (.flonum _))) _ _ _ => exact flonum_sim familyCost
  | .apply (.proc _ (.prim (.ports _))) _ _ _ =>
    exact PrimSim.mono (fun _ _ _ _ => Nat.le_add_left _ _) ports_sim
  | .apply (.proc _ (.prim .not)) _ _ _ | .apply (.proc _ (.prim .isBoolean)) _ _ _
  | .apply (.proc _ (.prim .eq)) _ _ _ | .apply (.proc _ (.prim .eqv)) _ _ _
  | .apply (.proc _ (.prim .isPair)) _ _ _ | .apply (.proc _ (.prim .cons)) _ _ _
  | .apply (.proc _ (.prim .car)) _ _ _ | .apply (.proc _ (.prim .cdr)) _ _ _
  | .apply (.proc _ (.prim .setCar)) _ _ _ | .apply (.proc _ (.prim .setCdr)) _ _ _
  | .apply (.proc _ (.prim (.cxr _))) _ _ _ | .apply (.proc _ (.prim .isNull)) _ _ _
  | .apply (.proc _ (.prim .isList)) _ _ _ | .apply (.proc _ (.prim .list)) _ _ _
  | .apply (.proc _ (.prim .length)) _ _ _ | .apply (.proc _ (.prim .append)) _ _ _
  | .apply (.proc _ (.prim .reverse)) _ _ _ | .apply (.proc _ (.prim .listRef)) _ _ _
  | .apply (.proc _ (.prim .memq)) _ _ _ | .apply (.proc _ (.prim .memv)) _ _ _
  | .apply (.proc _ (.prim .assq)) _ _ _ | .apply (.proc _ (.prim .assv)) _ _ _
  | .apply (.proc _ (.prim (.num _))) _ _ _ | .apply (.proc _ (.prim .isProcedure)) _ _ _
  | .apply (.proc _ (.prim .apply)) _ _ _ | .apply (.proc _ (.prim .map)) _ _ _
  | .apply (.proc _ (.prim .forEach)) _ _ _ | .apply (.proc _ (.prim .callcc)) _ _ _
  | .apply (.proc _ (.prim .isVector)) _ _ _ | .apply (.proc _ (.prim .listToVector)) _ _ _
  | .apply (.proc _ (.closure ..)) _ _ _ | .apply (.proc _ (.escape _)) _ _ _
  | .apply (.bool _) _ _ _ | .apply (.int _) _ _ _ | .apply (.char _) _ _ _
  | .apply (.sym _) _ _ _ | .apply .nil _ _ _ | .apply .unspecified _ _ _
  | .apply .undefined _ _ _ | .apply .eof _ _ _ | .apply (.pair ..) _ _ _
  | .apply (.vec ..) _ _ _ | .apply (.str ..) _ _ _
  | .eval .. | .ret .. | .halt .. | .fault _ => trivial

/-- `StepSpec` for the share `familyCost` with the families' hypotheses discharged: every rule
that the evaluator's part covers is matched by one or more steps of the machine of the export
`run` in the console's world, given the numeric layer and `StrSim` of `memberNext` and
`assocNext`. -/
theorem stepSpec_families (hm : StrSim .memberNext) (ha : StrSim .assocNext) (hnum : NumSim)
    (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World) (hT : T.Stable) (hB : T.Bottom)
    (hc : ConfigRep φ T m c) (hw : WorldRep src m w) (hr : EvalRule c) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧ StepEndIO familyCost T src φ m m' c w (stepIO c w) :=
  stepSpec familyCost hnum T src φ m c w hT hB hc hw hr (familySim_of_next hm ha c)

end Demos.Scheme.Refinement
