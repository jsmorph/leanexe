module

public import Demos.Scheme.Refinement.StrSim
public import Demos.Scheme.Refinement.PortsSim

@[expose] public section

/-! The families' hypotheses together: the share `familyCost` of the strings family and the family
of ports, and the conclusion of `StepSpec familyCost` without the families' hypotheses.

The machine's `memberNext` reads the fields of its argument `p`, and for `assoc` of the car of the
next pair, without testing for pairs, where the reference reads `.undefined`, so the body of
`StrSim` of `memberNext` and of `assocNext` fails for some arguments that no program produces,
and today's machine meets neither (question 14 of the development journal, which records a
counterexample).  `stepSpec_next` therefore states the conclusion for every configuration but a
call of those two procedures outside the conditions `MemberArgs` and `AssocArgs`, which every
call in a run meets.  `familySim_of_next` and `stepSpec_families` state what follows once `StrSim`
of the two holds, as it would with guards on the three reads. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val Frame State Loc Prim Config)

/-- The share of the families: that of the strings family and that of the family of ports, each
0 outside its family. -/
def familyCost (p : Prim) (args : List Val) (s : State) : Nat :=
  strCost p args s + portsCost p args s

/-- One call of a procedure of the strings family whose arguments meet `P`, from `StrSimOn op P`:
the conclusion of `PrimSim` for that call, the check of the arity included. -/
theorem str_call_of {op : Demos.Scheme.Semantics.Strings.Op} {P : List Val → State → Prop}
    (h : StrSimOn op P) {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {tag : Loc}
    {args : List Val} {k : List Frame} {s : State} {w : Demos.Scheme.Semantics.Ports.World}
    (hT : T.Stable) (hc : ConfigRep φ T m (.apply (.proc tag (.prim (.strings op))) args k s))
    (hw : WorldRep src m w) (hP : P args s) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEndIO strCost T src φ m m' (.apply (.proc tag (.prim (.strings op))) args k s) w
        (stepIO (.apply (.proc tag (.prim (.strings op))) args k s) w) := by
  have hc' := hc
  obtain ⟨hmode, _, _, _, _, _, he⟩ := hc'
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [str_step src hc, str_stepIO]
  cases hacc : op.arity.accepts args.length with
  | true =>
    simp only [ite_true]
    exact h T src φ m tag args k s w hT hc hw hacc hP
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Str.error he hw .arity fun _ h => nomatch h

/-- `StrSim op` is `StrSimOn op` with no condition on the arguments. -/
theorem StrSim.on {op : Demos.Scheme.Semantics.Strings.Op} (h : StrSim op) :
    StrSimOn op fun _ _ => True :=
  fun T src φ m tag args k s w hT hc hw hacc _ => h T src φ m tag args k s w hT hc hw hacc

/-- A larger cost of the rule keeps `StepEndIO`. -/
theorem StepEndIO.mono {pc pc' : Prim → List Val → State → Nat} {T : TopRel}
    {src : LeanExe.Bytes} {φ : LocMap} {m m' : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (hle : stepCost pc c ≤ stepCost pc' c)
    (h : StepEndIO pc T src φ m m' c w r) : StepEndIO pc' T src φ m m' c w r := by
  obtain ⟨hregs, hend⟩ := h
  refine ⟨hregs, ?_⟩
  rcases hend with ⟨h1, h2, h3, h4⟩ | h | ⟨φ', h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, h2, h3, h4.imp_left fun h => by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨φ', h1, h2, h3, h4, by omega⟩)


/-- Every configuration's families' hypotheses hold for the share `familyCost`, given `StrSim` of
`memberNext` and `assocNext`, which today's machine does not meet (question 14). -/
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
`assocNext`, which today's machine does not meet (question 14). -/
theorem stepSpec_families (hm : StrSim .memberNext) (ha : StrSim .assocNext) (hnum : NumSim)
    (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World) (hT : T.Stable) (hB : T.Bottom)
    (hc : ConfigRep φ T m c) (hw : WorldRep src m w) (hr : EvalRule c) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧ StepEndIO familyCost T src φ m m' c w (stepIO c w) :=
  stepSpec familyCost hnum T src φ m c w hT hB hc hw hr (familySim_of_next hm ha c)

/-- The condition of question 14 on a procedure's arguments: `MemberArgs` for `memberNext`,
`AssocArgs` for `assocNext`, and none for the others. -/
def nextPred : Demos.Scheme.Semantics.Strings.Op → List Val → State → Prop
  | .memberNext => MemberArgs
  | .assocNext => AssocArgs
  | _ => fun _ _ => True

/-- Every procedure of the family meets `StrSimOn` with the condition `nextPred` of question 14. -/
theorem str_on (op : Demos.Scheme.Semantics.Strings.Op) : StrSimOn op (nextPred op) := by
  cases op with
  | memberNext => exact str_memberNext
  | assocNext => exact str_assocNext
  | charCompare ci r => exact (str_charCompare ci r).on
  | stringCompare ci r => exact (str_stringCompare ci r).on
  | equal => exact str_equal.on
  | member => exact str_member.on
  | assoc => exact str_assoc.on
  | isSymbol => exact str_isSymbol.on
  | symbolToString => exact str_symbolToString.on
  | stringToSymbol => exact str_stringToSymbol.on
  | numberToString => exact str_numberToString.on
  | stringToNumber => exact str_stringToNumber.on
  | isChar => exact str_isChar.on
  | isAlphabetic => exact str_isAlphabetic.on
  | isNumeric => exact str_isNumeric.on
  | isWhitespace => exact str_isWhitespace.on
  | isUpperCase => exact str_isUpperCase.on
  | isLowerCase => exact str_isLowerCase.on
  | charToInteger => exact str_charToInteger.on
  | integerToChar => exact str_integerToChar.on
  | charUpcase => exact str_charUpcase.on
  | charDowncase => exact str_charDowncase.on
  | isString => exact str_isString.on
  | stringLength => exact str_stringLength.on
  | stringToList => exact str_stringToList.on
  | listToString => exact str_listToString.on
  | makeString => exact str_makeString.on
  | string => exact str_string.on
  | stringRef => exact str_stringRef.on
  | stringSet => exact str_stringSet.on
  | substring => exact str_substring.on
  | stringAppend => exact str_stringAppend.on
  | makeVector => exact str_makeVector.on
  | vectorLength => exact str_vectorLength.on
  | vectorToList => exact str_vectorToList.on
  | vector => exact str_vector.on
  | vectorRef => exact str_vectorRef.on
  | vectorSet => exact str_vectorSet.on
  | equalNext => exact str_equalNext.on

/-- The configurations that the proofs cover without question 14: every configuration but a call
of `memberNext` or `assocNext` whose arguments are outside `MemberArgs` or `AssocArgs`. -/
def NextArgs : Config → Prop
  | .apply (.proc _ (.prim (.strings op))) args _ s => nextPred op args s
  | _ => True

/-- The conclusion of `StepSpec familyCost` without the families' hypotheses, for every
configuration that `NextArgs` admits: every rule that the evaluator's part covers is matched by
one or more steps of the machine of the export `run` in the console's world, given the numeric
layer. -/
theorem stepSpec_next (hnum : NumSim) (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap)
    (m : Machine) (c : Config) (w : Demos.Scheme.Semantics.Ports.World) (hT : T.Stable)
    (hB : T.Bottom) (hc : ConfigRep φ T m c) (hw : WorldRep src m w) (hr : EvalRule c)
    (hn : NextArgs c) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧ StepEndIO familyCost T src φ m m' c w (stepIO c w) := by
  by_cases hs : ∃ tag op args k s, c = .apply (.proc tag (.prim (.strings op))) args k s
  · obtain ⟨tag, op, args, k, s, rfl⟩ := hs
    obtain ⟨n, m', h0, hreach, hend⟩ := str_call_of (str_on op) hT hc hw hn
    exact ⟨n, m', h0, hreach, StepEndIO.mono (by simp only [stepCost, familyCost]; omega) hend⟩
  · refine stepSpec familyCost hnum T src φ m c w hT hB hc hw hr ?_
    match c, hs with
    | .apply (.proc tag (.prim (.strings op))) args k s, hs =>
      exact absurd ⟨tag, op, args, k, s, rfl⟩ hs
    | .apply (.proc _ (.prim (.flonum _))) _ _ _, _ => exact flonum_sim familyCost
    | .apply (.proc _ (.prim (.ports _))) _ _ _, _ =>
      exact PrimSim.mono (fun _ _ _ _ => Nat.le_add_left _ _) ports_sim
    | .apply (.proc _ (.prim .not)) _ _ _, _ | .apply (.proc _ (.prim .isBoolean)) _ _ _, _
    | .apply (.proc _ (.prim .eq)) _ _ _, _ | .apply (.proc _ (.prim .eqv)) _ _ _, _
    | .apply (.proc _ (.prim .isPair)) _ _ _, _ | .apply (.proc _ (.prim .cons)) _ _ _, _
    | .apply (.proc _ (.prim .car)) _ _ _, _ | .apply (.proc _ (.prim .cdr)) _ _ _, _
    | .apply (.proc _ (.prim .setCar)) _ _ _, _ | .apply (.proc _ (.prim .setCdr)) _ _ _, _
    | .apply (.proc _ (.prim (.cxr _))) _ _ _, _ | .apply (.proc _ (.prim .isNull)) _ _ _, _
    | .apply (.proc _ (.prim .isList)) _ _ _, _ | .apply (.proc _ (.prim .list)) _ _ _, _
    | .apply (.proc _ (.prim .length)) _ _ _, _ | .apply (.proc _ (.prim .append)) _ _ _, _
    | .apply (.proc _ (.prim .reverse)) _ _ _, _ | .apply (.proc _ (.prim .listRef)) _ _ _, _
    | .apply (.proc _ (.prim .memq)) _ _ _, _ | .apply (.proc _ (.prim .memv)) _ _ _, _
    | .apply (.proc _ (.prim .assq)) _ _ _, _ | .apply (.proc _ (.prim .assv)) _ _ _, _
    | .apply (.proc _ (.prim (.num _))) _ _ _, _
    | .apply (.proc _ (.prim .isProcedure)) _ _ _, _
    | .apply (.proc _ (.prim .apply)) _ _ _, _ | .apply (.proc _ (.prim .map)) _ _ _, _
    | .apply (.proc _ (.prim .forEach)) _ _ _, _ | .apply (.proc _ (.prim .callcc)) _ _ _, _
    | .apply (.proc _ (.prim .isVector)) _ _ _, _
    | .apply (.proc _ (.prim .listToVector)) _ _ _, _
    | .apply (.proc _ (.closure ..)) _ _ _, _ | .apply (.proc _ (.escape _)) _ _ _, _
    | .apply (.bool _) _ _ _, _ | .apply (.int _) _ _ _, _ | .apply (.char _) _ _ _, _
    | .apply (.sym _) _ _ _, _ | .apply .nil _ _ _, _ | .apply .unspecified _ _ _, _
    | .apply .undefined _ _ _, _ | .apply .eof _ _ _, _ | .apply (.pair ..) _ _ _, _
    | .apply (.vec ..) _ _ _, _ | .apply (.str ..) _ _ _, _
    | .eval .., _ | .ret .., _ | .halt .., _ | .fault _, _ => trivial

end Demos.Scheme.Refinement
