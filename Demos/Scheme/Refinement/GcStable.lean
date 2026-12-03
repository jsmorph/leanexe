module

public import Demos.Scheme.Refinement.GcRel

@[expose] public section

/-! Part G6 of the plan: the representation survives a collection, and the steps of `runStep`, which
may collect before a step from the evaluator's modes, simulate the rules of the reference.

A collection runs only at a boundary of the evaluator, where the machine represents a
configuration `.eval`, `.ret`, or `.apply`.  It keeps the representation under the map
`gcMap φ m ys`, the restriction of `φ` to the locations whose places the collection keeps: a traced
field, a byte, or the identity of a live slot, and the identity of a standard procedure.  Every
place that a relation of the configuration names is such a place, since the relations reach their
objects from the roots through traced fields, and the other locations of the store, which no
relation of the configuration reaches, leave the map.  The relation `T` of the frames of the top
level is a parameter of the relations, and `TopRel.StableGc` states the stability under a
collection that part R7's relation proves.

`collect_configRep` states the effect of a collection on `ConfigRep`, and `collect_worldRep` its
effect on the console's world.  `stepSpec_gc` lifts `StepSpec` to the steps of `runStep`: from a
machine that represents a configuration, `runStep` collects first or not, the machine `gcStart m`
from which it then steps represents the configuration and the world under a restriction of `φ`,
and the steps of the rule reach the end that `StepEndIO` states from `gcStart m`.
`runWith_eq` and `runStepFrom_of_runReach` of `Arena.lean` relate the steps of `runStep` to the
loop of `runWith`, and `ReachOff.runReach` the steps from other modes to steps of `runStep`.

For a collection at a machine that represents no configuration, `evalOk_collect` states the
invariants of evaluation after it, and `kontRep_collect`, `valRep_collect`, `argList_collect`,
`envRep_collect`, `runCode_collect`, `codeRep_collect`, `topRep_collect`, and
`topChainRep_collect` the relations of words whose targets are live. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The places that a collection of `m`, whose chain of interned symbols is `ys`, keeps: a traced
field of a live slot, a byte or the identity of a live slot, and the identity of a standard
procedure. -/
def GcPlace (m : Machine) (ys : List Nat) : Place → Prop
  | .field i f => Live m ys i ∧ Traced (m.heap[i]!).kind f
  | .byte i _ => Live m ys i
  | .obj i => Live m ys i
  | .prim _ => True

open Classical in
/-- The map after a collection of `m`: `φ` on the locations whose places the collection keeps, and
no place for the others. -/
noncomputable def gcMap (φ : LocMap) (m : Machine) (ys : List Nat) : LocMap := fun l =>
  match φ l with
  | some p => if GcPlace m ys p then some p else none
  | none => none

/-- The relation of the frames of the top level survives a collection whose chain `ys` of interned
symbols holds symbols: when every slot in use that the frame word `w` refers to is live, the
relation holds of the collected arena under the map that the collection keeps.  The collection
rewrites field `c` of the live slots of `ys`, which is a symbol's link in the table and no field
that a relation reads.  Part R7's relation proves it beside `TopRel.Stable`. -/
def TopRel.StableGc (T : TopRel) : Prop :=
  ∀ (φ : LocMap) (m : Machine) (ys : List Nat) (m' : Machine) (w : UInt64)
    (pending : List TopForm) (rest : List (Except SyntaxError (List TopForm))),
    GcPre m ys → (∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) → Collected m ys m' →
    MapOk φ m.heap m.top.toNat →
    (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) →
    T φ m.heap m.top.toNat w pending rest → T (gcMap φ m ys) m'.heap m.top.toNat w pending rest

theorem gcMap_eq_some {φ : LocMap} {m : Machine} {ys : List Nat} {l : Loc} {p : Place} :
    gcMap φ m ys l = some p ↔ φ l = some p ∧ GcPlace m ys p := by
  unfold gcMap
  cases φ l with
  | none => exact ⟨fun h => (nomatch h), fun ⟨h, _⟩ => (nomatch h)⟩
  | some q =>
    dsimp only
    by_cases hq : GcPlace m ys q
    · rw [ite_eq_left hq]
      exact ⟨fun h => ⟨h, by cases h; exact hq⟩, fun h => h.1⟩
    · rw [ite_eq_right hq]
      exact ⟨fun h => (nomatch h), fun ⟨h, hg⟩ => by cases h; exact absurd hg hq⟩

/-- `gcMap φ m ys` is `φ` restricted to the places that the collection keeps. -/
theorem gcMap_restricts (φ : LocMap) (m : Machine) (ys : List Nat) :
    GcRel.Restricts m ys φ (gcMap φ m ys) where
  sub := fun _ _ h => (gcMap_eq_some.mp h).1
  field := fun _ _ _ h hl ht => gcMap_eq_some.mpr ⟨h, hl, ht⟩
  byte := fun _ _ _ h hl => gcMap_eq_some.mpr ⟨h, hl⟩
  obj := fun _ _ h hl => gcMap_eq_some.mpr ⟨h, hl⟩
  prim := fun _ _ h => gcMap_eq_some.mpr ⟨h, trivial⟩
  live := fun _ p i h hs => by
    have hg := (gcMap_eq_some.mp h).2
    cases p with
    | field j _ => obtain rfl : j = i := Option.some.inj hs; exact hg.1
    | byte j _ => obtain rfl : j = i := Option.some.inj hs; exact hg
    | obj j => obtain rfl : j = i := Option.some.inj hs; exact hg
    | prim _ => exact nomatch hs
  traced := fun _ _ _ h => (gcMap_eq_some.mp h).2.2

theorem gcMap_sub (φ : LocMap) (m : Machine) (ys : List Nat) : LocMap.Sub (gcMap φ m ys) φ :=
  (gcMap_restricts φ m ys).sub

/-! ## A collection at any machine with the invariants of evaluation -/

section Collect

variable {φ : LocMap} {T : TopRel} {m : Machine} {ys : List Nat}

/-- The machine `collect m` after a collection whose chain `ys` holds symbols. -/
theorem gcRun_collect (hp : GcPre m ys) (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) :
    GcRel.GcRun m ys (collect m) :=
  ⟨hp, collect_spec hp, hys⟩

/-- A machine with the invariants of evaluation meets the precondition of a collection, with its
chain of interned symbols. -/
theorem gcPre_of_evalOk {s : State} (hok : EvalOk φ T m s) :
    ∃ ys, GcPre m ys ∧ ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL := by
  obtain ⟨ys, hl, -, -⟩ := hok.chain
  exact ⟨ys, GcRel.gcPre hok.inv hl, GcRel.symList_kinds hl⟩

/-- The invariants of evaluation survive a collection, under the map that the collection keeps. -/
theorem evalOk_collect {s : State} (hT : T.StableGc) (hp : GcPre m ys) (hok : EvalOk φ T m s) :
    EvalOk (gcMap φ m ys) T (collect m) s := by
  obtain ⟨hys, hall⟩ := GcRel.chain_of_evalOk hok hp
  exact (gcRun_collect hp hys).evalOk (gcMap_restricts φ m ys)
    (fun w pending rest hw hr => hT φ m ys _ w pending rest hp hys (collect_spec hp) hok.map hw hr)
    hall hok

/-- A continuation from a word whose targets are live survives a collection. -/
theorem kontRep_collect {w : UInt64} {k : List Frame} (hT : T.StableGc) (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) (hφ : MapOk φ m.heap m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hk : KontRep φ m.heap m.top.toNat T w k) :
    KontRep (gcMap φ m ys) (collect m).heap m.top.toNat T w k :=
  (gcRun_collect hp hys).kontRep (gcMap_restricts φ m ys)
    (fun w pending rest hw hr => hT φ m ys _ w pending rest hp hys (collect_spec hp) hφ hw hr) hk hw

/-- A value from a word whose targets are live survives a collection. -/
theorem valRep_collect {w : UInt64} {v : Val} (hT : T.StableGc) (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) (hφ : MapOk φ m.heap m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hv : ValRep φ m.heap m.top.toNat T w v) :
    ValRep (gcMap φ m ys) (collect m).heap m.top.toNat T w v :=
  (gcRun_collect hp hys).valRep (gcMap_restricts φ m ys)
    (fun w pending rest hw hr => hT φ m ys _ w pending rest hp hys (collect_spec hp) hφ hw hr) hv hw

/-- An argument list from a word whose targets are live survives a collection. -/
theorem argList_collect {w : UInt64} {vs : List Val} (hT : T.StableGc) (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) (hφ : MapOk φ m.heap m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hv : ArgList φ m.heap m.top.toNat T w vs) :
    ArgList (gcMap φ m ys) (collect m).heap m.top.toNat T w vs :=
  (gcRun_collect hp hys).argList (gcMap_restricts φ m ys)
    (fun w pending rest hw hr => hT φ m ys _ w pending rest hp hys (collect_spec hp) hφ hw hr) hv hw

/-- An environment from a word whose targets are live survives a collection. -/
theorem envRep_collect {w : UInt64} {ρ : Env} (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (he : EnvRep φ m.heap m.top.toNat w ρ) :
    EnvRep (gcMap φ m ys) (collect m).heap m.top.toNat w ρ :=
  (gcRun_collect hp hys).envRep (gcMap_restricts φ m ys) he hw

/-- The evaluator's code from a word whose targets are live survives a collection. -/
theorem runCode_collect {w : UInt64} {σ : List Var} {e : Expr} (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hc : RunCode φ m.heap m.top.toNat σ w e) :
    RunCode (gcMap φ m ys) (collect m).heap m.top.toNat σ w e :=
  (gcRun_collect hp hys).runCode (gcMap_restricts φ m ys) hc hw

/-- The evaluator's constants survive a collection at a live constant node. -/
theorem runConst_collect (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) :
    ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 →
      (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) →
      RunConst φ m.heap m.top.toNat i w k → RunConst (gcMap φ m ys) (collect m).heap m.top.toNat i w k :=
  (gcRun_collect hp hys).runConstGc (gcMap_restricts φ m ys)

/-- The expander's constants survive a collection at a live constant node. -/
theorem expConst_collect (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) :
    ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 →
      (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) →
      ExpConst m.heap m.top.toNat i w k → ExpConst (collect m).heap m.top.toNat i w k :=
  (gcRun_collect hp hys).expConstGc

/-- Code whose nodes lie below `top`, from a word whose targets are live, survives a collection,
for a constant relation `K` that survives it as `K'`. -/
theorem codeRep_collect {K K' : Nat → UInt64 → Const → Prop} {N : Nat → Prop} {σ : List Var}
    {w : UInt64} {e : Expr} (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL)
    (hK : ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 →
      (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) → K i w k → K' i w k)
    (hN : ∀ i, N i → i < m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hc : CodeRep m.heap m.top.toNat N K σ w e) : CodeRep (collect m).heap m.top.toNat N K' σ w e :=
  (gcRun_collect hp hys).codeRep hK hN hc hw

/-- A top-level form whose nodes lie below `top`, from a word whose targets are live, survives a
collection, for a constant relation `K` that survives it as `K'`. -/
theorem topRep_collect {K K' : Nat → UInt64 → Const → Prop} {N : Nat → Prop} {w : UInt64}
    {f : TopForm} (hp : GcPre m ys) (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL)
    (hK : ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 →
      (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) → K i w k → K' i w k)
    (hN : ∀ i, N i → i < m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hf : TopRep m.heap m.top.toNat N K w f) : TopRep (collect m).heap m.top.toNat N K' w f :=
  (gcRun_collect hp hys).topRep hK hN hf hw

/-- The chain of a datum's top-level forms, from a word whose targets are live, survives a
collection, for a constant relation `K` that survives it as `K'`. -/
theorem topChainRep_collect {K K' : Nat → UInt64 → Const → Prop} {N : Nat → Prop} {w : UInt64}
    {fs : List TopForm} (hp : GcPre m ys) (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL)
    (hK : ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 →
      (∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j) → K i w k → K' i w k)
    (hN : ∀ i, N i → i < m.top.toNat)
    (hw : ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j)
    (hf : TopChainRep m.heap m.top.toNat N K w fs) :
    TopChainRep (collect m).heap m.top.toNat N K' w fs :=
  (gcRun_collect hp hys).topChainRep hK hN hf hw

end Collect

/-! ## The main statements -/

/-- A collection at a boundary of the evaluator keeps the representation of the configuration: with
`ys` the chain of interned symbols, on which `collect_spec` states the collection, the machine
`collect m` represents `c` under `gcMap φ m ys`.  With the mode, the status 0 leaves the
configurations `.eval`, `.ret`, and `.apply`. -/
theorem collect_configRep {φ : LocMap} {T : TopRel} {m : Machine} {c : Config}
    (hT : T.StableGc) (hc : ConfigRep φ T m c)
    (hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) (hs : m.status = 0) :
    ∃ ys, GcPre m ys ∧ Collected m ys (collect m) ∧
      ConfigRep (gcMap φ m ys) T (collect m) c := by
  obtain ⟨s, hok⟩ := GcRel.evalOk_of hc hb hs
  obtain ⟨ys, hp, hys⟩ := gcPre_of_evalOk hok
  have hC := collect_spec hp
  exact ⟨ys, hp, hC, (gcRun_collect hp hys).configRep (gcMap_restricts φ m ys)
    (fun w pending rest hw hr => hT φ m ys _ w pending rest hp hys hC hok.map hw hr)
    (GcRel.chain_of_evalOk hok hp).2 hc hb hs⟩

/-- A collection keeps the console's world, which lies in registers that the collection keeps and
in the output buffer below `outCap`. -/
theorem collect_worldRep {src : LeanExe.Bytes} {m : Machine} {ys : List Nat}
    {w : Demos.Scheme.Semantics.Ports.World} (hm : Inv m) (hp : GcPre m ys)
    (hw : WorldRep src m w) : WorldRep src (collect m) w := by
  have hC := collect_spec hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw
  have hlen := hm.len_le
  refine ⟨by rw [GcRel.host_eq hC]; exact h1, by rw [GcRel.flags_eq hC]; exact h2,
    by rw [GcRel.pos_eq hC]; exact h3, h4,
    by rw [GcRel.outMark_eq hC, GcRel.outLen_eq hC]; exact h5,
    by rw [GcRel.outLen_eq hC]; exact h6, ?_, fun i hi => ?_⟩
  · rw [hC.output 0 (by omega)]; exact h7
  · rw [hC.output (i + 1) (by omega)]; exact h8 i hi

/-- The main statement of part G6: every rule that the evaluator's part covers is matched by steps
of `runStep`, the step of the loop of `runWith`, from a machine that represents its configuration
and the console's world.  `runStep` takes its first step from `gcStart m`, the machine collected or
not, which represents the configuration and the world under a restriction `φ₀` of `φ`: `φ`
itself when no collection runs, and `gcMap φ m ys` after a collection on the chain `ys`.  The `n`
steps reach the end of the rule that `StepEndIO` states from `gcStart m`, given `StepSpec` and the
stability of `T` under a collection. -/
theorem stepSpec_gc {pc : Prim → List Val → State → Nat} (hspec : StepSpec pc) (hnum : NumSim)
    {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (hT : T.Stable) (hTg : T.StableGc) (hB : T.Bottom)
    (hc : ConfigRep φ T m c) (hw : WorldRep src m w) (hrule : EvalRule c)
    (hfam : FamilySim pc c) :
    ∃ φ₀ n m', LocMap.Sub φ₀ φ ∧
      ((gcStart m = m ∧ φ₀ = φ) ∨
        ∃ ys, GcPre m ys ∧ Collected m ys (gcStart m) ∧ φ₀ = gcMap φ m ys) ∧
      ConfigRep φ₀ T (gcStart m) c ∧
      WorldRep src (gcStart m) w ∧ 0 < n ∧ RunReach names src n m m' ∧
      StepEndIO pc T src φ₀ (gcStart m) m' c w (stepIO c w) := by
  obtain ⟨hs, hb, hinv⟩ := GcRel.evalRule_state hc hrule
  have hd : m.mode ≠ DONE := by rcases hb with h | h | h <;> rw [h] <;> decide
  have hrun : ∀ n m', RuleReach names src n (gcStart m) m' → RunReach names src n m m' := by
    rintro n m' ⟨hn, -, -, hr⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine .next hs hd ?_
    rw [runStep_eq]
    exact ReachOff.runReach hr
  by_cases hg : ((m.mode == EVAL || m.mode == RETURN || m.mode == APPLY) && collectDue m) = true
  · have e : gcStart m = collect m := by unfold gcStart; rw [ite_eq_left hg]
    obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep hTg hc hb hs
    have hw' := collect_worldRep hinv hp hw
    rw [← e] at hC hc' hw'
    obtain ⟨n, m', hr, hend⟩ :=
      hspec hnum T src (gcMap φ m ys) (gcStart m) c w hT hB hc' hw' hrule hfam
    exact ⟨gcMap φ m ys, n, m', gcMap_sub φ m ys, Or.inr ⟨ys, hp, hC, rfl⟩, hc', hw', hr.1,
      hrun n m' hr, hend⟩
  · have e : gcStart m = m := by unfold gcStart; rw [ite_eq_right hg]
    obtain ⟨n, m', hr, hend⟩ := hspec hnum T src φ m c w hT hB hc hw hrule hfam
    rw [← e] at hr hend
    exact ⟨φ, n, m', fun _ _ h => h, Or.inl ⟨e, rfl⟩, by rw [e]; exact hc, by rw [e]; exact hw,
      hr.1, hrun n m' hr, hend⟩

end Demos.Scheme.Refinement
