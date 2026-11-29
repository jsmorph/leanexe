module

public import Demos.Scheme.Refinement.ExpandSpec

@[expose] public section

/-! The statements of part R3: each rule of the reference machine's `step` that consumes no frame
of the top level is matched by one or more steps of the machine's evaluator.

`ConfigRep φ T m c` relates the machine to a configuration: the mode, the registers of the
evaluator against the configuration's expression, value, arguments, environment, and
continuation, and `EvalOk`, the invariants of the arena, the map, the store, the top-level
environment, and the symbols.  `StepSpec` states the simulation of one rule with the cost of its
allocations, so that the composition of part R7 bounds the arena that a terminating run needs.
The standard procedures of the numeric layer and of each family are a hypothesis `PrimSim`, which
part R5 and each family prove for its own procedures; the families are empty today, and their
hypotheses hold by the emptiness of their operation types. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The invariants of evaluation: the shape of the record, no decided outcome, the map, the
store, the top-level environment, interned symbols, and every symbol slot a symbol with a
spelling. -/
structure EvalOk (φ : LocMap) (T : TopRel) (m : Machine) (s : State) : Prop where
  inv : Inv m
  live : m.status = 0
  map : MapOk φ m.top.toNat
  store : StoreRep φ m.heap m.top.toNat T s
  globals : GlobalsRep φ m.heap m.top.toNat s
  syms : SymsUnique m.heap m.top.toNat
  symsWf : ∀ i < m.top.toNat, kindByte (m.heap[i]!).kind = K_SYMBOL →
    ∃ x, SymAt m.heap m.top.toNat (ref i) i x

/-- The entry of the text of a run-time error. -/
def errEntry : RunError → UInt64
  | .unbound _ => M_UNBOUND
  | .undefinedVariable => M_UNDEFINED
  | .notProcedure => M_NOTPROC
  | .arity => M_ARITY
  | .wrongType => M_TYPE
  | .immutable => M_IMMUTABLE
  | .divideByZero => M_DIVZERO
  | .index => M_INDEX

/-- The entry of the text of a restriction. -/
def restrEntry : Demos.Scheme.Semantics.Numeric.Restriction → UInt64
  | .range => M_RANGE
  | .notInteger => M_NOTINT
  | .number => M_NUMBER

/-- A fault as the machine's status and irritant.  A read error belongs to the reader's part. -/
def FaultRep (m : Machine) : Fault → Prop
  | .error e => m.status = S_ERROR + errEntry e ∧
      ∀ s, e = .unbound s → SymObj m.heap m.top.toNat m.detail s
  | .restriction r => m.status = S_RESTRICTION + restrEntry r
  | .syntax e => m.status ≠ 0 ∧ SynErr m.heap m.top.toNat m.status m.detail e
  | .read _ _ => False

/-- The machine represents the configuration. -/
def ConfigRep (φ : LocMap) (T : TopRel) (m : Machine) : Config → Prop
  | .eval e ρ k s => m.mode = EVAL ∧ RunCode φ m.heap m.top.toNat (ρ.map Prod.fst) m.x e ∧
      EnvRep φ m.heap m.top.toNat m.env ρ ∧ ρ.length < 2 ^ 24 ∧
      KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .ret v k s => m.mode = RETURN ∧ ValRep φ m.heap m.top.toNat T m.val v ∧
      KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .apply f args k s => m.mode = APPLY ∧ ValRep φ m.heap m.top.toNat T m.val f ∧
      ArgList φ m.heap m.top.toNat T m.args args.reverse ∧ m.nargs = UInt64.ofNat args.length ∧
      args.length < 2 ^ 24 ∧ KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .halt v s => m.mode = PRINT ∧ m.aux = DONE ∧ ValRep φ m.heap m.top.toNat T m.x v ∧
      EvalOk φ T m s
  | .fault f => FaultRep m f

/-- The configurations whose rule the evaluator's part covers: every rule but those of the frames
of the top level and of an empty continuation. -/
def EvalRule : Config → Prop
  | .eval .. => True
  | .apply .. => True
  | .ret _ (.top .. :: _) _ => False
  | .ret _ [] _ => False
  | .ret .. => True
  | _ => False

/-- A bound on the slots that the machine allocates for one rule: a call allocates cells, lists,
and copies of lists, which the arguments and the store bound, and the next call of `map` and
`for-each` allocates the lists of cars and cdrs and, at the end, the list of results. -/
def stepCost : Config → Nat
  | .apply _ args _ s => 8 * (args.length + 1) * (s.store.length + 1)
  | .ret _ (.map _ lists done :: _) s => 8 * (lists.length + done.length + 2) * (s.store.length + 1)
  | .ret _ (.forEach _ lists :: _) s => 8 * (lists.length + 2) * (s.store.length + 1)
  | _ => 8

/-- The registers that the evaluator does not use keep their values. -/
def EvalRegs (m m' : Machine) : Prop :=
  m'.forms = m.forms ∧ m'.syms = m.syms ∧ m'.runMode = m.runMode ∧ m'.cap = m.cap ∧
    m'.out = m.out ∧ m'.outLen = m.outLen ∧ m'.outCap = m.outCap ∧ m'.pos = m.pos

/-- The end of the simulation of the rule of `c` from `m`: out of space, only when the arena lacks
the rule's cost in free slots, or the machine represents the configuration after the rule. -/
def StepEnd (T : TopRel) (φ : LocMap) (m m' : Machine) (c c' : Config) : Prop :=
  ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ Keep φ' m.heap m.top.toNat m'.heap ∧ EvalRegs m m' ∧
    ((m'.status = S_SPACE ∧ m.cap.toNat < m.top.toNat + stepCost c) ∨
     (ConfigRep φ' T m' c' ∧ m'.top.toNat ≤ m.top.toNat + stepCost c))

/-- The simulation of the calls of the standard procedures that `F` selects: from a machine that
represents a call of such a procedure with arguments that meet its arity, the run reaches the
configuration that the reference's `applyPrim` gives. -/
def PrimSim (F : Prim → Prop) : Prop :=
  ∀ (T : TopRel) (names : Array UInt64) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine)
    (tag : Loc) (p : Prim) (args : List Val) (k : List Frame) (s : State), T.Stable → F p →
    ConfigRep φ T m (.apply (.proc tag (.prim p)) args k s) → p.arity.accepts args.length →
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd T φ m m' (.apply (.proc tag (.prim p)) args k s)
        (Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum p args k s)

def isNum (p : Prim) : Prop := ∃ op, p = .num op
def isStrings (p : Prim) : Prop := ∃ op, p = .strings op
def isFlonum (p : Prim) : Prop := ∃ op, p = .flonum op
def isPorts (p : Prim) : Prop := ∃ op, p = .ports op

/-- The main statement of part R3: every rule that the evaluator's part covers is matched by one
or more steps of the machine, given the simulation of the numeric layer's and the families'
procedures. -/
def StepSpec : Prop :=
  PrimSim isNum → PrimSim isStrings → PrimSim isFlonum → PrimSim isPorts →
  ∀ (T : TopRel) (names : Array UInt64) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine)
    (c : Config), T.Stable → ConfigRep φ T m c → EvalRule c →
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd T φ m m' c (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum c)

/-! ## The families -/

/-- The strings family has no procedures yet, so its hypothesis holds. -/
theorem strings_sim : PrimSim isStrings := by
  intro _ _ _ _ _ _ p _ _ _ _ hp
  obtain ⟨op, rfl⟩ := hp
  exact nomatch op

theorem flonum_sim : PrimSim isFlonum := by
  intro _ _ _ _ _ _ p _ _ _ _ hp
  obtain ⟨op, rfl⟩ := hp
  exact nomatch op

theorem ports_sim : PrimSim isPorts := by
  intro _ _ _ _ _ _ p _ _ _ _ hp
  obtain ⟨op, rfl⟩ := hp
  exact nomatch op

end Demos.Scheme.Refinement
