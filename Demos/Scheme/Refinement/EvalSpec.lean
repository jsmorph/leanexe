module

public import Demos.Scheme.Refinement.ExpandSpec
public import Demos.Scheme.Semantics.Console
public import Demos.Scheme.Machine.Names

@[expose] public section

/-! The statements of part R3: each rule of the reference machine that consumes no frame of the top
level is matched by one or more steps of the machine's evaluator.

`ConfigRep φ T m c` relates the machine to a configuration: the mode, the registers of the
evaluator against the configuration's expression, value, arguments, environment, and
continuation, and `EvalOk`, the invariants of the arena, the map, the store, the top-level
environment, and the symbols.  `WorldRep src m w` relates the machine of the export `run` to the
console's world of `Demos/Scheme/Semantics/Console.lean`: the output so far in the output buffer,
after the status byte, and an empty console input.  `StepSpec` states the simulation of one rule
of the console's semantics, `Console.stepIO`, with the cost of its allocations, so that the
composition of part R7 bounds the arena that a terminating run needs; the output limit is a
resource outcome like out of space.  The numeric layer is a hypothesis `NumSim` on
`Numeric.compute`, which part R5 proves, and each family's procedures are a hypothesis
`PrimSim`, which the family proves for its own procedures with its share of the cost and which
`StepSpec` requires only for a call of one of them.  The machine's table is `Machine.names`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The chain of interned symbols from `w` through the slots `is`, each a symbol below `t`, linked
by field `c` and ending at `NONE`. -/
def SymList (h : Array Slot) (t : Nat) : UInt64 → List Nat → Prop
  | w, [] => w = NONE
  | w, i :: is => Obj t w i ∧ kindByte (h[i]!).kind = K_SYMBOL ∧ SymList h t (h[i]!).c is

/-- The chain of interned symbols from `w` holds every symbol below `t` once. -/
def SymChain (h : Array Slot) (t : Nat) (w : UInt64) : Prop :=
  ∃ is, SymList h t w is ∧ is.Nodup ∧
    ∀ i, 1 ≤ i → i < t → kindByte (h[i]!).kind = K_SYMBOL → i ∈ is

/-- Slot `i` links to slot `c`: `i` is a string or a vector whose first chunk is `c`, or a chunk
whose next chunk is `c`. -/
def LinksTo (h : Array Slot) (i c : Nat) : Prop :=
  ((kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) ∧ (h[i]!).b = ref c) ∨
    (kindByte (h[i]!).kind = K_CHUNK ∧ (h[i]!).a = ref c)

/-- The links of the slots from 1 below `t` end at slot 0 or at a slot in use below `t`, and no two
slots from 1 below `t` link to one slot other than slot 0: every chunk is the first chunk of one
string or vector or the next chunk of one chunk, so that the chunks of a string or a vector are
distinct and belong to it alone, and the element locations of distinct vectors are distinct.  A
link to a free slot, which a later allocation takes, would let two objects share that slot.  Slot
0, which `NONE` names, is no object, and no relation reads its links.  The bound `2 ^ 61` keeps
`ref c` injective. -/
def ChunkLinks (h : Array Slot) (t : Nat) : Prop :=
  (∀ i c, 1 ≤ i → i < t → c < 2 ^ 61 → LinksTo h i c → c = 0 ∨ Used h t c) ∧
    ∀ i j c, 1 ≤ i → 1 ≤ j → i < t → j < t → 1 ≤ c → c < 2 ^ 61 → LinksTo h i c → LinksTo h j c →
      i = j

/-- A spelling that no symbol below `t` has keeps its initial top-level location, which no place
holds and whose content is the initial one. -/
def FreshGlobals (φ : LocMap) (h : Array Slot) (t : Nat) (s : State) : Prop :=
  ∀ x, (∀ i, ¬ SymAt h t (ref i) i x) →
    s.global x = Demos.Scheme.Semantics.initState.global x ∧
    ∀ l, s.global x = some l → φ l = none ∧ s.read l = Demos.Scheme.Semantics.initState.read l

/-- The invariants of evaluation: the shape of the record, no decided outcome, the map, the
store, the top-level environment, interned symbols, every symbol slot from 1 below `top` a symbol
with a spelling of ASCII bytes, the chain of interned symbols from `syms`, the initial top-level
locations of the spellings without symbols, the links of chunks, and for a symbol without the flag
`ASSIGNED`, the initial top-level location of its spelling with its initial content, so that a
collection may drop such a symbol from the table and a later `intern` of the spelling builds an
equal one.  No clause reads slot 0, which `NONE` names and which is no object. -/
structure EvalOk (φ : LocMap) (T : TopRel) (m : Machine) (s : State) : Prop where
  inv : Inv m
  live : m.status = 0
  map : MapOk φ m.heap m.top.toNat
  store : StoreRep φ m.heap m.top.toNat T s
  globals : GlobalsRep φ m.heap m.top.toNat s
  syms : SymsUnique m.heap m.top.toNat
  symsWf : ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL →
    ∃ x, SymAt m.heap m.top.toNat (ref i) i x ∧ ∀ b ∈ x, b < 128
  chain : SymChain m.heap m.top.toNat m.syms
  fresh : FreshGlobals φ m.heap m.top.toNat s
  links : ChunkLinks m.heap m.top.toNat
  unassigned : ∀ i x, SymAt m.heap m.top.toNat (ref i) i x → (m.heap[i]!).kind &&& ASSIGNED = 0 →
    s.global x = Demos.Scheme.Semantics.initState.global x ∧
    ∀ l, s.global x = some l → s.read l = Demos.Scheme.Semantics.initState.read l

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
      EnvRep φ m.heap m.top.toNat m.env ρ ∧
      KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .ret v k s => m.mode = RETURN ∧ ValRep φ m.heap m.top.toNat T m.val v ∧
      KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .apply f args k s => m.mode = APPLY ∧ ValRep φ m.heap m.top.toNat T m.val f ∧
      ArgList φ m.heap m.top.toNat T m.args args.reverse ∧ m.nargs = UInt64.ofNat args.length ∧
      args.length < 2 ^ 24 ∧ KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s
  | .halt v s => m.mode = PRINT ∧ m.aux = DONE ∧ ValRep φ m.heap m.top.toNat T m.x v ∧
      EvalOk φ T m s
  | .fault f => FaultRep m f

/-- The configurations whose rule the evaluator's part covers: every rule but those of the frames of
the top level and of an empty continuation. -/
def EvalRule : Config → Prop
  | .eval .. => True
  | .apply .. => True
  | .ret _ (.top .. :: _) _ => False
  | .ret _ [] _ => False
  | .ret .. => True
  | _ => False

/-- The number of elements of the proper list `v`, and 0 for any other value. -/
def elemCount (s : State) (v : Val) : Nat := ((s.elems? v).map List.length).getD 0

/-- The elements that a call of the standard procedure `p` on the arguments `args` copies into
what the next configuration holds: those of the list of `apply`, which become the arguments of its
call, those of the list of `reverse` and of `list->vector`, and those of the lists before the last
argument of `append` when each of them is a proper list.  A call that faults copies nothing, and
neither does any other procedure. -/
def copyLen (s : State) : Prim → List Val → Nat
  | .apply, [_, l] | .reverse, [l] | .listToVector, [l] => elemCount s l
  | .append, vs =>
    if vs.dropLast.all fun v => (s.elems? v).isSome then (vs.dropLast.map (elemCount s)).sum
    else 0
  | _, _ => 0

/-- A bound on the slots that the machine allocates for one rule: a call allocates cells, a rest
list, and frames, a call of a standard procedure also the slots that `pc` gives for it and the
copies of the elements that `copyLen` counts, four slots for each, and the next call of `map` and
`for-each` allocates the lists of cars and cdrs and, at the end, the list of results.  Every
standard procedure allocates its other slots within the eight slots of each argument and its
share.  `pc` is the share of the families, whose procedures may allocate in proportion to an
argument's value, such as `make-vector`; the procedures of milestones 1 and 2 need none of it. -/
def stepCost (pc : Prim → List Val → State → Nat) : Config → Nat
  | .apply (.proc _ (.prim p)) args _ s =>
    8 * (args.length + 1) + 4 * copyLen s p args + pc p args s
  | .apply _ args _ _ => 8 * (args.length + 1)
  | .ret _ (.map _ lists done :: _) _ => 8 * (lists.length + done.length + 2)
  | .ret _ (.forEach _ lists :: _) _ => 8 * (lists.length + 2)
  | _ => 8

/-- The registers of the console's world: the output buffer's capacity, its bytes, its length,
and the mark after the output, the kind of session, the flags, and the reader's offset. -/
def consoleRegs (m : Machine) :
    UInt64 × Array UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (m.outCap, m.out, m.outLen, m.outMark, m.host, m.flags, m.pos)

/-- The registers that every rule keeps: the program's data, the mode of the run, and the
capacities. -/
def RunRegs (m m' : Machine) : Prop :=
  m'.forms = m.forms ∧ m'.runMode = m.runMode ∧ m'.cap = m.cap ∧ m'.outCap = m.outCap

/-- The registers that the evaluator and every procedure but those of ports, input, and output
keep: those of `RunRegs` and the registers of the console's world. -/
def EvalRegs (m m' : Machine) : Prop :=
  m'.forms = m.forms ∧ m'.runMode = m.runMode ∧ m'.cap = m.cap ∧ consoleRegs m' = consoleRegs m

/-- The padding of the vector at slot `i`: the payload words of its chunks past its length are 0. -/
def VecPadAt (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  ∀ cs, cs.length = ((h[i]!).a.toNat + 2) / 3 → ChunkList h t (fun _ => True) (h[i]!).b cs →
    ∀ j, (h[i]!).a.toNat ≤ j → j < 3 * cs.length → payload h cs j = 0

/-- Every vector in use has 0 in its chunks past its length. -/
def VecPadAll (m : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_VECTOR →
    VecPadAt m.heap m.top.toNat i

/-- The chain of chunks from the link `w` through the slots `cs` ends at `NONE`: the link after the
last of `cs`, which is `w` when `cs` is empty, is `NONE`. -/
def ChunkEnd (h : Array Slot) : UInt64 → List Nat → Prop
  | w, [] => w = NONE
  | _, c :: cs => ChunkEnd h (h[c]!).a cs

/-- The number of chunks of the string or the vector `s` of the length in its field `a`: 24 bytes
or three elements to a chunk. -/
def chunkCount (s : Slot) : Nat :=
  if kindByte s.kind = K_STRING then (s.a.toNat + 23) / 24 else (s.a.toNat + 2) / 3

/-- The chain of chunks of the string or the vector at slot `i` ends at `NONE`: after as many
chunks from its field `b` as its length gives, the link is `NONE`, which is field `a` of the last
chunk, or field `b` when there is no chunk. -/
def ChunkEndAt (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  ∀ cs, cs.length = chunkCount h[i]! → ChunkList h t (fun _ => True) (h[i]!).b cs →
    ChunkEnd h (h[i]!).b cs

/-- A slot that the steps of a rule put in use: no code node, which only the expander builds, for
a string or a vector, the end of its chain of chunks, and for a vector, the padding of its chunks,
so that a collection reaches no slot through them, and for a symbol, no flag `ASSIGNED`, which
only an assignment or a definition sets. -/
def NewSlotOk (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  kindByte (h[i]!).kind ≠ K_CODE ∧
    (kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR → ChunkEndAt h t i) ∧
    (kindByte (h[i]!).kind = K_VECTOR → VecPadAt h t i) ∧
    (kindByte (h[i]!).kind = K_SYMBOL → (h[i]!).kind &&& ASSIGNED = 0)

/-- A frame that the steps of a rule put in use: no frame `E_TOP` of the top level and no frame
`E_GDEF` of a definition, which only the steps of the top level push, and for a frame `E_GSET` of
an assignment, field `b` holds field `a` of a node `C_GSET` in use, the symbol that the code
names. -/
def NewFrameOk (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  kindByte (h[i]!).kind = K_FRAME →
    subOf (h[i]!).kind ≠ E_TOP ∧ subOf (h[i]!).kind ≠ E_GDEF ∧
    (subOf (h[i]!).kind = E_GSET →
      ∃ j, Used h t j ∧ kindByte (h[j]!).kind = K_CODE ∧ subOf (h[j]!).kind = C_GSET ∧
        (h[j]!).a = (h[i]!).b)

/-- The symbols whose kind word the steps from `m` to `m'` change, which `Keep` admits only by the
flag `ASSIGNED`: each lies in field `b` of a frame `E_GSET` or `E_GDEF` in use in `m`. -/
def SymsAssigned (m m' : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_SYMBOL →
    (m'.heap[i]!).kind ≠ (m.heap[i]!).kind →
    ∃ j, Used m.heap m.top.toNat j ∧ kindByte (m.heap[j]!).kind = K_FRAME ∧
      (subOf (m.heap[j]!).kind = E_GSET ∨ subOf (m.heap[j]!).kind = E_GDEF) ∧
      (m.heap[j]!).b = ref i

/-- The end of the simulation of a rule of `step` from `m`, the configuration `c` before it and
`c'` after it, that leaves the registers of the console's world: out of space, only when fewer
slots than the rule's cost are free (`room`), or the machine represents the configuration after the
rule, having allocated at most the rule's cost, every slot it put in use meeting `NewSlotOk` and
`NewFrameOk`, every symbol whose kind word it changed named by a frame of an assignment or a
definition (`SymsAssigned`), the padding of the vectors kept when it held before (`VecPadAll`),
and the allocation index not lowered.  The rules of the evaluator end so, and `StepEndIO`
follows. -/
def StepEnd (pc : Prim → List Val → State → Nat) (T : TopRel) (φ : LocMap) (m m' : Machine)
    (c c' : Config) : Prop :=
  ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ Keep φ' m.heap m.top.toNat m'.heap ∧ EvalRegs m m' ∧
    ((m'.status = S_SPACE ∧ room m < stepCost pc c) ∨
     (ConfigRep φ' T m' c' ∧ room m ≤ room m' + stepCost pc c ∧
       (∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i) ∧
       (∀ i, NewIn m m' i → NewFrameOk m'.heap m'.top.toNat i) ∧ SymsAssigned m m' ∧
       (VecPadAll m → VecPadAll m') ∧ m.top.toNat ≤ m'.top.toNat))

/-- The console's world in the machine of the export `run`: the session `H_RUN` with its flags,
the console input empty and the program's text read, and the output so far in the output buffer
after the status byte 0, with the mark after it. -/
def WorldRep (src : LeanExe.Bytes) (m : Machine) (w : Demos.Scheme.Semantics.Ports.World) : Prop :=
  m.host = H_RUN ∧ m.flags = F_CIN_EOF ∧ src.size ≤ m.pos ∧ w.inp = [] ∧
    m.outMark = m.outLen ∧ m.outLen.toNat = w.out.length + 1 ∧ m.out[0]! = 0 ∧
    ∀ i < w.out.length, m.out[i + 1]! = (w.out[i]!).toUInt64

/-- The end of the simulation of the rule of `c` in the world `w` from `m`, whose configuration and
world after the rule are `r`: out of space, only when fewer slots than the rule's cost are free;
the output limit, only when the output after the rule and the status byte exceed the output
buffer; either of them when the rule leaves its configuration and world unchanged, so that the
reference run repeats the rule without end; or the machine represents the configuration and the
world after the rule, having allocated at most the rule's cost, with the facts of the slots that
`StepEnd` states.  The registers of `RunRegs` stay in every case, and out of space keeps the mark
and the bytes of the output before the rule, which the outcome's bytes hold. -/
def StepEndIO (pc : Prim → List Val → State → Nat) (T : TopRel) (src : LeanExe.Bytes)
    (φ : LocMap) (m m' : Machine) (c : Config) (w : Demos.Scheme.Semantics.Ports.World)
    (r : Config × Demos.Scheme.Semantics.Ports.World) : Prop :=
  RunRegs m m' ∧
    ((m'.status = S_SPACE ∧ m'.outMark = m.outMark ∧ (∀ i < m.outMark.toNat, m'.out[i]! = m.out[i]!) ∧
       (room m < stepCost pc c ∨ r = (c, w))) ∨
     (m'.status = S_OUTPUT ∧ (m.outCap.toNat < r.2.out.length + 1 ∨ r = (c, w))) ∨
     (∃ φ', Grows φ φ' m.heap m.top.toNat ∧ Keep φ' m.heap m.top.toNat m'.heap ∧
       ConfigRep φ' T m' r.1 ∧ WorldRep src m' r.2 ∧ room m ≤ room m' + stepCost pc c ∧
       (∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i) ∧
       (∀ i, NewIn m m' i → NewFrameOk m'.heap m'.top.toNat i) ∧ SymsAssigned m m' ∧
       (VecPadAll m → VecPadAll m') ∧ m.top.toNat ≤ m'.top.toNat))

/-- The frame at the bottom of a continuation that `T` relates is a frame below the bound that is no
frame of the printer, so that the printer of an output procedure stops at the continuation of its
call. -/
def TopRel.Bottom (T : TopRel) : Prop :=
  ∀ φ h t w pending rest, T φ h t w pending rest →
    ∃ i sub n, FrameAt h t w i sub n ∧ sub < 256 ∧ sub ≠ P_TAIL ∧ sub ≠ P_VEC ∧ sub ≠ P_CLOSE

/-- The configuration and the world after a rule of the console's semantics. -/
abbrev stepIO (c : Config) (w : Demos.Scheme.Semantics.Ports.World) :
    Config × Demos.Scheme.Semantics.Ports.World :=
  Demos.Scheme.Semantics.Console.stepIO Demos.Scheme.Semantics.Numeric.fixnum (c, w)

/-- The simulation of the calls of the standard procedures that `F` selects: from a machine of the
export `run` that represents a call of such a procedure and the console's world, the steps of one
rule (`RuleReach`: every machine after the first is in a mode other than `EVAL`, `RETURN`, and
`APPLY`) reach the configuration and the world of the rule of the console's semantics, the check of
the arity included. -/
def PrimSim (pc : Prim → List Val → State → Nat) (F : Prim → Prop) : Prop :=
  ∀ (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (tag : Loc) (p : Prim)
    (args : List Val) (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World),
    T.Stable → T.Bottom → F p → ConfigRep φ T m (.apply (.proc tag (.prim p)) args k s) →
    WorldRep src m w →
    ∃ n m', RuleReach names src n m m' ∧
      StepEndIO pc T src φ m m' (.apply (.proc tag (.prim p)) args k s) w
        (stepIO (.apply (.proc tag (.prim p)) args k s) w)

def isStrings (p : Prim) : Prop := ∃ op, p = .strings op
def isFlonum (p : Prim) : Prop := ∃ op, p = .flonum op
def isPorts (p : Prim) : Prop := ∃ op, p = .ports op

/-- The families' hypotheses that the rule of `c` needs: that of the family of the standard
procedure that `c` calls, and none for any other configuration. -/
def FamilySim (pc : Prim → List Val → State → Nat) : Config → Prop
  | .apply (.proc _ (.prim (.strings _))) _ _ _ => PrimSim pc isStrings
  | .apply (.proc _ (.prim (.flonum _))) _ _ _ => PrimSim pc isFlonum
  | .apply (.proc _ (.prim (.ports _))) _ _ _ => PrimSim pc isPorts
  | _ => True

/-- The status of a fault that the numeric layer signals. -/
def faultStatus : Fault → UInt64
  | .error e => S_ERROR + errEntry e
  | .restriction r => S_RESTRICTION + restrEntry r
  | _ => 0

/-- The numeric layer (part R5): `Numeric.compute` on the argument list of a numeric procedure
gives the word of the reference's result, or the status of its fault. -/
def NumSim : Prop :=
  ∀ (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) (op : Demos.Scheme.Semantics.Numeric.Op)
    (c : UInt64) (args : List Val) (w : UInt64), PrimRep (.num op) c →
    ArgList φ h t T w args.reverse → args.length < 2 ^ 24 → op.arity.accepts args.length →
    let r := Numeric.compute h c w (UInt64.ofNat args.length)
    match Demos.Scheme.Semantics.applyNumeric Demos.Scheme.Semantics.Numeric.fixnum op args with
    | .ok v => r.1 = 0 ∧ ValRep φ h t T r.2 v
    | .error f => r.1 ≠ 0 ∧ r.1 = faultStatus f

/-- The main statement of part R3: every rule that the evaluator's part covers is matched by the
steps of one rule of the machine of the export `run` in the console's world (`RuleReach`: one or
more steps, every machine after the first in a mode other than `EVAL`, `RETURN`, and `APPLY`, so
that `runStep` collects before none of them), given the numeric layer and, for a call of a family's
procedure, the simulation of that family's procedures with their share `pc` of the cost. -/
def StepSpec (pc : Prim → List Val → State → Nat) : Prop :=
  NumSim →
  ∀ (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World), T.Stable → T.Bottom → ConfigRep φ T m c →
    WorldRep src m w → EvalRule c → FamilySim pc c →
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w (stepIO c w)

/-! ## The families -/

/-- The flonum family has no procedures yet, so its hypothesis holds. -/
theorem flonum_sim (pc : Prim → List Val → State → Nat) : PrimSim pc isFlonum := by
  intro _ _ _ _ _ p _ _ _ _ _ _ hp
  obtain ⟨op, rfl⟩ := hp
  exact nomatch op

end Demos.Scheme.Refinement
