module

public import Demos.Scheme.Refinement.RunSpec

@[expose] public section

/-! The bound of lemma B at one collection (part G8).

A collection keeps exactly the slots that the roots reach through traced fields (`Live`, in
`Collect.lean`).  When the machine represents a configuration, every such slot is one of these: a
slot that holds a place of a location that the configuration reaches (a pair, a cell, a symbol's
top-level value, a string's or a vector's header or chunk, a closure, an escape); a frame of the
configuration's continuation or of an escape's continuation that it reaches; a pair of a list of
values that the machine keeps for its own work (the arguments of a call, the values of a call's
operands so far, the lists of `map` and `for-each`); a symbol with its spelling, for a symbol that a
value of the configuration holds; or one of the program's slots `P`.

The program's slots are the slots that the reading and the preparation allocated and that still
hold what they allocated: the code, the program's data, which the literals' places lie on, the
program's symbols and their spellings, and the expander's temporaries.  `ProgSlots m P` states
what the run keeps of `P`: every code node in use and every symbol in use with the flag `ASSIGNED`
lies in `P`, a traced field of a slot of `P` refers to a slot of `P`, except a symbol's top-level
value, and so do the fields of the evaluator's frames that hold words of the program: the
prepared pairs that remain, in `E_TOP`, and the symbol of an assignment or a definition, in
`E_GSET` and `E_GDEF`.  `VecPadAll m` states that every vector in use has 0 in its chunks past its
length, and `ChunkEndAll m` that the chain of chunks of every string and vector in use ends at
`NONE` (question 32).  The collector traces only the fields that the evaluator reads in code
nodes and in the evaluator's frames, so no other field of theirs keeps a slot.  The map may place
locations that the configuration does not reach: on the slots of `P`, the literals of the data
after the current one, which the preparation placed at the start (question 37), and on any slot,
the locations that became unreachable since the last collection, whose slots this collection
frees unless a live slot holds them; `LiveBound` therefore assumes nothing of the map. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The program's slots `P` in the machine `m`: every code node in use and every symbol in use with
the flag `ASSIGNED` lies in `P`; every traced field of a slot of `P` in use, other than a symbol's
top-level value (field `b`), refers to a slot of `P` or to no slot in use (`PointsTo`); and so do
the fields of the evaluator's frames that hold the program's words: field `c` of `E_TOP`, the
prepared pairs that remain, and field `b` of `E_GSET` and `E_GDEF`, a symbol of the code. -/
structure ProgSlots (m : Machine) (P : List Nat) : Prop where
  code : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_CODE → i ∈ P
  assigned : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_SYMBOL →
    (m.heap[i]!).kind &&& ASSIGNED ≠ 0 → i ∈ P
  closed : ∀ i ∈ P, Used m.heap m.top.toNat i → ∀ f : Fin 4, Traced (m.heap[i]!).kind f →
    ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1) →
    ∀ j, PointsTo m.heap m.top.toNat ((m.heap[i]!).field f) j → j ∈ P
  frames : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_FRAME →
    ∀ f : Fin 4, (subOf (m.heap[i]!).kind = E_TOP ∧ f = 2 ∨
      (subOf (m.heap[i]!).kind = E_GSET ∨ subOf (m.heap[i]!).kind = E_GDEF) ∧ f = 1) →
    ∀ j, PointsTo m.heap m.top.toNat ((m.heap[i]!).field f) j → j ∈ P

/-- Every vector in use has 0 in its chunks past its length. -/
def VecPadAll (m : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_VECTOR →
    VecPadAt m.heap m.top.toNat i

/-- The chain of chunks of every string and vector in use ends at `NONE`. -/
def ChunkEndAll (m : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i →
    (kindByte (m.heap[i]!).kind = K_STRING ∨ kindByte (m.heap[i]!).kind = K_VECTOR) →
    ChunkEndAt m.heap m.top.toNat i

open Classical in
/-- The slots that a collection of `m` with the chain of interned symbols `ys` keeps. -/
noncomputable def liveCount (m : Machine) (ys : List Nat) : Nat :=
  ((List.range m.top.toNat).filter fun j => decide (Live m ys j)).length

/-- The bound of lemma B at one collection: at a boundary of the evaluator, a machine that
represents the configuration `c`, with the program's slots `P`, the padding of its vectors, and
the ends of the chains of chunks of its strings and vectors, keeps at most
`8 * space c + P.length + 64` slots in a collection. -/
def LiveBound : Prop :=
  ∀ (φ : LocMap) (m : Machine) (c : Config) (P : List Nat) (ys : List Nat),
    ConfigRep φ TopR m c →
    (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) → m.status = 0 →
    ProgSlots m P → VecPadAll m → ChunkEndAll m → GcPre m ys →
    (∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) →
    liveCount m ys ≤ 8 * space c + P.length + 64

/-- The bound of lemma B at a collection between the two steps of a rule of the top level: a
machine of `TopMid` before the configuration `c`, the evaluation of a definition's expression or
the halt, with the program's slots `P`, the padding of its vectors, and the ends of the chains of
chunks, keeps at most `8 * space c + P.length + 64` slots in a collection. -/
def LiveBoundMid : Prop :=
  ∀ (φ : LocMap) (m : Machine) (c : Config) (P : List Nat) (ys : List Nat),
    TopMid φ TopR m c → m.status = 0 →
    ProgSlots m P → VecPadAll m → ChunkEndAll m → GcPre m ys →
    (∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) →
    liveCount m ys ≤ 8 * space c + P.length + 64

end Demos.Scheme.Refinement
