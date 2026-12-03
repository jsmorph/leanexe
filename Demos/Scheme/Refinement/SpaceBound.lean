module

public import Demos.Scheme.Refinement.RunSpec

@[expose] public section

/-! The bound of lemma B at one collection (part G8).

A collection keeps exactly the slots that the roots reach through traced fields (`Live`, in
`Collect.lean`).  When the machine represents a configuration under a map restricted to the
locations that the configuration reaches, every such slot is one of these: a slot that holds a
place of a location that the configuration reaches (a pair, a cell, a symbol's top-level value, a
string's or a vector's header or chunk, a closure, an escape); a frame of the configuration's
continuation or of an escape's continuation that it reaches; a pair of a list of values that the
machine keeps for its own work (the arguments of a call, the values of a call's operands so far,
the lists of `map` and `for-each`); a symbol with its spelling, for a symbol that a value of the
configuration holds; or one of the program's slots `P`, the slots that the reader and the
expansions allocated, which hold the code, the program's data, and the program's symbols.
`live_bound` counts them.

`ProgSlots m P` states what the run keeps of `P`: every code node in use and every symbol in use
lies in `P` or is a symbol that no code names, and every symbol with the flag `ASSIGNED` lies in
`P`.  `VecPadAll m` states that every vector in use has 0 in its chunks past its length.  The collector traces only the fields that the evaluator reads in code
nodes and in the evaluator's frames, so no other field of theirs keeps a slot. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The program's slots `P` in the machine `m`: every code node in use, and every symbol in use
with the flag `ASSIGNED`, lies in `P`.  As a review showed, these fields do not suffice: the data of
the frame of the top level (the program `0 '(0 1 … n-1)` keeps `n + 8` slots at its first
collection while its space is 309), the program's symbols, and their spellings must lie in `P`
too, so `LiveBound` is false as stated until fields for them are added. -/
structure ProgSlots (m : Machine) (P : List Nat) : Prop where
  code : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_CODE → i ∈ P
  assigned : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_SYMBOL →
    (m.heap[i]!).kind &&& ASSIGNED ≠ 0 → i ∈ P

/-- Every vector in use has 0 in its chunks past its length. -/
def VecPadAll (m : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_VECTOR →
    VecPadAt m.heap m.top.toNat i

open Classical in
/-- The slots that a collection of `m` with the chain of interned symbols `ys` keeps. -/
noncomputable def liveCount (m : Machine) (ys : List Nat) : Nat :=
  ((List.range m.top.toNat).filter fun j => decide (Live m ys j)).length

/-- The bound of lemma B at one collection: at a boundary of the evaluator, a machine that
represents the configuration `c` under a map that places only locations that `c` reaches (and the
identities of the standard procedures), with the program's slots `P` and the padding of its
vectors, keeps at most `8 * space c + P.length + 64` slots in a collection. -/
def LiveBound : Prop :=
  ∀ (φ : LocMap) (m : Machine) (c : Config) (P : List Nat) (ys : List Nat),
    ConfigRep φ TopR m c → (∀ l p, φ l = some p → (∃ k, p = .prim k) ∨ RLoc c l) →
    (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) → m.status = 0 →
    ProgSlots m P → VecPadAll m → GcPre m ys → (∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) →
    liveCount m ys ≤ 8 * space c + P.length + 64

end Demos.Scheme.Refinement
