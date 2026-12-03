module

public import Demos.Scheme.Refinement.TopR
public import Demos.Scheme.Refinement.ReadLex

@[expose] public section

/-! The main statements of parts R7 and G8 for the batch session of the export `run` in mode 2,
which evaluates the program and writes its value, against the reference's outcome with an empty
console input (`Console.outcome`).

`RunSound` (part R7): an outcome of the machine other than the resource outcomes, out of space
(status byte 5), steps exhausted (6), and output limit (7), is the reference's outcome.

`StatementA` (part G8) is Clinger's Definition 5, proper tail recursion in space, stated for the
reference semantics with linked environments (his Figure 8): there are constants `c1` and `c0`,
independent of the program, such that every program whose reference run ends with the bytes `bs`,
and whose configurations all have `space` at most `N`, gives `bs` in every arena of at least
`c1 (N + |src| + |bs|) + c0 slots`, up to the largest arena, with enough steps and an output buffer
that holds `bs`: the run of `runStep` from the initial machine stops after some number `n` of
steps with the bytes `bs`, which the export gives for every fuel of at least `n`.  The term `|bs|`
counts the printer's frames: the machine's printer allocates a
frame for each list or vector it writes, which only the next collection reclaims, so a program
that writes a shared structure many times needs slots in proportion to its output even when its
space is small.

`LemmaB` (part G8): after every collection of such a run, the slots in use are at most
`c1 (space c + |src|) + c0` for a configuration `c` of the reference's run.

All three take the numeric layer's hypothesis `NumSim` of part R5. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- The bytes of the export `run` in mode 2. -/
def runBytes (cap outCap fuel : UInt64) (src : LeanExe.Bytes) : List UInt8 :=
  (runWith names 2 cap outCap fuel src).data.data.toList

/-- The number of slots in use. -/
def inUse (m : Machine) : Nat :=
  ((List.range m.top.toNat).filter fun i => 1 ≤ i ∧ kindByte (m.heap[i]!).kind ≠ 0).length

/-- Part R7: when the run in mode 2 ends with a status byte other than 5, 6, and 7, its bytes are the
reference's outcome of the program with an empty console input after some number of rules.  The
program is shorter than `2^22` bytes, which bounds the number of constructors of each datum below
`2^24` (`readProgram_size`), as `ExpStart` needs. -/
def RunSound : Prop :=
  NumSim → ∀ (src : LeanExe.Bytes) (cap outCap fuel : UInt64) (b : UInt8) (bs : List UInt8),
    src.data.size < 2 ^ 22 →
    runBytes cap outCap fuel src = b :: bs → b ≠ 5 → b ≠ 6 → b ≠ 7 →
    ∃ n, Demos.Scheme.Semantics.Console.outcome Demos.Scheme.Semantics.Numeric.fixnum n []
      (srcBytes src) = some (b :: bs)

/-- Part G8, statement A: proper tail recursion in space. -/
def StatementA : Prop :=
  NumSim → ∃ c1 c0 : Nat, ∀ (src : LeanExe.Bytes) (n N : Nat) (bs : List UInt8),
    src.data.size < 2 ^ 22 →
    Demos.Scheme.Semantics.Console.outcome Demos.Scheme.Semantics.Numeric.fixnum n []
      (srcBytes src) = some bs →
    (∀ k ≤ n, space (refConfig (srcBytes src) k) ≤ N) →
    ∀ (cap outCap : UInt64), c1 * (N + src.data.size + bs.length) + c0 ≤ cap.toNat →
      cap.toNat ≤ 2 ^ 24 → bs.length ≤ outCap.toNat → outCap.toNat ≤ 2 ^ 24 →
      ∃ n m, RunReach names src n (initMachine H_RUN cap outCap 2) m ∧
        ¬ (m.status = 0 ∧ m.mode ≠ DONE) ∧
        (finish names (outSize outCap) m).data.data.toList = bs ∧
        ∀ fuel : UInt64, n ≤ fuel.toNat → runBytes cap outCap fuel src = bs

/-- Part G8, lemma B: after each collection of a run in mode 2, at a machine `m` of the run where
`runStep` collects, the slots in use are at most `c1 (space c + |src|) + c0` for the configuration
`c` of the reference's run that `m` represents, or, at the machine between the two steps of a
top-level definition, which represents none, that the next step's machine represents. -/
def LemmaB : Prop :=
  NumSim → ∃ c1 c0 : Nat, ∀ (src : LeanExe.Bytes) (cap outCap : UInt64) (n : Nat) (m : Machine),
    src.data.size < 2 ^ 22 →
    RunReach names src n (initMachine H_RUN cap outCap 2) m → m.status = 0 →
    (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) → collectDue m = true →
    ∃ k φ, (ConfigRep φ TopR m (refConfig (srcBytes src) k) ∨
        ConfigRep φ TopR (step names src (collect m)) (refConfig (srcBytes src) k)) ∧
      inUse (collect m) ≤ c1 * (space (refConfig (srcBytes src) k) + src.data.size) + c0

end Demos.Scheme.Refinement
