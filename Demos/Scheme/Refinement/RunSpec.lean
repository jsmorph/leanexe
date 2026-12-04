module

public import Demos.Scheme.Refinement.Space
public import Demos.Scheme.Refinement.TopStep
public import Demos.Scheme.Refinement.ReadLex

@[expose] public section

/-! The main statements of parts R7 and G8 for the batch session of the export `run` in mode 2,
which evaluates the program and writes its value, against the reference's outcome with an empty
console input (`Console.outcome`).

`RunSound` (part R7): an outcome of the machine other than the resource outcomes, out of space
(status byte 5), steps exhausted (6), and output limit (7), is the reference's outcome.

`StatementA c1 c0` (part G8) has the form of Clinger's Definition 5, proper tail recursion in
space, for the reference semantics and the measure `space` (Space.lean), at the constants `c1` and
`c0`, which do not depend on the program: every program whose reference run ends with the bytes
`bs`, whose configurations all have `space` at most `N`, and whose rules each write at most `W`
bytes of output, with at most `W` bytes of the final text, a value's or a fault's, gives `bs` in
every arena of at least `c1 (N + |src| + W) + c0` slots, up to the largest arena, with enough steps
and an output buffer that holds `bs`: the run of `runStep` from the initial machine stops after
some number `n` of steps with the bytes `bs`, which the export gives for every fuel of at least
`n`.  The constants are parameters, since an existential pair of constants would admit `c0` above
the largest arena.  The term `W` counts the printer's frames: the printer allocates a frame for
each list or vector it writes, and no collection runs while one rule writes, so a rule that writes
a shared structure needs slots in proportion to its output even when the space is small.  The
measure follows Clinger's Figure 8 (linked environments) but counts the bindings that an inner
binding of the same variable shadows, which his environments, finite functions, drop.  The
machine's closures keep them too, so statement A does not give proper tail recursion in his sense:
a program that keeps `N` closures, each made in the scope of a shadowed vector of `N` elements,
keeps about `N² / 3` slots, and a tail-recursive loop that passes on a closure made in the scope
of a shadowed binding needs 4 more slots for each iteration, while his measure grows linearly in
`N` for the first and stays constant for the second (question 39).

`LemmaB c1 c0` (part G8): after every collection of a run in mode 2 of a program shorter than
`2^22` bytes, whether or not the reference's run ends, the slots in use are at most
`c1 (space c + |src|) + c0` for a configuration `c` of the reference's run: the one that the
machine represents, or the one that follows it when it lies between the two steps of a rule of
the top level.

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

/-- The console's output after `k` rules of the reference's run of `src` with an empty input. -/
def refOut (src : List UInt8) (k : Nat) : List UInt8 :=
  (Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum k
    (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum src,
     Demos.Scheme.Semantics.Ports.World.start [])).2.out

/-- Part G8, statement A at the constants `c1` and `c0`: proper tail recursion in space. -/
def StatementA (c1 c0 : Nat) : Prop :=
  NumSim → ∀ (src : LeanExe.Bytes) (n N W : Nat) (bs : List UInt8),
    src.data.size < 2 ^ 22 →
    Demos.Scheme.Semantics.Console.outcome Demos.Scheme.Semantics.Numeric.fixnum n []
      (srcBytes src) = some bs →
    (∀ k ≤ n, space (refConfig (srcBytes src) k) ≤ N) →
    (∀ k < n, (refOut (srcBytes src) (k + 1)).length ≤ (refOut (srcBytes src) k).length + W) →
    bs.length ≤ (refOut (srcBytes src) n).length + 1 + W →
    ∀ (cap outCap : UInt64), c1 * (N + src.data.size + W) + c0 ≤ cap.toNat →
      cap.toNat ≤ 2 ^ 24 → bs.length ≤ outCap.toNat → outCap.toNat ≤ 2 ^ 24 →
      ∃ n m, RunReach names src n (initMachine H_RUN cap outCap 2) m ∧
        ¬ (m.status = 0 ∧ m.mode ≠ DONE) ∧
        (finish names (outSize outCap) m).data.data.toList = bs ∧
        ∀ fuel : UInt64, n ≤ fuel.toNat → runBytes cap outCap fuel src = bs

/-- Part G8, lemma B: after each collection of a run in mode 2, at a machine `m` of the run where
`runStep` collects, the slots in use are at most `c1 (space c + |src|) + c0` for the configuration
`c` of the reference's run that `m` represents, or for the configuration that follows a machine
between the two steps of a rule of the top level (`TopMid`: before the evaluation of a
definition's expression, or returning to no frame after the last form). -/
def LemmaB (c1 c0 : Nat) : Prop :=
  NumSim → ∀ (src : LeanExe.Bytes) (cap outCap : UInt64) (n : Nat) (m : Machine),
    src.data.size < 2 ^ 22 →
    RunReach names src n (initMachine H_RUN cap outCap 2) m → m.status = 0 →
    (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) → collectDue m = true →
    ∃ k φ, (ConfigRep φ TopR m (refConfig (srcBytes src) k) ∨
        TopMid φ TopR m (refConfig (srcBytes src) k)) ∧
      inUse (collect m) ≤ c1 * (space (refConfig (srcBytes src) k) + src.data.size) + c0

end Demos.Scheme.Refinement
