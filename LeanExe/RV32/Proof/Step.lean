module

public import LeanExe.RV32.Proof.Sim
public import LeanExe.Pipeline.Implements

@[expose] public section

/-!
The statement of the call of a step of the RV32IM back end's program, after
`LeanExe/M7/Proof/Step.lean` and `LeanExe/M7/Proof/Program.lean`, as definitions of propositions
without proofs.  A step takes the words of a state and the value that the last request read and
returns the words of the next state and a request, all of type `i64`.  `main` keeps these words in
its outgoing area, slot `i` for word `i`, so the statement starts from a state whose outgoing area
holds the state's words and the value, `WordsAt`, and ends with the outgoing area holding the
words of the step's result.

`StepCall m k words tick J J'` is what the statement takes of Talos's run of the step, after the
Cortex-M7's: from every store with a heap at it, the condition `J`, and a memory cap that the
compiler admits, the run returns the words of `tick` and leaves a store with a heap at it, the
condition `J'`, and the same memory caps, and for a program with an area every run from some fuel
on makes only aligned 64-bit accesses inside memory.  `main`'s reset routine leads from `J'` back
to `J` (`LeanExe/RV32/Proof/Main.lean`), so a step that allocates has `J` state the heap that the
area's setup leaves and `J'` what each call keeps of it; a step that allocates nothing takes one
invariant for both.  `AreaHolds` states the store relation of the area at
`header` for a program with one and nothing otherwise.

`StepCallStepsStatement` is the statement of `step_call_steps`: from the step's entry, with a
return address in x1 that is a multiple of 4, the stack that `StackOk` states for `stackBound m k`
bytes below `main`'s outgoing area, the store in the area for a program with one, and the words of
the state `s` and the value `v` in the outgoing area, the model returns to the address in x1 in at
most the steps that `costRun` gives for Talos's run of the call at some fuel, with SP, x1, the
device trace, and the read count as they were, every byte from the end of the outgoing area up
unchanged, the words of `tick s v` in the outgoing area, and the store after the call in the area,
which satisfies `J'`.  `StepCallStatement`, the statement of `step_call`, states the same with
`Reach` in place of the count.  `stackBound m k` adds `divFrame`, the 16 bytes that `udivmod64`
takes below a function's SP, to every frame of a chain of calls.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Pipeline

/-- A bound on the bytes of stack that a call of function `k` of `m` uses, `stackNeedOf` as many
calls deep as `m` has functions, with the frames that the generator gives the functions that calls
reach from `k`, each with the 16 bytes of `divFrame`.  A cycle of calls makes it 2^64. -/
def stackBound (m : Module) (k : Nat) : Nat :=
  match (reachFrom m k).mapM (funcOf m) with
  | .ok fs =>
      stackNeedOf m (fun f => (frameOf (sigIn (callTargets m k) fs) f).size + divFrame)
        m.funcs.length k
  | .error _ => 0

/-- The functions that calls reach from function `k` of `m` have the covered forms. -/
def reachCovered (m : Module) (k : Nat) : Bool :=
  (reachFrom m k).all fun j => ((m.funcs[j]?).map fun f => coveredList f.body).getD true

/-- Whether a function that calls reach from function `k` of `m` loads, stores, or accesses a
global, which gives the generator's program an area: the test of `areaOf`. -/
def usesArea (m : Module) (k : Nat) : Bool :=
  match (reachFrom m k).mapM (funcOf m) with
  | .ok fs => fnsArea fs
  | .error _ => false

/-- The words `ws` lie in the slots of the outgoing area at SP, for the bias `b`, word `i` in slot
`i`. -/
def WordsAt (b : Nat) (s : State) (ws : List UInt64) : Prop :=
  ∀ i (hi : i < ws.length), ValAt b s (8 * i) (.i64 ws[i])

/-- When the step `k` of `m` has an area, the machine holds the store `st` there, in the area of
`pages` pages at `header`, below the stack's limit `lim`. -/
def AreaHolds (P : Platform) (m : Module) (k : Nat) (header : UInt32) (pages : Nat) (lim : UInt32)
    {α : Type} (st : Store α) (s : State) : Prop :=
  usesArea m k = true →
    ∃ gts, globalTypesOf m = some gts ∧ StoreRel P header lim pages gts st s

/-- The operand stack of a call of the step on the state `s` and the value `v`, top first. -/
def stepArgs {G : Type} (words : G → List UInt64) (s : G) (v : UInt64) : List Value :=
  ((words s ++ [v]).map Value.i64).reverse

/-- Talos's run of the step `k` of `m`, from every store with a heap at it, the invariant `J`, and a
memory cap that the compiler admits: for a program with an area, every run from some fuel on
makes only aligned 64-bit accesses inside memory, and the run returns the words of `tick s v` and
leaves a store with a heap at it, `J`, and the same memory caps. -/
def StepCall (m : Module) (k : Nat) {G : Type} (words : G → List UInt64)
    (tick : G → UInt64 → G × UInt64) (J J' : Heap → Store Unit → Prop) : Prop :=
  ∀ (heap : Heap) (st : Store Unit) (s : G) (v : UInt64), heap.At st → J heap st →
    st.memoryCap m 0 ≤ 65535 →
    (usesArea m k = true → ∃ N, ∀ fuel ≥ N, AlignedRun fuel m k st (stepArgs words s v) {}) ∧
    Runs false {} m k st (stepArgs words s v) fun final values =>
      ∃ heap' : Heap, heap'.At final ∧ J' heap' final ∧ final.memoryCaps = st.memoryCaps ∧
        values.reverse = (words (tick s v).1 ++ [(tick s v).2]).map Value.i64

/-- The premises of the call of the step `k` of the program that `genProgram` gives `m` at `base`,
placed in `code`, from the state `ms` with the state `s` and the value `v` in the outgoing area. -/
structure StepCallPremises (P : Platform) (code : UInt32 → Option UInt32) {G : Type}
    (m : Module) (k : Nat) (s0 : List UInt64) (base limit dev header : UInt32) (pages : Nat)
    (is : List Instr) (words : G → List UInt64) (tick : G → UInt64 → G × UInt64)
    (J J' : Heap → Store Unit → Prop)
    (st : Store Unit) (heap : Heap) (s : G) (v : UInt64) (ms : State) : Prop where
  len : ∀ g, (words g).length = s0.length
  call : StepCall m k words tick J J'
  imports : m.imports = []
  gen : genProgram m k s0 base limit dev header pages udivmod64 = .ok is
  placed : CodeAt code base is
  aligned : base.toNat % 4 = 0
  covered : reachCovered m k = true
  heapAt : heap.At st
  inv : J heap st
  cap : st.memoryCap m 0 ≤ 65535
  pc : ms.pc = after base (mainSize s0 (biasOf m k s0))
  ra : ms.ra % 4 = 0
  stack : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k) ms
  area : AreaHolds P m k header pages limit st ms
  args : WordsAt (biasOf m k s0) ms (words s ++ [v])

/-- What the call of the step gives from `ms` to `ms'`: the return to the address in x1, with SP,
x1, the device trace, and the read count as they were, every byte from the end of the outgoing
area's `s0.length + 1` slots up unchanged, the words of `tick s v` in the outgoing area, and a
store after Talos's call with a heap at it, `J`, and the same memory caps, which the machine holds
in the area. -/
def StepCallResult (P : Platform) {G : Type} (m : Module) (k : Nat) (s0 : List UInt64)
    (limit header : UInt32) (pages : Nat) (words : G → List UInt64)
    (tick : G → UInt64 → G × UInt64) (J' : Heap → Store Unit → Prop) (st : Store Unit) (s : G)
    (v : UInt64) (ms ms' : State) :
    Prop :=
  ms'.pc = ms.ra ∧ ms'.sp = ms.sp ∧ ms'.ra = ms.ra ∧ ms'.trace = ms.trace ∧
    ms'.reads = ms.reads ∧
    (∀ a : UInt32, (ms.base (biasOf m k s0)).toNat + 8 * (s0.length + 1) ≤ a.toNat →
      ms'.mem a = ms.mem a) ∧
    WordsAt (biasOf m k s0) ms' (words (tick s v).1 ++ [(tick s v).2]) ∧
    ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ J' heap' st' ∧
      st'.memoryCaps = st.memoryCaps ∧ AreaHolds P m k header pages limit st' ms'

/-- The statement of `step_call_steps`: the call returns in at most the steps that `costRun` gives
for Talos's run of the step at some fuel. -/
def StepCallStepsStatement (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) :
    Prop :=
  ∀ {G : Type} (m : Module) (k : Nat) (s0 : List UInt64) (base limit dev header : UInt32)
    (pages : Nat) (is : List Instr) (words : G → List UInt64) (tick : G → UInt64 → G × UInt64)
    (J J' : Heap → Store Unit → Prop) (st : Store Unit) (heap : Heap) (s : G) (v : UInt64)
    (ms : State),
    StepCallPremises P code m k s0 base limit dev header pages is words tick J J' st heap s v
      ms →
    ∃ (F : Nat) (ms' : State), Steps P σ code (costRun F m k st (stepArgs words s v) {}) ms ms' ∧
      StepCallResult P m k s0 limit header pages words tick J' st s v ms ms'

/-- The statement of `step_call`: the call returns, as `StepCallStepsStatement` states without
the count. -/
def StepCallStatement (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) : Prop :=
  ∀ {G : Type} (m : Module) (k : Nat) (s0 : List UInt64) (base limit dev header : UInt32)
    (pages : Nat) (is : List Instr) (words : G → List UInt64) (tick : G → UInt64 → G × UInt64)
    (J J' : Heap → Store Unit → Prop) (st : Store Unit) (heap : Heap) (s : G) (v : UInt64)
    (ms : State),
    StepCallPremises P code m k s0 base limit dev header pages is words tick J J' st heap s v
      ms →
    ∃ ms', Reach P σ code ms ms' ∧ StepCallResult P m k s0 limit header pages words tick J' st s v ms ms'

end LeanExe.RV32
