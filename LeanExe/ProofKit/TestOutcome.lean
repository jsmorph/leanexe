module

public import LeanExe.Base
public import Interpreter.Wasm.Semantics

@[expose] public section

/-!
The tests on which the path bounds of `LeanExe/M7/Bound.lean` and `LeanExe/RV32/Bound.lean` select
a branch, and their outcomes.  A test is the code from the start of a list of instructions to an
`if` in it, when each of its forms has a key of `pureKey`: `local.get`, `i64.const`, and the `i64`
operations other than the divisions.  `testOutcome dec pre` is the outcome that the table `dec`
gives the test `pre`, and `mem_of_testOutcome` states that the table then has an entry with the
test's code.  `TestOk m env ps pre b` states that the test has the outcome `b` from the parameters
`ps`, and `TestsOk` that every test of a table has its outcome.
-/

namespace LeanExe.ProofKit

open Wasm

variable {α : Type}

/-- A key for each form that the simulations of both back ends cover and that computes on the
operand stack without other effects: `local.get`, `i64.const`, and the `i64` operations other than the
divisions. -/
inductive PureKey where
  | get (i : Nat)
  | const (c : UInt64)
  | op (n : Nat)
  deriving DecidableEq

/-- The key of a form without effects, and `none` for every other form. -/
def pureKey : Instruction → Option PureKey
  | .localGet i => some (.get i)
  | .constI64 c => some (.const c)
  | .andI64 => some (.op 0)
  | .orI64 => some (.op 1)
  | .xorI64 => some (.op 2)
  | .addI64 => some (.op 3)
  | .subI64 => some (.op 4)
  | .mulI64 => some (.op 5)
  | .eqI64 => some (.op 6)
  | .neI64 => some (.op 7)
  | .ltUI64 => some (.op 8)
  | .leUI64 => some (.op 9)
  | .geUI64 => some (.op 10)
  | .ltSI64 => some (.op 11)
  | .leSI64 => some (.op 12)
  | .eqzI64 => some (.op 13)
  | .extendUI32 => some (.op 14)
  | .wrapI64 => some (.op 15)
  | .shlI64 => some (.op 16)
  | .shrUI64 => some (.op 17)
  | .shrSI64 => some (.op 18)
  | _ => none

/-- The form of a key. -/
def keyForm : PureKey → Instruction
  | .get i => .localGet i
  | .const c => .constI64 c
  | .op 0 => .andI64
  | .op 1 => .orI64
  | .op 2 => .xorI64
  | .op 3 => .addI64
  | .op 4 => .subI64
  | .op 5 => .mulI64
  | .op 6 => .eqI64
  | .op 7 => .neI64
  | .op 8 => .ltUI64
  | .op 9 => .leUI64
  | .op 10 => .geUI64
  | .op 11 => .ltSI64
  | .op 12 => .leSI64
  | .op 13 => .eqzI64
  | .op 14 => .extendUI32
  | .op 15 => .wrapI64
  | .op 16 => .shlI64
  | .op 17 => .shrUI64
  | .op _ => .shrSI64

/-- The outcome that the table `dec` gives the test whose code is `pre`: that of the first entry
whose code has the keys of `pre`, and `none` when a form of `pre` has no key or no entry
matches. -/
def testOutcome (dec : List (Program × Bool)) (pre : Program) : Option Bool :=
  match pre.mapM pureKey with
  | none => none
  | some ks => (dec.find? fun e => e.1.mapM pureKey == some ks).map Prod.snd

theorem keyForm_pureKey {i : Instruction} {k : PureKey} (h : pureKey i = some k) :
    keyForm k = i := by
  cases i <;> cases h <;> rfl

theorem map_keyForm {p : Program} {ks : List PureKey} (h : p.mapM pureKey = some ks) :
    ks.map keyForm = p := by
  induction p generalizing ks with
  | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      rfl
  | cons i rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h
      obtain ⟨a, ha, as, has, rfl⟩ := h
      rw [List.map_cons, keyForm_pureKey ha, ih has]

/-- The table's outcome for a test is that of an entry with the test's code. -/
theorem mem_of_testOutcome {dec : List (Program × Bool)} {pre : Program} {b : Bool}
    (h : testOutcome dec pre = some b) : (pre, b) ∈ dec := by
  unfold testOutcome at h
  split at h
  · cases h
  · rename_i ks hks
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have hp := List.find?_some he
    simp only [beq_iff_eq] at hp
    rw [show pre = e.1 by rw [← map_keyForm hks, ← map_keyForm hp]]
    exact List.mem_of_find?_eq_some he

/-- The test `pre` has the outcome `b` from the parameters `ps`: at every fuel, from every store
and every list of declared locals, its run from an empty stack falls through with the same
locals and one `i32` on the stack, which is nonzero exactly when `b` is `true`. -/
def TestOk (m : Module) (env : HostEnv α) (ps : List Value) (pre : Program) (b : Bool) : Prop :=
  ∀ (f : Nat) (st : Store α) (ls : List Value),
    match Wasm.exec (f + 1) m st { params := ps, locals := ls, values := [] } pre env with
    | .Fallthrough _ s =>
        ∃ c : UInt32, s = { params := ps, locals := ls, values := [.i32 c] } ∧ (c ≠ 0 ↔ b = true)
    | _ => False

/-- Every test of the table `dec` has its outcome from the parameters `ps`. -/
def TestsOk (m : Module) (env : HostEnv α) (ps : List Value) (dec : List (Program × Bool)) :
    Prop :=
  ∀ e ∈ dec, TestOk m env ps e.1 e.2

theorem TestsOk.nil {m : Module} {env : HostEnv α} {ps : List Value} : TestsOk m env ps [] :=
  fun _ h => nomatch h

theorem TestsOk.cons {m : Module} {env : HostEnv α} {ps : List Value} {pre : Program} {b : Bool}
    {dec : List (Program × Bool)} (h : TestOk m env ps pre b) (hd : TestsOk m env ps dec) :
    TestsOk m env ps ((pre, b) :: dec) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hd e he

end LeanExe.ProofKit
