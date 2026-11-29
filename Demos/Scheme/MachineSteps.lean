module

public import Demos.Scheme.Machine.Run
public import Lean.ToExpr

@[expose] public section

/-! The machine's states as terms and the splitting of a run into segments, for the kernel
evaluations of `Demos.Scheme.MachineResults`.  The kernel keeps every term of a declaration's
reduction until the declaration ends, so one declaration that evaluates a run holds memory in
proportion to the run's steps.  `machine_segments` of `Demos.Scheme.MachineSegments` states the
machine after each segment of a run as a literal, proves each segment in a declaration of its own
from the state before it, and joins the segments with `go_add`. -/

namespace Demos.Scheme.Machine

deriving instance DecidableEq for Slot
deriving instance Lean.ToExpr for Slot
deriving instance Lean.ToExpr for Machine

/-- Whether two machines have the same fields, with their arrays compared as lists.  The kernel
evaluates the comparison element by element, where `Array`'s instance of `DecidableEq` reads each
element by its index, at a cost that grows with the square of the arena's size. -/
def Machine.same (a b : Machine) : Bool :=
  a.heap.toList == b.heap.toList &&
  (a.out.toList == b.out.toList &&
  (a.top == b.top &&
  (a.cap == b.cap &&
  (a.outLen == b.outLen &&
  (a.outCap == b.outCap &&
  (a.mode == b.mode &&
  (a.status == b.status &&
  (a.detail == b.detail &&
  (a.pos == b.pos &&
  (a.x == b.x &&
  (a.env == b.env &&
  (a.val == b.val &&
  (a.args == b.args &&
  (a.nargs == b.nargs &&
  (a.k == b.k &&
  (a.forms == b.forms &&
  (a.syms == b.syms &&
  (a.aux == b.aux &&
  (a.runMode == b.runMode)))))))))))))))))))

theorem Machine.eq_of_same {a b : Machine} (h : a.same b = true) : a = b := by
  cases a
  cases b
  simp only [Machine.same, Bool.and_eq_true, beq_iff_eq, Array.toList_inj] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩ := h
  rfl

/-- The condition of the loop of `runWith`: the machine runs while no outcome is decided and the
phase is not `DONE`. -/
def running (m : Machine) : Bool := m.status == 0 && m.mode != DONE

theorem runWith_eq_go (names : Array UInt64) (mode cap outCap fuel : UInt64)
    (src : LeanExe.Bytes) :
    runWith names mode cap outCap fuel src =
      finish names (outSize outCap)
        (LeanExe.repeatWhile.go running (step names src) fuel.toNat
          (initMachine cap outCap mode)) := rfl

theorem go_stop {α : Type} {cond : α → Bool} {next : α → α} (n : Nat) {s : α}
    (h : cond s = false) : LeanExe.repeatWhile.go cond next n s = s := by
  cases n <;> simp [LeanExe.repeatWhile.go, h]

/-- A run of `a + b` steps is a run of `a` steps followed by a run of `b` steps. -/
theorem go_add {α : Type} (cond : α → Bool) (next : α → α) (a b : Nat) (s : α) :
    LeanExe.repeatWhile.go cond next (a + b) s =
      LeanExe.repeatWhile.go cond next b (LeanExe.repeatWhile.go cond next a s) := by
  induction a generalizing s with
  | zero => simp [LeanExe.repeatWhile.go]
  | succ a ih =>
    rw [Nat.succ_add]
    by_cases h : cond s = true
    · simp only [LeanExe.repeatWhile.go, h, ↓reduceIte]
      exact ih (next s)
    · simp only [Bool.not_eq_true] at h
      simp only [LeanExe.repeatWhile.go, h]
      exact (go_stop b h).symm

end Demos.Scheme.Machine
