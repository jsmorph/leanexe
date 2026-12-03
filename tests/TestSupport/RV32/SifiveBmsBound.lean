module

public import LeanExe.RV32.Proof.Bound
public import TestSupport.RV32.SifiveBms

@[expose] public section

/-!
The bounds of the BMS step `bmsTickSifive`, function 56 of `bmsSifiveCompiled.module`, the step of
the image for QEMU's `sifive_e` of `tests/TestSupport/RV32/SifiveBms.lean`, after the Cortex-M7's
`tests/TestSupport/M7/BmsStep.lean`.  `bms_static` is the kernel's evaluation of `staticCost`,
which bounds every run, the window of a `0x00` after a nonempty segment among them, and
`bms_parts_static` gives the bounds of the two functions that the step's dispatch calls, `bmsDelim`,
function 54, and `bmsPoll`, function 55.  The step's body is the dispatch test
`bmsDispatch` on the parameters and one `if` whose then-branch calls `bmsPoll` and whose
else-branch calls `bmsDelim`.  `bms_pollPath` evaluates `pathCost` with the test's outcome `true`,
and `bms_poll` bounds by it every run from a state and value that `BmsDecodes` does not hold of.
-/

namespace TestSupport.RV32.SifiveBms

open Wasm LeanExe.RV32 LeanExe.ProofKit Demos.Bms.Program

/-- The static bound on the instructions of every run of the step. -/
theorem bms_static : staticCost bmsSifiveCompiled.module 56 = some 207868 := by
  decide +kernel

/-- The static bounds of the window of a delimiter and of the other windows. -/
theorem bms_parts_static : staticCost bmsSifiveCompiled.module 54 = some 207120 ∧
    staticCost bmsSifiveCompiled.module 55 = some 2289 := by
  decide +kernel

/-- The window of the state `f` and the value `v` that the last request read receives a delimiter
after a nonempty segment: in phase 1, with a byte `0x00` and a nonempty segment, `bmsPhases`
calls `bmsDelim`. -/
def BmsDecodes (f : BmsFrame) (v : UInt64) : Prop := f.phase = 1 ∧ v &&& 255 = 0 ∧ f.len ≠ 0

/-- The code of the step's dispatch test, nonzero when the window calls `bmsPoll`. -/
def bmsDispatch : Program :=
  [.localGet 0, .constI64 1, .eqI64, .extendUI32, .localGet 24, .constI64 255, .andI64,
    .constI64 0, .eqI64, .extendUI32, .andI64, .localGet 1, .constI64 0, .neI64, .extendUI32,
    .andI64, .eqzI64]

/-- The outcome of the dispatch test of a window that calls `bmsPoll`. -/
def bmsPollTests : List (Program × Bool) := [(bmsDispatch, true)]

/-- The bound on the runs of the step whose dispatch calls `bmsPoll`: the frame, the test, the call
with its copies and the bound of `bmsPoll`, and the copies of the results. -/
theorem bms_pollPath : pathCost bmsSifiveCompiled.module 56 bmsPollTests = some 3080 := by
  decide +kernel

/-- The step takes the 24 words of the state and the value. -/
theorem bms_params : (bmsSifiveCompiled.module.funcs[56]?).map Function.numParams = some 25 := by
  decide +kernel

theorem bms_dispatchTest {env : HostEnv Unit} (g : BmsFrame) (v : UInt64) :
    TestOk bmsSifiveCompiled.module env ((bmsWords g ++ [v]).map Value.i64) bmsDispatch
      (!(g.phase == 1 && v &&& 255 == 0 && g.len != 0)) := by
  intro f st ls
  simp [bmsDispatch, bmsWords, Wasm.exec, Wasm.execOne.eq_def, Locals.get]
  by_cases h1 : g.phase = 1 <;> by_cases h2 : v &&& 255 = 0 <;> by_cases h3 : g.len = 0 <;>
    simp [h1, h2, h3]

/-- Every run of the step from a state and a value whose window does not receive a delimiter after
a nonempty segment takes at most 3,080 instructions, the bound of `bms_pollPath`. -/
theorem bms_poll {env : HostEnv Unit} (F : Nat) (st : Store Unit) (g : BmsFrame) (v : UInt64)
    (h : ¬ BmsDecodes g v) :
    costRun F bmsSifiveCompiled.module 56 st (stepArgs bmsWords g v) env ≤ 3080 := by
  have hb : (!(g.phase == 1 && v &&& 255 == 0 && g.len != 0)) = true := by
    simp only [BmsDecodes, not_and] at h
    by_cases h1 : g.phase = 1 <;> by_cases h2 : v &&& 255 = 0 <;> simp_all
  exact costRun_step_le_pathCost (words := bmsWords) (g := g) rfl bms_pollPath bms_params
    (.cons (hb ▸ bms_dispatchTest g v) .nil) F st

end TestSupport.RV32.SifiveBms
