module

public import LeanExe.RV32.Proof.Bound
public import TestSupport.RV32.SifiveDelim

@[expose] public section

/-!
The bounds of the echo of records `dlSifiveTick`, function 22 of `dlSifiveCompiled.module`, the
step of the image for QEMU's `sifive_e` of `tests/TestSupport/RV32/SifiveDelim.lean`, after the
Cortex-M7's `tests/TestSupport/M7/DelimStep.lean`.  `dl_static` is the kernel's evaluation of `staticCost`,
which bounds every run, the window of a `0x00` after a nonempty segment, which decodes and encodes
40 positions each, among them.  `dlPhases` selects its work with `if`s on the phase, the byte read,
and the segment's length, and `dl_paths` evaluates `pathCost` for the tests on the path of each
other kind of window.  `dl_phaseTest`, `dl_byteTest`, and `dl_lenTest` state the tests' outcomes
over the state's words and the value, and `dl_poll` bounds every run of the step from a state and
a value outside `DlDecodes` by the largest of the path bounds.
-/

namespace TestSupport.RV32.SifiveDelim

open Wasm LeanExe.RV32 LeanExe.ProofKit TestSupport.M7.Delim

/-- The static bound on the instructions of every run of the step. -/
theorem dl_static : staticCost dlSifiveCompiled.module 22 = some 155289 := by
  decide +kernel

/-- The window of the state `f` and the value `v` that the last request read decodes a segment
and encodes its answer: in phase 1, with a byte `0x00` after a nonempty segment, `dlPhases` calls
`dlAnswer`. -/
def DlDecodes (f : DlFrame) (v : UInt64) : Prop := f.phase = 1 ∧ v &&& 255 = 0 ∧ f.len ≠ 0

/-- The code of the step's test of the phase against `n`, nonzero when the phase differs. -/
def dlPhaseTest (n : UInt64) : Program := [.localGet 0, .constI64 n, .eqI64, .extendUI32, .eqzI64]

/-- The code of the step's test of the byte read, nonzero when its low byte is 0. -/
def dlByteTest : Program :=
  [.localGet 14, .constI64 255, .andI64, .constI64 0, .neI64, .extendUI32, .eqzI64]

/-- The code of the step's test of the segment's length, nonzero when the length is not 0. -/
def dlLenTest : Program := [.localGet 1, .constI64 0, .eqI64, .extendUI32, .eqzI64]

/-- The tests on the path of a window in phase 0, a status read for a received byte. -/
def dlRxTests : List (Program × Bool) := [(dlPhaseTest 0, false)]

/-- The tests on the path of a window in phase 1 with a nonzero byte, which it stores or counts. -/
def dlByteTests : List (Program × Bool) :=
  [(dlPhaseTest 0, true), (dlPhaseTest 1, false), (dlByteTest, false)]

/-- The tests on the path of a window in phase 1 with a byte `0x00` after an empty segment. -/
def dlEmptyTests : List (Program × Bool) :=
  [(dlPhaseTest 0, true), (dlPhaseTest 1, false), (dlByteTest, true), (dlLenTest, false)]

/-- The tests on the path of a window in phase 2, a write or a status read before one. -/
def dlTxTests : List (Program × Bool) :=
  [(dlPhaseTest 0, true), (dlPhaseTest 1, true), (dlPhaseTest 2, false)]

/-- The tests on the path of a window in any other phase, the window after a write. -/
def dlSentTests : List (Program × Bool) :=
  [(dlPhaseTest 0, true), (dlPhaseTest 1, true), (dlPhaseTest 2, true)]

/-- The bounds on the runs of the step along the path of each kind of window that does not decode
a segment. -/
theorem dl_paths :
    pathCost dlSifiveCompiled.module 22 dlRxTests = some 625 ∧
      pathCost dlSifiveCompiled.module 22 dlByteTests = some 1257 ∧
      pathCost dlSifiveCompiled.module 22 dlEmptyTests = some 915 ∧
      pathCost dlSifiveCompiled.module 22 dlTxTests = some 1831 ∧
      pathCost dlSifiveCompiled.module 22 dlSentTests = some 1182 := by
  decide +kernel

/-- The step takes the 14 words of the state and the value. -/
theorem dl_params : (dlSifiveCompiled.module.funcs[22]?).map Function.numParams = some 15 := by
  decide +kernel

theorem dl_phaseTest {env : HostEnv Unit} (g : DlFrame) (v n : UInt64) :
    TestOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) (dlPhaseTest n)
      (g.phase != n) := by
  intro f st ls
  simp [dlPhaseTest, dlWords, Wasm.exec, Wasm.execOne.eq_def, Locals.get]
  split <;> simp_all

theorem dl_byteTest {env : HostEnv Unit} (g : DlFrame) (v : UInt64) :
    TestOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) dlByteTest
      (v &&& 255 == 0) := by
  intro f st ls
  simp [dlByteTest, dlWords, Wasm.exec, Wasm.execOne.eq_def, Locals.get]
  split <;> simp_all

theorem dl_lenTest {env : HostEnv Unit} (g : DlFrame) (v : UInt64) :
    TestOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) dlLenTest
      (g.len != 0) := by
  intro f st ls
  simp [dlLenTest, dlWords, Wasm.exec, Wasm.execOne.eq_def, Locals.get]
  split <;> simp_all

/-- Every run of the step from a state and a value whose window does not decode a segment takes
at most 1,831 instructions, the bound of `dl_paths` for a window in phase 2. -/
theorem dl_poll {env : HostEnv Unit} (F : Nat) (st : Store Unit) (g : DlFrame) (v : UInt64)
    (h : ¬ DlDecodes g v) :
    costRun F dlSifiveCompiled.module 22 st (stepArgs dlWords g v) env ≤ 1831 := by
  have hc : ∀ {dec c}, pathCost dlSifiveCompiled.module 22 dec = some c → c ≤ 1831 →
      TestsOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) dec →
      costRun F dlSifiveCompiled.module 22 st (stepArgs dlWords g v) env ≤ 1831 :=
    fun hp hle hd => Nat.le_trans
      (costRun_step_le_pathCost (words := dlWords) (g := g) rfl hp dl_params hd F st) hle
  obtain ⟨r, b, e, t, s⟩ := dl_paths
  have ht : ∀ {pre : Program} {b b' : Bool},
      TestOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) pre b → b = b' →
      TestOk dlSifiveCompiled.module env ((dlWords g ++ [v]).map Value.i64) pre b' :=
    fun hb e => e ▸ hb
  have p0 := dl_phaseTest (env := env) g v 0
  have p1 := dl_phaseTest (env := env) g v 1
  have p2 := dl_phaseTest (env := env) g v 2
  have pb := dl_byteTest (env := env) g v
  have pl := dl_lenTest (env := env) g v
  by_cases h0 : g.phase = 0
  · exact hc r (by decide) (.cons (ht p0 (by simp [h0])) .nil)
  have p0' := ht p0 (b' := true) (by simp [h0])
  by_cases h1 : g.phase = 1
  · have p1' := ht p1 (b' := false) (by simp [h1])
    by_cases hv : v &&& 255 = 0
    · have hl : g.len = 0 := by
        by_contra hl
        exact h ⟨h1, hv, hl⟩
      exact hc e (by decide)
        (.cons p0' (.cons p1' (.cons (ht pb (by simp [hv])) (.cons (ht pl (by simp [hl])) .nil))))
    · exact hc b (by decide) (.cons p0' (.cons p1' (.cons (ht pb (by simp [hv])) .nil)))
  have p1' := ht p1 (b' := true) (by simp [h1])
  by_cases h2 : g.phase = 2
  · exact hc t (by decide) (.cons p0' (.cons p1' (.cons (ht p2 (by simp [h2])) .nil)))
  · exact hc s (by decide) (.cons p0' (.cons p1' (.cons (ht p2 (by simp [h2])) .nil)))

end TestSupport.RV32.SifiveDelim
