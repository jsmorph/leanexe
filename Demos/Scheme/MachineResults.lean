module

public import Demos.Scheme.Machine.Run
public import Demos.Scheme.Machine.Names
public import Demos.Scheme.Acceptance
public import Demos.Scheme.Semantics.Results
import all Init.Data.Nat.Fold

@[expose] public section

/-! The executable interpreter's outcomes of the three acceptance programs, by kernel evaluation: in
mode 2, with an arena of 512 slots, an output buffer of 64 bytes, and 1,000 steps, `runWith`
returns status 0 and the texts `42`, `(13 3)`, and `(10 1)`, the bytes of the outcomes that the
reference semantics gives the programs.  The runs take 60, 282, and 219 steps, the second and the
third collect once, when `top` has reached 257, and at most 256 slots are in use at any step,
against 311 without the collector.  The kernel unfolds `LeanExe.loop` through `Nat.fold`, whose
body a module sees only through `import all Init.Data.Nat.Fold`. -/

namespace Demos.Scheme.MachineResults

open Demos.Scheme.Machine Demos.Scheme.Semantics

/-- The bytes of the `or` program as the export receives them. -/
def orCaseSrc : LeanExe.Bytes := ⟨⟨Demos.Scheme.Acceptance.orCase.toArray⟩⟩

/-- The bytes of the repeated-escape program as the export receives them. -/
def repeatedEscapeSrc : LeanExe.Bytes := ⟨⟨Demos.Scheme.Acceptance.repeatedEscape.toArray⟩⟩

/-- The bytes of the `letrec` re-entry program as the export receives them. -/
def letrecReentrySrc : LeanExe.Bytes := ⟨⟨Demos.Scheme.Acceptance.letrecReentry.toArray⟩⟩

/-- The machine writes status 0 and `42` for the `or` program. -/
theorem orCase_runWith :
    (runWith names 2 512 64 1000 orCaseSrc).data.data.toList = 0 :: bytes "42" := by
  decide +kernel

/-- The machine writes status 0 and `(10 1)` for the `letrec` re-entry program. -/
theorem letrecReentry_runWith :
    (runWith names 2 512 64 1000 letrecReentrySrc).data.data.toList = 0 :: bytes "(10 1)" := by
  decide +kernel

/-- The machine writes status 0 and `(13 3)` for the repeated-escape program. -/
theorem repeatedEscape_runWith :
    (runWith names 2 512 64 1000 repeatedEscapeSrc).data.data.toList = 0 :: bytes "(13 3)" := by
  decide +kernel

/-- The machine's bytes for the repeated-escape program are the reference semantics's outcome. -/
theorem repeatedEscape_agrees :
    some (runWith names 2 512 64 1000 repeatedEscapeSrc).data.data.toList =
      outcome Numeric.fixnum 200 Demos.Scheme.Acceptance.repeatedEscape := by
  rw [repeatedEscape_runWith, Results.outcomes.2.1]

/-- The machine's bytes for the `or` program are the reference semantics's outcome. -/
theorem orCase_agrees :
    some (runWith names 2 512 64 1000 orCaseSrc).data.data.toList =
      outcome Numeric.fixnum 100 Demos.Scheme.Acceptance.orCase := by
  rw [orCase_runWith, Results.outcomes.1]

/-- The machine's bytes for the `letrec` re-entry program are the reference semantics's outcome. -/
theorem letrecReentry_agrees :
    some (runWith names 2 512 64 1000 letrecReentrySrc).data.data.toList =
      outcome Numeric.fixnum 200 Demos.Scheme.Acceptance.letrecReentry := by
  rw [letrecReentry_runWith, Results.outcomes.2.2]

#print axioms orCase_runWith
#print axioms letrecReentry_runWith
#print axioms orCase_agrees
#print axioms letrecReentry_agrees
#print axioms repeatedEscape_runWith
#print axioms repeatedEscape_agrees

end Demos.Scheme.MachineResults
