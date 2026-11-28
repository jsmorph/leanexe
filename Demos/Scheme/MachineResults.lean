module

public import Demos.Scheme.Machine.Run
public import Demos.Scheme.Machine.Names
public import Demos.Scheme.Acceptance
public import Demos.Scheme.Semantics.Results
import all Init.Data.Nat.Fold

@[expose] public section

/-! The executable interpreter's outcome of the repeated-escape program, by kernel evaluation: in
mode 2, with an arena of 512 slots, an output buffer of 64 bytes, and 1,000 steps, `runWith`
returns status 0 and the text `(13 3)`, the bytes of the outcome that the reference semantics
gives the program.  The run takes 282 steps and 311 slots.  The kernel unfolds `LeanExe.loop`
through `Nat.fold`, whose body a module sees only through `import all Init.Data.Nat.Fold`. -/

namespace Demos.Scheme.MachineResults

open Demos.Scheme.Machine Demos.Scheme.Semantics

/-- The bytes of the repeated-escape program as the export receives them. -/
def repeatedEscapeSrc : LeanExe.Bytes := ⟨⟨Demos.Scheme.Acceptance.repeatedEscape.toArray⟩⟩

/-- The machine writes status 0 and `(13 3)` for the repeated-escape program. -/
theorem repeatedEscape_runWith :
    (runWith names 2 512 64 1000 repeatedEscapeSrc).data.data.toList = 0 :: bytes "(13 3)" := by
  decide +kernel

/-- The machine's bytes for the repeated-escape program are the reference semantics's outcome. -/
theorem repeatedEscape_agrees :
    some (runWith names 2 512 64 1000 repeatedEscapeSrc).data.data.toList =
      outcome Numeric.fixnum 200 Demos.Scheme.Acceptance.repeatedEscape := by
  rw [repeatedEscape_runWith, Results.outcomes.2.1]

#print axioms repeatedEscape_runWith
#print axioms repeatedEscape_agrees

end Demos.Scheme.MachineResults
