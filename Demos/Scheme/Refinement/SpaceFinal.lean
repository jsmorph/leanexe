module

public import Demos.Scheme.Refinement.LemmaBRun
public import Demos.Scheme.Refinement.StmtA

@[expose] public section

/-! Part G8 with the numeric layer's hypothesis `NumSim` only, which `numSim` proves (part R5):
lemma B from `lemmaB_of` with the fixed slots at the end of the preparation (`PrepOk.fixed`), and
statement A from lemma B by `statementA`. -/

namespace Demos.Scheme.Refinement

/-- Part G8, lemma B at the constants 268 and 81: after each collection of a run in mode 2, the
slots in use are at most `268 (space c + |src|) + 81` for a configuration `c` of the reference's run
that `LemmaB` relates to the machine. -/
theorem lemmaB : LemmaB 268 81 := LemmaB.lemmaB_of fun _ _ _ h => h.fixed

/-- Part G8, statement A at the constants 536 and 99: proper tail recursion in space. -/
theorem statementA_holds : StatementA 536 99 := statementA 268 81 lemmaB

end Demos.Scheme.Refinement
