module

public import TestSupport.Gate.AssignmentCases

@[expose] public section

/-! The cases of the module `assignment` alone, for `make file-assignment cases-assignment`.
With the argument `--bits`, it prints the lines that `tests/gate/assignment.py` reads. -/

def main (args : List String) : IO Unit :=
  if args == ["--bits"] then TestSupport.Gate.AssignmentCases.bits
  else TestSupport.Gate.AssignmentCases.cases
