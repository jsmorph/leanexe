module

public import TestSupport.Avoidance.Cases

@[expose] public section

/-! The cases of the module `avoidance` alone, for `make file-avoidance cases-avoidance`. -/

def main : IO Unit := TestSupport.Avoidance.Cases.cases
