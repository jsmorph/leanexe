module

public import TestSupport.Avoidance.Cases

@[expose] public section

/-! The cases of the module `avoidance` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Avoidance.Cases.cases
