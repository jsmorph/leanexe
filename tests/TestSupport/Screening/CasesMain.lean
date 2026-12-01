module

public import TestSupport.Screening.Cases

@[expose] public section

/-! The cases of the module `screening` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Screening.Cases.cases
