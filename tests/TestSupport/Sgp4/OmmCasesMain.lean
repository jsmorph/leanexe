module

public import TestSupport.Sgp4.OmmCases

@[expose] public section

/-! The cases of the module `sgp4omm` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Sgp4.OmmCases.cases
