module

public import TestSupport.Sgp4.OmmCases

@[expose] public section

/-! The cases of the module `sgp4omm` alone, for `make file-sgp4omm cases-sgp4omm`. -/

def main : IO Unit := TestSupport.Sgp4.OmmCases.cases
