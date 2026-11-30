module

public import TestSupport.Hashing.Sha256Cases

@[expose] public section

/-! The cases of the module `sha256` alone, for `make file-sha256 cases-sha256`. -/

def main : IO Unit := TestSupport.Hashing.Sha256Cases.cases
