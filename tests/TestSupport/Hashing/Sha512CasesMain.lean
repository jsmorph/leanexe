module

public import TestSupport.Hashing.Sha512Cases

@[expose] public section

/-! The cases of the module `sha512` alone, for `make file-sha512 cases-sha512`. -/

def main : IO Unit := TestSupport.Hashing.Sha512Cases.cases
