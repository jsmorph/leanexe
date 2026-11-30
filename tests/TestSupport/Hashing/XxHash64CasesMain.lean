module

public import TestSupport.Hashing.XxHash64Cases

@[expose] public section

/-! The cases of the module `xxhash64` alone, for `make file-xxhash64 cases-xxhash64`. -/

def main : IO Unit := TestSupport.Hashing.XxHash64Cases.cases
