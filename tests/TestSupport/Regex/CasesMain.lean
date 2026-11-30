module

public import TestSupport.Regex.Cases

@[expose] public section

/-! The cases of the module `regex` alone, for `make file-regex cases-regex`. -/

def main : IO Unit := TestSupport.Regex.Cases.cases
