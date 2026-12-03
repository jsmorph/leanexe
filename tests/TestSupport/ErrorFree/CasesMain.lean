module

public import TestSupport.ErrorFree.Cases

@[expose] public section

/-! The cases of the module `errorfree` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.ErrorFree.Cases.cases
