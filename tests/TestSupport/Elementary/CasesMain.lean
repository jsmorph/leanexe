module

public import TestSupport.Elementary.Cases

@[expose] public section

/-! The cases of the module `libelementary` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Elementary.Cases.cases
