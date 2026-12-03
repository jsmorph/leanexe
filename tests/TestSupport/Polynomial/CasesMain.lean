module

public import TestSupport.Modules.Polynomial

@[expose] public section

/-! The cases of the module `polynomial`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Polynomial.Cases.lines
