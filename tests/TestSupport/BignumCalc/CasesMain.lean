module

public import TestSupport.BignumCalc.Cases

@[expose] public section

/-! The cases of the module `bignumCalc` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.BignumCalc.Cases.bignumCalc
