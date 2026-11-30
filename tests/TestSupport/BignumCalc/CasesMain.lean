module

public import TestSupport.BignumCalc.Cases

@[expose] public section

/-! The cases of the module `bignumCalc` alone, for `make file-bignumCalc cases-bignumCalc`. -/

def main : IO Unit := TestSupport.BignumCalc.Cases.bignumCalc
