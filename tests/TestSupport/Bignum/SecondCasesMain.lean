module

public import TestSupport.Bignum.Cases

@[expose] public section

/-! The cases of the module `bignum2` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Bignum.Cases.bignum2
