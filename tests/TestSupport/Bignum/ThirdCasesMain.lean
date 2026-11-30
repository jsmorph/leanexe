module

public import TestSupport.Bignum.Cases

@[expose] public section

/-! The cases of the module `bignum3` alone, for `make file-bignum3 cases-bignum3`. -/

def main : IO Unit := TestSupport.Bignum.Cases.bignum3
