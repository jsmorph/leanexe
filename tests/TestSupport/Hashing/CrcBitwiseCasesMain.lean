module

public import TestSupport.Hashing.CrcBitwiseCases

@[expose] public section

/-! The cases of the module `crcBitwise` alone, for `make file-crcBitwise cases-crcBitwise`. -/

def main : IO Unit := TestSupport.Hashing.CrcBitwiseCases.cases
