module

public import TestSupport.Hashing.CrcCases

@[expose] public section

/-! The cases of the module `crc` alone, for `make file-crc cases-crc`. -/

def main : IO Unit := TestSupport.Hashing.CrcCases.cases
