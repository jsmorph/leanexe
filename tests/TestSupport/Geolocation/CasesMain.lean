module

public import TestSupport.Geolocation.Cases

@[expose] public section

/-! The cases of the module `geolocation` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Geolocation.Cases.cases
