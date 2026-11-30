module

public import TestSupport.Geolocation.Cases

@[expose] public section

/-! The cases of the module `geolocation` alone, for `make file-geolocation cases-geolocation`. -/

def main : IO Unit := TestSupport.Geolocation.Cases.cases
