module

public import TestSupport.Events.Cases

@[expose] public section

/-! The cases of the module `events` alone, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Events.Cases.cases
