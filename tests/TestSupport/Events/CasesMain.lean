module

public import TestSupport.Events.Cases

@[expose] public section

/-! The cases of the module `events` alone, for `make file-events cases-events`. -/

def main : IO Unit := TestSupport.Events.Cases.cases
