module

public import TestSupport.Rcv.Cases

@[expose] public section

/-! The cases of the modules `rcvCount` and `rcvTabulate`. -/

def main : IO Unit := TestSupport.Rcv.Cases.cases
