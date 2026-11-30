module

public import TestSupport.Attitude.QCases

@[expose] public section

/-! The cases of the module `qmethod` alone, for `make file-qmethod cases-qmethod`.  With
the argument `--bits`, it prints the lines that `tests/attitude/qreference.py` reads. -/

def main (args : List String) : IO Unit :=
  if args == ["--bits"] then TestSupport.Attitude.QCases.bits
  else TestSupport.Attitude.QCases.cases
