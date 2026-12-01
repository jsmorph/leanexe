module

public import TestSupport.Gate.ChiSquareCases

@[expose] public section

/-! The cases of the module `chisquare` alone, which `make case-lines` collects.
With the argument `--bits`, it prints the lines that `tests/gate/distribution.py` reads. -/

def main (args : List String) : IO Unit :=
  if args == ["--bits"] then TestSupport.Gate.ChiSquareCases.bits
  else TestSupport.Gate.ChiSquareCases.cases
