module

public import TestSupport.Conjunction.AccuracyCases

@[expose] public section

/-! The cases of the module `accuracy` alone, which `verified-cases` also prints.  With
the argument `--bits`, it prints the lines that `tests/conjunction/accuracy.py` reads. -/

def main (args : List String) : IO Unit :=
  if args == ["--bits"] then TestSupport.Conjunction.AccuracyCases.bits
  else TestSupport.Conjunction.AccuracyCases.cases
