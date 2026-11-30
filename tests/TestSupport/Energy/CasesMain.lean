module

public import TestSupport.Energy.Cases

@[expose] public section

/-! The cases of the module `energy` alone, which `verified-cases` also prints.  With the
argument `--summary`, it prints the count of each class's statuses instead of the cases. -/

def main (args : List String) : IO Unit :=
  TestSupport.Energy.Cases.run (args == ["--summary"])
