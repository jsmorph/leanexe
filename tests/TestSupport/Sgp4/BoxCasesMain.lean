module

public import TestSupport.Sgp4.BoxCases

@[expose] public section

/-! The cases of the module `sgp4box` alone, for `make file-sgp4box cases-sgp4box`.  With
the argument `--boxes` or `--lines`, it serves `tests/sgp4/reference.py`. -/

def main (args : List String) : IO Unit :=
  if args == ["--boxes"] then TestSupport.Sgp4.BoxCases.boxes
  else if args == ["--lines"] then TestSupport.Sgp4.BoxCases.lines
  else TestSupport.Sgp4.BoxCases.cases
