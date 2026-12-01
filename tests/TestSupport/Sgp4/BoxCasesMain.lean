module

public import TestSupport.Sgp4.BoxCases

@[expose] public section

/-! The cases of the module `sgp4box` alone, which `make case-lines` collects.  With
the argument `--boxes` or `--lines`, it serves `tests/sgp4/reference.py`. -/

def main (args : List String) : IO Unit :=
  if args == ["--boxes"] then TestSupport.Sgp4.BoxCases.boxes
  else if args == ["--lines"] then TestSupport.Sgp4.BoxCases.lines
  else TestSupport.Sgp4.BoxCases.cases
