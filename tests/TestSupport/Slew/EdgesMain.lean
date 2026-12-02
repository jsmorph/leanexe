module

public import TestSupport.Slew.Edges
public meta import TestSupport.Slew.Edges

@[expose] public section

/-! Writes the host session of the single-cone edge cases and native Lean's results, for
`make slew-edges`. -/

def main (args : List String) : IO Unit :=
  match args with
  | [script, expected] => TestSupport.Slew.Edges.write script expected
  | _ => throw (IO.userError "usage: EdgesMain SCRIPT EXPECTED")
