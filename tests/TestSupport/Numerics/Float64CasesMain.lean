module

public import TestSupport.Numerics.Float64Cases

@[expose] public section

/-! The cases of the modules `rounding`, `remainder`, `hypot`, `cbrt`, `sincos`, and
`logsumexp`, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Numerics.Float64Cases.cases
