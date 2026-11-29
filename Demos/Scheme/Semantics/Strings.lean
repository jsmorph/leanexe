module

public import Demos.Scheme.Semantics.Value

@[expose] public section

/-! The rules of the family `Demos.Scheme.Semantics.Strings.Op`, the procedures of strings,
characters, and symbols and the other milestone-4 data procedures, which
`Demos.Scheme.Semantics.applyPrim` reaches.  The family's operations, arities, and names are in
`Demos/Scheme/Semantics/Syntax.lean`. -/

namespace Demos.Scheme.Semantics.Strings

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`. -/
def apply (_P : Numeric.Profile) (op : Op) (_args : List Val) (_k : List Frame) (_s : State) :
    Config :=
  nomatch op

end Demos.Scheme.Semantics.Strings
