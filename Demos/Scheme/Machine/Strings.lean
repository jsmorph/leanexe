module

public import Demos.Scheme.Machine.State
public import Demos.Scheme.Machine.Codes

@[expose] public section

/-! The family of strings, characters, and symbols and the other milestone-4 data procedures
(track B), which `primArity` and `applyPrim` reach for the codes from `P_STRINGS` below
`P_FLONUM`.  No entry of the table holds such a code yet, so no program reaches the family.  The
two functions stay inline while they are empty, and a function that the family lists in
`Demos/Scheme/Verified.lean` drops the attribute. -/

namespace Demos.Scheme.Machine.Strings

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (_p : UInt64) : UInt64 × UInt64 := (1, 1)

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity, with the table of
names for `string->symbol`. -/
@[inline] def apply (_names : Array UInt64) (m : Machine) (_p : UInt64) : Machine :=
  fail m (S_ERROR + M_NOTPROC) 0

end Demos.Scheme.Machine.Strings
