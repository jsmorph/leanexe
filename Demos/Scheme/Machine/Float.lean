module

public import Demos.Scheme.Machine.State
public import Demos.Scheme.Machine.Codes

@[expose] public section

/-! The family of binary64 floating point (track C), which `primArity` and `applyPrim` reach for
the codes from `P_FLONUM` below `P_PORTS`.  Its namespace is `Flonum`, which leaves the name
`Float` to Lean's type.  No entry of the table holds such a code yet, so no program reaches the
family.  The two functions stay inline while they are empty, and a function that the family lists
in `Demos/Scheme/Verified.lean` drops the attribute. -/

namespace Demos.Scheme.Machine.Flonum

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (_p : UInt64) : UInt64 × UInt64 := (1, 1)

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity. -/
@[inline] def apply (m : Machine) (_p : UInt64) : Machine := fail m (S_ERROR + M_NOTPROC) 0

end Demos.Scheme.Machine.Flonum
