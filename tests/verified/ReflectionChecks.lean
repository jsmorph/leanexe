module

public import Verified.Reflect.Command
public import Library.Numerics.Float64.Trig.Program

/-! The checks that `verified_compile` makes before it reflects the first definition: an exported
definition may not take a name of the runtime's exports, and the interpreter must have the code of
every wrapper's tables. -/

@[expose] public section

namespace Verified.ReflectionChecks

def memory (x : UInt64) : UInt64 := x + 2

/-- error: verified_compile: memory is a reserved module export -/
#guard_msgs in
verified_compile reserved := [memory]

def alloc (x : UInt64) : UInt64 := x + 1

def keep (x : UInt64) : UInt64 := alloc x

/-- error: verified_compile: alloc is a reserved module export -/
#guard_msgs in
verified_compile (exports := [alloc, keep]) chosen := [alloc, keep]

-- A definition named like an export of the runtime compiles when `(exports := …)` leaves it out.
verified_compile (exports := [keep]) internal := [alloc, keep]

open Library.Numerics.Float64.Trig in
/--
error: verified_compile: cannot evaluate the table Library.Numerics.Float64.Trig.invPi: Invalid `meta` definition `_tmp✝`, `invPi` is not accessible here; consider adding `public meta import Library.Numerics.Float64.Trig.Program`
-/
#guard_msgs in
verified_compile tables := [sinWith, sin]

end Verified.ReflectionChecks
