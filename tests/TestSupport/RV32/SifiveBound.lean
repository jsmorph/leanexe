module

public import LeanExe.RV32.Proof.Bound
public import TestSupport.RV32.Sifive

@[expose] public section

/-!
The static bound of the echo `sifiveTick`, function 5 of `sifiveCompiled.module`, the step of the
image for QEMU's `sifive_e` of `tests/TestSupport/RV32/Sifive.lean`.  `echo_static` is the kernel's
evaluation of `staticCost`, which `costRun_le_staticCost` turns into a bound on the cost of every
run of the step and `step_call_static` into a bound on the steps of its call.
-/

namespace TestSupport.RV32.Sifive

open LeanExe.RV32

/-- The static bound on the instructions of every run of the echo's step. -/
theorem echo_static : staticCost sifiveCompiled.module 5 = some 1231 := by
  decide +kernel

end TestSupport.RV32.Sifive
