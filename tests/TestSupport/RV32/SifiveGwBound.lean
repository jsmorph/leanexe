module

public import LeanExe.RV32.Proof.Bound
public import TestSupport.RV32.SifiveGw

@[expose] public section

/-!
The static bound of the gateway `gwTickSifive`, function 33 of `gwSifiveCompiled.module`, the step
of the image for QEMU's `sifive_e` of `tests/TestSupport/RV32/SifiveGw.lean`.  `gw_static` is the
kernel's evaluation of `staticCost`, the bound of every window, the window of the gateway's tick
among them.
-/

namespace TestSupport.RV32.SifiveGw

open LeanExe.RV32

/-- The static bound on the instructions of every run of the gateway's step. -/
theorem gw_static : staticCost gwSifiveCompiled.module 33 = some 17332 := by
  decide +kernel

end TestSupport.RV32.SifiveGw
