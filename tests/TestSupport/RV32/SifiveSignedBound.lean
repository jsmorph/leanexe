module

public import LeanExe.RV32.Proof.Bound
public import TestSupport.RV32.SifiveSigned

@[expose] public section

/-!
The static bound of the signed step `sgSifiveTick`, function 4 of `sgSifiveCompiled.module`, the
step of the image for QEMU's `sifive_e` of `tests/TestSupport/RV32/SifiveSigned.lean`.
`sg_static` is the kernel's evaluation of `staticCost`.
-/

namespace TestSupport.RV32.SifiveSigned

open LeanExe.RV32

/-- The static bound on the instructions of every run of the signed step. -/
theorem sg_static : staticCost sgSifiveCompiled.module 4 = some 1194 := by
  decide +kernel

end TestSupport.RV32.SifiveSigned
