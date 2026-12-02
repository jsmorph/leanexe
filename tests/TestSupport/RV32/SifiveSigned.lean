module

public import TestSupport.RV32.Sifive
public import TestSupport.M7.Signed

@[expose] public section

/-!
The signed step of `tests/TestSupport/M7/Signed.lean` for UART0 of QEMU's `sifive_e`, with the
register map of `sifiveTick` of `tests/TestSupport/RV32/Sifive.lean`, and its image.  `sgSifiveTick`
is function 4 of `sgSifiveCompiled.module`.
-/

namespace TestSupport.RV32.SifiveSigned

open LeanExe.RV32 LeanExe.Native TestSupport.M7.Signed TestSupport.RV32.Sifive

/-- The signed step for UART0 of `sifive_e`. -/
def sgSifiveTick (s : SgState) (v : UInt64) : SgState × UInt64 := sgPhases 1 0 5 2 1 1 s v

verified_compile (pages := 1) (cap := 1) sgSifiveCompiled := [readReq, writeReq, sgSifiveTick]

/-- The signed step's instructions from `sgInit`. -/
def program : GenM (List Instr) :=
  bootProgram boot sgSifiveCompiled.module 4 (sgWords sgInit) stackLimit devBase 0 0

/-- The bytes of the signed step's image. -/
def image : GenM (List UInt8) := do return imageBytes (← program)

/-- The address of the loop's head. -/
def head : UInt32 := boot.loopHead sgSifiveCompiled.module 4 (sgWords sgInit)

end TestSupport.RV32.SifiveSigned
