module

public import TestSupport.RV32.Sifive
public import TestSupport.M7.Delim

@[expose] public section

/-!
The echo of records of `tests/TestSupport/M7/Delim.lean` for UART0 of QEMU's `sifive_e`, with the
register map of `sifiveTick` of `tests/TestSupport/RV32/Sifive.lean`, and its image.
`dlSifiveTick` is function 22 of `dlSifiveCompiled.module`.
-/

namespace TestSupport.RV32.SifiveDelim

open LeanExe.RV32 LeanExe.Native LeanExe.Requests TestSupport.M7.Delim TestSupport.RV32.Sifive

/-- The echo of records for UART0 of `sifive_e`. -/
def dlSifiveTick (f : DlFrame) (v : UInt64) : DlFrame × UInt64 := dlPhases 1 0 5 2 1 1 f v

set_option maxRecDepth 100000 in
verified_compile (pages := 1) (cap := 1) dlSifiveCompiled := [readReq, writeReq, zero40, push40,
  unshift40, first40, last40, decByte, decPos, dec8, decAll, decodeWords, encByte, encPos, enc8,
  encAll, encStart, encFinish, dlValid, dlAnswer, dlSifiveTick]

/-- The echo of records' instructions from `dlInit`. -/
def program : GenM (List Instr) :=
  bootProgram boot dlSifiveCompiled.module 22 (dlWords dlInit) stackLimit devBase 0 0

/-- The bytes of the echo of records' image. -/
def image : GenM (List UInt8) := do return imageBytes (← program)

/-- The address of the loop's head. -/
def head : UInt32 := boot.loopHead dlSifiveCompiled.module 22 (dlWords dlInit)

end TestSupport.RV32.SifiveDelim
