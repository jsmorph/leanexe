module

public import TestSupport.RV32.Sifive
public import Demos.Bms.Compiled

@[expose] public section

/-!
The BMS step of `Demos/Bms/Program.lean` for UART0 of QEMU's `sifive_e`, with the register map of
`sifiveTick` of `tests/TestSupport/RV32/Sifive.lean`, and its image.  `bmsTickSifive` is function 56
of `bmsSifiveCompiled.module`.
-/

namespace TestSupport.RV32.SifiveBms

open LeanExe.RV32 LeanExe.Native LeanExe.Requests Demos.Bms.Program TestSupport.RV32.Sifive
open Library.Hashing.Crc.Bitwise (crc32Reg crc32Word)

/-- The BMS step for UART0 of `sifive_e`. -/
def bmsTickSifive (f : BmsFrame) (v : UInt64) : BmsFrame × UInt64 := bmsPhases 1 0 5 2 1 1 f v

set_option maxRecDepth 100000 in
verified_compile (pages := 1) (cap := 1) bmsSifiveCompiled := [readReq, writeReq, zero40, push40,
  unshift40, first40, last40, decByte, decPos, dec8, decAll, decodeWords, encByte, encPos, enc8,
  encAll, encStart, encFinish, crc32Reg, crc32Word, decodeRec, recCrc, bias16, bias32, bitW,
  cellOutW, tempOutW, sensorW, overVW, underVW, overTW, underTW, chgOverW, disOverW, chgOutW,
  chgTempW, sumW, auxW, contentW, permitOf, failW, goodW, acceptW, startW, pcCondW, rule4W,
  rule5W, nextW, ageW, updW, answerSrc, segKind, bmsDelim, bmsPoll, bmsTickSifive]

/-- The BMS step's instructions from `bmsInit`. -/
def program : GenM (List Instr) :=
  bootProgram boot bmsSifiveCompiled.module 56 (bmsWords bmsInit) stackLimit devBase 0 0

/-- The bytes of the BMS step's image. -/
def image : GenM (List UInt8) := do return imageBytes (← program)

/-- The address of the loop's head. -/
def head : UInt32 := boot.loopHead bmsSifiveCompiled.module 56 (bmsWords bmsInit)

end TestSupport.RV32.SifiveBms
