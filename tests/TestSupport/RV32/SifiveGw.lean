module

public import TestSupport.RV32.Sifive
public import Demos.Energy.Loop

@[expose] public section

/-!
The gateway of `Demos/Energy/Loop.lean` for UART0 of QEMU's `sifive_e`, with the register map of
`sifiveTick` of `tests/TestSupport/RV32/Sifive.lean`, and its image.  `gwTickSifive` is function 33
of `gwSifiveCompiled.module`.  The gateway's frames take more than 2 KiB, so its program has the
bias 2,048.
-/

namespace TestSupport.RV32.SifiveGw

open LeanExe.RV32 LeanExe.Native Demos.Energy TestSupport.RV32.Sifive

/-- The gateway for UART0 of `sifive_e`. -/
def gwTickSifive (f : GwFrame) (v : UInt64) : GwFrame × UInt64 := gwTickWith 1 0 5 2 1 1 f v

verified_compile (pages := 1) (cap := 1) gwSifiveCompiled := [readReq, writeReq, rangeOkF,
  orderOkF, limitOkF, inForceLowF, inForceHighF, lowBF, highBF, lowDrainF, highGainF, exportOkF,
  floorOkF, importOkF, ceilingOkF, reject, authorizeFlat, statusWord, fallbackAt, expire,
  readBackOk, powerIn, leavesWindow, faulty, tickClock, snapOf, gatewayWith, siteProf, gateway,
  shiftIn, gwTickWith, gwTickSifive]

/-- The gateway's instructions from `gwInit`. -/
def program : GenM (List Instr) :=
  bootProgram boot gwSifiveCompiled.module 33 (gwWords gwInit) stackLimit devBase 0 0

/-- The bytes of the gateway's image. -/
def image : GenM (List UInt8) := do return imageBytes (← program)

/-- The address of the loop's head. -/
def head : UInt32 := boot.loopHead gwSifiveCompiled.module 33 (gwWords gwInit)

end TestSupport.RV32.SifiveGw
