module

public import LeanExe.RV32.Proof.Reset
public import TestSupport.RV32.Windows
public import TestSupport.RV32.SifiveBound
public import TestSupport.RV32.SifiveSignedBound
public import TestSupport.RV32.SifiveDelimBound
public import TestSupport.RV32.SifiveGwBound
public import TestSupport.RV32.SifiveBmsBound
public import TestSupport.M7.Windows

@[expose] public section

/-!
The runs in the model of the images for QEMU's `sifive_e` of `tests/TestSupport/RV32/Sifive.lean`
and the modules beside it, with the bounds of their windows.  Each run places the image as
`bootProgram` does for QEMU, at the XIP flash with SP at the DTIM's top, UART0's initialization,
the DTIM as Normal memory, and UART0's window as devices, and its far end plays UART0's registers
with the register map of `sifiveTick`.  The inputs are those of the runs of `rv32-windows echo` and
`rv32-windows gateway` for the echo, the signed step, and the gateway, and those of the Cortex-M7's
runs of `tests/TestSupport/M7/Windows.lean` for the echo of records and the BMS step, whose
expected outputs that module also gives.

A window's bound is what `WindowBound` of `LeanExe/RV32/Proof/Main.lean` charges, 14 instructions
of `main` and the reset routine's `resetLen`, 1 for a step without an area, and the step's bound:
`pathCost` with the table of tests on the path of the window's kind for the kinds that the
theorems of `SifiveDelimBound.lean` and `SifiveBmsBound.lean` bound, and `staticCost` for the
others.  The run computes each bound from the same definitions that those theorems and the
theorems of `SifiveBound.lean`, `SifiveSignedBound.lean`, and `SifiveGwBound.lean` evaluate.
-/

namespace TestSupport.RV32.Windows

open LeanExe.RV32 Wasm

/-- UART0 of `sifive_e` as `sifiveTick` names it: RXFIFO at index 1, TXFIFO at 0, and IP at 5, with
bit 1 set while a byte waits and bit 0 set while the transmitter has room. -/
def sifive : Port := ⟨1, 0, 5, 2, 1, 1⟩

/-- The same UART as the Cortex-M7's runs name it. -/
def sifiveM7 : TestSupport.M7.Windows.Port := ⟨1, 0, 5, 2, 1, 1⟩

/-- The layout of the images for `sifive_e`. -/
def sifiveLayout : Layout :=
  { boot := Sifive.boot, platform := Sifive.platform, limit := Sifive.stackLimit,
    top := Sifive.stackTop, dev := Sifive.devBase }

/-- The bound of a window of the kind `kind` of the step `k` of `m`, without an area: 14
instructions of `main`, the reset routine's, and `pathCost` with the table of tests that `tests`
gives the kind, or `staticCost` without one. -/
def windowBound (m : Module) (k : Nat) (tests : String → Option (List (Program × Bool)))
    (kind : String) : Option Nat :=
  ((tests kind).elim (staticCost m k) (pathCost m k)).map (14 + resetLen m k 0 + ·)

/-- The echo `sifiveTick` on the 256 byte values and 44 more. -/
def echoSifive : Prog :=
  { echoProg with
    name := "echo-sifive", module := Sifive.sifiveCompiled.module, k := 5,
    tick := Sifive.sifiveTick, port := sifive, kind := echoKind sifive, layout := sifiveLayout,
    bound := windowBound Sifive.sifiveCompiled.module 5 fun _ => none }

/-- The signed step `sgSifiveTick` on the input of the echo. -/
def signedSifive : Prog :=
  let input := echoProg.input
  { name := "signed-sifive", module := SifiveSigned.sgSifiveCompiled.module, k := 4,
    G := TestSupport.M7.Signed.SgState, s0 := TestSupport.M7.Signed.sgInit,
    words := TestSupport.M7.Signed.sgWords, tick := SifiveSigned.sgSifiveTick, port := sifive,
    kind := fun s v => echoKind sifive s.phase v, inRec := 1, outRec := 1, input,
    outBytes := input.size, expected := some (TestSupport.M7.Windows.sgReplies input),
    layout := sifiveLayout,
    bound := windowBound SifiveSigned.sgSifiveCompiled.module 4 fun _ => none }

open TestSupport.RV32.SifiveDelim in
/-- The tests on the path of each kind of window of the echo of records but the window that
decodes a segment. -/
def dlTests : String → Option (List (Program × Bool))
  | "rxne" | "idle" => some dlRxTests
  | "byte" => some dlByteTests
  | "empty" => some dlEmptyTests
  | "tx" | "txwait" => some dlTxTests
  | "sent" => some dlSentTests
  | _ => none

/-- The echo of records `dlSifiveTick` on the Cortex-M7's input of records. -/
def delimSifive : Prog :=
  let input := TestSupport.M7.Windows.dlInput
  let expected :=
    (LeanExe.Requests.delimAnswers TestSupport.M7.Delim.echoMach 36 0 input.toList).toArray
  { name := "delim-sifive", module := SifiveDelim.dlSifiveCompiled.module, k := 22,
    G := TestSupport.M7.Delim.DlFrame, s0 := TestSupport.M7.Delim.dlInit,
    words := TestSupport.M7.Delim.dlWords, tick := SifiveDelim.dlSifiveTick, port := sifive,
    kind := TestSupport.M7.Windows.dlKind sifiveM7, inRec := 1, outRec := 1, input,
    outBytes := expected.size, expected := some expected, layout := sifiveLayout,
    bound := windowBound SifiveDelim.dlSifiveCompiled.module 22 dlTests }

/-- The gateway `gwTickSifive` on the six input records of `gwProg`. -/
def gatewaySifive : Prog :=
  { gwProg 6 with
    name := "gateway-sifive", module := SifiveGw.gwSifiveCompiled.module, k := 33,
    tick := SifiveGw.gwTickSifive, port := sifive, kind := gwKind sifive, layout := sifiveLayout,
    bound := windowBound SifiveGw.gwSifiveCompiled.module 33 fun _ => none }

/-- The BMS step `bmsTickSifive` on the Cortex-M7's input of scan records, with the dispatch's
table for every window but the window of a delimiter after a nonempty segment. -/
def bmsSifive : Prog :=
  let input := TestSupport.M7.Windows.bmsInput
  let expected := (LeanExe.Requests.delimAnswers Demos.Bms.Spec.machine
    Demos.Bms.Spec.maxSegment Demos.Bms.Spec.init input.toList).toArray
  { name := "bms-sifive", module := SifiveBms.bmsSifiveCompiled.module, k := 56,
    G := Demos.Bms.Program.BmsFrame, s0 := Demos.Bms.Program.bmsInit,
    words := Demos.Bms.Program.bmsWords, tick := SifiveBms.bmsTickSifive, port := sifive,
    kind := TestSupport.M7.Windows.bmsKind sifiveM7, inRec := 1, outRec := 1, input,
    outBytes := expected.size, expected := some expected, layout := sifiveLayout,
    bound := windowBound SifiveBms.bmsSifiveCompiled.module 56 fun kind =>
      if kind = "answer" then none else some SifiveBms.bmsPollTests }

/-- The runs of the images for `sifive_e` with the bounds of their windows. -/
def sifivePrograms : List Prog := [echoSifive, signedSifive, delimSifive, gatewaySifive, bmsSifive]

end TestSupport.RV32.Windows
