import Lake

open Lake DSL

/-- Whether Lake elaborated this configuration with `-K fast=true`, which builds this package's
modules without the kernel's checks into `.lake/build-fast` and leaves the dependencies' checked
builds in use.  Lake keeps the options of the last elaboration until `-R` elaborates the file again,
so `make build` passes `-R` (`docs/verified-manual.md#fast-builds`). -/
def fast : Bool := get_config? fast == some "true"

/-- The thread count `-j N` of the `lean` processes that `lake build` starts for this package's
modules, from `-K leanThreads=N`, and Lean's default, the processor count, without it.  The option
stays with the cached configuration until the next `lake -R`.  Lake leaves weak arguments out of a
module's trace, so the option rebuilds nothing. -/
def leanThreads : Array String :=
  match get_config? leanThreads with
  | some n => #["-j", n]
  | none => #[]

package leanexe where
  version := v!"0.1.0"
  buildDir := if fast then ".lake/build-fast" else defaultBuildDir
  leanOptions := if fast then #[⟨`debug.skipKernelTC, true⟩] else #[]
  weakLeanArgs := leanThreads

/-- The revision of Talos that supplies both CodeLib and WasmInterpreterLean. -/
def talosRev : String := "468f66de75d4386ebe08808af2cb6970257ec6f2"

-- CodeLib requires WasmInterpreterLean by the path `../interpreter`.  Lake would record that
-- package in this manifest at `.lake/packages/CodeLib/codelib/../interpreter`, and a workspace
-- that requires leanexe would look for it under `.lake/packages/leanexe`, where it does not exist.
-- Lake resolves leanexe's requirements before CodeLib's, so this requirement takes precedence.
require WasmInterpreterLean from git "https://github.com/jsmorph/talos"
  @ talosRev / "interpreter"
require CodeLib from git "https://github.com/jsmorph/talos"
  @ talosRev / "codelib"

@[default_target] lean_lib LeanExe
@[default_target] lean_lib Examples
lean_lib Library
@[default_target] lean_lib Demos

lean_lib TestSupport where
  srcDir := "tests"

lean_lib Verified

lean_exe «pump-posterior» where
  root := `Demos.Pump.Main

lean_exe «gpt32-lines» where
  root := `Demos.Gpt32.Lines

lean_exe «euler-native» where
  root := `Demos.Euler.Native

target runningSumRead pkg : System.FilePath := do
  let source ← inputTextFile (pkg.dir / "Demos" / "RunningSum" / "read.c")
  buildO (pkg.buildDir / "native" / "running-sum-read.o") source
    #["-I", (← getLeanIncludeDir).toString]
    #["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"] "cc" getLeanTrace

lean_exe «running-sum-native» where
  root := `Demos.RunningSum.Native
  moreLinkObjs := #[`@/runningSumRead]

-- The glue of the native executable of the programs that call C functions (tests/foreign/run.sh).
target foreignGlue pkg : System.FilePath := do
  let source ← inputTextFile (pkg.dir / "tests" / "foreign" / "native_glue.c")
  buildO (pkg.buildDir / "native" / "foreign-glue.o") source
    #["-I", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "hosts" / "foreign").toString]
    #["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"] "cc" getLeanTrace

-- The native executable of the programs that call C functions (tests/foreign/run.sh); not a
-- default target.
lean_exe «foreign-native» where
  srcDir := "tests"
  root := `TestSupport.Foreign.Native
  moreLinkObjs := #[`@/foreignGlue]
  moreLinkArgs := #["-ldl"]

lean_exe «running-sumfp-native» where
  root := `Demos.RunningSumFp.Native
  moreLinkObjs := #[`@/runningSumRead]

-- The co-simulation of the AArch64 model (tests/baremetal/a64-cosim.sh); not a default target.
lean_exe «a64-cosim» where
  srcDir := "tests"
  root := `TestSupport.A64.CosimMain

-- The test of the floating-point forms' meanings (tests/baremetal/a64-fpvectors.sh); not a default
-- target.
lean_exe «a64-fpvectors» where
  srcDir := "tests"
  root := `TestSupport.A64.FpVectorsMain

-- The exhaustive test of the single-precision forms (tests/baremetal/a64-fpexhaust.sh); not a
-- default target.
lean_exe «a64-fpexhaust» where
  srcDir := "tests"
  root := `TestSupport.A64.FpExhaustMain

-- The comparison of the Cortex-M7 encoder with the GNU assembler (make m7-encode)
-- and the co-simulation of the Cortex-M7 model (tests/baremetal/m7-cosim.sh); not default
-- targets.
lean_exe «m7-encode» where
  srcDir := "tests"
  root := `TestSupport.M7.EncodeMain

lean_exe «m7-cosim» where
  srcDir := "tests"
  root := `TestSupport.M7.CosimMain

-- The comparison of the RV32IM encoder with the GNU assembler (make rv32-encode), the
-- co-simulation of the RV32IM model (tests/baremetal/rv32-cosim.sh), and the test of the RV32IM
-- generator's code (tests/baremetal/rv32-gen.sh); not default targets.
lean_exe «rv32-encode» where
  srcDir := "tests"
  root := `TestSupport.RV32.EncodeMain

lean_exe «rv32-cosim» where
  srcDir := "tests"
  root := `TestSupport.RV32.CosimMain

lean_exe «rv32-gen» where
  srcDir := "tests"
  root := `TestSupport.RV32.GenCheckMain

-- The run of the RV32IM back end's generated echo in the model (make rv32-windows); not a default
-- target.
lean_exe «rv32-windows» where
  srcDir := "tests"
  root := `TestSupport.RV32.WindowsMain

-- The window counts of the Cortex-M7 back end's generated programs in the model; not a default
-- target.
lean_exe «m7-windows» where
  srcDir := "tests"
  root := `TestSupport.M7.WindowsMain

-- The comparison of the AArch64 encoder with the GNU assembler (make a64-encode);
-- not a default target.
lean_exe «a64-encode» where
  srcDir := "tests"
  root := `TestSupport.A64.EncodeMain

-- The arm64 Images of the AArch64 back end's bare-metal programs (tests/baremetal/a64-images.sh);
-- not a default target.
lean_exe «a64-programs» where
  srcDir := "tests"
  root := `TestSupport.A64.ProgramsMain

-- The arm64 Image of the AArch64 back end that reads its arguments from the UART
-- (tests/baremetal/a64-uart.sh); not a default target.
lean_exe «a64-uart» where
  srcDir := "tests"
  root := `TestSupport.A64.UartMain

-- The Linux executables of the AArch64 back end (tests/linux/a64-elf.sh); not a default target.
lean_exe «a64-elf» where
  srcDir := "tests"
  root := `TestSupport.A64.ElfMain

-- The Linux executables of WASI commands of the AArch64 back end (tests/linux/a64-wasi.sh); not a
-- default target.
lean_exe «a64-wasi» where
  srcDir := "tests"
  root := `TestSupport.A64.WasiElfMain

-- The arm64 Image of the Oakland tabulator that reads a canonical file from the UART
-- (tests/baremetal/a64-rcv.sh); not a default target.
lean_exe «a64-rcv» where
  srcDir := "tests"
  root := `TestSupport.A64.RcvMain

-- The checks of the hashing transcriptions and programs on their vectors
-- (tests/TestSupport/Hashing); not default targets.
lean_exe «sha3-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.Sha3Vectors

lean_exe «crc-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.CrcVectors

lean_exe «siphash-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.SipHashVectors

lean_exe «xxhash64-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.XxHash64Vectors

lean_exe «sha2-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.Sha2Vectors

lean_exe «hmac-vectors» where
  srcDir := "tests"
  root := `TestSupport.Hashing.HmacVectors

lean_exe «regex-python-cases» where
  srcDir := "tests"
  root := `TestSupport.Regex.PythonCases

-- The programs of make bignum that evaluate the bignum functions and their specifications on the
-- cases of tests/bignum/*check.mjs; not default targets.
lean_exe «bignum-lines» where
  srcDir := "tests"
  root := `TestSupport.Bignum.Lines

lean_exe «bignum-second-lines» where
  srcDir := "tests"
  root := `TestSupport.Bignum.SecondLines

lean_exe «bignum-third-lines» where
  srcDir := "tests"
  root := `TestSupport.Bignum.ThirdLines

-- The case generators that make case-lines runs; not default targets.
lean_exe «verified-cases» where
  root := `Verified.Examples.Cases

lean_exe «verified-cases-arraytrees» where
  root := `Verified.Examples.ArrayTreesCasesMain

lean_exe «verified-cases-buffertrees» where
  root := `Verified.Examples.BufferTreesCasesMain

lean_exe «verified-cases-energy» where
  srcDir := "tests"
  root := `TestSupport.Energy.CasesMain

lean_exe «verified-cases-rcv» where
  srcDir := "tests"
  root := `TestSupport.Rcv.CasesMain

lean_exe «rcv-bound» where
  srcDir := "tests"
  root := `TestSupport.Rcv.BoundMain

lean_exe «rcv-maine-bound» where
  srcDir := "tests"
  root := `TestSupport.Rcv.MaineBoundMain

lean_exe «verified-cases-conjunction» where
  srcDir := "tests"
  root := `TestSupport.Conjunction.CasesMain

lean_exe «verified-cases-accuracy» where
  srcDir := "tests"
  root := `TestSupport.Conjunction.AccuracyCasesMain

lean_exe «verified-cases-adaptive» where
  srcDir := "tests"
  root := `TestSupport.Conjunction.AdaptiveCasesMain

lean_exe «verified-cases-passivesafety» where
  srcDir := "tests"
  root := `TestSupport.PassiveSafety.CasesMain

lean_exe «verified-cases-attitude» where
  srcDir := "tests"
  root := `TestSupport.Attitude.CasesMain

lean_exe «verified-cases-elementary» where
  srcDir := "tests"
  root := `TestSupport.Elementary.CasesMain

lean_exe «verified-cases-qmethod» where
  srcDir := "tests"
  root := `TestSupport.Attitude.QCasesMain

lean_exe «verified-cases-screening» where
  srcDir := "tests"
  root := `TestSupport.Screening.CasesMain

lean_exe «verified-cases-chisquare» where
  srcDir := "tests"
  root := `TestSupport.Gate.ChiSquareCasesMain

lean_exe «verified-cases-gate» where
  srcDir := "tests"
  root := `TestSupport.Gate.GateCasesMain

lean_exe «verified-cases-float64» where
  srcDir := "tests"
  root := `TestSupport.Numerics.Float64CasesMain

lean_exe «verified-cases-assignment» where
  srcDir := "tests"
  root := `TestSupport.Gate.AssignmentCasesMain

lean_exe «verified-cases-events» where
  srcDir := "tests"
  root := `TestSupport.Events.CasesMain

lean_exe «verified-cases-frames» where
  srcDir := "tests"
  root := `TestSupport.Frames.CasesMain

lean_exe «verified-cases-avoidance» where
  srcDir := "tests"
  root := `TestSupport.Avoidance.CasesMain

lean_exe «verified-cases-geolocation» where
  srcDir := "tests"
  root := `TestSupport.Geolocation.CasesMain

lean_exe «verified-cases-sgp4» where
  srcDir := "tests"
  root := `TestSupport.Sgp4.CasesMain

lean_exe «verified-cases-sgp4box» where
  srcDir := "tests"
  root := `TestSupport.Sgp4.BoxCasesMain

lean_exe «verified-cases-sgp4omm» where
  srcDir := "tests"
  root := `TestSupport.Sgp4.OmmCasesMain

lean_exe «verified-cases-orbit» where
  srcDir := "tests"
  root := `TestSupport.Orbit.CasesMain

lean_exe «verified-cases-bignum» where
  srcDir := "tests"
  root := `TestSupport.Bignum.CasesMain

lean_exe «verified-cases-bignum2» where
  srcDir := "tests"
  root := `TestSupport.Bignum.SecondCasesMain

lean_exe «verified-cases-bignum3» where
  srcDir := "tests"
  root := `TestSupport.Bignum.ThirdCasesMain

lean_exe «verified-cases-polynomial» where
  srcDir := "tests"
  root := `TestSupport.Polynomial.CasesMain

lean_exe «verified-cases-bignum-calc» where
  srcDir := "tests"
  root := `TestSupport.BignumCalc.CasesMain

lean_exe «verified-cases-errorfree» where
  srcDir := "tests"
  root := `TestSupport.ErrorFree.CasesMain

-- The native comparison of the order book's program with its specification
-- (tests/orderbook/run.sh); not a default target.
lean_exe «orderbook-compare» where
  srcDir := "tests"
  root := `TestSupport.OrderBook.Compare

-- The order book's process on stdin and stdout, and its scripted-host tests
-- (tests/orderbook/process.sh); not default targets.
lean_exe «orderbook-native» where
  root := `Demos.OrderBook.ProcessNative
  moreLinkObjs := #[`@/runningSumRead]

lean_exe «orderbook-process» where
  srcDir := "tests"
  root := `TestSupport.OrderBook.Process

-- The ranked-choice specification on canonical ballot files (Demos/Rcv/Native.lean); not a
-- default target.
lean_exe «rcv-spec» where
  root := `Demos.Rcv.Native

-- The ranked-choice reader, printer, and export on canonical ballot files
-- (Demos/Rcv/TabulateNative.lean); not a default target.
lean_exe «rcv-tabulate» where
  root := `Demos.Rcv.TabulateNative

-- The tabulator's WASI process on stdin and stdout (Demos/Rcv/ProcessNative.lean); not a default
-- target.
lean_exe «rcv-process» where
  root := `Demos.Rcv.ProcessNative
  moreLinkObjs := #[`@/runningSumRead]

lean_exe «rcv-rounds» where
  root := `Demos.Rcv.RoundsNative

lean_exe «rcv-stability» where
  root := `Demos.Rcv.StabilityNative

lean_exe «rcv-properties» where
  root := `Demos.Rcv.PropertiesNative

-- The Maine specification on canonical ballot files and the native tests of its theorems'
-- statements (Demos/Rcv/Maine/Native.lean); not a default target.
lean_exe «rcv-maine» where
  root := `Demos.Rcv.Maine.Native

-- The native tests of the statements of the Maine count's T12 to T15
-- (Demos/Rcv/Maine/PropertiesNative.lean); not a default target.
lean_exe «rcv-maine-properties» where
  root := `Demos.Rcv.Maine.PropertiesNative

-- The Maine module's WASI process on stdin and stdout (Demos/Rcv/Maine/ProcessNative.lean); not a
-- default target.
lean_exe «rcv-maine-process» where
  root := `Demos.Rcv.Maine.ProcessNative
  moreLinkObjs := #[`@/runningSumRead]

-- The differential test of the Lean copy of Clight against CompCert's reference interpreter
-- (tests/native/clight.sh); not a default target.
lean_exe «clight-diff» where
  srcDir := "tests"
  root := `TestSupport.Native.ClightDiff

-- The replay of the BMS bridge's logs against the specification (Demos/Bms/Host.md); not a
-- default target.
lean_exe «bms-replay» where
  srcDir := "tests"
  root := `TestSupport.Bms.Replay

-- The C text, host programs, and Talos's results for the translator's end-to-end test
-- (tests/native/run.sh); not a default target.
lean_exe «native-emit» where
  srcDir := "tests"
  root := `TestSupport.Native.Emit

-- The bare-metal programs, their C text with `main`, and their expected output
-- (tests/baremetal/programs.sh); not a default target.
lean_exe «native-bare» where
  srcDir := "tests"
  root := `TestSupport.Bare.Emit
  supportInterpreter := true

-- The translation of the tests/verified corpus to C (tests/native/verified.sh); not a default
-- target.
lean_exe «native-verified» where
  srcDir := "tests"
  root := `TestSupport.Native.Verified
  supportInterpreter := true

-- The module cases that tests/native/verified.sh runs natively, compiled as the case generators
-- of make case-lines are; not a default target.
lean_exe «native-module-cases» where
  srcDir := "tests"
  root := `TestSupport.Native.ModuleCases
