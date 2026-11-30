# Builds and tests the repository on the machine where it runs.
#   make build   builds the libraries, the executables, and the modules that the tests import
#   make check   builds, then runs every test
#   make NAME    runs the test NAME on the built tree
# Needs Lean through elan.  The comment above a test names what else it needs.
SHELL := bash
.SHELLFLAGS := -eu -o pipefail -c
LEAN := lake env lean -j1
BIN := .lake/build/bin
COMPCERT := $(or $(CCOMP),ccomp) $(if $(CCOMP_STDLIB),-stdlib $(CCOMP_STDLIB))
$(shell mkdir -p build/verified build/wasi build/slew build/running-sum build/running-sumfp build/conjunction build/rcv/native \
  build/rcv/maine/native)

# The lines that native Lean writes for the reads and insertions past the end of an array that the
# case programs make on purpose.
PANICS := -e 'Error: index out of bounds' -e 'backtrace:' -e '.*\[0x[0-9a-f]*\]' \
  -e 'PANIC at Array.insertIdx! Init.Data.Array.Basic:[0-9]*:[0-9]*: invalid index'

ISLA := $(basename $(notdir $(wildcard tests/TestSupport/A64/Isla/*.lean)))
M7ISLA := $(basename $(notdir $(wildcard tests/TestSupport/M7/Isla/*.lean)))

# Every declaration that the libraries reach, and that the modules below reach, which the libraries'
# roots do not import, uses only propext, Classical.choice, and Quot.sound.
AXIOM_MODULES := Demos.Attitude.Verified Demos.Attitude.QCall Demos.Avoidance.Soundness \
  Demos.Avoidance.Call Demos.Conjunction.Verified Demos.Conjunction.AccuracyCall \
  Demos.Conjunction.AdaptiveCall Demos.Energy.GatewayRun Demos.Events.Soundness Demos.Events.Call \
  Demos.Frames.Call Demos.Gate.Call Demos.Gate.GateCall Demos.Gate.AssignmentCall \
  Demos.Geolocation.Call Demos.Orbit.GibbsVerified Demos.Orbit.LambertVerified \
  Demos.PassiveSafety.Call Demos.Screening.Call Demos.Sgp4.Verified Demos.Sgp4.BoxVerified \
  Demos.Sgp4.BoxMaster Demos.Sgp4.OmmVerified Demos.Sgp4.OmmMaster Verified.Examples.WasiSysNested \
  Verified.Examples.WasiSysPrestat Verified.Examples.WasiSysRecords Verified.Examples.WasiSysInputs
axioms:
	$(LEAN) --run tests/verified/AllAxioms.lean $(AXIOM_MODULES)

# The registered modules of tests/verified/modules.txt, written as WebAssembly by tools/Emit.lean,
# which checks that the bytes decode to the module, and validated by wasm-tools.
VERIFIED := $(shell cut -d: -f3 tests/verified/modules.txt)
emit: $(VERIFIED:%=emit-%)
$(VERIFIED:%=emit-%): emit-%:
	$(LEAN) --run tools/Emit.lean $$(awk -F: '$$3 == "$*" { print $$1, $$2 }' tests/verified/modules.txt) build/verified/$*.wasm
	wasm-tools validate build/verified/$*.wasm

# The file theorems of tests/verified/numerics.txt: each file module proves that the written file
# holds its module's bytes, with only the three standard axioms.
FILES := $(shell cut -d: -f1 tests/verified/numerics.txt)
file-theorems: $(FILES:%=file-%)
$(FILES:%=file-%): file-%: emit-%
	tests/axioms.sh $$(awk -F: '$$1 == "$*" { print $$3 }' tests/verified/numerics.txt)

# The case lines of the registered modules, build/verified/cases.txt, from the case programs, whose
# native Lean may write only the lines of PANICS, with each line NAME|EXPORT|TARGET|TARGET_EXPORT
# of tests/verified/library-cases.txt adding the cases of EXPORT of NAME for TARGET_EXPORT of
# TARGET; and the module cases of euler and of shapes, build/module-cases.txt.
CASES := verified-cases verified-cases-arraytrees verified-cases-buffertrees verified-cases-sgp4box \
  verified-cases-sgp4omm verified-cases-attitude verified-cases-qmethod verified-cases-screening \
  verified-cases-chisquare verified-cases-gate verified-cases-assignment verified-cases-events \
  verified-cases-avoidance verified-cases-passivesafety verified-cases-orbit verified-cases-frames \
  verified-cases-geolocation verified-cases-bignum verified-cases-bignum2 verified-cases-bignum3 \
  verified-cases-bignum-calc
case-lines:
	for e in $(CASES); do $(BIN)/$$e; done 2>build/verified/cases.err | \
	  awk -F'|' 'NR == FNR { k[NR] = $$1 FS $$2; v[NR] = $$3 FS $$4; next } { print; for (i in k) if (k[i] == $$1 FS $$2) { s = $$0; sub(/^[^|]*[|][^|]*/, v[i], s); print s } }' \
	  tests/verified/library-cases.txt - >build/verified/cases.txt
	! grep -v -x $(PANICS) build/verified/cases.err
module-case-lines:
	$(LEAN) --run tests/TestSupport/Native/ModuleCases.lean >build/module-cases.txt 2>build/module-cases.err
	! grep -v -x $(PANICS) build/module-cases.err

# The cases of the registered modules in Wasmtime against native Lean, every module but those of
# tests/verified/no-cases.txt with cases; cases-NAME runs those of one module.  Need uv and the
# Wasmtime host.
cases: emit case-lines
	uv run tests/verified/cases.py --complete <build/verified/cases.txt
$(VERIFIED:%=cases-%): cases-%: emit-% case-lines
	awk -F'|' '$$1 == "$*"' build/verified/cases.txt | uv run tests/verified/cases.py

# The numerical functions' accuracy, and the limb arithmetic of the string conversions, in native
# Lean against references computed with Lean's integers.
ACCURACY := $(basename $(notdir $(wildcard tests/TestSupport/Numerics/*Accuracy.lean)))
accuracy: $(ACCURACY:%=accuracy-%) uscale
$(ACCURACY:%=accuracy-%): accuracy-%:
	$(LEAN) --run tests/TestSupport/Numerics/$*.lean
uscale:
	$(LEAN) --run Library/Numerics/Arithmetic/Uscale/UscaleCheck.lean

# Compiler checks outside the libraries: the typed trees' theorems and their well-formedness, tree
# fields under if, the order of array and buffer trees, and the checks before reflection.
verified-checks:
	$(LEAN) tests/verified/TypedTreesAxioms.lean
	$(LEAN) tests/verified/TreeFieldConditions.lean
	$(LEAN) tests/verified/ArrayTreesOrder.lean
	$(LEAN) tests/verified/BufferTreesOrder.lean
	$(LEAN) tests/verified/ReflectionChecks.lean

# The drone module against the reference implementation's results.  Needs the Wasmtime host.
drone: emit-drone
	cut -d'|' -f2- tests/drone/cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/drone.wasm
	sed 's/^\([^|]*\)/compute|array-u64|array-u64:\1/' tests/drone/corpus.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/drone.wasm

# The GPT module on the cases of tests/gpt/Cases.lean, and its sessions.  Needs the Wasmtime host.
gpt: emit-gpt
	$(LEAN) --run tests/gpt/Cases.lean 2>build/gpt.err | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/gpt.wasm
	! grep -v -x $(PANICS) build/gpt.err
	tests/gpt/sessions.sh

# The Euler module and the sums module on the module cases.  Needs the Wasmtime host.
module-cases: emit-euler emit-sums module-case-lines
	sed -n 's/^euler|//p' build/module-cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/euler.wasm
	sed -n 's/^shapes|//p' build/module-cases.txt | \
	  tests/verified/calls.sh build/tools/leanexe-wasmtime-host call build/verified/sums.wasm

# Calls of the insert module in one session, in chunks, and one by one must agree.  Needs uv and
# the Wasmtime host.
chunks: emit-insert
	uv run tests/modules/chunks.py

# The line rating module against its Python mirror, the mirror against the console's tables, the
# demo's figure, and the console's tests.  Needs uv, Node, and the Wasmtime host.
linerating: emit-linerating
	uv run tests/linerating/linerating.py cases --random 500
	uv run tests/linerating/ieee738.py test
	uv run tests/linerating/figure.py build/linerating.svg
	cmp build/linerating.svg Demos/LineRating/rating.svg
	node --test tests/linerating/console/*.test.mjs

# SGP4 and its enclosing form in native Lean against the reference states of
# tests/sgp4/near-earth.out.  Needs uv.
sgp4:
	uv run tests/sgp4/reference.py $(BIN)/verified-cases-sgp4 $(BIN)/verified-cases-sgp4box

# The regular expression specification against Python's re.fullmatch.  Needs uv.
regex:
	$(BIN)/regex-python-cases | uv run tests/regex/python_check.py

# The conjunction program's intervals in native Lean contain the probabilities that mpmath
# computes at 50 digits.  Needs uv.
conjunction:
	$(BIN)/verified-cases-conjunction --bits | uv run tests/conjunction/reference.py /dev/stdin
	$(BIN)/verified-cases-conjunction --message | uv run tests/conjunction/message.py /dev/stdin

# Talos on the WebAssembly testsuite gives the outcomes of the report that Talos commits.  Needs
# wasm-tools at the version of .wasm-tools-version and the submodule vendor/testsuite of
# WasmInterpreterLean.
talos:
	cd .lake/packages/WasmInterpreterLean && \
	  interpreter/.lake/build/bin/testsuite --report | diff testsuite_report.txt -

# Modules run in Talos against the scripted WASI host.
script-host:
	$(LEAN) --run tests/wasi/ScriptHost.lean

# The slew module's edgeOk on 100,000 edges in one Wasmtime session against native Lean, with every
# block released.  Needs the Wasmtime host.
slew-edges: emit-slew
	$(LEAN) --run tests/TestSupport/Slew/EdgesMain.lean build/slew/script build/slew/expected
	build/tools/leanexe-wasmtime-host session build/verified/slew.wasm <build/slew/script >build/slew/output
	grep -x 'results [01]' build/slew/output | diff build/slew/expected -
	tail -n 1 build/slew/output | awk '$$2 != $$3 { exit 1 }'

# The Isla proofs, a module to a target, elaborated from source because Lake does not track the
# trace files that isla_trace% reads, with only the three standard axioms.
isla: $(ISLA:%=isla-%)
m7-isla: $(M7ISLA:%=m7-isla-%)
$(ISLA:%=isla-%): isla-%:
	tests/axioms.sh tests/TestSupport/A64/Isla/$*.lean
$(M7ISLA:%=m7-isla-%): m7-isla-%:
	tests/axioms.sh tests/TestSupport/M7/Isla/$*.lean

# The running-sum applications: their arithmetic and streams in native Lean, their modules in
# Talos with a scripted host, the native executables and the modules in Wasmtime on the case
# corpora, and replies before the end of the input.  Need wasm-tools, uv, and the Wasmtime host.
running-sum:
	$(LEAN) --run tests/running-sum/Arithmetic.lean
	$(LEAN) --run tests/running-sum/Stream.lean
	$(LEAN) --run tests/running-sum/Talos.lean
	$(LEAN) --run tests/running-sum/Cases.lean build/running-sum
	$(LEAN) --run tools/Emit.lean Demos.RunningSum.Module Demos.RunningSum.module build/running-sum/sum.wasm
	wasm-tools validate build/running-sum/sum.wasm
	printf '1\n2\n' >build/running-sum/write.input
	tests/wasi/streams.sh $(BIN)/running-sum-native build/running-sum/sum.wasm build/running-sum
	uv run tests/running-sum/interactive.py $(BIN)/running-sum-native build/running-sum/sum.wasm 12 7 27
running-sumfp:
	$(LEAN) --run tests/running-sumfp/Numbers.lean
	$(LEAN) --run tests/running-sumfp/Stream.lean
	$(LEAN) --run tests/running-sumfp/Talos.lean
	$(LEAN) --run tests/running-sumfp/Cases.lean build/running-sumfp
	$(LEAN) --run tools/Emit.lean Demos.RunningSumFp.Module Demos.RunningSumFp.module build/running-sumfp/sumfp.wasm
	wasm-tools validate build/running-sumfp/sumfp.wasm
	printf '1\n2\n' >build/running-sumfp/write.input
	tests/wasi/streams.sh $(BIN)/running-sumfp-native build/running-sumfp/sumfp.wasm build/running-sumfp
	uv run tests/running-sum/interactive.py $(BIN)/running-sumfp-native build/running-sumfp/sumfp.wasm 1.2e1 7e0 2.7e1

# The WASI process example writes ABC and exits with status 0.  Needs wasm-tools and the Wasmtime
# host.
wasi-process:
	$(LEAN) --run tools/Emit.lean Verified.Examples.WasiProcess Verified.Examples.WasiProcess.module build/wasi/process.wasm
	wasm-tools validate build/wasi/process.wasm
	build/tools/leanexe-wasmtime-host --stdin-file /dev/null --stdout-file build/wasi/process.out \
	  --control-file build/wasi/process.control run build/wasi/process.wasm
	printf ABC | cmp - build/wasi/process.out
	echo 'wasi-exit 0' | cmp - build/wasi/process.control

# The order book's program against its specification and the Python reference, then its WASI
# process.  Need uv, wasm-tools, and the Wasmtime host.
orderbook:
	tests/orderbook/run.sh
	tests/orderbook/process.sh

# The registered modules translated to C and compiled with CompCert, on the cases of `cases` and
# `module-cases`; native-aligned-verified does the same with the translation that omits the
# alignment test of load64 and store64.  Need uv, CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
native-verified: case-lines module-case-lines
	tests/native/verified.sh build/native/verified <tests/verified/modules.txt
	uv run tests/verified/cases.py --native build/native/verified <build/verified/cases.txt
	sed -n 's/^euler|//p' build/module-cases.txt | \
	  awk -F'|' 'NR == FNR { e[$$0]; next } $$1 in e' build/native/verified/euler.exports - | \
	  tests/verified/calls.sh build/native/verified/euler call
	sed -n 's/^shapes|//p' build/module-cases.txt | \
	  awk -F'|' 'NR == FNR { e[$$0]; next } $$1 in e' build/native/verified/sums.exports - | \
	  tests/verified/calls.sh build/native/verified/sums call
native-aligned-verified: case-lines
	tests/native/verified.sh build/native/aligned-verified --aligned <tests/verified/modules.txt
	uv run tests/verified/cases.py --native build/native/aligned-verified <build/verified/cases.txt

# The aligned build of tests/native/aligned.sh, the translator end to end of tests/native/run.sh,
# and the byte examples in C on the byte cases.  Need CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
native-aligned:
	tests/native/aligned.sh
native-run:
	tests/native/run.sh
native-bytes:
	printf 'Verified.Examples.%s:Verified.Examples.%s.compiled.module:%s\n' Bytes Bytes bytes \
	  BytesSet BytesSet bytesset Literals Literals literals | tests/native/verified.sh build/native/bytes
	tests/wasi/bytecases.sh build/native/bytes/bytes <tests/wasi/bytes.tsv
	tests/wasi/bytecases.sh build/native/bytes/bytesset <tests/wasi/bytes-set.tsv
	tests/wasi/bytecases.sh build/native/bytes/literals <tests/wasi/literals.tsv

# Random C programs: the Lean copy of Clight against CompCert's interpreter, then against the Rocq
# evaluator proved sound for CompCert's semantics.  Need CCOMP for AArch64, coqc, and COMPCERT_TREE,
# a CompCert 3.18 tree with built proofs.
native-clight:
	tests/native/clight.sh 7 300 aarch64
clight-rocq: native-clight
	tests/native/clight-rocq.sh build/native/clight/7 "$$COMPCERT_TREE"

# The bare-metal tests of tests/baremetal for AArch64 under QEMU's virt machine: the startup code,
# the programs with a generated main, the program with input, the controller programs, and the
# Images, and the calculator's program and Image.  ACCEL selects QEMU's accelerator.  Need CCOMP,
# CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 for AArch64, qemu-system-aarch64, nm, dtc, python3,
# Node, and the Wasmtime host.
BAREMETAL := run programs inputs ctl a64-images a64-uart
$(BAREMETAL:%=baremetal-%): baremetal-%:
	tests/baremetal/$*.sh
bignum-calc-bare bignum-calc-image: bignum-calc-%:
	tests/bignum-calc/$*.sh

# The cases of each registered module on bare metal, as tests/baremetal/verified.sh runs them;
# baremetal-verified-NAME runs those of one module.  Need uv besides.
baremetal-verified: $(VERIFIED:%=baremetal-verified-%)
$(VERIFIED:%=baremetal-verified-%): baremetal-verified-%: case-lines module-case-lines
	tests/baremetal/verified.sh $*

# The Cortex-M7 back end's Images on QEMU's mps2-an500 and the kernel's checks of its board Images.
# Need qemu-system-arm and uv.
M7 := echo gateway crc sha signed delim bms
M7BOARD := echo gateway area crc sha sha-ovrdis signed delim bms
m7-qemu: $(M7:%=m7-qemu-%)
m7-board: $(M7BOARD:%=m7-board-%)
$(M7:%=m7-qemu-%): m7-qemu-%:
	tests/baremetal/m7-qemu.sh $*
$(M7BOARD:%=m7-board-%): m7-board-%:
	tests/baremetal/m7-board-check.sh $*

# The WASI layer's checks that elaborate, and the decoder's table profile with only the three
# standard axioms.
wasi-checks:
	$(LEAN) tests/wasi/ReflectionNames.lean
	$(LEAN) tests/wasi/Validity.lean
	$(LEAN) --run tests/wasi/Interpreter.lean
	$(LEAN) tests/wasi/HandleCheck.lean
	$(LEAN) tests/wasi/PollLayout.lean
	$(LEAN) tests/wasi/Code.lean
	$(LEAN) tests/wasi/ExitModel.lean
	$(LEAN) tests/wasi/Bytes.lean
	$(LEAN) tests/wasi/Literals.lean
	tests/axioms.sh tests/decoder/TableProfile.lean

# The byte examples' modules, validated by wasm-tools, in Wasmtime on the byte cases.  Need
# wasm-tools and the Wasmtime host.
wasi-bytes:
	$(LEAN) --run tools/Emit.lean Verified.Examples.Bytes Verified.Examples.Bytes.compiled.module build/wasi/bytes.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.BytesSet Verified.Examples.BytesSet.compiled.module build/wasi/bytes-set.wasm
	$(LEAN) --run tools/Emit.lean Verified.Examples.Literals Verified.Examples.Literals.compiled.module build/wasi/literals.wasm
	wasm-tools validate build/wasi/bytes.wasm
	wasm-tools validate build/wasi/bytes-set.wasm
	wasm-tools validate build/wasi/literals.wasm
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/bytes.wasm <tests/wasi/bytes.tsv
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/bytes-set.wasm <tests/wasi/bytes-set.tsv
	tests/wasi/bytecases.sh build/tools/leanexe-wasmtime-host build/wasi/literals.wasm <tests/wasi/literals.tsv

# The Linux tests of tests/linux, on an AArch64 Linux host: the call layer, the ELF executables, and
# the WASI executables.  Need uv, a C compiler, qemu-aarch64, strace, wasm-tools, and the Wasmtime
# host.
LINUX := sys-run a64-elf a64-wasi a64-wasi-preopen a64-wasi-files
$(LINUX:%=linux-%): linux-%:
	tests/linux/$*.sh
linux-a64-wasi-clocks:
	uv run tests/linux/a64-wasi.py clocks

# The WASI tests of tests/wasi in the Wasmtime host.  Need uv, wasm-tools, and the Wasmtime host.
WASI := sys codegen reflection acceptance readall sys-example
$(WASI:%=wasi-%): wasi-%:
	tests/wasi/$*-run.sh
wasi-host: wasi-bytes
	tests/wasi/host.sh

# The demos' commands: the reviewed specifications against their hashes, the theorems of
# tests/DEMO/Axioms.lean, the modules and their AArch64 Linux executables, and their runs in
# tests/demos.py.  Need uv, wasm-tools, qemu-aarch64, strace, prlimit, and the Wasmtime host.
random-histogram:
	sha256sum --quiet -c Demos/RandomHistogram/spec.sha256
	$(LEAN) tests/random-histogram/Axioms.lean
	mkdir -p build/random-histogram
	$(LEAN) --run tools/Emit.lean Demos.RandomHistogram.Command Demos.RandomHistogram.command.module build/random-histogram/command.wasm
	wasm-tools validate build/random-histogram/command.wasm
	lake env $(BIN)/a64-wasi wasm build/random-histogram/command.wasm build/random-histogram/command.elf
	chmod +x build/random-histogram/command.elf
	uv run tests/demos.py histogram build/random-histogram
random-choice:
	sha256sum --quiet -c Demos/RandomChoice/spec.sha256
	sha256sum --quiet -c Demos/RandomChoice/picks.sha256
	$(LEAN) tests/random-choice/Axioms.lean
	mkdir -p build/random-choice
	$(LEAN) --run tools/Emit.lean Demos.RandomChoice.Command Demos.RandomChoice.command.module build/random-choice/command.wasm
	wasm-tools validate build/random-choice/command.wasm
	lake env $(BIN)/a64-wasi wasm build/random-choice/command.wasm build/random-choice/command.elf
	chmod +x build/random-choice/command.elf
	uv run tests/demos.py choice build/random-choice
manifest-check:
	sha256sum --quiet -c Demos/ManifestCheck/spec.sha256
	$(LEAN) tests/manifest-check/Axioms.lean
	rm -rf build/manifest-check
	mkdir -p build/manifest-check
	$(LEAN) --run tools/Emit.lean Demos.ManifestCheck.Command Demos.ManifestCheck.command.module build/manifest-check/command.wasm
	wasm-tools validate build/manifest-check/command.wasm
	lake env $(BIN)/a64-wasi wasm build/manifest-check/command.wasm build/manifest-check/command.elf
	chmod +x build/manifest-check/command.elf
	uv run tests/demos.py manifest build/manifest-check

# The bignum library's three modules against their specification and Lean functions in native Lean
# on the cases of tests/bignum/*check.mjs, then their C forms.  Need wasm-tools and Node, and for
# bignum-native CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
bignum:
	mkdir -p build/bignum/second build/bignum/third
	$(LEAN) --run tools/Emit.lean Library.Numerics.Bignum.Compiled Library.Numerics.Bignum.compiled.module build/bignum/bignum.wasm
	$(LEAN) --run tools/Emit.lean Library.Numerics.Bignum.Second.Compiled Library.Numerics.Bignum.Second.compiled.module build/bignum/bignum2.wasm
	$(LEAN) --run tools/Emit.lean Library.Numerics.Bignum.Third.Compiled Library.Numerics.Bignum.Third.compiled.module build/bignum/bignum3.wasm
	wasm-tools validate build/bignum/bignum.wasm
	wasm-tools validate build/bignum/bignum2.wasm
	wasm-tools validate build/bignum/bignum3.wasm
	node tests/bignum/check.mjs build/bignum/bignum.wasm build/bignum/cases.txt build/bignum/module.txt build/bignum/calls.txt
	$(LEAN) --run tests/bignum/Native.lean build/bignum/cases.txt build/bignum/lean.txt
	cmp build/bignum/lean.txt build/bignum/module.txt
	node tests/bignum/second/check.mjs build/bignum/bignum2.wasm build/bignum/bignum.wasm build/bignum/second/cases.txt build/bignum/second/module.txt
	$(LEAN) --run tests/bignum/second/Native.lean build/bignum/second/cases.txt build/bignum/second/lean.txt
	cmp build/bignum/second/lean.txt build/bignum/second/module.txt
	node tests/bignum/third/check.mjs build/bignum/bignum3.wasm build/bignum/bignum.wasm build/bignum/third/cases.txt build/bignum/third/module.txt
	$(LEAN) --run tests/bignum/third/Native.lean build/bignum/third/cases.txt build/bignum/third/lean.txt 2>build/bignum/third/lean.err
	! grep -v -x $(PANICS) build/bignum/third/lean.err
	cmp build/bignum/third/lean.txt build/bignum/third/module.txt
bignum-native: bignum
	tests/bignum/native.sh

# The GPU kernels: WGSL on SwiftShader and llvmpipe, PTX on an NVIDIA GPU, and the PTX rounding
# instruction against C's nearbyintf on every binary32 input.  Need the Vulkan drivers, and for ptx
# and ptx-nearest the CUDA toolkit in CUDA_HOME and a GPU.
wgsl:
	tests/wgsl/run.sh
ptx:
	tests/ptx/run.sh
ptx-nearest:
	cc -std=c11 -O2 -Wall -Wextra -Werror -I$${CUDA_HOME:-/usr/local/cuda}/include tests/ptx/nearest.c -lcuda -lm \
	  -o build/ptx-nearest
	build/ptx-nearest

# GPT-2 of Demos/Gpt32 on small random models through the Lean driver of Demos/Gpt32/Generate.lean,
# each step's scores bit for bit against native Lean's step32 (tests/gpt32/VerifiedNative.lean):
# gpt32.wasm in the Wasm host of the browser page, the WGSL kernels on SwiftShader and llvmpipe, and
# the PTX kernels on the GPU.  Need wasm-tools, Node, the Vulkan drivers, and for gpt32-cuda a GPU.
gpt32-wasm:
	mkdir -p build/gpt32-native
	$(LEAN) --run tools/Emit.lean Demos.Gpt32.Verified Demos.Gpt32.Verified.compiled.module build/gpt32-native/gpt32.wasm
	wasm-tools validate build/gpt32-native/gpt32.wasm
	LEANEXE_GPT32_WASM=$(CURDIR)/build/gpt32-native/gpt32.wasm $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/tests/gpt32/wasm-host.mjs $(CURDIR)/build/gpt32-wasm
gpt32-swiftshader:
	VK_ICD_FILENAMES=/usr/lib/chromium/vk_swiftshader_icd.json $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/build/tools/leanexe-webgpu-host $(CURDIR)/build/gpt32-native
gpt32-llvmpipe:
	VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json $(LEAN) --run tests/gpt32/VerifiedNative.lean wgsl \
	  $(CURDIR)/build/tools/leanexe-webgpu-host $(CURDIR)/build/gpt32-native
gpt32-cuda:
	$(LEAN) --run tests/gpt32/VerifiedNative.lean ptx $(CURDIR)/build/tools/leanexe-cuda-host $(CURDIR)/build/gpt32-cuda

# The repository's layout, the links of its documents, and the entries of the knowledge base.  Need
# Node and git.
layout:
	tools/source-layout
doc-links:
	node tools/check-doc-links.mjs
	node --test tools/check-doc-links.test.mjs
vkb:
	$(LEAN) --run VKB/Check.lean

# The demos' results in native Lean against their oracles: orbit determination against 50-digit
# oracles, a two-body propagator, and Izzo's binary64 code; TRIAD and the q-method against mpmath at
# 50 digits; the assignment check, the chi-square programs, and the gate against models and mpmath;
# the passive-safety check against an integration of the Hill-Clohessy-Wiltshire equations; and the
# frames programs against their oracle.  Need uv.
orbit:
	uv run tests/orbit/reference.py $(BIN)/verified-cases-orbit
attitude:
	$(BIN)/verified-cases-attitude --bits >build/attitude-cases.txt
	uv run tests/attitude/reference.py build/attitude-cases.txt
attitude-q:
	$(BIN)/verified-cases-qmethod --bits >build/attitude-qcases.txt
	uv run tests/attitude/qreference.py build/attitude-qcases.txt
gate-assignment:
	$(BIN)/verified-cases-assignment --bits >build/gate-assignment-cases.txt
	uv run tests/gate/assignment.py build/gate-assignment-cases.txt
gate-distribution:
	$(BIN)/verified-cases-chisquare --bits >build/gate-distribution-cases.txt
	uv run tests/gate/distribution.py build/gate-distribution-cases.txt
gate:
	$(BIN)/verified-cases-gate --bits >build/gate-cases.txt
	uv run tests/gate/gate.py build/gate-cases.txt
passivesafety:
	$(BIN)/verified-cases-passivesafety --bits >build/passivesafety-cases.txt
	uv run tests/passivesafety/reference.py build/passivesafety-cases.txt
frames:
	uv run tests/frames/oracle.py inputs >build/frames-inputs.txt
	$(BIN)/verified-cases-frames --serve <build/frames-inputs.txt >build/frames-results.txt
	uv run tests/frames/oracle.py check build/frames-results.txt

# The conjunction program in native Lean against published cases and the reference of
# tests/conjunction/reference.py, against the two-dimensional unit tests of NASA's CARA Analysis
# Tools, which conjunction-cara downloads at the commit that tests/conjunction/cara.py pins, and the
# errors' intervals against mpmath.  conjunction-sweep finds, for each input of the sweep, the least
# panel count at which each error function returns, which takes hours.  Need uv.
conjunction-benchmark:
	uv run tests/conjunction/benchmark.py inputs >build/conjunction/benchmark-inputs.txt
	$(BIN)/verified-cases-adaptive --evaluate build/conjunction/benchmark-inputs.txt >build/conjunction/benchmark-results.txt
	uv run tests/conjunction/benchmark.py check build/conjunction/benchmark-results.txt
conjunction-cara:
	uv run tests/conjunction/cara.py fetch build/conjunction/cara
	uv run tests/conjunction/cara.py inputs build/conjunction/cara >build/conjunction/cara-inputs.txt
	$(BIN)/verified-cases-adaptive --evaluate build/conjunction/cara-inputs.txt >build/conjunction/cara-results.txt
	uv run tests/conjunction/cara.py check build/conjunction/cara build/conjunction/cara-results.txt
conjunction-accuracy:
	$(BIN)/verified-cases-accuracy --bits >build/conjunction/accuracy-cases.txt
	$(BIN)/verified-cases-adaptive --bits >>build/conjunction/accuracy-cases.txt
	uv run tests/conjunction/accuracy.py build/conjunction/accuracy-cases.txt
conjunction-sweep:
	$(BIN)/verified-cases-adaptive --sweep >build/conjunction/sweep-cases.txt
	uv run tests/conjunction/accuracy.py build/conjunction/sweep-cases.txt

# Writes tests/drone/corpus.txt and tests/drone/cases.txt, the terrains of
# tests/drone/OracleDriver.lean with the reference compute of each and calls of the reference
# implementation's other functions, run natively from LeanExe/Examples/Drone.lean at commit 188ccb4d.
drone-oracle:
	mkdir -p build/drone
	git show 188ccb4dd7498d9f7189a3a7f1c199f20f4644c8:LeanExe/Examples/Drone.lean >build/drone/Oracle.lean
	cat tests/drone/OracleDriver.lean >>build/drone/Oracle.lean
	$(LEAN) --run build/drone/Oracle.lean corpus >tests/drone/corpus.txt
	$(LEAN) --run build/drone/Oracle.lean cases >tests/drone/cases.txt

# The tabulators of Demos/Rcv and Demos/Rcv/Maine translated to C and compiled with CompCert, the
# references of tests/baremetal/a64-rcv.sh.  Need CCOMP, CLIGHTGEN, and CCOMP_STDLIB.
rcv-native:
	lake env $(BIN)/native-verified build Demos.Rcv.Tabulate Demos.Rcv.TabulateProgram.compiled.module rcvTabulate build/rcv/native
	$(COMPCERT) -I hosts -Dmain=host_main -c hosts/native-host.c -o build/rcv/native/host.o
	$(COMPCERT) -I hosts '-DPROGRAM="rcv-tabulate-c"' -o build/rcv/native/rcv-tabulate-c build/rcv/native/rcvTabulate.o \
	  build/rcv/native/rcvTabulate_glue.c Demos/Rcv/tabulate.c build/rcv/native/host.o
rcv-maine-native:
	lake env $(BIN)/native-verified build Demos.Rcv.Maine.Tabulate Demos.Rcv.Maine.TabulateProgram.compiled.module rcvMaine \
	  build/rcv/maine/native
	$(COMPCERT) -I hosts -Dmain=host_main -c hosts/native-host.c -o build/rcv/maine/native/host.o
	$(COMPCERT) -I hosts '-DPROGRAM="rcv-maine-c"' -o build/rcv/maine/native/rcv-maine-c build/rcv/maine/native/rcvMaine.o \
	  build/rcv/maine/native/rcvMaine_glue.c Demos/Rcv/tabulate.c build/rcv/maine/native/host.o

# The encoders of LeanExe/A64/Encode.lean and LeanExe/M7/Encode.lean against the GNU assembler: the
# object of the samples holds no relocation, and the assembler's words of each sample are the
# encoder's and decode to the sample.  a64-encode needs as, objcopy, and readelf for AArch64, which
# AS, OBJCOPY, and READELF name, and m7-encode the arm-none-eabi tools.
OBJCOPY ?= objcopy
READELF ?= readelf
a64-encode:
	mkdir -p build/a64-encode
	lake env $(BIN)/a64-encode gen build/a64-encode/samples.s
	$(AS) -o build/a64-encode/samples.o build/a64-encode/samples.s
	! $(READELF) -r build/a64-encode/samples.o | grep '^Relocation section'
	$(OBJCOPY) -O binary -j .text build/a64-encode/samples.o build/a64-encode/samples.bin
	lake env $(BIN)/a64-encode check build/a64-encode/samples.bin
m7-encode:
	mkdir -p build/m7-encode
	lake env $(BIN)/m7-encode gen build/m7-encode/samples.s
	arm-none-eabi-as -march=armv7e-m -mthumb -o build/m7-encode/samples.o build/m7-encode/samples.s
	! arm-none-eabi-readelf -r build/m7-encode/samples.o | grep '^Relocation section'
	arm-none-eabi-objcopy -O binary -j .text build/m7-encode/samples.o build/m7-encode/samples.bin
	lake env $(BIN)/m7-encode check build/m7-encode/samples.bin

# The Python mirror of the delimited framing, tests/baremetal/delim_frame.py, against the Lean
# definitions of LeanExe/Requests/Delimited.lean and the echo of records of
# tests/TestSupport/M7/Delim.lean, on 2,000 cases of each kind from the seed 20261109, and the
# mirror's encodings of the two records of section 5.8 of the BMS design against its wire bytes.
# Needs uv.
delim-mirror:
	mkdir -p build/delim-mirror
	uv run tests/baremetal/delim_frame.py gen 20261109 2000 build/delim-mirror/cases
	$(LEAN) --run tests/baremetal/DelimMirror.lean build/delim-mirror/cases build/delim-mirror/lean
	uv run tests/baremetal/delim_frame.py check build/delim-mirror/cases build/delim-mirror/lean

# The kernel's checks of the Cortex-M7 code of the echo, the gateway, the CRC-32 step, and the
# SHA-256 step: m7-windows image writes the bytes that LeanExe/M7/Gen.lean generates for
# usart3Tick, gwTickUsart3, crcUsart3Tick, and shaUsart3Tick, and each file module, elaborated in
# their directory, proves that its file holds them, the gateway's in parts.
m7-image:
	mkdir -p build/baremetal/m7-image
	lake env $(BIN)/m7-windows image echo-usart3 build/baremetal/m7-image/echo-usart3.bin
	lake env $(BIN)/m7-windows image gateway-usart3 build/baremetal/m7-image/gateway-usart3.bin
	lake env $(BIN)/m7-windows image crc-usart3 build/baremetal/m7-image/crc-usart3.bin
	lake env $(BIN)/m7-windows image sha-usart3 build/baremetal/m7-image/sha-usart3.bin
	tests/axioms.sh tests/TestSupport/M7/ImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/GwImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/CrcImageFile.lean build/baremetal/m7-image
	tests/axioms.sh tests/TestSupport/M7/ShaImageFile.lean build/baremetal/m7-image

# The Rocq files of rocq/ and the reference semantics N of clightn/, with its planted errors,
# against the CompCert 3.18 tree COMPCERT_TREE, whose proofs are built.  Need coqc and uv.
rocq:
	rocq/check.sh $(COMPCERT_TREE)
clightn:
	uv run clightn/check.py --mutations $(COMPCERT_TREE)

.PHONY: build check rocq clightn
