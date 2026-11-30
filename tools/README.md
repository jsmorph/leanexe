# Repository tools

## Lean execution and emission

[The Lean runner](leanrun) selects the pinned toolchain, takes the machine-wide lock, and
applies the resource and timeout settings described in
[the development procedure](../docs/verified-manual.md#development-practice).  It adds `-R` to a
lake command whose `-K` options differ from those of the cached Lake configuration, so that the
command builds in the mode that it names, as [the section on fast
builds](../docs/verified-manual.md#fast-builds) explains.  Repository drivers
invoke it themselves.  The runner's resource controls and the rules for local mode
are stated in [the repository instructions](../AGENTS.md#lean-process-limits).

[The WebAssembly emitter](Emit.lean) takes a Lean module name, a module constant, and an output
path.  It imports the compiled module through Lake's search path, evaluates the constant,
encodes it, checks that the decoder reads the bytes back as
the same module, and writes the file.  [The WGSL emitter](EmitWgsl.lean) prints a kernel and
checks that the parser reads it back.  The
[compilation procedure](../docs/verified-manual.md#emitting-and-running) gives the build and
emission commands.  A file theorem identifies the bytes of a particular emitted file.

## Numerical generators and application tools

Python programs use `uv run PATH` with the dependencies declared in their script headers.
[The decimal generators](strconv) compute parser and printer cases with exact rationals,
as [Test inputs](../data/README.md#decimal-conversion) describes.
[The arcsine analysis tools](arc/asin) and [Bessel tools](bessel) choose constants and bounds
used in generated Lean proofs.  The [arcsine guide](../Library/Numerics/Float64/Asin/README.md#proof)
and [Bessel guide](../Library/Numerics/Float64/Bessel/README.md#proof)
identify their outputs and how the kernel checks them.  [The Euler runner](euler-run.py) and
[GPT tool](gpt2.py) perform application I/O around compiled calls.  The
[Euler](../Demos/Euler/README.md) and [GPT](../Demos/Gpt/README.md) documents give their input
formats and reproduction commands, with the theorem premises for compiled calls.

## Sail translation

[The Sail scripts](sail/README.md) translate the floating-point functions of the Armv9.4-A Sail
model into Lean with Sail's Lean back end, elaborate the output with Lean v4.29.0 and with the
repository's toolchain, test it with exact rationals and with Sail's C emulator against Talos's
binary64 functions, and prove that the translated FPAdd, FPSub, FPMul, FPDiv, FPSqrt, FixedToFP,
and FPToFixed at 64 bits compute Talos's `f64Add`, `f64Sub`, `f64Mul`, `f64Div`, `f64Sqrt`,
`f64ConvertI64U`, and `i64TruncSatF64U`, and that FPCompare at 64 bits gives the flags of Talos's
comparisons.  They prove the same of the single-precision forms, FRINTN's FPRoundInt among them,
against Talos's binary32 functions.  Their README gives the versions, the sources, the edits that
the output needs before it elaborates, the state hypothesis, the tests, the proofs' measures, the
join with the Isla equations, the check that regenerates the translation, what the proofs trust,
and the commands.  The A64 model and its proofs do not use them.

## Repository checks

[The documentation checker](check-doc-links.mjs) follows relative links from the root README
through the Markdown documents and READMEs and reports missing paths, missing anchors, and
documents that no link path reaches.  [The source-layout checker](source-layout) checks that
internal imports name existing modules and form no cycle, that the modules of `LeanExe`, and of
`Verified` outside `Verified/Examples`, import no library, application, example, or test
modules, and that library modules import no examples, demos, or test support.  It also checks
that `Library.Native` imports each library program, that no library program reaches `Verified`
through its imports, and that each module registry entry names an existing module.
[The documentation tests](../tests/README.md#documentation-tests) give the commands of the
documentation checker and its tests.

[The affected-set tool](affected) prints what a change reaches: by default the change from the
merge base of `origin/main` and `HEAD` to the working tree, with `BASE` the change from `BASE` to
the working tree, and with `BASE HEAD` or `BASE..HEAD` the change between two revisions.  It reads
the import lines of every Lean file of the changed tree and prints the changed modules of the
package, the modules that import them directly or through other modules, the targets for `lake
build` that cover those modules and the executables whose root they reach, and the names for
`tests/verified/run.sh --cases` whose written module or own case executable is affected.  It
reports separately whether `verified-cases` is affected, since that executable supplies the cases
of the run without `--cases` and of the names without an executable of their own, and its imports
hold most case modules.  It also lists the other Lean files that import an affected module, such
as the axiom audits, and the other checks: `tools/source-layout` for a changed Lean file, module
registry, or `index.md`, `tools/check-doc-links.mjs` for a changed Markdown file or a deleted
file, the VKB check for a change under `VKB/`, and each script under `tests/`, `tools/`, `rocq/`,
or `clightn/` that names a changed file or an affected Lean file, module, or executable.  A
change of `lakefile.lean`, `lake-manifest.json`, or `lean-toolchain` affects every module.

[The request checker](verified-request-check) checks an example that [the verified-request
skill](../.claude/skills/verified-request/SKILL.md) makes from an English request.  Its `--spec`
mode prints each sample with the specification's output, `--freeze` records the hashes of the
reviewed `Spec.lean` and `Samples.lean`, and `--run` emits the module and runs the samples in
Wasmtime.  Without a mode, it checks the hashes, requires the example's call theorem to prove the
`Verified.CallSpec` statement that the checker writes, with no axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`, and runs the samples in Wasmtime and, when CompCert's `ccomp`
and `clightgen` are present, in the module's translation to C.
