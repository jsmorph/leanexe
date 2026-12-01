# /// script
# requires-python = ">=3.12"
# ///
"""The reference semantics N (clightn/README.md) against a CompCert 3.18 tree with built proofs and
clightgen.  clightn/emit.lean writes each program of INSTANCES as C, with a bare-metal program's
output bytes; the tree's clightgen prints it as a Coq file, from which clightn/clightgen.py writes
the instance, and clightn/nsx.py renders N and the instances in Rocq and in Lean.  coqc compiles
clightn/rocq/*.v, rocq/Clight2Asm.v, the Coq files, the renderings, and a reader NRead.v that prints
what Rocq elaborated, with the load paths of the tree's _CoqProject.  Lean compiles each instance's
rendering and elaborates clightn/lean/NAME.lean, which proves the instance's statement and prints
what Lean elaborated.  nsx.py compares both printouts with the specification for each instance and
lists the floating-point equations that the step between the provers assumes.  With --mutations,
the errors that nsx.py mutate plants in copies of the renderings and proofs, of N and of each
instance, must be the errors that the comparison reports.

Usage: uv run clightn/check.py [--mutations] COMPCERT_TREE
Needs coqc and the tree's clightgen.
"""
import glob
import os
import shutil
import subprocess
import sys

# The instances: each program, the form of its statement, and for a bare-metal program the result
# and, when its entry may abort, the code of unreachable (clightn/clightgen.py).
INSTANCES = [("gcd", "terminates", ["0"]), ("crc32", "terminates", ["0", "1"]), ("sha256", "terminates", ["0", "1"]),
             ("euler", "terminates", ["0", "1"]), ("depth", "terminates", ["0", "1"]), ("sha", "reads", []),
             ("ctl", "reacts", []), ("echo", "reacts", []), ("deadline", "reacts", []), ("records", "reacts", []),
             ("gateway", "reacts", [])]
SPEC = "clightn/N.nsx"
tree = os.path.abspath(sys.argv[-1])
mutations = "--mutations" in sys.argv[1:-1]
work = os.path.abspath("build/clightn")
words = open(f"{tree}/_CoqProject").read().split()
flags = []
while words:
    flags += ["-R", f"{tree}/{words[1]}", words[2]] if words[0] == "-R" else [words[0]]
    words = words[3:] if words[0] == "-R" else words[1:]
flags += ["-Q", ".", ""]


def sh(*command, **kw):
    return subprocess.run(command, check=True, **kw)


def nsx(*args, **kw):
    return sh("uv", "run", "clightn/nsx.py", *args, **kw)


def mutate(*args):
    return nsx("mutate", *args, capture_output=True, text=True).stdout.strip()


def rocq(out, base, reader, specs, files):
    """Compiles FILES and the reader of SPECS in work/OUT, after the sources, the generated files,
    the compiled files of work/rocq when BASE, and the planted files of work/planted/OUT."""
    d = f"{work}/{out}"
    os.makedirs(d, exist_ok=True)
    for f in glob.glob("clightn/rocq/*.v") + ["rocq/Clight2Asm.v"] + generated:
        shutil.copy(f, d)
    for f in glob.glob(f"{work}/rocq/*.vo") if base else []:
        shutil.copy(f, d)
    for f in glob.glob(f"{work}/planted/{out}/*.v"):
        shutil.copy(f, d)
    nsx("rocq-reader", specs, f"{d}/NRead.v", *reader)
    for f in [*files, "NRead.v"]:
        sh("coqc", *flags, f, cwd=d, stdout=subprocess.DEVNULL)


def lean(file, out):
    """Elaborates FILE, which runs the reader, with its printout in OUT and the compiled renderings
    of the instances on the load path."""
    with open(f"{out}.log", "wb") as log:
        sh("lake", "env", "sh", "-c", 'LEAN_PATH="$LEAN_PATH:$GEN" exec lean -j1 "$0"', file, stdout=log,
           env={**os.environ, "CLIGHTN_OUT": out, "GEN": f"{work}/lean"})


shutil.rmtree(work, ignore_errors=True)
for d in ("rocq", "render", "lean", "planted"):
    os.makedirs(f"{work}/{d}")
names = [n for n, _, _ in INSTANCES]
caps = {n: n[0].upper() + n[1:] for n in names}
generated = [f for n in names for f in (f"{work}/{n}/{n}.v", f"{work}/{n}/N{caps[n]}Spec.v")]
proofs = ["NBase.v", "NSpec.v", "NProof.v", "Clight2Asm.v", "NExec.v", "NExport.v", "NInst.v"] + [
    f for n in names for f in (f"{n}.v", f"N{caps[n]}Spec.v", f"N{caps[n]}.v")]
for n in names:
    os.makedirs(f"{work}/{n}")
    os.makedirs(f"{work}/lean/ClightN{caps[n]}")
specs = ",".join([SPEC] + [f"{work}/{n}/{caps[n]}.nsx" for n in names])
sh("lake", "env", "lean", "-j1", "--run", "clightn/emit.lean", work, *names)
for n, form, args in INSTANCES:
    c = caps[n]
    sh(f"{tree}/clightgen", f"{n}.c", cwd=f"{work}/{n}")
    extra = [form, open(f"{work}/{n}/{n}.bytes").read(), *args] if form == "terminates" else [form]
    sh("uv", "run", "clightn/clightgen.py", f"{work}/{n}/{n}.v", f"{work}/{n}/{c}.nsx", n, f"N{c}Spec", f"N{c}.{n}_asm",
       *extra)
nsx("render", specs, ",".join([f"{work}/render/NSpec.v"] + [f"{work}/{n}/N{caps[n]}Spec.v" for n in names]),
    ",".join([f"{work}/render/Spec.lean"] + [f"{work}/lean/ClightN{caps[n]}/{caps[n]}Spec.lean" for n in names]))
rocq("rocq", False, [], specs, proofs)
for n in names:
    c = caps[n]
    sh("lake", "env", "lean", "-j1", "-R", f"{work}/lean", "-o", f"{work}/lean/ClightN{c}/{c}Spec.olean",
       f"{work}/lean/ClightN{c}/{c}Spec.lean")
    lean(f"clightn/lean/{c}.lean", f"{work}/lean-{n}.out")
for n in names:
    nsx("check", f"{SPEC},{work}/{n}/{caps[n]}.nsx", f"{work}/rocq", f"{work}/lean-{n}.out")
nsx("equations", SPEC)

if mutations:
    lean("clightn/read.lean", f"{work}/lean-n.out")
    plants = [("lean", "lean-spec", "LeanExe/Native/ClightN/Spec.lean", SPEC, None, "renderings", [], []),
              ("lean", "lean-proof", "LeanExe/Native/ClightN/Leaf.lean", SPEC, None, "proofs", [], []),
              ("rocq", "rocq-spec", "clightn/rocq/NSpec.v", SPEC, f"{work}/lean-n.out", "renderings", [],
               ["NBase.v", "NSpec.v"]),
              ("rocq", "rocq-proof", "clightn/rocq/NProof.v", SPEC, f"{work}/lean-n.out", "proofs", [],
               ["NBase.v", "NSpec.v", "NProof.v"])]
    for n, form, _ in INSTANCES:
        c, ispecs, out = caps[n], f"{SPEC},{work}/{n}/{caps[n]}.nsx", f"{work}/lean-{n}.out"
        plants += [("lean", f"lean-{n}", f"{work}/lean/ClightN{c}/{c}Spec.lean", ispecs, None, "renderings", [form], []),
                   ("lean", f"lean-{n}-proof", f"clightn/lean/{c}.lean", ispecs, None, "proofs", [form], []),
                   ("rocq", f"rocq-{n}", f"{work}/{n}/N{c}Spec.v", ispecs, out, "renderings", [form],
                    ["NBase.v", "NSpec.v", f"N{c}Spec.v"]),
                   ("rocq", f"rocq-{n}-proof", f"clightn/rocq/N{c}.v", ispecs, out, "instance", [form], [f"N{c}.v"])]
    for prover, group, src, gspecs, out, scope, form, files in plants:
        proofs_flag = [] if scope != "renderings" else ["--no-proofs"]
        if prover == "lean":
            keys = mutate(group, src, f"{work}/planted/{group}.lean", *form)
            lean(f"{work}/planted/{group}.lean", f"{work}/planted/{group}.out")
            nsx("check", gspecs, f"{work}/rocq", f"{work}/planted/{group}.out", *proofs_flag, "--expect", keys)
        else:
            os.makedirs(f"{work}/planted/{group}")
            keys = mutate(group, src, f"{work}/planted/{group}/{os.path.basename(src)}", *form)
            rocq(group, scope == "instance", proofs_flag, gspecs, files)
            nsx("check", gspecs, f"{work}/{group}", out, *proofs_flag, "--expect", keys)
