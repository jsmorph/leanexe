# /// script
# requires-python = ">=3.12"
# ///
"""The cases of one registered module on bare metal.  Each case runs DIR/host.elf, which
tests/baremetal/verified.sh builds, under QEMU's virt machine for AArch64, whose loader places the
host's arguments at 0x7F000000; an argument file-u64:PATH or bytes-file:PATH goes in as its words or
its bytes, since the host cannot open a file there.  The lines of standard input are those of
tests/verified/cases.py, NAME|EXPORT|RESULT|ARGS|EXPECTED|LIVE|MOST, with the same rules, or with
--calls those of tests/verified/calls.sh, EXPORT|RESULT|ARGS|EXPECTED.  A case also fails when the
startup code reports an exception or a stack high-water mark of the whole stack, STACK_SIZE, or
when a call used more stack than its function's bound in DIR/bounds.txt.  The host's exit status is
the one that the startup code's report gives, under either accelerator.
Usage: CASES | uv run tests/baremetal/verified.py [--calls] DIR.  Needs qemu-system-aarch64."""
import argparse
import os
import struct
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--calls", action="store_true")
parser.add_argument("dir")
args = parser.parse_args()
bounds = {name: int(bound) for bound, name in (line.split() for line in open(f"{args.dir}/bounds.txt"))}
stack_size = int(os.environ.get("STACK_SIZE", "0x400000"), 0)


def inline(a):
    if a.startswith("file-u64:"):
        data = open(a[9:], "rb").read()
        return "array-u64:" + ",".join(str(w) for w in struct.unpack(f"<{len(data) // 8}Q", data))
    if a.startswith("bytes-file:"):
        return "bytes:" + open(a[11:], "rb").read().hex()
    return a


failed = False
for line in sys.stdin:
    fields = line.rstrip("\n").split("|")
    if args.calls:
        export, result, arguments, expected = fields
        name, live, most, mode = "", "", "", "call"
    else:
        name, export, result, arguments, expected, live, most = (fields + ["", ""])[:7]
        mode = "call-stats" if live else "call"
    host = ["host", mode, export, result, *(inline(a) for a in arguments.split())]
    with open(f"{args.dir}/args.bin", "wb") as f:
        f.write(b"".join(s.encode() + b"\0" for s in [str(len(host))] + host))
    open(f"{args.dir}/serial.txt", "w").close()
    subprocess.run(["tests/baremetal/qemu.sh", "virt", "-monitor", "none",
                    "-serial", f"file:{args.dir}/serial.txt", "-device",
                    f"loader,file={args.dir}/args.bin,addr=0x7F000000,force-raw=on",
                    "-kernel", f"{args.dir}/host.elf"],
                   stdin=subprocess.DEVNULL, env=dict(os.environ, TIMEOUT="300"))
    serial = open(f"{args.dir}/serial.txt", errors="replace").read().splitlines()
    out = [s for s in serial if not s.startswith(("E:", "R:"))]
    err = " ".join(s[2:] for s in serial if s.startswith("E:"))
    reports = [s.split() for s in serial if s.startswith("R:")]
    status = next((int(r[1]) for r in reports if r[0] == "R:exit"), None)
    problems = [" ".join(r) for r in reports if r[0] in ("R:exception", "R:level")]
    problems += [f"stack {r[-1]}" for r in reports if r[0] == "R:exit" and int(r[-1]) >= stack_size]
    problems += [f"{r[1]} used {r[3]} bytes of stack, bound {bounds.get(r[1])}"
                 for r in reports if r[0] == "R:call" and int(r[3]) > bounds.get(r[1], -1)]
    if args.calls:
        ok = status == 0 and ",".join(s.translate(str.maketrans("", "", "[] ")) for s in out) == expected
    elif expected == "trap":
        ok = status not in (0, None) and "wasm `unreachable` instruction executed" in err
    else:
        allocs, frees = (int(w) for w in out.pop().split()[1:]) if live else (0, 0)
        ok = (status == 0 and " ".join(out) == expected
              and (not live or allocs - frees == int(live)) and (not most or allocs <= int(most)))
    if not ok or problems:
        failed = True
        print(f"{export} {arguments}: expected {expected}: {out} {err} {problems}")
sys.exit(failed)
