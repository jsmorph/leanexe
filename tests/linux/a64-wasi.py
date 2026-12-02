# /// script
# requires-python = ">=3.12"
# ///
"""Runs of the AArch64 back end's WASI executables on an AArch64 Linux host: natively, under
qemu-aarch64, and as modules in build/tools/leanexe-wasmtime-host.

clocks: each case of CASES is a module, written by `wat`, that makes one call of clock_time_get or
random_get and writes the errno and the memory around the call's region, `regions`.  The module in
Wasmtime, whose outcome is Wasmtime 44's, and its executable from `a64-wasi module`, natively and
under QEMU, must give the outcome of the table: the errno with status 0, `trap` with status 2, or
`error` with status 1.  An output must pass `case_fails`, and a run under strace `calls`.

runs OUT: the executables that tests/linux/a64-wasi.sh writes in OUT.  readall copies standard
input to standard output and exits with status 1 past 1,000,000 bytes.  environ and args write the
count and size that environ_sizes_get and args_sizes_get report and then the strings.  The
string-edge modules must give what tests/linux/strings-edges.py computes from the shim's
specification, clockrandom must pass `example`, sys `sys_runs`, and each run under strace `calls`.
QEMU 8.2.2 drops an environment string without '=' and keeps the first entry of a name, so those
cases and an empty argv run natively alone, through tests/linux/execve.py.

Usage: uv run tests/linux/a64-wasi.py clocks | runs OUT
Needs build/tools/leanexe-wasmtime-host, wasm-tools, qemu-aarch64, and strace.
"""
import os
import re
import shutil
import subprocess
import sys
import time

# The emulator on PATH, named in full so that a run under env -i uses the same one.
QEMU = shutil.which("qemu-aarch64")

CASES = """\
c0 clock 1 0 4096 0 0
c1 clock 1 1 4096 0 0
c2 clock 1 2 4096 8 8
c3 clock 1 3 4096 8 8
c4 clock 1 4 4096 trap error
cmax clock 1 4294967295 4096 trap error
c0u clock 1 0 4099 0 error
c1u clock 1 1 4101 0 error
c0end clock 1 0 65528 0 0
c0over clock 1 0 65529 trap error
c0huge clock 1 0 4294967288 trap error
c2over clock 1 2 65529 trap 8
c4end clock 1 4 65528 trap error
r0 random 1 4096 0 0 0
r1 random 1 4096 1 0 0
r4096 random 1 4096 4096 0 0
r4097 random 1 4096 4097 0 0
r1m random 20 4096 1048576 0 0
r64m random 1100 4096 67108864 0 0
rend random 1 61439 4097 0 0
rover random 1 61440 4097 trap error
rsize0 random 1 65536 0 0 0
rpast0 random 1 65537 0 trap 0
rhuge random 1 4294967295 1 trap error
rbig random 1 4096 4294967295 trap error
runal random 1 4099 4097 0 0
r2g random 32770 4096 2147491840 0 error
"""


def regions(kind, size, a, b):
    """The regions that a case's module writes, as (start, end, role), in the order of the output."""
    out = []

    def region(lo, hi, role):
        if lo < hi <= size:
            out.append((lo, hi, role))

    if kind == "clock":
        lo = b - 8 if b >= 32 else b
        region(lo, b + 16 if b + 16 <= size else b + 8, "clock")
    else:
        head = min(b, 4096)
        region(a - 1 if a >= 32 else a, a + head, "head-guarded" if a >= 32 else "head")
        if b > 4096:
            region(a + b - min(b - 4096, 4096), a + b, "tail")
        region(a + b, a + b + 1, "after")
    return out


def wat(kind, pages, a, b):
    """The module of a case."""
    size = pages * 65536
    body = []
    if kind == "clock":
        for lo, hi, _ in regions(kind, size, a, b):
            body += [f"(i64.store (i32.const {x}) (i64.const 0x1111111111111111))"
                     for x in range(lo, hi, 8)]
        body.append(f"(i64.store (i32.const 16) (i64.extend_i32_u (call $clock (i32.const {a})"
                    f" (i64.const 0) (i32.const {b}))))")
    else:
        if 32 <= a <= size:
            body.append(f"(i32.store8 (i32.const {a - 1}) (i32.const 0x5A))")
        if a + b < size:
            body.append(f"(i32.store8 (i32.const {a + b}) (i32.const 0xA5))")
        body.append(f"(i64.store (i32.const 16) (i64.extend_i32_u (call $random (i32.const {a})"
                    f" (i32.const {b}))))")
    body.append("(call $out (i32.const 16) (i32.const 8))")
    body += [f"(call $out (i32.const {lo}) (i32.const {hi - lo}))"
             for lo, hi, _ in regions(kind, size, a, b)]
    return f"""(module
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $proc_exit (param i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
  (import "wasi_snapshot_preview1" "random_get" (func $random (param i32 i32) (result i32)))
  (memory (export "memory") {pages})
  (func $out (param $p i32) (param $n i32)
    (i32.store (i32.const 0) (local.get $p))
    (i32.store (i32.const 4) (local.get $n))
    (i32.store (i32.const 12) (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8))))
  (func (export "_start")
    {chr(10).join("    " + line for line in body).strip()}))
"""


def case_fails(kind, size, a, b, data, now):
    """The errno of a case's output of status 0 and the failures of its checks."""
    errno = int.from_bytes(data[:8], "little")
    rest = data[8:]
    expected = regions(kind, size, a, b)
    if len(rest) != sum(hi - lo for lo, hi, _ in expected):
        return errno, [f"{len(rest)} bytes after the errno"]
    fails = []
    pos = 0
    for lo, hi, role in expected:
        part = rest[pos:pos + hi - lo]
        pos += hi - lo
        if role == "clock":
            slot = part[b - lo:b - lo + 8]
            if any(x != 0x11 for x in part[:b - lo] + part[b - lo + 8:]):
                fails.append("a byte around the time changed")
            value = int.from_bytes(slot, "little")
            if errno != 0 and slot != bytes([0x11] * 8):
                fails.append(f"the time's slot changed with errno {errno}")
            if errno == 0 and a == 0 and abs(value / 1e9 - now) > 86400:
                fails.append(f"realtime reading {value}")
            if errno == 0 and a == 1 and not 0 < value < 10**17:
                fails.append(f"monotonic reading {value}")
        elif role == "after":
            if part != b"\xa5":
                fails.append("the guard byte after the buffer changed")
        else:
            if role == "head-guarded":
                if part[0] != 0x5A:
                    fails.append("the guard byte before the buffer changed")
                part = part[1:]
            if errno == 0 and len(part) >= 4096 and part.count(0) > 64:
                fails.append(f"{part.count(0)} zero bytes in {len(part)} random bytes")
    return errno, fails


def example(now, paths):
    """The failures of the runs of the clock and random example."""
    fails = []
    walls = []
    smalls = []
    for path in paths:
        data = open(path, "rb").read()
        if len(data) != 5072:
            fails.append(f"{path}: {len(data)} bytes")
            continue
        word = lambda offset: int.from_bytes(data[offset:offset + 8], "little")
        errnos = [word(0), word(16), word(32), word(40), word(64)]
        if errnos != [0, 0, 8, 0, 0]:
            fails.append(f"{path}: errnos {errnos}")
        wall, mono = word(8), word(24)
        if abs(wall / 1e9 - now) > 86400:
            fails.append(f"{path}: realtime reading {wall}")
        if walls and abs(wall - walls[0]) / 1e9 > 600:
            fails.append(f"{path}: realtime reading {wall} far from {walls[0]}")
        walls.append(wall)
        if not 0 < mono < 10**17:
            fails.append(f"{path}: monotonic reading {mono}")
        smalls.append(data[48:64])
        if data[72:].count(0) > 64:
            fails.append(f"{path}: {data[72:].count(0)} zero bytes in 5000 random bytes")
    if len(smalls) >= 2 and len(set(smalls)) < 2:
        fails.append("the 16 random bytes are the same in every run")
    return fails


def sys_runs(now, want, paths):
    """The failures of the runs of the flat call example against the arguments' bytes of `want`."""
    head = open(want, "rb").read()
    fails = []
    randoms = []
    for path in paths:
        data = open(path, "rb").read()
        if len(data) != len(head) + 32 or not data.startswith(head):
            fails.append(f"{path}: {len(data)} bytes, or the arguments, count, or size differ")
            continue
        wall = int.from_bytes(data[len(head):len(head) + 8], "little")
        mono = int.from_bytes(data[len(head) + 8:len(head) + 16], "little")
        if abs(wall / 1e9 - now) > 86400:
            fails.append(f"{path}: realtime reading {wall}")
        if not 0 < mono < 10**17:
            fails.append(f"{path}: monotonic reading {mono}")
        randoms.append(data[len(head) + 16:])
    if len(randoms) >= 2 and any(len({r[i] for r in randoms}) < 2 for i in range(16)):
        fails.append("a random position holds the same byte in every run")
    return fails


def area_of(elf):
    """The address of the area, the second PT_LOAD header's address."""
    data = open(elf, "rb").read()
    phoff = int.from_bytes(data[32:40], "little")
    headers = [data[phoff + 56 * i:phoff + 56 * (i + 1)]
               for i in range(int.from_bytes(data[56:58], "little"))]
    return [int.from_bytes(h[16:24], "little") for h in headers if h[:4] == b"\1\0\0\0"][1]


CALL = re.compile(r"(clock_gettime|getrandom)\(([^)]*)\)\s+=\s+(-?(?:0x[0-9a-f]+|[0-9]+))")


def calls(elf, trace, cap, expect):
    """The failures and the calls of a run under strace, against `expect`, a list of ("clock", ID)
    and ("random", PTR, N) with PTR None for any address.  clock ID is one clock_gettime into the
    timespec 1,040 bytes past the memory, and random PTR N a getrandom with flags 0 of the N bytes
    at PTR of the memory, which starts 4,096 bytes into the area, and after each short count a
    getrandom of the rest."""
    base = area_of(elf) + 4096
    size = cap * 65536
    timespec = base + size + 1040
    seen = []
    lines = open(trace).read().splitlines()
    if not lines or not lines[0].startswith("execve("):
        return ["the trace does not begin with the execve of the executable"], seen
    for line in lines[1:]:
        if line.startswith(("clock_gettime(", "getrandom(")):
            m = CALL.match(line)
            if m is None:
                return [f"unread line {line.strip()}"], seen
            seen.append((m[1], [int(x, 0) for x in m[2].split(",")], int(m[3], 0)))
        elif not line.startswith(("write(", "exit_group(", "+++ exited with ")):
            return [f"a call or event other than those due: {line.strip()}"], seen
    pending = list(expect)
    rest = None
    for name, args, result in seen:
        if rest is None:
            if not pending:
                return [f"{name} {args} after the expected calls"], seen
            item = pending.pop(0)
            if item[0] == "clock":
                if name != "clock_gettime" or args != [item[1], timespec]:
                    return [f"{name} {args} where clock_gettime {[item[1], timespec]} is due"], seen
                continue
            rest = (None if item[1] is None else base + item[1], item[2])
        if name != "getrandom":
            return [f"{name} {args} where getrandom is due"], seen
        buf, length, flags = args
        if (flags != 0 or buf < base or buf + length > base + size or length != rest[1]
                or rest[0] is not None and buf != rest[0]):
            due = "any address" if rest[0] is None else f"{rest[0]:#x}"
            return [f"{name} {args} where the {rest[1]} bytes at {due} within the memory from {base:#x}"
                    " are due"], seen
        rest = (buf + result, length - result) if 0 < result < length else None
    if rest is not None or pending:
        return ["the run ends before the expected calls"], seen
    return [], seen


def run_cases():
    out = "build/linux/a64-wasi-clocks"
    if os.path.exists(out):
        shutil.rmtree(out)
    os.makedirs(out)
    cases = [line.split() for line in CASES.splitlines()]
    modules = []
    for name, kind, pages, a, b, _, _ in cases:
        open(f"{out}/{name}.wat", "w").write(wat(kind, int(pages), int(a), int(b)))
        subprocess.run(["wasm-tools", "parse", f"{out}/{name}.wat", "-o", f"{out}/{name}.wasm"],
                       check=True)
        modules += [f"{out}/{name}.wasm", f"{out}/{name}.elf", pages]
    subprocess.run(["lake", "env", ".lake/build/bin/a64-wasi", "module", *modules], check=True)
    now = time.time()
    fails = []
    for name, kind, pages, a, b, want, wantw in cases:
        pages, a, b = int(pages), int(a), int(b)
        elf = f"{out}/{name}.elf"
        os.chmod(elf, 0o755)
        runs = {"wasmtime": (["build/tools/leanexe-wasmtime-host", "--stdout-file", f"{out}/{name}.wasmtime",
                              "--control-file", f"{out}/{name}.control", "run", f"{out}/{name}.wasm"], wantw),
                "native": ([elf], want), "qemu": ([QEMU, elf], want)}
        for how, (command, due) in runs.items():
            path = f"{out}/{name}.{how}"
            with open(path, "wb") as f, open(f"{path}.err", "wb") as err:
                status = subprocess.run(command, stdout=subprocess.DEVNULL if how == "wasmtime" else f,
                                        stderr=err).returncode
            found = []
            if status == 0:
                errno, found = case_fails(kind, pages * 65536, a, b, open(path, "rb").read(), now)
                got = str(errno)
            else:
                got = {2: "trap", 1: "error"}.get(status, f"status {status}")
            if got != due or found:
                fails.append(f"{name} {how}: {got} where {due} is due {found}")
        expect = ([("clock", a)] if kind == "clock" and a < 2 else
                  [("random", a, b)] if kind == "random" and b > 0 else [])
        status = subprocess.run(["strace", "-X", "raw", "-e", "raw=clock_gettime,getrandom",
                                 "-o", f"{out}/{name}.strace", elf],
                                stdout=subprocess.DEVNULL).returncode
        found, seen = calls(elf, f"{out}/{name}.strace", pages, [] if want == "trap" else expect)
        if status != (2 if want == "trap" else 0) or found or name == "r2g" and len(seen) < 2:
            fails.append(f"{name} under strace: status {status}, {len(seen)} calls {found}")
    return fails


HOST = "build/tools/leanexe-wasmtime-host"
LIMIT = 1_000_000


def packed(strings, sizes_last=False):
    """The strings, each followed by a zero byte, and their count and size as 8 little-endian bytes
    each, the count and size first unless `sizes_last`."""
    body = b"".join(s + b"\0" for s in strings)
    sizes = len(strings).to_bytes(8, "little") + len(body).to_bytes(8, "little")
    return body + sizes if sizes_last else sizes + body


def run(command, path, stdin=subprocess.DEVNULL, pieces=None, close=None, executable=None):
    """Runs `command` with standard output to the file `path` and returns its status.  `pieces`,
    bytes, go to standard input in pieces of 1, 3, 5, and 7 bytes and then the rest, each after 0.2
    seconds; `close` names a descriptor that the child closes before it starts."""
    with open(path, "wb") as f:
        p = subprocess.Popen(command, stdin=subprocess.PIPE if pieces is not None else stdin,
                             stdout=f, bufsize=0, executable=executable,
                             preexec_fn=None if close is None else lambda: os.close(close))
        if pieces is not None:
            try:
                for piece in (pieces[:1], pieces[1:4], pieces[4:9], pieces[9:16], pieces[16:]):
                    time.sleep(0.2)
                    p.stdin.write(piece)
                p.stdin.close()
            except BrokenPipeError:
                pass
        return p.wait()


def runs(out):
    fails = []
    elf = lambda name: f"{out}/{name}.elf"

    def want(name, status, due, path=None, data=b""):
        got = open(path, "rb").read() if path else b""
        if status != due or got != data:
            fails.append(f"{name}: status {status}, {len(got)} bytes where {due} and {len(data)} are due")

    def case(name, command, path, due, data=b"", **kw):
        want(name, run(command, path, **kw), due, path, data)

    def wasmtime(path, *flags, stdin="/dev/null", stdout=None, wasm):
        return subprocess.run([HOST, *flags, "--stdin-file", stdin, "--stdout-file", stdout or path,
                               "--control-file", f"{path}.control", "run", f"{out}/{wasm}.wasm"],
                              stderr=open(f"{path}.err", "wb")).returncode

    for size in (0, 1, 4095, 4096, 4097, 65536, LIMIT, LIMIT + 1, 3 * LIMIT):
        data = os.urandom(size)
        path = f"{out}/input-{size}"
        open(path, "wb").write(data)
        results = {"wasmtime": wasmtime(f"{path}.wasmtime", stdin=path, wasm="readall")}
        for how, command in (("native", [elf("readall")]), ("qemu", [QEMU, elf("readall")])):
            results[how] = run(command, f"{path}.{how}", stdin=open(path, "rb"))
            results[f"{how}-pipe"] = run(command, f"{path}.{how}-pipe", pieces=data)
            if open(f"{path}.{how}", "rb").read() != open(f"{path}.wasmtime", "rb").read():
                fails.append(f"readall {size} {how}: the output differs from the Wasmtime host's")
        for how, status in results.items():
            got = open(f"{path}.{how}", "rb").read()
            if not (status == 0 and got == data if size <= LIMIT else
                    status == 1 and LIMIT < len(got) <= LIMIT + 4096 and data.startswith(got)):
                fails.append(f"readall {size} {how}: status {status}, {len(got)} bytes")
    want("readall stdin directory wasmtime", wasmtime(f"{out}/dir.wasmtime", stdin="/", wasm="readall"),
         31, f"{out}/dir.wasmtime")
    want("readall stdout /dev/full wasmtime",
         wasmtime(f"{out}/full.wasmtime", stdin=f"{out}/input-4097", stdout="/dev/full", wasm="readall"), 51)
    for how, command in (("native", [elf("readall")]), ("qemu", [QEMU, elf("readall")])):
        want(f"readall stdin directory {how}", run(command, f"{out}/dir.{how}", stdin=os.open(out, os.O_RDONLY)),
             31, f"{out}/dir.{how}")
        want(f"readall stdout /dev/full {how}", run(command, "/dev/full", stdin=open(f"{out}/input-4097", "rb")), 51)
        want(f"readall stdin closed {how}", run(command, f"{out}/closed-in.{how}", close=0), 8, f"{out}/closed-in.{how}")
        want(f"readall stdout closed {how}",
             run(command, "/dev/null", stdin=open(f"{out}/input-4097", "rb"), close=1), 8)

    environs = {"none": [], "two": [b"A=1", b"B=hello"], "empty": [b"E=", b"F==", b"G=a=b"],
                "many": [b"V%d=value%d" % (i, i) for i in range(1, 3001)],
                "long": [b"L%d=" % i + (b"%d" % i) * 120000 for i in range(1, 9)],
                "bytes": [b"X=\xff\xfe\x80", b"\xc3(=\xe2\x82"]}
    for name, env in environs.items():
        path = f"{out}/environ-{name}"
        if name != "bytes":
            want(f"environ {name} wasmtime", wasmtime(path, *[x for v in env for x in ("--env", v)], wasm="environ"),
                 0, path, packed(env))
        case(f"environ {name} native", ["env", "-i", *env, elf("environ")], f"{path}.native", 0, packed(env))
        case(f"environ {name} qemu", ["env", "-i", *env, QEMU, elf("environ")], f"{path}.qemu", 0,
             packed(env))
    raw = [b"", b"NOEQUALS", b"", b"A=1", b"", b"A=1"]
    case("environ raw native", [sys.executable, "tests/linux/execve.py", elf("environ"), "environ", "--", *raw],
         f"{out}/environ-raw", 0, packed(raw))
    arguments = {"argv0": [b"prog"], "empty": [b""], "blanks": [b"prog", b"", b"a", b"", b""],
                 "many": [b"prog"] + [b"arg%d" % i for i in range(1, 3001)],
                 "long": [b"prog"] + [(b"%d" % i) * 120000 for i in range(1, 9)]}
    for name, args in arguments.items():
        path = f"{out}/args-{name}"
        want(f"args {name} wasmtime", wasmtime(path, *[x for a in args for x in ("--arg", a)], wasm="args"),
             0, path, packed(args))
        case(f"args {name} native", args, f"{path}.native", 0, packed(args), executable=elf("args"))
        case(f"args {name} qemu", [QEMU, "-0", args[0], elf("args"), *args[1:]], f"{path}.qemu", 0,
             packed(args))
    case("args none native", [sys.executable, "tests/linux/execve.py", elf("args"), "--"], f"{out}/args-none", 0,
         packed([b""]))

    edges = subprocess.run([sys.executable, "tests/linux/strings-edges.py", f"{out}/edges.txt", out, "p", "", "abc"],
                           capture_output=True, text=True, check=True).stdout
    for line in edges.splitlines():
        name, status = line.split()
        data = open(f"{out}/{name}.want", "rb").read()
        case(f"{name} native", ["p", "", "abc"], f"{out}/{name}.native", int(status), data, executable=elf(name))
        case(f"{name} qemu", [QEMU, "-0", "p", elf(name), "", "abc"], f"{out}/{name}.qemu", int(status),
             data)

    now = time.time()
    for how in ("wasmtime", "native", "qemu"):
        paths = [f"{out}/clockrandom-{i}.{how}" for i in range(4)]
        for path in paths:
            status = (wasmtime(path, wasm="clockrandom") if how == "wasmtime" else
                      run([elf("clockrandom")] if how == "native" else [QEMU, elf("clockrandom")], path))
            if status != 0:
                fails.append(f"{path}: status {status}")
        fails += example(now, paths)
    for name, count, args in (("argv0", 1, [b"sys"]), ("blanks", 1, [b"prog", b"", b"a", b"", b""]),
                              ("empty", 1, [b""]), ("random", 4, [b"sys", b"alpha", b"beta gamma"])):
        open(f"{out}/sys-{name}.want", "wb").write(packed(args, sizes_last=True))
        for how in ("wasmtime", "native", "qemu"):
            paths = [f"{out}/sys-{name}-{i}.{how}" for i in range(count)]
            for path in paths:
                status = (wasmtime(path, *[x for a in args for x in ("--arg", a)], wasm="sys") if how == "wasmtime" else
                          run(args, path, executable=elf("sys")) if how == "native" else
                          run([QEMU, "-0", args[0], elf("sys"), *args[1:]], path))
                if status != 0:
                    fails.append(f"{path}: status {status}")
            fails += sys_runs(now, f"{out}/sys-{name}.want", paths)

    for name, prefix, args, cap, expect in (
            ("environ", ["env", "-i", "A=1", "B=2"], [], 1, []),
            ("args", [], ["x", "y"], 1, []),
            ("clockrandom", [], [], 4096, [("clock", 0), ("clock", 1), ("random", None, 16), ("random", None, 5000)]),
            ("sys", [], ["a", "b"], 4096, [("clock", 0), ("clock", 1), ("random", None, 16)])):
        trace = f"{out}/{name}.strace"
        status = run([*prefix, "strace", "-X", "raw", "-e", "raw=clock_gettime,getrandom", "-o", trace,
                      elf(name), *args], "/dev/null")
        found, _ = calls(elf(name), trace, cap, expect)
        fails += [f"{name} under strace: status {status}"] * (status != 0) + [f"{name} under strace: {f}" for f in found]
    return fails


def main():
    fails = run_cases() if sys.argv[1] == "clocks" else runs(sys.argv[2])
    for f in fails:
        print(f)
    sys.exit(bool(fails))


main()
