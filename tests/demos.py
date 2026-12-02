# /// script
# requires-python = ">=3.12"
# ///
"""The WASI commands of three demos, Demos/RandomHistogram (histogram), Demos/RandomChoice (choose),
and Demos/ManifestCheck (check), in three runners: the module OUT/command.wasm in the Wasmtime host,
and the AArch64 Linux executable OUT/command.elf natively and under qemu-aarch64.  No run may write
to standard error, a refusal writes nothing and exits with 2, and a run whose standard output is
/dev/full exits with 51.  Outside Wasmtime, a run that appends to a file of 500 spaces under a file
size limit of 512 bytes, with SIGXFSZ ignored, exits with 22 and leaves 12 bytes of digits and
newlines after the spaces.

histogram N writes ten decimal counts that sum to N.  choose N K writes K values in [1, N].  In
Wasmtime with --random-bytes, each case of `fixed` must give the output and status that the demo's
tests/DEMO/Expected.lean computes from `Meets` of its CommandSpec.lean.  check MANIFEST writes the
verdicts of GNU sha256sum -c on a test directory, with FAILED for each name that leaves it.  Under
strace, natively, each run makes only the calls of its function below, with the arguments and
results that it lists, also when strace injects short counts, errors, or stalled writes.

Usage: uv run tests/demos.py histogram|choice|manifest OUT
Needs an AArch64 Linux host, build/tools/leanexe-wasmtime-host, qemu-aarch64, strace, prlimit, and
sha256sum.
"""
import os
import re
import signal
import subprocess
import sys

HOST = "build/tools/leanexe-wasmtime-host"
RUNNERS = ("wasm", "native", "qemu")
fails = []


def check(ok, what):
    if not ok:
        fails.append(what)


def read(path):
    return open(path, "rb").read()


def arg_flags(args):
    return [x for a in args for x in ("--arg", a)]


def run(command, path, err, mode="wb", limit=False):
    """Runs `command` with standard output to the file `path`, opened with `mode`, and standard
    error to `err`, under the file size limit of 512 bytes with SIGXFSZ ignored when `limit`."""
    if limit:
        command = ["prlimit", "--fsize=512", *command]
    with open(path, mode) as out, open(err, "wb") as e:
        return subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, stderr=e,
                              preexec_fn=lambda: signal.signal(signal.SIGXFSZ, signal.SIG_IGN)).returncode


class Runner:
    """A runner of the command PROG: wasm, native, or qemu, with DIRECTORY preopened when given."""

    def __init__(self, how, out, prog, directory=None):
        self.how, self.out, self.prog, self.directory = how, out, prog, directory

    def command(self, args, path):
        if self.how == "wasm":
            return [HOST, *(["--dir", self.directory] if self.directory else []),
                    *arg_flags([self.prog, *args]), "--stdout-file", path, "run", f"{self.out}/command.wasm"]
        command = [f"{self.out}/command.elf", *args]
        if self.how == "qemu":
            command = ["qemu-aarch64", *command]
        if self.directory:
            command = ["bash", "-c", 'exec "$@" 3<"$0"', self.directory, *command]
        return command

    def __call__(self, name, args, path=None, mode="wb", limit=False):
        """Runs the case `name` and returns its status, its output, and its standard error."""
        path = path or f"{self.out}/{self.how}-{name}.stdout"
        err = f"{self.out}/{self.how}-{name}.stderr"
        if self.how == "wasm":
            with open(err, "wb") as e:
                status = subprocess.run(self.command(args, path), stdin=subprocess.DEVNULL, stderr=e).returncode
        else:
            status = run(self.command(args, "-"), path, err, mode, limit)
        return status, (read(path) if path != "/dev/full" else b""), read(err)


def common(go, prog_args):
    """The runs with standard output /dev/full and, outside Wasmtime, under the file size limit."""
    status, _, err = go("full", prog_args, "/dev/full")
    check(status == 51 and not err, f"{go.how} full: status {status}")
    if go.how != "wasm":
        path = f"{go.out}/{go.how}-limited.stdout"
        open(path, "w").write(" " * 500)
        status, data, err = go("limited", prog_args, path, "ab", limit=True)
        check(status == 22 and len(data) == 512 and data[:500] == b" " * 500
              and re.fullmatch(rb"[0-9\n]{12}", data[500:]) and not err, f"{go.how} limited: status {status}")


def refusals(go, cases, want=2):
    for name, args in cases:
        status, data, err = go(name, args)
        check(status == want and not data and not err, f"{go.how} {name}: status {status}, {len(data)} bytes")


def words(*values):
    return b"".join(v.to_bytes(8, "little") for v in values)


def noise(count, x):
    """COUNT bytes, the high bytes of the states that follow X under x <- (25173 x + 13849) mod 65536."""
    out = bytearray()
    for _ in range(count):
        x = (25173 * x + 13849) % 65536
        out.append(x // 256)
    return bytes(out)


def fixed(out, demo, prog, cases):
    """The cases in Wasmtime with --random-bytes against tests/DEMO/Expected.lean."""
    d = f"{out}/fixed"
    os.makedirs(d, exist_ok=True)
    for name, (args, data) in cases.items():
        open(f"{d}/{name}.args", "w").write("\n".join([prog, *args]) + "\n")
        open(f"{d}/{name}.bytes", "wb").write(data)
    subprocess.run(["lake", "env", "lean", "-j1", "--run", f"tests/{demo}/Expected.lean", d, *cases], check=True)
    for name, (args, _) in cases.items():
        with open(f"{d}/{name}.stderr", "wb") as e:
            status = subprocess.run([HOST, *arg_flags([prog, *args]), "--random-bytes", f"{d}/{name}.bytes",
                                     "--stdout-file", f"{d}/{name}.stdout", "run", f"{out}/command.wasm"],
                                    stdin=subprocess.DEVNULL, stderr=e).returncode
        check(status == int(read(f"{d}/{name}.status")) and read(f"{d}/{name}.stdout") == read(f"{d}/{name}.expected")
              and not read(f"{d}/{name}.stderr"), f"fixed {name}: status {status}")


def strace(out, name, args, *options, limit=False, directory=None):
    """Runs the executable under strace and returns its status, its output, and the trace's lines
    after the last execve."""
    trace = f"{out}/strace-{name}.trace"
    command = ["strace", *options, "-o", trace, *(["prlimit", "--fsize=512"] if limit else []),
               f"{out}/command.elf", *args]
    if directory:
        command = ["bash", "-c", 'exec "$@" 3<"$0"', directory, *command]
    path = f"{out}/strace-{name}.stdout"
    if limit:
        open(path, "w").write(" " * 500)
    status = run(command, path, f"{out}/strace-{name}.stderr", "ab" if limit else "wb")
    lines = open(trace).read().splitlines()
    last = max(i for i, line in enumerate(lines) if line.startswith("execve("))
    return status, read(path), [line for line in lines[last + 1:] if not line.startswith(("+++", "---"))]


def names(lines):
    return {line.split("(")[0] for line in lines}


RAW = re.compile(r"^(getrandom|write)\(([^)]*)\)\s+=\s+(-?(?:0x[0-9a-f]+|[0-9]+))")


def raw(lines, *calls):
    """The calls CALLS, getrandom and write unless given, of a trace with raw arguments, as (name,
    arguments..., result)."""
    calls = calls or ("getrandom", "write")
    found = []
    for line in lines:
        m = RAW.match(line)
        if m and m[1] in calls:
            found.append((m[1], *(int(x, 0) for x in m[2].split(",")), int(m[3], 0)))
        elif line.startswith(tuple(f"{c}(" for c in calls)):
            fails.append(f"an unread line {line}")
    return found


def counts(data, n):
    lines = data.split(b"\n")
    return (lines[-1] == b"" and len(lines) == 11 and all(re.fullmatch(rb"0|[1-9][0-9]*", x) for x in lines[:-1])
            and sum(int(x) for x in lines[:-1]) == n)


def histogram(out):
    fixed(out, "random-histogram", "histogram", {
        "residues": (["12"], words(0, 1, 0x13, 2**64 - 1, 2**63, 2**63 - 1, 2**63 + 1, 2**64 - 2, 0x64,
                                   2**32 - 1, 2**32, 3)),
        "noise-1025": (["1025"], noise(8200, 1)), "noise-512": (["512"], noise(4196, 2)),
        "short": (["513"], noise(4103, 3)), "empty": (["1"], b""), "refused": (["abc"], b"")})
    for how in RUNNERS:
        go = Runner(how, out, "histogram")
        common(go, ["1000"])
        refusals(go, [("none", []), ("zero", ["0"]), ("letters", ["abc"]), ("negative", ["-5"]),
                      ("plus", ["+5"]), ("overflow", ["99999999999999999999"])])
        for name, n, args in [(str(n), n, [str(n)]) for n in (1, 9, 10, 512, 513, 1000, 1000000)] + [
                ("zeros", 7, ["007"]), ("extra", 5, ["5", "extra"])]:
            status, data, err = go(name, args)
            check(status == 0 and counts(data, n) and not err, f"{how} {name}: status {status}")
    status, data, lines = strace(out, "1000", ["1000"], "-e", "raw=getrandom")
    check(status == 0 and names(lines) == {"exit_group", "getrandom", "write"}, f"strace 1000: status {status}")
    check([c[2:] for c in raw(lines, "getrandom")] == [(4096, 0, 4096), (3904, 0, 3904)],
          "strace 1000: the getrandom calls")
    check([(int(m[1]), int(m[2])) for m in re.finditer(r"^write\(1, .*, (\d+)\)\s+=\s+(-?\d+)", "\n".join(lines), re.M)]
          == [(len(data), len(data))], "strace 1000: the writes")
    status, data, lines = strace(out, "short", ["1000"], "-e", "raw=getrandom", "-e", "inject=getrandom:retval=100:when=1")
    first = data.split(b"\n")[0]
    check(status == 0 and counts(data, 1000) and int(first or 0) >= 12, f"strace short: status {status}")
    g = [c[1:] for c in raw(lines, "getrandom")]
    check(len(g) == 3 and g[0][1:] == (4096, 0, 100) and g[1] == (g[0][0] + 100, 3996, 0, 3996)
          and g[2] == (g[0][0], 3904, 0, 3904), f"strace short: the getrandom calls {g}")
    status, _, lines = strace(out, "limited", ["1000"], limit=True)
    w = [(int(m[1]), int(m[2])) for m in re.finditer(r"^write\(1, .*, (\d+)\)\s+=\s+(-?\d+)", "\n".join(lines), re.M)]
    check(status == 22 and len(w) == 2 and w[0][1] == 12 and w[1] == (w[0][0] - 12, -1)
          and any("EFBIG" in line for line in lines), f"strace limited: status {status}, writes {w}")
    status, _, lines = strace(out, "letters", ["abc"])
    check(status == 2 and names(lines) == {"exit_group"}, f"strace letters: status {status}")


def chosen(data, n, k):
    lines = data.split(b"\n")
    return (lines[-1] == b"" and len(lines) == k + 1
            and all(re.fullmatch(rb"[1-9][0-9]*", x) and int(x) <= n for x in lines[:-1]))


def passes(lines, size):
    """Checks the getrandom and write calls of a run of choose and returns the order of its calls,
    g for a getrandom and the count of each write.  Every getrandom passes the first's address,
    4,096 bytes, and flags 0, and returns 4,096.  Each pass makes at most one write, of descriptor
    1 from the output buffer's address, which offers at least one byte and returns its count, and
    the writes' results sum to the output's size."""
    order, draw, buffer, taken, total = [], None, None, None, 0
    for c in raw(lines):
        if c[0] == "getrandom":
            draw = draw or c[1]
            check(c[1:] == (draw, 4096, 0, 4096), f"the call {c}")
            taken = 0
            order.append("g")
        else:
            fd, address, count, result = c[1:]
            buffer = buffer or address
            check(fd == 1 and count >= 1 and result == count and taken == 0 and address == buffer, f"the call {c}")
            taken = result
            total += result
            order.append(str(count))
    check(total == size, f"writes of {total} bytes for an output of {size}")
    return " ".join(order)


def choice(out):
    cases = {
        "die": (["6", "10"], words(0, 1, 2, 3, 4, 2**64 - 1, 2**64 - 5, 5, 6) + noise(4024, 4)),
        "half": (["9223372036854775809", "300"],
                 words(2**63 - 2, 2**63 - 1, 2**63, 2**64 - 1, 0, 2**63 + 1) + noise(8144, 5)),
        "third": (["6148914691236517206", "50"],
                  words(0x5555555555555553, 0x5555555555555554, 0x5555555555555555, 0x5555555555555556,
                        0xaaaaaaaaaaaaaaab, 0xaaaaaaaaaaaaaaac, 2**64 - 1, 0) + noise(4032, 6)),
        "largest": (["18446744073709551615", "4"], words(0, 2**64 - 1, 1, 2**64 - 2, 2**63 - 1) + bytes(4056)),
        "one": (["1", "600"], noise(8192, 7)), "noise": (["1000", "2000"], noise(16384, 8)),
        "cap": (["6", "1"], bytes(12288)), "cap-values": (["6", "200"], (words(4, 5, 6) + bytes(4072)) * 4),
        "short": (["6", "1000"], noise(4196, 9)), "empty": (["6", "1"], b""), "refused": (["0", "5"], b"")}
    fixed(out, "random-choice", "choose", cases)
    half, largest = 2**63 + 1, 2**64 - 1
    for how in RUNNERS:
        go = Runner(how, out, "choose")
        common(go, ["6", "1000"])
        refusals(go, [("none", []), ("alone", ["6"]), ("zero-n", ["0", "5"]), ("zero-k", ["5", "0"]),
                      ("letters-n", ["abc", "5"]), ("letters-k", ["5", "abc"]), ("negative", ["-5", "5"]),
                      ("plus", ["5", "+5"]), ("overflow-n", ["18446744073709551616", "5"]),
                      ("overflow-k", ["5", "99999999999999999999"])])
        for name, n, k, args in (("one", 1, 10, ["1", "10"]), ("one-million", 1, 10**6, ["1", "1000000"]),
                                 ("die", 6, 1000, ["6", "1000"]), ("half", half, 10**5, [str(half), "100000"]),
                                 ("largest", largest, 1000, [str(largest), "1000"]), ("zeros", 7, 3, ["007", "3"]),
                                 ("extra", 6, 5, ["6", "5", "extra"]), ("million", 6, 10**6, ["6", "1000000"]),
                                 ("half-million", half, 10**6, [str(half), "1000000"]),
                                 ("largest-million", largest, 10**6, [str(largest), "1000000"])):
            status, data, err = go(name, args)
            check(status == 0 and chosen(data, n, k) and not err, f"{how} {name}: status {status}")
            if name in ("one-million", "million"):
                check(set(data.split()) == {b"%d" % v for v in range(1, n + 1)}, f"{how} {name}: the values")
    status, data, lines = strace(out, "die", ["6", "1000"], "-e", "raw=getrandom,write")
    check(status == 0 and chosen(data, 6, 1000) and names(lines) == {"exit_group", "getrandom", "write"}
          and passes(lines, len(data)) == "g 1024 g 976", f"strace die: status {status}")
    calls = raw(lines)
    draw = next(c[1] for c in calls if c[0] == "getrandom")
    buffer = next(c[2] for c in calls if c[0] == "write")
    status, data, lines = strace(out, "largest", [str(largest), "100000"], "-e", "raw=getrandom,write")
    check(status == 0 and chosen(data, largest, 100000) and names(lines) == {"exit_group", "getrandom", "write"},
          f"strace largest: status {status}")
    passes(lines, len(data))
    status, _, lines = strace(out, "limited", ["6", "1000"], "-e", "raw=getrandom,write", limit=True)
    check(status == 22 and [c[1:] for c in raw(lines) if c[0] == "write"] == [(1, buffer, 1024, 12),
                                                                           (1, buffer + 12, 1012, -1)]
          and any("EFBIG" in line for line in lines), f"strace limited: status {status}")
    status, data, lines = strace(out, "cap", ["6", "1000"], "-e", "raw=getrandom,write",
                                 "-e", "inject=getrandom:retval=4096")
    check(status == 77 and not data and names(lines) == {"exit_group", "getrandom"}
          and raw(lines) == [("getrandom", draw, 4096, 0, 4096)] * 10, f"strace cap: status {status}")
    status, data, lines = strace(out, "short", ["6", "1000"], "-e", "raw=getrandom,write",
                                 "-e", "inject=getrandom:retval=100:when=1")
    check(status == 0 and chosen(data, 6, 1000) and names(lines) == {"exit_group", "getrandom", "write"}
          and raw(lines) == [("getrandom", draw, 4096, 0, 100), ("getrandom", draw + 100, 3996, 0, 3996),
                             ("write", 1, buffer, 1000, 1000), ("getrandom", draw, 4096, 0, 4096),
                             ("write", 1, buffer, 1000, 1000)], f"strace short: status {status}")
    status, data, lines = strace(out, "stalled", ["6", "1"], "-e", "raw=getrandom,write", "-e", "inject=write:retval=0")
    calls = raw(lines)
    check(status == 78 and not data and len(calls) == 4 and calls[0][2:] == (4096, 0, 4096)
          and calls[1:] == [("write", 1, calls[1][2], 2, 0)] * 3, f"strace stalled: status {status}, {calls}")
    status, _, lines = strace(out, "letters", ["abc", "5"])
    check(status == 2 and names(lines) == {"exit_group"}, f"strace letters: status {status}")


def manifest(out):
    d, outside = f"{out}/dir", f"{os.path.abspath(out)}/outside"
    os.makedirs(f"{d}/sub")
    os.makedirs(outside)
    files = {"a.txt": b"hello\n", "empty": b"", "name with spaces": b"abc", "big.bin": os.urandom(5242897),
             "changed.txt": b"original\n"}
    for name, data in files.items():
        open(f"{d}/{name}", "wb").write(data)
    open(f"{outside}/secret.txt", "wb").write(b"secret\n")
    os.symlink("a.txt", f"{d}/inside-link")
    os.symlink("../outside/secret.txt", f"{d}/outside-link")
    sha = {name: subprocess.run(["sha256sum", f"{d}/{name}"], capture_output=True, text=True, check=True).stdout.split()[0]
           for name in files}
    secret = subprocess.run(["sha256sum", f"{outside}/secret.txt"], capture_output=True, text=True).stdout.split()[0]
    open(f"{d}/changed.txt", "wb").write(b"originaL\n")
    a = sha["a.txt"]
    open(f"{d}/good.sha256", "w").write(f"{a}  a.txt\n{sha['empty']}  empty\n{sha['name with spaces']}  name with spaces\n"
                                        f"{sha['big.bin']} *big.bin\n{a}  sub/../a.txt\n{a}  inside-link")
    open(f"{d}/mixed.sha256", "w").write(f"{a}  a.txt\n{sha['changed.txt']}  changed.txt\n{a}  missing.txt\n"
                                         f"{secret}  ../outside/secret.txt\n{secret}  {outside}/secret.txt\n"
                                         f"{secret}  outside-link\n{sha['big.bin']}  big.bin\n")
    open(f"{d}/malformed.sha256", "w").write(f"{a}  a.txt\n{a} a.txt\n")
    open(f"{d}/empty.sha256", "w").write("")
    open(f"{outside}/manifest.sha256", "wb").write(read(f"{d}/good.sha256"))
    expected = {}
    for name, want in (("good", 0), ("mixed", 1)):
        gnu = subprocess.run(["sha256sum", "-c", f"{name}.sha256"], cwd=d, capture_output=True, text=True)
        check(gnu.returncode == want, f"sha256sum -c {name}.sha256: status {gnu.returncode}")
        lines = []
        for line in gnu.stdout.replace(": FAILED open or read\n", ": FAILED\n").splitlines():
            file, verdict = line.rsplit(": ", 1)
            leaves = file.startswith("../") or file == f"{outside}/secret.txt" or file == "outside-link"
            check(verdict == "OK" or not leaves, f"sha256sum -c finds {file} {verdict}")
            lines.append(f"{file}: {'FAILED' if leaves else verdict}\n")
        expected[name] = "".join(lines).encode()
    check(expected["good"].count(b": OK\n") == 6, "sha256sum -c does not find every line of good.sha256 OK")
    for name in ("malformed", "empty"):
        gnu = subprocess.run(["sha256sum", "-c", "--strict", f"{name}.sha256"], cwd=d, capture_output=True)
        check(gnu.returncode == 1, f"sha256sum -c --strict {name}.sha256: status {gnu.returncode}")
    for how in RUNNERS:
        go = Runner(how, out, "check", d)
        for name, want in (("good", 0), ("mixed", 1)):
            status, data, err = go(name, [f"{name}.sha256"])
            check(status == want and data == expected[name] and not err, f"{how} {name}: status {status}")
        for want, cases in ((1, [("malformed", ["malformed.sha256"]), ("empty-manifest", ["empty.sha256"]),
                                 ("no-argument", []), ("two-arguments", ["good.sha256", "mixed.sha256"])]),
                            (44, [("missing-manifest", ["absent.sha256"])]),
                            (63, [("outside-manifest", ["../outside/manifest.sha256"])])):
            refusals(go, cases, want)
        status, _, err = go("full", ["good.sha256"], "/dev/full")
        check(status == 51 and not err, f"{how} full: status {status}")
    for name, want in (("good", 0), ("mixed", 1)):
        status, data, lines = strace(out, name, [f"{name}.sha256"], "-s", "4096", directory=d)
        check(status == want and data == expected[name], f"strace {name}: status {status}")
        held = None
        for line in lines:
            call = line.split("(")[0]
            check(call in ("openat", "openat2", "read", "statx", "close", "write", "exit_group"), f"strace {name}: {line}")
            if call in ("openat", "openat2"):
                check(held is None, f"strace {name}: an open with descriptor {held} held: {line}")
                m = re.search(r"\) += (\d+)$", line)
                held = m[1] if m else None
            elif call in ("read", "statx", "close"):
                check(line.split("(")[1].split(",")[0].split(")")[0] == held, f"strace {name}: {line}")
                held = None if call == "close" else held
        check(held is None, f"strace {name}: descriptor {held} left open")
        opens = [line for line in lines if line.startswith("openat(")]
        check(len(opens) == 1 and re.match(r'openat\(3, "\.", O_RDONLY\|(O_CLOEXEC\|O_DIRECTORY|O_DIRECTORY\|O_CLOEXEC)\) *= \d',
                                           opens[0]), f"strace {name}: the startup's openat {opens}")
        for line in lines:
            if line.startswith("openat2("):
                check(re.match(r'openat2\(3, "[^"]*", \{flags=O_RDONLY\|O_CLOEXEC, resolve=[A-Z_|]*\}, 24\) = ', line)
                      and "RESOLVE_BENEATH" in line and "RESOLVE_NO_MAGICLINKS" in line, f"strace {name}: {line}")
            if line.startswith("statx("):
                check(re.match(r'statx\(\d+, "", AT_STATX_SYNC_AS_STAT\|AT_EMPTY_PATH, STATX_ALL, ', line),
                      f"strace {name}: {line}")
            if line.startswith("write("):
                check(line.startswith("write(1, "), f"strace {name}: {line}")
        if name == "mixed":
            for leaving in ("../outside/secret.txt", f"{outside}/secret.txt", "outside-link"):
                check(any(line.startswith(f'openat2(3, "{leaving}", ') and " = -1 EXDEV " in line for line in lines),
                      f"strace mixed: the openat2 of {leaving} does not fail with EXDEV")
    good = expected["good"]
    for name, inject, want, data in (("read-failed", "read:error=EIO:when=3", 1, good.replace(b": OK\n", b": FAILED\n", 1)),
                                     ("again-3", "openat2:error=EAGAIN:when=1..3", 0, good),
                                     ("again-4", "openat2:error=EAGAIN:when=1..4", 29, b""),
                                     ("close-failed", "close:error=EIO:when=2", 29, b""),
                                     ("stalled", "write:retval=0", 77, b"")):
        status, got, lines = strace(out, name, ["good.sha256"], "-e", f"inject={inject}", directory=d)
        check(status == want and got == data and not read(f"{out}/strace-{name}.stderr"),
              f"strace {name}: status {status}")
        if name == "again-3":
            check(sum(line.startswith('openat2(3, "good.sha256", ') and " = -1 EAGAIN " in line for line in lines) == 3,
                  "strace again-3: the manifest's opens are not three EAGAIN and a descriptor")
        if name == "again-4":
            check(sum(line.startswith("openat2(") for line in lines) == 4, "strace again-4: four openat2 calls")
        if name == "stalled":
            writes = [line for line in lines if line.startswith("write(")]
            check(len(writes) == 11 and all(re.match(r'write\(1, "a\.txt: OK\\n", 10\) *= 0', line) for line in writes),
                  "strace stalled: the writes are not 11 offers of a.txt's line")


{"histogram": histogram, "choice": choice, "manifest": manifest}[sys.argv[1]](sys.argv[2])
for f in fails:
    print(f)
sys.exit(bool(fails))
