# /// script
# requires-python = ">=3.12"
# ///
"""A stream program answers each line before the next one arrives.  The native executable NATIVE
and the module WASM in the Wasmtime host each get 12 and must reply R1, then -5 and 20 without a
final newline and must reply R2, then the end of the input and must reply R3 and exit with status
0, each reply within 10 s and followed by a newline, with nothing else on either output.
Usage: uv run tests/running-sum/interactive.py NATIVE WASM R1 R2 R3"""
import os
import selectors
import subprocess
import sys

native, wasm, *replies = sys.argv[1:]


def read(process, reply):
    expected = reply.encode() + b"\n"
    received = b""
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        while len(received) < len(expected) and selector.select(10):
            data = os.read(process.stdout.fileno(), len(expected) - len(received))
            if not data:
                break
            received += data
    if received != expected:
        sys.exit(f"{process.args}: expected {expected!r}, received {received!r}")


for command in ([native], ["build/tools/leanexe-wasmtime-host", "run", wasm]):
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as process:
        process.stdin.write(b"12\n")
        process.stdin.flush()
        read(process, replies[0])
        process.stdin.write(b"-5\n20")
        process.stdin.flush()
        read(process, replies[1])
        process.stdin.close()
        read(process, replies[2])
        if process.wait(10) != 0 or process.stdout.read() or process.stderr.read():
            sys.exit(f"{command}: status {process.returncode}, or more output")
