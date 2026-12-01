# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Compare every line from the native command with independent rational Bayes updates."""

import selectors
import subprocess
import sys
from fractions import Fraction


HEALTHY = (60, 9, 8, 2, 10, 4, 4, 3)
LEAKING = (15, 5, 4, 4, 20, 8, 8, 36)


def row(pattern):
    return ",".join(f"{pattern:03b}")


def expected(patterns):
    odds = Fraction(1, 9)
    lines = []
    for pattern in patterns:
        odds *= Fraction(LEAKING[pattern], HEALTHY[pattern])
        probability = odds / (1 + odds)
        rounded = int(10000 * probability + Fraction(1, 2))
        lines.append(f"{rounded // 10000}.{rounded % 10000:04d}\n")
    return "".join(lines)


def check(binary, patterns, ending="\n", final_lf=True):
    data = ending.join(map(row, patterns))
    result = subprocess.run(
        [binary], input=data + (ending if final_lf and patterns else ""),
        text=True, capture_output=True, timeout=60, check=True,
    )
    assert result.stdout == expected(patterns), (patterns, result.stdout)
    assert not result.stderr, result.stderr
    return result.stdout.splitlines()


def main(binary):
    assert sum(HEALTHY) == sum(LEAKING) == 100
    check(binary, [])
    assert check(binary, [4, 7, 0]) == ["0.1818", "0.7273", "0.4000"]
    assert check(binary, [0, 1, 7])[-1] == "0.1563"  # Exact tie at 5/32.
    check(binary, list(range(8)), ending="\r\n", final_lf=False)
    replay = [7] * 20 + [0] * 36
    assert check(binary, replay)[-1] == check(binary, replay[::-1])[-1] == "0.0827"
    check(binary, [7] * 310 + [0] * 558)
    for invalid in ("", "1,0", "1,2,0", "1,0,0,0", "1, 0,0", "low,slow,odd"):
        result = subprocess.run(
            [binary], input=f"1,0,0\n{invalid}\n1,1,1\n", text=True,
            capture_output=True, timeout=10,
        )
        assert (result.returncode, result.stdout) == (2, "0.1818\n")
        assert "line 2" in result.stderr
    with subprocess.Popen(
        [binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as process:
        process.stdin.write("0,0,0\n")
        process.stdin.flush()
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(timeout=10), "no output before EOF"
        assert process.stdout.readline() == "0.0270\n"
        process.stdin.close()
        assert process.wait(timeout=10) == 0
    print("Pump replays agree with exact fractions at every prefix.")


if __name__ == "__main__":
    main(sys.argv[1])
