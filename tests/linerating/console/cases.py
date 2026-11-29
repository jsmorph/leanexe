# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Prints, as one JSON object, the inputs of `tests/linerating/linerating.py cases` with the
results of the Python mirror, for the console's tests under Node.

    uv run tests/linerating/console/cases.py [--random N] [--seed S]

The inputs are those of `cases` with the same options: the case lists of `linerating.py`, drawn in
the same order from one `random.Random(S)`.  The object holds the test line's profile table
`ieee738.profile()`, the test grid's table `ieee738.grid_table()`, the WSCC grid's table
`ieee738.wscc_table()`, the WSCC grid's conversion rule `ieee738.WSCC_RULE`, the attack cases with
`ieee738.attack`, and for each of `rate`, `short`, `check`, `checkWscc`, and `assess` the list of
pairs of input words and the result words of `rate_words`, `short_words`, `check_words`, or
`assess_words`.  Every word is a decimal string, since JSON numbers lose precision above 2^53.
"""
import argparse
import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import ieee738
import linerating


def words(ws):
    return [str(w) for w in ws]


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--random", type=int, default=500)
    parser.add_argument("--seed", type=int, default=738)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    out = {"line": words(ieee738.profile()), "grid": words(ieee738.grid_table()),
           "wscc": words(ieee738.wscc_table()), "rule": words(ieee738.WSCC_RULE),
           "attack": [[a, s, w, ieee738.attack(a, s, w)]
                      for a, s, w in linerating.attack_cases(rng, args.random)]}
    for name, cases, mirror in [
            ("rate", linerating.rate_cases(rng, args.random), ieee738.rate_words),
            ("short", linerating.short_cases(rng, args.random), ieee738.short_words),
            ("check", linerating.check_cases(rng, args.random), ieee738.check_words),
            ("checkWscc", linerating.wscc_cases(rng, args.random),
             lambda xs: ieee738.check_words(xs, ieee738.wscc_table())),
            ("assess", linerating.assess_cases(rng, args.random), ieee738.assess_words)]:
        out[name] = [[words(c), words(mirror(c))] for c in cases]
    json.dump(out, sys.stdout)


if __name__ == "__main__":
    main()
