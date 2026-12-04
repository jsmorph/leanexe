# Review of the statements

A fresh agent reviewed the statements of the six families of this request against [the request](request.txt), from the specification files and the statements of the main and master theorems without their proofs or programs.  It first wrote its own reading of each function from the request and C17 Annex F, then compared each statement with that reading, and named wrong programs that a statement would still accept.

The review found `Spec.Fmod`, `Spec.Remainder`, and `Spec.Remquo` exact and unique: the cases of a finite nonzero `y`, an infinite `y`, and `Spec.Invalid` cover every pair without overlap, the sign of a zero result is that of `x`, and the integer of `remquo` keeps `|n|` modulo `2 ^ 31` with the sign of `x / y`, more than C's three bits.  No wrong program passes the statements, and a `remquo` with wrong quotient bits, or with only three bits, fails them.  The integer 0 where the remainder is a NaN or `y` is infinite is a documented choice, since C17 leaves it unspecified.

The review found that the docstring of `remquo_master` spoke of the low three bits of `|n|` while its statement keeps `|n|` modulo `2 ^ 31`.  The docstring now states `2 ^ 31`, as the specification and the README do.
