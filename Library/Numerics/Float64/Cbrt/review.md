# Review of the statements

A fresh agent reviewed the statements of the six families of this request against [the request](request.txt), from the specification files and the statements of the main and master theorems without their proofs or programs.  It first wrote its own reading of each function from the request and C17 Annex F, then compared each statement with that reading, and named wrong programs that a statement would still accept.

The review found that `Spec.cbrtR` is the real cube root, `sign v · |v| ^ (1/3)` with `Real.rpow` on `|v|`, and that `Spec.Cbrt` matches the request's bound of one step for every finite `x` and C17 F.10.4.1's special values: a zero or an infinity returned and a NaN giving NaN.  The bound admits `cbrt 8 = 2` plus or minus one step and an asymmetry `cbrt (-x) ≠ -cbrt x` within it, which the request's bound allows.  The measured results equal the correctly rounded references on every argument checked.
