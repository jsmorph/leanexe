# Review of the statements

A fresh agent reviewed the statements of the six families of this request against [the request](request.txt), from the specification files and the statements of the main and master theorems without their proofs or programs.  It first wrote its own reading of each function from the request and C17 Annex F, then compared each statement with that reading, and named wrong programs that a statement would still accept.

The review found that `SinCosTheorem.sincos_eq` is the equation that the request asks for, with `Trig.sin` and `Trig.cos`, and that `sincos_master` carries the same bounds as `Trig.sin_master` and `Trig.cos_master`.  Those bounds of one step do not fix `sin ±0 = ±0` or `cos ±0 = 1` exactly, which C17 F.10.1 states; the gap belongs to the Trig family's statements, and `sincos_eq` makes `sincos` meet whatever those statements state.  The review recorded it as no issue relative to the request.
