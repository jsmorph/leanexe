# Names of library functions that core also defines

The entry applies when a definition outside the library calls a function of `Library.Numerics.Float64` by a short name after `open Library.Numerics.Float64`, and the short name is also a declaration of Lean's core.  `Pow.pow` is such a name: core's class `Pow` has the method `Pow.pow`, and the instance on `Float` is `Float.pow`, an opaque definition that native code runs as the C library's `pow`.  Inside `open Library.Numerics.Float64`, `Pow.pow x y` elaborates without an error or a warning as the class's method, and not as `Library.Numerics.Float64.Pow.pow`.

Write the library's function by its full name, `Library.Numerics.Float64.Pow.pow`, or call `Library.Numerics.Float64.Pow.powWith` with the tables, whose short name `Pow.powWith` names no declaration of core.  Confirm the choice in the generated C of the module, `.lake/build/ir/` followed by the module's path, which calls `lp_leanexe_Library_Numerics_Float64_Pow_powWith` for the library's function and no Lean function at all for `Float.pow`.

The mistake is hard to see: the C library's `pow` and the library's function agree on almost every input, and the accuracy theorems of the library do not apply to the result.  A check by `decide +kernel` of a term that calls `Float.pow` gets stuck, since `Float.pow` has no body, and the error message shows the stuck term with the short name `Pow.pow`.

`Demos.Scheme.Semantics.Flonum.result` names the function in full and says why in the docstring of `Demos/Scheme/Semantics/Float.lean`.  The journal of the Scheme demo, `Demos/Scheme/devnotes.md`, section "Track C: binary64 floating point", records the input of `TestSupport.Numerics.WorstCases.pow` on which the two functions differed by one representable step.
