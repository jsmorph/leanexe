module

public import Demos.Euler.Cases
public import Examples.Shape.Cases
public meta import Demos.Euler.Cases
public meta import Examples.Shape.Cases

@[expose] public section

/-!
The module cases of `euler` and of `shapes`, one line per case, which `make module-case-lines`
writes to `build/module-cases.txt`.  `make module-cases` runs them on the verified `euler` and
`sums` modules in Wasmtime, and `make native-verified` on their translations to C.
-/

def main : IO Unit := do
  Demos.Euler.cases
  Examples.Shape.cases
