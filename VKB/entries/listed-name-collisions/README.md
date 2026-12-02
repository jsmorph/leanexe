# Listed definitions whose names end alike

A `verified_compile` list may name definitions from several namespaces, such as the dispatch functions of the families of a program, and two of them may end in the same component, as `Demos.Scheme.Machine.Numeric.apply` and `Demos.Scheme.Machine.Ports.apply` do.  The command names every declaration that it generates for a listed definition after the last component of the definition's name alone, so two such definitions generate the same names, and the kernel rejects the second definition's declarations.

Keep at most one listed definition for each last component.  Give each further one a name of its own, or mark it `@[inline]` so that the reflector unfolds it at its call sites and generates nothing for it.  The ports family of the Scheme interpreter keeps `Demos.Scheme.Machine.Ports.apply` inline and lists its work under names of its own, such as `Demos.Scheme.Machine.Ports.portCall`, which `Demos.Scheme.Machine.applyPrim` reaches through the inline dispatch.

The module below fails with `(kernel) constant has already been declared 'dupNames.twice.func'`, since both definitions generate `dupNames.twice.func`, and the same module compiles when the second definition is named `double` and listed as such.

```lean
module

public import Verified.Reflect.Command

@[expose] public section

namespace DupNamesA
def twice (x : UInt64) : UInt64 := x + x
end DupNamesA

namespace DupNamesB
def twice (x : UInt64) : UInt64 := 2 * x
end DupNamesB

verified_compile dupNames := [DupNamesA.twice, DupNamesB.twice]
```

The Scheme interpreter's compile in `Demos/Scheme/Verified.lean` lists `Demos.Scheme.Machine.Numeric.apply`, so the dispatch functions of its families of procedures stay inline.
