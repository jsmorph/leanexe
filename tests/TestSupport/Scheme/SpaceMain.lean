module

public import TestSupport.Scheme.Space

@[expose] public section

/-! The collector's space checks of `TestSupport.Scheme.Space`, which `make space-scheme` runs.
With the arguments `PROGRAM N CAP`, the executable prints the outcome of the program `PROGRAM`
(`tail`, `wrapped`, `symbol`, or `grow`) of `N` iterations in an arena of `CAP` slots instead, for
the measurements of the collector's cost, and with `least PROGRAM N` the program's outcome in 1,024
slots and the least arena that gives it. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let failures ← TestSupport.Scheme.Space.checks
    return if failures == 0 then 0 else 1
  | ["least", name, n] =>
    match TestSupport.Scheme.Space.program name n.toNat! with
    | some src =>
      let b := Demos.Scheme.Semantics.bytes src
      let fuel := TestSupport.Scheme.Space.fuel
      let want := TestSupport.Scheme.Cases.Collector.outcome 1024 fuel b
      IO.println s!"{TestSupport.Scheme.Space.render want}, least arena \
        {TestSupport.Scheme.Cases.Collector.leastArena fuel 1024 b want}"
      return 0
    | none =>
      IO.eprintln s!"scheme-space: unknown program {name}"
      return 2
  | [name, n, cap] =>
    match TestSupport.Scheme.Space.program name n.toNat!, cap.toNat? with
    | some src, some c =>
      let got := TestSupport.Scheme.Cases.Collector.outcome c.toUInt64
        TestSupport.Scheme.Space.fuel (Demos.Scheme.Semantics.bytes src)
      IO.println (TestSupport.Scheme.Space.render got)
      return 0
    | _, _ =>
      IO.eprintln s!"scheme-space: unknown program {name} or arena {cap}"
      return 2
  | _ =>
    IO.eprintln "scheme-space: the arguments are PROGRAM N CAP, least PROGRAM N, or none"
    return 2
