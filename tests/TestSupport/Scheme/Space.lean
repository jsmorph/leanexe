module

public import TestSupport.Scheme.Cases.Collector

@[expose] public section

/-! The collector's checks of space on long runs, which the case executable leaves out for their
time.  The tail loop of the design's statement A gives `n` for `n` from 1,000 to 10,000,000 in an
arena of 1,024 slots, and the least arena that completes it is the same for each `n`.  The loop
with its call wrapped in `(+ 0 …)` runs out of space in 1,024 slots at 10,000 iterations. -/

namespace TestSupport.Scheme.Space

open Demos.Scheme.Machine TestSupport.Scheme.Cases.Collector
open Demos.Scheme.Semantics (bytes)

/-- The program `name` of `n` iterations: `tail`, `wrapped`, `symbol`, or `grow`. -/
def program (name : String) (n : Nat) : Option String :=
  if name == "tail" then some (tailLoop n) else if name == "wrapped" then some (wrappedLoop n)
  else if name == "symbol" then some (symbolLoop n) else if name == "grow" then some (growLoop n)
  else none

/-- An outcome's status byte and text. -/
def render (got : List UInt8) : String :=
  s!"status {got.headD 0} {String.fromUTF8! ⟨(got.drop 1).toArray⟩}"

/-- The fuel of the long runs: more than the 320,000,113 steps of the tail loop at 10,000,000
iterations. -/
def fuel : UInt64 := 1000000000

/-- The checks, which print a line on the standard output for each result and a line on the
standard error for each failure, and return the number of failures. -/
def checks : IO UInt32 := do
  let mut failures : UInt32 := 0
  let sizes := [1000, 10000, 100000, 1000000, 10000000]
  let mut least : List (Nat × Option UInt64) := []
  for n in sizes do
    let want := 0 :: bytes (toString n)
    let got := outcome 1024 fuel (bytes (tailLoop n))
    IO.println s!"tail loop {n} in 1024 slots: {render got}"
    if got != want then
      failures := failures + 1
      IO.eprintln s!"scheme space: the tail loop at {n} gives {got} in 1024 slots"
    let a := leastArena fuel 1024 (bytes (tailLoop n)) want
    IO.println s!"tail loop {n}: least arena {a}"
    least := least ++ [(n, a)]
  match least with
  | (_, some a) :: rest =>
    if !rest.all (·.2 == some a) then
      failures := failures + 1
      IO.eprintln s!"scheme space: the least arenas of the tail loop are {least}"
  | _ =>
    failures := failures + 1
    IO.eprintln s!"scheme space: the tail loop has no arena of at most 1024 slots"
  let wrapped := outcome 1024 fuel (bytes (wrappedLoop 10000))
  IO.println s!"wrapped loop 10000 in 1024 slots: {render wrapped}"
  if wrapped != [5] then
    failures := failures + 1
    IO.eprintln s!"scheme space: the wrapped loop at 10000 gives {wrapped} in 1024 slots"
  return failures

end TestSupport.Scheme.Space
