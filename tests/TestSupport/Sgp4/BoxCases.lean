module

public import Demos.Sgp4.Tle
public import TestSupport.Sgp4.Cases

@[expose] public section

/-! Cases of the enclosing SGP4 module.  `cases` prints the module cases of `sgp4BoxAround` for
`tests/verified/cases.py`.  `boxes` reads lines of the bit patterns `n e incl node argp m bstar t`
and prints the status and the bit patterns of the twelve endpoints that `sgp4BoxAround` returns,
for `tests/sgp4/reference.py`.  `lines` reads groups of three lines, the two lines of an element
set and the bit pattern of a time, and prints the result of `Tle.propagate` at the interval
around that time in the same form. -/

namespace TestSupport.Sgp4.BoxCases

open TestSupport.Host Demos.Sgp4 Library.Numerics.Interval

def interval (i : Interval) : String := s!"{i.status} {i.lo.toBits} {i.hi.toBits}"

def boxText (b : Box) : String :=
  s!"{b.status} {interval b.x} {interval b.y} {interval b.z} {interval b.vx} {interval b.vy} {interval b.vz}"

def boxKind : String :=
  "list:i64," ++ ",".intercalate (List.replicate 6 "i64,f64,f64")

def cases : IO Unit := do
  for (n, e, incl, node, argp, m, bstar) in TestSupport.Sgp4.Cases.elements do
    for t in TestSupport.Sgp4.Cases.times do
      line "sgp4box" "sgp4BoxAround" boxKind [fl n, fl e, fl incl, fl node, fl argp, fl m, fl bstar, fl t]
        (boxText (sgp4BoxAround n e incl node argp m bstar t))

partial def boxes : IO Unit := do
  let stdin ← IO.getStdin
  let rec go : IO Unit := do
    let text ← stdin.getLine
    if text.isEmpty then return
    let words := (text.trimAscii.copy.splitOn " ").filterMap String.toNat?
    match words.map fun w => Float.ofBits (UInt64.ofNat w) with
    | [n, e, incl, node, argp, m, bstar, t] =>
      IO.println (boxText (sgp4BoxAround n e incl node argp m bstar t))
    | _ => throw (IO.userError s!"expected eight words: {text}")
    go
  go

def bytes (text : String) : Array UInt64 :=
  (text.toUTF8.toList.map fun b => b.toUInt64).toArray

partial def lines : IO Unit := do
  let stdin ← IO.getStdin
  let rec go : IO Unit := do
    let line1 ← stdin.getLine
    if line1.isEmpty then return
    let line2 ← stdin.getLine
    let time ← stdin.getLine
    match time.trimAscii.copy.toNat? with
    | some w =>
      let t := around (Float.ofBits (UInt64.ofNat w))
      IO.println (boxText (Tle.propagate (bytes (line1.dropEndWhile (· == '\n')).copy)
        (bytes (line2.dropEndWhile (· == '\n')).copy) t))
    | none => throw (IO.userError s!"expected a time: {time}")
    go
  go

end TestSupport.Sgp4.BoxCases
