module

public import Demos.Pump.Program
public import Interpreter.Wasm.IEEE64

@[expose] public section

namespace Demos.Pump

abbrev Pattern := Fin 8
abbrev Histogram := Vector Nat 8

def empty : Histogram := Vector.replicate 8 0

def observe (h : Histogram) (r : Pattern) : Histogram :=
  h.set r.val (h[r.val] + 1) r.isLt

def frequency (h : Histogram) (i : Nat) : Nat := h.getD i 0

def factor (i : Nat) : Rat := (leaking[i]!.toInt64.toInt : Rat) / (healthy[i]!.toInt64.toInt : Rat)

/-- Odds after using the first k columns of the histogram, including prior odds 1:9. -/
def odds (h : Histogram) : Nat → Rat
  | 0 => 1 / 9
  | k + 1 => odds h k * factor k ^ frequency h k

def exactPosterior (h : Histogram) : Rat :=
  let o := odds h 8
  o / (1 + o)

/-- Round to four places, with half-way cases rounded upwards. -/
def round4 (q : Rat) : Nat := (10000 * q + 1 / 2).floor.toNat

/-- A finite binary64 endpoint as an exact dyadic rational. -/
def endpoint (x : Float) : Rat :=
  (Wasm.IEEE64.scaledValue x.toBits : Rat) / (2 : Rat) ^ 1074

def countWords (h : Histogram) : Array Int64 := h.toArray.map Int64.ofNat

/-- Accept a floating answer only when its entire enclosure rounds to the same decimal. -/
def certifiedDigits (h : Histogram) : Option Nat :=
  if h.toArray.all (· ≤ 2 ^ 53) then
    let p := posterior (countWords h)
    let low := round4 (endpoint p.lo)
    if p.status == 0 && low == round4 (endpoint p.hi) then some low else none
  else none

def digits (h : Histogram) : Nat :=
  match certifiedDigits h with
  | some n => n
  | none => round4 (exactPosterior h)

def decimal (n : Nat) : String :=
  toString (n / 10000) ++ "." ++ ((toString (10000 + n % 10000)).drop 1).copy

def readPattern (line : String) : Option Pattern :=
  match line with
  | "0,0,0" => some 0 | "0,0,1" => some 1
  | "0,1,0" => some 2 | "0,1,1" => some 3
  | "1,0,0" => some 4 | "1,0,1" => some 5
  | "1,1,0" => some 6 | "1,1,1" => some 7
  | _ => none

def step (h : Histogram) (line : String) : Option (Histogram × String) := do
  let row ← readPattern line
  let next := observe h row
  return (next, decimal (digits next))

end Demos.Pump
