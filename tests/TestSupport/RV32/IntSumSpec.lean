module

@[expose] public section

/-!
The specification of the ESP32-C3 board's integer-sum program and its parser on words, without
the program's devices, for `tests/TestSupport/RV32/IntSum.lean` and the proof of `feed_correct` in
`tests/TestSupport/RV32/IntSumProof.lean`.  A line is the bytes before a line feed, `0x0A`,
without one carriage return, `0x0D`, at its end (`stripCR`).  `parseLine` reads a line as an
optional minus sign, `0x2D`, followed by one or more decimal digits, and gives no integer for any
other line.  `clip` maps a negative integer to 0, an integer above 63 to 63, and keeps the others.
`specLine` adds 1 to the count and the clipped integer to the sum modulo 64 for a line that
`parseLine` reads, and keeps both for any other line, and `specRun` runs it over a list of lines,
with each line's verdict and the count and sum after it.

`feed` reads one byte into the parser's state `Acc`, whose phase `ph` is 0 at a line's start, 1
after its minus sign, 2 after a digit, and 3 once the line cannot be an integer, whose `neg` records
the sign, `cr` a carriage return just read, and `val` the digits' value up to 64, at which it stays,
since every larger value clips to 63.  At a line feed it returns 1 and starts the next line with the
new count and sum for an integer, or returns 2 and keeps them for any other line.  `feedAll` runs it
over a list of bytes and lists the verdict, count, and sum at each line feed.
-/

namespace TestSupport.RV32.IntSum

/-! ## The specification -/

/-- Whether the byte `b` is a decimal digit. -/
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- The value of the decimal digits `ds`, the most significant first. -/
def digitsVal (ds : List UInt8) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0

/-- The line `l` without one carriage return at its end. -/
def stripCR (l : List UInt8) : List UInt8 := if l.getLast? = some 13 then l.dropLast else l

/-- The integer of a line: an optional minus sign and one or more decimal digits. -/
def parseLine (l : List UInt8) : Option Int :=
  match stripCR l with
  | 45 :: ds => if ds ≠ [] ∧ ds.all isDigit then some (-(digitsVal ds : Int)) else none
  | ds => if ds ≠ [] ∧ ds.all isDigit then some (digitsVal ds) else none

/-- An integer clipped to [0, 63]. -/
def clip (n : Int) : Nat := if n < 0 then 0 else if 63 < n then 63 else n.toNat

/-- The count and sum after the line `l` from the count and sum `cs`, and whether `l` holds an
integer. -/
def specLine (cs : Nat × Nat) (l : List UInt8) : (Nat × Nat) × Bool :=
  match parseLine l with
  | some n => ((cs.1 + 1, (cs.2 + clip n) % 64), true)
  | none => (cs, false)

/-- The verdict of each line of `ls` with the count and sum after it, from the count and sum
`cs`. -/
def specRun (cs : Nat × Nat) : List (List UInt8) → List (Bool × Nat × Nat)
  | [] => []
  | l :: ls =>
      let (cs', ok) := specLine cs l
      (ok, cs'.1, cs'.2) :: specRun cs' ls

/-! ## The parser on words -/

/-- The parser's state. -/
structure Acc where
  ph : UInt64
  neg : UInt64
  cr : UInt64
  val : UInt64
  count : UInt64
  sum : UInt64
  deriving DecidableEq, Repr

/-- The parser at the start of a line, with the count and sum `c`, `s`. -/
@[inline] def Acc.start (c s : UInt64) : Acc := ⟨0, 0, 0, 0, c, s⟩

/-- The parser after the byte `b`, and 1 at the end of a line that holds an integer, 2 at the end
of any other line, and 0 otherwise. -/
@[inline] def feed (a : Acc) (b : UInt64) : Acc × UInt64 :=
  if b == 10 then
    if a.ph == 2 then
      let v := if a.neg == 1 then 0 else if a.val < 64 then a.val else 63
      (Acc.start (a.count + 1) ((a.sum + v) % 64), 1)
    else (Acc.start a.count a.sum, 2)
  else if a.cr == 1 then ({ a with ph := 3, cr := 0 }, 0)
  else if b == 13 then ({ a with cr := 1 }, 0)
  else if a.ph == 3 then (a, 0)
  else if b == 45 then
    if a.ph == 0 then ({ a with ph := 1, neg := 1 }, 0) else ({ a with ph := 3 }, 0)
  else if 48 ≤ b && b ≤ 57 then
    let v := a.val * 10 + (b - 48)
    ({ a with ph := 2, val := if v < 64 then v else 64 }, 0)
  else ({ a with ph := 3 }, 0)

/-- `feed` over the bytes `bs`, with the verdict, count, and sum at each line's end. -/
def feedAll (a : Acc) : List UInt8 → Acc × List (Bool × Nat × Nat)
  | [] => (a, [])
  | b :: bs =>
      let (a', out) := feed a b.toUInt64
      let (a'', outs) := feedAll a' bs
      (a'', if out == 0 then outs else (out == 1, a'.count.toNat, a'.sum.toNat) :: outs)

end TestSupport.RV32.IntSum
