module

public import Library.Numerics.Decimal.Scratch.Program
public meta import Library.Numerics.Decimal.Scratch.Program

@[expose] public section

/-! A native check of `Library.Numerics.Decimal.Scratch.parse64With` and `print64EcmaWith`
against `ParseFloat.parse64` and `PrintFloat.print64Ecma` on the library's cases: each string of
`data/strconv/parse-cases.txt` in its grammar, and each binary64 word of
`data/strconv/print-cases.txt`.  One scratch serves every call, so each call starts from the
words that the calls before it left.  Each result must equal the existing function's, and the
scratch must keep its size.  The check exits with an error at the first difference.  Run with
`lake env lean --run`. -/

namespace TestSupport.Numerics.ScratchAccuracy

open Library.Numerics.Decimal

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

def parseHex (s : String) : Nat := s.foldl (fun v c => 16 * v + hexDigit c) 0

def wordsOfHex (s : String) : Array UInt64 :=
  let cs := s.toList
  ((List.range (cs.length / 2)).map fun i =>
    UInt64.ofNat (16 * hexDigit cs[2 * i]! + hexDigit cs[2 * i + 1]!)).toArray

def main : IO Unit := do
  let mut x : Array UInt64 := Array.replicate Scratch.SIZE.toNat 0
  let mut parsed := 0
  let text ← IO.FS.readFile "data/strconv/parse-cases.txt"
  for row in text.splitOn "\n" do
    if row.isEmpty then continue
    let f := (row.splitOn " ").toArray
    let general := f[0]! == "g"
    let s := wordsOfHex (f[5]?.getD "")
    let r := Scratch.parse64With general x s
    if r.1 != ParseFloat.parse64 general s then
      throw (IO.userError s!"parse64With {row}: {r.1.1} {r.1.2.toNat}")
    if r.2.size != x.size then throw (IO.userError s!"parse64With size {row}")
    x := r.2
    parsed := parsed + 1
  let mut printed := 0
  let cases ← IO.FS.readFile "data/strconv/print-cases.txt"
  for row in cases.splitOn "\n" do
    if row.isEmpty then continue
    let f := (row.splitOn " ").toArray
    if f[0]! != "64" then continue
    let w := UInt64.ofNat (parseHex f[1]!)
    let r := Scratch.print64EcmaWith x w
    let text := r.2.extract Scratch.RX.toNat (Scratch.RX.toNat + r.1.toNat)
    if text != PrintFloat.print64Ecma w then
      throw (IO.userError s!"print64EcmaWith {row}")
    if r.2.size != x.size then throw (IO.userError s!"print64EcmaWith size {row}")
    x := r.2
    printed := printed + 1
  IO.println s!"{parsed} strings and {printed} words: the forms in a scratch equal parse64 and print64Ecma"

end TestSupport.Numerics.ScratchAccuracy

def main : IO Unit := TestSupport.Numerics.ScratchAccuracy.main
