import Verified.Examples.WasiForeign

/-!
The files of the test of `Verified/Examples/WasiForeign.lean`.  `lake env lean --run
tests/foreign/Emit.lean CASES DIR` writes into `DIR` the bridge of the example's C functions
(`bridge.c`), the bridge of a binding of `toupper` whose result type is `long`, which disagrees
with `ctype.h` (`bad-bridge.c`), and for each line `INPUT EXPECTED` of `CASES`, the standard input
of `main`, the bytes of the hexadecimal `INPUT` (`main-K.in`), and its expected output, the text
`EXPECTED` (`main-K.expected`).
-/

open Verified.Examples.WasiForeign Verified.Wasi

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw s!"not a hexadecimal digit: {c}"

def hexBytes : List Char → Except String (List UInt8)
  | [] => pure []
  | high :: low :: rest => do
    pure ((16 * (← hexDigit high) + (← hexDigit low)).toUInt8 :: (← hexBytes rest))
  | _ => throw "an odd number of hexadecimal digits"

def main : List String → IO Unit
  | [cases, dir] => do
    let dir : System.FilePath := dir
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "bridge.c") (← IO.ofExcept (bridgeText functions))
    IO.FS.writeFile (dir / "bad-bridge.c")
      (← IO.ofExcept (bridgeText [{ toupperC with result := .word .long }]))
    let lines := (← IO.FS.lines cases).toList.filter fun line =>
      !line.isEmpty && !line.startsWith "#"
    for (line, k) in lines.zipIdx do
      match line.splitOn " " with
      | [input, expected] =>
        let bytes ← IO.ofExcept (hexBytes (if input == "-" then [] else input.toList))
        IO.FS.writeBinFile (dir / s!"main-{k}.in") ⟨bytes.toArray⟩
        IO.FS.writeFile (dir / s!"main-{k}.expected") expected
      | _ => throw (IO.userError s!"malformed case: {line}")
  | _ => throw (IO.userError "usage: Emit.lean CASES DIR")
