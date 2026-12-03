import Verified.Examples.Foreign

/-!
The files of the foreign-call example, and its cases in Talos.  `lake env lean --run
tests/foreign/Emit.lean CASES DIR` writes into `DIR` the C text of the translation of
`compiled.module` (`program.c`), its bridge (`bridge.c`), and the bridge of a binding whose
result type disagrees with the declaration of `toupper` in `ctype.h` (`bad-bridge.c`), which a C
compiler must reject.  It then runs the export `classify` in Talos, with `upperModel` as the
import, on the argument of each line of `CASES`, and fails unless the run returns the line's
result or, for `trap`, traps.
-/

open Verified.Examples.Foreign Verified.Foreign Wasm

def fuel : Nat := 100000

/-- The outcome of `classify` on the word `arg` in Talos: the result word, or `trap`. -/
def talos (arg : UInt64) : Except String String := do
  let some entry := compiled.module.exports.find? (·.name == "classify")
    | throw "the module exports no classify"
  match run fuel compiled.module entry.funcIdx compiled.module.initialStore [.i64 arg]
      { funcs := [upperModel] } with
  | .Success [.i64 result] _ => pure (toString result)
  | .Trap _ _ => pure "trap"
  | _ => throw s!"classify {arg}: the run neither returned one word nor trapped"

def checkCase (line : String) : Except String Unit := do
  match line.splitOn " " with
  | [arg, expected] =>
    let some word := arg.toNat? | throw s!"not a decimal word: {arg}"
    let actual ← talos (UInt64.ofNat word)
    unless actual == expected do
      throw s!"classify {arg}: Talos gives {actual}, the case expects {expected}"
  | _ => throw s!"malformed case: {line}"

def main : List String → IO Unit
  | [cases, dir] => do
    let dir : System.FilePath := dir
    IO.FS.createDirAll dir
    let t ← IO.ofExcept compiled.translation
    IO.FS.writeFile (dir / "program.c") (← IO.ofExcept (programText t compiled.bindings))
    IO.FS.writeFile (dir / "bridge.c") (← IO.ofExcept (bridgeText compiled.bindings))
    IO.FS.writeFile (dir / "bad-bridge.c")
      (← IO.ofExcept (bridgeText [{ upper.binding with result := .long }]))
    let lines := (← IO.FS.lines cases).toList.filter fun line =>
      !line.isEmpty && !line.startsWith "#"
    for line in lines do
      IO.ofExcept (checkCase line)
    IO.println s!"talos: {lines.length} cases"
  | _ => throw (IO.userError "usage: Emit.lean CASES DIR")
