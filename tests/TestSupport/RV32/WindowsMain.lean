module

public import TestSupport.RV32.Windows
public import TestSupport.RV32.SifiveWindows
public import TestSupport.RV32.Sifive
public import TestSupport.RV32.SifiveSigned
public import TestSupport.RV32.SifiveDelim
public import TestSupport.RV32.SifiveGw
public import TestSupport.RV32.SifiveBms

@[expose] public section

/-!
The command `rv32-windows` of the runs of the RV32IM back end's programs in the model.
`rv32-windows echo` runs the image of `usart3Tick` from `tests/TestSupport/RV32/Windows.lean` on
the 256 byte values and 44 more, and `rv32-windows gateway` the image of `gwTickUsart3` on six
input records.  Each compares every window's results with native Lean, the echo's output also with
the input with bit 5 of each byte flipped, prints the image's size and bias and the least and the
most instructions of each kind of window, and exits with status 1 on a difference.
`rv32-windows bounds` runs the images for QEMU's `sifive_e` of the echo, the signed step, the echo
of records, the gateway, and the BMS step in the model, as
`tests/TestSupport/RV32/SifiveWindows.lean` describes, with the same checks, prints the bound of
each kind of window beside its least and most instructions, and exits with status 1 when a window
exceeds its kind's bound.  `rv32-windows bounds NAME` runs one of them, for NAME one of `echo`,
`signed`, `delim`, `gateway`, and `bms`.
`rv32-windows image NAME FILE` writes to FILE the image for QEMU's `sifive_e` of the echo of
`sifiveTick` (`echo-sifive`), the signed step (`signed-sifive`), the echo of records
(`delim-sifive`), the gateway (`gateway-sifive`), or the BMS step (`bms-sifive`), from
`tests/TestSupport/RV32/Sifive.lean` and the modules `SifiveSigned`, `SifiveDelim`, `SifiveGw`, and
`SifiveBms` beside it.
-/

open TestSupport.RV32.Windows

def report (P : Prog) (limit : Nat) : IO UInt32 := do
  match runProg P limit with
  | .error e =>
      IO.println s!"rv32-windows: {P.name}: {e}"
      return 1
  | .ok c =>
      for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
        let bound := match c.bounds.get? k with
          | some x => s!", bound {x}"
          | none => ""
        IO.println s!"rv32-windows: {P.name}: {k}: {lo} to {hi} instructions{bound}"
      IO.println (s!"rv32-windows: {P.name}: an image of {c.instrs} instructions with the bias " ++
        s!"{c.bias}, {c.windows} windows, {c.steps} steps, {c.output.size} bytes written for " ++
        s!"{P.input.size} read")
      match P.expected with
      | some want =>
          if c.output ≠ want then
            IO.println s!"rv32-windows: {P.name}: the output differs from the expected bytes"
            return 1
      | none => pure ()
      IO.println s!"rv32-windows: {P.name}: every window agrees with native Lean"
      return 0

/-- Writes the bytes that `g` gives to `file`. -/
def writeImage (name file : String) (g : LeanExe.RV32.GenM (List UInt8)) (head : UInt32) :
    IO UInt32 :=
  match g with
  | .ok bytes => do
      IO.FS.writeBinFile file (ByteArray.mk bytes.toArray)
      IO.println s!"rv32-windows: {name}: {bytes.length} bytes, loop head {head}"
      return 0
  | .error e => do
      IO.eprintln s!"rv32-windows: {name}: {e}"
      return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["image", "echo-sifive", file] =>
      writeImage "echo-sifive" file TestSupport.RV32.Sifive.echoImage
        TestSupport.RV32.Sifive.echoHead
  | ["image", "signed-sifive", file] =>
      writeImage "signed-sifive" file TestSupport.RV32.SifiveSigned.image
        TestSupport.RV32.SifiveSigned.head
  | ["image", "delim-sifive", file] =>
      writeImage "delim-sifive" file TestSupport.RV32.SifiveDelim.image
        TestSupport.RV32.SifiveDelim.head
  | ["image", "gateway-sifive", file] =>
      writeImage "gateway-sifive" file TestSupport.RV32.SifiveGw.image
        TestSupport.RV32.SifiveGw.head
  | ["image", "bms-sifive", file] =>
      writeImage "bms-sifive" file TestSupport.RV32.SifiveBms.image
        TestSupport.RV32.SifiveBms.head
  | ["echo"] => report echoProg 2000000
  | ["gateway"] => report (gwProg 6) 100000000
  | ["bounds"] => do
      let mut status := 0
      for P in sifivePrograms do
        status := max status (← report P 100000000)
      return status
  | ["bounds", name] =>
      match sifivePrograms.find? (·.name == name ++ "-sifive") with
      | some P => report P 100000000
      | none =>
          IO.eprintln s!"rv32-windows: no program {name}"
          return 2
  | _ =>
      IO.eprintln "usage: rv32-windows echo | gateway | bounds [NAME] | image NAME FILE"
      return 2
