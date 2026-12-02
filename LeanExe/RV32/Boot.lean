module

public import LeanExe.RV32.Image

@[expose] public section

/-!
The file of an image that a RISC-V core starts at its first instruction, after the Cortex-M7's
`bootFileOk` of `LeanExe/M7/Boot.lean`.  A file may hold words before the instructions that the
processor reads but does not execute, such as the two words with which the ESP32-C3's ROM selects
the direct boot, so `bootBytes pre is` lays out the words `pre` and then the words of the
instructions `is`, each word's low byte first.  `bootFileOk` compares those bytes with the number
that `file_nat%` reads from a file, forming their number with `natOfBytesPaired` as `fileOk` does.
With `pre` empty, the bytes are those of `imageBytes`.
-/

namespace LeanExe.RV32

/-- The bytes of a file that holds the words `pre` and then the instructions `is`. -/
def bootBytes (pre : List UInt32) (is : List Instr) : List UInt8 :=
  (pre ++ is.map encode).flatMap wordBytes

/-- The generator's result `g` gives a file of the words `pre` and the instructions whose bytes
have the number `n` and the length `len`. -/
def bootFileOk (pre : List UInt32) (g : GenM (List Instr)) (n len : Nat) : Bool :=
  match g with
  | .ok is =>
      LeanExe.FileNat.natOfBytesPaired (bootBytes pre is) == n && (bootBytes pre is).length == len
  | .error _ => false

end LeanExe.RV32
