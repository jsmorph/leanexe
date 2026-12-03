module

public import TestSupport.RV32.SifiveDelim

@[expose] public section

/-!
The kernel's check of the image of the echo of records for QEMU's `sifive_e` that
`rv32-windows image delim-sifive` writes.  `tests/baremetal/rv32-qemu.sh` elaborates this file in
the directory of the image, so that `file_nat%` and `file_size%` read it, and no build target
includes it.  The kernel evaluates `bootProgram` on the step's module and index and its initial
state, with the image's layout, and checks that the file's bytes are those of the instructions.
-/

namespace TestSupport.RV32.SifiveDelimFile

open LeanExe.RV32 TestSupport.RV32.SifiveDelim

def bytes : Nat := file_nat% "delim-sifive.bin"
def size : Nat := file_size% "delim-sifive.bin"

/-- The file holds the bytes of the image. -/
theorem file_ok : fileOk program bytes size = true := by
  decide +kernel

#print axioms file_ok

end TestSupport.RV32.SifiveDelimFile
