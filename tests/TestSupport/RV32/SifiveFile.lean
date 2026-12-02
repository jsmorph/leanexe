module

public import TestSupport.RV32.Sifive

@[expose] public section

/-!
The kernel's check of the image of the echo of `sifiveTick` for QEMU's `sifive_e` that
`rv32-windows image echo-sifive` writes.  `tests/baremetal/rv32-qemu.sh` elaborates this file in
the directory of the image, so that `file_nat%` and `file_size%` read it, and no build target
includes it.  The kernel evaluates `bootProgram` on `sifiveTick`'s module and index and the
initial state 3, with the image's layout, and checks that the file's bytes are those of the
instructions.
-/

namespace TestSupport.RV32.SifiveFile

open LeanExe.RV32 TestSupport.RV32.Sifive

def echoBytes : Nat := file_nat% "echo-sifive.bin"
def echoSize : Nat := file_size% "echo-sifive.bin"

/-- The file holds the bytes of the echo's image. -/
theorem echo_file : fileOk echoProgram echoBytes echoSize = true := by
  decide +kernel

#print axioms echo_file

end TestSupport.RV32.SifiveFile
