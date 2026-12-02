module

public import TestSupport.RV32.Esp32c3

@[expose] public section

/-!
The kernel's check of the image of the echo of `esp32Tick` for the ESP32-C3's direct boot that
`rv32-windows image echo-esp32c3` writes.  The run's script elaborates this file in the directory
of the image, so that `file_nat%` and `file_size%` read it, and no build target includes it.  The
kernel evaluates `bootProgram` on `esp32Tick`'s module and index and the initial state 3, with the
image's layout, and checks that the file's bytes are the two words of the direct boot's magic
followed by those of the instructions.
-/

namespace TestSupport.RV32.Esp32c3File

open LeanExe.RV32 TestSupport.RV32.Esp32c3

def echoBytes : Nat := file_nat% "echo-esp32c3.bin"
def echoSize : Nat := file_size% "echo-esp32c3.bin"

/-- The file holds the bytes of the echo's image. -/
theorem echo_file : directFileOk echoProgram echoBytes echoSize = true := by
  decide +kernel

#print axioms echo_file

end TestSupport.RV32.Esp32c3File
