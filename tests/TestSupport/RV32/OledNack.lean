module

public import TestSupport.RV32.Esp32c3Oled

@[expose] public section

/-!
A test of the display driver's restart after an error.  `nackTick` is `numTick` of
`tests/TestSupport/RV32/Esp32c3Oled.lean`, except that the address byte of the first line
transaction after the first drawing, when the driver's `acks` counts 50 chunks and no error, goes to
the absent address `0x3D` (the byte `0x7A`) in place of the display's `0x3C`.  The display does not
acknowledge it, the chunk ends with NACK, and the driver starts again from the bus clear.  The image
`nack-sram-esp32c3` of `tests/TestSupport/RV32/WindowsMain.lean` runs it.
-/

namespace TestSupport.RV32.Esp32c3Oled

open LeanExe.RV32 LeanExe.Native TestSupport.RV32.Esp32c3 TestSupport.RV32.Display

/-- `numTick` with the address byte of the first line transaction after 50 chunks sent to
`0x3D`. -/
def nackTick (s : NumState) (v : UInt64) : NumState × UInt64 :=
  let s := if s.pend == 3 then { s with disp := oledTake s.disp v } else s
  if s.pend == 1 then (numByte s (v &&& 255), readReq 7)
  else if s.pend == 0 && v &&& 0x3FF != 0 then ({ s with pend := 1 }, readReq 0)
  else if s.pend != 0 && s.disp.t &&& 31 == 0 then ({ s with pend := 0 }, readReq 7)
  else if oledIdle s.disp l1a l1b s.l2a s.l2b 0x2020202020202020 0x20202020 then
    ({ s with pend := 0 }, readReq 7)
  else
    let (d, r) := oledTurn s.disp l1a l1b s.l2a s.l2b 0x2020202020202020 0x20202020
    let r := if s.disp.acks == 50 && 10 < s.disp.job && s.disp.t == 0 then writeReq 0x4C07 0x7A
      else r
    ({ s with pend := 2 + d.rd, disp := d }, r)

verified_compile (pages := 1) (cap := 1) nackCompiled := [readReq, writeReq, initCmd,
  TestSupport.RV32.Font5x7.glyph, txByte, hwReq, hwNext, nackTick]

/-- The bytes of the test image, run from SRAM: `nackTick`, function 9 of `nackCompiled.module`,
from `numInit`. -/
def nackImage : GenM (List UInt8) := sramImage numBoot nackCompiled.module 9 (numWords numInit)

/-- The address of the loop's head of the test image's `main`. -/
def nackHead : UInt32 := sramHead nackCompiled.module 9 (numWords numInit)

end TestSupport.RV32.Esp32c3Oled
