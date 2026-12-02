module

public import TestSupport.RV32.Windows
public import TestSupport.RV32.Sifive
public import TestSupport.RV32.SifiveSigned
public import TestSupport.RV32.SifiveDelim
public import TestSupport.RV32.SifiveGw
public import TestSupport.RV32.SifiveBms
public import TestSupport.RV32.Esp32c3Oled
public import TestSupport.RV32.IntSum

@[expose] public section

/-!
The command `rv32-windows` of the runs of the RV32IM back end's programs in the model.
`rv32-windows echo` runs the image of `usart3Tick` from `tests/TestSupport/RV32/Windows.lean` on
the 256 byte values and 44 more, `rv32-windows gateway` the image of `gwTickUsart3` on six input
records, and `rv32-windows crc PAGES` the image of `crcUsart3Tick` with the setup of an area of
PAGES pages on the bytes of `123456789`.  Each compares every window's results with native Lean, the
echo's output also with the input with bit 5 of each byte flipped and the CRC-32 step's with the
replies that `crc_check` states, prints the image's size and bias, the setup's size and the steps
to `main`'s entry for a program with an area, and the least and the most instructions of each kind
of window, and exits with status 1 on a difference.
`rv32-windows image NAME FILE` writes to FILE the image for QEMU's `sifive_e` of the echo of
`sifiveTick` (`echo-sifive`), the signed step (`signed-sifive`), the echo of records
(`delim-sifive`), the gateway (`gateway-sifive`), or the BMS step (`bms-sifive`), from
`tests/TestSupport/RV32/Sifive.lean` and the modules `SifiveSigned`, `SifiveDelim`, `SifiveGw`, and
`SifiveBms` beside it, and the ESP32-C3's direct-boot images of the echo of `esp32Tick`
(`echo-esp32c3`) and of the diagnostic program (`diag-esp32c3`) from
`tests/TestSupport/RV32/Esp32c3.lean`, and of the display's probe (`probe-esp32c3`) and the display
(`oled-esp32c3`) and of the last line (`num-esp32c3`, and `num-sram-esp32c3` through I2C0 and run
from SRAM) from `tests/TestSupport/RV32/Esp32c3Oled.lean`, and of the integer sum
(`int-sram-esp32c3`) from `tests/TestSupport/RV32/IntSum.lean`.
-/

open TestSupport.RV32.Windows

def report (P : Prog) (limit : Nat) : IO UInt32 := do
  match runProg P limit with
  | .error e =>
      IO.println s!"rv32-windows: {P.name}: {e}"
      return 1
  | .ok c =>
      for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
        IO.println s!"rv32-windows: {P.name}: {k}: {lo} to {hi} instructions"
      IO.println (s!"rv32-windows: {P.name}: an image of {c.instrs} instructions with the bias " ++
        s!"{c.bias}, {c.windows} windows, {c.steps} steps, {c.output.size} bytes written for " ++
        s!"{P.input.size} read")
      if P.pages ≠ 0 then
        IO.println (s!"rv32-windows: {P.name}: a setup of {c.setup} instructions for an area of " ++
          s!"{P.pages} {if P.pages = 1 then "page" else "pages"}, and main's entry after " ++
          s!"{c.entry} steps")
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
  | ["image", "echo-esp32c3", file] =>
      writeImage "echo-esp32c3" file TestSupport.RV32.Esp32c3.echoImage
        TestSupport.RV32.Esp32c3.echoHead
  | ["image", "diag-esp32c3", file] =>
      writeImage "diag-esp32c3" file TestSupport.RV32.Esp32c3.diagImage
        TestSupport.RV32.Esp32c3.entry
  | ["image", "probe-esp32c3", file] =>
      writeImage "probe-esp32c3" file TestSupport.RV32.Esp32c3Oled.probeImage
        TestSupport.RV32.Esp32c3Oled.probeHead
  | ["image", "oled-esp32c3", file] =>
      writeImage "oled-esp32c3" file TestSupport.RV32.Esp32c3Oled.oledImage
        TestSupport.RV32.Esp32c3Oled.oledHead
  | ["image", "num-esp32c3", file] =>
      writeImage "num-esp32c3" file TestSupport.RV32.Esp32c3Oled.numImage
        TestSupport.RV32.Esp32c3Oled.numHead
  | ["image", "num-sram-esp32c3", file] =>
      writeImage "num-sram-esp32c3" file TestSupport.RV32.Esp32c3Oled.numSramImage
        TestSupport.RV32.Esp32c3Oled.numSramHead
  | ["image", "int-sram-esp32c3", file] =>
      writeImage "int-sram-esp32c3" file TestSupport.RV32.IntSum.intImage
        TestSupport.RV32.IntSum.intHead
  | ["echo"] => report echoProg 2000000
  | ["gateway"] => report (gwProg 6) 100000000
  | ["crc", pages] =>
      match pages.toNat? with
      | some n => if n = 0 then usage else report (crcProg n) 2000000
      | none => usage
  | _ => usage
where
  usage : IO UInt32 := do
    IO.eprintln "usage: rv32-windows echo | gateway | crc PAGES | image NAME FILE"
    return 2
