module

public import TestSupport.RV32.Windows
public import TestSupport.RV32.SifiveWindows
public import TestSupport.RV32.Sifive
public import TestSupport.RV32.SifiveSigned
public import TestSupport.RV32.SifiveDelim
public import TestSupport.RV32.SifiveGw
public import TestSupport.RV32.SifiveBms
public import TestSupport.RV32.Esp32c3Oled
public import TestSupport.RV32.IntSum
public import TestSupport.RV32.PumpRun
public import TestSupport.RV32.OledNack
public import TestSupport.RV32.PumpWinRun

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
`SifiveBms` beside it, and the ESP32-C3's direct-boot images of the echo of `esp32Tick`
(`echo-esp32c3`) and of the diagnostic program (`diag-esp32c3`) from
`tests/TestSupport/RV32/Esp32c3.lean`, and of the display's probe (`probe-esp32c3`) and the display
(`oled-esp32c3`) and of the last line (`num-esp32c3`, and `num-sram-esp32c3` through I2C0 and run
from SRAM) from `tests/TestSupport/RV32/Esp32c3Oled.lean`, of the integer sum
(`int-sram-esp32c3`) from `tests/TestSupport/RV32/IntSum.lean`, of the test of the display's
restart (`nack-sram-esp32c3`) from `tests/TestSupport/RV32/OledNack.lean`, and of the pump's
posterior (`pump-esp32c3`, and `pump-bound-esp32c3` from the counts of 249 lines) from
`tests/TestSupport/RV32/Pump.lean`, and of the pump's posterior over a window with its input on a
timer (`pumpwin-esp32c3`) from `tests/TestSupport/RV32/PumpWin.lean`.
`rv32-windows pump INPUT OUTPUT LIMIT [C0 C1]` runs the pump's image on the bytes of INPUT for at
most LIMIT steps, from the counts C0 and C1 when given, with the run of
`tests/TestSupport/RV32/PumpRun.lean`, writes the bytes written to UART0 to OUTPUT, and prints the
counts of the run and the display's lines.  `rv32-windows pumpwin OUTPUT RNGS CYCLES START TICK
SEED LIMIT` runs the window's image for CYCLES cycles with the run of
`tests/TestSupport/RV32/PumpWinRun.lean`, the timer's count from START advancing by TICK at each
update and the generator from SEED, writes the bytes written to UART0 to OUTPUT and the random
numbers read to RNGS, and prints the counts of the run.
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

open TestSupport.RV32.PumpRun in
/-- The run of the pump's image on the bytes of `input` from `s0`, with its output written to
`output`. -/
def pumpReport (input output : String) (limit : Nat) (s0 : TestSupport.RV32.Pump.PumpState) :
    IO UInt32 := do
  let bytes ← IO.FS.readBinFile input
  match run s0 bytes.data limit with
  | .error e =>
      IO.println s!"rv32-windows: pump: {e}"
      return 1
  | .ok c =>
      IO.FS.writeBinFile output (ByteArray.mk c.output)
      for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
        IO.println s!"rv32-windows: pump: {k}: {lo} to {hi} instructions"
      IO.println (s!"rv32-windows: pump: a program of {c.instrs} instructions, {c.windows} " ++
        s!"windows, {c.steps} steps, main's entry after {c.entry} steps, {c.output.size} " ++
        s!"bytes written for {bytes.size}")
      IO.println (s!"rv32-windows: pump: {c.lines.size} windows that compute a line, the last " ++
        s!"of {c.lines.back?.getD 0} instructions, the most {c.lines.foldl max 0}")
      IO.println (s!"rv32-windows: pump: the longest gap between two chunks of an I2C " ++
        s!"transaction: {c.maxGap} instructions")
      IO.println (s!"rv32-windows: pump: the area's bytes up to {c.areaTop}, the stack's " ++
        s!"down to {(TestSupport.RV32.Esp32c3.stackTop - c.minSp).toNat} bytes below its top")
      match c.final with
      | some g =>
          let l1 := lineText TestSupport.RV32.Pump.l1a TestSupport.RV32.Pump.l1b
          let l2 := lineText g.l2a 0x20202020
          let l3 := lineText g.l3a g.l3b
          IO.println s!"rv32-windows: pump: display \"{l1}\" \"{l2}\" \"{l3}\""
      | none => pure ()
      return 0

open TestSupport.RV32.PumpWinRun in
/-- The run of the sliding-window image for `cycles` cycles, with the timer's count from `start`
advancing by `tick` at each update and the generator from `seed`, with its UART0 output written to
`output` and the random numbers, one per line, to `rngFile`. -/
def winReport (output rngFile : String) (cycles start tick : Nat) (seed : UInt32) (limit : Nat) :
    IO UInt32 := do
  match run TestSupport.RV32.PumpWin.winInit cycles start tick seed limit with
  | .error e =>
      IO.println s!"rv32-windows: pumpwin: {e}"
      return 1
  | .ok c =>
      IO.FS.writeBinFile output (ByteArray.mk c.output)
      IO.FS.writeFile rngFile (String.intercalate "\n" (c.rngs.toList.map toString) ++ "\n")
      for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
        IO.println s!"rv32-windows: pumpwin: {k}: {lo} to {hi} instructions"
      IO.println (s!"rv32-windows: pumpwin: a program of {c.instrs} instructions, {c.windows} " ++
        s!"windows, {c.steps} steps, main's entry after {c.entry} steps, " ++
        s!"{c.output.size} bytes written")
      IO.println (s!"rv32-windows: pumpwin: {c.cycles.size} windows that compute a cycle, " ++
        s!"the most {c.cycles.foldl max 0} instructions")
      IO.println (s!"rv32-windows: pumpwin: the longest gap between two chunks of an I2C " ++
        s!"transaction: {c.maxGap} instructions")
      IO.println (s!"rv32-windows: pumpwin: the stack down to " ++
        s!"{(TestSupport.RV32.Esp32c3.stackTop - c.minSp).toNat} bytes below its top")
      match c.final with
      | some g =>
          let l1 := lineText TestSupport.RV32.PumpWin.l1a TestSupport.RV32.PumpWin.l1b
          let l2 := lineText g.l2a 0x20202020
          let l3 := lineText g.l3a g.l3b
          IO.println s!"rv32-windows: pumpwin: display \"{l1}\" \"{l2}\" \"{l3}\""
      | none => pure ()
      return 0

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
  | ["image", "nack-sram-esp32c3", file] =>
      writeImage "nack-sram-esp32c3" file TestSupport.RV32.Esp32c3Oled.nackImage
        TestSupport.RV32.Esp32c3Oled.nackHead
  | ["image", "pump-esp32c3", file] =>
      writeImage "pump-esp32c3" file
        (TestSupport.RV32.Pump.pumpImage TestSupport.RV32.Pump.pumpInit)
        (TestSupport.RV32.Pump.pumpHead TestSupport.RV32.Pump.pumpInit)
  | ["image", "pump-bound-esp32c3", file] =>
      writeImage "pump-bound-esp32c3" file
        (TestSupport.RV32.Pump.pumpImage TestSupport.RV32.Pump.pumpBoundInit)
        (TestSupport.RV32.Pump.pumpHead TestSupport.RV32.Pump.pumpBoundInit)
  | ["pump", input, output, limit] =>
      match limit.toNat? with
      | some l => pumpReport input output l TestSupport.RV32.Pump.pumpInit
      | none => usage
  | ["pump", input, output, limit, c0, c1] =>
      match limit.toNat?, c0.toNat?, c1.toNat? with
      | some l, some a, some b =>
          pumpReport input output l
            { TestSupport.RV32.Pump.pumpInit with c0 := a.toUInt64, c1 := b.toUInt64 }
      | _, _, _ => usage
  | ["image", "pumpwin-esp32c3", file] =>
      writeImage "pumpwin-esp32c3" file
        (TestSupport.RV32.PumpWin.winImage TestSupport.RV32.PumpWin.winInit)
        (TestSupport.RV32.PumpWin.winHead TestSupport.RV32.PumpWin.winInit)
  | ["pumpwin", output, rngFile, cycles, start, tick, seed, limit] =>
      match cycles.toNat?, start.toNat?, tick.toNat?, seed.toNat?, limit.toNat? with
      | some c, some s, some t, some e, some l => winReport output rngFile c s t e.toUInt32 l
      | _, _, _, _, _ => usage
  | ["echo"] => report echoProg 2000000
  | ["gateway"] => report (gwProg 6) 100000000
  | ["crc", pages] =>
      match pages.toNat? with
      | some n => if n = 0 then usage else report (crcProg n) 2000000
      | none => usage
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
  | _ => usage
where
  usage : IO UInt32 := do
    IO.eprintln ("usage: rv32-windows echo | gateway | crc PAGES | bounds [NAME] | " ++
      "image NAME FILE | pump INPUT OUTPUT LIMIT [C0 C1] | " ++
      "pumpwin OUTPUT RNGS CYCLES START TICK SEED LIMIT")
    return 2
