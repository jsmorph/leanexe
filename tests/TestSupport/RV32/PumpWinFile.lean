module

public import TestSupport.RV32.PumpWin
public import TestSupport.RV32.SramParts

@[expose] public section

/-!
The kernel's check of the sliding-window pump's image for the ESP32-C3, `pumpwin-esp32c3.bin`,
which `rv32-windows image pumpwin-esp32c3` writes, in the room `winRoom` without an area.  The
check elaborates in the directory of the image, so that `file_nat%` and `file_size%` read it, and
no build target includes this file.

The kernel checks the file in parts, the declarations below, which `sramFileOk_parts` joins:
`win_reached` and `win_biasOk` check once the literal facts that the other parts take, the
functions `winFns` that calls reach from the step, function 30, their call targets
`winTargets`, and the bias 2,048; `win_head` checks the magic, the boot code, and the zeros before
the program; `win_main`, `win_step`, `win_fns`, `win_fns2`, `win_glyph`, `win_fns3`, and
`win_tail` check the program's words from `sramProgOffset`: `main`, the step's function, the
other functions in four groups, the third of them `glyph` alone, and the trap stubs with
`udivmod64` and the reset routine.  The parts evaluate the generator on
`winCompiled.moduleStated`, which `winCompiled.module_eq_stated` equates with the module.
-/

namespace TestSupport.RV32.PumpWinFile

open LeanExe.RV32 TestSupport.RV32.Esp32c3 TestSupport.RV32.PumpWin

def winBytes : Nat := file_nat% "pumpwin-esp32c3.bin"
def winSize : Nat := file_size% "pumpwin-esp32c3.bin"

/-- The functions that calls reach from the step, the step first. -/
def winFns : List Nat :=
  [30, 7, 8, 3, 2, 25, 26, 20, 29, 27, 21, 22, 17, 6, 24, 23, 19, 11, 12, 14, 28, 5, 4, 18, 15,
    16, 9, 10, 13]

/-- The functions that the reached functions' calls name, in the order of `callTargets`. -/
def winTargets : List Nat :=
  [7, 8, 3, 2, 2, 25, 26, 3, 20, 29, 27, 2, 21, 22, 17, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 3, 3,
    3, 3, 6, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 24, 23, 24, 19, 11, 12, 12, 11, 14,
    28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 5, 4, 18, 15, 11, 16, 11, 9, 9, 9, 9, 9, 9, 9,
    9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 13, 24, 23]

/-- The sizes of the functions of `winFns` in instructions. -/
def winSizes : List Nat :=
  [12104, 1909, 997, 111, 33, 1782, 40, 735, 739, 653, 127, 731, 105, 1222, 897, 877, 986, 432,
    432, 400, 971, 4163, 1159, 173, 324, 324, 98, 96, 461]

theorem win_reached :
    reachedOk winCompiled.moduleStated 30 winFns winTargets = true := by
  decide +kernel

theorem win_biasOk :
    biasOk winCompiled.moduleStated (winWords winInit) winFns winTargets 2048 = true := by
  decide +kernel

theorem win_head :
    sramHeadOk winBoot (mainSize (winWords winInit) 2048 + winSizes.sum + 240 / 4) winBytes =
      true := by
  decide +kernel

theorem win_main :
    mainPartOk winCompiled.moduleStated 30 (winWords winInit) sramCode devBase 2048 winFns
      winSizes udivmod64 winBytes sramProgOffset = true := by
  decide +kernel

theorem win_step :
    functionsPartOk winCompiled.moduleStated (winWords winInit) sramCode (sramEnd winRoom) 0 0
      2048 winFns winTargets winSizes winBytes sramProgOffset 0 1 = true := by
  decide +kernel

theorem win_fns :
    functionsPartOk winCompiled.moduleStated (winWords winInit) sramCode (sramEnd winRoom) 0 0
      2048 winFns winTargets winSizes winBytes sramProgOffset 1 11 = true := by
  decide +kernel

theorem win_fns2 :
    functionsPartOk winCompiled.moduleStated (winWords winInit) sramCode (sramEnd winRoom) 0 0
      2048 winFns winTargets winSizes winBytes sramProgOffset 11 21 = true := by
  decide +kernel

theorem win_glyph :
    functionsPartOk winCompiled.moduleStated (winWords winInit) sramCode (sramEnd winRoom) 0 0
      2048 winFns winTargets winSizes winBytes sramProgOffset 21 22 = true := by
  decide +kernel

theorem win_fns3 :
    functionsPartOk winCompiled.moduleStated (winWords winInit) sramCode (sramEnd winRoom) 0 0
      2048 winFns winTargets winSizes winBytes sramProgOffset 22 29 = true := by
  decide +kernel

theorem win_tail :
    tailPartOk (winWords winInit) 2048 winSizes udivmod64 winBytes sramProgOffset 240 = true := by
  decide +kernel

theorem win_lengths :
    winSizes.length = (fnsOf winCompiled.moduleStated winFns).length ∧
      4 * (mainSize (winWords winInit) 2048 + winSizes.sum) + 240 ≤ winRoom ∧
      winSize = sramProgOffset + (4 * (mainSize (winWords winInit) 2048 + winSizes.sum) + 240) ∧
      winBytes < 256 ^ winSize := by
  decide +kernel

/-- The file holds the bytes of the sliding-window pump's image in the room `winRoom`. -/
theorem win_file :
    sramFileOk winBoot winCompiled.module winIndex (winWords winInit) winBytes winSize winRoom =
      true := by
  rw [winCompiled.module_eq_stated]
  exact sramFileOk_parts (room := winRoom) win_head win_reached win_biasOk win_main
    win_lengths.1
    (functionsPartOk_append win_step (functionsPartOk_append win_fns
      (functionsPartOk_append win_fns2 (functionsPartOk_append win_glyph win_fns3))))
    win_tail win_lengths.2.1 win_lengths.2.2.1 win_lengths.2.2.2

end TestSupport.RV32.PumpWinFile

#print axioms TestSupport.RV32.PumpWinFile.win_file
