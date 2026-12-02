module

public import TestSupport.RV32.IntBoard
public import TestSupport.RV32.SramParts

@[expose] public section

/-!
The kernel's check of the integer sum's image for the ESP32-C3, `int-sram-esp32c3.bin`, which
`rv32-windows image int-sram-esp32c3` writes, and the board theorem over that file.  The check
elaborates in the directory of the image, so that `file_nat%` and `file_size%` read it, and no
build target includes this file.

The kernel checks the file in parts, the declarations below, which `sramFileOk_parts` joins:
`int_reached` and `int_biasOk` check once the literal facts that the other parts take, the
functions `intFns` that calls reach from the step, function 15, their call targets
`intTargets`, and the bias 2,048; `int_head` checks the magic, the boot code, and the zeros before
the program; `int_main`, `int_step`, `int_fns`, `int_glyph`, `int_fns2`, and `int_tail` check the
program's words from `sramProgOffset`, `main`, the step's function, the functions in three
groups, and the trap stubs with `udivmod64` and the reset routine.  The parts evaluate the
generator on `intCompiled.moduleStated`, which `intCompiled.module_eq_stated` equates with the
module, so that the kernel neither computes the module's literal pool nor the functions' flags
again.

`int_board` is `int_board_prefix` of `tests/TestSupport/RV32/IntBoard.lean` with the file check
discharged.
-/

namespace TestSupport.RV32.IntFile

open LeanExe.RV32 LeanExe.Requests TestSupport.RV32.Esp32c3 TestSupport.RV32.IntSum

def intBytes : Nat := file_nat% "int-sram-esp32c3.bin"
def intSize : Nat := file_size% "int-sram-esp32c3.bin"

/-- The functions that calls reach from the step, the step first. -/
def intFns : List Nat := [15, 2, 7, 8, 14, 3, 13, 6, 10, 11, 12, 5, 4, 9]

/-- The functions that the reached functions' calls name, in the order of `callTargets`. -/
def intTargets : List Nat :=
  [2, 7, 8, 2, 7, 8, 2, 2, 14, 14, 3, 13, 13, 2, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 6, 3, 3, 2, 3, 3,
    3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 5, 4, 10, 9, 10, 11]

/-- The sizes of the functions of `intFns` in instructions. -/
def intSizes : List Nat :=
  [14141, 33, 1909, 997, 735, 111, 643, 1222, 897, 173, 204, 4163, 1159, 877]

theorem int_reached :
    reachedOk intCompiled.moduleStated 15 intFns intTargets = true := by
  decide +kernel

theorem int_biasOk :
    biasOk intCompiled.moduleStated (intWords intInit) intFns intTargets 2048 = true := by
  decide +kernel

theorem int_head :
    sramHeadOk intBoot (mainSize (intWords intInit) 2048 + intSizes.sum + 240 / 4) intBytes =
      true := by
  decide +kernel

theorem int_main :
    mainPartOk intCompiled.moduleStated 15 (intWords intInit) sramCode devBase 2048 intFns
      intSizes udivmod64 intBytes sramProgOffset = true := by
  decide +kernel

theorem int_step :
    functionsPartOk intCompiled.moduleStated (intWords intInit) sramCode sramLimit 0 0 2048 intFns
      intTargets intSizes intBytes sramProgOffset 0 1 = true := by
  decide +kernel

theorem int_fns :
    functionsPartOk intCompiled.moduleStated (intWords intInit) sramCode sramLimit 0 0 2048 intFns
      intTargets intSizes intBytes sramProgOffset 1 11 = true := by
  decide +kernel

theorem int_glyph :
    functionsPartOk intCompiled.moduleStated (intWords intInit) sramCode sramLimit 0 0 2048 intFns
      intTargets intSizes intBytes sramProgOffset 11 12 = true := by
  decide +kernel

theorem int_fns2 :
    functionsPartOk intCompiled.moduleStated (intWords intInit) sramCode sramLimit 0 0 2048 intFns
      intTargets intSizes intBytes sramProgOffset 12 14 = true := by
  decide +kernel

theorem int_tail :
    tailPartOk (intWords intInit) 2048 intSizes udivmod64 intBytes sramProgOffset 240 = true := by
  decide +kernel

theorem int_lengths :
    intSizes.length = (fnsOf intCompiled.moduleStated intFns).length ∧
      4 * (mainSize (intWords intInit) 2048 + intSizes.sum) + 240 ≤ sramCodeSize ∧
      intSize = sramProgOffset + (4 * (mainSize (intWords intInit) 2048 + intSizes.sum) + 240) ∧
      intBytes < 256 ^ intSize := by
  decide +kernel

/-- The file holds the bytes of the integer sum's image. -/
theorem int_file :
    sramFileOk intBoot intCompiled.module 15 (intWords intInit) intBytes intSize = true := by
  rw [intCompiled.module_eq_stated]
  exact sramFileOk_parts (room := sramCodeSize) int_head int_reached int_biasOk int_main
    int_lengths.1
    (functionsPartOk_append int_step (functionsPartOk_append int_fns
      (functionsPartOk_append int_glyph int_fns2)))
    int_tail int_lengths.2.1 int_lengths.2.2.1 int_lengths.2.2.2

/-- The integer sum on the ESP32-C3 board from reset, over the image file: for every sequence `σ`
of the values that device reads return, every number `N` of windows below `2 ^ 64`, every code
map that holds the file's words in flash and the program's words at `sramCode`, and every state
at the direct boot's entry whose memory holds the file's bytes at the flash's data-bus mapping,
the model reaches `sramCode` with the initialization's accesses and then the loop's head with the
accesses `w` of the first `N` windows appended.  The bytes that `w` writes to `UART_FIFO_REG`
begin the replies to the complete lines of the bytes that it reads there, the replies not yet
written are a suffix of the last line's reply, and after one more window the parser's state is
that of `feedAll` over the bytes read and the display words are `numLine` of its count and
sum. -/
theorem int_board (σ : Nat → UInt32) (N : Nat) (hN : N < 2 ^ 64) :
    ∃ prog, genProgram intCompiled.module 15 (intWords intInit) sramCode sramLimit devBase 0 0
        udivmod64 = .ok prog ∧
      ∀ code : UInt32 → Option UInt32, Flash code intBytes intSize → CodeAt code sramCode prog →
      ∀ b : State, Reset entry b → FlashData b intBytes intSize →
        let w := windows (reqTrace (devBus devBase) intTick intInit (fun j => σ (j + 2))) N
        let bs := (dataIn (devBus devBase) intUart w).map UInt64.toUInt8
        let replies := (specRun (0, 0) (completeLines bs)).map replyOf
        let st := (reqRun intTick intInit (fun j => σ (j + 2)) (N + 1)).state
        ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.trace = initTrace intOps σ ∧
          ∃ s, Reach sramPlatform σ code t s ∧ s.pc = intHead ∧
            s.trace = initTrace intOps σ ++ w ∧
            dataOut (devBus devBase) intUart w <+: replies.flatten ∧
            (st.acc = (feedAll (Acc.start 0 0) bs).1 ∧
              (st.l2a, st.l2b) = numLine 0x4E st.acc.count ∧
              (st.l3a, st.l3b) = numLine 0x53 st.acc.sum) ∧
            ∃ rest, dataOut (devBus devBase) intUart w ++ rest = replies.flatten ∧
              rest <:+ replies.getLastD [] :=
  int_board_prefix int_file σ N hN

end TestSupport.RV32.IntFile

#print axioms TestSupport.RV32.IntFile.int_file
#print axioms TestSupport.RV32.IntFile.int_board
