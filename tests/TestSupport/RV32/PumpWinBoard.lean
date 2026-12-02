module

public import TestSupport.RV32.PumpWinLines
public import TestSupport.RV32.IntBoard

@[expose] public section

/-!
The sliding-window pump's board theorem for every image that passes the kernel's check, after
`int_board_prefix` of `tests/TestSupport/RV32/IntBoard.lean`.  The facts of the step that it
takes come from the kernel's evaluation: the step's bias is 2,048 bytes, and a call of it needs
4,248 bytes of stack, which with the outgoing area of 27 slots fits between the room's end
`0x3FCA4000` and `stackTop`.  `winBoot_init` states the image's initialization as the code of
the list `winAllOps`, the watchdogs' accesses, I2C0's, and those of `winOps`, whose four reads
are the read-modify-writes of `RTC_CNTL_SWD_CONF_REG`, `SYSTEM_PERIP_CLK_EN0_REG`,
`RTC_CNTL_CLK_CONF_REG`, and `SYSTIMER_CONF_REG`.  `winInv_initial` and `win_initial` give the
heap and the memory cap of the module's initial store.

`win_board_prefix` holds for every image whose bytes pass the kernel's check `hk` for the room
`winRoom`.  For every sequence `σ` of the values that device reads return, every number `N` of
windows below `2 ^ 64`, every code map that holds the file's words in flash and the program's
words at `sramCode`, and every state at the direct boot's entry whose memory holds the file's
bytes at the flash's data-bus mapping, the model reaches `sramCode` under `bootPlatform` with the
initialization's accesses, and from there, under `sramPlatform winRoom`, the loop's head with the
accesses `w` of the first `N` windows appended, whose reads take the values of `σ` after the
initialization's four.  The values that `w` writes to UART0's FIFO, followed by a suffix of the
last line, are the lines of `win_lines` for the values that `w` reads from `RNG_DATA_REG`.
-/

namespace TestSupport.RV32.PumpWin

open Wasm LeanExe.Pipeline LeanExe.ProofKit LeanExe.Requests LeanExe.RV32 TestSupport.RV32.Esp32c3
open TestSupport.RV32.Display

/-- The accesses of the image's initialization: the watchdogs', I2C0's, and `winOps`. -/
def winAllOps : List InitOp := wdtOps ++ i2cOps ++ winOps

theorem winBoot_init : winBoot.init = initCode winAllOps := by
  rw [winAllOps, initCode_append, initCode_append]
  rfl

theorem winAllOps_ok : ∀ op ∈ winAllOps, OpOk platform op := by decide

theorem initReads_win : initReads winAllOps = 4 := rfl

/-- The program's bias is 2,048 bytes. -/
theorem win_bias : biasOf winCompiled.module winIndex (winWords winInit) = 2048 := by
  decide +kernel

/-- A call of the step needs 4,248 bytes of stack. -/
theorem win_stackBound : stackBound winCompiled.module winIndex = 4248 := by decide +kernel

theorem win_imports : winCompiled.module.imports = [] := by decide +kernel

theorem winWords_length (s : WinState) : (winWords s).length = 26 := rfl

/-- The heap of `initialHeap` is aligned. -/
theorem winInv_initial :
    WinInv (Verified.initialHeap winCompiled.tables) winCompiled.module.initialStore :=
  ⟨by decide +kernel, nofun, nofun⟩

/-- The heap of `initialHeap` lies at the module's initial store, whose memory cap the compiler
admits. -/
theorem win_initial :
    (Verified.initialHeap winCompiled.tables).At (winCompiled.module.initialStore : Store Unit) ∧
      (winCompiled.module.initialStore : Store Unit).memoryCap winCompiled.module 0 ≤ 65535 := by
  obtain ⟨hAt, hCap, -⟩ := winCompiled.initial
  exact ⟨hAt, hCap⟩

/-- The sliding-window pump on the ESP32-C3 board from reset, for every image whose bytes pass the
kernel's check `hk` for the room `winRoom`: for every sequence `σ` of the values that device reads
return, every number `N` of windows below `2 ^ 64`, every code map that holds the file's words in
flash and the program's words at `sramCode`, and every state at the direct boot's entry whose
memory holds the file's bytes at the flash's data-bus mapping, the model reaches `sramCode` with
the initialization's accesses and then the loop's head with the accesses `w` of the first `N`
windows appended.  The values that `w` writes to UART0's FIFO, followed by a suffix of the last
line, are the lines of the cycles whose reads of `RNG_DATA_REG` in `w` returned `rngIn w`. -/
theorem win_board_prefix {n len : Nat}
    (hk : sramFileOk winBoot winCompiled.module winIndex (winWords winInit) n len winRoom = true)
    (σ : Nat → UInt32) (N : Nat) (hN : N < 2 ^ 64) :
    ∃ prog, genProgram winCompiled.module winIndex (winWords winInit) sramCode (sramEnd winRoom)
        devBase 0 0 udivmod64 = .ok prog ∧
      ∀ code : UInt32 → Option UInt32, Flash code n len → CodeAt code sramCode prog →
      ∀ b : State, Reset entry b → FlashData b n len →
        let w := windows (reqTrace (devBus devBase) winTick winInit (fun j => σ (j + 4))) N
        let lines := cycleLines (cyclePatterns (rngIn (devBus devBase) w))
        ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.trace = initTrace winAllOps σ ∧
          ∃ s, Reach (sramPlatform winRoom) σ code t s ∧ s.pc = winHead winInit ∧
            s.trace = initTrace winAllOps σ ++ w ∧
            ∃ rest, dataOut (devBus devBase) winUart w ++ rest = lines.flatten ∧
              rest <:+ lines.getLastD [] := by
  obtain ⟨prog, hg, -, -, -⟩ := sramFileOk_ok hk
  rw [sramLimitOf_zero, sramHeader_zero] at hg
  refine ⟨prog, hg, fun code hf hcode b hb hd => ?_⟩
  intro w lines
  obtain ⟨prog', hg', t, r, p, tr, rd, hready⟩ := sram_handover (σ := σ) (code := code)
    winAllOps_ok winBoot_init rfl win_noArea (by rw [win_bias])
    (by rw [winWords_length, win_stackBound]; decide) hk hf b hb hd
  rw [hg, Except.ok.injEq] at hg'
  subst hg'
  obtain ⟨hal, hdev, hfit, hstk, hsr⟩ := hready (winCompiled.module.initialStore : Store Unit)
  obtain ⟨s, rs, ps, trs⟩ := main_run (P := sramPlatform winRoom) (σ := σ) (code := code)
    (words := winWords) (tick := winTick) (fun _ => rfl) win_stepCall win_resetOk win_imports hg
    hcode hal win_covered hdev win_initial.1 winInv_initial win_initial.2 winInit rfl t p hfit hstk
    hsr N
  rw [tr, rd] at trs
  exact ⟨t, r, p, tr, s, rs, ps, trs,
    win_lines (devBus devBase) (IntSum.devBus_writeOf_ne devBase) (fun j => σ (j + 4)) N hN⟩

end TestSupport.RV32.PumpWin

#print axioms TestSupport.RV32.PumpWin.win_board_prefix
