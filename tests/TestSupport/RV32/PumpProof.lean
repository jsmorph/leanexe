module

public import TestSupport.RV32.Pump
public import Demos.Pump.StepProof
public import LeanExe.RV32.Proof.Main

@[expose] public section

/-!
The windows of the pump's step on the ESP32-C3, `pumpTick` of `tests/TestSupport/RV32/Pump.lean`.
A window whose request read `UART_FIFO_REG`, `pend` 1, receives the byte that the read returned.
`pumpTick_byte` states that a byte other than LF moves the line reader by `readByte` and keeps the
counts, and `pumpTick_lf` that an LF sets the counts, the stop flag, and the output line from
`lineDone` and clears the reader.  With `lineDone_line` of `Demos/Pump/StepProof.lean`, the counts
of a histogram `h` and the reader's state after the bytes of a line of the pattern `p` become the
counts of `observe h p` and the output line of `digits (observe h p)`; `lineDone_invalid` and
`lineDone_bound` give the error lines.  `pumpTick_other` states that every other window keeps the
counts, the reader, the stop flag, and the output line's value, and `pumpTick_write` that a window
that writes sends byte `pos` of the output line to `UART_FIFO_REG` and moves to the next byte, so
an output line goes out as the bytes of `outByte` from position 0 to `outLen`, which
`outByte_result` gives for a result as `decimalWords` and LF.  `pumpTick_stop` states that after an
error line the step never reads the FIFO.  `pump_resetOk` states that `main`'s reset routine
leads from every store with a heap at it to the heap in which the module starts, `top` at 4096 and
no allocation, the condition `J` of `main_run` for this program.
-/

namespace TestSupport.RV32.Pump

open Demos.Pump TestSupport.RV32.Display LeanExe.Native

theorem two_add_rd (d : Oled) : 2 + d.rd ≠ 1 := by
  intro h
  have h' := congrArg UInt64.toNat h
  have hle : d.rd.toNat ≤ 1 := by
    unfold Oled.rd
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  rw [UInt64.toNat_add] at h'
  simp only [UInt64.reduceToNat] at h'
  omega

theorem pumpTick_lf (s : PumpState) (v : UInt64) (h1 : s.pend = 1) (hv : v &&& 255 = 10) :
    (pumpTick s v).1.c0 = (lineDone lineBound s.c0 s.c1 s.rd).1 ∧
      (pumpTick s v).1.c1 = (lineDone lineBound s.c0 s.c1 s.rd).2.1 ∧
      (pumpTick s v).1.stop = (lineDone lineBound s.c0 s.c1 s.rd).2.2.1 ∧
      (pumpTick s v).1.out = (lineDone lineBound s.c0 s.c1 s.rd).2.2.2 ∧
      (pumpTick s v).1.rd = 0 ∧ (pumpTick s v).1.busy = 1 ∧ (pumpTick s v).1.pend = 0 ∧
      (pumpTick s v).2 = readReq 7 := by
  simp [pumpTick, received, h1, hv]

theorem pumpTick_byte (s : PumpState) (v : UInt64) (h1 : s.pend = 1) (hv : v &&& 255 ≠ 10) :
    (pumpTick s v).1 = { s with pend := 0, rd := readByte s.rd (v &&& 255) } ∧
      (pumpTick s v).2 = readReq 7 := by
  simp [pumpTick, received, h1, hv]

/-- A window that writes: with an output line pending and room in the transmit FIFO, the step
writes the output line's byte at its position to `UART_FIFO_REG` and moves to the next byte. -/
theorem pumpTick_write (s : PumpState) (v : UInt64) (h0 : s.pend = 0) (hb : s.busy = 1)
    (hroom : (v >>> 16) &&& 0x3FF < 120) :
    (pumpTick s v).2 = writeReq 0 (outByte s.out (s.out &&& 255)) ∧
      (pumpTick s v).1 = { s with
        pend := 4, out := s.out + 1,
        busy := if (s.out &&& 255) + 1 == outLen s.out then 0 else 1 } := by
  simp [pumpTick, h0, hb, hroom]

/-- Every window other than one that receives a byte keeps the counts, the reader, the stop flag,
and the output line but for its position. -/
theorem pumpTick_other (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) :
    (pumpTick s v).1.c0 = s.c0 ∧ (pumpTick s v).1.c1 = s.c1 ∧ (pumpTick s v).1.rd = s.rd ∧
      (pumpTick s v).1.stop = s.stop ∧
      ((pumpTick s v).1.out = s.out ∨ (pumpTick s v).1.out = s.out + 1) := by
  simp only [pumpTick, displayTurn]
  repeat' split
  all_goals simp_all

/-- After an error line, the step reads only UART0's status and the driver's registers: no window
reads `UART_FIFO_REG`. -/
theorem pumpTick_stop (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) (hs : s.stop = 1) :
    (pumpTick s v).1.pend ≠ 1 ∧ (pumpTick s v).1.stop = 1 := by
  simp only [pumpTick, displayTurn]
  repeat' split
  all_goals simp_all [two_add_rd]

/-- The pump's step has an area and its module's globals start at 4096 and three zeros, so the
reset routine leads to `startHeap 4096` from every store with a heap at it. -/
theorem pump_resetOk : LeanExe.RV32.ResetOk pumpCompiled.module pumpIndex
    (fun heap _ => heap = LeanExe.RV32.startHeap 4096) (fun _ _ => True) :=
  LeanExe.RV32.resetOk_start (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end TestSupport.RV32.Pump
