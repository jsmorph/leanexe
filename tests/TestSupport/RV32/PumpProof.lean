module

public import TestSupport.RV32.Pump
public import Demos.Pump.StepProof
public import LeanExe.RV32.Proof.Main

@[expose] public section

/-!
The windows of the pump's step on the ESP32-C3, `pumpTick` of `tests/TestSupport/RV32/Pump.lean`.
A window whose request read `UART_FIFO_REG`, `pend` 1, receives the byte that the read returned.
`pumpTick_byte` states that a byte other than LF moves the line reader by `readByte` and keeps the
counts, and `pumpTick_lf` that an LF keeps the counts and the reader and marks the line's end
`lf`.  While `lf` is set, a window in which the display's driver is inside an I2C transaction
keeps the counts, the reader, and the stop flag and reads no input (`pumpTick_wait`), and the first
window in which the driver is between transactions computes the line: `pumpTick_line` states that
it sets the counts, the stop flag, and the output line from `lineDone` of the counts and the
reader's state, and `pumpTick_line_digits` that, from the counts of a histogram `h` and the
reader's state after the bytes of a line of the pattern `p` with fewer lines than the bound, the
counts become those of `observe h p` and the output line is that of `digits (observe h p)`.
`lineDone_invalid` and `lineDone_bound` of `Demos/Pump/StepProof.lean` give the error lines.

`pumpTick_other` states that every window without a received byte or a line's end keeps the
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
    (pumpTick s v).1 = { s with pend := 0, lf := 1 } ∧ (pumpTick s v).2 = readReq 7 := by
  simp [pumpTick, taken, received, h1, hv]

theorem pumpTick_byte (s : PumpState) (v : UInt64) (h1 : s.pend = 1) (hv : v &&& 255 ≠ 10) :
    (pumpTick s v).1 = { s with pend := 0, rd := readByte s.rd (v &&& 255) } ∧
      (pumpTick s v).2 = readReq 7 := by
  simp [pumpTick, taken, received, h1, hv]

/-- The window that computes a line: with the line's end marked and the driver between
transactions, the step takes the counts, the stop flag, and the output line from `lineDone`. -/
theorem pumpTick_line (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) (hl : s.lf = 1)
    (hb : between (taken s v).disp = true) :
    (pumpTick s v).1.c0 = (lineDone lineBound s.c0 s.c1 s.rd).1 ∧
      (pumpTick s v).1.c1 = (lineDone lineBound s.c0 s.c1 s.rd).2.1 ∧
      (pumpTick s v).1.stop = (lineDone lineBound s.c0 s.c1 s.rd).2.2.1 ∧
      (pumpTick s v).1.out = (lineDone lineBound s.c0 s.c1 s.rd).2.2.2 ∧
      (pumpTick s v).1.rd = 0 ∧ (pumpTick s v).1.lf = 0 ∧ (pumpTick s v).1.busy = 1 ∧
      (pumpTick s v).1.pend = 0 ∧ (pumpTick s v).2 = readReq 7 := by
  have e1 : (taken s v).pend = s.pend := by unfold taken; split <;> rfl
  have e2 : (taken s v).lf = s.lf := by unfold taken; split <;> rfl
  have e3 : (taken s v).c0 = s.c0 := by unfold taken; split <;> rfl
  have e4 : (taken s v).c1 = s.c1 := by unfold taken; split <;> rfl
  have e5 : (taken s v).rd = s.rd := by unfold taken; split <;> rfl
  have hp : ((taken s v).pend == 1) = false := by rw [e1]; simpa using h1
  simp only [pumpTick, hp, Bool.false_eq_true, ↓reduceIte, e2, hl, beq_self_eq_true, hb,
    Bool.and_self, Bool.true_and, finishLine, e3, e4, e5]
  simp

/-- The window that computes the line of the pattern `p`, from the counts of a histogram `h` and
the reader's state after the line's bytes, with fewer lines than the bound: the counts become those
of `observe h p` and the output line is that of `digits (observe h p)`. -/
theorem pumpTick_line_digits (s : PumpState) (v : UInt64) (h : Histogram) {bs : List UInt64}
    {p : Pattern} (h1 : s.pend ≠ 1) (hl : s.lf = 1) (hb : between (taken s v).disp = true)
    (hc0 : s.c0 = countWord h 0) (hc1 : s.c1 = countWord h 4) (hrd : s.rd = bs.foldl readByte 0)
    (hp : linePattern bs = some p) (hn : lines h < 250) :
    (pumpTick s v).1.c0 = countWord (observe h p) 0 ∧
      (pumpTick s v).1.c1 = countWord (observe h p) 4 ∧ (pumpTick s v).1.stop = 0 ∧
      (pumpTick s v).1.out = UInt64.ofNat (digits (observe h p)) <<< 8 := by
  obtain ⟨a0, a1, a2, a3, -⟩ := pumpTick_line s v h1 hl hb
  rw [hc0, hc1, hrd, lineDone_line h (show lineBound.toNat ≤ 65535 by decide)
    (by rw [show lineBound.toNat = 250 from rfl]; exact hn) hp] at a0 a1 a2 a3
  exact ⟨a0, a1, a2, a3⟩

/-- A window while the line's end waits for the driver: the step keeps the counts, the reader,
the stop flag, and the mark, and it reads no input. -/
theorem pumpTick_wait (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) (hl : s.lf = 1)
    (hb : between (taken s v).disp = false) :
    (pumpTick s v).1.c0 = s.c0 ∧ (pumpTick s v).1.c1 = s.c1 ∧ (pumpTick s v).1.rd = s.rd ∧
      (pumpTick s v).1.stop = s.stop ∧ (pumpTick s v).1.lf = 1 ∧ (pumpTick s v).1.pend ≠ 1 := by
  revert hb
  simp only [pumpTick, displayTurn, taken]
  repeat' split
  all_goals simp_all [two_add_rd]

/-- A window that writes: with an output line pending, no line's end waiting, and room in the
transmit FIFO, the step writes the output line's byte at its position to `UART_FIFO_REG` and moves
to the next byte. -/
theorem pumpTick_write (s : PumpState) (v : UInt64) (h0 : s.pend = 0) (hl : s.lf = 0)
    (hb : s.busy = 1) (hroom : (v >>> 16) &&& 0x3FF < 120) :
    (pumpTick s v).2 = writeReq 0 (outByte s.out (s.out &&& 255)) ∧
      (pumpTick s v).1 = { s with
        pend := 4, out := s.out + 1,
        busy := if (s.out &&& 255) + 1 == outLen s.out then 0 else 1 } := by
  simp [pumpTick, taken, h0, hl, hb, hroom]

/-- Every window without a received byte or a line's end keeps the counts, the reader, the stop
flag, and the output line but for its position. -/
theorem pumpTick_other (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) (hl : s.lf = 0) :
    (pumpTick s v).1.c0 = s.c0 ∧ (pumpTick s v).1.c1 = s.c1 ∧ (pumpTick s v).1.rd = s.rd ∧
      (pumpTick s v).1.stop = s.stop ∧
      ((pumpTick s v).1.out = s.out ∨ (pumpTick s v).1.out = s.out + 1) := by
  simp only [pumpTick, displayTurn, taken]
  repeat' split
  all_goals simp_all

/-- After an error line, the step reads only UART0's status and the driver's registers: no window
reads `UART_FIFO_REG`. -/
theorem pumpTick_stop (s : PumpState) (v : UInt64) (h1 : s.pend ≠ 1) (hs : s.stop = 1)
    (hl : s.lf = 0) :
    (pumpTick s v).1.pend ≠ 1 ∧ (pumpTick s v).1.stop = 1 ∧ (pumpTick s v).1.lf = 0 := by
  simp only [pumpTick, displayTurn, taken]
  repeat' split
  all_goals simp_all [two_add_rd]

/-- The pump's step has an area and its module's globals start at 4096 and three zeros, so the
reset routine leads to `startHeap 4096` from every store with a heap at it. -/
theorem pump_resetOk : LeanExe.RV32.ResetOk pumpCompiled.module pumpIndex
    (fun heap _ => heap = LeanExe.RV32.startHeap 4096) (fun _ _ => True) :=
  LeanExe.RV32.resetOk_start (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end TestSupport.RV32.Pump
