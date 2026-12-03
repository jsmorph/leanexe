module

public import TestSupport.RV32.PumpWin
public import Demos.Pump.WindowProof
public import LeanExe.RV32.Proof.Main

@[expose] public section

/-!
The windows of the sliding-window pump's step, `winTick` of `tests/TestSupport/RV32/PumpWin.lean`.
A cycle starts in the window whose request read the timer's low word, when the word has passed the
deadline: the next window, whose request read `RNG_DATA_REG`, draws the cycle's pattern from the
number read and pushes it into the ring (`winTick_draw`).  No other window changes the ring, the
number of cycles, or the last pattern and condition (`winTick_keep`).  The first window after it in
which the display's driver is between I2C transactions computes the posterior over the ring
(`winTick_finish`), and every other window keeps it (`winTick_dig`).  A window that writes sends
byte `pos` of the cycle's line (`winTick_write`).

`winTick_cycle` states, with `ringOf_push` of `Demos/Pump/WindowProof.lean`, that the draw keeps
the ring the ring of the patterns drawn so far, and `winTick_posterior`, with `windowDigits_eq`,
that the posterior that the step computes from the ring of the patterns `ps` is `digits` of the
histogram of the last 32 patterns of `ps`, that is `round4 (exactPosterior ...)`.
`windowDigits_conditional` turns it into the rounded conditional probability of a leak given those
patterns.  The theorems hold for every value that the timer's and the generator's registers
return.

The program has no area: no function that calls reach from the step accesses memory or a global
(`win_noArea`), and the step's generated allocation bound is 0 (`winTick_bound`).  `win_stepCall`
is the step's call fact that `main_run` takes, from `winCompiled.winTick.aligned`, with the heap's
alignment as the invariant between windows, and `win_resetOk` the reset routine's, a `JALR` alone
in a program without an area.
-/

namespace TestSupport.RV32.PumpWin

open Demos.Pump TestSupport.RV32.Display LeanExe.Native

theorem taken_pend (s : WinState) (v : UInt64) : (taken s v).pend = s.pend := by
  unfold taken; split <;> rfl

/-- The window after the generator's read: the cycle's number, condition, and pattern, and the
pattern in the ring. -/
theorem winTick_draw (s : WinState) (v : UInt64) (h4 : s.pend = 4) :
    (winTick s v).1 = drawn s v ∧ (winTick s v).2 = readReq 7 := by
  simp [winTick, taken, h4]

/-- Every window but the one after the generator's read keeps the ring, the number of cycles, and
the last pattern and condition. -/
theorem winTick_keep (s : WinState) (v : UInt64) (h4 : s.pend ≠ 4) :
    (winTick s v).1.r0 = s.r0 ∧ (winTick s v).1.r1 = s.r1 ∧ (winTick s v).1.len = s.len ∧
      (winTick s v).1.n = s.n ∧ (winTick s v).1.pat = s.pat ∧ (winTick s v).1.cond = s.cond := by
  simp only [winTick, displayTurn, taken, finished, drawn]
  repeat' split
  all_goals simp_all

/-- The window that computes a cycle's posterior: with the cycle waiting and the driver between
transactions, the posterior is `windowDigits` over the ring, and the cycle's line becomes pending
from its first byte. -/
theorem winTick_finish (s : WinState) (v : UInt64) (h1 : s.pend ≠ 1) (h2 : s.pend ≠ 2)
    (h3 : s.pend ≠ 3) (h4 : s.pend ≠ 4) (hl : s.lf = 1) (hb : between (taken s v).disp = true) :
    (winTick s v).1.dig = windowDigits s.r0 s.r1 s.len ∧ (winTick s v).1.lf = 0 ∧
      (winTick s v).1.busy = 1 ∧ (winTick s v).1.pos = 0 := by
  have e1 : ((taken s v).pend == 1) = false := by rw [taken_pend]; simpa using h1
  have e2 : ((taken s v).pend == 2) = false := by rw [taken_pend]; simpa using h2
  have e3 : ((taken s v).pend == 3) = false := by rw [taken_pend]; simpa using h3
  have e4 : ((taken s v).pend == 4) = false := by rw [taken_pend]; simpa using h4
  have el : (taken s v).lf = s.lf := by unfold taken; split <;> rfl
  have er : (taken s v).r0 = s.r0 ∧ (taken s v).r1 = s.r1 ∧ (taken s v).len = s.len := by
    unfold taken; split <;> exact ⟨rfl, rfl, rfl⟩
  simp only [winTick, e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte, el, hl, beq_self_eq_true,
    hb, Bool.and_self, finished, er.1, er.2.1, er.2.2]
  simp

/-- Every window without a waiting cycle keeps the posterior. -/
theorem winTick_dig (s : WinState) (v : UInt64) (hl : s.lf = 0) :
    (winTick s v).1.dig = s.dig := by
  simp only [winTick, displayTurn, taken, finished, drawn]
  repeat' split
  all_goals simp_all

/-- A window that writes: with UART0's status read, no cycle waiting, a line pending, and room in
the transmit FIFO, the step writes byte `pos` of the cycle's line to `UART_FIFO_REG` and moves to
the next byte. -/
theorem winTick_write (s : WinState) (v : UInt64) (h0 : s.pend = 0) (hl : s.lf = 0)
    (hb : s.busy = 1) (hroom : (v >>> 16) &&& 0x3FF < 120) :
    (winTick s v).2 = writeReq 0 (lineByte s.n s.cond s.pat s.dig s.pos) ∧
      (winTick s v).1.pos = s.pos + 1 := by
  simp [winTick, taken, h0, hl, hb, hroom]

theorem drawPattern_lt (c r : UInt64) : (drawPattern c r).toNat < 8 := by
  unfold drawPattern
  simp only
  split_ifs <;> decide

/-- The pattern that the number `r` draws from the column of the condition `c`. -/
def drawnPattern (c r : UInt64) : Pattern := ⟨(drawPattern c r).toNat, drawPattern_lt c r⟩

/-- The cycle's draw: when the ring holds the patterns `ps`, the window after the generator's read
of `v` holds `ps` and the pattern that `v` draws for the cycle `n + 1`, counts the cycle, and leaves
it waiting for its posterior. -/
theorem winTick_cycle (s : WinState) (v : UInt64) {ps : List Pattern} (h4 : s.pend = 4)
    (hr : RingOf s.r0 s.r1 s.len ps) :
    RingOf (winTick s v).1.r0 (winTick s v).1.r1 (winTick s v).1.len
        (ps ++ [drawnPattern (condOf (s.n + 1)) v]) ∧
      (winTick s v).1.n = s.n + 1 ∧ (winTick s v).1.lf = 1 := by
  rw [(winTick_draw s v h4).1]
  have hp : UInt64.ofNat (drawnPattern (condOf (s.n + 1)) v).val =
      drawPattern (condOf (s.n + 1)) v := UInt64.ofNat_toNat
  have := ringOf_push hr (drawnPattern (condOf (s.n + 1)) v)
  rw [hp] at this
  exact ⟨this, rfl, rfl⟩

/-- The posterior that the step computes: when the ring holds the patterns `ps`, the window that
computes the cycle's posterior gives `digits` of the histogram of the last 32 patterns of `ps`, the
rounding of their exact posterior to four places with ties upward. -/
theorem winTick_posterior (s : WinState) (v : UInt64) {ps : List Pattern} (h1 : s.pend ≠ 1)
    (h2 : s.pend ≠ 2) (h3 : s.pend ≠ 3) (h4 : s.pend ≠ 4) (hl : s.lf = 1)
    (hb : between (taken s v).disp = true) (hr : RingOf s.r0 s.r1 s.len ps) :
    (winTick s v).1.dig.toNat = digits ((window ps).foldl observe empty) ∧
      (winTick s v).1.dig.toNat = round4 (exactPosterior ((window ps).foldl observe empty)) := by
  rw [(winTick_finish s v h1 h2 h3 h4 hl hb).1, windowDigits_eq hr]
  exact ⟨rfl, digits_correct _⟩

open Wasm LeanExe.Pipeline LeanExe.ProofKit LeanExe.RV32 in
/-- What a loop of `winTick` keeps between windows besides the allocator's invariant: the heap is
aligned. -/
def WinInv (heap : Heap) (_ : Store Unit) : Prop := heap.Aligned

/-- No function that calls reach from the step accesses memory or a global, so the program has no
area. -/
theorem win_noArea : LeanExe.RV32.usesArea winCompiled.module winIndex = false := by
  decide +kernel

/-- The functions that calls reach from the step have the forms that the simulation covers. -/
theorem win_covered : LeanExe.RV32.reachCovered winCompiled.module winIndex = true := by
  decide +kernel

open Wasm LeanExe.Pipeline LeanExe.ProofKit LeanExe.RV32 in
set_option maxRecDepth 100000 in
/-- A call of the step from a store with a heap at it, the memory cap that the compiler admits, and
`WinInv`: from some fuel on, every run makes only aligned 64-bit accesses inside memory, and the
call returns the words of `winTick s v` and leaves a store with a heap at it, the same memory caps,
and `WinInv`. -/
theorem win_call (env : HostEnv Unit) {heap : Heap} {store : Store Unit} (s : WinState)
    (v : UInt64) (hAt : heap.At store) (hJ : WinInv heap store)
    (hCap : store.memoryCap winCompiled.module 0 ≤ 65535) :
    (∃ N, ∀ fuel ≥ N, AlignedRun fuel winCompiled.module 30 store
      ((winWords s ++ [v]).map Value.i64).reverse env) ∧
    Runs false env winCompiled.module 30 store ((winWords s ++ [v]).map Value.i64).reverse
      fun final values =>
        ∃ heap' : Heap, heap'.At final ∧ WinInv heap' final ∧
          final.memoryCaps = store.memoryCaps ∧
          values.reverse = (winWords (winTick s v).1 ++ [(winTick s v).2]).map Value.i64 := by
  obtain ⟨hAl, hRun⟩ := winCompiled.winTick.aligned env store heap
    ((winWords s ++ [v]).map Value.i64) (s, v) hAt trivial rfl Separate.nil hCap
    ⟨hJ, nofun, nofun⟩
  exact ⟨hAl, hRun.mono fun final values ⟨heap', hAt', hOwn, hCaps, _, _, hAl', _⟩ =>
    ⟨heap', hAt', hAl', hCaps, hOwn⟩⟩

open LeanExe.RV32 in
/-- Talos's run of `winTick` keeps `WinInv`: the call fact of `main_run`. -/
theorem win_stepCall : StepCall winCompiled.module 30 winWords winTick WinInv WinInv :=
  fun _ _ s v hat hJ hcap =>
    let ⟨hal, hrun⟩ := win_call {} s v hat hJ hcap
    ⟨fun _ => hal, hrun⟩

open LeanExe.RV32 in
/-- The reset routine of the program without an area keeps every store, so it keeps `WinInv`. -/
theorem win_resetOk : ResetOk winCompiled.module 30 WinInv WinInv := resetOk_noArea win_noArea

#print axioms win_stepCall
#print axioms win_resetOk
#print axioms winTick_draw
#print axioms winTick_keep
#print axioms winTick_finish
#print axioms winTick_dig
#print axioms winTick_write
#print axioms winTick_cycle
#print axioms winTick_posterior
#print axioms winTick_bound

end TestSupport.RV32.PumpWin
