module

public import TestSupport.RV32.PumpWinProof
public import TestSupport.RV32.IntSumReplies
public import Demos.Pump.Lines

@[expose] public section

/-!
What the sliding-window pump's step writes on UART0, in terms of the values that it reads from
`RNG_DATA_REG`.  `cycleLine n p d` is the specification's line of cycle `n` with the pattern `p`
and the posterior of `d` ten-thousandths: the decimal text of `n`, a space, H or L for the
condition `condOf n`, a space, the pattern's flags as the patch's lines give them
(`patternBytes`), a space, the posterior's digit, point, and four places (`decimalWords`), and LF.
`cyclePatterns rs` gives the patterns of the cycles whose reads of `RNG_DATA_REG` returned `rs`:
the pattern of cycle `i + 1` is `drawnPattern (condOf (i + 1)) rs[i]`.  `cycleLines ps` gives one
line for each prefix of the patterns `ps`, `lastLine` of it: the line of the prefix's last cycle
with its pattern and the posterior `digits` of the histogram of the prefix's last 32 patterns.

`win_lines` states, for every bus whose `writeOf r` gives `none` on writes of other registers,
every sequence `σ` of the values read, and every number `N` of windows from `winInit` below
`2 ^ 64`: with `rs` the values that the windows read from `RNG_DATA_REG`, the values that they
write to UART0's FIFO followed by some `rest` are the concatenation of `cycleLines (cyclePatterns
rs)`, and `rest` is a suffix of the last line.  The departures from a statement over every bus
are those of `int_replies`: the write law, which `devBus_writeOf_ne` gives for `devBus`, and the
bound on `N`, since the step counts cycles in a `UInt64`.  `digits_correct` states that the
posterior is `round4 (exactPosterior h)`, and `windowDigits_conditional` that it is the rounded
conditional probability of a leak given the window's patterns.

`cycleLine_getElem?` states that byte `i` of the line of cycle `n` is `lineByte` at `i`, which the
step writes, after `replyText_getElem?` of `tests/TestSupport/RV32/DecimalProof.lean`.  The proof
of `win_lines` carries the invariant `WinAt` over the windows of `reqRun`.  The step reads
`RNG_DATA_REG` only in the window that starts a cycle, when no line is pending, with `pend` 4
after it (`winTick_p3`), and draws the cycle's pattern from the value read in the next window
(`winTick_draw`, `winTick_cycle`).  The first window after it in which the display's driver is
between transactions computes the posterior (`winTick_fin`, `winTick_posterior`), and the windows
that write send the line's bytes in order (`winTick_rest`).  Every other window is `Quiet`: it
keeps the cycle's fields and names a register other than 0 and `RNG_DATA_REG` (`winTick_p1`,
`winTick_p2`, `winTick_p3`, `winTick_rest`, and `displayTurn_quiet`).
-/

namespace TestSupport.RV32.PumpWin

open LeanExe.Requests Demos.Pump TestSupport.RV32.Display
open LeanExe.Native (readReq writeReq)

/-! ## The specification's lines -/

/-- UART0's registers in `winTick`: its FIFO, register 0, to which the step writes the cycles'
lines, and its status, register 7.  The theorems here use only the FIFO's writes. -/
def winUart : Uart := ⟨0, 0, 7, 0x3FF, 0, 0⟩

/-- The letter of the condition `c`: H, healthy, for 0, and L, leaking, otherwise. -/
def condLetter (c : UInt64) : UInt64 := if c == 0 then 72 else 76

/-- The specification's line of cycle `n` with the pattern `p` and the posterior of `d`
ten-thousandths. -/
def cycleLine (n : Nat) (p : Pattern) (d : Nat) : List UInt64 :=
  (IntSum.decText n).map UInt8.toUInt64 ++ [32, condLetter (condOf (UInt64.ofNat n)), 32] ++
    patternBytes p ++ [32] ++ decimalWords (UInt64.ofNat d) ++ [10]

/-- The line of the last cycle of the patterns `ps`, cycle `ps.length`, with its pattern and the
posterior over the last 32 patterns. -/
def lastLine (ps : List Pattern) : List UInt64 :=
  cycleLine ps.length (ps.getLastD 0) (digits ((window ps).foldl observe empty))

/-- The lines of the cycles of the patterns `ps`: the last line of each prefix. -/
def cycleLines (ps : List Pattern) : List (List UInt64) :=
  (List.range ps.length).map fun i => lastLine (ps.take (i + 1))

/-- The pattern of cycle `i + 1`, whose read of `RNG_DATA_REG` returned `r`. -/
def cyclePattern (i : Nat) (r : UInt32) : Pattern :=
  drawnPattern (condOf (UInt64.ofNat (i + 1))) (UInt64.ofNat r.toNat)

/-- The patterns of the cycles whose reads of `RNG_DATA_REG` returned `rs`, in order. -/
def cyclePatterns (rs : List UInt32) : List Pattern := rs.mapIdx cyclePattern

theorem cyclePatterns_snoc (rs : List UInt32) (r : UInt32) :
    cyclePatterns (rs ++ [r]) = cyclePatterns rs ++ [cyclePattern rs.length r] :=
  List.mapIdx_concat

theorem length_cyclePatterns (rs : List UInt32) : (cyclePatterns rs).length = rs.length :=
  List.length_mapIdx

theorem cycleLines_snoc (ps : List Pattern) (p : Pattern) :
    cycleLines (ps ++ [p]) = cycleLines ps ++ [lastLine (ps ++ [p])] := by
  unfold cycleLines
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton, List.take_of_length_le (by simp)]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [List.take_append_of_le_length (by omega)]

/-! ## The line's bytes -/

theorem ndig_eq : ndig = IntSum.ndig := rfl

theorem pow10_eq : pow10 = IntSum.pow10 := rfl

theorem length_cycleLine (n : Nat) (p : Pattern) (d : Nat) :
    (cycleLine n p d).length = (Nat.toDigits 10 n).length + 16 := by
  simp only [cycleLine, patternBytes, decimalWords, List.length_append, List.length_map,
    IntSum.length_decText, List.length_cons, List.length_nil]

theorem pattern_bits (p : Pattern) :
    UInt64.ofNat (p.val / 4 % 2) = UInt64.ofNat p.val / 4 % 2 ∧
      UInt64.ofNat (p.val / 2 % 2) = UInt64.ofNat p.val / 2 % 2 ∧
      UInt64.ofNat (p.val % 2) = UInt64.ofNat p.val % 2 := by
  fin_cases p <;> decide

/-- Proves a goal about the positions of a line by `omega` on their `toNat` values. -/
local macro "line_omega" : tactic =>
  `(tactic| (simp only [Bool.or_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *; omega))

/-- The bytes of `lineByte` after the cycle's number: the 16 bytes from the space after the number
to LF. -/
theorem lineByte_tail (n c p d q : UInt64) (D j : Nat) (hk : (ndig n).toNat = D) (hl : D ≤ 20)
    (hq : q.toNat = D + j) (hj : j < 16) (hnlt : ¬ q < ndig n) :
    [32, condLetter c, 32, 48 + p / 4 % 2, 44, 48 + p / 2 % 2, 44, 48 + p % 2, 32, 48 + d / 10000,
        46, 48 + d / 1000 % 10, 48 + d / 100 % 10, 48 + d / 10 % 10, 48 + d % 10,
        (10 : UInt64)][j]? =
      some (lineByte n c p d q) := by
  simp only [lineByte]
  rw [ite_eq_right hnlt]
  interval_cases j <;>
    simp (disch := line_omega) only [ite_eq_left, ite_eq_right, condLetter,
      List.getElem?_cons_zero, List.getElem?_cons_succ]

/-- Byte `i` of the line of cycle `n` with the pattern `p` and the posterior `d` is `lineByte` at
`i`, for `i` below the line's length. -/
theorem cycleLine_getElem? (n : UInt64) (p : Pattern) (d : UInt64) (i : Nat)
    (hi : i < (Nat.toDigits 10 n.toNat).length + 16) :
    (cycleLine n.toNat p d.toNat)[i]? =
      some (lineByte n (condOf n) (UInt64.ofNat p.val) d (UInt64.ofNat i)) := by
  have hk : (ndig n).toNat = (Nat.toDigits 10 n.toNat).length := IntSum.ndig_toNat n
  have hl := IntSum.length_toDigits_le_twenty n
  have hq : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have e : cycleLine n.toNat p d.toNat = (IntSum.decText n.toNat).map UInt8.toUInt64 ++
      [32, condLetter (condOf n), 32, 48 + UInt64.ofNat p.val / 4 % 2, 44,
        48 + UInt64.ofNat p.val / 2 % 2, 44, 48 + UInt64.ofNat p.val % 2, 32, 48 + d / 10000, 46,
        48 + d / 1000 % 10, 48 + d / 100 % 10, 48 + d / 10 % 10, 48 + d % 10, 10] := by
    simp [cycleLine, patternBytes, decimalWords, (pattern_bits p).1, (pattern_bits p).2.1,
      (pattern_bits p).2.2]
  have hlen : ((IntSum.decText n.toNat).map UInt8.toUInt64).length =
      (Nat.toDigits 10 n.toNat).length := by
    rw [List.length_map, IntSum.length_decText]
  rw [e]
  clear e
  generalize UInt64.ofNat i = q at hq ⊢
  generalize hD : (Nat.toDigits 10 n.toNat).length = D at hk hl hi hlen
  by_cases h : i < D
  · have hlt : q < ndig n := by line_omega
    simp only [lineByte]
    rw [ite_eq_left hlt, List.getElem?_append_left (by omega)]
    have := IntSum.decText_getElem? n q (by rw [← ndig_eq]; exact hlt)
    rw [hq] at this
    rw [List.getElem?_map, this]
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = D + j := ⟨i - D, by omega⟩
    have hnlt : ¬ q < ndig n := by line_omega
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    exact lineByte_tail n (condOf n) (UInt64.ofNat p.val) d q D j hk hl hq (by omega) hnlt

/-- `lineLen n` is the length of the line of cycle `n`. -/
theorem lineLen_toNat (n : UInt64) (p : Pattern) (d : Nat) :
    (lineLen n).toNat = (cycleLine n.toNat p d).length := by
  have hk : (ndig n).toNat = (Nat.toDigits 10 n.toNat).length := IntSum.ndig_toNat n
  have hl := IntSum.length_toDigits_le_twenty n
  rw [length_cycleLine, lineLen, UInt64.toNat_add, hk]
  simp only [UInt64.reduceToNat, Nat.reducePow]
  omega

/-- Every byte of a line with a posterior of at most 10,000 ten-thousandths lies below 256. -/
theorem cycleLine_lt (n : Nat) (p : Pattern) {d : Nat} (hd : d ≤ 10000) :
    ∀ b ∈ cycleLine n p d, b.toNat < 256 := by
  have hp := p.isLt
  have hd' : (UInt64.ofNat d).toNat = d := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  intro b hb
  simp only [cycleLine, List.mem_append, List.mem_map] at hb
  rcases hb with ((((⟨c, -, rfl⟩ | hb) | hb) | hb) | hb) | hb
  · rw [UInt8.toNat_toUInt64]
    exact c.toNat_lt
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · decide
    · unfold condLetter
      split <;> decide
    · decide
  · simp only [patternBytes, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] <;>
      omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rw [hb]
    decide
  · simp only [decimalWords, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mod, hd', UInt64.reduceToNat,
        Nat.reducePow] <;>
      omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rw [hb]
    decide

theorem digits_le (h : Histogram) : digits h ≤ 10000 := by
  rw [digits_correct, ← roundedNat_eq]
  exact roundedNat_le _ _

/-! ## Registers -/

theorem rngData_lt : rngData.toNat < 65536 := by decide

/-- No request of the bus clear's pulses names `RNG_DATA_REG`. -/
theorem clearPulse_rng (t : UInt64) : reqReg (clearPulse t) ≠ rngData := by
  unfold clearPulse
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide

/-- No request of the bus clear's flush names `RNG_DATA_REG`. -/
theorem clearFlush_rng (t : UInt64) : reqReg (clearFlush t) ≠ rngData := by
  unfold clearFlush
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide

/-- No request of the display driver's bus clear names `RNG_DATA_REG`. -/
theorem clearReq_rng (t : UInt64) : reqReg (clearReq t) ≠ rngData := by
  unfold clearReq
  split
  · exact clearPulse_rng t
  · exact clearFlush_rng t

/-- No request of the display driver names `RNG_DATA_REG`. -/
theorem hwReq_rng (j ta tb len t : UInt64) : reqReg (hwReq j ta tb len t) ≠ rngData := by
  unfold hwReq
  dsimp only
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide
    | exact clearReq_rng _

/-! ## The step's windows -/

/-- The state `g` keeps the fields of `s` that the invariant names. -/
structure Same (s g : WinState) : Prop where
  n : g.n = s.n
  r0 : g.r0 = s.r0
  r1 : g.r1 = s.r1
  len : g.len = s.len
  lf : g.lf = s.lf
  busy : g.busy = s.busy
  pos : g.pos = s.pos
  cond : g.cond = s.cond
  pat : g.pat = s.pat
  dig : g.dig = s.dig

/-- The window from the state `s` whose result is `p` keeps the fields that the invariant names,
sets `pend` to a value other than 4, and requests a register other than 0 and `RNG_DATA_REG`. -/
structure Quiet (s : WinState) (p : WinState × UInt64) : Prop where
  pend : p.1.pend ≠ 4
  same : Same s p.1
  reg0 : reqReg p.2 ≠ 0
  regR : reqReg p.2 ≠ rngData

theorem same_taken (s : WinState) (v : UInt64) : Same s (taken s v) := by
  unfold taken; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s g h : WinState} (a : Same s g) (b : Same g h) : Same s h :=
  ⟨b.n.trans a.n, b.r0.trans a.r0, b.r1.trans a.r1, b.len.trans a.len, b.lf.trans a.lf,
    b.busy.trans a.busy, b.pos.trans a.pos, b.cond.trans a.cond, b.pat.trans a.pat,
    b.dig.trans a.dig⟩

theorem pair_eta (p : WinState × UInt64) : p = (p.1, p.2) := rfl

theorem Same.pend {s g : WinState} (h : Same s g) (p : UInt64) : Same s { g with pend := p } :=
  ⟨h.n, h.r0, h.r1, h.len, h.lf, h.busy, h.pos, h.cond, h.pat, h.dig⟩

theorem quiet_read {s g : WinState} (h : Same s g) (hp : g.pend ≠ 4) {r : UInt64}
    (hr : r.toNat < 65536) (h0 : r ≠ 0) (hR : r ≠ rngData) : Quiet s (g, readReq r) :=
  ⟨hp, h, by rw [reqReg_readReq hr]; exact h0, by rw [reqReg_readReq hr]; exact hR⟩

/-- The display's turn sets `pend` to 6 or 7. -/
theorem rd_ne (d : Oled) : 6 + d.rd ≠ 4 := by
  have h : d.rd.toNat ≤ 1 := by
    unfold Oled.rd
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  intro e
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at this
  simp only [UInt64.reduceToNat] at this
  omega

/-- The display's turn keeps the fields, sets `pend` to 1, 6, or 7, and requests a register other
than 0 and `RNG_DATA_REG`. -/
theorem displayTurn_quiet (s : WinState) : Quiet s (displayTurn s) := by
  unfold displayTurn
  split
  · refine ⟨show (1 : UInt64) ≠ 4 by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ?_, ?_⟩
    · show reqReg (writeReq timerOp 0x40000000) ≠ 0
      rw [reqReg_writeReq _ (by decide)]
      decide
    · show reqReg (writeReq timerOp 0x40000000) ≠ rngData
      rw [reqReg_writeReq _ (by decide)]
      decide
  · obtain ⟨j, ta, tb, len, t, h⟩ :=
      IntSum.oledTurn_snd s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b
    generalize oledTurn s.disp l1a l1b s.l2a 0x20202020 s.l3a s.l3b = p at h ⊢
    obtain ⟨d, r⟩ := p
    refine ⟨rd_ne d, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · show reqReg r ≠ 0
      rw [show r = _ from h]
      exact IntSum.hwReq_reg _ _ _ _ _
    · show reqReg r ≠ rngData
      rw [show r = _ from h]
      exact hwReq_rng _ _ _ _ _

theorem winTick_p1 (s : WinState) (v : UInt64) (hp : s.pend = 1) : Quiet s (winTick s v) := by
  have e : (taken s v).pend == 1 := by rw [taken_pend, hp]; rfl
  simp only [winTick, e, ↓reduceIte]
  exact quiet_read (r := timerOp) ((same_taken s v).pend 2) (by decide : (2 : UInt64) ≠ 4)
    (by decide) (by decide) (by decide)

theorem winTick_p2 (s : WinState) (v : UInt64) (hp : s.pend = 2) : Quiet s (winTick s v) := by
  have e1 : ((taken s v).pend == 1) = false := by rw [taken_pend, hp]; rfl
  have e2 : (taken s v).pend == 2 := by rw [taken_pend, hp]; rfl
  simp only [winTick, e1, e2, Bool.false_eq_true, ↓reduceIte]
  split
  · exact quiet_read (r := timerLo) ((same_taken s v).pend 3) (by decide : (3 : UInt64) ≠ 4)
      (by decide) (by decide) (by decide)
  · exact quiet_read (r := timerOp) ((same_taken s v).pend 2) (by decide : (2 : UInt64) ≠ 4)
      (by decide) (by decide) (by decide)

/-- The window after a read of the timer's low word: the read of `RNG_DATA_REG` that starts a
cycle, when no line is pending and the deadline has passed, or a quiet window. -/
theorem winTick_p3 (s : WinState) (v : UInt64) (hp : s.pend = 3) :
    (s.lf = 0 ∧ s.busy = 0 ∧ Same s (winTick s v).1 ∧ (winTick s v).1.pend = 4 ∧
      (winTick s v).2 = readReq rngData) ∨ Quiet s (winTick s v) := by
  have ht : taken s v = s := by unfold taken; rw [hp]; rfl
  have e1 : (s.pend == 1) = false := by rw [hp]; rfl
  have e2 : (s.pend == 2) = false := by rw [hp]; rfl
  have e3 : (s.pend == 3) = true := by rw [hp]; rfl
  simp only [winTick, ht, e1, e2, e3, Bool.false_eq_true, ↓reduceIte]
  split
  · refine Or.inr (quiet_read ?_ ?_ ?_ ?_ ?_)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (by decide : (0 : UInt64) ≠ 4)
    all_goals decide
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Or.inl ⟨hc.1.1, hc.1.2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · refine Or.inr (quiet_read ?_ ?_ ?_ ?_ ?_)
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact (by decide : (0 : UInt64) ≠ 4)
      all_goals decide

/-- The windows with `pend` other than 1 to 4 and no posterior to compute: a write of the line's
byte `pos`, or a quiet window. -/
theorem winTick_rest (s : WinState) (v : UInt64) (h1 : s.pend ≠ 1) (h2 : s.pend ≠ 2)
    (h3 : s.pend ≠ 3) (h4 : s.pend ≠ 4) (hf : ¬ (s.lf = 1 ∧ between (taken s v).disp = true)) :
    (s.pend = 0 ∧ s.busy = 1 ∧
      (winTick s v).2 = writeReq 0 (lineByte s.n s.cond s.pat s.dig s.pos) ∧
      (winTick s v).1.pend = 5 ∧ (winTick s v).1.pos = s.pos + 1 ∧
      (winTick s v).1.busy = (if s.pos + 1 == lineLen s.n then 0 else 1) ∧
      (winTick s v).1.n = s.n ∧ (winTick s v).1.r0 = s.r0 ∧ (winTick s v).1.r1 = s.r1 ∧
      (winTick s v).1.len = s.len ∧ (winTick s v).1.lf = s.lf ∧ (winTick s v).1.cond = s.cond ∧
      (winTick s v).1.pat = s.pat ∧ (winTick s v).1.dig = s.dig) ∨ Quiet s (winTick s v) := by
  have e1 : ((taken s v).pend == 1) = false := by rw [taken_pend]; simpa using h1
  have e2 : ((taken s v).pend == 2) = false := by rw [taken_pend]; simpa using h2
  have e3 : ((taken s v).pend == 3) = false := by rw [taken_pend]; simpa using h3
  have e4 : ((taken s v).pend == 4) = false := by rw [taken_pend]; simpa using h4
  have hS := same_taken s v
  have ef : ((taken s v).lf == 1 && between (taken s v).disp) = false := by
    rw [hS.lf]
    cases hb : between (taken s v).disp
    · simp
    · simp only [Bool.and_true, beq_eq_false_iff_ne]
      exact fun e => hf ⟨e, hb⟩
  simp only [winTick, e1, e2, e3, e4, ef, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, taken_pend, hS.busy] at hc
    split
    · refine Or.inl ⟨hc.1, hc.2, ?_, rfl, ?_, ?_, hS.n, hS.r0, hS.r1, hS.len, hS.lf, hS.cond,
        hS.pat, hS.dig⟩
      · rw [hS.n, hS.cond, hS.pat, hS.dig, hS.pos]
      · show (taken s v).pos + 1 = _
        rw [hS.pos]
      · show (if (taken s v).pos + 1 == lineLen (taken s v).n then 0 else 1) = _
        rw [hS.pos, hS.n]
    · exact Or.inr (quiet_read (r := 7) (hS.pend 0) (by decide : (0 : UInt64) ≠ 4) (by decide)
        (by decide) (by decide))
  · split
    · exact Or.inr (quiet_read (r := 7) (hS.pend 0) (by decide : (0 : UInt64) ≠ 4) (by decide)
        (by decide) (by decide))
    · have q := displayTurn_quiet (taken s v)
      exact Or.inr ⟨q.pend, hS.trans q.same, q.reg0, q.regR⟩

/-! ## The invariant -/

/-- The fields of the state `s` after the cycles of the patterns `ps`: the number of cycles, the
ring of the patterns, the last pattern, and the condition of the last cycle. -/
structure Drawn (s : WinState) (ps : List Pattern) : Prop where
  n : s.n.toNat = ps.length
  ring : RingOf s.r0 s.r1 s.len ps
  pat : s.pat = UInt64.ofNat (ps.getLastD 0).val
  cond : s.cond = condOf s.n

theorem Same.drawn {s g : WinState} (h : Same s g) {ps : List Pattern} (hd : Drawn s ps) :
    Drawn g ps :=
  ⟨h.n ▸ hd.n, h.r0 ▸ h.r1 ▸ h.len ▸ hd.ring, h.pat ▸ hd.pat, by rw [h.cond, h.n]; exact hd.cond⟩

/-- The values `outs` are the lines of the cycles before the last of the values `rs` read from
`RNG_DATA_REG` and the first `k` bytes of the last cycle's line. -/
def Pending (rs : List UInt32) (outs : List UInt64) (k : Nat) : Prop :=
  ∃ rs0 r, rs = rs0 ++ [r] ∧
    outs = (cycleLines (cyclePatterns rs0)).flatten ++ (lastLine (cyclePatterns rs)).take k

/-- The invariant of the step's state `s` with the last value read `v`, after the values `rs`
read from `RNG_DATA_REG` and the values `outs` written to UART0's FIFO.  After a read of
`RNG_DATA_REG` (`pend` 4) the step has drawn every cycle but the last, whose value `v` holds, and
written their lines.  Otherwise it has drawn every cycle and either waits for the last cycle's
posterior (`lf` 1), writes the last cycle's line from byte `pos` (`busy` 1), or has written every
line. -/
def WinAt (s : WinState) (v : UInt64) (rs : List UInt32) (outs : List UInt64) : Prop :=
  (s.pend = 4 ∧ s.busy = 0 ∧ ∃ rs0 r, rs = rs0 ++ [r] ∧ v = UInt64.ofNat r.toNat ∧
    Drawn s (cyclePatterns rs0) ∧ outs = (cycleLines (cyclePatterns rs0)).flatten) ∨
  (s.pend ≠ 4 ∧ Drawn s (cyclePatterns rs) ∧
    ((s.lf = 1 ∧ s.busy = 0 ∧ Pending rs outs 0) ∨
      (s.lf = 0 ∧ s.busy = 1 ∧
        s.dig.toNat = digits ((window (cyclePatterns rs)).foldl observe empty) ∧
        s.pos.toNat < (lastLine (cyclePatterns rs)).length ∧ Pending rs outs s.pos.toNat) ∨
      (s.lf = 0 ∧ s.busy = 0 ∧ outs = (cycleLines (cyclePatterns rs)).flatten)))

/-- The values that the trace `tr` reads from `RNG_DATA_REG`. -/
def rngIn {α : Type} (B : Bus α) (tr : List α) : List UInt32 := tr.filterMap (B.readOf rngData)

section

variable {α : Type} (B : Bus α)
  (hB : ∀ r r' v, r.toNat < 65536 → r'.toNat < 65536 → r ≠ r' →
    B.writeOf r (B.write r' v) = none)
  (σ : Nat → UInt32) (s : WinState) (v : UInt64) (k : Nat) {rs : List UInt32}
  {outs : List UInt64}

/-- The invariant after the window from the state `s`, the last value `v`, and `k` reads. -/
def WinNext (rs : List UInt32) (outs : List UInt64) : Prop :=
  WinAt (reqNext winTick σ ⟨s, v, k⟩).state (reqNext winTick σ ⟨s, v, k⟩).last
    (rs ++ rngIn B [reqEvent B winTick σ ⟨s, v, k⟩])
    (outs ++ dataOut B winUart [reqEvent B winTick σ ⟨s, v, k⟩])

include hB in
/-- A window whose request names a register other than 0 and `RNG_DATA_REG` reads no value of
`RNG_DATA_REG` and writes no byte to UART0's FIFO. -/
theorem next_quiet {g : WinState} {q : UInt64} (ht : winTick s v = (g, q)) (h0 : reqReg q ≠ 0)
    (hR : reqReg q ≠ rngData) :
    (reqNext winTick σ ⟨s, v, k⟩).state = g ∧ rngIn B [reqEvent B winTick σ ⟨s, v, k⟩] = [] ∧
      dataOut B winUart [reqEvent B winTick σ ⟨s, v, k⟩] = [] := by
  obtain ⟨h1, -, -, h3⟩ := reqNext_of (B := B) (σ := σ) (r := ⟨s, v, k⟩) ht
  refine ⟨h1, ?_, ?_⟩ <;> rw [h3] <;> split
  · simp [rngIn, B.readOf_write]
  · simp only [rngIn, List.filterMap_cons, List.filterMap_nil,
      B.readOf_read_ne rngData (reqReg q) _ rngData_lt (reqReg_lt q) (fun e => hR e.symm)]
  · simp only [dataOut, dataOutByte, List.filterMap_cons, List.filterMap_nil]
    rw [hB winUart.tx (reqReg q) _ (by decide) (reqReg_lt q) (fun e => h0 e.symm)]
    rfl
  · exact dataOut_read B winUart _ _

include hB in
/-- A quiet window keeps the invariant. -/
theorem winNext_quiet (hp : s.pend ≠ 4) (hq : Quiet s (winTick s v)) (h : WinAt s v rs outs) :
    WinNext B σ s v k rs outs := by
  obtain ⟨n1, n2, n3⟩ :=
    next_quiet B hB σ s v k (pair_eta (winTick s v)) hq.reg0 hq.regR
  unfold WinNext
  rw [n1, n2, n3, List.append_nil, List.append_nil]
  rcases h with ⟨h4, -⟩ | ⟨-, hd, hc⟩
  · exact absurd h4 hp
  · have S := hq.same
    refine Or.inr ⟨hq.pend, S.drawn hd, ?_⟩
    rcases hc with ⟨hl, hb, hP⟩ | ⟨hl, hb, hdig, hpos, hP⟩ | ⟨hl, hb, ho⟩
    · exact Or.inl ⟨S.lf.trans hl, S.busy.trans hb, hP⟩
    · exact Or.inr (Or.inl ⟨S.lf.trans hl, S.busy.trans hb, by rw [S.dig]; exact hdig,
        by rw [S.pos]; exact hpos, by rw [S.pos]; exact hP⟩)
    · exact Or.inr (Or.inr ⟨S.lf.trans hl, S.busy.trans hb, ho⟩)

/-- The window that reads `RNG_DATA_REG` keeps the invariant. -/
theorem winNext_rng (hb : s.busy = 0) (hS : Same s (winTick s v).1)
    (hp : (winTick s v).1.pend = 4) (hq : (winTick s v).2 = readReq rngData)
    (hd : Drawn s (cyclePatterns rs)) (ho : outs = (cycleLines (cyclePatterns rs)).flatten) :
    WinNext B σ s v k rs outs := by
  obtain ⟨n1, n2, n3⟩ :=
    next_read (B := B) (σ := σ) (r := ⟨s, v, k⟩) (pair_eta (winTick s v))
      (by rw [hq]; exact reqWrite_readReq rngData_lt)
  unfold WinNext
  rw [n1, n2, n3, hq, reqReg_readReq rngData_lt, dataOut_read B winUart, List.append_nil]
  simp only [rngIn, List.filterMap_cons, List.filterMap_nil, B.readOf_read]
  exact Or.inl ⟨hp, hS.busy.trans hb, rs, σ k, rfl, rfl, hS.drawn hd, ho⟩

/-- The window after the read of `RNG_DATA_REG` draws the cycle's pattern and keeps the
invariant, for fewer than `2 ^ 64` cycles. -/
theorem winNext_draw (hlen : rs.length < 2 ^ 64) (hp : s.pend = 4) (hb : s.busy = 0)
    {rs0 : List UInt32} {r : UInt32} (hrs : rs = rs0 ++ [r])
    (hv : v = UInt64.ofNat r.toNat) (hd : Drawn s (cyclePatterns rs0))
    (ho : outs = (cycleLines (cyclePatterns rs0)).flatten) :
    WinNext B σ s v k rs outs := by
  obtain ⟨hdr, hq⟩ := winTick_draw s v hp
  obtain ⟨n1, n2, n3⟩ :=
    next_read (B := B) (σ := σ) (r := ⟨s, v, k⟩) (pair_eta (winTick s v))
      (by rw [hq]; exact reqWrite_readReq (by decide))
  unfold WinNext
  rw [n1, n2, n3, hq, reqReg_readReq (by decide), dataOut_read B winUart, List.append_nil]
  have hr7 : rngIn B [B.read 7 (σ k)] = [] := by
    simp only [rngIn, List.filterMap_cons, List.filterMap_nil,
      B.readOf_read_ne rngData 7 _ rngData_lt (by decide) (by decide)]
  rw [hr7, List.append_nil]
  obtain ⟨hring, hn, hlf⟩ := winTick_cycle s v hp hd.ring
  have hlen0 : rs0.length + 1 < 2 ^ 64 := by
    rw [hrs, List.length_append, List.length_singleton] at hlen; exact hlen
  have hsn : s.n = UInt64.ofNat rs0.length := by
    apply UInt64.toNat_inj.mp
    rw [hd.n, length_cyclePatterns, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have hpat : drawnPattern (condOf (s.n + 1)) v = cyclePattern rs0.length r := by
    rw [cyclePattern, hv, hsn, UInt64.ofNat_add]
    rfl
  have hps : cyclePatterns rs = cyclePatterns rs0 ++ [drawnPattern (condOf (s.n + 1)) v] := by
    rw [hrs, cyclePatterns_snoc, hpat]
  refine Or.inr ⟨?_, ⟨?_, ?_, ?_, ?_⟩, Or.inl ⟨hlf, ?_, rs0, r, hrs, ?_⟩⟩
  · rw [hdr]; exact (by decide : (0 : UInt64) ≠ 4)
  · rw [hn, UInt64.toNat_add, hd.n, hps, List.length_append, List.length_singleton,
      length_cyclePatterns]
    simp only [UInt64.reduceToNat, Nat.reducePow]
    omega
  · rw [hps]; exact hring
  · rw [hdr, hps, List.getLastD_concat]
    show drawPattern (condOf (s.n + 1)) v = _
    exact UInt64.ofNat_toNat.symm
  · rw [hdr]; rfl
  · rw [hdr]; exact hb
  · rw [List.take_zero, List.append_nil]; exact ho

theorem Drawn.of {s g : WinState} {ps : List Pattern} (hd : Drawn s ps) (hn : g.n = s.n)
    (h0 : g.r0 = s.r0) (h1 : g.r1 = s.r1) (hl : g.len = s.len) (hp : g.pat = s.pat)
    (hc : g.cond = s.cond) : Drawn g ps :=
  ⟨hn ▸ hd.n, h0 ▸ h1 ▸ hl ▸ hd.ring, hp ▸ hd.pat, by rw [hc, hn]; exact hd.cond⟩

theorem winTick_fin (h1 : s.pend ≠ 1) (h2 : s.pend ≠ 2) (h3 : s.pend ≠ 3) (h4 : s.pend ≠ 4)
    (hl : s.lf = 1) (hbw : between (taken s v).disp = true) :
    winTick s v = (finished (taken s v), readReq 7) := by
  have e1 : ((taken s v).pend == 1) = false := by rw [taken_pend]; simpa using h1
  have e2 : ((taken s v).pend == 2) = false := by rw [taken_pend]; simpa using h2
  have e3 : ((taken s v).pend == 3) = false := by rw [taken_pend]; simpa using h3
  have e4 : ((taken s v).pend == 4) = false := by rw [taken_pend]; simpa using h4
  have el : (taken s v).lf = 1 := by rw [(same_taken s v).lf, hl]
  simp only [winTick, e1, e2, e3, e4, el, hbw, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.and_self]

include hB in
/-- The window that computes the cycle's posterior keeps the invariant. -/
theorem winNext_finish (h1 : s.pend ≠ 1) (h2 : s.pend ≠ 2) (h3 : s.pend ≠ 3) (h4 : s.pend ≠ 4)
    (hl : s.lf = 1) (hbw : between (taken s v).disp = true)
    (hd : Drawn s (cyclePatterns rs)) (hP : Pending rs outs 0) :
    WinNext B σ s v k rs outs := by
  obtain ⟨hdig, -⟩ := winTick_posterior s v h1 h2 h3 h4 hl hbw hd.ring
  have ht := winTick_fin s v h1 h2 h3 h4 hl hbw
  rw [ht] at hdig
  obtain ⟨n1, n2, n3⟩ := next_quiet B hB σ s v k ht
    (by rw [reqReg_readReq (by decide)]; decide) (by rw [reqReg_readReq (by decide)]; decide)
  unfold WinNext
  rw [n1, n2, n3, List.append_nil, List.append_nil]
  have hD : Drawn (finished (taken s v)) (cyclePatterns rs) :=
    ((same_taken s v).drawn hd).of rfl rfl rfl rfl rfl rfl
  refine Or.inr ⟨show (0 : UInt64) ≠ 4 by decide, hD, Or.inr (Or.inl ⟨rfl, rfl, hdig, ?_, hP⟩)⟩
  show 0 < _
  rw [lastLine, length_cycleLine]
  omega

/-- The line of the last cycle of `rs` is the line of cycle `s.n` with the state's pattern and
posterior. -/
theorem lastLine_state (hd : Drawn s (cyclePatterns rs))
    (hdig : s.dig.toNat = digits ((window (cyclePatterns rs)).foldl observe empty)) :
    lastLine (cyclePatterns rs) =
      cycleLine s.n.toNat ((cyclePatterns rs).getLastD 0) s.dig.toNat := by
  rw [lastLine, hd.n, hdig]

/-- The window that writes byte `pos` of the line keeps the invariant. -/
theorem winNext_write (hl : s.lf = 0)
    (hq : (winTick s v).2 = writeReq 0 (lineByte s.n s.cond s.pat s.dig s.pos))
    (hp5 : (winTick s v).1.pend = 5) (hpos : (winTick s v).1.pos = s.pos + 1)
    (hbusy : (winTick s v).1.busy = (if s.pos + 1 == lineLen s.n then 0 else 1))
    (hn : (winTick s v).1.n = s.n) (hr0 : (winTick s v).1.r0 = s.r0)
    (hr1 : (winTick s v).1.r1 = s.r1) (hlen : (winTick s v).1.len = s.len)
    (hlf : (winTick s v).1.lf = s.lf) (hc : (winTick s v).1.cond = s.cond)
    (hpat : (winTick s v).1.pat = s.pat) (hdg : (winTick s v).1.dig = s.dig)
    (hd : Drawn s (cyclePatterns rs))
    (hdig : s.dig.toNat = digits ((window (cyclePatterns rs)).foldl observe empty))
    (hlt : s.pos.toNat < (lastLine (cyclePatterns rs)).length)
    (hP : Pending rs outs s.pos.toNat) :
    WinNext B σ s v k rs outs := by
  have hL := lastLine_state s hd hdig
  have hb : (lastLine (cyclePatterns rs))[s.pos.toNat]? =
      some (lineByte s.n s.cond s.pat s.dig s.pos) := by
    have h := cycleLine_getElem? s.n ((cyclePatterns rs).getLastD 0) s.dig s.pos.toNat
      (by rw [← length_cycleLine s.n.toNat ((cyclePatterns rs).getLastD 0) s.dig.toNat, ← hL]
          exact hlt)
    rw [UInt64.ofNat_toNat, ← hd.cond, ← hd.pat, ← hL] at h
    exact h
  have hb256 : (lineByte s.n s.cond s.pat s.dig s.pos).toNat < 256 :=
    cycleLine_lt _ _ (digits_le _) _ (List.mem_of_getElem? hb)
  have h36 : (lastLine (cyclePatterns rs)).length ≤ 36 := by
    rw [lastLine, length_cycleLine, ← hd.n]
    have := IntSum.length_toDigits_le_twenty s.n
    omega
  have hp1 : (s.pos + 1).toNat = s.pos.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.reduceToNat, Nat.reducePow]
    omega
  have hend : (s.pos + 1 == lineLen s.n) = true ↔
      s.pos.toNat + 1 = (lastLine (cyclePatterns rs)).length := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, hp1,
      lineLen_toNat s.n ((cyclePatterns rs).getLastD 0) s.dig.toNat, ← hL]
  obtain ⟨n1, -, n3⟩ :=
    next_write (B := B) (σ := σ) (r := ⟨s, v, k⟩) (pair_eta (winTick s v))
      (by rw [hq]; exact reqWrite_writeReq _ (by decide))
  have hw : dataOut B winUart [B.write 0 (UInt32.ofNat
      ((writeReq 0 (lineByte s.n s.cond s.pat s.dig s.pos)).toNat % 2 ^ 32))] =
      [lineByte s.n s.cond s.pat s.dig s.pos] :=
    dataOut_write B winUart (by decide) hb256
  have hr : rngIn B [B.write 0 (UInt32.ofNat
      ((writeReq 0 (lineByte s.n s.cond s.pat s.dig s.pos)).toNat % 2 ^ 32))] = [] := by
    simp [rngIn, B.readOf_write]
  unfold WinNext
  rw [n1, n3, hq, reqReg_writeReq _ (by decide), hw, hr, List.append_nil]
  have hD : Drawn (winTick s v).1 (cyclePatterns rs) := hd.of hn hr0 hr1 hlen hpat hc
  obtain ⟨rs0, r, hrs, ho⟩ := hP
  have htake : outs ++ [lineByte s.n s.cond s.pat s.dig s.pos] =
      (cycleLines (cyclePatterns rs0)).flatten ++
        (lastLine (cyclePatterns rs)).take (s.pos.toNat + 1) := by
    rw [ho, List.take_add_one, hb, Option.toList_some, List.append_assoc]
  refine Or.inr ⟨by rw [hp5]; decide, hD, ?_⟩
  by_cases he : s.pos.toNat + 1 = (lastLine (cyclePatterns rs)).length
  · have hb0 : (winTick s v).1.busy = 0 := by
      rw [hbusy, ite_eq_left (hend.mpr he)]
    refine Or.inr (Or.inr ⟨hlf.trans hl, hb0, ?_⟩)
    rw [htake, he, List.take_length, hrs, cyclePatterns_snoc, cycleLines_snoc,
      List.flatten_append, List.flatten_singleton]
  · have hb1 : (winTick s v).1.busy = 1 := by
      rw [hbusy, ite_eq_right (fun h => he (hend.mp h))]
    refine Or.inr (Or.inl ⟨hlf.trans hl, hb1, by rw [hdg]; exact hdig, ?_, ?_⟩)
    · rw [hpos, hp1]
      omega
    · rw [hpos, hp1]
      exact ⟨rs0, r, hrs, htake⟩

include hB in
/-- One window keeps the invariant, for fewer than `2 ^ 64` values read from `RNG_DATA_REG`. -/
theorem winAt_next (r : ReqState WinState) (hlen : rs.length < 2 ^ 64)
    (h : WinAt r.state r.last rs outs) :
    WinAt (reqNext winTick σ r).state (reqNext winTick σ r).last
      (rs ++ rngIn B [reqEvent B winTick σ r])
      (outs ++ dataOut B winUart [reqEvent B winTick σ r]) := by
  obtain ⟨s, v, k⟩ := r
  change WinAt s v rs outs at h
  change WinNext B σ s v k rs outs
  rcases h with ⟨hp, hb, rs0, r, hrs, hv, hd, ho⟩ | ⟨hp, hd, hc⟩
  · exact winNext_draw B σ s v k hlen hp hb hrs hv hd ho
  have hW : WinAt s v rs outs := Or.inr ⟨hp, hd, hc⟩
  by_cases h1 : s.pend = 1
  · exact winNext_quiet B hB σ s v k hp (winTick_p1 s v h1) hW
  by_cases h2 : s.pend = 2
  · exact winNext_quiet B hB σ s v k hp (winTick_p2 s v h2) hW
  by_cases h3 : s.pend = 3
  · rcases winTick_p3 s v h3 with ⟨hl, hb, hS, hp4, hq⟩ | hq
    · have ho : outs = (cycleLines (cyclePatterns rs)).flatten := by
        rcases hc with ⟨hl', -⟩ | ⟨-, hb', -⟩ | ⟨-, -, ho⟩
        · rw [hl] at hl'; exact absurd hl' (by decide)
        · rw [hb] at hb'; exact absurd hb' (by decide)
        · exact ho
      exact winNext_rng B σ s v k hb hS hp4 hq hd ho
    · exact winNext_quiet B hB σ s v k hp hq hW
  by_cases hf : s.lf = 1 ∧ between (taken s v).disp = true
  · rcases hc with ⟨-, -, hP⟩ | ⟨hl', -⟩ | ⟨hl', -⟩
    · exact winNext_finish B hB σ s v k h1 h2 h3 hp hf.1 hf.2 hd hP
    · rw [hf.1] at hl'; exact absurd hl' (by decide)
    · rw [hf.1] at hl'; exact absurd hl' (by decide)
  rcases winTick_rest s v h1 h2 h3 hp hf with
    ⟨-, hb1, hq, hp5, hpos, hbusy, hn, hr0, hr1, hlen', hlf, hcd, hpat, hdg⟩ | hq
  · rcases hc with ⟨-, hb', -⟩ | ⟨hl, -, hdig, hlt, hP⟩ | ⟨-, hb', -⟩
    · rw [hb1] at hb'; exact absurd hb' (by decide)
    · exact winNext_write B σ s v k hl hq hp5 hpos hbusy hn hr0 hr1 hlen' hlf hcd hpat hdg hd hdig
        hlt hP
    · rw [hb1] at hb'; exact absurd hb' (by decide)
  · exact winNext_quiet B hB σ s v k hp hq hW

/-- The first `n` windows hold `n` accesses. -/
theorem length_windows : ∀ n, (windows (reqTrace B winTick winInit σ) n).length = n
  | 0 => rfl
  | n + 1 => by rw [windows, List.length_append, length_windows n]; rfl

include hB in
/-- The invariant holds before every window from `winInit` below `2 ^ 64`. -/
theorem winAt_run : ∀ n, n < 2 ^ 64 →
    WinAt (reqRun winTick winInit σ n).state (reqRun winTick winInit σ n).last
      (rngIn B (windows (reqTrace B winTick winInit σ) n))
      (dataOut B winUart (windows (reqTrace B winTick winInit σ) n))
  | 0, _ => Or.inr ⟨(by decide : (6 : UInt64) ≠ 4),
      ⟨rfl, ringOf_nil, rfl, (by decide : (0 : UInt64) = condOf 0)⟩,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  | n + 1, hn => by
      rw [windows, rngIn, List.filterMap_append, dataOut_append]
      have hl : (rngIn B (windows (reqTrace B winTick winInit σ) n)).length < 2 ^ 64 := by
        have :=
          List.length_filterMap_le (B.readOf rngData) (windows (reqTrace B winTick winInit σ) n)
        rw [length_windows] at this
        unfold rngIn
        omega
      exact winAt_next B hB σ _ hl (winAt_run n (by omega))

end

/-- The values `outs` with the first `k` bytes of the last line followed by the rest of that line
are the lines, and the rest is a suffix of the last line. -/
theorem pending_rest {rs : List UInt32} {outs : List UInt64} {k : Nat} (hP : Pending rs outs k) :
    ∃ rest, outs ++ rest = (cycleLines (cyclePatterns rs)).flatten ∧
      rest <:+ (cycleLines (cyclePatterns rs)).getLastD [] := by
  obtain ⟨rs0, r, hrs, ho⟩ := hP
  have hl : cycleLines (cyclePatterns rs) =
      cycleLines (cyclePatterns rs0) ++ [lastLine (cyclePatterns rs)] := by
    rw [hrs, cyclePatterns_snoc, cycleLines_snoc]
  refine ⟨(lastLine (cyclePatterns rs)).drop k, ?_, ?_⟩
  · rw [ho, hl, List.flatten_append, List.flatten_singleton, List.append_assoc,
      List.take_append_drop]
  · rw [hl, List.getLastD_concat]
    exact List.drop_suffix _ _

/-- The sliding-window pump's lines: for every bus whose `writeOf r` gives `none` on writes of
other registers, every sequence `σ` of the values read, and every number `N` of windows from
`winInit` below `2 ^ 64`, with `rs` the values that the windows read from `RNG_DATA_REG`, the
values that they write to UART0's FIFO followed by some `rest` are the concatenation of the lines
`cycleLines (cyclePatterns rs)` of cycles 1 to `rs.length`, and `rest` is a suffix of the last
line.  The line of cycle `n` is "`n` `C` `a,b,c` `d.dddd`" and LF, with the condition `condOf n`,
the pattern `drawnPattern (condOf n) rs[n - 1]`, and the posterior `digits` of the histogram of
the last 32 patterns. -/
theorem win_lines {α : Type} (B : Bus α)
    (hB : ∀ r r' v, r.toNat < 65536 → r'.toNat < 65536 → r ≠ r' →
      B.writeOf r (B.write r' v) = none)
    (σ : Nat → UInt32) (N : Nat) (hN : N < 2 ^ 64) :
    let w := windows (reqTrace B winTick winInit σ) N
    let lines := cycleLines (cyclePatterns (rngIn B w))
    ∃ rest, dataOut B winUart w ++ rest = lines.flatten ∧ rest <:+ lines.getLastD [] := by
  intro w lines
  rcases winAt_run B hB σ N hN with ⟨-, -, rs0, r, hrs, -, -, ho⟩ | ⟨-, -, hc⟩
  · exact pending_rest ⟨rs0, r, hrs, by rw [ho, List.take_zero, List.append_nil]⟩
  · rcases hc with ⟨-, -, hP⟩ | ⟨-, -, -, -, hP⟩ | ⟨-, -, ho⟩
    · exact pending_rest hP
    · exact pending_rest hP
    · exact ⟨[], by rw [List.append_nil]; exact ho, List.nil_suffix⟩

#print axioms cycleLine_getElem?
#print axioms win_lines

end TestSupport.RV32.PumpWin
