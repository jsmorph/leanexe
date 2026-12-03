module

public import TestSupport.RV32.DecimalProof
public import TestSupport.RV32.IntSumProof
public import LeanExe.Requests.Records

@[expose] public section

/-!
What the integer-sum step writes and shows, in terms of the bytes that it reads.  `intUart` gives
UART0's registers in `intTick`: the FIFO, register 0, for both directions, and the status,
register 7.  `int_replies` states, for every bus whose `writeOf r` gives `none` on writes of other
registers, every sequence `σ` of the values read, and every number `N` of windows from `intInit`
below `2 ^ 64`: (a) the values that the windows write to register 0 begin the replies of
`specRun` for the complete lines of the bytes read from register 0, each reply the bytes of
`replyText`; (b) after one more window, the parser's state is that of `feedAll` over those bytes,
and the display words are `numLine` of its count and sum; and (c) the part of the replies not yet
written is a suffix of the last line's reply.  `int_parser` states (b) for every bus.

The laws of `Bus` constrain `writeOf r` only on writes of `r`.  A bus that reports the display
driver's writes of registers `0x4C01` to `0x4C20` as writes of register 0 meets them, and on such
a bus the values written to register 0 begin with `0x71B`, the driver's first write, so
`int_replies` assumes for writes the law that `Bus.readOf_read_ne` states for reads.  The step
counts lines in a `UInt64` and `specRun` in a natural number, so the theorem assumes fewer than
`2 ^ 64` windows, which bounds the number of lines.  Part (b) names the state after `N + 1`
windows, since a byte that window `N - 1` reads reaches the parser in window `N`.

The proof follows `crc_replies` of `tests/TestSupport/M7/CrcReplies.lean` and carries the
invariant `IntAt` over the windows of `reqRun`.  The step reads register 0 only in the window after
a status read that shows a byte, with `pend` 1, and feeds that byte to `feed` in the next window.
It writes register 0 only for a reply byte, with `pend` 4, and every other request names another
register, the display driver's by `hwReq_reg`.  `Fed` relates the parser to `feedAll` over the
bytes that it has read, the display words to the parser's count and sum, and the values written to
the replies of `feedAll`'s verdicts, all of them or all but a part of the last (`Sent`), whose
bytes `replyByte_eq` and `replyByte_end` give.  `feedAll_lines` turns `feedAll`'s verdicts into
`specRun` of the complete lines through `feed_correct`.
-/

namespace TestSupport.RV32.IntSum

open LeanExe.Requests TestSupport.RV32.Display
open LeanExe.Native (readReq writeReq)

/-- UART0's registers in `intTick`: its FIFO, register 0, from which the step reads bytes and to
which it writes them, and its status, register 7.  The theorems here do not use the status
bits. -/
def intUart : Uart := ⟨0, 0, 7, 0x3FF, 0, 0⟩

/-- The complete lines of the bytes `bs`: the bytes between line feeds, without the line feeds
and without the bytes after the last line feed. -/
def completeLines (bs : List UInt8) : List (List UInt8) := (bs.splitOn 10).dropLast

/-- The reply to a line with the verdict `r.1`, the count `r.2.1`, and the sum `r.2.2`, as the
values that the step writes. -/
def replyOf (r : Bool × Nat × Nat) : List UInt64 :=
  (replyText (if r.1 then 1 else 2) r.2.1 r.2.2).map UInt8.toUInt64

/-! ## Lines -/

/-- No piece of the bytes split at line feeds holds a line feed. -/
theorem not_mem_splitOn (bs : List UInt8) : ∀ l ∈ bs.splitOn 10, (10 : UInt8) ∉ l := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact ih l hl
    · rename_i hb
      obtain ⟨h, t, he⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 10 bs)
      rw [he] at ih ⊢
      rw [List.modifyHead_cons]
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · intro hm
        rcases List.mem_cons.mp hm with e | hm
        · exact hb (by rw [← e]; rfl)
        · exact ih h List.mem_cons_self hm
      · exact ih l (List.mem_cons_of_mem _ hl)

theorem intercalate_snoc (x : UInt8) (L : List (List UInt8)) (r : List UInt8) :
    [x].intercalate (L ++ [r]) = L.flatMap (· ++ [x]) ++ r := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp), ih, List.flatMap_cons]
    simp

/-- The bytes `bs` are their complete lines, each followed by a line feed, and the bytes after
the last line feed. -/
theorem lines_split (bs : List UInt8) :
    bs = (completeLines bs).flatMap (· ++ [10]) ++
      (bs.splitOn 10).getLast (List.splitOn_ne_nil 10 bs) := by
  have h := List.intercalate_splitOn (xs := bs) (10 : UInt8)
  rw [← List.dropLast_concat_getLast (List.splitOn_ne_nil 10 bs), intercalate_snoc] at h
  exact h.symm

theorem length_le_flatMap (L : List (List UInt8)) :
    L.length ≤ (L.flatMap (· ++ [10])).length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The bytes `bs` have no more complete lines than bytes. -/
theorem length_lines_le (bs : List UInt8) : (completeLines bs).length ≤ bs.length := by
  have h := congrArg List.length (lines_split bs)
  rw [List.length_append] at h
  have := length_le_flatMap (completeLines bs)
  omega

/-! ## The parser -/

theorem feedAll_cons (a : Acc) (b : UInt8) (bs : List UInt8) :
    feedAll a (b :: bs) =
      ((feedAll (feed a b.toUInt64).1 bs).1,
        if (feed a b.toUInt64).2 == 0 then (feedAll (feed a b.toUInt64).1 bs).2
        else ((feed a b.toUInt64).2 == 1, (feed a b.toUInt64).1.count.toNat,
          (feed a b.toUInt64).1.sum.toNat) :: (feedAll (feed a b.toUInt64).1 bs).2) := rfl

theorem feedAll_app (a : Acc) (x y : List UInt8) :
    feedAll a (x ++ y) =
      ((feedAll (feedAll a x).1 y).1, (feedAll a x).2 ++ (feedAll (feedAll a x).1 y).2) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append, feedAll_cons, ih]
    split <;> simp

theorem feedAll_snoc (a : Acc) (l : List UInt8) (b : UInt8) :
    feedAll a (l ++ [b]) =
      ((feed (feedAll a l).1 b.toUInt64).1, (feedAll a l).2 ++
        if (feed (feedAll a l).1 b.toUInt64).2 == 0 then []
        else [((feed (feedAll a l).1 b.toUInt64).2 == 1,
          (feed (feedAll a l).1 b.toUInt64).1.count.toNat,
          (feed (feedAll a l).1 b.toUInt64).1.sum.toNat)]) := by
  rw [feedAll_app]
  rfl

/-- `feed` returns 0 for every byte other than a line feed. -/
theorem feed_ne_lf (a : Acc) {b : UInt64} (hb : b ≠ 10) : (feed a b).2 = 0 := by
  have e : (b == 10) = false := by simpa using hb
  unfold feed
  simp only [e, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals rfl

theorem feed_out (a : Acc) (b : UInt64) :
    (feed a b).2 = 0 ∨ (feed a b).2 = 1 ∨ (feed a b).2 = 2 := by
  unfold feed
  dsimp only
  repeat' split
  all_goals simp

/-- A byte for which `feed` returns 0 keeps the count and the sum. -/
theorem feed_keep (a : Acc) (b : UInt64) (h : (feed a b).2 = 0) :
    (feed a b).1.count = a.count ∧ (feed a b).1.sum = a.sum := by
  revert h
  unfold feed
  dsimp only
  repeat' split
  all_goals simp

/-- `feedAll` lists no verdict for bytes without a line feed. -/
theorem feedAll_no_lf (a : Acc) (l : List UInt8) (hl : (10 : UInt8) ∉ l) :
    (feedAll a l).2 = [] := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hb : b.toUInt64 ≠ 10 := fun e => hl (by
      have : b = 10 := by
        apply UInt8.toNat_inj.mp
        have := congrArg UInt64.toNat e
        simpa using this
      rw [this]; exact List.mem_cons_self)
    show (if (feed a b.toUInt64).2 == 0 then (feedAll (feed a b.toUInt64).1 l).2 else _) = []
    rw [feed_ne_lf a hb]
    exact ih _ (fun h => hl (List.mem_cons_of_mem _ h))

/-- The verdicts, counts, and sums that `feedAll` lists for the bytes `bs` are those of
`specRun` for the complete lines of `bs`, when there are fewer than `2 ^ 64` of them. -/
theorem feedAll_lines (bs : List UInt8) (hn : (completeLines bs).length < 2 ^ 64) :
    (feedAll (Acc.start 0 0) bs).2 = specRun (0, 0) (completeLines bs) := by
  have hl : ∀ l ∈ completeLines bs, (10 : UInt8) ∉ l :=
    fun l h => not_mem_splitOn bs l (List.dropLast_subset _ h)
  have hr : (10 : UInt8) ∉ (bs.splitOn 10).getLast (List.splitOn_ne_nil 10 bs) :=
    not_mem_splitOn bs _ (List.getLast_mem _)
  calc (feedAll (Acc.start 0 0) bs).2
      = (feedAll (Acc.start 0 0) ((completeLines bs).flatMap (· ++ [10]) ++
          (bs.splitOn 10).getLast (List.splitOn_ne_nil 10 bs))).2 :=
        congrArg (fun x => (feedAll (Acc.start 0 0) x).2) (lines_split bs)
    _ = specRun (0, 0) (completeLines bs) := by
        rw [feedAll_app, feed_correct _ hl hn, feedAll_no_lf _ _ hr, List.append_nil]

/-! ## Replies -/

theorem replyText_rk {k : UInt64} (hk : k = 1 ∨ k = 2) (c s : Nat) :
    replyText (if (k == 1) = true then 1 else 2) c s = replyText k c s := by
  rcases hk with rfl | rfl <;> rfl

theorem length_replyText_le (k c s : UInt64) : (replyText k c.toNat s.toNat).length ≤ 45 := by
  have := length_toDigits_le_twenty c
  have := length_toDigits_le_twenty s
  unfold replyText
  split
  · simp [ascii]
  · simp [ascii, length_decText]
    omega

theorem length_replyText_pos (k : UInt64) (c s : Nat) : 0 < (replyText k c s).length := by
  unfold replyText
  split
  · simp [ascii]
  · simp [ascii]

/-- The values `outs` that the step's state `s` has written are the replies to the verdicts
`rs`: all of them while no reply is in progress, and otherwise all but the last, followed by the
first `s.rpos` bytes of the last, the reply in progress. -/
def Sent (s : IntState) (rs : List (Bool × Nat × Nat)) (outs : List UInt64) : Prop :=
  (s.rk = 0 ∧ outs = (rs.map replyOf).flatten) ∨
  ((s.rk = 1 ∨ s.rk = 2) ∧
    ∃ rs0, rs = rs0 ++ [(s.rk == 1, s.acc.count.toNat, s.acc.sum.toNat)] ∧
    s.rpos.toNat < (replyOf (s.rk == 1, s.acc.count.toNat, s.acc.sum.toNat)).length ∧
    outs = (rs0.map replyOf).flatten ++
      (replyOf (s.rk == 1, s.acc.count.toNat, s.acc.sum.toNat)).take s.rpos.toNat)

/-- After the window that writes the next byte of the reply in progress, the values written follow
`Sent`, and the byte is below 256. -/
theorem sent_byte {s : IntState} {rs : List (Bool × Nat × Nat)} {outs : List UInt64}
    (h : Sent s rs outs) (hk : s.rk ≠ 0) :
    Sent
        { s with
          pend := 4, rpos := s.rpos + 1,
          rk := if replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) == 256 then 0 else s.rk }
        rs (outs ++ [replyByte s.rk s.acc.count s.acc.sum s.rpos]) ∧
      (replyByte s.rk s.acc.count s.acc.sum s.rpos).toNat < 256 := by
  rcases h with ⟨h0, -⟩ | ⟨hk12, rs0, hrs, hlt, ho⟩
  · exact absurd h0 hk
  have hR : replyOf (s.rk == 1, s.acc.count.toNat, s.acc.sum.toNat) =
      (replyText s.rk s.acc.count.toNat s.acc.sum.toNat).map UInt8.toUInt64 := by
    simp only [replyOf]
    rw [replyText_rk hk12]
  rw [hR] at hlt ho
  rw [List.length_map] at hlt
  generalize hT : replyText s.rk s.acc.count.toNat s.acc.sum.toNat = T at hlt ho
  have hL : T.length ≤ 45 := hT ▸ length_replyText_le s.rk s.acc.count s.acc.sum
  have hb : replyByte s.rk s.acc.count s.acc.sum s.rpos = T[s.rpos.toNat].toUInt64 := by
    subst hT
    have := replyByte_eq s.rk s.acc.count s.acc.sum s.rpos.toNat hlt
    rwa [UInt64.ofNat_toNat] at this
  have h1' : (s.rpos + 1).toNat = s.rpos.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  have h1 : s.rpos + 1 = UInt64.ofNat (s.rpos.toNat + 1) := by
    rw [← h1', UInt64.ofNat_toNat]
  have hout : outs ++ [replyByte s.rk s.acc.count s.acc.sum s.rpos] =
      (rs0.map replyOf).flatten ++ (T.map UInt8.toUInt64).take (s.rpos.toNat + 1) := by
    rw [ho, hb, List.append_assoc,
      ← List.take_append_getElem (l := T.map UInt8.toUInt64) (i := s.rpos.toNat)
        (by simpa using hlt), List.getElem_map]
  refine ⟨?_, by rw [hb, UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _⟩
  by_cases hend : s.rpos.toNat + 1 = T.length
  · have he : replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) = 256 := by
      rw [h1, hend]
      subst hT
      exact replyByte_end _ _ _
    refine Or.inl ⟨by simp [he], ?_⟩
    rw [hout, hrs, hend, List.take_of_length_le (by simp), List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, hR, hT]
  · have hlt' : s.rpos.toNat + 1 < T.length := by omega
    have he : replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) =
        T[s.rpos.toNat + 1].toUInt64 := by
      rw [h1]
      subst hT
      exact replyByte_eq _ _ _ _ hlt'
    have hne : (replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) == 256) = false := by
      rw [he]
      have := UInt8.toNat_lt T[s.rpos.toNat + 1]
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt8.toNat_toUInt64,
        UInt64.reduceToNat]
      omega
    refine Or.inr ?_
    dsimp only
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hk12, rs0, hrs, ?_, ?_⟩
    · rw [hR, hT, List.length_map, h1']
      exact hlt'
    · rw [hout, hR, hT, h1']

/-- The values `outs` are the replies to the verdicts `rs` followed by a suffix of the last
reply. -/
def Written (outs : List UInt64) (rs : List (Bool × Nat × Nat)) : Prop :=
  ∃ rest, outs ++ rest = (rs.map replyOf).flatten ∧ rest <:+ (rs.map replyOf).getLastD []

theorem written_all (rs : List (Bool × Nat × Nat)) : Written (rs.map replyOf).flatten rs :=
  ⟨[], List.append_nil _, List.nil_suffix⟩

theorem written_snoc (rs0 : List (Bool × Nat × Nat)) (r : Bool × Nat × Nat) (k : Nat) :
    Written ((rs0.map replyOf).flatten ++ (replyOf r).take k) (rs0 ++ [r]) := by
  refine ⟨(replyOf r).drop k, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton]
  · rw [List.map_append, List.map_singleton, List.getLastD_concat]
    exact List.drop_suffix _ _

theorem written_new (rs0 : List (Bool × Nat × Nat)) (r : Bool × Nat × Nat) :
    Written (rs0.map replyOf).flatten (rs0 ++ [r]) := by
  have := written_snoc rs0 r 0
  rwa [List.take_zero, List.append_nil] at this

theorem written_sent {s : IntState} {rs : List (Bool × Nat × Nat)} {outs : List UInt64}
    (h : Sent s rs outs) : Written outs rs := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rs0, rfl, -, rfl⟩
  · exact written_all rs
  · exact written_snoc _ _ _

/-! ## The step's windows -/

/-- No request of the bus clear's pulses names register 0. -/
theorem clearPulse_reg (t : UInt64) : reqReg (clearPulse t) ≠ 0 := by
  unfold clearPulse
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide

/-- No request of the bus clear's flush names register 0. -/
theorem clearFlush_reg (t : UInt64) : reqReg (clearFlush t) ≠ 0 := by
  unfold clearFlush
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide

/-- No request of the display driver's bus clear names register 0. -/
theorem clearReq_reg (t : UInt64) : reqReg (clearReq t) ≠ 0 := by
  unfold clearReq
  split
  · exact clearPulse_reg t
  · exact clearFlush_reg t

/-- No request of the display driver names register 0. -/
theorem hwReq_reg (j ta tb len t : UInt64) : reqReg (hwReq j ta tb len t) ≠ 0 := by
  unfold hwReq
  dsimp only
  repeat' split
  all_goals first
    | rw [reqReg_writeReq _ (by decide)]; decide
    | rw [reqReg_readReq (by decide)]; decide
    | exact clearReq_reg _

/-- The display driver's request is a request of `hwReq`. -/
theorem oledTurn_snd (d : Oled) (l1a l1b l2a l2b l3a l3b : UInt64) :
    ∃ j ta tb len t, (oledTurn d l1a l1b l2a l2b l3a l3b).2 = hwReq j ta tb len t := by
  unfold oledTurn
  simp only [apply_ite Prod.snd, ite_self]
  exact ⟨_, _, _, _, _, rfl⟩

/-- The display's turn never sets `pend` to 1. -/
theorem rd_ne (d : Oled) : 2 + d.rd ≠ 1 := by
  have h : d.rd.toNat ≤ 1 := by
    unfold Oled.rd
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  intro e
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at this
  simp only [UInt64.reduceToNat] at this
  omega

/-- The step's state `g` keeps the parser, the reply in progress, and the display words of the
state `s`. -/
structure Keeps (s g : IntState) : Prop where
  acc : g.acc = s.acc
  rk : g.rk = s.rk
  rpos : g.rpos = s.rpos
  l2a : g.l2a = s.l2a
  l2b : g.l2b = s.l2b
  l3a : g.l3a = s.l3a
  l3b : g.l3b = s.l3b

/-- The window from the state `s` whose result is `p` keeps the parser, the reply, and the
display words, waits for no byte, and requests a register other than 0. -/
structure Quiet (s : IntState) (p : IntState × UInt64) : Prop where
  pend : p.1.pend ≠ 1
  keeps : Keeps s p.1
  reg : reqReg p.2 ≠ 0

theorem quiet_status {s g : IntState} (h : Keeps s g) :
    Quiet s ({ g with pend := 0 }, readReq 7) :=
  ⟨show (0 : UInt64) ≠ 1 by decide, ⟨h.acc, h.rk, h.rpos, h.l2a, h.l2b, h.l3a, h.l3b⟩,
    by rw [reqReg_readReq (by decide)]; decide⟩

/-- The display's turn keeps the parser, the reply, and the display words, waits for no byte,
and requests a register other than 0. -/
theorem displayTurn_quiet (s : IntState) : Quiet s (displayTurn s) := by
  unfold displayTurn
  split
  · exact quiet_status ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨j, ta, tb, len, t, h⟩ := oledTurn_snd s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b
    generalize oledTurn s.disp l1a l1b s.l2a s.l2b s.l3a s.l3b = p at h ⊢
    obtain ⟨d, r⟩ := p
    refine ⟨rd_ne d, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    show reqReg r ≠ 0
    rw [show r = _ from h]
    exact hwReq_reg _ _ _ _ _

/-- The window after a read of register 0 feeds the low byte of the value read to the parser. -/
theorem tick_feed (s : IntState) (v : UInt64) (hp : s.pend = 1) :
    intTick s v = if (feed s.acc (v &&& 255)).2 == 0 then
        ({ s with pend := 0, acc := (feed s.acc (v &&& 255)).1 }, readReq 7)
      else
        ({ s with
            pend := 0, acc := (feed s.acc (v &&& 255)).1, rk := (feed s.acc (v &&& 255)).2,
            rpos := 0, l2a := (numLine 0x4E (feed s.acc (v &&& 255)).1.count).1,
            l2b := (numLine 0x4E (feed s.acc (v &&& 255)).1.count).2,
            l3a := (numLine 0x53 (feed s.acc (v &&& 255)).1.sum).1,
            l3b := (numLine 0x53 (feed s.acc (v &&& 255)).1.sum).2 }, readReq 7) := by
  obtain ⟨pend, acc, rk, rpos, l2a, l2b, l3a, l3b, disp⟩ := s
  subst hp
  simp only [intTick]
  rfl

/-- The window after a status read that shows room in the transmit FIFO, while a reply is in
progress, writes the reply's next byte to register 0. -/
theorem tick_reply (s : IntState) (v : UInt64) (hp : s.pend = 0)
    (hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120) = true) :
    intTick s v =
      ({ s with
          pend := 4, rpos := s.rpos + 1,
          rk := if replyByte s.rk s.acc.count s.acc.sum (s.rpos + 1) == 256 then 0 else s.rk },
        writeReq 0 (replyByte s.rk s.acc.count s.acc.sum s.rpos)) := by
  obtain ⟨pend, acc, rk, rpos, l2a, l2b, l3a, l3b, disp⟩ := s
  subst hp
  dsimp only at hw
  simp only [intTick, show ((0 : UInt64) == 3) = false by decide,
    show ((0 : UInt64) == 1) = false by decide, show ((0 : UInt64) == 0) = true by decide, hw,
    Bool.false_eq_true, ↓reduceIte]

/-- The window after a status read that shows a byte, while no reply is in progress, reads
register 0. -/
theorem tick_read (s : IntState) (v : UInt64) (hp : s.pend = 0)
    (hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120) = false)
    (hr : (s.rk == 0 && v &&& 0x3FF != 0) = true) :
    intTick s v = ({ s with pend := 1 }, readReq 0) := by
  obtain ⟨pend, acc, rk, rpos, l2a, l2b, l3a, l3b, disp⟩ := s
  subst hp
  dsimp only at hw hr
  simp only [intTick, show ((0 : UInt64) == 3) = false by decide,
    show ((0 : UInt64) == 1) = false by decide, show ((0 : UInt64) == 0) = true by decide, hw, hr,
    Bool.false_eq_true, ↓reduceIte]

/-- After any other status read, the window gives the display its turn. -/
theorem tick_display (s : IntState) (v : UInt64) (hp : s.pend = 0)
    (hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120) = false)
    (hr : (s.rk == 0 && v &&& 0x3FF != 0) = false) :
    intTick s v = displayTurn s := by
  obtain ⟨pend, acc, rk, rpos, l2a, l2b, l3a, l3b, disp⟩ := s
  subst hp
  dsimp only at hw hr
  simp only [intTick, show ((0 : UInt64) == 3) = false by decide,
    show ((0 : UInt64) == 1) = false by decide, show ((0 : UInt64) == 0) = true by decide, hw, hr,
    Bool.false_eq_true, ↓reduceIte]

/-- A window from a state with `pend` other than 0 and 1 neither reads nor writes register 0. -/
theorem tick_other (s : IntState) (v : UInt64) (h0 : s.pend ≠ 0) (h1 : s.pend ≠ 1) :
    Quiet s (intTick s v) := by
  obtain ⟨pend, acc, rk, rpos, l2a, l2b, l3a, l3b, disp⟩ := s
  by_cases h3 : pend = 3
  · subst h3
    simp only [intTick]
    exact quiet_status ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have e0 : (pend == 0) = false := by simpa using h0
    have e1 : (pend == 1) = false := by simpa using h1
    have e3 : (pend == 3) = false := by simpa using h3
    simp only [intTick, e0, e1, e3, Bool.false_eq_true, ↓reduceIte]
    split
    · exact displayTurn_quiet _
    · exact quiet_status ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- The state `s` after its parser has read the bytes `p`: the parser's state is that of
`feedAll`, and the display words show its count and sum. -/
structure Shows (s : IntState) (p : List UInt64) : Prop where
  acc : s.acc = (feedAll (Acc.start 0 0) (p.map UInt64.toUInt8)).1
  l2 : (s.l2a, s.l2b) = numLine 0x4E s.acc.count
  l3 : (s.l3a, s.l3b) = numLine 0x53 s.acc.sum

/-- The state `s` after its parser has read the bytes `p` and the step has written the values
`outs`. -/
def Fed (s : IntState) (p outs : List UInt64) : Prop :=
  Shows s p ∧ Sent s (feedAll (Acc.start 0 0) (p.map UInt64.toUInt8)).2 outs

theorem Keeps.shows {s g : IntState} (h : Keeps s g) {p : List UInt64} (hs : Shows s p) :
    Shows g p := by
  obtain ⟨ha, -, -, h2a, h2b, h3a, h3b⟩ := h
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨ha ▸ h1, by rw [h2a, h2b, ha]; exact h2, by rw [h3a, h3b, ha]; exact h3⟩

theorem Keeps.fed {s g : IntState} (h : Keeps s g) {p outs : List UInt64} (hf : Fed s p outs) :
    Fed g p outs := by
  refine ⟨h.shows hf.1, ?_⟩
  have := hf.2
  unfold Sent at this ⊢
  rw [h.acc, h.rk, h.rpos]
  exact this

/-- The invariant of the step's state `s` with the last value read `v`, after the bytes `ins`
read and the values `outs` written.  When the last window read a byte, `pend` is 1, no reply is in
progress, and the parser has read every byte but that one, the low byte of `v`; otherwise it has
read every byte. -/
def IntAt (s : IntState) (v : UInt64) (ins outs : List UInt64) : Prop :=
  (s.pend ≠ 1 ∧ Fed s ins outs) ∨
  (s.pend = 1 ∧ s.rk = 0 ∧ ∃ ins0, ins = ins0 ++ [v &&& 255] ∧ Fed s ins0 outs)

section

variable {α : Type} (B : Bus α)
  (hB : ∀ r r' v, r.toNat < 65536 → r'.toNat < 65536 → r ≠ r' →
    B.writeOf r (B.write r' v) = none)
  (σ : Nat → UInt32) (s : IntState) (v : UInt64) (k : Nat) {ins outs : List UInt64}

/-- The invariant after the window from the state `s`, the last value `v`, and `k` reads, and the
parser's state after that window, which has read every byte read before it. -/
def IntNext (ins outs : List UInt64) : Prop :=
  IntAt (reqNext intTick σ ⟨s, v, k⟩).state (reqNext intTick σ ⟨s, v, k⟩).last
      (ins ++ dataIn B intUart [reqEvent B intTick σ ⟨s, v, k⟩])
      (outs ++ dataOut B intUart [reqEvent B intTick σ ⟨s, v, k⟩]) ∧
    Shows (reqNext intTick σ ⟨s, v, k⟩).state ins

theorem in_rx (x : UInt32) : dataIn B intUart [B.read 0 x] = [UInt64.ofNat x.toNat &&& 255] :=
  dataIn_data B intUart x

theorem out_write {b : UInt64} (hb : b.toNat < 256) :
    dataOut B intUart [B.write 0 (UInt32.ofNat ((writeReq 0 b).toNat % 2 ^ 32))] = [b] :=
  dataOut_write B intUart (by decide) hb

include hB in
/-- A window whose request names a register other than 0 reads and writes no byte. -/
theorem next_quiet {g : IntState} {q : UInt64} (ht : intTick s v = (g, q)) (hq : reqReg q ≠ 0) :
    (reqNext intTick σ ⟨s, v, k⟩).state = g ∧
      dataIn B intUart [reqEvent B intTick σ ⟨s, v, k⟩] = [] ∧
      dataOut B intUart [reqEvent B intTick σ ⟨s, v, k⟩] = [] := by
  obtain ⟨h1, -, -, h3⟩ := reqNext_of (B := B) (σ := σ) (r := ⟨s, v, k⟩) ht
  refine ⟨h1, ?_, ?_⟩ <;> rw [h3] <;> split
  · exact dataIn_write B intUart _ _
  · simp only [dataIn, dataInByte, List.filterMap_cons, List.filterMap_nil]
    rw [B.readOf_read_ne intUart.rx (reqReg q) _ (by decide) (reqReg_lt q) (fun e => hq e.symm)]
    rfl
  · simp only [dataOut, dataOutByte, List.filterMap_cons, List.filterMap_nil]
    rw [hB intUart.tx (reqReg q) _ (by decide) (reqReg_lt q) (fun e => hq e.symm)]
    rfl
  · exact dataOut_read B intUart _ _

include hB in
/-- A window that keeps the parser, the reply, and the display words, waits for no byte, and
names a register other than 0 keeps the invariant. -/
theorem intNext_quiet (h : Quiet s (intTick s v)) (hf : Fed s ins outs) :
    IntNext B σ s v k ins outs := by
  obtain ⟨h1, h2, h3⟩ :=
    next_quiet B hB σ s v k (rfl : intTick s v = ((intTick s v).1, _)) h.reg
  unfold IntNext
  rw [h1, h2, h3, List.append_nil, List.append_nil]
  exact ⟨Or.inl ⟨h.pend, h.keeps.fed hf⟩, h.keeps.shows hf.1⟩

/-- The low byte of a value survives the round trip through `UInt8`. -/
theorem low_byte (v : UInt64) : (v &&& 255).toUInt8.toUInt64 = v &&& 255 := by
  apply toUInt64_toUInt8_of_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_and]
  have := Nat.and_le_right (n := v.toNat) (m := (255 : UInt64).toNat)
  simp only [UInt64.reduceToNat] at this ⊢
  omega

include hB in
/-- The window that feeds the byte read keeps the invariant. -/
theorem intNext_feed {ins0 : List UInt64} (hp : s.pend = 1) (hk : s.rk = 0)
    (hf : Fed s ins0 outs) : IntNext B σ s v k (ins0 ++ [v &&& 255]) outs := by
  have hF : feedAll (Acc.start 0 0) ((ins0 ++ [v &&& 255]).map UInt64.toUInt8) =
      ((feed s.acc (v &&& 255)).1, (feedAll (Acc.start 0 0) (ins0.map UInt64.toUInt8)).2 ++
        if (feed s.acc (v &&& 255)).2 == 0 then []
        else [((feed s.acc (v &&& 255)).2 == 1, (feed s.acc (v &&& 255)).1.count.toNat,
          (feed s.acc (v &&& 255)).1.sum.toNat)]) := by
    rw [List.map_append, List.map_singleton, feedAll_snoc, low_byte, ← hf.1.acc]
  have hout0 :
      outs = ((feedAll (Acc.start 0 0) (ins0.map UInt64.toUInt8)).2.map replyOf).flatten := by
    rcases hf.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hk] at h
      simp at h
  have hq : reqReg (readReq 7) ≠ 0 := by rw [reqReg_readReq (by decide)]; decide
  rcases feed_out s.acc (v &&& 255) with h0 | h12
  · have he : ((feed s.acc (v &&& 255)).2 == 0) = true := by rw [h0]; rfl
    have ht := tick_feed s v hp
    simp only [he, ↓reduceIte] at ht
    obtain ⟨n1, n2, n3⟩ := next_quiet B hB σ s v k ht hq
    unfold IntNext
    rw [n1, n2, n3, List.append_nil, List.append_nil]
    obtain ⟨hc, hs⟩ := feed_keep s.acc (v &&& 255) h0
    have hsh : Shows { s with pend := 0, acc := (feed s.acc (v &&& 255)).1 }
        (ins0 ++ [v &&& 255]) :=
      ⟨by rw [hF], by rw [hc]; exact hf.1.l2, by rw [hs]; exact hf.1.l3⟩
    refine ⟨Or.inl ⟨show (0 : UInt64) ≠ 1 by decide, hsh, Or.inl ⟨hk, ?_⟩⟩, hsh⟩
    rw [hF, h0]
    simpa using hout0
  · have hne : ((feed s.acc (v &&& 255)).2 == 0) = false := by
      rcases h12 with h | h <;> rw [h] <;> rfl
    have ht := tick_feed s v hp
    rw [hne] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨n1, n2, n3⟩ := next_quiet B hB σ s v k ht hq
    unfold IntNext
    rw [n1, n2, n3, List.append_nil, List.append_nil]
    have hsh : Shows { s with
        pend := 0, acc := (feed s.acc (v &&& 255)).1, rk := (feed s.acc (v &&& 255)).2,
        rpos := 0, l2a := (numLine 0x4E (feed s.acc (v &&& 255)).1.count).1,
        l2b := (numLine 0x4E (feed s.acc (v &&& 255)).1.count).2,
        l3a := (numLine 0x53 (feed s.acc (v &&& 255)).1.sum).1,
        l3b := (numLine 0x53 (feed s.acc (v &&& 255)).1.sum).2 } (ins0 ++ [v &&& 255]) :=
      ⟨by rw [hF], rfl, rfl⟩
    refine ⟨Or.inl ⟨show (0 : UInt64) ≠ 1 by decide, hsh, Or.inr ⟨h12, ?_⟩⟩, hsh⟩
    refine ⟨(feedAll (Acc.start 0 0) (ins0.map UInt64.toUInt8)).2, ?_, ?_, ?_⟩
    · rw [hF, hne]
      rfl
    · show 0 < (replyOf _).length
      simp only [replyOf, List.length_map]
      exact length_replyText_pos _ _ _
    · show outs = _ ++ List.take 0 _
      rw [List.take_zero, List.append_nil]
      exact hout0

/-- The window that writes a reply byte keeps the invariant. -/
theorem intNext_reply (hp : s.pend = 0) (hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120) = true)
    (hf : Fed s ins outs) : IntNext B σ s v k ins outs := by
  have hk : s.rk ≠ 0 := by
    simp only [Bool.and_eq_true, bne_iff_ne] at hw
    exact hw.1
  obtain ⟨hsent, hb⟩ := sent_byte hf.2 hk
  obtain ⟨n1, -, n3⟩ :=
    next_write (B := B) (σ := σ) (r := ⟨s, v, k⟩) (tick_reply s v hp hw)
      (reqWrite_writeReq _ (by decide))
  unfold IntNext
  rw [n1, n3, reqReg_writeReq _ (by decide), dataIn_write B intUart, out_write B hb,
    List.append_nil]
  exact ⟨Or.inl ⟨show (4 : UInt64) ≠ 1 by decide,
    ⟨⟨hf.1.acc, hf.1.l2, hf.1.l3⟩, hsent⟩⟩,
    ⟨hf.1.acc, hf.1.l2, hf.1.l3⟩⟩

/-- The window that reads a byte keeps the invariant. -/
theorem intNext_read (hp : s.pend = 0) (hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120) = false)
    (hr : (s.rk == 0 && v &&& 0x3FF != 0) = true) (hf : Fed s ins outs) :
    IntNext B σ s v k ins outs := by
  have hk : s.rk = 0 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    exact hr.1
  obtain ⟨n1, n2, n3⟩ :=
    next_read (B := B) (σ := σ) (r := ⟨s, v, k⟩) (tick_read s v hp hw hr)
      (reqWrite_readReq (by decide))
  unfold IntNext
  rw [n1, n2, n3, reqReg_readReq (by decide), in_rx B, dataOut_read B intUart, List.append_nil]
  have hkp : Keeps s { s with pend := 1 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨Or.inr ⟨rfl, hk, ins, rfl, hkp.fed hf⟩, hkp.shows hf.1⟩

include hB in
/-- One window keeps the invariant, and the parser's state after it has read every byte read
before it. -/
theorem intAt_next (r : ReqState IntState) (h : IntAt r.state r.last ins outs) :
    IntAt (reqNext intTick σ r).state (reqNext intTick σ r).last
        (ins ++ dataIn B intUart [reqEvent B intTick σ r])
        (outs ++ dataOut B intUart [reqEvent B intTick σ r]) ∧
      Shows (reqNext intTick σ r).state ins := by
  obtain ⟨s, v, k⟩ := r
  change IntAt s v ins outs at h
  change IntNext B σ s v k ins outs
  rcases h with ⟨hp, hf⟩ | ⟨hp, hk, ins0, rfl, hf⟩
  · by_cases h0 : s.pend = 0
    · cases hw : (s.rk != 0 && (v >>> 16) &&& 0x3FF < 120)
      · cases hr : (s.rk == 0 && v &&& 0x3FF != 0)
        · have hq : Quiet s (intTick s v) := by
            rw [tick_display s v h0 hw hr]
            exact displayTurn_quiet s
          exact intNext_quiet B hB σ s v k hq hf
        · exact intNext_read B σ s v k h0 hw hr hf
      · exact intNext_reply B σ s v k h0 hw hf
    · exact intNext_quiet B hB σ s v k (tick_other s v h0 hp) hf
  · exact intNext_feed B hB σ s v k hp hk hf

include hB in
/-- The invariant holds before every window from `intInit`. -/
theorem intAt_run : ∀ n,
    IntAt (reqRun intTick intInit σ n).state (reqRun intTick intInit σ n).last
      (dataIn B intUart (windows (reqTrace B intTick intInit σ) n))
      (dataOut B intUart (windows (reqTrace B intTick intInit σ) n))
  | 0 => Or.inl ⟨show (2 : UInt64) ≠ 1 by decide,
      ⟨⟨rfl, (by decide +kernel : (intInit.l2a, intInit.l2b) = numLine 0x4E intInit.acc.count),
        (by decide +kernel : (intInit.l3a, intInit.l3b) = numLine 0x53 intInit.acc.sum)⟩,
        Or.inl ⟨rfl, rfl⟩⟩⟩
  | n + 1 => by
      rw [windows, dataIn_append, dataOut_append]
      exact (intAt_next B hB σ _ (intAt_run n)).1

end

/-- The first `n` windows hold `n` accesses. -/
theorem length_windows {α : Type} (B : Bus α) (σ : Nat → UInt32) :
    ∀ n, (windows (reqTrace B intTick intInit σ) n).length = n
  | 0 => rfl
  | n + 1 => by rw [windows, List.length_append, length_windows B σ n]; rfl

/-- For every bus whose `writeOf r` gives `none` on writes of other registers, every sequence `σ`
of the values read, and every number `N` of windows from `intInit` below `2 ^ 64`, with `bs` the
bytes that the windows read from register 0 and `replies` the replies of `specRun` for the
complete lines of `bs`: (a) the values that the windows write to register 0 begin the
concatenation of `replies`; (b) after one more window, the step's parser state is that of
`feedAll` over `bs`, and its display words are `numLine 0x4E` of its count and `numLine 0x53` of
its sum, which `numLine_eq` gives as the text "N" and the count and "S" and the sum; and (c) the
part of the replies not yet written is a suffix of the last reply. -/
theorem int_replies {α : Type} (B : Bus α)
    (hB : ∀ r r' v, r.toNat < 65536 → r'.toNat < 65536 → r ≠ r' →
      B.writeOf r (B.write r' v) = none)
    (σ : Nat → UInt32) (N : Nat) (hN : N < 2 ^ 64) :
    let w := windows (reqTrace B intTick intInit σ) N
    let bs := (dataIn B intUart w).map UInt64.toUInt8
    let replies := (specRun (0, 0) (completeLines bs)).map replyOf
    let st := (reqRun intTick intInit σ (N + 1)).state
    dataOut B intUart w <+: replies.flatten ∧
      (st.acc = (feedAll (Acc.start 0 0) bs).1 ∧ (st.l2a, st.l2b) = numLine 0x4E st.acc.count ∧
        (st.l3a, st.l3b) = numLine 0x53 st.acc.sum) ∧
      ∃ rest, dataOut B intUart w ++ rest = replies.flatten ∧ rest <:+ replies.getLastD [] := by
  intro w bs replies st
  have hrun := intAt_run B hB σ N
  have hsh := (intAt_next B hB σ _ hrun).2
  have hlen : (completeLines bs).length < 2 ^ 64 := by
    have h1 := length_lines_le bs
    have h2 : (dataIn B intUart w).length ≤ w.length :=
      List.length_filterMap_le (dataInByte B intUart) w
    have h3 : w.length = N := length_windows B σ N
    have h4 : bs.length = (dataIn B intUart w).length := List.length_map _
    omega
  have hrs : (feedAll (Acc.start 0 0) bs).2 = specRun (0, 0) (completeLines bs) :=
    feedAll_lines bs hlen
  have hwritten : Written (dataOut B intUart w) (specRun (0, 0) (completeLines bs)) := by
    rw [← hrs]
    rcases hrun with ⟨-, hf⟩ | ⟨-, hk, ins0, hin, hf⟩
    · exact written_sent hf.2
    · have hout0 : dataOut B intUart w =
          ((feedAll (Acc.start 0 0) (ins0.map UInt64.toUInt8)).2.map replyOf).flatten := by
        rcases hf.2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [hk] at h
          simp at h
      simp only [bs]
      change dataIn B intUart w = _ at hin
      rw [hin, List.map_append, List.map_singleton, feedAll_snoc, hout0]
      split
      · rw [List.append_nil]
        exact written_all _
      · exact written_new _ _
  obtain ⟨rest, h1, h2⟩ := hwritten
  exact ⟨⟨rest, h1⟩, ⟨hsh.acc, hsh.l2, hsh.l3⟩, rest, h1, h2⟩

#print axioms int_replies

/-! ## The parser on every bus -/

/-- The bus whose events record whether they write, the register, and the value. -/
def recBus : Bus (Bool × UInt64 × UInt32) where
  read r v := (false, r, v)
  write r v := (true, r, v)
  readOf r e := if e.1 = false ∧ e.2.1 = r then some e.2.2 else none
  writeOf r e := if e.1 = true ∧ e.2.1 = r then some e.2.2 else none
  readOf_read r v := by simp
  readOf_read_ne r r' v _ _ h := by simp [Ne.symm h]
  readOf_write r r' v := by simp
  writeOf_write r v := by simp
  writeOf_read r r' v := by simp

/-- `recBus` meets the law of `int_replies` for writes. -/
theorem recBus_write (r r' : UInt64) (v : UInt32) (_ : r.toNat < 65536) (_ : r'.toNat < 65536)
    (h : r ≠ r') : recBus.writeOf r (recBus.write r' v) = none := by
  simp [recBus, Ne.symm h]

/-- The bytes that a window reads from register 0 are the same on every bus. -/
theorem dataIn_bus {α β : Type} (B : Bus α) (B' : Bus β) (σ : Nat → UInt32)
    (r : ReqState IntState) :
    dataIn B intUart [reqEvent B intTick σ r] = dataIn B' intUart [reqEvent B' intTick σ r] := by
  unfold reqEvent
  split
  · rw [dataIn_write, dataIn_write]
  · by_cases h : reqReg (intTick r.state r.last).2 = 0
    · rw [h, in_rx, in_rx]
    · simp only [dataIn, dataInByte, List.filterMap_cons, List.filterMap_nil]
      rw [B.readOf_read_ne intUart.rx _ _ (by decide) (reqReg_lt _) (fun e => h e.symm),
        B'.readOf_read_ne intUart.rx _ _ (by decide) (reqReg_lt _) (fun e => h e.symm)]

/-- The bytes that the windows read from register 0 are the same on every bus. -/
theorem dataIn_windows_bus {α β : Type} (B : Bus α) (B' : Bus β) (σ : Nat → UInt32) :
    ∀ n, dataIn B intUart (windows (reqTrace B intTick intInit σ) n) =
      dataIn B' intUart (windows (reqTrace B' intTick intInit σ) n)
  | 0 => rfl
  | n + 1 => by
      rw [windows, windows, dataIn_append, dataIn_append, dataIn_windows_bus B B' σ n]
      exact congrArg (_ ++ ·) (dataIn_bus B B' σ _)

/-- Part (b) of `int_replies` for every bus: after `N + 1` windows from `intInit`, the step's parser
state is that of `feedAll` over the bytes that the first `N` windows read from register 0, and its
display words are `numLine 0x4E` of its count and `numLine 0x53` of its sum. -/
theorem int_parser {α : Type} (B : Bus α) (σ : Nat → UInt32) (N : Nat) :
    let bs := (dataIn B intUart (windows (reqTrace B intTick intInit σ) N)).map UInt64.toUInt8
    let st := (reqRun intTick intInit σ (N + 1)).state
    st.acc = (feedAll (Acc.start 0 0) bs).1 ∧ (st.l2a, st.l2b) = numLine 0x4E st.acc.count ∧
      (st.l3a, st.l3b) = numLine 0x53 st.acc.sum := by
  intro bs st
  have hsh := (intAt_next recBus recBus_write σ _ (intAt_run recBus recBus_write σ N)).2
  refine ⟨hsh.acc.trans ?_, hsh.l2, hsh.l3⟩
  rw [dataIn_windows_bus recBus B σ N]

#print axioms int_parser

end TestSupport.RV32.IntSum
