module

public import Demos.Scheme.Refinement.ReadTok

@[expose] public section

/-! The string literals of the reader, for part R4: the machine's scan of a string against the
reference's `readString` (`scan_go`), its loop over the chunks of the string from the first
(`strLoop_spec`), the new string (`build_spec`), and its delivery (`step_string`). -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## The reference's string -/

/-- The program's byte at offset `q`, or 0 past its end. -/
def sb (src : LeanExe.Bytes) (q : Nat) : UInt8 := (srcBytes src).getD q 0

/-- The offset after the character of a string at offset `q`: two bytes for an escape. -/
def escStep (src : LeanExe.Bytes) (q : Nat) : Nat := if sb src q = 92 then q + 2 else q + 1

/-- The byte of the character of a string at offset `q`. -/
def escByte (src : LeanExe.Bytes) (q : Nat) : UInt8 :=
  if sb src q = 92 then sb src (q + 1) else sb src q

/-- The offset of character `k` of a string whose first character is at `p0`. -/
def escPos (src : LeanExe.Bytes) (p0 : Nat) : Nat → Nat
  | 0 => p0
  | k + 1 => escStep src (escPos src p0 k)

/-- The bytes `bs` are the first characters of a string whose first character is at `p0`. -/
def Dec (src : LeanExe.Bytes) (p0 : Nat) (bs : List UInt8) : Prop :=
  ∀ k (hk : k < bs.length), bs[k] = escByte src (escPos src p0 k)

theorem sb_of_drop {src : LeanExe.Bytes} {q : Nat} {c : UInt8} {cs : List UInt8}
    (h : (srcBytes src).drop q = c :: cs) : sb src q = c := ReadL.getD_of_drop h

theorem Dec.snoc {src : LeanExe.Bytes} {p0 : Nat} {bs : List UInt8} (hd : Dec src p0 bs) {c : UInt8}
    (hc : c = escByte src (escPos src p0 bs.length)) : Dec src p0 (bs ++ [c]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases e : k < bs.length
  · rw [List.getElem_append_left e]; exact hd k e
  · have : k = bs.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]; simpa using hc

theorem rs_nil (p : Nat) (acc : List UInt8) :
    Demos.Scheme.Semantics.readString p [] acc = .error (.error .incomplete p) := by
  simp [Demos.Scheme.Semantics.readString]

theorem rs_quote (p : Nat) (cs acc : List UInt8) :
    Demos.Scheme.Semantics.readString p (34 :: cs) acc = .ok (.str acc.reverse, p + 1, cs) := by
  simp [Demos.Scheme.Semantics.readString]

theorem rs_bs1 (p : Nat) (acc : List UInt8) :
    Demos.Scheme.Semantics.readString p [92] acc = .error (.error .incomplete (p + 1)) := by
  simp [Demos.Scheme.Semantics.readString]

theorem rs_bs2 (p : Nat) (c : UInt8) (cs acc : List UInt8) :
    Demos.Scheme.Semantics.readString p (92 :: c :: cs) acc =
      if (c == 34 || c == 92) = true then Demos.Scheme.Semantics.readString (p + 2) cs (c :: acc)
      else .error (.error .badString p) := by
  simp [Demos.Scheme.Semantics.readString]

theorem rs_plain (p : Nat) {c : UInt8} (h34 : c ≠ 34) (h92 : c ≠ 92) (cs acc : List UInt8) :
    Demos.Scheme.Semantics.readString p (c :: cs) acc =
      if c ≥ 128 then .error (.error .badByte p)
      else Demos.Scheme.Semantics.readString (p + 1) cs (c :: acc) := by
  rw [Demos.Scheme.Semantics.readString.eq_def]
  split <;> simp_all

/-! ## The scan of a string -/

/-- The test of the machine's scan of a string. -/
def scanCond (src : LeanExe.Bytes) (s : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  s.2.2.1 == 0 && s.1 < src.size && src.get s.1 != 34

/-- The step of the machine's scan of a string: the offset, the count of characters, and the
status and the irritant of an error. -/
def scanStep (src : LeanExe.Bytes) (s : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if src.get s.1 == 92 then
    if s.1 + 1 ≥ src.size then (s.1, s.2.1, S_READ + M_INCOMPLETE, s.1 + 1)
    else if src.get (s.1 + 1) == 34 || src.get (s.1 + 1) == 92 then (s.1 + 2, s.2.1 + 1, 0, 0)
    else (s.1, s.2.1, S_READ + M_STRING, s.1)
  else if src.get s.1 ≥ 128 then (s.1, s.2.1, S_READ + M_BYTE, s.1)
  else (s.1 + 1, s.2.1 + 1, 0, 0)

/-- The end `s` of the machine's scan of a string whose first character is at `p0`, for the
reference's result: the error's status and offset, the end of the input, or the closing double
quote at `p' - 1` after the characters `bs`. -/
def ScanRes (src : LeanExe.Bytes) (p0 : Nat) (s : UInt64 × UInt64 × UInt64 × UInt64) :
    Except ReadFault (Datum × Nat × List UInt8) → Prop
  | .error (.error e pos) => (s.2.2.1 = S_READ + readEntry e ∧ s.2.2.2 = UInt64.ofNat pos) ∨
      (s.2.2.1 = 0 ∧ src.size ≤ s.1 ∧ e = .incomplete ∧ pos = src.data.size)
  | .error (.restriction _) => False
  | .ok (d, p', rest) => ∃ bs, d = .str bs ∧
      s = (UInt64.ofNat (p' - 1), UInt64.ofNat bs.length, 0, 0) ∧ 1 ≤ p' ∧
      p' ≤ src.data.size ∧ (srcBytes src).drop (p' - 1) = 34 :: rest ∧
      escPos src p0 bs.length = p' - 1 ∧ Dec src p0 bs ∧ bs.length + p0 ≤ p' - 1

theorem go_err {src : LeanExe.Bytes} {e : UInt64} (he : (e == 0) = false) (k : Nat)
    (a b d : UInt64) :
    LeanExe.repeatWhile.go (scanCond src) (scanStep src) k (a, b, e, d) = (a, b, e, d) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [LeanExe.repeatWhile.go, ite_eq_right (by unfold scanCond; dsimp only; rw [he]; simp)]

theorem scanStep_eq (src : LeanExe.Bytes) (a b e d : UInt64) :
    scanStep src (a, b, e, d) =
      if src.get a == 92 then
        if a + 1 ≥ src.size then (a, b, S_READ + M_INCOMPLETE, a + 1)
        else if src.get (a + 1) == 34 || src.get (a + 1) == 92 then (a + 2, b + 1, 0, 0)
        else (a, b, S_READ + M_STRING, a)
      else if src.get a ≥ 128 then (a, b, S_READ + M_BYTE, a)
      else (a + 1, b + 1, 0, 0) := rfl

theorem ne_byte {c : UInt8} {k : UInt8} (h : c ≠ k) : (c.toUInt64 == k.toUInt64) = false := by
  rw [toUInt64_beq]; simpa using h

/-- The machine's scan of a string from offset `p`, with the characters `acc` read so far, ends
where the reference's `readString` ends. -/
theorem scan_go {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32) {p0 : Nat} :
    ∀ (k p : Nat) (l acc : List UInt8), (srcBytes src).drop p = l → p ≤ src.data.size →
      src.data.size - p < k → escPos src p0 acc.length = p → Dec src p0 acc.reverse →
      acc.length + p0 ≤ p →
      ScanRes src p0 (LeanExe.repeatWhile.go (scanCond src) (scanStep src) k
        (UInt64.ofNat p, UInt64.ofNat acc.length, 0, 0))
        (Demos.Scheme.Semantics.readString p l acc)
  | 0, _, _, _, _, _, hk, _, _, _ => absurd hk (by omega)
  | k + 1, p, l, acc, hl, hp, hk, hpos, hdec, hcnt => by
    have hsz : src.size = UInt64.ofNat src.data.size := rfl
    rw [LeanExe.repeatWhile.go]
    rcases l with _ | ⟨c, cs⟩
    · have hpe : p = src.data.size := by
        have := congrArg List.length hl
        rw [List.length_drop, srcBytes_length] at this; simp at this; omega
      have hc : scanCond src (UInt64.ofNat p, UInt64.ofNat acc.length, 0, 0) = false := by
        unfold scanCond
        rw [hsz, hpe]; simp
      rw [hc, rs_nil]
      exact Or.inr ⟨rfl, by rw [hsz, hpe]; exact UInt64.le_refl _, rfl, hpe⟩
    have hpl : p < src.data.size := by
      have := congrArg List.length hl
      rw [List.length_drop, srcBytes_length] at this; simp at this; omega
    have hget := srcGet (q := p) (by omega) hl
    have hlt : UInt64.ofNat p < src.size := by
      rw [hsz, UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]; exact hpl
    by_cases h34 : c = 34
    · subst h34
      have hc : scanCond src (UInt64.ofNat p, UInt64.ofNat acc.length, 0, 0) = false := by
        unfold scanCond; rw [hget]; simp
      rw [hc, rs_quote]
      exact ⟨acc.reverse, rfl, by rw [List.length_reverse]; rfl, by omega, by omega, hl,
        by rw [List.length_reverse]; exact hpos, hdec, by rw [List.length_reverse]; omega⟩
    have hc : scanCond src (UInt64.ofNat p, UInt64.ofNat acc.length, 0, 0) = true := by
      have hne : (c.toUInt64 == 34) = false := ne_byte (k := 34) h34
      unfold scanCond
      dsimp only
      rw [hget, bne, hne]
      simp [hlt]
    rw [hc, ite_eq_left rfl]
    have hp1 : UInt64.ofNat p + 1 = UInt64.ofNat (p + 1) := (UInt64.ofNat_add _ 1).symm
    have hp2 : UInt64.ofNat p + 2 = UInt64.ofNat (p + 2) := (UInt64.ofNat_add _ 2).symm
    have hn1 : UInt64.ofNat acc.length + 1 = UInt64.ofNat (c :: acc).length :=
      (UInt64.ofNat_add _ 1).symm
    by_cases h92 : c = 92
    · subst h92
      have hs92 : (src.get (UInt64.ofNat p) == 92) = true := by rw [hget]; rfl
      rw [scanStep_eq, ite_eq_left hs92]
      rcases cs with _ | ⟨d, ds⟩
      · have hpe : p + 1 = src.data.size := by
          have := congrArg List.length hl
          rw [List.length_drop, srcBytes_length] at this; simp at this; omega
        have hge : UInt64.ofNat p + 1 ≥ src.size := by rw [hp1, hsz, hpe]; exact UInt64.le_refl _
        rw [ite_eq_left hge, rs_bs1, go_err (e := S_READ + M_INCOMPLETE) (by decide)]
        exact Or.inl ⟨rfl, by rw [hp1]⟩
      have hp2l : p + 1 < src.data.size := by
        have := congrArg List.length hl
        rw [List.length_drop, srcBytes_length] at this; simp at this; omega
      have hge : ¬ (UInt64.ofNat p + 1 ≥ src.size) := by
        rw [hp1, hsz, GE.ge, UInt64.le_iff_toNat_le, toNat_ofNat' (by omega),
          toNat_ofNat' (by omega)]; omega
      have hl1 : (srcBytes src).drop (p + 1) = d :: ds := by rw [← List.drop_drop, hl]; rfl
      have hget1 := srcGet (q := p + 1) (by omega) hl1
      rw [ite_eq_right hge, hp1, hget1, rs_bs2]
      have hd : ((d.toUInt64 == 34 || d.toUInt64 == 92) = true) ↔ ((d == 34 || d == 92) = true) := by
        rw [show (34 : UInt64) = (34 : UInt8).toUInt64 from rfl,
          show (92 : UInt64) = (92 : UInt8).toUInt64 from rfl, toUInt64_beq, toUInt64_beq]
      by_cases hok : (d == 34 || d == 92) = true
      · rw [ite_eq_left (hd.mpr hok), ite_eq_left hok, hp2, hn1]
        have hl2 : (srcBytes src).drop (p + 2) = ds := by
          show (srcBytes src).drop (p + 1 + 1) = ds; rw [← List.drop_drop, hl1]; rfl
        refine scan_go hs k (p + 2) ds (d :: acc) hl2 (by omega) (by omega) ?_ ?_ (by simp; omega)
        · show escStep src (escPos src p0 acc.length) = p + 2
          rw [hpos]; unfold escStep; rw [ite_eq_left (sb_of_drop hl)]
        · rw [List.reverse_cons]
          refine hdec.snoc ?_
          rw [List.length_reverse, hpos]; unfold escByte
          rw [ite_eq_left (sb_of_drop hl), sb_of_drop hl1]
      · rw [ite_eq_right (fun h => hok (hd.mp h)), ite_eq_right hok,
          go_err (e := S_READ + M_STRING) (by decide)]
        exact Or.inl ⟨rfl, rfl⟩
    · have hs92 : ¬ (src.get (UInt64.ofNat p) == 92) = true := by
        have hne : (c.toUInt64 == 92) = false := ne_byte (k := 92) h92
        rw [hget, hne]; decide
      rw [scanStep_eq, ite_eq_right hs92, rs_plain p h34 h92]
      have h128 : (c.toUInt64 ≥ 128) ↔ c ≥ 128 := by
        rw [GE.ge, GE.ge, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le]; simp
      rw [hget]
      by_cases hc128 : c ≥ 128
      · rw [ite_eq_left (h128.mpr hc128), ite_eq_left hc128,
          go_err (e := S_READ + M_BYTE) (by decide)]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h => hc128 (h128.mp h)), ite_eq_right hc128, hp1, hn1]
        have hl1 : (srcBytes src).drop (p + 1) = cs := by rw [← List.drop_drop, hl]; rfl
        refine scan_go hs k (p + 1) cs (c :: acc) hl1 (by omega) (by omega) ?_ ?_ (by simp; omega)
        · show escStep src (escPos src p0 acc.length) = p + 1
          rw [hpos]; unfold escStep; rw [ite_eq_right (by rw [sb_of_drop hl]; exact h92)]
        · rw [List.reverse_cons]
          refine hdec.snoc ?_
          rw [List.length_reverse, hpos]; unfold escByte
          rw [ite_eq_right (by rw [sb_of_drop hl]; exact h92), sb_of_drop hl]

/-! ## The chunks of a string -/

/-- The step of the machine's loop over byte `i` of word `j` of chunk `c` of a string of `n`
characters: the word so far and the offset of the next character. -/
def byteBody (src : LeanExe.Bytes) (n c j i : UInt64) (bs : UInt64 × UInt64) : UInt64 × UInt64 :=
  if 24 * c + 8 * j + i < n then
    (bs.1 ||| ((if src.get bs.2 == 92 then src.get (bs.2 + 1) else src.get bs.2) <<< (8 * i)),
      if src.get bs.2 == 92 then bs.2 + 2 else bs.2 + 1)
  else bs

/-- The step of the machine's loop over word `j` of chunk `c`: the three words and the offset. -/
def wordBody (src : LeanExe.Bytes) (n c j : UInt64) (acc : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if j == 0 then
    ((LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).1, acc.2.1, acc.2.2.1,
      (LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).2)
  else if j == 1 then
    (acc.1, (LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).1, acc.2.2.1,
      (LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).2)
  else
    (acc.1, acc.2.1, (LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).1,
      (LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) (byteBody src n c j)).2)

/-- The step of the machine's loop over chunk `c` of a string of `n` characters: the machine, the
offset of the next character, the first chunk, and the last chunk. -/
def chunkBody (src : LeanExe.Bytes) (n flag c : UInt64) (st : Machine × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 :=
  let w := LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64), st.2.1) (wordBody src n c)
  let m := allocSlot st.1 (mkKind K_CHUNK CH_BYTES 0 ||| flag) NONE w.1 w.2.1 w.2.2.1
  (if st.2.2.2 == NONE then m else setA m st.2.2.2 m.val, w.2.2.2,
    if st.2.2.1 == NONE then m.val else st.2.2.1, m.val)

theorem readString_eq (src : LeanExe.Bytes) (m : Machine) (p : UInt64) :
    readString src m p =
      if (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.2.1 != 0 then
        fail m (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.2.1
          (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.2.2
      else if (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).1 ≥
          src.size then fail m (S_READ + M_INCOMPLETE) src.size
      else
        deliver { (allocSlot (LeanExe.loop
            (((LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1 + 23) / 24)
            (m, p, NONE, NONE) (chunkBody src
              (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
              (m.flags &&& MUTABLE))).1
          (mkKind K_STRING 0 0 ||| (m.flags &&& MUTABLE))
          (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
          (LeanExe.loop
            (((LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1 + 23) / 24)
            (m, p, NONE, NONE) (chunkBody src
              (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
              (m.flags &&& MUTABLE))).2.2.1 0 0) with
          pos := (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).1 + 1 }
          (allocSlot (LeanExe.loop
            (((LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1 + 23) / 24)
            (m, p, NONE, NONE) (chunkBody src
              (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
              (m.flags &&& MUTABLE))).1
          (mkKind K_STRING 0 0 ||| (m.flags &&& MUTABLE))
          (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
          (LeanExe.loop
            (((LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1 + 23) / 24)
            (m, p, NONE, NONE) (chunkBody src
              (LeanExe.repeatWhile src.size (p, 0, 0, 0) (scanCond src) (scanStep src)).2.1
              (m.flags &&& MUTABLE))).2.2.1 0 0).val := rfl

theorem escPos_mono {src : LeanExe.Bytes} {p0 : Nat} : ∀ {k k' : Nat}, k ≤ k' →
    escPos src p0 k ≤ escPos src p0 k'
  | k, 0, h => by rw [show k = 0 by omega]
  | k, k' + 1, h => by
    by_cases e : k = k' + 1
    · rw [e]
    · have := escPos_mono (src := src) (p0 := p0) (show k ≤ k' by omega)
      show escPos src p0 k ≤ escStep src (escPos src p0 k')
      unfold escStep; split <;> omega

theorem ofNat_lin {c j i : Nat} (h : 24 * c + 8 * j + i < 2 ^ 64) :
    24 * UInt64.ofNat c + 8 * UInt64.ofNat j + UInt64.ofNat i = UInt64.ofNat (24 * c + 8 * j + i) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul,
    toNat_ofNat' (by omega), toNat_ofNat' (by omega), toNat_ofNat' (by omega),
    toNat_ofNat' (by omega)]
  show (((24 * c) % 2 ^ 64 + (8 * j) % 2 ^ 64) % 2 ^ 64 + i) % 2 ^ 64 = _
  omega

/-- The machine's loop over the bytes of word `j` of chunk `c`: word `3 c + j` of the bytes and
the offset after them. -/
theorem byte_loop {src : LeanExe.Bytes} {p0 : Nat} {bs : List UInt8} (hd : Dec src p0 bs)
    (hb : bs.length < 2 ^ 32) (hpos : escPos src p0 bs.length < 2 ^ 32) {c j : Nat}
    (hcj : 24 * c + 8 * j + 8 < 2 ^ 40) :
    LeanExe.loop 8 ((0 : UInt64), UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8 * j))))
        (byteBody src (UInt64.ofNat bs.length) (UInt64.ofNat c) (UInt64.ofNat j)) =
      (packWord bs (3 * c + j),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8 * j + 8)))) := by
  set L := (bs.drop (8 * (3 * c + j))).take 8 with hLdef
  have hL : ∀ i, i < 8 → L.getD i 0 =
      if 24 * c + 8 * j + i < bs.length then bs.getD (24 * c + 8 * j + i) 0 else 0 := by
    intro i hi
    rw [hLdef, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, show 8 * (3 * c + j) + i = 24 * c + 8 * j + i by ring]
    split
    · rfl
    · exact ReadL.getD_of_le (by omega)
  let g : Nat → UInt64 → UInt64 := fun i w => w ||| ((L.getD i 0).toUInt64 <<< (8 * UInt64.ofNat i))
  have H : ∀ i, i ≤ 8 → Nat.fold i (fun i _ s => byteBody src (UInt64.ofNat bs.length)
      (UInt64.ofNat c) (UInt64.ofNat j) (UInt64.ofNat i) s)
      ((0 : UInt64), UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8 * j)))) =
      (Nat.fold i (fun i _ w => g i w) (0 : UInt64),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8 * j + i)))) := by
    intro i hi
    induction i with
    | zero => simp only [Nat.fold_zero, Nat.add_zero]
    | succ i ih =>
      rw [Nat.fold_succ, Nat.fold_succ, ih (by omega)]
      have hmn : escPos src p0 (min bs.length (24 * c + 8 * j + i)) ≤ escPos src p0 bs.length :=
        escPos_mono (by omega)
      unfold byteBody
      dsimp only
      rw [ofNat_lin (by omega)]
      by_cases hk : 24 * c + 8 * j + i < bs.length
      · rw [ite_eq_left ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mpr hk)]
        rw [show min bs.length (24 * c + 8 * j + i) = 24 * c + 8 * j + i by omega,
          show min bs.length (24 * c + 8 * j + (i + 1)) = 24 * c + 8 * j + i + 1 by omega]
        set k := 24 * c + 8 * j + i with hkdef
        have hq : escPos src p0 k < 2 ^ 32 := by
          have := escPos_mono (src := src) (p0 := p0) (show k ≤ bs.length by omega); omega
        have hg0 : src.get (UInt64.ofNat (escPos src p0 k)) = (sb src (escPos src p0 k)).toUInt64 :=
          ReadL.get_ofNat src (by omega)
        have hg1 : src.get (UInt64.ofNat (escPos src p0 k) + 1) =
            (sb src (escPos src p0 k + 1)).toUInt64 := by
          rw [ReadL.ofNat_add_one]; exact ReadL.get_ofNat src (by omega)
        have hbk : bs.getD k 0 = escByte src (escPos src p0 k) := by
          rw [ReadL.getD_of_lt hk]; exact hd k hk
        rw [hg0, hg1]
        have hgi : g i (Nat.fold i (fun i _ w => g i w) 0) = Nat.fold i (fun i _ w => g i w) 0 |||
            ((escByte src (escPos src p0 k)).toUInt64 <<< (8 * UInt64.ofNat i)) := by
          show _ ||| ((L.getD i 0).toUInt64 <<< _) = _
          rw [hL i (by omega), ite_eq_left hk, hbk]
        rw [hgi]
        unfold escByte
        by_cases h92 : sb src (escPos src p0 k) = 92
        · have e : ((sb src (escPos src p0 k)).toUInt64 == 92) = true := by rw [h92]; rfl
          rw [ite_eq_left e, ite_eq_left e, ite_eq_left h92, ReadL.ofNat_add_two]
          congr 2
          show _ = escStep src (escPos src p0 k)
          unfold escStep; rw [ite_eq_left h92]
        · have e : ¬ ((sb src (escPos src p0 k)).toUInt64 == 92) = true := by
            have := ne_byte (k := 92) h92; rw [show ((92 : UInt8).toUInt64) = 92 from rfl] at this
            rw [this]; decide
          rw [ite_eq_right e, ite_eq_right e, ite_eq_right h92, ReadL.ofNat_add_one]
          congr 2
          show _ = escStep src (escPos src p0 k)
          unfold escStep; rw [ite_eq_right h92]
      · rw [ite_eq_right (fun h => hk ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mp h))]
        rw [show min bs.length (24 * c + 8 * j + i) = bs.length by omega,
          show min bs.length (24 * c + 8 * j + (i + 1)) = bs.length by omega]
        congr 1
        show _ = _ ||| ((L.getD i 0).toUInt64 <<< _)
        rw [hL i (by omega), ite_eq_right hk, show (UInt8.toUInt64 0) = 0 from rfl,
          UInt64.zero_shiftLeft, or_zero]
  unfold LeanExe.loop
  rw [show (8 : UInt64).toNat = 8 from rfl, H 8 le_rfl]
  congr 1
  apply UInt64.toNat_inj.mp
  have hlen : L.length ≤ 8 := by rw [hLdef]; simp
  rw [ReadL.loop_wsum L g (fun _ _ _ => rfl) 8 le_rfl, packWord_eq, ← hLdef,
    (pk_toNat _ hlen).1, ReadL.foldr_wsum _ 8 hlen]

/-- The machine's loop over the words of chunk `c`: words `3 c`, `3 c + 1`, and `3 c + 2` of the
bytes and the offset after them. -/
theorem word_loop {src : LeanExe.Bytes} {p0 : Nat} {bs : List UInt8} (hd : Dec src p0 bs)
    (hb : bs.length < 2 ^ 32) (hpos : escPos src p0 bs.length < 2 ^ 32) {c : Nat}
    (hc : 24 * c + 24 < 2 ^ 40) :
    LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c))))
      (wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat c)) =
    (packWord bs (3 * c), packWord bs (3 * c + 1), packWord bs (3 * c + 2),
      UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 24)))) := by
  have b0 := byte_loop hd hb hpos (c := c) (j := 0) (by omega)
  have b1 := byte_loop hd hb hpos (c := c) (j := 1) (by omega)
  have b2 := byte_loop hd hb hpos (c := c) (j := 2) (by omega)
  rw [show 24 * c + 8 * 0 = 24 * c by omega, show 24 * c + 8 * 0 + 8 = 24 * c + 8 by omega,
    show 3 * c + 0 = 3 * c by omega] at b0
  rw [show 24 * c + 8 * 1 = 24 * c + 8 by omega,
    show 24 * c + 8 * 1 + 8 = 24 * c + 16 by omega] at b1
  rw [show 24 * c + 8 * 2 = 24 * c + 16 by omega,
    show 24 * c + 8 * 2 + 8 = 24 * c + 24 by omega] at b2
  have w0 : wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat c) (UInt64.ofNat 0)
      ((0 : UInt64), (0 : UInt64), (0 : UInt64), UInt64.ofNat (escPos src p0 (min bs.length (24 * c)))) =
      (packWord bs (3 * c), 0, 0, UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8)))) := by
    unfold wordBody
    rw [ite_eq_left (by decide)]
    dsimp only
    rw [b0]
  have w1 : wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat c) (UInt64.ofNat 1)
      (packWord bs (3 * c), (0 : UInt64), (0 : UInt64),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 8)))) =
      (packWord bs (3 * c), packWord bs (3 * c + 1), 0,
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 16)))) := by
    unfold wordBody
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    dsimp only
    rw [b1]
  have w2 : wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat c) (UInt64.ofNat 2)
      (packWord bs (3 * c), packWord bs (3 * c + 1), (0 : UInt64),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 16)))) =
      (packWord bs (3 * c), packWord bs (3 * c + 1), packWord bs (3 * c + 2),
        UInt64.ofNat (escPos src p0 (min bs.length (24 * c + 24)))) := by
    unfold wordBody
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only
    rw [b2]
  unfold LeanExe.loop
  rw [show (3 : UInt64).toNat = 3 from rfl, Nat.fold_succ, Nat.fold_succ, Nat.fold_succ,
    Nat.fold_zero]
  show wordBody src _ _ (UInt64.ofNat 2) (wordBody src _ _ (UInt64.ofNat 1)
    (wordBody src _ _ (UInt64.ofNat 0) _)) = _
  rw [w0, w1, w2]

/-- Chunk `i` of `C` chunks of the bytes `bs` at the slots from `t`, each linked to the next. -/
def strChunk (bs : List UInt8) (t C i : Nat) : Slot :=
  ⟨mkKind K_CHUNK CH_BYTES 0, if i + 1 < C then ref (t + i + 1) else NONE,
    packWord bs (3 * i), packWord bs (3 * i + 1), packWord bs (3 * i + 2)⟩

theorem kind_set_same {h : Array Slot} {i : Nat} {s : Slot} (hk : s.kind = (h[i]!).kind) (x : Nat) :
    ((h.set! i s)[x]!).kind = (h[x]!).kind := by
  by_cases hi : i < h.size
  · rw [set_get hi]; split
    · next e => rw [hk, e]
    · rfl
  · rw [set_get_out hi]

theorem KeepK.setA {m M : Machine} (hk : KeepK m M) (v w : UInt64) : KeepK m (setA M v w) :=
  ⟨hk.1, fun x hx => by
    show ((M.heap.set! (v >>> 3).toNat _)[x]!).kind = _
    rw [kind_set_same (h := M.heap) (i := (v >>> 3).toNat) (s := ⟨(slotAt M.heap v).kind, w,
      (slotAt M.heap v).b, (slotAt M.heap v).c, (slotAt M.heap v).d⟩) rfl]
    exact hk.2 x hx⟩

/-- The state of the machine's loop over the chunks of a string after `j` steps from `M`. -/
def StrInv (m0 M : Machine) (src : LeanExe.Bytes) (p0 : Nat) (bs : List UInt8) (t C j : Nat)
    (st : Machine × UInt64 × UInt64 × UInt64) : Prop :=
  ((j = 0 ∨ t + j ≤ M.cap.toNat) ∧ Inv st.1 ∧ st.1.status = 0 ∧ st.1.free = NONE ∧
    st.1.top.toNat = t + j ∧ PRegs M st.1 ∧
    (∀ x, x < t → st.1.heap[x]! = M.heap[x]!) ∧
    (∀ i, i < j → st.1.heap[t + i]! = strChunk bs t j i) ∧
    st.2.1 = UInt64.ofNat (escPos src p0 (min bs.length (24 * j))) ∧
    st.2.2.1 = (if j = 0 then NONE else ref t) ∧
    st.2.2.2 = (if j = 0 then NONE else ref (t + j - 1))) ∨
  (M.cap.toNat < t + C ∧ Spent m0 st.1 ∧ KeepK M st.1)

theorem alloc_spent_eq {m0 M : Machine} (hs : Spent m0 M) (kind a b c d : UInt64) :
    allocSlot M kind a b c d = M := by
  unfold allocSlot
  rw [ite_eq_right (by rw [hs.free]; decide), ite_eq_right hs.full,
    fail_of_status (by rw [hs.status]; decide)]

/-- The machine's loop over the chunks of the string `bs`: the chunks at `top` and above, from
the first, or out of space. -/
theorem strLoop_spec {m0 M : Machine} (hm : Inv M) (hf : M.free = NONE) (hl : M.status = 0)
    (hr : ReadRegs m0 M) {src : LeanExe.Bytes} {p0 : Nat} {bs : List UInt8} (hd : Dec src p0 bs)
    (hb : bs.length < 2 ^ 32) (hpos : escPos src p0 bs.length < 2 ^ 32) {t : Nat}
    (ht : M.top.toNat = t) :
    StrInv m0 M src p0 bs t ((bs.length + 23) / 24) ((bs.length + 23) / 24)
      (LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24)) (M, UInt64.ofNat p0, NONE, NONE)
        (chunkBody src (UInt64.ofNat bs.length) 0)) := by
  set C := (bs.length + 23) / 24 with hC
  have hCn : (UInt64.ofNat C).toNat = C := toNat_ofNat' (by omega)
  have hcap := hm.cap_le
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat C) (init := (M, UInt64.ofNat p0, NONE, NONE))
    (f := chunkBody src (UInt64.ofNat bs.length) 0) (StrInv m0 M src p0 bs t C)
    (Or.inl ⟨Or.inl rfl, hm, hl, hf, ht, (rfl : PRegs M M), fun _ _ => rfl,
      fun _ h => absurd h (by omega), by simp [escPos], rfl, rfl⟩)
    (fun j st hj hI => by
      rw [hCn] at hj
      obtain ⟨S, off, fst, lst⟩ := st
      have hw := word_loop hd hb hpos (c := j) (by omega)
      unfold chunkBody
      dsimp only
      rw [or_zero]
      rcases hI with ⟨hle, hSi, hSs, hSf, hSt, hSr, hSb, hSq, hoff, hfst, hlst⟩ | ⟨hlt, hsp, hkk⟩
      · simp only at hle hSi hSs hSf hSt hSr hSb hSq hoff hfst hlst
        rw [hoff, hw]
        dsimp only
        have hcapS : S.cap = M.cap := by rw [hSr]
        by_cases hc : S.top < S.cap
        · have hsz : S.top.toNat < S.heap.size := by rw [hSi.size]; exact hc
          rw [alloc_eq hSi hSf hc]
          have htop1 := top_succ_toNat hSi hc
          have hct : S.top.toNat < S.cap.toNat := hc
          rw [hcapS, hSt] at hct
          have hinv1 := inv_alloc hSi hSf hc (kind := mkKind K_CHUNK CH_BYTES 0)
            (mkKind_and_marked (by decide) (by decide))
            NONE (packWord bs (3 * j)) (packWord bs (3 * j + 1)) (packWord bs (3 * j + 2))
          generalize hsl : (⟨mkKind K_CHUNK CH_BYTES 0, NONE, packWord bs (3 * j),
            packWord bs (3 * j + 1), packWord bs (3 * j + 2)⟩ : Slot) = sl at hinv1 ⊢
          generalize hS1 : ({ S with heap := S.heap.set! S.top.toNat sl, val := ref S.top.toNat, top := S.top + 1 } : Machine) = S1 at hinv1 ⊢
          have hS1c : S1.cap.toNat = M.cap.toNat := by rw [← hS1]; show S.cap.toNat = _; rw [hcapS]
          have hS1h : ∀ x, S1.heap[x]! = if x = t + j then sl else S.heap[x]! := by
            intro x; rw [← hS1]; show (S.heap.set! _ _)[x]! = _; rw [set_get hsz, hSt]
          have hS1t : S1.top.toNat = t + j + 1 := by rw [← hS1]; show (S.top + 1).toNat = _; omega
          have hS1v : S1.val = ref (t + j) := by rw [← hS1]; show ref S.top.toNat = _; rw [hSt]
          have hS1r : PRegs M S1 := by
            rw [← hS1]; unfold PRegs at hSr ⊢; rw [hSr]
          have hS1s : S1.status = 0 := by rw [← hS1]; exact hSs
          have hS1f : S1.free = NONE := by rw [← hS1]; exact hSf
          left
          by_cases hj0 : j = 0
          · subst hj0
            simp only [if_true, ite_true] at hlst hfst
            rw [hlst, hfst, ite_eq_left (by decide), ite_eq_left (by decide)]
            refine ⟨Or.inr (by omega), hinv1, hS1s, hS1f, hS1t, hS1r, fun x hx => ?_,
              fun i hi => ?_, rfl, by rw [hS1v]; simp, by rw [hS1v]; simp⟩
            · rw [hS1h, ite_eq_right (by omega), hSb x hx]
            · rw [hS1h, ite_eq_left (by omega), ← hsl]
              have : i = 0 := by omega
              subst this; simp [strChunk]
          · have hj1 : t + j - 1 < 2 ^ 61 := by omega
            have hlst' : lst = ref (t + j - 1) := by rw [hlst, ite_eq_right hj0]
            have hfst' : fst = ref t := by rw [hfst, ite_eq_right hj0]
            have ht1 := hm.top_pos
            have hne : ∀ x, 1 ≤ x → x < 2 ^ 61 → (ref x == NONE) = false := fun x h1 hx => by
              simp [ref_ne_none h1 hx]
            rw [hlst', hfst', ite_eq_right (by rw [hne _ (by omega) hj1]; decide),
              ite_eq_right (by rw [hne _ (by omega) (by omega)]; decide)]
            have hprev : S1.heap[t + j - 1]! = strChunk bs t j (j - 1) := by
              rw [hS1h, ite_eq_right (by omega), show t + j - 1 = t + (j - 1) by omega,
                hSq (j - 1) (by omega)]
            have hslot : slotAt S1.heap (ref (t + j - 1)) = strChunk bs t j (j - 1) := by
              unfold slotAt; rw [refIdx_ref hj1, hprev]
            generalize hsw : (⟨(strChunk bs t j (j - 1)).kind, S1.val, (strChunk bs t j (j - 1)).b,
              (strChunk bs t j (j - 1)).c, (strChunk bs t j (j - 1)).d⟩ : Slot) = sw
            have hinv2 := inv_write hinv1 hS1f (k := t + j - 1) (by rw [hS1t]; omega) sw
              (by rw [hprev, ← hsw])
            have hsz1 : t + j - 1 < S1.heap.size := by rw [hinv1.size, hS1c]; omega
            have e2 : setA S1 (ref (t + j - 1)) S1.val = { S1 with heap := S1.heap.set! (t + j - 1) sw } := by
              unfold setA; rw [hslot, refIdx_ref hj1, ← hsw]
            rw [e2]
            refine ⟨Or.inr (by omega), hinv2, hS1s, hS1f, hS1t, by unfold PRegs at hS1r ⊢; rw [hS1r],
              fun x hx => ?_, fun i hi => ?_, rfl, by simp [hj0], by rw [hS1v]; simp⟩
            · show (S1.heap.set! _ _)[x]! = _
              rw [set_get hsz1, ite_eq_right (by omega), hS1h, ite_eq_right (by omega), hSb x hx]
            · show (S1.heap.set! _ _)[t + i]! = _
              rw [set_get hsz1]
              by_cases hij : i = j - 1
              · rw [ite_eq_left (by omega), ← hsw, hS1v]
                subst hij
                simp only [strChunk, ite_eq_left (show j - 1 + 1 < j + 1 by omega),
                  ite_eq_right (show ¬ (j - 1 + 1 < j) by omega)]
                congr 2; omega
              · rw [ite_eq_right (by omega), hS1h]
                by_cases hij' : i = j
                · rw [ite_eq_left (by omega), hij', ← hsl]; simp [strChunk]
                · rw [ite_eq_right (by omega), hSq i (by omega)]
                  simp only [strChunk, ite_eq_left (show i + 1 < j by omega),
                    ite_eq_left (show i + 1 < j + 1 by omega)]
        · have hct : ¬ S.top.toNat < S.cap.toNat := hc
          rw [hcapS, hSt] at hct
          have hsp0 := Spent.of_alloc hSi (regs_trans hr hSr.dregs.readRegs) hSf hc hSs
            (mkKind K_CHUNK CH_BYTES 0) NONE (packWord bs (3 * j)) (packWord bs (3 * j + 1))
            (packWord bs (3 * j + 2))
          have hkk0 := KeepK.alloc_full (m := M) ⟨by rw [hSr], fun x hx => by rw [hSb x (ht ▸ hx)]⟩
            hSf hc hSs
            (mkKind K_CHUNK CH_BYTES 0) NONE (packWord bs (3 * j)) (packWord bs (3 * j + 1))
            (packWord bs (3 * j + 2))
          right
          refine ⟨by omega, ?_, ?_⟩
          · exact Spent.ite (fun _ => hsp0) (fun _ => hsp0.setA _ _)
          · split
            · exact hkk0
            · exact hkk0.setA _ _
      · have e := alloc_spent_eq hsp (mkKind K_CHUNK CH_BYTES 0) NONE
          (LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64), off)
            (wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat j))).1
          (LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64), off)
            (wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat j))).2.1
          (LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64), off)
            (wordBody src (UInt64.ofNat bs.length) (UInt64.ofNat j))).2.2.1
        simp only at hsp hkk
        rw [e]
        right
        refine ⟨hlt, Spent.ite (fun _ => hsp) (fun _ => hsp.setA _ _), ?_⟩
        split
        · exact hkk
        · exact hkk.setA _ _)
  rw [hCn] at hfin
  exact hfin

/-! ## The new string -/

/-- The chunks and the header of a new string, from its first chunk, represent its bytes. -/
theorem str_rep {H : Array Slot} {t C T : Nat} {bs : List UInt8} (hC : C = (bs.length + 23) / 24)
    (hb : bs.length < 2 ^ 32) (htT : t + C < T) (h24 : t + C < 2 ^ 24) (ht1 : 1 ≤ t)
    (hq : ∀ i, i < C → H[t + i]! = strChunk bs t C i)
    (hh : H[t + C]! = ⟨mkKind K_STRING 0 0, UInt64.ofNat bs.length,
      if C = 0 then NONE else ref t, 0, 0⟩) :
    StrShape H T false (ref (t + C)) (t + C) bs.length (List.range' t C) ∧
      StrBytes H (List.range' t C) bs := by
  have hcl : ∀ r, r ≤ C → ChunkList H T (chunkOk CH_BYTES false)
      (if r = 0 then NONE else ref (t + C - r)) (List.range' (t + C - r) r) := by
    intro r
    induction r with
    | zero => intro _; trivial
    | succ r ih =>
      intro hr
      rw [ite_eq_right (by omega), List.range'_succ]
      have e := hq (C - (r + 1)) (by omega)
      rw [show t + (C - (r + 1)) = t + C - (r + 1) by omega] at e
      have hkb : kindByte (H[t + C - (r + 1)]!).kind = K_CHUNK := by
        rw [e]; exact kindByte_mkKind (by decide) (by decide)
      have hok : chunkOk CH_BYTES false (H[t + C - (r + 1)]!).kind := by rw [e]; rfl
      refine ⟨⟨rfl, by omega, by omega, by omega⟩, hkb, hok, ?_⟩
      rw [e, show t + C - (r + 1) + 1 = t + C - r by omega]
      have ha : (strChunk bs t C (C - (r + 1))).a = if r = 0 then NONE else ref (t + C - r) := by
        unfold strChunk
        by_cases h0 : r = 0
        · rw [ite_eq_right (by omega), ite_eq_left h0]
        · rw [ite_eq_left (by omega), ite_eq_right h0,
            show t + (C - (r + 1)) + 1 = t + C - r by omega]
      rw [ha]
      exact ih (by omega)
  have hcl' := hcl C le_rfl
  rw [show t + C - C = t by omega] at hcl'
  refine ⟨⟨⟨rfl, by omega, by omega, h24⟩, by rw [hh]; rfl, by rw [hh], hb,
    by rw [List.length_range']; exact hC, by rw [hh]; exact hcl'⟩, fun j hj => ?_⟩
  rw [List.length_range'] at hj
  unfold payload
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_range' (by omega), Option.getD_some,
    Nat.one_mul, hq _ (by omega)]
  unfold strChunk
  have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h3 with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by show j % 3 + 1 = 1; omega)]
    show packWord bs (3 * (j / 3)) = _
    congr 1; omega
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by show j % 3 + 1 = 2; omega)]
    show packWord bs (3 * (j / 3) + 1) = _
    congr 1; omega
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by show j % 3 + 1 = 3; omega)]
    show packWord bs (3 * (j / 3) + 2) = _
    congr 1; omega

/-- The chain of the chunks of a string from `t`, each linked to the next and the last to `NONE`,
ends at `NONE`. -/
theorem str_end {H : Array Slot} {t C : Nat} {bs : List UInt8}
    (hq : ∀ i, i < C → H[t + i]! = strChunk bs t C i) :
    ∀ r, r ≤ C →
      ChunkEnd H (if r = 0 then NONE else ref (t + C - r)) (List.range' (t + C - r) r)
  | 0, _ => if_pos rfl
  | r + 1, hr => by
    rw [List.range'_succ]
    show ChunkEnd H (H[t + C - (r + 1)]!).a (List.range' (t + C - (r + 1) + 1) r)
    have e := hq (C - (r + 1)) (by omega)
    rw [show t + (C - (r + 1)) = t + C - (r + 1) by omega] at e
    rw [e, show t + C - (r + 1) + 1 = t + C - r by omega]
    have ha : (strChunk bs t C (C - (r + 1))).a = if r = 0 then NONE else ref (t + C - r) := by
      unfold strChunk
      by_cases h0 : r = 0
      · rw [ite_eq_right (by omega), ite_eq_left h0]
      · rw [ite_eq_left (by omega), ite_eq_right h0,
          show t + (C - (r + 1)) + 1 = t + C - r by omega]
    rw [ha]
    exact str_end hq r (by omega)

/-- The string's chunks and header after `M`: the string of the bytes `bs` at `top + C` with its
chunks from `top`, or out of space. -/
theorem build_spec {m0 M : Machine} (hm : Inv M) (hf : M.free = NONE) (hl : M.status = 0)
    (hr : ReadRegs m0 M) (hg : Glob M.heap M.top.toNat M.syms) {src : LeanExe.Bytes} {p0 : Nat}
    {bs : List UInt8} (hd : Dec src p0 bs) (hb : bs.length < 2 ^ 32)
    (hpos : escPos src p0 bs.length < 2 ^ 32) {t : Nat} (ht : M.top.toNat = t) {M' : Machine}
    (hM' : allocSlot (LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24))
        (M, UInt64.ofNat p0, NONE, NONE) (chunkBody src (UInt64.ofNat bs.length) 0)).1
      (mkKind K_STRING 0 0) (UInt64.ofNat bs.length)
      (LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24))
        (M, UInt64.ofNat p0, NONE, NONE) (chunkBody src (UInt64.ofNat bs.length) 0)).2.2.1 0 0 = M') :
    (t + (bs.length + 23) / 24 + 1 ≤ M.cap.toNat ∧ Inv M' ∧ M'.status = 0 ∧ M'.free = NONE ∧
      M'.top.toNat = t + (bs.length + 23) / 24 + 1 ∧ PRegs M M' ∧
      M'.val = ref (t + (bs.length + 23) / 24) ∧
      Evo M.heap t M'.heap (t + (bs.length + 23) / 24 + 1) [] ∧
      Glob M'.heap (t + (bs.length + 23) / 24 + 1) M'.syms ∧
      DatumRep M'.heap (t + (bs.length + 23) / 24 + 1) M'.val (.str bs) ∧
      footList M'.heap M'.val (.str bs) =
        (t + (bs.length + 23) / 24) :: List.range' t ((bs.length + 23) / 24)) ∨
    (M.cap.toNat < t + (bs.length + 23) / 24 + 1 ∧ Spent m0 M' ∧ KeepK M M') := by
  have hloop := strLoop_spec hm hf hl hr hd hb hpos ht
  generalize LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24)) (M, UInt64.ofNat p0, NONE, NONE)
    (chunkBody src (UInt64.ofNat bs.length) 0) = st at hloop hM'
  set C := (bs.length + 23) / 24 with hC
  have hcap := hm.cap_le
  have ht1 : 1 ≤ t := ht ▸ hm.top_pos
  rcases hloop with ⟨hle, hSi, hSs, hSf, hSt, hSr, hSb, hSq, -, hfst, -⟩ | ⟨hlt, hsp, hkk⟩
  · have hcapS : st.1.cap = M.cap := by rw [hSr]
    by_cases hc : st.1.top < st.1.cap
    · rw [alloc_eq hSi hSf hc, hfst] at hM'
      have hct : st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcapS, hSt] at hct
      have hsz : st.1.top.toNat < st.1.heap.size := by rw [hSi.size]; exact hc
      have hinv1 := inv_alloc hSi hSf hc (kind := mkKind K_STRING 0 0)
        (mkKind_and_marked (by decide) (by decide)) (UInt64.ofNat bs.length)
        (if C = 0 then NONE else ref t) 0 0
      rw [hM'] at hinv1
      subst hM'
      generalize hhd : (⟨mkKind K_STRING 0 0, UInt64.ofNat bs.length, if C = 0 then NONE else ref t,
        0, 0⟩ : Slot) = hdr at hinv1 ⊢
      rw [hSt] at hsz hinv1 ⊢
      have hget : ∀ x, (st.1.heap.set! (t + C) hdr)[x]! = if x = t + C then hdr else st.1.heap[x]! :=
        fun x => set_get hsz hdr x
      have hqc : ∀ i, i < C → (st.1.heap.set! (t + C) hdr)[t + i]! = strChunk bs t C i := by
        intro i hi; rw [hget, ite_eq_right (by omega), hSq i hi]
      have hh : (st.1.heap.set! (t + C) hdr)[t + C]! = ⟨mkKind K_STRING 0 0, UInt64.ofNat bs.length,
          if C = 0 then NONE else ref t, 0, 0⟩ := by rw [hget, ite_eq_left rfl, ← hhd]
      have hrep := str_rep (H := st.1.heap.set! (t + C) hdr) (T := t + C + 1) hC hb (by omega)
        (by omega) ht1 hqc hh
      have hkeep : ∀ x, x < t → (st.1.heap.set! (t + C) hdr)[x]! = M.heap[x]! := fun x hx => by
        rw [hget, ite_eq_right (by omega), hSb x hx]
      have ev : Evo M.heap t (st.1.heap.set! (t + C) hdr) (t + C + 1) [] :=
        ⟨by omega, fun x hx _ => hkeep x hx, fun x hx => by rw [hkeep x hx],
          fun x hx => absurd hx List.not_mem_nil⟩
      have hnewk : ∀ x, t ≤ x → x < t + C + 1 →
          kindByte ((st.1.heap.set! (t + C) hdr)[x]!).kind = K_CHUNK ∨
          kindByte ((st.1.heap.set! (t + C) hdr)[x]!).kind = K_STRING := by
        intro x h1 h2
        by_cases hxC : x = t + C
        · rw [hxC, hh]; exact Or.inr (kindByte_mkKind (by decide) (by decide))
        · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
          rw [hqc q (by omega)]; exact Or.inl (kindByte_mkKind (by decide) (by decide))
      have hlinks : ChunkLinks (st.1.heap.set! (t + C) hdr) (t + C + 1) := by
        refine ChunkLinks.vector (C := C) (F := fun q => if q < C then t + (C - 1 - q) else t + C)
          (ht ▸ hg.links) (by omega) (fun q q' hq hq' e => ?_) (fun q hq => ?_)
          (fun x hx hne => ⟨?_, ?_⟩) (fun x c h1 h2 hc hli q hq => ?_) (fun q hq => ⟨?_, ?_⟩)
          ⟨?_, ?_⟩
        · by_cases h1 : q < C <;> by_cases h2 : q' < C <;> simp only [h1, h2, ite_true, ite_false] at e <;> omega
        · split <;> exact ⟨by omega, by omega, by omega⟩
        · by_contra hxt
          by_cases hx' : x = t + C
          · exact hne C le_rfl (by simp [hx'])
          · exact hne (C - 1 - (x - t)) (by omega) (by simp only [ite_eq_left (show C - 1 - (x - t) < C by omega)]; omega)
        · have hxt : x < t := by
            by_contra hxt
            by_cases hx' : x = t + C
            · exact hne C le_rfl (by simp [hx'])
            · exact hne (C - 1 - (x - t)) (by omega) (by simp only [ite_eq_left (show C - 1 - (x - t) < C by omega)]; omega)
          rw [hkeep x hxt]
        · intro e
          rw [← ht] at h2
          rcases hg.links.1 x c h1 h2 hc hli with h0 | hu
          · split at e <;> omega
          · have := hu.2.1; split at e <;> omega
        · rw [ite_eq_left hq, hqc (C - 1 - q) (by omega)]
          exact kindByte_mkKind (by decide) (by decide)
        · rw [ite_eq_left hq, hqc (C - 1 - q) (by omega)]
          unfold strChunk
          by_cases h0 : q = 0
          · rw [ite_eq_right (by omega), ite_eq_left h0]
          · rw [ite_eq_left (by omega), ite_eq_right h0, ite_eq_left (show q - 1 < C by omega),
              show t + (C - 1 - q) + 1 = t + (C - 1 - (q - 1)) by omega]
        · rw [ite_eq_right (lt_irrefl C), hh]
          exact Or.inl (kindByte_mkKind (by decide) (by decide))
        · rw [ite_eq_right (lt_irrefl C), hh]
          by_cases h0 : C = 0
          · rw [ite_eq_left h0, ite_eq_left h0]
          · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left (show C - 1 < C by omega),
              show t + (C - 1 - (C - 1)) = t by omega]
      have hglob : Glob (st.1.heap.set! (t + C) hdr) (t + C + 1) st.1.syms := by
        have hsy : st.1.syms = M.syms := by rw [hSr]
        rw [hsy]
        refine (ht ▸ hg).ext (by omega) (ht ▸ ev.keepsOther) (fun x _ hx => ev.kind x (ht ▸ hx))
          (fun x h1 h2 => ?_) (fun x h1 h2 hkb => ?_) hlinks (fun x hu hc => ?_)
        · rcases hnewk x (ht ▸ h1) h2 with e | e <;> rw [e] <;>
            exact ⟨by decide, by unfold ReadKind; decide, by decide, by decide⟩
        · have hxC : x = t + C := by
            by_contra hne
            obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            have hc : kindByte ((st.1.heap.set! (t + C) hdr)[t + q]!).kind = K_CHUNK := by
              rw [hqc q (by omega)]; exact kindByte_mkKind (by decide) (by decide)
            rw [hc] at hkb; exact absurd hkb (by decide)
          rw [hxC]
          refine hrep.1.chunkEndAt ?_
          have hend := str_end hqc C le_rfl
          rw [show t + C - C = t by omega] at hend
          rw [hh]
          exact hend
        · have hxt : t ≤ x := by
            rcases ev.changed hc with hc | hc
            · exact hc
            · exact absurd hc List.not_mem_nil
          have hx2 := hu.2.1
          have husedN : ∀ y, t ≤ y → y < t + C + 1 →
              Used (st.1.heap.set! (t + C) hdr) (t + C + 1) y := fun y h1 h2 =>
            ⟨by omega, h2, by rcases hnewk y h1 h2 with e | e <;> rw [e] <;> decide⟩
          by_cases hxC : x = t + C
          · rw [hxC]
            exact slotFixed_head hh (Or.inl rfl)
              (anchored_link (C = 0) (by omega) fun _ => husedN _ (by omega) (by omega))
          · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            exact slotFixed_bytes (hqc q (by omega)) rfl
              (anchored_link' (q + 1 < C) (by omega) fun _ => husedN _ (by omega) (by omega))
      refine Or.inl ⟨by omega, hinv1, hSs, hSf, by show (st.1.top + 1).toNat = _; rw [top_succ_toNat hSi hc, hSt],
        by unfold PRegs at hSr ⊢; rw [hSr], rfl, ev, hglob, .str hrep.1 hrep.2, ?_⟩
      · show footList _ (ref (t + C)) _ = _
        rw [footList_str _ (by omega), hh]
        dsimp only
        rw [← hC]
        have := chunkList_chainSlots hrep.1.2.2.2.2.2
        rw [List.length_range'] at this
        rw [show (st.1.heap.set! (t + C) hdr)[t + C]!.b = if C = 0 then NONE else ref t by rw [hh]] at this
        rw [this]
    · have hct : ¬ st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcapS, hSt] at hct
      rw [← hM']
      exact Or.inr ⟨by omega, Spent.of_alloc hSi (regs_trans hr hSr.dregs.readRegs) hSf hc hSs _ _ _ _ _,
        KeepK.alloc_full ⟨by rw [hSr], fun x hx => by rw [hSb x (ht ▸ hx)]⟩ hSf hc hSs _ _ _ _ _⟩
  · rw [← hM']
    exact Or.inr ⟨by omega, hsp.alloc _ _ _ _ _, hkk.alloc_spent hsp _ _ _ _ _⟩

theorem ofNat_chunks {n : Nat} (hn : n < 2 ^ 32) :
    (UInt64.ofNat n + 23) / 24 = UInt64.ofNat ((n + 23) / 24) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_add, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
  show (n + 23) % 2 ^ 64 / 24 = _
  omega

/-- A string literal from its opening double quote at `q`. -/
theorem step_string {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {rest : List UInt8} (hb : (srcBytes src).drop q = 34 :: rest) :
    StepOk src m0 (readString src M (UInt64.ofNat (q + 1)))
      (ofRes K prog (Demos.Scheme.Semantics.readString (q + 1) rest [])) := by
  have hs := hc.hs
  have hH := hc.holds
  have hm := hH.inv
  have hle := hc.le
  have hq := hc.lt
  have hdr : (srcBytes src).drop (q + 1) = rest := by rw [← List.drop_drop, hb]; rfl
  have hscan := scan_go hs (p0 := q + 1) src.data.size (q + 1) rest [] hdr (by omega) (by omega) rfl
    (fun k hk => absurd hk (by simp)) (by simp)
  have hrw : LeanExe.repeatWhile src.size (UInt64.ofNat (q + 1), 0, 0, 0) (scanCond src)
      (scanStep src) = LeanExe.repeatWhile.go (scanCond src) (scanStep src) src.data.size
        (UInt64.ofNat (q + 1), UInt64.ofNat ([] : List UInt8).length, 0, 0) := by
    unfold LeanExe.repeatWhile; rw [ReadL.size_toNat src hs]; rfl
  rw [readString_eq, hrw]
  generalize LeanExe.repeatWhile.go (scanCond src) (scanStep src) src.data.size
    (UInt64.ofNat (q + 1), UInt64.ofNat ([] : List UInt8).length, 0, 0) = S at hscan ⊢
  generalize Demos.Scheme.Semantics.readString (q + 1) rest [] = R at hscan ⊢
  rcases R with (⟨e, pos⟩ | rr) | ⟨d, p', rest'⟩
  · rcases hscan with ⟨h1, h2⟩ | ⟨h1, h2, rfl, rfl⟩
    · rw [h1, h2, ite_eq_left (by cases e <;> decide)]
      exact end_error hm hH.live hc.regs e pos
    · rw [h1, ite_eq_right (by decide), ite_eq_left h2]
      exact end_error hm hH.live hc.regs .incomplete src.data.size
  · exact absurd hscan id
  obtain ⟨bs, rfl, hS, hp1, hp2, hdrop, hposn, hdec, hcnt⟩ := hscan
  have hpl : p' - 1 < src.data.size := by
    have := congrArg List.length hdrop
    rw [List.length_drop, srcBytes_length] at this; simp at this; omega
  have hn : bs.length < 2 ^ 32 := by omega
  rw [hS]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (show ¬ (UInt64.ofNat (p' - 1) ≥ src.size) by
    rw [GE.ge, UInt64.le_iff_toNat_le, ReadL.size_toNat src hs, toNat_ofNat' (by omega)]; omega)]
  have hflag : M.flags &&& MUTABLE = 0 := by rw [hc.flags]; decide
  rw [hflag, or_zero, ofNat_chunks hn]
  generalize hM' : allocSlot (LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24))
      (M, UInt64.ofNat (q + 1), NONE, NONE) (chunkBody src (UInt64.ofNat bs.length) 0)).1
    (mkKind K_STRING 0 0) (UInt64.ofNat bs.length)
    (LeanExe.loop (UInt64.ofNat ((bs.length + 23) / 24))
      (M, UInt64.ofNat (q + 1), NONE, NONE) (chunkBody src (UInt64.ofNat bs.length) 0)).2.2.1 0 0 = M'
  have hpp : (UInt64.ofNat (p' - 1) + 1).toNat = p' := by
    rw [ReadL.ofNat_add_one, toNat_ofNat' (by omega)]; omega
  have hbuild := build_spec hm hH.free hH.live hc.regs hH.glob hdec hn (by omega) rfl hM'
  set C := (bs.length + 23) / 24 with hC
  set t := M.top.toNat with htdef
  rcases hbuild with ⟨hle', hinv', hst', hfr', htop', hpr', hval', hev', hglob', hrep', hfoot'⟩ |
    ⟨hlt', hsp', hkk'⟩
  · have hI : Holds M' K prog F G := holds_alloc hH hinv' hst' hfr' (by rw [hpr']) (by rw [hpr'])
      (by rw [hpr']) (by rw [htop']; exact hev') (by rw [htop']; exact hglob')
    have hlt := hH.lt
    have hnd : (((t + C) :: List.range' t C) ++ F ++ G).Nodup := by
      rw [List.append_assoc, List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨by simp [List.mem_range'], List.nodup_range'⟩, hH.nodup,
        fun a ha b hb' => ?_⟩
      have h1 : t ≤ a := by
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · obtain ⟨i, -, rfl⟩ := List.mem_range'.mp ha; omega
      have h2 := (hlt b hb').2
      omega
    exact deliver_next (extra := C + 1) (Fd := (t + C) :: List.range' t C) hc.start hm hH.free hc.cap
      hc.regs hc.cost (holds_pos hI _) ⟨by rw [htop']; exact hrep', hfoot', hnd⟩
      (regs_trans hpr'.dregs.readRegs rfl) (by show M'.mode = READ; rw [hpr']; exact hc.mode)
      (by show M'.flags = F_CIN_EOF; rw [hpr']; exact hc.flags) hpp hp2 (by omega) hc.wf
      (delOk_of hc.wf ht) (by show M'.top.toNat = _; rw [htop']; omega) (by omega)
  · have hroom := room_eq hm hH.free
    refine space_of (c := C + 1) hc.start hm hH.free hc.cap
      ((hsp'.upd _ _ _ _ _ (UInt64.ofNat (p' - 1) + 1)).deliver_keep (hkk'.of_eq rfl rfl)
        hH.frames _) (by omega) hc.cost (by omega) hp2 ?_
    have := dcost_pot K prog (.str bs)
    omega

end ReadM

end Demos.Scheme.Refinement
