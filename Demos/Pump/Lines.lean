module

public import Demos.Pump.Command
public import Mathlib.Tactic

@[expose] public section

/-!
The pump's lines as bytes, for a program that reads a UART one byte at a time.  A line is the
bytes before an LF.  `patternBytes p` is the line of the pattern `p`: its three flags as the bytes
`0` or `1`, separated by commas, the low-flow flag first.  `linePattern` gives the pattern of a
line of five bytes that `patternBytes` gives, or of six whose last is CR, and `none` for every
other line.  For the UTF-8 bytes `stringWords s` of a string, `linePattern_cr` states that a line
`s` followed by CR has the pattern `readPattern s` of `Command.lean`, and `linePattern_plain` that
a line `s` that does not end in CR has the pattern `readPattern s`, so the grammar is that of the
patch's command, which drops one CR before the LF.

`readByte` reads one byte into a state of one word: `8 · bits + i` after `i` bytes that begin the
grammar, with the flags read so far in `bits`, and 7 once the bytes leave it.  A flag may stand at
positions 0, 2, and 4, a comma at 1 and 3, and CR at 5 (`okAt`).  `lineEnd` gives the pattern of
the state at an LF.  `lineEnd_fold` states that after the bytes of any line, `lineEnd` gives
`linePattern` of them.

`decimalWords q` is the output line of `q` ten-thousandths without its LF: the digit of
`q / 10000`, a point, and the four digits of `q % 10000`, the bytes of the patch's `decimal q`
for `q ≤ 10000`.
-/

namespace Demos.Pump

/-- The line of the pattern `p`, without CR or LF. -/
def patternBytes (p : Pattern) : List UInt64 :=
  [48 + UInt64.ofNat (p.val / 4 % 2), 44, 48 + UInt64.ofNat (p.val / 2 % 2), 44,
    48 + UInt64.ofNat (p.val % 2)]

/-- The pattern of a line's bytes before its LF: `patternBytes p`, or `patternBytes p` and CR. -/
def linePattern (bs : List UInt64) : Option Pattern :=
  (List.finRange 8).find? fun p => bs == patternBytes p || bs == patternBytes p ++ [13]

/-- Whether byte `c` may stand at position `i` of a line: a flag at 0, 2, and 4, a comma at 1
and 3, and CR at 5. -/
def okAt (i : Nat) (c : UInt64) : Bool :=
  if i = 0 ∨ i = 2 ∨ i = 4 then c == 48 || c == 49
  else if i = 1 ∨ i = 3 then c == 44
  else i == 5 && c == 13

/-- The flags after byte `c` at position `i`, from the flags `acc` before it. -/
def nextAcc (i acc : Nat) (c : UInt64) : Nat :=
  if i = 0 ∨ i = 2 ∨ i = 4 then 2 * acc + (c.toNat - 48) else acc

/-- The reader's state after byte `c`, from the state `st`. -/
def readByte (st c : UInt64) : UInt64 :=
  let i := st % 8
  if i == 0 || i == 2 || i == 4 then
    if c == 48 || c == 49 then (2 * (st / 8) + (c - 48)) * 8 + i + 1 else 7
  else if i == 1 || i == 3 then
    if c == 44 then st + 1 else 7
  else if i == 5 then
    if c == 13 then st + 1 else 7
  else 7

/-- The pattern of the line whose bytes left the reader in the state `st`. -/
def lineEnd (st : UInt64) : Option Pattern :=
  if st % 8 == 5 || st % 8 == 6 then some ⟨(st / 8).toNat % 8, Nat.mod_lt _ (by decide)⟩
  else none

/-- The bytes `cs` continue the grammar from position `i`. -/
def okFrom : Nat → List UInt64 → Bool
  | _, [] => true
  | i, c :: cs => okAt i c && okFrom (i + 1) cs

/-- The flags after the bytes `cs` from position `i` with the flags `acc`. -/
def accFrom : Nat → Nat → List UInt64 → Nat
  | _, acc, [] => acc
  | i, acc, c :: cs => accFrom (i + 1) (nextAcc i acc c) cs

theorem readByte_state {acc i : Nat} (hi : i ≤ 6) (ha : acc < 2 ^ ((i + 1) / 2)) (c : UInt64) :
    readByte (UInt64.ofNat (8 * acc + i)) c =
      if okAt i c then UInt64.ofNat (8 * nextAcc i acc c + (i + 1)) else 7 := by
  have hc : c = 48 ∨ c = 49 ∨ c = 44 ∨ c = 13 ∨
      (c ≠ 48 ∧ c ≠ 49 ∧ c ≠ 44 ∧ c ≠ 13) := by
    tauto
  rcases hc with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩ <;>
    interval_cases i <;> interval_cases acc <;> simp_all [readByte, okAt, nextAcc]

theorem readByte_seven (c : UInt64) : readByte 7 c = 7 := by
  simp [readByte]

theorem fold_seven (cs : List UInt64) : cs.foldl readByte 7 = 7 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons, readByte_seven, ih]

theorem nextAcc_lt {acc i : Nat} {c : UInt64} (ha : acc < 2 ^ ((i + 1) / 2))
    (ho : okAt i c = true) : nextAcc i acc c < 2 ^ ((i + 1 + 1) / 2) := by
  unfold okAt at ho
  unfold nextAcc
  split_ifs at ho ⊢ with h0 h1
  · have hc : c.toNat - 48 ≤ 1 := by
      rcases (by simpa using ho : c = 48 ∨ c = 49) with rfl | rfl <;> decide
    rcases h0 with rfl | rfl | rfl <;> simp_all <;> omega
  · rcases h1 with rfl | rfl <;> simp_all
  · simp only [Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨rfl, -⟩ := ho
    simpa using ha

theorem okAt_six (c : UInt64) : okAt 6 c = false := by
  simp [okAt]

theorem fold_state (cs : List UInt64) {acc i : Nat} (hi : i ≤ 6) (ha : acc < 2 ^ ((i + 1) / 2)) :
    cs.foldl readByte (UInt64.ofNat (8 * acc + i)) =
      if okFrom i cs then UInt64.ofNat (8 * accFrom i acc cs + (i + cs.length)) else 7 := by
  induction cs generalizing acc i with
  | nil => simp [okFrom, accFrom]
  | cons c cs ih =>
    rw [List.foldl_cons, readByte_state hi ha]
    by_cases ho : okAt i c = true
    · have hi' : i + 1 ≤ 6 := by
        rcases Nat.lt_or_ge i 6 with h | h
        · omega
        · rw [show i = 6 by omega, okAt_six] at ho
          exact absurd ho (by decide)
      rw [ite_eq_left ho, ih hi' (nextAcc_lt ha ho)]
      simp [okFrom, accFrom, ho, Nat.add_assoc, Nat.add_comm 1]
    · rw [ite_eq_right ho, fold_seven]
      simp [okFrom, ho]

theorem okAt_le {i : Nat} {c : UInt64} (h : okAt i c = true) : i ≤ 5 := by
  unfold okAt at h
  split_ifs at h with h0 h1
  · omega
  · omega
  · simp at h
    omega

theorem okFrom_length {i : Nat} {cs : List UInt64} (h : okFrom i cs = true) (hi : i ≤ 6) :
    i + cs.length ≤ 6 := by
  induction cs generalizing i with
  | nil => simpa using hi
  | cons c cs ih =>
    simp only [okFrom, Bool.and_eq_true] at h
    have h5 := okAt_le h.1
    have := ih h.2 (by omega)
    simp only [List.length_cons]
    omega

/-- The line of each pattern in the patch's grammar. -/
def patternString : Pattern → String
  | 0 => "0,0,0" | 1 => "0,0,1" | 2 => "0,1,0" | 3 => "0,1,1"
  | 4 => "1,0,0" | 5 => "1,0,1" | 6 => "1,1,0" | 7 => "1,1,1"

/-- The bytes of a string as words. -/
def stringWords (s : String) : List UInt64 := s.toByteArray.data.toList.map UInt8.toUInt64

theorem stringWords_cr (s : String) : stringWords (s ++ "\r") = stringWords s ++ [13] := by
  have hr : ("\r" : String).toByteArray.data.toList = [13] := by decide +kernel
  simp only [stringWords, String.toByteArray_append, ByteArray.toList_data_append, hr,
    List.map_append, List.map_cons, List.map_nil]
  rfl

theorem stringWords_pattern (p : Pattern) : stringWords (patternString p) = patternBytes p := by
  fin_cases p <;> decide +kernel

theorem readPattern_pattern (p : Pattern) : readPattern (patternString p) = some p := by
  fin_cases p <;> rfl

theorem stringWords_inj {s t : String} (h : stringWords s = stringWords t) : s = t := by
  unfold stringWords at h
  have hl : s.toByteArray.data.toList = t.toByteArray.data.toList :=
    List.map_injective_iff.mpr (fun _ _ hab => UInt8.toUInt64_inj.mp hab) h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp hl))

theorem readPattern_none {s : String} (h : ∀ p, s ≠ patternString p) :
    readPattern s = none := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [patternString] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold readPattern
  split <;> simp_all

theorem linePattern_some {bs : List UInt64} {p : Pattern} (h : linePattern bs = some p) :
    bs = patternBytes p ∨ bs = patternBytes p ++ [13] := by
  unfold linePattern at h
  have := List.find?_some h
  simpa using this

theorem linePattern_of {bs : List UInt64} {p : Pattern}
    (h : bs = patternBytes p ∨ bs = patternBytes p ++ [13]) : linePattern bs = some p := by
  rcases h with rfl | rfl <;> fin_cases p <;> decide

theorem readPattern_eq_some {t : String} {p : Pattern} :
    readPattern t = some p ↔ t = patternString p := by
  constructor
  · intro h
    by_cases ht : ∃ q, t = patternString q
    · obtain ⟨q, rfl⟩ := ht
      rw [readPattern_pattern] at h
      cases h
      rfl
    · push Not at ht
      rw [readPattern_none ht] at h
      cases h
  · rintro rfl
    exact readPattern_pattern p

/-- A line with a CR before its LF has the pattern of the string before the CR, as the patch's
command reads it. -/
theorem linePattern_cr (t : String) : linePattern (stringWords (t ++ "\r")) = readPattern t := by
  rw [stringWords_cr]
  cases hp : linePattern (stringWords t ++ [13]) with
  | some p =>
    rcases linePattern_some hp with h | h
    · have hl := congrArg List.getLast? h
      fin_cases p <;> simp [patternBytes] at hl
    · rw [List.append_cancel_right_eq] at h
      exact (readPattern_eq_some.mpr (stringWords_inj (h.trans (stringWords_pattern p).symm))).symm
  | none =>
    cases hr : readPattern t with
    | none => rfl
    | some p =>
      rw [readPattern_eq_some] at hr
      subst hr
      rw [linePattern_of (.inr (by rw [stringWords_pattern]))] at hp
      cases hp

/-- A line without a CR before its LF has the pattern of its string. -/
theorem linePattern_plain {s : String} (hs : ∀ t, s ≠ t ++ "\r") :
    linePattern (stringWords s) = readPattern s := by
  cases hp : linePattern (stringWords s) with
  | some p =>
    rcases linePattern_some hp with h | h
    · exact (readPattern_eq_some.mpr (stringWords_inj (h.trans (stringWords_pattern p).symm))).symm
    · rw [← stringWords_pattern, ← stringWords_cr] at h
      exact absurd (stringWords_inj h) (hs _)
  | none =>
    cases hr : readPattern s with
    | none => rfl
    | some p =>
      rw [readPattern_eq_some] at hr
      subst hr
      rw [linePattern_of (.inl (stringWords_pattern p))] at hp
      cases hp

theorem accFrom_lt {i acc : Nat} {cs : List UInt64} (hi : i ≤ 6) (ha : acc < 2 ^ ((i + 1) / 2))
    (h : okFrom i cs = true) : accFrom i acc cs < 2 ^ ((i + cs.length + 1) / 2) := by
  induction cs generalizing i acc with
  | nil => simpa [accFrom] using ha
  | cons c cs ih =>
    simp only [okFrom, Bool.and_eq_true] at h
    have h5 := okAt_le h.1
    have := ih (by omega) (nextAcc_lt ha h.1) h.2
    simp only [accFrom, List.length_cons]
    rwa [show i + (cs.length + 1) = i + 1 + cs.length by omega]

theorem lineEnd_fold (bs : List UInt64) : lineEnd (bs.foldl readByte 0) = linePattern bs := by
  rw [show (0 : UInt64) = UInt64.ofNat (8 * 0 + 0) from rfl,
    fold_state bs (by norm_num) (by norm_num)]
  by_cases ho : okFrom 0 bs = true
  · rw [ite_eq_left ho]
    rcases bs with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [okFrom, okAt] at ho
    · decide +kernel
    · rcases ho with rfl | rfl <;> decide +kernel
    · rcases ho with ⟨rfl | rfl, rfl⟩ <;> decide +kernel
    · rcases ho with ⟨rfl | rfl, rfl, rfl | rfl⟩ <;> decide +kernel
    · rcases ho with ⟨rfl | rfl, rfl, rfl | rfl, rfl⟩ <;> decide +kernel
    · rcases ho with ⟨rfl | rfl, rfl, rfl | rfl, rfl, rfl | rfl⟩ <;> decide +kernel
    · rcases ho with ⟨rfl | rfl, rfl, rfl | rfl, rfl, rfl | rfl, rfl⟩ <;> decide +kernel
  · rw [ite_eq_right ho]
    have hn : linePattern bs = none := by
      cases hp : linePattern bs with
      | none => rfl
      | some p =>
        exfalso
        apply ho
        rcases linePattern_some hp with rfl | rfl <;> fin_cases p <;> decide +kernel
    rw [hn]
    decide

/-- The output line of `q` ten-thousandths, for `q ≤ 10000`, without its LF: the digit of
`q / 10000`, a point, and the four digits of `q % 10000`. -/
def decimalWords (q : UInt64) : List UInt64 :=
  [48 + q / 10000, 46, 48 + q / 1000 % 10, 48 + q / 100 % 10, 48 + q / 10 % 10, 48 + q % 10]

#print axioms lineEnd_fold
#print axioms linePattern_cr
#print axioms linePattern_plain

end Demos.Pump
