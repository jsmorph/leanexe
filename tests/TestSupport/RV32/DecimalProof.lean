module

public import TestSupport.RV32.IntSum

@[expose] public section

/-!
Proofs that `ndig`, `digitChar`, `replyByte`, `lineChar`, and `numLine` of
`tests/TestSupport/RV32/IntSum.lean` compute the decimal text of `Nat.toDigits 10`, the replies
of the specification, and the display lines.
-/

namespace TestSupport.RV32.IntSum

/-! ## Decimal text of natural numbers -/

/-- The decimal text of `n` has at most `k` characters exactly when `n < 10 ^ k`, for positive
`k`. -/
theorem length_toDigits_le_iff {n k : Nat} (hk : 0 < k) :
    (Nat.toDigits 10 n).length ≤ k ↔ n < 10 ^ k :=
  Nat.length_toDigits_le_iff (by decide) hk

/-- A number below 10 has one decimal digit. -/
theorem length_toDigits_eq_one {n : Nat} (h : n < 10) : (Nat.toDigits 10 n).length = 1 := by
  rw [Nat.toDigits_of_lt_base h]; rfl

/-- A number from `10 ^ k` to below `10 ^ (k + 1)` has `k + 1` decimal digits. -/
theorem length_toDigits_eq {n k : Nat} (h1 : 10 ^ k ≤ n) (h2 : n < 10 ^ (k + 1)) :
    (Nat.toDigits 10 n).length = k + 1 := by
  have a := (length_toDigits_le_iff (n := n) (Nat.succ_pos k)).mpr h2
  cases k with
  | zero => have := Nat.length_toDigits_pos (b := 10) (n := n); omega
  | succ j =>
    have b := length_toDigits_le_iff (n := n) (Nat.succ_pos j)
    have : ¬ (Nat.toDigits 10 n).length ≤ j + 1 := fun h => by have := b.mp h; omega
    omega

/-- A `UInt64` value has at most 20 decimal digits. -/
theorem length_toDigits_le_twenty (x : UInt64) : (Nat.toDigits 10 x.toNat).length ≤ 20 :=
  (length_toDigits_le_iff (by decide)).mpr (by have := x.toNat_lt; omega)

/-- Character `i` of the decimal text of `n` is the digit of `n` at the place value
`10 ^ (length - 1 - i)`. -/
theorem getElem?_toDigits {n i : Nat} (h : i < (Nat.toDigits 10 n).length) :
    (Nat.toDigits 10 n)[i]? =
      some (Nat.digitChar (n / 10 ^ ((Nat.toDigits 10 n).length - 1 - i) % 10)) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hn : n < 10
    · rw [Nat.toDigits_of_lt_base hn] at h ⊢
      simp at h
      subst h
      simp [Nat.mod_eq_of_lt hn]
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)] at h ⊢
      simp only [List.length_append, List.length_singleton] at h ⊢
      have hm : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      by_cases hi : i < (Nat.toDigits 10 (n / 10)).length
      · rw [List.getElem?_append_left hi, ih (n / 10) hm hi]
        have e : (Nat.toDigits 10 (n / 10)).length + 1 - 1 - i =
            ((Nat.toDigits 10 (n / 10)).length - 1 - i) + 1 := by omega
        rw [e, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 10]
      · have hi' : i = (Nat.toDigits 10 (n / 10)).length := by omega
        rw [List.getElem?_append_right (by omega)]
        subst hi'
        simp

/-! ## Digit count and digit characters -/

/-- The `toNat` value of an `if` is `n` when the `toNat` values of both branches are `n`. -/
theorem ite_toNat_eq {c : Prop} [Decidable c] {a b : UInt64} {n : Nat} (h1 : c → a.toNat = n)
    (h2 : ¬c → b.toNat = n) : (if c then a else b).toNat = n := by
  by_cases h : c
  · simp [h, h1 h]
  · simp [h, h2 h]

/-- `ndig x` is the number of decimal digits of `x`. -/
theorem ndig_toNat (x : UInt64) : (ndig x).toNat = (Nat.toDigits 10 x.toNat).length := by
  have hx : x.toNat < 18446744073709551616 := x.toNat_lt
  unfold ndig
  repeat' refine ite_toNat_eq (fun h => ?_) (fun h => ?_)
  all_goals
    simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
    first
    | exact (length_toDigits_eq_one (by assumption)).symm
    | refine (length_toDigits_eq ?_ ?_).symm <;> omega

/-- `pow10 k` is `10 ^ k` for `k` up to 19. -/
theorem pow10_toNat (k : UInt64) (hk : k.toNat < 20) : (pow10 k).toNat = 10 ^ k.toNat := by
  have h : ∀ j : Fin 20, (pow10 (UInt64.ofNat j)).toNat = 10 ^ j.val := by decide
  simpa using h ⟨k.toNat, hk⟩

/-- A position below `ndig x` is a position of the decimal text of `x`. -/
theorem toNat_lt_length_of_lt_ndig {x i : UInt64} (h : i < ndig x) :
    i.toNat < (Nat.toDigits 10 x.toNat).length := by
  rw [← ndig_toNat]; exact UInt64.lt_iff_toNat_lt.mp h

/-- `digitChar x i` is 48 plus the digit of `x` at the place value `10 ^ (ndig x - 1 - i)`. -/
theorem digitChar_toNat (x i : UInt64) (h : i < ndig x) :
    (digitChar x i).toNat =
      48 + x.toNat / 10 ^ ((Nat.toDigits 10 x.toNat).length - 1 - i.toNat) % 10 := by
  have hn := ndig_toNat x
  have hl := length_toDigits_le_twenty x
  have hi := toNat_lt_length_of_lt_ndig h
  have h1 : (ndig x - 1).toNat = (ndig x).toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega)
  have hsub : (ndig x - 1 - i).toNat = (ndig x).toNat - 1 - i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
  unfold digitChar
  rw [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_div, pow10_toNat _ (by omega), hsub, hn]
  simp only [UInt64.reduceToNat]
  omega

/-- For `i < ndig x`, `digitChar x i` is the code of character `i` of the decimal text of `x`. -/
theorem digitChar_eq (x i : UInt64) (h : i < ndig x) :
    digitChar x i =
      ((Nat.toDigits 10 x.toNat)[i.toNat]'(toNat_lt_length_of_lt_ndig h)).toNat.toUInt64 := by
  have e := getElem?_toDigits (toNat_lt_length_of_lt_ndig h)
  rw [List.getElem?_eq_getElem (toNat_lt_length_of_lt_ndig h)] at e
  injection e with e
  rw [e, ← UInt64.toNat_inj, digitChar_toNat x i h, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide))]
  omega

/-! ## Replies -/

/-- The bytes of the characters of `t`, each the character's code cut to 8 bits. -/
def ascii (t : String) : List UInt8 := t.toList.map (fun ch => ch.toNat.toUInt8)

/-- The decimal text of `n` as bytes. -/
def decText (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map (fun c => c.toNat.toUInt8)

/-- The reply of kind `k` for the count `c` and the sum `s`: "ERR" and a line feed for kind 2,
and otherwise "OK", the count, and the sum, separated by spaces and ended by a line feed. -/
def replyText (k : UInt64) (c s : Nat) : List UInt8 :=
  if k = 2 then ascii "ERR\n"
  else ascii "OK " ++ decText c ++ ascii " " ++ decText s ++ ascii "\n"

/-- Proves a goal about `UInt64` values by `omega` on their `toNat` values. -/
local macro "u64_omega" : tactic =>
  `(tactic| (simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.reduceToNat] at *; omega))

/-- The decimal text of `n` as bytes has one byte for each digit. -/
theorem length_decText (n : Nat) : (decText n).length = (Nat.toDigits 10 n).length := by
  simp [decText]

/-- For `i < ndig x`, byte `i` of the decimal text of `x` is `digitChar x i`. -/
theorem decText_getElem? (x i : UInt64) (h : i < ndig x) :
    (decText x.toNat)[i.toNat]?.map UInt8.toUInt64 = some (digitChar x i) := by
  have hi := toNat_lt_length_of_lt_ndig h
  have e := getElem?_toDigits hi
  rw [List.getElem?_eq_getElem hi] at e
  injection e with e
  rw [decText, List.getElem?_map, List.getElem?_eq_getElem hi, digitChar_eq x i h, e]
  simp only [Option.map_some, Option.some.injEq, ← UInt64.toNat_inj, UInt8.toNat_toUInt64,
    Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide : 10 > 0))]
  omega

/-- Byte `p` of the reply text is `replyByte k c s p`, for `p` below the text's length. -/
theorem replyText_getElem? (k c s : UInt64) (p : Nat)
    (hp : p < (replyText k c.toNat s.toNat).length) :
    (replyText k c.toNat s.toNat)[p]?.map UInt8.toUInt64 =
      some (replyByte k c s (UInt64.ofNat p)) := by
  by_cases hk : k = 2
  · subst hk
    have hp' : p < 4 := by simpa [replyText, ascii] using hp
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
      simp [replyText, ascii, replyByte]
  · have hk' : (k == 2) = false := by simpa using hk
    have e : replyText k c.toNat s.toNat =
        0x4F :: 0x4B :: 0x20 :: (decText c.toNat ++ 0x20 :: (decText s.toNat ++ [0x0A])) := by
      simp [replyText, hk, ascii]
    have hc := ndig_toNat c
    have hs := ndig_toNat s
    have hlc := length_toDigits_le_twenty c
    have hls := length_toDigits_le_twenty s
    rw [e] at hp ⊢
    simp only [List.length_cons, List.length_append, length_decText, List.length_nil] at hp
    have hq : (UInt64.ofNat p).toNat = p :=
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    generalize UInt64.ofNat p = q at hq ⊢
    simp only [replyByte, hk', Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : p < 3 ∨ (3 ≤ p ∧ p < (Nat.toDigits 10 c.toNat).length + 3) ∨
        p = (Nat.toDigits 10 c.toNat).length + 3 ∨
        ((Nat.toDigits 10 c.toNat).length + 4 ≤ p ∧
          p < (Nat.toDigits 10 c.toNat).length + (Nat.toDigits 10 s.toNat).length + 4) ∨
        p = (Nat.toDigits 10 c.toNat).length + ((Nat.toDigits 10 s.toNat).length + 1) + 3)
      with h | h | h | h | h
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
        simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.map_some] <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j, p = j + 3 := ⟨p - 3, by omega⟩
      simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by rw [length_decText]; omega)]
      have hj : (q - 3).toNat = j := by u64_omega
      rw [← hj]
      exact decText_getElem? c (q - 3) (by u64_omega)
    · subst h
      simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (Nat.le_of_eq (length_decText _)), length_decText,
        Nat.sub_self]
      rfl
    · obtain ⟨m, rfl⟩ : ∃ m, p = (Nat.toDigits 10 c.toNat).length + (m + 1) + 3 :=
        ⟨p - (Nat.toDigits 10 c.toNat).length - 4, by omega⟩
      simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [length_decText]; omega), length_decText,
        Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [length_decText]; omega)]
      have hm : (q - 4 - ndig c).toNat = m := by u64_omega
      rw [← hm]
      exact decText_getElem? s (q - 4 - ndig c) (by u64_omega)
    · subst h
      simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [length_decText]; omega), length_decText,
        Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_append_right (Nat.le_of_eq (length_decText _)), length_decText,
        Nat.sub_self]
      rfl

/-- Byte `p` of the reply of kind `k`, count `c`, and sum `s` is byte `p` of `replyText`, for
`p` below the text's length. -/
theorem replyByte_eq (k c s : UInt64) (p : Nat) (hp : p < (replyText k c.toNat s.toNat).length) :
    replyByte k c s (UInt64.ofNat p) = ((replyText k c.toNat s.toNat)[p]).toUInt64 := by
  have h := replyText_getElem? k c s p hp
  rw [List.getElem?_eq_getElem hp, Option.map_some] at h
  injection h with h
  exact h.symm

/-- The byte at the length of the reply text is 256, the end marker. -/
theorem replyByte_end (k c s : UInt64) :
    replyByte k c s (UInt64.ofNat (replyText k c.toNat s.toNat).length) = 256 := by
  by_cases hk : k = 2
  · subst hk
    simp [replyText, ascii, replyByte]
  · have hk' : (k == 2) = false := by simpa using hk
    have hc := ndig_toNat c
    have hs := ndig_toNat s
    have hlc := length_toDigits_le_twenty c
    have hls := length_toDigits_le_twenty s
    have hlen : (replyText k c.toNat s.toNat).length =
        (Nat.toDigits 10 c.toNat).length + (Nat.toDigits 10 s.toNat).length + 5 := by
      simp [replyText, hk, ascii, length_decText]
      omega
    have hq : (UInt64.ofNat (replyText k c.toNat s.toNat).length).toNat =
        (Nat.toDigits 10 c.toNat).length + (Nat.toDigits 10 s.toNat).length + 5 := by
      rw [hlen]; exact UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    generalize UInt64.ofNat (replyText k c.toNat s.toNat).length = q at hq ⊢
    simp only [replyByte, hk', Bool.false_eq_true, ↓reduceIte]
    simp (disch := u64_omega) only [ite_eq_right]

/-- The bytes `replyByte k c s p` for `p` from 0 below the length of the reply text are the
bytes of the reply text. -/
theorem replyBytes (k c s : UInt64) :
    (List.range (replyText k c.toNat s.toNat).length).map
        (fun p => replyByte k c s (UInt64.ofNat p)) =
      (replyText k c.toNat s.toNat).map UInt8.toUInt64 := by
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact replyByte_eq k c s p (by simpa using h1)

/-! ## Display lines -/

/-- The 12 bytes of the display line of the letter `tag` and the number `x`: `tag`, a space, the
decimal text of `x` cut to 10 bytes, and spaces to the line's end. -/
def lineText (tag : UInt8) (x : Nat) : List UInt8 :=
  tag :: 0x20 :: ((decText x).take 10 ++ List.replicate (10 - (decText x).length) 0x20)

/-- A display line has 12 bytes. -/
theorem length_lineText (tag : UInt8) (x : Nat) : (lineText tag x).length = 12 := by
  simp only [lineText, List.length_cons, List.length_append, List.length_take,
    List.length_replicate]
  omega

/-- A `UInt64` value below 256 survives the round trip through `UInt8`. -/
theorem toUInt64_toUInt8_of_lt {t : UInt64} (h : t < 256) : t.toUInt8.toUInt64 = t := by
  rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  rw [UInt64.lt_iff_toNat_lt] at h
  simp only [UInt64.reduceToNat] at h
  omega

/-- Byte `p` of the display line is `lineChar tag x p`, for `p < 12` and `tag < 256`. -/
theorem lineText_getElem? (tag x p : UInt64) (htag : tag < 256) (hp : p < 12) :
    (lineText tag.toUInt8 x.toNat)[p.toNat]?.map UInt8.toUInt64 = some (lineChar tag x p) := by
  have hn := ndig_toNat x
  have hl := length_toDigits_le_twenty x
  have hp' : p.toNat < 12 := by u64_omega
  unfold lineText lineChar
  rcases (by omega : p.toNat = 0 ∨ p.toNat = 1 ∨ 2 ≤ p.toNat) with h | h | h
  · rw [h]
    simp (disch := u64_omega) only [ite_eq_left, List.getElem?_cons_zero, Option.map_some,
      toUInt64_toUInt8_of_lt htag]
  · rw [h]
    simp (disch := u64_omega) only [ite_eq_left, ite_eq_right, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
    rfl
  · obtain ⟨j, hj⟩ : ∃ j, p.toNat = j + 2 := ⟨p.toNat - 2, by omega⟩
    rw [hj, List.getElem?_cons_succ, List.getElem?_cons_succ]
    by_cases hd : j < (Nat.toDigits 10 x.toNat).length
    · simp (disch := u64_omega) only [ite_eq_left, ite_eq_right]
      rw [List.getElem?_append_left (by simp only [List.length_take, length_decText]; omega),
        List.getElem?_take, ite_eq_left (by omega)]
      have hj' : (p - 2).toNat = j := by u64_omega
      rw [← hj']
      exact decText_getElem? x (p - 2) (by u64_omega)
    · simp (disch := u64_omega) only [ite_eq_right]
      rw [List.getElem?_append_right (by simp only [List.length_take, length_decText]; omega),
        List.getElem?_replicate]
      simp (disch := omega) only [List.length_take, length_decText, ite_eq_left,
        Option.map_some]
      rfl

/-- For `p < 12` and `tag < 256`, `lineChar tag x p` is byte `p` of the display line. -/
theorem lineChar_eq (tag x p : UInt64) (htag : tag < 256) (hp : p < 12) :
    lineChar tag x p = ((lineText tag.toUInt8 x.toNat)[p.toNat]'(by
      rw [length_lineText]; rw [UInt64.lt_iff_toNat_lt] at hp; exact hp)).toUInt64 := by
  have h := lineText_getElem? tag x p htag hp
  rw [List.getElem?_eq_getElem, Option.map_some] at h
  injection h with h
  exact h.symm

/-- The bitwise or of a number below `2 ^ k` and a number shifted left by `k` is their sum. -/
theorem or_shiftLeft_eq_add {a b k : Nat} (h : a < 2 ^ k) : a ||| b <<< k = a + b <<< k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.add_comm]

/-- A list of length 12 is the list of its 12 elements. -/
theorem exists_eq_of_length_eq_twelve {α : Type} {l : List α} (h : l.length = 12) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
      l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, rfl⟩

/-- The little-endian number of the bytes of `l`: byte `i` has the weight `256 ^ i`. -/
def packLE (l : List UInt8) : Nat := l.foldr (fun b n => b.toNat + 256 * n) 0

/-- For `tag < 256`, the first word of `numLine tag x` holds bytes 0 to 7 of the display line
from its low byte, and the second word holds bytes 8 to 11 in its low four bytes. -/
theorem numLine_eq (tag x : UInt64) (htag : tag < 256) :
    (numLine tag x).1.toNat = packLE ((lineText tag.toUInt8 x.toNat).take 8) ∧
      (numLine tag x).2.toNat = packLE ((lineText tag.toUInt8 x.toNat).drop 8) := by
  simp (disch := first | decide | exact htag) only [numLine, lineChar_eq]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, he⟩ :=
    exists_eq_of_length_eq_twelve (length_lineText tag.toUInt8 x.toNat)
  simp only [he, UInt64.reduceToNat, List.getElem_cons_zero, List.getElem_cons_succ]
  have := UInt8.toNat_lt b0; have := UInt8.toNat_lt b1; have := UInt8.toNat_lt b2
  have := UInt8.toNat_lt b3; have := UInt8.toNat_lt b4; have := UInt8.toNat_lt b5
  have := UInt8.toNat_lt b6; have := UInt8.toNat_lt b7; have := UInt8.toNat_lt b8
  have := UInt8.toNat_lt b9; have := UInt8.toNat_lt b10; have := UInt8.toNat_lt b11
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, packLE,
    List.foldr_cons, List.foldr_nil]
  simp (disch := omega) only [Nat.mod_eq_of_lt, or_shiftLeft_eq_add]
  omega

end TestSupport.RV32.IntSum

end

#print axioms TestSupport.RV32.IntSum.ndig_toNat
#print axioms TestSupport.RV32.IntSum.digitChar_eq
#print axioms TestSupport.RV32.IntSum.replyByte_eq
#print axioms TestSupport.RV32.IntSum.replyByte_end
#print axioms TestSupport.RV32.IntSum.replyBytes
#print axioms TestSupport.RV32.IntSum.lineChar_eq
#print axioms TestSupport.RV32.IntSum.numLine_eq
