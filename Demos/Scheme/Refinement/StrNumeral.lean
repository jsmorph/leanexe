module

public import Demos.Scheme.Machine.Strings
public import Demos.Scheme.Semantics.Strings

@[expose] public section

/-! The functional part of `string->number` and `number->string` (§6.5.6), stated over lists of
bytes, which the reading and writing of a string's chunks joins.

`stringToNumberBytes` is the machine's `stringToNumber` as a function of the bytes of the string
and the radix argument: the loop over the prefixes (`prefixScan`), the loop of the automaton
`numeralStep` with the magnitude of an integer's digits (`scanStep`), and the final tests
(`numeralOutcome`).  `stringToNumber_bytes` proves that for a radix of 2, 8, 10, or 16 it gives
what `Strings.stringToNumber` of the reference gives (`NumeralRel`): `#f`, the fixnum of an
integer in the profile's range with the store unchanged, or the restriction `.range` or
`.number`.  The proof relates the automaton to the recursive descent of `complex`, `ureal`, and
`suffix` (`accept`), shows that the automaton ends in the state of an integer's digits exactly for
an optional sign and digits (`int_shape`), and follows the saturating magnitude (`Sat`).

`numberBytes` is the list of bytes that the machine's `numberToString` writes for a fixnum, and
`numberBytes_eq` proves that it is `Strings.writeIntRadix` of the reference, with
`numberLength_eq` for the length of the string that the machine allocates.

`stringToNumber_eq` and `numberToString_eq` restate the machine's functions through these
definitions.  `scan_loop` turns the machine's loop over the chunks into the fold of `scanStep`,
given the bytes under the cursor (`cursorAt`), `prefixScan_congr` replaces the bytes that the
prefix loop reads, and `stringToNumber_join` combines them: from the bytes that `stringByte` and
the cursor read, the machine's `stringToNumber` is the outcome of `stringToNumberBytes`. -/

namespace Demos.Scheme.Refinement.StrNumeral

open Demos.Scheme.Machine
open Demos.Scheme.Machine.Strings (numeralStep urealStep urealEnds)
open Demos.Scheme.Semantics (fold digitValue isDigit digitsValue signedValue numeralPrefix
  readNumeral isNumeralByte)
open Demos.Scheme.Semantics.Strings (numberPrefix isDigitR isExpMarker isI digits1 dropHashes
  uinteger suffix ureal real imaginary complex isNumeral withRadix radixDigits writeIntRadix
  digitByte)

/-! ## Bytes -/

theorem digitValueB_byte : ∀ c : UInt8, (digitValueB c.toUInt64).toNat = digitValue c := by
  decide +kernel
theorem foldByte_byte : ∀ c : UInt8, foldByte c.toUInt64 = (fold c).toUInt64 := by
  decide +kernel
theorem isDigitB_byte : ∀ c : UInt8, isDigitB c.toUInt64 = isDigitR 10 c := by decide +kernel
theorem beq35 : ∀ c : UInt8, (c.toUInt64 == 35) = (c == 35) := by decide +kernel
theorem beq43 : ∀ c : UInt8, (c.toUInt64 == 43) = (c == 43) := by decide +kernel
theorem beq45 : ∀ c : UInt8, (c.toUInt64 == 45) = (c == 45) := by decide +kernel
theorem beq46 : ∀ c : UInt8, (c.toUInt64 == 46) = (c == 46) := by decide +kernel
theorem beq47 : ∀ c : UInt8, (c.toUInt64 == 47) = (c == 47) := by decide +kernel
theorem beq64 : ∀ c : UInt8, (c.toUInt64 == 64) = (c == 64) := by decide +kernel
theorem beq98 : ∀ c : UInt8, (c.toUInt64 == 98) = (c == 98) := by decide +kernel
theorem beq100 : ∀ c : UInt8, (c.toUInt64 == 100) = (c == 100) := by decide +kernel
theorem beq101 : ∀ c : UInt8, (c.toUInt64 == 101) = (c == 101) := by decide +kernel
theorem beq102 : ∀ c : UInt8, (c.toUInt64 == 102) = (c == 102) := by decide +kernel
theorem beq105 : ∀ c : UInt8, (c.toUInt64 == 105) = (c == 105) := by decide +kernel
theorem beq108 : ∀ c : UInt8, (c.toUInt64 == 108) = (c == 108) := by decide +kernel
theorem beq111 : ∀ c : UInt8, (c.toUInt64 == 111) = (c == 111) := by decide +kernel
theorem beq115 : ∀ c : UInt8, (c.toUInt64 == 115) = (c == 115) := by decide +kernel
theorem beq120 : ∀ c : UInt8, (c.toUInt64 == 120) = (c == 120) := by decide +kernel

theorem digit_byte {R : Nat} (hR : R ≤ 16) (c : UInt8) :
    decide (digitValueB c.toUInt64 < UInt64.ofNat R) = isDigitR R c := by
  unfold isDigitR
  rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, digitValueB_byte,
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]

theorem radix_beq {R : Nat} (hR : R ≤ 16) : (UInt64.ofNat R == 10) = (R == 10) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this
  · rintro rfl; rfl

/-- `urealStep` of the machine on a byte, with the classes of the reference's recursive descent. -/
def ustepR (u : UInt64) (R : Nat) (c : UInt8) : UInt64 :=
  let digit := isDigitR R c
  let dec := isDigitR 10 c
  let dot := c == 46 && R == 10
  let hash := c == 35
  let slash := c == 47
  let marker := R == 10 && isExpMarker c
  let sign := c == 43 || c == 45
  if u == 0 then (if digit then 1 else if dot then 3 else 15)
  else if u == 1 then
    (if digit then 1 else if hash then 2 else if dot then 4 else if slash then 9
      else if marker then 6 else 15)
  else if u == 2 then (if hash then 2 else if dot then 5 else if slash then 9 else if marker then 6
    else 15)
  else if u == 3 then (if dec then 4 else 15)
  else if u == 4 then (if dec then 4 else if hash then 5 else if marker then 6 else 15)
  else if u == 5 then (if hash then 5 else if marker then 6 else 15)
  else if u == 6 then (if sign then 7 else if dec then 8 else 15)
  else if u == 7 || u == 8 then (if dec then 8 else 15)
  else if u == 9 || u == 10 then (if digit then 10 else if hash && u == 10 then 11 else 15)
  else if u == 11 then (if hash then 11 else 15)
  else 15

theorem urealStep_byte {R : Nat} (hR : R ≤ 16) (u : UInt64) (c : UInt8) :
    urealStep u (UInt64.ofNat R) c.toUInt64 = ustepR u R c := by
  unfold urealStep ustepR isExpMarker
  simp only [digit_byte hR, isDigitB_byte, beq35, beq43, beq45, beq46, beq47, radix_beq hR,
    foldByte_byte, beq100, beq101, beq102, beq108, beq115]

/-- The state of the automaton after an unsigned real that ends at the byte `c`, which does not
continue it, in the part and with the sign that `base` encodes. -/
def exitB (base c : UInt64) : UInt64 :=
  let part := (base >>> 4) &&& 3
  let signed := base &&& 64
  let sign := c == 43 || c == 45
  let isI := foldByte c == 105
  if part == 0 then
    if c == 64 then 28 else if sign then 45 else if isI && signed != 0 then 48 else 255
  else if part == 2 && isI then 48
  else 255

theorem decode0 : ∀ k : Fin 12, (UInt64.ofNat k.val + 0 == 255) = false ∧
    (UInt64.ofNat k.val + 0 == 48) = false ∧ (UInt64.ofNat k.val + 0) &&& 15 = UInt64.ofNat k.val ∧
    ((UInt64.ofNat k.val + 0) >>> 4) &&& 3 = 0 ∧ (UInt64.ofNat k.val + 0) &&& 64 = 0 := by decide
theorem decode16 : ∀ k : Fin 12, (UInt64.ofNat k.val + 16 == 255) = false ∧
    (UInt64.ofNat k.val + 16 == 48) = false ∧ (UInt64.ofNat k.val + 16) &&& 15 = UInt64.ofNat k.val ∧
    ((UInt64.ofNat k.val + 16) >>> 4) &&& 3 = 1 ∧ (UInt64.ofNat k.val + 16) &&& 64 = 0 := by decide
theorem decode32 : ∀ k : Fin 12, (UInt64.ofNat k.val + 32 == 255) = false ∧
    (UInt64.ofNat k.val + 32 == 48) = false ∧ (UInt64.ofNat k.val + 32) &&& 15 = UInt64.ofNat k.val ∧
    ((UInt64.ofNat k.val + 32) >>> 4) &&& 3 = 2 ∧ (UInt64.ofNat k.val + 32) &&& 64 = 0 := by decide
theorem decode64 : ∀ k : Fin 12, (UInt64.ofNat k.val + 64 == 255) = false ∧
    (UInt64.ofNat k.val + 64 == 48) = false ∧ (UInt64.ofNat k.val + 64) &&& 15 = UInt64.ofNat k.val ∧
    ((UInt64.ofNat k.val + 64) >>> 4) &&& 3 = 0 ∧ (UInt64.ofNat k.val + 64) &&& 64 = 64 := by decide

theorem small_fin {u : UInt64} (hu : u.toNat ≤ 11) : ∃ k : Fin 12, u = UInt64.ofNat k.val :=
  ⟨⟨u.toNat, by omega⟩, by simp⟩

theorem nstep_ureal {u base : UInt64} (hu : u.toNat ≤ 11)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (r c : UInt64) :
    numeralStep (u + base) r c =
      if urealStep u r c == 15 then (if urealEnds u then exitB base c else 255)
      else urealStep u r c + base := by
  obtain ⟨k, rfl⟩ := small_fin hu
  have h12 : (UInt64.ofNat k.val == 12) = false := by revert k; decide
  have h13 : (UInt64.ofNat k.val == 13) = false := by revert k; decide
  rcases hb with rfl | rfl | rfl | rfl
  · obtain ⟨d1, d2, d3, d4, d5⟩ := decode0 k
    unfold numeralStep exitB
    simp only [d1, d2, d3, d4, d5, h12, h13, Bool.or_false, Bool.false_eq_true, ite_false]
    cases urealEnds (UInt64.ofNat k.val) <;> split <;> simp_all
  · obtain ⟨d1, d2, d3, d4, d5⟩ := decode16 k
    unfold numeralStep exitB
    simp only [d1, d2, d3, d4, d5, h12, h13, Bool.or_false, Bool.false_eq_true, ite_false]
    cases urealEnds (UInt64.ofNat k.val) <;> split <;> simp_all
  · obtain ⟨d1, d2, d3, d4, d5⟩ := decode32 k
    unfold numeralStep exitB
    simp only [d1, d2, d3, d4, d5, h12, h13, Bool.or_false, Bool.false_eq_true, ite_false]
    cases urealEnds (UInt64.ofNat k.val) <;> split <;> simp_all
  · obtain ⟨d1, d2, d3, d4, d5⟩ := decode64 k
    unfold numeralStep exitB
    simp only [d1, d2, d3, d4, d5, h12, h13, Bool.or_false, Bool.false_eq_true, ite_false]
    cases urealEnds (UInt64.ofNat k.val) <;> split <;> simp_all


theorem nstep_12 (r c : UInt64) :
    numeralStep 12 r c = if (c == 43 || c == 45) then 77 else numeralStep (0 + 0) r c := by
  rw [nstep_ureal (by decide) (by simp)]
  unfold numeralStep
  simp [show urealEnds 0 = false by decide]

theorem nstep_77 (r c : UInt64) :
    numeralStep 77 r c = if foldByte c == 105 then 48 else numeralStep (0 + 64) r c := by
  rw [nstep_ureal (by decide) (by simp)]
  unfold numeralStep
  simp [show urealEnds 0 = false by decide]

theorem nstep_28 (r c : UInt64) :
    numeralStep 28 r c = if (c == 43 || c == 45) then 0 + 16 else numeralStep (0 + 16) r c := by
  rw [nstep_ureal (by decide) (by simp)]
  unfold numeralStep
  simp [show urealEnds 0 = false by decide]

theorem nstep_45 (r c : UInt64) :
    numeralStep 45 r c = if foldByte c == 105 then 48 else numeralStep (0 + 32) r c := by
  rw [nstep_ureal (by decide) (by simp)]
  unfold numeralStep
  simp [show urealEnds 0 = false by decide]

theorem nstep_48 (r c : UInt64) : numeralStep 48 r c = 255 := by unfold numeralStep; simp
theorem nstep_255 (r c : UInt64) : numeralStep 255 r c = 255 := by unfold numeralStep; simp


/-- The automaton's state after the bytes `bs` from the state `q`, in radix `R`. -/
def runU (R : Nat) (q : UInt64) (bs : List UInt8) : UInt64 :=
  bs.foldl (fun q c => numeralStep q (UInt64.ofNat R) c.toUInt64) q

theorem runU_cons {R : Nat} {q : UInt64} {c : UInt8} {t : List UInt8} :
    runU R q (c :: t) = runU R (numeralStep q (UInt64.ofNat R) c.toUInt64) t := rfl

/-- Whether the machine accepts a numeral that ends in the state `q`. -/
def acc (q : UInt64) : Bool := q == 48 || (((q >>> 4) &&& 3) ≤ 1 && urealEnds (q &&& 15))

theorem runU_255 {R : Nat} (bs : List UInt8) : runU R 255 bs = 255 := by
  induction bs with
  | nil => rfl
  | cons c t ih => rw [runU_cons, nstep_255, ih]

theorem acc_runU_48 {R : Nat} (bs : List UInt8) : acc (runU R 48 bs) = bs.isEmpty := by
  cases bs with
  | nil => rfl
  | cons c t => rw [runU_cons, nstep_48, runU_255]; rfl

theorem acc_ureal {u base : UInt64} (hu : u.toNat ≤ 11)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) :
    acc (u + base) = (urealEnds u && base != 32) := by
  obtain ⟨k, rfl⟩ := small_fin hu
  rcases hb with rfl | rfl | rfl | rfl <;> revert k <;> decide

/-- Whether the machine accepts after an unsigned real that ends in an accepting state, in the
part and with the sign that `base` encodes, and the bytes `rest` after it. -/
def X (R : Nat) (base : UInt64) : List UInt8 → Bool
  | [] => base != 32
  | c :: t => acc (runU R (exitB base c.toUInt64) t)

/-- `X` after the result of the recursive descent of an unsigned real: `false` when the descent
fails. -/
def Xo (R : Nat) (base : UInt64) : Option (List UInt8) → Bool
  | some rest => X R base rest
  | none => false

theorem finish {R : Nat} {u base : UInt64} (hR : R ≤ 16) (hu : u.toNat ≤ 11)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (he : urealEnds u = true)
    (w : List UInt8) (hw : ∀ c t, w = c :: t → ustepR u R c = 15) :
    acc (runU R (u + base) w) = X R base w := by
  cases w with
  | nil => simp [runU, X, acc_ureal hu hb, he]
  | cons c t =>
    rw [runU_cons, nstep_ureal hu hb, urealStep_byte hR, hw c t rfl]
    simp [he, X]

theorem runU_loop {R : Nat} {u base : UInt64} (hR : R ≤ 16) (hu : u.toNat ≤ 11)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (P : UInt8 → Bool)
    (hP : ∀ c, P c = true → ustepR u R c = u) (w : List UInt8) :
    runU R (u + base) w = runU R (u + base) (w.dropWhile P) := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    by_cases hc : P c = true
    · have h15 : (u == 15) = false := by
        rw [beq_eq_false_iff_ne]; intro h; rw [h] at hu; simp at hu
      rw [List.dropWhile_cons_of_pos hc, runU_cons, nstep_ureal hu hb, urealStep_byte hR, hP c hc]
      simp [h15, ih]
    · rw [List.dropWhile_cons_of_neg hc]

/-- The bytes after a `<ureal R>` for a radix other than 10, after its numerator. -/
def slashTail (R : Nat) : List UInt8 → Option (List UInt8)
  | 47 :: u => uinteger R u
  | t => some t

theorem slashTail_other {R : Nat} {c : UInt8} (t : List UInt8) (h : c ≠ 47) :
    slashTail R (c :: t) = some (c :: t) := by
  unfold slashTail; split <;> simp_all

theorem ureal_ne10 {R : Nat} (hR : (R == 10) = false) (bs : List UInt8) :
    ureal R bs = (uinteger R bs).bind (slashTail R) := by
  unfold ureal
  rw [hR]
  simp only [Bool.false_eq_true, ite_false]
  cases uinteger R bs with
  | none => rfl
  | some t =>
    rcases t with _ | ⟨a, t⟩
    · rfl
    · by_cases ha : a = 47
      · subst ha; rfl
      · simp [ha, slashTail_other]

theorem dropWhile_head {P : UInt8 → Bool} : ∀ {l : List UInt8} {c : UInt8} {t : List UInt8},
    l.dropWhile P = c :: t → P c = false
  | [], _, _, h => nomatch h
  | a :: l, c, t, h => by
    by_cases ha : P a = true
    · rw [List.dropWhile_cons_of_pos ha] at h; exact dropWhile_head h
    · rw [List.dropWhile_cons_of_neg ha] at h
      cases h; simpa using ha

theorem digitValue_specials : digitValue 35 = 16 ∧ digitValue 43 = 16 ∧ digitValue 45 = 16 ∧
    digitValue 46 = 16 ∧ digitValue 47 = 16 ∧ digitValue 64 = 16 := by decide

theorem notDigit_special {R : Nat} (hR : R ≤ 16) :
    isDigitR R 35 = false ∧ isDigitR R 43 = false ∧ isDigitR R 45 = false ∧
    isDigitR R 46 = false ∧ isDigitR R 47 = false ∧ isDigitR R 64 = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := digitValue_specials
  simp only [isDigitR, h1, h2, h3, h4, h5, h6, decide_eq_false_iff_not]
  omega

theorem tail10 {R : Nat} {base : UInt64} (hR : R ≤ 16)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (v : List UInt8)
    (hv : ∀ c t, v = c :: t → isDigitR R c = false) :
    acc (runU R (10 + base) v) = X R base (dropHashes v) := by
  have nd := notDigit_special hR
  rcases v with _ | ⟨c, t⟩
  · exact finish hR (by decide) hb rfl [] (fun _ _ h => nomatch h)
  · by_cases hc : c = 35
    · subst hc
      rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR]
      have h1 : ustepR 10 R 35 = 11 := by simp [ustepR, nd.1]
      rw [h1]
      simp only [show ((11 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 11) hR (by decide) hb (· == 35) (fun c hc => by
          simp at hc; subst hc; simp [ustepR])]
      have hd : dropHashes (35 :: t) = t.dropWhile (· == 35) := by
        simp [dropHashes, List.dropWhile_cons_of_pos]
      rw [hd]
      refine finish hR (by decide) hb rfl _ (fun c' t' h => ?_)
      have := dropWhile_head h
      simp at this
      simp [ustepR, this]
    · have hd : dropHashes (c :: t) = c :: t := by
        simp [dropHashes, List.dropWhile_cons_of_neg, hc]
      rw [hd]
      refine finish hR (by decide) hb rfl _ (fun c' t' h => ?_)
      cases h
      simp [ustepR, hv c t rfl, hc]

theorem core9 {R : Nat} {base : UInt64} (hR : R ≤ 16)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (u : List UInt8) :
    acc (runU R (9 + base) u) = Xo R base (uinteger R u) := by
  rcases u with _ | ⟨d, u⟩
  · simp [runU, acc_ureal (u := 9) (by decide) hb, Xo, uinteger, digits1,
      show urealEnds 9 = false by decide]
  · by_cases hd : isDigitR R d = true
    · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR]
      have h1 : ustepR 9 R d = 10 := by simp [ustepR, hd]
      rw [h1]
      simp only [show ((10 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 10) hR (by decide) hb (isDigitR R) (fun c hc => by simp [ustepR, hc])]
      have hu : uinteger R (d :: u) = some (dropHashes (u.dropWhile (isDigitR R))) := by
        simp [uinteger, digits1, hd]
      rw [hu, Xo]
      exact tail10 hR hb _ (fun c t h => dropWhile_head h)
    · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR]
      have h1 : ustepR 9 R d = 15 := by simp [ustepR, hd]
      have hu : uinteger R (d :: u) = none := by simp [uinteger, digits1, hd]
      rw [h1, hu, show urealEnds 9 = false by decide]
      simp [runU_255, Xo]
      decide


theorem tail1_ne10 {R : Nat} {base : UInt64} (hR16 : R ≤ 16) (hR10 : (R == 10) = false)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (v : List UInt8)
    (hv : ∀ c t, v = c :: t → isDigitR R c = false) :
    acc (runU R (1 + base) v) = Xo R base (slashTail R (dropHashes v)) := by
  have nd := notDigit_special hR16
  have h10 : R ≠ 10 := by simpa using hR10
  rcases v with _ | ⟨c, t⟩
  · exact finish hR16 (by decide) hb rfl [] (fun _ _ h => nomatch h)
  · by_cases h35 : c = 35
    · subst h35
      rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR16]
      have h1 : ustepR 1 R 35 = 2 := by simp [ustepR, nd.1]
      rw [h1]
      simp only [show ((2 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 2) hR16 (by decide) hb (· == 35) (fun c hc => by
          simp at hc; subst hc; simp [ustepR])]
      have hd : dropHashes (35 :: t) = t.dropWhile (· == 35) := by
        simp [dropHashes, List.dropWhile_cons_of_pos]
      rw [hd]
      generalize hw : t.dropWhile (· == 35) = w
      have hw' : ∀ c t, w = c :: t → c ≠ 35 := fun c t h => by
        have := dropWhile_head (hw ▸ h); simpa using this
      rcases w with _ | ⟨c', w⟩
      · exact finish hR16 (by decide) hb rfl [] (fun _ _ h => nomatch h)
      · by_cases h47 : c' = 47
        · subst h47
          rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR16]
          have h2 : ustepR 2 R 47 = 9 := by simp [ustepR]
          rw [h2]
          simp only [show ((9 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
          exact core9 hR16 hb w
        · have hc' := hw' c' w rfl
          rw [slashTail_other _ h47]
          refine finish hR16 (by decide) hb rfl _ (fun c t h => ?_)
          cases h
          simp [ustepR, hc', h47, h10]
    · by_cases h47 : c = 47
      · subst h47
        rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR16]
        have h2 : ustepR 1 R 47 = 9 := by simp [ustepR, nd.2.2.2.2.1]
        rw [h2]
        simp only [show ((9 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
        have hd : dropHashes (47 :: t) = 47 :: t := by simp [dropHashes]
        rw [hd]
        exact core9 hR16 hb t
      · have hd : dropHashes (c :: t) = c :: t := by
          simp [dropHashes, List.dropWhile_cons_of_neg, h35]
        rw [hd, slashTail_other _ h47]
        refine finish hR16 (by decide) hb rfl _ (fun c' t' h => ?_)
        cases h
        simp [ustepR, hv c t rfl, h35, h47, h10]

theorem core_ne10 {R : Nat} {base : UInt64} (hR : R = 2 ∨ R = 8 ∨ R = 16)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (bs : List UInt8) :
    acc (runU R (0 + base) bs) = Xo R base (ureal R bs) := by
  have hR16 : R ≤ 16 := by omega
  have hR10 : (R == 10) = false := by simp; omega
  have h10 : R ≠ 10 := by omega
  rw [ureal_ne10 hR10]
  rcases bs with _ | ⟨c, cs⟩
  · show acc (0 + base) = _
    rw [acc_ureal (by decide) hb]
    simp [Xo, uinteger, digits1, show urealEnds 0 = false by decide]
  · by_cases hc : isDigitR R c = true
    · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR16]
      have h1 : ustepR 0 R c = 1 := by simp [ustepR, hc]
      rw [h1]
      simp only [show ((1 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 1) hR16 (by decide) hb (isDigitR R) (fun c hc => by simp [ustepR, hc])]
      have hu : uinteger R (c :: cs) = some (dropHashes (cs.dropWhile (isDigitR R))) := by
        simp [uinteger, digits1, hc]
      rw [hu, Option.bind_some]
      exact tail1_ne10 hR16 hR10 hb _ (fun c t h => dropWhile_head h)
    · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte hR16]
      have h1 : ustepR 0 R c = 15 := by simp [ustepR, hc, h10]
      have hu : uinteger R (c :: cs) = none := by simp [uinteger, digits1, hc]
      rw [h1, hu, show urealEnds 0 = false by decide]
      simp [runU_255, Xo]
      decide


/-! ## Radix 10 -/

theorem marker_facts : ∀ c : UInt8, isExpMarker c = true →
    isDigitR 10 c = false ∧ c ≠ 35 ∧ c ≠ 43 ∧ c ≠ 45 ∧ c ≠ 46 ∧ c ≠ 47 ∧ c ≠ 64 ∧
      isI c = false := by
  decide +kernel

theorem exitB_marker {c : UInt8} (hm : isExpMarker c = true) (base : UInt64) :
    exitB base c.toUInt64 = 255 := by
  obtain ⟨-, -, h43, h45, -, -, h64, hi⟩ := marker_facts c hm
  unfold exitB
  simp only [beq64, beq43, beq45, foldByte_byte, beq105]
  simp only [isI] at hi
  simp [h43, h45, h64, hi]

theorem X_marker {R : Nat} {base : UInt64} {c : UInt8} (hm : isExpMarker c = true)
    (t : List UInt8) : X R base (c :: t) = false := by
  simp [X, exitB_marker hm, runU_255, acc]

/-- The bytes after the sign of an exponent. -/
def signTail : List UInt8 → List UInt8
  | 43 :: t => t
  | 45 :: t => t
  | t => t

theorem suffix_marker {c : UInt8} (hm : isExpMarker c = true) (cs : List UInt8) :
    suffix (c :: cs) = (digits1 10 (signTail cs)).getD (c :: cs) := by
  simp only [suffix, hm, ite_true]
  congr 2

theorem suffix_plain {c : UInt8} (hm : isExpMarker c = false) (cs : List UInt8) :
    suffix (c :: cs) = c :: cs := by
  simp [suffix, hm]

theorem tailSuffix {base : UInt64} (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    {u : UInt64} (hu : u.toNat ≤ 11) (he : urealEnds u = true)
    (hm : ∀ c, isExpMarker c = true → ustepR u 10 c = 6) (w : List UInt8)
    (hw : ∀ c t, w = c :: t → ustepR u 10 c = 15 ∨ isExpMarker c = true) :
    acc (runU 10 (u + base) w) = X 10 base (suffix w) := by
  rcases w with _ | ⟨c, t⟩
  · exact finish (by omega) hu hb he [] (fun _ _ h => nomatch h)
  · by_cases hmc : isExpMarker c = true
    · rw [suffix_marker hmc, runU_cons, nstep_ureal hu hb, urealStep_byte (by omega), hm c hmc]
      simp only [show ((6 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      have exp8 : ∀ (t0 : List UInt8), (∀ c t, t0 = c :: t → isDigitR 10 c = false) →
          acc (runU 10 (8 + base) t0) = X 10 base t0 := fun t0 h0 =>
        finish (by omega) (by decide) hb rfl t0 (fun c t h => by simp [ustepR, h0 c t h])
      have digits8 : ∀ (d : UInt8) (t1 : List UInt8), isDigitR 10 d = true →
          ∀ u0 : UInt64, u0.toNat ≤ 11 → ustepR u0 10 d = 8 →
          acc (runU 10 (u0 + base) (d :: t1)) = X 10 base ((digits1 10 (d :: t1)).getD (c :: t)) := by
        intro d t1 hd u0 hu0 h8
        rw [runU_cons, nstep_ureal hu0 hb, urealStep_byte (by omega), h8]
        simp only [show ((8 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
        rw [runU_loop (u := 8) (by omega) (by decide) hb (isDigitR 10)
          (fun c hc => by simp [ustepR, hc])]
        simp only [digits1, hd, ite_true, Option.getD_some]
        exact exp8 _ (fun c t h => dropWhile_head h)
      have nodigit : ∀ (d : UInt8) (t1 : List UInt8), isDigitR 10 d = false →
          ∀ u0 : UInt64, u0.toNat ≤ 11 → urealEnds u0 = false → ustepR u0 10 d = 15 →
          acc (runU 10 (u0 + base) (d :: t1)) = X 10 base ((digits1 10 (d :: t1)).getD (c :: t)) := by
        intro d t1 hd u0 hu0 he0 h15
        rw [runU_cons, nstep_ureal hu0 hb, urealStep_byte (by omega), h15, he0]
        simp [digits1, hd, runU_255, X_marker hmc]
        decide
      rcases t with _ | ⟨s, t0⟩
      · simp [signTail, digits1, X_marker hmc, runU, acc_ureal (u := 6) (by decide) hb,
          show urealEnds 6 = false by decide]
      · by_cases hs : s = 43 ∨ s = 45
        · have hst : signTail (s :: t0) = t0 := by rcases hs with rfl | rfl <;> rfl
          rw [hst, runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
          have h7 : ustepR 6 10 s = 7 := by rcases hs with rfl | rfl <;> simp [ustepR]
          rw [h7]
          simp only [show ((7 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
          rcases t0 with _ | ⟨d, t1⟩
          · simp [digits1, X_marker hmc, runU, acc_ureal (u := 7) (by decide) hb,
              show urealEnds 7 = false by decide]
          · by_cases hd : isDigitR 10 d = true
            · exact digits8 d t1 hd 7 (by decide) (by simp [ustepR, hd])
            · simp only [Bool.not_eq_true] at hd
              exact nodigit d t1 hd 7 (by decide) (by decide) (by simp [ustepR, hd])
        · have hst : signTail (s :: t0) = s :: t0 := by
            unfold signTail; split <;> simp_all
          rw [hst]
          by_cases hd : isDigitR 10 s = true
          · exact digits8 s t0 hd 6 (by decide) (by
              simp only [not_or] at hs; simp [ustepR, hd, hs.1, hs.2])
          · simp only [Bool.not_eq_true] at hd
            exact nodigit s t0 hd 6 (by decide) (by decide) (by
              simp only [not_or] at hs; simp [ustepR, hd, hs.1, hs.2])
    · simp only [Bool.not_eq_true] at hmc
      rw [suffix_plain hmc]
      refine finish (by omega) hu hb he _ (fun c' t' h => ?_)
      cases h
      rcases hw c t rfl with h | h
      · exact h
      · rw [hmc] at h; exact absurd h (by decide)


/-- The bytes after a `<ureal 10>` whose integer part ends in `#`s, from the byte after them. -/
def hashTail10 : List UInt8 → Option (List UInt8)
  | 46 :: u => some (suffix (dropHashes u))
  | 47 :: u => uinteger 10 u
  | u => some (suffix u)

/-- The bytes after a `<ureal 10>` that starts with a digit, from the byte after its digits. -/
def intTail10 : List UInt8 → Option (List UInt8)
  | 46 :: u => some (suffix (dropHashes (u.dropWhile (isDigitR 10))))
  | 47 :: u => uinteger 10 u
  | 35 :: t => hashTail10 (dropHashes (35 :: t))
  | t => some (suffix t)

theorem hashTail10_other {c : UInt8} (t : List UInt8) (h46 : c ≠ 46) (h47 : c ≠ 47) :
    hashTail10 (c :: t) = some (suffix (c :: t)) := by
  unfold hashTail10; split <;> simp_all

theorem intTail10_other {c : UInt8} (t : List UInt8) (h46 : c ≠ 46) (h47 : c ≠ 47)
    (h35 : c ≠ 35) : intTail10 (c :: t) = some (suffix (c :: t)) := by
  unfold intTail10; split <;> simp_all

theorem ureal10_digit {c : UInt8} (hc : isDigitR 10 c = true) (cs : List UInt8) :
    ureal 10 (c :: cs) = intTail10 (cs.dropWhile (isDigitR 10)) := by
  have h46 : c ≠ 46 := by rintro rfl; exact absurd hc (by decide)
  unfold ureal
  simp only [show ((10 : Nat) == 10) = true from rfl, ite_true]
  split
  · simp_all
  · simp only [digits1, hc, ite_true]
    generalize cs.dropWhile (isDigitR 10) = t
    rcases t with _ | ⟨a, t⟩
    · rfl
    · by_cases h46' : a = 46
      · subst h46'; rfl
      · by_cases h47 : a = 47
        · subst h47; rfl
        · by_cases h35 : a = 35
          · subst h35; rfl
          · rw [intTail10_other _ h46' h47 h35]; split <;> simp_all

theorem ureal10_none {c : UInt8} (hc : isDigitR 10 c = false) (h46 : c ≠ 46)
    (cs : List UInt8) : ureal 10 (c :: cs) = none := by
  unfold ureal
  simp only [show ((10 : Nat) == 10) = true from rfl, ite_true]
  split
  · simp_all
  · simp [digits1, hc]

theorem marker_step {u : UInt64} (hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5) (c : UInt8)
    (hm : isExpMarker c = true) : ustepR u 10 c = 6 := by
  obtain ⟨hd, h35, -, -, h46, h47, -, -⟩ := marker_facts c hm
  rcases hu with rfl | rfl | rfl | rfl <;> simp [ustepR, hd, h35, h46, h47, hm]

theorem tail4 {base : UInt64} (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    (v : List UInt8) (hv : ∀ c t, v = c :: t → isDigitR 10 c = false) :
    acc (runU 10 (4 + base) v) = X 10 base (suffix (dropHashes v)) := by
  rcases v with _ | ⟨c, t⟩
  · exact tailSuffix hb (by decide) rfl (marker_step (by simp)) [] (fun _ _ h => nomatch h)
  · by_cases h35 : c = 35
    · subst h35
      rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
      have h1 : ustepR 4 10 35 = 5 := by simp [ustepR, (notDigit_special (R := 10) (by omega)).1]
      rw [h1]
      simp only [show ((5 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 5) (by omega) (by decide) hb (· == 35) (fun c hc => by
          simp at hc; subst hc; simp [ustepR])]
      have hd : dropHashes (35 :: t) = t.dropWhile (· == 35) := by
        simp [dropHashes, List.dropWhile_cons_of_pos]
      rw [hd]
      refine tailSuffix hb (by decide) rfl (marker_step (by simp)) _ (fun c' t' h => ?_)
      have := dropWhile_head h
      simp at this
      by_cases hm : isExpMarker c' = true
      · exact Or.inr hm
      · simp only [Bool.not_eq_true] at hm; left; simp [ustepR, this, hm]
    · have hd : dropHashes (c :: t) = c :: t := by
        simp [dropHashes, List.dropWhile_cons_of_neg, h35]
      rw [hd]
      refine tailSuffix hb (by decide) rfl (marker_step (by simp)) _ (fun c' t' h => ?_)
      cases h
      by_cases hm : isExpMarker c = true
      · exact Or.inr hm
      · simp only [Bool.not_eq_true] at hm; left; simp [ustepR, hv c t rfl, h35, hm]

theorem tail1_10 {base : UInt64} (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    (t : List UInt8) (ht : ∀ c t', t = c :: t' → isDigitR 10 c = false) :
    acc (runU 10 (1 + base) t) = Xo 10 base (intTail10 t) := by
  have nd := notDigit_special (R := 10) (by omega)
  rcases t with _ | ⟨c, t⟩
  · exact tailSuffix hb (by decide) rfl (marker_step (by simp)) [] (fun _ _ h => nomatch h)
  · by_cases h46 : c = 46
    · subst h46
      rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
      have h1 : ustepR 1 10 46 = 4 := by simp [ustepR, nd.2.2.2.1]
      rw [h1]
      simp only [show ((4 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      rw [runU_loop (u := 4) (by omega) (by decide) hb (isDigitR 10)
        (fun c hc => by simp [ustepR, hc])]
      exact tail4 hb _ (fun c t h => dropWhile_head h)
    · by_cases h47 : c = 47
      · subst h47
        rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
        have h1 : ustepR 1 10 47 = 9 := by simp [ustepR, nd.2.2.2.2.1]
        rw [h1]
        simp only [show ((9 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
        exact core9 (by omega) hb t
      · by_cases h35 : c = 35
        · subst h35
          rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
          have h1 : ustepR 1 10 35 = 2 := by simp [ustepR, nd.1]
          rw [h1]
          simp only [show ((2 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
          rw [runU_loop (u := 2) (by omega) (by decide) hb (· == 35) (fun c hc => by
              simp at hc; subst hc; simp [ustepR])]
          have hd : dropHashes (35 :: t) = t.dropWhile (· == 35) := by
            simp [dropHashes, List.dropWhile_cons_of_pos]
          simp only [intTail10]
          rw [hd]
          generalize hw : t.dropWhile (· == 35) = w
          have hw' : ∀ c t, w = c :: t → c ≠ 35 := fun c t h => by
            have := dropWhile_head (hw ▸ h); simpa using this
          rcases w with _ | ⟨c', w⟩
          · exact tailSuffix hb (by decide) rfl (marker_step (by simp)) []
              (fun _ _ h => nomatch h)
          · by_cases h46' : c' = 46
            · subst h46'
              rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
              have h2 : ustepR 2 10 46 = 5 := by simp [ustepR]
              rw [h2]
              simp only [show ((5 : UInt64) == 15) = false by decide, Bool.false_eq_true,
                ite_false]
              rw [runU_loop (u := 5) (by omega) (by decide) hb (· == 35) (fun c hc => by
                  simp at hc; subst hc; simp [ustepR])]
              simp only [hashTail10, Xo]
              refine tailSuffix hb (by decide) rfl (marker_step (by simp)) _ (fun c' t' h => ?_)
              have := dropWhile_head h
              simp at this
              by_cases hm : isExpMarker c' = true
              · exact Or.inr hm
              · simp only [Bool.not_eq_true] at hm; left; simp [ustepR, this, hm]
            · by_cases h47' : c' = 47
              · subst h47'
                rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
                have h2 : ustepR 2 10 47 = 9 := by simp [ustepR]
                rw [h2]
                simp only [show ((9 : UInt64) == 15) = false by decide, Bool.false_eq_true,
                  ite_false]
                exact core9 (by omega) hb w
              · rw [hashTail10_other _ h46' h47', Xo]
                refine tailSuffix hb (by decide) rfl (marker_step (by simp)) _
                  (fun c'' t'' h => ?_)
                cases h
                by_cases hm : isExpMarker c' = true
                · exact Or.inr hm
                · simp only [Bool.not_eq_true] at hm
                  left; simp [ustepR, hw' c' w rfl, h46', h47', hm]
        · rw [intTail10_other _ h46 h47 h35, Xo]
          refine tailSuffix hb (by decide) rfl (marker_step (by simp)) _ (fun c' t' h => ?_)
          cases h
          by_cases hm : isExpMarker c = true
          · exact Or.inr hm
          · simp only [Bool.not_eq_true] at hm
            left; simp [ustepR, ht c t rfl, h46, h47, h35, hm]

theorem core10 {base : UInt64} (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    (bs : List UInt8) : acc (runU 10 (0 + base) bs) = Xo 10 base (ureal 10 bs) := by
  have nd := notDigit_special (R := 10) (by omega)
  rcases bs with _ | ⟨c, cs⟩
  · show acc (0 + base) = _
    rw [acc_ureal (by decide) hb]
    simp [Xo, ureal, digits1, show urealEnds 0 = false by decide]
  · by_cases h46 : c = 46
    · subst h46
      rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
      have h1 : ustepR 0 10 46 = 3 := by simp [ustepR, nd.2.2.2.1]
      rw [h1]
      simp only [show ((3 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
      have hu : ureal 10 (46 :: cs) = (digits1 10 cs).map fun t => suffix (dropHashes t) := by
        simp [ureal]
      rw [hu]
      rcases cs with _ | ⟨d, cs⟩
      · show acc (3 + base) = _
        rw [acc_ureal (by decide) hb]
        simp [Xo, digits1, show urealEnds 3 = false by decide]
      · by_cases hd : isDigitR 10 d = true
        · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
          have h2 : ustepR 3 10 d = 4 := by simp [ustepR, hd]
          rw [h2]
          simp only [show ((4 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
          rw [runU_loop (u := 4) (by omega) (by decide) hb (isDigitR 10)
            (fun c hc => by simp [ustepR, hc])]
          simp only [digits1, hd, ite_true, Option.map_some, Xo]
          exact tail4 hb _ (fun c t h => dropWhile_head h)
        · simp only [Bool.not_eq_true] at hd
          rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
          have h2 : ustepR 3 10 d = 15 := by simp [ustepR, hd]
          rw [h2, show urealEnds 3 = false by decide]
          simp [runU_255, Xo, digits1, hd, acc]
    · by_cases hc : isDigitR 10 c = true
      · rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
        have h1 : ustepR 0 10 c = 1 := by simp [ustepR, hc]
        rw [h1]
        simp only [show ((1 : UInt64) == 15) = false by decide, Bool.false_eq_true, ite_false]
        rw [runU_loop (u := 1) (by omega) (by decide) hb (isDigitR 10)
          (fun c hc => by simp [ustepR, hc]), ureal10_digit hc]
        exact tail1_10 hb _ (fun c t h => dropWhile_head h)
      · simp only [Bool.not_eq_true] at hc
        rw [runU_cons, nstep_ureal (by decide) hb, urealStep_byte (by omega)]
        have h1 : ustepR 0 10 c = 15 := by simp [ustepR, hc, h46]
        rw [h1, show urealEnds 0 = false by decide, ureal10_none hc h46]
        simp [runU_255, Xo, acc]


/-! ## Complex numerals -/

theorem core {R : Nat} {base : UInt64} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) (bs : List UInt8) :
    acc (runU R (0 + base) bs) = Xo R base (ureal R bs) := by
  rcases hR with rfl | rfl | rfl | rfl
  · exact core_ne10 (by omega) hb bs
  · exact core_ne10 (by omega) hb bs
  · exact core10 hb bs
  · exact core_ne10 (by omega) hb bs

theorem ureal_nil {R : Nat} : ureal R [] = none := by
  unfold ureal; split <;> simp [uinteger, digits1]

theorem ureal_none {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {c : UInt8}
    (hc : isDigitR R c = false) (h46 : c ≠ 46) (t : List UInt8) : ureal R (c :: t) = none := by
  rcases hR with rfl | rfl | rfl | rfl
  · rw [ureal_ne10 rfl]; simp [uinteger, digits1, hc]
  · rw [ureal_ne10 rfl]; simp [uinteger, digits1, hc]
  · exact ureal10_none hc h46 t
  · rw [ureal_ne10 rfl]; simp [uinteger, digits1, hc]

theorem isI_facts : ∀ c : UInt8, isI c = true →
    digitValue c = 16 ∧ c ≠ 46 ∧ c ≠ 43 ∧ c ≠ 45 ∧ c ≠ 64 ∧ foldByte c.toUInt64 = 105 := by
  decide +kernel

theorem exit_facts : ∀ c : UInt8,
    exitB 16 c.toUInt64 = 255 ∧
    exitB 32 c.toUInt64 = (if isI c then 48 else 255) ∧
    exitB 0 c.toUInt64 = (if c == 64 then 28 else if c == 43 || c == 45 then 45 else 255) ∧
    exitB 64 c.toUInt64 = (if c == 64 then 28 else if c == 43 || c == 45 then 45
      else if isI c then 48 else 255) := by
  decide +kernel

theorem ureal_i {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {c : UInt8}
    (hc : isI c = true) (t : List UInt8) : ureal R (c :: t) = none := by
  obtain ⟨h1, h2, -⟩ := isI_facts c hc
  exact ureal_none hR (by simp [isDigitR, h1]; omega) h2 t

theorem acc_28 {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (t : List UInt8) :
    acc (runU R 28 t) = (real R t == some []) := by
  have h16 : ∀ o : Option (List UInt8), Xo R 16 o = (o == some []) := by
    intro o
    rcases o with _ | ⟨_ | ⟨c, t⟩⟩
    · rfl
    · rfl
    · simp [Xo, X, (exit_facts c).1, runU_255, acc]
  rcases t with _ | ⟨c, t⟩
  · show acc 28 = _
    rw [show acc 28 = false by decide]
    simp [real, ureal_nil]
  · rw [runU_cons, nstep_28]
    by_cases hs : c = 43 ∨ c = 45
    · have : (c.toUInt64 == 43 || c.toUInt64 == 45) = true := by
        rcases hs with rfl | rfl <;> decide
      simp only [this, ite_true]
      rw [core hR (by simp), h16]
      rcases hs with rfl | rfl <;> rfl
    · have : (c.toUInt64 == 43 || c.toUInt64 == 45) = false := by
        simp only [beq43, beq45]; simp only [not_or] at hs; simp [hs.1, hs.2]
      simp only [this, Bool.false_eq_true, ite_false]
      rw [← runU_cons, core hR (by simp), h16]
      have : real R (c :: t) = ureal R (c :: t) := by
        unfold real; split <;> simp_all
      rw [this]

theorem Xo32 {R : Nat} :
    Xo R 32 none = false ∧ Xo R 32 (some []) = false ∧ (∀ e, Xo R 32 (some [e]) = isI e) ∧
      (∀ e f u, Xo R 32 (some (e :: f :: u)) = false) := by
  refine ⟨rfl, rfl, fun e => ?_, fun e f u => ?_⟩
  · simp only [Xo, X, (exit_facts e).2.1]
    by_cases he : isI e = true <;> simp [he, runU, acc]
  · simp only [Xo, X, (exit_facts e).2.1]
    by_cases he : isI e = true
    · simp only [he, ite_true, acc_runU_48]; rfl
    · simp only [Bool.not_eq_true] at he; simp [he, runU_255, acc]

theorem acc_45 {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (t : List UInt8) :
    acc (runU R 45 t) = imaginary R t := by
  rcases t with _ | ⟨c, t⟩
  · show acc 45 = _
    rw [show acc 45 = false by decide]
    simp [imaginary, ureal_nil]
  · rw [runU_cons, nstep_45]
    by_cases hi : isI c = true
    · rw [(isI_facts c hi).2.2.2.2.2]
      simp only [beq_self_eq_true, ite_true]
      rw [acc_runU_48]
      simp only [imaginary, ureal_i hR hi]
      rcases t with _ | ⟨d, t⟩ <;> simp [hi]
    · simp only [Bool.not_eq_true] at hi
      have : (foldByte c.toUInt64 == 105) = false := by
        rw [foldByte_byte, beq105]; simpa [isI] using hi
      rw [this]
      simp only [Bool.false_eq_true, ite_false]
      rw [← runU_cons, core hR (by simp)]
      obtain ⟨x1, x2, x3, x4⟩ := Xo32 (R := R)
      rcases t with _ | ⟨d, t⟩
      all_goals
        simp only [imaginary]
        generalize ureal R _ = o
        rcases o with _ | ⟨_ | ⟨e, _ | ⟨f, u⟩⟩⟩ <;> simp [hi, x1, x2, x3, x4]


theorem X_part0 {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (s : Bool) :
    X R (if s then 64 else 0) (64 :: u) = (real R u == some []) ∧
    X R (if s then 64 else 0) (43 :: u) = imaginary R u ∧
    X R (if s then 64 else 0) (45 :: u) = imaginary R u ∧
    (∀ e, isI e = true → X R (if s then 64 else 0) (e :: u) = (u.isEmpty && s)) ∧
    (∀ e, e ≠ 64 → e ≠ 43 → e ≠ 45 → isI e = false →
      X R (if s then 64 else 0) (e :: u) = false) := by
  refine ⟨?_, ?_, ?_, fun e he => ?_, fun e h64 h43 h45 he => ?_⟩
  · have : exitB (if s then 64 else 0) (64 : UInt8).toUInt64 = 28 := by cases s <;> decide
    simp only [X, this, acc_28 hR]
  · have : exitB (if s then 64 else 0) (43 : UInt8).toUInt64 = 45 := by cases s <;> decide
    simp only [X, this, acc_45 hR]
  · have : exitB (if s then 64 else 0) (45 : UInt8).toUInt64 = 45 := by cases s <;> decide
    simp only [X, this, acc_45 hR]
  · obtain ⟨-, -, h43, h45, h64, -⟩ := isI_facts e he
    have e0 := (exit_facts e).2.2.1
    have e64 := (exit_facts e).2.2.2
    simp only [X]
    cases s
    · simp [e0, h43, h45, h64, runU_255, acc]
    · simp [e64, h43, h45, h64, he, acc_runU_48]
  · have e0 := (exit_facts e).2.2.1
    have e64 := (exit_facts e).2.2.2
    simp only [X]
    cases s
    · simp [e0, h43, h45, h64, runU_255, acc]
    · simp [e64, h43, h45, h64, he, runU_255, acc]

theorem complex_tail {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (s : Bool)
    (o : Option (List UInt8)) :
    Xo R (if s then 64 else 0) o = (match o with
      | some [] => true
      | some [c] => s && isI c
      | some (64 :: t) => real R t == some []
      | some (43 :: t) => imaginary R t
      | some (45 :: t) => imaginary R t
      | _ => false) := by
  rcases o with _ | ⟨_ | ⟨e, u⟩⟩
  · rfl
  · cases s <;> rfl
  · obtain ⟨x64, x43, x45, xi, xo⟩ := X_part0 (u := u) hR s
    simp only [Xo]
    by_cases h64 : e = 64
    · subst h64; rw [x64]
      rcases u with _ | ⟨f, u⟩ <;> simp [real, ureal_nil, show isI 64 = false by decide]
    · by_cases h43 : e = 43
      · subst h43; rw [x43]
        rcases u with _ | ⟨f, u⟩ <;> simp [imaginary, ureal_nil, show isI 43 = false by decide]
      · by_cases h45 : e = 45
        · subst h45; rw [x45]
          rcases u with _ | ⟨f, u⟩ <;> simp [imaginary, ureal_nil, show isI 45 = false by decide]
        · by_cases hi : isI e = true
          · rw [xi e hi]; rcases u with _ | ⟨f, u⟩ <;> simp [hi, h64, h43, h45]
          · simp only [Bool.not_eq_true] at hi
            rw [xo e h64 h43 h45 hi]; rcases u with _ | ⟨f, u⟩ <;> simp [hi, h64, h43, h45]

theorem accept {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (bs : List UInt8) :
    acc (runU R 12 bs) = complex R bs := by
  rcases bs with _ | ⟨c, t⟩
  · show acc 12 = _
    rw [show acc 12 = false by decide]
    simp [complex, ureal_nil]
  · rw [runU_cons, nstep_12]
    by_cases hs : c = 43 ∨ c = 45
    · have h1 : (c.toUInt64 == 43 || c.toUInt64 == 45) = true := by
        rcases hs with rfl | rfl <;> decide
      simp only [h1, ite_true]
      have h2 : complex R (c :: t) = ((match t with | [c] => isI c | _ => false) ||
          Xo R (if true then 64 else 0) (ureal R t)) := by
        rw [complex_tail hR]
        rcases hs with rfl | rfl <;> rfl
      rw [h2]
      rcases t with _ | ⟨d, t⟩
      · show acc 77 = _
        rw [show acc 77 = false by decide]
        simp [ureal_nil, Xo]
      · rw [runU_cons, nstep_77]
        by_cases hi : isI d = true
        · rw [(isI_facts d hi).2.2.2.2.2]
          simp only [beq_self_eq_true, ite_true]
          rw [acc_runU_48, ureal_i hR hi]
          rcases t with _ | ⟨e, t⟩ <;> simp [hi, Xo]
        · simp only [Bool.not_eq_true] at hi
          have : (foldByte d.toUInt64 == 105) = false := by
            rw [foldByte_byte, beq105]; simpa [isI] using hi
          rw [this]
          simp only [Bool.false_eq_true, ite_false]
          rw [← runU_cons, core hR (by simp)]
          rcases t with _ | ⟨e, t⟩ <;> simp [hi]
    · have h1 : (c.toUInt64 == 43 || c.toUInt64 == 45) = false := by
        simp only [beq43, beq45]; simp only [not_or] at hs; simp [hs.1, hs.2]
      simp only [h1, Bool.false_eq_true, ite_false]
      rw [← runU_cons, show (0 : UInt64) + 0 = 0 + (if false then 64 else 0) from rfl,
        core hR (by simp)]
      simp only [not_or] at hs
      have hcx : complex R (c :: t) = Xo R (if false then 64 else 0) (ureal R (c :: t)) := by
        rw [complex_tail hR]
        simp only [complex]
        simp [hs.1, hs.2]
        rfl
      rw [hcx]


/-! ## Integers -/

theorem ustep_facts : ∀ k : Fin 12, ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8,
    ustepR (UInt64.ofNat k.val) R c = 15 ∨ ((ustepR (UInt64.ofNat k.val) R c).toNat ≤ 11 ∧
      1 ≤ (ustepR (UInt64.ofNat k.val) R c).toNat ∧
      (2 ≤ k.val → 2 ≤ (ustepR (UInt64.ofNat k.val) R c).toNat)) := by
  decide +kernel

theorem ustep_nondigit : ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8, isDigitR R c = false →
    ustepR 0 R c ≠ 1 ∧ ustepR 1 R c ≠ 1 := by
  decide +kernel

theorem radix_mem {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) : R ∈ [2, 8, 10, 16] := by
  rcases hR with rfl | rfl | rfl | rfl <;> simp

theorem exitB_values (base c : UInt64) :
    exitB base c = 28 ∨ exitB base c = 45 ∨ exitB base c = 48 ∨ exitB base c = 255 := by
  simp only [exitB]
  repeat' split
  all_goals simp

/-- The states from which the automaton never again ends the digits of an integer: after a byte
that no unsigned integer of the first real continues with. -/
def Bad (q : UInt64) : Prop :=
  q = 255 ∨ q = 48 ∨ q = 28 ∨ q = 45 ∨ (∃ u : UInt64, u.toNat ≤ 11 ∧ (q = u + 16 ∨ q = u + 32)) ∨
    (∃ u : UInt64, 2 ≤ u.toNat ∧ u.toNat ≤ 11 ∧ (q = u + 0 ∨ q = u + 64))

theorem bad_exit (base c : UInt64) : Bad (exitB base c) := by
  rcases exitB_values base c with h | h | h | h <;> rw [h] <;> simp [Bad]

/-- A step from the state `u + base` reaches a state of `Bad` when the step of the unsigned real
ends it, or reaches a state from 1 to 11, and from 2 to 11 in the first real. -/
theorem bad_of_step {R : Nat} (hR16 : R ≤ 16) {u base : UInt64} (hu : u.toNat ≤ 11)
    (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) {c : UInt8}
    (h : ustepR u R c = 15 ∨ ((ustepR u R c).toNat ≤ 11 ∧ 1 ≤ (ustepR u R c).toNat ∧
      ((base = 0 ∨ base = 64) → 2 ≤ (ustepR u R c).toNat))) :
    Bad (numeralStep (u + base) (UInt64.ofNat R) c.toUInt64) := by
  rw [nstep_ureal hu hb, urealStep_byte hR16]
  rcases h with h | ⟨h1, h2, h3⟩
  · simp only [h, beq_self_eq_true, ite_true]
    split
    · exact bad_exit _ _
    · simp [Bad]
  · have : (ustepR u R c == 15) = false := by
      rw [beq_eq_false_iff_ne]; intro h'; rw [h'] at h1; simp at h1
    simp only [this, Bool.false_eq_true, ite_false]
    rcases hb with rfl | rfl | rfl | rfl
    · right; right; right; right; right; exact ⟨_, h3 (Or.inl rfl), h1, Or.inl rfl⟩
    · right; right; right; right; left; exact ⟨_, h1, Or.inl rfl⟩
    · right; right; right; right; left; exact ⟨_, h1, Or.inr rfl⟩
    · right; right; right; right; right; exact ⟨_, h3 (Or.inr rfl), h1, Or.inr rfl⟩

theorem bad_step {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {q : UInt64} (hq : Bad q)
    (c : UInt8) : Bad (numeralStep q (UInt64.ofNat R) c.toUInt64) := by
  have hR16 : R ≤ 16 := by omega
  have facts := fun k => ustep_facts k R (radix_mem hR) c
  rcases hq with rfl | rfl | rfl | rfl | ⟨u, hu, hq⟩ | ⟨u, hu2, hu, hq⟩
  · rw [nstep_255]; simp [Bad]
  · rw [nstep_48]; simp [Bad]
  · rw [nstep_28]
    split
    · right; right; right; right; left; exact ⟨0, by decide, by simp⟩
    · refine bad_of_step hR16 (by decide) (by simp) ?_
      rcases facts 0 with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by simp⟩
  · rw [nstep_45]
    split
    · simp [Bad]
    · refine bad_of_step hR16 (by decide) (by simp) ?_
      rcases facts 0 with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by simp⟩
  · obtain ⟨k, rfl⟩ := small_fin hu
    rcases hq with rfl | rfl
    · refine bad_of_step hR16 hu (by simp) ?_
      rcases facts k with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by simp⟩
    · refine bad_of_step hR16 hu (by simp) ?_
      rcases facts k with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, by simp⟩
  · obtain ⟨k, rfl⟩ := small_fin hu
    have hk : 2 ≤ k.val := by simp at hu2; omega
    rcases hq with rfl | rfl
    · refine bad_of_step hR16 hu (by simp) ?_
      rcases facts k with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, fun _ => h3 hk⟩
    · refine bad_of_step hR16 hu (by simp) ?_
      rcases facts k with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, fun _ => h3 hk⟩

theorem bad_and63 : ∀ k : Fin 12, (UInt64.ofNat k.val + 16) &&& 63 ≠ 1 ∧
    (UInt64.ofNat k.val + 32) &&& 63 ≠ 1 ∧
    (2 ≤ k.val → (UInt64.ofNat k.val + 0) &&& 63 ≠ 1 ∧ (UInt64.ofNat k.val + 64) &&& 63 ≠ 1) := by
  decide

theorem bad_ne {q : UInt64} (hq : Bad q) : q &&& 63 ≠ 1 := by
  rcases hq with rfl | rfl | rfl | rfl | ⟨u, hu, hq⟩ | ⟨u, hu2, hu, hq⟩
  · decide
  · decide
  · decide
  · decide
  · obtain ⟨k, rfl⟩ := small_fin hu
    rcases hq with rfl | rfl
    · exact (bad_and63 k).1
    · exact (bad_and63 k).2.1
  · obtain ⟨k, rfl⟩ := small_fin hu
    have hk : 2 ≤ k.val := by simp at hu2; omega
    rcases hq with rfl | rfl
    · exact ((bad_and63 k).2.2 hk).1
    · exact ((bad_and63 k).2.2 hk).2

theorem never {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {q : UInt64} (hq : Bad q)
    (bs : List UInt8) : runU R q bs &&& 63 ≠ 1 := by
  induction bs generalizing q with
  | nil => exact bad_ne hq
  | cons c t ih => rw [runU_cons]; exact ih (bad_step hR hq c)

/-- From a state of a pure integer, a byte other than a digit leads to a state of `Bad`. -/
theorem bad_nondigit {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {k : Fin 12}
    (hk : k.val ≤ 1) {base : UInt64} (hb : base = 0 ∨ base = 64) {c : UInt8}
    (hc : isDigitR R c = false) :
    Bad (numeralStep (UInt64.ofNat k.val + base) (UInt64.ofNat R) c.toUInt64) := by
  have hR16 : R ≤ 16 := by omega
  have hne := ustep_nondigit R (radix_mem hR) c hc
  refine bad_of_step hR16 (by simp; omega) (by rcases hb with rfl | rfl <;> simp) ?_
  rcases ustep_facts k R (radix_mem hR) c with h | ⟨h1, h2, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, fun _ => ?_⟩
    have : ustepR (UInt64.ofNat k.val) R c ≠ 1 := by
      have : k.val = 0 ∨ k.val = 1 := by omega
      rcases this with h | h
      · rw [h]; exact hne.1
      · rw [h]; exact hne.2
    have h4 : (ustepR (UInt64.ofNat k.val) R c).toNat ≠ 1 := fun h =>
      this (UInt64.toNat_inj.mp (by simpa using h))
    omega

theorem digits_of_one {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {base : UInt64}
    (hb : base = 0 ∨ base = 64) :
    ∀ t : List UInt8, runU R (1 + base) t &&& 63 = 1 → ∀ c ∈ t, isDigitR R c = true := by
  have hR16 : R ≤ 16 := by omega
  intro t
  induction t with
  | nil => simp
  | cons c t ih =>
    intro h
    by_cases hc : isDigitR R c = true
    · rw [runU_cons, nstep_ureal (by decide) (by rcases hb with rfl | rfl <;> simp),
        urealStep_byte hR16] at h
      have h1 : ustepR 1 R c = 1 := by simp [ustepR, hc]
      rw [h1] at h
      simp only [show ((1 : UInt64) == 15) = false by decide, Bool.false_eq_true,
        ite_false] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact ih h x hx
    · exfalso
      simp only [Bool.not_eq_true] at hc
      rw [runU_cons] at h
      exact never hR (bad_nondigit hR (k := 1) (by decide) hb hc) t h


theorem digits_of_zero {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {base : UInt64}
    (hb : base = 0 ∨ base = 64) (t : List UInt8) (h : runU R (0 + base) t &&& 63 = 1) :
    t ≠ [] ∧ ∀ c ∈ t, isDigitR R c = true := by
  have hR16 : R ≤ 16 := by omega
  rcases t with _ | ⟨c, t⟩
  · rcases hb with rfl | rfl
    · exact absurd h (by decide : ¬ (((0 : UInt64) + 0) &&& 63 = 1))
    · exact absurd h (by decide : ¬ (((0 : UInt64) + 64) &&& 63 = 1))
  · refine ⟨List.cons_ne_nil _ _, ?_⟩
    by_cases hc : isDigitR R c = true
    · rw [runU_cons, nstep_ureal (by decide) (by rcases hb with rfl | rfl <;> simp),
        urealStep_byte hR16] at h
      have h1 : ustepR 0 R c = 1 := by simp [ustepR, hc]
      rw [h1] at h
      simp only [show ((1 : UInt64) == 15) = false by decide, Bool.false_eq_true,
        ite_false] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact digits_of_one hR hb t h x hx
    · exfalso
      simp only [Bool.not_eq_true] at hc
      rw [runU_cons] at h
      exact never hR (bad_nondigit hR (k := 0) (by decide) hb hc) t h

/-- The final state of the automaton is that of an integer's digits exactly for an optional sign
and one or more digits. -/
theorem int_shape {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (body : List UInt8)
    (h : runU R 12 body &&& 63 = 1) :
    ∃ ds, (body = ds ∨ body = 43 :: ds ∨ body = 45 :: ds) ∧ ds ≠ [] ∧
      ∀ c ∈ ds, isDigitR R c = true := by
  rcases body with _ | ⟨c, t⟩
  · exact absurd h (by decide : ¬ ((12 : UInt64) &&& 63 = 1))
  · rw [runU_cons, nstep_12] at h
    by_cases hs : c = 43 ∨ c = 45
    · have h1 : (c.toUInt64 == 43 || c.toUInt64 == 45) = true := by
        rcases hs with rfl | rfl <;> decide
      simp only [h1, ite_true] at h
      rcases t with _ | ⟨d, t⟩
      · exact absurd h (by decide : ¬ ((77 : UInt64) &&& 63 = 1))
      · rw [runU_cons, nstep_77] at h
        by_cases hi : isI d = true
        · rw [(isI_facts d hi).2.2.2.2.2] at h
          simp only [beq_self_eq_true, ite_true] at h
          exact absurd h (never hR (by simp [Bad]) t)
        · simp only [Bool.not_eq_true] at hi
          have : (foldByte d.toUInt64 == 105) = false := by
            rw [foldByte_byte, beq105]; simpa [isI] using hi
          rw [this] at h
          simp only [Bool.false_eq_true, ite_false] at h
          rw [← runU_cons] at h
          obtain ⟨hne, hd⟩ := digits_of_zero hR (by simp) _ h
          refine ⟨d :: t, ?_, hne, hd⟩
          rcases hs with rfl | rfl <;> simp
    · have h1 : (c.toUInt64 == 43 || c.toUInt64 == 45) = false := by
        simp only [beq43, beq45]; simp only [not_or] at hs; simp [hs.1, hs.2]
      simp only [h1, Bool.false_eq_true, ite_false] at h
      rw [← runU_cons] at h
      obtain ⟨hne, hd⟩ := digits_of_zero hR (by simp) _ h
      exact ⟨c :: t, Or.inl rfl, hne, hd⟩

/-! ## The magnitude -/

/-- One byte of the machine's loop over a numeral: the automaton's state and the magnitude of an
integer's digits, which saturates above `2^60`. -/
def scanStep (r : UInt64) (st : UInt64 × UInt64) (c : UInt64) : UInt64 × UInt64 :=
  let q := numeralStep st.1 r c
  (q, if q &&& 63 == 1 then
      (if st.2 > Numeric.LIMIT / r then Numeric.LIMIT + Numeric.LIMIT else st.2 * r + digitValueB c)
    else st.2)

def scanU (R : Nat) (st : UInt64 × UInt64) (bs : List UInt8) : UInt64 × UInt64 :=
  bs.foldl (fun st c => scanStep (UInt64.ofNat R) st c.toUInt64) st

theorem scanU_fst {R : Nat} (bs : List UInt8) (q m : UInt64) :
    (scanU R (q, m) bs).1 = runU R q bs := by
  induction bs generalizing q m with
  | nil => rfl
  | cons c t ih => exact ih _ _

/-- The step of the magnitude on a digit. -/
def magStep (r m c : UInt64) : UInt64 :=
  if m > Numeric.LIMIT / r then Numeric.LIMIT + Numeric.LIMIT else m * r + digitValueB c

theorem one_and63 : ((1 : UInt64) + 0) &&& 63 = 1 ∧ ((1 : UInt64) + 64) &&& 63 = 1 := by decide

theorem scan_digits {R : Nat} (hR16 : R ≤ 16) {base : UInt64} (hb : base = 0 ∨ base = 64)
    (ds : List UInt8) (hd : ∀ c ∈ ds, isDigitR R c = true) (m : UInt64) :
    scanU R (1 + base, m) ds =
      (1 + base, ds.foldl (fun m c => magStep (UInt64.ofNat R) m c.toUInt64) m) := by
  induction ds generalizing m with
  | nil => rfl
  | cons c t ih =>
    have hc := hd c (List.mem_cons_self ..)
    have hstep : numeralStep (1 + base) (UInt64.ofNat R) c.toUInt64 = 1 + base := by
      rw [nstep_ureal (by decide) (by rcases hb with rfl | rfl <;> simp), urealStep_byte hR16]
      have h1 : ustepR 1 R c = 1 := by simp [ustepR, hc]
      rw [h1]
      simp
    have h63 : (1 + base) &&& 63 = 1 := by rcases hb with rfl | rfl <;> decide
    show scanU R (scanStep _ (1 + base, m) c.toUInt64) t = _
    simp only [scanStep, hstep, h63, beq_self_eq_true, ite_true]
    exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _

theorem digit_not_i : ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8, isDigitR R c = true →
    c ≠ 43 ∧ c ≠ 45 ∧ isI c = false := by
  decide +kernel

/-- The machine's loop on an optional sign and digits: the state of an integer's digits, and the
magnitude of the digits. -/
theorem scan_int {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (sgn : Option UInt8)
    (hs : sgn = none ∨ sgn = some 43 ∨ sgn = some 45) (d : UInt8) (ds : List UInt8)
    (hd : ∀ c ∈ d :: ds, isDigitR R c = true) :
    scanU R (12, 0) (sgn.toList ++ d :: ds) =
      (1 + (if sgn.isSome then 64 else 0),
        (d :: ds).foldl (fun m c => magStep (UInt64.ofNat R) m c.toUInt64) 0) := by
  have hR16 : R ≤ 16 := by omega
  have hd0 := hd d (List.mem_cons_self ..)
  obtain ⟨h43, h45, hi⟩ := digit_not_i R (radix_mem hR) d hd0
  have hsd : (d.toUInt64 == 43 || d.toUInt64 == 45) = false := by
    simp only [beq43, beq45]; simp [h43, h45]
  have h0 : ∀ base : UInt64, (base = 0 ∨ base = 64) →
      numeralStep (0 + base) (UInt64.ofNat R) d.toUInt64 = 1 + base := by
    intro base hb
    rw [nstep_ureal (by decide) (by rcases hb with rfl | rfl <;> simp), urealStep_byte hR16]
    have h1 : ustepR 0 R d = 1 := by simp [ustepR, hd0]
    rw [h1]
    simp
  have tail := scan_digits hR16 (base := if sgn.isSome then 64 else 0)
    (by cases sgn <;> simp) ds (fun x hx => hd x (List.mem_cons_of_mem _ hx))
  rcases hs with rfl | rfl | rfl
  · show scanU R (scanStep _ (12, 0) d.toUInt64) ds = _
    simp only [scanStep, nstep_12, hsd, Bool.false_eq_true, ite_false, h0 0 (by simp),
      (one_and63).1, beq_self_eq_true, ite_true]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at tail ⊢
    rw [tail]
    rfl
  all_goals
    have hi' : (foldByte d.toUInt64 == 105) = false := by
      rw [foldByte_byte, beq105]; simpa [isI] using hi
    have e2 : scanStep (UInt64.ofNat R) (77, 0) d.toUInt64 =
        (1 + 64, magStep (UInt64.ofNat R) 0 d.toUInt64) := by
      simp only [scanStep, nstep_77, hi', Bool.false_eq_true, ite_false, h0 64 (by simp),
        (one_and63).2, beq_self_eq_true, ite_true]
      rfl
    simp only [Option.isSome_some, ite_true] at tail ⊢
  · have e1 : scanStep (UInt64.ofNat R) (12, 0) (43 : UInt8).toUInt64 = (77, 0) := by
      simp only [scanStep, nstep_12,
        show ((43 : UInt8).toUInt64 == 43 || (43 : UInt8).toUInt64 == 45) = true by decide,
        ite_true, show ((77 : UInt64) &&& 63 == 1) = false by decide, Bool.false_eq_true,
        ite_false]
    show scanU R (scanStep _ (scanStep _ (12, 0) _) d.toUInt64) ds = _
    rw [e1, e2, tail]
    rfl
  · have e1 : scanStep (UInt64.ofNat R) (12, 0) (45 : UInt8).toUInt64 = (77, 0) := by
      simp only [scanStep, nstep_12,
        show ((45 : UInt8).toUInt64 == 43 || (45 : UInt8).toUInt64 == 45) = true by decide,
        ite_true, show ((77 : UInt64) &&& 63 == 1) = false by decide, Bool.false_eq_true,
        ite_false]
    show scanU R (scanStep _ (scanStep _ (12, 0) _) d.toUInt64) ds = _
    rw [e1, e2, tail]
    rfl


/-- The magnitude `m` of digits whose value is `V`: `V` itself, or a word above `2^60` when `V`
exceeds `2^60`. -/
def Sat (m : UInt64) (V : Nat) : Prop :=
  m.toNat ≤ 2 * 1152921504606846976 ∧
    (m.toNat = V ∨ (1152921504606846976 < m.toNat ∧ 1152921504606846976 < V))

theorem magStep_sat {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {m : UInt64} {V : Nat}
    (h : Sat m V) {d : UInt8} (hd : isDigitR R d = true) :
    Sat (magStep (UInt64.ofNat R) m d.toUInt64) (V * R + digitValue d) := by
  have hdv := digitValueB_byte d
  have hdR : digitValue d < R := by simpa [isDigitR] using hd
  have hrn : (UInt64.ofNat R).toNat = R := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hL : Numeric.LIMIT.toNat = 1152921504606846976 := rfl
  obtain ⟨hm, hv⟩ := h
  unfold magStep
  split
  · rename_i h1
    rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, hrn, hL] at h1
    refine ⟨by decide, Or.inr ⟨by decide, ?_⟩⟩
    rcases hR with rfl | rfl | rfl | rfl <;> omega
  · rename_i h1
    rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, hrn, hL] at h1
    have hmul : (m * UInt64.ofNat R).toNat = m.toNat * R := by
      rw [UInt64.toNat_mul, hrn]
      apply Nat.mod_eq_of_lt
      rcases hR with rfl | rfl | rfl | rfl <;> omega
    have hadd : (m * UInt64.ofNat R + digitValueB d.toUInt64).toNat = m.toNat * R + digitValue d := by
      rw [UInt64.toNat_add, hmul, hdv]
      apply Nat.mod_eq_of_lt
      rcases hR with rfl | rfl | rfl | rfl <;> omega
    simp only [Sat, hadd]
    rcases hR with rfl | rfl | rfl | rfl <;> omega

theorem magFold_sat {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) (ds : List UInt8)
    (hd : ∀ c ∈ ds, isDigitR R c = true) {m : UInt64} {V : Nat} (h : Sat m V) :
    Sat (ds.foldl (fun m c => magStep (UInt64.ofNat R) m c.toUInt64) m)
      (ds.foldl (fun a c => a * R + digitValue c) V) := by
  induction ds generalizing m V with
  | nil => exact h
  | cons c t ih =>
    exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (magStep_sat hR h (hd c (List.mem_cons_self ..)))

theorem foldl_value (R : Nat) : ∀ (l : List UInt8) (a : Nat),
    l.foldl (fun a c => a * R + digitValue c) a =
      a * R ^ l.length + l.foldl (fun a c => a * R + digitValue c) 0
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [foldl_value R l (a * R + digitValue x), foldl_value R l (digitValue x), Nat.pow_succ,
      Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm R]

theorem digitsValue_eq {R : Nat} : ∀ (ds : List UInt8), ds ≠ [] →
    (∀ c ∈ ds, isDigitR R c = true) →
    digitsValue R ds = some (ds.foldl (fun a c => a * R + digitValue c) 0)
  | [], h, _ => absurd rfl h
  | [c], _, hd => by
    have : digitValue c < R := by simpa [isDigitR] using hd c (List.mem_singleton_self _)
    simp [digitsValue, this]
  | c :: c' :: cs, _, hd => by
    have hc : digitValue c < R := by simpa [isDigitR] using hd c (List.mem_cons_self ..)
    rw [digitsValue]
    simp only [hc, ite_true]
    rw [digitsValue_eq (c' :: cs) (List.cons_ne_nil _ _)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp only [Option.map_some, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    rw [foldl_value R cs (digitValue c * R + digitValue c'), foldl_value R cs (digitValue c'),
      List.length_cons, Nat.pow_succ]
    generalize R ^ cs.length = P
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm R P]
    congr 1
    omega
    intro h; cases h


/-! ## The bytes of a numeral -/

theorem good_facts : ∀ k : Fin 12, ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8,
    (R = 10 ∨ k.val < 3 ∨ 8 < k.val) → ustepR (UInt64.ofNat k.val) R c ≠ 15 →
    isNumeralByte R c = true ∧ (ustepR (UInt64.ofNat k.val) R c).toNat ≤ 11 ∧
      (R = 10 ∨ (ustepR (UInt64.ofNat k.val) R c).toNat < 3 ∨
        8 < (ustepR (UInt64.ofNat k.val) R c).toNat) := by
  decide +kernel

theorem special_numeral : ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8,
    (c = 64 ∨ c = 43 ∨ c = 45 ∨ isI c = true) → isNumeralByte R c = true := by
  decide +kernel

/-- The states that the automaton reaches from the start of a numeral, in radix `R`: those after
a `.` or an exponent marker only in radix 10. -/
def Good (R : Nat) (q : UInt64) : Prop :=
  q = 12 ∨ q = 77 ∨ q = 28 ∨ q = 45 ∨ q = 48 ∨
    ∃ u base : UInt64, u.toNat ≤ 11 ∧ (base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64) ∧
      q = u + base ∧ (R = 10 ∨ u.toNat < 3 ∨ 8 < u.toNat)

theorem exit_special {base : UInt64} (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    (c : UInt8) (h : exitB base c.toUInt64 ≠ 255) : c = 64 ∨ c = 43 ∨ c = 45 ∨ isI c = true := by
  obtain ⟨e16, e32, e0, e64⟩ := exit_facts c
  rcases hb with rfl | rfl | rfl | rfl
  · rw [e0] at h
    by_cases h64 : c = 64
    · exact Or.inl h64
    · by_cases hs : c = 43 ∨ c = 45
      · rcases hs with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr (Or.inl hs))
      · simp only [not_or] at hs; simp [h64, hs.1, hs.2] at h
  · exact absurd e16 h
  · rw [e32] at h
    by_cases hi : isI c = true
    · exact Or.inr (Or.inr (Or.inr hi))
    · simp [hi] at h
  · rw [e64] at h
    by_cases h64 : c = 64
    · exact Or.inl h64
    · by_cases hs : c = 43 ∨ c = 45
      · rcases hs with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr (Or.inl hs))
      · by_cases hi : isI c = true
        · exact Or.inr (Or.inr (Or.inr hi))
        · simp only [not_or] at hs; simp [h64, hs.1, hs.2, hi] at h

theorem good_ureal {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {u base : UInt64}
    (hu : u.toNat ≤ 11) (hb : base = 0 ∨ base = 16 ∨ base = 32 ∨ base = 64)
    (hg : R = 10 ∨ u.toNat < 3 ∨ 8 < u.toNat) (c : UInt8)
    (h : numeralStep (u + base) (UInt64.ofNat R) c.toUInt64 ≠ 255) :
    isNumeralByte R c = true ∧ Good R (numeralStep (u + base) (UInt64.ofNat R) c.toUInt64) := by
  have hR16 : R ≤ 16 := by omega
  rw [nstep_ureal hu hb, urealStep_byte hR16] at h ⊢
  obtain ⟨k, rfl⟩ := small_fin hu
  by_cases h15 : ustepR (UInt64.ofNat k.val) R c = 15
  · rw [h15] at h ⊢
    simp only [beq_self_eq_true, ite_true] at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]
      refine ⟨special_numeral R (radix_mem hR) c (exit_special hb c h), ?_⟩
      rcases exitB_values base c.toUInt64 with e | e | e | e
      · rw [e]; simp [Good]
      · rw [e]; simp [Good]
      · rw [e]; simp [Good]
      · exact absurd e h
    · exact absurd rfl h
  · have hk : R = 10 ∨ k.val < 3 ∨ 8 < k.val := by
      have : k.val % 18446744073709551616 = k.val := Nat.mod_eq_of_lt (by omega)
      simpa [this] using hg
    obtain ⟨hn, h1, h2⟩ := good_facts k R (radix_mem hR) c hk h15
    have : (ustepR (UInt64.ofNat k.val) R c == 15) = false := by simpa using h15
    simp only [this, Bool.false_eq_true, ite_false]
    exact ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, base, h1, hb, rfl, h2⟩))))⟩

theorem good_step {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {q : UInt64} (hq : Good R q)
    (c : UInt8) (h : numeralStep q (UInt64.ofNat R) c.toUInt64 ≠ 255) :
    isNumeralByte R c = true ∧ Good R (numeralStep q (UInt64.ofNat R) c.toUInt64) := by
  have sign : (c.toUInt64 == 43 || c.toUInt64 == 45) = true → isNumeralByte R c = true := by
    intro hs
    simp only [beq43, beq45, Bool.or_eq_true, beq_iff_eq] at hs
    exact special_numeral R (radix_mem hR) c (by rcases hs with hs | hs <;> simp [hs])
  have isi : (foldByte c.toUInt64 == 105) = true → isNumeralByte R c = true := by
    intro hi
    rw [foldByte_byte, beq105] at hi
    exact special_numeral R (radix_mem hR) c (Or.inr (Or.inr (Or.inr (by simpa [isI] using hi))))
  rcases hq with rfl | rfl | rfl | rfl | rfl | ⟨u, base, hu, hb, rfl, hg⟩
  · rw [nstep_12] at h ⊢
    split
    · exact ⟨sign ‹_›, by simp [Good]⟩
    · rw [ite_eq_right ‹_›] at h
      exact good_ureal hR (by decide) (by simp) (by simp) c h
  · rw [nstep_77] at h ⊢
    split
    · exact ⟨isi ‹_›, by simp [Good]⟩
    · rw [ite_eq_right ‹_›] at h
      exact good_ureal hR (by decide) (by simp) (by simp) c h
  · rw [nstep_28] at h ⊢
    split
    · exact ⟨sign ‹_›, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 16, by decide, by simp, rfl,
        by simp⟩))))⟩
    · rw [ite_eq_right ‹_›] at h
      exact good_ureal hR (by decide) (by simp) (by simp) c h
  · rw [nstep_45] at h ⊢
    split
    · exact ⟨isi ‹_›, by simp [Good]⟩
    · rw [ite_eq_right ‹_›] at h
      exact good_ureal hR (by decide) (by simp) (by simp) c h
  · exact absurd (nstep_48 _ _) h
  · exact good_ureal hR hu hb hg c h

theorem numeral_bytes {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) :
    ∀ (bs : List UInt8) {q : UInt64}, Good R q → acc (runU R q bs) = true →
      ∀ c ∈ bs, isNumeralByte R c = true
  | [], _, _, _ => by simp
  | c :: t, q, hq, ha => by
    rw [runU_cons] at ha
    have hne : numeralStep q (UInt64.ofNat R) c.toUInt64 ≠ 255 := by
      intro h; rw [h, runU_255] at ha; exact absurd ha (by decide)
    obtain ⟨hc, hg⟩ := good_step hR hq c hne
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact numeral_bytes hR t hg ha x hx

theorem complex_numeral {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {body : List UInt8}
    (h : complex R body = true) : body.all (isNumeralByte R) = true := by
  rw [← accept hR] at h
  simpa using numeral_bytes hR body (by simp [Good]) h


/-! ## Prefixes -/

/-- One prefix of the reference's `numberPrefix`: the radix and the exactness after `#` and the
byte `c`, or `none` for a repeated or unknown prefix. -/
def rstep (r : Option Nat) (e : Option Bool) (c : UInt8) : Option (Option Nat × Option Bool) :=
  let k := fold c
  if k == 98 || k == 111 || k == 100 || k == 120 then
    if r.isSome then none
    else some (some (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10 else 16), e)
  else if k == 101 || k == 105 then
    if e.isSome then none else some (r, some (k == 101))
  else none

theorem numberPrefix_hash (r : Option Nat) (e : Option Bool) (c : UInt8) (rest : List UInt8) :
    numberPrefix r e (35 :: c :: rest) =
      (rstep r e c).bind fun p => numberPrefix p.1 p.2 rest := by
  rw [numberPrefix]
  simp only [rstep]
  by_cases h1 : (fold c == 98 || fold c == 111 || fold c == 100 || fold c == 120) = true
  · simp only [h1, ite_true]
    cases r <;> simp
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (fold c == 101 || fold c == 105) = true
    · simp only [h2, ite_true]
      cases e <;> simp
    · simp only [h2, Bool.false_eq_true, ite_false, Option.bind_none]

theorem numeralPrefix_hash (r : Option Nat) (e : Option Bool) (c : UInt8) (rest : List UInt8) :
    numeralPrefix r e (35 :: c :: rest) =
      (rstep r e c).bind fun p => numeralPrefix p.1 p.2 rest := by
  rw [numeralPrefix]
  simp only [rstep]
  by_cases h1 : (fold c == 98 || fold c == 111 || fold c == 100 || fold c == 120) = true
  · simp only [h1, ite_true]
    cases r <;> simp
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (fold c == 101 || fold c == 105) = true
    · simp only [h2, ite_true]
      cases e <;> simp
    · simp only [h2, Bool.false_eq_true, ite_false, Option.bind_none]

/-- Whether the bytes begin with `#` and one more byte. -/
def HashStart (bs : List UInt8) : Prop := ∃ c rest, bs = 35 :: c :: rest

theorem numberPrefix_other {bs : List UInt8} (h : ¬ HashStart bs) (r : Option Nat)
    (e : Option Bool) : numberPrefix r e bs = some (r, e, bs) := by
  unfold numberPrefix
  split
  · exact absurd ⟨_, _, rfl⟩ h
  · rfl

theorem numeralPrefix_other {bs : List UInt8} (h : ¬ HashStart bs) (r : Option Nat)
    (e : Option Bool) : numeralPrefix r e bs = some (r.getD 10, e, bs) := by
  unfold numeralPrefix
  split
  · exact absurd ⟨_, _, rfl⟩ h
  · rfl

theorem rstep_none_radix {e : Option Bool} {c : UInt8} {e' : Option Bool} {r' : Option Nat}
    (h : rstep none e c = some (r', e')) (R : Nat) :
    r' = none → rstep (some R) e c = some (some R, e') := by
  intro hr
  subst hr
  unfold rstep at h ⊢
  by_cases h1 : (fold c == 98 || fold c == 111 || fold c == 100 || fold c == 120) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
    by_cases h2 : (fold c == 101 || fold c == 105) = true
    · simp only [h2, ite_true] at h ⊢
      cases e <;> simp_all
    · simp [h2] at h

/-- `numberPrefix` and the reader's `numeralPrefix` find the same prefixes. -/
theorem numeralPrefix_of (n : Nat) : ∀ (bs : List UInt8), bs.length ≤ n →
    ∀ (r : Option Nat) (e : Option Bool) {r' : Option Nat} {e' : Option Bool} {body : List UInt8},
    numberPrefix r e bs = some (r', e', body) → numeralPrefix r e bs = some (r'.getD 10, e', body) := by
  induction n with
  | zero =>
    intro bs hl r e r' e' body h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [numberPrefix_other (by rintro ⟨_, _, h⟩; cases h)] at h
    rw [numeralPrefix_other (by rintro ⟨_, _, h⟩; cases h)]
    cases h; rfl
  | succ n ih =>
    intro bs hl r e r' e' body h
    by_cases hs : HashStart bs
    · obtain ⟨c, rest, rfl⟩ := hs
      rw [numberPrefix_hash] at h
      rw [numeralPrefix_hash]
      cases hr : rstep r e c with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.bind_some] at h ⊢
        exact ih rest (by simp at hl; omega) p.1 p.2 h
    · rw [numberPrefix_other hs] at h
      rw [numeralPrefix_other hs]
      cases h; rfl

theorem rstep_keeps_radix {R1 : Nat} {e : Option Bool} {c : UInt8} {p : Option Nat × Option Bool}
    (h : rstep (some R1) e c = some p) : p.1 = some R1 := by
  unfold rstep at h
  by_cases h1 : (fold c == 98 || fold c == 111 || fold c == 100 || fold c == 120) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ite_false] at h
    by_cases h2 : (fold c == 101 || fold c == 105) = true
    · simp only [h2, ite_true] at h
      cases e <;> simp at h
      rw [← h]
    · simp [h2] at h

/-- Once a radix prefix is found, `numberPrefix` keeps it. -/
theorem numberPrefix_some_radix (R1 : Nat) (m : Nat) : ∀ (bs : List UInt8), bs.length ≤ m →
    ∀ (e : Option Bool) {r'' : Option Nat} {e'' : Option Bool} {b : List UInt8},
    numberPrefix (some R1) e bs = some (r'', e'', b) → r'' = some R1 := by
  induction m with
  | zero =>
    intro bs hl e r'' e'' b h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [numberPrefix_other (by rintro ⟨_, _, h⟩; cases h)] at h
    cases h; rfl
  | succ m ihm =>
    intro bs hl e r'' e'' b h
    by_cases hs : HashStart bs
    · obtain ⟨c, rest, rfl⟩ := hs
      rw [numberPrefix_hash] at h
      cases hr : rstep (some R1) e c with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.bind_some] at h
        rw [rstep_keeps_radix hr] at h
        exact ihm rest (by simp at hl; omega) _ h
    · rw [numberPrefix_other hs] at h
      cases h; rfl

/-- After a prefix of the radix, a numeral that names no radix keeps the reader's radix `R`. -/
theorem numeralPrefix_radix (n : Nat) (R : Nat) : ∀ (bs : List UInt8), bs.length ≤ n →
    ∀ (e : Option Bool) {e' : Option Bool} {body : List UInt8},
    numberPrefix none e bs = some (none, e', body) →
      numeralPrefix (some R) e bs = some (R, e', body) := by
  induction n with
  | zero =>
    intro bs hl e e' body h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [numberPrefix_other (by rintro ⟨_, _, h⟩; cases h)] at h
    rw [numeralPrefix_other (by rintro ⟨_, _, h⟩; cases h)]
    cases h; rfl
  | succ n ih =>
    intro bs hl e e' body h
    by_cases hs : HashStart bs
    · obtain ⟨c, rest, rfl⟩ := hs
      rw [numberPrefix_hash] at h
      rw [numeralPrefix_hash]
      cases hr : rstep none e c with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.bind_some] at h
        obtain ⟨r1, e1⟩ := p
        cases r1 with
        | some R1 =>
          have := numberPrefix_some_radix R1 rest.length rest (Nat.le_refl _) e1 h
          cases this
        | none =>
          rw [rstep_none_radix hr R rfl]
          simp only [Option.bind_some]
          exact ih rest (by simp at hl; omega) e1 h
    · rw [numberPrefix_other hs] at h
      rw [numeralPrefix_other hs]
      cases h; rfl


theorem withRadix_prefix {r : Nat} (hr : r = 2 ∨ r = 8 ∨ r = 10 ∨ r = 16) {bs : List UInt8}
    {r' : Option Nat} {e : Option Bool} {body : List UInt8}
    (h : numberPrefix none none bs = some (r', e, body)) :
    numeralPrefix none none (withRadix r bs) = some (r'.getD r, e, body) := by
  have h1 := numeralPrefix_of bs.length bs (Nat.le_refl _) none none h
  cases r' with
  | some R' =>
    have : withRadix r bs = bs := by simp [withRadix, h]
    rw [this, h1]; rfl
  | none =>
    by_cases h10 : r = 10
    · subst h10
      have : withRadix 10 bs = bs := by simp [withRadix, h]
      rw [this, h1]
    · have hw : withRadix r bs =
          35 :: (if r == 2 then 98 else if r == 8 then 111 else 120) :: bs := by
        simp [withRadix, h, h10]
      rw [hw, numeralPrefix_hash]
      have hs : rstep none none (if r == 2 then 98 else if r == 8 then 111 else 120) =
          some (some r, none) := by
        rcases hr with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact absurd rfl h10
        · decide
      rw [hs]
      simp only [Option.bind_some, Option.getD_none]
      exact numeralPrefix_radix bs.length r bs (Nat.le_refl _) none h

/-! ## The machine's prefixes -/

/-- The radix that a prefix names, as the machine keeps it: 0 for none. -/
def encR : Option Nat → UInt64
  | none => 0
  | some R => UInt64.ofNat R

/-- The exactness that a prefix names, as the machine keeps it: 0 for none, 1 for `#e`, and 2 for
`#i`. -/
def encE : Option Bool → UInt64
  | none => 0
  | some true => 1
  | some false => 2

/-- The step of the machine's loop over the prefixes, after `#` and the byte whose folded value
is `k`. -/
def preStep (k : UInt64) (st : UInt64 × UInt64 × UInt64 × Bool) : UInt64 × UInt64 × UInt64 × Bool :=
  if k == 98 || k == 111 || k == 100 || k == 120 then
    if st.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
    else (st.1 + 2, (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10
      else 16), st.2.2.1, true)
  else if k == 101 || k == 105 then
    if st.2.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
    else (st.1 + 2, st.2.1, (if k == 101 then 1 else 2), true)
  else (st.1, st.2.1, st.2.2.1, false)

/-- The loop of the machine's `stringToNumber` over the prefixes of a string of `len` bytes whose
byte at position `i` is `byte i`: the position after the prefixes, the radix that they name or
0, the exactness (0 for none, 1 for `#e`, 2 for `#i`), and whether the prefixes are valid. -/
def prefixScan (byte : UInt64 → UInt64) (len : UInt64) : UInt64 × UInt64 × UInt64 × Bool :=
  LeanExe.repeatWhile 2 ((0 : UInt64), (0 : UInt64), (0 : UInt64), true)
    (fun st => st.2.2.2 && st.1 + 1 < len && byte st.1 == 35)
    fun st =>
      let k := foldByte (byte (st.1 + 1))
      if k == 98 || k == 111 || k == 100 || k == 120 then
        if st.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
        else (st.1 + 2, (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10
          else 16), st.2.2.1, true)
      else if k == 101 || k == 105 then
        if st.2.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
        else (st.1 + 2, st.2.1, (if k == 101 then 1 else 2), true)
      else (st.1, st.2.1, st.2.2.1, false)

def RS : List (Option Nat) := [none, some 2, some 8, some 10, some 16]
def ES : List (Option Bool) := [none, some true, some false]

theorem preStep_rstep : ∀ r ∈ RS, ∀ e ∈ ES, ∀ c : UInt8, ∀ p ∈ ([0, 2] : List UInt64),
    preStep (fold c).toUInt64 (p, encR r, encE e, true) =
      match rstep r e c with
      | some (r', e') => (p + 2, encR r', encE e', true)
      | none => (p, encR r, encE e, false) := by
  decide +kernel

theorem rstep_sets' : ∀ r ∈ RS, ∀ e ∈ ES, ∀ c : UInt8, (rstep r e c).all (fun p =>
    decide (p.1 ∈ RS ∧ p.2 ∈ ES ∧
      ((p.1 = r ∧ e = none ∧ p.2 ≠ none) ∨ (p.2 = e ∧ r = none ∧ p.1 ≠ none)))) = true := by
  decide +kernel

theorem rstep_sets {r : Option Nat} (hr : r ∈ RS) {e : Option Bool} (he : e ∈ ES) {c : UInt8}
    {r' : Option Nat} {e' : Option Bool} (h : rstep r e c = some (r', e')) :
    r' ∈ RS ∧ e' ∈ ES ∧ ((r' = r ∧ e = none ∧ e' ≠ none) ∨ (e' = e ∧ r = none ∧ r' ≠ none)) := by
  have := rstep_sets' r hr e he c
  rw [h] at this
  simpa using this

theorem rstep_both : ∀ r ∈ RS, ∀ e ∈ ES, ∀ c : UInt8, r ≠ none → e ≠ none → rstep r e c = none := by
  decide +kernel


/-- Byte `i` of a list of bytes, and 0 past its end. -/
def byteAt (bs : List UInt64) (i : UInt64) : UInt64 := bs.getD i.toNat 0

theorem hashStart_iff : ∀ (p : Nat) (bs : List UInt8),
    HashStart (bs.drop p) ↔ p + 1 < bs.length ∧ bs.getD p 0 = 35
  | 0, [] => by simp [HashStart]
  | 0, [a] => by simp [HashStart]
  | 0, a :: b :: r => by
    simp only [HashStart, List.drop_zero, List.length_cons, List.getD_cons_zero]
    constructor
    · rintro ⟨c, rest, h⟩; cases h; exact ⟨by omega, rfl⟩
    · rintro ⟨-, rfl⟩; exact ⟨_, _, rfl⟩
  | p + 1, [] => by simp [HashStart]
  | p + 1, a :: bs => by
    rw [List.drop_succ_cons, hashStart_iff p bs]
    simp

theorem getD_map_toUInt64 : ∀ (bs : List UInt8) (p : Nat),
    (bs.map UInt8.toUInt64).getD p 0 = (bs.getD p 0).toUInt64
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, p + 1 => getD_map_toUInt64 bs p

theorem cond_iff (bs : List UInt8) (hlen : bs.length < 2 ^ 64) (p : Nat) (hp : p ≤ 4) :
    (UInt64.ofNat p + 1 < UInt64.ofNat bs.length &&
      byteAt (bs.map UInt8.toUInt64) (UInt64.ofNat p) == 35) = true ↔ HashStart (bs.drop p) := by
  rw [hashStart_iff]
  have h1 : (UInt64.ofNat p + 1 < UInt64.ofNat bs.length) ↔ p + 1 < bs.length := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by
      unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2 : byteAt (bs.map UInt8.toUInt64) (UInt64.ofNat p) = (bs.getD p 0).toUInt64 := by
    unfold byteAt
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    exact getD_map_toUInt64 bs p
  rw [h2, beq35]
  simp [h1]

theorem prefixScan_eq (byte : UInt64 → UInt64) (len : UInt64) :
    prefixScan byte len =
      LeanExe.repeatWhile.go (fun st => st.2.2.2 && st.1 + 1 < len && byte st.1 == 35)
        (fun st => preStep (foldByte (byte (st.1 + 1))) st) 2 (0, 0, 0, true) := rfl

/-- The machine's loop over the prefixes against `numberPrefix`: it finds the same prefixes; or
the prefixes are invalid in both; or the reference finds a third prefix, which the machine leaves
to the automaton, whose first byte is `#`. -/
theorem prefixScan_spec (bs : List UInt8) (hlen : bs.length < 2 ^ 64) :
    (∃ r e body k, numberPrefix none none bs = some (r, e, body) ∧ r ∈ RS ∧ e ∈ ES ∧
      prefixScan (byteAt (bs.map UInt8.toUInt64)) (UInt64.ofNat bs.length) =
        (UInt64.ofNat k, encR r, encE e, true) ∧ k ≤ 4 ∧ bs.drop k = body) ∨
    (numberPrefix none none bs = none ∧
      (prefixScan (byteAt (bs.map UInt8.toUInt64)) (UInt64.ofNat bs.length)).2.2.2 = false) ∨
    (numberPrefix none none bs = none ∧
      ∃ R ∈ [2, 8, 10, 16], ∃ t, bs.drop 4 = 35 :: t ∧
        prefixScan (byteAt (bs.map UInt8.toUInt64)) (UInt64.ofNat bs.length) =
          (4, UInt64.ofNat R, (prefixScan (byteAt (bs.map UInt8.toUInt64))
            (UInt64.ofNat bs.length)).2.2.1, true)) := by
  rw [prefixScan_eq]
  generalize hB : byteAt (bs.map UInt8.toUInt64) = byte
  have c0 := cond_iff bs hlen 0 (by omega)
  have c2 := cond_iff bs hlen 2 (by omega)
  rw [hB] at c0 c2
  simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 2 = 2 from rfl,
    List.drop_zero] at c0 c2
  simp only [LeanExe.repeatWhile.go, Bool.true_and]
  by_cases hs : HashStart bs
  · rw [ite_eq_left (c0.mpr hs)]
    obtain ⟨c1, rest1, rfl⟩ := hs
    have hb1 : byte (0 + 1) = c1.toUInt64 := by
      rw [← hB]; rfl
    simp only [hb1, foldByte_byte]
    have e1 : preStep (fold c1).toUInt64 (0, 0, 0, true) = match rstep none none c1 with
        | some (r', e') => (2, encR r', encE e', true)
        | none => (0, 0, 0, false) :=
      preStep_rstep none (by simp [RS]) none (by simp [ES]) c1 0 (by simp)
    rw [e1, numberPrefix_hash]
    cases hr1 : rstep none none c1 with
    | none =>
      right; left
      simp
    | some p1 =>
      obtain ⟨r1, e1'⟩ := p1
      obtain ⟨hr1s, he1s, hcase1⟩ := rstep_sets (by simp [RS]) (by simp [ES]) hr1
      simp only [Option.bind_some, Bool.true_and]
      by_cases hs1 : HashStart rest1
      · have hc2 : HashStart (List.drop 2 (35 :: c1 :: rest1)) := by simpa using hs1
        rw [ite_eq_left (c2.mpr hc2)]
        obtain ⟨c2', rest2, rfl⟩ := hs1
        have hb2 : byte (2 + 1) = c2'.toUInt64 := by
          rw [← hB]; rfl
        simp only [hb2, foldByte_byte]
        have e2 : preStep (fold c2').toUInt64 (2, encR r1, encE e1', true) =
            match rstep r1 e1' c2' with
            | some (r', e') => (4, encR r', encE e', true)
            | none => (2, encR r1, encE e1', false) :=
          preStep_rstep r1 hr1s e1' he1s c2' 2 (by simp)
        rw [e2, numberPrefix_hash]
        cases hr2 : rstep r1 e1' c2' with
        | none =>
          right; left
          simp
        | some p2 =>
          obtain ⟨r2, e2'⟩ := p2
          obtain ⟨hr2s, he2s, hcase2⟩ := rstep_sets hr1s he1s hr2
          have hboth : r2 ≠ none ∧ e2' ≠ none := by
            rcases hcase1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
              rcases hcase2 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;> simp_all
          simp only [Option.bind_some]
          by_cases hs2 : HashStart rest2
          · obtain ⟨c3, rest3, rfl⟩ := hs2
            right; right
            rw [numberPrefix_hash, rstep_both r2 hr2s e2' he2s c3 hboth.1 hboth.2]
            refine ⟨rfl, ?_⟩
            obtain ⟨R2, rfl⟩ := Option.ne_none_iff_exists'.mp hboth.1
            refine ⟨R2, ?_, _, rfl, rfl⟩
            simp [RS] at hr2s; simp; omega
          · left
            exact ⟨r2, e2', rest2, 4, numberPrefix_other hs2 _ _, hr2s, he2s, rfl, by omega, rfl⟩
      · have hc2 : ¬ HashStart (List.drop 2 (35 :: c1 :: rest1)) := by simpa using hs1
        rw [ite_eq_right (fun h => hc2 (c2.mp h))]
        left
        exact ⟨r1, e1', rest1, 2, numberPrefix_other hs1 _ _, hr1s, he1s, rfl, by omega, rfl⟩
  · rw [ite_eq_right (fun h => hs (c0.mp h))]
    left
    exact ⟨none, none, bs, 0, numberPrefix_other hs _ _, by simp [RS], by simp [ES], rfl,
      by omega, rfl⟩


/-! ## `string->number` -/

/-- The final tests of the machine's `stringToNumber`: the status and the word of its outcome,
`(0, FALSE)` for `#f`, `(0, w)` for the fixnum `w`, and the status of a restriction with 0. -/
def numeralOutcome (valid : Bool) (ex q mag : UInt64) (neg : Bool) : UInt64 × UInt64 :=
  let accepts := q == 48 || (((q >>> 4) &&& 3) ≤ 1 && urealEnds (q &&& 15))
  if !valid || !accepts then (0, FALSE)
  else if q &&& 63 == 1 && ex != 2 then
    if neg then
      if mag ≤ Numeric.LIMIT then (0, mkFix (0 - mag.toInt64)) else (S_RESTRICTION + M_RANGE, 0)
    else if mag < Numeric.LIMIT then (0, mkFix mag.toInt64) else (S_RESTRICTION + M_RANGE, 0)
  else (S_RESTRICTION + M_NUMBER, 0)

/-- The machine's `string->number` of a string whose bytes are `bs`, with the radix `r0`: the
prefix loop, the loop of the automaton and the magnitude over the bytes after the prefixes, and
the final tests. -/
def stringToNumberBytes (bs : List UInt64) (r0 : UInt64) : UInt64 × UInt64 :=
  let len := UInt64.ofNat bs.length
  let pre := prefixScan (byteAt bs) len
  let r := if pre.2.1 == 0 then r0 else pre.2.1
  let st := (bs.drop pre.1.toNat).foldl (scanStep r) (12, 0)
  numeralOutcome pre.2.2.2 pre.2.2.1 st.1 st.2 (pre.1 < len && byteAt bs pre.1 == 45)

/-- The outcome of the machine's `string->number` represents the reference's: `#f`, the fixnum
word of an integer in the profile's range with the store unchanged, or a restriction. -/
inductive NumeralRel (s : Demos.Scheme.Semantics.State) :
    UInt64 × UInt64 → Except Demos.Scheme.Semantics.Fault
      (Demos.Scheme.Semantics.Val × Demos.Scheme.Semantics.State) → Prop
  | false : NumeralRel s (0, FALSE) (.ok (.bool false, s))
  | int {n : Int} : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n →
      n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax →
      NumeralRel s (0, mkFix (Int64.ofInt n)) (.ok (.int n, s))
  | range : NumeralRel s (S_RESTRICTION + M_RANGE, 0)
      (.error (.restriction Demos.Scheme.Semantics.Numeric.Restriction.range))
  | number : NumeralRel s (S_RESTRICTION + M_NUMBER, 0)
      (.error (.restriction Demos.Scheme.Semantics.Numeric.Restriction.number))

theorem outcome_reject {valid : Bool} {ex q mag : UInt64} {neg : Bool} (h : acc q = false) :
    numeralOutcome valid ex q mag neg = (0, FALSE) := by
  unfold numeralOutcome
  simp only [acc] at h
  simp [h]

theorem outcome_invalid {ex q mag : UInt64} {neg : Bool} :
    numeralOutcome false ex q mag neg = (0, FALSE) := by
  simp [numeralOutcome]

theorem outcome_number {ex q mag : UInt64} {neg : Bool} (ha : acc q = true)
    (h : q &&& 63 ≠ 1 ∨ ex = 2) :
    numeralOutcome true ex q mag neg = (S_RESTRICTION + M_NUMBER, 0) := by
  unfold numeralOutcome
  simp only [acc] at ha
  simp only [ha, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [ite_eq_right]
  rcases h with h | h <;> simp [h]

theorem outcome_int {ex mag : UInt64} {neg : Bool} {V : Nat} (hs : Sat mag V) {base : UInt64}
    (hb : base = 0 ∨ base = 64) (hex : ex ≠ 2) :
    numeralOutcome true ex (1 + base) mag neg =
      if neg then
        (if V ≤ 1152921504606846976 then (0, mkFix (Int64.ofInt (-(V : Int))))
          else (S_RESTRICTION + M_RANGE, 0))
      else
        (if V < 1152921504606846976 then (0, mkFix (Int64.ofInt (V : Int)))
          else (S_RESTRICTION + M_RANGE, 0)) := by
  have ha : acc (1 + base) = true := by rcases hb with rfl | rfl <;> decide
  have h63 : ((1 + base) &&& 63 == 1) = true := by rcases hb with rfl | rfl <;> decide
  unfold numeralOutcome
  simp only [acc] at ha
  simp only [ha, h63, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, Bool.true_and,
    bne_iff_ne, ne_eq, hex, not_false_eq_true, ite_true]
  obtain ⟨hm, hv⟩ := hs
  have hL : Numeric.LIMIT.toNat = 1152921504606846976 := rfl
  have hle : mag ≤ Numeric.LIMIT ↔ V ≤ 1152921504606846976 := by
    rw [UInt64.le_iff_toNat_le, hL]; omega
  have hlt : mag < Numeric.LIMIT ↔ V < 1152921504606846976 := by
    rw [UInt64.lt_iff_toNat_lt, hL]; omega
  have hword : ∀ (h : V ≤ 1152921504606846976), mag = UInt64.ofNat V := by
    intro h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    omega
  cases neg
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : V < 1152921504606846976
    · rw [ite_eq_left (hlt.mpr h), ite_eq_left h, hword (by omega), UInt64.toInt64_ofNat',
        Int64.ofInt_eq_ofNat]
    · rw [ite_eq_right (fun h' => h (hlt.mp h')), ite_eq_right h]
  · simp only [ite_true]
    by_cases h : V ≤ 1152921504606846976
    · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hword h, UInt64.toInt64_ofNat', Int64.zero_sub,
        Int64.ofInt_neg, Int64.ofInt_eq_ofNat]
    · rw [ite_eq_right (fun h' => h (hle.mp h')), ite_eq_right h]


theorem digitsValue_digits {R : Nat} : ∀ {ds : List UInt8} {v : Nat}, digitsValue R ds = some v →
    ds ≠ [] ∧ ∀ c ∈ ds, isDigitR R c = true
  | [], _, h => by simp [digitsValue] at h
  | [c], _, h => by
    simp only [digitsValue] at h
    split at h
    · refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
      simp at hx; subst hx; simpa [isDigitR]
    · cases h
  | c :: c' :: cs, v, h => by
    rw [digitsValue] at h
    · split at h
      · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨-, hd⟩ := digitsValue_digits hw
        refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa [isDigitR]
        · exact hd x hx
      · cases h
    · intro h; cases h

/-- The value of the digits `ds` in radix `R`. -/
def val (R : Nat) (ds : List UInt8) : Nat := ds.foldl (fun a c => a * R + digitValue c) 0

theorem signedValue_some {R : Nat} {body : List UInt8} {n : Int}
    (h : signedValue R body = some n) :
    ∃ (sgn : Option UInt8) (ds : List UInt8), body = sgn.toList ++ ds ∧
      (sgn = none ∨ sgn = some 43 ∨ sgn = some 45) ∧ ds ≠ [] ∧
      (∀ c ∈ ds, isDigitR R c = true) ∧
      n = (if sgn = some 45 then -(val R ds : Int) else (val R ds : Int)) := by
  have fin : ∀ ds : List UInt8, ∀ v, digitsValue R ds = some v →
      ds ≠ [] ∧ (∀ c ∈ ds, isDigitR R c = true) ∧ v = val R ds := by
    intro ds v hv
    obtain ⟨hne, hd⟩ := digitsValue_digits hv
    rw [digitsValue_eq ds hne hd] at hv
    exact ⟨hne, hd, (Option.some.inj hv).symm⟩
  unfold signedValue at h
  split at h
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hne, hd, rfl⟩ := fin _ _ hv
    exact ⟨some 43, _, rfl, by simp, hne, hd, by simp⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hne, hd, rfl⟩ := fin _ _ hv
    exact ⟨some 45, _, rfl, by simp, hne, hd, by simp⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hne, hd, rfl⟩ := fin _ _ hv
    exact ⟨none, _, rfl, by simp, hne, hd, by simp⟩

theorem signedValue_of_shape {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16)
    {body ds : List UInt8} (hb : body = ds ∨ body = 43 :: ds ∨ body = 45 :: ds) (hne : ds ≠ [])
    (hd : ∀ c ∈ ds, isDigitR R c = true) : signedValue R body ≠ none := by
  have hv := digitsValue_eq ds hne hd
  rcases hb with rfl | rfl | rfl
  · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨h43, h45, -⟩ := digit_not_i R (radix_mem hR) c (hd c (List.mem_cons_self ..))
    unfold signedValue
    split
    · rename_i h; cases h; exact absurd rfl h43
    · rename_i h; cases h; exact absurd rfl h45
    · simp [hv]
  · simp [signedValue, hv]
  · simp [signedValue, hv]

theorem complex_nil {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) : complex R [] = false := by
  rw [← accept hR]; show acc 12 = false; decide

/-- The machine's `string->number` on the bytes of a string, for a radix of 2, 8, 10, or 16,
against `Strings.stringToNumber` of the reference. -/
theorem stringToNumber_bytes {r : Nat} (hr : r = 2 ∨ r = 8 ∨ r = 10 ∨ r = 16) (bs : List UInt8)
    (hlen : bs.length < 2 ^ 64) (s : Demos.Scheme.Semantics.State) :
    NumeralRel s (stringToNumberBytes (bs.map UInt8.toUInt64) (UInt64.ofNat r))
      (Demos.Scheme.Semantics.Strings.stringToNumber Demos.Scheme.Semantics.Numeric.fixnum r bs s) := by
  unfold stringToNumberBytes Demos.Scheme.Semantics.Strings.stringToNumber isNumeral
  simp only [List.length_map]
  rcases prefixScan_spec bs hlen with ⟨r', e, body, k, hp, hr's, hes, hpre, hk, hdrop⟩ |
    ⟨hp, hv⟩ | ⟨hp, R2, hR2, t, hdrop, hpre⟩
  · rw [hpre, hp]
    simp only
    have hR : r'.getD r = 2 ∨ r'.getD r = 8 ∨ r'.getD r = 10 ∨ r'.getD r = 16 := by
      simp [RS] at hr's
      rcases hr's with rfl | rfl | rfl | rfl | rfl <;> simp [hr]
    have hrad : (if encR r' == 0 then UInt64.ofNat r else encR r') = UInt64.ofNat (r'.getD r) := by
      simp [RS] at hr's
      rcases hr's with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hrad]
    have hwr := withRadix_prefix hr hp
    simp only [readNumeral, hwr]
    obtain ⟨R, hRR⟩ : ∃ R, r'.getD r = R := ⟨_, rfl⟩
    rw [hRR] at hR
    simp only [hRR]
    have hkn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    rw [hkn, ← List.map_drop, hdrop, List.foldl_map]
    have hscan : List.foldl (fun x y => scanStep (UInt64.ofNat R) x y.toUInt64) (12, 0) body =
        scanU R (12, 0) body := rfl
    rw [hscan]
    have hneg : (decide (UInt64.ofNat k < UInt64.ofNat bs.length) &&
        byteAt (bs.map UInt8.toUInt64) (UInt64.ofNat k) == 45) = (body.head? == some 45) := by
      have hlt : (UInt64.ofNat k < UInt64.ofNat bs.length) ↔ k < bs.length := by
        rw [UInt64.lt_iff_toNat_lt, hkn, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      have hb : byteAt (bs.map UInt8.toUInt64) (UInt64.ofNat k) = (bs.getD k 0).toUInt64 := by
        unfold byteAt; rw [hkn]; exact getD_map_toUInt64 bs k
      rw [hb, beq45, ← hdrop]
      by_cases hk' : k < bs.length
      · rw [List.head?_drop, List.getElem?_eq_getElem hk', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk']
        simp [hlt, hk']
      · rw [List.drop_eq_nil_of_le (by omega)]
        simp [hlt, hk']
    rw [hneg]
    have hfst : (scanU R (12, 0) body).1 = runU R 12 body := scanU_fst body 12 0
    by_cases hc : complex R body = true
    · rw [ite_eq_left hc]
      have hne : body ≠ [] := by rintro rfl; rw [complex_nil hR] at hc; cases hc
      have hbe : body.isEmpty = false := by
        cases body with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      have ha : acc (scanU R (12, 0) body).1 = true := by rw [hfst, accept hR]; exact hc
      simp only [hbe, Bool.false_eq_true, ite_false]
      cases hsv : signedValue R body with
      | some n =>
        obtain ⟨sgn, ds, rfl, hsgn, hdne, hdd, rfl⟩ := signedValue_some hsv
        obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hdne
        rw [scan_int hR sgn hsgn d ds' hdd] at ha ⊢
        have hsat := magFold_sat hR (d :: ds') hdd (m := 0) (V := 0) ⟨by decide, Or.inl rfl⟩
        have hb : (if sgn.isSome = true then (64 : UInt64) else 0) = 0 ∨
            (if sgn.isSome = true then (64 : UInt64) else 0) = 64 := by
          cases sgn <;> simp
        by_cases he : e = some false
        · subst he
          rw [outcome_number (ex := encE (some false)) ha (Or.inr rfl)]
          simp
          exact NumeralRel.number
        · have hex : encE e ≠ 2 := by
            simp [ES] at hes
            rcases hes with rfl | rfl | rfl <;> simp_all [encE]
          have hev : (e == some false) = false := by simpa using he
          rw [outcome_int hsat hb hex]
          have hd45 := (digit_not_i R (radix_mem hR) d (hdd d (List.mem_cons_self ..))).2.1
          have hval : (d :: ds').foldl (fun a c => a * R + digitValue c) 0 = val R (d :: ds') := rfl
          rw [hval]
          generalize val R (d :: ds') = V
          have hneg : ((sgn.toList ++ d :: ds').head? == some 45) = (sgn == some 45) := by
            rcases hsgn with rfl | rfl | rfl <;> simp [hd45]
          rw [hneg]
          simp only [hev, Bool.false_eq_true, ite_false]
          have hpos : V < 1152921504606846976 → Demos.Scheme.Semantics.Numeric.fixnumMin ≤ (V : Int) ∧
              (V : Int) ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
            intro h
            simp only [Demos.Scheme.Semantics.Numeric.fixnumMin,
              Demos.Scheme.Semantics.Numeric.fixnumMax]; omega
          have hnegb : V ≤ 1152921504606846976 → Demos.Scheme.Semantics.Numeric.fixnumMin ≤ -(V : Int) ∧
              -(V : Int) ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
            intro h
            simp only [Demos.Scheme.Semantics.Numeric.fixnumMin,
              Demos.Scheme.Semantics.Numeric.fixnumMax]; omega
          by_cases h45 : sgn = some 45
          · subst h45
            simp only [beq_self_eq_true, ite_true]
            by_cases hV : V ≤ 1152921504606846976
            · have hrep : Demos.Scheme.Semantics.Numeric.fixnum.representable (-(V : Int)) = true := by
                simpa [Demos.Scheme.Semantics.Numeric.fixnum] using hnegb hV
              simp only [hV, hrep, ite_true]
              exact NumeralRel.int (hnegb hV).1 (hnegb hV).2
            · have hrep : Demos.Scheme.Semantics.Numeric.fixnum.representable (-(V : Int)) = false := by
                show decide (_ ∧ _) = false
                rw [decide_eq_false_iff_not]
                simp only [Demos.Scheme.Semantics.Numeric.fixnumMin,
                  Demos.Scheme.Semantics.Numeric.fixnumMax]
                omega
              simp only [hV, hrep, ite_false, Bool.false_eq_true]
              exact NumeralRel.range
          · have h45' : (sgn == some 45) = false := by simpa using h45
            simp only [h45', h45, Bool.false_eq_true, ite_false]
            by_cases hV : V < 1152921504606846976
            · have hrep : Demos.Scheme.Semantics.Numeric.fixnum.representable (V : Int) = true := by
                simpa [Demos.Scheme.Semantics.Numeric.fixnum] using hpos hV
              simp only [hV, hrep, ite_true]
              exact NumeralRel.int (hpos hV).1 (hpos hV).2
            · have hrep : Demos.Scheme.Semantics.Numeric.fixnum.representable (V : Int) = false := by
                show decide (_ ∧ _) = false
                rw [decide_eq_false_iff_not]
                simp only [Demos.Scheme.Semantics.Numeric.fixnumMin,
                  Demos.Scheme.Semantics.Numeric.fixnumMax]
                omega
              simp only [hV, hrep, ite_false, Bool.false_eq_true]
              exact NumeralRel.range
      | none =>
        have h63 : (scanU R (12, 0) body).1 &&& 63 ≠ 1 := by
          rw [hfst]
          intro h
          obtain ⟨ds, hb, hdne, hdd⟩ := int_shape hR body h
          exact signedValue_of_shape hR hb hdne hdd hsv
        rw [outcome_number ha (Or.inl h63), ite_eq_left (complex_numeral hR hc)]
        exact NumeralRel.number
    · rw [ite_eq_right hc, outcome_reject]
      · exact NumeralRel.false
      · rw [hfst, accept hR]; simpa using hc
  · rw [hp]
    simp only [Bool.false_eq_true, ite_false]
    rw [hv, outcome_invalid]
    exact NumeralRel.false
  · rw [hp]
    simp only [Bool.false_eq_true, ite_false]
    rw [hpre]
    simp only
    have hrad : (if UInt64.ofNat R2 == 0 then UInt64.ofNat r else UInt64.ofNat R2) =
        UInt64.ofNat R2 := by
      simp at hR2; rcases hR2 with rfl | rfl | rfl | rfl <;> rfl
    rw [hrad, show (4 : UInt64).toNat = 4 from rfl, ← List.map_drop, hdrop, List.foldl_map]
    rw [outcome_reject]
    · exact NumeralRel.false
    · have hR2' : R2 = 2 ∨ R2 = 8 ∨ R2 = 10 ∨ R2 = 16 := by simpa using hR2
      have h1 : (List.foldl (fun x y => scanStep (UInt64.ofNat R2) x y.toUInt64) (12, 0)
          (35 :: t)).1 = runU R2 12 (35 :: t) := scanU_fst (35 :: t) 12 0
      rw [h1, runU_cons, nstep_12]
      simp only [show ((35 : UInt8).toUInt64 == 43 || (35 : UInt8).toUInt64 == 45) = false by decide,
        Bool.false_eq_true, ite_false]
      rw [nstep_ureal (by decide) (by simp), urealStep_byte (by omega)]
      have h15 : ustepR 0 R2 35 = 15 := by
        simp [ustepR, (notDigit_special (R := R2) (by omega)).1]
      rw [h15, show urealEnds 0 = false by decide]
      simp [runU_255, acc]

/-! ## `number->string` -/

/-- The number of digits of `N` in radix `R`. -/
def ndigits (R N : Nat) : Nat := if N < R ∨ R < 2 then 1 else ndigits R (N / R) + 1
termination_by N
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem ndigits_lt {R N : Nat} (h : N < R) : ndigits R N = 1 := by
  rw [ndigits]; simp [h]

theorem ndigits_ge {R N : Nat} (hR : 2 ≤ R) (h : R ≤ N) : ndigits R N = ndigits R (N / R) + 1 := by
  rw [ndigits]; simp only [show ¬(N < R ∨ R < 2) by omega, ite_false]

theorem ndigits_pos (R N : Nat) : 1 ≤ ndigits R N := by
  rw [ndigits]; split <;> omega

theorem ndigits_le {R : Nat} (hR : 2 ≤ R) : ∀ (k N : Nat), N < R ^ k → 1 ≤ k → ndigits R N ≤ k := by
  intro k
  induction k with
  | zero => intro N _ h; omega
  | succ k ih =>
    intro N hN _
    by_cases h : N < R
    · rw [ndigits_lt h]; omega
    · rw [ndigits_ge hR (by omega)]
      have : N / R < R ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← Nat.pow_succ]
      have hk : 1 ≤ k := by
        rcases k with _ | k
        · simp at this; omega
        · omega
      have := ih (N / R) this hk
      omega

theorem pow_ndigits_le {R : Nat} (hR : 2 ≤ R) : ∀ N, R ^ (ndigits R N - 1) ≤ max N 1 := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    by_cases h : N < R
    · rw [ndigits_lt h]; simp only [Nat.sub_self, Nat.pow_zero]; exact Nat.le_max_right N 1
    · rw [ndigits_ge hR (by omega), Nat.add_sub_cancel]
      have h1 := ih (N / R) (Nat.div_lt_self (by omega) (by omega))
      have hd : 1 ≤ N / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      rw [Nat.max_eq_left hd] at h1
      have h2 : ndigits R (N / R) = (ndigits R (N / R) - 1) + 1 := by
        have := ndigits_pos R (N / R); omega
      rw [h2, Nat.pow_succ]
      have := Nat.div_mul_le_self N R
      have := Nat.mul_le_mul_right R h1
      omega

/-- The digits of `N` in radix `R`, most significant first. -/
def digitsOf (R N : Nat) : List UInt8 :=
  (List.range (ndigits R N)).map fun i => digitByte ((N / R ^ (ndigits R N - 1 - i)) % R)

theorem radixDigits_eq {R : Nat} (hR : 2 ≤ R) : ∀ (fuel N : Nat) (acc : List UInt8),
    ndigits R N ≤ fuel → radixDigits R fuel N acc = digitsOf R N ++ acc := by
  intro fuel
  induction fuel with
  | zero => intro N acc h; have := ndigits_pos R N; omega
  | succ f ih =>
    intro N acc h
    rw [radixDigits]
    by_cases hN : N < R
    · rw [ite_eq_left hN]
      simp [digitsOf, ndigits_lt hN, Nat.mod_eq_of_lt hN]
    · rw [ite_eq_right hN]
      have hD := ndigits_ge hR (show R ≤ N by omega)
      rw [ih (N / R) _ (by omega)]
      have : digitsOf R N = digitsOf R (N / R) ++ [digitByte (N % R)] := by
        unfold digitsOf
        rw [hD, List.range_succ, List.map_append]
        congr 1
        · apply List.map_congr_left
          intro i hi
          rw [List.mem_range] at hi
          congr 2
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
          congr 2
          omega
        · simp
      rw [this, List.append_assoc]
      rfl

theorem ndigits_le_self {R : Nat} (hR : 2 ≤ R) (N : Nat) : ndigits R N ≤ N + 1 := by
  apply ndigits_le hR (N + 1) N _ (by omega)
  calc N < 2 ^ N := Nat.lt_two_pow_self
    _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ R ^ (N + 1) := Nat.pow_le_pow_left hR _


/-- The magnitude of the fixnum `n` as the machine's `numberToString` computes it. -/
def numMag (n : Int64) : UInt64 := if decide (n < 0) then (0 - n).toUInt64 else n.toUInt64

/-- The number of digits that the machine's `numberToString` counts for the magnitude `mag` in
radix `r`. -/
def digitCount (mag r : UInt64) : UInt64 :=
  (LeanExe.repeatWhile 64 ((1 : UInt64), mag / r) (fun s => s.2 != 0)
    fun s => (s.1 + 1, s.2 / r)).1

/-- The power of the radix `r` of the first of `nd` digits. -/
def topPower (nd r : UInt64) : UInt64 := LeanExe.loop (nd - 1) (1 : UInt64) fun _ q => q * r

/-- The byte of the digit `d`. -/
def digitChar (d : UInt64) : UInt64 := if d < 10 then 48 + d else 87 + d

/-- The number of bytes of the string that the machine's `numberToString` makes. -/
def numberLength (n : Int64) (r : UInt64) : UInt64 :=
  digitCount (numMag n) r + (if decide (n < 0) then 1 else 0)

/-- The power `p` after `i` divisions by `r`. -/
def divPow (r p : UInt64) : Nat → UInt64
  | 0 => p
  | i + 1 => divPow r p i / r

/-- The bytes that the machine's `numberToString` writes for the fixnum `n` in radix `r`: a minus
sign when `n` is negative, and then, for the `i`-th iteration of its loop, the digit of the
magnitude at the power `divPow r pow i` of the radix, where `pow` is the power of the first
digit. -/
def numberBytes (n : Int64) (r : UInt64) : List UInt64 :=
  let mag := numMag n
  let pow := topPower (digitCount mag r) r
  (if decide (n < 0) then [45] else []) ++
    (List.range (digitCount mag r).toNat).map fun i => digitChar ((mag / divPow r pow i) % r)

theorem ofNat_div {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a / UInt64.ofNat b = UInt64.ofNat (a / b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem ofNat_mod {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a % UInt64.ofNat b = UInt64.ofNat (a % b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem count_go {R : Nat} (hR : 2 ≤ R) (hR64 : R < 2 ^ 64) : ∀ (f a M : Nat),
    ndigits R M ≤ f + 1 → a + ndigits R M < 2 ^ 64 → M < 2 ^ 64 →
    (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => s.2 != 0)
      (fun s => (s.1 + 1, s.2 / UInt64.ofNat R)) f
      (UInt64.ofNat a, UInt64.ofNat M / UInt64.ofNat R)).1 = UInt64.ofNat (a + ndigits R M - 1) := by
  intro f
  induction f with
  | zero =>
    intro a M h1 h2 h3
    have := ndigits_pos R M
    simp only [LeanExe.repeatWhile.go]
    congr 1; omega
  | succ f ih =>
    intro a M h1 h2 h3
    rw [LeanExe.repeatWhile.go, ofNat_div h3 hR64]
    by_cases hM : M < R
    · have h0 : M / R = 0 := Nat.div_eq_of_lt hM
      rw [h0, ndigits_lt hM]
      simp
    · have hD := ndigits_ge hR (show R ≤ M by omega)
      have hne : M / R ≠ 0 := by
        have := (Nat.le_div_iff_mul_le (show 0 < R by omega)).mpr (show 1 * R ≤ M by omega)
        omega
      have hc : (UInt64.ofNat (M / R) != 0) = true := by
        rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt'
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h3)]
        simpa using hne
      rw [ite_eq_left hc]
      have hstep : (UInt64.ofNat a + 1, UInt64.ofNat (M / R) / UInt64.ofNat R) =
          (UInt64.ofNat (a + 1), UInt64.ofNat (M / R) / UInt64.ofNat R) := by
        rw [UInt64.ofNat_add]; rfl
      show (LeanExe.repeatWhile.go _ _ f (UInt64.ofNat a + 1, UInt64.ofNat (M / R) / UInt64.ofNat R)).1 = _
      rw [hstep, ih (a + 1) (M / R) (by omega) (by omega)
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h3)]
      congr 1; omega

theorem digitCount_eq {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {N : Nat}
    (hN : N ≤ 1152921504606846976) :
    digitCount (UInt64.ofNat N) (UInt64.ofNat R) = UInt64.ofNat (ndigits R N) := by
  have hR2 : 2 ≤ R := by omega
  have hle : ndigits R N ≤ 61 := ndigits_le hR2 61 N (by
    calc N < 2 ^ 61 := by omega
      _ ≤ R ^ 61 := Nat.pow_le_pow_left hR2 _) (by omega)
  unfold digitCount LeanExe.repeatWhile
  rw [show (64 : UInt64).toNat = 64 from rfl]
  have h := count_go hR2 (by omega) 64 1 N (by omega) (by omega) (by omega)
  rw [show 1 + ndigits R N - 1 = ndigits R N by omega] at h
  exact h

theorem fold_mul {R : Nat} (hR : 1 ≤ R) (hR64 : R < 2 ^ 64) : ∀ k : Nat, R ^ k < 2 ^ 64 →
    Nat.fold k (fun _ _ q => q * UInt64.ofNat R) (1 : UInt64) = UInt64.ofNat (R ^ k)
  | 0, _ => by simp
  | k + 1, h => by
    have hk : R ^ k < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hR (by omega)) h
    rw [Nat.fold_succ, fold_mul hR hR64 k hk]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hk, UInt64.toNat_ofNat_of_lt' hR64,
      UInt64.toNat_ofNat_of_lt' h, ← Nat.pow_succ, Nat.mod_eq_of_lt h]

theorem topPower_eq {R D : Nat} (hR : 1 ≤ R) (hD : 1 ≤ D) (hD64 : D < 2 ^ 64)
    (hR64 : R < 2 ^ 64) (hp : R ^ (D - 1) < 2 ^ 64) :
    topPower (UInt64.ofNat D) (UInt64.ofNat R) = UInt64.ofNat (R ^ (D - 1)) := by
  unfold topPower LeanExe.loop
  have hk : (UInt64.ofNat D - 1).toNat = D - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hD64]; simpa using hD),
      UInt64.toNat_ofNat_of_lt' hD64]
    simp
  rw [hk]
  exact fold_mul hR hR64 (D - 1) hp

theorem divPow_eq {R P : Nat} (hR64 : R < 2 ^ 64) (hP : P < 2 ^ 64) :
    ∀ i, divPow (UInt64.ofNat R) (UInt64.ofNat P) i = UInt64.ofNat (P / R ^ i)
  | 0 => by simp [divPow]
  | i + 1 => by
    rw [divPow, divPow_eq hR64 hP i, ofNat_div (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hP) hR64,
      Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem digitChar_fin : ∀ k : Fin 16, digitChar (UInt64.ofNat k.val) = (digitByte k.val).toUInt64 := by
  decide

theorem digitChar_eq {d : Nat} (hd : d < 16) : digitChar (UInt64.ofNat d) = (digitByte d).toUInt64 :=
  digitChar_fin ⟨d, hd⟩

theorem neg_eq {n : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    decide (Int64.ofInt n < 0) = decide (n < 0) := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  rw [decide_eq_decide, Int64.lt_iff_toInt_lt, Int64.toInt_ofInt_of_le (by omega) (by omega)]
  simp

theorem mag_eq {n : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    numMag (Int64.ofInt n) = UInt64.ofNat n.natAbs := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  unfold numMag
  rw [neg_eq h1 h2]
  have key : ∀ m : Int, 0 ≤ m → m < 2 ^ 63 → (Int64.ofInt m).toUInt64 = UInt64.ofNat m.toNat := by
    intro m hm0 hm1
    apply UInt64.toNat_inj.mp
    rw [Int64.toNat_toUInt64_of_le (by
        rw [Int64.le_iff_toInt_le, Int64.toInt_ofInt_of_le (by omega) hm1]; simpa using hm0),
      Int64.toNatClampNeg_ofInt_of_le (by omega) hm1,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  by_cases hn : n < 0
  · simp only [hn, decide_true, ite_true]
    rw [Int64.zero_sub, ← Int64.ofInt_neg, key (-n) (by omega) (by omega)]
    congr 1; omega
  · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
    rw [key n (by omega) (by omega)]
    congr 1; omega

/-- The bytes that the machine's `numberToString` writes for a fixnum are the reference's text
of the integer, `Strings.writeIntRadix`. -/
theorem numberBytes_eq {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {n : Int}
    (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    numberBytes (Int64.ofInt n) (UInt64.ofNat R) = (writeIntRadix R n).map UInt8.toUInt64 := by
  have hR2 : 2 ≤ R := by omega
  have hR64 : R < 2 ^ 64 := by omega
  have hN : n.natAbs ≤ 1152921504606846976 := by
    unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
    omega
  have hD := ndigits_le hR2 61 n.natAbs (by
    calc n.natAbs < 2 ^ 61 := by omega
      _ ≤ R ^ 61 := Nat.pow_le_pow_left hR2 _) (by omega)
  have hD1 := ndigits_pos R n.natAbs
  have hP := pow_ndigits_le hR2 n.natAbs
  have hP64 : R ^ (ndigits R n.natAbs - 1) < 2 ^ 64 := by
    have : max n.natAbs 1 < 2 ^ 64 := by
      rw [Nat.max_def]; split <;> omega
    omega
  unfold numberBytes writeIntRadix
  dsimp only
  rw [neg_eq h1 h2, mag_eq h1 h2, digitCount_eq hR hN,
    topPower_eq (by omega) hD1 (by omega) hR64 hP64,
    radixDigits_eq hR2 _ _ _ (ndigits_le_self hR2 _), List.append_nil, List.map_append]
  congr 1
  · by_cases hn : n < 0 <;> simp [hn]
  · unfold digitsOf
    rw [List.map_map, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp]
    rw [divPow_eq hR64 hP64, Nat.pow_div (by omega) (by omega),
      ofNat_div (by omega) (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hP64),
      ofNat_mod (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) hR64,
      digitChar_eq (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]

theorem numberLength_eq {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {n : Int}
    (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    (numberLength (Int64.ofInt n) (UInt64.ofNat R)).toNat = (writeIntRadix R n).length := by
  have hR2 : 2 ≤ R := by omega
  have h := congrArg List.length (numberBytes_eq hR h1 h2)
  rw [List.length_map] at h
  rw [← h]
  have hN : n.natAbs ≤ 1152921504606846976 := by
    unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
    omega
  have hD := ndigits_le hR2 61 n.natAbs (by
    calc n.natAbs < 2 ^ 61 := by omega
      _ ≤ R ^ 61 := Nat.pow_le_pow_left hR2 _) (by omega)
  unfold numberLength numberBytes
  dsimp only
  rw [mag_eq h1 h2, digitCount_eq hR hN]
  simp only [List.length_append, List.length_map, List.length_range]
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  by_cases hn : decide (Int64.ofInt n < 0) = true <;> simp [hn] <;> omega

/-! ## The machine's functions -/

/-- The machine after an outcome of `numeralOutcome`: the value returned for the status 0, and
otherwise the failure with the status. -/
def outcomeMachine (m : Machine) (o : UInt64 × UInt64) : Machine :=
  if o.1 == 0 then { m with val := o.2, mode := RETURN } else fail m o.1 0

/-- The cursor of a string's chunks after the byte at the cursor `c`. -/
def advance (h : Array Slot) (c : UInt64 × UInt64) : UInt64 × UInt64 :=
  (Strings.nextChunk h c.1 c.2, Strings.nextOffset c.2)

/-- The cursor `k` bytes after the cursor `c`. -/
def cursorAt (h : Array Slot) (c : UInt64 × UInt64) : Nat → UInt64 × UInt64
  | 0 => c
  | k + 1 => advance h (cursorAt h c k)

theorem final_eq (m : Machine) (valid : Bool) (ex q mag : UInt64) (neg : Bool) :
    (let accepts := q == 48 || (((q >>> 4) &&& 3) ≤ 1 && urealEnds (q &&& 15))
     if !valid || !accepts then { m with val := FALSE, mode := RETURN }
     else if q &&& 63 == 1 && ex != 2 then
       if neg then
         if mag ≤ Numeric.LIMIT then { m with val := mkFix (0 - mag.toInt64), mode := RETURN }
         else fail m (S_RESTRICTION + M_RANGE) 0
       else if mag < Numeric.LIMIT then { m with val := mkFix mag.toInt64, mode := RETURN }
       else fail m (S_RESTRICTION + M_RANGE) 0
     else fail m (S_RESTRICTION + M_NUMBER) 0) =
      outcomeMachine m (numeralOutcome valid ex q mag neg) := by
  have hr : (S_RESTRICTION + M_RANGE == 0) = false := by decide
  have hn : (S_RESTRICTION + M_NUMBER == 0) = false := by decide
  unfold outcomeMachine numeralOutcome
  dsimp only
  split
  · simp
  · split
    · split
      · split <;> simp [hr]
      · split <;> simp [hr]
    · simp [hn]

/-- The machine's `stringToNumber` through the functions of this module: the loop over the
prefixes, the loop over the chunks with `scanStep`, and the final tests. -/
theorem stringToNumber_eq (m : Machine) (s r0 : UInt64) :
    Strings.stringToNumber m s r0 =
      let h := m.heap
      let len := fa h s
      let pre := prefixScan (stringByte h s) len
      let r := if pre.2.1 == 0 then r0 else pre.2.1
      let st := LeanExe.loop (len - pre.1) (Strings.chunkAt h s pre.1, pre.1 % 24, (12 : UInt64),
          (0 : UInt64)) fun _ st =>
        let qm := scanStep r (st.2.2.1, st.2.2.2) (Strings.chunkByte h st.1 st.2.1)
        (Strings.nextChunk h st.1 st.2.1, Strings.nextOffset st.2.1, qm.1, qm.2)
      outcomeMachine m (numeralOutcome pre.2.2.2 pre.2.2.1 st.2.2.1 st.2.2.2
        (pre.1 < len && stringByte h s pre.1 == 45)) := by
  unfold Strings.stringToNumber
  exact final_eq m _ _ _ _ _

theorem fold_repeat {α : Type} (g : α → α) (init : α) :
    ∀ n, Nat.fold n (fun _ _ st => g st) init = Nat.repeat g n init
  | 0 => by rw [Nat.fold_zero]; rfl
  | n + 1 => by rw [Nat.fold_succ, fold_repeat g init n]; rfl

/-- The machine's loop over the chunks, from the cursor `c0`, on a string whose bytes from the
cursor are `bs`: the loop's automaton and magnitude are the fold of `scanStep` over `bs`. -/
theorem scan_loop (h : Array Slot) (r : UInt64) (bs : List UInt64) (c0 : UInt64 × UInt64)
    (q0 mag0 : UInt64) (hlen : bs.length < 2 ^ 64)
    (hread : ∀ k (hk : k < bs.length),
      Strings.chunkByte h (cursorAt h c0 k).1 (cursorAt h c0 k).2 = bs[k]) :
    LeanExe.loop (UInt64.ofNat bs.length) (c0.1, c0.2, q0, mag0) (fun _ st =>
        let qm := scanStep r (st.2.2.1, st.2.2.2) (Strings.chunkByte h st.1 st.2.1)
        (Strings.nextChunk h st.1 st.2.1, Strings.nextOffset st.2.1, qm.1, qm.2)) =
      ((cursorAt h c0 bs.length).1, (cursorAt h c0 bs.length).2,
        (bs.foldl (scanStep r) (q0, mag0)).1, (bs.foldl (scanStep r) (q0, mag0)).2) := by
  unfold LeanExe.loop
  rw [UInt64.toNat_ofNat_of_lt' hlen, fold_repeat]
  have key : ∀ k, k ≤ bs.length →
      Nat.repeat (fun st : UInt64 × UInt64 × UInt64 × UInt64 =>
        let qm := scanStep r (st.2.2.1, st.2.2.2) (Strings.chunkByte h st.1 st.2.1)
        (Strings.nextChunk h st.1 st.2.1, Strings.nextOffset st.2.1, qm.1, qm.2)) k
        (c0.1, c0.2, q0, mag0) =
      ((cursorAt h c0 k).1, (cursorAt h c0 k).2,
        ((bs.take k).foldl (scanStep r) (q0, mag0)).1,
        ((bs.take k).foldl (scanStep r) (q0, mag0)).2) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Nat.repeat, ih (by omega)]
      simp only
      rw [hread k (by omega), List.take_add_one, List.foldl_append,
        List.getElem?_eq_getElem (by omega)]
      rfl
  rw [key bs.length (Nat.le_refl _), List.take_length]


theorem preStep_valid (k : UInt64) (st : UInt64 × UInt64 × UInt64 × Bool)
    (h : (preStep k st).2.2.2 = true) : (preStep k st).1 = st.1 + 2 := by
  unfold preStep at h ⊢
  repeat' split at h
  all_goals simp_all

theorem prefixScan_go (byte : UInt64 → UInt64) (len : UInt64) :
    prefixScan byte len =
      if (0 + 1 < len && byte 0 == 35) = true then
        let s1 := preStep (foldByte (byte (0 + 1))) (0, 0, 0, true)
        if (s1.2.2.2 && s1.1 + 1 < len && byte s1.1 == 35) = true then
          preStep (foldByte (byte (s1.1 + 1))) s1
        else s1
      else (0, 0, 0, true) := by
  rw [prefixScan_eq]
  simp only [LeanExe.repeatWhile.go, Bool.true_and]

/-- The position after the prefixes: 0, or 2 or 4 within the string. -/
theorem prefixScan_pos (byte : UInt64 → UInt64) (len : UInt64) :
    (prefixScan byte len).1 = 0 ∨ ((prefixScan byte len).1 = 2 ∧ 2 ≤ len.toNat) ∨
      ((prefixScan byte len).1 = 4 ∧ 4 ≤ len.toNat) := by
  rw [prefixScan_go]
  split
  · rename_i h0
    have hl1 : 1 < len.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      have := UInt64.lt_iff_toNat_lt.mp h0.1
      simpa using this
    dsimp only
    generalize hs1 : preStep (foldByte (byte (0 + 1))) (0, 0, 0, true) = s1
    have hv1 : s1.2.2.2 = true → s1.1 = 2 := fun hv => by
      rw [← hs1] at hv ⊢; rw [preStep_valid _ _ hv]; rfl
    have hp1 : s1.1 = 0 ∨ s1.1 = 2 := by
      rw [← hs1]; unfold preStep; repeat' split
      all_goals simp
    split
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hp : s1.1 = 2 := hv1 h1.1.1
      have hl3 : 3 < len.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp h1.1.2
        rw [hp] at this; simpa using this
      by_cases hv2 : (preStep (foldByte (byte (s1.1 + 1))) s1).2.2.2 = true
      · rw [preStep_valid _ _ hv2, hp]
        right; right; exact ⟨rfl, by omega⟩
      · have : (preStep (foldByte (byte (s1.1 + 1))) s1).1 = s1.1 := by
          unfold preStep at hv2 ⊢; repeat' split at hv2
          all_goals simp_all
        rw [this, hp]
        right; left; exact ⟨rfl, by omega⟩
    · rcases hp1 with h | h
      · left; exact h
      · right; left; exact ⟨h, by omega⟩
  · left; rfl

/-- `prefixScan` reads only the bytes before the length, among the first four. -/
theorem prefixScan_congr (byte byte' : UInt64 → UInt64) (len : UInt64)
    (h : ∀ i : Nat, i < 4 → i < len.toNat → byte (UInt64.ofNat i) = byte' (UInt64.ofNat i)) :
    prefixScan byte len = prefixScan byte' len := by
  rw [prefixScan_go, prefixScan_go]
  by_cases h0 : (0 : UInt64) + 1 < len
  · have hl1 : 1 < len.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp h0; simpa using this
    have e0 : byte 0 = byte' 0 := h 0 (by omega) (by omega)
    have e1 : byte (0 + 1) = byte' (0 + 1) := h 1 (by omega) (by omega)
    rw [e0, e1]
    dsimp only
    have hv1 : (preStep (foldByte (byte' (0 + 1))) (0, 0, 0, true)).2.2.2 = true →
        (preStep (foldByte (byte' (0 + 1))) (0, 0, 0, true)).1 = 2 := fun hv => by
      rw [preStep_valid _ _ hv]; rfl
    generalize preStep (foldByte (byte' (0 + 1))) (0, 0, 0, true) = s1 at hv1 ⊢
    obtain ⟨p, rad, ex, v⟩ := s1
    cases v
    · simp
    · have hp : p = 2 := hv1 rfl
      subst hp
      by_cases h3 : (2 : UInt64) + 1 < len
      · have hl3 : 3 < len.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp h3; simpa using this
        have e2 : byte 2 = byte' 2 := h 2 (by omega) (by omega)
        have e3 : byte (2 + 1) = byte' (2 + 1) := h 3 (by omega) (by omega)
        simp only [e2, e3]
      · simp only [h3, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ite_false]
  · have h0' : ((0 : UInt64) + 1 < len) = False := by simpa using h0
    simp only [h0', decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- The machine's `stringToNumber` on a string of the bytes `bs`, given the bytes that
`stringByte` reads and the bytes under the cursor from each position the prefixes can end at, is
the outcome of `stringToNumberBytes`. -/
theorem stringToNumber_join (m : Machine) (s r0 : UInt64) (bs : List UInt64)
    (hlen : fa m.heap s = UInt64.ofNat bs.length) (hl : bs.length < 2 ^ 64)
    (hbyte : ∀ k (hk : k < bs.length), stringByte m.heap s (UInt64.ofNat k) = bs[k])
    (hcur : ∀ p, p ≤ 4 → p ≤ bs.length → ∀ k (hk : p + k < bs.length),
      Strings.chunkByte m.heap
        (cursorAt m.heap (Strings.chunkAt m.heap s (UInt64.ofNat p), UInt64.ofNat p % 24) k).1
        (cursorAt m.heap (Strings.chunkAt m.heap s (UInt64.ofNat p), UInt64.ofNat p % 24) k).2 =
        bs[p + k]) :
    Strings.stringToNumber m s r0 = outcomeMachine m (stringToNumberBytes bs r0) := by
  have hlt : ∀ i : Nat, i < bs.length → i < 2 ^ 64 := fun i hi => by omega
  have hb : ∀ i : Nat, i < 4 → i < (UInt64.ofNat bs.length).toNat →
      stringByte m.heap s (UInt64.ofNat i) = byteAt bs (UInt64.ofNat i) := by
    intro i _ hi
    rw [UInt64.toNat_ofNat_of_lt' hl] at hi
    rw [hbyte i hi]
    unfold byteAt
    rw [UInt64.toNat_ofNat_of_lt' (hlt i hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl
  rw [stringToNumber_eq]
  dsimp only
  rw [hlen, prefixScan_congr _ _ _ hb]
  unfold stringToNumberBytes
  dsimp only
  generalize hpre : prefixScan (byteAt bs) (UInt64.ofNat bs.length) = pre
  have hpos := prefixScan_pos (byteAt bs) (UInt64.ofNat bs.length)
  rw [hpre, UInt64.toNat_ofNat_of_lt' hl] at hpos
  obtain ⟨p, hp, hp4, hpl⟩ : ∃ p : Nat, pre.1 = UInt64.ofNat p ∧ p ≤ 4 ∧ p ≤ bs.length := by
    rcases hpos with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨0, h, by omega, by omega⟩
    · exact ⟨2, h, by omega, h'⟩
    · exact ⟨4, h, by omega, h'⟩
  rw [hp]
  have hpn : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hsub : UInt64.ofNat bs.length - UInt64.ofNat p = UInt64.ofNat (bs.drop p).length := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, hpn, UInt64.toNat_ofNat_of_lt' hl]; exact hpl),
      hpn, UInt64.toNat_ofNat_of_lt' hl, List.length_drop,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  rw [hsub]
  have hloop := scan_loop m.heap (if pre.2.1 == 0 then r0 else pre.2.1) (bs.drop p)
    (Strings.chunkAt m.heap s (UInt64.ofNat p), UInt64.ofNat p % 24) 12 0 (by simp; omega)
    (fun k hk => by
      rw [List.getElem_drop]
      exact hcur p hp4 hpl k (by simp at hk; omega))
  rw [hloop, hpn]
  have hneg : (decide (UInt64.ofNat p < UInt64.ofNat bs.length) &&
      stringByte m.heap s (UInt64.ofNat p) == 45) =
      (decide (UInt64.ofNat p < UInt64.ofNat bs.length) && byteAt bs (UInt64.ofNat p) == 45) := by
    by_cases hpl' : p < bs.length
    · rw [hbyte p hpl']
      unfold byteAt
      rw [hpn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl']
      rfl
    · have : ¬ (UInt64.ofNat p < UInt64.ofNat bs.length) := by
        rw [UInt64.lt_iff_toNat_lt, hpn, UInt64.toNat_ofNat_of_lt' hl]
        omega
      simp [this]
  rw [hneg]

/-- The machine's `numberToString` through the functions of this module: the string of
`numberLength` bytes, the minus sign, and at the `i`-th iteration the digit `digitChar` of the
magnitude divided by `divPow r pow i`. -/
theorem numberToString_eq (m : Machine) (v r : UInt64) :
    Strings.numberToString m v r =
      let n := fixVal v
      let mag := numMag n
      let pow := topPower (digitCount mag r) r
      let m1 := Strings.newString m (numberLength n r) 0 MUTABLE
      let s := m1.val
      let ch0 := fb m1.heap s
      let m2 := if decide (n < 0) then Strings.setChunkByte m1 ch0 0 45 else m1
      let st := LeanExe.loop (digitCount mag r) (m2, ch0, (if decide (n < 0) then 1 else 0), pow)
        fun _ st =>
          (Strings.setChunkByte st.1 st.2.1 st.2.2.1 (digitChar ((mag / st.2.2.2) % r)),
            Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1, st.2.2.2 / r)
      { st.1 with val := s, mode := RETURN } := by
  rfl

end Demos.Scheme.Refinement.StrNumeral
