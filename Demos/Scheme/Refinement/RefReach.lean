module

public import Demos.Scheme.Refinement.ExpandSpec

@[expose] public section

/-! The size of the data that the reference reader gives (part R7): every datum of a program of
`n` bytes has at most `4 * n + 1` constructors (`readProgram_size`).  A datum that the reader takes
from `k` bytes has at most `4 * k - 3` constructors (`RefReach.read_size`): an atom takes one byte
or more, an abbreviation such as `'x` adds four constructors for one or two bytes, the parentheses
of a list take two bytes, and each element of a list adds one pair.

Every byte of every string inside a datum that the reader gives is below 128 (`readProgram_ascii`,
with `AsciiStrings` the property of a datum): `readString` rejects a byte of 128 or more, and its
escapes give the bytes 34 and 92. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Datum ReadFault readDatum readList readVector readAll readProgram
  skipAtmosphere takeToken readString readChar readAtom readHash readNumeral abbreviated
  abbreviation)

/-- Every byte of every string inside the datum, at any depth of pairs and vectors, is below
128. -/
def AsciiStrings : Datum → Prop
  | .str s => ∀ b ∈ s, b.toNat < 128
  | .pair a d => AsciiStrings a ∧ AsciiStrings d
  | .vec e => AsciiStrings e
  | _ => True

namespace RefReach

/-- The constructors that a list's elements add to it: those of each element and of its pair. -/
def accW (acc : List Datum) : Nat := (acc.map fun d => datumSize d + 1).sum

theorem accW_nil : accW [] = 0 := rfl

theorem accW_cons (d : Datum) (acc : List Datum) :
    accW (d :: acc) = datumSize d + 1 + accW acc := by
  simp [accW]

theorem accW_reverse (acc : List Datum) : accW acc.reverse = accW acc := by
  simp [accW, List.map_reverse, List.sum_reverse]

theorem size_ofList (l : List Datum) (t : Datum) :
    datumSize (Datum.ofList l t) = accW l + datumSize t := by
  induction l with
  | nil => simp [Datum.ofList, accW]
  | cons d l ih => simp only [Datum.ofList, datumSize, ih, accW_cons]; omega

theorem size_list (l : List Datum) : datumSize (Datum.list l) = accW l + 1 := by
  simp [Datum.list, size_ofList, datumSize]

theorem skip_length (b : Bool) (p : Nat) (l : List UInt8) :
    (skipAtmosphere b p l).2.length ≤ l.length := by
  induction l generalizing b p with
  | nil => cases b <;> simp [skipAtmosphere]
  | cons c cs ih =>
    cases b
    · simp only [skipAtmosphere]
      split
      · have := ih false (p + 1); simp only [List.length_cons]; omega
      · split
        · have := ih true (p + 1); simp only [List.length_cons]; omega
        · simp
    · have := ih (c != 10) (p + 1); simp only [skipAtmosphere, List.length_cons]; omega

theorem takeToken_length (l : List UInt8) :
    (takeToken l).1.length + (takeToken l).2.length = l.length := by
  induction l with
  | nil => simp [takeToken]
  | cons c cs ih =>
    simp only [takeToken]
    split
    · simp
    · rcases hT : takeToken cs with ⟨t, r⟩
      rw [hT] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem map_ok {α β ε : Type} {f : α → β} {x : Except ε α} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => simp [Except.map] at h
  | ok a => simp only [Except.map, Except.ok.injEq] at h; exact ⟨a, rfl, h⟩

theorem abbreviated_ok {s : String} {x : Except ReadFault (Datum × Nat × List UInt8)} {d : Datum}
    {q : Nat} {r : List UInt8} (h : abbreviated s x = .ok (d, q, r)) :
    ∃ d0, x = .ok (d0, q, r) ∧ datumSize d = datumSize d0 + 4 := by
  obtain ⟨⟨d0, q0, r0⟩, hx, he⟩ := map_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨d0, hx, by simp only [abbreviation, datumSize]; omega⟩

theorem readString_ok (p : Nat) (l acc : List UInt8) (d : Datum) (q : Nat) (r : List UInt8) :
    readString p l acc = .ok (d, q, r) → datumSize d = 1 ∧ r.length < l.length := by
  fun_induction readString p l acc <;> intro h
  case case2 => cases h; exact ⟨rfl, by simp⟩
  case case4 ih =>
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨h1, by simp only [List.length_cons]; omega⟩
  case case7 ih =>
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨h1, by simp only [List.length_cons]; omega⟩
  all_goals cases h

theorem readChar_ok (p : Nat) (l : List UInt8) (d : Datum) (q : Nat) (r : List UInt8) :
    readChar p l = .ok (d, q, r) → datumSize d = 1 ∧ r.length < l.length := by
  intro h
  cases l with
  | nil => simp [readChar] at h
  | cons c cs =>
    have ht := takeToken_length cs
    rcases hT : takeToken cs with ⟨more, rest⟩
    rw [hT] at ht
    simp only at ht
    simp only [readChar, hT] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨rfl, by simp only [List.length_cons]; omega⟩)

theorem readNumeral_ok {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {t : List UInt8}
    {d : Datum} (h : readNumeral P p t = .ok d) : datumSize d = 1 := by
  unfold readNumeral at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

theorem readAtom_ok {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {t : List UInt8}
    {d : Datum} (h : readAtom P p t = .ok d) : datumSize d = 1 ∧ t ≠ [] := by
  unfold readAtom at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact ⟨readNumeral_ok h, List.cons_ne_nil _ _⟩
    | (cases h; exact ⟨rfl, List.cons_ne_nil _ _⟩)
    | (cases h; exact ⟨rfl, by rintro rfl; simp_all⟩)

theorem readHash_ok {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {t : List UInt8}
    {d : Datum} (h : readHash P p t = .ok d) : datumSize d = 1 ∧ t ≠ [] := by
  unfold readHash at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact ⟨readNumeral_ok h, by rintro rfl; simp_all⟩
    | (cases h; exact ⟨rfl, by rintro rfl; simp_all⟩)

theorem skip_cons {b : Bool} {p : Nat} {l : List UInt8} {c : UInt8} {cs : List UInt8}
    (h : (skipAtmosphere b p l).2 = c :: cs) : cs.length + 1 ≤ l.length := by
  have := skip_length b p l
  rw [h] at this
  simpa using this

theorem token_ok {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {l : List UInt8}
    {c : UInt8} {d : Datum} {q : Nat} {r : List UInt8}
    (h : Except.map (fun d => (d, p + (takeToken l).1.length, (takeToken l).2))
      (if (c == 35) = true then readHash P p (takeToken l).1 else readAtom P p (takeToken l).1) =
      .ok (d, q, r)) :
    datumSize d + 3 + 4 * r.length ≤ 4 * l.length := by
  obtain ⟨d0, hx, he⟩ := map_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  have hat : datumSize d0 = 1 ∧ (takeToken l).1 ≠ [] := by
    split at hx
    · exact readHash_ok hx
    · exact readAtom_ok hx
  have h1 : (takeToken l).1.length ≠ 0 := by simpa using hat.2
  have h2 := takeToken_length l
  omega

/-- `readDatum` takes a datum of at most `4 * k - 3` constructors from `k` bytes of its input.  For
`readList` and `readVector`, the elements read before the call add their constructors and pairs
(`accW`) to the bound, and a vector's constructor adds one more. -/
theorem read_size (fuel : Nat) :
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8) (d : Datum)
      (q : Nat) (rest : List UInt8), readDatum fuel P p input = .ok (d, q, rest) →
      datumSize d + 3 + 4 * rest.length ≤ 4 * input.length) ∧
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8)
      (acc : List Datum) (d : Datum) (q : Nat) (rest : List UInt8),
      readList fuel P p input acc = .ok (d, q, rest) →
      datumSize d + 3 + 4 * rest.length ≤ accW acc + 4 * input.length) ∧
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8)
      (acc : List Datum) (d : Datum) (q : Nat) (rest : List UInt8),
      readVector fuel P p input acc = .ok (d, q, rest) →
      datumSize d + 3 + 4 * rest.length ≤ accW acc + 4 * input.length + 1) := by
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [readDatum, readList, readVector]
  | succ fuel ih =>
    obtain ⟨ihD, ihL, ihV⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro P p0 input d q rest h
      have hs := skip_length false p0 input
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      rw [hsk] at hs
      simp only at hs
      simp only [readDatum, hsk] at h
      split at h
      all_goals first
        | contradiction
        | (have := ihL _ _ _ _ _ _ _ h; simp only [List.length_cons, accW_nil] at hs this; omega)
        | (have := ihV _ _ _ _ _ _ _ h; simp only [List.length_cons, accW_nil] at hs this; omega)
        | (obtain ⟨d0, h0, hsz⟩ := abbreviated_ok h; have := ihD _ _ _ _ _ _ h0;
           simp only [List.length_cons] at hs; omega)
        | (obtain ⟨h1, h2⟩ := readString_ok _ _ _ _ _ _ h
           simp only [List.length_cons] at hs; omega)
        | (obtain ⟨h1, h2⟩ := readChar_ok _ _ _ _ _ h
           simp only [List.length_cons] at hs; omega)
        | (have := token_ok h; omega)
    · intro P p0 input acc d q rest h
      have hs := skip_length false p0 input
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      rw [hsk] at hs
      simp only at hs
      simp only [readList, hsk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; rw [size_list, accW_reverse]; simp only [List.length_cons] at hs; omega)
        | (cases h
           have h1 := ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
           have h2 := skip_cons ‹(skipAtmosphere _ _ _).2 = _ :: _›
           have h3 : bs.tail.length ≤ bs.length := by simp
           rw [size_ofList, accW_reverse]; omega)
        | (have h1 := ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
           have h2 := ihL _ _ _ _ _ _ _ h
           rw [accW_cons] at h2; omega)
    · intro P p0 input acc d q rest h
      have hs := skip_length false p0 input
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      rw [hsk] at hs
      simp only at hs
      simp only [readVector, hsk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; simp only [datumSize]; rw [size_list, accW_reverse]
           simp only [List.length_cons] at hs; omega)
        | (have h1 := ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
           have h2 := ihV _ _ _ _ _ _ _ h
           rw [accW_cons] at h2; omega)

/-- Every datum that `readAll` reads from `input` after the data `acc` is one of `acc` or has at
most `4 * input.length - 3` constructors. -/
theorem readAll_size (fuel : Nat) : ∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat)
    (input : List UInt8) (acc ds : List Datum), readAll fuel P p input acc = .ok ds →
    ∀ d ∈ ds, d ∈ acc ∨ datumSize d + 3 ≤ 4 * input.length := by
  induction fuel with
  | zero => intro P p input acc ds h; simp [readAll] at h
  | succ fuel ih =>
    intro P p0 input acc ds h
    have hs := skip_length false p0 input
    rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
    rw [hsk] at hs
    simp only at hs
    simp only [readAll, hsk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; intro d hd; exact .inl (List.mem_reverse.mp hd))
      | (intro d hd
         have h1 := (read_size fuel).1 _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
         rcases ih _ _ _ _ _ h d hd with h2 | h2
         · rcases List.mem_cons.mp h2 with rfl | h2
           · exact .inr (by omega)
           · exact .inl h2
         · exact .inr (by omega))

theorem ascii_ofList {l : List Datum} {t : Datum} (hl : ∀ x ∈ l, AsciiStrings x)
    (ht : AsciiStrings t) : AsciiStrings (Datum.ofList l t) := by
  induction l with
  | nil => exact ht
  | cons x l ih =>
    exact ⟨hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem x hy)⟩

theorem ascii_list {l : List Datum} (hl : ∀ x ∈ l, AsciiStrings x) :
    AsciiStrings (Datum.list l) :=
  ascii_ofList hl trivial

theorem readString_ascii (p : Nat) (l acc : List UInt8) (d : Datum) (q : Nat) (r : List UInt8) :
    readString p l acc = .ok (d, q, r) → (∀ b ∈ acc, b.toNat < 128) → AsciiStrings d := by
  fun_induction readString p l acc <;> intro h hacc
  case case2 => cases h; exact fun b hb => hacc b (List.mem_reverse.mp hb)
  case case4 p c cs acc hc ih =>
    refine ih h fun b hb => ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl <;> decide
    · exact hacc b hb
  case case7 p c cs acc _ _ _ hc ih =>
    refine ih h fun b hb => ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · have := UInt8.not_le.mp hc
      rw [UInt8.lt_iff_toNat_lt] at this
      exact this
    · exact hacc b hb
  all_goals cases h

theorem readChar_ascii (p : Nat) (l : List UInt8) (d : Datum) (q : Nat) (r : List UInt8) :
    readChar p l = .ok (d, q, r) → AsciiStrings d := by
  intro h
  cases l with
  | nil => simp [readChar] at h
  | cons c cs =>
    rcases hT : takeToken cs with ⟨more, rest⟩
    simp only [readChar, hT] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; trivial)

theorem readNumeral_ascii {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat}
    {t : List UInt8} {d : Datum} (h : readNumeral P p t = .ok d) : AsciiStrings d := by
  unfold readNumeral at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; trivial)

theorem readAtom_ascii {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {t : List UInt8}
    {d : Datum} (h : readAtom P p t = .ok d) : AsciiStrings d := by
  unfold readAtom at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact readNumeral_ascii h
    | (cases h; trivial)

theorem readHash_ascii {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {t : List UInt8}
    {d : Datum} (h : readHash P p t = .ok d) : AsciiStrings d := by
  unfold readHash at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact readNumeral_ascii h
    | (cases h; trivial)

theorem token_ascii {P : Demos.Scheme.Semantics.Numeric.Profile} {p : Nat} {l : List UInt8}
    {c : UInt8} {d : Datum} {q : Nat} {r : List UInt8}
    (h : Except.map (fun d => (d, p + (takeToken l).1.length, (takeToken l).2))
      (if (c == 35) = true then readHash P p (takeToken l).1 else readAtom P p (takeToken l).1) =
      .ok (d, q, r)) :
    AsciiStrings d := by
  obtain ⟨d0, hx, he⟩ := map_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  split at hx
  · exact readHash_ascii hx
  · exact readAtom_ascii hx

theorem abbreviated_ascii {s : String} {x : Except ReadFault (Datum × Nat × List UInt8)}
    {d : Datum} {q : Nat} {r : List UInt8} (h : abbreviated s x = .ok (d, q, r))
    (hx : ∀ d0 q0 r0, x = .ok (d0, q0, r0) → AsciiStrings d0) : AsciiStrings d := by
  obtain ⟨⟨d0, q0, r0⟩, hx', he⟩ := map_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  exact ⟨trivial, hx _ _ _ hx', trivial⟩

/-- `readDatum` gives a datum whose strings' bytes are below 128, and so do `readList` and
`readVector` when the elements read before the call have the property. -/
theorem read_ascii (fuel : Nat) :
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8) (d : Datum)
      (q : Nat) (rest : List UInt8), readDatum fuel P p input = .ok (d, q, rest) →
      AsciiStrings d) ∧
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8)
      (acc : List Datum) (d : Datum) (q : Nat) (rest : List UInt8),
      readList fuel P p input acc = .ok (d, q, rest) → (∀ x ∈ acc, AsciiStrings x) →
      AsciiStrings d) ∧
    (∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) (input : List UInt8)
      (acc : List Datum) (d : Datum) (q : Nat) (rest : List UInt8),
      readVector fuel P p input acc = .ok (d, q, rest) → (∀ x ∈ acc, AsciiStrings x) →
      AsciiStrings d) := by
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [readDatum, readList, readVector]
  | succ fuel ih =>
    obtain ⟨ihD, ihL, ihV⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro P p0 input d q rest h
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      simp only [readDatum, hsk] at h
      split at h
      all_goals first
        | contradiction
        | exact ihL _ _ _ _ _ _ _ h (by simp)
        | exact ihV _ _ _ _ _ _ _ h (by simp)
        | exact abbreviated_ascii h fun _ _ _ h0 => ihD _ _ _ _ _ _ h0
        | exact readString_ascii _ _ _ _ _ _ h (by simp)
        | exact readChar_ascii _ _ _ _ _ h
        | exact token_ascii h
    · intro P p0 input acc d q rest h hacc
      have hrev : ∀ x ∈ acc.reverse, AsciiStrings x := fun x hx => hacc x (List.mem_reverse.mp hx)
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      simp only [readList, hsk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ascii_list hrev)
        | (cases h; exact ascii_ofList hrev (ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›))
        | (refine ihL _ _ _ _ _ _ _ h fun x hx => ?_
           rcases List.mem_cons.mp hx with rfl | hx
           · exact ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
           · exact hacc x hx)
    · intro P p0 input acc d q rest h hacc
      have hrev : ∀ x ∈ acc.reverse, AsciiStrings x := fun x hx => hacc x (List.mem_reverse.mp hx)
      rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
      simp only [readVector, hsk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ascii_list hrev)
        | (refine ihV _ _ _ _ _ _ _ h fun x hx => ?_
           rcases List.mem_cons.mp hx with rfl | hx
           · exact ihD _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
           · exact hacc x hx)

/-- Every datum that `readAll` reads after the data `acc` whose strings' bytes are below 128 has
the property. -/
theorem readAll_ascii (fuel : Nat) : ∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat)
    (input : List UInt8) (acc ds : List Datum), readAll fuel P p input acc = .ok ds →
    (∀ x ∈ acc, AsciiStrings x) → ∀ d ∈ ds, AsciiStrings d := by
  induction fuel with
  | zero => intro P p input acc ds h; simp [readAll] at h
  | succ fuel ih =>
    intro P p0 input acc ds h hacc
    rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
    simp only [readAll, hsk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact fun d hd => hacc d (List.mem_reverse.mp hd))
      | (refine ih _ _ _ _ _ h fun x hx => ?_
         rcases List.mem_cons.mp hx with rfl | hx
         · exact (read_ascii fuel).1 _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
         · exact hacc x hx)

end RefReach

open RefReach in
/-- Every datum of a program of `n` bytes that the reference reader reads has at most `4 * n + 1`
constructors. -/
theorem readProgram_size (P : Demos.Scheme.Semantics.Numeric.Profile) (src : List UInt8)
    (ds : List Datum) (h : Demos.Scheme.Semantics.readProgram P src = .ok ds) :
    ∀ d ∈ ds, datumSize d ≤ 4 * src.length + 1 := by
  intro d hd
  rcases readAll_size _ P 0 src [] ds h d hd with h' | h'
  · simp at h'
  · omega

open RefReach in
/-- Every byte of every string inside every datum that the reference reader reads is below 128. -/
theorem readProgram_ascii (P : Demos.Scheme.Semantics.Numeric.Profile) (src : List UInt8)
    (ds : List Datum) (h : Demos.Scheme.Semantics.readProgram P src = .ok ds) :
    ∀ d ∈ ds, AsciiStrings d :=
  readAll_ascii _ P 0 src [] ds h (by simp)

end Demos.Scheme.Refinement
