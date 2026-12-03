module

public import Demos.Scheme.Refinement.ReadLex

@[expose] public section

/-! The reference reader of part R4 as a machine of one token a step.  The reference reader
`readProgram` is a recursive descent with fuel; the machine's reader reads one token at each step
and keeps the data under construction in frames.  `rstep` is the step of the reference reader in
that form: a configuration holds the pending frames `K` from the top (`RF`), the program's data so
far, last first, and the offset `p` of the next token; a step reads the token after the atmosphere
from `p` and gives the next configuration or the reader's result (`Out`).  A frame records the
data read so far in a list, a list after its dot, a list after the datum that follows its dot, a
vector, or an abbreviation, which are the pending calls of `readList`, `readVector`, and
`abbreviated` of the reference.

`readProgram_reaches` states that the steps from the empty configuration at offset 0 reach the
result of `readProgram`.  It follows from `reads`, a statement of `readDatum`, `readList`, and
`readVector` for every fuel that the input's length allows, proved by induction on the fuel:
each function's result is delivered to the frames below its own, or its error ends the steps.
`rstep_wf` states that no frame below the top is a list after the datum that follows its dot. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Semantics
open Demos.Scheme.Semantics.Numeric (Profile)

/-! ## The steps -/

/-- A pending frame of the reader: a list before its dot with its elements so far, last first; a
list after its dot; a list after the datum that follows its dot, with that datum; a vector with its
elements so far, last first; and an abbreviation with its keyword. -/
inductive RF where
  | lst (acc : List Datum)
  | dot (acc : List Datum)
  | tl (acc : List Datum) (d : Datum)
  | vec (acc : List Datum)
  | abb (s : String)

/-- The frames and the program's data after the datum `d` is complete: each abbreviation on top
takes the datum, and the result joins the frame below them or the program's data.  A list after
the datum that follows its dot takes no datum. -/
def deliverR : List RF → List Datum → Datum → List RF × List Datum
  | .abb s :: K, prog, d => deliverR K prog (abbreviation s d)
  | .dot acc :: K, prog, d => (.tl acc d :: K, prog)
  | .lst acc :: K, prog, d => (.lst (d :: acc) :: K, prog)
  | .vec acc :: K, prog, d => (.vec (d :: acc) :: K, prog)
  | .tl acc e :: K, prog, _ => (.tl acc e :: K, prog)
  | [], prog, d => ([], d :: prog)

/-- The outcome of a step: the next configuration, or the reader's result. -/
inductive Out where
  | next (K : List RF) (prog : List Datum) (p : Nat)
  | stop (r : Except ReadFault (List Datum))

/-- The configuration after the datum `d` ends at the offset `p`. -/
def ofDeliver (K : List RF) (prog : List Datum) (d : Datum) (p : Nat) : Out :=
  .next (deliverR K prog d).1 (deliverR K prog d).2 p

/-- The step that a function of the reference reader ends: its datum, or its error. -/
def ofRes (K : List RF) (prog : List Datum) : Except ReadFault (Datum × Nat × List UInt8) → Out
  | .error f => .stop (.error f)
  | .ok (d, p', _) => ofDeliver K prog d p'

/-- The step at `)` at the offset `q`. -/
def closeR (K : List RF) (prog : List Datum) (q : Nat) : Out :=
  match K with
  | .lst acc :: K => ofDeliver K prog (Datum.list acc.reverse) (q + 1)
  | .tl acc d :: K => ofDeliver K prog (Datum.ofList acc.reverse d) (q + 1)
  | .vec acc :: K => ofDeliver K prog (.vec (Datum.list acc.reverse)) (q + 1)
  | _ => .stop (.error (.error .unexpectedClose q))

/-- The step at a dot token at the offset `q`. -/
def dotR (K : List RF) (prog : List Datum) (q : Nat) : Out :=
  match K with
  | .lst (a :: acc) :: K => .next (.dot (a :: acc) :: K) prog (q + 1)
  | _ => .stop (.error (.error .badDot q))

/-- Whether the frame on top is a list after the datum that follows its dot. -/
def topTl : List RF → Bool
  | .tl .. :: _ => true
  | _ => false

/-- The datum of a token from the offset `q` that begins with `#` or with neither a parenthesis, a
quote, a double quote, nor `#`, as `readDatum` reads it. -/
def tokenRes (P : Profile) (q : Nat) (bs : List UInt8) (c : UInt8) :
    Except ReadFault (Datum × Nat × List UInt8) :=
  ((if c == 35 then readHash P q (takeToken bs).1 else readAtom P q (takeToken bs).1)).map
    fun d => (d, q + (takeToken bs).1.length, (takeToken bs).2)

/-- The step at the token that begins with the byte `c` of `c :: rest` at the offset `p`, after
the atmosphere, in the order of the machine's tests. -/
def rbody (P : Profile) (K : List RF) (prog : List Datum) (p : Nat) (c : UInt8)
    (rest : List UInt8) : Out :=
  if topTl K = true ∧ c ≠ 41 then .stop (.error (.error .badDot p))
  else if c = 40 then .next (.lst [] :: K) prog (p + 1)
  else if c = 41 then closeR K prog p
  else if c = 39 then .next (.abb "quote" :: K) prog (p + 1)
  else if c = 96 then .next (.abb "quasiquote" :: K) prog (p + 1)
  else if c = 44 ∧ rest.head? = some 64 then .next (.abb "unquote-splicing" :: K) prog (p + 2)
  else if c = 44 then .next (.abb "unquote" :: K) prog (p + 1)
  else if c = 34 then ofRes K prog (readString (p + 1) rest [])
  else if c = 35 then
    match rest with
    | [] => .stop (.error (.error .incomplete (p + 1)))
    | e :: r =>
      if e = 40 then .next (.vec [] :: K) prog (p + 2)
      else if e = 92 then ofRes K prog (readChar (p + 2) r)
      else ofRes K prog (tokenRes P p (c :: rest) c)
  else if atDot (c :: rest) = true then dotR K prog p
  else ofRes K prog (tokenRes P p (c :: rest) c)

/-- One step of the reader from the offset `p0` of the program `src`: the end of the input, or the
token after the atmosphere. -/
def rstep (P : Profile) (src : List UInt8) (K : List RF) (prog : List Datum) (p0 : Nat) : Out :=
  match (skipAtmosphere false p0 (src.drop p0)).2 with
  | [] => if K = [] then .stop (.ok prog.reverse)
    else .stop (.error (.error .incomplete (skipAtmosphere false p0 (src.drop p0)).1))
  | c :: rest => rbody P K prog (skipAtmosphere false p0 (src.drop p0)).1 c rest

theorem rstep_nil {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum} {p0 p : Nat}
    (hs : skipAtmosphere false p0 (src.drop p0) = (p, [])) :
    rstep P src K prog p0 = if K = [] then .stop (.ok prog.reverse)
      else .stop (.error (.error .incomplete p)) := by
  unfold rstep; rw [hs]

theorem rstep_cons {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum} {p0 p : Nat}
    {c : UInt8} {rest : List UInt8} (hs : skipAtmosphere false p0 (src.drop p0) = (p, c :: rest)) :
    rstep P src K prog p0 = rbody P K prog p c rest := by
  unfold rstep; rw [hs]

/-- Steps from one configuration to another. -/
inductive Steps (P : Profile) (src : List UInt8) :
    List RF → List Datum → Nat → List RF → List Datum → Nat → Prop
  | refl (K : List RF) (prog : List Datum) (p : Nat) : Steps P src K prog p K prog p
  | next {K K' K'' : List RF} {prog prog' prog'' : List Datum} {p p' p'' : Nat} :
      rstep P src K prog p = .next K' prog' p' → Steps P src K' prog' p' K'' prog'' p'' →
      Steps P src K prog p K'' prog'' p''

/-- Steps from a configuration to the reader's result. -/
inductive Reaches (P : Profile) (src : List UInt8) :
    List RF → List Datum → Nat → Except ReadFault (List Datum) → Prop
  | stop {K : List RF} {prog : List Datum} {p : Nat} {r : Except ReadFault (List Datum)} :
      rstep P src K prog p = .stop r → Reaches P src K prog p r
  | next {K K' : List RF} {prog prog' : List Datum} {p p' : Nat}
      {r : Except ReadFault (List Datum)} :
      rstep P src K prog p = .next K' prog' p' → Reaches P src K' prog' p' r →
      Reaches P src K prog p r

theorem Steps.trans {P : Profile} {src : List UInt8} {K K' K'' : List RF}
    {prog prog' prog'' : List Datum} {p p' p'' : Nat} (h1 : Steps P src K prog p K' prog' p')
    (h2 : Steps P src K' prog' p' K'' prog'' p'') : Steps P src K prog p K'' prog'' p'' := by
  induction h1 with
  | refl => exact h2
  | next e _ ih => exact .next e (ih h2)

theorem Steps.reaches {P : Profile} {src : List UInt8} {K K' : List RF} {prog prog' : List Datum}
    {p p' : Nat} {r : Except ReadFault (List Datum)} (h1 : Steps P src K prog p K' prog' p')
    (h2 : Reaches P src K' prog' p' r) : Reaches P src K prog p r := by
  induction h1 with
  | refl => exact h2
  | next e _ ih => exact .next e (ih h2)

theorem Steps.one {P : Profile} {src : List UInt8} {K K' : List RF} {prog prog' : List Datum}
    {p p' : Nat} (e : rstep P src K prog p = .next K' prog' p') :
    Steps P src K prog p K' prog' p' := .next e (.refl _ _ _)

/-! ## The atmosphere and the tokens -/

theorem skip_spec : ∀ (l : List UInt8) (c : Bool) (p : Nat),
    ∃ k, k ≤ l.length ∧ skipAtmosphere c p l = (p + k, l.drop k)
  | [], c, p => ⟨0, le_rfl, by cases c <;> rfl⟩
  | x :: l, true, p => by
    obtain ⟨k, hk, e⟩ := skip_spec l (x != 10) (p + 1)
    refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
    rw [skipAtmosphere, e, List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 k]
  | x :: l, false, p => by
    rw [skipAtmosphere]
    by_cases h1 : isWhite x = true
    · rw [ite_eq_left h1]
      obtain ⟨k, hk, e⟩ := skip_spec l false (p + 1)
      refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [e, List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 k]
    · rw [ite_eq_right h1]
      by_cases h2 : (x == 59) = true
      · rw [ite_eq_left h2]
        obtain ⟨k, hk, e⟩ := skip_spec l true (p + 1)
        refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
        rw [e, List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 k]
      · rw [ite_eq_right h2]
        exact ⟨0, Nat.zero_le _, rfl⟩

/-- The atmosphere from `p` ends at an offset `q` of the program, with the program's bytes from
`q` after it. -/
theorem skip_drop (src : List UInt8) {p : Nat} (hp : p ≤ src.length) :
    ∃ q, p ≤ q ∧ q ≤ src.length ∧ skipAtmosphere false p (src.drop p) = (q, src.drop q) := by
  obtain ⟨k, hk, e⟩ := skip_spec (src.drop p) false p
  rw [List.length_drop] at hk
  exact ⟨p + k, by omega, by omega, by rw [e, List.drop_drop]⟩

/-- The input after the atmosphere is empty or begins with a byte that starts no atmosphere. -/
theorem skip_stop : ∀ (l : List UInt8) (c : Bool) (p : Nat),
    (skipAtmosphere c p l).2 = [] ∨ ∃ x r, (skipAtmosphere c p l).2 = x :: r ∧
      isWhite x = false ∧ x ≠ 59
  | [], c, p => Or.inl (by cases c <;> rfl)
  | x :: l, true, p => by rw [skipAtmosphere]; exact skip_stop l _ _
  | x :: l, false, p => by
    rw [skipAtmosphere]
    by_cases h1 : isWhite x = true
    · rw [ite_eq_left h1]; exact skip_stop l _ _
    · rw [ite_eq_right h1]
      by_cases h2 : (x == 59) = true
      · rw [ite_eq_left h2]; exact skip_stop l _ _
      · rw [ite_eq_right h2]
        exact Or.inr ⟨x, l, rfl, by simpa using h1, by simpa using h2⟩

/-- The atmosphere after the atmosphere is empty. -/
theorem skip_idem {l : List UInt8} {c : Bool} {p : Nat} :
    skipAtmosphere false (skipAtmosphere c p l).1 (skipAtmosphere c p l).2 =
      ((skipAtmosphere c p l).1, (skipAtmosphere c p l).2) := by
  rcases skip_stop l c p with e | ⟨x, r, e, h1, h2⟩
  · rw [e]; rfl
  · rw [e, skipAtmosphere, ite_eq_right (by rw [h1]; decide), ite_eq_right (by simpa using h2)]

/-- A step from an offset is the step from the end of the atmosphere after it. -/
theorem rstep_skip {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum}
    {p0 p : Nat} (hs : skipAtmosphere false p0 (src.drop p0) = (p, src.drop p)) :
    rstep P src K prog p0 = rstep P src K prog p := by
  have h2 : skipAtmosphere false p (src.drop p) = (p, src.drop p) := by
    have := skip_idem (l := src.drop p0) (c := false) (p := p0)
    rw [hs] at this; exact this
  unfold rstep
  rw [hs, h2]

theorem Steps.skip {P : Profile} {src : List UInt8} {K K' : List RF} {prog prog' : List Datum}
    {p0 p p' : Nat} (hs : skipAtmosphere false p0 (src.drop p0) = (p, src.drop p))
    (h : Steps P src K prog p K' prog' p') (hp : p < p') : Steps P src K prog p0 K' prog' p' := by
  cases h with
  | refl => omega
  | next e h => exact .next (by rw [rstep_skip hs]; exact e) h

theorem Reaches.skip {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum}
    {p0 p : Nat} {r : Except ReadFault (List Datum)}
    (hs : skipAtmosphere false p0 (src.drop p0) = (p, src.drop p))
    (h : Reaches P src K prog p r) : Reaches P src K prog p0 r := by
  cases h with
  | stop e => exact .stop (by rw [rstep_skip hs]; exact e)
  | next e h => exact .next (by rw [rstep_skip hs]; exact e) h

theorem takeToken_append : ∀ (l : List UInt8), (takeToken l).1 ++ (takeToken l).2 = l
  | [] => rfl
  | c :: cs => by
    unfold takeToken
    by_cases h : isDelimiter c = true
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      show c :: ((takeToken cs).1 ++ (takeToken cs).2) = c :: cs
      rw [takeToken_append cs]

theorem takeToken_cons {c : UInt8} {cs : List UInt8} (h : isDelimiter c = false) :
    takeToken (c :: cs) = (c :: (takeToken cs).1, (takeToken cs).2) := by
  rw [takeToken.eq_2, ite_eq_right (by rw [h]; decide)]

theorem takeToken_rest (l : List UInt8) :
    (takeToken l).2 = l.drop (takeToken l).1.length := by
  have e := takeToken_append l
  generalize takeToken l = tr at e ⊢
  obtain ⟨t, r⟩ := tr
  simp only at e ⊢
  rw [← e, List.drop_left]

theorem takeToken_drop (src : List UInt8) (p : Nat) :
    (takeToken (src.drop p)).2 = src.drop (p + (takeToken (src.drop p)).1.length) := by
  rw [takeToken_rest, List.drop_drop]

theorem takeToken_length_le (l : List UInt8) : (takeToken l).1.length ≤ l.length := by
  have e := takeToken_append l
  have := congrArg List.length e
  rw [List.length_append] at this
  omega

/-- A string's result ends after its closing double quote. -/
theorem readString_ok : ∀ (n : Nat) (l : List UInt8), l.length ≤ n → ∀ (q : Nat) (acc : List UInt8)
    (d : Datum) (q' : Nat) (r : List UInt8), readString q l acc = .ok (d, q', r) →
    ∃ k, k < l.length ∧ q' = q + k + 1 ∧ r = l.drop (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro l hl q acc d q' r h
    cases l with
    | nil => simp [readString] at h
    | cons => simp at hl
  | succ n ih =>
    intro l hl q acc d q' r h
    rw [readString.eq_def] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨0, by simp, by omega, by rw [← h.2.2]; rfl⟩
    · simp at h
    · rename_i c cs
      split at h
      · obtain ⟨k, hk, e1, e2⟩ := ih cs (by simp at hl; omega) _ _ _ _ _ h
        exact ⟨k + 2, by simp; omega, by omega, by rw [e2]; rfl⟩
      · simp at h
    · rename_i c cs _ _ _
      split at h
      · simp at h
      · obtain ⟨k, hk, e1, e2⟩ := ih cs (by simp at hl; omega) _ _ _ _ _ h
        exact ⟨k + 1, by simp; omega, by omega, by rw [e2]; rfl⟩

/-- A character's result ends after its name. -/
theorem readChar_ok {q : Nat} {l : List UInt8} {d : Datum} {q' : Nat} {r : List UInt8}
    (h : readChar q l = .ok (d, q', r)) : ∃ k, k < l.length ∧ q' = q + k + 1 ∧ r = l.drop (k + 1) := by
  cases l with
  | nil => simp [readChar] at h
  | cons c cs =>
    have hlen := takeToken_length_le cs
    have hr := takeToken_rest cs
    simp only [readChar] at h
    split at h
    · simp at h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rename_i hm
        rw [List.isEmpty_iff] at hm
        refine ⟨0, by simp, by omega, ?_⟩
        rw [← h.2.2, hr, hm]; rfl
      · split at h
        · simp at h
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            refine ⟨(takeToken cs).1.length, by simp; omega, by omega, ?_⟩
            rw [← h.2.2, hr]; rfl
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              refine ⟨(takeToken cs).1.length, by simp; omega, by omega, ?_⟩
              rw [← h.2.2, hr]; rfl
            · simp at h

/-! ## The reference reader's functions by cases -/

/-- The datum after the atmosphere, at the offset `p` where the byte `c` begins `c :: rest`. -/
def dispatchD (f : Nat) (P : Profile) (p : Nat) (c : UInt8) (rest : List UInt8) :
    Except ReadFault (Datum × Nat × List UInt8) :=
  if c = 40 then readList f P (p + 1) rest []
  else if c = 41 then .error (.error .unexpectedClose p)
  else if c = 39 then abbreviated "quote" (readDatum f P (p + 1) rest)
  else if c = 96 then abbreviated "quasiquote" (readDatum f P (p + 1) rest)
  else if c = 44 ∧ rest.head? = some 64 then
    abbreviated "unquote-splicing" (readDatum f P (p + 2) rest.tail)
  else if c = 44 then abbreviated "unquote" (readDatum f P (p + 1) rest)
  else if c = 34 then readString (p + 1) rest []
  else if c = 35 then
    match rest with
    | [] => .error (.error .incomplete (p + 1))
    | e :: r =>
      if e = 40 then readVector f P (p + 2) r []
      else if e = 92 then readChar (p + 2) r
      else tokenRes P p (c :: rest) c
  else tokenRes P p (c :: rest) c

theorem readDatum_eq (f : Nat) (P : Profile) (p0 : Nat) (input : List UInt8) :
    readDatum (f + 1) P p0 input =
      match (skipAtmosphere false p0 input).2 with
      | [] => .error (.error .incomplete (skipAtmosphere false p0 input).1)
      | c :: rest => dispatchD f P (skipAtmosphere false p0 input).1 c rest := by
  rw [readDatum]
  generalize skipAtmosphere false p0 input = s
  obtain ⟨p, bs⟩ := s
  dsimp only
  split <;> (unfold dispatchD tokenRes; simp_all)
  · rename_i rest hr
    intro h
    cases rest with
    | nil => simp at h
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact absurd rfl (hr xs)
  · rename_i c rest h40 h41 h39 h96 h44 h34 h35a h35b h35c
    by_cases hc : c = 35
    · subst hc
      cases rest with
      | nil => exact absurd rfl (h35c rfl)
      | cons e r =>
        have he1 : e ≠ 40 := fun he => h35a r rfl (by rw [he])
        have he2 : e ≠ 92 := fun he => h35b r rfl (by rw [he])
        simp [he1, he2]
    · simp [hc]

/-- The list after a dot and the datum that follows it, as `readList` ends it. -/
def dotTail (acc : List Datum) (r : Except ReadFault (Datum × Nat × List UInt8)) :
    Except ReadFault (Datum × Nat × List UInt8) :=
  match r with
  | .error f => .error f
  | .ok (tail, p', rest) =>
    let (q, cs) := skipAtmosphere false p' rest
    match cs with
    | [] => .error (.error .incomplete q)
    | 41 :: after => .ok (Datum.ofList acc.reverse tail, q + 1, after)
    | _ => .error (.error .badDot q)

theorem readList_cons {f : Nat} {P : Profile} {p0 p : Nat} {input : List UInt8} {c : UInt8}
    {rest : List UInt8} {acc : List Datum}
    (hs : skipAtmosphere false p0 input = (p, c :: rest)) :
    readList (f + 1) P p0 input acc =
      if c = 41 then .ok (Datum.list acc.reverse, p + 1, rest)
      else if atDot (c :: rest) = true then
        (if acc.isEmpty then .error (.error .badDot p)
         else dotTail acc (readDatum f P (p + 1) rest))
      else match readDatum f P p (c :: rest) with
        | .error f => .error f
        | .ok (d, p', rest) => readList f P p' rest (d :: acc) := by
  rw [readList, hs]
  dsimp only
  split
  · rename_i h; cases h
  · rename_i h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  · rename_i h41
    have hc : c ≠ 41 := fun e => h41 rest (by rw [e])
    rw [ite_eq_right hc]
    rfl

theorem readVector_cons {f : Nat} {P : Profile} {p0 p : Nat} {input : List UInt8} {c : UInt8}
    {rest : List UInt8} {acc : List Datum}
    (hs : skipAtmosphere false p0 input = (p, c :: rest)) :
    readVector (f + 1) P p0 input acc =
      if c = 41 then .ok (.vec (Datum.list acc.reverse), p + 1, rest)
      else if atDot (c :: rest) = true then .error (.error .badDot p)
      else match readDatum f P p (c :: rest) with
        | .error f => .error f
        | .ok (d, p', rest) => readVector f P p' rest (d :: acc) := by
  rw [readVector, hs]
  dsimp only
  split
  · rename_i h; cases h
  · rename_i h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  · rename_i h41
    have hc : c ≠ 41 := fun e => h41 rest (by rw [e])
    rw [ite_eq_right hc]
    rfl

theorem readAll_cons {f : Nat} {P : Profile} {p0 p : Nat} {input : List UInt8} {c : UInt8}
    {rest : List UInt8} {acc : List Datum}
    (hs : skipAtmosphere false p0 input = (p, c :: rest)) :
    readAll (f + 1) P p0 input acc =
      if c = 41 then .error (.error .unexpectedClose p)
      else match readDatum f P p (c :: rest) with
        | .error f => .error f
        | .ok (d, p', rest) => readAll f P p' rest (d :: acc) := by
  rw [readAll, hs]
  dsimp only
  split
  · rename_i h; cases h
  · rename_i h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  · rename_i h41
    have hc : c ≠ 41 := fun e => h41 rest (by rw [e])
    rw [ite_eq_right hc]
    rfl

/-! ## The reference reader reaches the steps' result -/

/-- Whether the frame on top closes at `)`: a list or a vector. -/
def closesTop : List RF → Bool
  | .lst _ :: _ => true
  | .tl .. :: _ => true
  | .vec _ :: _ => true
  | _ => false

/-- Whether the frame on top takes a dot: a list with an element before its dot. -/
def dotsTop : List RF → Bool
  | .lst (_ :: _) :: _ => true
  | _ => false

/-- The frames above which `readDatum` reads the input `bs` after the atmosphere: no list after the
datum that follows its dot on top, a frame when the input is empty, no list or vector on top when
the input begins with `)`, and no list with an element on top when it begins with a dot. -/
def DatumCtx (K : List RF) (bs : List UInt8) : Prop :=
  topTl K = false ∧ (bs = [] → K ≠ []) ∧ (bs.head? = some 41 → closesTop K = false) ∧
    (atDot bs = true → dotsTop K = false)

/-- The steps of a function of the reference reader from the configuration of the frames `K0` at
`p0`: its datum, at an offset after `p0` with the program's bytes after it, delivered to the frames
`K`, or its error at the end of the steps. -/
def DRes (P : Profile) (src : List UInt8) (K0 K : List RF) (prog : List Datum) (p0 : Nat) :
    Except ReadFault (Datum × Nat × List UInt8) → Prop
  | .ok (d, p', rest) => p0 < p' ∧ p' ≤ src.length ∧ rest = src.drop p' ∧
      Steps P src K0 prog p0 (deliverR K prog d).1 (deliverR K prog d).2 p'
  | .error e => Reaches P src K0 prog p0 (.error e)

theorem DRes.pre {P : Profile} {src : List UInt8} {K0 K1 K : List RF} {prog : List Datum}
    {p0 p1 : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (e : rstep P src K0 prog p0 = .next K1 prog p1) (hp : p0 < p1)
    (h : DRes P src K1 K prog p1 r) : DRes P src K0 K prog p0 r := by
  match r, h with
  | .ok (d, p', rest), ⟨h1, h2, h3, h4⟩ => exact ⟨by omega, h2, h3, .next e h4⟩
  | .error f, h => exact .next e h

theorem DRes.skip {P : Profile} {src : List UInt8} {K0 K : List RF} {prog : List Datum}
    {p0 p : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (hs : skipAtmosphere false p0 (src.drop p0) = (p, src.drop p)) (hp : p0 ≤ p)
    (h : DRes P src K0 K prog p r) : DRes P src K0 K prog p0 r := by
  match r, h with
  | .ok (d, p', rest), ⟨h1, h2, h3, h4⟩ => exact ⟨by omega, h2, h3, h4.skip hs h1⟩
  | .error f, h => exact Reaches.skip hs h

theorem DRes.abb {P : Profile} {src : List UInt8} {K0 K : List RF} {prog : List Datum}
    {p0 : Nat} {s : String} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (h : DRes P src K0 (.abb s :: K) prog p0 r) : DRes P src K0 K prog p0 (abbreviated s r) := by
  match r, h with
  | .ok (d, p', rest), h => exact h
  | .error f, h => exact h

/-- A function's result that one step delivers. -/
theorem DRes.ofRes {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum}
    {p0 : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (e : rstep P src K prog p0 = ofRes K prog r)
    (hok : ∀ d p' rest, r = .ok (d, p', rest) → p0 < p' ∧ p' ≤ src.length ∧ rest = src.drop p') :
    DRes P src K K prog p0 r := by
  match r, hok with
  | .ok (d, p', rest), hok =>
    obtain ⟨h1, h2, h3⟩ := hok d p' rest rfl
    exact ⟨h1, h2, h3, .one e⟩
  | .error f, _ => exact .stop e

/-- `readDatum` from every offset with enough fuel. -/
def DSpec (P : Profile) (src : List UInt8) (f : Nat) : Prop :=
  ∀ K prog p0, p0 ≤ src.length → 2 * (src.length - p0) + 1 ≤ f →
    DatumCtx K (skipAtmosphere false p0 (src.drop p0)).2 →
    DRes P src K K prog p0 (readDatum f P p0 (src.drop p0))

/-- `readList` from every offset with enough fuel. -/
def LSpec (P : Profile) (src : List UInt8) (f : Nat) : Prop :=
  ∀ K prog p0 acc, p0 ≤ src.length → 2 * (src.length - p0) + 2 ≤ f →
    DRes P src (.lst acc :: K) K prog p0 (readList f P p0 (src.drop p0) acc)

/-- `readVector` from every offset with enough fuel. -/
def VSpec (P : Profile) (src : List UInt8) (f : Nat) : Prop :=
  ∀ K prog p0 acc, p0 ≤ src.length → 2 * (src.length - p0) + 2 ≤ f →
    DRes P src (.vec acc :: K) K prog p0 (readVector f P p0 (src.drop p0) acc)

theorem skip_here {src : List UInt8} {p0 p : Nat}
    (hs : skipAtmosphere false p0 (src.drop p0) = (p, src.drop p)) :
    skipAtmosphere false p (src.drop p) = (p, src.drop p) := by
  have := skip_idem (l := src.drop p0) (c := false) (p := p0)
  rw [hs] at this; exact this

theorem drop_succ {src : List UInt8} {p : Nat} {c : UInt8} {rest : List UInt8}
    (hb : src.drop p = c :: rest) : src.drop (p + 1) = rest ∧ p < src.length := by
  refine ⟨by rw [← List.drop_drop, hb]; rfl, ?_⟩
  by_contra h
  rw [List.drop_eq_nil_of_le (by omega)] at hb
  cases hb

/-- A token's datum ends after the token. -/
theorem tokenRes_ok {P : Profile} {src : List UInt8} {p : Nat} {c : UInt8} {rest : List UInt8}
    (hb : src.drop p = c :: rest) (hc : isDelimiter c = false) {d : Datum} {p' : Nat}
    {r : List UInt8} (h : tokenRes P p (c :: rest) c = .ok (d, p', r)) :
    p < p' ∧ p' ≤ src.length ∧ r = src.drop p' := by
  unfold tokenRes at h
  generalize (if c == 35 then readHash P p (takeToken (c :: rest)).1
    else readAtom P p (takeToken (c :: rest)).1) = x at h
  cases x with
  | error => cases h
  | ok d' =>
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hl := takeToken_length_le (src.drop p)
    rw [List.length_drop, hb] at hl
    have hlen : (takeToken (c :: rest)).1.length = (takeToken rest).1.length + 1 := by
      rw [takeToken_cons hc]; rfl
    refine ⟨by omega, by omega, ?_⟩
    have := takeToken_drop src p
    rw [hb] at this
    exact this

theorem readString_res {src : List UInt8} {p : Nat} {rest : List UInt8}
    (hb : src.drop (p + 1) = rest) {d : Datum} {p' : Nat} {r : List UInt8}
    (h : readString (p + 1) rest [] = .ok (d, p', r)) :
    p < p' ∧ p' ≤ src.length ∧ r = src.drop p' := by
  obtain ⟨k, hk, e1, e2⟩ := readString_ok rest.length rest le_rfl _ _ _ _ _ h
  rw [← hb, List.length_drop] at hk
  refine ⟨by omega, by omega, ?_⟩
  rw [e2, ← hb, List.drop_drop, e1, show p + 1 + (k + 1) = p + 1 + k + 1 by omega]

theorem readChar_res {src : List UInt8} {p : Nat} {r0 : List UInt8}
    (hb : src.drop (p + 2) = r0) {d : Datum} {p' : Nat} {r : List UInt8}
    (h : readChar (p + 2) r0 = .ok (d, p', r)) :
    p < p' ∧ p' ≤ src.length ∧ r = src.drop p' := by
  obtain ⟨k, hk, e1, e2⟩ := readChar_ok h
  rw [← hb, List.length_drop] at hk
  refine ⟨by omega, by omega, ?_⟩
  rw [e2, ← hb, List.drop_drop, e1, show p + 2 + (k + 1) = p + 2 + k + 1 by omega]

theorem not_tl {K : List RF} (h : topTl K = false) (c : UInt8) : ¬ (topTl K = true ∧ c ≠ 41) := by
  rw [h]; simp

theorem dspec_succ {P : Profile} {src : List UInt8} {f : Nat} (hD : DSpec P src f)
    (hL : LSpec P src f) (hV : VSpec P src f) : DSpec P src (f + 1) := by
  intro K prog p0 hp0 hf hctx
  obtain ⟨p, h1, h2, hs⟩ := skip_drop src hp0
  rw [hs] at hctx
  obtain ⟨htl, hnil, hclose, hdot⟩ := hctx
  simp only at hnil hclose hdot
  rw [readDatum_eq, hs]
  dsimp only
  have hs' := skip_here hs
  refine DRes.skip hs h1 ?_
  cases hb : src.drop p with
  | nil =>
    refine Reaches.stop ?_
    have hst0 : skipAtmosphere false p (src.drop p) = (p, []) := by rw [hs', hb]
    rw [rstep_nil hst0, ite_eq_right (hnil hb)]
  | cons c rest =>
    dsimp only
    have hst : skipAtmosphere false p (src.drop p) = (p, c :: rest) := by rw [hs', hb]
    have hr : ∀ K', rstep P src K' prog p = rbody P K' prog p c rest :=
      fun K' => rstep_cons hst
    obtain ⟨hdr, hpl⟩ := drop_succ hb
    have hwc : isWhite c = false ∧ c ≠ 59 := by
      rcases skip_stop (src.drop p) false p with e | ⟨x, r, e, hw, h59⟩
      · rw [hst] at e; cases e
      · rw [hst] at e
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact ⟨hw, h59⟩
    obtain ⟨hw, h59⟩ := hwc
    rw [hb] at hclose hdot
    unfold dispatchD
    by_cases c40 : c = 40
    · subst c40
      rw [ite_eq_left rfl]
      have e1 : rstep P src K prog p = .next (.lst [] :: K) prog (p + 1) := by
        rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_left rfl]
      refine DRes.pre e1 (by omega) ?_
      exact hL K prog (p + 1) [] (by omega) (by omega) |> (hdr ▸ ·)
    rw [ite_eq_right c40]
    by_cases c41 : c = 41
    · subst c41
      rw [ite_eq_left rfl]
      refine Reaches.stop ?_
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right (by decide), ite_eq_left rfl]
      unfold closeR
      have hc := hclose (by rfl)
      rcases K with _ | ⟨_ | _ | _ | _ | _, K'⟩ <;> first | rfl | simp [closesTop] at hc
    rw [ite_eq_right c41]
    have hab : ∀ (s : String) (q : Nat), p < q → q ≤ src.length →
        rstep P src K prog p = .next (.abb s :: K) prog q →
        DRes P src K K prog p (abbreviated s (readDatum f P q (src.drop q))) := by
      intro s q hq hql e1
      refine DRes.pre e1 hq (DRes.abb ?_)
      refine hD (.abb s :: K) prog q hql (by omega) ⟨rfl, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩
    by_cases c39 : c = 39
    · subst c39
      rw [ite_eq_left rfl, ← hdr]
      refine hab "quote" (p + 1) (by omega) (by omega) ?_
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
    rw [ite_eq_right c39]
    by_cases c96 : c = 96
    · subst c96
      rw [ite_eq_left rfl, ← hdr]
      refine hab "quasiquote" (p + 1) (by omega) (by omega) ?_
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
    rw [ite_eq_right c96]
    by_cases c44 : c = 44 ∧ rest.head? = some 64
    · obtain ⟨rfl, h64⟩ := c44
      rw [ite_eq_left ⟨rfl, h64⟩]
      cases rest with
      | nil => cases h64
      | cons y r' =>
        simp only [List.head?_cons, Option.some.injEq] at h64
        subst h64
        obtain ⟨hdr2, hpl2⟩ := drop_succ hdr
        have hq : src.drop (p + 2) = r' := hdr2
        rw [List.tail_cons, ← hq]
        refine hab "unquote-splicing" (p + 2) (by omega) (by omega) ?_
        rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left ⟨rfl, rfl⟩]
    rw [ite_eq_right c44]
    by_cases c44' : c = 44
    · subst c44'
      rw [ite_eq_left rfl, ← hdr]
      refine hab "unquote" (p + 1) (by omega) (by omega) ?_
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right c44, ite_eq_left rfl]
    rw [ite_eq_right c44']
    have hpre : ∀ (y : Out), rbody P K prog p c rest = y → c ≠ 34 → c ≠ 35 → rstep P src K prog p =
        (if atDot (c :: rest) = true then dotR K prog p else ofRes K prog (tokenRes P p (c :: rest) c)) := by
      intro y _ h34 h35
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right c40, ite_eq_right c41,
        ite_eq_right c39, ite_eq_right c96, ite_eq_right c44, ite_eq_right c44', ite_eq_right h34,
        ite_eq_right h35]
    by_cases c34 : c = 34
    · subst c34
      rw [ite_eq_left rfl]
      refine DRes.ofRes ?_ fun d p' r' h => readString_res hdr h
      rw [hr]; unfold rbody; rw [ite_eq_right (not_tl htl _), ite_eq_right c40, ite_eq_right c41,
        ite_eq_right c39, ite_eq_right c96, ite_eq_right c44, ite_eq_right c44', ite_eq_left rfl]
    rw [ite_eq_right c34]
    have hdel : isDelimiter c = false := by
      unfold isDelimiter
      simp [hw, c40, c41, c34, h59]
    by_cases c35 : c = 35
    · subst c35
      rw [ite_eq_left rfl]
      have hr35 : rstep P src K prog p = rbody P K prog p 35 rest := hr K
      unfold rbody at hr35
      rw [ite_eq_right (not_tl htl _), ite_eq_right c40, ite_eq_right c41,
        ite_eq_right c39, ite_eq_right c96, ite_eq_right c44, ite_eq_right c44', ite_eq_right c34,
        ite_eq_left rfl] at hr35
      clear hpre hr
      cases rest with
      | nil => exact Reaches.stop hr35
      | cons y r' =>
        dsimp only at hr35 ⊢
        obtain ⟨hdr2, hpl2⟩ := drop_succ hdr
        by_cases y40 : y = 40
        · subst y40
          rw [ite_eq_left rfl] at hr35 ⊢
          refine DRes.pre hr35 (by omega) ?_
          have := hV K prog (p + 2) [] (by omega) (by omega)
          rwa [hdr2] at this
        rw [ite_eq_right y40] at hr35 ⊢
        by_cases y92 : y = 92
        · subst y92
          rw [ite_eq_left rfl] at hr35 ⊢
          exact DRes.ofRes hr35 fun d p' r'' h => readChar_res hdr2 h
        rw [ite_eq_right y92] at hr35 ⊢
        exact DRes.ofRes hr35 fun d p' r'' h => tokenRes_ok hb hdel h
    rw [ite_eq_right c35]
    have hst2 := hpre _ rfl c34 c35
    by_cases hd : atDot (c :: rest) = true
    · rw [ite_eq_left hd] at hst2
      have hx : c = 46 := by
        cases rest with
        | nil => unfold atDot at hd; split at hd <;> simp_all
        | cons => unfold atDot at hd; split at hd <;> simp_all
      subst hx
      have hds := hdot hd
      have htk : (takeToken (46 :: rest)).1 = [46] := by
        rw [takeToken_cons (by decide)]
        cases rest with
        | nil => rfl
        | cons z zs =>
          have hz : isDelimiter z = true := by unfold atDot at hd; simpa using hd
          unfold takeToken; rw [ite_eq_left hz]
      have hat : readAtom P p [46] = .error (.error .badDot p) := by
        simp [readAtom, firstBad, isBadByte, isWhite]
      have : tokenRes P p (46 :: rest) 46 = .error (.error .badDot p) := by
        unfold tokenRes
        rw [htk, ite_eq_right (by decide), hat]
        rfl
      rw [this]
      refine Reaches.stop ?_
      rw [hst2]
      unfold dotR
      rcases K with _ | ⟨_ | _ | _ | _ | _, K'⟩
      · rfl
      · rename_i acc
        cases acc with
        | nil => rfl
        | cons => simp [dotsTop] at hds
      all_goals rfl
    · rw [ite_eq_right hd] at hst2
      exact DRes.ofRes hst2 fun d p' r'' h => tokenRes_ok hb hdel h

theorem DRes.steps {P : Profile} {src : List UInt8} {K0 K1 K : List RF} {prog prog1 : List Datum}
    {p0 p1 : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (e : Steps P src K0 prog p0 K1 prog1 p1) (hp : p0 ≤ p1)
    (h : DRes P src K1 K prog1 p1 r) (hprog : prog1 = prog) : DRes P src K0 K prog p0 r := by
  subst hprog
  match r, h with
  | .ok (d, p', rest), ⟨h1, h2, h3, h4⟩ => exact ⟨by omega, h2, h3, e.trans h4⟩
  | .error f, h => exact e.reaches h

/-- The byte after the atmosphere starts no atmosphere. -/
theorem head_ok {src : List UInt8} {p q : Nat} {c : UInt8} {rest : List UInt8}
    (hst : skipAtmosphere false p (src.drop p) = (q, c :: rest)) : isWhite c = false ∧ c ≠ 59 := by
  rcases skip_stop (src.drop p) false p with e | ⟨x, r, e, hw, h59⟩
  · rw [hst] at e; cases e
  · rw [hst] at e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨hw, h59⟩

theorem atDot_head {c : UInt8} {rest : List UInt8} (hd : atDot (c :: rest) = true) : c = 46 := by
  cases rest with
  | nil => unfold atDot at hd; split at hd <;> simp_all
  | cons => unfold atDot at hd; split at hd <;> simp_all

theorem ctx_cons {src : List UInt8} {p : Nat} {c : UInt8} {rest : List UInt8} {K : List RF}
    (hs' : skipAtmosphere false p (src.drop p) = (p, src.drop p)) (hb : src.drop p = c :: rest)
    (c41 : c ≠ 41) (hd : ¬ atDot (c :: rest) = true) (ht : topTl K = false) :
    DatumCtx K (skipAtmosphere false p (src.drop p)).2 := by
  rw [hs', hb]
  refine ⟨ht, fun h => absurd h (List.cons_ne_nil _ _), fun h => ?_, fun h => absurd h hd⟩
  simp only [List.head?_cons, Option.some.injEq] at h
  exact absurd h c41

/-- The end of a list after its dot and the datum that follows it. -/
theorem dotTail_res {P : Profile} {src : List UInt8} {K : List RF} {prog : List Datum}
    {acc : List Datum} {p0 : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (h : DRes P src (.dot acc :: K) (.dot acc :: K) prog p0 r) :
    DRes P src (.dot acc :: K) K prog p0 (dotTail acc r) := by
  match r, h with
  | .error e, h => exact h
  | .ok (tl, p', rest'), ⟨hp1, hp2, hp3, hsteps⟩ =>
    unfold dotTail
    obtain ⟨q, hq1, hq2, hsq⟩ := skip_drop src hp2
    dsimp only
    rw [hp3, hsq]
    cases hq : src.drop q with
    | nil =>
      exact hsteps.reaches (Reaches.stop (by
        rw [rstep_nil (by rw [hsq, hq])]
        simp [deliverR]))
    | cons c' rest'' =>
      have hst' : skipAtmosphere false p' (src.drop p') = (q, c' :: rest'') := by rw [hsq, hq]
      obtain ⟨hdq, hql⟩ := drop_succ hq
      by_cases c41 : c' = 41
      · subst c41
        refine ⟨by omega, by omega, hdq.symm, hsteps.trans (.one ?_)⟩
        rw [rstep_cons hst']
        unfold rbody
        rw [ite_eq_right (by simp), ite_eq_right (by decide), ite_eq_left rfl]
        rfl
      · have e : (match c' :: rest'' with
            | [] => (Except.error (.error .incomplete q) : Except ReadFault (Datum × Nat × List UInt8))
            | 41 :: after => .ok (Datum.ofList acc.reverse tl, q + 1, after)
            | _ => .error (.error .badDot q)) = .error (.error .badDot q) := by
          split
          · rename_i h; cases h
          · rename_i h; exact absurd (List.cons.inj h).1 c41
          · rfl
        rw [e]
        refine hsteps.reaches (Reaches.stop ?_)
        rw [rstep_cons hst']
        unfold rbody
        rw [ite_eq_left ⟨rfl, c41⟩]

theorem lspec_succ {P : Profile} {src : List UInt8} {f : Nat} (hD : DSpec P src f)
    (hL : LSpec P src f) : LSpec P src (f + 1) := by
  intro K prog p0 acc hp0 hf
  obtain ⟨p, h1, h2, hs⟩ := skip_drop src hp0
  have hs' := skip_here hs
  refine DRes.skip hs h1 ?_
  cases hb : src.drop p with
  | nil =>
    have e : readList (f + 1) P p0 (src.drop p0) acc = .error (.error .incomplete p) := by
      rw [readList, hs, hb]
    rw [e]
    refine Reaches.stop ?_
    rw [rstep_nil (by rw [hs', hb])]
    simp
  | cons c rest =>
    have hst : skipAtmosphere false p (src.drop p) = (p, c :: rest) := by rw [hs', hb]
    have hs0 : skipAtmosphere false p0 (src.drop p0) = (p, c :: rest) := by rw [hs, hb]
    rw [readList_cons hs0]
    have hr : ∀ K', rstep P src K' prog p = rbody P K' prog p c rest := fun K' => rstep_cons hst
    obtain ⟨hdr, hpl⟩ := drop_succ hb
    by_cases c41 : c = 41
    · subst c41
      rw [ite_eq_left rfl]
      refine ⟨by omega, by omega, hdr.symm, .one ?_⟩
      rw [hr]
      unfold rbody
      rw [ite_eq_right (by simp [topTl]), ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    rw [ite_eq_right c41]
    by_cases hd : atDot (c :: rest) = true
    · rw [ite_eq_left hd]
      have hx : c = 46 := atDot_head hd
      subst hx
      have hstep : rstep P src (.lst acc :: K) prog p = dotR (.lst acc :: K) prog p := by
        rw [hr]
        unfold rbody
        rw [ite_eq_right (by simp [topTl]), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (fun h => absurd h.1 (by decide)),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left hd]
      cases acc with
      | nil =>
        rw [ite_eq_left (show ([] : List Datum).isEmpty = true from rfl)]
        exact Reaches.stop (by rw [hstep]; rfl)
      | cons a acc' =>
        rw [ite_eq_right (by simp)]
        have e1 : rstep P src (.lst (a :: acc') :: K) prog p =
            .next (.dot (a :: acc') :: K) prog (p + 1) := by rw [hstep]; rfl
        refine DRes.pre e1 (by omega) (dotTail_res ?_)
        have hd' := hD (.dot (a :: acc') :: K) prog (p + 1) (by omega) (by omega)
          ⟨rfl, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩
        rwa [hdr] at hd'
    · rw [ite_eq_right hd]
      have hd' := hD (.lst acc :: K) prog p h2 (by omega)
        (ctx_cons hs' hb c41 hd rfl)
      rw [hb] at hd'
      generalize readDatum f P p (c :: rest) = r at hd' ⊢
      match r, hd' with
      | .error e, hd' => exact hd'
      | .ok (d, p', rest'), ⟨hp1, hp2, hp3, hsteps⟩ =>
        dsimp only
        have hl := hL K prog p' (d :: acc) hp2 (by omega)
        rw [← hp3] at hl
        exact DRes.steps hsteps (by omega) hl rfl

theorem vspec_succ {P : Profile} {src : List UInt8} {f : Nat} (hD : DSpec P src f)
    (hV : VSpec P src f) : VSpec P src (f + 1) := by
  intro K prog p0 acc hp0 hf
  obtain ⟨p, h1, h2, hs⟩ := skip_drop src hp0
  have hs' := skip_here hs
  refine DRes.skip hs h1 ?_
  cases hb : src.drop p with
  | nil =>
    have e : readVector (f + 1) P p0 (src.drop p0) acc = .error (.error .incomplete p) := by
      rw [readVector, hs, hb]
    rw [e]
    refine Reaches.stop ?_
    rw [rstep_nil (by rw [hs', hb])]
    simp
  | cons c rest =>
    have hst : skipAtmosphere false p (src.drop p) = (p, c :: rest) := by rw [hs', hb]
    have hs0 : skipAtmosphere false p0 (src.drop p0) = (p, c :: rest) := by rw [hs, hb]
    rw [readVector_cons hs0]
    have hr : ∀ K', rstep P src K' prog p = rbody P K' prog p c rest := fun K' => rstep_cons hst
    obtain ⟨hdr, hpl⟩ := drop_succ hb
    by_cases c41 : c = 41
    · subst c41
      rw [ite_eq_left rfl]
      refine ⟨by omega, by omega, hdr.symm, .one ?_⟩
      rw [hr]
      unfold rbody
      rw [ite_eq_right (by simp [topTl]), ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    rw [ite_eq_right c41]
    by_cases hd : atDot (c :: rest) = true
    · rw [ite_eq_left hd]
      have hx : c = 46 := atDot_head hd
      subst hx
      refine Reaches.stop ?_
      rw [hr]
      unfold rbody
      rw [ite_eq_right (by simp [topTl]), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (fun h => absurd h.1 (by decide)),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left hd]
      rfl
    · rw [ite_eq_right hd]
      have hd' := hD (.vec acc :: K) prog p h2 (by omega)
        (ctx_cons hs' hb c41 hd rfl)
      rw [hb] at hd'
      generalize readDatum f P p (c :: rest) = r at hd' ⊢
      match r, hd' with
      | .error e, hd' => exact hd'
      | .ok (d, p', rest'), ⟨hp1, hp2, hp3, hsteps⟩ =>
        dsimp only
        have hl := hV K prog p' (d :: acc) hp2 (by omega)
        rw [← hp3] at hl
        exact DRes.steps hsteps (by omega) hl rfl

/-- `readDatum`, `readList`, and `readVector` for every fuel. -/
theorem reads (P : Profile) (src : List UInt8) : ∀ f, DSpec P src f ∧ LSpec P src f ∧ VSpec P src f
  | 0 => ⟨fun _ _ _ _ hf _ => absurd hf (by omega), fun _ _ _ _ _ hf => absurd hf (by omega),
      fun _ _ _ _ _ hf => absurd hf (by omega)⟩
  | f + 1 => by
    obtain ⟨hD, hL, hV⟩ := reads P src f
    exact ⟨dspec_succ hD hL hV, lspec_succ hD hL, vspec_succ hD hV⟩

/-- `readAll` from an offset with enough fuel reaches the steps' result. -/
theorem readAll_reaches {P : Profile} {src : List UInt8} : ∀ (f : Nat) (acc : List Datum) (p0 : Nat),
    p0 ≤ src.length → 2 * (src.length - p0) + 2 ≤ f →
    Reaches P src [] acc p0 (readAll f P p0 (src.drop p0) acc)
  | 0, _, _, _, hf => absurd hf (by omega)
  | f + 1, acc, p0, hp0, hf => by
    obtain ⟨p, h1, h2, hs⟩ := skip_drop src hp0
    have hs' := skip_here hs
    refine Reaches.skip hs ?_
    cases hb : src.drop p with
    | nil =>
      have e : readAll (f + 1) P p0 (src.drop p0) acc = .ok acc.reverse := by
        rw [readAll, hs, hb]
      rw [e]
      exact Reaches.stop (by rw [rstep_nil (by rw [hs', hb])]; simp)
    | cons c rest =>
      have hst : skipAtmosphere false p (src.drop p) = (p, c :: rest) := by rw [hs', hb]
      have hs0 : skipAtmosphere false p0 (src.drop p0) = (p, c :: rest) := by rw [hs, hb]
      rw [readAll_cons hs0]
      by_cases c41 : c = 41
      · subst c41
        rw [ite_eq_left rfl]
        refine Reaches.stop ?_
        rw [rstep_cons hst]
        unfold rbody
        rw [ite_eq_right (by simp [topTl]), ite_eq_right (by decide), ite_eq_left rfl]
        rfl
      rw [ite_eq_right c41]
      have hd' := (reads P src f).1 [] acc p h2 (by omega) (by
        rw [hs', hb]; exact ⟨rfl, fun h => absurd h (List.cons_ne_nil _ _), fun _ => rfl, fun _ => rfl⟩)
      rw [hb] at hd'
      generalize readDatum f P p (c :: rest) = r at hd' ⊢
      match r, hd' with
      | .error e, hd' => exact hd'
      | .ok (d, p', rest'), ⟨hp1, hp2, hp3, hsteps⟩ =>
        dsimp only
        have hl := readAll_reaches (P := P) f (d :: acc) p' hp2 (by omega)
        rw [← hp3] at hl
        exact hsteps.reaches hl

/-- The steps from the empty configuration at offset 0 reach the result of `readProgram`. -/
theorem readProgram_reaches (P : Profile) (src : List UInt8) :
    Reaches P src [] [] 0 (readProgram P src) := by
  have := readAll_reaches (P := P) (src := src) (2 * src.length + 2) [] 0 (by omega) (by omega)
  rwa [List.drop_zero] at this

/-! ## The frames' shape -/

/-- No frame below the top is a list after the datum that follows its dot. -/
def WF (K : List RF) : Prop := ∀ f ∈ K.tail, topTl [f] = false

theorem deliverR_wf : ∀ {K : List RF} {prog : List Datum} {d : Datum}, WF K →
    WF (deliverR K prog d).1
  | [], _, _, _ => by intro f hf; simp [deliverR] at hf
  | .abb s :: K, prog, d, h => by
    rw [deliverR]
    exact deliverR_wf fun f hf => h f (List.mem_of_mem_tail (by simpa using hf))
  | .dot acc :: K, _, _, h => h
  | .lst acc :: K, _, _, h => h
  | .vec acc :: K, _, _, h => h
  | .tl acc e :: K, _, _, h => h

theorem wf_tail {fr : RF} {K : List RF} (h : WF (fr :: K)) : WF K :=
  fun f hf => h f (List.mem_of_mem_tail hf)

theorem topTl_cons (f : RF) (K K' : List RF) : topTl (f :: K) = topTl (f :: K') := by
  cases f <;> rfl

theorem wf_push {fr : RF} {K : List RF} (h : WF K) (ht : topTl K = false) : WF (fr :: K) := by
  intro f hf
  simp only [List.tail_cons] at hf
  cases K with
  | nil => simp at hf
  | cons g K =>
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [topTl_cons f [] K]; exact ht
    · exact h f hf

theorem wf_top {fr : RF} {K : List RF} (h : WF (fr :: K)) : topTl K = false := by
  cases K with
  | nil => rfl
  | cons g K => rw [topTl_cons g K []]; exact h g (by simp)

/-- A step keeps the frames' shape. -/
theorem rstep_wf {P : Profile} {src : List UInt8} {K K' : List RF} {prog prog' : List Datum}
    {p p' : Nat} (hw : WF K) (e : rstep P src K prog p = .next K' prog' p') : WF K' := by
  unfold rstep at e
  split at e
  · split at e <;> cases e
  · rename_i c rest _
    unfold rbody at e
    have hofRes : ∀ r, ofRes K prog r = .next K' prog' p' → WF K' := by
      intro r h
      match r, h with
      | .ok (d, q, _), h =>
        unfold ofRes ofDeliver at h
        cases h
        exact deliverR_wf hw
    by_cases h1 : topTl K = true ∧ c ≠ 41
    · rw [ite_eq_left h1] at e; cases e
    rw [ite_eq_right h1] at e
    have ht : c ≠ 41 → topTl K = false := fun hc => by
      cases e' : topTl K
      · rfl
      · exact absurd ⟨e', hc⟩ h1
    by_cases c40 : c = 40
    · rw [ite_eq_left c40] at e; cases e; exact wf_push hw (ht (by rw [c40]; decide))
    rw [ite_eq_right c40] at e
    by_cases c41 : c = 41
    · rw [ite_eq_left c41] at e
      unfold closeR at e
      split at e
      all_goals first
        | (unfold ofDeliver at e; cases e; exact deliverR_wf (wf_tail hw))
        | cases e
    rw [ite_eq_right c41] at e
    have ht' := ht c41
    by_cases c39 : c = 39
    · rw [ite_eq_left c39] at e; cases e; exact wf_push hw ht'
    rw [ite_eq_right c39] at e
    by_cases c96 : c = 96
    · rw [ite_eq_left c96] at e; cases e; exact wf_push hw ht'
    rw [ite_eq_right c96] at e
    by_cases c44 : c = 44 ∧ rest.head? = some 64
    · rw [ite_eq_left c44] at e; cases e; exact wf_push hw ht'
    rw [ite_eq_right c44] at e
    by_cases c44' : c = 44
    · rw [ite_eq_left c44'] at e; cases e; exact wf_push hw ht'
    rw [ite_eq_right c44'] at e
    by_cases c34 : c = 34
    · rw [ite_eq_left c34] at e; exact hofRes _ e
    rw [ite_eq_right c34] at e
    by_cases c35 : c = 35
    · rw [ite_eq_left c35] at e
      split at e
      · cases e
      · split at e
        · cases e; exact wf_push hw ht'
        · split at e
          · exact hofRes _ e
          · exact hofRes _ e
    rw [ite_eq_right c35] at e
    split at e
    · unfold dotR at e
      split at e
      · cases e; exact wf_push (wf_tail hw) (wf_top hw)
      · cases e
    · exact hofRes _ e

end ReadM

end Demos.Scheme.Refinement
