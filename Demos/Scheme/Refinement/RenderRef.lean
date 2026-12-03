module

public import Demos.Scheme.Semantics.Expand
public import Demos.Scheme.Semantics.Read

@[expose] public section

/-! Two facts of the reference alone that the end of a run needs.  The keyword that a syntax error
of `expandTop` names is one of the 20 keywords (`expandTop_synKw`), so that the machine's table
holds its spelling.  The offset of a read error of `readProgram` is at most the length of the
text (`readProgram_offset`), so that the machine's irritant word holds it and the machine writes
its digits. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Datum Sym SyntaxError ReadError ReadFault keywords)

/-- The keyword that a syntax error names, if it names one, is one of the 20 keywords. -/
def SynKw : SyntaxError → Prop
  | .keyword s => s ∈ keywords
  | .badForm s => s ∈ keywords
  | .unsupported s => s ∈ keywords
  | .misplaced s => s ∈ keywords
  | _ => True

namespace RenderRef

open Demos.Scheme.Semantics

/-- The errors of a result of the expander name keywords only. -/
def ErrKw {α : Type} (r : Except SyntaxError α) : Prop := ∀ e, r = .error e → SynKw e

/-- The number of constructors of a datum, the measure of the induction. -/
def dsize : Datum → Nat
  | .pair a d => dsize a + dsize d + 1
  | .vec e => dsize e + 1
  | _ => 1

theorem kw_of {s : Sym} (h : isKeyword s = true) : s ∈ keywords := by
  simpa [isKeyword] using h

theorem mem_lambda : kw "lambda" ∈ keywords := by decide +kernel

theorem kw_of' {s : Sym} (h : ¬(!isKeyword s) = true) : s ∈ keywords := by
  apply kw_of; cases hk : isKeyword s <;> simp_all

theorem ok_ne_error {α ε : Type} {a : α} {e : ε} :
    (Except.ok a : Except ε α) ≠ Except.error e := by
  intro h; cases h

theorem ite_err {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : (if c then a else b) = x) :
    (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by rw [← h]; simp [hc]⟩
  · exact Or.inr ⟨hc, by rw [← h]; simp [hc]⟩

theorem lambdaFormals_kw (d : Datum) : ErrKw (lambdaFormals d) := by
  induction d with
  | pair a r iha ihr =>
    intro e h
    cases a with
    | sym s =>
      simp only [lambdaFormals] at h
      rcases ite_err h with ⟨hk, h⟩ | ⟨hk, h⟩
      · cases h; exact kw_of hk
      · split at h
        · cases h
        · rename_i err herr; cases h; exact ihr _ herr
    | _ => simp only [lambdaFormals] at h; cases h; exact mem_lambda
  | sym s =>
    intro e h
    simp only [lambdaFormals] at h
    rcases ite_err h with ⟨hk, h⟩ | ⟨hk, h⟩
    · cases h; exact kw_of hk
    · cases h
  | nil => intro e h; simp [lambdaFormals] at h
  | _ => intro e h; simp only [lambdaFormals] at h; cases h; exact mem_lambda

/-- The errors of every function of the reference expander on a datum name keywords only. -/
def AllKw (d : Datum) : Prop :=
  ErrKw (expand d) ∧ ErrKw (expandArgs d) ∧
    (∀ k, k ∈ keywords → ErrKw (expandBody k d)) ∧
    (∀ k, k ∈ keywords → ErrKw (expandBindings k d)) ∧ ErrKw (expandOr d) ∧
    ErrKw (expandAnd d) ∧ ErrKw (expandCond d) ∧ (∀ i, ErrKw (expandCase i d)) ∧
    (∀ D, ErrKw (qq D d))

syntax "kw_mem" : tactic
macro_rules
  | `(tactic| kw_mem) => `(tactic| first
      | assumption
      | exact kw_of ‹_›
      | exact kw_of' ‹_›
      | decide +kernel
      | (have e := beq_iff_eq.mp ‹_›; subst e; decide +kernel))

set_option hygiene false in
syntax "kw_leaf" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kw_leaf) => `(tactic| first
      | (refine I1 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I2 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I3 _ _ _ ?_ ‹_› ?_; kw_mem; simp only [dsize]; omega)
      | (refine I4 _ _ _ ?_ ‹_› ?_; kw_mem; simp only [dsize]; omega)
      | (refine I5 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I6 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I7 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I8 _ _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine I9 _ _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine LF _ _ ‹_›)
      | exact True.intro
      | (simp only [SynKw]; kw_mem))

set_option hygiene false in
syntax "kw_go" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kw_go) => `(tactic| first
      | (exact absurd h ok_ne_error)
      | (obtain rfl := Except.error.inj h; kw_leaf)
      | (have hh := ite_err h; rcases hh with ⟨hc, h⟩ | ⟨hc, h⟩ <;> kw_go)
      | (split at h <;> kw_go)
      | kw_leaf)

theorem allKw_step (d : Datum) (IH : ∀ d', dsize d' < dsize d → AllKw d') : AllKw d := by
  have LF : ∀ d' e, lambdaFormals d' = .error e → SynKw e := fun d' => lambdaFormals_kw d'
  have I1 : ∀ d' e, expand d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' e h hs => (IH d' hs).1 e h
  have I2 : ∀ d' e, expandArgs d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' e h hs => (IH d' hs).2.1 e h
  have I3 : ∀ d' k e, k ∈ keywords → expandBody k d' = .error e → dsize d' < dsize d →
      SynKw e :=
    fun d' k e hk h hs => (IH d' hs).2.2.1 k hk e h
  have I4 : ∀ d' k e, k ∈ keywords → expandBindings k d' = .error e → dsize d' < dsize d →
      SynKw e :=
    fun d' k e hk h hs => (IH d' hs).2.2.2.1 k hk e h
  have I5 : ∀ d' e, expandOr d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' e h hs => (IH d' hs).2.2.2.2.1 e h
  have I6 : ∀ d' e, expandAnd d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' e h hs => (IH d' hs).2.2.2.2.2.1 e h
  have I7 : ∀ d' e, expandCond d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' e h hs => (IH d' hs).2.2.2.2.2.2.1 e h
  have I8 : ∀ d' i e, expandCase i d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' i e h hs => (IH d' hs).2.2.2.2.2.2.2.1 i e h
  have I9 : ∀ d' D e, qq D d' = .error e → dsize d' < dsize d → SynKw e :=
    fun d' D e h hs => (IH d' hs).2.2.2.2.2.2.2.2 D e h
  clear IH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e h; rw [expand.eq_def] at h; kw_go
  · intro e h; rw [expandArgs.eq_def] at h; kw_go
  · intro k hk e h; rw [expandBody.eq_def] at h; kw_go
  · intro k hk e h; rw [expandBindings.eq_def] at h; kw_go
  · intro e h; rw [expandOr.eq_def] at h; kw_go
  · intro e h; rw [expandAnd.eq_def] at h; kw_go
  · intro e h; rw [expandCond.eq_def] at h; kw_go
  · intro i e h; rw [expandCase.eq_def] at h; kw_go
  · intro D e h; rw [qq.eq_def] at h; kw_go

theorem allKw : ∀ n d, dsize d ≤ n → AllKw d
  | 0, d, h => by cases d <;> simp [dsize] at h
  | n + 1, d, h => allKw_step d fun d' hd => allKw n d' (by omega)

set_option hygiene false in
syntax "kt_leaf" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kt_leaf) => `(tactic| first
      | (refine I1 _ _ ‹_› ?_; first | omega | (simp only [dsize]; omega))
      | (refine T1 _ _ ‹_› ?_; simp only [dsize]; omega)
      | (refine T2 _ _ ‹_› ?_; simp only [dsize]; omega)
      | exact True.intro
      | (simp only [SynKw]; kw_mem))

set_option hygiene false in
syntax "kt_go" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kt_go) => `(tactic| first
      | (exact absurd h ok_ne_error)
      | (obtain rfl := Except.error.inj h; kt_leaf)
      | (have hh := ite_err h; rcases hh with ⟨hc, h⟩ | ⟨hc, h⟩ <;> kt_go)
      | (split at h <;> kt_go)
      | kt_leaf)

theorem topKw : ∀ n d, dsize d ≤ n → ErrKw (expandTop d) ∧ ErrKw (expandTops d)
  | 0, d, hd => by cases d <;> simp [dsize] at hd
  | n + 1, d, hd => by
    have I1 : ∀ d' e, expand d' = .error e → dsize d' < dsize d + 1 → SynKw e :=
      fun d' e h _ => (allKw _ d' (Nat.le_refl _)).1 e h
    have T1 : ∀ d' e, expandTop d' = .error e → dsize d' < dsize d → SynKw e :=
      fun d' e h hs => (topKw n d' (by omega)).1 e h
    have T2 : ∀ d' e, expandTops d' = .error e → dsize d' < dsize d → SynKw e :=
      fun d' e h hs => (topKw n d' (by omega)).2 e h
    refine ⟨?_, ?_⟩
    · intro e h; rw [expandTop.eq_def] at h; kt_go
    · intro e h; rw [expandTops.eq_def] at h; kt_go

/-! ## Offsets of read errors -/

/-- A result of the reader in a text of `L` bytes: a read error's offset at most `L`, and a datum's
end offset and remaining input whose length together make `L`. -/
def ROk (L : Nat) : Except ReadFault (Datum × Nat × List UInt8) → Prop
  | .error (.error _ q) => q ≤ L
  | .error (.restriction _) => True
  | .ok (_, p, rest) => p + rest.length = L

/-- The read errors of a token's datum have offsets at most `L`. -/
def EOk (L : Nat) (r : Except ReadFault Datum) : Prop :=
  ∀ e q, r = .error (.error e q) → q ≤ L

theorem skip_len : ∀ (c : Bool) (p : Nat) (input : List UInt8),
    (skipAtmosphere c p input).1 + (skipAtmosphere c p input).2.length = p + input.length
  | _, p, [] => by simp [skipAtmosphere]
  | true, p, c :: cs => by
    rw [skipAtmosphere, skip_len]; simp; omega
  | false, p, c :: cs => by
    rw [skipAtmosphere]
    split
    · rw [skip_len]; simp; omega
    · split
      · rw [skip_len]; simp; omega
      · simp

theorem takeToken_append : ∀ l : List UInt8, (takeToken l).1 ++ (takeToken l).2 = l
  | [] => rfl
  | c :: cs => by
    have ih := takeToken_append cs
    simp only [takeToken]
    split
    · rfl
    · generalize takeToken cs = q at ih
      obtain ⟨t, r⟩ := q
      simpa using ih

theorem firstBad_lt : ∀ {t : List UInt8} {i : Nat}, firstBad t = some i → i < t.length
  | [], _, h => by simp [firstBad] at h
  | c :: cs, i, h => by
    simp only [firstBad] at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have := firstBad_lt hj
      simp; omega

theorem readNumeral_ok (P : Numeric.Profile) (p : Nat) (t : List UInt8) :
    EOk p (readNumeral P p t) := by
  intro e q h
  unfold readNumeral at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · cases h; exact Nat.le_refl _
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
      · split at h
        · cases h
        · cases h; exact Nat.le_refl _

theorem readAtom_ok (P : Numeric.Profile) (p : Nat) (t : List UInt8) :
    EOk (p + t.length) (readAtom P p t) := by
  intro e q h
  unfold readAtom at h
  split at h
  · rename_i i hi
    cases h; have := firstBad_lt hi; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h
      · split at h
        · split at h
          · have := readNumeral_ok P p _ e q h; omega
          · split at h
            · cases h
            · cases h; omega
        · cases h; omega

theorem readHash_ok (P : Numeric.Profile) (p : Nat) (t : List UInt8) :
    EOk (p + t.length) (readHash P p t) := by
  intro e q h
  unfold readHash at h
  split at h
  · rename_i i hi
    cases h; have := firstBad_lt hi; omega
  · split at h
    · cases h
    · cases h
    · split at h
      · have := readNumeral_ok P p _ e q h; omega
      · cases h; omega
    · cases h; omega

theorem readChar_ok (p : Nat) (input : List UInt8) :
    ROk (p + input.length) (readChar p input) := by
  unfold readChar
  split
  · simp [ROk]
  · rename_i c cs
    split
    · simp [ROk]
    · have hta := takeToken_append cs
      generalize takeToken cs = q at hta
      obtain ⟨more, rest⟩ := q
      simp only at hta ⊢
      have hl : more.length + rest.length = cs.length := by rw [← hta]; simp
      split
      · rename_i hm
        have : more = [] := List.isEmpty_iff.mp hm
        subst this
        simp [ROk]; simp at hl; omega
      · split
        · rename_i i hi
          have := firstBad_lt hi
          simp [ROk]; omega
        · split
          · simp [ROk]; omega
          · split
            · simp [ROk]; omega
            · simp [ROk]; omega

theorem readString_ok : ∀ (n p : Nat) (input acc : List UInt8), input.length ≤ n →
    ROk (p + input.length) (readString p input acc)
  | 0, p, input, acc, hn => by
    match input, hn with
    | [], _ => simp [readString, ROk]
  | n + 1, p, input, acc, hn => by
    rw [readString.eq_def]
    split
    · simp [ROk]
    · simp [ROk]; omega
    · simp [ROk]
    · rename_i c cs
      split
      · have hn' : cs.length + 2 ≤ n + 1 := by simpa using hn
        have := readString_ok n (p + 2) cs (c :: acc) (by omega)
        rw [show p + (92 :: c :: cs).length = p + 2 + cs.length by simp; omega]
        exact this
      · simp [ROk]
    · rename_i c cs _ _ _
      split
      · simp [ROk]
      · have hn' : cs.length + 1 ≤ n + 1 := by simpa using hn
        have := readString_ok n (p + 1) cs (c :: acc) (by omega)
        rw [show p + (c :: cs).length = p + 1 + cs.length by simp; omega]
        exact this


theorem ROk.congr {L L' : Nat} {r : Except ReadFault (Datum × Nat × List UInt8)} (hr : ROk L r)
    (h : L = L') : ROk L' r := h ▸ hr

theorem abbreviated_ok {L : Nat} {s : String} {r : Except ReadFault (Datum × Nat × List UInt8)}
    (h : ROk L r) : ROk L (abbreviated s r) := by
  unfold abbreviated
  cases r with
  | error f => exact h
  | ok v => obtain ⟨d, p, rest⟩ := v; exact h

theorem atDot_ne {bs : List UInt8} (h : atDot bs = true) : bs ≠ [] := by
  rintro rfl; simp [atDot] at h

theorem read_ok : ∀ fuel : Nat,
    (∀ P p input, ROk (p + input.length) (readDatum fuel P p input)) ∧
    (∀ P p input acc, ROk (p + input.length) (readList fuel P p input acc)) ∧
    (∀ P p input acc, ROk (p + input.length) (readVector fuel P p input acc))
  | 0 => ⟨fun P p input => by simp [readDatum, ROk], fun P p input acc => by simp [readList, ROk],
      fun P p input acc => by simp [readVector, ROk]⟩
  | fuel + 1 => by
    obtain ⟨ihD, ihL, ihV⟩ := read_ok fuel
    refine ⟨fun P p0 input => ?_, fun P p0 input acc => ?_, fun P p0 input acc => ?_⟩
    · have hsk := skip_len false p0 input
      rw [readDatum]
      generalize skipAtmosphere false p0 input = q at hsk
      obtain ⟨p, bs⟩ := q
      simp only at hsk ⊢
      rw [← hsk]
      split
      · simp [ROk]
      · exact (ihL P _ _ []).congr (by simp; omega)
      · simp [ROk]
      · exact abbreviated_ok ((ihD P _ _).congr (by simp; omega))
      · exact abbreviated_ok ((ihD P _ _).congr (by simp; omega))
      · exact abbreviated_ok ((ihD P _ _).congr (by simp; omega))
      · exact abbreviated_ok ((ihD P _ _).congr (by simp; omega))
      · exact (readString_ok _ _ _ [] (Nat.le_refl _)).congr (by simp; omega)
      · exact (ihV P _ _ []).congr (by simp; omega)
      · exact (readChar_ok _ _).congr (by simp; omega)
      · simp [ROk]
      · rename_i c rest _ _ _ _ _ _ _ _ _ _
        have hta := takeToken_append (c :: rest)
        generalize takeToken (c :: rest) = q at hta
        obtain ⟨t, after⟩ := q
        simp only
        have hl : t.length + after.length = rest.length + 1 := by
          have := congrArg List.length hta; simpa using this
        have hd : EOk (p + t.length) (if c == 35 then readHash P p t else readAtom P p t) := by
          split
          · exact readHash_ok P p t
          · exact readAtom_ok P p t
        generalize (if c == 35 then readHash P p t else readAtom P p t) = d at hd ⊢
        cases d with
        | error f =>
          cases f with
          | error e q => have := hd e q rfl; simp [ROk, Except.map]; omega
          | restriction r => simp [ROk, Except.map]
        | ok d => simp [ROk, Except.map]; omega
    · have hsk := skip_len false p0 input
      rw [readList]
      generalize skipAtmosphere false p0 input = q at hsk
      obtain ⟨p, bs⟩ := q
      simp only at hsk ⊢
      rw [← hsk]
      split
      · simp [ROk]
      · simp [ROk]; omega
      · split
        · rename_i hdot
          have hne := atDot_ne hdot
          have htl : bs.tail.length + 1 = bs.length := by
            cases bs with
            | nil => exact absurd rfl hne
            | cons _ _ => simp
          split
          · simp [ROk]
          · have hD := ihD P (p + 1) bs.tail
            generalize readDatum fuel P (p + 1) bs.tail = r at hD ⊢
            cases r with
            | error f => exact hD.congr (by omega)
            | ok v =>
              obtain ⟨tail, p', rest⟩ := v
              simp only [ROk] at hD
              simp only
              have hsk2 := skip_len false p' rest
              generalize skipAtmosphere false p' rest = q2 at hsk2
              obtain ⟨q, cs⟩ := q2
              simp only at hsk2 ⊢
              split
              · simp [ROk]; simp at hsk2; omega
              · simp [ROk]; simp at hsk2; omega
              · simp [ROk]; omega
        · have hD := ihD P p bs
          generalize readDatum fuel P p bs = r at hD ⊢
          cases r with
          | error f => exact hD
          | ok v =>
            obtain ⟨d, p', rest⟩ := v
            simp only [ROk] at hD
            exact (ihL P p' rest (d :: acc)).congr hD
    · have hsk := skip_len false p0 input
      rw [readVector]
      generalize skipAtmosphere false p0 input = q at hsk
      obtain ⟨p, bs⟩ := q
      simp only at hsk ⊢
      rw [← hsk]
      split
      · simp [ROk]
      · simp [ROk]; omega
      · split
        · simp [ROk]
        · have hD := ihD P p bs
          generalize readDatum fuel P p bs = r at hD ⊢
          cases r with
          | error f => exact hD
          | ok v =>
            obtain ⟨d, p', rest⟩ := v
            simp only [ROk] at hD
            exact (ihV P p' rest (d :: acc)).congr hD

theorem readAll_ok : ∀ (fuel : Nat) (P : Numeric.Profile) (p : Nat) (input : List UInt8)
    (acc : List Datum) (e : ReadError) (q : Nat),
    readAll fuel P p input acc = .error (.error e q) → q ≤ p + input.length
  | 0, P, p, input, acc, e, q, h => by
    simp only [readAll] at h; cases h; omega
  | fuel + 1, P, p0, input, acc, e, q, h => by
    have hsk := skip_len false p0 input
    rw [readAll] at h
    generalize skipAtmosphere false p0 input = q0 at hsk h
    obtain ⟨p, bs⟩ := q0
    simp only at hsk h
    rw [← hsk]
    split at h
    · cases h
    · cases h; omega
    · have hD := (read_ok fuel).1 P p bs
      generalize readDatum fuel P p bs = r at hD h
      cases r with
      | error f => cases h; exact hD
      | ok v =>
        obtain ⟨d, p', rest⟩ := v
        simp only [ROk] at hD
        simp only at h
        have := readAll_ok fuel P p' rest (d :: acc) e q h
        omega

end RenderRef

/-- The syntax errors of `expandTop` name keywords only. -/
theorem expandTop_synKw {d : Datum} {e : SyntaxError}
    (h : Demos.Scheme.Semantics.expandTop d = .error e) : SynKw e :=
  (RenderRef.topKw _ d (Nat.le_refl _)).1 e h

/-- The offset of a read error of `readProgram` is at most the length of the text. -/
theorem readProgram_offset {P : Demos.Scheme.Semantics.Numeric.Profile} {src : List UInt8}
    {e : ReadError} {pos : Nat}
    (h : Demos.Scheme.Semantics.readProgram P src = .error (.error e pos)) :
    pos ≤ src.length := by
  have := RenderRef.readAll_ok _ P 0 src [] e pos h
  omega

end Demos.Scheme.Refinement
