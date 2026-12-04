module

public import Demos.Scheme.Refinement.EvalStep
public import Demos.Scheme.Refinement.PrintRef
public import Demos.Scheme.Machine.Names

@[expose] public section

/-! The machine's printer against the reference's printer of `PrintRef.lean`.

The bytes of each atom are the reference's: `emitInt` writes `writeInt`, `emitString` writes a
symbol's spelling and a string's characters, with the escapes of `writeStr` when it quotes, and
`emitEntry` writes the table's texts, which a kernel check compares with the reference's texts.
The printer's steps then follow the reference's calls by induction on the fuel: from `PRINT` with
the word of a value whose printed form is `some b`, the run reaches `PRINTK` with the same frame on
top and `b` appended to the output, or the output limit exactly when `b` does not fit, or out of
space only when the free slots are at most the length of `b`, which bounds the frames, each a slot
that the printer allocates, from the free list or from `top`; from
`PRINTK` with a frame `P_TAIL` or `P_VEC` on top, the same holds for the rest of a list and of a
vector.  A
value whose printed form is `none` at every fuel makes the run fail, since it writes at least `n`
bytes for every `n` while it lives.  The values that the relation relates own their locations
(`Owned`), so a printed form that is `none` at `s.fuel` is `none` at every fuel.  The printer's
runs are `ReachOff`, since each of their steps is taken from `PRINT` or `PRINTK`, before which
`runStep` collects nothing. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val State Loc natDigits writeInt)

/-! ## Output -/

/-- The words of a reference text. -/
def wordsOf (bs : List UInt8) : List UInt64 := bs.map UInt8.toUInt64

theorem getElem!_append_left' {l l' : List UInt64} {j : Nat} (h : j < l.length) :
    (l ++ l')[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right' {l l' : List UInt64} {j : Nat} (h : l.length ≤ j) :
    (l ++ l')[j]! = l'[j - l.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem getElem!_append_left'' {l l' : List UInt8} {j : Nat} (h : j < l.length) :
    (l ++ l')[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right'' {l l' : List UInt8} {j : Nat} (h : l.length ≤ j) :
    (l ++ l')[j]! = l'[j - l.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- `m'` holds the output of `m` followed by the words `ws`. -/
structure Emitted (m m' : Machine) (ws : List UInt64) : Prop where
  len : m'.outLen.toNat = m.outLen.toNat + ws.length
  size : m'.out.size = m.out.size
  below : ∀ i < m.outLen.toNat, m'.out[i]! = m.out[i]!
  new : ∀ j < ws.length, m'.out[m.outLen.toNat + j]! = ws[j]!

/-- The registers that a failure of the printer keeps: those of `RunRegs`, the mark of the
output, and the output before `m`'s length. -/
structure FRegs (m m' : Machine) : Prop where
  forms : m'.forms = m.forms
  runMode : m'.runMode = m.runMode
  cap : m'.cap = m.cap
  outCap : m'.outCap = m.outCap
  outMark : m'.outMark = m.outMark
  len : m.outLen.toNat ≤ m'.outLen.toNat
  size : m'.out.size = m.out.size
  below : ∀ i < m.outLen.toNat, m'.out[i]! = m.out[i]!

theorem FRegs.refl (m : Machine) : FRegs m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl⟩

theorem FRegs.trans {m₁ m₂ m₃ : Machine} (h₁ : FRegs m₁ m₂) (h₂ : FRegs m₂ m₃) : FRegs m₁ m₃ :=
  ⟨h₂.forms.trans h₁.forms, h₂.runMode.trans h₁.runMode, h₂.cap.trans h₁.cap,
    h₂.outCap.trans h₁.outCap, h₂.outMark.trans h₁.outMark, le_trans h₁.len h₂.len,
    h₂.size.trans h₁.size,
    fun i hi => (h₂.below i (by have := h₁.len; omega)).trans (h₁.below i hi)⟩

theorem Emitted.fregs {m m' : Machine} {ws : List UInt64} (he : Emitted m m' ws)
    (hr : m' = { m with out := m'.out, outLen := m'.outLen }) : FRegs m m' := by
  rw [hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [← hr, he.len]; omega, he.size, he.below⟩

theorem Emitted.nil (m : Machine) : Emitted m m [] :=
  ⟨by simp, rfl, fun _ _ => rfl, fun _ h => absurd h (by simp)⟩

theorem Emitted.trans {m₁ m₂ m₃ : Machine} {ws ws' : List UInt64} (h₁ : Emitted m₁ m₂ ws)
    (h₂ : Emitted m₂ m₃ ws') : Emitted m₁ m₃ (ws ++ ws') where
  len := by rw [h₂.len, h₁.len, List.length_append]; omega
  size := h₂.size.trans h₁.size
  below i hi := by rw [h₂.below i (by rw [h₁.len]; omega), h₁.below i hi]
  new j hj := by
    rw [List.length_append] at hj
    by_cases hjl : j < ws.length
    · rw [h₂.below _ (by rw [h₁.len]; omega), h₁.new j hjl, getElem!_append_left' hjl]
    · have e : m₁.outLen.toNat + j = m₂.outLen.toNat + (j - ws.length) := by rw [h₁.len]; omega
      rw [e, h₂.new _ (by omega), getElem!_append_right' (by omega)]

/-- The machine that only the output changed. -/
def OutOnly (m m' : Machine) : Prop := m' = { m with out := m'.out, outLen := m'.outLen }

theorem OutOnly.trans {m₁ m₂ m₃ : Machine} (h₁ : OutOnly m₁ m₂) (h₂ : OutOnly m₂ m₃) :
    OutOnly m₁ m₃ := by
  unfold OutOnly at *; rw [h₂, h₁]

/-- The end of a sequence of writes of the words `ws`: all of them, when they fit, or the output
limit. -/
def EmitsTo (m m' : Machine) (ws : List UInt64) : Prop :=
  (m.outLen.toNat + ws.length ≤ m.outCap.toNat ∧ OutOnly m m' ∧ Emitted m m' ws) ∨
    (m.outCap.toNat < m.outLen.toNat + ws.length ∧ m'.status = S_OUTPUT ∧ FRegs m m')

/-- The shape of the output buffer, which the writes need. -/
structure OutOk (m : Machine) : Prop where
  size : m.outCap.toNat ≤ m.out.size
  len : m.outLen.toNat ≤ m.outCap.toNat
  cap : m.outCap.toNat ≤ 2 ^ 24

theorem Inv.outOk {m : Machine} (hm : Inv m) : OutOk m :=
  ⟨by rw [hm.out_size]; omega, hm.len_le, hm.outCap_le⟩

theorem emit_ok {m : Machine} (h : m.outLen.toNat < m.outCap.toNat) (b : UInt64) :
    emit m b = { m with out := m.out.set! m.outLen.toNat b, outLen := m.outLen + 1 } := by
  unfold emit; rw [if_pos (show m.outLen < m.outCap from h)]

theorem emit_full {m : Machine} (h : ¬ m.outLen.toNat < m.outCap.toNat) (b : UInt64) :
    emit m b = fail m S_OUTPUT 0 := by
  unfold emit; rw [if_neg (show ¬ m.outLen < m.outCap from h)]

theorem outLen_succ {m : Machine} (ho : OutOk m) (h : m.outLen.toNat < m.outCap.toNat) :
    (m.outLen + 1).toNat = m.outLen.toNat + 1 := by
  have := ho.cap
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem emit_emitted {m : Machine} (ho : OutOk m) (h : m.outLen.toNat < m.outCap.toNat)
    (b : UInt64) : Emitted m (emit m b) [b] := by
  rw [emit_ok h]
  have hs : m.outLen.toNat < m.out.size := by have := ho.size; omega
  refine ⟨by rw [outLen_succ ho h]; rfl, by simp, fun i hi => ?_, fun j hj => ?_⟩
  · show (m.out.set! m.outLen.toNat b)[i]! = m.out[i]!
    rw [LeanExe.Dialect.get_set _ _ _ _ hs, if_neg (by omega)]
  · simp only [List.length_singleton] at hj
    have : j = 0 := by omega
    subst this
    show (m.out.set! m.outLen.toNat b)[m.outLen.toNat + 0]! = _
    rw [LeanExe.Dialect.get_set _ _ _ _ hs, if_pos (by omega)]; rfl

/-- A write on a machine whose outcome is decided keeps the registers of a failure. -/
theorem emit_failed {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status ≠ 0) (b : UInt64) :
    FRegs m₀ (emit m b) ∧ (emit m b).status = m.status := by
  by_cases h : m.outLen.toNat < m.outCap.toNat
  · have hcap := m.outCap.toNat_lt
    have e : (m.outLen + 1).toNat = m.outLen.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [emit_ok h]
    refine ⟨⟨hf.forms, hf.runMode, hf.cap, hf.outCap, hf.outMark, ?_, ?_, fun i hi => ?_⟩, rfl⟩
    · show m₀.outLen.toNat ≤ (m.outLen + 1).toNat; rw [e]; have := hf.len; omega
    · show (m.out.set! _ _).size = _; simp [hf.size]
    · show (m.out.set! m.outLen.toNat b)[i]! = _
      by_cases hsz : m.outLen.toNat < m.out.size
      · rw [LeanExe.Dialect.get_set _ _ _ _ hsz, if_neg (by have := hf.len; omega)]
        exact hf.below i hi
      · simp only [Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_eq_of_size_le (by omega)]; exact hf.below i hi
  · rw [emit_full h, fail_of_status hs]; exact ⟨hf, rfl⟩

/-- The machine after the words `ws`. -/
def emitsW (m : Machine) (ws : List UInt64) : Machine := ws.foldl emit m

theorem emitsW_failed {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status = S_OUTPUT) :
    ∀ ws, FRegs m₀ (emitsW m ws) ∧ (emitsW m ws).status = S_OUTPUT
  | [] => ⟨hf, hs⟩
  | b :: ws => by
    obtain ⟨hf', hs'⟩ := emit_failed hf (by rw [hs]; decide) b
    exact emitsW_failed (m := emit m b) hf' (by rw [hs', hs]) ws

theorem emitsW_spec {m : Machine} (ho : OutOk m) (hs : m.status = 0) :
    ∀ ws, EmitsTo m (emitsW m ws) ws
  | [] => Or.inl ⟨by simpa using ho.len, rfl, Emitted.nil m⟩
  | b :: ws => by
    show EmitsTo m (emitsW (emit m b) ws) (b :: ws)
    by_cases h : m.outLen.toNat < m.outCap.toNat
    · have he := emit_emitted ho h b
      have ho' : OutOk (emit m b) := by
        rw [emit_ok h]
        exact ⟨by simpa using ho.size,
          by show (m.outLen + 1).toNat ≤ m.outCap.toNat; rw [outLen_succ ho h]; omega,
          ho.cap⟩
      have hs' : (emit m b).status = 0 := by rw [emit_ok h]; exact hs
      have hr : OutOnly m (emit m b) := by rw [emit_ok h]; rfl
      rcases emitsW_spec ho' hs' ws with ⟨hfit, hr', he'⟩ | ⟨hfull, hst, hf⟩
      · left
        refine ⟨?_, hr.trans hr', he.trans he'⟩
        rw [he.len] at hfit
        have : (emit m b).outCap = m.outCap := by rw [emit_ok h]
        rw [this] at hfit; simp only [List.length_cons] at hfit ⊢; omega
      · right
        refine ⟨?_, hst, (he.fregs hr).trans hf⟩
        rw [he.len] at hfull
        have : (emit m b).outCap = m.outCap := by rw [emit_ok h]
        rw [this] at hfull
        simp only [List.length_cons, List.length_nil] at hfull ⊢; omega
    · right
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [emit_full h, fail_of_zero hs]
      have hf : FRegs m { m with status := S_OUTPUT, detail := 0, mode := DONE } :=
        ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl⟩
      exact (emitsW_failed hf rfl ws).symm

theorem emitsW_append (m : Machine) (ws ws' : List UInt64) :
    emitsW m (ws ++ ws') = emitsW (emitsW m ws) ws' := List.foldl_append

theorem emitsW_cons (m : Machine) (b : UInt64) (ws : List UInt64) :
    emitsW m (b :: ws) = emitsW (emit m b) ws := rfl

/-- A loop of writes is a list of writes. -/
theorem loop_emit (n : UInt64) (g : UInt64 → UInt64) (m : Machine) :
    LeanExe.loop n m (fun i m => emit m (g i)) =
      emitsW m ((List.range n.toNat).map fun i => g (UInt64.ofNat i)) := by
  unfold LeanExe.loop
  generalize n.toNat = k
  induction k with
  | zero => simp [emitsW]
  | succ k ih =>
    rw [Nat.fold_succ, ih, List.range_succ, List.map_append, emitsW_append]
    rfl


/-! ## Integers -/

section ints

open Demos.Scheme.Semantics (natDigitsAux)

private theorem natDigitsAux_append : ∀ (f k : Nat) (acc : List UInt8),
    natDigitsAux f k acc = natDigitsAux f k [] ++ acc
  | 0, _, _ => by simp [natDigitsAux]
  | f + 1, k, acc => by
    simp only [natDigitsAux]
    split
    · simp
    · rw [natDigitsAux_append f (k / 10) ((48 + k % 10).toUInt8 :: acc),
        natDigitsAux_append f (k / 10) [(48 + k % 10).toUInt8]]
      simp

private theorem natDigitsAux_fuel : ∀ (f f' k : Nat) (acc : List UInt8), k < f → k < f' →
    natDigitsAux f k acc = natDigitsAux f' k acc
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, f' + 1, k, acc, h, h' => by
    simp only [natDigitsAux]
    split
    · rfl
    · exact natDigitsAux_fuel f f' (k / 10) _ (by omega) (by omega)

theorem natDigits_eq (k : Nat) : natDigits k =
    if k < 10 then [(48 + k).toUInt8] else natDigits (k / 10) ++ [(48 + k % 10).toUInt8] := by
  rw [show natDigits k = natDigitsAux (k + 1) k [] from rfl]
  simp only [natDigitsAux]
  split
  · rfl
  · rw [natDigitsAux_append, natDigitsAux_fuel k (k / 10 + 1) (k / 10) [] (by omega) (by omega)]
    rfl

/-- The digits of `k`: as many as the least power of ten above `k` has zeros, each the digit of
its place. -/
theorem natDigits_spec (k : Nat) : 1 ≤ (natDigits k).length ∧ k < 10 ^ (natDigits k).length ∧
    ((natDigits k).length = 1 ∨ 10 ^ ((natDigits k).length - 1) ≤ k) ∧
    ∀ i < (natDigits k).length,
      ((natDigits k)[i]!).toNat = 48 + k / 10 ^ ((natDigits k).length - 1 - i) % 10 := by
    rw [natDigits_eq]
    split
    · next hk =>
      refine ⟨by simp, by simp; omega, Or.inl rfl, fun i hi => ?_⟩
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this
      simp only [List.getElem!_cons_zero, List.length_singleton, Nat.sub_self, Nat.pow_zero,
        Nat.div_one]
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    · next hk =>
      have ih := natDigits_spec (k / 10)
      obtain ⟨h1, h2, h3, h4⟩ := ih
      generalize natDigits (k / 10) = ds at h1 h2 h3 h4
      simp only [List.length_append, List.length_singleton]
      refine ⟨by omega, ?_, Or.inr ?_, fun i hi => ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.add_sub_cancel]
        rcases h3 with h3 | h3
        · rw [h3]; omega
        · have : 10 ^ ds.length = 10 ^ (ds.length - 1) * 10 := by
            rw [← Nat.pow_succ]; congr 1; omega
          omega
      · by_cases hil : i < ds.length
        · have e : 10 ^ (ds.length + 1 - 1 - i) = 10 * 10 ^ (ds.length - 1 - i) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [getElem!_append_left'' hil, h4 i hil, Nat.div_div_eq_div_mul, e]
        · have : i = ds.length := by omega
          subst this
          rw [getElem!_append_right'' (le_refl _), Nat.sub_self, List.getElem!_cons_zero,
            Nat.toUInt8, UInt8.toNat_ofNat']
          rw [show ds.length + 1 - 1 - ds.length = 0 by omega, Nat.pow_zero, Nat.div_one]
          omega
termination_by k
decreasing_by omega

/-- The number of digits that `emitInt` counts. -/
theorem ndig_eq (mag : UInt64) :
    (LeanExe.repeatWhile 20 ((1 : UInt64), mag / 10) (fun s => s.2 != 0)
      (fun s => (s.1 + 1, s.2 / 10))).1.toNat = (natDigits mag.toNat).length := by
  have hmag := mag.toNat_lt
  let I : Nat → UInt64 × UInt64 → Prop := fun j st =>
    st.1.toNat = j + 1 ∧ st.2.toNat = mag.toNat / 10 ^ (j + 1) ∧ (j = 0 ∨ 10 ^ j ≤ mag.toNat)
  have h0 : I 0 ((1 : UInt64), mag / 10) := by
    refine ⟨rfl, ?_, Or.inl rfl⟩
    rw [UInt64.toNat_div]; rfl
  have hs : ∀ j st, j < (20 : UInt64).toNat → I j st → (st.2 != 0) = true →
      I (j + 1) (st.1 + 1, st.2 / 10) := by
    rintro j ⟨c, q⟩ hj ⟨hc, hq, _⟩ hne
    simp only [bne_iff_ne, ne_eq] at hne
    have hq0 : q.toNat ≠ 0 := fun e => hne (UInt64.toNat_inj.mp (by rw [e]; rfl))
    refine ⟨?_, ?_, Or.inr ?_⟩
    · show (c + 1).toNat = _
      rw [UInt64.toNat_add, hc, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by simp only [show (20 : UInt64).toNat = 20 from rfl] at hj; omega)]
    · show (q / 10).toNat = _
      rw [UInt64.toNat_div, hq, show (10 : UInt64).toNat = 10 from rfl, Nat.div_div_eq_div_mul,
        ← Nat.pow_succ]
    · rw [hq] at hq0
      have := Nat.div_pos_iff.mp (Nat.pos_of_ne_zero hq0)
      exact this.2
  have hstop : ∀ st, I (20 : UInt64).toNat st → (st.2 != 0) = false := by
    rintro ⟨c, q⟩ ⟨_, hq, _⟩
    have : mag.toNat / 10 ^ 21 = 0 := Nat.div_eq_of_lt (by
      have : (2 : Nat) ^ 64 < 10 ^ 21 := by decide
      omega)
    simp only [show (20 : UInt64).toNat = 20 from rfl] at hq
    rw [this] at hq
    simp only [bne_eq_false_iff_eq]
    exact UInt64.toNat_inj.mp hq
  obtain ⟨j, _, ⟨hc, hq, hlow⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  rw [hc]
  simp only [bne_eq_false_iff_eq] at hcond
  rw [hcond] at hq
  have hlt : mag.toNat < 10 ^ (j + 1) := by
    by_contra hn
    have : 1 ≤ mag.toNat / 10 ^ (j + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    simp at hq; omega
  obtain ⟨hL1, hL2, hL3, _⟩ := natDigits_spec mag.toNat
  generalize (natDigits mag.toNat).length = L at hL1 hL2 hL3
  rcases Nat.lt_trichotomy (j + 1) L with h | h | h
  · rcases hL3 with hL3 | hL3
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 10 by omega) (show j + 1 ≤ L - 1 by omega)
      omega
  · exact h
  · rcases hlow with hlow | hlow
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 10 by omega) (show L ≤ j by omega)
      omega

end ints


theorem wordsOf_length (bs : List UInt8) : (wordsOf bs).length = bs.length := List.length_map _

theorem wordsOf_get {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    (wordsOf bs)[j]! = (bs[j]!).toUInt64 := by
  unfold wordsOf
  simp [hj]

theorem wordsOf_append (bs bs' : List UInt8) : wordsOf (bs ++ bs') = wordsOf bs ++ wordsOf bs' :=
  List.map_append

theorem wordsOf_cons (b : UInt8) (bs : List UInt8) : wordsOf (b :: bs) = b.toUInt64 :: wordsOf bs :=
  rfl

theorem EmitsTo.ok {m m' : Machine} {ws : List UInt64} (ho : OutOk m)
    (hfit : m.outLen.toNat + ws.length ≤ m.outCap.toNat) (hr : OutOnly m m')
    (he : Emitted m m' ws) :
    OutOk m' ∧ m'.status = m.status ∧ m'.outCap = m.outCap := by
  have hc : m'.outCap = m.outCap := by rw [hr]
  have hst : m'.status = m.status := by rw [hr]
  refine ⟨⟨by rw [he.size, hc]; exact ho.size, by rw [he.len, hc]; exact hfit,
    by rw [hc]; exact ho.cap⟩, hst, hc⟩

/-- Two sequences of writes in turn. -/
theorem EmitsTo.seq {m m₁ m₂ : Machine} {ws ws' : List UInt64} (ho : OutOk m)
    (h₁ : EmitsTo m m₁ ws) (h₂ : OutOk m₁ → m₁.status = m.status → EmitsTo m₁ m₂ ws')
    (hf : m₁.status = S_OUTPUT → FRegs m m₁ → m₂.status = S_OUTPUT ∧ FRegs m m₂) :
    EmitsTo m m₂ (ws ++ ws') := by
  rcases h₁ with ⟨hfit, hr, he⟩ | ⟨hfull, hst, hfr⟩
  · obtain ⟨ho₁, hst₁, hc₁⟩ := EmitsTo.ok ho hfit hr he
    rcases h₂ ho₁ hst₁ with ⟨hfit', hr', he'⟩ | ⟨hfull', hst', hfr'⟩
    · left
      refine ⟨?_, hr.trans hr', he.trans he'⟩
      rw [he.len, hc₁] at hfit'; rw [List.length_append]; omega
    · right
      refine ⟨?_, hst', (he.fregs hr).trans hfr'⟩
      rw [he.len, hc₁] at hfull'; rw [List.length_append]; omega
  · right
    obtain ⟨hst₂, hfr₂⟩ := hf hst hfr
    exact ⟨by rw [List.length_append]; omega, hst₂, hfr₂⟩

/-! ## The digits of `emitInt` -/

/-- The digits of `mag` from the offset `outLen`, or the output limit when they do not fit: the
second half of `emitInt`. -/
def emitMag (m : Machine) (mag : UInt64) : Machine :=
  let base := m.outLen
  let nd := LeanExe.repeatWhile 20 ((1 : UInt64), mag / 10) (fun s => s.2 != 0)
    (fun s => (s.1 + 1, s.2 / 10)) |>.1
  if base + nd > m.outCap then fail m S_OUTPUT 0
  else
    let st := LeanExe.loop nd (m.out, mag) fun j st =>
      (st.1.set! (base + nd - 1 - j).toNat (48 + st.2 % 10), st.2 / 10)
    { m with out := st.1, outLen := base + nd }

theorem emitInt_eq (m : Machine) (x : Int64) :
    emitInt m x = emitMag (if x < 0 then emit m 45 else m)
      (if x < 0 then (0 - x).toUInt64 else x.toUInt64) := rfl

/-- The loop of `emitInt` writes the digit of each place from the last. -/
theorem digits_loop (out : Array UInt64) (mag base nd : UInt64)
    (hb : base.toNat + nd.toNat ≤ out.size) (hsz : base.toNat + nd.toNat ≤ 2 ^ 24) :
    (LeanExe.loop nd (out, mag) fun j st =>
      (st.1.set! (base + nd - 1 - j).toNat (48 + st.2 % 10), st.2 / 10)).1.size = out.size ∧
    ∀ i, (LeanExe.loop nd (out, mag) fun j st =>
      (st.1.set! (base + nd - 1 - j).toNat (48 + st.2 % 10), st.2 / 10)).1[i]! =
      if base.toNat ≤ i ∧ i < base.toNat + nd.toNat then
        UInt64.ofNat (48 + mag.toNat / 10 ^ (base.toNat + nd.toNat - 1 - i) % 10)
      else out[i]! := by
  let P : Nat → Array UInt64 × UInt64 → Prop := fun j st =>
    st.2.toNat = mag.toNat / 10 ^ j ∧ st.1.size = out.size ∧
    ∀ i, st.1[i]! = if base.toNat + nd.toNat - j ≤ i ∧ i < base.toNat + nd.toNat then
      UInt64.ofNat (48 + mag.toNat / 10 ^ (base.toNat + nd.toNat - 1 - i) % 10) else out[i]!
  have h0 : P 0 (out, mag) := by
    refine ⟨by simp, rfl, fun i => ?_⟩
    rw [if_neg (by omega)]
  have hs : ∀ j st, j < nd.toNat → P j st →
      P (j + 1) ((st.1.set! (base + nd - 1 - UInt64.ofNat j).toNat (48 + st.2 % 10),
        st.2 / 10)) := by
    rintro j ⟨a, q⟩ hj ⟨hq, hsize, hget⟩
    have hjn : (UInt64.ofNat j).toNat = j :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    have hpos : (base + nd - 1 - UInt64.ofNat j).toNat = base.toNat + nd.toNat - 1 - j := by
      rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_add, hjn,
        show (1 : UInt64).toNat = 1 from rfl]
      omega
    have hdig : (48 + q % 10 : UInt64) =
        UInt64.ofNat (48 + mag.toNat /
          10 ^ (base.toNat + nd.toNat - 1 - (base.toNat + nd.toNat - 1 - j)) % 10) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_mod, hq, UInt64.toNat_ofNat_of_lt' (by
        simp only [UInt64.size]; have := Nat.mod_lt (mag.toNat / 10 ^ (base.toNat + nd.toNat - 1 -
          (base.toNat + nd.toNat - 1 - j))) (show 10 > 0 by omega); omega)]
      rw [show base.toNat + nd.toNat - 1 - (base.toNat + nd.toNat - 1 - j) = j by omega]
      simp only [show (48 : UInt64).toNat = 48 from rfl, show (10 : UInt64).toNat = 10 from rfl]
      have := Nat.mod_lt (mag.toNat / 10 ^ j) (show 10 > 0 by omega)
      omega
    have hlt : base.toNat + nd.toNat - 1 - j < a.size := by rw [hsize]; omega
    refine ⟨?_, ?_, fun i => ?_⟩
    · show (q / 10).toNat = _
      rw [UInt64.toNat_div, hq, show (10 : UInt64).toNat = 10 from rfl, Nat.div_div_eq_div_mul,
        ← Nat.pow_succ]
    · show (a.set! _ _).size = _; simp [hsize]
    · show (a.set! (base + nd - 1 - UInt64.ofNat j).toNat (48 + q % 10))[i]! = _
      rw [hpos, LeanExe.Dialect.get_set _ _ _ _ hlt]
      by_cases hi : i = base.toNat + nd.toNat - 1 - j
      · rw [if_pos hi, if_pos (by omega), hdig, hi]
      · rw [if_neg hi, hget i]
        by_cases hr : base.toNat + nd.toNat - j ≤ i ∧ i < base.toNat + nd.toNat
        · rw [if_pos hr, if_pos (by omega)]
        · rw [if_neg hr, if_neg (by omega)]
  have := LeanExe.Dialect.loop_induction (n := nd) (init := (out, mag))
    (f := fun j st => (st.1.set! (base + nd - 1 - j).toNat (48 + st.2 % 10), st.2 / 10)) P h0 hs
  obtain ⟨_, hsize, hget⟩ := this
  refine ⟨hsize, fun i => ?_⟩
  rw [hget i]
  congr 1
  apply propext
  omega

theorem natDigits_length_le (k : Nat) (hk : k < 2 ^ 64) : (natDigits k).length ≤ 20 := by
  obtain ⟨_, _, h3, _⟩ := natDigits_spec k
  rcases h3 with h3 | h3
  · omega
  · by_contra hn
    have := Nat.pow_le_pow_right (show 0 < 10 by omega)
      (show 20 ≤ (natDigits k).length - 1 by omega)
    have : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
    omega

theorem emitMag_spec {m : Machine} (ho : OutOk m) (hs : m.status = 0) (mag : UInt64) :
    EmitsTo m (emitMag m mag) (wordsOf (natDigits mag.toNat)) := by
  have hnd := ndig_eq mag
  have hL := natDigits_length_le mag.toNat mag.toNat_lt
  have hcap := ho.cap
  have hlen := ho.len
  generalize hnd' : (LeanExe.repeatWhile 20 ((1 : UInt64), mag / 10) (fun s => s.2 != 0)
    (fun s => (s.1 + 1, s.2 / 10))).1 = nd at hnd
  have hsum : (m.outLen + nd).toNat = m.outLen.toNat + nd.toNat := by
    rw [UInt64.toNat_add]; omega
  unfold emitMag
  simp only [hnd']
  by_cases hfit : m.outLen + nd > m.outCap
  · rw [if_pos hfit, fail_of_zero hs]
    right
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsum] at hfit
    refine ⟨by rw [wordsOf_length, ← hnd]; omega, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [if_neg hfit]
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsum] at hfit
    have hb : m.outLen.toNat + nd.toNat ≤ m.out.size := by have := ho.size; omega
    obtain ⟨hsize, hget⟩ := digits_loop m.out mag m.outLen nd hb (by omega)
    left
    refine ⟨by rw [wordsOf_length, ← hnd]; omega, rfl, ⟨?_, hsize, fun i hi => ?_, fun j hj => ?_⟩⟩
    · show (m.outLen + nd).toNat = _
      rw [hsum, wordsOf_length, hnd]
    · show _[i]! = _
      rw [hget i, if_neg (by omega)]
    · show _[m.outLen.toNat + j]! = _
      rw [wordsOf_length, ← hnd] at hj
      rw [hget, if_pos (by omega), wordsOf_get (by rw [← hnd]; exact hj)]
      obtain ⟨_, _, _, h4⟩ := natDigits_spec mag.toNat
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, h4 j (by rw [← hnd]; exact hj),
        UInt64.toNat_ofNat_of_lt' (by
          simp only [UInt64.size]
          have := Nat.mod_lt (mag.toNat / 10 ^ (m.outLen.toNat + nd.toNat - 1 -
            (m.outLen.toNat + j))) (show 10 > 0 by omega); omega)]
      rw [← hnd, show m.outLen.toNat + nd.toNat - 1 - (m.outLen.toNat + j) = nd.toNat - 1 - j by
        omega]

/-- `emitMag` on a machine whose outcome is decided keeps the registers of a failure. -/
theorem emitMag_failed {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status ≠ 0)
    (hsz : m.outCap.toNat ≤ m.out.size) (hle : m.outLen.toNat ≤ m.outCap.toNat)
    (hcap : m.outCap.toNat ≤ 2 ^ 24) (mag : UInt64) :
    FRegs m₀ (emitMag m mag) ∧ (emitMag m mag).status = m.status := by
  have hnd := ndig_eq mag
  have hL := natDigits_length_le mag.toNat mag.toNat_lt
  generalize hnd' : (LeanExe.repeatWhile 20 ((1 : UInt64), mag / 10) (fun s => s.2 != 0)
    (fun s => (s.1 + 1, s.2 / 10))).1 = nd at hnd
  unfold emitMag
  simp only [hnd']
  by_cases hfit : m.outLen + nd > m.outCap
  · rw [if_pos hfit, fail_of_status hs]; exact ⟨hf, rfl⟩
  · rw [if_neg hfit]
    have hlen : m.outLen.toNat + nd.toNat ≤ m.outCap.toNat := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hfit
      have := m.outLen.toNat_lt
      by_contra hn
      exact hfit (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hb : m.outLen.toNat + nd.toNat ≤ m.out.size := by omega
    obtain ⟨hsize, hget⟩ := digits_loop m.out mag m.outLen nd hb (by omega)
    refine ⟨⟨hf.forms, hf.runMode, hf.cap, hf.outCap, hf.outMark, ?_, ?_, fun i hi => ?_⟩, rfl⟩
    · show m₀.outLen.toNat ≤ (m.outLen + nd).toNat
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; have := hf.len; omega
    · show _ = _; rw [hsize, hf.size]
    · show _[i]! = _
      rw [hget i, if_neg (by have := hf.len; omega)]; exact hf.below i hi

/-- The written form of a fixnum. -/
theorem emitInt_spec {m : Machine} (ho : OutOk m) (hs : m.status = 0) {n : Int}
    (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    EmitsTo m (emitInt m (Int64.ofInt n)) (wordsOf (Demos.Scheme.Semantics.writeInt n)) := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_ofInt, Int64.toInt_zero]
    simp only [Int.bmod, Int64.size]
    split_ifs <;> omega
  rw [emitInt_eq]
  unfold Demos.Scheme.Semantics.writeInt
  by_cases hn : n < 0
  · have hx : Int64.ofInt n < 0 := hneg.mpr hn
    rw [if_pos hx, if_pos hx, if_pos hn]
    have hmag : (0 - Int64.ofInt n).toUInt64.toNat = n.natAbs := by
      show (0 - Int64.ofInt n).toUInt64.toBitVec.toNat = _
      rw [Int64.toBitVec_toUInt64, Int64.toBitVec_sub, Int64.toBitVec_ofInt, BitVec.toNat_sub]
      simp [BitVec.toNat_ofInt]
      omega
    rw [wordsOf_cons,
      show (45 : UInt8).toUInt64 :: wordsOf (Demos.Scheme.Semantics.natDigits n.natAbs) =
        [45] ++ wordsOf (Demos.Scheme.Semantics.natDigits n.natAbs) from rfl, ← hmag]
    by_cases hroom : m.outLen.toNat < m.outCap.toNat
    · refine EmitsTo.seq ho (Or.inl ⟨by simp; omega, by rw [emit_ok hroom]; rfl,
        emit_emitted ho hroom 45⟩) (fun ho₁ hs₁ => emitMag_spec ho₁ (by rw [hs₁, hs]) _) ?_
      intro hs₁; rw [emit_ok hroom] at hs₁; rw [hs] at hs₁; cases hs₁
    · rw [emit_full hroom, fail_of_zero hs]
      right
      have hf : FRegs m { m with status := S_OUTPUT, detail := 0, mode := DONE } :=
        ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl⟩
      obtain ⟨hf', hs'⟩ := emitMag_failed hf (by show S_OUTPUT ≠ 0; decide) ho.size ho.len ho.cap
        (0 - Int64.ofInt n).toUInt64
      exact ⟨by simp; omega, hs', hf'⟩
  · have hx : ¬ Int64.ofInt n < 0 := fun h => hn (hneg.mp h)
    rw [if_neg hx, if_neg hx, if_neg hn]
    have hmag : (Int64.ofInt n).toUInt64.toNat = n.natAbs := by
      show (Int64.ofInt n).toUInt64.toBitVec.toNat = _
      rw [Int64.toBitVec_toUInt64, Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
      have : n % ((2 ^ 64 : Nat) : Int) = n := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; omega
    rw [← hmag]
    exact emitMag_spec ho hs _


/-! ## Strings -/

theorem emit_heap (m : Machine) (b : UInt64) : (emit m b).heap = m.heap := by
  unfold emit; split
  · rfl
  · unfold fail; split <;> rfl

theorem emitsW_heap (m : Machine) : ∀ ws, (emitsW m ws).heap = m.heap
  | [] => rfl
  | b :: ws => by rw [emitsW_cons, emitsW_heap _ ws, emit_heap]

theorem emitsW_failed' {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status = S_OUTPUT)
    (ws : List UInt64) : (emitsW m ws).status = S_OUTPUT ∧ FRegs m₀ (emitsW m ws) :=
  (emitsW_failed hf hs ws).symm

/-- The escapes of the written form of a string (§6.7). -/
def escapeBytes (bs : List UInt8) : List UInt8 :=
  bs.flatMap fun c => if c == 34 || c == 92 then [92, c] else [c]

theorem escapeBytes_append (bs bs' : List UInt8) :
    escapeBytes (bs ++ bs') = escapeBytes bs ++ escapeBytes bs' := List.flatMap_append

theorem toUInt64_beq (c d : UInt8) : (c.toUInt64 == d.toUInt64) = (c == d) := by
  cases h : c == d
  · simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
    intro e; exact h (UInt8.toNat_inj.mp (by
      have := congrArg UInt64.toNat e; simpa only [UInt8.toNat_toUInt64] using this))
  · simp only [beq_iff_eq] at h ⊢; rw [h]

/-- The bytes that `emitString` writes for the bytes `bs`, with the escapes when it quotes. -/
def strText (quoted : Bool) (bs : List UInt8) : List UInt8 :=
  if quoted then escapeBytes bs else bs

theorem strText_take_succ (quoted : Bool) {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    strText quoted (bs.take (j + 1)) = strText quoted (bs.take j) ++
      (if quoted && (bs[j]! == 34 || bs[j]! == 92) then [92, bs[j]!] else [bs[j]!]) := by
  rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some,
    show bs[j]! = bs[j] from by simp [hj]]
  unfold strText
  cases quoted
  · simp
  · simp only [escapeBytes_append, if_true, Bool.true_and]
    unfold escapeBytes; simp

/-- The writes of `emitString` for a string of the bytes `bs`. -/
theorem emitString_spec {m : Machine} (ho : OutOk m) (hs : m.status = 0) {w : UInt64}
    {bs : List UInt8} (hlen : (fa m.heap w).toNat = bs.length)
    (hb : ∀ k < bs.length, stringByte m.heap w (UInt64.ofNat k) = (bs[k]!).toUInt64)
    (quoted : Bool) :
    EmitsTo m (emitString m w quoted) (wordsOf (strText quoted bs)) := by
  let body : UInt64 → Machine → Machine := fun i m =>
    let b := stringByte m.heap w i
    let m := if quoted && (b == 34 || b == 92) then emit m 92 else m
    emit m b
  let P : Nat → Machine → Prop := fun j st =>
    st.heap = m.heap ∧ EmitsTo m st (wordsOf (strText quoted (bs.take j)))
  have h0 : P 0 m := ⟨rfl, Or.inl ⟨by simp [strText, escapeBytes, wordsOf]; exact ho.len, rfl,
    by simp [strText, escapeBytes, wordsOf]; exact Emitted.nil m⟩⟩
  have hs' : ∀ j st, j < (fa m.heap w).toNat → P j st → P (j + 1) (body (UInt64.ofNat j) st) := by
    rintro j st hj ⟨hheap, hP⟩
    rw [hlen] at hj
    have hbj := hb j hj
    have hbody : body (UInt64.ofNat j) st = emitsW st
        (wordsOf (if quoted && (bs[j]! == 34 || bs[j]! == 92) then [92, bs[j]!]
          else [bs[j]!])) := by
      show (let b := stringByte st.heap w (UInt64.ofNat j)
        let m := if quoted && (b == 34 || b == 92) then emit st 92 else st
        emit m b) = _
      simp only [hheap, hbj]
      rw [show (34 : UInt64) = (34 : UInt8).toUInt64 from rfl,
        show (92 : UInt64) = (92 : UInt8).toUInt64 from rfl, toUInt64_beq, toUInt64_beq]
      split <;> rfl
    refine ⟨by rw [hbody, emitsW_heap, hheap], ?_⟩
    rw [hbody, strText_take_succ quoted hj, wordsOf_append]
    exact EmitsTo.seq ho hP (fun ho₁ hs₁ => emitsW_spec ho₁ (by rw [hs₁, hs]) _)
      (fun hs₁ hf₁ => emitsW_failed' hf₁ hs₁ _)
  have := LeanExe.Dialect.loop_induction (n := fa m.heap w) (init := m) (f := body) P h0 hs'
  rw [hlen] at this
  have h2 := this.2
  simp only [List.take_length] at h2
  exact h2

/-! ## Bytes of chunks -/

private theorem fd_ref' (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fd h (ref i) = (h[i]!).d := by
  unfold fd; rw [slotAt_ref h hi]

theorem repeatWhile_true {α : Type} (n : UInt64) (init : α) (f : α → α) :
    LeanExe.repeatWhile n init (fun _ => true) f = f^[n.toNat] init := by
  unfold LeanExe.repeatWhile
  generalize n.toNat = k
  induction k generalizing init with
  | zero => rfl
  | succ k ih => rw [LeanExe.repeatWhile.go]; simp only [if_true]; rw [ih]; rfl

/-- The walk along a chain of chunks reaches its `q`-th chunk. -/
theorem chunk_walk {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ q < cs.length,
      (fa h)^[q] c = ref cs[q]!
  | _, [], _, q, hq => absurd hq (by simp)
  | c, i :: cs, ⟨ho, _, _, hr⟩, q, hq => by
    cases q with
    | zero => rw [Function.iterate_zero, id, ho.1]; rfl
    | succ q =>
      rw [Function.iterate_succ_apply, ho.1, fa_ref h ho.lt, chunk_walk hr q (by simpa using hq)]
      rfl

theorem chunkList_obj {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ q < cs.length,
      Obj t (ref cs[q]!) cs[q]! ∧ kindByte (h[cs[q]!]!).kind = K_CHUNK ∧ ok (h[cs[q]!]!).kind
  | _, [], _, q, hq => absurd hq (by simp)
  | c, i :: cs, ⟨ho, hk, hok, hr⟩, q, hq => by
    cases q with
    | zero => simp only [List.getElem!_cons_zero]; exact ⟨⟨rfl, ho.2⟩, hk, hok⟩
    | succ q =>
      have := chunkList_obj hr q (by simpa using hq)
      simpa using this

/-- Byte `k` of a string whose chunks are `cs` is the chunk's byte. -/
theorem stringByte_eq {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {w : UInt64} {i : Nat}
    {cs : List Nat} (hw : w = ref i) (hi : i < 2 ^ 61) (hcl : ChunkList h t ok (h[i]!).b cs)
    {k : Nat} (hk : k < 24 * cs.length) (hk32 : k < 2 ^ 32) :
    stringByte h w (UInt64.ofNat k) = chunkByte h cs[k / 24]! (k % 24) := by
  have hkn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have hq : (UInt64.ofNat k / 24).toNat = k / 24 := by rw [UInt64.toNat_div, hkn]; rfl
  have hr : (UInt64.ofNat k % 24).toNat = k % 24 := by rw [UInt64.toNat_mod, hkn]; rfl
  have hwalk := chunk_walk hcl (k / 24) (by omega)
  have hobj := (chunkList_obj hcl (k / 24) (by omega)).1
  unfold stringByte chunkByte
  rw [hw, fb_ref h hi, repeatWhile_true, hq, hwalk]
  simp only
  have h8 : (8 * (UInt64.ofNat k % 24 % 8)) = UInt64.ofNat (8 * (k % 24 % 8)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt64.toNat_mod, hr, UInt64.toNat_ofNat_of_lt' (by
      simp only [UInt64.size]; omega)]
    simp only [show (8 : UInt64).toNat = 8 from rfl]; omega
  rw [h8]
  by_cases h1 : UInt64.ofNat k % 24 < 8
  · have : k % 24 / 8 % 3 = 0 := by
      rw [UInt64.lt_iff_toNat_lt, hr] at h1; simp only [show (8 : UInt64).toNat = 8 from rfl] at h1
      omega
    rw [if_pos h1, fb_ref h hobj.lt]
    simp only [this]; rfl
  · rw [if_neg h1]
    rw [UInt64.lt_iff_toNat_lt, hr] at h1; simp only [show (8 : UInt64).toNat = 8 from rfl] at h1
    by_cases h2 : UInt64.ofNat k % 24 < 16
    · have : k % 24 / 8 % 3 = 1 := by
        rw [UInt64.lt_iff_toNat_lt, hr] at h2
        simp only [show (16 : UInt64).toNat = 16 from rfl] at h2
        omega
      rw [if_pos h2, fc_ref h hobj.lt]
      simp only [this]; rfl
    · have : k % 24 / 8 % 3 = 2 := by
        rw [UInt64.lt_iff_toNat_lt, hr] at h2
        simp only [show (16 : UInt64).toNat = 16 from rfl] at h2
        omega
      rw [if_neg h2, fd_ref' h hobj.lt]
      simp only [this]; rfl

/-- Byte `r` of a packed word. -/
theorem pk_byte_shift : ∀ (l : List UInt8) (r : Nat), l.length ≤ 8 → r < l.length →
    ((pk l >>> UInt64.ofNat (8 * r)) &&& 255) = (l[r]!).toUInt64
  | [], _, _, hr => absurd hr (by simp)
  | b :: l, r, hl, hr => by
    have hpk := (pk_toNat (b :: l) hl).1
    have hpkl := pk_toNat l (by simp at hl; omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hpk,
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; simp at hr hl; omega),
      show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
    simp only [List.foldr_cons]
    have hb : b.toNat < 256 := b.toNat_lt
    rw [Nat.mod_eq_of_lt (show 8 * r < 64 by simp at hr hl; omega)]
    cases r with
    | zero => simp
    | succ r =>
      have ih := pk_byte_shift l r (by simp at hl; omega) (by simpa using hr)
      have ih' := congrArg UInt64.toNat ih
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hpkl.1,
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; simp at hr hl; omega),
        show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64,
        Nat.mod_eq_of_lt (show 8 * r < 64 by simp at hr hl; omega)] at ih'
      rw [List.getElem!_cons_succ, ← ih']
      rw [show 8 * (r + 1) = 8 + 8 * r by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

/-- Byte `k` of chunks that hold the bytes `bs`. -/
theorem chunkByte_strBytes {h : Array Slot} {cs : List Nat} {bs : List UInt8}
    (hb : StrBytes h cs bs) {k : Nat} (hk : k < bs.length) (hkc : k < 24 * cs.length) :
    chunkByte h cs[k / 24]! (k % 24) = (bs[k]!).toUInt64 := by
  have hp := hb (k / 8) (by omega)
  unfold payload at hp
  unfold chunkByte
  have e1 : k / 8 / 3 = k / 24 := by omega
  have e2 : (⟨k / 8 % 3 + 1, by omega⟩ : Fin 4) = ⟨k % 24 / 8 % 3 + 1, by omega⟩ := by
    ext; simp only; omega
  rw [e1, e2] at hp
  rw [hp, packWord_eq, show k % 24 % 8 = k % 8 by omega]
  rw [pk_byte_shift _ _ (by simp) (by simp; omega)]
  congr 1
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    if_pos (by omega), List.getElem?_drop]
  congr 2
  omega

/-! ## The texts of the table -/

/-- The words of the text of the table's entry `e`. -/
def entryWordsOf (e : UInt64) : List UInt64 :=
  (List.range (names[(e * 6 + 1).toNat]!).toNat).map fun i =>
    (names[(e * 6 + 2 + UInt64.ofNat i / 8).toNat]! >>> (8 * (UInt64.ofNat i % 8))) &&& 255

theorem emitEntry_eq (m : Machine) (e : UInt64) :
    emitEntry names m e = emitsW m (entryWordsOf e) := by
  unfold emitEntry entryWordsOf
  exact loop_emit _ _ m

theorem texts_agree :
    entryWordsOf M_T_UNSPEC = wordsOf (Demos.Scheme.Semantics.bytes "#<unspecified>") ∧
    entryWordsOf M_T_UNDEF = wordsOf (Demos.Scheme.Semantics.bytes "#<undefined>") ∧
    entryWordsOf M_T_EOF = wordsOf (Demos.Scheme.Semantics.bytes "#<eof>") ∧
    entryWordsOf M_T_PROC = wordsOf (Demos.Scheme.Semantics.bytes "#<procedure>") ∧
    entryWordsOf M_T_SPACE = wordsOf (Demos.Scheme.Semantics.bytes "#\\space") ∧
    entryWordsOf M_T_NEWLINE = wordsOf (Demos.Scheme.Semantics.bytes "#\\newline") := by
  decide +kernel


/-! ## Atoms -/

theorem beq_of_tag {w w' : UInt64} (h : w &&& 7 ≠ w' &&& 7) : (w == w') = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact h rfl

theorem charCode_of_charWord (c : UInt8) : charCode (charWord c) = c.toUInt64 := by
  apply UInt64.toNat_inj.mp
  unfold charCode
  rw [UInt64.toNat_shiftRight, charWord_toNat, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  omega

theorem emitsW_two (m : Machine) (a b : UInt64) : emit (emit m a) b = emitsW m [a, b] := rfl

theorem emitsW_three (m : Machine) (a b c : UInt64) :
    emit (emit (emit m a) b) c = emitsW m [a, b, c] := rfl

theorem emitsW_one (m : Machine) (a : UInt64) : emit m a = emitsW m [a] := rfl

/-- `emitString` on a machine whose outcome is the output limit keeps it. -/
theorem emitString_failed {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status = S_OUTPUT)
    (w : UInt64) (quoted : Bool) :
    (emitString m w quoted).status = S_OUTPUT ∧ FRegs m₀ (emitString m w quoted) := by
  let body : UInt64 → Machine → Machine := fun i m =>
    let b := stringByte m.heap w i
    let m := if quoted && (b == 34 || b == 92) then emit m 92 else m
    emit m b
  let P : Nat → Machine → Prop := fun _ st => st.status = S_OUTPUT ∧ FRegs m₀ st
  have hs' : ∀ j st, j < (fa m.heap w).toNat → P j st → P (j + 1) (body (UInt64.ofNat j) st) := by
    rintro j st _ ⟨hst, hfr⟩
    simp only [P, body]
    split
    · obtain ⟨h1, h2⟩ := emit_failed hfr (by rw [hst]; decide) 92
      obtain ⟨h3, h4⟩ := emit_failed h1 (by rw [h2, hst]; decide)
        (stringByte st.heap w (UInt64.ofNat j))
      exact ⟨by rw [h4, h2, hst], h3⟩
    · obtain ⟨h1, h2⟩ := emit_failed hfr (by rw [hst]; decide)
        (stringByte st.heap w (UInt64.ofNat j))
      exact ⟨by rw [h2, hst], h1⟩
  exact LeanExe.Dialect.loop_induction (n := fa m.heap w) (init := m) (f := body) P ⟨hs, hf⟩ hs'

theorem bytes_f : wordsOf (Demos.Scheme.Semantics.bytes "#f") = [35, 102] := by decide +kernel
theorem bytes_t : wordsOf (Demos.Scheme.Semantics.bytes "#t") = [35, 116] := by decide +kernel
theorem bytes_nil : wordsOf (Demos.Scheme.Semantics.bytes "()") = [40, 41] := by decide +kernel

/-- The written or the displayed form of a string. -/
theorem emitAtom_str {φ : LocMap} {t : Nat} {T : TopRel} {s : State} {m : Machine} {ws : UInt64}
    {i : Nat} {cs : List Nat} {tag : Loc} {ls : List Loc} {mm : Bool} (ho : OutOk m)
    (hs : m.status = 0) (hst : StoreRep φ m.heap t T s)
    (hstr : StrShape m.heap t mm ws i ls.length cs)
    (hls : ∀ j < ls.length, φ ls[j]! = some (.byte cs[j / 24]! (j % 24))) :
    EmitsTo m (emitAtom names m ws) (wordsOf (atomText (m.flags &&& F_DISPLAY != 0) s
      (.str tag ls mm))) := by
  obtain ⟨ho', hk, hlen, hn32, hcsl, hcl⟩ := hstr
  have hi := ho'.lt
  have ht : ws &&& 7 = 1 := by rw [ho'.1]; exact tag_ref hi
  have h1 : isFix ws = false := by unfold isFix; rw [ht]; rfl
  have h2 : isChar ws = false := by unfold isChar; rw [ht]; rfl
  have h3 : isPrim ws = false := by unfold isPrim; rw [ht]; rfl
  have hF : (ws == FALSE) = false := beq_of_tag (by rw [ht]; decide)
  have hT : (ws == TRUE) = false := beq_of_tag (by rw [ht]; decide)
  have hN : (ws == NILV) = false := beq_of_tag (by rw [ht]; decide)
  have hU : (ws == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
  have hD : (ws == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
  have hE : (ws == EOFV) = false := beq_of_tag (by rw [ht]; decide)
  have hkind : kindAt m.heap ws = K_STRING := by
    rw [kindAt_obj _ ho', hk]; exact kindByte_flagged _ _ (by decide)
  have hks : (K_STRING == K_SYMBOL) = false := rfl
  have hfa : (fa m.heap ws).toNat = (charsOf s ls).length := by
    rw [ho'.1, fa_ref _ hi, hlen, charsOf, List.length_map]
    exact UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hbytes : ∀ k < (charsOf s ls).length,
      stringByte m.heap ws (UInt64.ofNat k) = ((charsOf s ls)[k]!).toUInt64 := by
    intro k hk
    rw [charsOf, List.length_map] at hk
    rw [stringByte_eq ho'.1 hi hcl (by omega) (by omega)]
    obtain ⟨_, c, hc, _, _, _, hcb⟩ := hst _ _ (hls k hk)
    rw [hcb, charsOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some]
    rw [show ls[k] = ls[k]! from by simp [hk], hc]
  unfold emitAtom
  simp only [h1, hF, hT, hN, hU, hD, hE, h2, h3, hkind, hks, Bool.false_eq_true, if_false,
    beq_self_eq_true, if_true]
  cases hdisp : (m.flags &&& F_DISPLAY != 0)
  · simp only [Bool.false_eq_true, if_false]
    show EmitsTo m _ (wordsOf (Demos.Scheme.Semantics.writeStr (charsOf s ls)))
    unfold Demos.Scheme.Semantics.writeStr
    rw [show (34 : UInt8) :: ((charsOf s ls).flatMap fun c =>
        if c == 34 || c == 92 then [92, c] else [c]) ++ [34] =
        [34] ++ strText true (charsOf s ls) ++ [34] from rfl, wordsOf_append, wordsOf_append]
    have hheap1 : (emit m 34).heap = m.heap := emit_heap m 34
    have hin : EmitsTo m (emitString (emit m 34) ws true)
        (wordsOf [34] ++ wordsOf (strText true (charsOf s ls))) := by
      refine EmitsTo.seq ho (by rw [emitsW_one]; exact emitsW_spec ho hs [34])
        (fun ho1 hs1 => ?_) (fun hs1 hf1 => emitString_failed hf1 hs1 ws true)
      have hfa1 : (fa (emit m 34).heap ws).toNat = (charsOf s ls).length := by
        rw [hheap1]; exact hfa
      exact emitString_spec ho1 (by rw [hs1, hs]) hfa1
        (fun k hk => by rw [hheap1]; exact hbytes k hk) true
    refine EmitsTo.seq ho hin
      (fun ho2 hs2 => by rw [emitsW_one]; exact emitsW_spec ho2 (by rw [hs2, hs]) [34])
      (fun hs2 hf2 => by rw [emitsW_one]; exact emitsW_failed' hf2 hs2 _)
  · simp only [if_true]
    exact emitString_spec ho hs hfa hbytes false

/-- The written form of an atom, or its displayed form under the flag `F_DISPLAY`. -/
theorem emitAtom_spec {φ : LocMap} {t : Nat} {T : TopRel} {s : State} {m : Machine} {w : UInt64}
    {v : Val} (ho : OutOk m) (hs : m.status = 0) (hv : ValRep φ m.heap t T w v)
    (hst : StoreRep φ m.heap t T s) (hatom : IsAtom v) :
    EmitsTo m (emitAtom names m w) (wordsOf (atomText (m.flags &&& F_DISPLAY != 0) s v)) := by
  have htexts := texts_agree
  obtain ⟨tU, tD, tE, tP, tS, tN⟩ := htexts
  cases hv with
  | bool b =>
    cases b
    · have : emitAtom names m (boolV false) = emitsW m [35, 102] := rfl
      rw [this, show atomText _ s (.bool false) = Demos.Scheme.Semantics.bytes "#f" from rfl,
        bytes_f]
      exact emitsW_spec ho hs _
    · have : emitAtom names m (boolV true) = emitsW m [35, 116] := rfl
      rw [this, show atomText _ s (.bool true) = Demos.Scheme.Semantics.bytes "#t" from rfl,
        bytes_t]
      exact emitsW_spec ho hs _
  | @int n h1 h2 =>
    have hfix : isFix (fixWord n) = true := by unfold isFix; rw [tag_fixWord]; rfl
    unfold emitAtom
    rw [if_pos hfix, fixVal_fixWord h1 h2]
    exact emitInt_spec ho hs h1 h2
  | @char c hc =>
    have ht := tag_charWord c
    have h1 : isFix (charWord c) = false := by unfold isFix; rw [ht]; rfl
    have h2 : isChar (charWord c) = true := by unfold isChar; rw [ht]; rfl
    have hF : (charWord c == FALSE) = false := beq_of_tag (by rw [ht]; decide)
    have hT : (charWord c == TRUE) = false := beq_of_tag (by rw [ht]; decide)
    have hN : (charWord c == NILV) = false := beq_of_tag (by rw [ht]; decide)
    have hU : (charWord c == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
    have hD : (charWord c == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
    have hE : (charWord c == EOFV) = false := beq_of_tag (by rw [ht]; decide)
    unfold emitAtom
    simp only [h1, hF, hT, hN, hU, hD, hE, h2, Bool.false_eq_true, if_false, if_true,
      charCode_of_charWord]
    cases hdisp : (m.flags &&& F_DISPLAY != 0)
    · simp only [Bool.false_eq_true, if_false]
      unfold atomText
      simp only [Bool.false_eq_true, if_false]
      unfold Demos.Scheme.Semantics.writeChar
      by_cases h32 : c = 32
      · subst h32
        simp only [show ((32 : UInt8).toUInt64 == 32) = true from rfl,
          show ((32 : UInt8) == 32) = true from rfl, if_true]
        rw [emitEntry_eq, tS]; exact emitsW_spec ho hs _
      by_cases h10 : c = 10
      · subst h10
        simp only [show ((10 : UInt8).toUInt64 == 32) = false from rfl,
          show ((10 : UInt8).toUInt64 == 10) = true from rfl,
          show ((10 : UInt8) == 32) = false from rfl, show ((10 : UInt8) == 10) = true from rfl,
          Bool.false_eq_true, if_false, if_true]
        rw [emitEntry_eq, tN]
        exact emitsW_spec ho hs _
      have e32 : (c.toUInt64 == 32) = false := by
        rw [show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, toUInt64_beq]
        simpa using h32
      have e10 : (c.toUInt64 == 10) = false := by
        rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, toUInt64_beq]
        simpa using h10
      have f32 : (c == 32) = false := by simpa using h32
      have f10 : (c == 10) = false := by simpa using h10
      simp only [e32, e10, f32, f10, Bool.false_eq_true, if_false]
      rw [emitsW_three]
      exact emitsW_spec ho hs _
    · simp only [if_true]
      unfold atomText
      simp only [if_true]
      rw [emitsW_one]
      exact emitsW_spec ho hs _
  | @sym _ x hsy =>
    obtain ⟨i, ho', hk, j, cs, hstr, hb⟩ := hsy
    have hi := ho'.lt
    have ht : w &&& 7 = 1 := by rw [ho'.1]; exact tag_ref hi
    have h1 : isFix w = false := by unfold isFix; rw [ht]; rfl
    have h2 : isChar w = false := by unfold isChar; rw [ht]; rfl
    have h3 : isPrim w = false := by unfold isPrim; rw [ht]; rfl
    have hF : (w == FALSE) = false := beq_of_tag (by rw [ht]; decide)
    have hT : (w == TRUE) = false := beq_of_tag (by rw [ht]; decide)
    have hN : (w == NILV) = false := beq_of_tag (by rw [ht]; decide)
    have hU : (w == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
    have hD : (w == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
    have hE : (w == EOFV) = false := beq_of_tag (by rw [ht]; decide)
    have hkind : kindAt m.heap w = K_SYMBOL := by
      rw [kindAt_obj _ ho']; exact hk.kindByte
    unfold emitAtom
    simp only [h1, hF, hT, hN, hU, hD, hE, h2, h3, hkind, Bool.false_eq_true, if_false,
      beq_self_eq_true, if_true]
    have hfa : fa m.heap w = (m.heap[i]!).a := by rw [ho'.1]; exact fa_ref _ hi
    rw [hfa]
    obtain ⟨hoj, _, hlenj, hn32, hcsl, hcl⟩ := hstr
    have hfaj : fa m.heap (m.heap[i]!).a = UInt64.ofNat x.length := by
      rw [hoj.1, fa_ref _ hoj.lt]; exact hlenj
    have hspec := emitString_spec ho hs (w := (m.heap[i]!).a) (bs := x)
      (by rw [hfaj]; exact UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega))
      (fun k hk => by
        rw [stringByte_eq hoj.1 hoj.lt hcl (by omega) (by omega)]
        exact chunkByte_strBytes hb hk (by omega)) false
    exact hspec
  | nil =>
    have : emitAtom names m NILV = emitsW m [40, 41] := rfl
    rw [this, show atomText _ s .nil = Demos.Scheme.Semantics.bytes "()" from rfl, bytes_nil]
    exact emitsW_spec ho hs _
  | unspecified =>
    have : emitAtom names m UNSPEC = emitEntry names m M_T_UNSPEC := rfl
    rw [this, emitEntry_eq, tU]; exact emitsW_spec ho hs _
  | undefined =>
    have : emitAtom names m UNDEF = emitEntry names m M_T_UNDEF := rfl
    rw [this, emitEntry_eq, tD]; exact emitsW_spec ho hs _
  | eof =>
    have : emitAtom names m EOFV = emitEntry names m M_T_EOF := rfl
    rw [this, emitEntry_eq, tE]; exact emitsW_spec ho hs _
  | pair _ _ _ _ => exact absurd hatom id
  | vec _ _ _ => exact absurd hatom id
  | str hstr _ hls => exact emitAtom_str ho hs hst hstr hls
  | @prim tag p c hp htag =>
    have hc := hp.lt
    have ht : mkPrim c &&& 7 = 4 := tag_mkPrim hc
    have h1 : isFix (mkPrim c) = false := by unfold isFix; rw [ht]; rfl
    have h2 : isChar (mkPrim c) = false := by unfold isChar; rw [ht]; rfl
    have h3 : isPrim (mkPrim c) = true := by unfold isPrim; rw [ht]; rfl
    have hF : (mkPrim c == FALSE) = false := beq_of_tag (by rw [ht]; decide)
    have hT : (mkPrim c == TRUE) = false := beq_of_tag (by rw [ht]; decide)
    have hN : (mkPrim c == NILV) = false := beq_of_tag (by rw [ht]; decide)
    have hU : (mkPrim c == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
    have hD : (mkPrim c == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
    have hE : (mkPrim c == EOFV) = false := beq_of_tag (by rw [ht]; decide)
    unfold emitAtom
    simp only [h1, hF, hT, hN, hU, hD, hE, h2, h3, Bool.false_eq_true, if_false, if_true]
    rw [emitEntry_eq, show atomText _ s (.proc tag (.prim p)) = _ from rfl, tP]
    exact emitsW_spec ho hs _
  | closure ho' hk _ _ _ =>
    have hi := ho'.lt
    have ht : w &&& 7 = 1 := by rw [ho'.1]; exact tag_ref hi
    have h1 : isFix w = false := by unfold isFix; rw [ht]; rfl
    have h2 : isChar w = false := by unfold isChar; rw [ht]; rfl
    have h3 : isPrim w = false := by unfold isPrim; rw [ht]; rfl
    have hF : (w == FALSE) = false := beq_of_tag (by rw [ht]; decide)
    have hT : (w == TRUE) = false := beq_of_tag (by rw [ht]; decide)
    have hN : (w == NILV) = false := beq_of_tag (by rw [ht]; decide)
    have hU : (w == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
    have hD : (w == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
    have hE : (w == EOFV) = false := beq_of_tag (by rw [ht]; decide)
    have hkind : kindAt m.heap w = K_CLOSURE := by rw [kindAt_obj _ ho', hk]; decide
    unfold emitAtom
    simp only [h1, hF, hT, hN, hU, hD, hE, h2, h3, hkind, Bool.false_eq_true, if_false,
      show (K_CLOSURE == K_SYMBOL) = false from rfl, show (K_CLOSURE == K_STRING) = false from rfl]
    rw [emitEntry_eq]
    simp only [atomText]
    rw [← tP]
    exact emitsW_spec ho hs _
  | escape ho' hk _ _ =>
    have hi := ho'.lt
    have ht : w &&& 7 = 1 := by rw [ho'.1]; exact tag_ref hi
    have h1 : isFix w = false := by unfold isFix; rw [ht]; rfl
    have h2 : isChar w = false := by unfold isChar; rw [ht]; rfl
    have h3 : isPrim w = false := by unfold isPrim; rw [ht]; rfl
    have hF : (w == FALSE) = false := beq_of_tag (by rw [ht]; decide)
    have hT : (w == TRUE) = false := beq_of_tag (by rw [ht]; decide)
    have hN : (w == NILV) = false := beq_of_tag (by rw [ht]; decide)
    have hU : (w == UNSPEC) = false := beq_of_tag (by rw [ht]; decide)
    have hD : (w == UNDEF) = false := beq_of_tag (by rw [ht]; decide)
    have hE : (w == EOFV) = false := beq_of_tag (by rw [ht]; decide)
    have hkind : kindAt m.heap w = K_ESCAPE := by rw [kindAt_obj _ ho', hk]; decide
    unfold emitAtom
    simp only [h1, hF, hT, hN, hU, hD, hE, h2, h3, hkind, Bool.false_eq_true, if_false,
      show (K_ESCAPE == K_SYMBOL) = false from rfl, show (K_ESCAPE == K_STRING) = false from rfl]
    rw [emitEntry_eq]
    simp only [atomText]
    rw [← tP]
    exact emitsW_spec ho hs _


/-! ## Steps of the printer -/

theorem step_PRINT (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = PRINT) :
    step names src m = printStep names m := by
  unfold step
  simp [hm, PRINT, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ,
    CASECL, TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT]

theorem step_PRINTK (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = PRINTK) :
    step names src m = printFrame m := by
  unfold step
  simp [hm, PRINT, PRINTK, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND,
    EXP_QQ, CASECL, TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT]

/-- `m'` differs from `m` only in the registers of the printer and in the arena, the allocation
index, and the free list, from which its frames come. -/
def PRegs (m m' : Machine) : Prop :=
  m' = { m with
    heap := m'.heap, top := m'.top, val := m'.val, x := m'.x, k := m'.k,
    mode := m'.mode, out := m'.out, outLen := m'.outLen, free := m'.free, nfree := m'.nfree }

theorem PRegs.refl (m : Machine) : PRegs m m := rfl

theorem PRegs.trans {m₁ m₂ m₃ : Machine} (h₁ : PRegs m₁ m₂) (h₂ : PRegs m₂ m₃) : PRegs m₁ m₃ := by
  unfold PRegs at *; rw [h₂, h₁]

theorem FRegs.congr {m₀ m m' : Machine} (hf : FRegs m₀ m) (h1 : m'.forms = m.forms)
    (h2 : m'.runMode = m.runMode) (h3 : m'.cap = m.cap) (h4 : m'.outCap = m.outCap)
    (h5 : m'.outMark = m.outMark) (h6 : m'.outLen = m.outLen) (h7 : m'.out = m.out) :
    FRegs m₀ m' :=
  ⟨h1.trans hf.forms, h2.trans hf.runMode, h3.trans hf.cap, h4.trans hf.outCap,
    h5.trans hf.outMark, by rw [h6]; exact hf.len, by rw [h7]; exact hf.size,
    fun i hi => by rw [h7]; exact hf.below i hi⟩

theorem PRegs.forms {m m' : Machine} (hr : PRegs m m') : m'.forms = m.forms := by rw [hr]
theorem PRegs.runMode {m m' : Machine} (hr : PRegs m m') : m'.runMode = m.runMode := by rw [hr]
theorem PRegs.cap {m m' : Machine} (hr : PRegs m m') : m'.cap = m.cap := by rw [hr]
theorem PRegs.outCap {m m' : Machine} (hr : PRegs m m') : m'.outCap = m.outCap := by rw [hr]
theorem PRegs.outMark {m m' : Machine} (hr : PRegs m m') : m'.outMark = m.outMark := by rw [hr]
theorem PRegs.status {m m' : Machine} (hr : PRegs m m') : m'.status = m.status := by rw [hr]
theorem PRegs.flags {m m' : Machine} (hr : PRegs m m') : m'.flags = m.flags := by rw [hr]
theorem PRegs.aux {m m' : Machine} (hr : PRegs m m') : m'.aux = m.aux := by rw [hr]

/-- The shape after a change of the output buffer's contents and length within its capacity. -/
theorem PrintSim.inv_of_out {m m' : Machine} (hm : Inv m) (h1 : m'.heap = m.heap)
    (h2 : m'.cap = m.cap) (h3 : m'.top = m.top) (h4 : m'.out.size = m.out.size)
    (h5 : m'.outLen.toNat ≤ m'.outCap.toNat) (h6 : m'.outCap = m.outCap) (h7 : m'.free = m.free)
    (h8 : m'.nfree = m.nfree) : Inv m' := by
  have hf : freeSlots m' = freeSlots m := by unfold freeSlots; rw [h1, h7, h8]
  exact ⟨by rw [h1, h2]; exact hm.size, by rw [h2]; exact hm.cap_le, by rw [h3]; exact hm.top_pos,
    by rw [h3, h2]; exact hm.top_le, by rw [h4, h6, h2]; exact hm.out_size, h5,
    by rw [h6]; exact hm.outCap_le, by rw [hf, h1, h3, h7]; exact hm.freeList,
    by rw [hf, h8]; exact hm.freeLen, by rw [hf, h1]; exact hm.freeKind,
    by rw [h1, h3]; exact hm.unmarked⟩

theorem Emitted.congr {m₀ m₁ m₂ m₃ : Machine} {ws : List UInt64} (h : Emitted m₁ m₂ ws)
    (h1 : m₁.out = m₀.out) (h2 : m₁.outLen = m₀.outLen) (h3 : m₃.out = m₂.out)
    (h4 : m₃.outLen = m₂.outLen) : Emitted m₀ m₃ ws :=
  ⟨by rw [h4, ← h2]; exact h.len, by rw [h3, ← h1]; exact h.size,
    fun i hi => by rw [h3, ← h1]; exact h.below i (by rw [h2]; exact hi),
    fun j hj => by rw [h3, ← h2]; exact h.new j hj⟩

/-- A frame's kind byte is not 0. -/
theorem PrintSim.frame_ne {sub : UInt64} (hs : sub < 256) : kindByte (mkKind K_FRAME sub 0) ≠ 0 := by
  rw [kindByte_mkKind (by decide) (by have : sub.toNat < 256 := hs; show sub.toNat < 65536; omega)]
  decide

/-- A chunk of a chain is a slot in use. -/
theorem PrintSim.chunk_used {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {c : UInt64}
    {cs : List Nat} (hcl : ChunkList h t ok c cs) {q : Nat} (hq : q < cs.length) :
    Used h t cs[q]! :=
  (chunkList_obj hcl q hq).1.used (by rw [(chunkList_obj hcl q hq).2.1]; decide)

theorem FRegs.pregs {m₀ m m' : Machine} (hf : FRegs m₀ m) (hr : PRegs m m')
    (hl : m'.outLen = m.outLen) (ho : m'.out = m.out) : FRegs m₀ m' :=
  hf.congr hr.forms hr.runMode hr.cap hr.outCap hr.outMark hl ho

theorem pushFrame_failed {m₀ m : Machine} (hf : FRegs m₀ m) (hs : m.status ≠ 0)
    (sub b c d : UInt64) :
    FRegs m₀ (pushFrame m sub b c d) ∧ (pushFrame m sub b c d).status = m.status := by
  unfold pushFrame allocSlot
  split
  · exact ⟨hf.congr rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  · rw [fail_of_status hs]; split <;> exact ⟨hf.congr rfl rfl rfl rfl rfl rfl rfl, rfl⟩

section printer

variable (φ : LocMap) (T : TopRel) (s : State) (h0 : Array Slot) (t0 : Nat) (d : Bool)

/-- The machine during the printer's run from a start with the arena `h0` and the allocation index
`t0`: the shape, no decided outcome, the slots in use at the start and slot 0 unchanged, a frame in
every slot in use that was not in use at the start, and the flag `F_DISPLAY` as `d`. -/
structure PInv (m : Machine) : Prop where
  inv : Inv m
  live : m.status = 0
  top : t0 ≤ m.top.toNat
  agree : ∀ i, Used h0 t0 i → m.heap[i]! = h0[i]!
  zero : m.heap[0]! = h0[0]!
  frames : ∀ i, ¬ Used h0 t0 i → Used m.heap m.top.toNat i →
    kindByte (m.heap[i]!).kind = K_FRAME ∧ FrameFree (m.heap[i]!).kind
  disp : (m.flags &&& F_DISPLAY != 0) = d

/-- A run of the printer from `m` to `m'` that wrote the bytes `p`, allocated at most as many
slots, and changed no slot in use at `m` but `F`. -/
structure Pre (m m' : Machine) (p : List UInt8) (F : Nat) : Prop where
  inv : PInv h0 t0 d m'
  out : Emitted m m' (wordsOf p)
  cost : room m ≤ room m' + p.length
  grow : m.top.toNat ≤ m'.top.toNat
  agree : ∀ i, Used m.heap m.top.toNat i → i ≠ F → m'.heap[i]! = m.heap[i]!
  regs : PRegs m m'

/-- The end of the printer's run from `m` for the bytes `b`: `PRINTK` with `K` on top and `b`
written, the output limit only when `b` does not fit, or out of space only when the free slots are
at most the length of `b`. -/
def Ends (m : Machine) (b : List UInt8) (K : UInt64) (F : Nat) (m' : Machine) : Prop :=
  (Pre h0 t0 d m m' b F ∧ m'.mode = PRINTK ∧ m'.k = K) ∨
  (m'.status = S_OUTPUT ∧ m.outCap.toNat < m.outLen.toNat + b.length ∧ FRegs m m') ∨
  (m'.status = S_SPACE ∧ room m ≤ b.length ∧ FRegs m m')

variable {φ T s h0 t0 d}

/-- A slot in use at the start is in use during the run. -/
theorem PInv.used {m : Machine} (hp : PInv h0 t0 d m) {i : Nat} (hi : Used h0 t0 i) :
    Used m.heap m.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := hp.top; omega, by rw [hp.agree i hi]; exact hi.2.2⟩

/-- A slot in use at the start of a run of the printer is in use at its end. -/
theorem Pre.used {m m' : Machine} {p : List UInt8} {F : Nat} (h : Pre h0 t0 d m m' p F) {i : Nat}
    (hi : Used m.heap m.top.toNat i) (hiF : i ≠ F) : Used m'.heap m'.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := h.grow; omega, by rw [h.agree i hi hiF]; exact hi.2.2⟩

theorem Pre.fregs {m m' : Machine} {p : List UInt8} {F : Nat} (h : Pre h0 t0 d m m' p F) :
    FRegs m m' := by
  have hr := h.regs
  exact ⟨hr.forms, hr.runMode, hr.cap, hr.outCap, hr.outMark, by rw [h.out.len]; omega,
    h.out.size, h.out.below⟩

theorem Pre.trans {m₁ m₂ m₃ : Machine} {p q : List UInt8} {F F' : Nat}
    (h₁ : Pre h0 t0 d m₁ m₂ p F) (h₂ : Pre h0 t0 d m₂ m₃ q F')
    (hF : F' = F ∨ ¬ Used m₁.heap m₁.top.toNat F') : Pre h0 t0 d m₁ m₃ (p ++ q) F where
  inv := h₂.inv
  out := by rw [wordsOf_append]; exact h₁.out.trans h₂.out
  cost := by have := h₁.cost; have := h₂.cost; rw [List.length_append]; omega
  grow := le_trans h₁.grow h₂.grow
  agree i hi hiF := by
    have hiF' : i ≠ F' := by
      rcases hF with rfl | hF
      · exact hiF
      · rintro rfl; exact hF hi
    rw [h₂.agree i (h₁.used hi hiF) hiF', h₁.agree i hi hiF]
  regs := h₁.regs.trans h₂.regs



/-- The failures of `Ends`. -/
def Fails (m : Machine) (b : List UInt8) (m' : Machine) : Prop :=
  (m'.status = S_OUTPUT ∧ m.outCap.toNat < m.outLen.toNat + b.length ∧ FRegs m m') ∨
  (m'.status = S_SPACE ∧ room m ≤ b.length ∧ FRegs m m')

theorem Fails.mono {m m' : Machine} {b b' : List UInt8} (h : Fails m b m')
    (hl : b.length ≤ b'.length) : Fails m b' m' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by omega, h3⟩
  · exact Or.inr ⟨h1, by omega, h3⟩

theorem Fails.ends {m m' : Machine} {b : List UInt8} {K : UInt64} {F : Nat} (h : Fails m b m') :
    Ends h0 t0 d m b K F m' := Or.inr h

theorem Fails.prefix {m m₁ m₂ : Machine} {p q : List UInt8} (hf : FRegs m m₁)
    (hlen : m₁.outLen.toNat = m.outLen.toNat + p.length)
    (hroom : room m ≤ room m₁ + p.length)
    (hocap : m₁.outCap = m.outCap) (h : Fails m₁ q m₂) : Fails m (p ++ q) m₂ := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1, ?_, hf.trans h3⟩
    rw [hocap, hlen] at h2; rw [List.length_append]; omega
  · refine Or.inr ⟨h1, ?_, hf.trans h3⟩
    rw [List.length_append]; omega

theorem Ends.prefix {m m₁ m₂ : Machine} {p q : List UInt8} {K : UInt64} {F F₁ : Nat}
    (hp : Pre h0 t0 d m m₁ p F) (hF : F₁ = F ∨ ¬ Used m.heap m.top.toNat F₁)
    (h : Ends h0 t0 d m₁ q K F₁ m₂) : Ends h0 t0 d m (p ++ q) K F m₂ := by
  rcases h with ⟨hpre, hmode, hk⟩ | hf
  · exact Or.inl ⟨hp.trans hpre hF, hmode, hk⟩
  · have hlen := hp.out.len
    rw [wordsOf_length] at hlen
    exact Or.inr (Fails.prefix hp.fregs hlen hp.cost hp.regs.outCap hf)

theorem PInv.regs {m m' : Machine} (hp : PInv h0 t0 d m) (h1 : m'.heap = m.heap)
    (h2 : m'.top = m.top) (h3 : m'.status = m.status) (h4 : m'.flags = m.flags)
    (h5 : m'.cap = m.cap) (h6 : m'.out = m.out) (h7 : m'.outLen = m.outLen)
    (h8 : m'.outCap = m.outCap) (h9 : m'.free = m.free) (h10 : m'.nfree = m.nfree) :
    PInv h0 t0 d m' where
  inv := hp.inv.of_eq h1 h5 h2 h6 h7 h8 h9 h10
  live := by rw [h3]; exact hp.live
  top := by rw [h2]; exact hp.top
  agree i hi := by rw [h1]; exact hp.agree i hi
  zero := by rw [h1]; exact hp.zero
  frames i hi hu := by
    have hu' : Used m.heap m.top.toNat i := by rw [← h1, ← h2]; exact hu
    rw [h1]; exact hp.frames i hi hu'
  disp := by rw [h4]; exact hp.disp

/-- A change of the registers `x`, `k`, `val`, and `mode` alone. -/
theorem Pre.ofRegs {m m' : Machine} (hp : PInv h0 t0 d m) (hr : PRegs m m') (h1 : m'.heap = m.heap)
    (h2 : m'.top = m.top) (h6 : m'.out = m.out) (h7 : m'.outLen = m.outLen)
    (h9 : m'.free = m.free) (h10 : m'.nfree = m.nfree) (F : Nat) :
    Pre h0 t0 d m m' [] F where
  inv := hp.regs h1 h2 hr.status hr.flags hr.cap h6 h7 hr.outCap h9 h10
  out := ⟨by rw [h7]; rfl, by rw [h6], fun i _ => by rw [h6],
    fun j hj => absurd hj (by simp [wordsOf])⟩
  cost := by
    have : room m' = room m := by unfold room; rw [h10, hr.cap, h2]
    simp [this]
  grow := by rw [h2]
  agree i _ _ := by rw [h1]
  regs := hr

/-- Writes of the output alone. -/
theorem Pre.emits {m m' : Machine} {p : List UInt8} (hp : PInv h0 t0 d m) (hr : OutOnly m m')
    (he : Emitted m m' (wordsOf p)) (hfit : m.outLen.toNat + p.length ≤ m.outCap.toNat) (F : Nat) :
    Pre h0 t0 d m m' p F where
  inv := by
    have hc : m'.outCap = m.outCap := by rw [hr]
    refine ⟨PrintSim.inv_of_out hp.inv (by rw [hr]) (by rw [hr]) (by rw [hr]) he.size
      (by rw [he.len, hc, wordsOf_length]; exact hfit) hc (by rw [hr]) (by rw [hr]),
      by rw [hr]; exact hp.live, by rw [hr]; exact hp.top,
      fun i hi => by rw [hr]; exact hp.agree i hi, by rw [hr]; exact hp.zero,
      fun i hi hu => by rw [hr] at hu ⊢; exact hp.frames i hi hu, by rw [hr]; exact hp.disp⟩
  out := he
  cost := by
    have : room m' = room m := by rw [hr]; rfl
    omega
  grow := by rw [hr]
  agree i _ _ := by rw [hr]
  regs := by unfold PRegs; rw [hr]

/-- A fresh frame, on the free list's first slot or on slot `top`, after writes of at least one
byte that left the count of free slots as it was. -/
theorem Pre.push {m m₁ : Machine} {p : List UInt8} {F : Nat} (h₁ : Pre h0 t0 d m m₁ p F)
    (hroom₁ : room m₁ = room m) (hp1 : 1 ≤ p.length) (hroom : 0 < room m₁) {sub : UInt64}
    (hsub : sub < 256) (hsf : FrameFree (mkKind K_FRAME sub 0)) (b c e : UInt64) :
    Pre h0 t0 d m (pushFrame m₁ sub b c e) p F := by
  have hp := h₁.inv
  have hm := hp.inv
  have hs256 : sub < 65536 := by
    have : sub.toNat < 256 := hsub
    show sub.toNat < 65536; omega
  have hkb : kindByte (mkKind K_FRAME sub 0) = K_FRAME := kindByte_mkKind (by decide) hs256
  have hAinv := allocSlot_inv hm (mkKind_and_marked (k := K_FRAME) (s := sub) (n := 0) (by decide)
    hs256) m₁.k b c e
  have hAok := allocSlot_ok hm hroom (mkKind K_FRAME sub 0) m₁.k b c e
  have hle := allocSlot_top_le hm (mkKind K_FRAME sub 0) m₁.k b c e
  have hrm := allocSlot_room hm hroom (mkKind K_FRAME sub 0) m₁.k b c e
  have hget := allocSlot_get hm hroom (mkKind K_FRAME sub 0) m₁.k b c e
  have hused := allocSlot_used hm hroom (kind := mkKind K_FRAME sub 0) (by rw [hkb]; decide)
    m₁.k b c e
  have hr := h₁.regs
  rw [pushFrame_eq]
  generalize hA : allocSlot m₁ (mkKind K_FRAME sub 0) m₁.k b c e = A at hAinv hAok hle hrm hget hused
  have hAst : A.status = m₁.status := by rw [hAok]
  have hAfl : A.flags = m₁.flags := by rw [hAok]
  have hAout : A.out = m₁.out := by rw [hAok]
  have hAlen : A.outLen = m₁.outLen := by rw [hAok]
  refine ⟨⟨hAinv.of_eq rfl rfl rfl rfl rfl rfl, by show A.status = 0; rw [hAst]; exact hp.live,
      le_trans hp.top hle, fun i hi => ?_, ?_, fun i hi hu => ?_,
      by show (A.flags &&& F_DISPLAY != 0) = d; rw [hAfl]; exact hp.disp⟩,
    h₁.out.congr rfl rfl hAout hAlen, ?_, le_trans h₁.grow hle, fun i hi hiF => ?_, ?_⟩
  · show A.heap[i]! = h0[i]!
    rw [← hA, allocSlot_get_used hm _ _ _ _ _ (hp.used hi), hp.agree i hi]
  · show A.heap[0]! = h0[0]!
    rw [← hA, allocSlot_zero hm, hp.zero]
  · change Used A.heap A.top.toNat i at hu
    show kindByte (A.heap[i]!).kind = K_FRAME ∧ FrameFree (A.heap[i]!).kind
    rcases (hused i).mp hu with hu1 | rfl
    · rw [← hA, allocSlot_get_used hm _ _ _ _ _ hu1]
      exact hp.frames i hi hu1
    · rw [hget, ite_eq_left rfl]; exact ⟨hkb, hsf⟩
  · show room m ≤ room A + p.length
    have := h₁.cost
    omega
  · show A.heap[i]! = m.heap[i]!
    rw [← hA, allocSlot_get_used hm _ _ _ _ _ (h₁.used hi hiF), h₁.agree i hi hiF]
  · unfold PRegs at hr ⊢
    rw [hAok]
    rw [hr]

/-- A write of the printer's own frame `F`, a slot in use that was not in use at the start. -/
theorem Pre.set {m : Machine} (hp : PInv h0 t0 d m) {F : Nat} (hF1 : 1 ≤ F)
    (hF0 : ¬ Used h0 t0 F) (hFt : F < m.top.toNat) (hFk : kindByte (m.heap[F]!).kind = K_FRAME)
    {s' : Slot} (hk : kindByte s'.kind = K_FRAME) (hf : FrameFree s'.kind)
    (hmk : s'.kind &&& MARKED = 0) :
    Pre h0 t0 d m { m with heap := m.heap.set! F s' } [] F := by
  have hm := hp.inv
  have hsz : F < m.heap.size := lt_size_of_kind (by rw [hFk]; decide)
  have hget : ∀ i, (m.heap.set! F s')[i]! = if i = F then s' else m.heap[i]! :=
    fun i => set_get hsz s' i
  refine ⟨⟨inv_set hm (not_free_of_kind hm (by rw [hFk]; decide)) (fun _ => hmk), hp.live, hp.top,
      fun i hi => ?_, ?_, fun i hi hu => ?_, hp.disp⟩,
    ⟨by simp [wordsOf], rfl, fun _ _ => rfl, fun j hj => absurd hj (by simp [wordsOf])⟩,
    by show room m ≤ room m + _; omega, le_rfl, fun i _ hiF => ?_, rfl⟩
  · show (m.heap.set! F s')[i]! = _
    rw [hget, ite_eq_right (by rintro rfl; exact hF0 hi)]; exact hp.agree i hi
  · show (m.heap.set! F s')[0]! = _
    rw [hget, ite_eq_right (by omega)]; exact hp.zero
  · obtain ⟨hu1, hu2, hu3⟩ := hu
    change kindByte ((m.heap.set! F s')[i]!).kind ≠ 0 at hu3
    show kindByte ((m.heap.set! F s')[i]!).kind = K_FRAME ∧
      FrameFree ((m.heap.set! F s')[i]!).kind
    rw [hget] at hu3 ⊢
    by_cases e : i = F
    · rw [ite_eq_left e]; exact ⟨hk, hf⟩
    · rw [ite_eq_right e] at hu3 ⊢; exact hp.frames i hi ⟨hu1, hu2, hu3⟩
  · show (m.heap.set! F s')[i]! = _
    rw [hget, ite_eq_right hiF]

theorem emitsW_eq_emit (m : Machine) (b : UInt8) : emitsW m (wordsOf [b]) = emit m b.toUInt64 := rfl

theorem Fails.output {m m' : Machine} {q : List UInt8} (hfull : ¬ m.outLen.toNat < m.outCap.toNat)
    (hq : 1 ≤ q.length) (hs : m'.status = S_OUTPUT) (hf : FRegs m m') : Fails m q m' :=
  Or.inl ⟨hs, by omega, hf⟩

/-- Writes, then a change of registers that keeps the output: the writes, or the output limit. -/
theorem emits_then {m : Machine} (hp : PInv h0 t0 d m) (p : List UInt8) (g : Machine → Machine)
    (hg : ∀ m', OutOnly m m' → Emitted m m' (wordsOf p) →
      m.outLen.toNat + p.length ≤ m.outCap.toNat → Pre h0 t0 d m m' p F → Pre h0 t0 d m (g m') p F)
    (hgf : ∀ m', m'.status = S_OUTPUT → FRegs m m' → (g m').status = S_OUTPUT ∧ FRegs m (g m')) :
    Pre h0 t0 d m (g (emitsW m (wordsOf p))) p F ∨
      ∀ q, p.length ≤ q.length → Fails m q (g (emitsW m (wordsOf p))) := by
  rcases emitsW_spec hp.inv.outOk hp.live (wordsOf p) with ⟨hfit, hr, he⟩ | ⟨hfull, hs, hf⟩
  · rw [wordsOf_length] at hfit
    exact Or.inl (hg _ hr he hfit (Pre.emits hp hr he hfit F))
  · right
    intro q hq
    rw [wordsOf_length] at hfull
    obtain ⟨hs', hf'⟩ := hgf _ hs hf
    exact Or.inl ⟨hs', by omega, hf'⟩

/-- A step that sets registers other than the output, the arena, and the free list. -/
theorem Pre.upd {m m₁ m₂ : Machine} {p : List UInt8} {F : Nat} (h : Pre h0 t0 d m m₁ p F)
    (hr : PRegs m₁ m₂) (h1 : m₂.heap = m₁.heap) (h2 : m₂.top = m₁.top) (h6 : m₂.out = m₁.out)
    (h7 : m₂.outLen = m₁.outLen) (h9 : m₂.free = m₁.free := by rfl)
    (h10 : m₂.nfree = m₁.nfree := by rfl) : Pre h0 t0 d m m₂ p F := by
  have := h.trans (Pre.ofRegs h.inv hr h1 h2 h6 h7 h9 h10 F) (Or.inl rfl)
  rwa [List.append_nil] at this

/-- The first step of a list or a vector: writes, a fresh frame, and the first element in `x`. -/
def pushStep (m : Machine) (p : List UInt8) (sub b c e xv : UInt64) : Machine :=
  { pushFrame (emitsW m (wordsOf p)) sub b c e with x := xv }

/-- A step of the printer's own frame `F`: writes, a write of `F`, and new `x` and mode. -/
def setStep (m : Machine) (p : List UInt8) (F : Nat) (s' : Slot) (xv md : UInt64) : Machine :=
  let m₁ := emitsW m (wordsOf p)
  { m₁ with heap := m₁.heap.set! F s', x := xv, mode := md }

/-- The last step of a list or a vector: writes and the frame below. -/
def popStep (m : Machine) (p : List UInt8) (K : UInt64) : Machine :=
  { emitsW m (wordsOf p) with k := K }

theorem emit_push {m : Machine} (hp : PInv h0 t0 d m) (p : List UInt8) (hp1 : 1 ≤ p.length)
    {sub : UInt64} (hsub : sub < 256) (hsf : FrameFree (mkKind K_FRAME sub 0))
    (b c e xv : UInt64) :
    (Pre h0 t0 d m (pushStep m p sub b c e xv) p m.top.toNat ∧
      (pushStep m p sub b c e xv).heap[Fresh m 0]! = ⟨mkKind K_FRAME sub 0, m.k, b, c, e⟩ ∧
      (pushStep m p sub b c e xv).k = ref (Fresh m 0) ∧ 1 ≤ Fresh m 0 ∧
      ¬ Used m.heap m.top.toNat (Fresh m 0) ∧
      Fresh m 0 < (pushStep m p sub b c e xv).top.toNat ∧
      (pushStep m p sub b c e xv).mode = m.mode ∧ (pushStep m p sub b c e xv).x = xv) ∨
    ∀ q, p.length ≤ q.length → Fails m q (pushStep m p sub b c e xv) := by
  unfold pushStep
  rcases emitsW_spec hp.inv.outOk hp.live (wordsOf p) with ⟨hfit, hr, he⟩ | ⟨hfull, hs, hf⟩
  · rw [wordsOf_length] at hfit
    have hpre := Pre.emits hp hr he hfit m.top.toNat
    generalize hm1 : emitsW m (wordsOf p) = m₁ at hr he hpre
    have hk₁ : m₁.k = m.k := by rw [hr]
    have hmode₁ : m₁.mode = m.mode := by rw [hr]
    have hroom₁ : room m₁ = room m := by rw [hr]; rfl
    have hF₁ : Fresh m₁ 0 = Fresh m 0 := by rw [hr]; rfl
    have hm := hp.inv
    by_cases hroom : 0 < room m₁
    · left
      have hpush := hpre.push hroom₁ hp1 hroom hsub hsf b c e
      have hm₁ := hpre.inv.inv
      have hok := pushFrame_ok hm₁ hroom sub b c e
      have hFlt := fresh_lt_allocSlot_top hm₁ hroom (mkKind K_FRAME sub 0) m₁.k b c e
      refine ⟨hpush.upd rfl rfl rfl rfl rfl, ?_, ?_, fresh_pos hm 0, fresh_not_used hm 0, ?_, ?_,
        rfl⟩
      · show (pushFrame m₁ sub b c e).heap[Fresh m 0]! = _
        rw [hok, ← hF₁]
        show (m₁.heap.set! (Fresh m₁ 0) _)[Fresh m₁ 0]! = _
        rw [set_get (by rw [hm₁.size]; exact fresh_lt_cap hm₁ hroom), ite_eq_left rfl, hk₁]
      · show (pushFrame m₁ sub b c e).k = _; rw [hok, hF₁]
      · show Fresh m 0 < (pushFrame m₁ sub b c e).top.toNat
        rw [← hF₁]; exact hFlt
      · show (pushFrame m₁ sub b c e).mode = _; rw [hok]; exact hmode₁
    · right
      intro q hq
      have hfr := hpre.fregs
      have hs₁ : m₁.status = 0 := hpre.inv.live
      have hr0 : room m₁ = 0 := by omega
      have hfull' : (pushFrame m₁ sub b c e).status = S_SPACE := by
        rw [pushFrame_full hpre.inv.inv hr0, fail_of_zero hs₁]
      refine Or.inr ⟨hfull', by omega, ?_⟩
      have : FRegs m₁ (pushFrame m₁ sub b c e) := by
        unfold pushFrame; rw [allocSlot_full hpre.inv.inv hr0, fail_of_zero hs₁]
        exact (FRegs.refl m₁).congr rfl rfl rfl rfl rfl rfl rfl
      exact (hfr.trans this).congr rfl rfl rfl rfl rfl rfl rfl
  · right
    intro q hq
    rw [wordsOf_length] at hfull
    obtain ⟨hf', hs'⟩ := pushFrame_failed hf (by rw [hs]; decide) sub b c e
    exact Or.inl ⟨by show (pushFrame _ sub b c e).status = S_OUTPUT; rw [hs', hs], by omega,
      hf'.congr rfl rfl rfl rfl rfl rfl rfl⟩

theorem emit_set {m : Machine} (hp : PInv h0 t0 d m) (p : List UInt8) {F : Nat} (hF1 : 1 ≤ F)
    (hF0 : ¬ Used h0 t0 F) (hFt : F < m.top.toNat) (hFk : kindByte (m.heap[F]!).kind = K_FRAME)
    (s' : Slot) (hk : kindByte s'.kind = K_FRAME) (hf : FrameFree s'.kind)
    (hmk : s'.kind &&& MARKED = 0) (xv md : UInt64) :
    (Pre h0 t0 d m (setStep m p F s' xv md) p F ∧ (setStep m p F s' xv md).heap[F]! = s' ∧
      (setStep m p F s' xv md).k = m.k ∧ (setStep m p F s' xv md).top = m.top ∧
      (setStep m p F s' xv md).x = xv ∧ (setStep m p F s' xv md).mode = md) ∨
    ∀ q, p.length ≤ q.length → Fails m q (setStep m p F s' xv md) := by
  have hsz : F < m.heap.size := lt_size_of_kind (by rw [hFk]; decide)
  unfold setStep
  rcases emitsW_spec hp.inv.outOk hp.live (wordsOf p) with ⟨hfit, hr, he⟩ | ⟨hfull, hs, hf⟩
  · rw [wordsOf_length] at hfit
    have hpre := Pre.emits hp hr he hfit F
    generalize hm1 : emitsW m (wordsOf p) = m₁ at hr he hpre ⊢
    have htop₁ : m₁.top = m.top := by rw [hr]
    have hheap₁ : m₁.heap = m.heap := by rw [hr]
    left
    have hset := hpre.trans (Pre.set hpre.inv hF1 hF0 (by rw [htop₁]; exact hFt)
      (by rw [hheap₁]; exact hFk) hk hf hmk) (Or.inl rfl)
    rw [List.append_nil] at hset
    refine ⟨hset.upd rfl rfl rfl rfl rfl, ?_, by show m₁.k = _; rw [hr], htop₁, rfl, rfl⟩
    show (m₁.heap.set! F s')[F]! = s'
    rw [set_get (by rw [hheap₁]; exact hsz), ite_eq_left rfl]
  · right
    intro q hq
    rw [wordsOf_length] at hfull
    exact Or.inl ⟨hs, by omega, hf.congr rfl rfl rfl rfl rfl rfl rfl⟩

theorem emit_pop {m : Machine} (hp : PInv h0 t0 d m) (p : List UInt8) (K : UInt64) (F : Nat) :
    (Pre h0 t0 d m (popStep m p K) p F ∧ (popStep m p K).mode = m.mode ∧ (popStep m p K).k = K) ∨
    ∀ q, p.length ≤ q.length → Fails m q (popStep m p K) := by
  unfold popStep
  rcases emitsW_spec hp.inv.outOk hp.live (wordsOf p) with ⟨hfit, hr, he⟩ | ⟨hfull, hs, hf⟩
  · rw [wordsOf_length] at hfit
    have hpre := Pre.emits hp hr he hfit F
    generalize hm1 : emitsW m (wordsOf p) = m₁ at hr he hpre ⊢
    left
    exact ⟨hpre.upd rfl rfl rfl rfl rfl, by show m₁.mode = _; rw [hr], rfl⟩
  · right
    intro q hq
    rw [wordsOf_length] at hfull
    exact Or.inl ⟨hs, by omega, hf.congr rfl rfl rfl rfl rfl rfl rfl⟩

/-- The step of an atom: writes and the mode `PRINTK`. -/
theorem emit_done {m m₁ : Machine} (hp : PInv h0 t0 d m) {p : List UInt8}
    (he : EmitsTo m m₁ (wordsOf p)) (F : Nat) :
    Ends h0 t0 d m p m.k F { m₁ with mode := PRINTK } := by
  rcases he with ⟨hfit, hr, he⟩ | ⟨hfull, hs, hf⟩
  · rw [wordsOf_length] at hfit
    have hpre := Pre.emits hp hr he hfit F
    left
    exact ⟨hpre.upd rfl rfl rfl rfl rfl, rfl, by show m₁.k = _; rw [hr]⟩
  · right; left
    rw [wordsOf_length] at hfull
    exact ⟨hs, hfull, hf.congr rfl rfl rfl rfl rfl rfl rfl⟩


/-! ## The printer's steps on words -/

theorem vectorRef_eq {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {w : UInt64} {i : Nat}
    {cs : List Nat} (hw : w = ref i) (hi : i < 2 ^ 61) (hcl : ChunkList h t ok (h[i]!).b cs)
    {j : Nat} (hj : j < 3 * cs.length) (hj32 : j < 2 ^ 32) :
    vectorRef h w (UInt64.ofNat j) = (h[cs[j / 3]!]!).field ⟨j % 3 + 1, by omega⟩ := by
  have hjn : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have hq : (UInt64.ofNat j / 3).toNat = j / 3 := by rw [UInt64.toNat_div, hjn]; rfl
  have hr : (UInt64.ofNat j % 3).toNat = j % 3 := by rw [UInt64.toNat_mod, hjn]; rfl
  have hwalk := chunk_walk hcl (j / 3) (by omega)
  have hobj := (chunkList_obj hcl (j / 3) (by omega)).1
  unfold vectorRef
  rw [hw, fb_ref h hi, repeatWhile_true, hq, hwalk]
  simp only
  by_cases h0 : UInt64.ofNat j % 3 = 0
  · have : j % 3 = 0 := by rw [← hr, h0]; rfl
    rw [if_pos (by rw [h0]; rfl), fb_ref h hobj.lt]
    simp only [this]; rfl
  · rw [if_neg (by simpa using h0)]
    by_cases h1 : UInt64.ofNat j % 3 = 1
    · have : j % 3 = 1 := by rw [← hr, h1]; rfl
      rw [if_pos (by rw [h1]; rfl), fc_ref h hobj.lt]
      simp only [this]; rfl
    · rw [if_neg (by simpa using h1), fd_ref' h hobj.lt]
      have : j % 3 = 2 := by
        have h0' : (UInt64.ofNat j % 3).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have h1' : (UInt64.ofNat j % 3).toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
        rw [hr] at h0' h1'; omega
      simp only [this]; rfl

theorem bytes_vnil : wordsOf (Demos.Scheme.Semantics.bytes "#()") = [35, 40, 41] := by
  decide +kernel
theorem bytes_dot : Demos.Scheme.Semantics.bytes " . " = [32, 46, 32] := by decide +kernel

theorem isPair_of_kind {h : Array Slot} {w : UInt64} {i : Nat} (hw : w = ref i) (hi : i < 2 ^ 61)
    (hk : kindByte (h[i]!).kind = K_PAIR) : isPair h w = true := by
  unfold isPair isKind kindAt
  rw [hw, isRef_ref hi, if_pos rfl, slotAt_ref h hi, hk]; rfl

theorem printStep_pair {m : Machine} {w : UInt64} {i : Nat} (hx : m.x = w) (hw : w = ref i)
    (hi : i < 2 ^ 61) (hk : kindByte (m.heap[i]!).kind = K_PAIR) :
    printStep names m = pushStep m [40] P_TAIL (m.heap[i]!).b 0 0 (m.heap[i]!).a := by
  subst hw
  have hp := isPair_of_kind rfl hi hk
  unfold printStep pushStep
  simp only [hx, hp, if_true, isRef_ref hi, fa_ref _ hi, fb_ref _ hi]
  rfl

theorem printStep_atom {m : Machine} {w : UInt64} (hx : m.x = w)
    (hp : isPair m.heap w = false) (hv : isKind m.heap w K_VECTOR = false) :
    printStep names m = { emitAtom names m w with mode := PRINTK } := by
  unfold printStep
  simp only [hx, hp, hv, Bool.false_eq_true, if_false]

theorem printStep_vec {m : Machine} {w : UInt64} {i : Nat} (hx : m.x = w) (hw : w = ref i)
    (hi : i < 2 ^ 61) (hk : kindByte (m.heap[i]!).kind = K_VECTOR) (hp : isPair m.heap w = false) :
    printStep names m =
      if (m.heap[i]!).a == 0 then { emitsW m [35, 40, 41] with mode := PRINTK }
      else pushStep m [35, 40] P_VEC w 1 0 (vectorRef m.heap w 0) := by
  have hv : isKind m.heap w K_VECTOR = true := by
    unfold isKind kindAt; rw [hw, isRef_ref hi, if_pos rfl, slotAt_ref _ hi, hk]; rfl
  unfold printStep pushStep
  simp only [hx, hp, hv, Bool.false_eq_true, if_false, if_true, Bool.true_and]
  rw [hw, isRef_ref hi, if_pos rfl, fa_ref _ hi]
  split
  · rfl
  · next hne =>
    simp only [bne_iff_ne, ne_eq]
    rw [if_pos (by simpa using hne)]
    rfl

/-- `printFrame` on the printer's own frame `F` of the slot `sl`. -/
theorem printFrame_eq {m : Machine} {F : Nat} (hk : m.k = ref F) (hF1 : 1 ≤ F) (hF : F < 2 ^ 61) :
    printFrame m =
      let s := m.heap[F]!
      let sub := subOf s.kind
      let rest := s.b
      let restCar := if isPair m.heap rest then fa m.heap rest else 0
      let restCdr := if isPair m.heap rest then fb m.heap rest else 0
      let len := if sub == P_VEC then fa m.heap rest else 0
      let elem := if sub == P_VEC && s.c < len then vectorRef m.heap rest s.c else 0
      if sub == P_TAIL then
        if rest == NILV then popStep m [41] s.a
        else if isPair m.heap rest then
          setStep m [32] F ⟨s.kind, s.a, restCdr, s.c, s.d⟩ restCar PRINT
        else setStep m [32, 46, 32] F ⟨mkKind K_FRAME P_CLOSE 0, s.a, s.b, s.c, s.d⟩ rest PRINT
      else if sub == P_VEC then
        if s.c == len then popStep m [41] s.a
        else setStep m [32] F ⟨s.kind, s.a, s.b, s.c + 1, s.d⟩ elem PRINT
      else if sub == P_CLOSE then popStep m [41] s.a
      else { m with mode := m.aux } := by
  have hne : (ref F == NONE) = false := by
    rw [show NONE = ref 0 from rfl]
    simp only [beq_eq_false_iff_ne, ne_eq]
    rw [ref_inj hF (by omega)]; omega
  have hsl : slotAt m.heap (ref F) = m.heap[F]! := slotAt_ref _ hF
  have he1 : ∀ b : UInt64, (emit m b).heap = m.heap := emit_heap m
  unfold printFrame
  simp only [hk, hne, Bool.false_eq_true, if_false, hsl]
  unfold popStep setStep
  split
  · split
    · rfl
    · split
      · next h1 h2 h3 =>
        simp only [setB_eq _ hF, emitsW, wordsOf, List.map, List.foldl, he1]
        rfl
      · simp only [refIdx_ref hF, emitsW, wordsOf, List.map, List.foldl]
        rfl
  · split
    · split
      · rfl
      · simp only [setC_eq _ hF, emitsW, wordsOf, List.map, List.foldl, he1]
        rfl
    · rfl


/-! ## The induction on the fuel -/

theorem PInv.val {m : Machine} (hT : T.Stable) (hp : PInv h0 t0 d m) {w : UInt64} {v : Val}
    (hv : ValRep φ h0 t0 T w v) : ValRep φ m.heap t0 T w v :=
  hv.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (keep_of_agree φ hp.agree) (Grows.refl φ h0 t0)
    le_rfl hr) (keep_of_agree φ hp.agree) (Grows.refl φ h0 t0) le_rfl

theorem PInv.store {m : Machine} (hT : T.Stable) (hp : PInv h0 t0 d m) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) : StoreRep φ m.heap t0 T s := fun l p hl =>
  ⟨(hst l p hl).1, (hst l p hl).2.keep hT (keep_of_agree φ hp.agree) (Grows.refl φ h0 t0) le_rfl
    fun i hi => hp.agree i (hmap.below l p i hl hi)⟩

theorem Pre.fails {m m₁ m₂ : Machine} {p q : List UInt8} {F : Nat} (hp : Pre h0 t0 d m m₁ p F)
    (h : Fails m₁ q m₂) : Fails m (p ++ q) m₂ := by
  have hlen := hp.out.len
  rw [wordsOf_length] at hlen
  exact Fails.prefix hp.fregs hlen hp.cost hp.regs.outCap h

theorem reach_first {src : LeanExe.Bytes} {m m₁ : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE)
    (hn : NoGc m) (he : step names src m = m₁) : ReachOff names src 1 m m₁ := by
  have := ReachOff.one (names := names) (src := src) hs hd hn
  rwa [he] at this

variable (φ T s h0 t0 d) in
/-- The printer on a value at the fuel `n`, from `PRINT`. -/
def VS (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m w v b, PInv h0 t0 d m → m.mode = PRINT → m.x = w → ValRep φ h0 t0 T w v →
    printVal d s n v = some b →
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b m.k m.top.toNat m'

variable (φ T s h0 t0 d) in
/-- The printer on the rest of a list at the fuel `n`, from `PRINTK` with its frame `F` on top. -/
def TS (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m F u b, PInv h0 t0 d m → m.mode = PRINTK → m.k = ref F → 1 ≤ F → ¬ Used h0 t0 F →
    F < m.top.toNat → (m.heap[F]!).kind = mkKind K_FRAME P_TAIL 0 →
    ValRep φ h0 t0 T (m.heap[F]!).b u → printTail d s n u = some b →
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b (m.heap[F]!).a F m'

variable (φ T s h0 t0 d) in
/-- The printer on the elements of a vector from the `j`-th at the fuel `n`, from `PRINTK` with
its frame `F` on top. -/
def ES (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m F tag ls mm j b, PInv h0 t0 d m → m.mode = PRINTK → m.k = ref F → 1 ≤ F →
    ¬ Used h0 t0 F → F < m.top.toNat → (m.heap[F]!).kind = mkKind K_FRAME P_VEC 0 →
    ValRep φ h0 t0 T (m.heap[F]!).b (.vec tag ls mm) → (m.heap[F]!).c = UInt64.ofNat j →
    j ≤ ls.length → printElems d s n ((ls.drop j).map s.read) = some b →
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b (m.heap[F]!).a F m'

theorem vs_atom {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {n : Nat}
    {m : Machine} {w : UInt64} {v : Val} {b : List UInt8} (hp : PInv h0 t0 d m)
    (hmode : m.mode = PRINT) (hx : m.x = w) (hv : ValRep φ h0 t0 T w v) (ha : IsAtom v)
    (hb : printVal d s (n + 1) v = some b) :
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b m.k m.top.toNat m' := by
  rw [printVal_atom ha] at hb
  cases hb
  have hv' := hp.val hT hv
  have hkind := hv'.kindAt
  have hpair : isPair m.heap w = false := by
    unfold isPair isKind; rw [hkind]
    cases v with
    | proc _ q => cases q <;> rfl
    | _ => first | rfl | exact absurd ha id
  have hvec : isKind m.heap w K_VECTOR = false := by
    unfold isKind; rw [hkind]
    cases v with
    | proc _ q => cases q <;> rfl
    | _ => first | rfl | exact absurd ha id
  refine ⟨1, _, reach_first hp.live (by rw [hmode]; decide) (by rw [NoGc, hmode]; decide)
    (by rw [step_PRINT src hmode, printStep_atom hx hpair hvec]), ?_⟩
  have he := emitAtom_spec hp.inv.outOk hp.live hv' (hp.store hT hmap hst) ha
  rw [hp.disp] at he
  exact emit_done hp he m.top.toNat

theorem vs_pair {src : LeanExe.Bytes} (hst : StoreRep φ h0 t0 T s) {n : Nat}
    (ihV : VS φ T s h0 t0 d src n) (ihT : TS φ T s h0 t0 d src n)
    {m : Machine} {w : UInt64} {a dd : Loc} {mm : Bool} {b : List UInt8} (hp : PInv h0 t0 d m)
    (hmode : m.mode = PRINT) (hx : m.x = w) (hv : ValRep φ h0 t0 T w (.pair a dd mm))
    (hb : printVal d s (n + 1) (.pair a dd mm) = some b) :
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b m.k m.top.toNat m' := by
  rw [printVal_pair] at hb
  obtain ⟨x, y, hx1, hy1, rfl⟩ := both2_some.mp hb
  cases hv with
  | pair ho hk hla hld =>
  rename_i i _
  have hi := ho.lt
  have hagi : m.heap[i]! = h0[i]! := hp.agree i (ho.used (by rw [hk, kindByte_pairKind]; decide))
  have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by rw [hagi, hk]; exact kindByte_pairKind _ _
  have hcar : ValRep φ h0 t0 T (m.heap[i]!).a (s.read a) := by rw [hagi]; exact (hst a _ hla).2
  have hcdr : ValRep φ h0 t0 T (m.heap[i]!).b (s.read dd) := by rw [hagi]; exact (hst dd _ hld).2
  have hstep : step names src m = pushStep m [40] P_TAIL (m.heap[i]!).b 0 0 (m.heap[i]!).a := by
    rw [step_PRINT src hmode]; exact printStep_pair hx ho.1 hi hkb
  have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
    (by rw [NoGc, hmode]; decide) hstep
  rcases emit_push hp [40] (by simp) (show P_TAIL < 256 by decide)
      (FrameFree.frame (by decide) (by decide) (by decide) (by decide)) (m.heap[i]!).b 0 0
      (m.heap[i]!).a with ⟨hpre, hF, hk1, hFp, hFn, hFlt, hmode1, hx1'⟩ | hfail
  · obtain ⟨k1, m2, hr2, hend2⟩ := ihV _ _ _ x hpre.inv (by rw [hmode1, hmode]) hx1' hcar hx1
    rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
    · have hF2 : m2.heap[Fresh m 0]! =
          ⟨mkKind K_FRAME P_TAIL 0, m.k, (m.heap[i]!).b, 0, 0⟩ := by
        rw [hpre2.agree _ ⟨hFp, hFlt, by rw [hF]; exact PrintSim.frame_ne (by decide)⟩ (by omega), hF]
      have hgrow := hpre2.grow
      obtain ⟨k2, m3, hr3, hend3⟩ := ihT m2 (Fresh m 0) (s.read dd) y hpre2.inv hmode2
        (by rw [hk2, hk1]) hFp (fun hu => hFn (hp.used hu)) (by omega) (by rw [hF2])
        (by rw [hF2]; exact hcdr) hy1
      rw [hF2] at hend3
      refine ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, ?_⟩
      have hpre12 := hpre.trans hpre2
        (Or.inr fun hu => by have := hu.2.1; have := hpre.grow; omega)
      have := Ends.prefix hpre12 (Or.inr hFn) hend3
      simpa using this
    · refine ⟨1 + k1, m2, r1.trans hr2, Or.inr ((hpre.fails hfail2).mono ?_)⟩
      simp
  · exact ⟨1, _, r1, Or.inr (hfail _ (by simp))⟩

theorem vs_vec {src : LeanExe.Bytes} (hst : StoreRep φ h0 t0 T s) {n : Nat}
    (ihV : VS φ T s h0 t0 d src n) (ihE : ES φ T s h0 t0 d src n)
    {m : Machine} {w : UInt64} {tag : Loc} {ls : List Loc} {mm : Bool} {b : List UInt8}
    (hp : PInv h0 t0 d m) (hmode : m.mode = PRINT) (hx : m.x = w)
    (hv : ValRep φ h0 t0 T w (.vec tag ls mm))
    (hb : printVal d s (n + 1) (.vec tag ls mm) = some b) :
    ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b m.k m.top.toNat m' := by
  have hv0 := hv
  cases hv with
  | vec hshape htag hls =>
  rename_i i cs
  have hshape' := hshape.keep (keep_of_agree φ hp.agree) le_rfl (h' := m.heap)
  obtain ⟨ho, hk, hlen, hn32, hcsl, hcl⟩ := hshape'
  have hi := ho.lt
  have hkb : kindByte (m.heap[i]!).kind = K_VECTOR := by
    rw [hk]; exact kindByte_flagged _ _ (by decide)
  have hpair : isPair m.heap w = false := by
    unfold isPair isKind kindAt; rw [ho.1, isRef_ref hi, if_pos rfl, slotAt_ref _ hi, hkb]; rfl
  have hstep := printStep_vec hx ho.1 hi hkb hpair
  cases ls with
  | nil =>
    rw [printVal_vec_nil] at hb
    cases hb
    have h0a : ((m.heap[i]!).a == 0) = true := by rw [hlen]; rfl
    rw [if_pos h0a] at hstep
    refine ⟨1, _, reach_first hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (by rw [step_PRINT src hmode, hstep]), ?_⟩
    have he : EmitsTo m (emitsW m [35, 40, 41]) (wordsOf (Demos.Scheme.Semantics.bytes "#()")) := by
      rw [bytes_vnil]; exact emitsW_spec hp.inv.outOk hp.live [35, 40, 41]
    exact emit_done hp he m.top.toNat
  | cons l rest =>
    rw [printVal_vec_cons] at hb
    obtain ⟨x, y, hx1, hy1, rfl⟩ := both2_some.mp hb
    have h0a : ((m.heap[i]!).a == 0) = false := by
      rw [hlen]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
      simp at this
    rw [if_neg (by simp [h0a])] at hstep
    have hcs0 : 0 < cs.length := by rw [hcsl]; simp only [List.length_cons]; omega
    have hel : vectorRef m.heap w (UInt64.ofNat 0) =
        (m.heap[cs[0 / 3]!]!).field ⟨0 % 3 + 1, by omega⟩ :=
      vectorRef_eq (j := 0) ho.1 hi hcl (by omega) (by omega)
    have hobj := (chunkList_obj hcl 0 hcs0).1
    have hagc : m.heap[cs[0 / 3]!]! = h0[cs[0 / 3]!]! :=
      hp.agree _ (PrintSim.chunk_used hshape.2.2.2.2.2 (by omega))
    have hrel0 : ValRep φ h0 t0 T ((h0[cs[0 / 3]!]!).field ⟨0 % 3 + 1, by omega⟩)
        (s.read (l :: rest)[0]!) := (hst _ _ (hls 0 (by simp))).2
    have hrel : ValRep φ h0 t0 T (vectorRef m.heap w 0) (s.read l) := by
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hel, hagc]
      simpa using hrel0
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (by rw [step_PRINT src hmode, hstep])
    rcases emit_push hp [35, 40] (by simp) (show P_VEC < 256 by decide)
      (FrameFree.frame (by decide) (by decide) (by decide) (by decide)) w 1 0
        (vectorRef m.heap w 0) with ⟨hpre, hF, hk1, hFp, hFn, hFlt, hmode1, hx1'⟩ | hfail
    · obtain ⟨k1, m2, hr2, hend2⟩ := ihV _ _ _ x hpre.inv (by rw [hmode1, hmode]) hx1' hrel hx1
      rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
      · have hF2 : m2.heap[Fresh m 0]! = ⟨mkKind K_FRAME P_VEC 0, m.k, w, 1, 0⟩ := by
          rw [hpre2.agree _ ⟨hFp, hFlt, by rw [hF]; exact PrintSim.frame_ne (by decide)⟩ (by omega), hF]
        have hgrow := hpre2.grow
        obtain ⟨k2, m3, hr3, hend3⟩ := ihE m2 (Fresh m 0) tag (l :: rest) mm 1 y hpre2.inv hmode2
          (by rw [hk2, hk1]) hFp (fun hu => hFn (hp.used hu)) (by omega) (by rw [hF2])
          (by rw [hF2]; exact hv0) (by rw [hF2]; rfl) (by simp) (by simpa using hy1)
        rw [hF2] at hend3
        refine ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, ?_⟩
        have hpre12 := hpre.trans hpre2
          (Or.inr fun hu => by have := hu.2.1; have := hpre.grow; omega)
        have := Ends.prefix hpre12 (Or.inr hFn) hend3
        simpa using this
      · refine ⟨1 + k1, m2, r1.trans hr2, Or.inr ((hpre.fails hfail2).mono ?_)⟩
        simp
    · exact ⟨1, _, r1, Or.inr (hfail _ (by simp))⟩


theorem ValRep.eq_nil_iff {h : Array Slot} {t : Nat} {w : UInt64} {u : Val}
    (hu : ValRep φ h t T w u) : w = NILV ↔ u = .nil := by
  have hc := hu.class.1
  constructor
  · intro e
    cases hu with
    | bool b => cases b <;> exact absurd e (by decide)
    | nil => rfl
    | unspecified => exact absurd e (by decide)
    | undefined => exact absurd e (by decide)
    | eof => exact absurd e (by decide)
    | _ => rw [e] at hc; exact absurd hc (by simp only [valTag]; decide)
  · rintro rfl; cases hu; rfl

theorem not_isPair {h : Array Slot} {t : Nat} {w : UInt64} {u : Val} (hu : ValRep φ h t T w u)
    (hp : ∀ a dd mm, u ≠ .pair a dd mm) : isPair h w = false := by
  unfold isPair isKind; rw [hu.kindAt]
  cases u with
  | pair a dd mm => exact absurd rfl (hp a dd mm)
  | proc _ q => cases q <;> rfl
  | _ => rfl

theorem ts_step {src : LeanExe.Bytes} (hT : T.Stable) (hst : StoreRep φ h0 t0 T s) {n : Nat}
    (ihV : VS φ T s h0 t0 d src n) (ihT : TS φ T s h0 t0 d src n) :
    TS φ T s h0 t0 d src (n + 1) := by
  intro m F u b hp hmode hk hF1 hF0 hFt hkind hu hb
  have hF61 : F < 2 ^ 61 := by have := hp.inv.top_lt; omega
  have hsub : subOf (m.heap[F]!).kind = P_TAIL := by
    rw [hkind]; exact subOf_mkKind (by decide) (by decide)
  have hpf := printFrame_eq hk hF1 hF61
  simp only [hsub, show (P_TAIL == P_TAIL) = true from rfl, if_true] at hpf
  have hstepF : step names src m = printFrame m := step_PRINTK src hmode
  have hfk : kindByte (m.heap[F]!).kind = K_FRAME := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  generalize hwu : (m.heap[F]!).b = wu at hu hpf
  by_cases hnil : u = .nil
  · subst hnil
    have hw : wu = NILV := (hu.eq_nil_iff).mpr rfl
    rw [printTail_nil] at hb
    cases hb
    simp only [hw, show (NILV == NILV) = true from rfl, if_true] at hpf
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    rcases emit_pop hp [41] (m.heap[F]!).a F with ⟨hpre, hmd, hkk⟩ | hfail
    · exact ⟨1, _, r1, Or.inl ⟨hpre, by rw [hmd, hmode], hkk⟩⟩
    · exact ⟨1, _, r1, Or.inr (hfail _ le_rfl)⟩
  have hne : (wu == NILV) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e; exact hnil ((hu.eq_nil_iff).mp e)
  simp only [hne, Bool.false_eq_true, if_false] at hpf
  by_cases hpr : ∃ a dd mm, u = .pair a dd mm
  · obtain ⟨a, dd, mm, rfl⟩ := hpr
    rw [printTail_pair] at hb
    obtain ⟨x, y, hx1, hy1, rfl⟩ := both2_some.mp hb
    cases hu with
    | pair ho hkp hla hld =>
    rename_i i _
    have hi := ho.lt
    have hagi : m.heap[i]! = h0[i]! :=
      hp.agree i (ho.used (by rw [hkp, kindByte_pairKind]; decide))
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by
      rw [hagi, hkp]; exact kindByte_pairKind _ _
    have hpair := isPair_of_kind ho.1 hi hkb
    rw [ho.1] at hpair
    simp only [ho.1, hpair, if_true, fa_ref _ hi, fb_ref _ hi] at hpf
    have hcar : ValRep φ h0 t0 T (m.heap[i]!).a (s.read a) := by rw [hagi]; exact (hst a _ hla).2
    have hcdr : ValRep φ h0 t0 T (m.heap[i]!).b (s.read dd) := by rw [hagi]; exact (hst dd _ hld).2
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    rcases emit_set hp [32] hF1 hF0 hFt hfk ⟨(m.heap[F]!).kind, (m.heap[F]!).a, (m.heap[i]!).b,
        (m.heap[F]!).c, (m.heap[F]!).d⟩ hfk (hp.frames F hF0 ⟨hF1, hFt, by rw [hfk]; decide⟩).2
        (hp.inv.unmarked F hFt) (m.heap[i]!).a PRINT with
      ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
    · obtain ⟨k1, m2, hr2, hend2⟩ := ihV _ _ _ x hpre.inv hmode1 hx1' hcar hx1
      rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
      · have hF2 : m2.heap[F]! = ⟨(m.heap[F]!).kind, (m.heap[F]!).a, (m.heap[i]!).b,
            (m.heap[F]!).c, (m.heap[F]!).d⟩ := by
          rw [hpre2.agree _ ⟨hF1, by rw [htop1]; exact hFt, by rw [hF1']; exact
              (by rw [hfk]; decide : kindByte (m.heap[F]!).kind ≠ 0)⟩ (by rw [htop1]; omega), hF1']
        have hgrow := hpre2.grow
        obtain ⟨k2, m3, hr3, hend3⟩ := ihT m2 F (s.read dd) y hpre2.inv hmode2
          (by rw [hk2, hk1, hk]) hF1 hF0 (by rw [htop1] at hgrow; omega) (by rw [hF2]; exact hkind)
          (by rw [hF2]; exact hcdr) hy1
        rw [hF2] at hend3
        refine ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, ?_⟩
        have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
        have := Ends.prefix hpre12 (Or.inl rfl) hend3
        simpa using this
      · refine ⟨1 + k1, m2, r1.trans hr2, Or.inr ((hpre.fails hfail2).mono ?_)⟩
        simp
    · exact ⟨1, _, r1, Or.inr (hfail _ (by simp))⟩
  · have hnp : ∀ a dd mm, u ≠ .pair a dd mm := fun a dd mm e => hpr ⟨a, dd, mm, e⟩
    have hpair := not_isPair (hp.val hT hu) hnp
    simp only [hpair, Bool.false_eq_true, if_false] at hpf
    rw [printTail_other hnil hnp] at hb
    obtain ⟨x, hx1, rfl⟩ := Option.map_eq_some_iff.mp hb
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    have hck : kindByte (mkKind K_FRAME P_CLOSE 0) = K_FRAME :=
      kindByte_mkKind (by decide) (by decide)
    rcases emit_set hp [32, 46, 32] hF1 hF0 hFt hfk ⟨mkKind K_FRAME P_CLOSE 0, (m.heap[F]!).a,
        wu, (m.heap[F]!).c, (m.heap[F]!).d⟩ hck
        (FrameFree.frame (by decide) (by decide) (by decide) (by decide))
        (mkKind_and_marked (by decide) (by decide)) wu
        PRINT with
      ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
    · obtain ⟨k1, m2, hr2, hend2⟩ := ihV _ _ _ x hpre.inv hmode1 hx1' hu hx1
      rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
      · have hF2 : m2.heap[F]! = ⟨mkKind K_FRAME P_CLOSE 0, (m.heap[F]!).a, wu,
            (m.heap[F]!).c, (m.heap[F]!).d⟩ := by
          rw [hpre2.agree _ ⟨hF1, by rw [htop1]; exact hFt, by
              rw [hF1']; exact PrintSim.frame_ne (by decide)⟩ (by rw [htop1]; omega), hF1']
        have hk2' : m2.k = ref F := by rw [hk2, hk1, hk]
        have hpf2 := printFrame_eq hk2' hF1 hF61
        have hsub2 : subOf (mkKind K_FRAME P_CLOSE 0) = P_CLOSE :=
          subOf_mkKind (by decide) (by decide)
        rw [hF2] at hpf2
        simp only [hsub2, show (P_CLOSE == P_TAIL) = false from rfl,
          show (P_CLOSE == P_VEC) = false from rfl, show (P_CLOSE == P_CLOSE) = true from rfl,
          Bool.false_eq_true, if_false, if_true] at hpf2
        have r3 := reach_first (src := src) hpre2.inv.live (by rw [hmode2]; decide)
          (by rw [NoGc, hmode2]; decide) ((step_PRINTK src hmode2).trans hpf2)
        rcases emit_pop hpre2.inv [41] (m.heap[F]!).a F with ⟨hpre3, hmd3, hkk3⟩ | hfail3
        · refine ⟨1 + k1 + 1, _, (r1.trans hr2).trans r3, Or.inl ⟨?_, by rw [hmd3, hmode2], hkk3⟩⟩
          have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
          have := hpre12.trans hpre3 (Or.inl rfl)
          rw [bytes_dot]
          simpa using this
        · refine ⟨1 + k1 + 1, _, (r1.trans hr2).trans r3, Or.inr ?_⟩
          have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
          have := hpre12.fails (hfail3 [41] le_rfl)
          rw [bytes_dot]
          exact this.mono (by simp)
      · refine ⟨1 + k1, m2, r1.trans hr2, Or.inr ((hpre.fails hfail2).mono ?_)⟩
        rw [bytes_dot]; simp
    · exact ⟨1, _, r1, Or.inr (hfail _ (by rw [bytes_dot]; simp))⟩


theorem es_step {src : LeanExe.Bytes} (hst : StoreRep φ h0 t0 T s) {n : Nat}
    (ihV : VS φ T s h0 t0 d src n) (ihE : ES φ T s h0 t0 d src n) :
    ES φ T s h0 t0 d src (n + 1) := by
  intro m F tag ls mm j b hp hmode hk hF1 hF0 hFt hkind hv hc hj hb
  have hF61 : F < 2 ^ 61 := by have := hp.inv.top_lt; omega
  have hsub : subOf (m.heap[F]!).kind = P_VEC := by
    rw [hkind]; exact subOf_mkKind (by decide) (by decide)
  have hpf := printFrame_eq hk hF1 hF61
  simp only [hsub, show (P_VEC == P_TAIL) = false from rfl, show (P_VEC == P_VEC) = true from rfl,
    Bool.false_eq_true, if_false, if_true, Bool.true_and] at hpf
  have hstepF : step names src m = printFrame m := step_PRINTK src hmode
  have hfk : kindByte (m.heap[F]!).kind = K_FRAME := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  have hv0 := hv
  generalize hwv : (m.heap[F]!).b = wv at hv hpf
  cases hv with
  | vec hshape htag hls =>
  rename_i iV cs
  have hshape' := hshape.keep (keep_of_agree φ hp.agree) le_rfl (h' := m.heap)
  obtain ⟨ho, hkv, hlen, hn32, hcsl, hcl⟩ := hshape'
  have hi := ho.lt
  have hfa : fa m.heap wv = UInt64.ofNat ls.length := by rw [ho.1, fa_ref _ hi, hlen]
  rw [hfa, hc] at hpf
  have hjn : ∀ k, k ≤ ls.length → (UInt64.ofNat k).toNat = k := fun k hk =>
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  by_cases hjl : j = ls.length
  · subst hjl
    rw [List.drop_length, List.map_nil, printElems_nil] at hb
    cases hb
    simp only [beq_self_eq_true, if_true] at hpf
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    rcases emit_pop hp [41] (m.heap[F]!).a F with ⟨hpre, hmd, hkk⟩ | hfail
    · exact ⟨1, _, r1, Or.inl ⟨hpre, by rw [hmd, hmode], hkk⟩⟩
    · exact ⟨1, _, r1, Or.inr (hfail _ le_rfl)⟩
  · have hjl' : j < ls.length := by omega
    have hne : (UInt64.ofNat j == UInt64.ofNat ls.length) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt64.toNat e
      rw [hjn j hj, hjn _ le_rfl] at this
      exact hjl this
    have hlt : (UInt64.ofNat j < UInt64.ofNat ls.length) = True := by
      apply propext; constructor
      · intro _; trivial
      · intro _
        show (UInt64.ofNat j).toNat < (UInt64.ofNat ls.length).toNat
        rw [hjn j hj, hjn _ le_rfl]; exact hjl'
    simp only [hne, Bool.false_eq_true, if_false, hlt, decide_true, if_true] at hpf
    have hdrop : (ls.drop j).map s.read = s.read ls[j]! :: (ls.drop (j + 1)).map s.read := by
      rw [List.drop_eq_getElem_cons hjl', List.map_cons]
      congr 1
      simp [hjl']
    rw [hdrop, printElems_cons] at hb
    obtain ⟨x, y, hx1, hy1, rfl⟩ := both2_some.mp hb
    have hj3 : j < 3 * cs.length := by omega
    have hel : vectorRef m.heap wv (UInt64.ofNat j) =
        (m.heap[cs[j / 3]!]!).field ⟨j % 3 + 1, by omega⟩ :=
      vectorRef_eq ho.1 hi hcl hj3 (by omega)
    have hobj := (chunkList_obj hcl (j / 3) (by omega)).1
    have hagc : m.heap[cs[j / 3]!]! = h0[cs[j / 3]!]! :=
      hp.agree _ (PrintSim.chunk_used hshape.2.2.2.2.2 (by omega))
    have hrel : ValRep φ h0 t0 T (vectorRef m.heap wv (UInt64.ofNat j)) (s.read ls[j]!) := by
      rw [hel, hagc]; exact (hst _ _ (hls j hjl')).2
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    rcases emit_set hp [32] hF1 hF0 hFt hfk ⟨(m.heap[F]!).kind, (m.heap[F]!).a, wv,
        UInt64.ofNat j + 1, (m.heap[F]!).d⟩ hfk (hp.frames F hF0 ⟨hF1, hFt, by rw [hfk]; decide⟩).2
        (hp.inv.unmarked F hFt)
        (vectorRef m.heap wv (UInt64.ofNat j)) PRINT with
      ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
    · obtain ⟨k1, m2, hr2, hend2⟩ := ihV _ _ _ x hpre.inv hmode1 hx1' hrel hx1
      rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
      · have hF2 : m2.heap[F]! = ⟨(m.heap[F]!).kind, (m.heap[F]!).a, wv, UInt64.ofNat j + 1,
            (m.heap[F]!).d⟩ := by
          rw [hpre2.agree _ ⟨hF1, by rw [htop1]; exact hFt, by rw [hF1']; exact
              (by rw [hfk]; decide : kindByte (m.heap[F]!).kind ≠ 0)⟩ (by rw [htop1]; omega), hF1']
        have hgrow := hpre2.grow
        obtain ⟨k2, m3, hr3, hend3⟩ := ihE m2 F tag ls mm (j + 1) y hpre2.inv hmode2
          (by rw [hk2, hk1, hk]) hF1 hF0 (by rw [htop1] at hgrow; omega) (by rw [hF2]; exact hkind)
          (by rw [hF2]; rw [← hwv]; exact hv0)
          (by rw [hF2]; show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1); rw [UInt64.ofNat_add]; rfl)
          (by omega) hy1
        rw [hF2] at hend3
        refine ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, ?_⟩
        have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
        have := Ends.prefix hpre12 (Or.inl rfl) hend3
        simpa using this
      · refine ⟨1 + k1, m2, r1.trans hr2, Or.inr ((hpre.fails hfail2).mono ?_)⟩
        simp
    · exact ⟨1, _, r1, Or.inr (hfail _ (by simp))⟩

theorem vs_step {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {n : Nat} (ihV : VS φ T s h0 t0 d src n)
    (ihT : TS φ T s h0 t0 d src n) (ihE : ES φ T s h0 t0 d src n) :
    VS φ T s h0 t0 d src (n + 1) := by
  intro m w v b hp hmode hx hv hb
  cases v with
  | pair a dd mm => exact vs_pair hst ihV ihT hp hmode hx hv hb
  | vec tag ls mm => exact vs_vec hst ihV ihE hp hmode hx hv hb
  | _ => exact vs_atom hT hmap hst hp hmode hx hv trivial hb

/-- The printer's run for every fuel. -/
theorem print_all {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) :
    ∀ n, VS φ T s h0 t0 d src n ∧ TS φ T s h0 t0 d src n ∧ ES φ T s h0 t0 d src n
  | 0 => ⟨(fun _ _ _ _ _ _ _ _ hb => by rw [printVal_zero] at hb; cases hb),
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hb => by rw [printTail_zero] at hb; cases hb),
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb => by rw [printElems_zero] at hb; cases hb)⟩
  | n + 1 =>
    have ⟨ihV, ihT, ihE⟩ := print_all hT hmap hst n
    ⟨vs_step hT hmap hst ihV ihT ihE, ts_step hT hst ihV ihT, es_step hst ihV ihE⟩


/-! ## A printed form that does not end -/

theorem path_antitone {s : State} : ∀ {k : Nat} {x : Item}, Path s (k + 1) x → Path s k x
  | 0, _, _ => trivial
  | _ + 1, _, ⟨y, hy, hp⟩ => ⟨y, hy, path_antitone hp⟩

theorem path_mono {s : State} {k k' : Nat} {x : Item} (hp : Path s k' x) (hk : k ≤ k') :
    Path s k x := by
  induction hk with
  | refl => exact hp
  | step _ ih => exact ih (path_antitone hp)

/-- A call with paths of every length and two next calls: one of them has paths of every
length. -/
theorem path_split {s : State} {x y z : Item} (hn : x.next s = [y, z])
    (h : ∀ k, Path s k x) : (∀ k, Path s k y) ∨ ∀ k, Path s k z := by
  by_contra hc
  simp only [not_or, not_forall] at hc
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hc
  obtain ⟨w, hw, hp⟩ := h (max k1 k2 + 1)
  rw [hn] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact h1 (path_mono hp (by omega))
  · exact h2 (path_mono hp (by omega))

theorem path_single {s : State} {x y : Item} (hn : x.next s = [y]) (h : ∀ k, Path s k x) :
    ∀ k, Path s k y := fun k => by
  obtain ⟨w, hw, hp⟩ := h (k + 1)
  rw [hn, List.mem_singleton] at hw
  subst hw; exact hp

theorem printVal_some_of {display : Bool} {s : State} {v : Val}
    (h : ¬ ∀ k, Path s k (.val v)) : ∃ k b, printVal display s k v = some b := by
  simp only [not_forall] at h
  obtain ⟨k, hk⟩ := h
  have : printVal display s k v ≠ none := fun e =>
    hk ((printItem_none_iff display s k (.val v)).mp e)
  cases e : printVal display s k v with
  | none => exact absurd e this
  | some b => exact ⟨k, b, e⟩

/-- The end of a run that writes at least `n` bytes while it lives, or fails. -/
def Writes (m : Machine) (n : Nat) (m' : Machine) : Prop :=
  (m'.status = 0 ∧ Inv m' ∧ m'.outCap = m.outCap ∧ m.outLen.toNat + n ≤ m'.outLen.toNat) ∨
  ((m'.status = S_OUTPUT ∨ m'.status = S_SPACE) ∧ FRegs m m')

theorem Writes.zero {m : Machine} (hm : Inv m) (hs : m.status = 0) : Writes m 0 m :=
  Or.inl ⟨hs, hm, rfl, by omega⟩

theorem Fails.writes {m m' : Machine} {b : List UInt8} {n : Nat} (h : Fails m b m') :
    Writes m n m' := by
  rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · exact Or.inr ⟨Or.inl h1, h3⟩
  · exact Or.inr ⟨Or.inr h1, h3⟩

theorem Pre.writes {m m₁ m₂ : Machine} {p : List UInt8} {F n n' : Nat} (hp : Pre h0 t0 d m m₁ p F)
    (h : Writes m₁ n m₂) (hn : n' ≤ n + p.length) : Writes m n' m₂ := by
  have hlen := hp.out.len
  rw [wordsOf_length] at hlen
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, by rw [h3, hp.regs.outCap], by omega⟩
  · exact Or.inr ⟨h1, hp.fregs.trans h2⟩

variable (φ T s h0 t0 d) in
/-- The printer on a value whose printed form does not end, from `PRINT`. -/
def NV (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m w v, PInv h0 t0 d m → m.mode = PRINT → m.x = w → ValRep φ h0 t0 T w v →
    (∀ k, Path s k (.val v)) → ∃ k m', ReachOff names src k m m' ∧ Writes m n m'

variable (φ T s h0 t0 d) in
/-- The printer on the rest of a list whose printed form does not end. -/
def NT (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m F u, PInv h0 t0 d m → m.mode = PRINTK → m.k = ref F → 1 ≤ F → ¬ Used h0 t0 F →
    F < m.top.toNat → (m.heap[F]!).kind = mkKind K_FRAME P_TAIL 0 →
    ValRep φ h0 t0 T (m.heap[F]!).b u → (∀ k, Path s k (.tail u)) → ∃ k m', ReachOff names src k m m' ∧ Writes m n m'

variable (φ T s h0 t0 d) in
/-- The printer on the elements of a vector whose printed form does not end. -/
def NE (src : LeanExe.Bytes) (n : Nat) : Prop :=
  ∀ m F tag ls mm j, PInv h0 t0 d m → m.mode = PRINTK → m.k = ref F → 1 ≤ F →
    ¬ Used h0 t0 F → F < m.top.toNat → (m.heap[F]!).kind = mkKind K_FRAME P_VEC 0 →
    ValRep φ h0 t0 T (m.heap[F]!).b (.vec tag ls mm) → (m.heap[F]!).c = UInt64.ofNat j →
    j ≤ ls.length → (∀ k, Path s k (.elems ((ls.drop j).map s.read))) →
    ∃ k m', ReachOff names src k m m' ∧ Writes m n m'


theorem nv_step {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {n : Nat} (ihV : NV φ T s h0 t0 d src n)
    (ihT : NT φ T s h0 t0 d src n) (ihE : NE φ T s h0 t0 d src n) :
    NV φ T s h0 t0 d src (n + 1) := by
  intro m w v hp hmode hx hv hinf
  have hall := print_all (src := src) (d := d) hT hmap hst
  cases v with
  | pair a dd mm =>
    cases hv with
    | pair ho hk hla hld =>
    rename_i i _
    have hi := ho.lt
    have hagi : m.heap[i]! = h0[i]! := hp.agree i (ho.used (by rw [hk, kindByte_pairKind]; decide))
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by
      rw [hagi, hk]; exact kindByte_pairKind _ _
    have hcar : ValRep φ h0 t0 T (m.heap[i]!).a (s.read a) := by rw [hagi]; exact (hst a _ hla).2
    have hcdr : ValRep φ h0 t0 T (m.heap[i]!).b (s.read dd) := by
      rw [hagi]; exact (hst dd _ hld).2
    have hstep : step names src m = pushStep m [40] P_TAIL (m.heap[i]!).b 0 0 (m.heap[i]!).a := by
      rw [step_PRINT src hmode]; exact printStep_pair hx ho.1 hi hkb
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) hstep
    rcases emit_push hp [40] (by simp) (show P_TAIL < 256 by decide)
      (FrameFree.frame (by decide) (by decide) (by decide) (by decide)) (m.heap[i]!).b 0 0
        (m.heap[i]!).a with ⟨hpre, hF, hk1, hFp, hFn, hFlt, hmode1, hx1'⟩ | hfail
    · by_cases hcf : ∀ k, Path s k (.val (s.read a))
      · obtain ⟨k1, m2, hr2, hw2⟩ := ihV _ _ _ hpre.inv (by rw [hmode1, hmode]) hx1' hcar hcf
        exact ⟨1 + k1, m2, r1.trans hr2, hpre.writes hw2 (by simp)⟩
      · have hcdrI : ∀ k, Path s k (.tail (s.read dd)) := by
          rcases path_split rfl hinf with h | h
          · exact absurd h hcf
          · exact h
        obtain ⟨k0, x, hx0⟩ := printVal_some_of (display := d) hcf
        obtain ⟨k1, m2, hr2, hend2⟩ := (hall k0).1 _ _ _ x hpre.inv (by rw [hmode1, hmode]) hx1'
          hcar hx0
        rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
        · have hF2 : m2.heap[Fresh m 0]! =
              ⟨mkKind K_FRAME P_TAIL 0, m.k, (m.heap[i]!).b, 0, 0⟩ := by
            rw [hpre2.agree _ ⟨hFp, hFlt, by rw [hF]; exact PrintSim.frame_ne (by decide)⟩
              (by omega), hF]
          have hgrow := hpre2.grow
          obtain ⟨k2, m3, hr3, hw3⟩ := ihT m2 (Fresh m 0) (s.read dd) hpre2.inv hmode2
            (by rw [hk2, hk1]) hFp (fun hu => hFn (hp.used hu)) (by omega) (by rw [hF2])
            (by rw [hF2]; exact hcdr) hcdrI
          have hpre12 := hpre.trans hpre2
            (Or.inr fun hu => by have := hu.2.1; have := hpre.grow; omega)
          exact ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, hpre12.writes hw3 (by simp)⟩
        · exact ⟨1 + k1, m2, r1.trans hr2, (hpre.fails hfail2).writes⟩
    · exact ⟨1, _, r1, (hfail [40] le_rfl).writes⟩
  | vec tag ls mm =>
    have hv0 := hv
    cases ls with
    | nil =>
      exfalso
      obtain ⟨y, hy, _⟩ := hinf 1
      simp [Item.next] at hy
    | cons l rest =>
    cases hv with
    | vec hshape htag hls =>
    rename_i i cs
    have hshape' := hshape.keep (keep_of_agree φ hp.agree) le_rfl (h' := m.heap)
    obtain ⟨ho, hk, hlen, hn32, hcsl, hcl⟩ := hshape'
    have hi := ho.lt
    have hkb : kindByte (m.heap[i]!).kind = K_VECTOR := by
      rw [hk]; exact kindByte_flagged _ _ (by decide)
    have hpair : isPair m.heap w = false := by
      unfold isPair isKind kindAt; rw [ho.1, isRef_ref hi, if_pos rfl, slotAt_ref _ hi, hkb]; rfl
    have hstep := printStep_vec hx ho.1 hi hkb hpair
    have h0a : ((m.heap[i]!).a == 0) = false := by
      rw [hlen]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
      simp at this
    rw [if_neg (by simp [h0a])] at hstep
    have hcs0 : 0 < cs.length := by rw [hcsl]; simp only [List.length_cons]; omega
    have hel : vectorRef m.heap w (UInt64.ofNat 0) =
        (m.heap[cs[0 / 3]!]!).field ⟨0 % 3 + 1, by omega⟩ :=
      vectorRef_eq (j := 0) ho.1 hi hcl (by omega) (by omega)
    have hobj := (chunkList_obj hcl 0 hcs0).1
    have hagc : m.heap[cs[0 / 3]!]! = h0[cs[0 / 3]!]! :=
      hp.agree _ (PrintSim.chunk_used hshape.2.2.2.2.2 (by omega))
    have hrel0 : ValRep φ h0 t0 T ((h0[cs[0 / 3]!]!).field ⟨0 % 3 + 1, by omega⟩)
        (s.read (l :: rest)[0]!) := (hst _ _ (hls 0 (by simp))).2
    have hrel : ValRep φ h0 t0 T (vectorRef m.heap w 0) (s.read l) := by
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hel, hagc]
      simpa using hrel0
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (by rw [step_PRINT src hmode, hstep])
    rcases emit_push hp [35, 40] (by simp) (show P_VEC < 256 by decide)
      (FrameFree.frame (by decide) (by decide) (by decide) (by decide)) w 1 0
        (vectorRef m.heap w 0) with ⟨hpre, hF, hk1, hFp, hFn, hFlt, hmode1, hx1'⟩ | hfail
    · by_cases hcf : ∀ k, Path s k (.val (s.read l))
      · obtain ⟨k1, m2, hr2, hw2⟩ := ihV _ _ _ hpre.inv (by rw [hmode1, hmode]) hx1' hrel hcf
        exact ⟨1 + k1, m2, r1.trans hr2, hpre.writes hw2 (by simp)⟩
      · have hrestI : ∀ k, Path s k (.elems (rest.map s.read)) := by
          rcases path_split rfl hinf with h | h
          · exact absurd h hcf
          · exact h
        obtain ⟨k0, x, hx0⟩ := printVal_some_of (display := d) hcf
        obtain ⟨k1, m2, hr2, hend2⟩ := (hall k0).1 _ _ _ x hpre.inv (by rw [hmode1, hmode]) hx1'
          hrel hx0
        rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
        · have hF2 : m2.heap[Fresh m 0]! = ⟨mkKind K_FRAME P_VEC 0, m.k, w, 1, 0⟩ := by
            rw [hpre2.agree _ ⟨hFp, hFlt, by rw [hF]; exact PrintSim.frame_ne (by decide)⟩
              (by omega), hF]
          have hgrow := hpre2.grow
          obtain ⟨k2, m3, hr3, hw3⟩ := ihE m2 (Fresh m 0) tag (l :: rest) mm 1 hpre2.inv hmode2
            (by rw [hk2, hk1]) hFp (fun hu => hFn (hp.used hu)) (by omega) (by rw [hF2])
            (by rw [hF2]; exact hv0) (by rw [hF2]; rfl) (by simp) (by simpa using hrestI)
          have hpre12 := hpre.trans hpre2
            (Or.inr fun hu => by have := hu.2.1; have := hpre.grow; omega)
          exact ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, hpre12.writes hw3 (by simp)⟩
        · exact ⟨1 + k1, m2, r1.trans hr2, (hpre.fails hfail2).writes⟩
    · exact ⟨1, _, r1, (hfail [35, 40] le_rfl).writes⟩
  | _ =>
    exfalso
    obtain ⟨y, hy, _⟩ := hinf 1
    simp [Item.next] at hy


theorem nt_step {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {n : Nat} (ihV : NV φ T s h0 t0 d src n)
    (ihT : NT φ T s h0 t0 d src n) : NT φ T s h0 t0 d src (n + 1) := by
  intro m F u hp hmode hk hF1 hF0 hFt hkind hu hinf
  have hall := print_all (src := src) (d := d) hT hmap hst
  have hF61 : F < 2 ^ 61 := by have := hp.inv.top_lt; omega
  have hsub : subOf (m.heap[F]!).kind = P_TAIL := by
    rw [hkind]; exact subOf_mkKind (by decide) (by decide)
  have hpf := printFrame_eq hk hF1 hF61
  simp only [hsub, show (P_TAIL == P_TAIL) = true from rfl, if_true] at hpf
  have hstepF : step names src m = printFrame m := step_PRINTK src hmode
  have hfk : kindByte (m.heap[F]!).kind = K_FRAME := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  generalize hwu : (m.heap[F]!).b = wu at hu hpf
  by_cases hnil : u = .nil
  · subst hnil
    exfalso
    obtain ⟨y, hy, _⟩ := hinf 1
    simp [Item.next] at hy
  have hne : (wu == NILV) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e; exact hnil ((hu.eq_nil_iff).mp e)
  simp only [hne, Bool.false_eq_true, if_false] at hpf
  by_cases hpr : ∃ a dd mm, u = .pair a dd mm
  · obtain ⟨a, dd, mm, rfl⟩ := hpr
    cases hu with
    | pair ho hkp hla hld =>
    rename_i i _
    have hi := ho.lt
    have hagi : m.heap[i]! = h0[i]! :=
      hp.agree i (ho.used (by rw [hkp, kindByte_pairKind]; decide))
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by
      rw [hagi, hkp]; exact kindByte_pairKind _ _
    have hpair := isPair_of_kind ho.1 hi hkb
    rw [ho.1] at hpair
    simp only [ho.1, hpair, if_true, fa_ref _ hi, fb_ref _ hi] at hpf
    have hcar : ValRep φ h0 t0 T (m.heap[i]!).a (s.read a) := by rw [hagi]; exact (hst a _ hla).2
    have hcdr : ValRep φ h0 t0 T (m.heap[i]!).b (s.read dd) := by
      rw [hagi]; exact (hst dd _ hld).2
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    rcases emit_set hp [32] hF1 hF0 hFt hfk ⟨(m.heap[F]!).kind, (m.heap[F]!).a, (m.heap[i]!).b,
        (m.heap[F]!).c, (m.heap[F]!).d⟩ hfk (hp.frames F hF0 ⟨hF1, hFt, by rw [hfk]; decide⟩).2
        (hp.inv.unmarked F hFt) (m.heap[i]!).a PRINT with
      ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
    · by_cases hcf : ∀ k, Path s k (.val (s.read a))
      · obtain ⟨k1, m2, hr2, hw2⟩ := ihV _ _ _ hpre.inv hmode1 hx1' hcar hcf
        exact ⟨1 + k1, m2, r1.trans hr2, hpre.writes hw2 (by simp)⟩
      · have hcdrI : ∀ k, Path s k (.tail (s.read dd)) := by
          rcases path_split rfl hinf with h | h
          · exact absurd h hcf
          · exact h
        obtain ⟨k0, x, hx0⟩ := printVal_some_of (display := d) hcf
        obtain ⟨k1, m2, hr2, hend2⟩ := (hall k0).1 _ _ _ x hpre.inv hmode1 hx1' hcar hx0
        rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
        · have hF2 : m2.heap[F]! = ⟨(m.heap[F]!).kind, (m.heap[F]!).a, (m.heap[i]!).b,
              (m.heap[F]!).c, (m.heap[F]!).d⟩ := by
            rw [hpre2.agree _ ⟨hF1, by rw [htop1]; exact hFt, by rw [hF1']; exact
              (by rw [hfk]; decide : kindByte (m.heap[F]!).kind ≠ 0)⟩ (by rw [htop1]; omega), hF1']
          have hgrow := hpre2.grow
          obtain ⟨k2, m3, hr3, hw3⟩ := ihT m2 F (s.read dd) hpre2.inv hmode2
            (by rw [hk2, hk1, hk]) hF1 hF0 (by rw [htop1] at hgrow; omega) (by rw [hF2]; exact hkind)
            (by rw [hF2]; exact hcdr) hcdrI
          have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
          exact ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, hpre12.writes hw3 (by simp)⟩
        · exact ⟨1 + k1, m2, r1.trans hr2, (hpre.fails hfail2).writes⟩
    · exact ⟨1, _, r1, (hfail [32] le_rfl).writes⟩
  · have hnp : ∀ a dd mm, u ≠ .pair a dd mm := fun a dd mm e => hpr ⟨a, dd, mm, e⟩
    have hpair := not_isPair (hp.val hT hu) hnp
    simp only [hpair, Bool.false_eq_true, if_false] at hpf
    have hnext : (Item.tail u).next s = [.val u] := by
      cases u with
      | nil => exact absurd rfl hnil
      | pair a dd mm => exact absurd rfl (hnp a dd mm)
      | _ => rfl
    have huI := path_single hnext hinf
    have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
      (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
    have hck : kindByte (mkKind K_FRAME P_CLOSE 0) = K_FRAME :=
      kindByte_mkKind (by decide) (by decide)
    rcases emit_set hp [32, 46, 32] hF1 hF0 hFt hfk ⟨mkKind K_FRAME P_CLOSE 0, (m.heap[F]!).a,
        wu, (m.heap[F]!).c, (m.heap[F]!).d⟩ hck
        (FrameFree.frame (by decide) (by decide) (by decide) (by decide))
        (mkKind_and_marked (by decide) (by decide)) wu
        PRINT with
      ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
    · obtain ⟨k1, m2, hr2, hw2⟩ := ihV _ _ _ hpre.inv hmode1 hx1' hu huI
      exact ⟨1 + k1, m2, r1.trans hr2, hpre.writes hw2 (by simp)⟩
    · exact ⟨1, _, r1, (hfail [32, 46, 32] le_rfl).writes⟩

theorem ne_step {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {n : Nat} (ihV : NV φ T s h0 t0 d src n)
    (ihE : NE φ T s h0 t0 d src n) : NE φ T s h0 t0 d src (n + 1) := by
  intro m F tag ls mm j hp hmode hk hF1 hF0 hFt hkind hv hc hj hinf
  have hall := print_all (src := src) (d := d) hT hmap hst
  have hF61 : F < 2 ^ 61 := by have := hp.inv.top_lt; omega
  have hsub : subOf (m.heap[F]!).kind = P_VEC := by
    rw [hkind]; exact subOf_mkKind (by decide) (by decide)
  have hpf := printFrame_eq hk hF1 hF61
  simp only [hsub, show (P_VEC == P_TAIL) = false from rfl, show (P_VEC == P_VEC) = true from rfl,
    Bool.false_eq_true, if_false, if_true, Bool.true_and] at hpf
  have hstepF : step names src m = printFrame m := step_PRINTK src hmode
  have hfk : kindByte (m.heap[F]!).kind = K_FRAME := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  have hv0 := hv
  generalize hwv : (m.heap[F]!).b = wv at hv hpf
  cases hv with
  | vec hshape htag hls =>
  rename_i iV cs
  have hshape' := hshape.keep (keep_of_agree φ hp.agree) le_rfl (h' := m.heap)
  obtain ⟨ho, hkv, hlen, hn32, hcsl, hcl⟩ := hshape'
  have hi := ho.lt
  have hfa : fa m.heap wv = UInt64.ofNat ls.length := by rw [ho.1, fa_ref _ hi, hlen]
  rw [hfa, hc] at hpf
  have hjn : ∀ k, k ≤ ls.length → (UInt64.ofNat k).toNat = k := fun k hk =>
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  by_cases hjl : j = ls.length
  · subst hjl
    exfalso
    obtain ⟨y, hy, _⟩ := hinf 1
    simp [Item.next] at hy
  have hjl' : j < ls.length := by omega
  have hne : (UInt64.ofNat j == UInt64.ofNat ls.length) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg UInt64.toNat e
    rw [hjn j hj, hjn _ le_rfl] at this
    exact hjl this
  have hlt : (UInt64.ofNat j < UInt64.ofNat ls.length) = True := by
    apply propext; constructor
    · intro _; trivial
    · intro _
      show (UInt64.ofNat j).toNat < (UInt64.ofNat ls.length).toNat
      rw [hjn j hj, hjn _ le_rfl]; exact hjl'
  simp only [hne, Bool.false_eq_true, if_false, hlt, decide_true, if_true] at hpf
  have hdrop : (ls.drop j).map s.read = s.read ls[j]! :: (ls.drop (j + 1)).map s.read := by
    rw [List.drop_eq_getElem_cons hjl', List.map_cons]
    congr 1
    simp [hjl']
  rw [hdrop] at hinf
  have hj3 : j < 3 * cs.length := by omega
  have hel : vectorRef m.heap wv (UInt64.ofNat j) =
      (m.heap[cs[j / 3]!]!).field ⟨j % 3 + 1, by omega⟩ :=
    vectorRef_eq ho.1 hi hcl hj3 (by omega)
  have hobj := (chunkList_obj hcl (j / 3) (by omega)).1
  have hagc : m.heap[cs[j / 3]!]! = h0[cs[j / 3]!]! :=
    hp.agree _ (PrintSim.chunk_used hshape.2.2.2.2.2 (by omega))
  have hrel : ValRep φ h0 t0 T (vectorRef m.heap wv (UInt64.ofNat j)) (s.read ls[j]!) := by
    rw [hel, hagc]; exact (hst _ _ (hls j hjl')).2
  have r1 := reach_first (src := src) hp.live (by rw [hmode]; decide)
    (by rw [NoGc, hmode]; decide) (hstepF.trans hpf)
  rcases emit_set hp [32] hF1 hF0 hFt hfk ⟨(m.heap[F]!).kind, (m.heap[F]!).a, wv,
      UInt64.ofNat j + 1, (m.heap[F]!).d⟩ hfk (hp.frames F hF0 ⟨hF1, hFt, by rw [hfk]; decide⟩).2
      (hp.inv.unmarked F hFt)
      (vectorRef m.heap wv (UInt64.ofNat j)) PRINT with
    ⟨hpre, hF1', hk1, htop1, hx1', hmode1⟩ | hfail
  · by_cases hcf : ∀ k, Path s k (.val (s.read ls[j]!))
    · obtain ⟨k1, m2, hr2, hw2⟩ := ihV _ _ _ hpre.inv hmode1 hx1' hrel hcf
      exact ⟨1 + k1, m2, r1.trans hr2, hpre.writes hw2 (by simp)⟩
    · have hrestI : ∀ k, Path s k (.elems ((ls.drop (j + 1)).map s.read)) := by
        rcases path_split rfl hinf with h | h
        · exact absurd h hcf
        · exact h
      obtain ⟨k0, x, hx0⟩ := printVal_some_of (display := d) hcf
      obtain ⟨k1, m2, hr2, hend2⟩ := (hall k0).1 _ _ _ x hpre.inv hmode1 hx1' hrel hx0
      rcases hend2 with ⟨hpre2, hmode2, hk2⟩ | hfail2
      · have hF2 : m2.heap[F]! = ⟨(m.heap[F]!).kind, (m.heap[F]!).a, wv, UInt64.ofNat j + 1,
            (m.heap[F]!).d⟩ := by
          rw [hpre2.agree _ ⟨hF1, by rw [htop1]; exact hFt, by rw [hF1']; exact
              (by rw [hfk]; decide : kindByte (m.heap[F]!).kind ≠ 0)⟩ (by rw [htop1]; omega), hF1']
        have hgrow := hpre2.grow
        obtain ⟨k2, m3, hr3, hw3⟩ := ihE m2 F tag ls mm (j + 1) hpre2.inv hmode2
          (by rw [hk2, hk1, hk]) hF1 hF0 (by rw [htop1] at hgrow; omega) (by rw [hF2]; exact hkind)
          (by rw [hF2]; rw [← hwv]; exact hv0)
          (by rw [hF2]; show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1); rw [UInt64.ofNat_add]; rfl)
          (by omega) hrestI
        have hpre12 := hpre.trans hpre2 (Or.inr fun hu => by have := hu.2.1; rw [htop1] at this; omega)
        exact ⟨1 + k1 + k2, m3, (r1.trans hr2).trans hr3, hpre12.writes hw3 (by simp)⟩
      · exact ⟨1 + k1, m2, r1.trans hr2, (hpre.fails hfail2).writes⟩
  · exact ⟨1, _, r1, (hfail [32] le_rfl).writes⟩

theorem none_all {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) :
    ∀ n, NV φ T s h0 t0 d src n ∧ NT φ T s h0 t0 d src n ∧ NE φ T s h0 t0 d src n
  | 0 => ⟨fun m _ _ hp _ _ _ _ => ⟨0, m, .refl m, Writes.zero hp.inv hp.live⟩,
      fun m _ _ hp _ _ _ _ _ _ _ _ => ⟨0, m, .refl m, Writes.zero hp.inv hp.live⟩,
      fun m _ _ _ _ _ hp _ _ _ _ _ _ _ _ _ _ => ⟨0, m, .refl m, Writes.zero hp.inv hp.live⟩⟩
  | n + 1 =>
    have ⟨ihV, ihT, ihE⟩ := none_all hT hmap hst n
    ⟨nv_step hT hmap hst ihV ihT ihE, nt_step hT hmap hst ihV ihT,
      ne_step hT hmap hst ihV ihE⟩

/-- A value whose printed form does not end at any fuel makes the run fail: the output limit or
out of space, with the registers of a failure. -/
theorem print_none {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0)
    (hst : StoreRep φ h0 t0 T s) {m : Machine} {w : UInt64} {v : Val}
    (hp : PInv h0 t0 d m) (hmode : m.mode = PRINT) (hx : m.x = w) (hv : ValRep φ h0 t0 T w v)
    (hinf : ∀ k, printVal d s k v = none) :
    ∃ k m', ReachOff names src k m m' ∧ (m'.status = S_OUTPUT ∨ m'.status = S_SPACE) ∧ FRegs m m' := by
  have hpath : ∀ k, Path s k (.val v) := fun k => (printItem_none_iff d s k (.val v)).mp (hinf k)
  obtain ⟨k, m', hr, hw⟩ := (none_all (src := src) (d := d) hT hmap hst
    (m.outCap.toNat + 1)).1 m w v hp hmode hx hv hpath
  rcases hw with ⟨_, hinv', hcap, hlen⟩ | hfail
  · exfalso
    have := hinv'.len_le
    rw [hcap] at this
    omega
  · exact ⟨k, m', hr, hfail⟩

end printer


/-! ## Owners of locations in the arena -/

section owned

variable {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}

/-- The slot that links to the `q`-th chunk of the chain from the slot `i`. -/
def chainPred (i : Nat) (cs : List Nat) (q : Nat) : Nat := if q = 0 then i else cs[q - 1]!

theorem chain_links {ok : UInt64 → Prop} {i : Nat} (hk : kindByte (h[i]!).kind = K_VECTOR)
    {cs : List Nat} (hcl : ChunkList h t ok (h[i]!).b cs) :
    ∀ q < cs.length, LinksTo h (chainPred i cs q) cs[q]! := by
  have key : ∀ {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs → ∀ q, q + 1 < cs.length →
      LinksTo h cs[q]! cs[q + 1]! := by
    intro w cs hcl
    induction cs generalizing w with
    | nil => intro q hq; simp at hq
    | cons c cs ih =>
      intro q hq
      obtain ⟨_, hkc, _, hr⟩ := hcl
      cases q with
      | zero =>
        cases cs with
        | nil => simp at hq
        | cons c' cs' =>
          obtain ⟨ho', _⟩ := hr
          exact Or.inr ⟨by simpa using hkc, by simpa using ho'.1⟩
      | succ q =>
        have := ih hr q (by simpa using hq)
        simpa using this
  intro q hq
  cases q with
  | zero =>
    cases cs with
    | nil => simp at hq
    | cons c cs =>
      obtain ⟨ho, _⟩ := hcl
      exact Or.inl ⟨Or.inr hk, by simpa [chainPred] using ho.1⟩
  | succ q =>
    have := key hcl q hq
    simpa [chainPred] using this

theorem chain_pred_lt {ok : UInt64 → Prop} {i : Nat} (hi : i < t) {cs : List Nat}
    (hcl : ChunkList h t ok (h[i]!).b cs) : ∀ q < cs.length, chainPred i cs q < t := by
  intro q hq
  unfold chainPred
  split
  · exact hi
  · exact (chunkList_obj hcl (q - 1) (by omega)).1.2.2.1

theorem chain_pred_pos {ok : UInt64 → Prop} {i : Nat} (hi : 1 ≤ i) {cs : List Nat}
    (hcl : ChunkList h t ok (h[i]!).b cs) : ∀ q < cs.length, 1 ≤ chainPred i cs q := by
  intro q hq
  unfold chainPred
  split
  · exact hi
  · exact (chunkList_obj hcl (q - 1) (by omega)).1.2.1

theorem chain_pred_kind {ok : UInt64 → Prop} {i : Nat} (hk : kindByte (h[i]!).kind = K_VECTOR)
    {cs : List Nat} (hcl : ChunkList h t ok (h[i]!).b cs) : ∀ q < cs.length,
      kindByte (h[chainPred i cs q]!).kind = if q = 0 then K_VECTOR else K_CHUNK := by
  intro q hq
  unfold chainPred
  split
  · exact hk
  · exact (chunkList_obj hcl (q - 1) (by omega)).2.1

/-- Two chains of chunks from vectors that meet are one chain from one vector: no chunk has two
predecessors. -/
theorem chain_back (hl : ChunkLinks h t) {ok ok' : UInt64 → Prop} {i i' : Nat} (hi1 : 1 ≤ i)
    (hi1' : 1 ≤ i') (hi : i < t) (hi' : i' < t) (hk : kindByte (h[i]!).kind = K_VECTOR)
    (hk' : kindByte (h[i']!).kind = K_VECTOR) {cs cs' : List Nat}
    (hcl : ChunkList h t ok (h[i]!).b cs) (hcl' : ChunkList h t ok' (h[i']!).b cs') :
    ∀ p p', p < cs.length → p' < cs'.length → cs[p]! = cs'[p']! → p = p' ∧ i = i' := by
  intro p
  induction p with
  | zero =>
    intro p' hp hp' e
    have hl1 := chain_links hk hcl 0 hp
    have hl2 := chain_links hk' hcl' p' hp'
    have hc := (chunkList_obj hcl 0 hp).1
    rw [e] at hl1 hc
    have heq := hl.2 _ _ _ (chain_pred_pos hi1 hcl 0 hp) (chain_pred_pos hi1' hcl' p' hp')
      (chain_pred_lt hi hcl 0 hp) (chain_pred_lt hi' hcl' p' hp') hc.2.1 hc.lt hl1 hl2
    have hk2 := chain_pred_kind hk' hcl' p' hp'
    rw [← heq] at hk2
    have hk1 := chain_pred_kind hk hcl 0 hp
    cases p' with
    | zero => exact ⟨rfl, by simpa [chainPred] using heq⟩
    | succ q =>
      exfalso
      rw [if_pos rfl] at hk1
      rw [hk1, if_neg (by omega)] at hk2
      exact absurd hk2 (by decide)
  | succ q ih =>
    intro p' hp hp' e
    have hl1 := chain_links hk hcl (q + 1) hp
    have hl2 := chain_links hk' hcl' p' hp'
    have hc := (chunkList_obj hcl (q + 1) hp).1
    rw [e] at hl1 hc
    have heq := hl.2 _ _ _ (chain_pred_pos hi1 hcl (q + 1) hp) (chain_pred_pos hi1' hcl' p' hp')
      (chain_pred_lt hi hcl (q + 1) hp) (chain_pred_lt hi' hcl' p' hp') hc.2.1 hc.lt hl1 hl2
    have hk1 := chain_pred_kind hk hcl (q + 1) hp
    have hk2 := chain_pred_kind hk' hcl' p' hp'
    rw [heq] at hk1
    cases p' with
    | zero =>
      exfalso
      rw [if_neg (by omega)] at hk1
      rw [hk1, if_pos rfl] at hk2
      exact absurd hk2 (by decide)
    | succ q' =>
      have e' : cs[q]! = cs'[q']! := by simpa [chainPred] using heq
      obtain ⟨h1, h2⟩ := ih q' (by omega) (by omega) e'
      exact ⟨by omega, h2⟩

theorem flagged_inj {k : UInt64} {m m' : Bool} (hk : k = K_VECTOR)
    (e : flagged k m = flagged k m') : m = m' := by
  subst hk
  cases m <;> cases m' <;> first | rfl | exact absurd e (by decide)

theorem pairKind_inj {m m' : Bool} {n n' : UInt64} (e : pairKind m n = pairKind m' n') :
    m = m' := by
  have h1 := pairKind_mutable m n
  have h2 := pairKind_mutable m' n'
  rw [e] at h1
  exact h1.symm.trans h2

theorem field_inj {i i' : Nat} {f f' : Fin 4} (e : Place.field i f = Place.field i' f') :
    i = i' ∧ f = f' := by
  cases e; exact ⟨rfl, rfl⟩

/-- The values that the relation relates own their locations. -/
theorem owned_of (hmap : MapOk φ h t) (hst : StoreRep φ h t T s) (hl : ChunkLinks h t) :
    Owned s (fun u => ∃ w, ValRep φ h t T w u) := by
  have vecNodup : ∀ {w i n m cs}, VecShape h t m w i n cs → cs.Nodup := by
    intro w i n m cs hvs
    obtain ⟨ho, hk, _, _, _, hcl⟩ := hvs
    have hkb : kindByte (h[i]!).kind = K_VECTOR := by
      rw [hk]; exact kindByte_flagged _ _ (by decide)
    rw [List.nodup_iff_injective_get]
    intro a b e
    have e' : cs[a.val]! = cs[b.val]! := by simpa [List.getElem!_eq_getElem?_getD] using e
    exact Fin.ext (chain_back hl ho.2.1 ho.2.1 ho.2.2.1 ho.2.2.1 hkb hkb hcl hcl a.val b.val a.isLt
      b.isLt e').1
  have gb : ∀ {ls : List Loc} {j : Nat} (hj : j < ls.length), ls[j]! = ls[j] := fun hj => by
    simp [hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a d m ⟨w, hv⟩
    cases hv with
    | pair ho hk hla hld =>
      exact ⟨⟨_, (hst a _ hla).2⟩, ⟨_, (hst d _ hld).2⟩⟩
  · rintro tag ls m ⟨w, hv⟩ l hl'
    cases hv with
    | vec hvs htag hls =>
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
      have := (hst _ _ (hls j hj)).2
      rw [gb hj] at this
      exact ⟨_, this⟩
  · rintro v ⟨w, hv⟩
    cases hv with
    | pair ho hk hla hld =>
      simp only [locs, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      rintro rfl
      rw [hla] at hld
      cases hld
    | vec hvs htag hls =>
      rename_i i cs tag ls m
      have hcs := vecNodup hvs
      simp only [locs]
      rw [List.nodup_iff_injective_get]
      intro a b e
      have ha := hls a.val a.isLt
      have hb := hls b.val b.isLt
      have e' : ls[a.val]! = ls[b.val]! := by simpa [List.getElem!_eq_getElem?_getD] using e
      rw [e', hb] at ha
      obtain ⟨h1, h2⟩ := field_inj (Option.some.inj ha)
      have h2' : a.val % 3 = b.val % 3 := by have := congrArg Fin.val h2; simp at this; omega
      have hlen := hvs.2.2.2.2.1
      have hai : b.val / 3 < cs.length := by have := b.isLt; omega
      have hbi : a.val / 3 < cs.length := by have := a.isLt; omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hai, List.getElem?_eq_getElem hbi] at h1
      simp only [Option.getD_some] at h1
      have := (List.Nodup.getElem_inj_iff hcs).mp h1.symm
      exact Fin.ext (by omega)
    | _ => simp [locs]
  · rintro v ⟨w, hv⟩ l hl'
    cases hv with
    | pair ho hk hla hld =>
      simp only [locs, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact (hst _ _ hla).1
      · exact (hst _ _ hld).1
    | vec hvs htag hls =>
      simp only [locs] at hl'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
      have := (hst _ _ (hls j hj)).1
      rwa [gb hj] at this
    | _ => simp [locs] at hl'
  · rintro v v' ⟨w, hv⟩ ⟨w', hv'⟩ l hl1 hl2
    have kinds : ∀ {i i' : Nat} {f f' : Fin 4}, φ l = some (.field i f) →
        φ l = some (.field i' f') → i = i' ∧ f = f' := by
      intro i i' f f' e1 e2
      rw [e1] at e2
      exact field_inj (Option.some.inj e2)
    have vecPlace : ∀ {w : UInt64} {i : Nat} {cs : List Nat} {ls : List Loc} {m : Bool},
        VecShape h t m w i ls.length cs →
        (∀ j < ls.length, φ ls[j]! = some (.field cs[j / 3]! ⟨j % 3 + 1, by omega⟩)) →
        l ∈ ls → ∃ j < ls.length, l = ls[j]! ∧
          φ l = some (.field cs[j / 3]! ⟨j % 3 + 1, by omega⟩) ∧
          kindByte (h[cs[j / 3]!]!).kind = K_CHUNK ∧ j / 3 < cs.length := by
      intro w i cs ls m hvs hls hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hφ := hls j hj
      have hlen := hvs.2.2.2.2.1
      have hcl := hvs.2.2.2.2.2
      exact ⟨j, hj, (gb hj).symm, by rw [← gb hj]; exact hφ,
        (chunkList_obj hcl (j / 3) (by omega)).2.1, by omega⟩
    cases hv with
    | pair ho hk hla hld =>
      rename_i i a d m n
      have hkb : kindByte (h[i]!).kind = K_PAIR := by rw [hk]; exact kindByte_pairKind _ _
      simp only [locs, List.mem_cons, List.not_mem_nil, or_false] at hl1
      have hφ1 : ∃ f, φ l = some (.field i f) := by
        rcases hl1 with rfl | rfl
        · exact ⟨0, hla⟩
        · exact ⟨1, hld⟩
      obtain ⟨f1, hf1⟩ := hφ1
      cases hv' with
      | pair ho' hk' hla' hld' =>
        rename_i i' a' d' m' n'
        simp only [locs, List.mem_cons, List.not_mem_nil, or_false] at hl2
        have hii : i = i' := by
          rcases hl2 with rfl | rfl
          · exact (kinds hf1 hla').1
          · exact (kinds hf1 hld').1
        subst hii
        have ea : a = a' := hmap.inj _ _ _ hla hla'
        have ed : d = d' := hmap.inj _ _ _ hld hld'
        have em : m = m' := pairKind_inj (hk.symm.trans hk')
        subst ea; subst ed; subst em; rfl
      | vec hvs' htag' hls' =>
        exfalso
        simp only [locs] at hl2
        obtain ⟨j, _, _, hφ, hkc, _⟩ := vecPlace hvs' hls' hl2
        have := (kinds hf1 hφ).1
        rw [this] at hkb; rw [hkb] at hkc; exact absurd hkc (by decide)
      | _ => simp [locs] at hl2
    | vec hvs htag hls =>
      rename_i i cs tag ls m
      simp only [locs] at hl1
      obtain ⟨j, hj, hlj, hφ, hkc, hjc⟩ := vecPlace hvs hls hl1
      cases hv' with
      | pair ho' hk' hla' hld' =>
        rename_i i' a' d' m' n'
        exfalso
        have hkb : kindByte (h[i']!).kind = K_PAIR := by rw [hk']; exact kindByte_pairKind _ _
        simp only [locs, List.mem_cons, List.not_mem_nil, or_false] at hl2
        have hii : cs[j / 3]! = i' := by
          rcases hl2 with rfl | rfl
          · exact (kinds hφ hla').1
          · exact (kinds hφ hld').1
        rw [hii, hkb] at hkc; exact absurd hkc (by decide)
      | vec hvs' htag' hls' =>
        rename_i i' cs' tag' ls' m'
        simp only [locs] at hl2
        obtain ⟨j', hj', hlj', hφ', hkc', hjc'⟩ := vecPlace hvs' hls' hl2
        obtain ⟨hc, _⟩ := kinds hφ hφ'
        obtain ⟨ho, hk, hlen, hn32, hcsl, hcl⟩ := hvs
        obtain ⟨ho', hk', hlen', hn32', hcsl', hcl'⟩ := hvs'
        have hkb : kindByte (h[i]!).kind = K_VECTOR := by
          rw [hk]; exact kindByte_flagged _ _ (by decide)
        have hkb' : kindByte (h[i']!).kind = K_VECTOR := by
          rw [hk']; exact kindByte_flagged _ _ (by decide)
        obtain ⟨_, hii⟩ := chain_back hl ho.2.1 ho'.2.1 ho.2.2.1 ho'.2.2.1 hkb hkb' hcl hcl'
          (j / 3) (j' / 3) hjc hjc' hc
        subst hii
        have etag : tag = tag' := hmap.inj _ _ _ htag htag'
        have em : m = m' := flagged_inj rfl (hk.symm.trans hk')
        have elen : ls.length = ls'.length := ofNat_len_inj hn32 hn32' (hlen.symm.trans hlen')
        have ecs : cs = cs' := hcl.unique hcl' (by rw [hcsl, hcsl', elen])
        subst etag; subst em; subst ecs
        have els : ls = ls' := by
          apply List.ext_getElem elen
          intro q hq hq'
          have a1 := hls q hq
          have a2 := hls' q hq'
          have := hmap.inj _ _ _ a1 a2
          rwa [gb hq, gb hq'] at this
        subst els; rfl
      | _ => simp [locs] at hl2
    | _ => simp [locs] at hl1

end owned


/-! ## The printer of `write` and `display` -/

/-- From `PRINT` with the word of `v`, the run prints the printed form of the reference's printer
and stops in `PRINTK` with the same frame on top, or reaches the output limit exactly when the form
does not fit, or out of space only when the free slots are at most the form's length; when the
reference's printed form is `none`, the run reaches the output limit or out of space. -/
theorem print_run {φ : LocMap} {T : TopRel} {s : State} {h0 : Array Slot} {t0 : Nat} {d : Bool}
    {src : LeanExe.Bytes} (hT : T.Stable) (hmap : MapOk φ h0 t0) (hst : StoreRep φ h0 t0 T s)
    (hl : ChunkLinks h0 t0) {m : Machine} {w : UInt64} {v : Val}
    (hp : PInv h0 t0 d m) (hmode : m.mode = PRINT) (hx : m.x = w) (hv : ValRep φ h0 t0 T w v) :
    (∃ b, Demos.Scheme.Semantics.Console.print d s v = some b ∧
      ∃ k m', ReachOff names src k m m' ∧ Ends h0 t0 d m b m.k m.top.toNat m') ∨
    (Demos.Scheme.Semantics.Console.print d s v = none ∧
      ∃ k m', ReachOff names src k m m' ∧ (m'.status = S_OUTPUT ∨ m'.status = S_SPACE) ∧
        FRegs m m') := by
  rw [print_eq]
  cases e : printVal d s s.fuel v with
  | some b =>
    exact Or.inl ⟨b, rfl, ((print_all (src := src) (d := d) hT hmap hst) s.fuel).1 m w v b hp
      hmode hx hv e⟩
  | none =>
    have hall := printVal_none_all (owned_of hmap hst hl) ⟨w, hv⟩ e
    exact Or.inr ⟨rfl, print_none hT hmap hst hp hmode hx hv hall⟩

end Demos.Scheme.Refinement
