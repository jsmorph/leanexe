module

public import Demos.Scheme.Refinement.RenderRef
public import Demos.Scheme.Refinement.PrintSim
public import Demos.Scheme.Refinement.ReadSpec
public import Demos.Scheme.Refinement.RunFrame

@[expose] public section

/-! The end of a run of the export `run`: the bytes that `finish` gives, against the reference's
`Console.renderWith`.

`render_halt` starts from a machine that represents the final value (`ConfigRep` of `.halt v s`,
the mode `PRINT` with `aux = DONE` and no frame) in the console's world.  The printer runs to the
mode `DONE`, where `finish` gives the reference's bytes, which fit the output buffer; to the output
limit, whose bytes are `[7]`, only when the reference's bytes do not fit or do not exist; or to out
of space, whose bytes are 5 and the output, only when the free slots are at most the length of the
written form.  `render_fault` states that for a fault that `FaultRep` relates, with the output in
the buffer, `finish` gives the reference's bytes of the fault when they fit and `[7]` otherwise.
`render_read` states the same for the reader's read error and restriction against the reference's
initial configuration, with `[5]` for out of space.  `render_resource` states that out of space
begins with the byte 5, a run whose steps ran out with 6, and that the output limit is `[7]`.
`render_fault` and `render_resource` assume of the machine the facts of its output buffer,
`OutFrame`, which every machine of a run has (`RunFrame.lean`).

The texts of the outcomes come from the table of names, which a kernel check compares with the
reference's texts.  A syntax error's keyword is written from the table's entry of the keyword, so
`render_fault` assumes that the keyword is one of the 20 (`FaultKw`), which `expandTop_synKw`
proves of the reference's errors. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val State Fault Config ReadFault)

/-- The output buffer of `m` holds a status byte and then the bytes `out`, with the mark after
them. -/
structure OutRep (m : Machine) (out : List UInt8) : Prop where
  mark : m.outMark = m.outLen
  len : m.outLen.toNat = out.length + 1
  bytes : ∀ i < out.length, m.out[i + 1]! = (out[i]!).toUInt64

namespace RenderPf

/-! ## The bytes of the output buffer -/

/-- The bytes of the output buffer of `m`, as many as its length and at most `size`. -/
def bufBytes (size : UInt64) (m : Machine) : List UInt8 :=
  (LeanExe.Bytes.build (min m.outLen size) fun i => m.out[i.toNat]!).data.data.toList

theorem finish_eq (size : UInt64) (m : Machine) :
    (finish names size m).data.data.toList =
      bufBytes size (if m.status == 0 && m.mode == DONE then m else renderOutcome names m) := rfl

theorem build_list {n : UInt64} {g : UInt64 → UInt64} {bs : List UInt8} (hn : n.toNat = bs.length)
    (hg : ∀ i < bs.length, g (UInt64.ofNat i) = (bs[i]!).toUInt64) :
    (LeanExe.Bytes.build n g).data.data.toList = bs := by
  apply List.ext_getElem
  · simp [LeanExe.Bytes.build, hn]
  · intro i h1 h2
    simp only [LeanExe.Bytes.build, Array.toList_ofFn, List.getElem_ofFn]
    rw [hg i h2]
    simp [h2]

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = _
  split
  · rename_i h; rw [UInt64.le_iff_toNat_le] at h; omega
  · rename_i h; rw [UInt64.le_iff_toNat_le] at h; omega

theorem bufBytes_eq {size : UInt64} {m : Machine} {bs : List UInt8}
    (hlen : m.outLen.toNat = bs.length) (hle : m.outLen.toNat ≤ size.toNat)
    (hb : ∀ i < bs.length, m.out[i]! = (bs[i]!).toUInt64) : bufBytes size m = bs := by
  unfold bufBytes
  apply build_list
  · rw [toNat_min]; omega
  · intro i hi
    have : (UInt64.ofNat i).toNat = i :=
      UInt64.toNat_ofNat_of_lt' (by have := m.outLen.toNat_lt; simp only [UInt64.size]; omega)
    rw [this]; exact hb i hi

theorem bufBytes_cons {size : UInt64} {m : Machine} {c : UInt8} (h1 : 1 ≤ m.outLen.toNat)
    (h2 : 1 ≤ size.toNat) (h0 : m.out[0]! = c.toUInt64) : ∃ bs, bufBytes size m = c :: bs := by
  have hlen : (bufBytes size m).length = (min m.outLen size).toNat := by
    simp [bufBytes, LeanExe.Bytes.build]
  have hpos : 0 < (bufBytes size m).length := by rw [hlen, toNat_min]; omega
  have hget : (bufBytes size m)[0] = c := by
    simp only [bufBytes, LeanExe.Bytes.build, Array.toList_ofFn, List.getElem_ofFn]
    simp [h0]
  cases e : bufBytes size m with
  | nil => rw [e] at hpos; simp at hpos
  | cons x xs =>
    refine ⟨xs, ?_⟩
    have : (bufBytes size m)[0] = x := by simp [e]
    rw [← this, hget]

/-! ## The stages of `renderOutcome` -/

/-- The class of the outcome, the status byte. -/
def clsOf (m : Machine) : UInt64 := if m.status == 0 then 6 else m.status / 256

/-- The first stage of a text outcome: the status byte `c` in place of the first byte, and the
output after it. -/
def preOut (m : Machine) (c : UInt64) : Machine :=
  { m with out := m.out.set! (0 : UInt64).toNat c, outLen := m.outMark, status := 0 }

/-- The status byte in place of the first byte, with the output after it, or the status byte alone
for the output limit and a buffer without a mark. -/
def stage1 (m : Machine) : Machine :=
  if m.outMark == 0 || clsOf m == 7 then emit { m with outLen := 0, status := 0 } (clsOf m)
  else preOut m (clsOf m)

/-- The text of the outcome of `m0` and its irritant, written on `m`. -/
def textOut (m0 m : Machine) : Machine :=
  let code := names[(m0.status % 256 * 6).toNat]!
  let m := emitEntry names m (m0.status % 256)
  if code == T_KEYWORD then emitEntry names m (m0.detail - 1)
  else if code == T_SYMBOL then emitString m (fa m0.heap m0.detail) false
  else if code == T_OFFSET then
    emitInt (emitEntry names m M_T_AT)
      (m0.detail + if m0.flags &&& F_CONSOLE != 0 then m0.inBase else 0).toInt64
  else m

/-- The text, for the classes that have one. -/
def stage2 (m0 m : Machine) : Machine :=
  if clsOf m0 == 0 || (clsOf m0 > 4 && clsOf m0 != 8) then m else textOut m0 m

/-- The output limit in place of an outcome whose bytes do not fit. -/
def postOut (m : Machine) : Machine :=
  if m.status == 0 then m else emit { m with outLen := 0, status := 0 } 7

theorem renderOutcome_eq (m : Machine) : renderOutcome names m = postOut (stage2 m (stage1 m)) := by
  unfold renderOutcome postOut stage2 stage1 textOut preOut clsOf
  rfl

theorem finish_render {size : UInt64} {m : Machine} (hs : m.status ≠ 0) :
    (finish names size m).data.data.toList = bufBytes size (renderOutcome names m) := by
  rw [finish_eq, show (m.status == 0 && m.mode == DONE) = false by simp [hs]]
  rfl

/-! ## The ends of `renderOutcome` -/

theorem set_zero {a : Array UInt64} (h : 0 < a.size) (v : UInt64) : (a.set! 0 v)[0]! = v := by
  rw [LeanExe.Dialect.get_set _ _ _ _ h]; simp

theorem set_pos {a : Array UInt64} (h : 0 < a.size) (v : UInt64) {i : Nat} (hi : 1 ≤ i) :
    (a.set! 0 v)[i]! = a[i]! := by
  rw [LeanExe.Dialect.get_set _ _ _ _ h]; simp; omega

/-- The output limit alone: the byte 7 at the start of the buffer. -/
theorem bufBytes_seven {size : UInt64} {m : Machine} (hcap : 1 ≤ m.outCap.toNat)
    (hsz : 0 < m.out.size) (hsize : 1 ≤ size.toNat) :
    bufBytes size (emit { m with outLen := 0, status := 0 } 7) = [7] := by
  rw [emit_ok (show (0 : UInt64).toNat < m.outCap.toNat by show 0 < _; omega)]
  apply bufBytes_eq
  · rfl
  · show (0 + 1 : UInt64).toNat ≤ _; simpa using hsize
  · intro i hi
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    exact set_zero hsz 7

theorem postOut_failed {size : UInt64} {m : Machine} (hs : m.status ≠ 0)
    (hcap : 1 ≤ m.outCap.toNat)
    (hsz : 0 < m.out.size) (hsize : 1 ≤ size.toNat) : bufBytes size (postOut m) = [7] := by
  unfold postOut
  rw [show (m.status == 0) = false by simpa using hs]
  exact bufBytes_seven hcap hsz hsize

/-- The outcome *output limit*: the bytes `[7]`. -/
theorem finish_output {size : UInt64} {m : Machine} (hs : m.status = S_OUTPUT)
    (hcap : 1 ≤ m.outCap.toNat) (hsz : 0 < m.out.size) (hsize : 1 ≤ size.toNat) :
    (finish names size m).data.data.toList = [7] := by
  have hc : clsOf m = 7 := by unfold clsOf; rw [hs]; rfl
  rw [finish_render (by rw [hs]; decide), renderOutcome_eq]
  have h1 : stage1 m = emit { m with outLen := 0, status := 0 } 7 := by
    unfold stage1; rw [hc]; simp
  have h2 : ∀ m', stage2 m m' = m' := fun m' => by unfold stage2; rw [hc]; rfl
  have he := emit_ok (m := { m with outLen := 0, status := 0 }) (b := 7)
    (show (0 : UInt64).toNat < m.outCap.toNat by show 0 < _; omega)
  have h3 : postOut (emit { m with outLen := 0, status := 0 } 7) =
      emit { m with outLen := 0, status := 0 } 7 := by
    unfold postOut; rw [he]; rfl
  rw [h1, h2, h3]
  exact bufBytes_seven hcap hsz hsize

/-- The outcome *out of space* after the output `out`: the status byte 5, then `out`. -/
theorem finish_space {size : UInt64} {m : Machine} {out : List UInt8} (hs : m.status = S_SPACE)
    (hmark : m.outMark.toNat = out.length + 1) (hsz : 0 < m.out.size)
    (hle : m.outMark.toNat ≤ size.toNat)
    (hb : ∀ i < out.length, m.out[i + 1]! = (out[i]!).toUInt64) :
    (finish names size m).data.data.toList = 5 :: out := by
  have hc : clsOf m = 5 := by unfold clsOf; rw [hs]; rfl
  rw [finish_render (by rw [hs]; decide), renderOutcome_eq]
  have hm0 : (m.outMark == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e; rw [e] at hmark; simp at hmark
  have h1 : stage1 m = preOut m 5 := by
    unfold stage1; rw [hc, hm0]; rfl
  have h2 : ∀ m', stage2 m m' = m' := fun m' => by unfold stage2; rw [hc]; rfl
  rw [h1, h2]
  have h3 : postOut (preOut m 5) = preOut m 5 := rfl
  rw [h3]
  apply bufBytes_eq
  · show m.outMark.toNat = _; simp [hmark]
  · exact hle
  · intro i hi
    cases i with
    | zero => exact set_zero hsz 5
    | succ j =>
      simp only [List.length_cons] at hi
      show (m.out.set! 0 5)[j + 1]! = _
      rw [set_pos hsz 5 (by omega), hb j (by omega)]
      simp

/-- A text outcome: after the status byte `c` and the output `out`, the writes of `text` give the
bytes `c :: out ++ text` when they fit the buffer, and `[7]` otherwise. -/
theorem outcome_text {m m₂ : Machine} {out text : List UInt8} {c : UInt8} {size : UInt64}
    (hm : OutFrame m) (ho : OutRep m out) (hsize : m.outCap.toNat ≤ size.toNat)
    (he : EmitsTo (preOut m c.toUInt64) m₂ (wordsOf text)) :
    (out.length + 1 + text.length ≤ m.outCap.toNat ∧
        bufBytes size (postOut m₂) = c :: out ++ text) ∨
      (m.outCap.toNat < out.length + 1 + text.length ∧ bufBytes size (postOut m₂) = [7]) := by
  have hcap1 : out.length + 1 ≤ m.outCap.toNat := by have := hm.len_le; rw [ho.len] at this; omega
  have hsz : 0 < m.out.size := by rw [hm.out_size]; omega
  have hPlen : m.outMark.toNat = out.length + 1 := by rw [ho.mark]; exact ho.len
  rcases he with ⟨hfit, hr, hem⟩ | ⟨hfull, hst, hfr⟩
  · left
    have hs2 : m₂.status = 0 := by rw [hr]; rfl
    have hpost : postOut m₂ = m₂ := by unfold postOut; rw [hs2]; rfl
    rw [wordsOf_length] at hfit
    change m.outMark.toNat + text.length ≤ m.outCap.toNat at hfit
    refine ⟨by omega, ?_⟩
    rw [hpost]
    have hlen2 : m₂.outLen.toNat = out.length + 1 + text.length := by
      rw [hem.len, wordsOf_length]; exact congrArg (· + text.length) hPlen
    apply bufBytes_eq
    · rw [hlen2]; simp; omega
    · rw [hlen2]; omega
    · intro i hi
      have hbelow : ∀ k, k < out.length + 1 →
          m₂.out[k]! = (m.out.set! (0 : UInt64).toNat c.toUInt64)[k]! := fun k hk =>
        hem.below k (by show k < m.outMark.toNat; omega)
      cases i with
      | zero => rw [hbelow 0 (by omega)]; simpa using set_zero hsz c.toUInt64
      | succ j =>
        simp only [List.length_cons, List.length_append] at hi
        rw [List.cons_append, List.getElem!_cons_succ]
        by_cases hj : j < out.length
        · rw [hbelow (j + 1) (by omega), show ((0 : UInt64).toNat) = 0 from rfl,
            set_pos hsz _ (by omega), ho.bytes j hj, getElem!_append_left'' hj]
        · have hn := hem.new (j - out.length) (by rw [wordsOf_length]; omega)
          change m₂.out[m.outMark.toNat + (j - out.length)]! = _ at hn
          rw [hPlen, show out.length + 1 + (j - out.length) = j + 1 by omega,
            wordsOf_get (by omega)] at hn
          rw [hn, getElem!_append_right'' (by omega)]
  · right
    rw [wordsOf_length] at hfull
    change m.outCap.toNat < m.outMark.toNat + text.length at hfull
    refine ⟨by omega, ?_⟩
    have hc2 : m₂.outCap = m.outCap := hfr.outCap
    have hs2 : m₂.out.size = m.out.size := by rw [hfr.size]; simp [preOut]
    exact postOut_failed (by rw [hst]; decide) (by rw [hc2]; omega) (by rw [hs2]; exact hsz)
      (by omega)

/-! ## The texts of the table -/

open Demos.Scheme.Semantics (RunError ReadError SyntaxError bytes keywords) in
/-- The codes and texts of the entries of the run-time errors without an irritant. -/
theorem err_text (e : RunError) (h : ∀ x, e ≠ .unbound x) :
    names[(errEntry e * 6).toNat]! = T_NONE ∧ entryWordsOf (errEntry e) = wordsOf e.text := by
  cases e with
  | unbound x => exact absurd rfl (h x)
  | _ => decide +kernel

open Demos.Scheme.Semantics (bytes) in
theorem unbound_text : names[(M_UNBOUND * 6).toNat]! = T_SYMBOL ∧
    entryWordsOf M_UNBOUND = wordsOf (bytes "unbound variable: ") := by
  decide +kernel

theorem restr_text (r : Demos.Scheme.Semantics.Numeric.Restriction) :
    names[(restrEntry r * 6).toNat]! = T_NONE ∧ entryWordsOf (restrEntry r) = wordsOf r.text := by
  cases r <;> decide +kernel

theorem read_text (e : Demos.Scheme.Semantics.ReadError) :
    names[(readEntry e * 6).toNat]! = T_OFFSET ∧ entryWordsOf (readEntry e) = wordsOf e.text := by
  cases e <;> decide +kernel

open Demos.Scheme.Semantics (bytes) in
theorem at_text : entryWordsOf M_T_AT = wordsOf (bytes " at ") := by
  decide +kernel

open Demos.Scheme.Semantics (keywords) in
/-- The entry before a keyword's code spells the keyword. -/
theorem keyword_entries : ∀ s ∈ keywords, 1 ≤ (kwCode s).toNat ∧
    entryWordsOf (kwCode s - 1) = wordsOf s := by
  decide +kernel

/-! ## The writes of the texts -/

theorem outOk_emit {m : Machine} (ho : OutOk m) (b : UInt64) : OutOk (emit m b) := by
  by_cases h : m.outLen.toNat < m.outCap.toNat
  · rw [emit_ok h]
    exact ⟨by simpa using ho.size,
      by show (m.outLen + 1).toNat ≤ m.outCap.toNat; rw [outLen_succ ho h]; omega, ho.cap⟩
  · rw [emit_full h]
    unfold fail; split
    · exact ⟨ho.size, ho.len, ho.cap⟩
    · exact ho

theorem outOk_emitsW : ∀ {m : Machine} (ws : List UInt64), OutOk m → OutOk (emitsW m ws)
  | _, [], ho => ho
  | m, b :: ws, ho => outOk_emitsW (m := emit m b) ws (outOk_emit ho b)

theorem emits_entry {m : Machine} {e : UInt64} {t : List UInt8} (ho : OutOk m) (hs : m.status = 0)
    (ht : entryWordsOf e = wordsOf t) : EmitsTo m (emitEntry names m e) (wordsOf t) := by
  rw [emitEntry_eq, ht]; exact emitsW_spec ho hs _

theorem emits_entries {m : Machine} {e e' : UInt64} {t t' : List UInt8} (ho : OutOk m)
    (hs : m.status = 0) (ht : entryWordsOf e = wordsOf t) (ht' : entryWordsOf e' = wordsOf t') :
    EmitsTo m (emitEntry names (emitEntry names m e) e') (wordsOf (t ++ t')) := by
  rw [emitEntry_eq, emitEntry_eq, ← emitsW_append, ht, ht', ← wordsOf_append]
  exact emitsW_spec ho hs _

/-- The writes of a symbol's spelling. -/
theorem emits_sym {m : Machine} {h : Array Slot} {t : Nat} {w : UInt64}
    {s : Demos.Scheme.Semantics.Sym} (ho : OutOk m) (hs : m.status = 0) (hh : m.heap = h)
    (hsym : SymObj h t w s) : EmitsTo m (emitString m (fa h w) false) (wordsOf s) := by
  subst hh
  obtain ⟨i, ⟨hw, hi1, hit, hi24⟩, _, j, cs, hstr, hb⟩ := hsym
  obtain ⟨⟨hsw, hj1, hjt, hj24⟩, hk, hlen, hn32, hcsl, hcl⟩ := hstr
  have hfa : fa m.heap w = (m.heap[i]!).a := by rw [hw]; exact fa_ref _ (by omega)
  rw [hfa]
  have hl : (fa m.heap (m.heap[i]!).a).toNat = s.length := by
    rw [hsw, fa_ref _ (by omega), hlen]
    exact UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hbytes : ∀ k < s.length,
      stringByte m.heap (m.heap[i]!).a (UInt64.ofNat k) = (s[k]!).toUInt64 := by
    intro k hk
    rw [stringByte_eq hsw (by omega) hcl (by omega) (by omega)]
    exact chunkByte_strBytes hb hk (by omega)
  exact emitString_spec ho hs hl hbytes false

theorem toInt64_ofNat (pos : Nat) : (UInt64.ofNat pos + 0).toInt64 = Int64.ofInt (pos : Int) := by
  apply Int64.toBitVec_inj.mp
  simp

theorem not_neg {pos : Nat} (h : pos < 2 ^ 60) : ¬ (Int64.ofInt (pos : Int) < 0) := by
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_ofInt, Int64.toInt_zero]
  simp only [Int.bmod, Int64.size]
  split_ifs <;> omega

/-- The writes of an offset below `2^60`. -/
theorem emits_offset {m : Machine} {pos : Nat} (ho : OutOk m) (hs : m.status = 0)
    (hpos : pos < 2 ^ 60) :
    EmitsTo m (emitInt m (UInt64.ofNat pos + 0).toInt64)
      (wordsOf (Demos.Scheme.Semantics.natDigits pos)) := by
  rw [toInt64_ofNat]
  have := emitInt_spec ho hs (n := (pos : Int))
    (by unfold Demos.Scheme.Semantics.Numeric.fixnumMin; omega)
    (by unfold Demos.Scheme.Semantics.Numeric.fixnumMax; omega)
  unfold Demos.Scheme.Semantics.writeInt at this
  rw [ite_eq_right (show ¬ ((pos : Int) < 0) by omega)] at this
  simpa using this

theorem offset_failed {m₀ m : Machine} {pos : Nat} (ho : OutOk m) (hf : FRegs m₀ m)
    (hs : m.status = S_OUTPUT) (hpos : pos < 2 ^ 60) :
    (emitInt m (UInt64.ofNat pos + 0).toInt64).status = S_OUTPUT ∧
      FRegs m₀ (emitInt m (UInt64.ofNat pos + 0).toInt64) := by
  rw [toInt64_ofNat, emitInt_eq, ite_eq_right (not_neg hpos), ite_eq_right (not_neg hpos)]
  obtain ⟨h1, h2⟩ := emitMag_failed hf (by rw [hs]; decide) ho.size ho.len ho.cap
    (Int64.ofInt (pos : Int)).toUInt64
  exact ⟨by rw [h2, hs], h1⟩

/-! ## Text outcomes -/

theorem outOk_pre {m : Machine} (hm : OutFrame m) (ho : OutRep m out) (c : UInt64) :
    OutOk (preOut m c) := by
  refine ⟨?_, ?_, hm.outCap_le⟩
  · show m.outCap.toNat ≤ (m.out.set! _ c).size
    simp only [Array.size_set!]; rw [hm.out_size]; omega
  · show m.outMark.toNat ≤ m.outCap.toNat
    rw [ho.mark]; exact hm.len_le

theorem textOut_none {m0 m : Machine} {e : UInt64} (he : m0.status % 256 = e)
    (hc : names[(e * 6).toNat]! = T_NONE) : textOut m0 m = emitEntry names m e := by
  unfold textOut; rw [he, hc]; rfl

theorem textOut_symbol {m0 m : Machine} {e : UInt64} (he : m0.status % 256 = e)
    (hc : names[(e * 6).toNat]! = T_SYMBOL) :
    textOut m0 m = emitString (emitEntry names m e) (fa m0.heap m0.detail) false := by
  unfold textOut; rw [he, hc]; rfl

theorem textOut_keyword {m0 m : Machine} {e : UInt64} (he : m0.status % 256 = e)
    (hc : names[(e * 6).toNat]! = T_KEYWORD) :
    textOut m0 m = emitEntry names (emitEntry names m e) (m0.detail - 1) := by
  unfold textOut; rw [he, hc]; rfl

theorem textOut_offset {m0 m : Machine} {e : UInt64} (he : m0.status % 256 = e)
    (hc : names[(e * 6).toNat]! = T_OFFSET) (hfl : m0.flags &&& F_CONSOLE = 0) :
    textOut m0 m =
      emitInt (emitEntry names (emitEntry names m e) M_T_AT) (m0.detail + 0).toInt64 := by
  unfold textOut; rw [he, hc, hfl]; rfl

theorem status_split {S x : UInt64} (hS : S.toNat % 256 = 0) (hS2 : S.toNat < 2 ^ 16)
    (hx : x.toNat < 256) : (S + x) / 256 = S / 256 ∧ (S + x) % 256 = x := by
  have ha : (S + x).toNat = S.toNat + x.toNat := by rw [UInt64.toNat_add]; omega
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_div, ha]; simp; omega
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, ha]; simp; omega

/-- A text outcome of the status byte `c`, from 1 to 4: the bytes `c`, the output, and the text when
they fit the buffer, and `[7]` otherwise. -/
theorem fault_bytes {m : Machine} {out text : List UInt8} {c : UInt8} {size : UInt64}
    (hm : OutFrame m) (ho : OutRep m out) (hsize : m.outCap.toNat ≤ size.toNat) (hs : m.status ≠ 0)
    (hc : m.status / 256 = c.toUInt64) (hc1 : 1 ≤ c.toNat) (hc4 : c.toNat ≤ 4)
    (he : EmitsTo (preOut m c.toUInt64) (textOut m (preOut m c.toUInt64)) (wordsOf text)) :
    ((c :: out ++ text).length ≤ m.outCap.toNat ∧
        (finish names size m).data.data.toList = c :: out ++ text) ∨
      (m.outCap.toNat < (c :: out ++ text).length ∧
        (finish names size m).data.data.toList = [7]) := by
  have hcls : clsOf m = c.toUInt64 := by
    unfold clsOf; rw [show (m.status == 0) = false by simpa using hs]; exact hc
  have hcn : (c.toUInt64).toNat = c.toNat := UInt8.toNat_toUInt64 c
  have hmark : (m.outMark == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := ho.len; rw [ho.mark] at e; rw [e] at this; simp at this
  have h1 : stage1 m = preOut m c.toUInt64 := by
    unfold stage1
    rw [hmark, hcls, show (c.toUInt64 == 7) = false by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; rw [e] at hcn; simp at hcn; omega]
    rfl
  have h2 : ∀ m', stage2 m m' = textOut m m' := fun m' => by
    unfold stage2
    rw [hcls, show (c.toUInt64 == 0 || (c.toUInt64 > 4 && c.toUInt64 != 8)) = false by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, bne_eq_false_iff_eq]
      refine ⟨fun e => ?_, Or.inl ?_⟩
      · rw [e] at hcn; simp at hcn; omega
      · show ¬ (4 < c.toUInt64); rw [UInt64.lt_iff_toNat_lt, hcn]; simp; omega]
    exact ite_eq_right (by simp)
  rw [finish_render hs, renderOutcome_eq, h1, h2]
  rcases outcome_text hm ho hsize he with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨by simp; omega, h4⟩
  · exact Or.inr ⟨by simp; omega, h4⟩

/-- The facts of a text outcome's status `S + e`: the class `S` a multiple of 256 below `2^16`
whose status byte is `c`, from 1 to 4, and the entry `e` below 256. -/
structure TextStatus (m : Machine) (S e : UInt64) (c : UInt8) : Prop where
  st : m.status = S + e
  pos : 256 ≤ S.toNat
  mul : S.toNat % 256 = 0
  lt : S.toNat < 2 ^ 16
  ent : e.toNat < 256
  cls : S / 256 = c.toUInt64
  c1 : 1 ≤ c.toNat
  c4 : c.toNat ≤ 4

theorem TextStatus.ne {m : Machine} {S e : UInt64} {c : UInt8} (h : TextStatus m S e c) :
    m.status ≠ 0 := by
  rw [h.st]; intro e0
  have h0 : (S + e).toNat = 0 := by rw [e0]; rfl
  rw [UInt64.toNat_add] at h0
  have := h.pos; have := h.lt; have := h.ent; omega

theorem TextStatus.div {m : Machine} {S e : UInt64} {c : UInt8} (h : TextStatus m S e c) :
    m.status / 256 = c.toUInt64 ∧ m.status % 256 = e := by
  obtain ⟨h1, h2⟩ := status_split h.mul h.lt h.ent
  rw [h.st, h1, h2]; exact ⟨h.cls, rfl⟩

/-- The text outcome of a status without an irritant. -/
theorem fault_none {m : Machine} {out text : List UInt8} {S e : UInt64} {c : UInt8}
    {size : UInt64} (hm : OutFrame m) (ho : OutRep m out) (hsize : m.outCap.toNat ≤ size.toNat)
    (hst : TextStatus m S e c) (hcode : names[(e * 6).toNat]! = T_NONE)
    (ht : entryWordsOf e = wordsOf text) :
    m.status ≠ 0 ∧
      (((c :: out ++ text).length ≤ m.outCap.toNat ∧
          (finish names size m).data.data.toList = c :: out ++ text) ∨
        (m.outCap.toNat < (c :: out ++ text).length ∧
          (finish names size m).data.data.toList = [7])) := by
  obtain ⟨hdiv, hmod⟩ := hst.div
  refine ⟨hst.ne, fault_bytes hm ho hsize hst.ne hdiv hst.c1 hst.c4 ?_⟩
  rw [textOut_none hmod hcode]
  exact emits_entry (outOk_pre hm ho _) rfl ht

/-- The text outcome of a status whose irritant is a symbol's spelling. -/
theorem fault_symbol {m : Machine} {out pre : List UInt8} {x : Demos.Scheme.Semantics.Sym}
    {S e : UInt64} {c : UInt8} {size : UInt64} (hm : OutFrame m) (ho : OutRep m out)
    (hsize : m.outCap.toNat ≤ size.toNat) (hst : TextStatus m S e c)
    (hcode : names[(e * 6).toNat]! = T_SYMBOL) (ht : entryWordsOf e = wordsOf pre)
    (hsym : SymObj m.heap m.top.toNat m.detail x) :
    m.status ≠ 0 ∧
      (((c :: out ++ (pre ++ x)).length ≤ m.outCap.toNat ∧
          (finish names size m).data.data.toList = c :: out ++ (pre ++ x)) ∨
        (m.outCap.toNat < (c :: out ++ (pre ++ x)).length ∧
          (finish names size m).data.data.toList = [7])) := by
  obtain ⟨hdiv, hmod⟩ := hst.div
  refine ⟨hst.ne, fault_bytes hm ho hsize hst.ne hdiv hst.c1 hst.c4 ?_⟩
  rw [textOut_symbol hmod hcode, wordsOf_append]
  have hoP := outOk_pre hm ho c.toUInt64
  refine EmitsTo.seq hoP (emits_entry hoP rfl ht) (fun ho1 hs1 => ?_)
    (fun hs1 hf1 => emitString_failed hf1 hs1 _ _)
  exact emits_sym ho1 (by rw [hs1]; rfl) (by rw [emitEntry_eq, emitsW_heap]; rfl) hsym

/-- The text outcome of a status whose irritant is a keyword, given by its code. -/
theorem fault_keyword {m : Machine} {out pre : List UInt8} {x : Demos.Scheme.Semantics.Sym}
    {S e : UInt64} {c : UInt8} {size : UInt64} (hm : OutFrame m) (ho : OutRep m out)
    (hsize : m.outCap.toNat ≤ size.toNat) (hst : TextStatus m S e c)
    (hcode : names[(e * 6).toNat]! = T_KEYWORD) (ht : entryWordsOf e = wordsOf pre)
    (hd : m.detail = kwCode x) (hx : x ∈ Demos.Scheme.Semantics.keywords) :
    m.status ≠ 0 ∧
      (((c :: out ++ (pre ++ x)).length ≤ m.outCap.toNat ∧
          (finish names size m).data.data.toList = c :: out ++ (pre ++ x)) ∨
        (m.outCap.toNat < (c :: out ++ (pre ++ x)).length ∧
          (finish names size m).data.data.toList = [7])) := by
  obtain ⟨hdiv, hmod⟩ := hst.div
  refine ⟨hst.ne, fault_bytes hm ho hsize hst.ne hdiv hst.c1 hst.c4 ?_⟩
  rw [textOut_keyword hmod hcode, hd]
  exact emits_entries (outOk_pre hm ho _) rfl ht (keyword_entries x hx).2

/-- The text outcome of a read error at an offset below `2^60`. -/
theorem fault_offset {m : Machine} {out pre : List UInt8} {pos : Nat} {S e : UInt64} {c : UInt8}
    {size : UInt64} (hm : OutFrame m) (ho : OutRep m out) (hsize : m.outCap.toNat ≤ size.toNat)
    (hst : TextStatus m S e c) (hcode : names[(e * 6).toNat]! = T_OFFSET)
    (ht : entryWordsOf e = wordsOf pre) (hfl : m.flags &&& F_CONSOLE = 0)
    (hd : m.detail = UInt64.ofNat pos) (hpos : pos < 2 ^ 60) :
    m.status ≠ 0 ∧
      (((c :: out ++ (pre ++ Demos.Scheme.Semantics.bytes " at " ++
            Demos.Scheme.Semantics.natDigits pos)).length ≤ m.outCap.toNat ∧
          (finish names size m).data.data.toList = c :: out ++ (pre ++
            Demos.Scheme.Semantics.bytes " at " ++ Demos.Scheme.Semantics.natDigits pos)) ∨
        (m.outCap.toNat < (c :: out ++ (pre ++ Demos.Scheme.Semantics.bytes " at " ++
            Demos.Scheme.Semantics.natDigits pos)).length ∧
          (finish names size m).data.data.toList = [7])) := by
  obtain ⟨hdiv, hmod⟩ := hst.div
  refine ⟨hst.ne, fault_bytes hm ho hsize hst.ne hdiv hst.c1 hst.c4 ?_⟩
  rw [textOut_offset hmod hcode hfl, hd, wordsOf_append]
  have hoP := outOk_pre hm ho c.toUInt64
  refine EmitsTo.seq hoP (emits_entries hoP rfl ht at_text) (fun ho1 hs1 => ?_) (fun hs1 hf1 => ?_)
  · exact emits_offset ho1 (by rw [hs1]; rfl) hpos
  · rw [emitEntry_eq, emitEntry_eq, ← emitsW_append] at hs1 hf1 ⊢
    exact offset_failed (outOk_emitsW _ hoP) hf1 hs1 hpos

/-! ## Resource outcomes and the initial machine -/

/-- The outcomes of the classes 5 and 6 begin with their status byte. -/
theorem first_byte {m : Machine} {c : UInt8} {size : UInt64} (hm : OutFrame m)
    (hsize : 1 ≤ size.toNat) (hc : clsOf m = c.toUInt64) (h56 : c = 5 ∨ c = 6) :
    ∃ bs, bufBytes size (renderOutcome names m) = c :: bs := by
  have hcap := hm.outCap_pos
  have hsz : 0 < m.out.size := by rw [hm.out_size]; omega
  have h2 : ∀ m', stage2 m m' = m' := fun m' => by
    unfold stage2; rw [hc]; rcases h56 with rfl | rfl <;> rfl
  have h7 : (c.toUInt64 == 7) = false := by rcases h56 with rfl | rfl <;> rfl
  rw [renderOutcome_eq, h2]
  unfold stage1
  rw [hc, h7, Bool.or_false]
  cases hmk : (m.outMark == 0)
  · have hmk' : m.outMark ≠ 0 := by simpa using hmk
    have hpost : postOut (preOut m c.toUInt64) = preOut m c.toUInt64 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hpost]
    refine bufBytes_cons ?_ hsize (set_zero hsz _)
    show 1 ≤ m.outMark.toNat
    have : m.outMark.toNat ≠ 0 := fun e => hmk' (UInt64.toNat_inj.mp (by simpa using e))
    omega
  · simp only [↓reduceIte]
    rw [emit_ok (show (0 : UInt64).toNat < m.outCap.toNat by show 0 < _; omega)]
    refine bufBytes_cons ?_ hsize (set_zero hsz _)
    show 1 ≤ ((0 : UInt64) + 1).toNat; decide

/-- The facts of the initial machine of `run` that the end of a reading keeps. -/
theorem init_facts (cap outCap runMode : UInt64) :
    (initMachine H_RUN cap outCap runMode).outMark = 1 ∧
      (initMachine H_RUN cap outCap runMode).outLen = 1 ∧
      (initMachine H_RUN cap outCap runMode).outCap = outSize outCap ∧
      (initMachine H_RUN cap outCap runMode).flags = F_CIN_EOF := by
  have h1 : (0 : UInt64) < outSize outCap := by
    unfold outSize; split
    · decide
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [UInt64.lt_iff_toNat_lt]
      have : outCap.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
      show 0 < (min outCap MAXCAP).toNat
      rw [toNat_min]
      simp [MAXCAP]; omega
  unfold initMachine
  simp only [show (H_RUN == H_RUN) = true from rfl, ↓reduceIte]
  unfold emit
  simp only [h1, ↓reduceIte]
  simp

/-- The buffer after writes of `text` on a buffer that holds the status byte `c` and then `out`. -/
theorem emitted_bytes {m m' : Machine} {out text : List UInt8} {c : UInt8} (ho : OutRep m out)
    (h0 : m.out[0]! = c.toUInt64) (he : Emitted m m' (wordsOf text)) :
    ∀ i < (c :: out ++ text).length, m'.out[i]! = ((c :: out ++ text)[i]!).toUInt64 := by
  intro i hi
  have hbelow : ∀ k, k < out.length + 1 → m'.out[k]! = m.out[k]! := fun k hk =>
    he.below k (by rw [ho.len]; exact hk)
  cases i with
  | zero => rw [hbelow 0 (by omega), h0]; simp
  | succ j =>
    simp only [List.length_cons, List.length_append] at hi
    rw [List.cons_append, List.getElem!_cons_succ]
    by_cases hj : j < out.length
    · rw [hbelow (j + 1) (by omega), ho.bytes j hj, getElem!_append_left'' hj]
    · have hn := he.new (j - out.length) (by rw [wordsOf_length]; omega)
      rw [ho.len, show out.length + 1 + (j - out.length) = j + 1 by omega,
        wordsOf_get (by omega)] at hn
      rw [hn, getElem!_append_right'' (by omega)]

end RenderPf

/-- The keyword that a fault names, if it names one, is one of the 20 keywords. -/
def FaultKw : Fault → Prop
  | .syntax e => SynKw e
  | _ => True

/-- The machine of the console's world holds the output in its buffer. -/
theorem WorldRep.outRep {src : LeanExe.Bytes} {m : Machine}
    {w : Demos.Scheme.Semantics.Ports.World} (hw : WorldRep src m w) : OutRep m w.out :=
  ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩

/-- The machine of the console's world has no console flag, so the offset of a read error is the
irritant without a base. -/
theorem WorldRep.console {src : LeanExe.Bytes} {m : Machine}
    {w : Demos.Scheme.Semantics.Ports.World} (hw : WorldRep src m w) :
    m.flags &&& F_CONSOLE = 0 := by
  rw [hw.2.1]; decide

/-- The end of a run at a final value: the printer's steps from `PRINT` reach the mode `DONE` with
the reference's bytes, which fit the output buffer; or the output limit with the bytes `[7]`, only
when the reference's bytes do not fit or do not exist; or out of space with the status byte 5 and
the output, only when the free slots are at most the length of the written form. -/
theorem render_halt {φ : LocMap} {T : TopRel} {src : LeanExe.Bytes} {m : Machine} {v : Val}
    {s : State} {w : Demos.Scheme.Semantics.Ports.World} {size : UInt64} (hT : T.Stable)
    (hc : ConfigRep φ T m (.halt v s)) (hw : WorldRep src m w) (hk : m.k = NONE)
    (hsize : m.outCap.toNat ≤ size.toNat) :
    ∃ n m', ReachOff names src n m m' ∧
      ((m'.status = 0 ∧ m'.mode = DONE ∧
          ∃ bs, Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) = some bs ∧
            bs.length ≤ m.outCap.toNat ∧ (finish names size m').data.data.toList = bs) ∨
        (m'.status = S_OUTPUT ∧ (finish names size m').data.data.toList = [7] ∧
          ∀ bs, Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) = some bs →
            m.outCap.toNat < bs.length) ∨
        (m'.status = S_SPACE ∧ (finish names size m').data.data.toList = 5 :: w.out ∧
          ∀ bs, Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) = some bs →
            room m + w.out.length + 1 ≤ bs.length)) := by
  obtain ⟨hmode, haux, hv, hok⟩ := hc
  have hfl : m.flags = F_CIN_EOF := hw.2.1
  have ho := hw.outRep
  have hzero : m.out[0]! = (0 : UInt8).toUInt64 := hw.2.2.2.2.2.2.1
  have hcap1 : 1 ≤ m.outCap.toNat := by have := hok.inv.len_le; rw [ho.len] at this; omega
  have hsz : 0 < m.out.size := by rw [hok.inv.out_size]; omega
  have hmk : m.outMark.toNat = w.out.length + 1 := by rw [ho.mark]; exact ho.len
  have hmle : m.outMark.toNat ≤ size.toNat := by
    have := hok.inv.len_le; rw [← ho.mark] at this; omega
  have hp : PInv m.heap m.top.toNat false m :=
    ⟨hok.inv, hok.live, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ hi hu => absurd hu hi,
      by rw [hfl]; decide⟩
  rcases print_run (src := src) hT hok.map hok.store hok.links hp hmode rfl hv with
    ⟨b, hb, k, m', hr, hend⟩ | ⟨hb, k, m', hr, hfail, hfr⟩
  · have hwv : Demos.Scheme.Semantics.writeVal s s.fuel v = some b := hb
    have hrw : Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) =
        some (0 :: w.out ++ b) := by simp [Demos.Scheme.Semantics.Console.renderWith, hwv]
    rcases hend with ⟨hpre, hmode', hk'⟩ | ⟨hs', hover, hfr⟩ | ⟨hs', hroom, hfr⟩
    · have hs' : m'.status = 0 := hpre.inv.live
      have haux' : m'.aux = DONE := by rw [hpre.regs.aux, haux]
      have hstep : step names src m' = { m' with mode := DONE } := by
        rw [step_PRINTK src hmode']
        unfold printFrame
        rw [hk', hk]
        simp only [beq_self_eq_true, ↓reduceIte, haux']
      have hr' := hr.trans (ReachOff.one (names := names) (src := src) hs'
        (by rw [hmode']; decide) (by rw [NoGc, hmode']; decide))
      rw [hstep] at hr'
      refine ⟨k + 1, _, hr', Or.inl ⟨hs', rfl, _, hrw, ?_, ?_⟩⟩
      · have := hpre.inv.inv.len_le
        rw [hpre.out.len, wordsOf_length, hpre.regs.outCap, ho.len] at this
        simp; omega
      · rw [RenderPf.finish_eq, show ((({ m' with mode := DONE } : Machine).status == 0 &&
          ({ m' with mode := DONE } : Machine).mode == DONE) = true) by simp [hs']]
        simp only [↓reduceIte]
        have hlen' : m'.outLen.toNat = w.out.length + 1 + b.length := by
          rw [hpre.out.len, wordsOf_length, ho.len]
        apply RenderPf.bufBytes_eq
        · show m'.outLen.toNat = _; rw [hlen']; simp; omega
        · show m'.outLen.toNat ≤ _
          have := hpre.inv.inv.len_le
          rw [hpre.regs.outCap] at this; omega
        · exact RenderPf.emitted_bytes ho hzero
            ⟨hpre.out.len, hpre.out.size, hpre.out.below, hpre.out.new⟩
    · refine ⟨k, m', hr, Or.inr (Or.inl ⟨hs', RenderPf.finish_output hs'
        (by rw [hfr.outCap]; exact hcap1) (by rw [hfr.size]; exact hsz) (by omega),
        fun bs hbs => ?_⟩)⟩
      rw [hrw] at hbs; cases hbs
      rw [ho.len] at hover; simp; omega
    · refine ⟨k, m', hr, Or.inr (Or.inr ⟨hs', RenderPf.finish_space hs'
        (by rw [hfr.outMark]; exact hmk) (by rw [hfr.size]; exact hsz)
        (by rw [hfr.outMark]; exact hmle)
        (fun i hi => by rw [hfr.below (i + 1) (by rw [ho.len]; omega)]; exact ho.bytes i hi),
        fun bs hbs => ?_⟩)⟩
      rw [hrw] at hbs; cases hbs
      simp; omega
  · have hwv : Demos.Scheme.Semantics.writeVal s s.fuel v = none := hb
    have hrw : Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) = none := by
      simp [Demos.Scheme.Semantics.Console.renderWith, hwv]
    rcases hfail with hs' | hs'
    · exact ⟨k, m', hr, Or.inr (Or.inl ⟨hs', RenderPf.finish_output hs'
        (by rw [hfr.outCap]; exact hcap1) (by rw [hfr.size]; exact hsz) (by omega),
        fun bs hbs => by rw [hrw] at hbs; cases hbs⟩)⟩
    · exact ⟨k, m', hr, Or.inr (Or.inr ⟨hs', RenderPf.finish_space hs'
        (by rw [hfr.outMark]; exact hmk) (by rw [hfr.size]; exact hsz)
        (by rw [hfr.outMark]; exact hmle)
        (fun i hi => by rw [hfr.below (i + 1) (by rw [ho.len]; omega)]; exact ho.bytes i hi),
        fun bs hbs => by rw [hrw] at hbs; cases hbs⟩)⟩

/-- The end of a run at a fault that `FaultRep` relates, with the output `out` in the buffer: the
reference's bytes of the fault after `out` when they fit the output buffer, and `[7]` otherwise. -/
theorem render_fault {m : Machine} {f : Fault} {out : List UInt8} {size : UInt64}
    (hm : OutFrame m) (hf : FaultRep m f) (hkw : FaultKw f) (ho : OutRep m out)
    (hsize : m.outCap.toNat ≤ size.toNat) :
    m.status ≠ 0 ∧
      ∃ bs, Demos.Scheme.Semantics.Console.renderWith out (.fault f) = some bs ∧
        ((bs.length ≤ m.outCap.toNat ∧ (finish names size m).data.data.toList = bs) ∨
          (m.outCap.toNat < bs.length ∧ (finish names size m).data.data.toList = [7])) := by
  cases f with
  | read e pos => exact absurd hf id
  | error e =>
    obtain ⟨hst, hunb⟩ := hf
    cases e with
    | unbound x =>
      have hts : RenderPf.TextStatus m S_ERROR M_UNBOUND 3 :=
        ⟨hst, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_symbol hm ho hsize hts RenderPf.unbound_text.1
        RenderPf.unbound_text.2 (hunb x rfl)).2
    | _ =>
      have hts : RenderPf.TextStatus m S_ERROR _ 3 :=
        ⟨hst, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_none hm ho hsize hts (RenderPf.err_text _ (by intro x h; cases h)).1
        (RenderPf.err_text _ (by intro x h; cases h)).2).2
  | restriction r =>
    have hts : RenderPf.TextStatus m S_RESTRICTION (restrEntry r) 4 :=
      ⟨hf, by decide, by decide, by decide, by cases r <;> decide, by decide, by decide,
        by decide⟩
    refine ⟨hts.ne, _, rfl, ?_⟩
    exact (RenderPf.fault_none hm ho hsize hts (RenderPf.restr_text r).1
      (RenderPf.restr_text r).2).2
  | «syntax» e =>
    obtain ⟨_, hse⟩ := hf
    cases e with
    | keyword x =>
      have hts : RenderPf.TextStatus m S_SYNTAX M_KEYWORD 2 :=
        ⟨hse.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_keyword hm ho hsize hts (by decide +kernel) (by decide +kernel)
        hse.2 hkw).2
    | badForm x =>
      have hts : RenderPf.TextStatus m S_SYNTAX M_BADFORM 2 :=
        ⟨hse.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_keyword hm ho hsize hts (by decide +kernel) (by decide +kernel)
        hse.2 hkw).2
    | unsupported x =>
      have hts : RenderPf.TextStatus m S_SYNTAX M_UNSUPPORTED 2 :=
        ⟨hse.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_keyword hm ho hsize hts (by decide +kernel) (by decide +kernel)
        hse.2 hkw).2
    | misplaced x =>
      have hts : RenderPf.TextStatus m S_SYNTAX M_MISPLACED 2 :=
        ⟨hse.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_keyword hm ho hsize hts (by decide +kernel) (by decide +kernel)
        hse.2 hkw).2
    | duplicate x =>
      have hts : RenderPf.TextStatus m S_SYNTAX M_DUPLICATE 2 :=
        ⟨hse.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_symbol hm ho hsize hts (by decide +kernel) (by decide +kernel)
        hse.2).2
    | _ =>
      have hts : RenderPf.TextStatus m S_SYNTAX _ 2 :=
        ⟨hse, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      refine ⟨hts.ne, _, rfl, ?_⟩
      exact (RenderPf.fault_none hm ho hsize hts (by decide +kernel) (by decide +kernel)).2

/-- The end of a run whose reading fails: out of space with the bytes `[5]`, only when fewer than
`readCost src` slots are free at the start; or the reference's bytes of its initial configuration,
the read error or the restriction, when they fit the output buffer, and `[7]` otherwise. -/
theorem render_read {src : LeanExe.Bytes} {cap outCap runMode : UInt64} {m : Machine}
    {f : ReadFault} (hsrc : src.data.size < 2 ^ 32)
    (hr : Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
      src.data.data.toList = .error f)
    (he : ReadEnd src (initMachine H_RUN cap outCap runMode) m
      (Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
        src.data.data.toList)) :
    m.status ≠ 0 ∧
      ((m.status = S_SPACE ∧ room (initMachine H_RUN cap outCap runMode) < readCost src ∧
          (finish names (outSize outCap) m).data.data.toList = [5]) ∨
        ∃ bs, Demos.Scheme.Semantics.Console.renderWith []
            (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum
              src.data.data.toList) = some bs ∧
          ((bs.length ≤ m.outCap.toNat ∧
              (finish names (outSize outCap) m).data.data.toList = bs) ∨
            (m.outCap.toNat < bs.length ∧
              (finish names (outSize outCap) m).data.data.toList = [7]))) := by
  obtain ⟨hinv, hregs, hout⟩ := he
  unfold ReadRegs at hregs
  obtain ⟨i1, i2, i3, i4⟩ := RenderPf.init_facts cap outCap runMode
  have hmark : m.outMark = 1 := by rw [hregs]; exact i1
  have hlen : m.outLen = 1 := by rw [hregs]; exact i2
  have hcap : m.outCap = outSize outCap := by rw [hregs]; exact i3
  have hflags : m.flags = F_CIN_EOF := by rw [hregs]; exact i4
  have ho : OutRep m [] :=
    ⟨by rw [hmark, hlen], by rw [hlen]; rfl, fun i hi => absurd hi (by simp)⟩
  have hsize : m.outCap.toNat ≤ (outSize outCap).toNat := by rw [hcap]
  have hle1 : 1 ≤ m.outCap.toNat := by have := hinv.len_le; rw [hlen] at this; simpa using this
  have hsz : 0 < m.out.size := by rw [hinv.out_size]; omega
  have hfl : m.flags &&& F_CONSOLE = 0 := by rw [hflags]; decide
  rcases hout with
    ⟨hsp, hroom⟩ | ⟨e, pos, hre, hst, hdet⟩ | ⟨rr, hrr, hst⟩ | ⟨ds, hok, _⟩
  · refine ⟨by rw [hsp]; decide, Or.inl ⟨hsp, hroom, ?_⟩⟩
    exact RenderPf.finish_space hsp (by rw [hmark]; rfl) hsz
      (by rw [hmark, ← hcap]; exact hle1) (fun i hi => absurd hi (by simp))
  · have hts : RenderPf.TextStatus m S_READ (readEntry e) 1 :=
      ⟨hst, by decide, by decide, by decide, by cases e <;> decide, by decide, by decide,
        by decide⟩
    have hpos := readProgram_offset hre
    have hl : src.data.data.toList.length = src.data.size := by rw [Array.length_toList]; rfl
    have hstart : Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum
        src.data.data.toList = .fault (.read e pos) := by
      unfold Demos.Scheme.Semantics.start; rw [hre]
    rw [hstart]
    refine ⟨hts.ne, Or.inr ⟨_, rfl, ?_⟩⟩
    exact (RenderPf.fault_offset (hinv.outFrame hle1) ho hsize hts (RenderPf.read_text e).1
      (RenderPf.read_text e).2 hfl hdet (by omega)).2
  · have hstart : Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum
        src.data.data.toList = .fault (.restriction rr) := by
      unfold Demos.Scheme.Semantics.start; rw [hrr]
    rw [hstart]
    obtain ⟨h1, bs, hbs, h2⟩ :=
      render_fault (f := .restriction rr) (hinv.outFrame hle1) hst trivial ho hsize
    exact ⟨h1, Or.inr ⟨bs, hbs, h2⟩⟩
  · rw [hr] at hok; cases hok

/-- The bytes of the resource outcomes: out of space begins with 5, a run whose steps ran out with
6, and the output limit is `[7]`. -/
theorem render_resource {m : Machine} {size : UInt64} (hm : OutFrame m)
    (hsize : m.outCap.toNat ≤ size.toNat) :
    (m.status = S_SPACE → ∃ bs, (finish names size m).data.data.toList = 5 :: bs) ∧
      (m.status = 0 → m.mode ≠ DONE →
        ∃ bs, (finish names size m).data.data.toList = 6 :: bs) ∧
      (m.status = S_OUTPUT → (finish names size m).data.data.toList = [7]) := by
  have hcap := hm.outCap_pos
  have hsz : 0 < m.out.size := by rw [hm.out_size]; omega
  refine ⟨fun hs => ?_, fun hs hd => ?_,
    fun hs => RenderPf.finish_output hs hcap hsz (by omega)⟩
  · rw [RenderPf.finish_render (by rw [hs]; decide)]
    exact RenderPf.first_byte hm (by omega)
      (by unfold RenderPf.clsOf; rw [hs]; rfl) (Or.inl rfl)
  · rw [RenderPf.finish_eq, show (m.status == 0 && m.mode == DONE) = false by simp [hs, hd]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact RenderPf.first_byte hm (by omega)
      (by unfold RenderPf.clsOf; rw [hs]; rfl) (Or.inr rfl)

end Demos.Scheme.Refinement
