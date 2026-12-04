module

public import Demos.Scheme.Refinement.ReadStep

@[expose] public section

/-! The interning of the reader, for part R4: `intern names src m entry p e len` against a
candidate spelling `y`, whose words `candidateWord` gives.  The walk along the chain of interned
symbols stops at the symbol of `y` when one exists (`walk_spec`); otherwise `spellingString` builds
an immutable string of `y` in fresh chunks and a header, and a fresh symbol with the keyword code
and the initial top-level value that the table gives `y` joins the chain (`intern_spec`).  An
abbreviation's prefix interns its keyword's symbol and pushes an abbreviation frame
(`step_abb`). -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## The comparison of spellings -/

/-- The candidate's words are those of the spelling `y`. -/
def CandWords (names : Array UInt64) (src : LeanExe.Bytes) (entry p e : UInt64) (y : Sym) :
    Prop :=
  ∀ j, j < (y.length + 7) / 8 → candidateWord names src entry p e (UInt64.ofNat j) = packWord y j

theorem ofNat_words {n : Nat} (hn : n < 2 ^ 32) :
    (UInt64.ofNat n + 7) / 8 = UInt64.ofNat ((n + 7) / 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_add, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
  show (n + 7) % 2 ^ 64 / 8 = _
  omega

/-- `spellingMatches` of a symbol's spelling `x` against the candidate `y`. -/
theorem spellingMatches_eq {names : Array UInt64} {src : LeanExe.Bytes} {h : Array Slot}
    {t i : Nat} {x y : Sym} (hx : SymAt h t (ref i) i x) {entry p e : UInt64}
    (hy : y.length < 2 ^ 32) (hw : CandWords names src entry p e y) :
    spellingMatches names src h (fa h (ref i)) entry p e (UInt64.ofNat y.length) =
      decide (x = y) := by
  obtain ⟨j, cs, hs, hr, hb⟩ := hx.strRead
  have ho := hx.1
  have hfa : fa h (ref i) = (h[i]!).a := fa_ref h ho.lt
  rw [hfa]
  have hlenx := hr.len
  have hxl := hr.lt
  unfold spellingMatches
  rw [hlenx, ofNat_words hy]
  by_cases hl : x.length = y.length
  · have hl' : (UInt64.ofNat x.length == UInt64.ofNat y.length) = true := by rw [hl]; simp
    rw [hl', Bool.true_and]
    set W := (y.length + 7) / 8 with hW
    have hWn : (UInt64.ofNat W).toNat = W := toNat_ofNat' (by omega)
    have hpay : ∀ k < W, stringWord h (h[i]!).a (UInt64.ofNat k) = packWord x k := by
      intro k hk
      rw [StrSym.stringWord_eq hr (by have := hr.fits; omega) (by omega)]
      exact hb k (by have := hs.2.2.2.2.1; omega)
    let I : Nat → UInt64 → Prop := fun k v => v = UInt64.ofNat k ∧ k ≤ W ∧
      ∀ k' < k, packWord x k' = packWord y k'
    have h0 : I 0 0 := ⟨rfl, Nat.zero_le _, fun _ h => absurd h (by omega)⟩
    obtain ⟨k, hk, ⟨hv, hkW, hprev⟩, hstop⟩ := LeanExe.Dialect.repeatWhile_steps
      (fuel := UInt64.ofNat W) (init := (0 : UInt64))
      (cond := fun j => j < UInt64.ofNat W &&
        stringWord h (h[i]!).a j == candidateWord names src entry p e j)
      (step := fun j => j + 1) I h0 (fun k v hk hI hc => by
        obtain ⟨rfl, _, hprev⟩ := hI
        rw [hWn] at hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        refine ⟨(UInt64.ofNat_add k 1).symm, by omega, fun k' hk' => ?_⟩
        by_cases e : k' = k
        · subst e; rw [← hpay k' hk, hc.2, hw k' (by omega)]
        · exact hprev k' (by omega))
    rw [hWn] at hk hstop
    rw [hv] at hstop ⊢
    by_cases hkW' : k < W
    · have hc := hstop hkW'
      have hlt : UInt64.ofNat k < UInt64.ofNat W := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega), hWn]; exact hkW'
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hc
      rcases hc with hc | hc
      · exact absurd hlt hc
      · rw [hpay k hkW', hw k hkW'] at hc
        have hne : x ≠ y := fun e => hc (by rw [e])
        rw [decide_eq_false hne]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        have := congrArg UInt64.toNat e
        rw [toNat_ofNat' (by omega), hWn] at this
        omega
    · have hkW2 : k = W := by omega
      subst hkW2
      have hxy : x = y := bytes_of_packWord hl (W := (y.length + 7) / 8) (by omega) hprev
      rw [decide_eq_true hxy]; simp
  · have hl' : (UInt64.ofNat x.length == UInt64.ofNat y.length) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt64.toNat e
      rw [toNat_ofNat' (by omega), toNat_ofNat' (by omega)] at this
      exact hl this
    rw [hl', Bool.false_and, decide_eq_false (fun e => hl (by rw [e]))]

/-! ## The walk along the chain of symbols -/

/-- The walk of `intern`. -/
def symWalkI (names : Array UInt64) (src : LeanExe.Bytes) (M : Machine) (entry p e len : UInt64) :
    UInt64 :=
  LeanExe.repeatWhile M.cap M.syms
    (fun s => s != NONE && !spellingMatches names src M.heap (fa M.heap s) entry p e len)
    fun s => fc M.heap s

/-- The walk stops at the symbol of the candidate spelling `y`, or at `NONE` when no symbol has
that spelling. -/
theorem walk_spec {names : Array UInt64} {src : LeanExe.Bytes} {M : Machine} (hm : Inv M)
    (hg : Glob M.heap M.top.toNat M.syms) {entry p e : UInt64} {y : Sym} (hy : y.length < 2 ^ 32)
    (hw : CandWords names src entry p e y) :
    (∃ i, symWalkI names src M entry p e (UInt64.ofNat y.length) = ref i ∧
        SymAt M.heap M.top.toNat (ref i) i y) ∨
      (symWalkI names src M entry p e (UInt64.ofNat y.length) = NONE ∧
        ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i y) := by
  obtain ⟨is, hl, hnd, hall⟩ := hg.chain
  have hmem := StrSym.SymList.mem hl
  have hlen : is.length ≤ M.top.toNat - 1 := by
    refine nodup_length_le hnd fun i hi => ?_
    obtain ⟨ho, _⟩ := hmem i hi
    exact ⟨ho.2.1, ho.2.2.1⟩
  have htc := hm.top_le
  have hcmp : ∀ i, i ∈ is → (spellingMatches names src M.heap (fa M.heap (ref i)) entry p e
      (UInt64.ofNat y.length) = true ↔ SymAt M.heap M.top.toNat (ref i) i y) := by
    intro i hi
    obtain ⟨ho, hkb⟩ := hmem i hi
    obtain ⟨x, hx, -⟩ := hg.symsOk i ho.2.1 ho.2.2.1 hkb
    rw [spellingMatches_eq hx hy hw]
    constructor
    · intro h; rw [← of_decide_eq_true h]; exact hx
    · intro h; exact decide_eq_true (SymObj.unique ⟨i, hx⟩ ⟨i, h⟩)
  let I : Nat → UInt64 → Prop := fun j w => j ≤ is.length ∧
    SymList M.heap M.top.toNat w (is.drop j) ∧
    ∀ k (hk : k < is.length), k < j → ¬ SymAt M.heap M.top.toNat (ref is[k]) is[k] y
  have h0 : I 0 M.syms := ⟨by omega, by simpa using hl, fun _ _ h => absurd h (by omega)⟩
  have hstep : ∀ j w, j < M.cap.toNat → I j w →
      (w != NONE && !spellingMatches names src M.heap (fa M.heap w) entry p e
        (UInt64.ofNat y.length)) = true → I (j + 1) (fc M.heap w) := by
    intro j w _ hI hc
    obtain ⟨hj, hsl, hprev⟩ := hI
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    have hjl : j < is.length := by
      by_contra hn
      rw [List.drop_eq_nil_of_le (by omega)] at hsl
      exact hc.1 hsl
    rw [List.drop_eq_getElem_cons hjl] at hsl
    obtain ⟨ho, _, hrest⟩ := hsl
    have hfc : fc M.heap w = (M.heap[is[j]]!).c := by
      rw [ho.1, fc_ref _ ho.lt]
    refine ⟨by omega, by rw [hfc]; exact hrest, fun k hk hkj hs => ?_⟩
    by_cases e : k = j
    · subst e
      have := (hcmp _ (List.getElem_mem hk)).mpr hs
      rw [ho.1] at hc
      rw [hc.2] at this; cases this
    · exact hprev k hk (by omega) hs
  have hstop : ∀ w, I M.cap.toNat w →
      (w != NONE && !spellingMatches names src M.heap (fa M.heap w) entry p e
        (UInt64.ofNat y.length)) = false := by
    intro w hI
    obtain ⟨hj, hsl, _⟩ := hI
    rw [List.drop_eq_nil_of_le (by omega)] at hsl
    have hw' : w = NONE := hsl
    rw [hw']; rfl
  obtain ⟨j, _, ⟨_, hsl, hprev⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop
    (fuel := M.cap) (init := M.syms)
    (cond := fun s => s != NONE && !spellingMatches names src M.heap (fa M.heap s) entry p e
      (UInt64.ofNat y.length))
    (step := fun s => fc M.heap s) I h0 hstep hstop
  unfold symWalkI
  cases hd : is.drop j with
  | nil =>
    rw [hd] at hsl
    have hjl : is.length ≤ j := List.drop_eq_nil_iff.mp hd
    refine Or.inr ⟨hsl, fun i hi => ?_⟩
    have hkb : kindByte (M.heap[i]!).kind = K_SYMBOL := hi.2.1.kindByte
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (hall i hi.1.2.1 hi.1.2.2.1 hkb)
    exact hprev k hk (by omega) (by rw [e]; exact hi)
  | cons i rest =>
    rw [hd] at hsl
    obtain ⟨ho, hkb, _⟩ := hsl
    have hi : i ∈ is := by
      have : i ∈ is.drop j := by rw [hd]; exact List.mem_cons_self ..
      exact List.mem_of_mem_drop this
    refine Or.inl ⟨i, ho.1, (hcmp i hi).mp ?_⟩
    rw [ho.1] at hcond
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hcond
    rcases hcond with hc | hc
    · exact absurd hc (ref_ne_none ho.2.1 ho.lt)
    · exact hc

/-! ## Chunks from the last to the first -/

/-- The frame register of `m` and the kinds of the slots below its `top`, which a step that runs
out of space keeps. -/
def KeepK (m M : Machine) : Prop :=
  M.k = m.k ∧ ∀ x, x < m.top.toNat → (M.heap[x]!).kind = (m.heap[x]!).kind

theorem KeepK.of_eq {m M M' : Machine} (hk : KeepK m M) (h1 : M'.k = M.k) (h2 : M'.heap = M.heap) :
    KeepK m M' := ⟨by rw [h1]; exact hk.1, fun x hx => by rw [h2]; exact hk.2 x hx⟩

theorem KeepK.alloc_spent {m0 m M : Machine} (hk : KeepK m M) (hs : Spent m0 M)
    (kind a b c d : UInt64) : KeepK m (allocSlot M kind a b c d) := by
  have e : allocSlot M kind a b c d = M := by
    unfold allocSlot
    rw [ite_eq_right (by rw [hs.free]; decide), ite_eq_right hs.full,
      fail_of_status (by rw [hs.status]; decide)]
  rw [e]; exact hk

theorem KeepK.alloc_full {m M : Machine} (hk : KeepK m M) (hf : M.free = NONE) (h : ¬ M.top < M.cap)
    (hl : M.status = 0) (kind a b c d : UInt64) : KeepK m (allocSlot M kind a b c d) := by
  rw [alloc_fail hf h hl]; exact hk

/-- The chunk that the step `q` of a loop of chunks writes at slot `t + q`, with the words
`A`, `B`, `D` of the arena `h`. -/
def chunkS (K : UInt64) (A B D : UInt64 → Array Slot → UInt64) (h : Array Slot) (t q : Nat) :
    Slot :=
  ⟨K, if q = 0 then NONE else ref (t + q - 1), A (UInt64.ofNat q) h, B (UInt64.ofNat q) h,
    D (UInt64.ofNat q) h⟩

/-- The state of a loop of chunks after `j` steps from `m`. -/
def ChunkInv (m0 m : Machine) (K : UInt64) (A B D : UInt64 → Array Slot → UInt64) (C : Nat)
    (j : Nat) (st : Machine × UInt64) : Prop :=
  ((j = 0 ∨ m.top.toNat + j ≤ m.cap.toNat) ∧ Inv st.1 ∧ st.1.status = 0 ∧ st.1.free = NONE ∧
    st.1.top.toNat = m.top.toNat + j ∧ PRegs m st.1 ∧
    (∀ x, x < m.top.toNat → st.1.heap[x]! = m.heap[x]!) ∧
    (∀ q, q < j → st.1.heap[m.top.toNat + q]! = chunkS K A B D m.heap m.top.toNat q) ∧
    st.2 = (if j = 0 then NONE else ref (m.top.toNat + j - 1))) ∨
  (m.cap.toNat < m.top.toNat + C ∧ Spent m0 st.1 ∧ KeepK m st.1)

/-- A loop that allocates `C` chunks, each linked to the one before, whose words read the arena
below `top` only: the chunks at `top` and above, or out of space when fewer slots are free. -/
theorem chunkLoop_spec {m0 m : Machine} (hm : Inv m) (hf : m.free = NONE) (hl : m.status = 0)
    (hr : ReadRegs m0 m) {K : UInt64} (hK : K &&& MARKED = 0)
    (A B D : UInt64 → Array Slot → UInt64)
    (C : Nat) (hC : C < 2 ^ 32)
    (hA : ∀ i H, i.toNat < C → (∀ x, x < m.top.toNat → H[x]! = m.heap[x]!) →
      A i H = A i m.heap ∧ B i H = B i m.heap ∧ D i H = D i m.heap) :
    ChunkInv m0 m K A B D C C (LeanExe.loop (UInt64.ofNat C) (m, NONE) fun i st =>
      ((allocSlot st.1 K st.2 (A i st.1.heap) (B i st.1.heap) (D i st.1.heap)),
       (allocSlot st.1 K st.2 (A i st.1.heap) (B i st.1.heap) (D i st.1.heap)).val)) := by
  have hCn : (UInt64.ofNat C).toNat = C := toNat_ofNat' (by omega)
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat C) (init := (m, NONE))
    (f := fun i st =>
      ((allocSlot st.1 K st.2 (A i st.1.heap) (B i st.1.heap) (D i st.1.heap)),
       (allocSlot st.1 K st.2 (A i st.1.heap) (B i st.1.heap) (D i st.1.heap)).val))
    (ChunkInv m0 m K A B D C)
    (Or.inl ⟨Or.inl rfl, hm, hl, hf, (Nat.add_zero _).symm, (rfl : PRegs m m), fun _ _ => rfl,
      fun _ h => absurd h (by omega), rfl⟩)
    (fun j st hj hI => by
      rw [hCn] at hj
      obtain ⟨M, a⟩ := st
      rcases hI with ⟨hle, hMi, hMs, hMf, hMt, hMr, hMb, hMq, ha⟩ | ⟨hlt, hsp⟩
      · simp only at hle hMi hMs hMf hMt hMr hMb hMq ha ⊢
        obtain ⟨eA, eB, eD⟩ := hA (UInt64.ofNat j) M.heap (by rw [toNat_ofNat' (by omega)]; exact hj)
          hMb
        rw [eA, eB, eD]
        have hcap : M.cap = m.cap := by rw [hMr]
        by_cases hc : M.top < M.cap
        · have hsz : M.top.toNat < M.heap.size := by rw [hMi.size]; exact hc
          rw [alloc_eq hMi hMf hc]
          have htop1 := top_succ_toNat hMi hc
          refine Or.inl ⟨Or.inr (by rw [hcap] at hc; rw [UInt64.lt_iff_toNat_lt] at hc; omega),
            inv_alloc hMi hMf hc hK _ _ _ _, hMs, hMf, by show (M.top + 1).toNat = _; omega,
            by unfold PRegs at hMr ⊢; rw [hMr], fun x hx => ?_, fun q hq => ?_, ?_⟩
          · show (M.heap.set! M.top.toNat _)[x]! = _
            rw [set_get hsz, ite_eq_right (by omega), hMb x hx]
          · show (M.heap.set! M.top.toNat _)[m.top.toNat + q]! = _
            rw [set_get hsz]
            by_cases e : q = j
            · subst e
              rw [ite_eq_left (by omega)]
              unfold chunkS
              rw [ha]
            · rw [ite_eq_right (by omega), hMq q (by omega)]
          · show ref M.top.toNat = _
            rw [ite_eq_right (by omega), hMt]; congr 1
        · exact Or.inr ⟨by
              rw [hcap] at hc; rw [UInt64.lt_iff_toNat_lt] at hc
              rcases hle with h0 | h0 <;> omega,
            by have := Spent.of_alloc hMi (regs_trans hr hMr.dregs.readRegs) hMf hc hMs K a
                 (A (UInt64.ofNat j) m.heap) (B (UInt64.ofNat j) m.heap) (D (UInt64.ofNat j) m.heap)
               exact this,
            KeepK.alloc_full ⟨by rw [hMr], fun x hx => by rw [hMb x hx]⟩ hMf hc hMs _ _ _ _ _⟩
      · obtain ⟨hsp, hkk⟩ := hsp
        exact Or.inr ⟨hlt, by simpa using hsp.alloc _ _ _ _ _,
          by simpa using hkk.alloc_spent hsp _ _ _ _ _⟩)
  rw [hCn] at hfin
  exact hfin

/-! ## The invariants after allocations of strings, chunks, and symbols -/

/-- A chain of chunks that starts at a link of an old slot consists of old chunks, which the
arena keeps. -/
theorem chunkList_old {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop} (hlk : ChunkLinks h t)
    (hkeep : ∀ x, Used h t x → kindByte (h[x]!).kind = K_CHUNK → h'[x]! = h[x]!)
    (hkind : ∀ x, Used h t x → (h'[x]!).kind = (h[x]!).kind) :
    ∀ {i : Nat} {w : UInt64} {cs : List Nat}, 1 ≤ i → i < t →
      ((kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) ∧ (h[i]!).b = w ∨
        kindByte (h[i]!).kind = K_CHUNK ∧ (h[i]!).a = w) →
      ChunkList h' t' ok w cs → ChunkList h t ok w cs
  | _, _, [], _, _, _, _ => trivial
  | i, w, c :: cs, h1, h2, hw, ⟨ho, hkb, hok, hrest⟩ => by
    have hli : LinksTo h i c := by
      rcases hw with ⟨hk, e⟩ | ⟨hk, e⟩
      · exact Or.inl ⟨hk, by rw [e, ho.1]⟩
      · exact Or.inr ⟨hk, by rw [e, ho.1]⟩
    have hu : Used h t c := by
      rcases hlk.1 i c h1 h2 ho.lt hli with h0 | hu
      · have := ho.2.1; omega
      · exact hu
    have hkc : kindByte (h[c]!).kind = K_CHUNK := by rw [← hkind c hu]; exact hkb
    have e := hkeep c hu hkc
    rw [e] at hkb hok hrest
    exact ⟨⟨ho.1, ho.2.1, hu.2.1, ho.2.2.2⟩, hkb, hok,
      chunkList_old hlk hkeep hkind ho.2.1 hu.2.1 (Or.inr ⟨hkb, rfl⟩) hrest⟩

/-- The chain of chunks of an old string or vector ends at `NONE` after writes of pairs and frames
and allocations, which keep its header and its chunks. -/
theorem Glob.ends_old {h h' : Array Slot} {t t' : Nat} {syms : UInt64} (hg : Glob h t syms)
    (hk : KeepsOther h t h') (hkind : ∀ i, 1 ≤ i → i < t → (h'[i]!).kind = (h[i]!).kind)
    {i : Nat} (h1 : 1 ≤ i) (hit : i < t)
    (hkb : kindByte (h'[i]!).kind = K_STRING ∨ kindByte (h'[i]!).kind = K_VECTOR) {cs : List Nat}
    (hlen : cs.length = chunkCount h'[i]!) (hcl : ChunkList h' t' (fun _ => True) (h'[i]!).b cs) :
    ChunkEnd h' (h'[i]!).b cs := by
  have hkb' : kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR := by
    rw [← hkind i h1 hit]; exact hkb
  have e : h'[i]! = h[i]! := by
    rcases hkb' with hk' | hk'
    · exact hk.of_kind (K := K_STRING) h1 hit hk' (by decide) (by decide) (by decide)
    · exact hk.of_kind (K := K_VECTOR) h1 hit hk' (by decide) (by decide) (by decide)
  have hkeep : ∀ x, Used h t x → kindByte (h[x]!).kind = K_CHUNK → h'[x]! = h[x]! :=
    fun x hu hkc => hk.of_kind (K := K_CHUNK) hu.1 hu.2.1 hkc (by decide) (by decide) (by decide)
  have hkd : ∀ x, Used h t x → (h'[x]!).kind = (h[x]!).kind := fun x hu => hkind x hu.1 hu.2.1
  rw [e] at hcl hlen ⊢
  have hcl' := chunkList_old hg.links hkeep hkd h1 hit (Or.inl ⟨hkb', rfl⟩) hcl
  have hcs : ∀ c ∈ cs, h'[c]! = h[c]! := fun c hc =>
    hkeep c (ChunkList.used hcl' c hc) (chunkList_kind hcl' c hc)
  exact (ChunkEnd.congr fun c hc => by rw [hcs c hc]).mpr (hg.ends i h1 hit hkb' cs hlen hcl')

/-- The invariants after writes of pairs and frames and allocations of slots that are no symbols
and no vectors, given the links of chunks after them, the ends of the chains of the new strings,
and the new and the changed slots fixed. -/
theorem Glob.ext {h h' : Array Slot} {t t' : Nat} {syms : UInt64} (hg : Glob h t syms)
    (ht : t ≤ t') (hk : KeepsOther h t h')
    (hkind : ∀ i, 1 ≤ i → i < t → (h'[i]!).kind = (h[i]!).kind)
    (hnew : ∀ i, t ≤ i → i < t' → kindByte (h'[i]!).kind ≠ 0 ∧
      ReadKind (kindByte (h'[i]!).kind) ∧ kindByte (h'[i]!).kind ≠ K_SYMBOL ∧
      kindByte (h'[i]!).kind ≠ K_VECTOR)
    (hends : ∀ i, t ≤ i → i < t' → kindByte (h'[i]!).kind = K_STRING → ChunkEndAt h' t' i)
    (hlinks : ChunkLinks h' t')
    (hfix : ∀ i, Used h' t' i → (t ≤ i ∨ h'[i]! ≠ h[i]!) → SlotFixed h' t' i) :
    Glob h' t' syms := by
  have hsym : ∀ i, 1 ≤ i → i < t' → kindByte (h'[i]!).kind = K_SYMBOL → i < t ∧ h'[i]! = h[i]! := by
    intro i h1 h2 hs
    have hit : i < t := by
      by_contra hc
      exact (hnew i (by omega) h2).2.2.1 hs
    refine ⟨hit, hk i (hg.used h1 hit) ?_ ?_⟩ <;> rw [← hkind i h1 hit, hs] <;> decide
  have hsymat : ∀ i x, SymAt h' t' (ref i) i x → SymAt h t (ref i) i x := by
    intro i x hs
    obtain ⟨hit, e⟩ := hsym i hs.1.2.1 hs.1.2.2.1 hs.2.1.kindByte
    have hkb : kindByte (h[i]!).kind = K_SYMBOL := by rw [← e]; exact hs.2.1.kindByte
    obtain ⟨y, hy, -⟩ := hg.symsOk i hs.1.2.1 hit hkb
    have hy' := symAt_tr hk ht hy
    have : x = y := SymObj.unique ⟨i, hs⟩ ⟨i, hy'⟩
    subst this
    exact hy
  refine ⟨fun i j x hi hj => hg.uniq i j x (hsymat i x hi) (hsymat j x hj), ?_, ?_, hlinks, ?_, ?_,
    ?_, fixed_tr hg.fixed ht hkind hfix⟩
  · intro i h1 h2 hkb
    obtain ⟨hit, e⟩ := hsym i h1 h2 hkb
    obtain ⟨y, hy, hk1, hk2, hk3⟩ := hg.symsOk i h1 hit (by rw [← e]; exact hkb)
    exact ⟨y, symAt_tr hk ht hy, by rw [e]; exact hk1, by rw [e]; exact hk2, hk3⟩
  · obtain ⟨is, hl, hnd, hall⟩ := hg.chain
    have hl' : ∀ {w : UInt64} {is : List Nat}, SymList h t w is → SymList h' t' w is := by
      intro w is hl
      induction is generalizing w with
      | nil => exact hl
      | cons i is ih =>
        obtain ⟨ho, hkb, hr⟩ := hl
        have e := hk.of_kind (K := K_SYMBOL) ho.2.1 ho.2.2.1 hkb (by decide) (by decide) (by decide)
        exact ⟨ho.mono ht, by rw [e]; exact hkb, by rw [e]; exact ih hr⟩
    refine ⟨is, hl' hl, hnd, fun i h1 h2 hkb => ?_⟩
    obtain ⟨hit, e⟩ := hsym i h1 h2 hkb
    exact hall i h1 hit (by rw [← e]; exact hkb)
  · intro i h1 h2
    by_cases hit : i < t
    · rw [hkind i h1 hit]; exact hg.kinds i h1 hit
    · exact ⟨(hnew i (by omega) h2).1, (hnew i (by omega) h2).2.1⟩
  · intro i cs h1 h2 hkb hlen hcl j hj1 hj2
    have hit : i < t := by
      by_contra hc
      exact (hnew i (by omega) h2).2.2.2 hkb
    have hkb' : kindByte (h[i]!).kind = K_VECTOR := by rw [← hkind i h1 hit]; exact hkb
    have e : h'[i]! = h[i]! := hk.of_kind (K := K_VECTOR) h1 hit hkb' (by decide) (by decide)
      (by decide)
    have hkeep : ∀ x, Used h t x → kindByte (h[x]!).kind = K_CHUNK → h'[x]! = h[x]! :=
      fun x hu hkc => hk.of_kind (K := K_CHUNK) hu.1 hu.2.1 hkc (by decide) (by decide) (by decide)
    have hkd : ∀ x, Used h t x → (h'[x]!).kind = (h[x]!).kind := fun x hu => hkind x hu.1 hu.2.1
    rw [e] at hcl hlen hj1
    have hcl' := chunkList_old hg.links hkeep hkd h1 hit (Or.inl ⟨Or.inr hkb', rfl⟩) hcl
    have hcs : ∀ c ∈ cs, h'[c]! = h[c]! := fun c hc =>
      hkeep c (ChunkList.used hcl' c hc) (chunkList_kind hcl' c hc)
    rw [payload_congr hcs hj2]
    exact hg.pad i cs h1 hit hkb' hlen hcl' j hj1 hj2
  · intro i h1 h2 hkb cs hlen hcl
    by_cases hit : i < t
    · exact Glob.ends_old hg hk hkind h1 hit hkb hlen hcl
    · rcases hkb with hkb | hkb
      · exact hends i (by omega) h2 hkb cs hlen hcl
      · exact absurd hkb (hnew i (by omega) h2).2.2.2

theorem valueOf_initWord (y : Sym) : StrSym.valueOf ((codeOfName y).getD 0) = initWord y := by
  unfold StrSym.valueOf initWord
  cases codeOfName y with
  | none => simp
  | some c => simp

theorem kindByte_symK (y : Sym) : kindByte (mkKind K_SYMBOL (kwCode y) 0) = K_SYMBOL :=
  kindByte_symbol _ (kwCode_lt y)

/-- A fresh symbol at the bound `t`, whose spelling no symbol has, with its keyword code, its
initial top-level value, and the chain of symbols `syms` after it. -/
theorem glob_sym {h : Array Slot} {t : Nat} {syms : UInt64} (hg : Glob h t syms) {y : Sym}
    (hno : ∀ i, ¬ SymAt h t (ref i) i y) (hsz : t < h.size) (h24 : t < 2 ^ 24) (ht1 : 1 ≤ t)
    {sp : UInt64} {jx : Nat} {cs : List Nat} (hstr : StrShape h t false sp jx y.length cs)
    (hb : StrBytes h cs y) (hascii : ∀ b ∈ y, b < 128) :
    Glob (h.set! t ⟨mkKind K_SYMBOL (kwCode y) 0, sp, initWord y, syms, 0⟩) (t + 1) (ref t) ∧
      SymAt (h.set! t ⟨mkKind K_SYMBOL (kwCode y) 0, sp, initWord y, syms, 0⟩) (t + 1) (ref t) t y := by
  set S : Slot := ⟨mkKind K_SYMBOL (kwCode y) 0, sp, initWord y, syms, 0⟩ with hS
  have ev := Evo.alloc h t S
  have hko := ev.keepsOther
  have hget : ∀ x, (h.set! t S)[x]! = if x = t then S else h[x]! := fun x => set_get hsz S x
  have hnew : SymAt (h.set! t S) (t + 1) (ref t) t y := by
    obtain ⟨hs', -, hcs⟩ := strShape_tr hko (by omega : t ≤ t + 1) hstr
    refine ⟨⟨rfl, ht1, by omega, h24⟩, by rw [hget, ite_eq_left rfl]; exact Or.inl rfl, jx, cs,
      by rw [hget, ite_eq_left rfl]; exact hs', strBytes_tr hb hcs⟩
  have hold : ∀ i, i ≠ t → (h.set! t S)[i]! = h[i]! := fun i hi => by rw [hget, ite_eq_right hi]
  have hsymat : ∀ i x, i ≠ t → SymAt (h.set! t S) (t + 1) (ref i) i x → SymAt h t (ref i) i x := by
    intro i x hit hs
    have e := hold i hit
    have hit' : i < t := by have := hs.1.2.2.1; omega
    have hkb : kindByte (h[i]!).kind = K_SYMBOL := by rw [← e]; exact hs.2.1.kindByte
    obtain ⟨z, hz, -⟩ := hg.symsOk i hs.1.2.1 hit' hkb
    have hz' := symAt_tr hko (by omega : t ≤ t + 1) hz
    have : x = z := SymObj.unique ⟨i, hs⟩ ⟨i, hz'⟩
    subst this
    exact hz
  refine ⟨⟨fun i j x hi hj => ?_, fun i h1 h2 hkb => ?_, ?_, ?_, fun i h1 h2 => ?_,
    fun i cs' h1 h2 hkb hlen hcl k hk1 hk2 => ?_, fun i h1 h2 hkb cs' hlen hcl => ?_, ?_⟩, hnew⟩
  · by_cases hit : i = t <;> by_cases hjt : j = t
    · rw [hit, hjt]
    · subst hit
      have : x = y := SymObj.unique ⟨i, hi⟩ ⟨i, hnew⟩
      subst this
      exact absurd (hsymat j x hjt hj) (hno j)
    · subst hjt
      have : x = y := SymObj.unique ⟨j, hj⟩ ⟨j, hnew⟩
      subst this
      exact absurd (hsymat i x hit hi) (hno i)
    · exact hg.uniq i j x (hsymat i x hit hi) (hsymat j x hjt hj)
  · by_cases hit : i = t
    · subst hit
      exact ⟨y, hnew, by rw [hget, ite_eq_left rfl], by rw [hget, ite_eq_left rfl], hascii⟩
    · have e := hold i hit
      have hit' : i < t := by omega
      obtain ⟨z, hz, hk1, hk2, hk3⟩ := hg.symsOk i h1 hit' (by rw [← e]; exact hkb)
      exact ⟨z, symAt_tr hko (by omega) hz, by rw [e]; exact hk1, by rw [e]; exact hk2, hk3⟩
  · obtain ⟨is, hl, hnd, hall⟩ := hg.chain
    have hl' : ∀ {w : UInt64} {is : List Nat}, SymList h t w is → SymList (h.set! t S) (t + 1) w is := by
      intro w is hl
      induction is generalizing w with
      | nil => exact hl
      | cons i is ih =>
        obtain ⟨ho, hkb, hr⟩ := hl
        have e := hold i (by have := ho.2.2.1; omega)
        exact ⟨ho.mono (by omega), by rw [e]; exact hkb, by rw [e]; exact ih hr⟩
    have hlt : ∀ i ∈ is, i < t := fun i hi => (StrSym.SymList.mem hl i hi).1.2.2.1
    refine ⟨t :: is, ⟨⟨rfl, ht1, by omega, h24⟩, by rw [hget, ite_eq_left rfl]; exact kindByte_symK y,
      by rw [hget, ite_eq_left rfl]; exact hl' hl⟩,
      List.nodup_cons.mpr ⟨fun hm => by have := hlt t hm; omega, hnd⟩, fun i h1 h2 hkb => ?_⟩
    by_cases hit : i = t
    · rw [hit]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hall i h1 (by omega) (by rw [← hold i hit]; exact hkb))
  · have hlk : ∀ i c, 1 ≤ i → i < t + 1 → LinksTo (h.set! t S) i c → i < t ∧ LinksTo h i c := by
      intro i c h1 h2 hl
      by_cases hit : i = t
      · subst hit
        exfalso
        rcases hl with ⟨hk | hk, _⟩ | ⟨hk, _⟩ <;> rw [hget, ite_eq_left rfl, kindByte_symK] at hk <;>
          cases hk
      · exact ⟨by omega, (LinksTo.congr (hold i hit)).mp hl⟩
    refine ⟨fun i c h1 h2 hc hl => ?_, fun i j c h1 h1' h2 h2' hc1 hc2 hl hl' => ?_⟩
    · obtain ⟨hit, hl⟩ := hlk i c h1 h2 hl
      rcases hg.links.1 i c h1 hit hc hl with h0 | hu
      · exact Or.inl h0
      · refine Or.inr ⟨hu.1, by have := hu.2.1; omega, ?_⟩
        rw [hold c (by have := hu.2.1; omega)]; exact hu.2.2
    · obtain ⟨hit, hl⟩ := hlk i c h1 h2 hl
      obtain ⟨hjt, hl'⟩ := hlk j c h1' h2' hl'
      exact hg.links.2 i j c h1 h1' hit hjt hc1 hc2 hl hl'
  · by_cases hit : i = t
    · subst hit; rw [hget, ite_eq_left rfl, kindByte_symK]; exact ⟨by decide, by unfold ReadKind; decide⟩
    · rw [hold i hit]; exact hg.kinds i h1 (by omega)
  · have hit : i ≠ t := by
      rintro rfl; rw [hget, ite_eq_left rfl, kindByte_symK] at hkb; cases hkb
    have e := hold i hit
    have hit' : i < t := by omega
    rw [e] at hkb hlen hcl hk1
    have hkeep : ∀ x, Used h t x → kindByte (h[x]!).kind = K_CHUNK → (h.set! t S)[x]! = h[x]! :=
      fun x hu _ => hold x (by have := hu.2.1; omega)
    have hkd : ∀ x, Used h t x → ((h.set! t S)[x]!).kind = (h[x]!).kind := fun x hu => by
      rw [hold x (by have := hu.2.1; omega)]
    have hcl' := chunkList_old hg.links hkeep hkd h1 hit' (Or.inl ⟨Or.inr hkb, rfl⟩) hcl
    have hcs : ∀ c ∈ cs', (h.set! t S)[c]! = h[c]! := fun c hc =>
      hold c (by have := (ChunkList.used hcl' c hc).2.1; omega)
    rw [payload_congr hcs hk2]
    exact hg.pad i cs' h1 hit' hkb hlen hcl' k hk1 hk2
  · have hit : i ≠ t := by
      rintro rfl; rw [hget, ite_eq_left rfl, kindByte_symK] at hkb; exact absurd hkb (by decide)
    exact Glob.ends_old hg hko (fun x _ hx => by rw [hold x (by omega)]) h1 (by omega) hkb hlen hcl
  · have hjt : jx < t := hstr.1.2.2.1
    have hkj : kindByte ((h.set! t S)[jx]!).kind ≠ 0 := by
      rw [hold jx (by omega), hstr.2.1, kindByte_flagged _ _ (by decide)]; decide
    have hsp : Anchored (h.set! t S) (t + 1) sp := by
      rw [hstr.1.1]; exact anchored_ref hstr.1.lt ⟨hstr.1.2.1, by omega, hkj⟩
    refine fixed_tr hg.fixed (by omega) (fun x _ hx => by rw [hold x (by omega)])
      fun x hu hc => ?_
    have hxt : x = t := by
      rcases hc with hc | hc
      · have := hu.2.1; omega
      · by_contra hne; exact hc (hold x hne)
    rw [hxt]
    exact slotFixed_sym (by rw [hget, ite_eq_left rfl]) (kindByte_symK y) hsp

/-! ## The spelling of a new symbol -/

/-- The word `j` of the chunks of a spelling `y` of `W` words: the packed bytes, and 0 past them. -/
def spWord (y : Sym) (W j : Nat) : UInt64 := if j < W then packWord y j else 0

theorem chunks_eq (L : Nat) : ((L + 7) / 8 + 2) / 3 = (L + 23) / 24 := by omega

/-- The chunk at slot `t + q` of a new spelling of `C` chunks. -/
def spChunk (y : Sym) (t C q : Nat) : Slot :=
  ⟨mkKind K_CHUNK CH_BYTES 0, if q = 0 then NONE else ref (t + q - 1),
    spWord y ((y.length + 7) / 8) (3 * (C - 1 - q)),
    spWord y ((y.length + 7) / 8) (3 * (C - 1 - q) + 1),
    spWord y ((y.length + 7) / 8) (3 * (C - 1 - q) + 2)⟩

/-- `spellingString`: the chunks of the spelling `y` at `top` and above, from the last, and the
string's header after them, or out of space. -/
theorem spellingString_spec {m0 m : Machine} (hm : Inv m) (hf : m.free = NONE)
    (hl : m.status = 0) (hr : ReadRegs m0 m) {names : Array UInt64} {src : LeanExe.Bytes}
    {entry p e : UInt64} {y : Sym} (hy : y.length < 2 ^ 32) (hw : CandWords names src entry p e y) :
    (m.top.toNat + (y.length + 23) / 24 + 1 ≤ m.cap.toNat ∧
      Inv (spellingString names src m entry p e (UInt64.ofNat y.length)) ∧
      (spellingString names src m entry p e (UInt64.ofNat y.length)).status = 0 ∧
      (spellingString names src m entry p e (UInt64.ofNat y.length)).free = NONE ∧
      (spellingString names src m entry p e (UInt64.ofNat y.length)).top.toNat =
        m.top.toNat + (y.length + 23) / 24 + 1 ∧
      PRegs m (spellingString names src m entry p e (UInt64.ofNat y.length)) ∧
      (spellingString names src m entry p e (UInt64.ofNat y.length)).val =
        ref (m.top.toNat + (y.length + 23) / 24) ∧
      (∀ x, x < m.top.toNat →
        (spellingString names src m entry p e (UInt64.ofNat y.length)).heap[x]! = m.heap[x]!) ∧
      (∀ q, q < (y.length + 23) / 24 →
        (spellingString names src m entry p e (UInt64.ofNat y.length)).heap[m.top.toNat + q]! =
          spChunk y m.top.toNat ((y.length + 23) / 24) q) ∧
      (spellingString names src m entry p e (UInt64.ofNat y.length)).heap[m.top.toNat +
          (y.length + 23) / 24]! =
        ⟨mkKind K_STRING 0 0, UInt64.ofNat y.length,
          if (y.length + 23) / 24 = 0 then NONE else ref (m.top.toNat + (y.length + 23) / 24 - 1),
          0, 0⟩) ∨
    (m.cap.toNat < m.top.toNat + (y.length + 23) / 24 + 1 ∧
      Spent m0 (spellingString names src m entry p e (UInt64.ofNat y.length)) ∧
      KeepK m (spellingString names src m entry p e (UInt64.ofNat y.length))) := by
  set L := y.length with hL
  set W := (L + 7) / 8 with hW
  set C := (L + 23) / 24 with hC
  have hCW : (W + 2) / 3 = C := by rw [hW, hC]; exact chunks_eq L
  have hw8 : (UInt64.ofNat L + 7) / 8 = UInt64.ofNat W := ofNat_words hy
  have hc3 : (UInt64.ofNat W + 2) / 3 = UInt64.ofNat C := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_add, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
    show (W + 2) % 2 ^ 64 / 3 = C
    omega
  unfold spellingString
  simp only [hw8, hc3]
  have hK : mkKind K_CHUNK CH_BYTES 0 &&& MARKED = 0 := mkKind_and_marked (by decide) (by decide)
  have hloop := chunkLoop_spec hm hf hl hr hK
    (fun i _ => candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i)))
    (fun i _ => if 3 * (UInt64.ofNat C - 1 - i) + 1 < UInt64.ofNat W then
      candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i) + 1) else 0)
    (fun i _ => if 3 * (UInt64.ofNat C - 1 - i) + 2 < UInt64.ofNat W then
      candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i) + 2) else 0)
    C (by omega) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
  beta_reduce at hloop
  generalize LeanExe.loop (UInt64.ofNat C) (m, NONE) _ = st at hloop ⊢
  have hCW' : C ≤ W := by omega
  have h3C : 3 * C ≤ W + 2 := by omega
  have hidx : ∀ q, q < C → ∀ k, k < 3 →
      3 * (UInt64.ofNat C - 1 - UInt64.ofNat q) + UInt64.ofNat k =
        UInt64.ofNat (3 * (C - 1 - q) + k) := by
    intro q hq k hk
    apply UInt64.toNat_inj.mp
    have h1 : (1 : UInt64) ≤ UInt64.ofNat C := by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat' (by omega)]; show 1 ≤ C; omega
    have h2 : UInt64.ofNat q ≤ UInt64.ofNat C - 1 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, toNat_ofNat' (by omega),
        toNat_ofNat' (by omega)]; show q ≤ C - 1; omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ h2,
      UInt64.toNat_sub_of_le _ _ h1, toNat_ofNat' (by omega), toNat_ofNat' (by omega),
      toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
    show (3 * (C - 1 - q) % 2 ^ 64 + k) % 2 ^ 64 = _
    omega
  have hword : ∀ q, q < C → ∀ k, k < 3 → 0 < k →
      (if 3 * (UInt64.ofNat C - 1 - UInt64.ofNat q) + UInt64.ofNat k < UInt64.ofNat W then
        candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - UInt64.ofNat q) +
          UInt64.ofNat k) else 0) = spWord y W (3 * (C - 1 - q) + k) := by
    intro q hq k hk hk0
    rw [hidx q hq k hk]
    unfold spWord
    by_cases hlt : 3 * (C - 1 - q) + k < W
    · rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega),
        toNat_ofNat' (by omega)]; exact hlt), ite_eq_left hlt, hw _ hlt]
    · rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega),
        toNat_ofNat' (by omega)]; exact hlt), ite_eq_right hlt]
  have hword0 : ∀ q, q < C → candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 -
      UInt64.ofNat q)) = spWord y W (3 * (C - 1 - q)) := by
    intro q hq
    have := hidx q hq 0 (by omega)
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at this
    rw [this, Nat.add_zero]
    unfold spWord
    rw [ite_eq_left (by omega), hw _ (by omega)]
  have hchunk : ∀ q, q < C → chunkS (mkKind K_CHUNK CH_BYTES 0)
      (fun i _ => candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i)))
      (fun i _ => if 3 * (UInt64.ofNat C - 1 - i) + 1 < UInt64.ofNat W then
        candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i) + 1) else 0)
      (fun i _ => if 3 * (UInt64.ofNat C - 1 - i) + 2 < UInt64.ofNat W then
        candidateWord names src entry p e (3 * (UInt64.ofNat C - 1 - i) + 2) else 0)
      m.heap m.top.toNat q = spChunk y m.top.toNat C q := by
    intro q hq
    unfold chunkS spChunk
    have e1 := hword q hq 1 (by omega) (by omega)
    have e2 := hword q hq 2 (by omega) (by omega)
    rw [show (UInt64.ofNat 1 : UInt64) = 1 from rfl] at e1
    rw [show (UInt64.ofNat 2 : UInt64) = 2 from rfl] at e2
    simp only [e1, e2, hword0 q hq]
    rfl
  rcases hloop with ⟨hle, hinv1, hst1, hfr1, htop1, hpr1, hbelow1, hq1, h21⟩ | ⟨hlt, hsp, hkk⟩
  · by_cases hc : st.1.top < st.1.cap
    · have hcap1 : st.1.cap = m.cap := by rw [hpr1]
      have hct : st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcap1, htop1] at hct
      have hsz : st.1.top.toNat < st.1.heap.size := by rw [hinv1.size]; exact hc
      left
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, fun q hq => ?_, ?_⟩
      · rw [alloc_eq hinv1 hfr1 hc]
        exact inv_alloc hinv1 hfr1 hc (mkKind_and_marked (by decide) (by decide)) _ _ _ _
      · rw [alloc_eq hinv1 hfr1 hc]; exact hst1
      · rw [alloc_eq hinv1 hfr1 hc]; exact hfr1
      · rw [alloc_eq hinv1 hfr1 hc]; show (st.1.top + 1).toNat = _
        rw [top_succ_toNat hinv1 hc, htop1]
      · rw [alloc_eq hinv1 hfr1 hc]; unfold PRegs at hpr1 ⊢; rw [hpr1]
      · rw [alloc_eq hinv1 hfr1 hc]; show ref st.1.top.toNat = _; rw [htop1]
      · rw [alloc_eq hinv1 hfr1 hc]; show (st.1.heap.set! st.1.top.toNat _)[x]! = _
        rw [set_get hsz, ite_eq_right (by omega), hbelow1 x hx]
      · rw [alloc_eq hinv1 hfr1 hc]; show (st.1.heap.set! st.1.top.toNat _)[m.top.toNat + q]! = _
        rw [set_get hsz, ite_eq_right (by omega), hq1 q hq, hchunk q hq]
      · rw [alloc_eq hinv1 hfr1 hc]
        show (st.1.heap.set! st.1.top.toNat _)[m.top.toNat + C]! = _
        rw [set_get hsz, ite_eq_left (by omega), h21]
    · right
      have hcap1 : st.1.cap = m.cap := by rw [hpr1]
      have hct : ¬ st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcap1, htop1] at hct
      exact ⟨by omega, Spent.of_alloc hinv1 (regs_trans hr hpr1.dregs.readRegs) hfr1 hc hst1 _ _ _ _ _,
        KeepK.alloc_full ⟨by rw [hpr1], fun x hx => by rw [hbelow1 x hx]⟩ hfr1 hc hst1 _ _ _ _ _⟩
  · exact Or.inr ⟨by omega, hsp.alloc _ _ _ _ _, hkk.alloc_spent hsp _ _ _ _ _⟩

/-- The chunks of a new string at the slots `t + C - 1` down to `t`, in the order of the chain. -/
def spCs (t : Nat) : Nat → List Nat
  | 0 => []
  | C + 1 => (t + C) :: spCs t C

/-- Chunks from `t`, each linked to the one below it and the one at `t` to `NONE`, form a chain
from the last that ends at `NONE`. -/
theorem spCs_end {H : Array Slot} {t C : Nat}
    (ha : ∀ q, q < C → (H[t + q]!).a = if q = 0 then NONE else ref (t + q - 1)) :
    ∀ C', C' ≤ C → ChunkEnd H (if C' = 0 then NONE else ref (t + C' - 1)) (spCs t C')
  | 0, _ => if_pos rfl
  | C' + 1, hC' => by
    show ChunkEnd H (H[t + C']!).a (spCs t C')
    rw [ha C' (by omega)]
    exact spCs_end ha C' (by omega)

theorem spCs_length (t C : Nat) : (spCs t C).length = C := by
  induction C with
  | zero => rfl
  | succ C ih => simp [spCs, ih]

theorem spCs_get (t : Nat) : ∀ (C k : Nat), k < C → (spCs t C)[k]! = t + (C - 1 - k)
  | 0, k, hk => absurd hk (by omega)
  | C + 1, 0, _ => by simp [spCs]
  | C + 1, k + 1, hk => by
    rw [spCs, List.getElem!_cons_succ, spCs_get t C k (by omega)]; omega

theorem spCs_mem {t C x : Nat} (hx : x ∈ spCs t C) : t ≤ x ∧ x < t + C := by
  induction C with
  | zero => simp [spCs] at hx
  | succ C ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem packWord_past {y : Sym} {j : Nat} (hj : y.length ≤ 8 * j) : packWord y j = 0 := by
  unfold packWord; rw [List.drop_eq_nil_of_le hj]; rfl

/-- The chunks and the header of a new spelling represent the string of its bytes. -/
theorem spelling_rep {H : Array Slot} {t C T : Nat} {y : Sym} (hC : C = (y.length + 23) / 24)
    (hy : y.length < 2 ^ 32) (htT : t + C < T) (h24 : t + C < 2 ^ 24) (ht1 : 1 ≤ t)
    (hq : ∀ q, q < C → H[t + q]! = spChunk y t C q)
    (hh : H[t + C]! = ⟨mkKind K_STRING 0 0, UInt64.ofNat y.length,
      if C = 0 then NONE else ref (t + C - 1), 0, 0⟩) :
    StrShape H T false (ref (t + C)) (t + C) y.length (spCs t C) ∧ StrBytes H (spCs t C) y := by
  have hcl : ∀ C', C' ≤ C → ChunkList H T (chunkOk CH_BYTES false)
      (if C' = 0 then NONE else ref (t + C' - 1)) (spCs t C') := by
    intro C' hC'
    induction C' with
    | zero => trivial
    | succ C' ih =>
      rw [ite_eq_right (by omega), show t + (C' + 1) - 1 = t + C' by omega]
      have e := hq C' (by omega)
      have hkb : kindByte (H[t + C']!).kind = K_CHUNK := by
        rw [e]; exact kindByte_mkKind (by decide) (by decide)
      have hok : chunkOk CH_BYTES false (H[t + C']!).kind := by rw [e]; rfl
      refine ⟨⟨rfl, by omega, by omega, by omega⟩, hkb, hok, ?_⟩
      rw [e]
      exact ih (by omega)
  refine ⟨⟨⟨rfl, by omega, by omega, h24⟩, by rw [hh]; rfl, by rw [hh], hy,
    by rw [spCs_length]; exact hC, by rw [hh]; exact hcl C le_rfl⟩, fun j hj => ?_⟩
  rw [spCs_length] at hj
  unfold payload
  rw [spCs_get t C (j / 3) (by omega), hq _ (by omega)]
  unfold spChunk
  have hk : 3 * (C - 1 - (C - 1 - j / 3)) + j % 3 = j := by omega
  have hsp : ∀ k, k < 3 → 3 * (C - 1 - (C - 1 - j / 3)) + k = j → spWord y ((y.length + 7) / 8)
      (3 * (C - 1 - (C - 1 - j / 3)) + k) = packWord y j := by
    intro k _ hk'
    rw [hk']
    unfold spWord
    by_cases hjw : j < (y.length + 7) / 8
    · rw [ite_eq_left hjw]
    · rw [ite_eq_right hjw, packWord_past (by omega)]
  have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h3 with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by show j % 3 + 1 = 1; omega)]
    show spWord y _ (3 * (C - 1 - (C - 1 - j / 3))) = _
    have := hsp 0 (by omega) (by omega)
    rwa [Nat.add_zero] at this
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by show j % 3 + 1 = 2; omega)]
    exact hsp 1 (by omega) (by omega)
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by show j % 3 + 1 = 3; omega)]
    exact hsp 2 (by omega) (by omega)

/-! ## `intern` -/

/-- The code that `intern` takes from the table for a new symbol. -/
def internCode (names : Array UInt64) (src : LeanExe.Bytes) (entry p e len : UInt64) : UInt64 :=
  let n := names.size.toUInt64 / 6
  let t := if entry != 0 then entry - 1 else tableEntry names src entry p e len
  if t < n then names[(t * 6).toNat]! else 0

theorem intern_eq (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine)
    (entry p e len : UInt64) :
    intern names src m entry p e len =
      if symWalkI names src m entry p e len != NONE then
        { m with val := symWalkI names src m entry p e len }
      else
        { (allocSlot (spellingString names src m entry p e len)
            (mkKind K_SYMBOL (StrSym.kwOf (internCode names src entry p e len)) 0)
            (spellingString names src m entry p e len).val
            (StrSym.valueOf (internCode names src entry p e len))
            (spellingString names src m entry p e len).syms 0) with
          syms := (allocSlot (spellingString names src m entry p e len)
            (mkKind K_SYMBOL (StrSym.kwOf (internCode names src entry p e len)) 0)
            (spellingString names src m entry p e len).val
            (StrSym.valueOf (internCode names src entry p e len))
            (spellingString names src m entry p e len).syms 0).val } := rfl

/-- The registers that `intern` writes when it makes a new symbol. -/
def SRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val, syms := m'.syms }

theorem SRegs.dregsLike {m m' : Machine} (h : SRegs m m') : ReadRegs m m' := by
  unfold SRegs at h; unfold ReadRegs; rw [h]

/-- `intern` of the candidate `y`: the existing symbol of `y`, a new symbol of `y` at
`top + C + 1` after its spelling's `C` chunks and header, or out of space. -/
theorem intern_spec {m0 m : Machine} (hm : Inv m) (hf : m.free = NONE) (hl : m.status = 0)
    (hr : ReadRegs m0 m) (hg : Glob m.heap m.top.toNat m.syms) {names : Array UInt64}
    {src : LeanExe.Bytes} {entry p e : UInt64} {y : Sym} (hy : y.length < 2 ^ 32)
    (hw : CandWords names src entry p e y)
    (hcode : internCode names src entry p e (UInt64.ofNat y.length) = (codeOfName y).getD 0)
    (hascii : ∀ b ∈ y, b < 128) :
    (∃ i, intern names src m entry p e (UInt64.ofNat y.length) = { m with val := ref i } ∧
        SymAt m.heap m.top.toNat (ref i) i y) ∨
    (m.top.toNat + (y.length + 23) / 24 + 2 ≤ m.cap.toNat ∧
      Inv (intern names src m entry p e (UInt64.ofNat y.length)) ∧
      (intern names src m entry p e (UInt64.ofNat y.length)).status = 0 ∧
      (intern names src m entry p e (UInt64.ofNat y.length)).free = NONE ∧
      (intern names src m entry p e (UInt64.ofNat y.length)).top.toNat =
        m.top.toNat + (y.length + 23) / 24 + 2 ∧
      SRegs m (intern names src m entry p e (UInt64.ofNat y.length)) ∧
      (intern names src m entry p e (UInt64.ofNat y.length)).val =
        ref (m.top.toNat + (y.length + 23) / 24 + 1) ∧
      Evo m.heap m.top.toNat (intern names src m entry p e (UInt64.ofNat y.length)).heap
        (m.top.toNat + (y.length + 23) / 24 + 2) [] ∧
      SymAt (intern names src m entry p e (UInt64.ofNat y.length)).heap
        (m.top.toNat + (y.length + 23) / 24 + 2) (ref (m.top.toNat + (y.length + 23) / 24 + 1))
        (m.top.toNat + (y.length + 23) / 24 + 1) y ∧
      Glob (intern names src m entry p e (UInt64.ofNat y.length)).heap
        (m.top.toNat + (y.length + 23) / 24 + 2)
        (intern names src m entry p e (UInt64.ofNat y.length)).syms) ∨
    (m.cap.toNat < m.top.toNat + (y.length + 23) / 24 + 2 ∧
      Spent m0 (intern names src m entry p e (UInt64.ofNat y.length)) ∧
      KeepK m (intern names src m entry p e (UInt64.ofNat y.length))) := by
  rw [intern_eq]
  rcases walk_spec hm hg hy hw with ⟨i, hwi, hsi⟩ | ⟨hwn, hno⟩
  · left
    have hi : i < 2 ^ 61 := hsi.1.lt
    rw [hwi, ite_eq_left (by simp [ref_ne_none hsi.1.2.1 hi])]
    exact ⟨i, rfl, hsi⟩
  right
  rw [hwn, ite_eq_right (by simp), hcode, StrSym.kwOf_eq, valueOf_initWord]
  set t := m.top.toNat with ht
  set C := (y.length + 23) / 24 with hC
  have hcap := hm.cap_le
  have hss := spellingString_spec hm hf hl hr (names := names) (src := src) (entry := entry)
    (p := p) (e := e) hy hw
  rcases hss with ⟨hle, hinv1, hst1, hfr1, htop1, hpr1, hval1, hbelow1, hq1, hh1⟩ | ⟨hlt, hsp, hkk⟩
  · generalize spellingString names src m entry p e (UInt64.ofNat y.length) = M1 at hinv1 hst1 hfr1 htop1 hpr1 hval1 hbelow1 hq1 hh1 ⊢
    have hcap1 : M1.cap = m.cap := by rw [hpr1]
    have hsy1 : M1.syms = m.syms := by rw [hpr1]
    rw [hval1, hsy1]
    by_cases hc : M1.top < M1.cap
    · rw [alloc_eq hinv1 hfr1 hc]
      have hct : M1.top.toNat < M1.cap.toNat := hc
      rw [hcap1, htop1] at hct
      have hsz : M1.top.toNat < M1.heap.size := by rw [hinv1.size]; exact hc
      have htt1 : (M1.top + 1).toNat = t + C + 2 := by rw [top_succ_toNat hinv1 hc, htop1]
      -- the spelling's string and chunks
      have hq1' : ∀ q, q < C → M1.heap[t + q]! = spChunk y t C q := hq1
      have hh1' : M1.heap[t + C]! = ⟨mkKind K_STRING 0 0, UInt64.ofNat y.length,
          if C = 0 then NONE else ref (t + C - 1), 0, 0⟩ := hh1
      have hrep := spelling_rep (H := M1.heap) (T := t + C + 1) (y := y) hC hy (by omega) (by omega)
        hm.top_pos hq1' hh1'
      have hkeep1 : ∀ x, x < t → M1.heap[x]! = m.heap[x]! := hbelow1
      have ev1 : Evo m.heap t M1.heap (t + C + 1) [] :=
        ⟨by omega, fun x hx _ => hkeep1 x hx, fun x hx => by rw [hkeep1 x hx],
          fun x hx => absurd hx List.not_mem_nil⟩
      have hnewk : ∀ x, t ≤ x → x < t + C + 1 → kindByte (M1.heap[x]!).kind = K_CHUNK ∨
          kindByte (M1.heap[x]!).kind = K_STRING := by
        intro x h1 h2
        by_cases hxC : x = t + C
        · rw [hxC, hh1']; exact Or.inr (kindByte_mkKind (by decide) (by decide))
        · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
          rw [hq1' q (by omega)]; exact Or.inl (kindByte_mkKind (by decide) (by decide))
      have hlinks1 : ChunkLinks M1.heap (t + C + 1) := by
        refine ChunkLinks.vector (C := C) (F := fun q => t + q) hg.links (by omega)
          (fun q q' _ _ e => by simpa using e) (fun q hq => ⟨by have := hm.top_pos; omega,
          by omega, by omega⟩) (fun x hx hne => ⟨?_, ?_⟩) (fun x c h1 h2 hc hli q hq => ?_)
          (fun q hq => ⟨?_, ?_⟩) ⟨?_, ?_⟩
        · by_contra hxt
          exact hne (x - t) (by omega) (by omega)
        · have : x < t := by
            by_contra hxt
            exact hne (x - t) (by omega) (by omega)
          exact hkeep1 x this
        · intro e
          rcases hg.links.1 x c h1 h2 hc hli with h0 | hu
          · omega
          · have := hu.2.1; omega
        · show kindByte (M1.heap[t + q]!).kind = K_CHUNK
          rw [hq1' q hq]; exact kindByte_mkKind (by decide) (by decide)
        · show (M1.heap[t + q]!).a = if q = 0 then NONE else ref (t + (q - 1))
          rw [hq1' q hq]
          by_cases h0 : q = 0
          · simp [spChunk, h0]
          · simp only [spChunk, h0, ite_false]; congr 1; omega
        · show kindByte (M1.heap[t + C]!).kind = K_STRING ∨ _
          rw [hh1']; exact Or.inl (kindByte_mkKind (by decide) (by decide))
        · show (M1.heap[t + C]!).b = if C = 0 then NONE else ref (t + (C - 1))
          rw [hh1']
          by_cases h0 : C = 0
          · simp [h0]
          · simp only [h0, ite_false]; congr 1; omega
      have husedN : ∀ x, t ≤ x → x < t + C + 1 → Used M1.heap (t + C + 1) x := fun x h1 h2 =>
        ⟨by have := hm.top_pos; omega, h2, by rcases hnewk x h1 h2 with e | e <;> rw [e] <;> decide⟩
      have hglob1 : Glob M1.heap (t + C + 1) m.syms := by
        refine hg.ext (by omega) ev1.keepsOther (fun x _ hx => ev1.kind x hx) (fun x h1 h2 => ?_)
          (fun x h1 h2 hk => ?_) hlinks1 (fun x hu hc => ?_)
        · rcases hnewk x h1 h2 with e | e <;> rw [e] <;>
            exact ⟨by decide, by unfold ReadKind; decide, by decide, by decide⟩
        · by_cases hxC : x = t + C
          · rw [hxC]
            refine hrep.1.chunkEndAt ?_
            rw [hh1']
            exact spCs_end (fun q hq => by rw [hq1' q hq]; rfl) C le_rfl
          · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            have hc : kindByte (M1.heap[t + q]!).kind = K_CHUNK := by
              rw [hq1' q (by omega)]; exact kindByte_mkKind (by decide) (by decide)
            rw [hc] at hk; exact absurd hk (by decide)
        · have hxt : t ≤ x := by
            rcases ev1.changed hc with hc | hc
            · exact hc
            · exact absurd hc List.not_mem_nil
          have hx2 := hu.2.1
          by_cases hxC : x = t + C
          · rw [hxC]
            exact slotFixed_head hh1' (Or.inl rfl)
              (anchored_link (C = 0) (by omega) fun _ => husedN _ (by omega) (by omega))
          · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            exact slotFixed_bytes (hq1' q (by omega)) rfl
              (anchored_link (q = 0) (by omega) fun _ => husedN _ (by omega) (by omega))
      have hnoM1 : ∀ i, ¬ SymAt M1.heap (t + C + 1) (ref i) i y := by
        intro i hs
        have hkb : kindByte (M1.heap[i]!).kind = K_SYMBOL := hs.2.1.kindByte
        have hit : i < t := by
          by_contra hit
          rcases hnewk i (by omega) hs.1.2.2.1 with e | e <;> rw [e] at hkb <;> cases hkb
        have hkb' : kindByte (m.heap[i]!).kind = K_SYMBOL := by rw [← hkeep1 i hit]; exact hkb
        obtain ⟨z, hz, -⟩ := hg.symsOk i hs.1.2.1 hit hkb'
        have hz' := symAt_tr (t' := t + C + 1) ev1.keepsOther (by omega) hz
        have : y = z := SymObj.unique ⟨i, hs⟩ ⟨i, hz'⟩
        subst this
        exact hno i hz
      rw [htop1] at hsz
      obtain ⟨hglob2, hsym2⟩ := glob_sym hglob1 hnoM1 hsz (by omega) (by omega) hrep.1 hrep.2 hascii
      refine Or.inl ⟨by omega, ?_, hst1, hfr1, htt1, ?_, by show ref M1.top.toNat = _; rw [htop1],
        ?_, ?_, ?_⟩
      · exact (inv_alloc hinv1 hfr1 hc (mkKind_and_marked (by decide) (kwCode_lt y)) _ _ _ _).of_eq
          rfl rfl rfl rfl rfl rfl
      · unfold PRegs at hpr1; unfold SRegs; rw [hpr1]
      · show Evo m.heap t (M1.heap.set! M1.top.toNat _) (t + C + 2) []
        rw [htop1]
        refine ⟨by omega, fun x hx _ => ?_, fun x hx => ?_, fun x hx => absurd hx List.not_mem_nil⟩
        · rw [set_get hsz, ite_eq_right (by omega), hkeep1 x hx]
        · rw [set_get hsz, ite_eq_right (by omega), hkeep1 x hx]
      · show SymAt (M1.heap.set! M1.top.toNat _) _ _ _ y
        rw [htop1]; exact hsym2
      · show Glob (M1.heap.set! M1.top.toNat _) _ (ref M1.top.toNat)
        rw [htop1]; exact hglob2
    · have hct : ¬ M1.top.toNat < M1.cap.toNat := hc
      rw [hcap1, htop1] at hct
      exact Or.inr ⟨by omega, (Spent.of_alloc hinv1 (regs_trans hr hpr1.dregs.readRegs) hfr1 hc hst1
        _ _ _ _ _).upd _ _ _ _ _ _,
        (KeepK.alloc_full ⟨by rw [hpr1], fun x hx => by rw [hbelow1 x hx]⟩ hfr1 hc hst1 _ _ _ _ _).of_eq
          rfl rfl⟩
  · exact Or.inr ⟨by omega, (hsp.alloc _ _ _ _ _).upd _ _ _ _ _ _,
      (hkk.alloc_spent hsp _ _ _ _ _).of_eq rfl rfl⟩

/-! ## The table's code of a spelling -/

/-- The table's code of the folded token: the entry that `tableEntry` finds for the source words
of a spelling `y` is that of `codeOfName`. -/
theorem tableCode_eq {src : LeanExe.Bytes} {p e : UInt64} {y : Sym} (hy : y.length < 2 ^ 32)
    (hw4 : ∀ j, j < 4 → candidateWord names src 0 p e (UInt64.ofNat j) = packWord y j) :
    internCode names src 0 p e (UInt64.ofNat y.length) = (codeOfName y).getD 0 := by
  obtain ⟨N, hNe⟩ : ∃ N, entries.length = N := ⟨_, rfl⟩
  have hN : N < 1000 := hNe ▸ StrSym.entries_length
  have hn : names.size.toUInt64 / 6 = UInt64.ofNat N := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, Nat.toUInt64_eq, StrSym.names_size, hNe, toNat_ofNat' (by omega),
      toNat_ofNat' (by omega)]
    exact Nat.mul_div_cancel_left N (by omega)
  have hnN : (UInt64.ofNat N).toNat = N := toNat_ofNat' (by omega)
  have hlt_iff : ∀ j, j < 2 ^ 32 → (UInt64.ofNat j < UInt64.ofNat N ↔ j < N) := fun j hj => by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega), hnN]
  unfold internCode tableEntry
  simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ite_false, hn]
  rw [StrSym.codeOfName_eq]
  by_cases hb : y.length ≤ 32
  · have hg : ¬ (UInt64.ofNat y.length > 32) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]
      show ¬ (32 < y.length); omega
    rw [ite_eq_right hg]
    have w0 := hw4 0 (by omega)
    have w1 := hw4 1 (by omega)
    have w2 := hw4 2 (by omega)
    have w3 := hw4 3 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl] at w0 w1 w2 w3
    simp only [w0, w1, w2, w3]
    let I : Nat → UInt64 → Prop := fun j i => i = UInt64.ofNat j ∧ j ≤ N ∧
      ∀ k (hk : k < entries.length), k < j → StrSym.nameMatch y entries[k] = false
    have h0 : I 0 0 := ⟨rfl, by omega, fun _ _ h => absurd h (by omega)⟩
    obtain ⟨j, hjN, ⟨hi, hjle, hprev⟩, hstop⟩ := LeanExe.Dialect.repeatWhile_steps
      (fuel := UInt64.ofNat N) (init := (0 : UInt64))
      (cond := fun i => i < UInt64.ofNat N && !StrSym.entryHit (UInt64.ofNat y.length)
        (packWord y 0) (packWord y 1) (packWord y 2) (packWord y 3) i)
      (step := fun i => i + 1) I h0
      (fun j i hj hI hc => by
        obtain ⟨hi, _, hprev⟩ := hI
        rw [hnN] at hj
        subst hi
        have hjN : j < entries.length := by omega
        rw [Bool.and_eq_true, Bool.not_eq_true', StrSym.entry_test hb hjN] at hc
        refine ⟨?_, by omega, fun k hk hkj => ?_⟩
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
          show (j + 1) % 2 ^ 64 = j + 1
          omega
        · by_cases e : k = j
          · subst e; exact hc.2
          · exact hprev k hk (by omega))
    rw [hnN] at hjN hstop
    have hfold : LeanExe.repeatWhile (UInt64.ofNat N) 0
        (fun i => decide (i < UInt64.ofNat N) &&
          !(names[(i * 6).toNat]! != 0 && decide (names[(i * 6).toNat]! < 1000) &&
            names[(i * 6 + 1).toNat]! == UInt64.ofNat y.length &&
            names[(i * 6 + 2).toNat]! == packWord y 0 && names[(i * 6 + 3).toNat]! == packWord y 1 &&
            names[(i * 6 + 4).toNat]! == packWord y 2 && names[(i * 6 + 5).toNat]! == packWord y 3))
        (fun i => i + 1) = UInt64.ofNat j := hi
    rw [hfold]
    by_cases hjl : j < N
    · have hc := hstop hjl
      have hjE : j < entries.length := by omega
      have hlt : UInt64.ofNat j < UInt64.ofNat N := (hlt_iff j (by omega)).mpr hjl
      rw [hi] at hc
      rw [Bool.and_eq_false_iff, Bool.not_eq_false', StrSym.entry_test hb hjE] at hc
      have hc' : StrSym.nameMatch y entries[j] = true := by
        rcases hc with hc | hc
        · exact absurd hlt (by simpa using hc)
        · exact hc
      rw [ite_eq_left hlt, ite_eq_left hlt, StrSym.find?_at hjE hc' hprev]
      have h0 : (UInt64.ofNat j * 6).toNat = 6 * j + 0 := by
        rw [UInt64.toNat_mul, toNat_ofNat' (by omega)]; show j * 6 % 2 ^ 64 = 6 * j + 0; omega
      rw [h0, StrSym.names_get hjE (by omega), StrSym.entry_word0]
      rfl
    · have hj : j = N := by omega
      rw [hj, ite_eq_right (UInt64.lt_irrefl _), ite_eq_right (UInt64.lt_irrefl _),
        List.find?_eq_none.mpr]
      · rfl
      · intro e he
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        rw [hprev k hk (by omega)]
        decide
  · have hg : UInt64.ofNat y.length > 32 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]
      show 32 < y.length; omega
    rw [ite_eq_left hg, ite_eq_right (UInt64.lt_irrefl _), List.find?_eq_none.mpr]
    · rfl
    · intro e he hm
      unfold StrSym.nameMatch at hm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hm
      have := StrSym.entry_short he hm.1.1 hm.1.2
      rw [hm.2] at this
      omega

/-! ## The keywords of the abbreviations -/

/-- The four keywords of the abbreviations with their codes. -/
def KwOk (s : String) (kw : UInt64) : Prop :=
  (s = "quote" ∧ kw = KW_QUOTE) ∨ (s = "quasiquote" ∧ kw = KW_QUASIQUOTE) ∨
    (s = "unquote" ∧ kw = KW_UNQUOTE) ∨ (s = "unquote-splicing" ∧ kw = KW_UNQUOTE_SPLICING)

/-- The table's entry of a keyword of an abbreviation: its length, its words, and its code. -/
theorem kw_facts {s : String} {kw : UInt64} (h : KwOk s kw) (src : LeanExe.Bytes) :
    names[((kw - 1) * 6 + 1).toNat]! = UInt64.ofNat (Demos.Scheme.Semantics.bytes s).length ∧
      CandWords names src kw 0 0 (Demos.Scheme.Semantics.bytes s) ∧
      internCode names src kw 0 0 (UInt64.ofNat (Demos.Scheme.Semantics.bytes s).length) =
        (codeOfName (Demos.Scheme.Semantics.bytes s)).getD 0 ∧
      (∀ b ∈ Demos.Scheme.Semantics.bytes s, b < 128) ∧
      ((Demos.Scheme.Semantics.bytes s).length + 23) / 24 = 1 ∧
      1 ≤ (Demos.Scheme.Semantics.bytes s).length ∧ (Demos.Scheme.Semantics.bytes s).length ≤ 16 := by
  have hcw : ∀ k j : UInt64, k ≠ 0 → candidateWord names src k 0 0 j =
      names[((k - 1) * 6 + 2 + j).toNat]! := fun k j hk => by
    unfold candidateWord; rw [ite_eq_left (by simpa using hk)]
  have hic : ∀ k : UInt64, k ≠ 0 → internCode names src k 0 0 (UInt64.ofNat
      (Demos.Scheme.Semantics.bytes s).length) =
      if k - 1 < names.size.toUInt64 / 6 then names[((k - 1) * 6).toNat]! else 0 := fun k hk => by
    unfold internCode; simp only [ite_eq_left (show (k != 0) = true by simpa using hk)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by decide +kernel, fun j hj => ?_, by rw [hic _ (by decide)]; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    rw [hcw _ _ (by decide)]
    have hl : (Demos.Scheme.Semantics.bytes "quote").length = 5 := by decide +kernel
    have : j = 0 := by rw [hl] at hj; omega
    subst this; decide +kernel
  · refine ⟨by decide +kernel, fun j hj => ?_, by rw [hic _ (by decide)]; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    rw [hcw _ _ (by decide)]
    have hl : (Demos.Scheme.Semantics.bytes "quasiquote").length = 10 := by decide +kernel
    have : j < 2 := by rw [hl] at hj; omega
    interval_cases j <;> decide +kernel
  · refine ⟨by decide +kernel, fun j hj => ?_, by rw [hic _ (by decide)]; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    rw [hcw _ _ (by decide)]
    have hl : (Demos.Scheme.Semantics.bytes "unquote").length = 7 := by decide +kernel
    have : j = 0 := by rw [hl] at hj; omega
    subst this; decide +kernel
  · refine ⟨by decide +kernel, fun j hj => ?_, by rw [hic _ (by decide)]; decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    rw [hcw _ _ (by decide)]
    have hl : (Demos.Scheme.Semantics.bytes "unquote-splicing").length = 16 := by decide +kernel
    have : j < 2 := by rw [hl] at hj; omega
    interval_cases j <;> decide +kernel

theorem _root_.Demos.Scheme.Refinement.Inv.of_eq_pos {I : Machine} (hm : Inv I) {p : UInt64} :
    Inv { I with pos := p } := hm.of_eq rfl rfl rfl rfl rfl rfl

/-! ## The abbreviations -/

/-- The frames and the data after a new symbol, which only allocated. -/
theorem holds_alloc {M I : Machine} {K : List RF} {prog : List Datum} {F G : List Nat}
    (hH : Holds M K prog F G) (hinv : Inv I) (hst : I.status = 0) (hfr : I.free = NONE)
    (hk : I.k = M.k) (hfo : I.forms = M.forms) (hau : I.aux = M.aux)
    (ev : Evo M.heap M.top.toNat I.heap I.top.toNat []) (hg : Glob I.heap I.top.toNat I.syms) :
    Holds I K prog F G := by
  have hko := ev.keepsOther
  have hlt := hH.lt
  refine ⟨hinv, hst, hfr, ?_, ?_, hH.nodup, hg⟩
  · rw [hk]
    exact hH.frames.tr hko ev.le fun x hx =>
      ev.keep x (hlt x (List.mem_append_left _ hx)).2 List.not_mem_nil
  · rw [hfo, hau]
    exact hH.prog.tr hko ev.le fun x hx =>
      ev.keep x (hlt x (List.mem_append_right _ hx)).2 List.not_mem_nil

/-- An abbreviation's prefix: its keyword's symbol interned and an abbreviation frame pushed. -/
theorem step_abb {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {s : String} {kw : UInt64} (hkw : KwOk s kw) {len : Nat} (hl1 : 1 ≤ len) (hl2 : len ≤ 2)
    (hlen : q + len ≤ src.data.size) (tl : UInt64) :
    NextOk src m0 (abbPush names src M kw (q + len) tl) (.abb s :: K) prog (q + len) := by
  obtain ⟨hlenw, hw, hcode, hasc, hC1, hy1, hy16⟩ := kw_facts hkw src
  have hH := hc.holds
  have hm := hH.inv
  have hfree := hH.free
  have hle := hc.le
  have hlt := hH.lt
  have hik : internKeyword names src M kw =
      intern names src M kw 0 0 (UInt64.ofNat (Demos.Scheme.Semantics.bytes s).length) := by
    unfold internKeyword; rw [hlenw]
  unfold abbPush
  rw [hik]
  have hy : (Demos.Scheme.Semantics.bytes s).length < 2 ^ 32 := by omega
  -- the frame pushed after the symbol `w` of the keyword in the machine `I`
  have hpush : ∀ (I : Machine) (i : Nat) (c : Nat), Holds I K prog F G → I.val = ref i →
      SymAt I.heap I.top.toNat (ref i) i (Demos.Scheme.Semantics.bytes s) →
      I.top.toNat = M.top.toNat + c → c ≤ 3 → ReadRegs M I → I.mode = M.mode → I.flags = M.flags →
      NextOk src m0 (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0)
        (.abb s :: K) prog (q + len) := by
    intro I i c hI hval hsym htop hc3 hreg hmo hfl
    have hI' := holds_pos hI (UInt64.ofNat (q + len))
    have hcapI : I.cap = M.cap := regs_cap hreg
    have hab : Anchored I.heap I.top.toNat I.val := by
      rw [hval]; exact anchored_ref hsym.1.lt (hsym.1.used (by rw [hsym.2.1.kindByte]; decide))
    by_cases hcap : I.top < I.cap
    · obtain ⟨hinv, htop', hk, hget, hregs, hglob, hfr, hpr, hfo, hau, hsy, hpo, hst, hfr'⟩ :=
        push_gen hI' hcap R_ABBREV tl I.val 0 0 (by decide) hab (anchored_zero _ _)
          (anchored_zero _ _)
      have htop'' : (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0).top.toNat
          = M.top.toNat + c + 1 := by rw [htop']; show I.top.toNat + 1 = _; rw [htop]
      have hItop : I.top.toNat < 2 ^ 24 := by
        have := hI.inv.cap_le; have : I.top.toNat < I.cap.toNat := hcap; omega
      have hIlt := hI.lt
      have hko := (Evo.alloc I.heap I.top.toNat
        ⟨mkKind K_FRAME R_ABBREV tl, I.k, I.val, 0, 0⟩).keepsOther
      have hfr0 : FrRep (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0).heap
          (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0).top.toNat
          (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0).k
          (.abb s :: K) (I.top.toNat :: F) := by
        rw [hk, htop']
        refine .abb (n := tl) ⟨rfl, by have := hI.inv.top_pos; exact this, by
          show I.top.toNat < I.top.toNat + 1; omega, hItop⟩ (by rw [hget]) ?_ (by rw [hget]; exact hfr)
        rw [hget]
        have hpe : (pushFrameN { I with pos := UInt64.ofNat (q + len) } R_ABBREV tl I.val 0 0).heap =
            I.heap.set! I.top.toNat ⟨mkKind K_FRAME R_ABBREV tl, I.k, I.val, 0, 0⟩ := by
          have := hI.inv
          unfold pushFrameN
          rw [alloc_eq (m := { I with pos := UInt64.ofNat (q + len) }) this.of_eq_pos hI.free hcap]
        have hs' := symAt_tr hko (by show I.top.toNat ≤ I.top.toNat + 1; omega) hsym
        rw [← hpe] at hs'
        show SymObj _ _ I.val _
        rw [hval] at hs' ⊢
        exact ⟨i, hs'⟩
      refine next_of (M := M) (K := K) (F' := I.top.toNat :: F) (G' := G) hc.regs
        (regs_trans hreg (regs_trans (show ReadRegs I { I with pos := UInt64.ofNat (q + len) } from rfl)
          hregs.readRegs))
        ⟨hinv, by rw [hst]; exact hI.live, by rw [hfr']; exact hI.free, hfr0, ?_, ?_,
          by rw [hsy, htop']; exact hglob⟩
        (by rw [hregs.mode]; show I.mode = READ; rw [hmo]; exact hc.mode)
        (by rw [hregs.flags]; show I.flags = F_CIN_EOF; rw [hfl]; exact hc.flags)
        (by rw [hpo]; exact toNat_succ (by have := hc.hs; omega)) hlen (wf_push hc.wf ht) hc.cost
        (by omega) (by rw [htop'']; simp only [pot]; omega) hm.top_pos
      · rw [hfo, hau, htop']; exact hpr
      · exact nodup_fresh hI.nodup fun x hx => (hIlt x hx).2
    · refine space_of (c := c + 1) hc.start hm hfree hc.cap
        (push_full hI'.inv hI'.free hcap hI'.live (regs_trans (regs_trans hc.regs hreg) rfl) _ _ _ _ _)
        ?_ hc.cost (by omega) hlen (by simp only [pot]; omega)
      have h1 := room_eq hm hfree
      have : ¬ I.top.toNat < I.cap.toNat := hcap
      rw [hcapI, htop] at this
      omega
  have hint := intern_spec (m0 := m0) hm hfree hH.live hc.regs hH.glob (names := names) (src := src)
    (entry := kw) (p := 0) (e := 0) hy hw hcode hasc
  rcases hint with ⟨i, hI, hsi⟩ | ⟨hle', hinv', hst', hfr', htop', hreg', hval', hev', hsym', hglob'⟩ |
    ⟨hlt', hsp', -⟩
  · rw [hI]
    exact hpush _ i 0 ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hfree, hH.frames, hH.prog, hH.nodup,
      hH.glob⟩ rfl hsi rfl (by omega) rfl rfl rfl
  · rw [hC1] at htop' hval' hev' hsym' hle' hglob'
    refine hpush _ (M.top.toNat + 1 + 1) 3 ?_ hval' (by rw [htop']; exact hsym') (by rw [htop'])
      le_rfl hreg'.dregsLike (by rw [hreg']) (by rw [hreg'])
    exact holds_alloc hH hinv' hst' hfr' (by rw [hreg']) (by rw [hreg']) (by rw [hreg'])
      (by rw [htop']; exact hev') (by rw [htop']; exact hglob')
  · refine space_of (c := 4) hc.start hm hfree hc.cap
      ((hsp'.upd _ _ _ _ _ (UInt64.ofNat (q + len))).pushFrameN _ _ _ _ _) ?_ hc.cost
      (by omega) hlen (by simp only [pot]; omega)
    have h1 := room_eq hm hfree
    omega

end ReadM

end Demos.Scheme.Refinement
