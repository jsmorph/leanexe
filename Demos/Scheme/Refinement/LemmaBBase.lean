module

public import Demos.Scheme.Refinement.LiveMid
public import Demos.Scheme.Refinement.RunAll
public import Demos.Scheme.Refinement.SpaceCost

@[expose] public section

/-! The invariants of lemma B along a run (part G8): the program's slots `P` and the facts that
`LiveBound` and `LiveBoundMid` take of the machine at a collection.

`ProgOk m P` holds `ProgSlots m P`, `VecPadAll m`, and `ChunkEndAll m`, with three more facts that
keep them from one step to the next: every slot of `P` is in use; a store write changes no field of
a slot of `P` but a symbol's top-level value (`FixedKind`); and every traced field of a slot of `P`,
but a symbol's top-level value, and every field of an evaluator's frame that `ProgSlots.frames`
reads refers to slots in use only (`Anchored`).  The last fact keeps a reference of `P` from reaching
a slot that a later allocation puts in use.

`ProgOk.step` keeps the invariant over the steps of a rule that keep the slots in use (`Keep`), do
not decrease the allocation index, allocate no code node and no symbol with the flag `ASSIGNED`,
put in use only frames whose program fields hold words of the program (`ProgWord`), give the flag
`ASSIGNED` only to the symbol of a frame `E_GSET` or `E_GDEF` in use (`SymsAssigned`), and keep the
padding of vectors.  `ProgOk.rule` applies it to a rule of the evaluator with the facts of the
successful end of `StepEnd` and `StepEndIO` (question 38), and `ProgOk.push` to a step that pushes
one frame.  `ProgOk.gc` keeps the invariant over a collection with `P` restricted to the live
slots.  `ProgOk.ofFixed` gives it with `P` the slots in use at a machine of `SlotsFixed`.
`PrepFixed` states `SlotsFixed` at the end of the preparation. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

/-- A slot in use that a word refers to in another arena below `2^61` is a slot in use that it
refers to in the first arena. -/
theorem Anchored.points {h h' : Array Slot} {t t' : Nat} {w : UInt64} {j : Nat}
    (ha : Anchored h t w) (hp : PointsTo h' t' w j) (ht : t' ≤ 2 ^ 61) :
    PointsTo h t w j := by
  have hj : j < 2 ^ 61 := by have := hp.2.2.1; omega
  have hu := ha j hp.2.1 hj hp.1
  exact ⟨hp.1, hu.1, hu.2.1, hu.2.2⟩

namespace LemmaB

/-! ## The end of the preparation -/

/-- The slots in use at the end of the preparation are fixed: the statement of the preparation's end
that lemma B takes, which the field `fixed` of `PrepOk` gives. -/
def PrepFixed : Prop := ∀ (m : Machine) (ds : List Datum) (F : List Nat), PrepOk m ds F → SlotsFixed m

/-! ## The invariant -/

/-- A field of an evaluator's frame that `ProgSlots.frames` reads. -/
def ProgField (kind : UInt64) (f : Fin 4) : Prop :=
  subOf kind = E_TOP ∧ f = 2 ∨ (subOf kind = E_GSET ∨ subOf kind = E_GDEF) ∧ f = 1

/-- A word of the program in `m`: it refers to slots in use only, and those lie in `P`. -/
def ProgWord (m : Machine) (P : List Nat) (w : UInt64) : Prop :=
  Anchored m.heap m.top.toNat w ∧ ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P

/-- The invariant of lemma B at a machine of the run with the program's slots `P`. -/
structure ProgOk (m : Machine) (P : List Nat) : Prop where
  prog : ProgSlots m P
  used : ∀ i ∈ P, Used m.heap m.top.toNat i
  fixed : ∀ i ∈ P, FixedKind (m.heap[i]!).kind
  anch : ∀ i ∈ P, ∀ f, Traced (m.heap[i]!).kind f →
    ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1) →
    Anchored m.heap m.top.toNat ((m.heap[i]!).field f)
  frameAnch : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_FRAME →
    ∀ f, ProgField (m.heap[i]!).kind f → Anchored m.heap m.top.toNat ((m.heap[i]!).field f)
  pad : VecPadAll m
  ends : ChunkEndAll m

/-! ## Kinds and fields -/

theorem traced_or_assigned (x : UInt64) (f : Fin 4) : Traced (x ||| ASSIGNED) f ↔ Traced x f := by
  unfold Traced tracedFields
  simp only [kindByte_or_assigned, subOf_or_assigned]

theorem KindKept.traced {k k' : UInt64} (h : KindKept k k') (f : Fin 4) :
    Traced k' f ↔ Traced k f := by
  rcases h with rfl | ⟨-, rfl⟩
  · exact Iff.rfl
  · exact traced_or_assigned k f

theorem KindKept.fixed {k k' : UInt64} (h : KindKept k k') (hf : FixedKind k) : FixedKind k' := by
  intro f hs
  rw [KindKept.storeField h f] at hs
  rw [h.kindByte]
  exact hf f hs

theorem traced_progField {kind : UInt64} (hk : kindByte kind = K_FRAME) {f : Fin 4}
    (hp : ProgField kind f) : Traced kind f := by
  unfold Traced tracedFields
  rcases hp with ⟨hs, rfl⟩ | ⟨hs | hs, rfl⟩ <;> simp [hk, hs, K_FRAME, K_PAIR, K_SYMBOL, K_CELL,
    K_CLOSURE, K_STRING, K_VECTOR, K_CHUNK, K_ESCAPE, K_CODE, R_LIST, R_BASE, E_LSET, E_FNV,
    E_GSET, E_GDEF, E_FN, E_IF, E_SEQ, E_FOREACH, E_TOP, tracedBit]

theorem traced_gset_a {kind : UInt64} (hk : kindByte kind = K_CODE) (hs : subOf kind = C_GSET) :
    Traced kind 0 := by
  unfold Traced tracedFields
  simp [hk, hs, K_PAIR, K_SYMBOL, K_CELL, K_CLOSURE, K_STRING, K_VECTOR, K_CHUNK,
    K_ESCAPE, K_CODE, C_CONST, C_GREF, C_IF, C_LSET, C_LAMBDA, C_LREF, C_GSET, tracedBit]

theorem traced_gdef_a {kind : UInt64} (hk : kindByte kind = K_CODE) (hs : subOf kind = C_GDEF) :
    Traced kind 0 := by
  unfold Traced tracedFields
  simp [hk, hs, K_PAIR, K_SYMBOL, K_CELL, K_CLOSURE, K_STRING, K_VECTOR, K_CHUNK,
    K_ESCAPE, K_CODE, C_CONST, C_GREF, C_IF, C_LSET, C_LAMBDA, C_LREF, C_GDEF, tracedBit]

theorem traced_pair_b {kind : UInt64} (hk : kindByte kind = K_PAIR) : Traced kind 1 := by
  unfold Traced tracedFields
  simp [hk, K_PAIR, K_SYMBOL, K_CELL, K_CLOSURE, tracedBit]

theorem storeField_frame {kind : UInt64} (hk : kindByte kind = K_FRAME) (f : Fin 4) :
    storeField kind f = false :=
  storeField_of_kindByte f (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
    (by rw [hk]; decide)

theorem storeField_code {kind : UInt64} (hk : kindByte kind = K_CODE) (f : Fin 4) :
    storeField kind f = false :=
  storeField_of_kindByte f (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
    (by rw [hk]; decide)

theorem storeField_text {kind : UInt64}
    (hk : kindByte kind = K_STRING ∨ kindByte kind = K_VECTOR) (f : Fin 4) :
    storeField kind f = false := by
  rcases hk with hk | hk <;>
    exact storeField_of_kindByte f (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
      (by rw [hk]; decide)

theorem storeField_chunk_a {kind : UInt64} (hk : kindByte kind = K_CHUNK) :
    storeField kind 0 = false := by
  unfold storeField
  simp [hk, K_CHUNK, K_PAIR, K_CELL, K_SYMBOL]

theorem fixed_frame {kind : UInt64} (hk : kindByte kind = K_FRAME) : FixedKind kind := fun f hs => by
  rw [storeField_frame hk f] at hs; exact absurd hs (by decide)

theorem ProgWord.points {m : Machine} {P : List Nat} {w : UInt64} {h' : Array Slot} {t' j : Nat}
    (hw : ProgWord m P w) (hp : PointsTo h' t' w j) (ht : t' ≤ 2 ^ 61) :
    j ∈ P := hw.2 j (hw.1.points hp ht)

/-! ## Chains of chunks -/

/-- A chain of chunks after a change of the arena that keeps the kind bytes of the slots in use and
the links of their chunks, from a link that the links of chunks allow, is a chain before it. -/
theorem chain_back {h h' : Array Slot} {t t' : Nat} (hl : ChunkLinks h t)
    (hag : ∀ c, Used h t c → kindByte (h'[c]!).kind = kindByte (h[c]!).kind ∧
      (kindByte (h[c]!).kind = K_CHUNK → (h'[c]!).a = (h[c]!).a)) :
    ∀ (cs : List Nat) (w : UInt64), (∀ c, c < 2 ^ 61 → w = ref c → c = 0 ∨ Used h t c) →
      ChunkList h' t' (fun _ => True) w cs →
      ChunkList h t (fun _ => True) w cs ∧ ∀ c ∈ cs, Used h t c ∧ (h'[c]!).a = (h[c]!).a
  | [], _, _, _ => ⟨trivial, fun _ hc => absurd hc List.not_mem_nil⟩
  | c :: cs, w, hw, ⟨ho, hkb, _, hrest⟩ => by
    have hc61 : c < 2 ^ 61 := by have := ho.2.2.2; omega
    have hu : Used h t c := by
      rcases hw c hc61 ho.1 with h0 | hu
      · exact absurd ho.2.1 (by omega)
      · exact hu
    obtain ⟨ek, ea⟩ := hag c hu
    have hkb' : kindByte (h[c]!).kind = K_CHUNK := by rw [← ek]; exact hkb
    have ea' := ea hkb'
    rw [ea'] at hrest
    obtain ⟨hr, hs⟩ := chain_back hl hag cs (h[c]!).a
      (fun c' hc' e => hl.1 c c' hu.1 hu.2.1 hc' (Or.inr ⟨hkb', e⟩)) hrest
    refine ⟨⟨⟨ho.1, ho.2.1, hu.2.1, ho.2.2.2⟩, hkb', trivial, hr⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hu, ea'⟩
    · exact hs x hx

/-- A chain of chunks of an arena whose chunks in use agree with those of `h` is a chain of `h`. -/
theorem chain_same {h h' : Array Slot} {t : Nat}
    (hag : ∀ c, Used h' t c → kindByte (h'[c]!).kind = K_CHUNK → h'[c]! = h[c]!) :
    ∀ (cs : List Nat) (w : UInt64), ChunkList h' t (fun _ => True) w cs →
      ChunkList h t (fun _ => True) w cs ∧ ∀ c ∈ cs, h'[c]! = h[c]!
  | [], _, _ => ⟨trivial, fun _ hc => absurd hc List.not_mem_nil⟩
  | c :: cs, w, ⟨ho, hkb, _, hrest⟩ => by
    have e := hag c ⟨ho.2.1, ho.2.2.1, by rw [hkb]; decide⟩ hkb
    rw [e] at hkb hrest
    obtain ⟨hr, hs⟩ := chain_same hag cs (h[c]!).a hrest
    refine ⟨⟨ho, hkb, trivial, hr⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact e
    · exact hs x hx

/-- The link from a string or a vector in use is one that the links of chunks allow. -/
theorem link_text {h : Array Slot} {t i : Nat} (hl : ChunkLinks h t) (hu : Used h t i)
    (hk : kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) :
    ∀ c, c < 2 ^ 61 → (h[i]!).b = ref c → c = 0 ∨ Used h t c :=
  fun c hc e => hl.1 i c hu.1 hu.2.1 hc (Or.inl ⟨hk, e⟩)

/-- The end of the chain of chunks of a string or a vector in use survives a change of the arena
that keeps the kind byte of every slot in use, the kind word and the fields `a` and `b` of the
string or the vector, and the links of the chunks. -/
theorem chunkEndAt_back {h h' : Array Slot} {t t' i : Nat} (hl : ChunkLinks h t)
    (hag : ∀ c, Used h t c → kindByte (h'[c]!).kind = kindByte (h[c]!).kind ∧
      (kindByte (h[c]!).kind = K_CHUNK → (h'[c]!).a = (h[c]!).a))
    (hu : Used h t i) (hk : kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR)
    (hkind : (h'[i]!).kind = (h[i]!).kind) (ha : (h'[i]!).a = (h[i]!).a)
    (hb : (h'[i]!).b = (h[i]!).b) (he : ChunkEndAt h t i) : ChunkEndAt h' t' i := by
  intro cs hlen hcs
  have hcount : chunkCount h'[i]! = chunkCount h[i]! := by
    unfold chunkCount; rw [hkind, ha]
  rw [hb] at hcs ⊢
  obtain ⟨hcs', hsame⟩ := chain_back hl hag cs (h[i]!).b (link_text hl hu hk) hcs
  exact (ChunkEnd.congr fun c hc => (hsame c hc).2).mpr (he cs (hlen.trans hcount) hcs')

/-- The padding of a vector in use survives a change of the arena that keeps the vector's kind
word and fields `a` and `b` and every slot in use. -/
theorem vecPadAt_back {h h' : Array Slot} {t t' i : Nat} (hl : ChunkLinks h t)
    (hag : ∀ c, Used h t c → h'[c]! = h[c]!) (hu : Used h t i)
    (hk : kindByte (h[i]!).kind = K_VECTOR) (hp : VecPadAt h t i) : VecPadAt h' t' i := by
  intro cs hlen hcs j hj1 hj2
  have e := hag i hu
  rw [e] at hlen hcs hj1
  obtain ⟨hcs', hsame⟩ := chain_back hl (fun c hc => by rw [hag c hc]; exact ⟨rfl, fun _ => rfl⟩)
    cs (h[i]!).b (link_text hl hu (Or.inr hk)) hcs
  rw [GcRel.GcRun.payload_eq (fun c hc => hag c (hsame c hc).1) hj2]
  exact hp cs hlen hcs' j hj1 hj2

/-! ## The steps of a rule -/

/-- The invariant survives the steps of a rule that keep the slots in use, do not decrease the
allocation index, put in use no code node and no symbol with the flag `ASSIGNED`, put in use only
frames whose program fields hold words of the program, give the flag `ASSIGNED` only to the symbol
of a frame `E_GSET` or `E_GDEF` in use, keep the padding of vectors, and end the chains of chunks
of the new strings and vectors. -/
theorem ProgOk.step {φ : LocMap} {m m' : Machine} {P : List Nat} (hP : ProgOk m P)
    (hk : Keep φ m.heap m.top.toNat m'.heap) (htop : m.top.toNat ≤ m'.top.toNat)
    (ht' : m'.top.toNat ≤ 2 ^ 61) (hl : ChunkLinks m.heap m.top.toNat)
    (hcode : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_CODE)
    (hsym : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind = K_SYMBOL →
      (m'.heap[i]!).kind &&& ASSIGNED = 0)
    (hframe : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind = K_FRAME →
      ∀ f, ProgField (m'.heap[i]!).kind f → ProgWord m P ((m'.heap[i]!).field f))
    (hends : ∀ i, NewIn m m' i →
      (kindByte (m'.heap[i]!).kind = K_STRING ∨ kindByte (m'.heap[i]!).kind = K_VECTOR) →
      ChunkEndAt m'.heap m'.top.toNat i)
    (hsa : SymsAssigned m m') (hpad : VecPadAll m') : ProgOk m' P := by
  have hused : ∀ j, Used m.heap m.top.toNat j → Used m'.heap m'.top.toNat j :=
    fun j hj => hk.used hj htop
  have hnew : ∀ i, Used m'.heap m'.top.toNat i → ¬ Used m.heap m.top.toNat i → NewIn m m' i :=
    fun i h1 h2 => ⟨h2, h1⟩
  -- A field of a slot of `P` other than a symbol's top-level value keeps its word.
  have hfield : ∀ i ∈ P, ∀ f, ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1) →
      (m'.heap[i]!).field f = (m.heap[i]!).field f := by
    intro i hi f hns
    refine hk.field (hP.used i hi) f ?_
    cases hs : storeField (m.heap[i]!).kind f
    · rfl
    · exact absurd (hP.fixed i hi f hs) hns
  have hkb : ∀ i, Used m.heap m.top.toNat i →
      kindByte (m'.heap[i]!).kind = kindByte (m.heap[i]!).kind := fun i hi => hk.kindByte hi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi => hused i (hP.used i hi), fun i hi => ?_, ?_, ?_, hpad, ?_⟩
  · -- code
    intro i hu hc
    by_cases ho : Used m.heap m.top.toNat i
    · exact hP.prog.code i ho (by rw [← hkb i ho]; exact hc)
    · exact absurd hc (hcode i (hnew i hu ho))
  · -- assigned
    intro i hu hs ha
    by_cases ho : Used m.heap m.top.toNat i
    · have hs0 : kindByte (m.heap[i]!).kind = K_SYMBOL := by rw [← hkb i ho]; exact hs
      by_cases e : (m'.heap[i]!).kind = (m.heap[i]!).kind
      · exact hP.prog.assigned i ho hs0 (by rw [← e]; exact ha)
      · obtain ⟨j, hj, hjk, hjs, hjb⟩ := hsa i ho hs0 e
        exact hP.prog.frames j hj hjk 1 (Or.inr ⟨hjs, rfl⟩) i ⟨hjb, ho.1, ho.2.1, ho.2.2⟩
    · exact absurd (hsym i (hnew i hu ho) hs) ha
  · -- closed
    intro i hi hu f htr hns j hp
    have ho := hP.used i hi
    have kk : KindKept (m.heap[i]!).kind (m'.heap[i]!).kind := hk.kindKept ho
    have htr0 : Traced (m.heap[i]!).kind f := (KindKept.traced kk f).mp htr
    have hns0 : ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1) := by
      rw [← kk.kindByte]; exact hns
    rw [hfield i hi f hns0] at hp
    exact hP.prog.closed i hi ho f htr0 hns0 j ((hP.anch i hi f htr0 hns0).points hp ht')
  · -- frames
    intro i hu hfr f hpf j hp
    by_cases ho : Used m.heap m.top.toNat i
    · have hfr0 : kindByte (m.heap[i]!).kind = K_FRAME := by rw [← hkb i ho]; exact hfr
      have e := hk.kind ho (by rw [hfr0]; decide)
      rw [e] at hpf
      rw [hk.field ho f (storeField_frame hfr0 f)] at hp
      exact hP.prog.frames i ho hfr0 f hpf j ((hP.frameAnch i ho hfr0 f hpf).points hp ht')
    · exact (hframe i (hnew i hu ho) hfr f hpf).points hp ht'
  · -- fixed
    exact KindKept.fixed (hk.kindKept (hP.used i hi)) (hP.fixed i hi)
  · -- anch
    intro i hi f htr hns
    have ho := hP.used i hi
    have kk : KindKept (m.heap[i]!).kind (m'.heap[i]!).kind := hk.kindKept ho
    have htr0 : Traced (m.heap[i]!).kind f := (KindKept.traced kk f).mp htr
    have hns0 : ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1) := by
      rw [← kk.kindByte]; exact hns
    rw [hfield i hi f hns0]
    exact (hP.anch i hi f htr0 hns0).mono hused
  · -- frameAnch
    intro i hu hfr f hpf
    by_cases ho : Used m.heap m.top.toNat i
    · have hfr0 : kindByte (m.heap[i]!).kind = K_FRAME := by rw [← hkb i ho]; exact hfr
      have e := hk.kind ho (by rw [hfr0]; decide)
      rw [e] at hpf
      rw [hk.field ho f (storeField_frame hfr0 f)]
      exact (hP.frameAnch i ho hfr0 f hpf).mono hused
    · exact (hframe i (hnew i hu ho) hfr f hpf).1.mono hused
  · -- ends
    intro i hu hkt
    by_cases ho : Used m.heap m.top.toNat i
    · have hkt0 : kindByte (m.heap[i]!).kind = K_STRING ∨ kindByte (m.heap[i]!).kind = K_VECTOR := by
        rw [← hkb i ho]; exact hkt
      have hns : kindByte (m.heap[i]!).kind ≠ K_SYMBOL := by
        rcases hkt0 with h | h <;> rw [h] <;> decide
      exact chunkEndAt_back hl
        (fun c hc => ⟨hkb c hc, fun hch => hk.field hc 0 (storeField_chunk_a hch)⟩) ho hkt0
        (hk.kind ho hns) (hk.field ho 0 (storeField_text hkt0 0))
        (hk.field ho 1 (storeField_text hkt0 1)) (hP.ends i ho hkt0)
    · exact hends i (hnew i hu ho) hkt

/-! ## A collection -/

open Classical in
/-- The program's slots after a collection: the live ones. -/
noncomputable def liveP (m : Machine) (ys : List Nat) (P : List Nat) : List Nat :=
  P.filter fun i => decide (Live m ys i)

theorem mem_liveP {m : Machine} {ys P : List Nat} {i : Nat} :
    i ∈ liveP m ys P ↔ i ∈ P ∧ Live m ys i := by
  unfold liveP; simp

theorem liveP_length (m : Machine) (ys P : List Nat) : (liveP m ys P).length ≤ P.length :=
  List.length_filter_le _ _

/-- The invariant survives a collection, with the program's slots restricted to the live ones. -/
theorem ProgOk.gc {m : Machine} {ys P : List Nat} (hP : ProgOk m P) (hp : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) :
    ProgOk (collect m) (liveP m ys P) := by
  have G := gcRun_collect hp hys
  have hC := G.col
  have htop : (collect m).top = m.top := GcRel.top_eq hC
  have ht61 : m.top.toNat ≤ 2 ^ 61 := by have := hp.top_le'; omega
  have hlive : ∀ i, Used (collect m).heap (collect m).top.toNat i → Live m ys i := fun i hu =>
    G.live_of_used (by rw [← htop]; exact hu)
  have hused : ∀ i, Live m ys i → Used (collect m).heap (collect m).top.toNat i := fun i hl => by
    rw [htop]; exact G.used hl
  have hkind : ∀ i, Live m ys i → ((collect m).heap[i]!).kind = (m.heap[i]!).kind :=
    fun i hl => (hC.kept i hl).1
  have huse : ∀ i, Live m ys i → Used m.heap m.top.toNat i := fun i hl => hl.use hp
  -- A word that refers to slots in use only, in a live slot's traced field, refers to live slots.
  have hanch : ∀ i, Live m ys i → ∀ f, Traced (m.heap[i]!).kind f →
      Anchored m.heap m.top.toNat ((m.heap[i]!).field f) →
      Anchored (collect m).heap (collect m).top.toNat ((m.heap[i]!).field f) := by
    intro i hl f htr ha j h1 h2 e
    have hu := ha j h1 h2 e
    have hi := huse i hl
    exact hused j (live_edge hl ⟨hi.1, hi.2.1, hi.2.2, f, htr, e, hu.1, hu.2.1, hu.2.2⟩)
  have hpts : ∀ {w : UInt64} {j : Nat}, PointsTo (collect m).heap (collect m).top.toNat w j →
      PointsTo m.heap m.top.toNat w j ∧ Live m ys j := by
    intro w j hpj
    have hl := hlive j ⟨hpj.2.1, hpj.2.2.1, hpj.2.2.2⟩
    have hu := huse j hl
    exact ⟨⟨hpj.1, hu.1, hu.2.1, hu.2.2⟩, hl⟩
  have hchunk : ∀ c, Used (collect m).heap m.top.toNat c →
      kindByte ((collect m).heap[c]!).kind = K_CHUNK → (collect m).heap[c]! = m.heap[c]! := by
    intro c hc hk
    have hl := G.live_of_used hc
    exact G.same hl (by rw [← hkind c hl, hk]; decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hu hc
    have hl := hlive i hu
    exact mem_liveP.mpr ⟨hP.prog.code i (huse i hl) (by rw [← hkind i hl]; exact hc), hl⟩
  · intro i hu hs ha
    have hl := hlive i hu
    rw [hkind i hl] at hs ha
    exact mem_liveP.mpr ⟨hP.prog.assigned i (huse i hl) hs ha, hl⟩
  · intro i hi hu f htr hns j hp'
    obtain ⟨hiP, hl⟩ := mem_liveP.mp hi
    rw [hkind i hl] at htr hns
    rw [G.field_eq hl htr] at hp'
    obtain ⟨hpm, hlj⟩ := hpts hp'
    exact mem_liveP.mpr ⟨hP.prog.closed i hiP (huse i hl) f htr hns j hpm, hlj⟩
  · intro i hu hfr f hpf j hp'
    have hl := hlive i hu
    rw [hkind i hl] at hfr hpf
    rw [G.field_eq hl (traced_progField hfr hpf)] at hp'
    obtain ⟨hpm, hlj⟩ := hpts hp'
    exact mem_liveP.mpr ⟨hP.prog.frames i (huse i hl) hfr f hpf j hpm, hlj⟩
  · intro i hi
    exact hused i (mem_liveP.mp hi).2
  · intro i hi
    obtain ⟨hiP, hl⟩ := mem_liveP.mp hi
    rw [hkind i hl]
    exact hP.fixed i hiP
  · intro i hi f htr hns
    obtain ⟨hiP, hl⟩ := mem_liveP.mp hi
    rw [hkind i hl] at htr hns
    rw [G.field_eq hl htr]
    exact hanch i hl f htr (hP.anch i hiP f htr hns)
  · intro i hu hfr f hpf
    have hl := hlive i hu
    rw [hkind i hl] at hfr hpf
    have htr := traced_progField hfr hpf
    rw [G.field_eq hl htr]
    exact hanch i hl f htr (hP.frameAnch i (huse i hl) hfr f hpf)
  · intro i hu hv cs hlen hcs j hj1 hj2
    have hl := hlive i hu
    have e := G.same hl (by rw [← hkind i hl, hv]; decide)
    rw [e] at hlen hcs hj1
    rw [htop] at hcs
    obtain ⟨hcs', hsame⟩ := chain_same hchunk cs _ hcs
    rw [GcRel.GcRun.payload_eq hsame hj2]
    exact hP.pad i (huse i hl) (by rw [← e]; exact hv) cs hlen hcs' j hj1 hj2
  · intro i hu hkt cs hlen hcs
    have hl := hlive i hu
    have hkt0 : kindByte (m.heap[i]!).kind = K_STRING ∨ kindByte (m.heap[i]!).kind = K_VECTOR := by
      rw [← hkind i hl]; exact hkt
    have e := G.same hl (by rcases hkt0 with h | h <;> rw [h] <;> decide)
    rw [e] at hlen hcs ⊢
    rw [htop] at hcs
    obtain ⟨hcs', hsame⟩ := chain_same hchunk cs _ hcs
    exact (ChunkEnd.congr fun c hc => by rw [hsame c hc]).mpr
      (hP.ends i (huse i hl) hkt0 cs hlen hcs')

/-! ## Steps that keep or extend the arena -/

/-- The invariant reads the arena and the allocation index alone. -/
theorem ProgOk.congr {m M : Machine} {P : List Nat} (hP : ProgOk m P) (hh : M.heap = m.heap)
    (ht : M.top = m.top) : ProgOk M P := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ := hP
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh, ht]; exact h1
  · rw [hh, ht]; exact h2
  · rw [hh, ht]; exact h3
  · rw [hh, ht]; exact h4
  · rw [hh, ht]; exact h5
  · rw [hh]; exact h6
  · rw [hh, ht]; exact h7
  · rw [hh, ht]; exact h8
  · unfold VecPadAll; rw [hh, ht]; exact h9
  · unfold ChunkEndAll; rw [hh, ht]; exact h10

/-- The invariant survives an extension of the arena by one frame whose program fields hold words
of the program. -/
theorem ProgOk.push {m M : Machine} {P : List Nat} {q : Nat} (hP : ProgOk m P) (hx : ExtT m M)
    (hl : ChunkLinks m.heap m.top.toNat) (hone : ∀ i, NewIn m M i → i = q)
    (hfr : kindByte (M.heap[q]!).kind = K_FRAME)
    (hw : ∀ f, ProgField (M.heap[q]!).kind f → ProgWord m P ((M.heap[q]!).field f)) :
    ProgOk M P := by
  have hag := hx.agree
  refine hP.step (φ := fun _ => none) (keep_of_agree _ hag) hx.top hx.inv.top_le61 hl ?_ ?_ ?_ ?_
    ?_ ?_
  · intro i hi
    rw [hone i hi, hfr]; decide
  · intro i hi hs
    rw [hone i hi, hfr] at hs; exact absurd hs (by decide)
  · intro i hi _ f hf
    rw [hone i hi] at hf ⊢; exact hw f hf
  · intro i hi hk
    rw [hone i hi, hfr] at hk; rcases hk with h | h <;> exact absurd h (by decide)
  · intro i hi _ hne
    exact absurd (by rw [hag i hi]) hne
  · intro i hu hv
    by_cases ho : Used m.heap m.top.toNat i
    · rw [hag i ho] at hv
      exact vecPadAt_back hl hag ho hv (hP.pad i ho hv)
    · rw [hone i ⟨ho, hu⟩, hfr] at hv; exact absurd hv (by decide)

/-- The facts of a rule of the evaluator at a successful end of `StepEnd` or `StepEndIO` keep the
invariant. -/
theorem ProgOk.rule {φ : LocMap} {m m' : Machine} {P : List Nat} (hP : ProgOk m P)
    (hk : Keep φ m.heap m.top.toNat m'.heap) (ht' : m'.top.toNat ≤ 2 ^ 61)
    (hl : ChunkLinks m.heap m.top.toNat)
    (hnew : ∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i)
    (hfr' : ∀ i, NewIn m m' i → NewFrameOk m'.heap m'.top.toNat i) (hsa : SymsAssigned m m')
    (hvp : VecPadAll m → VecPadAll m') (htop : m.top.toNat ≤ m'.top.toNat) :
    ProgOk m' P := by
  refine hP.step hk htop ht' hl (fun i hi => (hnew i hi).1) (fun i hi => (hnew i hi).2.2.2) ?_
    (fun i hi => (hnew i hi).2.1) hsa (hvp hP.pad)
  intro i hi hfr f hpf
  obtain ⟨hnt, hnd, hgs⟩ := hfr' i hi hfr
  rcases hpf with ⟨h, -⟩ | ⟨h | h, rfl⟩
  · exact absurd h hnt
  · obtain ⟨j, hj, hjc, hjs, hjb⟩ := hgs h
    have ho : Used m.heap m.top.toNat j := by
      by_cases ho : Used m.heap m.top.toNat j
      · exact ho
      · exact absurd hjc ((hnew j ⟨ho, hj⟩).1)
    have hjc0 : kindByte (m.heap[j]!).kind = K_CODE := by rw [← hk.kindByte ho]; exact hjc
    have e := hk.kind ho (by rw [hjc0]; decide)
    rw [e] at hjs
    have hjP := hP.prog.code j ho hjc0
    have htr := traced_gset_a hjc0 hjs
    have hns : ¬ (kindByte (m.heap[j]!).kind = K_SYMBOL ∧ (0 : Fin 4) = 1) := fun h' =>
      absurd h'.2 (by decide)
    show ProgWord m P (m'.heap[i]!).b
    rw [← hjb, show (m'.heap[j]!).a = (m.heap[j]!).a from hk.field ho 0 (storeField_code hjc0 0)]
    exact ⟨hP.anch j hjP 0 htr hns, fun x hx => hP.prog.closed j hjP ho 0 htr hns x hx⟩
  · exact absurd h hnd

/-! ## The start of the evaluation -/

/-- The slots in use. -/
def usedSlots (m : Machine) : List Nat :=
  (List.range m.top.toNat).filter fun i => decide (1 ≤ i ∧ i < m.top.toNat ∧ kindByte (m.heap[i]!).kind ≠ 0)

theorem mem_usedSlots {m : Machine} {i : Nat} : i ∈ usedSlots m ↔ Used m.heap m.top.toNat i := by
  unfold usedSlots Used
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h.2.1, h⟩

theorem usedSlots_nodup (m : Machine) : (usedSlots m).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- `SlotsFixed` survives an extension of the arena by one frame whose fields refer to slots in
use only. -/
theorem slotsFixed_push {m M : Machine} {q : Nat} (hS : SlotsFixed m) (hx : ExtT m M)
    (hone : ∀ i, NewIn m M i → i = q) (hfr : kindByte (M.heap[q]!).kind = K_FRAME)
    (hw : ∀ f, Anchored m.heap m.top.toNat ((M.heap[q]!).field f)) : SlotsFixed M := by
  have hused : ∀ j, Used m.heap m.top.toNat j → Used M.heap M.top.toNat j := fun j hj =>
    ⟨hj.1, by have := hx.top; have := hj.2.1; omega, by rw [hx.agree j hj]; exact hj.2.2⟩
  intro i hu
  unfold SlotFixed
  by_cases ho : Used m.heap m.top.toNat i
  · rw [hx.agree i ho]
    obtain ⟨hf, ha⟩ := hS i ho
    exact ⟨hf, fun f ht hns => (ha f ht hns).mono hused⟩
  · rw [hone i ⟨ho, hu⟩]
    exact ⟨fixed_frame hfr, fun f _ _ => (hw f).mono hused⟩

/-- With every slot in use as a program slot, `SlotsFixed` gives the invariant. -/
theorem ProgOk.ofFixed {m : Machine} (hS : SlotsFixed m) (hpad : VecPadAll m)
    (hends : ChunkEndAll m) : ProgOk m (usedSlots m) := by
  have hpt : ∀ {w : UInt64} {j : Nat}, PointsTo m.heap m.top.toNat w j → j ∈ usedSlots m :=
    fun hp => mem_usedSlots.mpr ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
  refine ⟨⟨fun i hu _ => mem_usedSlots.mpr hu, fun i hu _ _ => mem_usedSlots.mpr hu,
    fun _ _ _ _ _ _ _ hp => hpt hp, fun _ _ _ _ _ _ hp => hpt hp⟩,
    fun i hi => mem_usedSlots.mp hi, fun i hi => (hS i (mem_usedSlots.mp hi)).1,
    fun i hi f ht hns => (hS i (mem_usedSlots.mp hi)).2 f ht hns,
    fun i hu hfr f hpf => (hS i hu).2 f (traced_progField hfr hpf) fun h' =>
      absurd (hfr.symm.trans h'.1) (by decide), hpad, hends⟩

theorem vecPadAll_of {m : Machine} (h : VecPad m.heap m.top.toNat) : VecPadAll m :=
  fun i hu hv cs hlen hcs => h i cs hu.1 hu.2.1 hv hlen hcs

theorem chunkEndAll_of {m : Machine} (h : ChunkEnds m.heap m.top.toNat) : ChunkEndAll m :=
  fun i hu hk => h i hu.1 hu.2.1 hk

/-- The padding of vectors survives an extension of the arena by slots that are no vectors. -/
theorem VecPadAll.ext {m M : Machine} (hp : VecPadAll m) (hx : ExtT m M)
    (hl : ChunkLinks m.heap m.top.toNat)
    (hnv : ∀ i, NewIn m M i → kindByte (M.heap[i]!).kind ≠ K_VECTOR) : VecPadAll M := by
  intro i hu hv
  by_cases ho : Used m.heap m.top.toNat i
  · rw [hx.agree i ho] at hv
    exact vecPadAt_back hl hx.agree ho hv (hp i ho hv)
  · exact absurd hv (hnv i ⟨ho, hu⟩)

/-- The ends of the chains of chunks survive an extension of the arena by slots that are no
strings and no vectors. -/
theorem ChunkEndAll.ext {m M : Machine} (he : ChunkEndAll m) (hx : ExtT m M)
    (hl : ChunkLinks m.heap m.top.toNat)
    (hnt : ∀ i, NewIn m M i → kindByte (M.heap[i]!).kind ≠ K_STRING ∧
      kindByte (M.heap[i]!).kind ≠ K_VECTOR) : ChunkEndAll M := by
  intro i hu hk
  by_cases ho : Used m.heap m.top.toNat i
  · have e := hx.agree i ho
    rw [e] at hk
    exact chunkEndAt_back hl (fun c hc => by rw [hx.agree c hc]; exact ⟨rfl, fun _ => rfl⟩) ho hk
      (by rw [e]) (by rw [e]) (by rw [e]) (he i ho hk)
  · obtain ⟨h1, h2⟩ := hnt i ⟨ho, hu⟩
    rcases hk with h | h
    · exact absurd h h1
    · exact absurd h h2

/-! ## The number of program slots -/

/-- The slots in use and the free list's slots number at most the slots from 1 below `top`. -/
theorem used_free_le {m : Machine} (hm : Inv m) :
    (usedSlots m).length + m.nfree.toNat + 1 ≤ max m.top.toNat 1 := by
  have hnd : (usedSlots m ++ freeSlots m).Nodup := by
    refine List.nodup_append.mpr ⟨usedSlots_nodup m, hm.nodup, fun a ha b hb e => ?_⟩
    subst e
    have hu := mem_usedSlots.mp ha
    exact hu.2.2 (by rw [hm.freeKind a hb]; rfl)
  have hsub : ∀ x ∈ usedSlots m ++ freeSlots m, x ∈ List.range' 1 (m.top.toNat - 1) := by
    intro x hx
    rw [List.mem_range'_1]
    rcases List.mem_append.mp hx with h | h
    · have hu := mem_usedSlots.mp h
      have := hu.1; have := hu.2.1
      exact ⟨by omega, by omega⟩
    · have hb := hm.free_mem h
      have := hb.1; have := hb.2
      exact ⟨by omega, by omega⟩
  have := hnd.length_le_of_subset hsub
  rw [List.length_append, List.length_range', hm.freeLen] at this
  omega

/-- Steps whose only new slot is `q` add at most one slot in use. -/
theorem usedSlots_push {m M : Machine} {q : Nat} (hone : ∀ i, NewIn m M i → i = q) :
    (usedSlots M).length ≤ (usedSlots m).length + 1 := by
  have h := (usedSlots_nodup M).length_le_of_subset (l₂ := q :: usedSlots m) fun x hx' => by
    by_cases ho : Used m.heap m.top.toNat x
    · exact List.mem_cons_of_mem _ (mem_usedSlots.mpr ho)
    · rw [hone x ⟨ho, mem_usedSlots.mp hx'⟩]; exact List.mem_cons_self
  simpa using h

end LemmaB

end Demos.Scheme.Refinement
