module

public import Demos.Scheme.Refinement.EvalSpec
public import Demos.Scheme.Refinement.ExpandBase

@[expose] public section

/-! The first rule of part R3: a constant (§4.1.2, §7.2's `K`) returns its value in one step of
the machine, which reads the constant node's field `a`: an atom, the object of a literal through
its place, `<undefined>`, the unspecified value, or a standard procedure, whose identity is the
place of its code.

The chain of interned symbols survives `Keep` and new slots that are no symbols
(`SymChain.keep`).  A spelling without a symbol keeps its initial top-level location when the
symbols stay, the other spellings keep their locations, and the locations in use without places
keep their contents and gain none (`FreshGlobals.step`); such a location lies in the store, since
every location of the initial top-level environment holds a value.

An allocation takes the free list's first slot or else slot `top` (`allocSlot_top_cases`), so the
slots from the old index below the new one are the allocated slot alone.  `EvalOk.ext_core` states
the invariants of evaluation after steps that keep every slot in use, allocate slots that are no
symbols, and add places on slots that were not in use; the lemmas of single allocations and of
extensions of the arena follow from it.

`NewSlot.Ok` is `NewSlotOk` and `NewFrameOk` of `StepEnd` for the extensions of the arena: a string
or a vector that a rule puts in use also has a chain of chunks of its length, so that the end of
the chain and the padding of a vector survive the later steps of the rule, which keep the slots in
use (`NewSlot.Ok.transfer`).  `StepNew` collects the facts of the success clause of `StepEnd`: the
new slots, the symbols flagged `ASSIGNED` by a frame `E_GSET` or `E_GDEF` (`SymsAssigned`), and
the padding of the vectors, which survives an extension when the links of the old arena end at
slots in use (`VecPadAll.of_ext`) and a write within a vector's length or into a string's chunk,
since two chains of chunks share no chunk (`ChunkList.disjoint`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- Every two names of one standard procedure have one code in the machine's table. -/
theorem prim_codes_agree : Demos.Scheme.Semantics.primNames.all (fun e =>
    Demos.Scheme.Semantics.primNames.all fun e' =>
      e.2 != e'.2 || codeOfName e.1 == codeOfName e'.1) = true := by decide +kernel

/-- No name of `primNames` names a procedure without a name. -/
theorem prim_names_named : Demos.Scheme.Semantics.primNames.all (fun e =>
    unnamedCodes.all fun u => e.2 != u.1) = true := by decide +kernel

theorem PrimRep.unique {p : Prim} {c c' : UInt64} (h : PrimRep p c) (h' : PrimRep p c') :
    c = c' := by
  have hnamed : ∀ n d, (n, p) ∈ Demos.Scheme.Semantics.primNames → (p, d) ∉ unnamedCodes := by
    intro n d hn hu
    have := List.all_eq_true.mp (List.all_eq_true.mp prim_names_named _ hn) _ hu
    simp at this
  rcases h with ⟨n, hn, hc, _⟩ | hu <;> rcases h' with ⟨n', hn', hc', _⟩ | hu'
  · have := List.all_eq_true.mp (List.all_eq_true.mp prim_codes_agree _ hn) _ hn'
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
    rw [hc, hc'] at this
    exact Option.some.inj this
  · exact absurd hu' (hnamed n c' hn)
  · exact absurd hu (hnamed n' c hn')
  · simp only [unnamedCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu hu'
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hu' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1

theorem step_EVAL (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EVAL) : step names src m = evalStep m := by
  unfold step; simp [hm, EVAL]

/-- The value of an atom of the program's text. -/
theorem DatumRep.atom_val {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {d : Datum} (hd : DatumRep h t w d) (hc : d.compound = false) (s : State) :
    ValRep φ h t T w (s.ofDatum false d).1 := by
  cases hd with
  | bool b => exact .bool b
  | int h1 h2 => exact .int h1 h2
  | char hlt => exact .char hlt
  | nil => exact .nil
  | sym hs => exact .sym hs
  | str _ _ => simp [Datum.compound] at hc
  | pair _ _ _ _ => simp [Datum.compound] at hc
  | vec _ _ => simp [Datum.compound] at hc

theorem DatumRep.atom_state {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hc : d.compound = false) (s : State) :
    (s.ofDatum false d).2 = s := by
  cases hd <;> first | rfl | simp [Datum.compound] at hc

/-- The machine after a step that sets the value register and the mode alone keeps the
invariants of evaluation. -/
theorem EvalOk.of_regs {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    (v mode : UInt64) : EvalOk φ T { m with val := v, mode := mode } s :=
  ⟨he.inv.of_eq rfl rfl rfl rfl rfl rfl, he.live, he.map, he.store, he.globals, he.syms,
    he.symsWf, he.chain, he.fresh, he.links, he.unassigned⟩

/-! ## Slots that a rule puts in use -/

/-- Steps that keep the arena and the allocation index put no slot in use. -/
theorem NewSlot.not_of_eq {m m' : Machine} (h1 : m'.heap = m.heap) (h2 : m'.top = m.top)
    (i : Nat) : ¬ NewIn m m' i := by
  rintro ⟨hn, hu⟩
  unfold Used at hu; rw [h1, h2] at hu; exact hn hu

/-- A write of a slot in use, with the allocation index kept, puts no slot in use. -/
theorem NewSlot.not_of_set {m m' : Machine} {i j : Nat} {s : Slot} (hi : NewIn m m' i)
    (hj : Used m.heap m.top.toNat j) (hh : m'.heap = m.heap.set! j s) (ht : m'.top = m.top) :
    False := by
  obtain ⟨hn, h1, h2, h3⟩ := hi
  by_cases e : i = j
  · subst e; exact hn hj
  · rw [hh] at h3
    have h3' : kindByte (m.heap[i]!).kind ≠ 0 := by
      by_cases hs : j < m.heap.size
      · rwa [set_get hs, if_neg e] at h3
      · rwa [set_get_out hs] at h3
    exact hn ⟨h1, by rw [ht] at h2; exact h2, h3'⟩

theorem chunkCount_str {s : Slot} (hk : kindByte s.kind = K_STRING) :
    chunkCount s = (s.a.toNat + 23) / 24 := by
  unfold chunkCount; exact if_pos hk

theorem chunkCount_vec {s : Slot} (hk : kindByte s.kind = K_VECTOR) :
    chunkCount s = (s.a.toNat + 2) / 3 := by
  unfold chunkCount; exact if_neg (by rw [hk]; decide)

/-- The end of a chain of chunks reads the fields `a` of its chunks alone. -/
theorem ChunkEnd.congr {h h' : Array Slot} : ∀ {w : UInt64} {cs : List Nat},
    (∀ c ∈ cs, (h'[c]!).a = (h[c]!).a) → (ChunkEnd h' w cs ↔ ChunkEnd h w cs)
  | _, [], _ => Iff.rfl
  | _, c :: cs, ha => by
    show ChunkEnd h' (h'[c]!).a cs ↔ ChunkEnd h (h[c]!).a cs
    rw [ha c (List.mem_cons_self ..)]
    exact ChunkEnd.congr fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- A chain of chunks reads the kind words and the fields `a` of its chunks alone. -/
theorem ChunkList.congr_ka {h h' : Array Slot} {t : Nat} {ok : UInt64 → Prop}
    (hka : ∀ x : Nat, (h'[x]!).kind = (h[x]!).kind ∧ (h'[x]!).a = (h[x]!).a) :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h' t ok w cs ↔ ChunkList h t ok w cs
  | _, [] => Iff.rfl
  | _, c :: cs => by
    show _ ∧ _ ∧ _ ∧ ChunkList h' t ok (h'[c]!).a cs ↔ _ ∧ _ ∧ _ ∧ ChunkList h t ok (h[c]!).a cs
    rw [(hka c).1, (hka c).2]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ChunkList.congr_ka hka

/-- A string or a vector whose chain of chunks of its length ends at `NONE` meets `ChunkEndAt`. -/
theorem ChunkEndAt.of_chain {h : Array Slot} {t i : Nat} {ok : UInt64 → Prop} {cs : List Nat}
    (hlen : cs.length = chunkCount h[i]!) (hcs : ChunkList h t ok (h[i]!).b cs)
    (hend : ChunkEnd h (h[i]!).b cs) : ChunkEndAt h t i := by
  intro cs' hlen' hcs'
  obtain rfl := ChunkList.unique hcs' hcs (by rw [hlen', hlen])
  exact hend

/-- A string whose chain of chunks ends at `NONE` meets `ChunkEndAt`. -/
theorem StrShape.chunkEndAt {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hsh : StrShape h t mu w i n cs) (hend : ChunkEnd h (h[i]!).b cs) :
    ChunkEndAt h t i := by
  refine ChunkEndAt.of_chain ?_ hsh.2.2.2.2.2 hend
  rw [chunkCount_str (by rw [hsh.2.1]; exact kindByte_flagged _ _ (by decide)), hsh.2.2.1,
    UInt64.toNat_ofNat_of_lt' (by have := hsh.2.2.2.1; simp only [UInt64.size]; omega)]
  exact hsh.2.2.2.2.1

/-- A vector whose chain of chunks ends at `NONE` meets `ChunkEndAt`. -/
theorem VecShape.chunkEndAt {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hsh : VecShape h t mu w i n cs) (hend : ChunkEnd h (h[i]!).b cs) :
    ChunkEndAt h t i := by
  refine ChunkEndAt.of_chain ?_ hsh.2.2.2.2.2 hend
  rw [chunkCount_vec (by rw [hsh.2.1]; exact kindByte_flagged _ _ (by decide)), hsh.2.2.1,
    UInt64.toNat_ofNat_of_lt' (by have := hsh.2.2.2.1; simp only [UInt64.size]; omega)]
  exact hsh.2.2.2.2.1

/-- A kind word of a slot that meets `NewFrameOk` whatever its fields: no frame `E_TOP`, `E_GDEF`,
or `E_GSET`. -/
def FrameFree (kind : UInt64) : Prop :=
  kindByte kind = K_FRAME → subOf kind ≠ E_TOP ∧ subOf kind ≠ E_GDEF ∧ subOf kind ≠ E_GSET

theorem FrameFree.frame {sub n : UInt64} (hs : sub < 256) (h1 : sub ≠ E_TOP) (h2 : sub ≠ E_GDEF)
    (h3 : sub ≠ E_GSET) : FrameFree (mkKind K_FRAME sub n) := fun _ => by
  rw [subOf_mkKind (by decide) hs]; exact ⟨h1, h2, h3⟩

theorem FrameFree.of_kind {kind : UInt64} (hk : kindByte kind ≠ K_FRAME) : FrameFree kind :=
  fun e => absurd e hk

theorem NewFrameOk.of_free {h : Array Slot} {t i : Nat} (hf : FrameFree (h[i]!).kind) :
    NewFrameOk h t i := fun e =>
  ⟨(hf e).1, (hf e).2.1, fun e' => absurd e' (hf e).2.2⟩

/-- `NewFrameOk` reads the slot and the code nodes in use alone. -/
theorem NewFrameOk.transfer {h h' : Array Slot} {t t' i : Nat} (ht : t ≤ t')
    (hag : ∀ k, Used h t k → h'[k]! = h[k]!) (hi : Used h t i) (hn : NewFrameOk h t i) :
    NewFrameOk h' t' i := by
  intro hk
  rw [hag i hi] at hk ⊢
  obtain ⟨h1, h2, h3⟩ := hn hk
  refine ⟨h1, h2, fun hs => ?_⟩
  obtain ⟨j, hj, hjk, hjs, hja⟩ := h3 hs
  exact ⟨j, ⟨hj.1, by have := hj.2.1; omega, by rw [hag j hj]; exact hj.2.2⟩,
    by rw [hag j hj]; exact hjk, by rw [hag j hj]; exact hjs, by rw [hag j hj]; exact hja⟩

/-- Writes that keep the kind word and field `a` of every slot and the slot `i` keep
`NewFrameOk` of `i`. -/
theorem NewFrameOk.congr_ka {h h' : Array Slot} {t i : Nat}
    (hka : ∀ x : Nat, (h'[x]!).kind = (h[x]!).kind ∧ (h'[x]!).a = (h[x]!).a)
    (he : h'[i]! = h[i]!) (hn : NewFrameOk h t i) : NewFrameOk h' t i := by
  intro hk
  rw [he] at hk ⊢
  obtain ⟨h1, h2, h3⟩ := hn hk
  refine ⟨h1, h2, fun hs => ?_⟩
  obtain ⟨j, hj, hjk, hjs, hja⟩ := h3 hs
  exact ⟨j, ⟨hj.1, hj.2.1, by rw [(hka j).1]; exact hj.2.2⟩, by rw [(hka j).1]; exact hjk,
    by rw [(hka j).1]; exact hjs, by rw [(hka j).2]; exact hja⟩

/-- A slot that the steps of a rule put in use, as the extensions of the arena state it:
`NewSlotOk`, `NewFrameOk`, and for a string or a vector, a chain of chunks of its length from its
field `b`, which the later steps keep. -/
def NewSlot.Ok (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  NewSlotOk h t i ∧ NewFrameOk h t i ∧
    (kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR →
      ∃ cs, cs.length = chunkCount h[i]! ∧ ChunkList h t (fun _ => True) (h[i]!).b cs)

/-- A slot that is no code node, string, vector, symbol, or frame meets `NewSlot.Ok`. -/
theorem NewSlot.Ok.of_kind {h : Array Slot} {t i : Nat} (hc : kindByte (h[i]!).kind ≠ K_CODE)
    (hs : kindByte (h[i]!).kind ≠ K_STRING) (hv : kindByte (h[i]!).kind ≠ K_VECTOR)
    (hy : kindByte (h[i]!).kind ≠ K_SYMBOL) (hf : kindByte (h[i]!).kind ≠ K_FRAME) :
    NewSlot.Ok h t i :=
  ⟨⟨hc, fun e => (e.elim hs hv).elim, fun e => absurd e hv, fun e => absurd e hy⟩,
    NewFrameOk.of_free (FrameFree.of_kind hf), fun e => (e.elim hs hv).elim⟩

/-- A symbol without the flag `ASSIGNED` meets `NewSlot.Ok`. -/
theorem NewSlot.Ok.of_sym {h : Array Slot} {t i : Nat} (hk : kindByte (h[i]!).kind = K_SYMBOL)
    (ha : (h[i]!).kind &&& ASSIGNED = 0) : NewSlot.Ok h t i :=
  have ne : ∀ K, K_SYMBOL ≠ K → kindByte (h[i]!).kind ≠ K := fun _ hK e => hK (hk.symm.trans e)
  ⟨⟨ne _ (by decide), fun e => (e.elim (ne _ (by decide)) (ne _ (by decide))).elim,
      fun e => absurd e (ne _ (by decide)), fun _ => ha⟩,
    NewFrameOk.of_free (FrameFree.of_kind (ne _ (by decide))),
    fun e => (e.elim (ne _ (by decide)) (ne _ (by decide))).elim⟩

/-- A chain of chunks whose kind words meet `ok` is a chain of chunks. -/
theorem NewSlot.chunkList_true {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ChunkList h t (fun _ => True) c cs
  | _, [], _ => trivial
  | _, _ :: _, ⟨ho, hkb, _, hrest⟩ => ⟨ho, hkb, trivial, NewSlot.chunkList_true hrest⟩

/-- A string whose chain of chunks of its length ends at `NONE`. -/
theorem NewSlot.Ok.of_str {h : Array Slot} {t i : Nat} {ok : UInt64 → Prop} {cs : List Nat}
    (hk : kindByte (h[i]!).kind = K_STRING) (hlen : cs.length = ((h[i]!).a.toNat + 23) / 24)
    (hcs : ChunkList h t ok (h[i]!).b cs) (hend : ChunkEnd h (h[i]!).b cs) :
    NewSlot.Ok h t i := by
  have hlen' : cs.length = chunkCount h[i]! := by rw [chunkCount_str hk]; exact hlen
  exact ⟨⟨by rw [hk]; decide, fun _ => ChunkEndAt.of_chain hlen' hcs hend,
    fun e => absurd (hk.symm.trans e) (by decide), fun e => absurd (hk.symm.trans e) (by decide)⟩,
    NewFrameOk.of_free (FrameFree.of_kind (by rw [hk]; decide)),
    fun _ => ⟨cs, hlen', NewSlot.chunkList_true hcs⟩⟩

/-- A vector whose chain of chunks of its length ends at `NONE` and holds 0 in every payload word
past its length. -/
theorem NewSlot.Ok.of_vec {h : Array Slot} {t i : Nat} {ok : UInt64 → Prop} {cs : List Nat}
    (hk : kindByte (h[i]!).kind = K_VECTOR) (hlen : cs.length = ((h[i]!).a.toNat + 2) / 3)
    (hcs : ChunkList h t ok (h[i]!).b cs) (hend : ChunkEnd h (h[i]!).b cs)
    (hz : ∀ j, (h[i]!).a.toNat ≤ j → j < 3 * cs.length → payload h cs j = 0) :
    NewSlot.Ok h t i := by
  have hlen' : cs.length = chunkCount h[i]! := by rw [chunkCount_vec hk]; exact hlen
  refine ⟨⟨by rw [hk]; decide, fun _ => ChunkEndAt.of_chain hlen' hcs hend,
    fun _ cs' hlen'' hcs' j hj1 hj2 => ?_, fun e => absurd (hk.symm.trans e) (by decide)⟩,
    NewFrameOk.of_free (FrameFree.of_kind (by rw [hk]; decide)),
    fun _ => ⟨cs, hlen', NewSlot.chunkList_true hcs⟩⟩
  obtain rfl := ChunkList.unique hcs' hcs (by rw [hlen'', hlen])
  exact hz j hj1 hj2

/-- A slot in use that an extension put in use keeps the fact across a change of the arena that
keeps the slots in use. -/
theorem NewSlot.Ok.transfer {h h' : Array Slot} {t t' i : Nat} (ht : t ≤ t')
    (hag : ∀ k, Used h t k → h'[k]! = h[k]!) (hi : Used h t i) (hn : NewSlot.Ok h t i) :
    NewSlot.Ok h' t' i := by
  have e := hag i hi
  obtain ⟨⟨hc, hend, hv, hy⟩, hfr, hch⟩ := hn
  have hcl : ∀ cs, ChunkList h t (fun _ => True) (h[i]!).b cs →
      ChunkList h' t' (fun _ => True) (h[i]!).b cs ∧ ∀ k ∈ cs, h'[k]! = h[k]! := fun cs hcs =>
    hcs.transfer fun k hk _ _ => ⟨by have := hk.2.1; omega, hag k hk⟩
  refine ⟨⟨by rw [e]; exact hc, fun hk => ?_, fun hk => ?_, by rw [e]; exact hy⟩,
    hfr.transfer ht hag hi, fun hk => ?_⟩
  · rw [e] at hk
    obtain ⟨cs, hlen, hcs⟩ := hch hk
    obtain ⟨hcs', hsame⟩ := hcl cs hcs
    intro cs' hlen' hcs''
    rw [e] at hlen' hcs'' ⊢
    obtain rfl := ChunkList.unique hcs'' hcs' (by rw [hlen', hlen])
    exact (ChunkEnd.congr fun k hk => by rw [hsame k hk]).mpr (hend hk cs' hlen hcs)
  · rw [e] at hk
    obtain ⟨cs, hlen, hcs⟩ := hch (Or.inr hk)
    obtain ⟨hcs', hsame⟩ := hcl cs hcs
    intro cs' hlen' hcs'' j hj1 hj2
    rw [e] at hlen' hcs'' hj1
    obtain rfl := ChunkList.unique hcs'' hcs' (by rw [hlen', hlen, chunkCount_vec hk])
    have hmem : cs'[j / 3]! ∈ cs' := by
      rw [getElem!_pos cs' (j / 3) (by omega)]; exact List.getElem_mem _
    unfold payload; rw [hsame _ hmem]
    exact hv hk cs' (by rw [hlen, chunkCount_vec hk]) hcs j hj1 hj2
  · rw [e] at hk ⊢
    obtain ⟨cs, hlen, hcs⟩ := hch hk
    exact ⟨cs, hlen, (hcl cs hcs).1⟩

/-- Writes that keep the kind word and field `a` of every slot and the slot `i` keep `NewSlot.Ok`
of `i` when it is no vector. -/
theorem NewSlot.Ok.congr_ka {h h' : Array Slot} {t i : Nat}
    (hka : ∀ x : Nat, (h'[x]!).kind = (h[x]!).kind ∧ (h'[x]!).a = (h[x]!).a)
    (he : h'[i]! = h[i]!) (hv : kindByte (h[i]!).kind ≠ K_VECTOR) (hn : NewSlot.Ok h t i) :
    NewSlot.Ok h' t i := by
  obtain ⟨⟨hc, hend, -, hy⟩, hfr, hch⟩ := hn
  refine ⟨⟨by rw [he]; exact hc, fun hk cs hlen hcs => ?_,
    fun hk => absurd (by rw [← he]; exact hk) hv, by rw [he]; exact hy⟩,
    hfr.congr_ka hka he, fun hk => ?_⟩
  · rw [he] at hk hlen hcs ⊢
    exact (ChunkEnd.congr fun x _ => (hka x).2).mpr
      (hend hk cs hlen ((ChunkList.congr_ka hka).mp hcs))
  · rw [he] at hk ⊢
    obtain ⟨cs, hlen, hcs⟩ := hch hk
    exact ⟨cs, hlen, (ChunkList.congr_ka hka).mpr hcs⟩

/-! ## The facts of a rule's end -/

/-- The facts that the success clause of `StepEnd` and `StepEndIO` states of the steps from `m` to
`m'`: the slots that they put in use meet `NewSlotOk` and `NewFrameOk`, the symbols whose kind
word they change meet `SymsAssigned`, they keep the padding of the vectors, and they do not lower
the allocation index. -/
def StepNew (m m' : Machine) : Prop :=
  (∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i) ∧
    (∀ i, NewIn m m' i → NewFrameOk m'.heap m'.top.toNat i) ∧ SymsAssigned m m' ∧
    (VecPadAll m → VecPadAll m') ∧ m.top.toNat ≤ m'.top.toNat

/-- The facts read the arena and the allocation index alone. -/
theorem StepNew.congr {m m' m'' : Machine} (h : StepNew m m') (h1 : m''.heap = m'.heap)
    (h2 : m''.top = m'.top) : StepNew m m'' := by
  unfold StepNew SymsAssigned VecPadAll NewIn Used at *
  rw [h1, h2]; exact h

/-- The facts read the arena and the allocation index of the start alone. -/
theorem StepNew.congr_left {m m₁ m' : Machine} (h : StepNew m₁ m') (h1 : m₁.heap = m.heap)
    (h2 : m₁.top = m.top) : StepNew m m' := by
  unfold StepNew SymsAssigned VecPadAll NewIn Used at *
  rw [h1, h2] at h; exact h

/-- A symbol keeps its kind word when the slot keeps it: `SymsAssigned` holds when no symbol in use
changes its kind word. -/
theorem SymsAssigned.of_kind {m m' : Machine}
    (hk : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_SYMBOL →
      (m'.heap[i]!).kind = (m.heap[i]!).kind) : SymsAssigned m m' :=
  fun i hu hs hne => absurd (hk i hu hs) hne

/-- A chain of chunks below `t'` of an arena whose chunks below `t'` are chunks below `t` of
another arena, unchanged, is a chain of the other arena below `t`. -/
theorem ChunkList.back {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop}
    (hs : ∀ x, x < t' → kindByte (h'[x]!).kind = K_CHUNK → x < t ∧ h'[x]! = h[x]!) :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h' t' ok w cs →
      ChunkList h t ok w cs ∧ ∀ c ∈ cs, h'[c]! = h[c]!
  | _, [], _ => ⟨trivial, fun _ hc => absurd hc List.not_mem_nil⟩
  | _, c :: _, ⟨ho, hkb, hok, hrest⟩ => by
    obtain ⟨hct, e⟩ := hs c ho.2.2.1 hkb
    rw [e] at hkb hok hrest
    obtain ⟨hr, hm⟩ := ChunkList.back hs hrest
    exact ⟨⟨⟨ho.1, ho.2.1, hct, ho.2.2.2⟩, hkb, hok, hr⟩,
      fun x hx => (List.mem_cons.mp hx).elim (fun hx => hx ▸ e) (hm x)⟩

/-- The padding of the vectors survives a change of the arena whose chunks and vectors are those
below the old allocation index, unchanged. -/
theorem VecPadAll.of_same {m m' : Machine}
    (hs : ∀ x, x < m'.top.toNat →
      (kindByte (m'.heap[x]!).kind = K_CHUNK ∨ kindByte (m'.heap[x]!).kind = K_VECTOR) →
      x < m.top.toNat ∧ m'.heap[x]! = m.heap[x]!)
    (hp : VecPadAll m) : VecPadAll m' := by
  intro i hu hk cs hlen hcl j hj1 hj2
  obtain ⟨hit, e⟩ := hs i hu.2.1 (Or.inr hk)
  have hk' : kindByte (m.heap[i]!).kind = K_VECTOR := by rw [← e]; exact hk
  rw [e] at hlen hcl hj1
  obtain ⟨hcl', hmem⟩ := ChunkList.back (fun x hx hc => hs x hx (Or.inl hc)) hcl
  have hpay : payload m'.heap cs j = payload m.heap cs j := by
    unfold payload
    rw [hmem _ (by rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _)]
  rw [hpay]
  exact hp i ⟨hu.1, hit, by rw [← e]; exact hu.2.2⟩ hk' cs hlen hcl' j hj1 hj2

/-- A chain of chunks from a link of a slot in use, in an arena that keeps the slots in use, is a
chain of the old arena when the links of the old arena end at slots in use. -/
theorem ChunkList.old {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop}
    (hlk : ChunkLinks h t) (hag : ∀ x, Used h t x → h'[x]! = h[x]!) :
    ∀ {i : Nat} {w : UInt64} {cs : List Nat}, 1 ≤ i → i < t →
      ((kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) ∧ (h[i]!).b = w ∨
        kindByte (h[i]!).kind = K_CHUNK ∧ (h[i]!).a = w) →
      ChunkList h' t' ok w cs → ChunkList h t ok w cs ∧ ∀ c ∈ cs, h'[c]! = h[c]!
  | _, _, [], _, _, _, _ => ⟨trivial, fun _ hc => absurd hc List.not_mem_nil⟩
  | i, w, c :: cs, h1, h2, hw, ⟨ho, hkb, hok, hrest⟩ => by
    have hli : LinksTo h i c := by
      rcases hw with ⟨hk, e⟩ | ⟨hk, e⟩
      · exact Or.inl ⟨hk, by rw [e, ho.1]⟩
      · exact Or.inr ⟨hk, by rw [e, ho.1]⟩
    have hu : Used h t c := by
      rcases hlk.1 i c h1 h2 ho.lt hli with h0 | hu
      · have := ho.2.1; omega
      · exact hu
    have e := hag c hu
    rw [e] at hkb hok hrest
    obtain ⟨hr, hm⟩ := ChunkList.old hlk hag ho.2.1 hu.2.1 (Or.inr ⟨hkb, rfl⟩) hrest
    exact ⟨⟨⟨ho.1, ho.2.1, hu.2.1, ho.2.2.2⟩, hkb, hok, hr⟩,
      fun x hx => (List.mem_cons.mp hx).elim (fun hx => hx ▸ e) (hm x)⟩

/-- The padding of the vectors survives steps that keep the slots in use and put in use slots that
meet `NewSlotOk`, when the links of the old arena end at slots in use. -/
theorem VecPadAll.of_ext {m m' : Machine}
    (hag : ∀ x, Used m.heap m.top.toNat x → m'.heap[x]! = m.heap[x]!)
    (hnew : ∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i)
    (hl : ChunkLinks m.heap m.top.toNat) (hp : VecPadAll m) : VecPadAll m' := by
  intro i hu hk
  by_cases hold : Used m.heap m.top.toNat i
  · have e := hag i hold
    intro cs hlen hcl j hj1 hj2
    have hk' : kindByte (m.heap[i]!).kind = K_VECTOR := by rw [← e]; exact hk
    rw [e] at hlen hcl hj1
    obtain ⟨hcl', hmem⟩ := ChunkList.old hl hag hold.1 hold.2.1 (Or.inl ⟨Or.inr hk', rfl⟩) hcl
    have hpay : payload m'.heap cs j = payload m.heap cs j := by
      unfold payload
      rw [hmem _ (by rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _)]
    rw [hpay]
    exact hp i hold hk' cs hlen hcl' j hj1 hj2
  · exact (hnew i ⟨hold, hu⟩).2.2.1 hk

/-- The facts of steps that keep the arena and the allocation index. -/
theorem StepNew.of_eq {m m' : Machine} (h1 : m'.heap = m.heap) (h2 : m'.top = m.top) :
    StepNew m m' :=
  ⟨fun i hi => absurd hi (NewSlot.not_of_eq h1 h2 i),
    fun i hi => absurd hi (NewSlot.not_of_eq h1 h2 i), SymsAssigned.of_kind fun i _ _ => by rw [h1],
    VecPadAll.of_same fun x hx _ => ⟨by rw [← h2]; exact hx, by rw [h1]⟩, by rw [h2]⟩

theorem heap_set_ne {h : Array Slot} {j x : Nat} (s : Slot) (hne : x ≠ j) :
    (h.set! j s)[x]! = h[x]! := by
  by_cases hs : j < h.size
  · rw [set_get hs, if_neg hne]
  · rw [set_get_out hs]

/-- `SymsAssigned` of a write of one slot that keeps its kind word. -/
theorem SymsAssigned.of_set_kind {m m' : Machine} {j : Nat} {s : Slot}
    (hh : m'.heap = m.heap.set! j s) (hk : s.kind = (m.heap[j]!).kind) : SymsAssigned m m' :=
  SymsAssigned.of_kind fun i _ _ => by
    rw [hh]
    by_cases e : i = j
    · subst e
      by_cases hs : i < m.heap.size
      · rw [set_get hs, if_pos rfl]; exact hk
      · rw [set_get_out hs]
    · rw [heap_set_ne s e]

/-- `SymsAssigned` of a write of one slot that a frame `E_GSET` or `E_GDEF` in use names. -/
theorem SymsAssigned.of_set_frame {m m' : Machine} {j : Nat} {s : Slot}
    (hh : m'.heap = m.heap.set! j s)
    (hfr : ∃ i, Used m.heap m.top.toNat i ∧ kindByte (m.heap[i]!).kind = K_FRAME ∧
      (subOf (m.heap[i]!).kind = E_GSET ∨ subOf (m.heap[i]!).kind = E_GDEF) ∧
      (m.heap[i]!).b = ref j) :
    SymsAssigned m m' := fun i _ _ hne => by
  by_cases e : i = j
  · subst e; exact hfr
  · exact absurd (by rw [hh, heap_set_ne _ e]) hne

/-- The facts of the end of a write of one slot in use, no chunk and no vector, that keeps its kind
byte. -/
theorem StepNew.of_set {m m' : Machine} {j : Nat} {s : Slot} (hj : Used m.heap m.top.toNat j)
    (hh : m'.heap = m.heap.set! j s) (ht : m'.top = m.top)
    (hkb : kindByte s.kind = kindByte (m.heap[j]!).kind)
    (hnc : kindByte (m.heap[j]!).kind ≠ K_CHUNK ∧ kindByte (m.heap[j]!).kind ≠ K_VECTOR)
    (hsa : SymsAssigned m m') : StepNew m m' := by
  refine ⟨fun _ hi => (NewSlot.not_of_set hi hj hh ht).elim,
    fun _ hi => (NewSlot.not_of_set hi hj hh ht).elim, hsa, VecPadAll.of_same fun x hx hk => ?_,
    by rw [ht]⟩
  rw [ht] at hx
  have e : x ≠ j := by
    rintro rfl
    rw [hh] at hk
    by_cases hs : x < m.heap.size
    · rw [set_get hs, if_pos rfl, hkb] at hk
      rcases hk with hk | hk
      · exact hnc.1 hk
      · exact hnc.2 hk
    · rw [set_get_out hs] at hk
      rcases hk with hk | hk
      · exact hnc.1 hk
      · exact hnc.2 hk
  exact ⟨hx, by rw [hh, heap_set_ne s e]⟩

/-- Element `p` of a chain of chunks from the link `w` of the slot `x`: a chunk below `t`, which `x`
links to when `p` is 0 and the element before it otherwise. -/
theorem ChunkList.links {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs → ∀ {x : Nat},
      (∀ c, w = ref c → LinksTo h x c) → ∀ p, p < cs.length →
      LinksTo h (if p = 0 then x else cs[p - 1]!) cs[p]! ∧ 1 ≤ cs[p]! ∧ cs[p]! < t ∧
        cs[p]! < 2 ^ 61 ∧ kindByte (h[cs[p]!]!).kind = K_CHUNK
  | _, [], _, _, _, p, hp => absurd hp (by simp)
  | _, c :: rest, ⟨ho, hkb, _, hrest⟩, x, hw, p, hp => by
    cases p with
    | zero =>
      simp only [ite_true, List.getElem!_cons_zero]
      exact ⟨hw c ho.1, ho.2.1, ho.2.2.1, ho.lt, hkb⟩
    | succ p =>
      have ih := ChunkList.links hrest (x := c) (fun c' e => Or.inr ⟨hkb, e⟩) p
        (by simp at hp; omega)
      simp only [List.getElem!_cons_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      refine ⟨?_, ih.2⟩
      cases p with
      | zero => simpa using ih.1
      | succ p => simpa using ih.1

/-- In an arena whose links end at slots in use and are injective, two chains of chunks from the
links of slots that are no chunks share a chunk only as the same element of the chain of one
slot. -/
theorem ChunkList.disjoint {h : Array Slot} {t : Nat} {ok ok' : UInt64 → Prop}
    (hl : ChunkLinks h t) {x x' : Nat} (hx : 1 ≤ x ∧ x < t) (hx' : 1 ≤ x' ∧ x' < t)
    (hkx : kindByte (h[x]!).kind ≠ K_CHUNK) (hkx' : kindByte (h[x']!).kind ≠ K_CHUNK)
    {w w' : UInt64} {cs cs' : List Nat} (hcs : ChunkList h t ok w cs)
    (hcs' : ChunkList h t ok' w' cs') (hw : ∀ c, w = ref c → LinksTo h x c)
    (hw' : ∀ c, w' = ref c → LinksTo h x' c) :
    ∀ p p', p < cs.length → p' < cs'.length → cs[p]! = cs'[p']! → x = x' ∧ p = p' := by
  intro p
  induction p with
  | zero =>
    intro p' hp hp' e
    obtain ⟨l1, o1⟩ := hcs.links hw 0 hp
    obtain ⟨l2, o2⟩ := hcs'.links hw' p' hp'
    rw [e] at l1 o1
    cases p' with
    | zero =>
      exact ⟨hl.2 _ _ _ hx.1 hx'.1 hx.2 hx'.2 o2.1 o2.2.2.1 l1 l2, rfl⟩
    | succ p' =>
      have o3 := (hcs'.links hw' p' (by omega)).2
      have := hl.2 _ _ _ hx.1 o3.1 hx.2 o3.2.1 o2.1 o2.2.2.1 l1 (by simpa using l2)
      rw [this] at hkx; exact absurd o3.2.2.2 hkx
  | succ p ih =>
    intro p' hp hp' e
    obtain ⟨l1, o1⟩ := hcs.links hw (p + 1) hp
    obtain ⟨l2, o2⟩ := hcs'.links hw' p' hp'
    rw [e] at l1 o1
    have o0 := (hcs.links hw p (by omega)).2
    cases p' with
    | zero =>
      have := hl.2 _ _ _ o0.1 hx'.1 o0.2.1 hx'.2 o2.1 o2.2.2.1 (by simpa using l1) l2
      rw [← this] at hkx'; exact absurd o0.2.2.2 hkx'
    | succ p' =>
      have o3 := (hcs'.links hw' p' (by omega)).2
      have e' := hl.2 _ _ _ o0.1 o3.1 o0.2.1 o3.2.1 o2.1 o2.2.2.1 (by simpa using l1)
        (by simpa using l2)
      obtain ⟨h1, h2⟩ := ih p' (by omega) (by omega) e'
      exact ⟨h1, by omega⟩

/-- The padding of the vectors survives a write into a chunk that keeps its kind word and its
link, when the payload words of vectors past their lengths in that chunk keep their values. -/
theorem VecPadAll.of_set_chunk {m m' : Machine} {j : Nat} {s : Slot}
    (hh : m'.heap = m.heap.set! j s) (ht : m'.top = m.top)
    (hjc : kindByte (m.heap[j]!).kind = K_CHUNK)
    (hka : s.kind = (m.heap[j]!).kind ∧ s.a = (m.heap[j]!).a)
    (hpay : ∀ i cs q, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind = K_VECTOR →
      ChunkList m.heap m.top.toNat (fun _ => True) (m.heap[i]!).b cs →
      (m.heap[i]!).a.toNat ≤ q → q < 3 * cs.length → cs[q / 3]! = j →
      s.field ⟨q % 3 + 1, by omega⟩ = (m.heap[j]!).field ⟨q % 3 + 1, by omega⟩)
    (hp : VecPadAll m) : VecPadAll m' := by
  have hkas : ∀ x : Nat,
      (m'.heap[x]!).kind = (m.heap[x]!).kind ∧ (m'.heap[x]!).a = (m.heap[x]!).a := by
    intro x; rw [hh]
    by_cases e : x = j
    · subst e
      by_cases hs : x < m.heap.size
      · rw [set_get hs, if_pos rfl]; exact hka
      · rw [set_get_out hs]; exact ⟨rfl, rfl⟩
    · rw [heap_set_ne s e]; exact ⟨rfl, rfl⟩
  intro i hu hk cs hlen hcl q hq1 hq2
  rw [ht] at hu hcl
  have hne : i ≠ j := by
    rintro rfl; rw [(hkas i).1, hjc] at hk; exact absurd hk (by decide)
  have e : m'.heap[i]! = m.heap[i]! := by rw [hh, heap_set_ne s hne]
  have hu' : Used m.heap m.top.toNat i := ⟨hu.1, hu.2.1, by rw [← e]; exact hu.2.2⟩
  rw [e] at hk hlen hcl hq1
  have hcl' := (ChunkList.congr_ka hkas).mp hcl
  have hpay' : payload m'.heap cs q = payload m.heap cs q := by
    unfold payload
    by_cases ej : cs[q / 3]! = j
    · rw [ej, hh]
      by_cases hs : j < m.heap.size
      · rw [set_get hs, if_pos rfl]; exact hpay i cs q hu' hk hcl' hq1 hq2 ej
      · rw [set_get_out hs]
    · rw [hh, heap_set_ne s ej]
  rw [hpay']
  exact hp i hu' hk cs hlen hcl' q hq1 hq2

theorem Slot.set_a (s : Slot) {f : Fin 4} (hf : f.val ≠ 0) (w : UInt64) : (s.set f w).a = s.a := by
  show (s.set f w).field 0 = s.field 0
  rw [Slot.set_field, if_neg (fun e => hf (by rw [← e]; rfl))]

/-- The facts of the end of a write of one slot in use that keeps the padding of the vectors. -/
theorem StepNew.of_set_pad {m m' : Machine} {j : Nat} {s : Slot} (hj : Used m.heap m.top.toNat j)
    (hh : m'.heap = m.heap.set! j s) (ht : m'.top = m.top) (hsa : SymsAssigned m m')
    (hpad : VecPadAll m → VecPadAll m') : StepNew m m' :=
  ⟨fun _ hi => (NewSlot.not_of_set hi hj hh ht).elim,
    fun _ hi => (NewSlot.not_of_set hi hj hh ht).elim, hsa, hpad, by rw [ht]⟩

/-- The padding of the vectors survives a write of element `k` of the vector `v` below its length,
in field `k % 3 + 1` of chunk `k / 3`. -/
theorem VecPadAll.of_set_elem {m m' : Machine} (hl : ChunkLinks m.heap m.top.toNat) {v : Nat}
    {ok : UInt64 → Prop} {csv : List Nat} {k : Nat} {w : UInt64}
    (hv : Used m.heap m.top.toNat v) (hkv : kindByte (m.heap[v]!).kind = K_VECTOR)
    (hcsv : ChunkList m.heap m.top.toNat ok (m.heap[v]!).b csv) (hk : k < (m.heap[v]!).a.toNat)
    (hk3 : k / 3 < csv.length)
    (hh : m'.heap = m.heap.set! csv[k / 3]!
      ((m.heap[csv[k / 3]!]!).set ⟨k % 3 + 1, by omega⟩ w))
    (ht : m'.top = m.top) (hp : VecPadAll m) : VecPadAll m' := by
  have hjc := ((hcsv.links (x := v) (fun c e => Or.inl ⟨Or.inr hkv, e⟩)) (k / 3) hk3).2.2.2.2
  refine VecPadAll.of_set_chunk hh ht hjc ⟨Slot.set_kind _ _ _, ?_⟩
    (fun i cs q hu hki hcl hq1 hq2 ej => ?_) hp
  · exact Slot.set_a _ (by simp) _
  have hne : ∀ x : Nat, kindByte (m.heap[x]!).kind = K_VECTOR →
      kindByte (m.heap[x]!).kind ≠ K_CHUNK :=
    fun x e e' => absurd (e.symm.trans e') (by decide)
  obtain ⟨hiv, hq⟩ := ChunkList.disjoint hl ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ (hne i hki) (hne v hkv)
    hcl hcsv (fun c e => Or.inl ⟨Or.inr hki, e⟩) (fun c e => Or.inl ⟨Or.inr hkv, e⟩)
    (q / 3) (k / 3) (by omega) hk3 ej
  subst hiv
  rw [Slot.set_field, if_neg]
  intro e
  have : q % 3 = k % 3 := by simpa using e
  omega

/-- The padding of the vectors survives a write into chunk `p` of the string `x` that keeps the
chunk's kind word and link. -/
theorem VecPadAll.of_set_str {m m' : Machine} (hl : ChunkLinks m.heap m.top.toNat) {x : Nat}
    {ok : UInt64 → Prop} {csx : List Nat} {p : Nat} {s : Slot}
    (hx : 1 ≤ x ∧ x < m.top.toNat) (hkx : kindByte (m.heap[x]!).kind = K_STRING)
    (hcsx : ChunkList m.heap m.top.toNat ok (m.heap[x]!).b csx) (hp3 : p < csx.length)
    (hh : m'.heap = m.heap.set! csx[p]! s) (ht : m'.top = m.top)
    (hka : s.kind = (m.heap[csx[p]!]!).kind ∧ s.a = (m.heap[csx[p]!]!).a) (hp : VecPadAll m) :
    VecPadAll m' := by
  have hjc := ((hcsx.links (x := x) (fun c e => Or.inl ⟨Or.inl hkx, e⟩)) p hp3).2.2.2.2
  refine VecPadAll.of_set_chunk hh ht hjc hka (fun i cs q hu hki hcl hq1 hq2 ej => ?_) hp
  obtain ⟨hix, -⟩ := ChunkList.disjoint hl ⟨hu.1, hu.2.1⟩ hx
    (fun e => absurd (hki.symm.trans e) (by decide))
    (fun e => absurd (hkx.symm.trans e) (by decide))
    hcl hcsx (fun c e => Or.inl ⟨Or.inr hki, e⟩) (fun c e => Or.inl ⟨Or.inl hkx, e⟩)
    (q / 3) p (by omega) hp3 ej
  subst hix
  exact absurd (hki.symm.trans hkx) (by decide)

/-- A frame `E_GSET` or `E_GDEF` of the continuation names the symbol in its field `b`. -/
theorem FrameAt.names {h : Array Slot} {t : Nat} {w : UInt64} {i : Nat} {sub n : UInt64}
    (hf : FrameAt h t w i sub n) (hs : sub = E_GSET ∨ sub = E_GDEF) {j : Nat}
    (hb : (h[i]!).b = ref j) :
    ∃ i, Used h t i ∧ kindByte (h[i]!).kind = K_FRAME ∧
      (subOf (h[i]!).kind = E_GSET ∨ subOf (h[i]!).kind = E_GDEF) ∧ (h[i]!).b = ref j := by
  have hsub : sub < 256 := by rcases hs with rfl | rfl <;> decide
  have hk : kindByte (h[i]!).kind = K_FRAME := by
    rw [hf.2]
    exact kindByte_mkKind (by decide)
      (by have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega)
  refine ⟨i, ⟨hf.1.2.1, hf.1.2.2.1, by rw [hk]; decide⟩, hk, ?_, hb⟩
  rw [hf.2, subOf_mkKind (by decide) hsub]; exact hs

/-- A step that returns a value without touching the arena. -/
theorem stepEnd_ret {pc : Prim → List Val → State → Nat}
    {T : TopRel} {φ : LocMap} {m : Machine} {c : Config} {w : UInt64} {v : Val}
    {k : List Frame} {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (he : EvalOk φ T m s) (hv : ValRep φ m.heap m.top.toNat T w v) :
    StepEnd pc T φ m (returnVal m w) c (.ret v k s) :=
  ⟨φ, Grows.refl φ m.heap m.top.toNat, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨⟨rfl, hv, hk, he.of_regs _ _⟩, by show room m ≤ room m + _; omega,
      StepNew.of_eq rfl rfl⟩⟩

/-- The value of a constant (§7.2's `K`), as the reference's rule returns it. -/
def constVal (s : State) : Const → Val × State
  | .datum d => s.ofDatum false d
  | .lit l => (s.read l, s)
  | .undefined => (.undefined, s)
  | .unspecified => (.unspecified, s)
  | .prim p => (Demos.Scheme.Semantics.primVal p, s)

theorem step_const (c : Const) (ρ : Env) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum (.eval (.const c) ρ k s) =
      .ret (constVal s c).1 k (constVal s c).2 := by
  cases c <;> rfl

/-- A constant returns its value (§4.1.2). -/
theorem eval_const (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Const} {ρ : Env} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.eval (.const c) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.const c) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.const c) ρ k s)) := by
  obtain ⟨hmode, ⟨N, _, hcode⟩, _, hk, he⟩ := hc
  cases hcode with
  | @const _ _ i _ hat hK =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_CONST := hat.sub_eq
    have hstep : evalStep m = returnVal m (m.heap[i]!).a := by
      unfold evalStep; simp only [hslot, hsub]; simp
    refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep, step_const]
    have hs' : (constVal s c).2 = s := by
      cases c with
      | datum d => exact hK.2.atom_state hK.1 s
      | _ => rfl
    rw [hs']
    refine stepEnd_ret hk he ?_
    cases c with
    | datum d => exact hK.2.atom_val hK.1 s
    | lit l => exact (he.store l _ hK).2
    | undefined => rw [show (m.heap[i]!).a = UNDEF from hK]; exact .undefined
    | unspecified => rw [show (m.heap[i]!).a = UNSPEC from hK]; exact .unspecified
    | prim p =>
      obtain ⟨c, hp, hw⟩ := hK
      rw [hw]
      exact .prim hp (he.map.prims p c hp)

/-! ## The chain of symbols and the spellings without symbols -/

theorem storeField_symbol_c {kind : UInt64} (hk : kindByte kind = K_SYMBOL) :
    storeField kind 2 = false := by
  unfold storeField; rw [hk]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]

theorem SymList.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hk : Keep φ h t h')
    (ht : t ≤ t') : ∀ (is : List Nat) {w : UInt64}, SymList h t w is → SymList h' t' w is
  | [], _, hl => hl
  | i :: is, _, ⟨ho, hkb, hl⟩ => by
    have hi : Used h t i := ho.used (by rw [hkb]; decide)
    have hc : (h'[i]!).c = (h[i]!).c := hk.field hi 2 (storeField_symbol_c hkb)
    exact ⟨ho.mono ht, by rw [hk.kindByte hi]; exact hkb, by rw [hc]; exact SymList.keep hk ht is hl⟩

/-- The chain of symbols survives `Keep` and new slots that are no symbols: every symbol after the
step is a slot in use before it. -/
theorem SymChain.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64}
    (hc : SymChain h t w) (hk : Keep φ h t h') (ht : t ≤ t')
    (hold : ∀ i, Used h' t' i → kindByte (h'[i]!).kind = K_SYMBOL → Used h t i) :
    SymChain h' t' w := by
  obtain ⟨is, hl, hnd, hall⟩ := hc
  refine ⟨is, SymList.keep hk ht is hl, hnd, fun i h1 h2 hkb => ?_⟩
  have hu := hold i ⟨h1, h2, by rw [hkb]; decide⟩ hkb
  exact hall i h1 hu.2.1 (by rw [← hk.kindByte hu]; exact hkb)

/-- The value is not `<undefined>`. -/
def defined : Val → Bool
  | .undefined => false
  | _ => true

/-- Every location of the initial top-level environment holds a value. -/
theorem initState_globals_defined : Demos.Scheme.Semantics.initState.globals.all (fun e =>
    defined (Demos.Scheme.Semantics.initState.read e.2)) = true := by decide +kernel

theorem lookup_mem {L : List (Sym × Loc)} {x : Sym} {l : Loc} (h : L.lookup x = some l) :
    ∃ y, (y, l) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons e L ih =>
    obtain ⟨k, v⟩ := e
    unfold List.lookup at h
    split at h
    · cases h; exact ⟨k, by simp⟩
    · obtain ⟨y, hy⟩ := ih h; exact ⟨y, by simp [hy]⟩

/-- A location of the initial top-level environment whose content is the initial one is in use. -/
theorem init_global_lt {s : State} {x : Sym} {l : Nat}
    (hg : Demos.Scheme.Semantics.initState.global x = some l)
    (hr : s.read l = Demos.Scheme.Semantics.initState.read l) : l < s.store.length := by
  obtain ⟨y, hy⟩ := lookup_mem hg
  have h1 : defined (Demos.Scheme.Semantics.initState.read l) = true :=
    List.all_eq_true.mp initState_globals_defined (y, l) hy
  by_contra hn
  have hu : s.read l = .undefined := by
    unfold State.read
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show s.store.length ≤ l by omega)]; rfl
  rw [← hr, hu] at h1
  exact absurd h1 (by decide)

theorem FreshGlobals.lt {φ : LocMap} {h : Array Slot} {t : Nat} {s : State}
    (hf : FreshGlobals φ h t s) {x : Sym} (hx : ∀ i, ¬ SymAt h t (ref i) i x) {l : Nat}
    (hl : s.global x = some l) : l < s.store.length := by
  obtain ⟨hg, hr⟩ := hf x hx
  exact init_global_lt (hg ▸ hl) (hr l hl).2

/-- The spellings without symbols keep their initial locations when the symbols stay, the other
spellings' locations are those before, and the locations in use without places keep their contents
and gain no places. -/
theorem FreshGlobals.step {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hf : FreshGlobals φ h t s) (hk : Keep ψ h t h') (ht : t ≤ t')
    (hglob : ∀ x, (∀ i, ¬ SymAt h t (ref i) i x) → s'.global x = s.global x)
    (hloc : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none ∧ s'.read l = s.read l) :
    FreshGlobals φ' h' t' s' := by
  intro x hx
  have hx0 : ∀ i, ¬ SymAt h t (ref i) i x := fun i hi => hx i (hi.keep hk ht)
  obtain ⟨hg, hr⟩ := hf x hx0
  rw [hglob x hx0]
  refine ⟨hg, fun l hl => ?_⟩
  obtain ⟨hn, hrd⟩ := hr l hl
  obtain ⟨hn', hrd'⟩ := hloc l (hf.lt hx0 hl) hn
  exact ⟨hn', hrd'.trans hrd⟩

theorem State.read_prefix {s s' : State} (hpre : s.store <+: s'.store) {l : Nat}
    (hl : l < s.store.length) : s'.read l = s.read l := by
  obtain ⟨extra, hex⟩ := hpre
  unfold State.read; rw [← hex]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- The spellings without symbols after allocations that extend the store and add places only to
new locations. -/
theorem FreshGlobals.grow {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hf : FreshGlobals φ h t s) (hk : Keep ψ h t h') (ht : t ≤ t')
    (hpre : s.store <+: s'.store) (hglob : s'.globals = s.globals)
    (hloc : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none) :
    FreshGlobals φ' h' t' s' :=
  hf.step hk ht (fun x _ => by unfold State.global; rw [hglob])
    fun l hl hn => ⟨hloc l hl hn, State.read_prefix hpre hl⟩

/-! ## Symbols without the flag `ASSIGNED` -/

/-- The symbols whose kind word lacks the flag `ASSIGNED` keep the initial top-level locations of
their spellings with their initial contents: the field `unassigned` of `EvalOk`. -/
def Unassigned (h : Array Slot) (t : Nat) (s : State) : Prop :=
  ∀ i x, SymAt h t (ref i) i x → (h[i]!).kind &&& ASSIGNED = 0 →
    s.global x = Demos.Scheme.Semantics.initState.global x ∧
    ∀ l, s.global x = some l → s.read l = Demos.Scheme.Semantics.initState.read l

theorem or_assigned_and_assigned (x : UInt64) : (x ||| ASSIGNED) &&& ASSIGNED = ASSIGNED := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 10) &&& 2 ^ 10 = 2 ^ 10
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 10 = j
  · simp [hj]
  · simp [hj]

/-- A kind word that `Keep` admits and that lacks the flag `ASSIGNED` is the old one. -/
theorem KindKept.unassigned {k k' : UInt64} (h : KindKept k k') (ha : k' &&& ASSIGNED = 0) :
    k' = k := by
  rcases h with e | ⟨_, e⟩
  · exact e
  · rw [e, or_assigned_and_assigned] at ha; exact absurd ha (by decide)

/-- The symbols without the flag after steps that keep the symbols, extend the store, and keep the
top-level environment. -/
theorem Unassigned.grow {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hu : Unassigned h t s) (hk : Keep φ h t h')
    (hsym : ∀ i x, SymAt h' t' (ref i) i x → SymAt h t (ref i) i x)
    (hpre : s.store <+: s'.store) (hglob : s'.globals = s.globals) : Unassigned h' t' s' := by
  intro i x hx ha
  have hx0 := hsym i x hx
  have hui : Used h t i := hx0.1.used (by rw [hx0.2.1.kindByte]; decide)
  have ha0 : (h[i]!).kind &&& ASSIGNED = 0 := by
    rw [← (hk.kindKept hui).unassigned ha]; exact ha
  obtain ⟨hg, hr⟩ := hu i x hx0 ha0
  have hgl : s'.global x = s.global x := by unfold State.global; rw [hglob]
  refine ⟨hgl.trans hg, fun l hl => ?_⟩
  rw [hgl] at hl
  rw [State.read_prefix hpre (init_global_lt (hg ▸ hl) (hr l hl)), hr l hl]

/-! ## The links of chunks -/

/-- The kind byte of a slot in use that is no symbol, links to no chunk, and is no code node. -/
abbrev Plain (kb : UInt64) : Prop :=
  kb ≠ K_SYMBOL ∧ kb ≠ K_STRING ∧ kb ≠ K_VECTOR ∧ kb ≠ K_CHUNK ∧ kb ≠ 0 ∧ kb ≠ K_CODE

theorem LinksTo.of_plain {h : Array Slot} {i c : Nat} (hp : Plain (kindByte (h[i]!).kind)) :
    ¬ LinksTo h i c := by
  rintro (⟨hk | hk, _⟩ | ⟨hk, _⟩)
  · exact hp.2.1 hk
  · exact hp.2.2.1 hk
  · exact hp.2.2.2.1 hk

/-- A plain slot meets `NewSlot.Ok`. -/
theorem NewSlot.Ok.of_plain {h : Array Slot} {t i : Nat} (hp : Plain (kindByte (h[i]!).kind))
    (hf : FrameFree (h[i]!).kind) : NewSlot.Ok h t i :=
  ⟨⟨hp.2.2.2.2.2, fun e => (e.elim hp.2.1 hp.2.2.1).elim, fun e => absurd e hp.2.2.1,
      fun e => absurd e hp.1⟩, NewFrameOk.of_free hf, fun e => (e.elim hp.2.1 hp.2.2.1).elim⟩

/-- The links of a slot depend on the slot alone. -/
theorem LinksTo.congr {h h' : Array Slot} {i c : Nat} (he : h'[i]! = h[i]!) :
    LinksTo h' i c ↔ LinksTo h i c := by
  unfold LinksTo; rw [he]

/-- A slot that links lies in use. -/
theorem LinksTo.used {h : Array Slot} {t i c : Nat} (hl : LinksTo h i c) (h1 : 1 ≤ i)
    (hi : i < t) : Used h t i := by
  refine ⟨h1, hi, ?_⟩
  rcases hl with ⟨hk | hk, _⟩ | ⟨hk, _⟩ <;> rw [hk] <;> decide

/-- A slot in use links to the same slots after `Keep`: its kind byte stays, and the field `b` of a
string or a vector and the field `a` of a chunk are no store fields. -/
theorem LinksTo.keep {φ : LocMap} {h h' : Array Slot} {t i c : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) : LinksTo h' i c ↔ LinksTo h i c := by
  have hb : (kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) →
      (h'[i]!).b = (h[i]!).b := fun hkb => hk.field hi 1 (by
    rcases hkb with hkb | hkb <;>
      exact storeField_of_kindByte 1 (by rw [hkb]; decide) (by rw [hkb]; decide)
        (by rw [hkb]; decide) (by rw [hkb]; decide))
  have ha : kindByte (h[i]!).kind = K_CHUNK → (h'[i]!).a = (h[i]!).a := fun hkb =>
    hk.field hi 0 (by unfold storeField; rw [hkb]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK])
  unfold LinksTo
  rw [hk.kindByte hi]
  constructor
  · rintro (⟨hkb, e⟩ | ⟨hkb, e⟩)
    · exact Or.inl ⟨hkb, by rw [← hb hkb]; exact e⟩
    · exact Or.inr ⟨hkb, by rw [← ha hkb]; exact e⟩
  · rintro (⟨hkb, e⟩ | ⟨hkb, e⟩)
    · exact Or.inl ⟨hkb, by rw [hb hkb]; exact e⟩
    · exact Or.inr ⟨hkb, by rw [ha hkb]; exact e⟩

/-- The links of chunks survive a step that keeps every slot in use in use and after which every
link below the new bound is a link of the same slot below the old bound. -/
theorem ChunkLinks.back {h h' : Array Slot} {t t' : Nat} (hl : ChunkLinks h t)
    (hu : ∀ c, Used h t c → Used h' t' c)
    (hb : ∀ i c, 1 ≤ i → i < t' → LinksTo h' i c → i < t ∧ LinksTo h i c) :
    ChunkLinks h' t' := by
  refine ⟨fun i c h1 hi hc hli => ?_, fun i j c hi1 hj1 hi hj h1 hc hli hlj => ?_⟩
  · obtain ⟨hit, hli'⟩ := hb i c h1 hi hli
    rcases hl.1 i c h1 hit hc hli' with h0 | hc'
    · exact Or.inl h0
    · exact Or.inr (hu c hc')
  · obtain ⟨hit, hli'⟩ := hb i c hi1 hi hli
    obtain ⟨hjt, hlj'⟩ := hb j c hj1 hj hlj
    exact hl.2 i j c hi1 hj1 hit hjt h1 hc hli' hlj'

/-- The links of chunks survive `Keep` and new slots that link to no slot. -/
theorem ChunkLinks.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hl : ChunkLinks h t)
    (hk : Keep φ h t h') (ht : t ≤ t')
    (hnew : ∀ i c, 1 ≤ i → i < t' → ¬ Used h t i → ¬ LinksTo h' i c) : ChunkLinks h' t' :=
  hl.back (fun c hc => hk.used hc ht) fun i c h1 hi hli => by
    by_cases hu : Used h t i
    · exact ⟨hu.2.1, (LinksTo.keep hk hu).mp hli⟩
    · exact absurd hli (hnew i c h1 hi hu)

/-! ## One allocation -/

/-- An allocation takes a slot of the free list below `top` and keeps `top`, or takes slot `top`
and advances it. -/
theorem allocSlot_top_cases {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    ((allocSlot m kind a b c d).top.toNat = m.top.toNat ∧ Fresh m 0 < m.top.toNat) ∨
    ((allocSlot m kind a b c d).top.toNat = m.top.toNat + 1 ∧ Fresh m 0 = m.top.toNat) := by
  rw [allocSlot_top hm h]
  by_cases hf : m.free = NONE
  · have hn := hm.nfree_zero hf
    rw [if_pos hf]
    refine Or.inr ⟨rfl, ?_⟩
    rw [fresh_of_le (by omega)]; omega
  · rw [if_neg hf]
    exact Or.inl ⟨rfl, fresh_lt_top hm hf⟩

theorem fresh_lt_allocSlot_top {m : Machine} (hm : Inv m) (h : 0 < room m)
    (kind a b c d : UInt64) : Fresh m 0 < (allocSlot m kind a b c d).top.toNat := by
  rcases allocSlot_top_cases hm h kind a b c d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem fresh_lt24 {m : Machine} (hm : Inv m) {q : Nat} (hq : q < room m) : Fresh m q < 2 ^ 24 := by
  have := fresh_lt_cap hm hq; have := hm.cap_le; omega

/-- An allocation leaves slot 0. -/
theorem allocSlot_zero {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).heap[0]! = m.heap[0]! := by
  by_cases h : 0 < room m
  · rw [allocSlot_get hm h, if_neg (show (0 : Nat) ≠ Fresh m 0 by have := fresh_pos hm 0; omega)]
  · rw [allocSlot_full hm (by omega)]; unfold fail; split <;> rfl

/-- The registers of an allocation that does not run out of space. -/
theorem allocSlot_regs {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).status = m.status ∧ (allocSlot m kind a b c d).syms = m.syms ∧
      EvalRegs m (allocSlot m kind a b c d) ∧ (allocSlot m kind a b c d).k = m.k := by
  rw [allocSlot_ok hm h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- An allocation of a slot that links to no slot keeps the links of chunks. -/
theorem allocSlot_links {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hks : Plain (kindByte kind)) (a b c d : UInt64) (hl : ChunkLinks m.heap m.top.toNat) :
    ChunkLinks (allocSlot m kind a b c d).heap (allocSlot m kind a b c d).top.toNat := by
  refine hl.back (fun c0 hc => (allocSlot_used hm h hks.2.2.2.2.1 a b c d c0).mpr (Or.inl hc))
    fun i c0 _ hi hli => ?_
  have hget := allocSlot_get hm h kind a b c d i
  by_cases e : i = Fresh m 0
  · refine absurd hli (LinksTo.of_plain ?_)
    rw [hget, if_pos e]; exact hks
  · rw [if_neg e] at hget
    refine ⟨?_, (LinksTo.congr hget).mp hli⟩
    by_contra hn
    exact e (allocSlot_above hm h kind a b c d (by omega) hi)

/-! ## The invariants after allocations -/

/-- A symbol after a step whose symbols are slots in use before it, with the arena kept, is the
symbol of the same spelling before it. -/
theorem SymAt.of_used {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hk : Keep φ h t h')
    (ht : t ≤ t')
    (hwf : ∀ i, 1 ≤ i → i < t → kindByte (h[i]!).kind = K_SYMBOL →
      ∃ x, SymAt h t (ref i) i x ∧ ∀ b ∈ x, b < 128)
    (hold : ∀ i, Used h' t' i → kindByte (h'[i]!).kind = K_SYMBOL → Used h t i)
    {i : Nat} {x : Sym} (hx : SymAt h' t' (ref i) i x) : SymAt h t (ref i) i x := by
  have hkb : kindByte (h'[i]!).kind = K_SYMBOL := hx.2.1.kindByte
  have hu := hold i (hx.1.used (by rw [hkb]; decide)) hkb
  obtain ⟨x', hx', -⟩ := hwf i hu.1 hu.2.1 (by rw [← hk.kindByte hu]; exact hkb)
  have : x' = x := SymObj.unique ⟨i, hx'.keep hk ht⟩ ⟨i, hx⟩
  rw [← this]; exact hx'

/-- A map that extends `φ` by places that are no bytes, on slots that were not in use and are in
use after the step, injectively, keeps `MapOk`. -/
theorem MapOk.grow {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} (hφ : MapOk φ h t)
    (hk : Keep ψ h t h') (ht : t ≤ t') (hsub : φ.Sub φ')
    (hnew : ∀ l p, φ' l = some p → φ l = none → ∃ i, p.slot = some i ∧ ¬ Used h t i ∧
      Used h' t' i ∧ ∀ k, p ≠ .byte i k)
    (hinj : ∀ l l' p, φ' l = some p → φ' l' = some p → φ l = none → φ l' = none → l = l') :
    MapOk φ' h' t' := by
  have hold : ∀ l p, φ' l = some p → φ l = some p ∨ φ l = none := fun l p e => by
    cases e' : φ l with
    | none => exact Or.inr rfl
    | some q => rw [hsub l q e'] at e; exact Or.inl (by rw [e])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b p ha hb
    rcases hold a p ha with ha' | ha' <;> rcases hold b p hb with hb' | hb'
    · exact hφ.inj a b p ha' hb'
    · obtain ⟨i, hi, hu, -, -⟩ := hnew b _ hb hb'
      exact absurd (hφ.below a p i ha' hi) hu
    · obtain ⟨i, hi, hu, -, -⟩ := hnew a _ ha ha'
      exact absurd (hφ.below b p i hb' hi) hu
    · exact hinj a b p ha hb ha' hb'
  · intro a p i e hp
    rcases hold a p e with e' | e'
    · exact hk.used (hφ.below a p i e' hp) ht
    · obtain ⟨j, hj, -, hu', -⟩ := hnew a _ e e'
      rw [hp] at hj; cases hj; exact hu'
  · intro a b i f k ha hb
    rcases hold b _ hb with hb' | hb'
    · rcases hold a _ ha with ha' | ha'
      · exact hφ.sep a b i f k ha' hb'
      · obtain ⟨j, hj, hu, -, -⟩ := hnew a _ ha ha'
        have hij : j = i := by simp only [Place.slot, Option.some.injEq] at hj; exact hj.symm
        rw [hij] at hu
        exact hu (hφ.below b _ i hb' rfl)
    · obtain ⟨j, hj, -, -, hnb⟩ := hnew b _ hb hb'
      have hij : j = i := by simp only [Place.slot, Option.some.injEq] at hj; exact hj.symm
      rw [hij] at hnb
      exact hnb k rfl
  · intro p c hp
    exact hsub _ _ (hφ.prims p c hp)

/-- The map stays valid on an arena that keeps every slot in use. -/
theorem MapOk.mono {φ ψ : LocMap} {h h' : Array Slot} {t t' : Nat} (hφ : MapOk φ h t)
    (hk : Keep ψ h t h') (ht : t ≤ t') : MapOk φ h' t' :=
  hφ.grow hk ht (fun _ _ e => e) (fun _ _ e e' => by rw [e] at e'; cases e')
    fun _ _ _ e _ e' => by rw [e] at e'; cases e'

/-- The invariants of evaluation after steps that keep every slot in use, allocate slots that are
no symbols, and extend the map by places on slots that were not in use, each holding
its location's content. -/
theorem EvalOk.ext_core {φ φ' : LocMap} {T : TopRel} {m m' : Machine} {s s' : State}
    (hT : T.Stable) (he : EvalOk φ T m s) (hinv : Inv m') (hlive : m'.status = 0)
    (ht : m.top.toNat ≤ m'.top.toNat)
    (hag : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!)
    (hns : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL)
    (hsy : m'.syms = m.syms) (hlk : ChunkLinks m'.heap m'.top.toNat)
    (hg : Grows φ φ' m.heap m.top.toNat) (hmap : MapOk φ' m'.heap m'.top.toNat)
    (hpre : s.store <+: s'.store) (hglob : s'.globals = s.globals)
    (hnew : ∀ l p, φ' l = some p → φ l = none →
      l < s'.store.length ∧ PlaceVal φ' m'.heap m'.top.toNat T p (s'.read l) ∧
      ∀ i, p.slot = some i → ¬ Used m.heap m.top.toNat i)
    (hold : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none) :
    EvalOk φ' T m' s' := by
  have hk : Keep φ m.heap m.top.toNat m'.heap := keep_of_agree φ hag
  have hback : ∀ i, Used m'.heap m'.top.toNat i → kindByte (m'.heap[i]!).kind = K_SYMBOL →
      Used m.heap m.top.toNat i := fun i hu hkb => by
    by_contra hn; exact hns i ⟨hn, hu⟩ hkb
  have hsym : ∀ i x, SymAt m'.heap m'.top.toNat (ref i) i x →
      SymAt m.heap m.top.toNat (ref i) i x :=
    fun i x hx => SymAt.of_used hk ht he.symsWf hback hx
  refine ⟨hinv, hlive, hmap, ?_, ?_, ?_, ?_, ?_, ?_, hlk, ?_⟩
  · exact StoreRep.grow hT he.store hag hg ht he.map hpre
      fun l p e e' => ⟨(hnew l p e e').1, (hnew l p e e').2.1⟩
  · exact GlobalsRep.grow he.globals hag hg hsym hglob fun l p e e' => (hnew l p e e').2.2
  · intro i j x hi hj; exact he.syms i j x (hsym _ _ hi) (hsym _ _ hj)
  · intro i h1 hi hkb
    have hu := hback i ⟨h1, hi, by rw [hkb]; decide⟩ hkb
    rw [hag i hu] at hkb
    obtain ⟨x, hx, hb⟩ := he.symsWf i h1 hu.2.1 hkb
    exact ⟨x, hx.keep hk ht, hb⟩
  · rw [hsy]; exact he.chain.keep hk ht hback
  · exact he.fresh.grow hk ht hpre hglob hold
  · exact Unassigned.grow he.unassigned hk hsym hpre hglob

theorem State.alloc_prefix (s : State) (v : Val) : s.store <+: (s.alloc v).2.store :=
  ⟨[v], rfl⟩

theorem State.alloc_read (s : State) (v : Val) : (s.alloc v).2.read s.store.length = v := by
  show (s.store ++ [v]).getD s.store.length .undefined = v
  simp

/-- A location of the store's length has no place. -/
theorem StoreRep.none_of_ge {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {l : Loc} (hl : s.store.length ≤ l) : φ l = none := by
  cases e : φ l with
  | none => rfl
  | some q => exact absurd (Nat.lt_of_lt_of_le (hs _ q e).1 hl) (Nat.lt_irrefl _)

/-- The arena of one allocation keeps the invariants of the arena with any map: the shape, the
slots in use, slot 0, the allocated slot that is no symbol, and the links of chunks. -/
theorem allocSlot_core {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hks : Plain (kindByte kind)) (hmk : kind &&& MARKED = 0) (a b c d : UInt64) :
    Inv (allocSlot m kind a b c d) ∧
    m.top.toNat ≤ (allocSlot m kind a b c d).top.toNat ∧
    (∀ i, Used m.heap m.top.toNat i → (allocSlot m kind a b c d).heap[i]! = m.heap[i]!) ∧
    (allocSlot m kind a b c d).heap[0]! = m.heap[0]! ∧
    (∀ i, NewIn m (allocSlot m kind a b c d) i →
      i = Fresh m 0 ∧ kindByte ((allocSlot m kind a b c d).heap[i]!).kind = kindByte kind) ∧
    Used (allocSlot m kind a b c d).heap (allocSlot m kind a b c d).top.toNat (Fresh m 0) := by
  refine ⟨allocSlot_inv hm hmk a b c d, allocSlot_top_le hm _ _ _ _ _,
    fun i hi => allocSlot_get_used hm _ _ _ _ _ hi, allocSlot_zero hm _ _ _ _ _,
    fun i hi => ?_, (allocSlot_used hm h hks.2.2.2.2.1 a b c d _).mpr (Or.inr rfl)⟩
  rcases (allocSlot_used hm h hks.2.2.2.2.1 a b c d i).mp hi.2 with hu | e
  · exact absurd hu hi.1
  · refine ⟨e, ?_⟩
    rw [allocSlot_get hm h, if_pos e]

/-- The slot that an allocation of a plain slot puts in use meets `NewSlot.Ok`. -/
theorem NewSlot.alloc {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hks : Plain (kindByte kind)) (hf : FrameFree kind) (a b c d : UInt64) (i : Nat)
    (hi : NewIn m (allocSlot m kind a b c d) i) :
    NewSlot.Ok (allocSlot m kind a b c d).heap (allocSlot m kind a b c d).top.toNat i := by
  rcases (allocSlot_used hm h hks.2.2.2.2.1 a b c d i).mp hi.2 with hu | e
  · exact absurd hu hi.1
  · have hs : (allocSlot m kind a b c d).heap[i]! = ⟨kind, a, b, c, d⟩ := by
      rw [allocSlot_get hm h, if_pos e]
    exact NewSlot.Ok.of_plain (by rw [hs]; exact hks) (by rw [hs]; exact hf)

theorem NewSlotOk.of_plain {h : Array Slot} {t i : Nat} (hp : Plain (kindByte (h[i]!).kind)) :
    NewSlotOk h t i :=
  ⟨hp.2.2.2.2.2, fun e => (e.elim hp.2.1 hp.2.2.1).elim, fun e => absurd e hp.2.2.1,
    fun e => absurd e hp.1⟩

/-- The facts of the end of steps that allocate one slot of a plain kind, which meets
`NewFrameOk`, and change nothing else of the arena. -/
theorem StepNew.alloc' {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hks : Plain (kindByte kind)) (a b c d : UInt64)
    (hfo : NewFrameOk (allocSlot m kind a b c d).heap (allocSlot m kind a b c d).top.toNat
      (Fresh m 0)) :
    StepNew m (allocSlot m kind a b c d) := by
  have hnew : ∀ i, NewIn m (allocSlot m kind a b c d) i → i = Fresh m 0 := fun i hi =>
    ((allocSlot_used hm h hks.2.2.2.2.1 a b c d i).mp hi.2).resolve_left hi.1
  have hslot : (allocSlot m kind a b c d).heap[Fresh m 0]! = ⟨kind, a, b, c, d⟩ := by
    rw [allocSlot_get hm h, if_pos rfl]
  refine ⟨fun i hi => ?_, fun i hi => by rw [hnew i hi]; exact hfo,
    SymsAssigned.of_kind fun i hu _ => by rw [allocSlot_get_used hm _ _ _ _ _ hu],
    VecPadAll.of_same fun x hx hk => ?_, allocSlot_top_le hm _ _ _ _ _⟩
  · rw [hnew i hi]; exact NewSlotOk.of_plain (by rw [hslot]; exact hks)
  rw [allocSlot_get hm h] at hk ⊢
  by_cases e : x = Fresh m 0
  · rw [if_pos e] at hk
    rcases hk with hk | hk
    · exact absurd hk hks.2.2.2.1
    · exact absurd hk hks.2.2.1
  · rw [if_neg e]
    refine ⟨?_, rfl⟩
    rcases allocSlot_top_cases hm h kind a b c d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The facts of the end of steps that keep the slots in use and put in use frames whose kind words
`FrameFree` admits. -/
theorem StepNew.of_frames {m m' : Machine}
    (hag : ∀ x, Used m.heap m.top.toNat x → m'.heap[x]! = m.heap[x]!)
    (hfr : ∀ i, NewIn m m' i →
      kindByte (m'.heap[i]!).kind = K_FRAME ∧ FrameFree (m'.heap[i]!).kind)
    (hl : ChunkLinks m.heap m.top.toNat) (ht : m.top.toNat ≤ m'.top.toNat) : StepNew m m' :=
  have hn : ∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i := fun i hi =>
    NewSlotOk.of_plain (by rw [(hfr i hi).1]; decide)
  ⟨hn, fun i hi => NewFrameOk.of_free (hfr i hi).2,
    SymsAssigned.of_kind fun i hu _ => by rw [hag i hu], VecPadAll.of_ext hag hn hl, ht⟩

/-- The facts of the end of steps that allocate one slot of a plain kind that `FrameFree` admits
and change nothing else of the arena. -/
theorem StepNew.alloc {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hks : Plain (kindByte kind)) (hf : FrameFree kind) (a b c d : UInt64) :
    StepNew m (allocSlot m kind a b c d) :=
  StepNew.alloc' hm h hks a b c d
    (NewFrameOk.of_free (by rw [allocSlot_get hm h, if_pos rfl]; exact hf))

/-- An allocation of a slot that is no symbol, with one fresh location whose place lies on the new
slot, keeps the invariants of evaluation. -/
theorem EvalOk.alloc {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (h : 0 < room m) (kind a b c d : UInt64)
    (hks : Plain (kindByte kind)) {p : Place} (hp : p.slot = some (Fresh m 0)) {v : Val}
    (hv : PlaceVal (φ.set s.store.length p) (allocSlot m kind a b c d).heap
      (allocSlot m kind a b c d).top.toNat T p v)
    (hmk : kind &&& MARKED = 0 := by decide) :
    EvalOk (φ.set s.store.length p) T (allocSlot m kind a b c d) (s.alloc v).2 := by
  have hm := he.inv
  obtain ⟨hinv, ht, hag, -, hns, hFu⟩ := allocSlot_core hm h hks hmk a b c d
  obtain ⟨hst, hsy, -, -⟩ := allocSlot_regs hm h kind a b c d
  have hlen : φ s.store.length = none := he.store.none_of_ge le_rfl
  have hnew : ∀ l q, φ.set s.store.length p l = some q → φ l = none →
      l = s.store.length ∧ q = p := fun l q e e' => by
    unfold LocMap.set at e
    by_cases hl : l = s.store.length
    · rw [if_pos hl] at e; exact ⟨hl, (Option.some.inj e).symm⟩
    · rw [if_neg hl] at e; rw [e] at e'; cases e'
  have hnb : ∀ k, p ≠ .byte (Fresh m 0) k := by
    rintro k rfl
    obtain ⟨_, _, _, _, hkc, _⟩ := hv
    rw [allocSlot_get hm h, if_pos rfl] at hkc
    exact hks.2.2.2.1 hkc
  refine EvalOk.ext_core hT he hinv (by rw [hst]; exact he.live) ht hag
    (fun i hi => by rw [(hns i hi).2]; exact hks.1) hsy (allocSlot_links hm h hks a b c d he.links)
    (Grows.set_fresh hlen hp (fresh_not_used hm 0))
    (he.map.grow (keep_of_agree φ hag) ht (LocMap.set_sub hlen p)
      (fun l q e e' => by
        obtain ⟨rfl, rfl⟩ := hnew l q e e'
        exact ⟨Fresh m 0, hp, fresh_not_used hm 0, hFu, hnb⟩)
      fun l l' q e e' h1 h2 => by rw [(hnew l q e h1).1, (hnew l' q e' h2).1])
    (State.alloc_prefix s v) rfl ?_ ?_
  · intro l q e e'
    obtain ⟨rfl, rfl⟩ := hnew l q e e'
    refine ⟨by show _ < (s.store ++ [v]).length; simp, by rw [State.alloc_read]; exact hv,
      fun i hi => ?_⟩
    rw [hp] at hi; cases hi; exact fresh_not_used hm 0
  · intro l hl hn
    unfold LocMap.set; rw [if_neg (show l ≠ s.store.length by omega)]; exact hn

/-- A `lambda` expression evaluates to a fresh closure of the current environment (§4.1.4), whose
identity is the new closure slot. -/
theorem eval_lam (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {fs : List Var} {r : Option Var} {body : List Expr} {last : Expr} {ρ : Env}
    {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.lam fs r body last) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.lam fs r body last) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.lam fs r body last) ρ k s)) := by
  obtain ⟨hmode, hcode, henv, hk, he⟩ := hc
  have hcode0 := hcode
  obtain ⟨N, _, hcr⟩ := hcode0
  cases hcr with
  | @lam _ _ i _ _ _ _ hat _ _ _ _ =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_LAMBDA := hat.sub_eq
    have hstep : evalStep m = returnVal (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0)
        (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).val := by
      unfold evalStep; simp only [hslot, hsub]; simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA]
    refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep]
    have hm := he.inv
    have hsc : stepCost pc (.eval (.lam fs r body last) ρ k s) = 8 := rfl
    by_cases h : 0 < room m
    · have hlenφ : φ s.store.length = none := he.store.none_of_ge le_rfl
      have hg := Grows.set_fresh (h := m.heap) (t := m.top.toNat) hlenφ
        (p := .obj (Fresh m 0)) rfl (fresh_not_used hm 0)
      have hka := keep_alloc (φ.set s.store.length (.obj (Fresh m 0))) hm (mkKind K_CLOSURE 0 0)
        m.x m.env 0 0
      have htop := allocSlot_top_le hm (mkKind K_CLOSURE 0 0) m.x m.env 0 0
      have hev := EvalOk.alloc hT he h (mkKind K_CLOSURE 0 0) m.x m.env 0 0 (by decide)
        (p := .obj (Fresh m 0)) rfl (v := .unspecified) trivial
      have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
          T (φ.set s.store.length (.obj (Fresh m 0)))
            (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).heap
            (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).top.toNat w pending rest :=
        fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka hg htop hr
      have hslot' := allocSlot_get hm h (mkKind K_CLOSURE 0 0) m.x m.env 0 0 (Fresh m 0)
      rw [if_pos rfl] at hslot'
      have hFt := fresh_lt_allocSlot_top hm h (mkKind K_CLOSURE 0 0) m.x m.env 0 0
      have hF24 : Fresh m 0 < 2 ^ 24 := fresh_lt24 hm h
      refine ⟨φ.set s.store.length (.obj (Fresh m 0)), hg, hka, ?_, Or.inr ⟨?_, ?_,
        (StepNew.alloc hm h (by decide) (FrameFree.of_kind (by decide)) _ _ _ _).congr rfl rfl⟩⟩
      · show EvalRegs m { allocSlot m _ _ _ _ _ with val := _, mode := RETURN }
        rw [allocSlot_ok hm h]; exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, ?_, ?_, ?_⟩
        · show ValRep _ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T
            (allocSlot m _ _ _ _ _).val _
          rw [allocSlot_val hm h]
          refine .closure ⟨rfl, fresh_pos hm 0, hFt, hF24⟩ (by rw [hslot']) ?_ ?_ ?_
          · show φ.set s.store.length _ s.store.length = _
            unfold LocMap.set; rw [if_pos rfl]
          · rw [hslot']
            exact hcode.keep hka hg.1 htop
          · rw [hslot']
            exact henv.keep hka hg.1 htop
        · show KontRep _ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T
            (allocSlot m _ _ _ _ _).k k
          rw [(allocSlot_regs hm h (mkKind K_CLOSURE 0 0) m.x m.env 0 0).2.2.2]
          exact hk.keep hT' hka hg htop
        · exact hev.of_regs _ _
      · show room m ≤ room (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0) + _
        rw [allocSlot_room hm h, hsc]; omega
    · have hf : allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0 =
          { m with status := S_SPACE, detail := 0, mode := DONE } := by
        rw [allocSlot_full hm (by omega), fail_eq he.live]
      rw [hf]
      refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      rw [hsc]; omega

/-! ## Variables -/

/-- `UNDEF` is the word of the undefined value alone. -/
theorem ValRep.eq_undef {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : w = UNDEF ↔ v = .undefined := by
  have hc := hv.class
  constructor
  · intro e
    cases hv with
    | undefined => rfl
    | bool b => cases b <;> exact absurd e (by decide)
    | nil => exact absurd e (by decide)
    | unspecified => exact absurd e (by decide)
    | eof => exact absurd e (by decide)
    | _ =>
      exfalso
      have h1 := hc.1
      rw [e] at h1
      exact absurd h1 (by simp only [valTag]; decide)
  · rintro rfl; cases hv; rfl

/-- `UNBOUND` is the word of no value. -/
theorem ValRep.ne_unbound {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : w ≠ UNBOUND := by
  have hc := hv.class
  intro e
  cases hv with
  | bool b => cases b <;> exact absurd e (by decide)
  | nil => exact absurd e (by decide)
  | unspecified => exact absurd e (by decide)
  | undefined => exact absurd e (by decide)
  | eof => exact absurd e (by decide)
  | _ =>
    have h1 := hc.1
    rw [e] at h1
    exact absurd h1 (by simp only [valTag]; decide)

/-- A step that signals a run-time error without touching the arena. -/
theorem stepEnd_error {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine}
    {c : Config} (he : EvalOk φ T m s)
    (e : RunError) (detail : UInt64)
    (hd : ∀ y, e = .unbound y → SymObj m.heap m.top.toNat detail y) :
    StepEnd pc T φ m (runError m (errEntry e) detail) c (.fault (.error e)) := by
  have hf : runError m (errEntry e) detail =
      { m with status := S_ERROR + errEntry e, detail := detail, mode := DONE } :=
    fail_eq he.live _ _
  rw [hf]
  exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨⟨rfl, hd⟩, by show room m ≤ room m + _; omega,
      StepNew.of_eq rfl rfl⟩⟩

theorem step_var (x : Var) (ρ : Env) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum (.eval (.var x) ρ k s) =
      match Demos.Scheme.Semantics.varLoc ρ s x with
      | some l => match s.read l with
        | .undefined => .fault (.error .undefinedVariable)
        | v => .ret v k s
      | none => .fault (Demos.Scheme.Semantics.unboundError x) := rfl

/-- The value at a location whose place holds the word `w`: the undefined value is an error, and
any other value returns. -/
theorem stepEnd_read {pc : Prim → List Val → State → Nat}
    {T : TopRel} {φ : LocMap} {m : Machine} {c : Config} {k : List Frame}
    {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k) (he : EvalOk φ T m s) {w : UInt64}
    {l : Loc} (hw : ValRep φ m.heap m.top.toNat T w (s.read l)) {c' : Config}
    (h1 : s.read l = .undefined → c' = .fault (.error .undefinedVariable))
    (h2 : s.read l ≠ .undefined → c' = .ret (s.read l) k s) :
    StepEnd pc T φ m (if w == UNDEF then runError m M_UNDEFINED 0 else returnVal m w) c c' := by
  by_cases hu : s.read l = .undefined
  · have : (w == UNDEF) = true := by rw [beq_iff_eq]; exact hw.eq_undef.mpr hu
    rw [this, if_pos rfl, h1 hu]
    exact stepEnd_error he .undefinedVariable 0 (fun _ h => nomatch h)
  · have : (w == UNDEF) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hu (hw.eq_undef.mp h)
    rw [this, if_neg (by decide), h2 hu]
    exact stepEnd_ret hk he hw

/-- A variable returns the value of its location: a variable of a `lambda` through the cell at its
lexical address, and a top-level variable through its symbol, unbound or undefined an error
(§4.1.1). -/
theorem eval_var (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {x : Var} {ρ : Env} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.eval (.var x) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.var x) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.var x) ρ k s)) := by
  obtain ⟨hmode, ⟨N, _, hcode⟩, henv, hk, he⟩ := hc
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_EVAL names src hmode, step_var]
  cases hcode with
  | @lref _ _ i _ n hat ha hn24 hsi =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_LREF := hat.sub_eq
    obtain ⟨j, l, hcell, hlk, hpl, _, hjt, hj24⟩ := henv.cellAt hn24 hsi
    have hfa : fa m.heap (cellAt m.heap m.env (m.heap[i]!).a) = (m.heap[j]!).a := by
      rw [ha, hcell]; unfold fa; rw [slotAt_ref _ (by omega)]
    have hstep : evalStep m = if (m.heap[j]!).a == UNDEF then runError m M_UNDEFINED 0
        else returnVal m (m.heap[j]!).a := by
      unfold evalStep; simp only [hslot, hsub, hfa]; simp [C_CONST, C_LREF]
    rw [hstep]
    have hvl : Demos.Scheme.Semantics.varLoc ρ s x = some l := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    exact stepEnd_read hk he (he.store l _ hpl).2 (fun hu => by simp only [hu])
      (fun hu => by split <;> simp_all)
  | @gref _ _ i y hat hsym hsi =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_GREF := hat.sub_eq
    obtain ⟨j, hj⟩ := hsym
    have hjt : SymAt m.heap m.top.toNat (ref j) j y := by rw [← hj.1.1]; exact hj
    have hfb : fb m.heap (m.heap[i]!).a = (m.heap[j]!).b := by
      rw [hj.1.1]; unfold fb; rw [slotAt_ref _ hj.1.lt]
    have hlk : ρ.lookup (.id y) = none := by
      have := scopeIndex_map_lookup (.id y) ρ
      rw [hsi] at this
      cases e : ρ.lookup (.id y) with
      | none => rfl
      | some _ => rw [e] at this; cases this
    have hvl : Demos.Scheme.Semantics.varLoc ρ s (.id y) = s.global y := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    rcases he.globals j y hjt with ⟨hb, hn, _⟩ | ⟨l, hl, hpl⟩
    · have hstep : evalStep m = runError m M_UNBOUND (m.heap[i]!).a := by
        unfold evalStep; simp only [hslot, hsub, hfb, hb]; simp [C_CONST, C_LREF, C_GREF]
      rw [hstep, hn]
      exact stepEnd_error he (.unbound y) _ fun y' e => by
        cases e; rw [hj.1.1]; exact ⟨j, hjt⟩
    · have hw := (he.store l _ hpl).2
      have hnu : ((m.heap[j]!).b == UNBOUND) = false := by
        rw [beq_eq_false_iff_ne]; exact hw.ne_unbound
      have hstep : evalStep m = if (m.heap[j]!).b == UNDEF then runError m M_UNDEFINED 0
          else returnVal m (m.heap[j]!).b := by
        unfold evalStep; simp only [hslot, hsub, hfb, hnu]; simp [C_CONST, C_LREF, C_GREF]
      rw [hstep, hl]
      exact stepEnd_read hk he hw (fun hu => by simp only [hu])
        (fun hu => by split <;> simp_all)

end Demos.Scheme.Refinement
