module

public import Demos.Scheme.Refinement.EvalSpec
public import Demos.Scheme.Refinement.Collect

@[expose] public section

/-! The relations of the evaluator across a collection (part G6 of the plan).

`GcRun m ys m'` states that `m'` is a collection of `m` whose chain of interned symbols is `ys`.  A
word is live (`LiveW`) when every slot in use that it refers to is live; the registers of
`rootWords` and every traced field of a live slot are live words.  A live slot that is no symbol
keeps its kind word and its four fields, and a live symbol its kind word and its fields `a`, `b`,
and `d`.  `Restricts m ys φ φ'` states that the map `φ'` is `φ` on the places of live slots that the
collection keeps, a traced field, a byte, or the identity of a live slot, and on the identities of
the standard procedures.

Each relation transfers forward from a live word, from the arena of `m` and the map `φ` to the arena
of `m'` and the map `φ'`: every slot that a clause names has a kind other than 0 and is reached from
the word, so it is live, and every field that a clause reads as a reference is traced for its kind.
A symbol in use in `m'` is live, so `SymAt` also transfers backward, and with it the uniqueness of
symbols, the top-level environment, and the chain of interned symbols.  `evalOk` states the
invariants of evaluation after the collection, and `configRep` the representation of a configuration
of the evaluator. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault)

namespace GcRel

/-! ## Traced fields -/

theorem tracedFields_congr {w w' : UInt64} (hk : kindByte w = kindByte w')
    (hs : subOf w = subOf w') : tracedFields w = tracedFields w' := by
  simp only [tracedFields, hk, hs]

/-- The traced fields of the kind word `mkKind k s n` do not depend on the count `n`. -/
theorem traced_mkKind {k s n : UInt64} {f : Fin 4} (hk : k < 256) (hs : s < 256)
    (h : tracedFields (mkKind k s 0) &&& tracedBit f ≠ 0) : Traced (mkKind k s n) f := by
  have hs' : s < 65536 := by have : s.toNat < 256 := hs; show s.toNat < 65536; omega
  have hk' : k < 65536 := by have : k.toNat < 256 := hk; show k.toNat < 65536; omega
  unfold Traced
  rw [tracedFields_congr (w' := mkKind k s 0)
    (by rw [kindByte_mkKind hk hs', kindByte_mkKind hk hs'])
    (by rw [subOf_mkKind hk' hs, subOf_mkKind hk' hs])]
  exact h

theorem tracedFields_three {w : UInt64}
    (hk : kindByte w = K_PAIR ∨ kindByte w = K_SYMBOL ∨ kindByte w = K_CELL ∨
      kindByte w = K_CLOSURE) : tracedFields w = 3 := by
  have hc : (kindByte w == K_PAIR || kindByte w == K_SYMBOL || kindByte w == K_CELL ||
      kindByte w == K_CLOSURE) = true := by
    rcases hk with h | h | h | h <;> rw [h] <;> decide
  simp only [tracedFields, hc, ↓reduceIte]

/-- Fields `a` and `b` of a pair, a symbol, a cell, or a closure are traced. -/
theorem traced_three {w : UInt64}
    (hk : kindByte w = K_PAIR ∨ kindByte w = K_SYMBOL ∨ kindByte w = K_CELL ∨
      kindByte w = K_CLOSURE) {f : Fin 4} (hf : f.val < 2) : Traced w f := by
  unfold Traced; rw [tracedFields_three hk]; revert hf; revert f; decide

/-- Field `c` of a symbol is not traced. -/
theorem not_traced_sym {w : UInt64} (hk : kindByte w = K_SYMBOL) : ¬ Traced w 2 := by
  unfold Traced; rw [tracedFields_three (Or.inr (Or.inl hk))]; decide

/-- Field `b` of a string or a vector is traced. -/
theorem traced_text {w : UInt64} (hk : kindByte w = K_STRING ∨ kindByte w = K_VECTOR) :
    Traced w 1 := by
  unfold Traced
  rcases hk with h | h <;> simp +decide only [tracedFields, h, ↓reduceIte]

theorem tracedFields_chunk {w : UInt64} (hk : kindByte w = K_CHUNK) :
    tracedFields w = if subOf w == CH_BYTES then 1 else 15 := by
  simp +decide only [tracedFields, hk, ↓reduceIte]

/-- Field `a` of a chunk, its link, is traced. -/
theorem traced_chunk {w : UInt64} (hk : kindByte w = K_CHUNK) : Traced w 0 := by
  unfold Traced
  rw [tracedFields_chunk hk]
  split <;> decide

/-- Every field of a chunk of a vector is traced. -/
theorem traced_values {mu : Bool} {kind : UInt64} (hk : chunkOk CH_VALUES mu kind) (f : Fin 4) :
    Traced kind f := by
  unfold Traced
  cases mu <;> (rw [hk]; revert f; decide)

/-! ## A collection -/

/-- The word `w` is live: every slot in use that it refers to is live. -/
def LiveW (m : Machine) (ys : List Nat) (w : UInt64) : Prop :=
  ∀ j, PointsTo m.heap m.top.toNat w j → Live m ys j

/-- `m'` is a collection of `m`, whose chain of interned symbols `ys` holds symbols. -/
structure GcRun (m : Machine) (ys : List Nat) (m' : Machine) : Prop where
  pre : GcPre m ys
  col : Collected m ys m'
  sym : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL

/-- The map `φ'` is `φ` on the places that a collection of `m` keeps: a traced field, a byte, or the
identity of a live slot, and the identity of a standard procedure. -/
structure Restricts (m : Machine) (ys : List Nat) (φ φ' : LocMap) : Prop where
  sub : LocMap.Sub φ' φ
  field : ∀ l i f, φ l = some (.field i f) → Live m ys i → Traced (m.heap[i]!).kind f →
    φ' l = some (.field i f)
  byte : ∀ l i k, φ l = some (.byte i k) → Live m ys i → φ' l = some (.byte i k)
  obj : ∀ l i, φ l = some (.obj i) → Live m ys i → φ' l = some (.obj i)
  prim : ∀ l c, φ l = some (.prim c) → φ' l = some (.prim c)
  live : ∀ l p i, φ' l = some p → p.slot = some i → Live m ys i
  traced : ∀ l i f, φ' l = some (.field i f) → Traced (m.heap[i]!).kind f

theorem Restricts.untouched {m : Machine} {ys : List Nat} {φ φ' : LocMap}
    (R : Restricts m ys φ φ') {i : Nat} {f : Fin 4} (hu : ¬ Touch φ i f) : ¬ Touch φ' i f := by
  rintro ⟨l, hl | ⟨k, hk, hk'⟩⟩
  · exact hu ⟨l, Or.inl (R.sub _ _ hl)⟩
  · exact hu ⟨l, Or.inr ⟨k, R.sub _ _ hk, hk'⟩⟩

/-- A register of the roots is a live word. -/
theorem liveW_root {m : Machine} {ys : List Nat} {w : UInt64} (hw : w ∈ rootWords m) :
    LiveW m ys w :=
  fun j hj => ⟨j, Or.inl ⟨w, hw, hj⟩, .refl j⟩

/-- An object in use that a live word refers to is live. -/
theorem live_of_obj {m : Machine} {ys : List Nat} {w : UInt64} {i : Nat}
    (ho : Obj m.top.toNat w i) (hk : kindByte (m.heap[i]!).kind ≠ 0) (hw : LiveW m ys w) :
    Live m ys i :=
  hw i ⟨ho.1, ho.2.1, ho.2.2.1, hk⟩

theorem linked_of_symList {h : Array Slot} {t : Nat} :
    ∀ {w : UInt64} {is : List Nat}, SymList h t w is → Linked h t Slot.c w is
  | _, [], hl => hl
  | _, _ :: _, ⟨ho, _, hr⟩ => ⟨ho.1, ho.2.1, ho.2.2.1, linked_of_symList hr⟩

theorem symList_kinds {h : Array Slot} {t : Nat} :
    ∀ {w : UInt64} {is : List Nat}, SymList h t w is → ∀ i ∈ is, kindByte (h[i]!).kind = K_SYMBOL
  | _, [], _, _, hi => absurd hi List.not_mem_nil
  | _, _ :: _, ⟨_, hk, hr⟩, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hk
    · exact symList_kinds hr i hi

theorem symList_of_linked {h : Array Slot} {t : Nat} (ht : t ≤ 2 ^ 24) :
    ∀ {w : UInt64} {is : List Nat}, Linked h t Slot.c w is →
      (∀ i ∈ is, kindByte (h[i]!).kind = K_SYMBOL) → SymList h t w is
  | _, [], hl, _ => hl
  | _, i :: _, ⟨e, h1, h2, hr⟩, hk =>
    ⟨⟨e, h1, h2, by omega⟩, hk i List.mem_cons_self,
      symList_of_linked ht hr fun j hj => hk j (List.mem_cons_of_mem _ hj)⟩

/-- The machine before a collection, from the invariants of evaluation. -/
theorem gcPre {m : Machine} {ys : List Nat} (hm : Inv m)
    (hl : SymList m.heap m.top.toNat m.syms ys) : GcPre m ys :=
  ⟨hm.size, hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.outCap_le, hm.unmarked,
    linked_of_symList hl⟩

/-- With the invariants of evaluation, the chain `ys` of `GcPre` is the chain of `SymChain`: its
members are symbols, and it holds every symbol from 1 below `top`. -/
theorem chain_of_evalOk {φ : LocMap} {T : TopRel} {m : Machine} {s : State} {ys : List Nat}
    (hok : EvalOk φ T m s) (hp : GcPre m ys) :
    (∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) ∧
      ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL → i ∈ ys := by
  obtain ⟨is, hl, -, hall⟩ := hok.chain
  obtain rfl : is = ys := Linked.unique hok.inv.top_le61 (linked_of_symList hl) hp.syms
  exact ⟨symList_kinds hl, hall⟩

/-! ## The configurations at a collection -/

theorem no_halt {φ : LocMap} {T : TopRel} {m : Machine} {v : Val} {s : State}
    (hc : ConfigRep φ T m (.halt v s)) (hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) :
    False := by
  have h := hc.1
  rcases hb with e | e | e <;> rw [e] at h <;> exact absurd h (by decide)

theorem no_fault {m : Machine} {f : Fault} (hc : FaultRep m f) (hs : m.status = 0) : False := by
  cases f with
  | read e p => exact hc
  | «syntax» e => exact hc.1 hs
  | error e =>
    have h := hc.1
    rw [hs] at h
    cases e <;> exact absurd h (by simp only [errEntry]; decide)
  | restriction r =>
    have h : m.status = S_RESTRICTION + restrEntry r := hc
    rw [hs] at h
    cases r <;> exact absurd h (by simp only [restrEntry]; decide)

/-- A machine of the evaluator's modes without a decided outcome that represents a configuration
holds the invariants of evaluation. -/
theorem evalOk_of {φ : LocMap} {T : TopRel} {m : Machine} {c : Config} (hc : ConfigRep φ T m c)
    (hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) (hs : m.status = 0) :
    ∃ s, EvalOk φ T m s := by
  cases c with
  | eval _ _ _ s => exact ⟨s, hc.2.2.2.2⟩
  | apply _ _ _ s => exact ⟨s, hc.2.2.2.2.2.2⟩
  | ret _ _ s => exact ⟨s, hc.2.2.2⟩
  | halt v s => exact (no_halt hc hb).elim
  | fault f => exact (no_fault hc hs).elim

/-- A machine that represents a configuration of a rule of the evaluator has no decided outcome, is
in one of the evaluator's modes, and has the shape `Inv`. -/
theorem evalRule_state {φ : LocMap} {T : TopRel} {m : Machine} {c : Config}
    (hc : ConfigRep φ T m c) (hr : EvalRule c) :
    m.status = 0 ∧ (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) ∧ Inv m := by
  cases c with
  | eval _ _ _ _ => exact ⟨hc.2.2.2.2.live, Or.inl hc.1, hc.2.2.2.2.inv⟩
  | apply _ _ _ _ => exact ⟨hc.2.2.2.2.2.2.live, Or.inr (Or.inr hc.1), hc.2.2.2.2.2.2.inv⟩
  | ret _ _ _ => exact ⟨hc.2.2.2.live, Or.inr (Or.inl hc.1), hc.2.2.2.inv⟩
  | halt _ _ => exact False.elim hr
  | fault _ => exact False.elim hr

/-! ## The registers after a collection -/

section Regs

variable {m m' : Machine} {ys : List Nat} (hC : Collected m ys m')

include hC

theorem top_eq : m'.top = m.top := by rw [hC.regs]
theorem cap_eq : m'.cap = m.cap := by rw [hC.regs]
theorem mode_eq : m'.mode = m.mode := by rw [hC.regs]
theorem status_eq : m'.status = m.status := by rw [hC.regs]
theorem x_eq : m'.x = m.x := by rw [hC.regs]
theorem env_eq : m'.env = m.env := by rw [hC.regs]
theorem val_eq : m'.val = m.val := by rw [hC.regs]
theorem args_eq : m'.args = m.args := by rw [hC.regs]
theorem nargs_eq : m'.nargs = m.nargs := by rw [hC.regs]
theorem k_eq : m'.k = m.k := by rw [hC.regs]
theorem outLen_eq : m'.outLen = m.outLen := by rw [hC.regs]
theorem outCap_eq : m'.outCap = m.outCap := by rw [hC.regs]
theorem outMark_eq : m'.outMark = m.outMark := by rw [hC.regs]
theorem host_eq : m'.host = m.host := by rw [hC.regs]
theorem flags_eq : m'.flags = m.flags := by rw [hC.regs]
theorem pos_eq : m'.pos = m.pos := by rw [hC.regs]

end Regs

namespace GcRun

variable {m m' : Machine} {ys : List Nat}

/-! ## Slots after a collection -/

/-- A live slot that is no symbol keeps its kind word and its fields. -/
theorem same (G : GcRun m ys m') {i : Nat} (hl : Live m ys i)
    (hs : kindByte (m.heap[i]!).kind ≠ K_SYMBOL) : m'.heap[i]! = m.heap[i]! := by
  obtain ⟨hk, ha, hb, hd, hc⟩ := G.col.kept i hl
  exact slot_ext hk ha hb (hc fun hy => hs (G.sym i hy)) hd

/-- A traced field of a live slot is a live word. -/
theorem fieldW (G : GcRun m ys m') {i : Nat} {f : Fin 4} (hl : Live m ys i)
    (ht : Traced (m.heap[i]!).kind f) : LiveW m ys ((m.heap[i]!).field f) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := hl.use G.pre
  exact live_edge hl ⟨h1, h2, h3, f, ht, hj⟩

/-- A traced field of a live slot keeps its word. -/
theorem field_eq (G : GcRun m ys m') {i : Nat} {f : Fin 4} (hl : Live m ys i)
    (ht : Traced (m.heap[i]!).kind f) : (m'.heap[i]!).field f = (m.heap[i]!).field f := by
  obtain ⟨-, ha, hb, hd, hc⟩ := G.col.kept i hl
  match f, ht with
  | 0, _ => exact ha
  | 1, _ => exact hb
  | 2, ht =>
    by_cases hy : i ∈ ys
    · exact absurd ht (not_traced_sym (G.sym i hy))
    · exact hc hy
  | 3, _ => exact hd

/-- A live slot is in use after the collection. -/
theorem used (G : GcRun m ys m') {i : Nat} (hl : Live m ys i) : Used m'.heap m.top.toNat i := by
  obtain ⟨h1, h2, _⟩ := hl.use G.pre
  exact ⟨h1, h2, (G.col.inUse i h1 h2).mpr hl⟩

/-- A slot in use after the collection is live. -/
theorem live_of_used (G : GcRun m ys m') {i : Nat} (hu : Used m'.heap m.top.toNat i) :
    Live m ys i :=
  (G.col.inUse i hu.1 hu.2.1).mp hu.2.2

/-- The word of a live slot is live. -/
theorem refW (G : GcRun m ys m') {i : Nat} (hl : Live m ys i) : LiveW m ys (ref i) := by
  intro j hj
  have hi := (hl.use G.pre).2.1
  have ht := G.pre.top_le'
  have hj' := hj.2.2.1
  rw [← (ref_inj (by omega) (by omega)).mp hj.1]
  exact hl

/-! ## Chunks, strings, vectors, and symbols -/

theorem chunkList (G : GcRun m ys m') {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList m.heap m.top.toNat ok c cs → LiveW m ys c →
      ChunkList m'.heap m.top.toNat ok c cs ∧ ∀ k ∈ cs, Live m ys k ∧ m'.heap[k]! = m.heap[k]!
  | _, [], _, _ => ⟨trivial, fun _ hk => absurd hk List.not_mem_nil⟩
  | _, _ :: _, ⟨ho, hkb, hok, hrest⟩, hw => by
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    obtain ⟨hr, hs⟩ := G.chunkList hrest (G.fieldW hl (traced_chunk hkb))
    refine ⟨⟨ho, by rw [e]; exact hkb, by rw [e]; exact hok, by rw [e]; exact hr⟩, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨hl, e⟩
    · exact hs k hk

theorem payload_eq {h h' : Array Slot} {cs : List Nat} (he : ∀ k ∈ cs, h'[k]! = h[k]!) {j : Nat}
    (hj : j < 3 * cs.length) : payload h' cs j = payload h cs j := by
  have hmem : cs[j / 3]! ∈ cs := by
    rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
  unfold payload; rw [he _ hmem]

theorem strBytes {h h' : Array Slot} {cs : List Nat} {bs : List UInt8} (hb : StrBytes h cs bs)
    (he : ∀ k ∈ cs, h'[k]! = h[k]!) : StrBytes h' cs bs := fun j hj => by
  rw [payload_eq he hj]; exact hb j hj

theorem strShape (G : GcRun m ys m') {mu : Bool} {w : UInt64} {i n : Nat} {cs : List Nat}
    (hs : StrShape m.heap m.top.toNat mu w i n cs) (hw : LiveW m ys w) :
    StrShape m'.heap m.top.toNat mu w i n cs ∧ Live m ys i ∧
      ∀ k ∈ cs, Live m ys k ∧ m'.heap[k]! = m.heap[k]! := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have hkb : kindByte (m.heap[i]!).kind = K_STRING := by
    rw [hkind]; exact kindByte_flagged _ _ (by decide)
  have hl := live_of_obj ho (by rw [hkb]; decide) hw
  have e := G.same hl (by rw [hkb]; decide)
  obtain ⟨hcl', hcs⟩ := G.chunkList hcl (G.fieldW hl (traced_text (Or.inl hkb)))
  exact ⟨⟨ho, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩, hl,
    hcs⟩

theorem vecShape (G : GcRun m ys m') {mu : Bool} {w : UInt64} {i n : Nat} {cs : List Nat}
    (hs : VecShape m.heap m.top.toNat mu w i n cs) (hw : LiveW m ys w) :
    VecShape m'.heap m.top.toNat mu w i n cs ∧ Live m ys i ∧
      ∀ k ∈ cs, Live m ys k ∧ m'.heap[k]! = m.heap[k]! := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have hkb : kindByte (m.heap[i]!).kind = K_VECTOR := by
    rw [hkind]; exact kindByte_flagged _ _ (by decide)
  have hl := live_of_obj ho (by rw [hkb]; decide) hw
  have e := G.same hl (by rw [hkb]; decide)
  obtain ⟨hcl', hcs⟩ := G.chunkList hcl (G.fieldW hl (traced_text (Or.inr hkb)))
  exact ⟨⟨ho, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩, hl,
    hcs⟩

/-- The chunk of element `j` of a vector and its kind word. -/
theorem vec_chunk {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat} {cs : List Nat}
    (hs : VecShape h t mu w i n cs) {j : Nat} (hj : j < n) :
    cs[j / 3]! ∈ cs ∧ chunkOk CH_VALUES mu (h[cs[j / 3]!]!).kind := by
  have hlen := hs.2.2.2.2.1
  have hmem : cs[j / 3]! ∈ cs := by
    rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
  exact ⟨hmem, (ChunkList.below hs.2.2.2.2.2 _ hmem).2⟩

theorem symAt (G : GcRun m ys m') {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt m.heap m.top.toNat w i s) (hw : LiveW m ys w) :
    SymAt m'.heap m.top.toNat w i s ∧ Live m ys i := by
  obtain ⟨ho, hkind, j, cs, hstr, hbytes⟩ := hs
  have hkb := hkind.kindByte
  have hl := live_of_obj ho (by rw [hkb]; decide) hw
  obtain ⟨hk, ha, -, -, -⟩ := G.col.kept i hl
  obtain ⟨hstr', -, hcs⟩ :=
    G.strShape hstr (G.fieldW hl (traced_three (Or.inr (Or.inl hkb)) (f := 0) (by decide)))
  exact ⟨⟨ho, by rw [hk]; exact hkind, j, cs, by rw [ha]; exact hstr',
    strBytes hbytes fun k hk => (hcs k hk).2⟩, hl⟩

theorem symObj (G : GcRun m ys m') {w : UInt64} {s : Sym}
    (hs : SymObj m.heap m.top.toNat w s) (hw : LiveW m ys w) : SymObj m'.heap m.top.toNat w s :=
  let ⟨i, hi⟩ := hs; ⟨i, (G.symAt hi hw).1⟩

/-- A symbol after the collection is a live symbol before it. -/
theorem symAt_back (G : GcRun m ys m') {w : UInt64} {i : Nat} {x : Sym}
    (hs : SymAt m'.heap m.top.toNat w i x) : SymAt m.heap m.top.toNat w i x ∧ Live m ys i := by
  have hl := G.live_of_used hs.used
  obtain ⟨hk, ha, -, -, -⟩ := G.col.kept i hl
  refine ⟨SymAt.transfer hs ⟨hs.1.2.2.1, ha.symm, by rw [← hk]; exact hs.2.1⟩ fun k hu hks => ?_,
    hl⟩
  have hlk := G.live_of_used hu
  have hkk := (G.col.kept k hlk).1
  refine ⟨hu.2.1, (G.same hlk ?_).symm⟩
  rw [← hkk]
  rcases hks with h | h
  · rw [h]; decide
  · rw [h]; decide

theorem datumRep (G : GcRun m ys m') {w : UInt64} {d : Datum}
    (hd : DatumRep m.heap m.top.toNat w d) : LiveW m ys w → DatumRep m'.heap m.top.toNat w d := by
  induction hd with
  | bool b => exact fun _ => .bool b
  | int h1 h2 => exact fun _ => .int h1 h2
  | char hc => exact fun _ => .char hc
  | nil => exact fun _ => .nil
  | sym hs => exact fun hw => .sym (G.symObj hs hw)
  | str hs hb =>
    intro hw
    obtain ⟨hs', -, hcs⟩ := G.strShape hs hw
    exact .str hs' (strBytes hb fun k hk => (hcs k hk).2)
  | @pair w i n a d ho hkind _ _ iha ihd =>
    intro hw
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    refine .pair ho (by rw [e]; exact hkind) ?_ ?_
    · rw [e]; exact iha (G.fieldW hl (traced_three (Or.inl hkb) (f := 0) (by decide)))
    · rw [e]; exact ihd (G.fieldW hl (traced_three (Or.inl hkb) (f := 1) (by decide)))
  | @vec w i cs es hs _ ih =>
    intro hw
    obtain ⟨hs', -, hcs⟩ := G.vecShape hs hw
    refine .vec hs' fun j hj => ?_
    have hj' : j < 3 * cs.length := by have := hs.2.2.2.2.1; omega
    rw [payload_eq (fun k hk => (hcs k hk).2) hj']
    obtain ⟨hmem, hok⟩ := vec_chunk hs hj
    exact ih j hj (G.fieldW (hcs _ hmem).1 (traced_values hok _))

/-! ## Environments and code -/

variable {φ φ' : LocMap}

theorem envRep (G : GcRun m ys m') (R : Restricts m ys φ φ') {w : UInt64} {ρ : Env}
    (he : EnvRep φ m.heap m.top.toNat w ρ) : LiveW m ys w →
      EnvRep φ' m'.heap m.top.toNat w ρ := by
  induction he with
  | nil => exact fun _ => .nil
  | @cons w i x l ρ ho hkind hl _ ih =>
    intro hw
    have hkb : kindByte (m.heap[i]!).kind = K_CELL := by rw [hkind]; decide
    have hlv := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hlv (by rw [hkb]; decide)
    refine .cons ho (by rw [e]; exact hkind)
      (R.field _ _ _ hl hlv (traced_three (Or.inr (Or.inr (Or.inl hkb))) (by decide))) ?_
    rw [e]; exact ih (G.fieldW hlv (traced_three (Or.inr (Or.inr (Or.inl hkb))) (f := 1) (by decide)))

theorem runConst (G : GcRun m ys m') (R : Restricts m ys φ φ') {i : Nat} {w : UInt64}
    {k : Const} (hl : Live m ys i) (htr : Traced (m.heap[i]!).kind 0) (hw : LiveW m ys w)
    (hc : RunConst φ m.heap m.top.toNat i w k) : RunConst φ' m'.heap m.top.toNat i w k := by
  cases k with
  | datum d => exact ⟨hc.1, G.datumRep hc.2 hw⟩
  | lit l => exact R.field _ _ _ hc hl htr
  | undefined => exact hc
  | unspecified => exact hc
  | prim p => exact hc

/-- A code node that a live word refers to: it is live, keeps its slot, and its traced fields are
live words. -/
theorem codeAt (G : GcRun m ys m') {N : Nat → Prop} (hN : ∀ i, N i → i < m.top.toNat)
    {w : UInt64} {i : Nat} {sub : UInt64} (hc : CodeAt m.heap N w i sub) (hsub : sub < 256)
    (hw : LiveW m ys w) :
    CodeAt m'.heap N w i sub ∧ m'.heap[i]! = m.heap[i]! ∧ Live m ys i ∧
      ∀ f, tracedFields (mkKind K_CODE sub 0) &&& tracedBit f ≠ 0 →
        Traced (m.heap[i]!).kind f ∧ LiveW m ys ((m.heap[i]!).field f) := by
  obtain ⟨hwi, h1, hNi, h24, n, hn⟩ := hc
  have hkb : kindByte (m.heap[i]!).kind = K_CODE := by
    rw [hn]; exact kindByte_mkKind (by decide) (by
      have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega)
  have hl := live_of_obj ⟨hwi, h1, hN i hNi, h24⟩ (by rw [hkb]; decide) hw
  have e := G.same hl (by rw [hkb]; decide)
  refine ⟨⟨hwi, h1, hNi, h24, n, by rw [e]; exact hn⟩, e, hl, fun f hf => ?_⟩
  have ht : Traced (m.heap[i]!).kind f := by rw [hn]; exact traced_mkKind (by decide) hsub hf
  exact ⟨ht, G.fieldW hl ht⟩

/-- A constant relation that survives the collection at a live node whose field `a` is traced. -/
def ConstGc (m : Machine) (ys : List Nat) (K K' : Nat → UInt64 → Const → Prop) : Prop :=
  ∀ i w k, Live m ys i → Traced (m.heap[i]!).kind 0 → LiveW m ys w → K i w k → K' i w k

mutual

theorem codeRep (G : GcRun m ys m') {K K' : Nat → UInt64 → Const → Prop} (hK : ConstGc m ys K K')
    {N : Nat → Prop} (hN : ∀ i, N i → i < m.top.toNat) {σ : List Var} {w : UInt64} {e : Expr} :
    CodeRep m.heap m.top.toNat N K σ w e → LiveW m ys w → CodeRep m'.heap m.top.toNat N K' σ w e
  | .const ha hk, hw => by
    obtain ⟨ha', e, hl, hW⟩ := G.codeAt hN ha (by decide) hw
    obtain ⟨h0, hw0⟩ := hW 0 (by decide)
    exact .const ha' (by rw [e]; exact hK _ _ _ hl h0 hw0 hk)
  | .lref ha hn hn24 hx, hw => by
    obtain ⟨ha', e, -, -⟩ := G.codeAt hN ha (by decide) hw
    exact .lref ha' (by rw [e]; exact hn) hn24 hx
  | .gref ha hs hx, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .gref ha' (by rw [e]; exact G.symObj hs (hW 0 (by decide)).2) hx
  | .lset ha hn hn24 hx he, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .lset ha' (by rw [e]; exact hn) hn24 hx
      (by rw [e]; exact codeRep G hK hN he (hW 1 (by decide)).2)
  | .gset ha hs hx he, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .gset ha' (by rw [e]; exact G.symObj hs (hW 0 (by decide)).2) hx
      (by rw [e]; exact codeRep G hK hN he (hW 1 (by decide)).2)
  | .ite ha hch, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .ite ha' (by rw [e]; exact chainRep G hK hN hch (hW 0 (by decide)).2)
  | .lam ha hn hlen hr hch, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .lam ha' (by rw [e]; exact hn) hlen (by rw [e]; exact hr)
      (by rw [e]; exact chainRep G hK hN hch (hW 2 (by decide)).2)
  | .app ha hf hch hlen, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .app ha' (by rw [e]; exact codeRep G hK hN hf (hW 0 (by decide)).2)
      (by rw [e]; exact chainRep G hK hN hch (hW 1 (by decide)).2) hlen

theorem chainRep (G : GcRun m ys m') {K K' : Nat → UInt64 → Const → Prop}
    (hK : ConstGc m ys K K') {N : Nat → Prop} (hN : ∀ i, N i → i < m.top.toNat) {σ : List Var}
    {w : UInt64} {es : List Expr} :
    ChainRep m.heap m.top.toNat N K σ w es → LiveW m ys w → ChainRep m'.heap m.top.toNat N K' σ w es
  | .nil, _ => .nil
  | .cons ha he hes, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .cons ha' (by rw [e]; exact codeRep G hK hN he (hW 0 (by decide)).2)
      (by rw [e]; exact chainRep G hK hN hes (hW 1 (by decide)).2)

end

theorem topRep (G : GcRun m ys m') {K K' : Nat → UInt64 → Const → Prop} (hK : ConstGc m ys K K')
    {N : Nat → Prop} (hN : ∀ i, N i → i < m.top.toNat) {w : UInt64} {f : TopForm} :
    TopRep m.heap m.top.toNat N K w f → LiveW m ys w → TopRep m'.heap m.top.toNat N K' w f
  | .expr hc, hw => .expr (G.codeRep hK hN hc hw)
  | .define ha hs hc, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .define ha' (by rw [e]; exact G.symObj hs (hW 0 (by decide)).2)
      (by rw [e]; exact G.codeRep hK hN hc (hW 1 (by decide)).2)

theorem topChainRep (G : GcRun m ys m') {K K' : Nat → UInt64 → Const → Prop}
    (hK : ConstGc m ys K K') {N : Nat → Prop} (hN : ∀ i, N i → i < m.top.toNat) :
    ∀ {w : UInt64} {fs : List TopForm}, TopChainRep m.heap m.top.toNat N K w fs → LiveW m ys w →
      TopChainRep m'.heap m.top.toNat N K' w fs
  | _, _, .nil, _ => .nil
  | _, _, .cons ha hf hfs, hw => by
    obtain ⟨ha', e, -, hW⟩ := G.codeAt hN ha (by decide) hw
    exact .cons ha' (by rw [e]; exact G.topRep hK hN hf (hW 0 (by decide)).2)
      (by rw [e]; exact G.topChainRep hK hN hfs (hW 1 (by decide)).2)

/-- The evaluator's constants survive the collection. -/
theorem runConstGc (G : GcRun m ys m') (R : Restricts m ys φ φ') :
    ConstGc m ys (RunConst φ m.heap m.top.toNat) (RunConst φ' m'.heap m.top.toNat) :=
  fun _ _ _ hl h0 hw hk => G.runConst R hl h0 hw hk

/-- The expander's constants survive the collection. -/
theorem expConstGc (G : GcRun m ys m') :
    ConstGc m ys (ExpConst m.heap m.top.toNat) (ExpConst m'.heap m.top.toNat) := by
  intro i w k _ _ hw hk
  cases k with
  | datum d => exact G.datumRep hk hw
  | lit _ => exact hk
  | undefined => exact hk
  | unspecified => exact hk
  | prim _ => exact hk

theorem runCode (G : GcRun m ys m') (R : Restricts m ys φ φ') {σ : List Var} {w : UInt64}
    {e : Expr} (hc : RunCode φ m.heap m.top.toNat σ w e) (hw : LiveW m ys w) :
    RunCode φ' m'.heap m.top.toNat σ w e :=
  let ⟨N, hN, hc⟩ := hc; ⟨N, hN, G.codeRep (G.runConstGc R) hN hc hw⟩

theorem runChain (G : GcRun m ys m') (R : Restricts m ys φ φ') {σ : List Var} {w : UInt64}
    {es : List Expr} (hc : RunChain φ m.heap m.top.toNat σ w es) (hw : LiveW m ys w) :
    RunChain φ' m'.heap m.top.toNat σ w es :=
  let ⟨N, hN, hc⟩ := hc; ⟨N, hN, G.chainRep (G.runConstGc R) hN hc hw⟩

/-! ## Values, argument lists, and continuations -/

/-- A frame that a live word refers to: it is live, keeps its slot, and its traced fields are live
words. -/
theorem frameAt (G : GcRun m ys m') {w : UInt64} {i : Nat} {sub n : UInt64}
    (hf : FrameAt m.heap m.top.toNat w i sub n) (hsub : sub < 256) (hw : LiveW m ys w) :
    FrameAt m'.heap m.top.toNat w i sub n ∧ m'.heap[i]! = m.heap[i]! ∧
      ∀ f, tracedFields (mkKind K_FRAME sub 0) &&& tracedBit f ≠ 0 →
        LiveW m ys ((m.heap[i]!).field f) := by
  obtain ⟨ho, hn⟩ := hf
  have hkb : kindByte (m.heap[i]!).kind = K_FRAME := by
    rw [hn]; exact kindByte_mkKind (by decide) (by
      have : sub.toNat < 256 := hsub; show sub.toNat < 65536; omega)
  have hl := live_of_obj ho (by rw [hkb]; decide) hw
  have e := G.same hl (by rw [hkb]; decide)
  refine ⟨⟨ho, by rw [e]; exact hn⟩, e, fun f hf => G.fieldW hl ?_⟩
  rw [hn]; exact traced_mkKind (by decide) hsub hf

section Vals

variable {T : TopRel}

mutual

theorem valRep (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest) {w : UInt64} {v : Val} :
    ValRep φ m.heap m.top.toNat T w v → LiveW m ys w → ValRep φ' m'.heap m.top.toNat T w v
  | .bool b, _ => .bool b
  | .int h1 h2, _ => .int h1 h2
  | .char hc, _ => .char hc
  | .sym hs, hw => .sym (G.symObj hs hw)
  | .nil, _ => .nil
  | .unspecified, _ => .unspecified
  | .undefined, _ => .undefined
  | .eof, _ => .eof
  | @ValRep.pair _ _ _ _ _ i _ _ _ _ ho hkind ha hd, hw => by
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by rw [hkind]; exact kindByte_pairKind _ _
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    exact .pair ho (by rw [e]; exact hkind)
      (R.field _ _ _ ha hl (traced_three (Or.inl hkb) (by decide)))
      (R.field _ _ _ hd hl (traced_three (Or.inl hkb) (by decide)))
  | .vec hs htag hls, hw => by
    obtain ⟨hs', hl, hcs⟩ := G.vecShape hs hw
    refine .vec hs' (R.obj _ _ htag hl) fun j hj => ?_
    obtain ⟨hmem, hok⟩ := vec_chunk hs hj
    exact R.field _ _ _ (hls j hj) (hcs _ hmem).1 (traced_values hok _)
  | .str hs htag hls, hw => by
    obtain ⟨hs', hl, hcs⟩ := G.strShape hs hw
    refine .str hs' (R.obj _ _ htag hl) fun j hj => R.byte _ _ _ (hls j hj) (hcs _ ?_).1
    have hlen := hs.2.2.2.2.1
    rw [getElem!_pos _ (j / 24) (by omega)]; exact List.getElem_mem _
  | .prim hp htag, _ => .prim hp (R.prim _ _ htag)
  | @ValRep.closure _ _ _ _ _ i _ _ _ _ _ _ ho hkind htag hc he, hw => by
    have hkb : kindByte (m.heap[i]!).kind = K_CLOSURE := by rw [hkind]; decide
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    refine .closure ho (by rw [e]; exact hkind) (R.obj _ _ htag hl) ?_ ?_
    · rw [e]; exact G.runCode R hc
        (G.fieldW hl (traced_three (Or.inr (Or.inr (Or.inr hkb))) (f := 0) (by decide)))
    · rw [e]; exact G.envRep R he
        (G.fieldW hl (traced_three (Or.inr (Or.inr (Or.inr hkb))) (f := 1) (by decide)))
  | @ValRep.escape _ _ _ _ _ i _ _ ho hkind htag hk, hw => by
    have hkb : kindByte (m.heap[i]!).kind = K_ESCAPE := by rw [hkind]; decide
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    refine .escape ho (by rw [e]; exact hkind) (R.obj _ _ htag hl) ?_
    rw [e]; exact kontRep G R hT hk (G.fieldW hl (f := 0) (by rw [hkind]; unfold Traced; decide))

theorem argList (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest) {w : UInt64} {vs : List Val} :
    ArgList φ m.heap m.top.toNat T w vs → LiveW m ys w → ArgList φ' m'.heap m.top.toNat T w vs
  | .nil, _ => .nil
  | @ArgList.cons _ _ _ _ _ i _ _ ho hkb hu hv hvs, hw => by
    have hl := live_of_obj ho (by rw [hkb]; decide) hw
    have e := G.same hl (by rw [hkb]; decide)
    refine .cons ho (by rw [e]; exact hkb) (fun f => R.untouched (hu f)) ?_ ?_
    · rw [e]; exact valRep G R hT hv (G.fieldW hl (traced_three (Or.inl hkb) (f := 0) (by decide)))
    · rw [e]; exact argList G R hT hvs (G.fieldW hl (traced_three (Or.inl hkb) (f := 1) (by decide)))

theorem kontRep (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest) {w : UInt64} {k : List Frame} :
    KontRep φ m.heap m.top.toNat T w k → LiveW m ys w → KontRep φ' m'.heap m.top.toNat T w k
  | .nil, _ => .nil
  | .fn hf hc hlen he hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .fn hf' (by rw [e]; exact G.runChain R hc (hW 1 (by decide))) hlen
      (by rw [e]; exact G.envRep R he (hW 2 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .arg hf hlen hc he hd hfv hv hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    obtain ⟨hfv', e', hW'⟩ := G.frameAt hfv (by decide) (hW 0 (by decide))
    rw [← e] at hfv'
    exact .arg hf' hlen (by rw [e]; exact G.runChain R hc (hW 1 (by decide)))
      (by rw [e]; exact G.envRep R he (hW 2 (by decide)))
      (by rw [e]; exact argList G R hT hd (hW 3 (by decide))) hfv'
      (by rw [e']; exact valRep G R hT hv (hW' 1 (by decide)))
      (by rw [e']; exact kontRep G R hT hk (hW' 0 (by decide)))
  | .branch hf hc he hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .branch hf' (by rw [e]; exact G.runChain R hc (hW 1 (by decide)))
      (by rw [e]; exact G.envRep R he (hW 2 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .seq hf hc he hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .seq hf' (by rw [e]; exact G.runChain R hc (hW 1 (by decide)))
      (by rw [e]; exact G.envRep R he (hW 2 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .assignL hf hn hn24 hx he hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .assignL hf' (by rw [e]; exact hn) hn24 hx
      (by rw [e]; exact G.envRep R he (hW 2 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .assignG hf hs hx hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .assignG hf' (by rw [e]; exact G.symObj hs (hW 1 (by decide))) hx
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .define hf hs hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .define hf' (by rw [e]; exact G.symObj hs (hW 1 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .map hf hv hl hd hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .map hf' (by rw [e]; exact valRep G R hT hv (hW 1 (by decide)))
      (by rw [e]; exact argList G R hT hl (hW 2 (by decide)))
      (by rw [e]; exact argList G R hT hd (hW 3 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .forEach hf hv hl hk, hw => by
    obtain ⟨hf', e, hW⟩ := G.frameAt hf (by decide) hw
    exact .forEach hf' (by rw [e]; exact valRep G R hT hv (hW 1 (by decide)))
      (by rw [e]; exact argList G R hT hl (hW 2 (by decide)))
      (by rw [e]; exact kontRep G R hT hk (hW 0 (by decide)))
  | .top hr, hw => .top (hT _ _ _ hw hr)

end

/-! ## The invariants of evaluation -/

theorem mapOk (G : GcRun m ys m') (R : Restricts m ys φ φ') (hφ : MapOk φ m.heap m.top.toNat) :
    MapOk φ' m'.heap m.top.toNat where
  inj := fun l l' p h1 h2 => hφ.inj l l' p (R.sub _ _ h1) (R.sub _ _ h2)
  below := fun l p i hl hs => G.used (R.live l p i hl hs)
  sep := fun l l' i f k h1 h2 => hφ.sep l l' i f k (R.sub _ _ h1) (R.sub _ _ h2)
  prims := fun p c hp => R.prim _ _ (hφ.prims p c hp)

theorem storeRep (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest) {s : State}
    (hs : StoreRep φ m.heap m.top.toNat T s) : StoreRep φ' m'.heap m.top.toNat T s := by
  intro l p hl
  obtain ⟨hlt, hpv⟩ := hs l p (R.sub _ _ hl)
  refine ⟨hlt, ?_⟩
  cases p with
  | field i f =>
    have hlv := R.live l _ i hl rfl
    have htr := R.traced l i f hl
    show ValRep φ' m'.heap m.top.toNat T ((m'.heap[i]!).field f) (s.read l)
    rw [G.field_eq hlv htr]
    exact G.valRep R hT hpv (G.fieldW hlv htr)
  | byte i k =>
    have hlv := R.live l _ i hl rfl
    obtain ⟨c, hv, hc, hk24, hkc, hb⟩ := hpv
    have e := G.same hlv (by rw [hkc]; decide)
    exact ⟨c, hv, hc, hk24, by rw [e]; exact hkc, by unfold chunkByte at hb ⊢; rw [e]; exact hb⟩
  | obj _ => trivial
  | prim _ => trivial

theorem globalsRep (G : GcRun m ys m') (R : Restricts m ys φ φ') {s : State}
    (hg : GlobalsRep φ m.heap m.top.toNat s) : GlobalsRep φ' m'.heap m.top.toNat s := by
  intro i x hx
  obtain ⟨hx', hl⟩ := G.symAt_back hx
  obtain ⟨-, -, hb, -, -⟩ := G.col.kept i hl
  rcases hg i x hx' with ⟨hu, hn, hno⟩ | ⟨l, hgl, hp⟩
  · exact Or.inl ⟨by rw [hb]; exact hu, hn, fun l e => hno l (R.sub _ _ e)⟩
  · exact Or.inr ⟨l, hgl, R.field _ _ _ hp hl
      (traced_three (Or.inr (Or.inl hx'.2.1.kindByte)) (by decide))⟩

theorem symsUnique (G : GcRun m ys m') (hu : SymsUnique m.heap m.top.toNat) :
    SymsUnique m'.heap m.top.toNat :=
  fun i j s hi hj => hu i j s (G.symAt_back hi).1 (G.symAt_back hj).1

/-- A slot in use after the collection is not slot 0, whose kind byte is 0. -/
theorem pos_of_kind (G : GcRun m ys m') (hz : kindByte (m.heap[0]!).kind = 0) {i : Nat}
    (hk : kindByte (m'.heap[i]!).kind ≠ 0) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [G.col.outside 0 (Or.inl rfl), hz] at hk; exact absurd rfl hk
  · exact h

theorem symsWf (G : GcRun m ys m') (hz : kindByte (m.heap[0]!).kind = 0)
    (hwf : ∀ i < m.top.toNat, kindByte (m.heap[i]!).kind = K_SYMBOL →
      ∃ x, SymAt m.heap m.top.toNat (ref i) i x ∧ ∀ b ∈ x, b < 128) :
    ∀ i < m.top.toNat, kindByte (m'.heap[i]!).kind = K_SYMBOL →
      ∃ x, SymAt m'.heap m.top.toNat (ref i) i x ∧ ∀ b ∈ x, b < 128 := by
  intro i hi hk
  have hk0 : kindByte (m'.heap[i]!).kind ≠ 0 := by rw [hk]; decide
  have hl := G.live_of_used ⟨G.pos_of_kind hz hk0, hi, hk0⟩
  obtain ⟨x, hx, hb⟩ := hwf i hi (by rw [← (G.col.kept i hl).1]; exact hk)
  exact ⟨x, (G.symAt hx (G.refW hl)).1, hb⟩

/-- The chain of interned symbols after the collection: the live members of `ys`, which hold every
symbol in use. -/
theorem symChain (G : GcRun m ys m')
    (hall : ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL → i ∈ ys) :
    SymChain m'.heap m.top.toNat m'.syms := by
  obtain ⟨ks, hks, hsub, hmem⟩ := G.col.table
  have hkind : ∀ i ∈ ks, kindByte (m'.heap[i]!).kind = K_SYMBOL := fun i hi => by
    have hy := hsub.subset hi
    rw [(G.col.kept i ((hmem i hy).mp hi)).1]; exact G.sym i hy
  refine ⟨ks, symList_of_linked G.pre.top_le' hks hkind, hsub.nodup G.pre.ys_nodup,
    fun i h1 hi hk => ?_⟩
  have hl := G.live_of_used ⟨h1, hi, by rw [hk]; decide⟩
  exact (hmem i (hall i h1 hi (by rw [← (G.col.kept i hl).1]; exact hk))).mpr hl

/-- A spelling without a symbol after the collection had none before it, or its symbol was not
live, so it lacked the flag `ASSIGNED` and its top-level location, which only the dead symbol's
field `b` held, has no place after the collection. -/
theorem freshGlobals (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hall : ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL → i ∈ ys)
    {s : State} (hgl : GlobalsRep φ m.heap m.top.toNat s)
    (hfr : FreshGlobals φ m.heap m.top.toNat s)
    (hun : ∀ i x, SymAt m.heap m.top.toNat (ref i) i x → (m.heap[i]!).kind &&& ASSIGNED = 0 →
      s.global x = Demos.Scheme.Semantics.initState.global x ∧
      ∀ l, s.global x = some l → s.read l = Demos.Scheme.Semantics.initState.read l) :
    FreshGlobals φ' m'.heap m.top.toNat s := by
  intro x hx
  by_cases hex : ∃ i, SymAt m.heap m.top.toNat (ref i) i x
  · obtain ⟨i, hi⟩ := hex
    have hnl : ¬ Live m ys i := fun hl => hx i (G.symAt hi (G.refW hl)).1
    have hna : (m.heap[i]!).kind &&& ASSIGNED = 0 := by
      by_contra ha
      have hu := hi.used
      exact hnl ⟨i, Or.inr ⟨hall i hu.1 hu.2.1 hi.2.1.kindByte, hu.2.2, ha⟩, .refl i⟩
    obtain ⟨hg0, hr0⟩ := hun i x hi hna
    refine ⟨hg0, fun l hl => ⟨?_, hr0 l hl⟩⟩
    cases e : φ' l with
    | none => rfl
    | some p =>
      exfalso
      rcases hgl i x hi with ⟨-, hn, -⟩ | ⟨l', hl', hp⟩
      · rw [hl] at hn; cases hn
      · rw [hl] at hl'
        cases hl'
        have h1 := R.sub _ _ e
        rw [hp] at h1
        cases h1
        exact hnl (R.live l _ i e rfl)
  · obtain ⟨hg0, hr⟩ := hfr x fun i hi => hex ⟨i, hi⟩
    refine ⟨hg0, fun l hl => ⟨?_, (hr l hl).2⟩⟩
    cases e : φ' l with
    | none => rfl
    | some p =>
      have h1 := R.sub _ _ e
      rw [(hr l hl).1] at h1
      cases h1

theorem linksTo_back (G : GcRun m ys m') (hz : kindByte (m.heap[0]!).kind = 0) {i c : Nat}
    (hi : i < m.top.toNat) (hl : LinksTo m'.heap i c) : Live m ys i ∧ LinksTo m.heap i c := by
  have hk : kindByte (m'.heap[i]!).kind ≠ 0 ∧ kindByte (m'.heap[i]!).kind ≠ K_SYMBOL := by
    rcases hl with ⟨h | h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hlv := G.live_of_used ⟨G.pos_of_kind hz hk.1, hi, hk.1⟩
  have e := G.same hlv (by rw [← (G.col.kept i hlv).1]; exact hk.2)
  refine ⟨hlv, ?_⟩
  unfold LinksTo at hl ⊢; rw [e] at hl; exact hl

theorem chunkLinks (G : GcRun m ys m') (hz : kindByte (m.heap[0]!).kind = 0)
    (hcl : ChunkLinks m.heap m.top.toNat) : ChunkLinks m'.heap m.top.toNat := by
  refine ⟨fun i c hi hc hl => ?_, fun i j c hi hj h1 hc hli hlj =>
    hcl.2 i j c hi hj h1 hc (G.linksTo_back hz hi hli).2 (G.linksTo_back hz hj hlj).2⟩
  obtain ⟨hlv, hl'⟩ := G.linksTo_back hz hi hl
  rcases hcl.1 i c hi hc hl' with h0 | hu
  · exact Or.inl h0
  · right
    obtain ⟨h1, h2, h3⟩ := hlv.use G.pre
    have hpt : PointsTo m.heap m.top.toNat (ref c) c := ⟨rfl, hu.1, hu.2.1, hu.2.2⟩
    refine G.used (live_edge hlv ⟨h1, h2, h3, ?_⟩)
    rcases hl' with ⟨hk, hb⟩ | ⟨hk, ha⟩
    · exact ⟨1, traced_text hk, by show PointsTo _ _ (m.heap[i]!).b c; rw [hb]; exact hpt⟩
    · exact ⟨0, traced_chunk hk, by show PointsTo _ _ (m.heap[i]!).a c; rw [ha]; exact hpt⟩

/-- The shape after the collection, with the free list of `Collected`. -/
theorem inv (G : GcRun m ys m') (hm : Inv m) : Inv m' := by
  obtain ⟨fs, hfs, -, hmem, hn⟩ := G.col.freeList
  have hT := top_eq G.col
  have hC := cap_eq G.col
  have hO := outCap_eq G.col
  have hL := outLen_eq G.col
  have hf : freeSlots m' = fs := by
    unfold freeSlots; rw [hn]; exact Linked.chainSlots_eq hm.top_le61 hfs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G.col.size, hm.size, hC]
  · rw [hC]; exact hm.cap_le
  · rw [hT]; exact hm.top_pos
  · rw [hT, hC]; exact hm.top_le
  · rw [G.col.out_size, hm.out_size, hO, hC]
  · rw [hL, hO]; exact hm.len_le
  · rw [hO]; exact hm.outCap_le
  · rw [hf, hT]; exact hfs
  · rw [hf, hn]
  · intro i hi
    rw [hf] at hi
    obtain ⟨h1, h2, h3⟩ := (hmem i).mp hi
    exact (G.col.freed i h1 h2 h3).1
  · intro i hi; rw [hT] at hi; exact G.col.unmarked i hi

/-- The invariants of evaluation after the collection. -/
theorem evalOk (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest)
    (hall : ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL → i ∈ ys)
    {s : State} (hok : EvalOk φ T m s) : EvalOk φ' T m' s := by
  have ht : m'.top.toNat = m.top.toNat := by rw [top_eq G.col]
  exact {
    inv := G.inv hok.inv
    live := by rw [status_eq G.col]; exact hok.live
    map := by rw [ht]; exact G.mapOk R hok.map
    store := by rw [ht]; exact G.storeRep R hT hok.store
    globals := by rw [ht]; exact G.globalsRep R hok.globals
    syms := by rw [ht]; exact G.symsUnique hok.syms
    symsWf := by rw [ht]; exact G.symsWf hok.zero hok.symsWf
    chain := by rw [ht]; exact G.symChain hall
    fresh := by rw [ht]; exact G.freshGlobals R hall hok.globals hok.fresh hok.unassigned
    links := by rw [ht]; exact G.chunkLinks hok.zero hok.links
    unassigned := by
      rw [ht]
      intro i x hx ha
      obtain ⟨hx', hl⟩ := G.symAt_back hx
      exact hok.unassigned i x hx' (by rw [← (G.col.kept i hl).1]; exact ha)
    zero := by rw [G.col.outside 0 (Or.inl rfl)]; exact hok.zero }

/-- The representation of a configuration of the evaluator after the collection, from the roots of
its mode. -/
theorem configRep (G : GcRun m ys m') (R : Restricts m ys φ φ')
    (hT : ∀ w pending rest, LiveW m ys w → T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m.top.toNat w pending rest)
    (hall : ∀ i, 1 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind = K_SYMBOL → i ∈ ys)
    {c : Config} (hc : ConfigRep φ T m c) (hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY)
    (hs : m.status = 0) : ConfigRep φ' T m' c := by
  have hC := G.col
  cases c with
  | eval e ρ k s =>
    obtain ⟨hmode, hcode, henv, hkont, hok⟩ := hc
    have hx : m.x ∈ rootWords m := by simp [rootWords, hmode]
    have hen : m.env ∈ rootWords m := by simp [rootWords, hmode]
    refine ⟨by rw [mode_eq hC]; exact hmode, ?_, ?_, ?_, G.evalOk R hT hall hok⟩
    · rw [top_eq hC, x_eq hC]; exact G.runCode R hcode (liveW_root hx)
    · rw [top_eq hC, env_eq hC]; exact G.envRep R henv (liveW_root hen)
    · rw [top_eq hC, k_eq hC]; exact G.kontRep R hT hkont (liveW_root List.mem_cons_self)
  | apply f args k s =>
    obtain ⟨hmode, hval, hargs, hn, hlen, hkont, hok⟩ := hc
    have hv : m.val ∈ rootWords m := by simp [rootWords, hmode]
    have ha : m.args ∈ rootWords m := by simp [rootWords, hmode]
    refine ⟨by rw [mode_eq hC]; exact hmode, ?_, ?_, by rw [nargs_eq hC]; exact hn, hlen, ?_,
      G.evalOk R hT hall hok⟩
    · rw [top_eq hC, val_eq hC]; exact G.valRep R hT hval (liveW_root hv)
    · rw [top_eq hC, args_eq hC]; exact G.argList R hT hargs (liveW_root ha)
    · rw [top_eq hC, k_eq hC]; exact G.kontRep R hT hkont (liveW_root List.mem_cons_self)
  | ret v k s =>
    obtain ⟨hmode, hval, hkont, hok⟩ := hc
    have hv : m.val ∈ rootWords m := by simp [rootWords, hmode]
    refine ⟨by rw [mode_eq hC]; exact hmode, ?_, ?_, G.evalOk R hT hall hok⟩
    · rw [top_eq hC, val_eq hC]; exact G.valRep R hT hval (liveW_root hv)
    · rw [top_eq hC, k_eq hC]; exact G.kontRep R hT hkont (liveW_root List.mem_cons_self)
  | halt v s => exact (no_halt hc hb).elim
  | fault f => exact (no_fault hc hs).elim

end Vals

end GcRun

end GcRel

end Demos.Scheme.Refinement
