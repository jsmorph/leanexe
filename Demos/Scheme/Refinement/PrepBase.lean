module

public import Demos.Scheme.Refinement.PrepSpec
public import Demos.Scheme.Refinement.TopProof
public import Demos.Scheme.Refinement.CodeFootLemmas
public import Demos.Scheme.Refinement.EvalBase

@[expose] public section

/-! The evolution of the arena during the preparation in mode 2 (part R7), and the relations that
survive it.

The steps of the preparation keep every slot in use, with one exception: `prepAdd` writes field `a`
of a pair of the program's list, which then holds the entry of its datum instead of the datum.  The
pairs are immutable, so `Keep` does not allow the write, and the relations of data and code, which
read pairs, do not survive such a write in general.  `PrepEv P` states the evolution of the arena:
the slots in use keep their contents except the pairs `P`, which keep their kind word and field
`b`, and no slot that the steps put in use is a symbol, a string, a vector, or a chunk.  The
relations of the reading that read only symbols, strings, vectors, and chunks survive it
(`PrepEv.symsUnique`, `PrepEv.readSyms`, `PrepEv.symChain`, `PrepEv.chunkLinks`, `PrepEv.vecPad`,
`PrepEv.chunkEnds`).  A datum and the program's list survive an arena that keeps the slots of their
representations (`DatumRep.move`, `ProgRep.move`), and the chain of a datum's forms survives an
arena that keeps its nodes and the slots of its literals (`TopChainRep.moveIn`), so an entry
survives the steps after it (`PrepXEntry.move`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm SyntaxError)

/-! ## The evolution of the arena -/

/-- A kind byte of no symbol, string, vector, or chunk. -/
def PrepPlain (kb : UInt64) : Prop := kb ≠ K_SYMBOL ∧ kb ≠ K_STRING ∧ kb ≠ K_VECTOR ∧ kb ≠ K_CHUNK

/-- The kind byte of a symbol, a string, a vector, or a chunk. -/
def DataKind (kb : UInt64) : Prop := kb = K_SYMBOL ∨ kb = K_STRING ∨ kb = K_VECTOR ∨ kb = K_CHUNK

theorem DataKind.not_plain {kb : UInt64} (hk : DataKind kb) : ¬ PrepPlain kb := by
  unfold PrepPlain; rcases hk with e | e | e | e <;> rw [e] <;> decide

theorem DataKind.ne_pair {kb : UInt64} (hk : DataKind kb) : kb ≠ K_PAIR := by
  rcases hk with e | e | e | e <;> rw [e] <;> decide

theorem DataKind.ne_zero {kb : UInt64} (hk : DataKind kb) : kb ≠ 0 := by
  rcases hk with e | e | e | e <;> rw [e] <;> decide

/-- The evolution of the arena `h` below `t` into `h'` below `t'` during the preparation: every
slot in use keeps its contents, except a slot of `P`, which keeps its kind word and field `b`, and
every slot that is in use in `h'` and not in `h` is no symbol, string, vector, or chunk. -/
structure PrepEv (P : Nat → Prop) (h : Array Slot) (t : Nat) (h' : Array Slot) (t' : Nat) :
    Prop where
  top : t ≤ t'
  same : ∀ i, Used h t i → ¬ P i → h'[i]! = h[i]!
  cell : ∀ i, Used h t i → P i → (h'[i]!).kind = (h[i]!).kind ∧ (h'[i]!).b = (h[i]!).b
  plain : ∀ i, Used h' t' i → ¬ Used h t i → PrepPlain (kindByte (h'[i]!).kind)

namespace PrepEv

variable {P P' : Nat → Prop} {h h' h'' : Array Slot} {t t' t'' : Nat}

theorem refl (P : Nat → Prop) (h : Array Slot) (t : Nat) : PrepEv P h t h t :=
  ⟨le_rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ hu hn => absurd hu hn⟩

theorem kind (e : PrepEv P h t h' t') {i : Nat} (hu : Used h t i) :
    (h'[i]!).kind = (h[i]!).kind := by
  by_cases hp : P i
  · exact (e.cell i hu hp).1
  · rw [e.same i hu hp]

theorem used (e : PrepEv P h t h' t') {i : Nat} (hu : Used h t i) : Used h' t' i :=
  ⟨hu.1, by have := hu.2.1; have := e.top; omega, by rw [e.kind hu]; exact hu.2.2⟩

theorem trans (e1 : PrepEv P h t h' t') (e2 : PrepEv P' h' t' h'' t'')
    (hPP : ∀ i, P i → P' i) : PrepEv P' h t h'' t'' := by
  refine ⟨le_trans e1.top e2.top, fun i hu hp => ?_, fun i hu hp => ?_, fun i hu hn => ?_⟩
  · rw [e2.same i (e1.used hu) hp, e1.same i hu fun h => hp (hPP i h)]
  · obtain ⟨k2, b2⟩ := e2.cell i (e1.used hu) hp
    by_cases hp1 : P i
    · obtain ⟨k1, b1⟩ := e1.cell i hu hp1
      exact ⟨k2.trans k1, b2.trans b1⟩
    · rw [e1.same i hu hp1] at k2 b2
      exact ⟨k2, b2⟩
  · by_cases hu' : Used h' t' i
    · rw [e2.kind hu']; exact e1.plain i hu' hn
    · exact e2.plain i hu hu'

theorem mono (e : PrepEv P h t h' t') (hPP : ∀ i, P i → P' i) : PrepEv P' h t h' t' := by
  refine ⟨e.top, fun i hu hp => e.same i hu fun h => hp (hPP i h), fun i hu _ => ?_, e.plain⟩
  by_cases hp : P i
  · exact e.cell i hu hp
  · rw [e.same i hu hp]; exact ⟨rfl, rfl⟩

/-- The slots of `P` in use are pairs. -/
abbrev Cells (P : Nat → Prop) (h : Array Slot) (t : Nat) : Prop :=
  ∀ i, P i → Used h t i → kindByte (h[i]!).kind = K_PAIR

theorem not_cell (hP : Cells P h t) {i : Nat} (hu : Used h t i)
    (hk : kindByte (h[i]!).kind ≠ K_PAIR) : ¬ P i := fun hp => hk (hP i hp hu)

/-- A slot in use after the evolution whose kind is a symbol's, a string's, a vector's, or a
chunk's was in use before with the same contents. -/
theorem back (e : PrepEv P h t h' t') (hP : Cells P h t) {i : Nat} (hu : Used h' t' i)
    (hk : DataKind (kindByte (h'[i]!).kind)) : Used h t i ∧ h'[i]! = h[i]! := by
  by_cases hu0 : Used h t i
  · refine ⟨hu0, e.same i hu0 fun hp => ?_⟩
    have hpair := hP i hp hu0
    rw [(e.cell i hu0 hp).1, hpair] at hk
    exact hk.ne_pair rfl
  · exact absurd (e.plain i hu hu0) hk.not_plain

/-- A slot in use that is no pair keeps its contents. -/
theorem same_of (e : PrepEv P h t h' t') (hP : Cells P h t) {i : Nat} (hu : Used h t i)
    (hk : kindByte (h[i]!).kind ≠ K_PAIR) : h'[i]! = h[i]! :=
  e.same i hu (not_cell hP hu hk)

theorem noSyms (e : PrepEv P h t h' t') {t0 : Nat} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < t → kindByte (h[i]!).kind ≠ K_SYMBOL) :
    ∀ i, t0 ≤ i → i < t' → kindByte (h'[i]!).kind ≠ K_SYMBOL := by
  intro i hi hi'
  by_cases hu : Used h t i
  · rw [e.kind hu]; exact hns i hi hu.2.1
  · by_cases hz : kindByte (h'[i]!).kind = 0
    · rw [hz]; decide
    · exact (e.plain i ⟨by omega, hi', hz⟩ hu).1

/-! ## Symbols, strings, vectors, and chunks -/

theorem chunkList (e : PrepEv P h t h' t') (hP : Cells P h t) {ok : UInt64 → Prop} {c : UInt64}
    {cs : List Nat} (hc : ChunkList h t ok c cs) :
    ChunkList h' t' ok c cs ∧ ∀ k ∈ cs, h'[k]! = h[k]! :=
  ChunkList.transfer (fun k hu hk _ => ⟨by have := hu.2.1; have := e.top; omega,
    e.same_of hP hu (by rw [hk]; decide)⟩) hc

theorem chunkList_back (e : PrepEv P h t h' t') (hP : Cells P h t) {ok : UInt64 → Prop}
    {c : UInt64} {cs : List Nat} (hc : ChunkList h' t' ok c cs) :
    ChunkList h t ok c cs ∧ ∀ k ∈ cs, h[k]! = h'[k]! :=
  ChunkList.transfer (fun k hu hk _ => by
    obtain ⟨hu0, e0⟩ := e.back hP hu (Or.inr (Or.inr (Or.inr hk)))
    exact ⟨hu0.2.1, e0.symm⟩) hc

theorem symAt (e : PrepEv P h t h' t') (hP : Cells P h t) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt h t w i s) : SymAt h' t' w i s := by
  have hkb : kindByte (h[i]!).kind = K_SYMBOL := hs.2.1.kindByte
  have hu : Used h t i := hs.1.used (by rw [hkb]; decide)
  have hi := e.same_of hP hu (by rw [hkb]; decide)
  refine SymAt.transfer hs ⟨by have := hu.2.1; have := e.top; omega, by rw [hi],
    by rw [hi]; exact hs.2.1⟩ fun k hu hk => ⟨by have := hu.2.1; have := e.top; omega,
      e.same_of hP hu ?_⟩
  rcases hk with hk | hk
  · rw [hk]; decide
  · rw [hk, kindByte_mkKind (by decide) (by decide)]; decide

theorem symObj (e : PrepEv P h t h' t') (hP : Cells P h t) {w : UInt64} {s : Sym}
    (hs : SymObj h t w s) : SymObj h' t' w s :=
  let ⟨i, hi⟩ := hs; ⟨i, e.symAt hP hi⟩

theorem symAt_back (e : PrepEv P h t h' t') (hP : Cells P h t) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt h' t' w i s) : SymAt h t w i s := by
  have hkb : kindByte (h'[i]!).kind = K_SYMBOL := hs.2.1.kindByte
  have hu' : Used h' t' i := hs.1.used (by rw [hkb]; decide)
  obtain ⟨hu, hi⟩ := e.back hP hu' (Or.inl hkb)
  refine SymAt.transfer hs ⟨hu.2.1, by rw [hi], by rw [← hi]; exact hs.2.1⟩ fun k hu' hk => ?_
  have hk' : DataKind (kindByte (h'[k]!).kind) := by
    rcases hk with hk | hk
    · exact Or.inr (Or.inl hk)
    · rw [hk, kindByte_mkKind (by decide) (by decide)]; exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨hu0, e0⟩ := e.back hP hu' hk'
  exact ⟨hu0.2.1, e0.symm⟩

theorem symsUnique (e : PrepEv P h t h' t') (hP : Cells P h t) (hu : SymsUnique h t) :
    SymsUnique h' t' :=
  fun i j s hi hj => hu i j s (e.symAt_back hP hi) (e.symAt_back hP hj)

theorem readSyms (e : PrepEv P h t h' t') (hP : Cells P h t) (hr : ReadSyms h t) :
    ReadSyms h' t' := by
  intro i h1 h2 hkb
  obtain ⟨hu, hi⟩ := e.back hP ⟨h1, h2, by rw [hkb]; decide⟩ (Or.inl hkb)
  obtain ⟨x, hs, hk, hb, ha⟩ := hr i h1 hu.2.1 (by rw [← hi]; exact hkb)
  exact ⟨x, e.symAt hP hs, by rw [hi]; exact hk, by rw [hi]; exact hb, ha⟩

theorem symList (e : PrepEv P h t h' t') (hP : Cells P h t) :
    ∀ (is : List Nat) {w : UInt64}, SymList h t w is → SymList h' t' w is
  | [], _, hl => hl
  | i :: is, _, ⟨ho, hkb, hl⟩ => by
    have hu : Used h t i := ho.used (by rw [hkb]; decide)
    have hi := e.same_of hP hu (by rw [hkb]; decide)
    exact ⟨ho.mono e.top, by rw [hi]; exact hkb, by rw [hi]; exact symList e hP is hl⟩

theorem symChain (e : PrepEv P h t h' t') (hP : Cells P h t) {w : UInt64}
    (hc : SymChain h t w) : SymChain h' t' w := by
  obtain ⟨is, hl, hnd, hall⟩ := hc
  refine ⟨is, e.symList hP is hl, hnd, fun i h1 h2 hkb => ?_⟩
  obtain ⟨hu, hi⟩ := e.back hP ⟨h1, h2, by rw [hkb]; decide⟩ (Or.inl hkb)
  exact hall i h1 hu.2.1 (by rw [← hi]; exact hkb)

theorem chunkLinks (e : PrepEv P h t h' t') (hP : Cells P h t) (hl : ChunkLinks h t) :
    ChunkLinks h' t' :=
  hl.back (fun _ hc => e.used hc) fun i c h1 hi hli => by
    have hk : DataKind (kindByte (h'[i]!).kind) := by
      rcases hli with ⟨hk | hk, _⟩ | ⟨hk, _⟩
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr hk))
    obtain ⟨hu, he⟩ := e.back hP ⟨h1, hi, hk.ne_zero⟩ hk
    refine ⟨hu.2.1, ?_⟩
    unfold LinksTo at hli ⊢
    rw [he] at hli
    exact hli

theorem vecPad (e : PrepEv P h t h' t') (hP : Cells P h t) (hv : VecPad h t) : VecPad h' t' := by
  intro i cs h1 h2 hkb hlen hcl j hj1 hj2
  obtain ⟨hu, hi⟩ := e.back hP ⟨h1, h2, by rw [hkb]; decide⟩ (Or.inr (Or.inr (Or.inl hkb)))
  rw [hi] at hlen hcl hj1
  obtain ⟨hcl', hsame⟩ := e.chunkList_back hP hcl
  have h0 := hv i cs h1 hu.2.1 (by rw [← hi]; exact hkb) hlen hcl' j hj1 hj2
  rw [payload_congr (by omega) fun k hk => (hsame k hk).symm]
  exact h0

theorem chunkEnds (e : PrepEv P h t h' t') (hP : Cells P h t) (hc : ChunkEnds h t) :
    ChunkEnds h' t' := by
  intro i h1 h2 hk cs hlen hcl
  have hk' : DataKind (kindByte (h'[i]!).kind) := by
    rcases hk with hk | hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  obtain ⟨hu, hi⟩ := e.back hP ⟨h1, h2, hk'.ne_zero⟩ hk'
  rw [hi] at hlen hcl ⊢
  obtain ⟨hcl', hsame⟩ := e.chunkList_back hP hcl
  have := hc i h1 hu.2.1 (by rw [← hi]; exact hk) cs hlen hcl'
  exact (ChunkEnd.congr fun c hc => by rw [hsame c hc]).mpr this

end PrepEv

/-! ## Data and the program's list -/

theorem SymAt.mono {h : Array Slot} {t t' : Nat} {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt h t w i s) (ht : t ≤ t') : SymAt h t' w i s :=
  SymAt.transfer hs ⟨by have := hs.1.2.2.1; omega, rfl, hs.2.1⟩ fun _ hu _ =>
    ⟨by have := hu.2.1; omega, rfl⟩

theorem SymObj.mono {h : Array Slot} {t t' : Nat} {w : UInt64} {s : Sym} (hs : SymObj h t w s)
    (ht : t ≤ t') : SymObj h t' w s :=
  let ⟨i, hi⟩ := hs; ⟨i, hi.mono ht⟩

/-- A chain of chunks survives an arena that keeps its chunks and a larger bound. -/
theorem ChunkList.move {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop} (ht : t ≤ t') :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → (∀ k ∈ cs, h'[k]! = h[k]!) →
      ChunkList h' t' ok c cs
  | _, [], _, _ => trivial
  | _, i :: _, ⟨ho, hkb, hok, hrest⟩, hag => by
    have e := hag i List.mem_cons_self
    exact ⟨ho.mono ht, by rw [e]; exact hkb, by rw [e]; exact hok,
      by rw [e]; exact ChunkList.move ht hrest fun k hk => hag k (List.mem_cons_of_mem _ hk)⟩

/-- A datum survives an arena that keeps the slots of its representation and the symbols, and a
larger bound. -/
theorem DatumRep.move {h h' : Array Slot} {t t' : Nat}
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s) (ht : t ≤ t') {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hag : ∀ j ∈ footList h w d, h'[j]! = h[j]!) :
    DatumRep h' t' w d := by
  revert hag
  induction hd with
  | bool b => intro _; exact .bool b
  | int h1 h2 => intro _; exact .int h1 h2
  | char hc => intro _; exact .char hc
  | nil => intro _; exact .nil
  | sym hs => intro _; exact .sym (hsym _ _ hs)
  | @str w i cs bs hs hb =>
    intro hag
    rw [hs.footList] at hag
    have e := hag i List.mem_cons_self
    have hcs : ∀ k ∈ cs, h'[k]! = h[k]! := fun k hk => hag k (List.mem_cons_of_mem _ hk)
    obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
    exact .str ⟨ho.mono ht, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen,
      by rw [e]; exact hcl.move ht hcs⟩ (hb.same hcs)
  | @pair w i n a d ho hkind _ _ iha ihd =>
    intro hag
    have hi : i < 2 ^ 61 := by have := ho.2.2.2; omega
    rw [ho.1, footList_pair_ref h hi] at hag
    have e := hag i List.mem_cons_self
    exact .pair (ho.mono ht) (by rw [e]; exact hkind)
      (by rw [e]; exact iha fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)))
      (by rw [e]; exact ihd fun j hj =>
        hag j (List.mem_cons_of_mem _ (List.mem_append_right _ hj)))
  | @vec w i cs es hs _ ih =>
    intro hag
    rw [hs.footList] at hag
    have e := hag i List.mem_cons_self
    have hcs : ∀ k ∈ cs, h'[k]! = h[k]! := fun k hk =>
      hag k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))
    obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
    refine .vec ⟨ho.mono ht, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen,
      by rw [e]; exact hcl.move ht hcs⟩ fun j hj => ?_
    rw [payload_congr (by omega) hcs]
    refine ih j hj fun k hk => hag k (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    have hsub := (footList_sublist_elemFoot h cs es 0 j hj).subset
    rw [Nat.zero_add] at hsub
    rw [getElem!_pos es j hj] at hk
    exact hsub hk

/-- The slots of the program's pairs, in order. -/
def progCells (h : Array Slot) : UInt64 → List Datum → List Nat
  | _, [] => []
  | w, _ :: ds => refIdx w :: progCells h (h[refIdx w]!).b ds

theorem progCells_mem (h : Array Slot) :
    ∀ (w : UInt64) (ds : List Datum), ∀ j ∈ progCells h w ds, j ∈ progFoot h w ds
  | _, [], _, hj => absurd hj List.not_mem_nil
  | w, d :: ds, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (progCells_mem h _ ds j hj))

theorem ProgRep.nil_inv {h : Array Slot} {t : Nat} {w : UInt64} (hr : ProgRep h t w []) :
    w = NILV := by
  cases hr; rfl

theorem ProgRep.cons_inv {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} {ds : List Datum}
    (hr : ProgRep h t w (d :: ds)) :
    ∃ i n, Obj t w i ∧ (h[i]!).kind = mkKind K_PAIR 0 n ∧ DatumRep h t (h[i]!).a d ∧
      ProgRep h t (h[i]!).b ds := by
  cases hr with
  | cons ho hk hd hr => exact ⟨_, _, ho, hk, hd, hr⟩

theorem ProgRep.foot_used {h : Array Slot} {t : Nat} :
    ∀ {w : UInt64} {ds : List Datum}, ProgRep h t w ds → ∀ j ∈ progFoot h w ds, Used h t j
  | _, _, .nil, _, hj => absurd hj List.not_mem_nil
  | _, _, .cons (i := i) ho hk hd hr, j, hj => by
    have hi : i < 2 ^ 61 := by have := ho.2.2.2; omega
    change j ∈ refIdx _ :: (footList h (h[refIdx _]!).a _ ++ progFoot h (h[refIdx _]!).b _) at hj
    rw [ho.1, refIdx_ref_eq hi] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)
    · rcases List.mem_append.mp hj with hj | hj
      · exact (hd.foot_used j hj).1
      · exact ProgRep.foot_used hr j hj

theorem ProgRep.cells {h : Array Slot} {t : Nat} :
    ∀ {w : UInt64} {ds : List Datum}, ProgRep h t w ds →
      ∀ j ∈ progCells h w ds, kindByte (h[j]!).kind = K_PAIR
  | _, _, .nil, _, hj => absurd hj List.not_mem_nil
  | _, _, .cons (i := i) ho hk _ hr, j, hj => by
    have hi : i < 2 ^ 61 := by have := ho.2.2.2; omega
    change j ∈ refIdx _ :: progCells h (h[refIdx _]!).b _ at hj
    rw [ho.1, refIdx_ref_eq hi] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hk, kindByte_mkKind (by decide) (by decide)]
    · exact ProgRep.cells hr j hj

/-- The program's list survives an arena that keeps the slots of its pairs and of its data's
representations, the symbols, and a larger bound, with the same slots. -/
theorem ProgRep.move {h h' : Array Slot} {t t' : Nat}
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s) (ht : t ≤ t') :
    ∀ {w : UInt64} {ds : List Datum}, ProgRep h t w ds →
      (∀ j ∈ progFoot h w ds, h'[j]! = h[j]!) →
      ProgRep h' t' w ds ∧ progFoot h' w ds = progFoot h w ds ∧
        progCells h' w ds = progCells h w ds
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | _, _, .cons (i := i) (d := d) (ds := ds) ho hk hd hr, hag => by
    have hi : i < 2 ^ 61 := by have := ho.2.2.2; omega
    have hw := ho.1
    subst hw
    change ∀ j ∈ refIdx (ref i) :: (footList h (h[refIdx (ref i)]!).a d ++
      progFoot h (h[refIdx (ref i)]!).b ds), h'[j]! = h[j]! at hag
    rw [refIdx_ref_eq hi] at hag
    have e := hag i List.mem_cons_self
    have hagd : ∀ j ∈ footList h (h[i]!).a d, h'[j]! = h[j]! := fun j hj =>
      hag j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    obtain ⟨hr', hf, hc⟩ := ProgRep.move hsym ht hr fun j hj =>
      hag j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    refine ⟨.cons (ho.mono ht) (by rw [e]; exact hk) (by rw [e]; exact hd.move hsym ht hagd)
      (by rw [e]; exact hr'), ?_, ?_⟩
    · change refIdx (ref i) :: (footList h' (h'[refIdx (ref i)]!).a d ++
        progFoot h' (h'[refIdx (ref i)]!).b ds) = refIdx (ref i) :: (footList h
        (h[refIdx (ref i)]!).a d ++ progFoot h (h[refIdx (ref i)]!).b ds)
      rw [refIdx_ref_eq hi, e, hd.footList_congr hagd, hf]
    · change refIdx (ref i) :: progCells h' (h'[refIdx (ref i)]!).b ds =
        refIdx (ref i) :: progCells h (h[refIdx (ref i)]!).b ds
      rw [refIdx_ref_eq hi, e, hc]

/-! ## Code under an arena that keeps its nodes and the slots of its literals -/

/-- A code node survives an arena that keeps the code nodes of `N`, into the node set `N'`. -/
theorem CodeAt.moveIn {h h' : Array Slot} {N N' : Nat → Prop}
    (hN : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → N' i)
    (hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!)
    {w : UInt64} {i : Nat} {sub : UInt64} (hc : CodeAt h N w i sub)
    (hsub : sub < 65536 := by decide) : CodeAt h' N' w i sub ∧ h'[i]! = h[i]! := by
  have hkb := hc.kind_byte hsub
  have e := hcode i hc.2.1 hc.2.2.1 hkb
  obtain ⟨n, hn⟩ := hc.2.2.2.2
  exact ⟨⟨hc.1, hc.2.1, hN i hc.2.1 hc.2.2.1 hkb, hc.2.2.2.1, n, by rw [e]; exact hn⟩, e⟩

mutual

/-- Code survives an arena that keeps its code nodes and the slots `Q` of its literals, with the
node set `N'` and the constants of the new arena, when every datum whose representation lies in `Q`
survives.  Its literals keep their slots. -/
theorem CodeRep.moveIn {h h' : Array Slot} {t t' tc tc' : Nat} {N N' Q : Nat → Prop}
    (hN : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → N' i)
    (hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hdat : ∀ w d, DatumRep h tc w d → (∀ j ∈ footList h w d, Q j) → DatumRep h' tc' w d)
    (hQ : ∀ j, Q j → h'[j]! = h[j]!) {σ : List Var} {w : UInt64} {e : Expr} :
    CodeRep h t N (ExpConst h tc) σ w e → (∀ j ∈ codeFoot h w e, Q j) →
      CodeRep h' t' N' (ExpConst h' tc') σ w e ∧ codeFoot h' w e = codeFoot h w e
  | .const (i := i) (k := k) ha hk, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    cases k with
    | datum d =>
      rw [codeFoot_const_ref h (by omega)] at hf
      have hq : ∀ j ∈ footList h (h[i]!).a d, Q j := by
        cases hcd : d.compound
        · rw [footList_atom h _ hcd]; intro j hj; cases hj
        · rw [hcd, ite_eq_left rfl] at hf; exact hf
      have hk' : DatumRep h tc (h[i]!).a d := hk
      refine ⟨.const ha' (by rw [e]; exact hdat _ _ hk' hq), ?_⟩
      rw [codeFoot_const_ref h' (by omega), codeFoot_const_ref h (by omega), e,
        hk'.footList_congr fun j hj => hQ j (hq j hj)]
    | lit l => exact (hk : False).elim
    | undefined =>
      exact ⟨.const ha' (by rw [e]; exact hk), by
        rw [codeFoot_const_other _ _ (by intro d e; cases e),
          codeFoot_const_other _ _ (by intro d e; cases e)]⟩
    | unspecified =>
      exact ⟨.const ha' (by rw [e]; exact hk), by
        rw [codeFoot_const_other _ _ (by intro d e; cases e),
          codeFoot_const_other _ _ (by intro d e; cases e)]⟩
    | prim p =>
      exact ⟨.const ha' (by rw [e]; exact hk), by
        rw [codeFoot_const_other _ _ (by intro d e; cases e),
          codeFoot_const_other _ _ (by intro d e; cases e)]⟩
  | .lref ha hn hn24 hx, _ => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    exact ⟨.lref ha' (by rw [e]; exact hn) hn24 hx, by rw [codeFoot_var, codeFoot_var]⟩
  | .gref ha hs hx, _ => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    exact ⟨.gref ha' (by rw [e]; exact hsym _ _ hs) hx, by rw [codeFoot_var, codeFoot_var]⟩
  | .lset ha hn hn24 hx he, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_set_ref h (by omega)] at hf
    obtain ⟨he', hfe⟩ := CodeRep.moveIn hN hcode hsym hdat hQ he hf
    exact ⟨.lset ha' (by rw [e]; exact hn) hn24 hx (by rw [e]; exact he'), by
      rw [codeFoot_set_ref h' (by omega), codeFoot_set_ref h (by omega), e, hfe]⟩
  | .gset ha hs hx he, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_set_ref h (by omega)] at hf
    obtain ⟨he', hfe⟩ := CodeRep.moveIn hN hcode hsym hdat hQ he hf
    exact ⟨.gset ha' (by rw [e]; exact hsym _ _ hs) hx (by rw [e]; exact he'), by
      rw [codeFoot_set_ref h' (by omega), codeFoot_set_ref h (by omega), e, hfe]⟩
  | .ite ha hch, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_ite_ref h (by omega)] at hf
    obtain ⟨hch', hfe⟩ := ChainRep.moveIn hN hcode hsym hdat hQ hch hf
    exact ⟨.ite ha' (by rw [e]; exact hch'), by
      rw [codeFoot_ite_ref h' (by omega), codeFoot_ite_ref h (by omega), e, hfe]⟩
  | .lam ha hn hlen hr hch, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_lam_ref h (by omega)] at hf
    obtain ⟨hch', hfe⟩ := ChainRep.moveIn hN hcode hsym hdat hQ hch hf
    exact ⟨.lam ha' (by rw [e]; exact hn) hlen (by rw [e]; exact hr) (by rw [e]; exact hch'), by
      rw [codeFoot_lam_ref h' (by omega), codeFoot_lam_ref h (by omega), e, hfe]⟩
  | .app ha hf0 hch hlen, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_app_ref h (by omega)] at hf
    obtain ⟨hf', hfe1⟩ := CodeRep.moveIn hN hcode hsym hdat hQ hf0
      fun j hj => hf j (List.mem_append_left _ hj)
    obtain ⟨hch', hfe2⟩ := ChainRep.moveIn hN hcode hsym hdat hQ hch
      fun j hj => hf j (List.mem_append_right _ hj)
    exact ⟨.app ha' (by rw [e]; exact hf') (by rw [e]; exact hch') hlen, by
      rw [codeFoot_app_ref h' (by omega), codeFoot_app_ref h (by omega), e, hfe1, hfe2]⟩

/-- A chain of code survives such an arena, with the slots of its literals. -/
theorem ChainRep.moveIn {h h' : Array Slot} {t t' tc tc' : Nat} {N N' Q : Nat → Prop}
    (hN : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → N' i)
    (hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hdat : ∀ w d, DatumRep h tc w d → (∀ j ∈ footList h w d, Q j) → DatumRep h' tc' w d)
    (hQ : ∀ j, Q j → h'[j]! = h[j]!) {σ : List Var} {w : UInt64} {es : List Expr} :
    ChainRep h t N (ExpConst h tc) σ w es → (∀ j ∈ chainFoot h w es, Q j) →
      ChainRep h' t' N' (ExpConst h' tc') σ w es ∧ chainFoot h' w es = chainFoot h w es
  | .nil, _ => ⟨.nil, by rw [chainFoot_nil, chainFoot_nil]⟩
  | .cons ha he hes, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [chainFoot_cons_ref h (by omega)] at hf
    obtain ⟨he', hfe1⟩ := CodeRep.moveIn hN hcode hsym hdat hQ he
      fun j hj => hf j (List.mem_append_left _ hj)
    obtain ⟨hes', hfe2⟩ := ChainRep.moveIn hN hcode hsym hdat hQ hes
      fun j hj => hf j (List.mem_append_right _ hj)
    exact ⟨.cons ha' (by rw [e]; exact he') (by rw [e]; exact hes'), by
      rw [chainFoot_cons_ref h' (by omega), chainFoot_cons_ref h (by omega), e, hfe1, hfe2]⟩

end

/-- A top-level form survives such an arena, with the slots of its literals. -/
theorem TopRep.moveIn {h h' : Array Slot} {t t' tc tc' : Nat} {N N' Q : Nat → Prop}
    (hN : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → N' i)
    (hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hdat : ∀ w d, DatumRep h tc w d → (∀ j ∈ footList h w d, Q j) → DatumRep h' tc' w d)
    (hQ : ∀ j, Q j → h'[j]! = h[j]!) {w : UInt64} {f : TopForm} :
    TopRep h t N (ExpConst h tc) w f → (∀ j ∈ topFoot h w f, Q j) →
      TopRep h' t' N' (ExpConst h' tc') w f ∧ topFoot h' w f = topFoot h w f
  | .expr hc, hf => by
    obtain ⟨hc', hfe⟩ := hc.moveIn hN hcode hsym hdat hQ hf
    exact ⟨.expr hc', by rw [topFoot_expr, topFoot_expr, hfe]⟩
  | .define ha hs hc, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [topFoot_define, fb_ref_eq h (by omega)] at hf
    obtain ⟨hc', hfe⟩ := hc.moveIn hN hcode hsym hdat hQ hf
    exact ⟨.define ha' (by rw [e]; exact hsym _ _ hs) (by rw [e]; exact hc'), by
      rw [topFoot_define, topFoot_define, fb_ref_eq h' (by omega), fb_ref_eq h (by omega), e,
        hfe]⟩

/-- The chain of a datum's top-level forms survives such an arena, with the slots of its
literals. -/
theorem TopChainRep.moveIn {h h' : Array Slot} {t t' tc tc' : Nat} {N N' Q : Nat → Prop}
    (hN : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → N' i)
    (hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hdat : ∀ w d, DatumRep h tc w d → (∀ j ∈ footList h w d, Q j) → DatumRep h' tc' w d)
    (hQ : ∀ j, Q j → h'[j]! = h[j]!) :
    ∀ {w : UInt64} {fs : List TopForm}, TopChainRep h t N (ExpConst h tc) w fs →
      (∀ j ∈ topChainFoot h w fs, Q j) →
      TopChainRep h' t' N' (ExpConst h' tc') w fs ∧ topChainFoot h' w fs = topChainFoot h w fs
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons ha hf0 hfs, hf => by
    obtain ⟨ha', e⟩ := ha.moveIn hN hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [topChainFoot_cons, fa_ref_eq h (by omega), fb_ref_eq h (by omega)] at hf
    obtain ⟨hf', hfe1⟩ := hf0.moveIn hN hcode hsym hdat hQ
      fun j hj => hf j (List.mem_append_left _ hj)
    obtain ⟨hfs', hfe2⟩ := TopChainRep.moveIn hN hcode hsym hdat hQ hfs
      fun j hj => hf j (List.mem_append_right _ hj)
    exact ⟨.cons ha' (by rw [e]; exact hf') (by rw [e]; exact hfs'), by
      rw [topChainFoot_cons, topChainFoot_cons, fa_ref_eq h' (by omega), fa_ref_eq h (by omega),
        fb_ref_eq h' (by omega), fb_ref_eq h (by omega), e, hfe1, hfe2]⟩

/-! ## Entries of the prepared program -/

/-- An entry survives the evolution of the arena when the representation of its datum lies outside
the pairs that the evolution writes. -/
theorem PrepXEntry.move {P : Nat → Prop} {h h' : Array Slot} {t t' : Nat} (e : PrepEv P h t h' t')
    (hP : PrepEv.Cells P h t) {v wd : UInt64} {d : Datum} (hd : DatumRep h t wd d)
    (hfoot : ∀ j ∈ footList h wd d, ¬ P j) (hx : PrepXEntry h t v wd d) :
    PrepXEntry h' t' v wd d := by
  have hag : ∀ j ∈ footList h wd d, h'[j]! = h[j]! := fun j hj =>
    e.same j (hd.foot_used j hj).1 (hfoot j hj)
  have hfe : footList h' wd d = footList h wd d := hd.footList_congr hag
  unfold PrepXEntry at hx ⊢
  cases hr : Demos.Scheme.Semantics.expandTop d with
  | ok fs =>
    rw [hr] at hx
    obtain ⟨⟨N, hN, hc⟩, hnd, hin⟩ := hx
    have hcode : ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]! :=
      fun i h1 hi hk => e.same_of hP ⟨h1, (hN i hi).1, by rw [hk]; decide⟩ (by rw [hk]; decide)
    obtain ⟨hc', hfe2⟩ := TopChainRep.moveIn (N' := fun i => 1 ≤ i ∧ N i) (Q := FootIn h wd d)
      (fun i h1 hi _ => ⟨h1, hi⟩) hcode (fun _ _ hs => e.symObj hP hs)
      (fun _ _ hd' hq => hd'.move (fun _ _ hs => e.symObj hP hs) e.top
        fun j hj => hag j (hq j hj))
      (fun j hj => hag j hj) hc hin
    refine ⟨⟨fun i => 1 ≤ i ∧ N i, fun i hi => ⟨lt_of_lt_of_le (hN i hi.2).1 e.top, ?_⟩, hc'⟩,
      ?_, ?_⟩
    · rw [hcode i hi.1 hi.2 (hN i hi.2).2]; exact (hN i hi.2).2
    · rw [hfe2]; exact hnd
    · intro j hj
      rw [hfe2] at hj
      show j ∈ footList h' wd d
      rw [hfe]; exact hin j hj
  | error err =>
    rw [hr] at hx
    obtain ⟨i, n, ho, hkind, hb, ha, hse⟩ := hx
    have hkb : kindByte (h[i]!).kind = K_CODE := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have ei := e.same_of hP (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide)
    exact ⟨i, n, ho.mono e.top, by rw [ei]; exact hkind, by rw [ei]; exact hb,
      by rw [ei]; exact ha, by rw [ei]; exact hse.transfer fun _ _ hs => e.symObj hP hs⟩

end Demos.Scheme.Refinement
