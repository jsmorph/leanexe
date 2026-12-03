module

public import Demos.Scheme.Refinement.PrepSpec
public import Demos.Scheme.Refinement.CodeFootLemmas
public import Demos.Scheme.Refinement.StrSymbols

@[expose] public section

/-! The objects of the literals of the program at the start of the evaluation (part R7).

The reference's `prepare` allocates the object of each compound literal with `ofDatum false`,
which appends to the store, in a fixed order, the locations of the object's parts: the car and the
cdr of each pair after those of its parts, the identity and the characters of each string, and the
identity and the elements of each vector.  `DatumRep.prop` lists the places of those locations on
the slots of the datum's representation (`footList`): the fields `a` and `b` of each pair, the
identity and the bytes of the chunks of each string, and the identity and the payload fields of the
chunks of each vector, as `ValRep` and `PlaceVal` place them.  The places have no repeats when the
representation has none, lie on the representation's slots, and have the kinds that keep a field
place and a byte place apart.  Under every map that places the new locations so, the datum's word
represents the object and each place holds its location's value; a byte place needs the bytes of
the string below 128 (`AscFoot`), which `DatumRep.ascFoot` derives from `AsciiStrings`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Val State)

namespace Start

/-! ## Maps and places -/

/-- The map `φ` places the locations from `b` on the places `P`, in order. -/
def MapsFrom (φ : LocMap) (b : Nat) (P : List Place) : Prop :=
  ∀ m, m < P.length → φ (b + m) = P[m]?

theorem MapsFrom.left {φ : LocMap} {b : Nat} {A B : List Place} (hm : MapsFrom φ b (A ++ B)) :
    MapsFrom φ b A := fun m h => by
  rw [hm m (by rw [List.length_append]; omega), List.getElem?_append_left h]

theorem MapsFrom.right {φ : LocMap} {b : Nat} {A B : List Place} (hm : MapsFrom φ b (A ++ B)) :
    MapsFrom φ (b + A.length) B := fun m h => by
  rw [Nat.add_assoc, hm (A.length + m) (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem MapsFrom.at {φ : LocMap} {b : Nat} {P : List Place} (hm : MapsFrom φ b P) {m : Nat}
    {p : Place} (hp : P[m]? = some p) : φ (b + m) = some p := by
  have : m < P.length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
  rw [hm m this, hp]

/-- The places `P` hold the values `V`, in order. -/
def PlacesVal (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) (P : List Place)
    (V : List Val) : Prop :=
  ∀ (m : Nat) (p : Place) (v : Val), P[m]? = some p → V[m]? = some v → PlaceVal φ h t T p v

theorem PlacesVal.nil {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} :
    PlacesVal φ h t T [] [] := fun m p v hp => by simp at hp

theorem PlacesVal.append {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel}
    {A B : List Place} {A' B' : List Val} (hA : PlacesVal φ h t T A A')
    (hB : PlacesVal φ h t T B B') (hl : A.length = A'.length) :
    PlacesVal φ h t T (A ++ B) (A' ++ B') := by
  intro m p v hp hv
  by_cases hm : m < A.length
  · rw [List.getElem?_append_left hm] at hp
    rw [List.getElem?_append_left (hl ▸ hm)] at hv
    exact hA m p v hp hv
  · rw [List.getElem?_append_right (by omega)] at hp
    rw [List.getElem?_append_right (by omega), ← hl] at hv
    exact hB _ p v hp hv

theorem PlacesVal.cons {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {p : Place} {v : Val}
    {P : List Place} {V : List Val} (hp : PlaceVal φ h t T p v) (hP : PlacesVal φ h t T P V) :
    PlacesVal φ h t T (p :: P) (v :: V) := by
  intro m q u hq hu
  cases m with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hu
    subst hq; subst hu; exact hp
  | succ m =>
    simp only [List.getElem?_cons_succ] at hq hu
    exact hP m q u hq hu

/-- The kind word of an immutable chunk of a string's bytes. -/
abbrev byteChunk : UInt64 := mkKind K_CHUNK CH_BYTES 0

/-- The kinds of the slots of the places of a literal: a byte lies in an immutable chunk of a
string's bytes, and a field in a slot that is no such chunk and no symbol. -/
def PlaceKind (h : Array Slot) : Place → Prop
  | .byte j _ => (h[j]!).kind = byteChunk
  | .field j _ => (h[j]!).kind ≠ byteChunk ∧ kindByte (h[j]!).kind ≠ K_SYMBOL
  | _ => True

/-- A place on a slot of `X` in use below `t` that is no code node. -/
def DataIn (h : Array Slot) (t : Nat) (X : List Nat) (p : Place) : Prop :=
  ∃ j, p.slot = some j ∧ j ∈ X ∧ Used h t j ∧ kindByte (h[j]!).kind ≠ K_CODE

theorem DataIn.mono {h : Array Slot} {t : Nat} {X Y : List Nat} {p : Place}
    (hp : DataIn h t X p) (hXY : ∀ j ∈ X, j ∈ Y) : DataIn h t Y p := by
  obtain ⟨j, e, hj, hu, hc⟩ := hp
  exact ⟨j, e, hXY j hj, hu, hc⟩

/-- No place lies in two disjoint parts of a list without repeats. -/
theorem DataIn.disj {h : Array Slot} {t : Nat} {X Y : List Nat} {p : Place}
    (hX : DataIn h t X p) (hY : DataIn h t Y p) (hXY : (X ++ Y).Nodup) : False := by
  obtain ⟨j, e, hj, -, -⟩ := hX
  obtain ⟨j', e', hj', -, -⟩ := hY
  rw [e] at e'; cases e'
  exact (List.nodup_append.mp hXY).2.2 j hj j hj' rfl

/-- Every immutable chunk of a string's bytes among the slots `X` holds bytes below 128. -/
def AscFoot (h : Array Slot) (X : List Nat) : Prop :=
  ∀ c ∈ X, (h[c]!).kind = byteChunk → ∀ k < 24, chunkByte h c k < 128

theorem AscFoot.mono {h : Array Slot} {X Y : List Nat} (ha : AscFoot h Y)
    (hXY : ∀ j ∈ X, j ∈ Y) : AscFoot h X := fun c hc => ha c (hXY c hc)

/-! ## Kinds of slots -/

theorem byteChunk_kindByte : kindByte byteChunk = K_CHUNK :=
  kindByte_mkKind (by decide) (by decide)

theorem ne_byteChunk {k : UInt64} (hk : kindByte k ≠ K_CHUNK) : k ≠ byteChunk := by
  rintro rfl; exact hk byteChunk_kindByte

theorem flagged_false_kindByte {k : UInt64} (hk : k < 256) : kindByte (flagged k false) = k := by
  unfold flagged; exact kindByte_mkKind hk (by decide)

theorem valuesChunk_ne : mkKind K_CHUNK CH_VALUES 0 ≠ byteChunk := by decide

/-! ## The store's allocations -/

theorem alloc_eq (s : State) (v : Val) :
    s.alloc v = (s.store.length, { s with store := s.store ++ [v] }) := rfl

theorem allocAll_eq : ∀ (s : State) (vs : List Val),
    s.allocAll vs = (List.range' s.store.length vs.length, { s with store := s.store ++ vs })
  | s, [] => by simp [State.allocAll]
  | s, v :: vs => by
    rw [State.allocAll]
    simp only [alloc_eq]
    rw [allocAll_eq _ vs]
    simp only [List.length_append, List.length_nil, List.append_assoc, List.singleton_append,
      List.length_cons, List.range'_succ]

theorem ofDatum_pair (s : State) (m : Bool) (a d : Datum) :
    s.ofDatum m (.pair a d) =
      ((s.ofDatum m a).2.ofDatum m d).2.cons (s.ofDatum m a).1
        ((s.ofDatum m a).2.ofDatum m d).1 m := by
  rw [State.ofDatum]

theorem cons_eq (s : State) (a d : Val) (m : Bool) :
    s.cons a d m = (.pair s.store.length (s.store.length + 1) m,
      { s with store := s.store ++ [a, d] }) := by
  simp [State.cons, alloc_eq]

theorem ofDatum_str (s : State) (m : Bool) (bs : List UInt8) :
    s.ofDatum m (.str bs) = (.str s.store.length (List.range' (s.store.length + 1) bs.length) m,
      { s with store := s.store ++ (.unspecified :: bs.map Val.char) }) := by
  rw [State.ofDatum]
  simp [alloc_eq, allocAll_eq]

theorem ofDatum_vec (s : State) (m : Bool) (e : Datum) :
    s.ofDatum m (.vec e) = (.vec s.store.length ((s.alloc .unspecified).2.ofElems m e).1 m,
      ((s.alloc .unspecified).2.ofElems m e).2) := by
  rw [State.ofDatum]; rfl

theorem ofElems_pair (s : State) (m : Bool) (a d : Datum) :
    s.ofElems m (.pair a d) = ((s.ofDatum m a).2.store.length ::
      (((s.ofDatum m a).2.alloc (s.ofDatum m a).1).2.ofElems m d).1,
      (((s.ofDatum m a).2.alloc (s.ofDatum m a).1).2.ofElems m d).2) := by
  rw [State.ofElems]; rfl

theorem ofElems_nil (s : State) (m : Bool) : s.ofElems m .nil = ([], s) := by
  rw [State.ofElems]; intro a d e; cases e

theorem ofDatum_atom (s : State) (m : Bool) {d : Datum} (hd : d.compound = false) :
    (s.ofDatum m d).2 = s := by
  cases d <;> first | rfl | simp [Datum.compound] at hd

theorem state_append_nil (s : State) : { s with store := s.store ++ [] } = s := by
  cases s; simp

/-! ## The places of a datum's object -/

/-- The run of `ofDatum false` on the datum `d` at `w` with the places `P`: from every state, it
appends one value for each place, and under every map that places the new locations on `P` in
order, `w` represents the object and each place holds its value. -/
def DatumAlloc (h : Array Slot) (t : Nat) (w : UInt64) (d : Datum) (P : List Place) : Prop :=
  ∀ s : State, ∃ V : List Val, (s.ofDatum false d).2 = { s with store := s.store ++ V } ∧
    V.length = P.length ∧ ∀ (φ : LocMap) (T : TopRel), MapsFrom φ s.store.length P →
      ValRep φ h t T w (s.ofDatum false d).1 ∧ PlacesVal φ h t T P V

/-- The places of the object of the datum `d` at `w`: without repeats when the representation has
none, on the representation's slots, of the kinds of `PlaceKind`, and those of `DatumAlloc` when
the strings' bytes are below 128. -/
def DatumProp (h : Array Slot) (t : Nat) (w : UInt64) (d : Datum) : Prop :=
  ∃ P : List Place, ((footList h w d).Nodup → P.Nodup) ∧
    (∀ p ∈ P, DataIn h t (footList h w d) p ∧ PlaceKind h p) ∧
    (AscFoot h (footList h w d) → DatumAlloc h t w d P)

/-- An atom and a symbol take no location. -/
theorem atom_prop {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hc : d.compound = false) : DatumProp h t w d :=
  ⟨[], fun _ => List.nodup_nil, by simp, fun _ s =>
    ⟨[], by rw [ofDatum_atom s false hc, state_append_nil], rfl,
      fun _ _ _ => ⟨hd.atom_val hc s, PlacesVal.nil⟩⟩⟩

/-- The place of element `m` of a vector whose chunks are `cs`. -/
def chunkPlace (cs : List Nat) (m : Nat) : Place := .field cs[m / 3]! ⟨m % 3 + 1, by omega⟩

theorem chunkPlace_inj {cs : List Nat} (hn : cs.Nodup) {m m' : Nat} (hm : m / 3 < cs.length)
    (hm' : m' / 3 < cs.length) (e : chunkPlace cs m = chunkPlace cs m') : m = m' := by
  unfold chunkPlace at e
  simp only [Place.field.injEq, Fin.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  rw [getElem!_pos cs _ hm, getElem!_pos cs _ hm'] at e1
  have := (hn.getElem_inj_iff).mp e1
  omega

theorem chunkPlace_mem {cs : List Nat} {m : Nat} (hm : m / 3 < cs.length) : cs[m / 3]! ∈ cs := by
  rw [getElem!_pos cs _ hm]; exact List.getElem_mem hm

theorem chunkPlace_dataIn {h : Array Slot} {t : Nat} {c0 : UInt64} {cs : List Nat}
    (hcl : ChunkList h t (chunkOk CH_VALUES false) c0 cs) {m : Nat} (hm : m / 3 < cs.length) :
    DataIn h t cs (chunkPlace cs m) := by
  have hmem := chunkPlace_mem hm
  refine ⟨_, rfl, hmem, hcl.used _ hmem, ?_⟩
  rw [ChunkList.kind hcl _ hmem]; decide

theorem chunkPlace_kind {h : Array Slot} {t : Nat} {c0 : UInt64} {cs : List Nat}
    (hcl : ChunkList h t (chunkOk CH_VALUES false) c0 cs) {m : Nat} (hm : m / 3 < cs.length) :
    PlaceKind h (chunkPlace cs m) := by
  have hmem := chunkPlace_mem hm
  have hk : (h[cs[m / 3]!]!).kind = mkKind K_CHUNK CH_VALUES 0 := (hcl.below _ hmem).2
  show (h[cs[m / 3]!]!).kind ≠ byteChunk ∧ kindByte (h[cs[m / 3]!]!).kind ≠ K_SYMBOL
  rw [hk]; exact ⟨valuesChunk_ne, by rw [kindByte_mkKind (by decide) (by decide)]; decide⟩

/-- The places of the elements of a vector from element `k`, whose chunks are `cs`: those of
each element's object and the element's own place in the chunks. -/
def ElemsProp (h : Array Slot) (t : Nat) (cs : List Nat) (k : Nat) (es : List Datum) : Prop :=
  ∃ P : List Place, ((cs ++ elemFoot h cs k (Datum.list es)).Nodup → P.Nodup) ∧
    (∀ p ∈ P, (DataIn h t (elemFoot h cs k (Datum.list es)) p ∨
      ∃ j < es.length, p = chunkPlace cs (k + j)) ∧ PlaceKind h p) ∧
    (AscFoot h (elemFoot h cs k (Datum.list es)) → ∀ s : State, ∃ V : List Val,
      (s.ofElems false (Datum.list es)).2 = { s with store := s.store ++ V } ∧
      V.length = P.length ∧ (s.ofElems false (Datum.list es)).1.length = es.length ∧
      ∀ (φ : LocMap) (T : TopRel), MapsFrom φ s.store.length P →
        (∀ j < es.length,
          φ (s.ofElems false (Datum.list es)).1[j]! = some (chunkPlace cs (k + j))) ∧
        PlacesVal φ h t T P V)

theorem elems_prop {h : Array Slot} {t : Nat} {c0 : UInt64} {cs : List Nat}
    (hcl : ChunkList h t (chunkOk CH_VALUES false) c0 cs) :
    ∀ (es : List Datum) (k : Nat), (∀ j < es.length, (k + j) / 3 < cs.length) →
      (∀ j < es.length, DatumProp h t (payload h cs (k + j)) es[j]!) → ElemsProp h t cs k es
  | [], k, _, _ => ⟨[], fun _ => List.nodup_nil, by simp, fun _ s =>
      ⟨[], by rw [show Datum.list [] = .nil from rfl, ofElems_nil, state_append_nil], rfl,
        by rw [show Datum.list [] = .nil from rfl, ofElems_nil]; rfl,
        fun _ _ _ => ⟨fun j hj => absurd hj (by simp), PlacesVal.nil⟩⟩⟩
  | e :: es, k, hlt, hp => by
    have hl : Datum.list (e :: es) = .pair e (Datum.list es) := rfl
    have hfoot : elemFoot h cs k (Datum.list (e :: es)) =
        footList h (payload h cs k) e ++ elemFoot h cs (k + 1) (Datum.list es) := by
      rw [hl, elemFoot_pair]
    have hk3 : k / 3 < cs.length := by simpa using hlt 0 (by simp)
    have hlt1 : ∀ j < es.length, (k + 1 + j) / 3 < cs.length := fun j hj => by
      have := hlt (j + 1) (by simp; omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at this
    obtain ⟨Pe, ne, me, ae⟩ : DatumProp h t (payload h cs k) e := by simpa using hp 0 (by simp)
    obtain ⟨Pr, nr, mr, ar⟩ := elems_prop hcl es (k + 1) hlt1
      (fun j hj => by
        have := hp (j + 1) (by simp; omega)
        rw [show k + (j + 1) = k + 1 + j by omega] at this
        simpa using this)
    have hcp := chunkPlace_dataIn hcl hk3
    refine ⟨Pe ++ chunkPlace cs k :: Pr, ?_, ?_, ?_⟩
    · rw [hfoot]
      intro hnd
      have hcs : cs.Nodup := (List.nodup_append.mp hnd).1
      have hce : (cs ++ footList h (payload h cs k) e).Nodup :=
        (List.Sublist.append_left (List.sublist_append_left _ _) cs).nodup hnd
      have hcr : (cs ++ elemFoot h cs (k + 1) (Datum.list es)).Nodup :=
        (List.Sublist.append_left (List.sublist_append_right _ _) cs).nodup hnd
      have her :
          (footList h (payload h cs k) e ++ elemFoot h cs (k + 1) (Datum.list es)).Nodup :=
        (List.sublist_append_right _ _).nodup hnd
      refine List.nodup_append.mpr ⟨ne (List.nodup_append.mp her).1,
        List.nodup_cons.mpr ⟨fun hm => ?_, nr hcr⟩, fun p hp q hq e => ?_⟩
      · rcases (mr _ hm).1 with hd | ⟨j, hj, e⟩
        · exact DataIn.disj hcp hd hcr
        · have := chunkPlace_inj hcs hk3 (hlt1 j hj) e
          omega
      · subst e
        have hpe := (me p hp).1
        rcases List.mem_cons.mp hq with rfl | hq
        · exact DataIn.disj hcp hpe hce
        · rcases (mr p hq).1 with hd | ⟨j, hj, rfl⟩
          · exact DataIn.disj hpe hd her
          · exact DataIn.disj (chunkPlace_dataIn hcl (hlt1 j hj)) hpe hce
    · intro p hp
      rw [hfoot]
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨Or.inl ((me p hp).1.mono fun j hj => List.mem_append_left _ hj), (me p hp).2⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Or.inr ⟨0, by simp, by simp⟩, chunkPlace_kind hcl hk3⟩
      · refine ⟨?_, (mr p hp).2⟩
        rcases (mr p hp).1 with hd | ⟨j, hj, rfl⟩
        · exact Or.inl (hd.mono fun j hj => List.mem_append_right _ hj)
        · exact Or.inr ⟨j + 1, by simp; omega, by congr 1; omega⟩
    · intro hasc s
      rw [hfoot] at hasc
      obtain ⟨Ve, ee, le, re⟩ := ae (hasc.mono fun j hj => List.mem_append_left _ hj) s
      obtain ⟨Vr, er, lr, lenr, rr⟩ := ar (hasc.mono fun j hj => List.mem_append_right _ hj)
        ((s.ofDatum false e).2.alloc (s.ofDatum false e).1).2
      have hs1 : (s.ofDatum false e).2.store.length = s.store.length + Pe.length := by
        rw [ee, List.length_append, le]
      refine ⟨Ve ++ (s.ofDatum false e).1 :: Vr, ?_, ?_, ?_, fun φ T hm => ?_⟩
      · rw [hl, ofElems_pair, er, alloc_eq, ee]
        simp
      · simp [le, lr]
      · rw [hl, ofElems_pair]; simp [lenr]
      have hme : MapsFrom φ s.store.length Pe := hm.left
      have hmc : MapsFrom φ (s.store.length + Pe.length) (chunkPlace cs k :: Pr) := hm.right
      have hmr :
          MapsFrom φ ((s.ofDatum false e).2.alloc (s.ofDatum false e).1).2.store.length Pr := by
        rw [alloc_eq]
        simp only [List.length_append, List.length_singleton, hs1]
        exact MapsFrom.right (A := [chunkPlace cs k]) hmc
      obtain ⟨hve, hpe⟩ := re φ T hme
      obtain ⟨hls, hpr⟩ := rr φ T hmr
      refine ⟨fun j hj => ?_, PlacesVal.append hpe (PlacesVal.cons ?_ hpr) le.symm⟩
      · rw [hl, ofElems_pair]
        cases j with
        | zero =>
          simp only [List.getElem!_cons_zero, Nat.add_zero]
          rw [hs1]
          exact hmc.at (m := 0) rfl
        | succ j =>
          simp only [List.getElem!_cons_succ]
          rw [hls j (by simp at hj; omega), show k + 1 + j = k + (j + 1) by omega]
      · show ValRep φ h t T (payload h cs k) (s.ofDatum false e).1
        simpa using hve

/-- The places of the object of every datum that a word represents. -/
theorem DatumRep.prop {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : DatumProp h t w d := by
  induction hd with
  | bool b => exact atom_prop (.bool b) rfl
  | int h1 h2 => exact atom_prop (.int h1 h2) rfl
  | char hc => exact atom_prop (.char hc) rfl
  | nil => exact atom_prop .nil rfl
  | sym hs => exact atom_prop (.sym hs) rfl
  | @str w i cs bs hs hb =>
    have hfoot := hs.footList
    have hs' := hs
    obtain ⟨ho, hk, -, -, hlen, hcl⟩ := hs'
    have hkb : kindByte (h[i]!).kind = K_STRING := by
      rw [hk]; exact flagged_false_kindByte (by decide)
    have hlt : ∀ j < bs.length, j / 24 < cs.length := fun j hj => by rw [hlen]; omega
    have hmem : ∀ j < bs.length, cs[j / 24]! ∈ cs := fun j hj => by
      rw [getElem!_pos cs _ (hlt j hj)]; exact List.getElem_mem _
    have hkind : ∀ j < bs.length, (h[cs[j / 24]!]!).kind = byteChunk :=
      fun j hj => (hcl.below _ (hmem j hj)).2
    refine ⟨.obj i :: (List.range bs.length).map (fun j => Place.byte cs[j / 24]! (j % 24)),
      ?_, ?_, ?_⟩
    · rw [hfoot]; intro hnd
      have hcs : cs.Nodup := (List.nodup_cons.mp hnd).2
      refine List.nodup_cons.mpr ⟨by simp, ?_⟩
      refine List.Nodup.map_on ?_ List.nodup_range
      intro j hj j' hj' e
      simp only [Place.byte.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [List.mem_range] at hj hj'
      rw [getElem!_pos cs _ (hlt j hj), getElem!_pos cs _ (hlt j' hj')] at e1
      have := (hcs.getElem_inj_iff).mp e1
      omega
    · rw [hfoot]; intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨⟨i, rfl, List.mem_cons_self, ho.used (by rw [hkb]; decide),
          by rw [hkb]; decide⟩, trivial⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        rw [List.mem_range] at hj
        exact ⟨⟨_, rfl, List.mem_cons_of_mem _ (hmem j hj), hcl.used _ (hmem j hj),
          by rw [hkind j hj, byteChunk_kindByte]; decide⟩, hkind j hj⟩
    · intro hasc s
      rw [hfoot] at hasc
      refine ⟨.unspecified :: bs.map Val.char, by rw [ofDatum_str], by simp,
        fun φ T hm => ⟨?_, ?_⟩⟩
      · rw [ofDatum_str]
        refine ValRep.str (by simpa using hs) (by simpa using hm.at (m := 0) rfl) ?_
        intro j hj
        simp only [List.length_range'] at hj
        rw [getElem!_pos _ j (by simpa using hj), List.getElem_range', Nat.one_mul,
          show s.store.length + 1 + j = s.store.length + (j + 1) by omega]
        exact hm.at (by simp [hj])
      · refine PlacesVal.cons trivial ?_
        intro j p v hp hv
        have hj : j < bs.length := by
          by_contra hn; rw [List.getElem?_eq_none (by simp; omega)] at hp; cases hp
        simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.some.injEq] at hp
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
          Option.some.injEq] at hv
        subst hp; subst hv
        have hc : chunkByte h cs[j / 24]! (j % 24) = (bs[j]).toUInt64 := by
          rw [StrBytes.chunkFn hb j (by rw [hlen]; omega)]
          unfold padded
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have h128 := hasc _ (List.mem_cons_of_mem _ (hmem j hj)) (hkind j hj) (j % 24) (by omega)
        rw [hc] at h128
        refine ⟨bs[j], rfl, ?_, by omega, by rw [hkind j hj, byteChunk_kindByte], hc⟩
        rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64] at h128
        exact UInt8.lt_iff_toNat_lt.mpr h128
  | @pair w i n a d ho hkind _ _ iha ihd =>
    obtain ⟨Pa, na, ma, aa⟩ := iha
    obtain ⟨Pd, nd, md, ad⟩ := ihd
    have hi := ho.lt
    have hw := ho.1
    subst hw
    have hfoot := footList_pair_ref h hi a d
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hu : Used h t i := ho.used (by rw [hkb]; decide)
    have hfi : ∀ f : Fin 4, DataIn h t [i] (.field i f) ∧ PlaceKind h (.field i f) := fun f =>
      ⟨⟨i, rfl, List.mem_singleton_self _, hu, by rw [hkb]; decide⟩,
        ne_byteChunk (by rw [hkb]; decide), by rw [hkb]; decide⟩
    refine ⟨Pa ++ Pd ++ [.field i 0, .field i 1], ?_, ?_, ?_⟩
    · rw [hfoot]; intro hnd
      obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
      have hpad : (Pa ++ Pd).Nodup := List.nodup_append.mpr ⟨na (List.nodup_append.mp hnd').1,
        nd (List.nodup_append.mp hnd').2.1, fun p hp q hq e => by
          subst e; exact DataIn.disj (ma p hp).1 (md p hq).1 hnd'⟩
      refine List.nodup_append.mpr ⟨hpad, by simp, fun p hp q hq e => ?_⟩
      subst e
      have hq' : p.slot = some i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
      have hin : DataIn h t (footList h (h[i]!).a a ++ footList h (h[i]!).b d) p := by
        rcases List.mem_append.mp hp with hp | hp
        · exact (ma p hp).1.mono fun j hj => List.mem_append_left _ hj
        · exact (md p hp).1.mono fun j hj => List.mem_append_right _ hj
      obtain ⟨j, ej, hj, -, -⟩ := hin
      rw [hq'] at ej; cases ej
      exact hni hj
    · rw [hfoot]; intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact ⟨(ma p hp).1.mono fun j hj =>
            List.mem_cons_of_mem _ (List.mem_append_left _ hj), (ma p hp).2⟩
        · exact ⟨(md p hp).1.mono fun j hj =>
            List.mem_cons_of_mem _ (List.mem_append_right _ hj), (md p hp).2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨(hfi 0).1.mono fun j hj => by simp at hj; simp [hj], (hfi 0).2⟩
        · exact ⟨(hfi 1).1.mono fun j hj => by simp at hj; simp [hj], (hfi 1).2⟩
    · intro hasc s
      rw [hfoot] at hasc
      obtain ⟨Va, ea, la, ra⟩ := aa (hasc.mono fun j hj =>
        List.mem_cons_of_mem _ (List.mem_append_left _ hj)) s
      obtain ⟨Vd, ed, ld, rd⟩ := ad (hasc.mono fun j hj =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hj)) (s.ofDatum false a).2
      have hs1 : (s.ofDatum false a).2.store.length = s.store.length + Pa.length := by
        rw [ea, List.length_append, la]
      have hs2 : ((s.ofDatum false a).2.ofDatum false d).2.store.length =
          s.store.length + (Pa.length + Pd.length) := by
        rw [ed, List.length_append, ld, hs1]; omega
      refine ⟨Va ++ Vd ++ [(s.ofDatum false a).1, ((s.ofDatum false a).2.ofDatum false d).1],
        ?_, ?_, fun φ T hm => ?_⟩
      · rw [ofDatum_pair, cons_eq, ed, ea]; simp
      · simp [la, ld]
      have hma : MapsFrom φ s.store.length Pa := hm.left.left
      have hmd : MapsFrom φ (s.ofDatum false a).2.store.length Pd := by
        rw [hs1]; exact hm.left.right
      have hm2 : MapsFrom φ (s.store.length + (Pa ++ Pd).length) [.field i 0, .field i 1] :=
        hm.right
      rw [List.length_append] at hm2
      obtain ⟨hva, hpa⟩ := ra φ T hma
      obtain ⟨hvd, hpd⟩ := rd φ T hmd
      refine ⟨?_, PlacesVal.append (PlacesVal.append hpa hpd la.symm)
        (PlacesVal.cons hva (PlacesVal.cons hvd PlacesVal.nil)) (by simp [la, ld])⟩
      rw [ofDatum_pair, cons_eq, hs2]
      exact ValRep.pair ho (by rw [hkind]; rfl) (hm2.at (m := 0) rfl) (hm2.at (m := 1) rfl)
  | @vec w i cs es hs _ ih =>
    have hfoot := hs.footList
    have hs' := hs
    obtain ⟨ho, hk, -, -, hlen, hcl⟩ := hs'
    have hkb : kindByte (h[i]!).kind = K_VECTOR := by
      rw [hk]; exact flagged_false_kindByte (by decide)
    have hlt : ∀ j < es.length, (0 + j) / 3 < cs.length := fun j hj => by rw [hlen]; omega
    obtain ⟨Pe, ne, me, ae⟩ := elems_prop hcl es 0 hlt (fun j hj => by simpa using ih j hj)
    refine ⟨.obj i :: Pe, ?_, ?_, ?_⟩
    · rw [hfoot]; intro hnd
      obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ne hnd'⟩
      rcases (me _ hm).1 with hd | ⟨j, hj, e⟩
      · obtain ⟨j, ej, hj, -, -⟩ := hd
        cases ej
        exact hni (List.mem_append_right _ hj)
      · cases e
    · rw [hfoot]; intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨⟨i, rfl, List.mem_cons_self, ho.used (by rw [hkb]; decide),
          by rw [hkb]; decide⟩, trivial⟩
      · refine ⟨?_, (me p hp).2⟩
        rcases (me p hp).1 with hd | ⟨j, hj, rfl⟩
        · exact hd.mono fun j hj => List.mem_cons_of_mem _ (List.mem_append_right _ hj)
        · exact (chunkPlace_dataIn hcl (hlt j hj)).mono fun j hj =>
            List.mem_cons_of_mem _ (List.mem_append_left _ hj)
    · intro hasc s
      rw [hfoot] at hasc
      obtain ⟨Ve, ee, le, lene, re⟩ := ae (hasc.mono fun j hj =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hj)) (s.alloc .unspecified).2
      refine ⟨.unspecified :: Ve, ?_, by simp [le], fun φ T hm => ?_⟩
      · rw [ofDatum_vec, ee, alloc_eq]; simp
      have hme : MapsFrom φ (s.alloc .unspecified).2.store.length Pe := by
        rw [alloc_eq]; simpa using MapsFrom.right (A := [Place.obj i]) hm
      obtain ⟨hls, hpe⟩ := re φ T hme
      refine ⟨?_, PlacesVal.cons trivial hpe⟩
      rw [ofDatum_vec]
      refine ValRep.vec (by rw [lene]; exact hs) (by simpa using hm.at (m := 0) rfl) ?_
      intro j hj
      rw [lene] at hj
      have := hls j hj
      rw [Nat.zero_add] at this
      exact this

/-! ## Bytes of strings below 128 -/

theorem asciiStrings_list : ∀ (es : List Datum), AsciiStrings (Datum.list es) →
    ∀ j < es.length, AsciiStrings es[j]!
  | [], _, j, hj => absurd hj (by simp)
  | e :: es, ha, j, hj => by
    have ha' : AsciiStrings e ∧ AsciiStrings (Datum.list es) := ha
    cases j with
    | zero => simpa using ha'.1
    | succ j => simpa using asciiStrings_list es ha'.2 j (by simp at hj; omega)

/-- The chunks of the strings of a datum whose strings are ASCII hold bytes below 128, with zeros
after each string's bytes. -/
theorem DatumRep.ascFoot {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (ha : AsciiStrings d) : AscFoot h (footList h w d) := by
  induction hd with
  | bool _ => intro c hc; simp [footList] at hc
  | int _ _ => intro c hc; simp [footList] at hc
  | char _ => intro c hc; simp [footList] at hc
  | nil => intro c hc; simp [footList] at hc
  | sym _ => intro c hc; simp [footList] at hc
  | @str w i cs bs hs hb =>
    rw [hs.footList]
    obtain ⟨-, hk, -, -, hlen, -⟩ := hs
    have ha' : ∀ b ∈ bs, b < 128 := ha
    intro c hc hck k hk24
    rcases List.mem_cons.mp hc with rfl | hc
    · exfalso
      have := congrArg kindByte (hk.symm.trans hck)
      rw [byteChunk_kindByte, flagged_false_kindByte (by decide)] at this
      exact absurd this (by decide)
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
      have e := StrBytes.chunkFn hb (24 * q + k) (by omega)
      rw [show (24 * q + k) / 24 = q by omega, show (24 * q + k) % 24 = k by omega,
        getElem!_pos cs q hq] at e
      rw [e]; unfold padded
      by_cases hb' : 24 * q + k < bs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
        have := ha' _ (List.getElem_mem hb')
        rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
        exact UInt8.lt_iff_toNat_lt.mp this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  | @pair w i n a d ho hkind _ _ iha ihd =>
    have ha' : AsciiStrings a ∧ AsciiStrings d := ha
    have hi := ho.lt
    have hw := ho.1
    subst hw
    rw [footList_pair_ref h hi]
    intro c hc hck
    rcases List.mem_cons.mp hc with rfl | hc
    · exfalso
      have := congrArg kindByte (hkind.symm.trans hck)
      rw [byteChunk_kindByte, kindByte_mkKind (by decide) (by decide)] at this
      exact absurd this (by decide)
    rcases List.mem_append.mp hc with hc | hc
    · exact iha ha'.1 c hc hck
    · exact ihd ha'.2 c hc hck
  | @vec w i cs es hs _ ih =>
    have ha' : AsciiStrings (Datum.list es) := ha
    rw [hs.footList]
    obtain ⟨-, hk, -, -, hlen, hcl⟩ := hs
    intro c hc hck
    rcases List.mem_cons.mp hc with rfl | hc
    · exfalso
      have := congrArg kindByte (hk.symm.trans hck)
      rw [byteChunk_kindByte, flagged_false_kindByte (by decide)] at this
      exact absurd this (by decide)
    rcases List.mem_append.mp hc with hc | hc
    · exfalso
      have hk' : (h[c]!).kind = mkKind K_CHUNK CH_VALUES 0 := (hcl.below _ hc).2
      exact valuesChunk_ne (hk'.symm.trans hck)
    · obtain ⟨q, hq, hm⟩ := mem_elemFoot es 0 hc
      rw [Nat.zero_add] at hm
      have := ih q hq (asciiStrings_list es ha' q hq)
      rw [getElem!_pos es q hq] at this
      exact this c hm hck

end Start

end Demos.Scheme.Refinement
