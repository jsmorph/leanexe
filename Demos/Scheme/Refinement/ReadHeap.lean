module

public import Demos.Scheme.Refinement.ReadRef
public import Demos.Scheme.Refinement.StrSymbols

@[expose] public section

/-! The arena of the machine's reader, for part R4.  The reader's free list is empty, so every
allocation takes slot `top` (`alloc_eq`), and a failed allocation leaves the outcome *out of space*,
after which the rest of the step writes through stale words (`Spent`).

The reader writes only pairs and frames after their allocation: the last pair of a list under
construction, the last cell of the program's data, and the fields of the frame on top.  Every
relation of the reader's data therefore survives a step whose arena keeps the slots in use that are
no pairs and no frames (`KeepsOther`) and the slots of the relation's own representation, which
`footList` lists for a datum.  `PL` is a list under construction, `FrRep` the stack of frames, and
`PRep` the program's data, each with the list of its slots; `Glob` collects the invariants of the
whole arena that `ReadOk` states.  One of them is that every slot in use is fixed (`SlotFixed`):
the reader allocates no cell and no kind with the flag `MUTABLE`, and each word that it writes
into a traced field refers to no slot or to a slot in use.  `fixed_tr` carries the property over a
step whose new and changed slots are fixed after it. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## Registers -/

theorem regs_iff {m M : Machine} : ReadRegs m M ↔
    (M.out = m.out ∧ M.cap = m.cap ∧ M.outLen = m.outLen ∧ M.outCap = m.outCap ∧ M.x = m.x ∧
      M.env = m.env ∧ M.args = m.args ∧ M.nargs = m.nargs ∧ M.runMode = m.runMode ∧
      M.host = m.host ∧ M.req = m.req ∧ M.reqPort = m.reqPort ∧ M.reqStart = m.reqStart ∧
      M.reqLen = m.reqLen ∧ M.reqMode = m.reqMode ∧ M.outMark = m.outMark ∧
      M.inBase = m.inBase ∧ M.flags = m.flags ∧ M.free = m.free ∧ M.nfree = m.nfree) := by
  cases m; cases M
  simp only [ReadRegs, Machine.mk.injEq]
  constructor
  · intro h; simp only [h, and_self]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, and_self]

theorem regs_refl (m : Machine) : ReadRegs m m := rfl

theorem regs_trans {m M M' : Machine} (h1 : ReadRegs m M) (h2 : ReadRegs M M') :
    ReadRegs m M' := by
  rw [regs_iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    b20.trans a20⟩

theorem regs_cap {m M : Machine} (h : ReadRegs m M) : M.cap = m.cap :=
  (regs_iff.mp h).2.1

theorem regs_flags {m M : Machine} (h : ReadRegs m M) : M.flags = m.flags :=
  (regs_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem regs_free {m M : Machine} (h : ReadRegs m M) : M.free = m.free :=
  (regs_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem regs_nfree {m M : Machine} (h : ReadRegs m M) : M.nfree = m.nfree :=
  (regs_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## Allocation from `top` -/

theorem room_eq {m : Machine} (hm : Inv m) (hf : m.free = NONE) :
    room m = m.cap.toNat - m.top.toNat := by
  unfold room; rw [hm.nfree_zero hf]; omega

/-- An allocation with the free list empty and a slot left takes slot `top`. -/
theorem alloc_eq {m : Machine} (hm : Inv m) (hf : m.free = NONE) (h : m.top < m.cap)
    (kind a b c d : UInt64) :
    allocSlot m kind a b c d =
      { m with heap := m.heap.set! m.top.toNat ⟨kind, a, b, c, d⟩, val := ref m.top.toNat,
               top := m.top + 1 } := by
  unfold allocSlot
  rw [ite_eq_right (by rw [hf]; decide), ite_eq_left h, mkRef_eq_ref (by have := hm.top_lt; omega)]

theorem alloc_top {m : Machine} (hm : Inv m) (h : m.top < m.cap) :
    (m.top + 1).toNat = m.top.toNat + 1 := top_succ_toNat hm h

/-- The machine after a failed allocation. -/
theorem alloc_fail {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (hl : m.status = 0) (kind a b c d : UInt64) :
    allocSlot m kind a b c d = { m with status := S_SPACE, detail := 0, mode := DONE } := by
  unfold allocSlot
  rw [ite_eq_right (by rw [hf]; decide), ite_eq_right h, fail_of_zero hl]

theorem lt_cap_iff {m : Machine} (hm : Inv m) (hf : m.free = NONE) :
    m.top < m.cap ↔ 0 < room m := by
  rw [room_eq hm hf, UInt64.lt_iff_toNat_lt]; omega

/-! ## The state after a failed allocation -/

/-- The machine after a failed allocation of the step from `m0`: the shape, the registers of the
reader, the outcome *out of space*, and no slot left, so that every later allocation fails and
every write keeps the shape. -/
structure Spent (m0 M : Machine) : Prop where
  inv : Inv M
  regs : ReadRegs m0 M
  status : M.status = S_SPACE
  full : ¬ M.top < M.cap
  free : M.free = NONE

namespace Spent

variable {m0 M : Machine}

theorem of_alloc {m : Machine} (hm : Inv m) (hr : ReadRegs m0 m) (hf : m.free = NONE)
    (h : ¬ m.top < m.cap) (hl : m.status = 0) (kind a b c d : UInt64) :
    Spent m0 (allocSlot m kind a b c d) := by
  rw [alloc_fail hf h hl]
  exact ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl, rfl, h, hf⟩

theorem alloc (hs : Spent m0 M) (kind a b c d : UInt64) : Spent m0 (allocSlot M kind a b c d) := by
  unfold allocSlot
  rw [ite_eq_right (by rw [hs.free]; decide), ite_eq_right hs.full,
    fail_of_status (by rw [hs.status]; decide)]
  exact hs

theorem fail (hs : Spent m0 M) (st d : UInt64) : Spent m0 (Machine.fail M st d) := by
  rw [fail_of_status (by rw [hs.status]; decide)]; exact hs

theorem write (hs : Spent m0 M) (i : Nat) (s : Slot) (hk : s.kind = (M.heap[i]!).kind) :
    Spent m0 { M with heap := M.heap.set! i s } := by
  have hfs : freeSlots M = [] := hs.inv.freeSlots_nil hs.free
  have hni : i ∉ freeSlots M := by rw [hfs]; exact List.not_mem_nil
  refine ⟨inv_set hs.inv hni fun _ => ?_, regs_trans hs.regs rfl, hs.status, hs.full, hs.free⟩
  rw [hk]
  by_cases hi : i < M.top.toNat
  · exact hs.inv.unmarked i hi
  · have : M.heap.size ≤ i := by
      have := hs.inv.size; have := hs.inv.top_le
      have hc : ¬ M.top.toNat < M.cap.toNat := hs.full
      omega
    rw [getElem!_neg M.heap i (by omega)]; rfl

theorem setA (hs : Spent m0 M) (v w : UInt64) : Spent m0 (Machine.setA M v w) :=
  hs.write _ _ rfl

theorem setB (hs : Spent m0 M) (v w : UInt64) : Spent m0 (Machine.setB M v w) :=
  hs.write _ _ rfl

theorem setC (hs : Spent m0 M) (v w : UInt64) : Spent m0 (Machine.setC M v w) :=
  hs.write _ _ rfl

theorem setD (hs : Spent m0 M) (v w : UInt64) : Spent m0 (Machine.setD M v w) :=
  hs.write _ _ rfl

/-- A change of the registers that the reader writes, but the outcome and the mode. -/
theorem upd (hs : Spent m0 M) (val k forms aux syms pos : UInt64) :
    Spent m0 { M with val := val, k := k, forms := forms, aux := aux, syms := syms, pos := pos } :=
  ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hs.regs rfl, hs.status, hs.full, hs.free⟩

theorem pushFrame (hs : Spent m0 M) (sub b c d : UInt64) :
    Spent m0 (Machine.pushFrame M sub b c d) := by
  unfold Machine.pushFrame
  have := hs.alloc (mkKind K_FRAME sub 0) M.k b c d
  exact this.upd _ _ _ _ _ _

theorem pushFrameN (hs : Spent m0 M) (sub n b c d : UInt64) :
    Spent m0 (Machine.pushFrameN M sub n b c d) := by
  unfold Machine.pushFrameN
  have := hs.alloc (mkKind K_FRAME sub n) M.k b c d
  exact this.upd _ _ _ _ _ _

theorem ite {c : Prop} [Decidable c] {M1 M2 : Machine} (h1 : c → Spent m0 M1)
    (h2 : ¬ c → Spent m0 M2) : Spent m0 (if c then M1 else M2) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc]; exact h2 hc

end Spent

/-! ## Transfers of the reader's relations -/

/-- `h'` keeps every slot in use below `t` that is no pair and no frame. -/
def KeepsOther (h : Array Slot) (t : Nat) (h' : Array Slot) : Prop :=
  ∀ i, Used h t i → kindByte (h[i]!).kind ≠ K_PAIR → kindByte (h[i]!).kind ≠ K_FRAME →
    h'[i]! = h[i]!

theorem KeepsOther.refl (h : Array Slot) (t : Nat) : KeepsOther h t h := fun _ _ _ _ => rfl

theorem KeepsOther.trans {h h' h'' : Array Slot} {t t' : Nat} (h1 : KeepsOther h t h')
    (h2 : KeepsOther h' t' h'') (ht : t ≤ t') : KeepsOther h t h'' := by
  intro i hu hp hf
  have e := h1 i hu hp hf
  have hu' : Used h' t' i := ⟨hu.1, by have := hu.2.1; omega, by rw [e]; exact hu.2.2⟩
  rw [h2 i hu' (by rw [e]; exact hp) (by rw [e]; exact hf), e]

/-- A slot in use of a kind other than a pair or a frame stays. -/
theorem KeepsOther.of_kind {h h' : Array Slot} {t : Nat} (hk : KeepsOther h t h') {i : Nat}
    (h1 : 1 ≤ i) (h2 : i < t) {K : UInt64} (hkb : kindByte (h[i]!).kind = K) (h0 : K ≠ 0)
    (hp : K ≠ K_PAIR) (hf : K ≠ K_FRAME) : h'[i]! = h[i]! :=
  hk i ⟨h1, h2, by rw [hkb]; exact h0⟩ (by rw [hkb]; exact hp) (by rw [hkb]; exact hf)

theorem chunkList_tr {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop}
    (hk : KeepsOther h t h') (ht : t ≤ t') :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs →
      ChunkList h' t' ok c cs ∧ ∀ i ∈ cs, h'[i]! = h[i]!
  | _, [], _ => ⟨trivial, fun _ hi => absurd hi List.not_mem_nil⟩
  | _, i :: cs, ⟨ho, hkb, hok, hrest⟩ => by
    have e : h'[i]! = h[i]! := hk.of_kind (K := K_CHUNK) ho.2.1 ho.2.2.1 hkb (by decide) (by decide)
      (by decide)
    obtain ⟨h1, h2⟩ := chunkList_tr hk ht hrest
    refine ⟨⟨ho.mono ht, by rw [e]; exact hkb, by rw [e]; exact hok, by rw [e]; exact h1⟩, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact e
    · exact h2 j hj

theorem payload_congr {h h' : Array Slot} {cs : List Nat} (he : ∀ i ∈ cs, h'[i]! = h[i]!)
    {j : Nat} (hj : j < 3 * cs.length) : payload h' cs j = payload h cs j := by
  unfold payload
  rw [he _ (by rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _)]

theorem strBytes_tr {h h' : Array Slot} {cs : List Nat} {bs : List UInt8} (hb : StrBytes h cs bs)
    (he : ∀ i ∈ cs, h'[i]! = h[i]!) : StrBytes h' cs bs := fun j hj => by
  rw [payload_congr he hj]; exact hb j hj

theorem strShape_tr {h h' : Array Slot} {t t' : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hk : KeepsOther h t h') (ht : t ≤ t') (hs : StrShape h t mu w i n cs) :
    StrShape h' t' mu w i n cs ∧ h'[i]! = h[i]! ∧ ∀ j ∈ cs, h'[j]! = h[j]! := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have e : h'[i]! = h[i]! := hk.of_kind (K := K_STRING) ho.2.1 ho.2.2.1
    (by rw [hkind]; exact kindByte_flagged _ _ (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨hcl', hcs⟩ := chunkList_tr hk ht hcl
  exact ⟨⟨ho.mono ht, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩,
    e, fun j hj => hcs j hj⟩

theorem vecShape_tr {h h' : Array Slot} {t t' : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hk : KeepsOther h t h') (ht : t ≤ t') (hs : VecShape h t mu w i n cs) :
    VecShape h' t' mu w i n cs ∧ h'[i]! = h[i]! ∧ ∀ j ∈ cs, h'[j]! = h[j]! := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have e : h'[i]! = h[i]! := hk.of_kind (K := K_VECTOR) ho.2.1 ho.2.2.1
    (by rw [hkind]; exact kindByte_flagged _ _ (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨hcl', hcs⟩ := chunkList_tr hk ht hcl
  exact ⟨⟨ho.mono ht, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩,
    e, fun j hj => hcs j hj⟩

theorem symAt_tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {w : UInt64} {i : Nat} {s : Sym} (hs : SymAt h t w i s) : SymAt h' t' w i s := by
  obtain ⟨ho, hkind, j, cs, hstr, hb⟩ := hs
  have e : h'[i]! = h[i]! := hk.of_kind (K := K_SYMBOL) ho.2.1 ho.2.2.1 hkind.kindByte (by decide)
    (by decide) (by decide)
  obtain ⟨hstr', -, hcs⟩ := strShape_tr hk ht hstr
  exact ⟨ho.mono ht, by rw [e]; exact hkind, j, cs, by rw [e]; exact hstr', strBytes_tr hb hcs⟩

theorem symObj_tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {w : UInt64} {s : Sym} (hs : SymObj h t w s) : SymObj h' t' w s :=
  let ⟨i, hi⟩ := hs
  ⟨i, symAt_tr hk ht hi⟩

/-- The first `cs.length` slots of a chain of chunks are its chunks. -/
theorem chunkList_chainSlots {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → chainSlots h Slot.a cs.length c = cs
  | _, [], _ => rfl
  | _, i :: cs, ⟨ho, _, _, hrest⟩ => by
    rw [List.length_cons, Demos.Scheme.Refinement.chainSlots, ho.1,
      ite_eq_right (ref_ne_none ho.2.1 ho.lt), refIdx_ref ho.lt, chunkList_chainSlots hrest]

theorem listLen_list : ∀ es : List Datum, listLen (Datum.list es) = es.length
  | [] => rfl
  | _ :: es => by
    show listLen (Datum.list es) + 1 = es.length + 1
    rw [listLen_list es]

theorem refIdx_ref' {i : Nat} (hi : i < 2 ^ 61) : Refinement.refIdx (ref i) = i := refIdx_ref hi

/-- The slots of a vector's elements from element `k`. -/
theorem elemFoot_cons (h : Array Slot) (cs : List Nat) (k : Nat) (e : Datum) (es : List Datum) :
    elemFoot h cs k (Datum.list (e :: es)) =
      footList h (payload h cs k) e ++ elemFoot h cs (k + 1) (Datum.list es) := by
  rfl

theorem elemFoot_nil (h : Array Slot) (cs : List Nat) (k : Nat) :
    elemFoot h cs k (Datum.list []) = [] := by
  rfl

theorem footList_str (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (bs : List UInt8) :
    footList h (ref i) (.str bs) =
      i :: chainSlots h Slot.a ((bs.length + 23) / 24) (h[i]!).b := by
  rw [footList, refIdx_ref' hi]

theorem footList_vec (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (es : List Datum) :
    footList h (ref i) (.vec (Datum.list es)) =
      i :: (chainSlots h Slot.a ((es.length + 2) / 3) (h[i]!).b ++
        elemFoot h (chainSlots h Slot.a ((es.length + 2) / 3) (h[i]!).b) 0 (Datum.list es)) := by
  rw [footList, refIdx_ref' hi, listLen_list]

theorem footList_pair (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (a d : Datum) :
    footList h (ref i) (.pair a d) = i :: (footList h (h[i]!).a a ++ footList h (h[i]!).b d) := by
  rw [footList, refIdx_ref' hi]

theorem footList_atom (h : Array Slot) (w : UInt64) {d : Datum}
    (hd : d.compound = false) : footList h w d = [] := by
  cases d <;> first | rfl | cases hd

theorem footList_sym (h : Array Slot) (w : UInt64) (s : Sym) : footList h w (.sym s) = [] := rfl

theorem footList_nil (h : Array Slot) (w : UInt64) : footList h w .nil = [] := rfl

/-- The elements' slots of a vector whose chunks stay, read in another arena. -/
theorem elemFoot_tr {h h' : Array Slot} {cs : List Nat} (hcs : ∀ i ∈ cs, h'[i]! = h[i]!) :
    ∀ (es : List Datum) (k : Nat), k + es.length ≤ 3 * cs.length →
      (∀ j < es.length, footList h' (payload h cs (k + j)) es[j]! =
        footList h (payload h cs (k + j)) es[j]!) →
      elemFoot h' cs k (Datum.list es) = elemFoot h cs k (Datum.list es)
  | [], k, _, _ => by rw [elemFoot_nil, elemFoot_nil]
  | e :: es, k, hk, hf => by
    rw [elemFoot_cons, elemFoot_cons, payload_congr hcs (by simp at hk; omega)]
    have h0 := hf 0 (by simp)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at h0
    rw [h0, elemFoot_tr hcs es (k + 1) (by simp at hk; omega) fun j hj => by
      have := hf (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this]

/-- The slots of an element of a vector lie among the vector's elements' slots. -/
theorem elemFoot_mem {h : Array Slot} {cs : List Nat} :
    ∀ (es : List Datum) (k j : Nat), j < es.length →
      footList h (payload h cs (k + j)) es[j]! ⊆ elemFoot h cs k (Datum.list es)
  | [], _, _, hj => absurd hj (by simp)
  | e :: es, k, 0, _ => by
    rw [elemFoot_cons]
    simp only [Nat.add_zero, List.getElem!_cons_zero]
    exact List.subset_append_left _ _
  | e :: es, k, j + 1, hj => by
    rw [elemFoot_cons]
    have := elemFoot_mem (h := h) (cs := cs) es (k + 1) j (by simp at hj; omega)
    simp only [List.getElem!_cons_succ]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact List.subset_append_of_subset_right _ this

/-- A datum's representation and its slots survive an arena that keeps its slots and every slot
in use that is no pair and no frame. -/
theorem datumRep_tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {w : UInt64} {d : Datum} (hd : DatumRep h t w d) :
    (∀ i ∈ footList h w d, h'[i]! = h[i]!) → DatumRep h' t' w d ∧ footList h' w d = footList h w d := by
  induction hd with
  | bool b => exact fun _ => ⟨.bool b, rfl⟩
  | int h1 h2 => exact fun _ => ⟨.int h1 h2, rfl⟩
  | char hc => exact fun _ => ⟨.char hc, rfl⟩
  | nil => exact fun _ => ⟨.nil, rfl⟩
  | sym hs => exact fun _ => ⟨.sym (symObj_tr hk ht hs), rfl⟩
  | @str w i cs bs hs hb =>
    intro hf
    have hcl := hs.2.2.2.2.2
    have hlen := hs.2.2.2.2.1
    have hw := hs.1.1
    subst hw
    have hfl : footList h (ref i) (.str bs) = i :: cs := by
      rw [footList_str h hs.1.lt, ← hlen, chunkList_chainSlots hcl]
    rw [hfl] at hf
    obtain ⟨hs', -, -⟩ := strShape_tr hk ht hs
    have hcs : ∀ j ∈ cs, h'[j]! = h[j]! := fun j hj => hf j (List.mem_cons_of_mem _ hj)
    refine ⟨.str hs' (strBytes_tr hb hcs), ?_⟩
    rw [hfl, footList_str h' hs.1.lt, ← hlen, chunkList_chainSlots hs'.2.2.2.2.2]
  | @pair w i n a d ho hkind _ _ iha ihd =>
    intro hf
    have hw := ho.1
    subst hw
    rw [footList_pair h ho.lt] at hf
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    obtain ⟨ha, ea⟩ := iha fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    obtain ⟨hd, ed⟩ := ihd fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    refine ⟨.pair (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact ha)
      (by rw [e]; exact hd), ?_⟩
    rw [footList_pair h' ho.lt, footList_pair h ho.lt, e, ea, ed]
  | @vec w i cs es hs _ ih =>
    intro hf
    have hcl := hs.2.2.2.2.2
    have hlen := hs.2.2.2.2.1
    have hw := hs.1.1
    subst hw
    have hfl : footList h (ref i) (.vec (Datum.list es)) =
        i :: (cs ++ elemFoot h cs 0 (Datum.list es)) := by
      rw [footList_vec h hs.1.lt, ← hlen, chunkList_chainSlots hcl]
    rw [hfl] at hf
    obtain ⟨hs', -, -⟩ := vecShape_tr hk ht hs
    have hcs : ∀ j ∈ cs, h'[j]! = h[j]! :=
      fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hel : ∀ j < es.length, DatumRep h' t' (payload h cs j) es[j]! ∧
        footList h' (payload h cs j) es[j]! = footList h (payload h cs j) es[j]! := by
      intro j hj
      refine ih j hj fun x hx => hf x (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
      have := elemFoot_mem (h := h) (cs := cs) es 0 j hj
      rw [Nat.zero_add] at this
      exact this hx
    have hpl : ∀ j < es.length, payload h' cs j = payload h cs j :=
      fun j hj => payload_congr hcs (by rw [hlen]; omega)
    refine ⟨.vec hs' fun j hj => by rw [hpl j hj]; exact (hel j hj).1, ?_⟩
    rw [hfl, footList_vec h' hs.1.lt, ← hlen, chunkList_chainSlots hs'.2.2.2.2.2,
      elemFoot_tr hcs es 0 (by rw [hlen]; omega) fun j hj => by
        rw [Nat.zero_add]
        exact (hel j hj).2]

/-- The slots of a datum's representation lie from 1 below `t`. -/
theorem datumRep_foot_lt {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : ∀ i ∈ footList h w d, 1 ≤ i ∧ i < t := by
  induction hd with
  | bool | int | char | nil | sym => intro i hi; simp [footList] at hi
  | @str w i cs bs hs hb =>
    intro j hj
    have hw := hs.1.1
    subst hw
    rw [footList_str h hs.1.lt, ← hs.2.2.2.2.1, chunkList_chainSlots hs.2.2.2.2.2] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨hs.1.2.1, hs.1.2.2.1⟩
    · obtain ⟨ho, _⟩ := ChunkList.below hs.2.2.2.2.2 j hj
      have := ChunkList.used hs.2.2.2.2.2 j hj
      exact ⟨this.1, ho⟩
  | @pair w i n a d ho _ _ _ iha ihd =>
    intro j hj
    have hw := ho.1
    subst hw
    rw [footList_pair h ho.lt] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨ho.2.1, ho.2.2.1⟩
    · rcases List.mem_append.mp hj with hj | hj
      · exact iha j hj
      · exact ihd j hj
  | @vec w i cs es hs _ ih =>
    intro j hj
    have hw := hs.1.1
    subst hw
    rw [footList_vec h hs.1.lt, ← hs.2.2.2.2.1, chunkList_chainSlots hs.2.2.2.2.2] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨hs.1.2.1, hs.1.2.2.1⟩
    rcases List.mem_append.mp hj with hj | hj
    · have := ChunkList.used hs.2.2.2.2.2 j hj
      exact ⟨this.1, this.2.1⟩
    · suffices ∀ (es' : List Datum) (k : Nat), (∀ x < es'.length, ∀ y ∈ footList h
          (payload h cs (k + x)) es'[x]!, 1 ≤ y ∧ y < t) → ∀ y ∈ elemFoot h cs k (Datum.list es'),
          1 ≤ y ∧ y < t from this es 0 (fun x hx y hy => ih x hx y (by simpa using hy)) j hj
      intro es' k hes y hy
      induction es' generalizing k with
      | nil => rw [elemFoot_nil] at hy; exact absurd hy List.not_mem_nil
      | cons e es' ihl =>
        rw [elemFoot_cons] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hes 0 (by simp) y (by simpa using hy)
        · exact ihl (k + 1) (fun x hx y hy => hes (x + 1) (by simp; omega) y (by
            simpa [Nat.add_assoc, Nat.add_comm 1 x] using hy)) hy

/-! ## Lists under construction, frames, and the program's data -/

/-- A list under construction: pairs from `w` through field `b` to the last pair `last`, whose cars
represent the data `ds` and whose last cdr `tw` represents the datum `td`, with `F` the slots of the
pairs and of the representations of the cars and of the tail, in the order of `footList`. -/
inductive PL (h : Array Slot) (t : Nat) :
    UInt64 → UInt64 → List Datum → UInt64 → Datum → List Nat → Prop
  | one {w : UInt64} {i : Nat} {n : UInt64} {d : Datum} {tw : UInt64} {td : Datum} :
      Obj t w i → (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h t (h[i]!).a d → (h[i]!).b = tw →
      DatumRep h t tw td → PL h t w w [d] tw td (i :: (footList h (h[i]!).a d ++ footList h tw td))
  | cons {w : UInt64} {i : Nat} {n : UInt64} {d : Datum} {ds : List Datum} {last tw : UInt64}
      {td : Datum} {F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h t (h[i]!).a d →
      PL h t (h[i]!).b last ds tw td F →
      PL h t w last (d :: ds) tw td (i :: (footList h (h[i]!).a d ++ F))

/-- A list under construction represents the list of its data and tail, and its slots are the
datum's. -/
theorem PL.datum {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {tw : UInt64}
    {td : Datum} {F : List Nat} (hp : PL h t w last ds tw td F) :
    DatumRep h t w (Datum.ofList ds td) ∧ footList h w (Datum.ofList ds td) = F := by
  induction hp with
  | @one w i n d tw td ho hk ha hb ht =>
    subst hb
    refine ⟨.pair ho hk ha ht, ?_⟩
    rw [show Datum.ofList [d] td = .pair d td from rfl, ho.1, footList_pair h ho.lt]
  | @cons w i n d ds last tw td F ho hk ha _ ih =>
    refine ⟨.pair ho hk ha ih.1, ?_⟩
    rw [show Datum.ofList (d :: ds) td = .pair d (Datum.ofList ds td) from rfl, ho.1,
      footList_pair h ho.lt, ih.2]

theorem PL.foot_lt {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {tw : UInt64}
    {td : Datum} {F : List Nat} (hp : PL h t w last ds tw td F) : ∀ i ∈ F, 1 ≤ i ∧ i < t := by
  have := hp.datum
  rw [← this.2]
  exact datumRep_foot_lt this.1

theorem PL.ne_nil {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {tw : UInt64}
    {td : Datum} {F : List Nat} (hp : PL h t w last ds tw td F) : ds ≠ [] := by
  cases hp <;> simp

theorem PL.tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {w last : UInt64} {ds : List Datum} {tw : UInt64} {td : Datum} {F : List Nat}
    (hp : PL h t w last ds tw td F) (hf : ∀ i ∈ F, h'[i]! = h[i]!) : PL h' t' w last ds tw td F := by
  induction hp with
  | @one w i n d tw td ho hkind ha hb htd =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    obtain ⟨ht', et⟩ := datumRep_tr hk ht htd fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    have := PL.one (h := h') (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact ha')
      (by rw [e]; exact hb) ht'
    rwa [e, ea, et] at this
  | @cons w i n d ds last tw td F ho hkind ha _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hr := ih fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    have := PL.cons (h := h') (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact ha')
      (by rw [e]; exact hr)
    rwa [e, ea] at this

/-- The last pair of a list under construction. -/
theorem PL.last {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {tw : UInt64}
    {td : Datum} {F : List Nat} (hp : PL h t w last ds tw td F) :
    ∃ k n, Obj t last k ∧ (h[k]!).kind = mkKind K_PAIR 0 n ∧ (h[k]!).b = tw ∧ k ∈ F := by
  induction hp with
  | @one w i n d tw td ho hkind ha hb htd => exact ⟨i, n, ho, hkind, hb, List.mem_cons_self ..⟩
  | cons _ _ _ _ ih =>
    obtain ⟨k, n, ho, hkind, hb, hm⟩ := ih
    exact ⟨k, n, ho, hkind, hb, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩

theorem not_mem_of_nodup {i : Nat} {A B : List Nat} (hnd : (i :: (A ++ B)).Nodup) {j : Nat}
    (hj : j ∈ A ++ B) : j ≠ i := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hj)

theorem disj_of_nodup {A B : List Nat} (hnd : (A ++ B).Nodup) {j : Nat} (h1 : j ∈ A) (h2 : j ∈ B) :
    False := by
  rw [List.nodup_append] at hnd
  exact hnd.2.2 j h1 j h2 rfl

/-- A pair appended to a list under construction whose last cdr is `()`: the old last pair `k`
refers to the new pair at the slot `r`, which holds the datum `dd` at `wd` and ends in `()`. -/
theorem PL.snoc {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {k r : Nat} {wd : UInt64} {dd : Datum} {l x y : UInt64}
    (hr1 : 1 ≤ r) (hr2 : r < t') (hr3 : r < 2 ^ 24)
    (hhr : h'[r]! = ⟨mkKind K_PAIR 0 l, wd, NILV, x, y⟩) (hwd : DatumRep h' t' wd dd)
    (hk' : h'[k]! = ⟨(h[k]!).kind, (h[k]!).a, ref r, (h[k]!).c, (h[k]!).d⟩) :
    ∀ {w last : UInt64} {ds : List Datum} {F : List Nat}, PL h t w last ds NILV .nil F →
      Obj t last k → F.Nodup → (∀ i ∈ F, i ≠ k → h'[i]! = h[i]!) →
      PL h' t' w (ref r) (ds ++ [dd]) NILV .nil (F ++ r :: (footList h' wd dd ++ [])) := by
  intro w last ds F hp
  generalize htw : NILV = tw at hp
  generalize htd : Datum.nil = td at hp
  induction hp with
  | @one w i n d tw td ho hkind ha hb htd' =>
    intro hlast hnd hf
    subst htw htd
    have hik : i = k := obj_unique ho hlast
    subst hik
    have hfa : ∀ j ∈ footList h (h[i]!).a d, h'[j]! = h[j]! := fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
        (not_mem_of_nodup hnd (List.mem_append_left _ hj))
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha hfa
    have hrp : PL h' t' (ref r) (ref r) [dd] NILV .nil (r :: (footList h' wd dd ++ [])) := by
      have := PL.one (h := h') (t := t') (w := ref r) (i := r) (n := l) (d := dd) (tw := NILV)
        (td := .nil) ⟨rfl, by omega, hr2, hr3⟩ (by rw [hhr]) (by rw [hhr]; exact hwd) (by rw [hhr])
        .nil
      rwa [hhr] at this
    have := PL.cons (h := h') (ho.mono ht) (by rw [hk']; exact hkind) (by rw [hk']; exact ha')
      (by rw [hk']; exact hrp)
    rw [hk', ea] at this
    have e2 : footList h NILV Datum.nil = [] := rfl
    rw [e2, List.cons_append, List.append_nil]
    exact this
  | @cons w i n d ds last tw td F ho hkind ha htl ih =>
    intro hlast hnd hf
    subst htw htd
    obtain ⟨k', n', hlast', _, _, hk'm⟩ := htl.last
    have hkk := obj_unique hlast' hlast
    subst hkk
    have hik : i ≠ k' := fun e => not_mem_of_nodup hnd (List.mem_append_right _ hk'm) e.symm
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..) hik
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hfa : ∀ j ∈ footList h (h[i]!).a d, h'[j]! = h[j]! := fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
        (fun ej => by subst ej; exact disj_of_nodup hnd1 hj hk'm)
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha hfa
    have hnd' : F.Nodup := hnd1.sublist (List.sublist_append_right _ _)
    have hr := ih rfl rfl hlast hnd' fun j hj hjk =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj)) hjk
    have := PL.cons (h := h') (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact ha')
      (by rw [e]; exact hr)
    rw [e, ea] at this
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact this

/-- The datum `dd` at `wd` after the dot of a list under construction whose last cdr is `()`. -/
theorem PL.setTail {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {k : Nat} {wd : UInt64} {dd : Datum} (hwd : DatumRep h' t' wd dd)
    (hk' : h'[k]! = ⟨(h[k]!).kind, (h[k]!).a, wd, (h[k]!).c, (h[k]!).d⟩) :
    ∀ {w last : UInt64} {ds : List Datum} {F : List Nat}, PL h t w last ds NILV .nil F →
      Obj t last k → F.Nodup → (∀ i ∈ F, i ≠ k → h'[i]! = h[i]!) →
      PL h' t' w last ds wd dd (F ++ footList h' wd dd) := by
  intro w last ds F hp
  generalize htw : NILV = tw at hp
  generalize htd : Datum.nil = td at hp
  induction hp with
  | @one w i n d tw td ho hkind ha hb htd' =>
    intro hlast hnd hf
    subst htw htd
    have hik : i = k := obj_unique ho hlast
    subst hik
    have hfa : ∀ j ∈ footList h (h[i]!).a d, h'[j]! = h[j]! := fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
        (not_mem_of_nodup hnd (List.mem_append_left _ hj))
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha hfa
    have := PL.one (h := h') (ho.mono ht) (by rw [hk']; exact hkind) (by rw [hk']; exact ha')
      (by rw [hk']) hwd
    rw [hk', ea] at this
    have e2 : footList h NILV Datum.nil = [] := rfl
    rw [e2, List.cons_append, List.append_nil]
    exact this
  | @cons w i n d ds last tw td F ho hkind ha htl ih =>
    intro hlast hnd hf
    subst htw htd
    obtain ⟨k', n', hlast', _, _, hk'm⟩ := htl.last
    have hkk := obj_unique hlast' hlast
    subst hkk
    have hik : i ≠ k' := fun e => not_mem_of_nodup hnd (List.mem_append_right _ hk'm) e.symm
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..) hik
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hfa : ∀ j ∈ footList h (h[i]!).a d, h'[j]! = h[j]! := fun j hj =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
        (fun ej => by subst ej; exact disj_of_nodup hnd1 hj hk'm)
    obtain ⟨ha', ea⟩ := datumRep_tr hk ht ha hfa
    have hnd' : F.Nodup := hnd1.sublist (List.sublist_append_right _ _)
    have hr := ih rfl rfl hlast hnd' fun j hj hjk =>
      hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj)) hjk
    have := PL.cons (h := h') (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact ha')
      (by rw [e]; exact hr)
    rw [e, ea] at this
    rw [List.cons_append, List.append_assoc]
    exact this

/-- The list of a frame or of the program: no element and no first pair, or a list under
construction ending in `()`. -/
def LRep (h : Array Slot) (t : Nat) (b c : UInt64) (ds : List Datum) (G : List Nat) : Prop :=
  (ds = [] ∧ b = NONE ∧ G = []) ∨ PL h t b c ds NILV .nil G

/-- The stack of the reader's frames from `w` against the pending frames `K`, with `F` the slots of
the frames and of their lists.  A list frame holds its first pair in field `b`, its last pair in
field `c`, and its state in field `d`; a vector frame its list; an abbreviation frame the symbol of
its keyword in field `b`.  The counts of the kind words hold source locations, which the relation
leaves free. -/
inductive FrRep (h : Array Slot) (t : Nat) : UInt64 → List RF → List Nat → Prop
  | nil : FrRep h t NONE [] []
  | lst {w : UInt64} {i : Nat} {n : UInt64} {acc : List Datum} {K : List RF} {G F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_FRAME R_LIST n → (h[i]!).d = 0 →
      LRep h t (h[i]!).b (h[i]!).c acc.reverse G → FrRep h t (h[i]!).a K F →
      FrRep h t w (.lst acc :: K) (i :: (G ++ F))
  | dot {w : UInt64} {i : Nat} {n : UInt64} {acc : List Datum} {K : List RF} {G F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_FRAME R_LIST n → (h[i]!).d = 1 →
      PL h t (h[i]!).b (h[i]!).c acc.reverse NILV .nil G → FrRep h t (h[i]!).a K F →
      FrRep h t w (.dot acc :: K) (i :: (G ++ F))
  | tl {w : UInt64} {i : Nat} {n tw : UInt64} {acc : List Datum} {d : Datum} {K : List RF}
      {G F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_FRAME R_LIST n → (h[i]!).d = 2 →
      PL h t (h[i]!).b (h[i]!).c acc.reverse tw d G → FrRep h t (h[i]!).a K F →
      FrRep h t w (.tl acc d :: K) (i :: (G ++ F))
  | vec {w : UInt64} {i : Nat} {acc : List Datum} {K : List RF} {G F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_FRAME R_VEC 0 →
      LRep h t (h[i]!).b (h[i]!).c acc.reverse G → FrRep h t (h[i]!).a K F →
      FrRep h t w (.vec acc :: K) (i :: (G ++ F))
  | abb {w : UInt64} {i : Nat} {n : UInt64} {s : String} {K : List RF} {F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_FRAME R_ABBREV n →
      SymObj h t (h[i]!).b (Demos.Scheme.Semantics.bytes s) → FrRep h t (h[i]!).a K F →
      FrRep h t w (.abb s :: K) (i :: F)

theorem LRep.tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {b c : UInt64} {ds : List Datum} {G : List Nat} (hl : LRep h t b c ds G)
    (hf : ∀ i ∈ G, h'[i]! = h[i]!) : LRep h' t' b c ds G := by
  rcases hl with hl | hl
  · exact Or.inl hl
  · exact Or.inr (hl.tr hk ht hf)

theorem LRep.foot_lt {h : Array Slot} {t : Nat} {b c : UInt64} {ds : List Datum} {G : List Nat}
    (hl : LRep h t b c ds G) : ∀ i ∈ G, 1 ≤ i ∧ i < t := by
  rcases hl with ⟨_, _, rfl⟩ | hl
  · intro i hi; exact absurd hi List.not_mem_nil
  · exact hl.foot_lt

theorem FrRep.tr {h h' : Array Slot} {t t' : Nat} (hk : KeepsOther h t h') (ht : t ≤ t')
    {w : UInt64} {K : List RF} {F : List Nat} (hr : FrRep h t w K F)
    (hf : ∀ i ∈ F, h'[i]! = h[i]!) : FrRep h' t' w K F := by
  induction hr with
  | nil => exact .nil
  | @lst w i n acc K G F ho hkind hd hl _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    have hl' := hl.tr hk ht fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hr' := ih fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    exact .lst (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact hd) (by rw [e]; exact hl')
      (by rw [e]; exact hr')
  | @dot w i n acc K G F ho hkind hd hl _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    have hl' := hl.tr hk ht fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hr' := ih fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    exact .dot (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact hd) (by rw [e]; exact hl')
      (by rw [e]; exact hr')
  | @tl w i n tw acc d K G F ho hkind hd hl _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    have hl' := hl.tr hk ht fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hr' := ih fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    exact .tl (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact hd) (by rw [e]; exact hl')
      (by rw [e]; exact hr')
  | @vec w i acc K G F ho hkind hl _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    have hl' := hl.tr hk ht fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hr' := ih fun j hj => hf j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))
    exact .vec (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact hl') (by rw [e]; exact hr')
  | @abb w i n s K F ho hkind hs _ ih =>
    have e : h'[i]! = h[i]! := hf i (List.mem_cons_self ..)
    have hr' := ih fun j hj => hf j (List.mem_cons_of_mem _ hj)
    exact .abb (ho.mono ht) (by rw [e]; exact hkind) (by rw [e]; exact symObj_tr hk ht hs)
      (by rw [e]; exact hr')

theorem FrRep.foot_lt {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) : ∀ i ∈ F, 1 ≤ i ∧ i < t := by
  induction hr with
  | nil => intro i hi; exact absurd hi List.not_mem_nil
  | lst ho _ _ hl _ ih | vec ho _ hl _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨ho.2.1, ho.2.2.1⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact hl.foot_lt j hj
    · exact ih j hj
  | dot ho _ _ hl _ ih | tl ho _ _ hl _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨ho.2.1, ho.2.2.1⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact hl.foot_lt j hj
    · exact ih j hj
  | abb ho _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨ho.2.1, ho.2.2.1⟩
    · exact ih j hj

theorem chunkList_kind {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ i ∈ cs, kindByte (h[i]!).kind = K_CHUNK
  | _, [], _, _, hi => absurd hi List.not_mem_nil
  | _, j :: cs, ⟨_, hkb, _, hrest⟩, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hkb
    · exact chunkList_kind hrest i hi

/-- A chain of chunks that an arena keeps is a chain of the arena before. -/
theorem chunkList_back {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h' t' ok c cs → (∀ i ∈ cs, i < t ∧ h'[i]! = h[i]!) →
      ChunkList h t ok c cs
  | _, [], _, _ => trivial
  | _, j :: cs, ⟨ho, hkb, hok, hrest⟩, hf => by
    obtain ⟨hjt, e⟩ := hf j (List.mem_cons_self ..)
    refine ⟨⟨ho.1, ho.2.1, hjt, ho.2.2.2⟩, by rw [← e]; exact hkb, by rw [← e]; exact hok, ?_⟩
    rw [← e]
    exact chunkList_back hrest fun i hi => hf i (List.mem_cons_of_mem _ hi)

/-! ## Fixed slots -/

theorem Anchored.mono {h h' : Array Slot} {t t' : Nat} {w : UInt64}
    (hu : ∀ j, Used h t j → Used h' t' j) (ha : Anchored h t w) : Anchored h' t' w :=
  fun j h1 h2 e => hu j (ha j h1 h2 e)

/-- A word whose tag is not 1 refers to no slot. -/
theorem anchored_tag (h : Array Slot) (t : Nat) {w : UInt64} (hw : w &&& 7 ≠ 1) :
    Anchored h t w :=
  fun _ _ h2 e => absurd e (ne_ref_of_tag hw h2)

theorem anchored_none (h : Array Slot) (t : Nat) : Anchored h t NONE :=
  fun _ h1 h2 e => absurd e.symm (ref_ne_none h1 h2)

theorem anchored_nil (h : Array Slot) (t : Nat) : Anchored h t NILV := anchored_tag h t (by decide)

theorem anchored_zero (h : Array Slot) (t : Nat) : Anchored h t 0 := anchored_tag h t (by decide)

theorem anchored_ref {h : Array Slot} {t i : Nat} (hi : i < 2 ^ 61) (hu : Used h t i) :
    Anchored h t (ref i) := fun j _ h2 e => by
  rw [← (ref_inj hi h2).mp e]; exact hu

/-- A link of a chain of chunks: `NONE`, or a slot in use. -/
theorem anchored_link {h : Array Slot} {t i : Nat} (c : Prop) [Decidable c] (hi : i < 2 ^ 61)
    (hu : ¬ c → Used h t i) : Anchored h t (if c then NONE else ref i) := by
  split
  · exact anchored_none h t
  · next hc => exact anchored_ref hi (hu hc)

/-- A link of a chain of chunks, built from the first: a slot in use, or `NONE`. -/
theorem anchored_link' {h : Array Slot} {t i : Nat} (c : Prop) [Decidable c] (hi : i < 2 ^ 61)
    (hu : c → Used h t i) : Anchored h t (if c then ref i else NONE) := by
  split
  · next hc => exact anchored_ref hi (hu hc)
  · exact anchored_none h t

/-- The word of a datum refers to no slot or to a slot in use. -/
theorem datumRep_anchored {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : Anchored h t w := by
  cases hd with
  | bool b => exact anchored_tag h t (by rw [tag_boolV]; decide)
  | int _ _ => exact anchored_tag h t (by rw [tag_fixWord]; decide)
  | char _ => exact anchored_tag h t (by rw [tag_charWord]; decide)
  | nil => exact anchored_tag h t (by decide)
  | sym hs =>
    obtain ⟨i, ho, hk, -⟩ := hs
    rw [ho.1]
    exact anchored_ref ho.lt (ho.used (by rw [hk.kindByte]; decide))
  | str hs _ =>
    rw [hs.1.1]
    refine anchored_ref hs.1.lt (hs.1.used ?_)
    rw [hs.2.1, kindByte_flagged _ _ (by decide)]; decide
  | pair ho hk _ _ =>
    rw [ho.1]
    exact anchored_ref ho.lt (ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide))
  | vec hs _ =>
    rw [hs.1.1]
    refine anchored_ref hs.1.lt (hs.1.used ?_)
    rw [hs.2.1, kindByte_flagged _ _ (by decide)]; decide

/-- A kind with neither the byte of a pair, of a cell, nor of a chunk is fixed. -/
theorem fixedKind_byte {k : UInt64} (hp : kindByte k ≠ K_PAIR) (hc : kindByte k ≠ K_CELL)
    (hch : kindByte k ≠ K_CHUNK) : FixedKind k := by
  intro f hf
  simp only [storeField, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hp, hc, hch, false_and,
    false_or, or_false] at hf
  exact ⟨hf.1, Fin.ext hf.2⟩

/-- A kind without the flag `MUTABLE` and without the byte of a cell is fixed. -/
theorem fixedKind_mut {k : UInt64} (hm : k &&& MUTABLE = 0) (hc : kindByte k ≠ K_CELL) :
    FixedKind k := by
  intro f hf
  simp only [storeField, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hm, hc, bne_self_eq_false,
    Bool.false_eq_true, and_false, false_and, false_or, or_false] at hf
  exact ⟨hf.1, Fin.ext hf.2⟩

theorem fixedKind_pair (n : UInt64) : FixedKind (mkKind K_PAIR 0 n) :=
  fixedKind_mut (mkKind_and_mutable (by decide) (by decide))
    (by rw [kindByte_mkKind (by decide) (by decide)]; decide)

theorem fixedKind_values : FixedKind (mkKind K_CHUNK CH_VALUES 0) :=
  fixedKind_mut (mkKind_and_mutable (by decide) (by decide)) (by decide)

theorem fixedKind_frame {k : UInt64} (hk : kindByte k = K_FRAME) : FixedKind k :=
  fixedKind_byte (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)

/-- A slot whose kind is fixed and whose traced fields refer to no slot or to slots in use is
fixed. -/
theorem slotFixed_of {h : Array Slot} {t i : Nat} (hk : FixedKind (h[i]!).kind)
    (ha : ∀ f, Traced (h[i]!).kind f → Anchored h t ((h[i]!).field f)) : SlotFixed h t i :=
  ⟨hk, fun f hf _ => ha f hf⟩

/-- A slot whose kind is fixed and whose four fields refer to no slot or to slots in use is
fixed. -/
theorem slotFixed_all {h : Array Slot} {t i : Nat} {s : Slot} (hi : h[i]! = s)
    (hk : FixedKind s.kind) (ha : Anchored h t s.a) (hb : Anchored h t s.b)
    (hc : Anchored h t s.c) (hd : Anchored h t s.d) : SlotFixed h t i := by
  refine slotFixed_of (by rw [hi]; exact hk) fun f _ => ?_
  rw [hi]
  match f with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | 3 => exact hd

theorem tracedFields_sym {k : UInt64} (hk : kindByte k = K_SYMBOL) : tracedFields k = 3 := by
  unfold tracedFields; rw [hk]; rfl

/-- A chunk of bytes whose link refers to no slot or to a slot in use is fixed. -/
theorem slotFixed_bytes {h : Array Slot} {t i : Nat} {s : Slot} (hi : h[i]! = s)
    (hk : s.kind = mkKind K_CHUNK CH_BYTES 0) (ha : Anchored h t s.a) : SlotFixed h t i := by
  have hfk : FixedKind (mkKind K_CHUNK CH_BYTES 0) :=
    fixedKind_mut (mkKind_and_mutable (by decide) (by decide)) (by decide)
  refine slotFixed_of (by rw [hi, hk]; exact hfk) fun f hf => ?_
  rw [hi] at hf ⊢
  rw [hk] at hf
  match f, hf with
  | 0, _ => exact ha
  | 1, hf => exact absurd hf (by unfold Traced; decide)
  | 2, hf => exact absurd hf (by unfold Traced; decide)
  | 3, hf => exact absurd hf (by unfold Traced; decide)

/-- The header of a string or a vector whose chunks' link refers to no slot or to a slot in use is
fixed. -/
theorem slotFixed_head {h : Array Slot} {t i : Nat} {s : Slot} (hi : h[i]! = s)
    (hk : s.kind = mkKind K_STRING 0 0 ∨ s.kind = mkKind K_VECTOR 0 0) (hb : Anchored h t s.b) :
    SlotFixed h t i := by
  have hfk : FixedKind s.kind := by
    rcases hk with hk | hk <;> rw [hk] <;> exact fixedKind_byte (by decide) (by decide) (by decide)
  rcases hk with hk | hk <;>
  · refine slotFixed_of (by rw [hi]; exact hfk) fun f hf => ?_
    rw [hi] at hf ⊢
    rw [hk] at hf
    match f, hf with
    | 0, hf => exact absurd hf (by unfold Traced; decide)
    | 1, _ => exact hb
    | 2, hf => exact absurd hf (by unfold Traced; decide)
    | 3, hf => exact absurd hf (by unfold Traced; decide)

/-- A symbol whose spelling refers to a slot in use is fixed. -/
theorem slotFixed_sym {h : Array Slot} {t i : Nat} {s : Slot} (hi : h[i]! = s)
    (hk : kindByte s.kind = K_SYMBOL) (ha : Anchored h t s.a) : SlotFixed h t i := by
  have hfk : FixedKind s.kind :=
    fixedKind_byte (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
  refine ⟨by rw [hi]; exact hfk, fun f hf hn => ?_⟩
  rw [hi] at hf hn ⊢
  unfold Traced at hf
  rw [tracedFields_sym hk] at hf
  match f, hf with
  | 0, _ => exact ha
  | 1, _ => exact absurd ⟨hk, rfl⟩ hn
  | 2, hf => exact absurd hf (by decide)
  | 3, hf => exact absurd hf (by decide)

/-- A fixed slot written with its kind kept, and each field kept or a word that refers to no slot
or to a slot in use, stays fixed. -/
theorem SlotFixed.write {h h' : Array Slot} {t t' i : Nat} (hf : SlotFixed h t i)
    (hk : (h'[i]!).kind = (h[i]!).kind)
    (hfld : ∀ f, (h'[i]!).field f = (h[i]!).field f ∨ Anchored h' t' ((h'[i]!).field f))
    (hu : ∀ j, Used h t j → Used h' t' j) : SlotFixed h' t' i := by
  refine ⟨by rw [hk]; exact hf.1, fun f htr hns => ?_⟩
  rcases hfld f with e | ha
  · rw [e]; exact Anchored.mono hu (hf.2 f (by rw [← hk]; exact htr) (by rw [← hk]; exact hns))
  · exact ha

/-- `SlotFixed.write` with the slot after the write given field by field. -/
theorem SlotFixed.write4 {h h' : Array Slot} {t t' i : Nat} (hf : SlotFixed h t i) {s : Slot}
    (hs : h'[i]! = s) (hk : s.kind = (h[i]!).kind) (ha : s.a = (h[i]!).a ∨ Anchored h' t' s.a)
    (hb : s.b = (h[i]!).b ∨ Anchored h' t' s.b) (hc : s.c = (h[i]!).c ∨ Anchored h' t' s.c)
    (hd : s.d = (h[i]!).d ∨ Anchored h' t' s.d) (hu : ∀ j, Used h t j → Used h' t' j) :
    SlotFixed h' t' i := by
  refine SlotFixed.write hf (by rw [hs, hk]) (fun f => ?_) hu
  rw [hs]
  match f with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | 3 => exact hd

/-- The slots in use stay fixed after allocations from `t` and writes that keep the kinds of the
slots below `t`, when every new slot and every slot that changes is fixed after them. -/
theorem fixed_tr {h h' : Array Slot} {t t' : Nat} (hf : ∀ i, Used h t i → SlotFixed h t i)
    (ht : t ≤ t') (hkind : ∀ i, 1 ≤ i → i < t → (h'[i]!).kind = (h[i]!).kind)
    (hnew : ∀ i, Used h' t' i → (t ≤ i ∨ h'[i]! ≠ h[i]!) → SlotFixed h' t' i) :
    ∀ i, Used h' t' i → SlotFixed h' t' i := by
  have hu : ∀ j, Used h t j → Used h' t' j := fun j hj =>
    ⟨hj.1, by have := hj.2.1; omega, by rw [hkind j hj.1 hj.2.1]; exact hj.2.2⟩
  intro i hi
  by_cases hti : t ≤ i
  · exact hnew i hi (Or.inl hti)
  by_cases e : h'[i]! = h[i]!
  · have hui : Used h t i := ⟨hi.1, by omega, by rw [← e]; exact hi.2.2⟩
    exact SlotFixed.write (hf i hui) (by rw [e]) (fun f => Or.inl (by rw [e])) hu
  · exact hnew i hi (Or.inr e)

/-- The word of a stack of frames refers to no slot or to a frame in use. -/
theorem FrRep.anchored {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) : Anchored h t w := by
  have hfr : ∀ {i : Nat} {sub n : UInt64}, Obj t w i → (h[i]!).kind = mkKind K_FRAME sub n →
      sub < 65536 → Anchored h t w := fun {i sub n} ho hk hs => by
    have hkb : kindByte (h[i]!).kind = K_FRAME := by rw [hk]; exact kindByte_mkKind (by decide) hs
    rw [ho.1]; exact anchored_ref ho.lt (ho.used (by rw [hkb]; decide))
  cases hr with
  | nil => exact anchored_none h t
  | lst ho hk _ _ _ => exact hfr ho hk (by decide)
  | dot ho hk _ _ _ => exact hfr ho hk (by decide)
  | tl ho hk _ _ _ => exact hfr ho hk (by decide)
  | vec ho hk _ _ => exact hfr ho hk (by decide)
  | abb ho hk _ _ => exact hfr ho hk (by decide)

/-! ## The invariants of the whole arena -/

/-- The invariants of the arena that `ReadOk` states: interned symbols with their spellings, kinds,
and initial values, the chain of symbols from `syms`, the links of chunks, the kinds of the slots
in use, the padding of the vectors, the ends of the chains of chunks, and the fixed slots. -/
structure Glob (h : Array Slot) (t : Nat) (syms : UInt64) : Prop where
  uniq : SymsUnique h t
  symsOk : ReadSyms h t
  chain : SymChain h t syms
  links : ChunkLinks h t
  kinds : ∀ i, 1 ≤ i → i < t → kindByte (h[i]!).kind ≠ 0 ∧ ReadKind (kindByte (h[i]!).kind)
  pad : VecPad h t
  ends : ChunkEnds h t
  fixed : ∀ i, Used h t i → SlotFixed h t i

theorem Glob.used {h : Array Slot} {t : Nat} {syms : UInt64} (hg : Glob h t syms) {i : Nat}
    (h1 : 1 ≤ i) (h2 : i < t) : Used h t i := ⟨h1, h2, (hg.kinds i h1 h2).1⟩

/-- The invariants survive writes and allocations of pairs and frames that keep every kind, when
every new slot and every slot that changes is fixed after them. -/
theorem Glob.tr {h h' : Array Slot} {t t' : Nat} {syms : UInt64} (hg : Glob h t syms)
    (ht : t ≤ t') (hk : KeepsOther h t h')
    (hkind : ∀ i, 1 ≤ i → i < t → (h'[i]!).kind = (h[i]!).kind)
    (hnew : ∀ i, t ≤ i → i < t' → kindByte (h'[i]!).kind = K_PAIR ∨
      kindByte (h'[i]!).kind = K_FRAME)
    (hfix : ∀ i, Used h' t' i → (t ≤ i ∨ h'[i]! ≠ h[i]!) → SlotFixed h' t' i) :
    Glob h' t' syms := by
  have hold : ∀ i, 1 ≤ i → i < t' → kindByte (h'[i]!).kind ≠ K_PAIR →
      kindByte (h'[i]!).kind ≠ K_FRAME → i < t ∧ h'[i]! = h[i]! := by
    intro i h1 h2 hp hf
    have hit : i < t := by
      by_contra hc
      rcases hnew i (by omega) h2 with e | e
      · exact hp e
      · exact hf e
    rw [hkind i h1 hit] at hp hf
    exact ⟨hit, hk i (hg.used h1 hit) hp hf⟩
  have hsym : ∀ i, 1 ≤ i → i < t' → kindByte (h'[i]!).kind = K_SYMBOL → i < t ∧ h'[i]! = h[i]! :=
    fun i h1 h2 hs => hold i h1 h2 (by rw [hs]; decide) (by rw [hs]; decide)
  have hsymat : ∀ i x, SymAt h' t' (ref i) i x → SymAt h t (ref i) i x := by
    intro i x hs
    obtain ⟨hit, e⟩ := hsym i hs.1.2.1 hs.1.2.2.1 hs.2.1.kindByte
    have hkb : kindByte (h[i]!).kind = K_SYMBOL := by rw [← e]; exact hs.2.1.kindByte
    obtain ⟨y, hy, -⟩ := hg.symsOk i hs.1.2.1 hit hkb
    have hy' := symAt_tr hk ht hy
    have : x = y := SymObj.unique ⟨i, hs⟩ ⟨i, hy'⟩
    subst this
    exact hy
  refine ⟨fun i j x hi hj => hg.uniq i j x (hsymat i x hi) (hsymat j x hj), ?_, ?_, ?_, ?_, ?_,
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
  · have hlk : ∀ i c, 1 ≤ i → i < t' → LinksTo h' i c → i < t ∧ LinksTo h i c := by
      intro i c h1 h2 hl
      have hkb : kindByte (h'[i]!).kind ≠ K_PAIR ∧ kindByte (h'[i]!).kind ≠ K_FRAME := by
        rcases hl with ⟨hk1 | hk1, _⟩ | ⟨hk1, _⟩ <;> rw [hk1] <;> exact ⟨by decide, by decide⟩
      obtain ⟨hit, e⟩ := hold i h1 h2 hkb.1 hkb.2
      exact ⟨hit, (LinksTo.congr e).mp hl⟩
    have hused : ∀ c, Used h t c → Used h' t' c := fun c hu =>
      ⟨hu.1, by have := hu.2.1; omega, by rw [hkind c hu.1 hu.2.1]; exact hu.2.2⟩
    refine ⟨fun i c h1 h2 hc hl => ?_, fun i j c h1 h1' h2 h2' hc1 hc2 hl hl' => ?_⟩
    · obtain ⟨hit, hl⟩ := hlk i c h1 h2 hl
      rcases hg.links.1 i c h1 hit hc hl with h0 | hu
      · exact Or.inl h0
      · exact Or.inr (hused c hu)
    · obtain ⟨hit, hl⟩ := hlk i c h1 h2 hl
      obtain ⟨hjt, hl'⟩ := hlk j c h1' h2' hl'
      exact hg.links.2 i j c h1 h1' hit hjt hc1 hc2 hl hl'
  · intro i h1 h2
    by_cases hit : i < t
    · rw [hkind i h1 hit]; exact hg.kinds i h1 hit
    · rcases hnew i (by omega) h2 with e | e <;> rw [e] <;>
        exact ⟨by decide, by unfold ReadKind; decide⟩
  · intro i cs h1 h2 hkb hlen hcl j hj1 hj2
    obtain ⟨hit, e⟩ := hold i h1 h2 (by rw [hkb]; decide) (by rw [hkb]; decide)
    have hcs : ∀ c ∈ cs, c < t ∧ h'[c]! = h[c]! := by
      intro c hc
      have hu := ChunkList.used hcl c hc
      have hkc := chunkList_kind hcl c hc
      exact hold c hu.1 hu.2.1 (by rw [hkc]; decide) (by rw [hkc]; decide)
    have hcl' := chunkList_back hcl hcs
    rw [e] at hcl' hlen hj1
    rw [payload_congr (fun c hc => (hcs c hc).2) hj2]
    exact hg.pad i cs h1 hit (by rw [← e]; exact hkb) hlen hcl' j hj1 hj2
  · intro i h1 h2 hkb cs hlen hcl
    have hpf : kindByte (h'[i]!).kind ≠ K_PAIR ∧ kindByte (h'[i]!).kind ≠ K_FRAME := by
      rcases hkb with e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩
    obtain ⟨hit, e⟩ := hold i h1 h2 hpf.1 hpf.2
    have hcs : ∀ c ∈ cs, c < t ∧ h'[c]! = h[c]! := by
      intro c hc
      have hu := ChunkList.used hcl c hc
      have hkc := chunkList_kind hcl c hc
      exact hold c hu.1 hu.2.1 (by rw [hkc]; decide) (by rw [hkc]; decide)
    have hcl' := chunkList_back hcl hcs
    rw [e] at hcl' hlen hkb ⊢
    exact (ChunkEnd.congr fun c hc => by rw [(hcs c hc).2]).mpr
      (hg.ends i h1 hit hkb cs hlen hcl')

end ReadM

end Demos.Scheme.Refinement
