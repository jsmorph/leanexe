module

public import Demos.Scheme.Refinement.ReadHeap

@[expose] public section

/-! The machine's `deliver` against the reference's `deliverR`, for part R4.  When a datum is
complete, `deliver` closes the abbreviation frames on top, each with two fresh pairs, and then sets
the tail of a list after its dot, or appends the datum to the list of a list or a vector frame or to
the program's data with a fresh pair (`appendElem`).  `deliver_spec` states that the machine then
holds the frames and the data of `deliverR`, after `dcost` allocations, or ends out of space when
fewer slots are free.

`Evo h t h' t' W` is the evolution of the arena in such a step: allocations from `t` to `t'` and
writes of the pairs and frames `W` that keep their kinds; every relation whose slots avoid `W`
survives it. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## Evolutions of the arena -/

/-- The arena `h'` with the bound `t'` follows `h` with the bound `t` by allocations from `t` and
writes of the slots `W` below `t`, each a pair or a frame whose kind stays. -/
structure Evo (h : Array Slot) (t : Nat) (h' : Array Slot) (t' : Nat) (W : List Nat) : Prop where
  le : t ≤ t'
  keep : ∀ i, i < t → i ∉ W → h'[i]! = h[i]!
  kind : ∀ i, i < t → (h'[i]!).kind = (h[i]!).kind
  wk : ∀ i ∈ W, i < t → kindByte (h[i]!).kind = K_PAIR ∨ kindByte (h[i]!).kind = K_FRAME

namespace Evo

variable {h h' h'' : Array Slot} {t t' t'' : Nat} {W W' : List Nat}

theorem refl (h : Array Slot) (t : Nat) : Evo h t h t [] :=
  ⟨le_rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ hi => absurd hi List.not_mem_nil⟩

theorem trans (e1 : Evo h t h' t' W) (e2 : Evo h' t' h'' t'' W') : Evo h t h'' t'' (W ++ W') := by
  refine ⟨le_trans e1.le e2.le, fun i hi hW => ?_, fun i hi => ?_, fun i hW hi => ?_⟩
  · rw [e2.keep i (by have := e1.le; omega) (fun h => hW (List.mem_append_right _ h)),
      e1.keep i hi (fun h => hW (List.mem_append_left _ h))]
  · rw [e2.kind i (by have := e1.le; omega), e1.kind i hi]
  · rcases List.mem_append.mp hW with hW | hW
    · exact e1.wk i hW hi
    · have := e2.wk i hW (by have := e1.le; omega)
      rwa [e1.kind i hi] at this

theorem keepsOther (e : Evo h t h' t' W) : KeepsOther h t h' := by
  intro i hu hp hf
  refine e.keep i hu.2.1 fun hW => ?_
  rcases e.wk i hW hu.2.1 with e' | e' <;> contradiction

theorem keepOn (e : Evo h t h' t' W) {F : List Nat} (hF : ∀ i ∈ F, i < t)
    (hd : ∀ i ∈ F, i ∉ W) : ∀ i ∈ F, h'[i]! = h[i]! :=
  fun i hi => e.keep i (hF i hi) (hd i hi)

/-- An allocation at the bound. -/
theorem alloc (h : Array Slot) (t : Nat) (s : Slot) : Evo h t (h.set! t s) (t + 1) [] := by
  refine ⟨by omega, fun i hi _ => ?_, fun i hi => ?_, fun _ hi => absurd hi List.not_mem_nil⟩
  · by_cases hsz : t < h.size
    · rw [set_get hsz, ite_eq_right (by omega)]
    · rw [set_get_out hsz]
  · by_cases hsz : t < h.size
    · rw [set_get hsz, ite_eq_right (by omega)]
    · rw [set_get_out hsz]

/-- A write of a pair or a frame that keeps its kind. -/
theorem write (h : Array Slot) (t : Nat) {j : Nat} (s : Slot) (hk : s.kind = (h[j]!).kind)
    (hpf : j < t → kindByte (h[j]!).kind = K_PAIR ∨ kindByte (h[j]!).kind = K_FRAME) :
    Evo h t (h.set! j s) t [j] := by
  refine ⟨le_rfl, fun i _ hW => ?_, fun i _ => ?_, fun i hW hi => ?_⟩
  · by_cases hsz : j < h.size
    · rw [set_get hsz, ite_eq_right (fun e => hW (by rw [e]; exact List.mem_singleton_self _))]
    · rw [set_get_out hsz]
  · by_cases hsz : j < h.size
    · rw [set_get hsz]; split
      · next e => rw [e, hk]
      · rfl
    · rw [set_get_out hsz]
  · rw [List.mem_singleton] at hW; subst hW; exact hpf hi

theorem used (e : Evo h t h' t' W) {j : Nat} (hj : Used h t j) : Used h' t' j :=
  ⟨hj.1, by have := hj.2.1; have := e.le; omega, by rw [e.kind j hj.2.1]; exact hj.2.2⟩

/-- A slot that is new or changes is new or written. -/
theorem changed (e : Evo h t h' t' W) {i : Nat} (hc : t ≤ i ∨ h'[i]! ≠ h[i]!) :
    t ≤ i ∨ i ∈ W := by
  rcases hc with hc | hc
  · exact Or.inl hc
  · by_cases hit : i < t
    · by_cases hW : i ∈ W
      · exact Or.inr hW
      · exact absurd (e.keep i hit hW) hc
    · exact Or.inl (by omega)

end Evo

/-! ## The machine's reading state -/

/-- The machine holds the frames `K` and the program's data `prog`, last first, with the slots `F`
of the frames and `G` of the data, which are distinct. -/
structure Holds (m : Machine) (K : List RF) (prog : List Datum) (F G : List Nat) : Prop where
  inv : Inv m
  live : m.status = 0
  free : m.free = NONE
  frames : FrRep m.heap m.top.toNat m.k K F
  prog : LRep m.heap m.top.toNat m.forms m.aux prog.reverse G
  nodup : (F ++ G).Nodup
  glob : Glob m.heap m.top.toNat m.syms

/-- The datum `d` at the word `w`, complete, whose slots `Fd` are distinct from the slots `F` and
`G` of the frames and the data. -/
structure Flight (m : Machine) (w : UInt64) (d : Datum) (Fd F G : List Nat) : Prop where
  rep : DatumRep m.heap m.top.toNat w d
  foot : footList m.heap w d = Fd
  nodup : (Fd ++ F ++ G).Nodup

theorem or_zero (x : UInt64) : x ||| 0 = x := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_or]; simp

theorem frame_flag {m : Machine} (hf : m.flags &&& MUTABLE = 0) (k : UInt64) :
    k ||| (m.flags &&& MUTABLE) = k := by rw [hf, or_zero]

theorem fd_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fd h (ref i) = (h[i]!).d := by
  unfold fd; rw [slotAt_ref h hi]

theorem subAt_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) :
    subAt h (ref i) = subOf (h[i]!).kind := by
  unfold subAt; rw [slotAt_ref h hi]

theorem holds_k_none {m : Machine} {prog : List Datum} {F G : List Nat}
    (hH : Holds m [] prog F G) : m.k = NONE ∧ F = [] := by
  have hf := hH.frames
  generalize m.k = k at hf ⊢
  cases hf
  exact ⟨rfl, rfl⟩

/-- The slots of the frames and the data lie from 1 below the bound. -/
theorem Holds.lt {m : Machine} {K : List RF} {prog : List Datum} {F G : List Nat}
    (hH : Holds m K prog F G) : ∀ i ∈ F ++ G, 1 ≤ i ∧ i < m.top.toNat := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hH.frames.foot_lt i hi
  · exact hH.prog.foot_lt i hi

theorem Flight.lt {m : Machine} {w : UInt64} {d : Datum} {Fd F G : List Nat}
    (hf : Flight m w d Fd F G) : ∀ i ∈ Fd, 1 ≤ i ∧ i < m.top.toNat := by
  intro i hi
  rw [← hf.foot] at hi
  exact datumRep_foot_lt hf.rep i hi

/-- The machine after an allocation at `top`. -/
theorem top_alloc {m : Machine} (hm : Inv m) (h : m.top < m.cap) :
    (m.top + 1).toNat = m.top.toNat + 1 ∧ m.top.toNat < m.cap.toNat ∧ m.top.toNat < 2 ^ 24 := by
  have := hm.cap_le
  have hlt : m.top.toNat < m.cap.toNat := h
  exact ⟨top_succ_toNat hm h, hlt, by omega⟩

theorem nodup_tool {L L' : List Nat} (hL : L.Nodup) (h : ∀ x, L'.count x ≤ L.count x) :
    L'.Nodup := by
  rw [List.nodup_iff_count_le_one] at hL ⊢
  exact fun x => le_trans (h x) (hL x)

theorem nodup_fresh {L : List Nat} {r : Nat} (hL : L.Nodup) (hr : ∀ x ∈ L, x < r) :
    (r :: L).Nodup :=
  List.nodup_cons.mpr ⟨fun hm => by have := hr r hm; omega, hL⟩

/-- A new pair at the bound `t` that holds the datum `d` at `w` and ends in `()` starts a list. -/
theorem LRep.single {h' : Array Slot} {t' r : Nat} {w : UInt64} {d : Datum} {l x y : UInt64}
    (hr1 : 1 ≤ r) (hr2 : r < t') (hr3 : r < 2 ^ 24)
    (hhr : h'[r]! = ⟨mkKind K_PAIR 0 l, w, NILV, x, y⟩) (hwd : DatumRep h' t' w d) :
    PL h' t' (ref r) (ref r) [d] NILV .nil (r :: (footList h' w d ++ [])) := by
  have := PL.one (h := h') (t := t') (w := ref r) (i := r) (n := l) (d := d) (tw := NILV)
    (td := .nil) ⟨rfl, hr1, hr2, hr3⟩ (by rw [hhr]) (by rw [hhr]; exact hwd) (by rw [hhr]) .nil
  rwa [hhr] at this

theorem ref_beq_none {i : Nat} (h1 : 1 ≤ i) (hi : i < 2 ^ 61) : (ref i == NONE) = false := by
  simp [ref_ne_none h1 hi]

theorem inv_upd {m : Machine} (hm : Inv m) (val k forms aux syms pos : UInt64) :
    Inv { m with val := val, k := k, forms := forms, aux := aux, syms := syms, pos := pos } :=
  hm.of_eq rfl rfl rfl rfl rfl rfl

/-- The registers that `appendElem` writes: all others keep their values. -/
def AppRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val, forms := m'.forms, aux := m'.aux }

theorem PL.first {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {tw : UInt64}
    {td : Datum} {F : List Nat} (hp : PL h t w last ds tw td F) : ∃ i, Obj t w i := by
  cases hp with
  | one ho _ _ _ _ => exact ⟨_, ho⟩
  | cons ho _ _ _ => exact ⟨_, ho⟩

/-- The first cell of the program's data. -/
theorem appendElem_first {m : Machine} (hm : Inv m) (hf : m.free = NONE) (hc : m.top < m.cap)
    (hfo : m.forms = NONE) (w : UInt64) :
    appendElem m NONE w =
      { m with heap := m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w), w, NILV,
          0, 0⟩, top := m.top + 1, val := ref m.top.toNat, forms := ref m.top.toNat,
               aux := ref m.top.toNat } := by
  unfold appendElem
  simp only [beq_self_eq_true, ite_true, or_zero]
  rw [alloc_eq hm hf hc]
  simp only [hfo, beq_self_eq_true, ite_true]

/-- A later cell of the program's data, after the last cell `k`. -/
theorem appendElem_next {m : Machine} (hm : Inv m) (hf : m.free = NONE) (hc : m.top < m.cap)
    (hfo : m.forms ≠ NONE) {k : Nat} (hk : m.aux = ref k) (hk61 : k < 2 ^ 61) (w : UInt64) :
    appendElem m NONE w =
      { m with heap := (m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w), w, NILV,
          0, 0⟩).set! k ⟨(m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w), w,
          NILV, 0, 0⟩)[k]!.kind, (m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w),
          w, NILV, 0, 0⟩)[k]!.a, ref m.top.toNat, (m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0
          (datumLoc m.heap m.tloc w), w, NILV, 0, 0⟩)[k]!.c, (m.heap.set! m.top.toNat
          ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w), w, NILV, 0, 0⟩)[k]!.d⟩,
               top := m.top + 1, val := ref m.top.toNat, aux := ref m.top.toNat } := by
  unfold appendElem
  simp only [beq_self_eq_true, ite_true, or_zero]
  rw [alloc_eq hm hf hc]
  have : (m.forms == NONE) = false := by simp [hfo]
  simp only [this, Bool.false_eq_true, ite_false]
  rw [hk, setB_eq _ hk61]

/-- A failed allocation of a cell of the program's data. -/
theorem appendElem_none_full {m0 m : Machine} (hm : Inv m) (hf : m.free = NONE)
    (hc : ¬ m.top < m.cap) (hl : m.status = 0) (hr : ReadRegs m0 m) (w : UInt64) :
    Spent m0 (appendElem m NONE w) := by
  unfold appendElem
  simp only [beq_self_eq_true, ite_true, or_zero]
  have hs := Spent.of_alloc hm hr hf hc hl (mkKind K_PAIR 0 (datumLoc m.heap m.tloc w)) w NILV 0 0
  generalize allocSlot m (mkKind K_PAIR 0 (datumLoc m.heap m.tloc w)) w NILV 0 0 = M at hs ⊢
  have h2 : Spent m0 (if (M.forms == NONE) = true then { M with forms := M.val }
      else setB M M.aux M.val) :=
    Spent.ite (fun _ => hs.upd M.val M.k M.val M.aux M.syms M.pos) (fun _ => hs.setB _ _)
  exact h2.upd _ _ _ _ _ _

theorem inv_alloc {m : Machine} (hm : Inv m) (hf : m.free = NONE) (hc : m.top < m.cap)
    {kind : UInt64} (hk : kind &&& MARKED = 0) (a b c d : UInt64) :
    Inv { m with heap := m.heap.set! m.top.toNat ⟨kind, a, b, c, d⟩, val := ref m.top.toNat,
                 top := m.top + 1 } := by
  have := allocSlot_inv hm hk a b c d
  rwa [alloc_eq hm hf hc] at this

/-- A write of a slot below `top` that keeps its kind keeps the shape. -/
theorem inv_write {m : Machine} (hm : Inv m) (hf : m.free = NONE) {k : Nat} (hk : k < m.top.toNat)
    (s : Slot) (hs : s.kind = (m.heap[k]!).kind) : Inv { m with heap := m.heap.set! k s } :=
  inv_set hm (by rw [hm.freeSlots_nil hf]; exact List.not_mem_nil) fun _ => by
    rw [hs]; exact hm.unmarked k hk

theorem pairKind_byte (l : UInt64) : kindByte (mkKind K_PAIR 0 l) = K_PAIR :=
  kindByte_mkKind (by decide) (by decide)

theorem pairKind_ne (l : UInt64) : kindByte (mkKind K_PAIR 0 l) ≠ 0 := by
  rw [pairKind_byte]; decide

theorem frameKind_byte (sub l : UInt64) (hs : sub < 256) : kindByte (mkKind K_FRAME sub l) = K_FRAME :=
  kindByte_mkKind (by decide) (by show sub.toNat < 65536; have : sub.toNat < 256 := hs; omega)

/-- `appendElem` on the program's data: the datum's fresh cell at `top` ends the data, or the
allocation fails. -/
theorem append_prog {m0 m : Machine} {prog : List Datum} {G : List Nat} {w : UInt64} {d : Datum}
    {Fd : List Nat} (hH : Holds m [] prog [] G) (hfl : Flight m w d Fd [] G)
    (hr : ReadRegs m0 m) :
    (m.top < m.cap ∧ Holds (appendElem m NONE w) [] (d :: prog) []
        (G ++ m.top.toNat :: (Fd ++ [])) ∧
      (appendElem m NONE w).top.toNat = m.top.toNat + 1 ∧ AppRegs m (appendElem m NONE w)) ∨
    (¬ m.top < m.cap ∧ Spent m0 (appendElem m NONE w)) := by
  have hm := hH.inv
  have hfree := hH.free
  by_cases hc : m.top < m.cap
  · left
    refine ⟨hc, ?_⟩
    obtain ⟨htop, hcap, h24⟩ := top_alloc hm hc
    have hkn := (holds_k_none hH).1
    set t := m.top.toNat with ht
    set s : Slot := ⟨mkKind K_PAIR 0 (datumLoc m.heap m.tloc w), w, NILV, 0, 0⟩ with hs
    have hsz : t < m.heap.size := by rw [hm.size]; exact hcap
    have hget : (m.heap.set! t s)[t]! = s := by rw [set_get hsz, ite_eq_left rfl]
    have e1 := Evo.alloc m.heap t s
    have hlt := hH.lt
    have hflt := hfl.lt
    have hinv1 := inv_alloc hm hfree hc (kind := mkKind K_PAIR 0 (datumLoc m.heap m.tloc w))
      (mkKind_and_marked (by decide) (by decide)) w NILV 0 0
    have hglob1 : Glob (m.heap.set! t s) (t + 1) m.syms :=
      hH.glob.tr (by omega) e1.keepsOther (fun i _ hi => e1.kind i hi) (fun i h1 h2 => by
        rw [show i = t by omega, hget]
        exact Or.inl (pairKind_byte _)) fun i hu hc => by
        rcases e1.changed hc with hc | hc
        · rw [show i = t by have := hu.2.1; omega]
          exact slotFixed_all hget (fixedKind_pair _)
            (Anchored.mono (fun _ => e1.used) (datumRep_anchored hfl.rep)) (anchored_nil _ _)
            (anchored_zero _ _) (anchored_zero _ _)
        · exact absurd hc List.not_mem_nil
    rcases hH.prog with ⟨hnil, hforms, hG⟩ | hpl
    · have hprog : prog = [] := List.reverse_eq_nil_iff.mp hnil
      subst hprog hG
      obtain ⟨hd1, hfd1⟩ := datumRep_tr e1.keepsOther (by omega : t ≤ t + 1) hfl.rep
        (e1.keepOn (fun i hi => (hflt i (by rw [← hfl.foot]; exact hi)).2)
          (fun _ _ h => List.not_mem_nil h))
      rw [hfl.foot] at hfd1
      rw [appendElem_first hm hfree hc hforms]
      refine ⟨⟨hinv1.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hfree, ?_, Or.inr ?_, ?_, ?_⟩,
        htop, rfl⟩
      · show FrRep _ _ m.k [] []
        rw [hkn]; exact .nil
      · show PL (m.heap.set! t s) (m.top + 1).toNat (ref t) (ref t) [d] NILV .nil _
        rw [htop, List.nil_append, ← hfd1]
        exact LRep.single (by have := hm.top_pos; omega) (by omega) h24 hget hd1
      · rw [List.nil_append, List.nil_append, List.append_nil]
        exact nodup_fresh (by have := hfl.nodup; simpa using this) fun x hx => (hflt x hx).2
      · show Glob (m.heap.set! t s) (m.top + 1).toNat m.syms
        rw [htop]; exact hglob1
    · obtain ⟨k, n, hok, hkk, hkb, hkm⟩ := hpl.last
      have hfne : m.forms ≠ NONE := by
        obtain ⟨i, ho⟩ := hpl.first
        rw [ho.1]; exact ref_ne_none ho.2.1 ho.lt
      rw [appendElem_next hm hfree hc hfne hok.1 hok.lt]
      have hkt : k < t := hok.2.2.1
      have hgk : (m.heap.set! t s)[k]! = m.heap[k]! := by rw [set_get hsz, ite_eq_right (by omega)]
      set s2 : Slot := ⟨((m.heap.set! t s)[k]!).kind, ((m.heap.set! t s)[k]!).a, ref t,
        ((m.heap.set! t s)[k]!).c, ((m.heap.set! t s)[k]!).d⟩ with hs2
      have e2 := Evo.write (m.heap.set! t s) (t + 1) (j := k) s2 rfl fun _ => by
        rw [hgk, hkk]; exact Or.inl (pairKind_byte _)
      have e12 := e1.trans e2
      have hsz2 : k < (m.heap.set! t s).size := by simp; omega
      have hget2 : ∀ i, ((m.heap.set! t s).set! k s2)[i]! =
          if i = k then s2 else (m.heap.set! t s)[i]! := fun i => set_get hsz2 s2 i
      have hko := e12.keepsOther
      have hG := hpl.foot_lt
      have hnd := hH.nodup
      rw [List.nil_append] at hnd
      have hfnd := hfl.nodup
      simp only [List.append_nil] at hfnd
      obtain ⟨hd2, hfd2⟩ := datumRep_tr hko (by omega : t ≤ t + 1) hfl.rep
        (e12.keepOn (fun i hi => (hflt i (by rw [← hfl.foot]; exact hi)).2)
          (fun i hi hik => by
            simp only [List.nil_append, List.mem_singleton] at hik
            subst hik
            exact disj_of_nodup hfnd (by rw [← hfl.foot]; exact hi) hkm))
      rw [hfl.foot] at hfd2
      have hget2t : ((m.heap.set! t s).set! k s2)[t]! = s := by
        rw [hget2, ite_eq_right (by omega), hget]
      have hpl' := hpl.snoc hko (by omega : t ≤ t + 1) (r := t) (k := k)
        (by have := hm.top_pos; omega) (by omega) h24 hget2t hd2 (by rw [hget2, ite_eq_left rfl, hs2, hgk])
        hok hnd (fun i hi hik => by
          rw [hget2, ite_eq_right hik, set_get hsz, ite_eq_right (by have := (hG i hi).2; omega)])
      have hglob2 : Glob ((m.heap.set! t s).set! k s2) (t + 1) m.syms :=
        hglob1.tr le_rfl e2.keepsOther (fun i _ hi => e2.kind i hi) (fun i h1 h2 => by omega)
          fun i hu hc => by
          rcases e2.changed hc with hc | hc
          · have := hu.2.1; omega
          rw [List.mem_singleton.mp hc]
          exact SlotFixed.write4 (hglob1.fixed k (hglob1.used hok.2.1 (by omega))) (s := s2)
            (by rw [hget2, ite_eq_left rfl]) rfl (Or.inl rfl)
            (Or.inr (anchored_ref (by omega) (e2.used (hglob1.used (i := t)
              (by have := hm.top_pos; omega) (by omega)))))
            (Or.inl rfl) (Or.inl rfl) fun _ => e2.used
      refine ⟨⟨?_, hH.live, hfree, ?_, Or.inr ?_, ?_, ?_⟩, htop, rfl⟩
      · have := inv_write hinv1 hfree (k := k) (by show k < (m.top + 1).toNat; omega) s2 rfl
        exact this.of_eq rfl rfl rfl rfl rfl rfl
      · show FrRep _ _ m.k [] []
        rw [hkn]; exact .nil
      · show PL ((m.heap.set! t s).set! k s2) (m.top + 1).toNat m.forms (ref t)
          (List.reverse (d :: prog)) NILV .nil _
        rw [List.reverse_cons, htop, ← hfd2]
        exact hpl'
      · rw [List.nil_append, List.append_nil]
        refine nodup_tool (L := t :: (G ++ Fd)) (nodup_fresh ?_ fun x hx => ?_) fun x => ?_
        · have := hfl.nodup
          simp only [List.append_nil] at this
          exact (List.nodup_append_comm.mp this)
        · rcases List.mem_append.mp hx with hx | hx
          · exact (hG x hx).2
          · exact (hflt x hx).2
        · simp only [List.count_append, List.count_cons]
          omega
      · show Glob ((m.heap.set! t s).set! k s2) (m.top + 1).toNat m.syms
        rw [htop]; exact hglob2
  · exact Or.inr ⟨hc, appendElem_none_full hm hfree hc hH.live hr w⟩

/-- The first element of a frame's list: the frame's first and last pair become the fresh pair. -/
theorem appendElem_frame_first {m : Machine} (hm : Inv m) (hf : m.free = NONE) (hc : m.top < m.cap)
    (hmut : m.flags &&& MUTABLE = 0) {i : Nat} (hi1 : 1 ≤ i) (hi : i < 2 ^ 61)
    (hit : i < m.top.toNat) (hb : (m.heap[i]!).b = NONE) (w : UInt64) :
    appendElem m (ref i) w =
      { m with heap := ((m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (countOf (m.heap[i]!).kind), w, NILV,
          0, 0⟩).set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, ref m.top.toNat, (m.heap[i]!).c,
          (m.heap[i]!).d⟩).set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, ref m.top.toNat,
          ref m.top.toNat, (m.heap[i]!).d⟩, top := m.top + 1, val := ref m.top.toNat } := by
  have hsz : m.top.toNat < m.heap.size := by rw [hm.size]; exact hc
  have hit' : i ≠ m.top.toNat := by omega
  have hsz1 : i < (m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 (countOf (m.heap[i]!).kind), w, NILV,
      0, 0⟩).size := by simp; omega
  unfold appendElem
  simp only [ref_beq_none hi1 hi, Bool.false_eq_true, ite_false, frame_flag hmut]
  rw [alloc_eq hm hf hc]
  simp only [fb_ref _ hi, set_get hsz, ite_eq_right hit', hb, beq_self_eq_true, ite_true,
    slotAt_ref _ hi]
  rw [setB_eq _ hi, setC_eq _ hi]
  simp only [set_get hsz1, ite_true, set_get hsz, ite_eq_right hit']

/-- A later element of a frame's list: the last pair `k` and the frame's last pair refer to the
fresh pair. -/
theorem appendElem_frame_next {m : Machine} (hm : Inv m) (hf : m.free = NONE) (hc : m.top < m.cap)
    (hmut : m.flags &&& MUTABLE = 0) {i k : Nat} (hi1 : 1 ≤ i) (hi : i < 2 ^ 61)
    (hit : i < m.top.toNat) (hb : (m.heap[i]!).b ≠ NONE) (hk : (m.heap[i]!).c = ref k)
    (hk61 : k < 2 ^ 61) (hkt : k < m.top.toNat) (hik : i ≠ k) (w : UInt64) :
    appendElem m (ref i) w =
      { m with heap := (((m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).set! k
          ⟨(m.heap[k]!).kind, (m.heap[k]!).a, ref m.top.toNat, (m.heap[k]!).c, (m.heap[k]!).d⟩).set! i
          ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b, ref m.top.toNat, (m.heap[i]!).d⟩),
               top := m.top + 1, val := ref m.top.toNat } := by
  have hsz : m.top.toNat < m.heap.size := by rw [hm.size]; exact hc
  have hit' : i ≠ m.top.toNat := by omega
  have hkt' : k ≠ m.top.toNat := by omega
  have hsz1 : k < (m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).size := by
    simp; omega
  have hsz2 : i < ((m.heap.set! m.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).set! k
      ⟨(m.heap[k]!).kind, (m.heap[k]!).a, ref m.top.toNat, (m.heap[k]!).c, (m.heap[k]!).d⟩).size := by
    simp; omega
  have hbn : ((m.heap[i]!).b == NONE) = false := by simp [hb]
  unfold appendElem
  simp only [ref_beq_none hi1 hi, Bool.false_eq_true, ite_false, frame_flag hmut, fb_ref _ hi, hbn]
  rw [alloc_eq hm hf hc]
  simp only [fc_ref _ hi, set_get hsz, ite_eq_right hit', hbn, Bool.false_eq_true,
    ite_false, hk]
  rw [setB_eq _ hk61, setC_eq _ hi]
  simp only [set_get hsz1, set_get hsz, ite_eq_right hit', ite_eq_right hkt', ite_eq_right hik]

/-- A failed allocation of a pair of a frame's list. -/
theorem appendElem_frame_full {m0 m : Machine} (hm : Inv m) (hf : m.free = NONE)
    (hc : ¬ m.top < m.cap) (hl : m.status = 0) (hr : ReadRegs m0 m) (fr w : UInt64) :
    Spent m0 (appendElem m fr w) := by
  unfold appendElem
  by_cases hn : (fr == NONE) = true
  · simp only [hn, ite_true]
    have hs := Spent.of_alloc hm hr hf hc hl (mkKind K_PAIR 0 (datumLoc m.heap m.tloc w) ||| 0)
      w NILV 0 0
    generalize allocSlot m (mkKind K_PAIR 0 (datumLoc m.heap m.tloc w) ||| 0) w NILV 0 0 = M at hs ⊢
    have h2 : Spent m0 (if (M.forms == NONE) = true then { M with forms := M.val }
        else setB M M.aux M.val) :=
      Spent.ite (fun _ => hs.upd M.val M.k M.val M.aux M.syms M.pos) (fun _ => hs.setB _ _)
    exact h2.upd _ _ _ _ _ _
  · simp only [hn, Bool.false_eq_true, ite_false]
    generalize (if (fb m.heap fr == NONE) = true then countOf (slotAt m.heap fr).kind else 0) = l
    have hs := Spent.of_alloc hm hr hf hc hl (mkKind K_PAIR 0 l ||| (m.flags &&& MUTABLE)) w NILV 0 0
    generalize allocSlot m (mkKind K_PAIR 0 l ||| (m.flags &&& MUTABLE)) w NILV 0 0 = M at hs ⊢
    exact (Spent.ite (fun _ => hs.setB _ _) (fun _ => hs.setB _ _)).setC _ _

/-! ## The registers of `deliver` -/

/-- The registers that `deliver` writes: all others keep their values. -/
def DRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val, k := m'.k, forms := m'.forms,
                aux := m'.aux }

theorem DRegs.trans {m m' m'' : Machine} (h1 : DRegs m m') (h2 : DRegs m' m'') : DRegs m m'' := by
  cases m; cases m'; cases m''
  simp only [DRegs, Machine.mk.injEq] at h1 h2 ⊢
  simp_all

theorem DRegs.readRegs {m m' : Machine} (h : DRegs m m') : ReadRegs m m' := by
  unfold DRegs at h; unfold ReadRegs; rw [h]

theorem DRegs.pos {m m' : Machine} (h : DRegs m m') : m'.pos = m.pos := by rw [h]
theorem DRegs.mode {m m' : Machine} (h : DRegs m m') : m'.mode = m.mode := by rw [h]
theorem DRegs.syms {m m' : Machine} (h : DRegs m m') : m'.syms = m.syms := by rw [h]
theorem DRegs.status {m m' : Machine} (h : DRegs m m') : m'.status = m.status := by rw [h]
theorem DRegs.free {m m' : Machine} (h : DRegs m m') : m'.free = m.free := by rw [h]
theorem DRegs.flags {m m' : Machine} (h : DRegs m m') : m'.flags = m.flags := by rw [h]
theorem DRegs.cap {m m' : Machine} (h : DRegs m m') : m'.cap = m.cap := by rw [h]

theorem AppRegs.dregs {m m' : Machine} (h : AppRegs m m') (hk : m'.k = m.k) : DRegs m m' := by
  unfold AppRegs at h; unfold DRegs; rw [hk]; exact h

/-- The registers of an allocation: all others keep their values. -/
def PRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val }

theorem PRegs.dregs {m m' : Machine} (h : PRegs m m') : DRegs m m' := by
  unfold PRegs at h; unfold DRegs; rw [h]

/-- An element appended to the list of the frame at slot `i`: the frame keeps its kind and its
fields `a` and `d`, and its list gains the datum `d` in a fresh pair at `top`. -/
theorem frame_push {m : Machine} {i : Nat} {ds : List Datum} {Gf F2 G Fd : List Nat} {w : UInt64}
    {d : Datum} (hm : Inv m) (hfree : m.free = NONE) (hc : m.top < m.cap)
    (hmut : m.flags &&& MUTABLE = 0) (ho : Obj m.top.toNat (ref i) i)
    (hkf : kindByte (m.heap[i]!).kind = K_FRAME)
    (hl : LRep m.heap m.top.toNat (m.heap[i]!).b (m.heap[i]!).c ds Gf)
    (hglob : Glob m.heap m.top.toNat m.syms) (hd : DatumRep m.heap m.top.toNat w d)
    (hfd : footList m.heap w d = Fd) (hnd : (Fd ++ (i :: (Gf ++ F2)) ++ G).Nodup)
    (hall : ∀ x ∈ F2 ++ G, x < m.top.toNat) :
    Inv (appendElem m (ref i) w) ∧ PRegs m (appendElem m (ref i) w) ∧
      (appendElem m (ref i) w).top.toNat = m.top.toNat + 1 ∧
      Glob (appendElem m (ref i) w).heap (m.top.toNat + 1) m.syms ∧
      ((appendElem m (ref i) w).heap[i]!).kind = (m.heap[i]!).kind ∧
      ((appendElem m (ref i) w).heap[i]!).a = (m.heap[i]!).a ∧
      ((appendElem m (ref i) w).heap[i]!).d = (m.heap[i]!).d ∧
      LRep (appendElem m (ref i) w).heap (m.top.toNat + 1) ((appendElem m (ref i) w).heap[i]!).b
        ((appendElem m (ref i) w).heap[i]!).c (ds ++ [d]) (Gf ++ m.top.toNat :: (Fd ++ [])) ∧
      (∀ x ∈ F2 ++ G, (appendElem m (ref i) w).heap[x]! = m.heap[x]!) ∧
      KeepsOther m.heap m.top.toNat (appendElem m (ref i) w).heap := by
  obtain ⟨htop, hcap, h24⟩ := top_alloc hm hc
  set t := m.top.toNat with ht
  have hsz : t < m.heap.size := by rw [hm.size]; exact hcap
  have hit : i < t := ho.2.2.1
  have hi1 : 1 ≤ i := ho.2.1
  have hflt : ∀ x ∈ Fd, 1 ≤ x ∧ x < t := by rw [← hfd]; exact datumRep_foot_lt hd
  have hnd' := List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  rcases hl with ⟨hnil, hb, hG⟩ | hpl
  · subst hnil hG
    rw [appendElem_frame_first hm hfree hc hmut hi1 ho.lt hit hb]
    set s : Slot := ⟨mkKind K_PAIR 0 (countOf (m.heap[i]!).kind), w, NILV, 0, 0⟩ with hs
    set X : Slot := ⟨(m.heap[i]!).kind, (m.heap[i]!).a, ref t, (m.heap[i]!).c, (m.heap[i]!).d⟩
    set Y : Slot := ⟨(m.heap[i]!).kind, (m.heap[i]!).a, ref t, ref t, (m.heap[i]!).d⟩ with hY
    have e1 := Evo.alloc m.heap t s
    have hgi1 : (m.heap.set! t s)[i]! = m.heap[i]! := by rw [set_get hsz, ite_eq_right (by omega)]
    have e2 := Evo.write (m.heap.set! t s) (t + 1) (j := i) X (by rw [hgi1]) fun _ => by
      rw [hgi1]; exact Or.inr hkf
    have hsz1 : i < (m.heap.set! t s).size := by simp; omega
    have hgi2 : ((m.heap.set! t s).set! i X)[i]! = X := by rw [set_get hsz1, ite_eq_left rfl]
    have e3 := Evo.write ((m.heap.set! t s).set! i X) (t + 1) (j := i) Y (by rw [hgi2]) fun _ => by
      rw [hgi2]; exact Or.inr hkf
    have e := (e1.trans e2).trans e3
    have hsz2 : i < ((m.heap.set! t s).set! i X).size := by simp; omega
    have hget : ∀ x, (((m.heap.set! t s).set! i X).set! i Y)[x]! =
        if x = i then Y else if x = t then s else m.heap[x]! := by
      intro x
      rw [set_get hsz2, set_get hsz1, set_get hsz]
      by_cases h1 : x = i
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
    have hko := e.keepsOther
    have hWd : ∀ x ∈ Fd, x ∉ [] ++ [i] ++ [i] := by
      intro x hx hw
      simp only [List.nil_append, List.mem_append, List.mem_singleton, or_self] at hw
      subst hw
      exact disj_of_nodup (List.nodup_append.mp hnd).1 hx (List.mem_cons_self ..)
    obtain ⟨hd', hfd'⟩ := datumRep_tr hko (by omega : t ≤ t + 1) hd
      (e.keepOn (fun x hx => (hflt x (by rw [← hfd]; exact hx)).2)
        fun x hx => hWd x (by rw [← hfd]; exact hx))
    rw [hfd] at hfd'
    have hgt : (((m.heap.set! t s).set! i X).set! i Y)[t]! = s := by
      rw [hget, ite_eq_right (by omega), ite_eq_left rfl]
    have hgi : (((m.heap.set! t s).set! i X).set! i Y)[i]! = Y := by rw [hget, ite_eq_left rfl]
    have hinv1 := inv_alloc hm hfree hc (kind := mkKind K_PAIR 0 (countOf (m.heap[i]!).kind))
      (mkKind_and_marked (by decide) (by decide)) w NILV 0 0
    have hinv2 := inv_write hinv1 hfree (k := i) (by show i < (m.top + 1).toNat; omega) X
      (by show (m.heap[i]!).kind = ((m.heap.set! t s)[i]!).kind; rw [hgi1])
    have hinv3 := inv_write hinv2 hfree (k := i) (by show i < (m.top + 1).toNat; omega) Y
      (by show (m.heap[i]!).kind = (((m.heap.set! t s).set! i X)[i]!).kind; rw [hgi2])
    refine ⟨hinv3.of_eq rfl rfl rfl rfl rfl rfl, rfl, htop, ?_, by rw [hgi], by rw [hgi],
      by rw [hgi], Or.inr ?_, fun x hx => ?_, hko⟩
    · have hut : Used (((m.heap.set! t s).set! i X).set! i Y) (t + 1) t :=
        ⟨by omega, by omega, by rw [hgt]; exact pairKind_ne _⟩
      refine hglob.tr (by omega) hko (fun x _ hx => e.kind x hx) (fun x h1 h2 => by
        rw [show x = t by omega, hgt]; exact Or.inl (pairKind_byte _)) fun x hu hc => ?_
      rcases e.changed hc with hc | hc
      · rw [show x = t by have := hu.2.1; omega]
        exact slotFixed_all hgt (fixedKind_pair _)
          (Anchored.mono (fun _ => e.used) (datumRep_anchored hd)) (anchored_nil _ _)
          (anchored_zero _ _) (anchored_zero _ _)
      have hxi : x = i := by simpa using hc
      rw [hxi]
      exact SlotFixed.write4 (hglob.fixed i (hglob.used hi1 hit)) hgi rfl (Or.inl rfl)
        (Or.inr (anchored_ref (by omega) hut)) (Or.inr (anchored_ref (by omega) hut)) (Or.inl rfl)
        fun _ => e.used
    · rw [hgi, List.nil_append, ← hfd']
      exact LRep.single (by omega) (by omega) h24 hgt hd'
    · have hxt := hall x hx
      have hxi : x ≠ i := by
        rintro rfl
        rcases List.mem_append.mp hx with hx | hx
        · exact hnd'.1 (List.mem_append_right _ hx)
        · exact disj_of_nodup hnd (List.mem_append_right _ (List.mem_cons_self ..)) hx
      rw [hget, ite_eq_right hxi, ite_eq_right (by omega)]
  · obtain ⟨k, n, hok, hkk, hkb, hkm⟩ := hpl.last
    obtain ⟨j0, hoj⟩ := hpl.first
    have hbne : (m.heap[i]!).b ≠ NONE := by rw [hoj.1]; exact ref_ne_none hoj.2.1 hoj.lt
    have hkt : k < t := hok.2.2.1
    have hik : i ≠ k := fun e => by subst e; exact hnd'.1 (List.mem_append_left _ hkm)
    rw [appendElem_frame_next hm hfree hc hmut hi1 ho.lt hit hbne hok.1 hok.lt hkt hik]
    set s : Slot := ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩ with hs
    set X : Slot := ⟨(m.heap[k]!).kind, (m.heap[k]!).a, ref t, (m.heap[k]!).c, (m.heap[k]!).d⟩
      with hX
    set Y : Slot := ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b, ref t, (m.heap[i]!).d⟩
      with hY
    have e1 := Evo.alloc m.heap t s
    have hgk1 : (m.heap.set! t s)[k]! = m.heap[k]! := by rw [set_get hsz, ite_eq_right (by omega)]
    have hgi1 : (m.heap.set! t s)[i]! = m.heap[i]! := by rw [set_get hsz, ite_eq_right (by omega)]
    have e2 := Evo.write (m.heap.set! t s) (t + 1) (j := k) X (by rw [hgk1]) fun _ => by
      rw [hgk1, hkk]; exact Or.inl (pairKind_byte _)
    have hsz1 : k < (m.heap.set! t s).size := by simp; omega
    have hsz2 : i < ((m.heap.set! t s).set! k X).size := by simp; omega
    have hgi2 : ((m.heap.set! t s).set! k X)[i]! = m.heap[i]! := by
      rw [set_get hsz1, ite_eq_right hik, hgi1]
    have e3 := Evo.write ((m.heap.set! t s).set! k X) (t + 1) (j := i) Y (by rw [hgi2]) fun _ => by
      rw [hgi2]; exact Or.inr hkf
    have e := (e1.trans e2).trans e3
    have hget : ∀ x, (((m.heap.set! t s).set! k X).set! i Y)[x]! =
        if x = i then Y else if x = k then X else if x = t then s else m.heap[x]! := by
      intro x
      rw [set_get hsz2, set_get hsz1, set_get hsz]
    have hko := e.keepsOther
    have hnd1 := (List.nodup_append.mp hnd).1
    have hWd : ∀ x ∈ Fd, x ∉ [] ++ [k] ++ [i] := by
      intro x hx hw
      simp only [List.nil_append, List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact disj_of_nodup hnd1 hx (List.mem_cons_of_mem _ (List.mem_append_left _ hkm))
      · exact disj_of_nodup hnd1 hx (List.mem_cons_self ..)
    obtain ⟨hd', hfd'⟩ := datumRep_tr hko (by omega : t ≤ t + 1) hd
      (e.keepOn (fun x hx => (hflt x (by rw [← hfd]; exact hx)).2)
        fun x hx => hWd x (by rw [← hfd]; exact hx))
    rw [hfd] at hfd'
    have hgt : (((m.heap.set! t s).set! k X).set! i Y)[t]! = s := by
      rw [hget, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have hgi : (((m.heap.set! t s).set! k X).set! i Y)[i]! = Y := by rw [hget, ite_eq_left rfl]
    have hgk : (((m.heap.set! t s).set! k X).set! i Y)[k]! = X := by
      rw [hget, ite_eq_right (Ne.symm hik), ite_eq_left rfl]
    have hinv1 := inv_alloc hm hfree hc (kind := mkKind K_PAIR 0 0)
      (mkKind_and_marked (by decide) (by decide)) w NILV 0 0
    have hinv2 := inv_write hinv1 hfree (k := k) (by show k < (m.top + 1).toNat; omega) X
      (by show (m.heap[k]!).kind = ((m.heap.set! t s)[k]!).kind; rw [hgk1])
    have hinv3 := inv_write hinv2 hfree (k := i) (by show i < (m.top + 1).toNat; omega) Y
      (by show (m.heap[i]!).kind = (((m.heap.set! t s).set! k X)[i]!).kind; rw [hgi2])
    have hGlt := hpl.foot_lt
    refine ⟨hinv3.of_eq rfl rfl rfl rfl rfl rfl, rfl, htop, ?_, by rw [hgi], by rw [hgi],
      by rw [hgi], Or.inr ?_, fun x hx => ?_, hko⟩
    · have hut : Used (((m.heap.set! t s).set! k X).set! i Y) (t + 1) t :=
        ⟨by omega, by omega, by rw [hgt]; exact pairKind_ne _⟩
      refine hglob.tr (by omega) hko (fun x _ hx => e.kind x hx) (fun x h1 h2 => by
        rw [show x = t by omega, hgt]; exact Or.inl (pairKind_byte _)) fun x hu hc => ?_
      rcases e.changed hc with hc | hc
      · rw [show x = t by have := hu.2.1; omega]
        exact slotFixed_all hgt (fixedKind_pair _)
          (Anchored.mono (fun _ => e.used) (datumRep_anchored hd)) (anchored_nil _ _)
          (anchored_zero _ _) (anchored_zero _ _)
      have hxki : x = k ∨ x = i := by simpa using hc
      rcases hxki with ex | ex <;> rw [ex]
      · exact SlotFixed.write4 (hglob.fixed k (hglob.used hok.2.1 hkt)) hgk rfl (Or.inl rfl)
          (Or.inr (anchored_ref (by omega) hut)) (Or.inl rfl) (Or.inl rfl) fun _ => e.used
      · exact SlotFixed.write4 (hglob.fixed i (hglob.used hi1 hit)) hgi rfl (Or.inl rfl)
          (Or.inl rfl) (Or.inr (anchored_ref (by omega) hut)) (Or.inl rfl) fun _ => e.used
    · rw [hgi, ← hfd']
      have hGnd : Gf.Nodup := (List.nodup_append.mp hnd'.2).1
      exact hpl.snoc hko (by omega) (r := t) (k := k) (by omega) (by omega) h24 hgt hd'
        (by rw [hgk]) hok hGnd fun x hx hxk => by
          have hxi : x ≠ i := fun e => by subst e; exact hnd'.1 (List.mem_append_left _ hx)
          rw [hget, ite_eq_right hxi, ite_eq_right hxk, ite_eq_right (by have := (hGlt x hx).2; omega)]
    · have hxt := hall x hx
      have hxi : x ≠ i := by
        rintro rfl
        rcases List.mem_append.mp hx with hx | hx
        · exact hnd'.1 (List.mem_append_right _ hx)
        · exact disj_of_nodup hnd (List.mem_append_right _ (List.mem_cons_self ..)) hx
      have hxk : x ≠ k := by
        rintro rfl
        rcases List.mem_append.mp hx with hx | hx
        · exact disj_of_nodup hnd'.2 hkm hx
        · exact disj_of_nodup hnd (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hkm))) hx
      rw [hget, ite_eq_right hxi, ite_eq_right hxk, ite_eq_right (by omega)]

/-- The datum after the dot of the list of the frame at slot `i`: the last pair's cdr holds it,
and the frame's state becomes 2. -/
theorem frame_setTail {m : Machine} {i : Nat} {ds : List Datum} {Gf F2 G Fd : List Nat}
    {w : UInt64} {d : Datum} (hm : Inv m) (hfree : m.free = NONE) (ho : Obj m.top.toNat (ref i) i)
    (hkf : kindByte (m.heap[i]!).kind = K_FRAME)
    (hpl : PL m.heap m.top.toNat (m.heap[i]!).b (m.heap[i]!).c ds NILV .nil Gf)
    (hglob : Glob m.heap m.top.toNat m.syms) (hd : DatumRep m.heap m.top.toNat w d)
    (hfd : footList m.heap w d = Fd) (hnd : (Fd ++ (i :: (Gf ++ F2)) ++ G).Nodup) :
    let m' := setD (setB m (fc m.heap (ref i)) w) (ref i) 2
    Inv m' ∧ m' = { m with heap := m'.heap } ∧ Glob m'.heap m.top.toNat m.syms ∧
      (m'.heap[i]!).kind = (m.heap[i]!).kind ∧ (m'.heap[i]!).a = (m.heap[i]!).a ∧
      (m'.heap[i]!).d = 2 ∧ PL m'.heap m.top.toNat (m'.heap[i]!).b (m'.heap[i]!).c ds w d (Gf ++ Fd) ∧
      (∀ x ∈ F2 ++ G, m'.heap[x]! = m.heap[x]!) ∧ KeepsOther m.heap m.top.toNat m'.heap := by
  intro m'
  set t := m.top.toNat with ht
  have hit : i < t := ho.2.2.1
  have hnd' := List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  obtain ⟨k, n, hok, hkk, hkb, hkm⟩ := hpl.last
  have hkt : k < t := hok.2.2.1
  have hik : i ≠ k := fun e => by subst e; exact hnd'.1 (List.mem_append_left _ hkm)
  have hsz : ∀ x, x < t → x < m.heap.size := fun x hx => by
    have := hm.size; have := hm.top_le; omega
  set X : Slot := ⟨(m.heap[k]!).kind, (m.heap[k]!).a, w, (m.heap[k]!).c, (m.heap[k]!).d⟩ with hX
  set Y : Slot := ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b, (m.heap[i]!).c, 2⟩ with hY
  have hgi1 : (m.heap.set! k X)[i]! = m.heap[i]! := by rw [set_get (hsz k hkt), ite_eq_right hik]
  have hm' : m' = { m with heap := (m.heap.set! k X).set! i Y } := by
    show setD (setB m (fc m.heap (ref i)) w) (ref i) 2 = _
    rw [fc_ref _ ho.lt, hok.1, setB_eq _ hok.lt, setD_eq _ ho.lt]
    show { m with heap := (m.heap.set! k X).set! i ⟨((m.heap.set! k X)[i]!).kind,
      ((m.heap.set! k X)[i]!).a, ((m.heap.set! k X)[i]!).b, ((m.heap.set! k X)[i]!).c, 2⟩ } = _
    rw [hgi1]
  have e2 := Evo.write m.heap t (j := k) X rfl fun _ => by rw [hkk]; exact Or.inl (pairKind_byte _)
  have e3 := Evo.write (m.heap.set! k X) t (j := i) Y (by rw [hgi1]) fun _ => by
    rw [hgi1]; exact Or.inr hkf
  have e := e2.trans e3
  have hsz1 : i < (m.heap.set! k X).size := by simp; exact hsz i hit
  have hget : ∀ x, ((m.heap.set! k X).set! i Y)[x]! =
      if x = i then Y else if x = k then X else m.heap[x]! := by
    intro x
    rw [set_get hsz1, set_get (hsz k hkt)]
  have hko := e.keepsOther
  have hnd1 := (List.nodup_append.mp hnd).1
  have hWd : ∀ x ∈ Fd, x ∉ [k] ++ [i] := by
    intro x hx hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact disj_of_nodup hnd1 hx (List.mem_cons_of_mem _ (List.mem_append_left _ hkm))
    · exact disj_of_nodup hnd1 hx (List.mem_cons_self ..)
  have hflt : ∀ x ∈ Fd, 1 ≤ x ∧ x < t := by rw [← hfd]; exact datumRep_foot_lt hd
  obtain ⟨hd', hfd'⟩ := datumRep_tr hko le_rfl hd
    (e.keepOn (fun x hx => (hflt x (by rw [← hfd]; exact hx)).2)
      fun x hx => hWd x (by rw [← hfd]; exact hx))
  rw [hfd] at hfd'
  have hgi : ((m.heap.set! k X).set! i Y)[i]! = Y := by rw [hget, ite_eq_left rfl]
  have hgk : ((m.heap.set! k X).set! i Y)[k]! = X := by
    rw [hget, ite_eq_right (Ne.symm hik), ite_eq_left rfl]
  have hGlt := hpl.foot_lt
  have hinv2 := inv_write hm hfree (k := k) hkt X rfl
  have hinv3 := inv_write hinv2 hfree (k := i) hit Y
    (by show (m.heap[i]!).kind = ((m.heap.set! k X)[i]!).kind; rw [hgi1])
  rw [hm']
  refine ⟨hinv3.of_eq rfl rfl rfl rfl rfl rfl, rfl, ?_, by show _ = _; rw [hgi],
    by show _ = _; rw [hgi], by show _ = _; rw [hgi], ?_, fun x hx => ?_, hko⟩
  · refine hglob.tr le_rfl hko (fun x _ hx => e.kind x hx) (fun x h1 h2 => by omega)
      fun x hu hc => ?_
    rcases e.changed hc with hc | hc
    · have := hu.2.1; omega
    have hxki : x = k ∨ x = i := by simpa using hc
    rcases hxki with ex | ex <;> rw [ex]
    · exact SlotFixed.write4 (hglob.fixed k (hglob.used hok.2.1 hkt)) hgk rfl (Or.inl rfl)
        (Or.inr (Anchored.mono (fun _ => e.used) (datumRep_anchored hd))) (Or.inl rfl) (Or.inl rfl)
        fun _ => e.used
    · exact SlotFixed.write4 (hglob.fixed i (hglob.used ho.2.1 hit)) hgi rfl (Or.inl rfl)
        (Or.inl rfl) (Or.inl rfl) (Or.inr (anchored_tag (w := 2) _ _ (by decide)))
        fun _ => e.used
  · show PL ((m.heap.set! k X).set! i Y) t (((m.heap.set! k X).set! i Y)[i]!).b
      (((m.heap.set! k X).set! i Y)[i]!).c ds w d (Gf ++ Fd)
    rw [hgi, ← hfd']
    have hGnd : Gf.Nodup := (List.nodup_append.mp hnd'.2).1
    exact hpl.setTail hko le_rfl hd' (by rw [hgk]) hok hGnd fun x hx hxk => by
      have hxi : x ≠ i := fun e => by subst e; exact hnd'.1 (List.mem_append_left _ hx)
      rw [hget, ite_eq_right hxi, ite_eq_right hxk]
  · show ((m.heap.set! k X).set! i Y)[x]! = m.heap[x]!
    have hxi : x ≠ i := by
      rintro rfl
      rcases List.mem_append.mp hx with hx | hx
      · exact hnd'.1 (List.mem_append_right _ hx)
      · exact disj_of_nodup hnd (List.mem_append_right _ (List.mem_cons_self ..)) hx
    have hxk : x ≠ k := by
      rintro rfl
      rcases List.mem_append.mp hx with hx | hx
      · exact disj_of_nodup hnd'.2 hkm hx
      · exact disj_of_nodup hnd (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hkm))) hx
    rw [hget, ite_eq_right hxi, ite_eq_right hxk]

/-! ## The abbreviation frames -/

/-- The condition of the loop of `deliver`: an abbreviation frame on top. -/
def abbCond (st : Machine × UInt64) : Bool :=
  st.1.status == 0 && st.1.k != NONE && subAt st.1.heap st.1.k == R_ABBREV

/-- The step of the loop of `deliver`: the list of the abbreviation's symbol and the datum. -/
def abbBody (flag : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let fr := st.1.k
  let l := countOf (slotAt st.1.heap fr).kind
  let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| flag) st.2 NILV 0 0
  let m := allocSlot m (mkKind K_PAIR 0 l ||| flag) (fb m.heap fr) m.val 0 0
  let next := fa m.heap fr
  let v := m.val
  ({ m with k := next }, v)

/-- The end of `deliver` after the abbreviation frames. -/
def deliverEnd (st : Machine × UInt64) : Machine :=
  let m := st.1
  let fr := m.k
  if fr != NONE && subAt m.heap fr == R_LIST && fd m.heap fr == 1 then
    setD (setB m (fc m.heap fr) st.2) fr 2
  else if fr != NONE && subAt m.heap fr == R_BASE then baseDeliver m fr st.2
  else appendElem m fr st.2

theorem deliver_eq (m : Machine) (d : UInt64) :
    deliver m d = deliverEnd (LeanExe.repeatWhile m.cap (m, d) abbCond
      (abbBody (m.flags &&& MUTABLE))) := rfl

theorem FrRep.inv_abb {h : Array Slot} {t : Nat} {w : UInt64} {s : String} {K : List RF}
    {F : List Nat} (hr : FrRep h t w (.abb s :: K) F) :
    ∃ i n F', Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME R_ABBREV n ∧
      SymObj h t (h[i]!).b (Demos.Scheme.Semantics.bytes s) ∧ FrRep h t (h[i]!).a K F' ∧
      F = i :: F' := by
  cases hr with
  | abb ho hk hs hr => exact ⟨_, _, _, ho, hk, hs, hr, rfl⟩

theorem abbBody_ok {M : Machine} (hm : Inv M) (hf : M.free = NONE) {i : Nat} (hk : M.k = ref i)
    (hi : i < M.top.toNat) (hc : M.top.toNat + 2 ≤ M.cap.toNat) (w : UInt64) :
    abbBody 0 (M, w) =
      ({ M with heap := ((M.heap.set! M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).set!
          (M.top.toNat + 1) ⟨mkKind K_PAIR 0 (countOf (M.heap[i]!).kind), (M.heap[i]!).b,
            ref M.top.toNat, 0, 0⟩),
                val := ref (M.top.toNat + 1), top := M.top + 1 + 1, k := (M.heap[i]!).a },
        ref (M.top.toNat + 1)) := by
  have hcap := hm.cap_le
  have hi61 : i < 2 ^ 61 := by omega
  have hc1 : M.top < M.cap := by rw [UInt64.lt_iff_toNat_lt]; omega
  have ht1 : (M.top + 1).toNat = M.top.toNat + 1 := top_succ_toNat hm hc1
  have hsz : M.top.toNat < M.heap.size := by rw [hm.size]; omega
  have hsz1 : i < (M.heap.set! M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).size := by simp; omega
  have hinv1 := inv_alloc hm hf hc1 (kind := mkKind K_PAIR 0 0)
    (mkKind_and_marked (by decide) (by decide)) w NILV 0 0
  have hc2 : M.top + 1 < M.cap := by rw [UInt64.lt_iff_toNat_lt, ht1]; omega
  unfold abbBody
  simp only [or_zero, hk, slotAt_ref _ hi61, fb_ref _ hi61, fa_ref _ hi61]
  rw [alloc_eq hm hf hc1, alloc_eq hinv1 hf hc2]
  simp only [ht1]
  have hsz2 : M.top.toNat + 1 < (M.heap.set! M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩).size := by
    have := hm.size; simp; omega
  have hi1 : i ≠ M.top.toNat := by omega
  have hi2 : i ≠ M.top.toNat + 1 := by omega
  rw [set_get hsz2, ite_eq_right hi2, set_get hsz, ite_eq_right hi1]

/-- One abbreviation frame closed: two fresh pairs hold the list of its symbol and the datum, and
the frame below is on top. -/
theorem abb_step {m0 M : Machine} {s : String} {K : List RF} {prog : List Datum}
    {F G Fd : List Nat} {w : UInt64} {d : Datum} (hH : Holds M (.abb s :: K) prog F G)
    (hfl : Flight M w d Fd F G) (hr : ReadRegs m0 M) (hmut : M.flags &&& MUTABLE = 0) :
    (M.top.toNat + 2 ≤ M.cap.toNat ∧ ∃ F' Fd',
        Holds (abbBody (M.flags &&& MUTABLE) (M, w)).1 K prog F' G ∧
        Flight (abbBody (M.flags &&& MUTABLE) (M, w)).1 (abbBody (M.flags &&& MUTABLE) (M, w)).2
          (abbreviation s d) Fd' F' G ∧
        (abbBody (M.flags &&& MUTABLE) (M, w)).1.top.toNat = M.top.toNat + 2 ∧
        DRegs M (abbBody (M.flags &&& MUTABLE) (M, w)).1 ∧
        (abbBody (M.flags &&& MUTABLE) (M, w)).1.forms = M.forms ∧
        (abbBody (M.flags &&& MUTABLE) (M, w)).1.aux = M.aux) ∨
    (M.cap.toNat < M.top.toNat + 2 ∧ Spent m0 (abbBody (M.flags &&& MUTABLE) (M, w)).1 ∧
      ∃ K' F', FrRep (abbBody (M.flags &&& MUTABLE) (M, w)).1.heap
        (abbBody (M.flags &&& MUTABLE) (M, w)).1.top.toNat
        (abbBody (M.flags &&& MUTABLE) (M, w)).1.k K' F') := by
  have hm := hH.inv
  have hfree := hH.free
  obtain ⟨i, n, F', ho, hkind, hsym, hrest, hF⟩ := hH.frames.inv_abb
  subst hF
  rw [hmut]
  have hk := ho.1
  have hit : i < M.top.toNat := ho.2.2.1
  have hcap := hm.cap_le
  have hi61 : i < 2 ^ 61 := ho.lt
  have hnd0 := hH.nodup
  have hlt := hH.lt
  have hflt := hfl.lt
  have hinvR : Inv (abbBody 0 (M, w)).1 := by
    unfold abbBody
    have hk1 : (mkKind K_PAIR 0 0 ||| 0) &&& MARKED = 0 := by
      rw [or_zero]; exact mkKind_and_marked (by decide) (by decide)
    have hk2 : (mkKind K_PAIR 0 (countOf (slotAt M.heap M.k).kind) ||| 0) &&& MARKED = 0 := by
      rw [or_zero]; exact mkKind_and_marked (by decide) (by decide)
    have h1 := allocSlot_inv hm hk1 w NILV 0 0
    have h2 := allocSlot_inv h1 hk2
      (fb (allocSlot M (mkKind K_PAIR 0 0 ||| 0) w NILV 0 0).heap M.k)
      (allocSlot M (mkKind K_PAIR 0 0 ||| 0) w NILV 0 0).val 0 0
    exact h2.of_eq rfl rfl rfl rfl rfl rfl
  by_cases hc : M.top.toNat + 2 ≤ M.cap.toNat
  · left
    refine ⟨hc, ?_⟩
    rw [abbBody_ok hm hfree hk hit hc w] at hinvR ⊢
    have hc1 : M.top < M.cap := by rw [UInt64.lt_iff_toNat_lt]; omega
    have ht1 : (M.top + 1).toNat = M.top.toNat + 1 := top_succ_toNat hm hc1
    have hc2 : M.top + 1 < M.cap := by rw [UInt64.lt_iff_toNat_lt, ht1]; omega
    have ht2 : (M.top + 1 + 1).toNat = M.top.toNat + 2 := by
      rw [UInt64.toNat_add, ht1, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    set t := M.top.toNat with ht
    set s1 : Slot := ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩ with hs1
    set s2 : Slot := ⟨mkKind K_PAIR 0 (countOf (M.heap[i]!).kind), (M.heap[i]!).b, ref t, 0, 0⟩
      with hs2
    have hsz : t < M.heap.size := by rw [hm.size]; omega
    have hsz1 : t + 1 < (M.heap.set! t s1).size := by have := hm.size; simp; omega
    have e1 := Evo.alloc M.heap t s1
    have e2 := Evo.alloc (M.heap.set! t s1) (t + 1) s2
    have e := e1.trans e2
    have hko := e.keepsOther
    have hget : ∀ x, ((M.heap.set! t s1).set! (t + 1) s2)[x]! =
        if x = t + 1 then s2 else if x = t then s1 else M.heap[x]! := by
      intro x; rw [set_get hsz1, set_get hsz]
    have hg1 : ((M.heap.set! t s1).set! (t + 1) s2)[t + 1]! = s2 := by rw [hget, ite_eq_left rfl]
    have hg0 : ((M.heap.set! t s1).set! (t + 1) s2)[t]! = s1 := by
      rw [hget, ite_eq_right (by omega), ite_eq_left rfl]
    have hkeep : ∀ x, x < t → ((M.heap.set! t s1).set! (t + 1) s2)[x]! = M.heap[x]! := fun x hx => by
      rw [hget, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hF'lt : ∀ x ∈ F', x < t := fun x hx =>
      (hlt x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))).2
    have hGlt : ∀ x ∈ G, x < t := fun x hx => (hlt x (List.mem_append_right _ hx)).2
    have hrest' := hrest.tr hko (by omega : t ≤ t + 2) fun x hx => hkeep x (hF'lt x hx)
    have hprog' := hH.prog.tr hko (by omega : t ≤ t + 2) fun x hx => hkeep x (hGlt x hx)
    have hsym' := symObj_tr hko (by omega : t ≤ t + 2) hsym
    obtain ⟨hd', hfd'⟩ := datumRep_tr hko (by omega : t ≤ t + 2) hfl.rep
      fun x hx => hkeep x (hflt x (by rw [← hfl.foot]; exact hx)).2
    rw [hfl.foot] at hfd'
    have hut : Used ((M.heap.set! t s1).set! (t + 1) s2) (t + 2) t :=
      ⟨by have := hm.top_pos; omega, by omega, by rw [hg0]; exact pairKind_ne _⟩
    have hglob : Glob ((M.heap.set! t s1).set! (t + 1) s2) (t + 2) M.syms := by
      refine hH.glob.tr (by omega) hko (fun x _ hx => e.kind x hx) (fun x h1 h2 => by
        by_cases hx : x = t + 1
        · rw [hx, hg1]; exact Or.inl (pairKind_byte _)
        · rw [show x = t by omega, hg0]; exact Or.inl (pairKind_byte _)) fun x hu hc => ?_
      rcases e.changed hc with hc | hc
      · by_cases hx : x = t + 1
        · rw [hx]
          exact slotFixed_all hg1 (fixedKind_pair _) (datumRep_anchored (.sym hsym'))
            (anchored_ref (by omega) hut) (anchored_zero _ _) (anchored_zero _ _)
        · rw [show x = t by have := hu.2.1; omega]
          exact slotFixed_all hg0 (fixedKind_pair _) (datumRep_anchored hd') (anchored_nil _ _)
            (anchored_zero _ _) (anchored_zero _ _)
      · exact absurd hc (by simp)
    have hq0 : DatumRep ((M.heap.set! t s1).set! (t + 1) s2) (t + 2) (ref t) (.pair d .nil) :=
      .pair ⟨rfl, by have := hm.top_pos; omega, by omega, by omega⟩ (by rw [hg0])
        (by rw [hg0]; exact hd') (by rw [hg0]; exact .nil)
    have hq1 : DatumRep ((M.heap.set! t s1).set! (t + 1) s2) (t + 2) (ref (t + 1))
        (abbreviation s d) :=
      .pair ⟨rfl, by omega, by omega, by omega⟩ (by rw [hg1]) (by rw [hg1]; exact .sym hsym')
        (by rw [hg1]; exact hq0)
    have hfoot : footList ((M.heap.set! t s1).set! (t + 1) s2) (ref (t + 1)) (abbreviation s d) =
        (t + 1) :: ([] ++ (t :: (Fd ++ []))) := by
      show footList _ (ref (t + 1)) (.pair (.sym _) (.pair d .nil)) = _
      rw [footList_pair _ (by omega), hg1]
      show (t + 1) :: ([] ++ footList _ (ref t) (.pair d .nil)) = _
      rw [footList_pair _ (by omega), hg0]
      show (t + 1) :: ([] ++ (t :: (footList _ w d ++ []))) = _
      rw [hfd']
    have hnd1 : (F' ++ G).Nodup := (List.nodup_cons.mp hnd0).2
    refine ⟨F', (t + 1) :: ([] ++ (t :: (Fd ++ []))),
      ⟨hinvR, hH.live, hfree, ?_, ?_, hnd1, ?_⟩,
      ⟨by show DatumRep _ (M.top + 1 + 1).toNat _ _; rw [ht2]; exact hq1, hfoot, ?_⟩, ht2, rfl,
      rfl, rfl⟩
    · show FrRep _ (M.top + 1 + 1).toNat (M.heap[i]!).a K F'
      rw [ht2]; exact hrest'
    · show LRep _ (M.top + 1 + 1).toNat M.forms M.aux prog.reverse G
      rw [ht2]; exact hprog'
    · show Glob _ (M.top + 1 + 1).toNat M.syms
      rw [ht2]; exact hglob
    · have hnd2 := hfl.nodup
      refine nodup_tool (L := (t + 1) :: t :: (Fd ++ (i :: F') ++ G))
        (nodup_fresh (nodup_fresh hnd2 fun x hx => ?_) fun x hx => ?_) fun x => ?_
      · rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact (hflt x hx).2
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hit
            · exact hF'lt x hx
        · exact hGlt x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · have := (hflt x hx).2; omega
            · rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := hF'lt x hx; omega
          · have := hGlt x hx; omega
      · simp only [List.count_append, List.count_cons, List.count_nil, List.nil_append]
        omega
  · right
    refine ⟨by omega, ?_⟩
    have hstat : ∀ (X : Machine), X.status = S_SPACE → X.status ≠ 0 := fun X h => by
      rw [h]; decide
    by_cases hc1 : M.top < M.cap
    · have ht1 : (M.top + 1).toNat = M.top.toNat + 1 := top_succ_toNat hm hc1
      have hc2 : ¬ M.top + 1 < M.cap := by rw [UInt64.lt_iff_toNat_lt, ht1]; omega
      have hinv1 := inv_alloc hm hfree hc1 (kind := mkKind K_PAIR 0 0)
        (mkKind_and_marked (by decide) (by decide)) w NILV 0 0
      unfold abbBody
      simp only [or_zero, hk]
      rw [alloc_eq hm hfree hc1,
        alloc_fail (m := { M with heap := (M.heap.set! M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩),
                                    val := ref M.top.toNat, top := M.top + 1 }) hfree hc2 hH.live]
      simp only [fa_ref _ hi61]
      refine ⟨⟨hinv1.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl, rfl, hc2, hfree⟩, K, F', ?_⟩
      have hsz : M.top.toNat < M.heap.size := by rw [hm.size]; exact hc1
      have e1 := Evo.alloc M.heap M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩
      have hgi : (M.heap.set! M.top.toNat ⟨mkKind K_PAIR 0 0, w, NILV, 0, 0⟩)[i]! = M.heap[i]! := by
        rw [set_get hsz, ite_eq_right (by omega)]
      show FrRep _ (M.top + 1).toNat ((M.heap.set! M.top.toNat _)[i]!).a K F'
      rw [hgi, ht1]
      exact hrest.tr e1.keepsOther (by omega) fun x hx => e1.keep x
        (hlt x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))).2 (List.not_mem_nil)
    · unfold abbBody
      simp only [or_zero, hk]
      rw [alloc_fail hfree hc1 hH.live]
      set M1 : Machine := { M with status := S_SPACE, detail := 0, mode := DONE } with hM1
      have e2 : ∀ kd a b c d, allocSlot M1 kd a b c d = M1 := by
        intro kd a b c d
        unfold allocSlot
        rw [ite_eq_right (by show ¬ ((M.free != NONE) = true); rw [hfree]; decide),
          ite_eq_right (show ¬ M.top < M.cap from hc1), fail_of_status (by show S_SPACE ≠ 0; decide)]
      simp only [e2, fa_ref _ hi61]
      exact ⟨(⟨hm.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl, rfl, hc1, hfree⟩ : Spent m0 M1).upd
        _ _ _ _ _ _, K, F', hrest⟩

/-! ## Costs of a delivery -/

/-- The number of abbreviation frames on top. -/
def abbCount : List RF → Nat
  | .abb _ :: K => abbCount K + 1
  | _ => 0

/-- The slots that `deliver` allocates: two for each abbreviation frame on top, and one for the
pair that appends the datum, unless a list takes it after its dot. -/
def dcost : List RF → Nat
  | .abb _ :: K => 2 + dcost K
  | .dot _ :: _ => 0
  | _ => 1

/-- The frames that `deliver` can take a datum to: below the abbreviation frames on top, no list
after the datum that follows its dot. -/
def DelOk : List RF → Prop
  | .abb _ :: K => DelOk K
  | .tl .. :: _ => False
  | _ => True

/-- The slots that closing the frames will allocate, with one more for each frame, which covers the
pair that appends its datum. -/
def pot : List RF → Nat
  | [] => 0
  | .abb _ :: K => 3 + pot K
  | .vec acc :: K => (acc.length + 2) / 3 + 2 + pot K
  | _ :: K => 1 + pot K

theorem dcost_pot : ∀ (K : List RF) (prog : List Datum) (d : Datum),
    dcost K + pot (deliverR K prog d).1 ≤ pot K + 2
  | [], _, _ => by simp [dcost, pot, deliverR]
  | .abb s :: K, prog, d => by
    have := dcost_pot K prog (abbreviation s d)
    simp only [dcost, pot, deliverR] at this ⊢
    omega
  | .dot acc :: K, _, _ => by simp [dcost, pot, deliverR]
  | .lst acc :: K, _, _ => by simp only [dcost, pot, deliverR]; omega
  | .vec acc :: K, _, _ => by simp only [dcost, pot, deliverR, List.length_cons]; omega
  | .tl acc e :: K, _, _ => by simp only [dcost, pot, deliverR]; omega

theorem abbCount_drop : ∀ (K : List RF) (j : Nat), j ≤ abbCount K →
    abbCount (K.drop j) = abbCount K - j
  | K, 0, _ => by simp
  | .abb s :: K, j + 1, h => by
    simp only [abbCount] at h ⊢
    rw [List.drop_succ_cons, abbCount_drop K j (by omega)]; omega
  | [], j + 1, h => by simp [abbCount] at h
  | .lst _ :: _, j + 1, h => by simp [abbCount] at h
  | .dot _ :: _, j + 1, h => by simp [abbCount] at h
  | .tl _ _ :: _, j + 1, h => by simp [abbCount] at h
  | .vec _ :: _, j + 1, h => by simp [abbCount] at h

theorem dcost_drop : ∀ (K : List RF), dcost K = 2 * abbCount K + dcost (K.drop (abbCount K))
  | .abb s :: K => by
    simp only [dcost, abbCount, List.drop_succ_cons]
    rw [dcost_drop K]; omega
  | [] => rfl
  | .lst _ :: _ => rfl
  | .dot _ :: _ => rfl
  | .tl _ _ :: _ => rfl
  | .vec _ :: _ => rfl

theorem deliverR_drop : ∀ (K : List RF) (j : Nat), j ≤ abbCount K → ∀ (prog : List Datum)
    (d : Datum), ∃ dj, deliverR (K.drop j) prog dj = deliverR K prog d
  | K, 0, _, _, d => ⟨d, by simp⟩
  | .abb s :: K, j + 1, h, prog, d => by
    simp only [abbCount] at h
    obtain ⟨dj, e⟩ := deliverR_drop K j (by omega) prog (abbreviation s d)
    exact ⟨dj, by rw [List.drop_succ_cons, e]; rfl⟩
  | [], j + 1, h, _, _ => by simp [abbCount] at h
  | .lst _ :: _, j + 1, h, _, _ => by simp [abbCount] at h
  | .dot _ :: _, j + 1, h, _, _ => by simp [abbCount] at h
  | .tl _ _ :: _, j + 1, h, _, _ => by simp [abbCount] at h
  | .vec _ :: _, j + 1, h, _, _ => by simp [abbCount] at h

theorem delOk_drop : ∀ (K : List RF) (j : Nat), j ≤ abbCount K → DelOk K → DelOk (K.drop j)
  | K, 0, _, h => by simpa using h
  | .abb s :: K, j + 1, hj, h => by
    simp only [abbCount] at hj
    rw [List.drop_succ_cons]; exact delOk_drop K j (by omega) h
  | [], j + 1, h, _ => by simp [abbCount] at h
  | .lst _ :: _, j + 1, h, _ => by simp [abbCount] at h
  | .dot _ :: _, j + 1, h, _ => by simp [abbCount] at h
  | .tl _ _ :: _, j + 1, h, _ => by simp [abbCount] at h
  | .vec _ :: _, j + 1, h, _ => by simp [abbCount] at h

theorem FrRep.length_le {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) : K.length ≤ F.length := by
  induction hr <;> simp_all <;> omega

theorem nodup_length_le {L : List Nat} {t : Nat} (hnd : L.Nodup) (hb : ∀ x ∈ L, 1 ≤ x ∧ x < t) :
    L.length ≤ t - 1 := by
  have hsub : L ⊆ List.range' 1 (t - 1) := by
    intro x hx
    rw [List.mem_range']
    have := hb x hx
    exact ⟨x - 1, by omega, by omega⟩
  have := (hnd.subperm hsub).length_le
  rwa [List.length_range'] at this

/-! ## `deliver` -/

/-- The frame word is `NONE` or a frame that is no base frame of a read from the console. -/
def NoBase (h : Array Slot) (k : UInt64) : Prop :=
  k = NONE ∨ ∃ i, k = ref i ∧ i < 2 ^ 61 ∧ subOf (h[i]!).kind ≠ R_BASE

theorem subOf_frame (sub n : UInt64) (hs : sub < 256) : subOf (mkKind K_FRAME sub n) = sub :=
  subOf_mkKind (by decide) hs

theorem FrRep.noBase {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) : NoBase h w := by
  cases hr with
  | nil => exact Or.inl rfl
  | lst ho hk _ _ _ => exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk, subOf_frame _ _ (by decide)]; decide⟩
  | dot ho hk _ _ _ => exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk, subOf_frame _ _ (by decide)]; decide⟩
  | tl ho hk _ _ _ => exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk, subOf_frame _ _ (by decide)]; decide⟩
  | vec ho hk _ _ => exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk, subOf_frame _ _ (by decide)]; decide⟩
  | abb ho hk _ _ => exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk, subOf_frame _ _ (by decide)]; decide⟩

/-- The frame on top is an abbreviation frame when its subkind says so. -/
theorem FrRep.top_abb {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) (hn : w ≠ NONE) (hs : subAt h w = R_ABBREV) :
    ∃ s K', K = .abb s :: K' := by
  cases hr with
  | nil => exact absurd rfl hn
  | lst ho hk _ _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)] at hs; cases hs
  | dot ho hk _ _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)] at hs; cases hs
  | tl ho hk _ _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)] at hs; cases hs
  | vec ho hk _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)] at hs; cases hs
  | abb _ _ _ _ => exact ⟨_, _, rfl⟩

/-- `appendElem` after a failed allocation. -/
theorem Spent.appendElem {m0 M : Machine} (hs : Spent m0 M) (fr w : UInt64) :
    Spent m0 (Machine.appendElem M fr w) := by
  unfold Machine.appendElem
  by_cases hn : (fr == NONE) = true
  · simp only [hn, ite_true]
    have h1 := hs.alloc (mkKind K_PAIR 0 (datumLoc M.heap M.tloc w) ||| 0) w NILV 0 0
    generalize allocSlot M (mkKind K_PAIR 0 (datumLoc M.heap M.tloc w) ||| 0) w NILV 0 0 = M1 at h1 ⊢
    have h2 : Spent m0 (if (M1.forms == NONE) = true then { M1 with forms := M1.val }
        else Machine.setB M1 M1.aux M1.val) :=
      Spent.ite (fun _ => h1.upd M1.val M1.k M1.val M1.aux M1.syms M1.pos) (fun _ => h1.setB _ _)
    exact h2.upd _ _ _ _ _ _
  · simp only [hn, Bool.false_eq_true, ite_false]
    generalize (if (fb M.heap fr == NONE) = true then countOf (slotAt M.heap fr).kind else 0) = l
    have h1 := hs.alloc (mkKind K_PAIR 0 l ||| (M.flags &&& MUTABLE)) w NILV 0 0
    generalize allocSlot M (mkKind K_PAIR 0 l ||| (M.flags &&& MUTABLE)) w NILV 0 0 = M1 at h1 ⊢
    exact (Spent.ite (fun _ => h1.setB _ _) (fun _ => h1.setB _ _)).setC _ _

/-- The end of `deliver` after a failed allocation. -/
theorem deliverEnd_spent {m0 : Machine} {st : Machine × UInt64} (hs : Spent m0 st.1)
    (hb : NoBase st.1.heap st.1.k) : Spent m0 (deliverEnd st) := by
  unfold deliverEnd
  refine Spent.ite (fun _ => (hs.setB _ _).setD _ _) fun _ => ?_
  have hc : ¬ ((st.1.k != NONE && subAt st.1.heap st.1.k == R_BASE) = true) := by
    rcases hb with e | ⟨i, e, hi, hsub⟩
    · rw [e]; simp
    · rw [e, subAt_ref _ hi]; simp [hsub]
  rw [ite_eq_right hc]
  exact hs.appendElem _ _

/-- The invariant of the loop of `deliver` after `j` abbreviation frames. -/
def LoopInv (m0 m : Machine) (K : List RF) (prog : List Datum) (G : List Nat) (d : Datum)
    (j : Nat) (st : Machine × UInt64) : Prop :=
  j ≤ abbCount K ∧
    ((∃ F' Fd' dj, Holds st.1 (K.drop j) prog F' G ∧ Flight st.1 st.2 dj Fd' F' G ∧
        deliverR (K.drop j) prog dj = deliverR K prog d ∧ st.1.top.toNat = m.top.toNat + 2 * j ∧
        DRegs m st.1 ∧ st.1.forms = m.forms ∧ st.1.aux = m.aux) ∨
      (Spent m0 st.1 ∧ room m < 2 * j ∧ NoBase st.1.heap st.1.k))

theorem loop_step {m0 m : Machine} {K : List RF} {prog : List Datum} {G : List Nat} {d : Datum}
    (hm : Inv m) (hfree : m.free = NONE) (hmut : m.flags &&& MUTABLE = 0) (hr : ReadRegs m0 m)
    (j : Nat) (st : Machine × UInt64) (hI : LoopInv m0 m K prog G d j st)
    (hc : abbCond st = true) : LoopInv m0 m K prog G d (j + 1) (abbBody 0 st) := by
  obtain ⟨M, wj⟩ := st
  obtain ⟨hj, ⟨F', Fd', dj, hH, hfl, hdel, htop, hregs, hforms, haux⟩ | ⟨hsp, _, _⟩⟩ := hI
  · simp only [abbCond, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨_, hn⟩, hsub⟩ := hc
    obtain ⟨s, K', hK⟩ := hH.frames.top_abb hn hsub
    have hj' : j < abbCount K := by
      have := abbCount_drop K j hj
      rw [hK] at this
      simp only [abbCount] at this
      omega
    have hmutM : M.flags &&& MUTABLE = 0 := by rw [hregs.flags]; exact hmut
    have hdrop : K.drop (j + 1) = K' := by
      rw [← List.drop_drop, hK]; rfl
    rw [hK] at hH hdel
    have := abb_step (m0 := m0) hH hfl (regs_trans hr hregs.readRegs) hmutM
    rw [hmutM] at this
    rcases this with ⟨hc2, F'', Fd'', hH', hfl', htop', hregs', hforms', haux'⟩ | ⟨hc2, hsp, K'', F'', hfr⟩
    · refine ⟨hj', Or.inl ⟨F'', Fd'', abbreviation s dj, by rw [hdrop]; exact hH', hfl', ?_, ?_,
        hregs.trans hregs', by rw [hforms', hforms], by rw [haux', haux]⟩⟩
      · rw [hdrop, ← hdel]; rfl
      · rw [htop', htop]; omega
    · refine ⟨hj', Or.inr ⟨hsp, ?_, hfr.noBase⟩⟩
      rw [room_eq hm hfree]
      have := hregs.cap
      have hcc : M.cap.toNat = m.cap.toNat := by rw [← this]
      have htop0 : M.top.toNat = m.top.toNat + 2 * j := htop
      have hc2' : M.cap.toNat < M.top.toNat + 2 := hc2
      omega
  · simp only [abbCond, Bool.and_eq_true, beq_iff_eq] at hc
    rw [hsp.status] at hc
    exact absurd hc.1.1 (by decide)

theorem FrRep.inv_lst {h : Array Slot} {t : Nat} {w : UInt64} {acc : List Datum} {K : List RF}
    {F : List Nat} (hr : FrRep h t w (.lst acc :: K) F) :
    ∃ i n Gf F2, Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME R_LIST n ∧ (h[i]!).d = 0 ∧
      LRep h t (h[i]!).b (h[i]!).c acc.reverse Gf ∧ FrRep h t (h[i]!).a K F2 ∧
      F = i :: (Gf ++ F2) := by
  cases hr with
  | lst ho hk hd hl hr => exact ⟨_, _, _, _, ho, hk, hd, hl, hr, rfl⟩

theorem FrRep.inv_dot {h : Array Slot} {t : Nat} {w : UInt64} {acc : List Datum} {K : List RF}
    {F : List Nat} (hr : FrRep h t w (.dot acc :: K) F) :
    ∃ i n Gf F2, Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME R_LIST n ∧ (h[i]!).d = 1 ∧
      PL h t (h[i]!).b (h[i]!).c acc.reverse NILV .nil Gf ∧ FrRep h t (h[i]!).a K F2 ∧
      F = i :: (Gf ++ F2) := by
  cases hr with
  | dot ho hk hd hl hr => exact ⟨_, _, _, _, ho, hk, hd, hl, hr, rfl⟩

theorem FrRep.inv_vec {h : Array Slot} {t : Nat} {w : UInt64} {acc : List Datum} {K : List RF}
    {F : List Nat} (hr : FrRep h t w (.vec acc :: K) F) :
    ∃ i Gf F2, Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME R_VEC 0 ∧
      LRep h t (h[i]!).b (h[i]!).c acc.reverse Gf ∧ FrRep h t (h[i]!).a K F2 ∧
      F = i :: (Gf ++ F2) := by
  cases hr with
  | vec ho hk hl hr => exact ⟨_, _, _, ho, hk, hl, hr, rfl⟩

theorem FrRep.abb_top {h : Array Slot} {t : Nat} {w : UInt64} {s : String} {K : List RF}
    {F : List Nat} (hr : FrRep h t w (.abb s :: K) F) : w ≠ NONE ∧ subAt h w = R_ABBREV := by
  obtain ⟨i, n, F', ho, hk, -, -, -⟩ := hr.inv_abb
  rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
  exact ⟨ref_ne_none ho.2.1 ho.lt, rfl⟩

/-- The slots that a step allocated, by the growth of `top`. -/
theorem cost_le_room {m M : Machine} (hm : Inv m) (hM : Inv M) (hf : m.free = NONE)
    (hc : M.cap = m.cap) {c : Nat} (ht : M.top.toNat = m.top.toNat + c) : c ≤ room m := by
  rw [room_eq hm hf]
  have h1 := hM.top_le
  have h2 := hm.top_pos
  rw [hc] at h1
  by_cases hc0 : c = 0
  · omega
  · have : M.top.toNat ≤ m.cap.toNat := by
      rcases Nat.le_total m.cap.toNat 1 with h | h
      · rw [Nat.max_eq_right h] at h1; omega
      · rw [Nat.max_eq_left h] at h1; exact h1
    omega

theorem nodup_push {Fd F2 G Gf : List Nat} {i t : Nat}
    (hnd : (Fd ++ (i :: (Gf ++ F2)) ++ G).Nodup) (hlt : ∀ x ∈ Fd ++ (i :: (Gf ++ F2)) ++ G, x < t) :
    ((i :: ((Gf ++ t :: (Fd ++ [])) ++ F2)) ++ G).Nodup := by
  refine nodup_tool (L := t :: (Fd ++ (i :: (Gf ++ F2)) ++ G)) (nodup_fresh hnd hlt) fun x => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

theorem nodup_tail {Fd F2 G Gf : List Nat} {i : Nat}
    (hnd : (Fd ++ (i :: (Gf ++ F2)) ++ G).Nodup) : ((i :: ((Gf ++ Fd) ++ F2)) ++ G).Nodup := by
  refine nodup_tool hnd fun x => ?_
  simp only [List.count_append, List.count_cons]
  omega

/-- The end of `deliver` below the abbreviation frames. -/
theorem deliverEnd_ok {m0 M : Machine} {K : List RF} {prog : List Datum} {F G Fd : List Nat}
    {w : UInt64} {d : Datum} (hH : Holds M K prog F G) (hfl : Flight M w d Fd F G)
    (hr : ReadRegs m0 M) (hmut : M.flags &&& MUTABLE = 0) (hK : DelOk K) (hna : abbCount K = 0) :
    (dcost K ≤ room M ∧ ∃ F' G', Holds (deliverEnd (M, w)) (deliverR K prog d).1
        (deliverR K prog d).2 F' G' ∧ (deliverEnd (M, w)).top.toNat = M.top.toNat + dcost K ∧
        DRegs M (deliverEnd (M, w))) ∨
    (room M < dcost K ∧ Spent m0 (deliverEnd (M, w))) := by
  have hm := hH.inv
  have hfree := hH.free
  have hlt := hH.lt
  have hflt := hfl.lt
  have hroom := lt_cap_iff hm hfree
  match K, hH, hK, hna with
  | [], hH, _, _ =>
    obtain ⟨hk, hF⟩ := holds_k_none hH
    subst hF
    have e : deliverEnd (M, w) = appendElem M NONE w := by
      unfold deliverEnd; simp [hk]
    rw [e]
    rcases append_prog hH hfl hr with ⟨hc, hH', htop, hregs⟩ | ⟨hc, hsp⟩
    · refine Or.inl ⟨?_, [], _, hH', htop, hregs.dregs (by rw [hregs])⟩
      have := hroom.mp hc; simp only [dcost]; omega
    · exact Or.inr ⟨by have := mt hroom.mpr hc; simp only [dcost]; omega, hsp⟩
  | .lst acc :: K2, hH, _, _ =>
    obtain ⟨i, n, Gf, F2, ho, hkind, hd0, hl, hrest, hF⟩ := hH.frames.inv_lst
    subst hF
    have hkf : kindByte (M.heap[i]!).kind = K_FRAME := by rw [hkind]; exact frameKind_byte _ _ (by decide)
    have e : deliverEnd (M, w) = appendElem M (ref i) w := by
      unfold deliverEnd
      simp only [ho.1, subAt_ref _ ho.lt, fd_ref _ ho.lt, hkind,
        subOf_frame _ _ (by decide : R_LIST < 256), hd0]
      simp [R_LIST, R_BASE]
    rw [e]
    by_cases hc : M.top < M.cap
    · have hall : ∀ x ∈ F2 ++ G, x < M.top.toNat := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact (hlt x (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))).2
        · exact (hlt x (List.mem_append_right _ hx)).2
      obtain ⟨hinv', hregs, htop, hglob', hk', ha', hd', hl', hkeep, hko⟩ :=
        frame_push hm hfree hc hmut (by rw [← ho.1]; exact ho) hkf hl hH.glob hfl.rep hfl.foot
          hfl.nodup hall
      have hkM : (appendElem M (ref i) w).k = M.k := by rw [hregs]
      have hfoM : (appendElem M (ref i) w).forms = M.forms := by rw [hregs]
      have hauxM : (appendElem M (ref i) w).aux = M.aux := by rw [hregs]
      have hsyM : (appendElem M (ref i) w).syms = M.syms := by rw [hregs]
      have hstM : (appendElem M (ref i) w).status = M.status := by rw [hregs]
      have hfrM : (appendElem M (ref i) w).free = M.free := by rw [hregs]
      have hF2 := hrest.tr hko (by omega : M.top.toNat ≤ M.top.toNat + 1) fun x hx =>
        hkeep x (List.mem_append_left _ hx)
      have hG' := hH.prog.tr hko (by omega : M.top.toNat ≤ M.top.toNat + 1) fun x hx =>
        hkeep x (List.mem_append_right _ hx)
      refine Or.inl ⟨by have := hroom.mp hc; simp only [dcost]; omega,
        i :: ((Gf ++ M.top.toNat :: (Fd ++ [])) ++ F2), G,
        ⟨hinv', by rw [hstM]; exact hH.live, by rw [hfrM]; exact hfree, ?_, ?_, ?_, ?_⟩,
        by rw [htop]; rfl, hregs.dregs⟩
      · have := ho.2.2.1
        rw [hkM, ho.1, htop]
        refine .lst (n := n) ⟨rfl, ho.2.1, by omega, ho.2.2.2⟩ (by rw [hk', hkind]) (by rw [hd', hd0])
          (by rw [List.reverse_cons]; exact hl') (by rw [ha']; exact hF2)
      · rw [hfoM, hauxM, htop]; exact hG'
      · exact nodup_push hfl.nodup fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact (hflt x hx).2
            · exact (hlt x (List.mem_append_left _ hx)).2
          · exact (hlt x (List.mem_append_right _ hx)).2
      · rw [hsyM, htop]; exact hglob'
    · exact Or.inr ⟨by have := mt hroom.mpr hc; simp only [dcost]; omega,
        appendElem_frame_full hm hfree hc hH.live hr _ _⟩
  | .vec acc :: K2, hH, _, _ =>
    obtain ⟨i, Gf, F2, ho, hkind, hl, hrest, hF⟩ := hH.frames.inv_vec
    subst hF
    have hkf : kindByte (M.heap[i]!).kind = K_FRAME := by rw [hkind]; exact frameKind_byte _ _ (by decide)
    have e : deliverEnd (M, w) = appendElem M (ref i) w := by
      unfold deliverEnd
      simp only [ho.1, subAt_ref _ ho.lt, hkind, subOf_frame _ _ (by decide : R_VEC < 256)]
      simp [R_VEC, R_LIST, R_BASE]
    rw [e]
    by_cases hc : M.top < M.cap
    · have hall : ∀ x ∈ F2 ++ G, x < M.top.toNat := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact (hlt x (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))).2
        · exact (hlt x (List.mem_append_right _ hx)).2
      obtain ⟨hinv', hregs, htop, hglob', hk', ha', hd', hl', hkeep, hko⟩ :=
        frame_push hm hfree hc hmut (by rw [← ho.1]; exact ho) hkf hl hH.glob hfl.rep hfl.foot
          hfl.nodup hall
      have hkM : (appendElem M (ref i) w).k = M.k := by rw [hregs]
      have hfoM : (appendElem M (ref i) w).forms = M.forms := by rw [hregs]
      have hauxM : (appendElem M (ref i) w).aux = M.aux := by rw [hregs]
      have hsyM : (appendElem M (ref i) w).syms = M.syms := by rw [hregs]
      have hstM : (appendElem M (ref i) w).status = M.status := by rw [hregs]
      have hfrM : (appendElem M (ref i) w).free = M.free := by rw [hregs]
      have hF2 := hrest.tr hko (by omega : M.top.toNat ≤ M.top.toNat + 1) fun x hx =>
        hkeep x (List.mem_append_left _ hx)
      have hG' := hH.prog.tr hko (by omega : M.top.toNat ≤ M.top.toNat + 1) fun x hx =>
        hkeep x (List.mem_append_right _ hx)
      refine Or.inl ⟨by have := hroom.mp hc; simp only [dcost]; omega,
        i :: ((Gf ++ M.top.toNat :: (Fd ++ [])) ++ F2), G,
        ⟨hinv', by rw [hstM]; exact hH.live, by rw [hfrM]; exact hfree, ?_, ?_, ?_, ?_⟩,
        by rw [htop]; rfl, hregs.dregs⟩
      · have := ho.2.2.1
        rw [hkM, ho.1, htop]
        exact .vec ⟨rfl, ho.2.1, by omega, ho.2.2.2⟩ (by rw [hk', hkind])
          (by rw [List.reverse_cons]; exact hl') (by rw [ha']; exact hF2)
      · rw [hfoM, hauxM, htop]; exact hG'
      · exact nodup_push hfl.nodup fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact (hflt x hx).2
            · exact (hlt x (List.mem_append_left _ hx)).2
          · exact (hlt x (List.mem_append_right _ hx)).2
      · rw [hsyM, htop]; exact hglob'
    · exact Or.inr ⟨by have := mt hroom.mpr hc; simp only [dcost]; omega,
        appendElem_frame_full hm hfree hc hH.live hr _ _⟩
  | .dot acc :: K2, hH, _, _ =>
    obtain ⟨i, n, Gf, F2, ho, hkind, hd1, hpl, hrest, hF⟩ := hH.frames.inv_dot
    subst hF
    have hkf : kindByte (M.heap[i]!).kind = K_FRAME := by rw [hkind]; exact frameKind_byte _ _ (by decide)
    have e : deliverEnd (M, w) = setD (setB M (fc M.heap (ref i)) w) (ref i) 2 := by
      unfold deliverEnd
      simp only [ho.1, subAt_ref _ ho.lt, fd_ref _ ho.lt, hkind,
        subOf_frame _ _ (by decide : R_LIST < 256), hd1]
      simp [ref_ne_none ho.2.1 ho.lt]
    rw [e]
    obtain ⟨hinv', hregs, hglob', hk', ha', hd', hpl', hkeep, hko⟩ :=
      frame_setTail hm hfree (by rw [← ho.1]; exact ho) hkf hpl hH.glob hfl.rep hfl.foot hfl.nodup
    have hF2 := hrest.tr hko le_rfl fun x hx => hkeep x (List.mem_append_left _ hx)
    have hG' := hH.prog.tr hko le_rfl fun x hx => hkeep x (List.mem_append_right _ hx)
    rw [hregs] at hinv' hpl' hk' ha' hd' hglob' hF2 hG' ⊢
    refine Or.inl ⟨by simp [dcost], i :: ((Gf ++ Fd) ++ F2), G,
      ⟨hinv', hH.live, hfree, ?_, hG', nodup_tail hfl.nodup, hglob'⟩, by simp [dcost], ?_⟩
    · rw [ho.1]
      exact .tl (n := n) ⟨rfl, ho.2.1, ho.2.2.1, ho.2.2.2⟩ (by rw [hk', hkind]) hd' hpl'
        (by rw [ha']; exact hF2)
    · unfold DRegs; rfl
  | .tl _ _ :: _, _, hK, _ => exact (hK : False).elim
  | .abb _ :: _, _, _, hna => exact absurd hna (by simp [abbCount])

/-- `deliver`: the frames and the data of `deliverR` after `dcost` allocations, or out of space
when fewer slots are free. -/
theorem deliver_spec {m0 m : Machine} {K : List RF} {prog : List Datum} {F G Fd : List Nat}
    {w : UInt64} {d : Datum} (hH : Holds m K prog F G) (hfl : Flight m w d Fd F G)
    (hr : ReadRegs m0 m) (hmut : m.flags &&& MUTABLE = 0) (hK : DelOk K) :
    (dcost K ≤ room m ∧ ∃ F' G', Holds (deliver m w) (deliverR K prog d).1 (deliverR K prog d).2
        F' G' ∧ (deliver m w).top.toNat = m.top.toNat + dcost K ∧ DRegs m (deliver m w)) ∨
    (room m < dcost K ∧ Spent m0 (deliver m w)) := by
  have hm := hH.inv
  have hfree := hH.free
  rw [deliver_eq, hmut]
  have h0 : LoopInv m0 m K prog G d 0 (m, w) :=
    ⟨Nat.zero_le _, Or.inl ⟨F, Fd, d, hH, hfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨j, hjc, hI, hstop⟩ := LeanExe.Dialect.repeatWhile_steps (LoopInv m0 m K prog G d) h0
    (fun j st _ hI hc => loop_step hm hfree hmut hr j st hI hc)
  generalize LeanExe.repeatWhile m.cap (m, w) abbCond (abbBody 0) = st at hI hstop
  have hac : abbCount K ≤ m.cap.toNat := by
    have h1 : abbCount K ≤ K.length := by
      clear hH hfl hK h0 hI hstop
      induction K with
      | nil => simp [abbCount]
      | cons f K ih => cases f <;> simp only [abbCount, List.length_cons] <;> omega
    have h2 := hH.frames.length_le
    have h3 := nodup_length_le (List.nodup_append.mp hH.nodup).1 hH.frames.foot_lt
    have h4 := hm.top_le
    have h5 := hm.top_pos
    rcases Nat.le_total m.cap.toNat 1 with h | h
    · rw [Nat.max_eq_right h] at h4; omega
    · rw [Nat.max_eq_left h] at h4; omega
  obtain ⟨hj, hok | ⟨hsp, hroom, hnb⟩⟩ := hI
  · obtain ⟨F', Fd', dj, hH', hfl', hdel, htop, hregs, hforms, haux⟩ := hok
    have hnotabb : ∀ s K', K.drop j ≠ .abb s :: K' := by
      intro s K' e
      rw [e] at hH'
      obtain ⟨hn, hsub⟩ := hH'.frames.abb_top
      have hc : abbCond st = true := by
        simp only [abbCond, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        exact ⟨⟨hH'.live, hn⟩, hsub⟩
      have hja : j < abbCount K := by
        have := abbCount_drop K j hj
        rw [e] at this; simp only [abbCount] at this; omega
      rw [hstop (by omega)] at hc
      cases hc
    have hna : abbCount (K.drop j) = 0 := by
      generalize hK1 : K.drop j = K1 at hnotabb
      cases K1 with
      | nil => rfl
      | cons f K' => cases f <;> first | rfl | exact absurd rfl (hnotabb _ _)
    have hja : j = abbCount K := by have := abbCount_drop K j hj; omega
    have hmutM : st.1.flags &&& MUTABLE = 0 := by rw [hregs.flags]; exact hmut
    have hdk : DelOk (K.drop j) := delOk_drop K j hj hK
    obtain ⟨M, wj⟩ := st
    dsimp only at hH' hfl' hdel htop hregs hforms haux hmutM ⊢
    have := deliverEnd_ok (m0 := m0) hH' hfl' (regs_trans hr hregs.readRegs) hmutM hdk hna
    rw [hdel] at this
    have hdc : dcost K = 2 * j + dcost (K.drop j) := by rw [hja]; exact dcost_drop K
    have hroomM : room M + 2 * j = room m := by
      have hMi := hH'.inv
      rw [room_eq hm hfree, room_eq hMi (by rw [hregs.free]; exact hfree), hregs.cap]
      have h1 := hMi.top_le
      have h2 : M.top.toNat = m.top.toNat + 2 * j := htop
      have h3 := hm.top_pos
      rcases Nat.le_total m.cap.toNat 1 with h | h
      · rw [hregs.cap, Nat.max_eq_right h] at h1; omega
      · rw [hregs.cap, Nat.max_eq_left h] at h1; omega
    rcases this with ⟨hc, F'', G'', hH'', htop', hregs'⟩ | ⟨hc, hsp⟩
    · exact Or.inl ⟨by omega, F'', G'', hH'', by rw [htop', htop, hdc]; omega,
        hregs.trans hregs'⟩
    · exact Or.inr ⟨by omega, hsp⟩
  · exact Or.inr ⟨by have := dcost_drop K; omega, deliverEnd_spent hsp hnb⟩

end ReadM

end Demos.Scheme.Refinement
