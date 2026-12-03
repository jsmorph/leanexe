module

public import Demos.Scheme.Refinement.ExpandBase

@[expose] public section

/-! Lemmas of the footprints of `Foot.lean` and `CodeFoot.lean`.  `footList` and `codeFoot` have
equations at a node whose fields are known, the footprint of a part of a pair or a vector lies in
the footprint of the whole as a sublist, two lists without repeats inside disjoint parts of a list
without repeats append to a list without repeats, and the footprints of a datum and of code stay
the same under writes of slots that they do not read: `DataSame` for a datum, and `CodeSame` with
`DataSame` for code, the hypotheses under which `CodeRep.move` moves code. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm)

/-! ## Words -/

theorem refIdx_ref_eq {i : Nat} (hi : i < 2 ^ 61) : Refinement.refIdx (ref i) = i := refIdx_ref hi

theorem fa_ref_eq (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fa h (ref i) = (h[i]!).a := by
  unfold fa; rw [slotAt_ref h hi]

theorem fb_ref_eq (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fb h (ref i) = (h[i]!).b := by
  unfold fb; rw [slotAt_ref h hi]

theorem fc_ref_eq (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fc h (ref i) = (h[i]!).c := by
  unfold fc; rw [slotAt_ref h hi]

/-! ## Lists without repeats -/

/-- Two lists without repeats whose elements lie in the two parts of a list without repeats `X ++ Y`
append to a list without repeats. -/
theorem nodup_append_of_parts {A B X Y : List Nat} (hA : A.Nodup) (hB : B.Nodup)
    (hAX : ∀ j ∈ A, j ∈ X) (hBY : ∀ j ∈ B, j ∈ Y) (hXY : (X ++ Y).Nodup) : (A ++ B).Nodup := by
  refine List.nodup_append.mpr ⟨hA, hB, fun x hx y hy e => ?_⟩
  subst e
  exact (List.nodup_append.mp hXY).2.2 x (hAX x hx) x (hBY x hy) rfl

/-! ## The footprint of a datum -/

theorem footList_pair (h : Array Slot) (w : UInt64) (a d : Datum) :
    footList h w (.pair a d) =
      Refinement.refIdx w :: (footList h (fa h w) a ++ footList h (fb h w) d) := by
  rw [footList]; rfl

theorem footList_pair_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (a d : Datum) :
    footList h (ref i) (.pair a d) = i :: (footList h (h[i]!).a a ++ footList h (h[i]!).b d) := by
  rw [footList_pair, refIdx_ref_eq hi, fa_ref_eq h hi, fb_ref_eq h hi]

/-- An atom and a symbol have no slots. -/
theorem footList_atom (h : Array Slot) (w : UInt64) {d : Datum} (hd : d.compound = false) :
    footList h w d = [] := by
  cases d <;> first | rfl | simp [Datum.compound] at hd

theorem footList_vec (h : Array Slot) (w : UInt64) (e : Datum) :
    footList h w (.vec e) =
      Refinement.refIdx w :: (chainSlots h Slot.a ((listLen e + 2) / 3) (fb h w) ++
        elemFoot h (chainSlots h Slot.a ((listLen e + 2) / 3) (fb h w)) 0 e) := by
  rw [footList]; rfl

theorem elemFoot_pair (h : Array Slot) (cs : List Nat) (k : Nat) (a d : Datum) :
    elemFoot h cs k (.pair a d) = footList h (payload h cs k) a ++ elemFoot h cs (k + 1) d := by
  rw [elemFoot]

theorem elemFoot_nil (h : Array Slot) (cs : List Nat) (k : Nat) : elemFoot h cs k .nil = [] := by
  rw [elemFoot]; intro a d e; cases e

theorem listLen_list (es : List Datum) : listLen (Datum.list es) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show listLen (.pair e (Datum.list es)) = _
    rw [listLen, ih, List.length_cons]

/-! ## The footprint of a part inside the whole -/

theorem footList_parts_sublist (h : Array Slot) (w : UInt64) (a d : Datum) :
    List.Sublist (footList h (fa h w) a ++ footList h (fb h w) d) (footList h w (.pair a d)) := by
  rw [footList_pair]; exact List.sublist_cons_self _ _

theorem footList_car_sublist (h : Array Slot) (w : UInt64) (a d : Datum) :
    List.Sublist (footList h (fa h w) a) (footList h w (.pair a d)) :=
  (List.sublist_append_left _ _).trans (footList_parts_sublist h w a d)

theorem footList_cdr_sublist (h : Array Slot) (w : UInt64) (a d : Datum) :
    List.Sublist (footList h (fb h w) d) (footList h w (.pair a d)) :=
  (List.sublist_append_right _ _).trans (footList_parts_sublist h w a d)

/-- The representations of a pair's car and cdr, without repeats when the pair's has none. -/
theorem footList_parts_nodup {h : Array Slot} {w : UInt64} {a d : Datum}
    (hn : (footList h w (.pair a d)).Nodup) :
    (footList h (fa h w) a ++ footList h (fb h w) d).Nodup :=
  (footList_parts_sublist h w a d).nodup hn

/-- The elements' footprints of a vector inside the vector's. -/
theorem elemFoot_sublist_vec (h : Array Slot) (w : UInt64) (e : Datum) :
    List.Sublist (elemFoot h (chainSlots h Slot.a ((listLen e + 2) / 3) (fb h w)) 0 e)
      (footList h w (.vec e)) := by
  rw [footList_vec]
  exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)

/-- The footprint of element `j` of a list of a vector's elements from element `k`. -/
theorem footList_sublist_elemFoot (h : Array Slot) (cs : List Nat) :
    ∀ (es : List Datum) (k j : Nat) (hj : j < es.length),
      List.Sublist (footList h (payload h cs (k + j)) es[j]) (elemFoot h cs k (Datum.list es)) := by
  intro es
  induction es with
  | nil => intro k j hj; exact absurd hj (by simp)
  | cons e es ih =>
    intro k j hj
    show List.Sublist _ (elemFoot h cs k (.pair e (Datum.list es)))
    rw [elemFoot_pair]
    cases j with
    | zero => exact List.sublist_append_left _ _
    | succ j =>
      have := ih (k + 1) j (by simp at hj; omega)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      exact this.trans (List.sublist_append_right _ _)

/-! ## The footprint of a datum under writes of other slots -/

theorem chainSlots_congr {h h' : Array Slot} {link : Slot → UInt64} :
    ∀ (n : Nat) (w : UInt64), (∀ j ∈ chainSlots h link n w, h'[j]! = h[j]!) →
      chainSlots h' link n w = chainSlots h link n w
  | 0, _, _ => rfl
  | n + 1, w, hag => by
    simp only [chainSlots] at hag ⊢
    by_cases e : w = NONE
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e] at hag
      rw [ite_eq_right e, ite_eq_right e, hag _ List.mem_cons_self,
        chainSlots_congr n _ fun j hj => hag j (List.mem_cons_of_mem _ hj)]

/-- A chain of chunks is the first slots of the chain from its start. -/
theorem ChunkList.chainSlots_eq {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → chainSlots h Slot.a cs.length c = cs
  | _, [], _ => rfl
  | c, i :: cs, hc => by
    obtain ⟨⟨hw, h1, h2, h3⟩, _, _, hr⟩ := hc
    subst hw
    rw [List.length_cons, chainSlots, ite_eq_right (ref_ne_none h1 (by omega)), refIdx_ref (by omega),
      ChunkList.chainSlots_eq hr]

theorem footList_str (h : Array Slot) (w : UInt64) (bs : List UInt8) :
    footList h w (.str bs) =
      Refinement.refIdx w :: chainSlots h Slot.a ((bs.length + 23) / 24) (fb h w) := by
  rw [footList]; rfl

/-- The footprint of a string: its slot and its chunks. -/
theorem StrShape.footList {h : Array Slot} {t : Nat} {m : Bool} {w : UInt64} {i : Nat}
    {cs : List Nat} {bs : List UInt8} (hs : StrShape h t m w i bs.length cs) :
    footList h w (.str bs) = i :: cs := by
  obtain ⟨⟨hw, _, _, hi⟩, _, _, _, hlen, hcl⟩ := hs
  subst hw
  rw [footList_str, refIdx_ref_eq (by omega), fb_ref_eq h (by omega), ← hlen,
    hcl.chainSlots_eq]

/-- The footprint of a vector: its slot, its chunks, and its elements' footprints. -/
theorem VecShape.footList {h : Array Slot} {t : Nat} {m : Bool} {w : UInt64} {i : Nat}
    {cs : List Nat} {es : List Datum} (hs : VecShape h t m w i es.length cs) :
    footList h w (.vec (Datum.list es)) = i :: (cs ++ elemFoot h cs 0 (Datum.list es)) := by
  obtain ⟨⟨hw, _, _, hi⟩, _, _, _, hlen, hcl⟩ := hs
  subst hw
  rw [footList_vec, refIdx_ref_eq (by omega), fb_ref_eq h (by omega), listLen_list, ← hlen,
    hcl.chainSlots_eq]

/-- A slot of the elements' footprints lies in the footprint of one element. -/
theorem mem_elemFoot {h : Array Slot} {cs : List Nat} {j : Nat} :
    ∀ (es : List Datum) (k : Nat), j ∈ elemFoot h cs k (Datum.list es) →
      ∃ i, ∃ hi : i < es.length, j ∈ footList h (payload h cs (k + i)) es[i]
  | [], k, hj => by
    change j ∈ elemFoot h cs k .nil at hj
    rw [elemFoot_nil] at hj; cases hj
  | e :: es, k, hj => by
    change j ∈ elemFoot h cs k (.pair e (Datum.list es)) at hj
    rw [elemFoot_pair] at hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ⟨0, by simp, by simpa using hj⟩
    · obtain ⟨i, hi, hm⟩ := mem_elemFoot es (k + 1) hj
      exact ⟨i + 1, by simp; omega, by rw [show k + (i + 1) = k + 1 + i by omega]; simpa using hm⟩

theorem payload_congr {h h' : Array Slot} {cs : List Nat} {k : Nat} (hk : k / 3 < cs.length)
    (hag : ∀ j ∈ cs, h'[j]! = h[j]!) : payload h' cs k = payload h cs k := by
  unfold payload
  rw [hag _ (by rw [getElem!_pos cs (k / 3) hk]; exact List.getElem_mem _)]

/-- The elements' footprints in an arena that keeps the chunks, for elements whose words lie in
the chunks and whose footprints stay. -/
theorem elemFoot_congr {h h' : Array Slot} {cs : List Nat} (hcs : ∀ j ∈ cs, h'[j]! = h[j]!) :
    ∀ (es : List Datum) (k : Nat), (∀ i < es.length, (k + i) / 3 < cs.length) →
      (∀ i (hi : i < es.length),
        (∀ j ∈ footList h (payload h cs (k + i)) es[i], h'[j]! = h[j]!) →
        footList h' (payload h cs (k + i)) es[i] = footList h (payload h cs (k + i)) es[i]) →
      (∀ j ∈ elemFoot h cs k (Datum.list es), h'[j]! = h[j]!) →
      elemFoot h' cs k (Datum.list es) = elemFoot h cs k (Datum.list es)
  | [], k, _, _, _ => by
    show elemFoot h' cs k .nil = elemFoot h cs k .nil
    rw [elemFoot_nil, elemFoot_nil]
  | e :: es, k, hlt, hih, hag => by
    have hag' : ∀ j ∈ elemFoot h cs k (.pair e (Datum.list es)), h'[j]! = h[j]! := hag
    rw [elemFoot_pair] at hag'
    show elemFoot h' cs k (.pair e (Datum.list es)) = elemFoot h cs k (.pair e (Datum.list es))
    have h0 := hlt 0 (by simp)
    have e0 := hih 0 (by simp) (by simpa using fun j hj => hag' j (List.mem_append_left _ hj))
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0 e0
    rw [elemFoot_pair, elemFoot_pair, payload_congr h0 hcs, e0,
      elemFoot_congr hcs es (k + 1) (fun i hi => by
        have := hlt (i + 1) (by simp; omega); rw [show k + (i + 1) = k + 1 + i by omega] at this
        exact this)
      (fun i hi hj => by
        have := hih (i + 1) (by simp; omega)
        rw [show k + (i + 1) = k + 1 + i by omega] at this
        simpa using this (by simpa using hj))
      (fun j hj => hag' j (List.mem_append_right _ hj))]

/-- The slots of a datum's representation are slots in use below `t` that hold data: no code node
and no frame. -/
theorem DatumRep.foot_used {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : ∀ j ∈ footList h w d,
      Used h t j ∧ kindByte (h[j]!).kind ≠ K_CODE ∧ kindByte (h[j]!).kind ≠ K_FRAME := by
  induction hd with
  | bool b => intro j hj; simp [footList] at hj
  | int _ _ => intro j hj; simp [footList] at hj
  | char _ => intro j hj; simp [footList] at hj
  | nil => intro j hj; simp [footList] at hj
  | sym _ => intro j hj; simp [footList] at hj
  | @str w i cs bs hs _ =>
    intro j hj
    rw [hs.footList] at hj
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]
      have hkb : kindByte (h[i]!).kind = K_STRING := by rw [hs.2.1]; unfold flagged; decide
      exact ⟨hs.1.used (by rw [hkb]; decide), by rw [hkb]; decide, by rw [hkb]; decide⟩
    · have hkb := hs.2.2.2.2.2.kind j hj
      exact ⟨hs.2.2.2.2.2.used j hj, by rw [hkb]; decide, by rw [hkb]; decide⟩
  | @pair w i n a d ho hkind _ _ iha ihd =>
    intro j hj
    obtain ⟨hw, _, _, hi⟩ := ho
    subst hw
    rw [footList_pair_ref h (by omega)] at hj
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]
      have hkb : kindByte (h[i]!).kind = K_PAIR := by
        rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
      exact ⟨⟨by omega, by omega, by rw [hkb]; decide⟩, by rw [hkb]; decide, by rw [hkb]; decide⟩
    · rcases List.mem_append.mp hj with hj | hj
      · exact iha j hj
      · exact ihd j hj
  | @vec w i cs es hs _ ih =>
    intro j hj
    rw [hs.footList] at hj
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]
      have hkb : kindByte (h[i]!).kind = K_VECTOR := by rw [hs.2.1]; unfold flagged; decide
      exact ⟨hs.1.used (by rw [hkb]; decide), by rw [hkb]; decide, by rw [hkb]; decide⟩
    rcases List.mem_append.mp hj with hj | hj
    · have hkb := hs.2.2.2.2.2.kind j hj
      exact ⟨hs.2.2.2.2.2.used j hj, by rw [hkb]; decide, by rw [hkb]; decide⟩
    · obtain ⟨k, hk, hm⟩ := mem_elemFoot es 0 hj
      rw [Nat.zero_add] at hm
      have := ih k hk
      rw [getElem!_pos es k hk] at this
      exact this j hm

/-- The footprint of a datum in an arena that keeps the footprint's slots. -/
theorem DatumRep.footList_congr {h h' : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hag : ∀ j ∈ footList h w d, h'[j]! = h[j]!) :
    footList h' w d = footList h w d := by
  induction hd with
  | bool b => simp [footList]
  | int _ _ => simp [footList]
  | char _ => simp [footList]
  | nil => simp [footList]
  | sym _ => simp [footList]
  | @str w i cs bs hs _ =>
    have hw := hs.1.1
    have hi := hs.1.2.2.2
    subst hw
    rw [footList_str, footList_str] at *
    have e : h'[i]! = h[i]! := by
      rw [refIdx_ref_eq (by omega)] at hag; exact hag i List.mem_cons_self
    rw [fb_ref_eq h' (by omega), e, ← fb_ref_eq h (by omega),
      chainSlots_congr _ _ fun j hj => hag j (List.mem_cons_of_mem _ hj)]
  | @pair w i n a d ho hkind _ _ iha ihd =>
    obtain ⟨hw, _, _, hi⟩ := ho
    subst hw
    rw [footList_pair_ref h (by omega)] at hag
    rw [footList_pair_ref h (by omega), footList_pair_ref h' (by omega),
      hag i List.mem_cons_self,
      iha fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)),
      ihd fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))]
  | @vec w i cs es hs _ ih =>
    have hfoot := hs.footList
    obtain ⟨⟨hw, _, _, hi⟩, _, _, _, hlen, hcl⟩ := hs
    subst hw
    rw [hfoot] at hag
    have e : h'[i]! = h[i]! := hag i List.mem_cons_self
    have hcs : ∀ j ∈ cs, h'[j]! = h[j]! := fun j hj =>
      hag j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    have hch : chainSlots h Slot.a ((listLen (Datum.list es) + 2) / 3) (fb h (ref i)) = cs := by
      rw [listLen_list, fb_ref_eq h (by omega), ← hlen, hcl.chainSlots_eq]
    have hch' : chainSlots h' Slot.a ((listLen (Datum.list es) + 2) / 3) (fb h' (ref i)) = cs := by
      rw [fb_ref_eq h' (by omega), e, ← fb_ref_eq h (by omega),
        chainSlots_congr _ _ (by rw [hch]; exact hcs), hch]
    rw [hfoot, footList_vec, hch', refIdx_ref_eq (by omega),
      elemFoot_congr hcs es 0 (fun k hk => by omega) (fun k hk hj => by
        rw [Nat.zero_add] at hj ⊢
        have := ih k hk
        rw [getElem!_pos es k hk] at this
        exact this hj)
        fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))]

/-- The footprint of a datum in an arena that keeps the data below `t`. -/
theorem DatumRep.footList_same {h h' : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hdd : DataSame h h' t) (hd : DatumRep h t w d) : footList h' w d = footList h w d :=
  hd.footList_congr fun j hj => by
    obtain ⟨hu, hc, hf⟩ := hd.foot_used j hj
    exact hdd.data hu hc hf

/-! ## The footprint of code -/

theorem codeFoot_const (h : Array Slot) (w : UInt64) (d : Datum) :
    codeFoot h w (.const (.datum d)) = if d.compound then footList h (fa h w) d else [] := by
  rw [codeFoot]; rfl

theorem codeFoot_const_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (d : Datum) :
    codeFoot h (ref i) (.const (.datum d)) = if d.compound then footList h (h[i]!).a d else [] := by
  rw [codeFoot_const, fa_ref_eq h hi]

/-- A constant that is no datum has no literal slots. -/
theorem codeFoot_const_other (h : Array Slot) (w : UInt64) {k : Const} (hk : ∀ d, k ≠ .datum d) :
    codeFoot h w (.const k) = [] := by
  cases k with
  | datum d => exact absurd rfl (hk d)
  | _ => rw [codeFoot]; intro d e; cases e

theorem codeFoot_var (h : Array Slot) (w : UInt64) (x : Var) : codeFoot h w (.var x) = [] := by
  rw [codeFoot]

theorem codeFoot_set (h : Array Slot) (w : UInt64) (x : Var) (e : Expr) :
    codeFoot h w (.set x e) = codeFoot h (fb h w) e := by
  rw [codeFoot]; rfl

theorem chainFoot_nil (h : Array Slot) (w : UInt64) : chainFoot h w [] = [] := by
  rw [chainFoot]

theorem chainFoot_cons (h : Array Slot) (w : UInt64) (e : Expr) (es : List Expr) :
    chainFoot h w (e :: es) = codeFoot h (fa h w) e ++ chainFoot h (fb h w) es := by
  rw [chainFoot]; rfl

theorem chainFoot_cons_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (e : Expr)
    (es : List Expr) :
    chainFoot h (ref i) (e :: es) = codeFoot h (h[i]!).a e ++ chainFoot h (h[i]!).b es := by
  rw [chainFoot_cons, fa_ref_eq h hi, fb_ref_eq h hi]

theorem codeFoot_ite (h : Array Slot) (w : UInt64) (c a b : Expr) :
    codeFoot h w (.ite c a b) = chainFoot h (fa h w) [c, a, b] := by
  rw [codeFoot, chainFoot_cons, chainFoot_cons, chainFoot_cons, chainFoot_nil, List.append_nil,
    List.append_assoc]
  rfl

theorem chainLastFoot_eq (h : Array Slot) :
    ∀ (w : UInt64) (body : List Expr) (last : Expr),
      chainLastFoot h w body last = chainFoot h w (body ++ [last])
  | w, [], last => by
    rw [chainLastFoot, List.nil_append, chainFoot_cons, chainFoot_nil, List.append_nil]; rfl
  | w, e :: es, last => by
    rw [chainLastFoot, List.cons_append, chainFoot_cons, chainLastFoot_eq h _ es last]; rfl

theorem codeFoot_lam (h : Array Slot) (w : UInt64) (fs : List Var) (r : Option Var)
    (body : List Expr) (last : Expr) :
    codeFoot h w (.lam fs r body last) = chainFoot h (fc h w) (body ++ [last]) := by
  rw [codeFoot, chainLastFoot_eq]; rfl

theorem codeFoot_app (h : Array Slot) (w : UInt64) (f : Expr) (args : List Expr) :
    codeFoot h w (.app f args) = codeFoot h (fa h w) f ++ chainFoot h (fb h w) args := by
  rw [codeFoot]; rfl

theorem codeFoot_set_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (x : Var) (e : Expr) :
    codeFoot h (ref i) (.set x e) = codeFoot h (h[i]!).b e := by
  rw [codeFoot_set, fb_ref_eq h hi]

theorem codeFoot_ite_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (c a b : Expr) :
    codeFoot h (ref i) (.ite c a b) = chainFoot h (h[i]!).a [c, a, b] := by
  rw [codeFoot_ite, fa_ref_eq h hi]

theorem codeFoot_lam_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (fs : List Var)
    (r : Option Var) (body : List Expr) (last : Expr) :
    codeFoot h (ref i) (.lam fs r body last) = chainFoot h (h[i]!).c (body ++ [last]) := by
  rw [codeFoot_lam, fc_ref_eq h hi]

theorem codeFoot_app_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (f : Expr)
    (args : List Expr) :
    codeFoot h (ref i) (.app f args) = codeFoot h (h[i]!).a f ++ chainFoot h (h[i]!).b args := by
  rw [codeFoot_app, fa_ref_eq h hi, fb_ref_eq h hi]

theorem topFoot_expr (h : Array Slot) (w : UInt64) (e : Expr) :
    topFoot h w (.expr e) = codeFoot h w e := rfl

theorem topFoot_define (h : Array Slot) (w : UInt64) (x : Sym) (e : Expr) :
    topFoot h w (.define x e) = codeFoot h (fb h w) e := rfl

theorem topChainFoot_nil (h : Array Slot) (w : UInt64) : topChainFoot h w [] = [] := rfl

theorem topChainFoot_cons (h : Array Slot) (w : UInt64) (f : TopForm) (fs : List TopForm) :
    topChainFoot h w (f :: fs) = topFoot h (fa h w) f ++ topChainFoot h (fb h w) fs := rfl

/-! ## The footprint of code under writes of other slots -/

/-- A code node of `N` keeps its slot in an arena that keeps the code slots of `N`. -/
theorem CodeAt.slot_same {h h' : Array Slot} {N : Nat → Prop} {w : UInt64} {i : Nat}
    {sub : UInt64} (hcode : CodeSame h h' N) (hc : CodeAt h N w i sub)
    (hsub : sub < 65536 := by decide) : h'[i]! = h[i]! :=
  (hc.frame (fun _ x => x) hcode hsub).2

mutual

/-- The literals' footprint of code in an arena that keeps the code's nodes and the data below
`tc`. -/
theorem CodeRep.codeFoot_same {h h' : Array Slot} {t tc : Nat} {N : Nat → Prop}
    (hcode : CodeSame h h' N) (hdat : DataSame h h' tc) {σ : List Var} {w : UInt64} {e : Expr} :
    CodeRep h t N (ExpConst h tc) σ w e → codeFoot h' w e = codeFoot h w e
  | .const (k := k) ha hk => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    cases k with
    | datum d =>
      rw [codeFoot_const_ref h' (by omega), codeFoot_const_ref h (by omega), e,
        DatumRep.footList_same hdat hk]
    | _ => rw [codeFoot_const_other _ _ (by intro d e; cases e),
        codeFoot_const_other _ _ (by intro d e; cases e)]
  | .lref .. => by rw [codeFoot_var, codeFoot_var]
  | .gref .. => by rw [codeFoot_var, codeFoot_var]
  | .lset ha _ _ _ he => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_set_ref h' (by omega), codeFoot_set_ref h (by omega), e,
      CodeRep.codeFoot_same hcode hdat he]
  | .gset ha _ _ he => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_set_ref h' (by omega), codeFoot_set_ref h (by omega), e,
      CodeRep.codeFoot_same hcode hdat he]
  | .ite ha hch => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_ite_ref h' (by omega), codeFoot_ite_ref h (by omega), e,
      ChainRep.chainFoot_same hcode hdat hch]
  | .lam ha _ _ _ hch => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_lam_ref h' (by omega), codeFoot_lam_ref h (by omega), e,
      ChainRep.chainFoot_same hcode hdat hch]
  | .app ha hf hargs _ => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [codeFoot_app_ref h' (by omega), codeFoot_app_ref h (by omega), e,
      CodeRep.codeFoot_same hcode hdat hf, ChainRep.chainFoot_same hcode hdat hargs]

/-- The literals' footprint of a chain in an arena that keeps the chain's nodes and the data below
`tc`. -/
theorem ChainRep.chainFoot_same {h h' : Array Slot} {t tc : Nat} {N : Nat → Prop}
    (hcode : CodeSame h h' N) (hdat : DataSame h h' tc) {σ : List Var} {w : UInt64}
    {es : List Expr} :
    ChainRep h t N (ExpConst h tc) σ w es → chainFoot h' w es = chainFoot h w es
  | .nil => by rw [chainFoot_nil, chainFoot_nil]
  | .cons ha he hes => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [chainFoot_cons_ref h' (by omega), chainFoot_cons_ref h (by omega), e,
      CodeRep.codeFoot_same hcode hdat he, ChainRep.chainFoot_same hcode hdat hes]

end

/-- The literals' footprint of a top-level form in an arena that keeps its nodes and the data
below `tc`. -/
theorem TopRep.topFoot_same {h h' : Array Slot} {t tc : Nat} {N : Nat → Prop}
    (hcode : CodeSame h h' N) (hdat : DataSame h h' tc) {w : UInt64} {f : TopForm} :
    TopRep h t N (ExpConst h tc) w f → topFoot h' w f = topFoot h w f
  | .expr hc => hc.codeFoot_same hcode hdat
  | .define ha _ hc => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [topFoot_define, topFoot_define, fb_ref_eq h' (by omega), fb_ref_eq h (by omega), e,
      hc.codeFoot_same hcode hdat]

/-- The literals' footprint of a chain of top-level forms in an arena that keeps its nodes and the
data below `tc`. -/
theorem TopChainRep.topChainFoot_same {h h' : Array Slot} {t tc : Nat} {N : Nat → Prop}
    (hcode : CodeSame h h' N) (hdat : DataSame h h' tc) {w : UInt64} {fs : List TopForm} :
    TopChainRep h t N (ExpConst h tc) w fs → topChainFoot h' w fs = topChainFoot h w fs
  | .nil => rfl
  | .cons ha hf hfs => by
    have e := ha.slot_same hcode
    obtain ⟨hw, _, _, hi, _⟩ := ha
    subst hw
    rw [topChainFoot_cons, topChainFoot_cons, fa_ref_eq h' (by omega), fa_ref_eq h (by omega),
      fb_ref_eq h' (by omega), fb_ref_eq h (by omega), e, hf.topFoot_same hcode hdat,
      TopChainRep.topChainFoot_same hcode hdat hfs]

/-! ## Literals in a set of slots -/

theorem LitsIn.mono {h : Array Slot} {w : UInt64} {e : Expr} {U V : Nat → Prop}
    (hl : LitsIn h w e U) (hUV : ∀ j, U j → V j) : LitsIn h w e V :=
  ⟨hl.1, fun j hj => hUV j (hl.2 j hj)⟩

/-- Literals with the footprint of other literals. -/
theorem LitsIn.of_eq {h h' : Array Slot} {w w' : UInt64} {e e' : Expr} {U : Nat → Prop}
    (he : codeFoot h' w' e' = codeFoot h w e) (hl : LitsIn h w e U) : LitsIn h' w' e' U := by
  unfold LitsIn; rw [he]; exact hl

/-- Code without literals. -/
theorem LitsIn.of_nil {h : Array Slot} {w : UInt64} {e : Expr} {U : Nat → Prop}
    (he : codeFoot h w e = []) : LitsIn h w e U :=
  ⟨by rw [he]; exact List.nodup_nil, by rw [he]; intro j hj; cases hj⟩

theorem LitsIn.var (h : Array Slot) (w : UInt64) (x : Var) (U : Nat → Prop) :
    LitsIn h w (.var x) U := LitsIn.of_nil (codeFoot_var h w x)

/-- A constant node at slot `i` whose field `a` represents the datum `d` without repeats inside
`U`. -/
theorem LitsIn.const {h : Array Slot} {i : Nat} (hi : i < 2 ^ 61) {d : Datum} {U : Nat → Prop}
    (hn : (footList h (h[i]!).a d).Nodup) (hU : ∀ j ∈ footList h (h[i]!).a d, U j) :
    LitsIn h (ref i) (.const (.datum d)) U := by
  unfold LitsIn; rw [codeFoot_const_ref h hi]
  split
  · exact ⟨hn, hU⟩
  · exact ⟨List.nodup_nil, fun j hj => by cases hj⟩

/-- The literals of a code whose footprint is the footprints of two parts that lie in disjoint
parts `X` and `Y` of a list without repeats. -/
theorem LitsIn.append {h : Array Slot} {w : UInt64} {e : Expr} {U : Nat → Prop} {A B X Y : List Nat}
    (he : codeFoot h w e = A ++ B) (hA : A.Nodup) (hB : B.Nodup) (hAX : ∀ j ∈ A, j ∈ X)
    (hBY : ∀ j ∈ B, j ∈ Y) (hXY : (X ++ Y).Nodup) (hU : ∀ j ∈ X ++ Y, U j) : LitsIn h w e U := by
  unfold LitsIn; rw [he]
  refine ⟨nodup_append_of_parts hA hB hAX hBY hXY, fun j hj => hU j ?_⟩
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append_left _ (hAX j h)
  · exact List.mem_append_right _ (hBY j h)

end Demos.Scheme.Refinement
