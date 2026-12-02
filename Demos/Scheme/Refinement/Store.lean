module

public import Demos.Scheme.Refinement.Read

@[expose] public section

/-! The stores of the two machines: a step that only allocates keeps the relation of the store,
the top-level environment, and the map, when the map grows by the places of the fresh slots with
their contents; a store write at a place is the reference's `write` at its location; and a
top-level definition of a new variable binds the symbol's field `b` as the place of a fresh
location. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- The stability of a top-level relation under the evolution of the arena and the growth of the
map. -/
def TopRel.Stable (T : TopRel) : Prop :=
  ∀ φ φ' h h' t t' w pending rest, Keep φ' h t h' → Grows φ φ' h t → t ≤ t' →
    T φ h t w pending rest → T φ' h' t' w pending rest

theorem Grows.refl (φ : LocMap) (h : Array Slot) (t : Nat) : Grows φ φ h t :=
  ⟨fun _ _ e => e, fun _ _ e e' => by rw [e] at e'; cases e'⟩

theorem PlaceVal.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel}
    (hT : T.Stable) (hk : Keep φ' h t h') (hg : Grows φ φ' h t) (ht : t ≤ t') {p : Place}
    {v : Val} (hp : PlaceVal φ h t T p v)
    (hsame : ∀ i, p.slot = some i → h'[i]! = h[i]!) : PlaceVal φ' h' t' T p v := by
  cases p with
  | field i f =>
    show ValRep φ' h' t' T ((h'[i]!).field f) v
    rw [hsame i rfl]
    exact ValRep.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hk hg ht hr) hk hg ht hp
  | byte i k =>
    obtain ⟨c, hv, hc, hk24, hkc, hb⟩ := hp
    exact ⟨c, hv, hc, hk24, by rw [hsame i rfl]; exact hkc,
      by unfold chunkByte at hb ⊢; rw [hsame i rfl]; exact hb⟩
  | obj _ => trivial
  | prim _ => trivial

/-- A step that only allocates: the slots below `t` are as before, the reference's store extends
the old one with the same top-level environment, and every new location has a place whose content
represents it. -/
theorem StoreRep.grow {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel} {s s' : State}
    (hT : T.Stable) (hs : StoreRep φ h t T s) (hag : ∀ i < t, h'[i]! = h[i]!)
    (hg : Grows φ φ' h t) (ht : t ≤ t') (hφ : MapOk φ t)
    (hpre : s.store <+: s'.store)
    (hnew : ∀ l p, φ' l = some p → φ l = none →
      l < s'.store.length ∧ PlaceVal φ' h' t' T p (s'.read l)) :
    StoreRep φ' h' t' T s' := by
  intro l p hl
  cases e : φ l with
  | none => exact hnew l p hl e
  | some q =>
    have hq : φ' l = some q := hg.1 l q e
    rw [hl] at hq
    obtain rfl : p = q := Option.some.inj hq
    obtain ⟨hlt, hpv⟩ := hs l p e
    obtain ⟨extra, hex⟩ := hpre
    have hlen : l < s'.store.length := by
      rw [← hex, List.length_append]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    refine ⟨hlen, ?_⟩
    have hread : s'.read l = s.read l := by
      unfold State.read; rw [← hex]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hread]
    exact PlaceVal.keep hT (keep_of_agree φ' hag) hg ht hpv fun i hi =>
      hag i (hφ.below l p i e hi)

/-- The top-level environment after a step that only allocates. -/
theorem GlobalsRep.grow {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hgl : GlobalsRep φ h t s) (hag : ∀ i < t, h'[i]! = h[i]!) (hg : Grows φ φ' h t)
    (hsym : ∀ i x, SymAt h' t' (ref i) i x → SymAt h t (ref i) i x)
    (hglob : s'.globals = s.globals)
    (hnew : ∀ l p, φ' l = some p → φ l = none → ∀ i, p.slot = some i → t ≤ i) :
    GlobalsRep φ' h' t' s' := by
  intro i x hx
  have hx' := hsym i x hx
  have hit : i < t := hx'.1.2.2.1
  have hglobal : s'.global x = s.global x := by unfold State.global; rw [hglob]
  rw [hglobal, hag i hit]
  rcases hgl i x hx' with ⟨hb, hn, hno⟩ | ⟨l, hl, hp⟩
  · refine Or.inl ⟨hb, hn, fun l e => ?_⟩
    cases e' : φ l with
    | none => have := hnew l _ e e' i rfl; omega
    | some q => have := hg.1 l q e'; rw [e] at this; cases this; exact hno l e'
  · exact Or.inr ⟨l, hl, hg.1 l _ hp⟩

end Demos.Scheme.Refinement

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

theorem Keep.symm {φ : LocMap} {h h' : Array Slot} {t : Nat} (hk : Keep φ h t h') :
    Keep φ h' t h := by
  intro i hi
  obtain ⟨k1, f1⟩ := hk i hi
  refine ⟨k1.symm, fun f => ?_⟩
  rcases f1 f with e | e
  · exact Or.inl e.symm
  · rw [k1]; exact Or.inr e

/-- A slot whose kind byte is not 0 lies in the arena: a read beyond it gives the default slot. -/
theorem lt_size_of_kind {h : Array Slot} {i : Nat} (hk : kindByte (h[i]!).kind ≠ 0) :
    i < h.size := by
  by_contra hn
  rw [getElem!_neg h i (by omega)] at hk
  exact hk rfl

theorem lt_size_of_storeField {h : Array Slot} {i : Nat} {f : Fin 4}
    (hf : storeField (h[i]!).kind f) : i < h.size := by
  by_contra hn
  rw [getElem!_neg h i (by omega)] at hf
  revert hf; revert f; decide

theorem State.read_write (s : State) {l l' : Loc} (hl : l < s.store.length) (v : Val) :
    (s.write l v).read l' = if l' = l then v else s.read l' := by
  unfold State.read State.write
  simp only [List.getD_eq_getElem?_getD]
  by_cases e : l' = l
  · subst e; simp [List.getElem?_set_self hl]
  · simp [e, List.getElem?_set_ne (Ne.symm e)]

theorem State.write_length (s : State) (l : Loc) (v : Val) :
    (s.write l v).store.length = s.store.length := by
  unfold State.write; simp

/-- A store write at the place of a location: the arena's write of `w` in field `f` of slot `i`
and the reference's write of `v` at `l`, where `w` represents `v`. -/
theorem StoreRep.write {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hT : T.Stable) (hs : StoreRep φ h t T s) (hφ : MapOk φ t)
    {l : Loc} {i : Nat} {f : Fin 4} (hl : φ l = some (.field i f))
    (hf : storeField (h[i]!).kind f) {w : UInt64} {v : Val} (hw : ValRep φ h t T w v) :
    StoreRep φ (h.set! i ((h[i]!).set f w)) t T (s.write l v) := by
  have hit : i < t := hφ.below l _ i hl rfl
  have hk : Keep φ h t (h.set! i ((h[i]!).set f w)) := keep_set_place hf ⟨l, Or.inl hl⟩
  have hget : ∀ j, (h.set! i ((h[i]!).set f w))[j]! = if j = i then (h[i]!).set f w else h[j]! :=
    fun j => set_get (lt_size_of_storeField hf) _ j
  have hlt := (hs l _ hl).1
  intro l' p hl'
  refine ⟨by rw [State.write_length]; exact (hs l' p hl').1, ?_⟩
  rw [State.read_write s hlt]
  have hval : ∀ {u : UInt64} {x : Val}, ValRep φ h t T u x →
      ValRep φ (h.set! i ((h[i]!).set f w)) t T u x := fun hx =>
    ValRep.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hk (Grows.refl φ h t) le_rfl hr) hk
      (Grows.refl φ h t) le_rfl hx
  by_cases e : l' = l
  · subst e
    rw [if_pos rfl]
    obtain rfl : p = .field i f := by rw [hl] at hl'; exact (Option.some.inj hl').symm
    show ValRep φ _ t T (((h.set! i ((h[i]!).set f w))[i]!).field f) v
    rw [hget i, if_pos rfl, Slot.set_field, if_pos rfl]
    exact hval hw
  · rw [if_neg e]
    have hpv := (hs l' p hl').2
    cases p with
    | field j g =>
      show ValRep φ _ t T (((h.set! i ((h[i]!).set f w))[j]!).field g) (s.read l')
      have hne : ¬ (j = i ∧ g = f) := by
        rintro ⟨rfl, rfl⟩; exact e (hφ.inj l' l _ hl' hl)
      rw [hget j]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, Slot.set_field, if_neg (fun hg => hne ⟨rfl, hg⟩)]
        exact hval hpv
      · rw [if_neg hj]; exact hval hpv
    | byte j k =>
      obtain ⟨c, hv, hc, hk24, hkc, hb⟩ := hpv
      have hj : j ≠ i := by
        rintro rfl; exact hφ.sep l l' j f k hl hl'
      refine ⟨c, hv, hc, hk24, by rw [hget j, if_neg hj]; exact hkc, ?_⟩
      unfold chunkByte at hb ⊢; rw [hget j, if_neg hj]; exact hb
    | obj _ => trivial
    | prim _ => trivial

/-- The top-level environment after a store write at a place. -/
theorem GlobalsRep.write {φ : LocMap} {h : Array Slot} {t : Nat} {s : State}
    (hgl : GlobalsRep φ h t s) (hφ : MapOk φ t) {l : Loc} {i : Nat}
    {f : Fin 4} (hl : φ l = some (.field i f)) (hf : storeField (h[i]!).kind f) {w : UInt64}
    {v : Val} : GlobalsRep φ (h.set! i ((h[i]!).set f w)) t (s.write l v) := by
  have hit : i < t := hφ.below l _ i hl rfl
  have hk : Keep φ h t (h.set! i ((h[i]!).set f w)) := keep_set_place hf ⟨l, Or.inl hl⟩
  intro j x hx
  have hx' : SymAt h t (ref j) j x := hx.keep hk.symm le_rfl
  have hglobal : (s.write l v).global x = s.global x := rfl
  rw [hglobal]
  have hjt : j < t := hx'.1.2.2.1
  rcases hgl j x hx' with ⟨hb, hn, hno⟩ | ⟨l', hl', hp⟩
  · refine Or.inl ⟨?_, hn, hno⟩
    rw [set_get (lt_size_of_storeField hf) _ j]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl]
      have hf1 : f ≠ 1 := by rintro rfl; exact hno l hl
      show ((h[j]!).set f w).field 1 = UNBOUND
      rw [Slot.set_field, if_neg (Ne.symm hf1 ∘ Eq.symm ∘ Eq.symm)]; exact hb
    · rw [if_neg hj]; exact hb
  · exact Or.inr ⟨l', hl', hp⟩

end Demos.Scheme.Refinement

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- The map with the location `l` at the place `p`. -/
def LocMap.set (φ : LocMap) (l : Loc) (p : Place) : LocMap :=
  fun l' => if l' = l then some p else φ l'

theorem LocMap.set_sub {φ : LocMap} {l : Loc} (hl : φ l = none) (p : Place) :
    φ.Sub (φ.set l p) := by
  intro l' q e
  unfold LocMap.set
  by_cases h : l' = l
  · subst h; rw [hl] at e; cases e
  · rw [if_neg h]; exact e

/-- A new location at a place of a fresh slot, from `t` below `t'`. -/
theorem MapOk.set_fresh {φ : LocMap} {t t' : Nat} (hφ : MapOk φ t) (ht : t ≤ t') {l : Loc}
    (hl : φ l = none) {p : Place} {i : Nat} (hp : p.slot = some i) (hi : t ≤ i) (hi' : i < t') :
    MapOk (φ.set l p) t' := by
  have hold : ∀ l' q, φ l' = some q → q ≠ p := by
    intro l' q e hq; subst hq
    have := hφ.below l' _ i e hp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b q ha hb
    unfold LocMap.set at ha hb
    by_cases e1 : a = l <;> by_cases e2 : b = l
    · rw [e1, e2]
    · rw [if_pos e1] at ha; rw [if_neg e2] at hb
      cases ha; exact absurd rfl (hold b _ hb)
    · rw [if_neg e1] at ha; rw [if_pos e2] at hb
      cases hb; exact absurd rfl (hold a _ ha)
    · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.inj a b q ha hb
  · intro a q j e hq
    unfold LocMap.set at e
    by_cases e1 : a = l
    · rw [if_pos e1] at e; cases e; rw [hp] at hq; cases hq; exact hi'
    · rw [if_neg e1] at e; have := hφ.below a q j e hq; omega
  · intro a b j f k ha hb
    unfold LocMap.set at ha hb
    by_cases e1 : a = l <;> by_cases e2 : b = l
    · rw [if_pos e1] at ha; rw [if_pos e2] at hb; rw [ha] at hb; cases hb
    · rw [if_pos e1] at ha; rw [if_neg e2] at hb
      cases ha
      have := hφ.below b _ j hb rfl
      rw [show j = i from Option.some.inj hp] at this; omega
    · rw [if_neg e1] at ha; rw [if_pos e2] at hb
      cases hb
      have := hφ.below a _ j ha rfl
      rw [show j = i from Option.some.inj hp] at this; omega
    · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.sep a b j f k ha hb
  · intro n q hq
    obtain ⟨c, hc, e⟩ := hφ.prims n q hq
    refine ⟨c, hc, ?_⟩
    unfold LocMap.set
    have : Demos.Scheme.Semantics.primTag q ≠ l := by
      rintro h; rw [h] at e; rw [hl] at e; cases e
    rw [if_neg this]; exact e

theorem Grows.set_fresh {φ : LocMap} {h : Array Slot} {t : Nat} {l : Loc} (hl : φ l = none)
    {p : Place} {i : Nat} (hp : p.slot = some i) (hi : t ≤ i) : Grows φ (φ.set l p) h t := by
  refine ⟨LocMap.set_sub hl p, fun l' q e e' j hj => ?_⟩
  unfold LocMap.set at e
  by_cases h1 : l' = l
  · rw [if_pos h1] at e; cases e; rw [hp] at hj; cases hj; exact Or.inl hi
  · rw [if_neg h1] at e; rw [e] at e'; cases e'

theorem Grows.trans {φ φ' φ'' : LocMap} {h h' : Array Slot} {t t' : Nat} (g1 : Grows φ φ' h t)
    (g2 : Grows φ' φ'' h' t') (ht : t ≤ t') (hag : ∀ i < t, (h'[i]!).kind = (h[i]!).kind) :
    Grows φ φ'' h t := by
  refine ⟨fun l p e => g2.1 l p (g1.1 l p e), fun l p e e' i hi => ?_⟩
  cases e1 : φ' l with
  | none =>
    rcases g2.2 l p e e1 i hi with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · by_cases hit : i < t
      · exact Or.inr ⟨by rw [← hag i hit]; exact h1, h2⟩
      · exact Or.inl (by omega)
  | some q =>
    have := g2.1 l q e1
    rw [e] at this; cases this
    exact g1.2 l p e1 e' i hi

/-- A top-level definition of a variable that has no top-level location: the reference's fresh
location holds the value, and the symbol's field `b` becomes its place. -/
theorem define_new {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hT : T.Stable) (hs : StoreRep φ h t T s) (hgl : GlobalsRep φ h t s) (hφ : MapOk φ t)
    (hu : SymsUnique h t) {i : Nat} {x : Sym} (hx : SymAt h t (ref i) i x)
    (hnone : s.global x = none) {w : UInt64} {v : Val} (hw : ValRep φ h t T w v) :
    let φ' := φ.set s.store.length (.field i 1)
    let h' := h.set! i ((h[i]!).set 1 w)
    let s' : State := { (s.alloc v).2 with globals := (x, s.store.length) :: (s.alloc v).2.globals }
    StoreRep φ' h' t T s' ∧ GlobalsRep φ' h' t s' ∧ MapOk φ' t ∧ Keep φ' h t h' ∧
      Grows φ φ' h t := by
  intro φ' h' s'
  have hit : i < t := hx.1.2.2.1
  have hkb : kindByte (h[i]!).kind = K_SYMBOL := by
    rw [hx.2.1]; exact kindByte_symbol _ (kwCode_lt x)
  have hsf : storeField (h[i]!).kind 1 := by
    unfold storeField; rw [hkb]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]
  -- the unbound symbol's field holds no place
  have hfree : ∀ l, φ l ≠ some (.field i 1) := by
    rcases hgl i x hx with ⟨_, _, hno⟩ | ⟨l, hl, _⟩
    · exact hno
    · rw [hnone] at hl; cases hl
  have hlen : φ s.store.length = none := by
    cases e : φ s.store.length with
    | none => rfl
    | some p => exact absurd (hs _ p e).1 (Nat.lt_irrefl _)
  have hsub : φ.Sub φ' := LocMap.set_sub hlen _
  have hk : Keep φ' h t h' := keep_set_place hsf ⟨s.store.length, Or.inl (by
    show φ.set s.store.length (.field i 1) s.store.length = _
    unfold LocMap.set; rw [if_pos rfl])⟩
  have hg : Grows φ φ' h t := by
    refine ⟨hsub, fun l p e e' j hj => ?_⟩
    show t ≤ j ∨ (kindByte (h[j]!).kind = K_SYMBOL ∧ p = .field j 1)
    unfold φ' LocMap.set at e
    by_cases h1 : l = s.store.length
    · rw [if_pos h1] at e; cases e; cases hj; exact Or.inr ⟨hkb, rfl⟩
    · rw [if_neg h1] at e; rw [e] at e'; cases e'
  have hget : ∀ j, h'[j]! = if j = i then (h[i]!).set 1 w else h[j]! :=
    fun j => set_get (lt_size_of_storeField hsf) _ j
  have hval : ∀ {u : UInt64} {y : Val}, ValRep φ h t T u y → ValRep φ' h' t T u y := fun hy =>
    ValRep.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hk hg le_rfl hr) hk hg le_rfl hy
  have hφ' : MapOk φ' t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b q ha hb
      unfold φ' LocMap.set at ha hb
      by_cases e1 : a = s.store.length <;> by_cases e2 : b = s.store.length
      · rw [e1, e2]
      · rw [if_pos e1] at ha; rw [if_neg e2] at hb; cases ha; exact absurd hb (hfree b)
      · rw [if_neg e1] at ha; rw [if_pos e2] at hb; cases hb; exact absurd ha (hfree a)
      · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.inj a b q ha hb
    · intro a q j e hq
      unfold φ' LocMap.set at e
      by_cases e1 : a = s.store.length
      · rw [if_pos e1] at e; cases e; cases hq; exact hit
      · rw [if_neg e1] at e; exact hφ.below a q j e hq
    · intro a b j f k ha hb
      unfold φ' LocMap.set at ha hb
      by_cases e1 : a = s.store.length <;> by_cases e2 : b = s.store.length
      · rw [if_pos e1] at ha; rw [if_pos e2] at hb; rw [ha] at hb; cases hb
      · rw [if_pos e1] at ha; rw [if_neg e2] at hb
        cases ha
        -- a byte place lies on a chunk, not on the symbol
        obtain ⟨c, _, _, _, hkc, _⟩ := (hs b _ hb).2
        rw [hkb] at hkc; exact absurd hkc (by decide)
      · rw [if_neg e1] at ha; rw [if_pos e2] at hb; cases hb
      · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.sep a b j f k ha hb
    · intro n q hq
      obtain ⟨c, hc, e⟩ := hφ.prims n q hq
      exact ⟨c, hc, hsub _ _ e⟩
  have hφl : φ' s.store.length = some (.field i 1) := by
    show φ.set s.store.length (.field i 1) s.store.length = _
    unfold LocMap.set; rw [if_pos rfl]
  have hφo : ∀ l, l ≠ s.store.length → φ' l = φ l := fun l hl => by
    show φ.set s.store.length (.field i 1) l = _
    unfold LocMap.set; rw [if_neg hl]
  have hread : ∀ l, l < s.store.length → s'.read l = s.read l := fun l hl => by
    show (s.store ++ [v]).getD l .undefined = s.store.getD l .undefined
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  refine ⟨?_, ?_, hφ', hk, hg⟩
  · intro l p hl
    by_cases e : l = s.store.length
    · subst e
      rw [hφl] at hl; cases hl
      refine ⟨by show _ < (s.store ++ [v]).length; simp, ?_⟩
      have : s'.read s.store.length = v := by
        show (s.store ++ [v]).getD s.store.length .undefined = v
        simp
      rw [this]
      show ValRep φ' h' t T ((h'[i]!).field 1) v
      rw [hget i, if_pos rfl, Slot.set_field, if_pos rfl]
      exact hval hw
    · rw [hφo l e] at hl
      obtain ⟨hlt, hpv⟩ := hs l p hl
      refine ⟨by
        show _ < (s.store ++ [v]).length
        rw [List.length_append]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
      rw [hread l hlt]
      cases p with
      | field j g =>
        show ValRep φ' h' t T ((h'[j]!).field g) (s.read l)
        rw [hget j]
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, Slot.set_field]
          by_cases hg1 : g = 1
          · subst hg1; exact absurd hl (hfree l)
          · rw [if_neg hg1]; exact hval hpv
        · rw [if_neg hj]; exact hval hpv
      | byte j k =>
        obtain ⟨c, hv, hc, hk24, hkc, hb⟩ := hpv
        have hj : j ≠ i := by rintro rfl; rw [hkb] at hkc; exact absurd hkc (by decide)
        exact ⟨c, hv, hc, hk24, by rw [hget j, if_neg hj]; exact hkc,
          by unfold chunkByte at hb ⊢; rw [hget j, if_neg hj]; exact hb⟩
      | obj _ => trivial
      | prim _ => trivial
  · intro j y hy
    have hy' : SymAt h t (ref j) j y := hy.keep hk.symm le_rfl
    have hjt : j < t := hy'.1.2.2.1
    have hglob : s'.global y = if y = x then some s.store.length else s.global y := by
      show ((x, s.store.length) :: s.globals).lookup y = _
      rw [List.lookup_cons]
      by_cases e : y = x
      · subst e; simp
      · have : (y == x) = false := by simp [e]
        rw [this, if_neg e]; rfl
    by_cases hj : j = i
    · subst hj
      have : y = x := SymObj.unique ⟨j, hy'⟩ ⟨j, hx⟩
      subst this
      exact Or.inr ⟨s.store.length, by rw [hglob, if_pos rfl], hφl⟩
    · have hyx : y ≠ x := by
        rintro rfl; exact hj (hu j i y hy' hx)
      rw [hglob, if_neg hyx]
      have hb : (h'[j]!).b = (h[j]!).b := by rw [hget j, if_neg hj]
      rcases hgl j y hy' with ⟨hb', hn, hno⟩ | ⟨l, hl, hp⟩
      · refine Or.inl ⟨by rw [hb]; exact hb', hn, fun l e => ?_⟩
        by_cases el : l = s.store.length
        · subst el; rw [hφl] at e; cases e; exact hj rfl
        · rw [hφo l el] at e; exact hno l e
      · exact Or.inr ⟨l, hl, hsub _ _ hp⟩

end Demos.Scheme.Refinement
