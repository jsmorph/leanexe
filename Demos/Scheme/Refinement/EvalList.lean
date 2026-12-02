module

public import Demos.Scheme.Refinement.EvalArg

@[expose] public section

/-! Lists that the machine builds and walks.

`EvalOk.grow` states the invariants of evaluation after a run of allocations that adds locations
on fresh slots, and `EvalOk.consAt` the case of one fresh mutable pair, the reference's `cons`
with two fresh locations, its car and its cdr.  `Chain` is the machine's chain of pairs from a word
to `()`, whose slots are distinct, so that a chain in the arena has fewer than `2^24` pairs and the
machine's walks, whose fuel is `2^24`, reach its end. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## New locations -/

/-- A new location at a field that no location holds, on a slot without byte places. -/
theorem MapOk.set_new {φ : LocMap} {t t' : Nat} (hφ : MapOk φ t) (ht : t ≤ t') {l : Loc}
    (hl : φ l = none) {i : Nat} {f : Fin 4} (hi : i < t')
    (hfree : ∀ l', φ l' ≠ some (.field i f)) (hnob : ∀ l' k, φ l' ≠ some (.byte i k)) :
    MapOk (φ.set l (.field i f)) t' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b q ha hb
    unfold LocMap.set at ha hb
    by_cases e1 : a = l <;> by_cases e2 : b = l
    · rw [e1, e2]
    · rw [if_pos e1] at ha; rw [if_neg e2] at hb
      cases ha; exact absurd hb (hfree b)
    · rw [if_neg e1] at ha; rw [if_pos e2] at hb
      cases hb; exact absurd ha (hfree a)
    · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.inj a b q ha hb
  · intro a q j e hq
    unfold LocMap.set at e
    by_cases e1 : a = l
    · rw [if_pos e1] at e; cases e; cases hq; exact hi
    · rw [if_neg e1] at e; have := hφ.below a q j e hq; omega
  · intro a b j g k ha hb
    unfold LocMap.set at ha hb
    by_cases e1 : a = l <;> by_cases e2 : b = l
    · rw [if_pos e1] at ha; rw [if_pos e2] at hb; rw [ha] at hb; cases hb
    · rw [if_pos e1] at ha; rw [if_neg e2] at hb
      cases ha; exact hnob b k hb
    · rw [if_pos e2] at hb; cases hb
    · rw [if_neg e1] at ha; rw [if_neg e2] at hb; exact hφ.sep a b j g k ha hb
  · intro q c hq
    have e := hφ.prims q c hq
    unfold LocMap.set
    have : Demos.Scheme.Semantics.primTag q ≠ l := by
      rintro h; rw [h] at e; rw [hl] at e; cases e
    rw [if_neg this]; exact e

/-- A location of the store's length has no place. -/
theorem StoreRep.none_of_ge {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {l : Loc} (hl : s.store.length ≤ l) : φ l = none := by
  cases e : φ l with
  | none => rfl
  | some q => exact absurd (Nat.lt_of_lt_of_le (hs _ q e).1 hl) (Nat.lt_irrefl _)

/-- The invariants of evaluation after allocations that extend the arena and add locations whose
places lie on fresh slots and hold their values; the locations in use before gain no places. -/
theorem EvalOk.grow {φ φ' : LocMap} {T : TopRel} {m m' : Machine} {s s' : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m m') (hg : Grows φ φ' m.heap m.top.toNat)
    (hmap : MapOk φ' m'.top.toNat) (hpre : s.store <+: s'.store) (hglob : s'.globals = s.globals)
    (hnew : ∀ l p, φ' l = some p → φ l = none →
      l < s'.store.length ∧ PlaceVal φ' m'.heap m'.top.toNat T p (s'.read l) ∧
      ∀ i, p.slot = some i → m.top.toNat ≤ i)
    (hold : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none) :
    EvalOk φ' T m' s' := by
  have he' := hx.evalOk hT he
  have hk : Keep φ m.heap m.top.toNat m'.heap := hx.keep φ
  have hsym : ∀ i x, SymAt m'.heap m'.top.toNat (ref i) i x →
      SymAt m.heap m.top.toNat (ref i) i x := by
    intro i x hx'
    have hit : i < m'.top.toNat := hx'.1.2.2.1
    have hkb : kindByte (m'.heap[i]!).kind = K_SYMBOL := by
      rw [hx'.2.1]; exact kindByte_symbol _ (kwCode_lt x)
    have hlt : i < m.top.toNat := by
      by_contra hn; exact hx.noSym i (by omega) hit hkb
    rw [hx.agree i hlt] at hkb
    obtain ⟨x', hx'', -⟩ := he.symsWf i hlt hkb
    have : x' = x := SymObj.unique ⟨i, hx''.keep hk hx.top⟩ ⟨i, hx'⟩
    rw [← this]; exact hx''
  refine ⟨hx.inv, hx.live, hmap, ?_, ?_, he'.syms, he'.symsWf, he'.chain, ?_, he'.links⟩
  · exact StoreRep.grow hT he.store hx.agree hg hx.top he.map hpre
      fun l p e e' => ⟨(hnew l p e e').1, (hnew l p e e').2.1⟩
  · exact GlobalsRep.grow he.globals hx.agree hg hsym hglob
      fun l p e e' => (hnew l p e e').2.2
  · exact he.fresh.grow hk hx.top hpre hglob hold

/-- The kind word of a fresh mutable pair. -/
abbrev PAIRM : UInt64 := mkKind K_PAIR 0 0 ||| MUTABLE

theorem kindByte_PAIRM : kindByte PAIRM = K_PAIR := by decide

/-- The map after a fresh mutable pair at slot `t` whose car and cdr are the locations `L` and
`L + 1`. -/
def consMap (φ : LocMap) (L t : Nat) : LocMap :=
  (φ.set L (.field t 0)).set (L + 1) (.field t 1)

/-- A fresh mutable pair at the old allocation index, whose car and cdr represent `a` and `d`: the
reference's `cons` with two fresh locations (§7.2's `cons`), whose places are the pair's fields. -/
theorem EvalOk.consAt {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m m') (htop : m'.top.toNat = m.top.toNat + 1)
    {wa wd c d : UInt64} (hslot : m'.heap[m.top.toNat]! = ⟨PAIRM, wa, wd, c, d⟩) {a b : Val}
    (ha : ValRep φ m.heap m.top.toNat T wa a) (hb : ValRep φ m.heap m.top.toNat T wd b) :
    let φ' := consMap φ s.store.length m.top.toNat
    Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T m' (s.cons a b true).2 ∧
      ValRep φ' m'.heap m'.top.toNat T (ref m.top.toNat) (s.cons a b true).1 := by
  intro φ'
  let L := s.store.length
  let t := m.top.toNat
  have hL : φ L = none := he.store.none_of_ge le_rfl
  have hL1 : φ (L + 1) = none := he.store.none_of_ge (by omega)
  have hold : ∀ l' q i, φ l' = some q → q.slot = some i → i < t :=
    fun l' q i e hq => he.map.below l' q i e hq
  have hm1 : MapOk (φ.set L (.field t 0)) (t + 1) :=
    he.map.set_new (by omega) hL (by omega)
      (fun l' e => Nat.lt_irrefl _ (hold l' _ t e rfl))
      (fun l' k e => Nat.lt_irrefl _ (hold l' _ t e rfl))
  have hL1' : (φ.set L (.field t 0)) (L + 1) = none := by
    unfold LocMap.set; rw [if_neg (show L + 1 ≠ L by omega)]; exact hL1
  have hm2 : MapOk φ' (t + 1) := by
    refine hm1.set_new le_rfl hL1' (by omega) ?_ ?_
    · intro l' e
      unfold LocMap.set at e
      by_cases e1 : l' = L
      · rw [if_pos e1] at e; cases e
      · rw [if_neg e1] at e; have := hold l' _ t e rfl; omega
    · intro l' k e
      unfold LocMap.set at e
      by_cases e1 : l' = L
      · rw [if_pos e1] at e; cases e
      · rw [if_neg e1] at e; have := hold l' _ t e rfl; omega
  have hsub : φ.Sub φ' := fun l p e => by
    have h1 : l ≠ L := by rintro rfl; rw [hL] at e; cases e
    have h2 : l ≠ L + 1 := by rintro rfl; rw [hL1] at e; cases e
    show (if l = L + 1 then _ else (if l = L then _ else φ l)) = _
    rw [if_neg h2, if_neg h1]; exact e
  have hnew : ∀ l p, φ' l = some p → φ l = none → (l = L ∧ p = .field t 0) ∨
      (l = L + 1 ∧ p = .field t 1) := by
    intro l p e e'
    change (if l = L + 1 then some (Place.field t 1) else
      (if l = L then some (Place.field t 0) else φ l)) = some p at e
    by_cases h2 : l = L + 1
    · rw [if_pos h2] at e; exact Or.inr ⟨h2, (Option.some.inj e).symm⟩
    · rw [if_neg h2] at e
      by_cases h1 : l = L
      · rw [if_pos h1] at e; exact Or.inl ⟨h1, (Option.some.inj e).symm⟩
      · rw [if_neg h1] at e; rw [e] at e'; cases e'
  have hg : Grows φ φ' m.heap t := by
    refine ⟨hsub, fun l p e e' i hi => Or.inl ?_⟩
    rcases hnew l p e e' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (cases hi; exact le_rfl)
  have hT' : ∀ w pending rest, T φ m.heap t w pending rest →
      T φ' m'.heap m'.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep φ') hg hx.top hr
  have hka := ha.keep hT' (hx.keep φ') hg hx.top
  have hkb := hb.keep hT' (hx.keep φ') hg hx.top
  have hs2 : (s.cons a b true).2.store = s.store ++ [a] ++ [b] := rfl
  have hv : (s.cons a b true).1 = .pair L (L + 1) true := by
    simp [State.cons, State.alloc, L]
  have hpos := he.inv.top_pos
  have hlt : t < 2 ^ 24 := by
    have := hx.inv.top_le; have := hx.inv.cap_le
    have hc : m'.cap = m.cap := hx.regs.2.2.1
    have := he.inv.top_le
    rw [htop] at *; rw [hc] at *; omega
  refine ⟨hg, ?_, ?_⟩
  · refine he.grow hT hx hg (by rw [htop]; exact hm2) (by rw [hs2]; simp) rfl ?_ ?_
    swap
    · intro l hl hn
      show (if l = L + 1 then _ else (if l = L then _ else φ l)) = none
      rw [ite_eq_right (show l ≠ L + 1 by omega), ite_eq_right (show l ≠ L by omega)]; exact hn
    intro l p e e'
    rcases hnew l p e e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by rw [hs2]; simp [L], ?_, fun i hi => by cases hi; exact le_rfl⟩
      show ValRep φ' m'.heap m'.top.toNat T (m'.heap[t]!).a ((s.cons a b true).2.read L)
      rw [hslot, show (s.cons a b true).2.read L = a by
        show (s.store ++ [a] ++ [b]).getD s.store.length .undefined = a; simp]
      exact hka
    · refine ⟨by rw [hs2]; simp [L], ?_, fun i hi => by cases hi; exact le_rfl⟩
      show ValRep φ' m'.heap m'.top.toNat T (m'.heap[t]!).b ((s.cons a b true).2.read (L + 1))
      rw [hslot, show (s.cons a b true).2.read (L + 1) = b by
        show (s.store ++ [a] ++ [b]).getD (s.store.length + 1) .undefined = b; simp]
      exact hkb
  · rw [hv]
    refine .pair (i := t) ⟨rfl, hpos, by omega, hlt⟩ (by rw [hslot]; rfl) ?_ ?_
    · show (if L = L + 1 then _ else (if L = L then _ else φ L)) = _
      rw [if_neg (by omega), if_pos rfl]
    · show (if L + 1 = L + 1 then _ else _) = _
      rw [if_pos rfl]

/-! ## Chains of pairs -/

/-- The machine's chain of pairs from `l` through the slots `is` to `()`, linked by field `b`. -/
inductive Chain (h : Array Slot) (t : Nat) : UInt64 → List Nat → Prop
  | nil : Chain h t NILV []
  | cons {l i is} : Obj t l i → kindByte (h[i]!).kind = K_PAIR → Chain h t (h[i]!).b is →
      Chain h t l (i :: is)

/-- The word of position `j` of a chain through `is`: the pair's reference, or `()` at the end. -/
def chainWord (is : List Nat) (j : Nat) : UInt64 := if j < is.length then ref is[j]! else NILV

theorem NILV_ne_ref {i : Nat} (hi : i < 2 ^ 61) : NILV ≠ ref i := ne_ref_of_tag (by decide) hi

theorem Chain.get {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is) :
    l = chainWord is 0 ∧ ∀ j < is.length, Obj t (ref is[j]!) is[j]! ∧
      kindByte (h[is[j]!]!).kind = K_PAIR ∧ (h[is[j]!]!).b = chainWord is (j + 1) := by
  induction hc with
  | nil => exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | @cons l i is ho hk _ ih =>
    refine ⟨by rw [ho.1]; unfold chainWord; simp, fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero]
      refine ⟨by have := ho; rw [ho.1] at this; exact this, hk, ?_⟩
      rw [ih.1]; unfold chainWord; simp
    | succ j =>
      have hj' : j < is.length := by simp at hj; omega
      obtain ⟨h1, h2, h3⟩ := ih.2 j hj'
      simp only [List.getElem!_cons_succ]
      refine ⟨h1, h2, ?_⟩
      rw [h3]; unfold chainWord; simp

theorem Chain.unique {h : Array Slot} {t : Nat} {l : UInt64} {is is' : List Nat}
    (hc : Chain h t l is) (hc' : Chain h t l is') : is = is' := by
  induction hc generalizing is' with
  | nil =>
    cases hc' with
    | nil => rfl
    | cons ho _ _ => exact absurd ho.1 (NILV_ne_ref ho.lt)
  | cons ho _ _ ih =>
    cases hc' with
    | nil => exact absurd ho.1 (NILV_ne_ref ho.lt)
    | cons ho' _ hr' =>
      have e := obj_unique ho ho'
      subst e
      rw [ih hr']

theorem Chain.drop {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is) :
    ∀ p (hp : p < is.length), Chain h t (ref is[p]) (is.drop p) := by
  induction hc with
  | nil => intro p hp; simp at hp
  | @cons l i is ho hk hr ih =>
    intro p hp
    cases p with
    | zero => show Chain h t (ref i) (i :: is); rw [← ho.1]; exact .cons ho hk hr
    | succ p => simpa using ih p (by simp at hp; omega)

theorem Chain.nodup {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is) :
    is.Nodup := by
  induction hc with
  | nil => exact List.nodup_nil
  | @cons l i is ho hk hr ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem hmem
    have h1 := hr.drop p hp
    rw [e, ← ho.1] at h1
    have := (Chain.cons ho hk hr).unique h1
    have := congrArg List.length this
    simp at this; omega

/-- A chain of the arena has fewer than `2^24` pairs. -/
theorem Chain.length_lt {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) : is.length < 2 ^ 24 := by
  have hsub : is ⊆ List.range' 1 (min t (2 ^ 24) - 1) := by
    intro i hi
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem hi
    obtain ⟨ho, _, _⟩ := hc.get.2 p hp
    rw [getElem!_pos is p hp, e] at ho
    have h1 := ho.2.2.1; have h2 := ho.2.2.2; have h3 := ho.2.1
    rw [List.mem_range']
    exact ⟨i - 1, by omega, by omega⟩
  have h4 : is.length ≤ min t (2 ^ 24) - 1 := by
    have := (hc.nodup.subperm hsub).length_le
    rwa [List.length_range'] at this
  have h6 := min_le_right t (2 ^ 24)
  omega

theorem Chain.agree {h h' : Array Slot} {t t' : Nat} (hag : ∀ i < t, h'[i]! = h[i]!)
    (ht : t ≤ t') {l : UInt64} {is : List Nat} (hc : Chain h t l is) : Chain h' t' l is := by
  induction hc with
  | nil => exact .nil
  | cons ho hk _ ih =>
    rw [← hag _ ho.2.2.1] at hk
    exact .cons (ho.mono ht) hk (by rw [hag _ ho.2.2.1]; exact ih)

theorem isPair_ref {h : Array Slot} {t i : Nat} (ho : Obj t (ref i) i)
    (hk : kindByte (h[i]!).kind = K_PAIR) : isPair h (ref i) = true := by
  unfold isPair isKind; rw [kindAt_obj h ho, hk]; rfl

theorem isPair_nil (h : Array Slot) : isPair h NILV = false := by
  unfold isPair isKind; rw [kindAt_of_tag h (by decide)]; rfl

theorem isPair_chainWord {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) (j : Nat) : isPair h (chainWord is j) = decide (j < is.length) := by
  unfold chainWord
  by_cases hj : j < is.length
  · rw [if_pos hj, decide_eq_true hj]
    obtain ⟨ho, hk, _⟩ := hc.get.2 j hj
    exact isPair_ref ho hk
  · rw [if_neg hj, decide_eq_false hj]; exact isPair_nil h

/-- An argument list is a chain whose cars represent the values. -/
theorem ArgList.chain {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {l : UInt64}
    {vs : List Val} (ha : ArgList φ h t T l vs) :
    ∃ is, Chain h t l is ∧ List.Forall₂ (fun i v => ValRep φ h t T (h[i]!).a v) is vs :=
  match ha with
  | .nil => ⟨[], .nil, .nil⟩
  | .cons ho hkb _ hv hr =>
    let ⟨is, hc, hf⟩ := ArgList.chain hr
    ⟨_ :: is, .cons ho hkb hc, .cons hv hf⟩

/-! ## Walks that allocate -/

/-- One step of a walk along a chain that conses a word of the current pair onto the list so far,
in a fresh mutable pair, and counts the steps: the step of `reverseOnto` (`g = fa`) and of the
loops of `carsAndCdrs`. -/
def walkStep (g : Array Slot → UInt64 → UInt64) (s : Machine × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 :=
  let m := allocSlot s.1 PAIRM (g s.1.heap s.2.1) s.2.2.1 0 0
  (m, fb s.1.heap s.2.1, m.val, s.2.2.2 + 1)

def walkCond (s : Machine × UInt64 × UInt64 × UInt64) : Bool :=
  s.1.status == 0 && isPair s.1.heap s.2.1

/-- A loop whose state projects onto the state of another loop with the same condition and steps
ends in the projection of its end. -/
theorem repeatWhile_proj {α β : Type} (p : α → β) {cond : α → Bool} {cond' : β → Bool}
    {step : α → α} {step' : β → β} (hc : ∀ a, cond a = cond' (p a))
    (hs : ∀ a, p (step a) = step' (p a)) (fuel : UInt64) (init : α) :
    p (LeanExe.repeatWhile fuel init cond step) = LeanExe.repeatWhile fuel (p init) cond' step' := by
  unfold LeanExe.repeatWhile
  generalize fuel.toNat = k
  induction k generalizing init with
  | zero => rfl
  | succ k ih =>
    rw [LeanExe.repeatWhile.go, LeanExe.repeatWhile.go, hc]
    split
    · rw [ih, hs]
    · rfl

/-- The walk without the count. -/
def dropCount (s : Machine × UInt64 × UInt64 × UInt64) : Machine × UInt64 × UInt64 :=
  (s.1, s.2.1, s.2.2.1)

theorem reverseOnto_eq (m : Machine) (l acc : UInt64) :
    reverseOnto m l acc =
      let st := LeanExe.repeatWhile 16777216 (m, l, acc, 0) walkCond (walkStep fa)
      { st.1 with val := st.2.2.1 } := by
  have := repeatWhile_proj dropCount (cond' := fun s => s.1.status == 0 && isPair s.1.heap s.2.1)
    (step' := fun s =>
      let x := fa s.1.heap s.2.1
      let next := fb s.1.heap s.2.1
      let m := allocSlot s.1 (mkKind K_PAIR 0 0 ||| MUTABLE) x s.2.2 0 0
      let v := m.val
      (m, next, v)) (cond := walkCond) (step := walkStep fa) (fun _ => rfl) (fun _ => rfl) 16777216 (m, l, acc, 0)
  unfold reverseOnto
  show (fun st : Machine × UInt64 × UInt64 => { st.1 with val := st.2.2 })
      (LeanExe.repeatWhile 16777216 (m, l, acc) _ _) =
    (fun st : Machine × UInt64 × UInt64 => { st.1 with val := st.2.2 })
      (dropCount (LeanExe.repeatWhile 16777216 (m, l, acc, 0) walkCond (walkStep fa)))
  rw [this]; rfl

/-- A walk from a machine whose free list is empty leaves the list empty. -/
theorem walk_free (g : Array Slot → UInt64 → UInt64) {m : Machine} (hf : m.free = NONE)
    (l acc c0 : UInt64) :
    (LeanExe.repeatWhile 16777216 (m, l, acc, c0) walkCond (walkStep g)).1.free = NONE :=
  LeanExe.Dialect.repeatWhile_induction (P := fun s : Machine × UInt64 × UInt64 × UInt64 =>
    s.1.free = NONE) hf fun _ hs _ => allocSlot_free hs _ _ _ _ _

theorem reverseOnto_free {m : Machine} (hf : m.free = NONE) (l acc : UInt64) :
    (reverseOnto m l acc).free = NONE := by
  rw [reverseOnto_eq]; exact walk_free fa hf l acc 0

/-- The `n` slots from `t` hold fresh mutable pairs in the order of their allocation: the pair at
`t + j` holds the word `w j` and refers to the pair before it, the first to `acc`. -/
def FreshPairs (h : Array Slot) (t : Nat) (acc : UInt64) (n : Nat) (w : Nat → UInt64) : Prop :=
  ∀ j < n, h[t + j]! = ⟨PAIRM, w j, if j = 0 then acc else ref (t + j - 1), 0, 0⟩

/-- The last of `n` fresh pairs from `t`, or `acc` when there are none. -/
def freshHead (t : Nat) (acc : UInt64) (n : Nat) : UInt64 := if n = 0 then acc else ref (t + n - 1)

theorem count_succ (a : UInt64) (j : Nat) : a + UInt64.ofNat j + 1 = a + UInt64.ofNat (j + 1) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
  omega

/-- The machine `m` with the arena `H`, the index `T`, and the value `V`, out of space. -/
def spaceOf (m : Machine) (H : Array Slot) (T V : UInt64) : Machine :=
  { m with heap := H, top := T, val := V, status := S_SPACE, detail := 0, mode := DONE }

/-- A walk along a chain of `n` pairs allocates `n` fresh pairs, or runs out of space when the
arena has fewer than `n` free slots. -/
theorem walk_spec (g : Array Slot → UInt64 → UInt64) {m : Machine} (hm : Inv m)
    (hl : m.status = 0) {l acc c0 : UInt64} {is : List Nat} (hc : Chain m.heap m.top.toNat l is)
    (hg : ∀ h' : Array Slot, (∀ x < m.top.toNat, h'[x]! = m.heap[x]!) →
      ∀ i ∈ is, g h' (ref i) = g m.heap (ref i)) :
    let st := LeanExe.repeatWhile 16777216 (m, l, acc, c0) walkCond (walkStep g)
    ((is.length = 0 ∨ m.top.toNat + is.length ≤ m.cap.toNat) ∧ Ext m st.1 ∧ SameRegs m st.1 ∧
      st.1.top.toNat = m.top.toNat + is.length ∧
      FreshPairs st.1.heap m.top.toNat acc is.length (fun j => g m.heap (ref is[j]!)) ∧
      st.2.2.1 = freshHead m.top.toNat acc is.length ∧ st.2.2.2 = c0 + UInt64.ofNat is.length) ∨
    (m.cap.toNat < m.top.toNat + is.length ∧ st.1.status = S_SPACE ∧
      (∀ x < m.top.toNat, st.1.heap[x]! = m.heap[x]!) ∧ m.cap.toNat ≤ st.1.top.toNat ∧
      st.1 = spaceOf m st.1.heap st.1.top st.1.val) := by
  intro st
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  have hn : is.length < 2 ^ 24 := hc.length_lt
  have hcap := hm.cap_le
  have hsize := hm.size
  have htl := hm.top_le
  have htp := hm.top_pos
  have hfuel : (16777216 : UInt64).toNat = 2 ^ 24 := rfl
  let slotq : Nat → Slot := fun q =>
    ⟨PAIRM, g m.heap (ref is[q]!), if q = 0 then acc else ref (t + q - 1), 0, 0⟩
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 → Prop := fun j st =>
    j ≤ is.length ∧ st.2.1 = chainWord is j ∧
    ((∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
        H.size = m.heap.size ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧ (∀ q < j, H[t + q]! = slotq q) ∧
        st.2.2.1 = freshHead t acc j ∧ st.2.2.2 = c0 + UInt64.ofNat j ∧
        (j = 0 ∨ t + j ≤ m.cap.toNat)) ∨
     (∃ H T V, st.1 = spaceOf m H T V ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
        m.cap.toNat < t + is.length ∧ m.cap.toNat ≤ T.toNat))
  have h0 : I 0 (m, l, acc, c0) :=
    ⟨Nat.zero_le _, hc.get.1, Or.inl ⟨m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
      fun q hq => absurd hq (by omega), rfl, by simp, Or.inl rfl⟩⟩
  have hs : ∀ j s, j < (16777216 : UInt64).toNat → I j s → walkCond s = true →
      I (j + 1) (walkStep g s) := by
    rintro j ⟨M, w, a, c⟩ _ ⟨hjn, hw, hS | hF⟩ hcond
    · obtain ⟨H, T, V, rfl, hT, hHs, hag, hq, ha, hcnt, _⟩ := hS
      simp only at hw ha hcnt
      subst hw ha hcnt
      have hag' : ∀ x < m.top.toNat, H[x]! = m.heap[x]! := fun x hx => hag x (by omega)
      have hcH : Chain H m.top.toNat l is := hc.agree hag' le_rfl
      have hcond' : isPair H (chainWord is j) = true := by
        unfold walkCond at hcond; simp only [Bool.and_eq_true] at hcond; exact hcond.2
      rw [isPair_chainWord hcH] at hcond'
      have hj : j < is.length := of_decide_eq_true hcond'
      obtain ⟨ho, _, hnext⟩ := hc.get.2 j hj
      have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hj]
      have hi61 : is[j]! < 2 ^ 61 := ho.lt
      have hit : is[j]! < m.top.toNat := ho.2.2.1
      have hgj : g H (chainWord is j) = g m.heap (ref is[j]!) := by
        rw [hcw]; exact hg H hag' _ (by rw [getElem!_pos is j hj]; exact List.getElem_mem hj)
      have hfb : fb H (chainWord is j) = chainWord is (j + 1) := by
        rw [hcw, fb_ref _ hi61, hag' _ hit, hnext]
      refine ⟨by omega, hfb, ?_⟩
      rcases em (T.toNat < m.cap.toNat) with hlt | hge
      · left
        have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hlt
        have hT1 : (T + 1).toNat = T.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        refine ⟨H.set! (t + j) (slotq j), T + 1, mkRef T, ?_, by omega, by simp [hHs], ?_, ?_, ?_,
          count_succ c0 j,
          Or.inr (by omega)⟩
        · show allocSlot _ PAIRM (g H (chainWord is j)) (freshHead t acc j) 0 0 = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt', hgj]
          show _ = { m with heap := H.set! (t + j) (slotq j), top := T + 1, val := mkRef T }
          congr 2
        · intro x hx; rw [set_get hsz, if_neg (show x ≠ t + j by omega), hag x hx]
        · intro q hq'
          rw [set_get hsz]
          by_cases e : q = j
          · subst e; rw [if_pos rfl]
          · rw [if_neg (show t + q ≠ t + j by omega), hq q (by omega)]
        · show (allocSlot _ PAIRM _ _ 0 0).val = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt']
          show mkRef T = _
          rw [mkRef_eq_ref (by omega : T.toNat < 2 ^ 61), hT]
          unfold freshHead; rw [if_neg (show ¬ (j + 1 = 0) by omega)]; congr 1
      · right
        have hge' : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hge
        refine ⟨H, T, V, ?_, hag, by omega, by omega⟩
        show allocSlot _ PAIRM _ _ 0 0 = _
        rw [allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge',
          fail_of_zero (m := { m with heap := H, top := T, val := V }) hl]
        rfl
    · obtain ⟨H, T, V, rfl, _⟩ := hF
      unfold walkCond at hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact absurd hcond.1 (show S_SPACE ≠ 0 by decide)
  have hstop : ∀ s, I (16777216 : UInt64).toNat s → walkCond s = false := by
    intro s hI
    have := hI.1
    rw [hfuel] at this
    omega
  obtain ⟨j, _, ⟨hjn, hw, hS | hF⟩, hcond⟩ :=
    LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  · obtain ⟨H, T, V, hst, hT, hHs, hag, hq, ha, hcnt, hjc⟩ := hS
    have hst1 : st.1 = { m with heap := H, top := T, val := V } := hst
    have hag' : ∀ x < m.top.toNat, H[x]! = m.heap[x]! := fun x hx => hag x (by omega)
    have hcH : Chain H m.top.toNat l is := hc.agree hag' le_rfl
    have hc2 : (st.1.status == 0 && isPair st.1.heap st.2.1) = false := hcond
    have hw' : st.2.1 = chainWord is j := hw
    rw [hst1, hw'] at hc2
    simp only [hl, beq_self_eq_true, Bool.true_and] at hc2
    rw [isPair_chainWord hcH] at hc2
    have hjn' : j = is.length := by have := of_decide_eq_false hc2; omega
    subst hjn'
    left
    refine ⟨by rcases hjc with h | h <;> [exact Or.inl h; exact Or.inr (by omega)], ?_,
      by rw [hst1]; rfl, by rw [hst1]; show T.toNat = _; omega, ?_, by rw [← ht]; exact ha, hcnt⟩
    · rw [hst1]
      refine ⟨⟨by simp [hHs, hsize], hcap, by show 1 ≤ T.toNat; omega,
          by show T.toNat ≤ max m.cap.toNat 1; rcases hjc with h | h <;> omega,
          hm.out_size, hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩, hl,
          by show _ ≤ T.toNat; omega, hag', ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl,
          fun hlk => hlk.keep (keep_of_agree (fun _ => none) hag') (by show _ ≤ T.toNat; omega)
            fun x c hx hx' =>
            LinksTo.of_plain (by
              have hx'' : x - t < is.length := by change x < T.toNat at hx'; omega
              show Plain (kindByte (H[x]!).kind)
              rw [show x = t + (x - t) by omega, hq _ hx'']; show Plain (kindByte PAIRM); decide)⟩
      intro x hx hx'
      have hx'' : x - t < is.length := by change x < T.toNat at hx'; omega
      show kindByte (H[x]!).kind ≠ K_SYMBOL
      rw [show x = t + (x - t) by omega, hq _ hx'']; show kindByte PAIRM ≠ K_SYMBOL; decide
    · rw [hst1, ← ht]; intro q hq'; exact hq q hq'
  · obtain ⟨H, T, V, hst, hag, hlt, hle⟩ := hF
    right
    have hst1 : st.1 = spaceOf m H T V := hst
    refine ⟨by omega, by rw [hst1]; rfl, by rw [hst1]; exact fun x hx => hag x (by omega),
      by rw [hst1]; exact hle, by rw [hst1]; rfl⟩

end Demos.Scheme.Refinement
