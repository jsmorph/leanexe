module

public import Demos.Scheme.Refinement.EvalList

@[expose] public section

/-! The lists that a walk builds, as the relations read them, and the tests of `map` and
`for-each` on their lists.

`ArgList.ofFresh` reads fresh pairs as a list of the machine's own work, and `EvalOk.ofFresh` as
the reference's fresh list `State.listTail`, with two fresh locations for each pair, allocated in
the order of the reference's `listTail`, from the last element: the `q`-th pair, at the slot of
the `q`-th allocation, holds the locations `B + 2 q` and `B + 2 q + 1` (`listTail_closed`,
`listMap`).  `scan_chain` states the machine's walks that test every car of a chain, which decide
whether every list of `map` and `for-each` is a pair or every list is `()`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

theorem getElem!_append_lt {α : Type} [Inhabited α] {vs : List α} {x : α} {j : Nat}
    (hj : j < vs.length) : (vs ++ [x])[j]! = vs[j]! := by
  rw [getElem!_pos (vs ++ [x]) j (by simp; omega), getElem!_pos vs j hj,
    List.getElem_append_left hj]

theorem getElem!_append_eq {α : Type} [Inhabited α] {vs : List α} {x : α} :
    (vs ++ [x])[vs.length]! = x := by
  rw [getElem!_pos (vs ++ [x]) vs.length (by simp)]; simp

theorem FreshPairs.init {h : Array Slot} {m : Machine} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshPairs h m acc (n + 1) w) : FreshPairs h m acc n w :=
  fun j hj => hf j (by omega)

theorem freshHead_succ (m : Machine) (acc : UInt64) (n : Nat) :
    freshHead m acc (n + 1) = ref (Fresh m n) := by
  unfold freshHead; rw [if_neg (by omega)]; rfl

theorem freshHead_eq (m : Machine) (acc : UInt64) (n : Nat) :
    (if n = 0 then acc else ref (Fresh m (n - 1))) = freshHead m acc n := rfl

/-- Fresh pairs whose cars represent `vs` are the list of the machine's own work of `vs` in
reverse order before the list at `acc`. -/
theorem ArgList.ofFresh {φ : LocMap} {h : Array Slot} {m : Machine} {t' : Nat} {T : TopRel}
    (hφ : MapOk φ m.heap m.top.toNat) (hm : Inv m) {acc : UInt64} {w : Nat → UInt64}
    {tl : List Val} (htl : ArgList φ h t' T acc tl) (vs : List Val)
    (hf : FreshPairs h m acc vs.length w) (hn : vs.length ≤ room m)
    (ht : ∀ j < vs.length, Fresh m j < t')
    (hv : ∀ j < vs.length, ValRep φ h t' T (w j) vs[j]!) :
    ArgList φ h t' T (freshHead m acc vs.length) (vs.reverse ++ tl) := by
  induction vs using List.reverseRecOn with
  | nil => exact htl
  | append_singleton vs x ih =>
    simp only [List.length_append, List.length_singleton] at hf hn ht hv
    rw [List.length_append, List.length_singleton, freshHead_succ]
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append]
    have hslot := hf vs.length (by omega)
    refine ArgList.fresh hφ (fresh_pos hm _) (fresh_not_used hm _) (ht _ (by omega))
      (fresh_lt24 hm (by omega)) (by rw [hslot]; exact kindByte_PAIRM) ?_ ?_
    · rw [hslot]; have := hv vs.length (by omega); rwa [getElem!_append_eq] at this
    · rw [hslot, freshHead_eq]
      exact ih hf.init (by omega) (fun j hj => ht j (by omega)) fun j hj => by
        have := hv j (by omega); rwa [getElem!_append_lt hj] at this

/-! ## Fresh lists of the reference -/

theorem listTail_cons (s : State) (x : Val) (l : List Val) (tv : Val) :
    s.listTail (x :: l) tv = (s.listTail l tv).2.cons x (s.listTail l tv).1 true := rfl

/-- The cdr of the pair allocated `q`-th from `B`: the tail for the first, and otherwise the pair
allocated before it. -/
def pairVal (B : Nat) (tv : Val) (q : Nat) : Val :=
  if q = 0 then tv else .pair (B + 2 * (q - 1)) (B + 2 * (q - 1) + 1) true

/-- The values that `listTail` appends to the store from location `B`. -/
def cellsOf (B : Nat) : List Val → Val → List Val
  | [], _ => []
  | u :: us, tv => cellsOf B us tv ++ [u, pairVal B tv us.length]

theorem cellsOf_length (B : Nat) (tv : Val) : ∀ l : List Val, (cellsOf B l tv).length = 2 * l.length
  | [] => rfl
  | u :: us => by simp [cellsOf, cellsOf_length B tv us]; omega

theorem listTail_closed (s : State) (tv : Val) : ∀ l : List Val,
    s.listTail l tv =
      (pairVal s.store.length tv l.length, { s with store := s.store ++ cellsOf s.store.length l tv })
  | [] => by simp [State.listTail, pairVal, cellsOf]
  | u :: us => by
    rw [listTail_cons, listTail_closed s tv us]
    simp only [State.cons, State.alloc, cellsOf, List.length_append, List.length_cons,
      cellsOf_length, pairVal, List.append_assoc]
    rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    simp only [List.length_nil, List.singleton_append, Nat.zero_add, Nat.add_assoc]

/-- The car and the cdr of the pair allocated `q`-th. -/
theorem cellsOf_get (B : Nat) (tv : Val) : ∀ (l : List Val) (q : Nat), q < l.length →
    (cellsOf B l tv)[2 * q]! = l[l.length - 1 - q]! ∧ (cellsOf B l tv)[2 * q + 1]! = pairVal B tv q
  | [], _, hq => absurd hq (by simp)
  | u :: us, q, hq => by
    have hlen := cellsOf_length B tv us
    by_cases hq' : q < us.length
    · obtain ⟨h1, h2⟩ := cellsOf_get B tv us q hq'
      rw [cellsOf, getElem!_pos _ (2 * q) (by simp [hlen]; omega),
        getElem!_pos _ (2 * q + 1) (by simp [hlen]; omega),
        List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        ← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega), h1, h2]
      refine ⟨?_, rfl⟩
      simp only [List.length_cons]
      rw [show us.length + 1 - 1 - q = (us.length - 1 - q) + 1 by omega]
      simp
    · have e : q = us.length := by simp at hq; omega
      subst e
      rw [cellsOf, getElem!_pos _ (2 * us.length) (by simp [hlen]),
        getElem!_pos _ (2 * us.length + 1) (by simp [hlen])]
      simp [hlen]

theorem getD_append_right {l l' : List Val} {k : Nat} (hk : k < l'.length) :
    (l ++ l').getD (l.length + k) .undefined = l'[k]! := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    getElem!_pos l' k hk, List.getElem?_eq_getElem hk]
  rfl

theorem getElem!_reverse_rev {α : Type} [Inhabited α] {l : List α} {q : Nat} (hq : q < l.length) :
    l.reverse[l.length - 1 - q]! = l[q]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos l q hq, List.getElem_reverse]
  congr 1; omega

/-- The map of a fresh list from location `L`: the `q`-th of `n` pairs, at the slot of the `q`-th
allocation from `m`, holds the locations `L + 2 q` and `L + 2 q + 1`. -/
def listMap (φ : LocMap) (m : Machine) (L n : Nat) : LocMap := fun l =>
  if L ≤ l ∧ l < L + 2 * n then
    some (.field (Fresh m ((l - L) / 2)) (if (l - L) % 2 = 0 then 0 else 1))
  else φ l

theorem listMap_spec (φ : LocMap) (m : Machine) (L n l : Nat) :
    ((l < L ∨ L + 2 * n ≤ l) ∧ listMap φ m L n l = φ l) ∨
    ∃ q, q < n ∧ ((l = L + 2 * q ∧ listMap φ m L n l = some (.field (Fresh m q) 0)) ∨
      (l = L + 2 * q + 1 ∧ listMap φ m L n l = some (.field (Fresh m q) 1))) := by
  unfold listMap
  by_cases hc : L ≤ l ∧ l < L + 2 * n
  · right
    refine ⟨(l - L) / 2, by omega, ?_⟩
    rw [if_pos hc]
    by_cases h2 : (l - L) % 2 = 0
    · left; rw [if_pos h2]; exact ⟨by omega, rfl⟩
    · right; rw [if_neg h2]; exact ⟨by omega, rfl⟩
  · left; rw [if_neg hc]; exact ⟨by omega, rfl⟩

theorem listMap_car {φ : LocMap} {m : Machine} {L n q : Nat} (hq : q < n) :
    listMap φ m L n (L + 2 * q) = some (.field (Fresh m q) 0) := by
  rcases listMap_spec φ m L n (L + 2 * q) with ⟨h1, _⟩ | ⟨q', _, ⟨e, h⟩ | ⟨e, _⟩⟩
  · omega
  · rw [h, show q' = q by omega]
  · omega

theorem listMap_cdr {φ : LocMap} {m : Machine} {L n q : Nat} (hq : q < n) :
    listMap φ m L n (L + 2 * q + 1) = some (.field (Fresh m q) 1) := by
  rcases listMap_spec φ m L n (L + 2 * q + 1) with ⟨h1, _⟩ | ⟨q', _, ⟨e, _⟩ | ⟨e, h⟩⟩
  · omega
  · omega
  · rw [h, show q' = q by omega]

theorem listMap_old {φ : LocMap} {m : Machine} {L n l : Nat} (hl : l < L) :
    listMap φ m L n l = φ l := by
  unfold listMap; rw [if_neg (by omega)]

/-- The new locations of `listMap` and their places, on the slots of the first `n` allocations. -/
theorem listMap_new {φ : LocMap} {m : Machine} {L n : Nat} (hφ : ∀ l : Nat, L ≤ l → φ l = none)
    {l : Nat} {p : Place} (e : listMap φ m L n l = some p) (e' : φ l = none) :
    ∃ q, q < n ∧ ((l = L + 2 * q ∧ p = .field (Fresh m q) 0) ∨
      (l = L + 2 * q + 1 ∧ p = .field (Fresh m q) 1)) := by
  rcases listMap_spec φ m L n l with ⟨_, h⟩ | ⟨q, hq, ⟨hl, h⟩ | ⟨hl, h⟩⟩
  · rw [h] at e; rw [e] at e'; cases e'
  · rw [h] at e; exact ⟨q, hq, Or.inl ⟨hl, (Option.some.inj e).symm⟩⟩
  · rw [h] at e; exact ⟨q, hq, Or.inr ⟨hl, (Option.some.inj e).symm⟩⟩

/-- `listMap` extends the map by places on the slots of the first `n` allocations from `m`, which
are in use in `m'`, injectively. -/
theorem listMap_ok {φ : LocMap} {m m' : Machine} {L n : Nat} (hm : Inv m)
    (hφ : MapOk φ m.heap m.top.toNat) (hL : ∀ l : Nat, L ≤ l → φ l = none)
    (hk : Keep φ m.heap m.top.toNat m'.heap) (ht : m.top.toNat ≤ m'.top.toNat)
    (hu : ∀ q < n, Used m'.heap m'.top.toNat (Fresh m q)) :
    MapOk (listMap φ m L n) m'.heap m'.top.toNat ∧ Grows φ (listMap φ m L n) m.heap m.top.toNat := by
  have hsub : φ.Sub (listMap φ m L n) := fun (l : Nat) p e => by
    have hl : l < L := by
      by_contra hc; rw [hL l (by omega)] at e; cases e
    rw [listMap_old hl]; exact e
  refine ⟨hφ.grow hk ht hsub (fun l p e e' => ?_) (fun (l l' : Nat) p e e' h1 h2 => ?_), hsub,
    fun l p e e' i hi => Or.inl ?_⟩
  · obtain ⟨q, hq, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := listMap_new hL e e' <;>
      exact ⟨_, rfl, fresh_not_used hm q, hu q hq, fun k h => by cases h⟩
  · obtain ⟨q, hq, hcase⟩ := listMap_new hL e h1
    obtain ⟨q', hq', hcase'⟩ := listMap_new hL e' h2
    rcases hcase with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ <;> rcases hcase' with ⟨hl', hp⟩ | ⟨hl', hp⟩ <;>
      injection hp with hp1 hp2 <;>
      first
      | (have := fresh_inj hm hp1; show @Eq Nat l l'; omega)
      | (exact absurd hp2 (by decide))
  · obtain ⟨q, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := listMap_new hL e e' <;>
      (cases hi; exact fresh_not_used hm q)

/-- Fresh pairs whose cars represent `vs` are the reference's fresh list of `vs` in reverse order
before `tv`, whose pairs' locations are the pairs' fields, the last element's pair first. -/
theorem EvalOk.ofFresh {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {acc : UInt64} {tv : Val}
    (hacc : ValRep φ m.heap m.top.toNat T acc tv) {w : Nat → UInt64} (vs : List Val)
    {m' : Machine} (hx : Ext m m') (hn : vs.length ≤ room m)
    (hlt : ∀ j < vs.length, Fresh m j < m'.top.toNat)
    (hf : FreshPairs m'.heap m acc vs.length w)
    (hv : ∀ j < vs.length, ValRep φ m.heap m.top.toNat T (w j) vs[j]!) :
    ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T m' (s.listTail vs.reverse tv).2 ∧
      ValRep φ' m'.heap m'.top.toNat T (freshHead m acc vs.length)
        (s.listTail vs.reverse tv).1 := by
  have hm := he.inv
  have hL : ∀ l : Nat, s.store.length ≤ l → φ l = none := fun l hl => he.store.none_of_ge hl
  have hFu : ∀ q < vs.length, Used m'.heap m'.top.toNat (Fresh m q) := fun q hq =>
    ⟨fresh_pos hm q, hlt q hq, by rw [hf q hq]; show kindByte PAIRM ≠ 0; decide⟩
  obtain ⟨hmap, hg⟩ := listMap_ok (L := s.store.length) (n := vs.length) hm he.map hL (hx.keep φ)
    hx.top hFu
  have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
      T (listMap φ m s.store.length vs.length) m'.heap m'.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep _) hg hx.top hr
  have hval : ∀ {u : UInt64} {x : Val}, ValRep φ m.heap m.top.toNat T u x →
      ValRep (listMap φ m s.store.length vs.length) m'.heap m'.top.toNat T u x :=
    fun hu => hu.keep hT' (hx.keep _) hg hx.top
  have hpv : ∀ q ≤ vs.length, ValRep (listMap φ m s.store.length vs.length) m'.heap
      m'.top.toNat T (freshHead m acc q) (pairVal s.store.length tv q) := by
    intro q hq
    cases q with
    | zero => exact hval hacc
    | succ q =>
      rw [freshHead_succ]
      have hq' : q < vs.length := by omega
      unfold pairVal
      rw [if_neg (by omega), Nat.add_sub_cancel]
      exact .pair ⟨rfl, fresh_pos hm q, hlt q hq', fresh_lt24 hm (by omega)⟩
        (by rw [hf q hq']; rfl) (listMap_car hq') (listMap_cdr hq')
  have hread : ∀ k < 2 * vs.length,
      ({ s with store := s.store ++ cellsOf s.store.length vs.reverse tv } : State).read
        (s.store.length + k) = (cellsOf s.store.length vs.reverse tv)[k]! := fun k hk => by
    show (s.store ++ cellsOf s.store.length vs.reverse tv).getD (s.store.length + k) .undefined = _
    exact getD_append_right (by rw [cellsOf_length, List.length_reverse]; exact hk)
  rw [listTail_closed s tv vs.reverse, List.length_reverse]
  refine ⟨listMap φ m s.store.length vs.length, hg, ?_, hpv vs.length le_rfl⟩
  refine he.grow hT hx hg hmap (List.prefix_append _ _) rfl ?_
    fun l hl hn => by rw [listMap_old hl]; exact hn
  intro l p e e'
  obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := listMap_new hL e e'
  · refine ⟨by
      show _ < (s.store ++ cellsOf s.store.length vs.reverse tv).length
      rw [List.length_append, cellsOf_length, List.length_reverse]; omega, ?_,
      fun i hi => by cases hi; exact fresh_not_used hm q⟩
    show ValRep _ m'.heap m'.top.toNat T ((m'.heap[Fresh m q]!).field 0) _
    rw [hread (2 * q) (by omega), (cellsOf_get _ tv vs.reverse q (by simp; omega)).1,
      List.length_reverse, getElem!_reverse_rev hq, hf q hq]
    exact hval (hv q hq)
  · refine ⟨by
      show _ < (s.store ++ cellsOf s.store.length vs.reverse tv).length
      rw [List.length_append, cellsOf_length, List.length_reverse]; omega, ?_,
      fun i hi => by cases hi; exact fresh_not_used hm q⟩
    show ValRep _ m'.heap m'.top.toNat T ((m'.heap[Fresh m q]!).field 1) _
    rw [show s.store.length + 2 * q + 1 = s.store.length + (2 * q + 1) by omega,
      hread (2 * q + 1) (by omega), (cellsOf_get _ tv vs.reverse q (by simp; omega)).2, hf q hq]
    show ValRep _ m'.heap m'.top.toNat T (if q = 0 then acc else ref (Fresh m (q - 1))) _
    rw [freshHead_eq]
    exact hpv q (by omega)

/-! ## Tests of the cars of a chain -/

/-- A walk that tests every car of a chain reaches `()` exactly when every car passes. -/
theorem scan_chain {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is)
    (P : UInt64 → Bool) :
    (LeanExe.repeatWhile 16777216 l (fun l => isPair h l && P (fa h l)) (fun l => fb h l) == NILV) =
      is.all (fun i => P (h[i]!).a) := by
  have hn := hc.length_lt
  let I : Nat → UInt64 → Prop := fun j w =>
    j ≤ is.length ∧ w = chainWord is j ∧ ∀ q < j, P (h[is[q]!]!).a = true
  have h0 : I 0 l := ⟨Nat.zero_le _, hc.get.1, fun q hq => absurd hq (by omega)⟩
  have hs : ∀ j w, j < (16777216 : UInt64).toNat → I j w →
      (isPair h w && P (fa h w)) = true → I (j + 1) (fb h w) := by
    rintro j w _ ⟨hj, rfl, hq⟩ hcond
    simp only [Bool.and_eq_true] at hcond
    rw [isPair_chainWord hc] at hcond
    have hjn : j < is.length := of_decide_eq_true hcond.1
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hjn]
    refine ⟨by omega, by rw [hcw, fb_ref _ ho.lt, hnext], fun q hq' => ?_⟩
    by_cases e : q = j
    · subst e; have := hcond.2; rwa [hcw, fa_ref _ ho.lt] at this
    · exact hq q (by omega)
  have hstop : ∀ w, I (16777216 : UInt64).toNat w → (isPair h w && P (fa h w)) = false := by
    intro w hI; have := hI.1; rw [show (16777216 : UInt64).toNat = 2 ^ 24 from rfl] at this; omega
  obtain ⟨j, _, ⟨hj, hw, hq⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  rw [hw]
  by_cases hjn : j < is.length
  · have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hjn]
    obtain ⟨ho, hk, _⟩ := hc.get.2 j hjn
    rw [hw, hcw, isPair_ref ho hk, Bool.true_and, fa_ref _ ho.lt] at hcond
    rw [hcw, show (ref is[j]! == NILV) = false from
      beq_eq_false_iff_ne.mpr (NILV_ne_ref ho.lt).symm]
    symm; rw [List.all_eq_false]
    exact ⟨is[j]!, by rw [getElem!_pos is j hjn]; exact List.getElem_mem hjn, by rw [hcond]; simp⟩
  · have hje : j = is.length := by omega
    have hcw : chainWord is j = NILV := by unfold chainWord; rw [if_neg hjn]
    rw [hcw, beq_self_eq_true]
    symm; rw [List.all_eq_true]
    intro i hi
    obtain ⟨q, hq', e⟩ := List.getElem_of_mem hi
    have := hq q (by omega)
    rw [getElem!_pos is q hq', e] at this
    exact this

theorem ValRep.isPair {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    Demos.Scheme.Machine.isPair h w = Demos.Scheme.Semantics.isPairVal v := by
  unfold Demos.Scheme.Machine.isPair isKind; rw [hv.kindAt]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

/-- `()` is the word of the empty list alone. -/
theorem ValRep.eq_nil {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : (w == NILV) = Demos.Scheme.Semantics.isNilVal v := by
  have hc := hv.class
  cases hv with
  | nil => rfl
  | bool b => cases b <;> decide
  | unspecified => decide
  | undefined => decide
  | eof => decide
  | _ =>
    rw [beq_eq_false_iff_ne.mpr ?_]
    · rfl
    · intro e
      have h1 := hc.1
      rw [e] at h1
      exact absurd h1 (by simp only [valTag]; decide)

theorem Forall₂.all_eq {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool}
    (hfg : ∀ a b, R a b → f a = g b) : ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
      as.all f = bs.all g
  | _, _, .nil => rfl
  | _, _, .cons hab hr => by simp only [List.all_cons, hfg _ _ hab, Forall₂.all_eq hfg hr]

theorem Forall₂.get {α β : Type} [Inhabited α] [Inhabited β] {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ j < as.length, R as[j]! bs[j]!
  | _, _, .nil, _, hj => absurd hj (by simp)
  | _, _, .cons hab hr, j, hj => by
    cases j with
    | zero => simpa using hab
    | succ j => simpa using Forall₂.get hr j (by simp at hj; omega)


/-! ## The lists of `map` and `for-each` -/

theorem FreshPairs.agree {h h' : Array Slot} {m : Machine} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshPairs h m acc n w)
    (hag : ∀ q < n, h'[Fresh m q]! = h[Fresh m q]!) : FreshPairs h' m acc n w :=
  fun j hj => by rw [hag j hj]; exact hf j hj

/-- The slots of a chain of `n` fresh pairs at the slots of the first `n` allocations from `m`,
from the last to the first. -/
def freshSlots (m : Machine) (n : Nat) : List Nat := (List.range n).reverse.map (Fresh m)

theorem freshSlots_length (m : Machine) (n : Nat) : (freshSlots m n).length = n := by
  simp [freshSlots]

theorem freshSlots_get {m : Machine} {n q : Nat} (hq : q < n) :
    (freshSlots m n)[q]! = Fresh m (n - 1 - q) := by
  rw [getElem!_pos (freshSlots m n) q (by rw [freshSlots_length]; exact hq)]
  simp [freshSlots]

theorem mem_freshSlots {m : Machine} {n i : Nat} (hi : i ∈ freshSlots m n) :
    ∃ k < n, i = Fresh m k := by
  simp only [freshSlots, List.mem_map, List.mem_reverse, List.mem_range] at hi
  obtain ⟨k, hk, e⟩ := hi
  exact ⟨k, hk, e.symm⟩

/-- Fresh pairs at the slots of the first `n` allocations from `m`, ending in `()`, form a chain
from the last of them. -/
theorem Chain.ofFresh {h : Array Slot} {m : Machine} {w : Nat → UInt64} (hm : Inv m) :
    ∀ n, FreshPairs h m NILV n w → n ≤ room m → ∀ t', (∀ j < n, Fresh m j < t') →
      Chain h t' (freshHead m NILV n) (freshSlots m n)
  | 0, _, _, _, _ => .nil
  | n + 1, hf, hn, t', ht => by
    rw [freshHead_succ, show freshSlots m (n + 1) = Fresh m n :: freshSlots m n by
      simp [freshSlots, List.range_succ]]
    have hslot := hf n (by omega)
    refine .cons ⟨rfl, fresh_pos hm n, ht n (by omega), fresh_lt24 hm (by omega)⟩
      (by rw [hslot]; exact kindByte_PAIRM) ?_
    rw [hslot, freshHead_eq]
    exact Chain.ofFresh hm n hf.init (by omega) t' fun j hj => ht j (by omega)

/-- The car and the cdr of a pair value: words in the fields of a slot in use that represent the
values at its locations. -/
theorem ValRep.pair_parts {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {u : UInt64} {v : Val} (hv : ValRep φ h t T u v)
    (hp : Demos.Scheme.Semantics.isPairVal v = true) :
    ∃ p, u = ref p ∧ Used h t p ∧ p < 2 ^ 61 ∧
      ValRep φ h t T (h[p]!).a (Demos.Scheme.Semantics.carOf s v) ∧
      ValRep φ h t T (h[p]!).b (Demos.Scheme.Semantics.cdrOf s v) := by
  cases hv with
  | pair ho hk ha hd =>
    exact ⟨_, ho.1, ho.used (by rw [hk, kindByte_pairKind]; decide), ho.lt, (hs _ _ ha).2,
      (hs _ _ hd).2⟩
  | _ => simp [Demos.Scheme.Semantics.isPairVal] at hp

/-- The car of the list at a word of the machine's list of lists. -/
def carWord (h : Array Slot) (w : UInt64) : UInt64 := fa h (fa h w)

/-- The cdr of the list at a word of the machine's list of lists. -/
def cdrWord (h : Array Slot) (w : UInt64) : UInt64 := fb h (fa h w)

theorem carsAndCdrs_eq (m : Machine) (lists : UInt64) :
    carsAndCdrs m lists =
      let st := LeanExe.repeatWhile 16777216 (m, lists, NILV, 0) walkCond (walkStep carWord)
      let m := reverseOnto { st.1 with args := st.2.2.1, nargs := st.2.2.2 } lists NILV
      let st := dropCount (LeanExe.repeatWhile 16777216 (m, m.val, NILV, 0) walkCond
        (walkStep cdrWord))
      { st.1 with aux := st.2.2 } := by
  have h3 := fun M : Machine => repeatWhile_proj dropCount (cond := walkCond)
    (cond' := fun s : Machine × UInt64 × UInt64 => s.1.status == 0 && isPair s.1.heap s.2.1)
    (step := walkStep cdrWord)
    (step' := fun s =>
      let x := fb s.1.heap (fa s.1.heap s.2.1)
      let next := fb s.1.heap s.2.1
      let m := allocSlot s.1 (mkKind K_PAIR 0 0 ||| MUTABLE) x s.2.2 0 0
      let v := m.val
      (m, next, v)) (fun _ => rfl) (fun _ => rfl) 16777216 (M, M.val, NILV, 0)
  unfold carsAndCdrs
  dsimp only
  rw [h3]; rfl


theorem repeatWhile_stop0 {α : Type} {fuel : UInt64} {init : α} {cond : α → Bool} {step : α → α}
    (h : cond init = false) : LeanExe.repeatWhile fuel init cond step = init := by
  unfold LeanExe.repeatWhile
  cases fuel.toNat with
  | zero => rfl
  | succ k => rw [LeanExe.repeatWhile.go, if_neg (by rw [h]; decide)]

theorem getElem!_map_lt {α β : Type} [Inhabited α] [Inhabited β] {l : List α} {f : α → β}
    {j : Nat} (hj : j < l.length) : (l.map f)[j]! = f l[j]! := by
  rw [getElem!_pos (l.map f) j (by simp; omega), getElem!_pos l j hj, List.getElem_map]

theorem getElem!_reverse_map {α β : Type} [Inhabited α] [Inhabited β] {l : List α} {f : α → β}
    {q : Nat} (hq : q < l.length) : (l.map f).reverse[q]! = f l[l.length - 1 - q]! := by
  rw [getElem!_pos _ q (by simp; omega), getElem!_pos l _ (by omega), List.getElem_reverse,
    List.getElem_map]
  congr 2; simp

theorem walkCond_of_status {s : Machine × UInt64 × UInt64 × UInt64} (h : s.1.status ≠ 0) :
    walkCond s = false := by
  unfold walkCond; simp [h]

theorem zero_add_ofNat (n : Nat) : (0 : UInt64) + UInt64.ofNat n = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (0 : UInt64).toNat = 0 from rfl]
  omega


/-- `carsAndCdrs` on lists that are all pairs: the cars as the arguments, last first, their number,
and a fresh list of the cdrs in `aux`, in `3 n` allocations; or out of space when fewer slots are
free. -/
theorem carsAndCdrs_spec {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {wl : UInt64} {lists : List Val}
    (hl : ArgList φ m.heap m.top.toNat T wl lists)
    (hp : lists.all Demos.Scheme.Semantics.isPairVal = true) :
    (Ext m (carsAndCdrs m wl) ∧ room m = room (carsAndCdrs m wl) + 3 * lists.length ∧
      (carsAndCdrs m wl).k = m.k ∧ (carsAndCdrs m wl).nargs = UInt64.ofNat lists.length ∧
      ArgList φ (carsAndCdrs m wl).heap (carsAndCdrs m wl).top.toNat T (carsAndCdrs m wl).args
        (lists.map (Demos.Scheme.Semantics.carOf s)).reverse ∧
      ArgList φ (carsAndCdrs m wl).heap (carsAndCdrs m wl).top.toNat T (carsAndCdrs m wl).aux
        (lists.map (Demos.Scheme.Semantics.cdrOf s))) ∨
    (room m < 3 * lists.length ∧ (carsAndCdrs m wl).status = S_SPACE ∧
      (∀ x, Used m.heap m.top.toNat x → (carsAndCdrs m wl).heap[x]! = m.heap[x]!) ∧
      EvalRegs m (carsAndCdrs m wl) ∧ Inv (carsAndCdrs m wl) ∧ room (carsAndCdrs m wl) = 0) := by
  have hm := he.inv
  have hl0 := he.live
  obtain ⟨is, hc, hf2⟩ := hl.chain
  have hlen : is.length = lists.length := hf2.length_eq
  have hparts : ∀ j < is.length, ∀ h' : Array Slot,
      (∀ x, Used m.heap m.top.toNat x → h'[x]! = m.heap[x]!) →
      (h'[is[j]!]!).a = (m.heap[is[j]!]!).a ∧
      carWord h' (ref is[j]!) = carWord m.heap (ref is[j]!) ∧
      cdrWord h' (ref is[j]!) = cdrWord m.heap (ref is[j]!) ∧
      fb h' (m.heap[is[j]!]!).a = cdrWord m.heap (ref is[j]!) ∧
      ValRep φ m.heap m.top.toNat T (carWord m.heap (ref is[j]!))
        (Demos.Scheme.Semantics.carOf s lists[j]!) ∧
      ValRep φ m.heap m.top.toNat T (cdrWord m.heap (ref is[j]!))
        (Demos.Scheme.Semantics.cdrOf s lists[j]!) := by
    intro j hj h' hag
    have hv := Forall₂.get hf2 j hj
    have hpj : Demos.Scheme.Semantics.isPairVal lists[j]! = true := by
      rw [List.all_eq_true] at hp
      exact hp _ (by rw [getElem!_pos lists j (by omega)]; exact List.getElem_mem _)
    obtain ⟨p, hu, hpu, hp61, hca, hcd⟩ := ValRep.pair_parts he.store hv hpj
    obtain ⟨ho, hkj, _⟩ := hc.get.2 j hj
    have hiu : Used m.heap m.top.toNat is[j]! := ho.used (by rw [hkj]; decide)
    have hi61 := ho.lt
    have e1 : (h'[is[j]!]!).a = (m.heap[is[j]!]!).a := by rw [hag _ hiu]
    have ec : carWord m.heap (ref is[j]!) = (m.heap[p]!).a := by
      unfold carWord; rw [fa_ref _ hi61, hu, fa_ref _ hp61]
    have ed : cdrWord m.heap (ref is[j]!) = (m.heap[p]!).b := by
      unfold cdrWord; rw [fa_ref _ hi61, hu, fb_ref _ hp61]
    refine ⟨e1, ?_, ?_, ?_, by rw [ec]; exact hca, by rw [ed]; exact hcd⟩
    · rw [ec]; unfold carWord; rw [fa_ref _ hi61, e1, hu, fa_ref _ hp61, hag _ hpu]
    · rw [ed]; unfold cdrWord; rw [fa_ref _ hi61, e1, hu, fb_ref _ hp61, hag _ hpu]
    · rw [ed, hu, fb_ref _ hp61, hag _ hpu]
  have hmem : ∀ i ∈ is, ∃ j < is.length, is[j]! = i := fun i hi => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hi
    exact ⟨j, hj, by rw [getElem!_pos is j hj, e]⟩
  rw [carsAndCdrs_eq]
  dsimp only
  have hw1 := walk_spec carWord hm hl0 (acc := NILV) (c0 := 0) hc fun h' hag i hi => by
    obtain ⟨j, hj, rfl⟩ := hmem i hi; exact (hparts j hj h' hag).2.1
  generalize LeanExe.repeatWhile 16777216 (m, wl, NILV, 0) walkCond (walkStep carWord) = st1 at hw1 ⊢
  rcases hw1 with ⟨hn1, hx1, ha1, hs1, hfr1, hhd1, hcn1⟩ | ⟨hcap1, hst1, hag1, hinv1, hr1, heq1⟩
  · let m2 : Machine := { st1.1 with args := st1.2.2.1, nargs := st1.2.2.2 }
    have hx2 : Ext m m2 := hx1.congr rfl rfl rfl rfl rfl rfl rfl rfl
    have ha2 : Allocs m m2 is.length := ha1.congr rfl rfl rfl
    have hc2 : Chain m2.heap m2.top.toNat wl is := hc.agree hx1.agree hx1.top
    have hw2 := walk_spec fa hx2.inv hx2.live (acc := NILV) (c0 := 0) hc2 fun h' hag i hi => by
      have hiu := hc2.used i hi
      have hi61 : i < 2 ^ 61 := by have := hiu.2.1; have := hx2.inv.top_lt; omega
      rw [fa_ref _ hi61, fa_ref _ hi61, hag _ hiu]
    rw [reverseOnto_eq]
    dsimp only
    generalize LeanExe.repeatWhile 16777216 (m2, wl, NILV, 0) walkCond (walkStep fa) = st2 at hw2 ⊢
    rcases hw2 with ⟨hn2, hx2', ha2', hs2, hfr2, hhd2, _⟩ | ⟨hcap2, hst2, hag2, hinv2, hr2, heq2⟩
    · let m3 : Machine := { st2.1 with val := st2.2.2.1 }
      have hx3 : Ext m2 m3 := hx2'.congr rfl rfl rfl rfl rfl rfl rfl rfl
      have ha3 : Allocs m2 m3 is.length := ha2'.congr rfl rfl rfl
      have hx23 : Ext m m3 := hx2.trans hx3
      have hc3 : Chain m3.heap m3.top.toNat (freshHead m2 NILV is.length)
          (freshSlots m2 is.length) :=
        Chain.ofFresh hx2.inv is.length hfr2 hn2 m3.top.toNat ha3.lt
      have hcar3 : ∀ k < is.length, (m3.heap[Fresh m2 k]!).a = (m.heap[is[k]!]!).a := by
        intro k hk
        show (st2.1.heap[Fresh m2 k]!).a = _
        rw [hfr2 k hk]
        obtain ⟨ho, hkj, _⟩ := hc.get.2 k hk
        show fa m2.heap (ref is[k]!) = _
        rw [fa_ref _ ho.lt, hx1.agree _ (ho.used (by rw [hkj]; decide))]
      have hcd3 : ∀ k < is.length, ∀ h' : Array Slot,
          (∀ x, Used m3.heap m3.top.toNat x → h'[x]! = m3.heap[x]!) →
          cdrWord h' (ref (Fresh m2 k)) = cdrWord m.heap (ref is[k]!) := by
        intro k hk h' hag
        have hagm : ∀ x, Used m.heap m.top.toNat x → h'[x]! = m.heap[x]! := fun x hx => by
          rw [hag x (hx23.used hx), hx23.agree x hx]
        have hFu : Used m3.heap m3.top.toNat (Fresh m2 k) :=
          ⟨fresh_pos hx2.inv k, ha3.lt k hk, by
            show kindByte (st2.1.heap[Fresh m2 k]!).kind ≠ 0
            rw [hfr2 k hk]; show kindByte PAIRM ≠ 0; decide⟩
        have hF61 : Fresh m2 k < 2 ^ 61 := by
          have := fresh_lt24 hx2.inv (show k < room m2 by omega); omega
        have e1 : fa h' (ref (Fresh m2 k)) = (m.heap[is[k]!]!).a := by
          rw [fa_ref _ hF61, hag _ hFu, hcar3 k hk]
        unfold cdrWord
        rw [e1, (hparts k hk h' hagm).2.2.2.1]; rfl
      have hv3 : st2.2.2.1 = freshHead m2 NILV is.length := hhd2
      have hw3 := walk_spec cdrWord hx23.inv hx23.live (acc := NILV) (c0 := 0) (hv3 ▸ hc3)
        fun h' hag i hi => by
          obtain ⟨k, hk, rfl⟩ := mem_freshSlots hi
          rw [hcd3 k hk h' hag, hcd3 k hk m3.heap fun _ _ => rfl]
      generalize LeanExe.repeatWhile 16777216 (m3, st2.2.2.1, NILV, 0) walkCond
        (walkStep cdrWord) = st3 at hw3 ⊢
      simp only [dropCount]
      have hk1 := congrArg Machine.k hs1
      have hk2 := congrArg Machine.k hs2
      have ha2e := congrArg Machine.args hs2
      have hn2e := congrArg Machine.nargs hs2
      have hfl := freshSlots_length m2 is.length
      rcases hw3 with ⟨hn3, hx3', ha3', hs3, hfr3, hhd3, _⟩ |
        ⟨hcap3, hst3, hag3, hinv3, hr3, heq3⟩
      · left
        have hk3 := congrArg Machine.k hs3
        have ha3e := congrArg Machine.args hs3
        have hn3e := congrArg Machine.nargs hs3
        let r : Machine := { st3.1 with aux := st3.2.2.1 }
        have hx3r : Ext m3 r := hx3'.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hxr : Ext m r := hx23.trans hx3r
        have h2r : Ext m2 r := hx3.trans hx3r
        rw [hfl] at hn3 ha3' hfr3 hhd3
        refine ⟨hxr, ?_, by show st3.1.k = m.k; rw [hk3]; exact hk2.trans hk1, ?_, ?_, ?_⟩
        · show room m = room st3.1 + _
          have := ha2.spent; have := ha3.spent; have := ha3'.spent; rw [← hlen]; omega
        · show st3.1.nargs = _
          rw [hn3e]
          exact hn2e.trans (hcn1.trans (by rw [hlen]; exact zero_add_ofNat _))
        · show ArgList φ r.heap r.top.toNat T st3.1.args _
          rw [ha3e, show m3.args = st2.1.args from rfl, ha2e, show m2.args = st1.2.2.1 from rfl,
            hhd1]
          have := ArgList.ofFresh (h := r.heap) (t' := r.top.toNat) (T := T) he.map hm
            (acc := NILV) (tl := []) (w := fun j => carWord m.heap (ref is[j]!)) .nil
            (lists.map (Demos.Scheme.Semantics.carOf s))
            (by
              rw [List.length_map, ← hlen]
              refine FreshPairs.agree hfr1 fun q hq => ?_
              have hu : Used m2.heap m2.top.toNat (Fresh m q) :=
                ⟨fresh_pos hm q, ha1.lt q hq, by
                  show kindByte (st1.1.heap[Fresh m q]!).kind ≠ 0
                  rw [hfr1 q hq]; show kindByte PAIRM ≠ 0; decide⟩
              exact h2r.agree _ hu)
            (by rw [List.length_map, ← hlen]; exact hn1)
            (fun j hj => by
              rw [List.length_map, ← hlen] at hj
              exact lt_of_lt_of_le (ha1.lt j hj) h2r.top)
            (fun j hj => by
              rw [List.length_map] at hj
              rw [getElem!_map_lt hj]
              exact hxr.val hT (hparts j (by omega) m.heap fun _ _ => rfl).2.2.2.2.1)
          rw [List.length_map, ← hlen, List.append_nil] at this
          exact this
        · show ArgList φ r.heap r.top.toNat T st3.2.2.1 _
          rw [hhd3]
          have := ArgList.ofFresh (h := r.heap) (m := m3) (t' := r.top.toNat) (T := T)
            (he.map.mono (hx23.keep φ) hx23.top) hx23.inv (acc := NILV) (tl := [])
            (w := fun q => cdrWord m3.heap (ref (freshSlots m2 is.length)[q]!)) .nil
            (lists.map (Demos.Scheme.Semantics.cdrOf s)).reverse
            (by rw [List.length_reverse, List.length_map, ← hlen]; exact hfr3)
            (by rw [List.length_reverse, List.length_map, ← hlen]; exact hn3)
            (fun j hj => by
              rw [List.length_reverse, List.length_map, ← hlen] at hj
              exact ha3'.lt j hj)
            (fun q hq => by
              rw [List.length_reverse, List.length_map] at hq
              rw [getElem!_reverse_map hq, freshSlots_get (by omega),
                show is.length - 1 - q = lists.length - 1 - q by rw [hlen],
                hcd3 _ (by omega) m3.heap fun _ _ => rfl]
              exact hxr.val hT (hparts _ (by omega) m.heap fun _ _ => rfl).2.2.2.2.2)
          rw [List.length_reverse, List.length_map, ← hlen, List.append_nil,
            List.reverse_reverse] at this
          exact this
      · right
        have hc3 : m3.cap = m.cap := hx23.regs.2.2.1
        have hreg : EvalRegs m st3.1 := by rw [heq3]; exact hx23.regs
        rw [hfl] at hcap3
        refine ⟨?_, hst3, fun x hx => ?_, hreg, hinv3.of_eq rfl rfl rfl rfl rfl rfl, hr3⟩
        · have := ha2.spent; have := ha3.spent; rw [← hlen]; omega
        · show st3.1.heap[x]! = _
          rw [hag3 x (hx23.used hx), hx23.agree x hx]
    · rw [repeatWhile_stop0 (walkCond_of_status ?h3)]
      case h3 => show st2.1.status ≠ 0; rw [hst2]; decide
      simp only [dropCount]
      right
      have hreg : EvalRegs m st2.1 := by rw [heq2]; exact hx2.regs
      refine ⟨?_, hst2, fun x hx => ?_, hreg, hinv2.of_eq rfl rfl rfl rfl rfl rfl, hr2⟩
      · have := ha2.spent; rw [← hlen]; omega
      · show st2.1.heap[x]! = _
        rw [hag2 x (hx2.used hx), hx2.agree x hx]
  · rw [reverseOnto_eq]
    dsimp only
    rw [repeatWhile_stop0 (init := ({ st1.1 with args := st1.2.2.1, nargs := st1.2.2.2 }, wl, NILV, 0))
      (walkCond_of_status ?h2)]
    case h2 => show st1.1.status ≠ 0; rw [hst1]; decide
    dsimp only
    rw [repeatWhile_stop0 (walkCond_of_status ?h3)]
    case h3 => show st1.1.status ≠ 0; rw [hst1]; decide
    simp only [dropCount]
    right
    have hreg : EvalRegs m st1.1 := by rw [heq1]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by rw [← hlen]; omega, hst1, hag1, hreg, hinv1.of_eq rfl rfl rfl rfl rfl rfl, hr1⟩

/-! ## The next call of `map` and `for-each` -/

theorem Grows.of_ext {φ φ' : LocMap} {m m' : Machine} (hx : Ext m m')
    (hg : Grows φ φ' m'.heap m'.top.toNat) : Grows φ φ' m.heap m.top.toNat :=
  (Grows.refl φ m.heap _).trans hg fun i hi => ⟨hx.used hi, by rw [hx.agree i hi]⟩

/-- A step that only allocates and adds locations on new slots. -/
theorem stepEnd_grow {pc : Prim → List Val → State → Nat} {T : TopRel} {φ φ' : LocMap}
    {m m' : Machine} {c c' : Config} (hx : Ext m m') (hg : Grows φ φ' m.heap m.top.toNat)
    (hl : ChunkLinks m.heap m.top.toNat) (hc : ConfigRep φ' T m' c')
    (hcost : room m ≤ room m' + stepCost pc c) : StepEnd pc T φ m m' c c' :=
  ⟨φ', hg, hx.keep φ', hx.regs, Or.inr ⟨hc, hcost, hx.stepNew hl⟩⟩

theorem pushFrame_full_eq {m : Machine} (hm : Inv m) (h : room m = 0) (hs : m.status ≠ 0)
    (sub b c d : UInt64) : pushFrame m sub b c d = { m with k := m.val } := by
  unfold pushFrame; rw [allocSlot_full hm h, fail_of_status hs]

theorem pushFrameN_full_eq {m : Machine} (hm : Inv m) (h : room m = 0) (hs : m.status ≠ 0)
    (sub n b c d : UInt64) : pushFrameN m sub n b c d = { m with k := m.val } := by
  unfold pushFrameN; rw [allocSlot_full hm h, fail_of_status hs]

/-- The next call of `map`'s or `for-each`'s procedure on the cars of the lists, the result when
every list has ended, or the error of lists that end at different elements (§6.9), from a machine
`m1` that extends `m`. -/
theorem mapNext_spec {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m1 : Machine} {c : Config} {s : State} {f : Val} {lists done : List Val} {k : List Frame}
    {wf wl wd : UInt64} (isMap : Bool) (hT : T.Stable) (hx : Ext m m1)
    (hlm : ChunkLinks m.heap m.top.toNat) (he : EvalOk φ T m1 s)
    (hf : ValRep φ m1.heap m1.top.toNat T wf f) (hl : ArgList φ m1.heap m1.top.toNat T wl lists)
    (hd : ArgList φ m1.heap m1.top.toNat T wd done.reverse) (hdn : isMap = false → done = [])
    (hk : KontRep φ m1.heap m1.top.toNat T m1.k k)
    (hcost : room m + 3 * lists.length + done.length + 1 ≤ room m1 + stepCost pc c) :
    StepEnd pc T φ m (mapNext m1 wf wl wd isMap) c
      (if isMap then Demos.Scheme.Semantics.mapNext f lists done k s
       else Demos.Scheme.Semantics.forEachNext f lists k s) := by
  have hm1 := he.inv
  obtain ⟨is, hc, hf2⟩ := hl.chain
  have hlen : is.length = lists.length := hf2.length_eq
  have hn24 := hc.length_lt
  have hP : is.all (fun i => isPair m1.heap (m1.heap[i]!).a) =
      lists.all Demos.Scheme.Semantics.isPairVal :=
    Forall₂.all_eq (fun _ _ hv => hv.isPair) hf2
  have hN : is.all (fun i => (fun w => w == NILV) (m1.heap[i]!).a) =
      lists.all Demos.Scheme.Semantics.isNilVal :=
    Forall₂.all_eq (fun _ _ hv => hv.eq_nil) hf2
  unfold mapNext
  dsimp only
  rw [scan_chain hc (isPair m1.heap), hP, scan_chain hc (fun w => w == NILV), hN]
  by_cases hp : lists.all Demos.Scheme.Semantics.isPairVal = true
  · rw [if_pos hp]
    have href : Demos.Scheme.Semantics.mapNext f lists done k s =
          .apply f (lists.map (Demos.Scheme.Semantics.carOf s))
            (.map f (lists.map (Demos.Scheme.Semantics.cdrOf s)) done :: k) s ∧
        Demos.Scheme.Semantics.forEachNext f lists k s =
          .apply f (lists.map (Demos.Scheme.Semantics.carOf s))
            (.forEach f (lists.map (Demos.Scheme.Semantics.cdrOf s)) :: k) s := by
      unfold Demos.Scheme.Semantics.mapNext Demos.Scheme.Semantics.forEachNext
      rw [if_pos hp, if_pos hp]; exact ⟨rfl, rfl⟩
    rcases carsAndCdrs_spec hT he hl hp with ⟨hxr, hrr, hkr, hnr, har, haux⟩ |
      ⟨hcap, hst, hag, hreg, hinvr, hr0⟩
    · generalize carsAndCdrs m1 wl = r at hxr hrr hkr hnr har haux
      have hxmr := hx.trans hxr
      by_cases h1 : 0 < room r
      · have hgo : ∀ (sub dd : UInt64), sub < 65536 → FrameFree (mkKind K_FRAME sub r.loc) →
            let r2 := allocSlot r (mkKind K_FRAME sub r.loc) r.k wf r.aux dd
            Ext r r2 ∧ room r2 = room r - 1 ∧
            r2.heap[Fresh r 0]! = ⟨mkKind K_FRAME sub r.loc, r.k, wf, r.aux, dd⟩ ∧
            r2.val = ref (Fresh r 0) ∧
            FrameAt r2.heap r2.top.toNat (ref (Fresh r 0)) (Fresh r 0) sub r.loc ∧
            r2.args = r.args ∧ r2.nargs = r.nargs := by
          intro sub dd hs hf
          have hx2 := Ext.alloc hxr.inv hxr.live h1 (kind := mkKind K_FRAME sub r.loc)
            (by rw [kindByte_frame _ _ hs]; decide) r.k wf r.aux dd (mkKind_and_marked (by decide) hs)
            hf
          have hsl := allocSlot_get hxr.inv h1 (mkKind K_FRAME sub r.loc) r.k wf r.aux dd (Fresh r 0)
          rw [if_pos rfl] at hsl
          refine ⟨hx2, allocSlot_room hxr.inv h1 _ _ _ _ _, hsl, allocSlot_val hxr.inv h1 _ _ _ _ _,
            ⟨⟨rfl, fresh_pos hxr.inv 0, fresh_lt_allocSlot_top hxr.inv h1 _ _ _ _ _,
              fresh_lt24 hxr.inv h1⟩, by rw [hsl]⟩,
            by rw [allocSlot_ok hxr.inv h1], by rw [allocSlot_ok hxr.inv h1]⟩
        have hcars : (lists.map (Demos.Scheme.Semantics.carOf s)).length < 2 ^ 24 := by
          rw [List.length_map, ← hlen]; exact hn24
        cases isMap with
        | true =>
          obtain ⟨hx2, hr2, hsl, hv2, hfa, ha2, hn2⟩ := hgo E_MAP wd (by decide)
            (FrameFree.frame (by decide) (by decide) (by decide) (by decide))
          simp only [ite_true]
          rw [href.1]
          unfold pushFrameN
          generalize allocSlot r (mkKind K_FRAME E_MAP r.loc) r.k wf r.aux wd = r2
            at hx2 hr2 hsl hv2 hfa ha2 hn2
          have hx12 := hxr.trans hx2
          have hxm' : Ext m { r2 with k := r2.val, val := wf, mode := APPLY } :=
            (hxmr.trans hx2).congr rfl rfl rfl rfl rfl rfl rfl rfl
          refine stepEnd_ext hxm' hlm ⟨rfl, hx12.val hT hf, by rw [ha2]; exact hx2.args hT har,
            by show r2.nargs = _; rw [hn2, hnr, List.length_map], hcars, ?_,
            (hx12.evalOk hT he).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
            (by show room m ≤ room r2 + _; rw [hr2]; omega)
          show KontRep φ r2.heap r2.top.toNat T r2.val _
          rw [hv2]
          refine .map hfa ?_ ?_ ?_ ?_
          · rw [hsl]; exact hx12.val hT hf
          · rw [hsl]; exact hx2.args hT haux
          · rw [hsl]; exact hx12.args hT hd
          · rw [hsl, hkr]; exact hx12.kont hT hk
        | false =>
          obtain ⟨hx2, hr2, hsl, hv2, hfa, ha2, hn2⟩ := hgo E_FOREACH 0 (by decide)
            (FrameFree.frame (by decide) (by decide) (by decide) (by decide))
          simp only [Bool.false_eq_true, ite_false]
          rw [href.2]
          unfold pushFrameN
          generalize allocSlot r (mkKind K_FRAME E_FOREACH r.loc) r.k wf r.aux 0 = r2
            at hx2 hr2 hsl hv2 hfa ha2 hn2
          have hx12 := hxr.trans hx2
          have hxm' : Ext m { r2 with k := r2.val, val := wf, mode := APPLY } :=
            (hxmr.trans hx2).congr rfl rfl rfl rfl rfl rfl rfl rfl
          refine stepEnd_ext hxm' hlm ⟨rfl, hx12.val hT hf, by rw [ha2]; exact hx2.args hT har,
            by show r2.nargs = _; rw [hn2, hnr, List.length_map], hcars, ?_,
            (hx12.evalOk hT he).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
            (by show room m ≤ room r2 + _; rw [hr2]; omega)
          show KontRep φ r2.heap r2.top.toNat T r2.val _
          rw [hv2]
          refine .forEach hfa ?_ ?_ ?_
          · rw [hsl]; exact hx12.val hT hf
          · rw [hsl]; exact hx2.args hT haux
          · rw [hsl, hkr]; exact hx12.kont hT hk
      · have hfull : ∀ (sub dd : UInt64), pushFrameN r sub r.loc wf r.aux dd =
            { r with status := S_SPACE, detail := 0, mode := DONE, k := r.val } := by
          intro sub dd; unfold pushFrameN; rw [allocSlot_full hxr.inv (by omega), fail_eq hxr.live]
        cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false, hfull] <;>
          exact stepEnd_space (fun x hx => hxmr.agree x hx) rfl hxmr.regs (by omega)
    · generalize carsAndCdrs m1 wl = r at hst hag hreg hinvr hr0 ⊢
      have hfull : ∀ (sub dd : UInt64), pushFrameN r sub r.loc wf r.aux dd = { r with k := r.val } :=
        fun sub dd => pushFrameN_full_eq hinvr hr0 (by rw [hst]; decide) _ _ _ _ _
      cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false, hfull] <;>
        exact stepEnd_space (fun x hx' => by rw [hag x (hx.used hx'), hx.agree x hx'])
          hst ⟨hreg.1.trans hx.regs.1, hreg.2.1.trans hx.regs.2.1, hreg.2.2.1.trans hx.regs.2.2.1,
            hreg.2.2.2.trans hx.regs.2.2.2⟩
          (by omega)
  · rw [if_neg hp]
    by_cases hn : lists.all Demos.Scheme.Semantics.isNilVal = true
    · rw [if_pos hn]
      cases isMap with
      | true =>
        simp only [ite_true]
        have href : Demos.Scheme.Semantics.mapNext f lists done k s =
            .ret (s.list done).1 k (s.list done).2 := by
          unfold Demos.Scheme.Semantics.mapNext; rw [if_neg hp, if_pos hn]
        rw [href]
        obtain ⟨isd, hcd, hfd⟩ := hd.chain
        have hdl : isd.length = done.length := by rw [hfd.length_eq, List.length_reverse]
        rw [reverseOnto_eq]
        have hw := walk_spec fa hm1 he.live (acc := NILV) (c0 := 0) hcd fun h' hag i hi => by
          have hiu := hcd.used i hi
          have hi61 : i < 2 ^ 61 := by have := hiu.2.1; have := hm1.top_lt; omega
          rw [fa_ref _ hi61, fa_ref _ hi61, hag _ hiu]
        dsimp only
        generalize LeanExe.repeatWhile 16777216 (m1, wd, NILV, 0) walkCond (walkStep fa) = st at hw ⊢
        rcases hw with ⟨hn1, hxs, has, hss, hfs, hhs, _⟩ | ⟨hcap, hst, hag, _, _, heq⟩
        · let r : Machine := { st.1 with val := st.2.2.1 }
          have hxr : Ext m1 r := hxs.congr rfl rfl rfl rfl rfl rfl rfl rfl
          obtain ⟨φ', hg, he', hv'⟩ := EvalOk.ofFresh hT he (acc := NILV) (tv := .nil) .nil
            (w := fun j => fa m1.heap (ref isd[j]!)) done.reverse (m' := r) hxr
            (by rw [List.length_reverse, ← hdl]; exact hn1)
            (fun j hj => by rw [List.length_reverse, ← hdl] at hj; exact has.lt j hj)
            (by rw [List.length_reverse, ← hdl]; exact hfs)
            (fun j hj => by
              rw [List.length_reverse, ← hdl] at hj
              obtain ⟨ho, _, _⟩ := hcd.get.2 j hj
              rw [fa_ref _ ho.lt]; exact Forall₂.get hfd j hj)
          rw [List.reverse_reverse] at he' hv'
          have hkk : r.k = m1.k := by
            have := congrArg Machine.k (show st.1 = _ from hss); exact this
          have hgm := Grows.of_ext hx hg
          refine stepEnd_grow (hx.trans (hxr.congr rfl rfl rfl rfl rfl rfl rfl rfl)) hgm hlm
            ⟨rfl, ?_, ?_, he'.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩ ?_
          · show ValRep φ' r.heap r.top.toNat T st.2.2.1 _
            rw [hhs, hdl, ← List.length_reverse]; exact hv'
          · show KontRep φ' r.heap r.top.toNat T r.k k
            rw [hkk]
            exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hxr.keep φ') hg hxr.top hr)
              (hxr.keep φ') hg hxr.top
          · show room m ≤ room st.1 + _
            have := has.spent; omega
        · exact stepEnd_space (fun x hx' => by
              show st.1.heap[x]! = _; rw [hag x (hx.used hx'), hx.agree x hx'])
            hst (by show EvalRegs m st.1; rw [heq]; exact hx.regs) (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have href : Demos.Scheme.Semantics.forEachNext f lists k s = .ret .unspecified k s := by
          unfold Demos.Scheme.Semantics.forEachNext; rw [if_neg hp, if_pos hn]
        rw [href]
        have hx' : Ext m (returnVal m1 UNSPEC) := hx.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hx1' : Ext m1 (returnVal m1 UNSPEC) :=
          (Ext.refl hm1 he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
        exact stepEnd_ext hx' hlm ⟨rfl, .unspecified, hx1'.kont hT hk, hx1'.evalOk hT he⟩
          (by show room m ≤ room m1 + _; omega)
    · rw [if_neg hn]
      have href : (if isMap then Demos.Scheme.Semantics.mapNext f lists done k s
          else Demos.Scheme.Semantics.forEachNext f lists k s) = .fault (.error .wrongType) := by
        cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
          [unfold Demos.Scheme.Semantics.forEachNext; unfold Demos.Scheme.Semantics.mapNext] <;>
          rw [if_neg hp, if_neg hn]
      rw [href]
      have hf' : runError m1 M_TYPE 0 =
          { m1 with status := S_ERROR + M_TYPE, detail := 0, mode := DONE } := fail_eq he.live _ _
      rw [hf']
      exact ⟨φ, Grows.refl φ m.heap _, keep_of_agree φ hx.agree, hx.regs,
        Or.inr ⟨⟨rfl, fun _ h => nomatch h⟩, by show room m ≤ room m1 + _; omega,
          hx.stepNew hlm⟩⟩

/-- The next call on a machine that ran out of space changes neither the arena nor the status. -/
theorem mapNext_failed {m1 : Machine} (hm : Inv m1) (hs : m1.status ≠ 0) (hc : room m1 = 0)
    (wf wl wd : UInt64) (isMap : Bool) :
    (mapNext m1 wf wl wd isMap).heap = m1.heap ∧ (mapNext m1 wf wl wd isMap).status = m1.status ∧
      EvalRegs m1 (mapNext m1 wf wl wd isMap) := by
  unfold mapNext
  dsimp only
  split
  · simp only [carsAndCdrs_eq, reverseOnto_eq]
    simp (disch := (apply walkCond_of_status; simpa using hs)) only [repeatWhile_stop0, dropCount]
    cases isMap
    · simp only [Bool.false_eq_true, ite_false]
      rw [pushFrameN_full_eq ?_ ?_ ?_]
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact hm.of_eq rfl rfl rfl rfl rfl rfl
      · exact hc
      · exact hs
    · simp only [ite_true]
      rw [pushFrameN_full_eq ?_ ?_ ?_]
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact hm.of_eq rfl rfl rfl rfl rfl rfl
      · exact hc
      · exact hs
  · split
    · cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [reverseOnto_eq]
        simp (disch := (apply walkCond_of_status; simpa using hs)) only [repeatWhile_stop0]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold runError; rw [fail_of_status hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Demos.Scheme.Refinement
