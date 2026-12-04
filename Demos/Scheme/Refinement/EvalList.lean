module

public import Demos.Scheme.Refinement.EvalArg

@[expose] public section

/-! Lists that the machine builds and walks.

`EvalOk.grow` states the invariants of evaluation after a run of allocations that adds locations
on new slots, and `EvalOk.consAt` the case of one fresh mutable pair, the reference's `cons`
with two fresh locations, its car and its cdr.  `Chain` is the machine's chain of pairs from a word
to `()`, whose slots are distinct, so that a chain in the arena has fewer than `2^24` pairs and the
machine's walks, whose fuel is `2^24`, reach its end.  `Allocs m m' n` states that `m'` holds the
first `n` allocations from `m`, at the slots `Fresh m q`, with every other slot as in `m`, and
`walk_spec` the walks that allocate one pair for each pair of a chain. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## New locations -/

/-- The invariants of evaluation after allocations that extend the arena and add locations whose
places lie on slots that were not in use and hold their values; the locations in use before gain
no places. -/
theorem EvalOk.grow {φ φ' : LocMap} {T : TopRel} {m m' : Machine} {s s' : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m m') (hg : Grows φ φ' m.heap m.top.toNat)
    (hmap : MapOk φ' m'.heap m'.top.toNat) (hpre : s.store <+: s'.store)
    (hglob : s'.globals = s.globals)
    (hnew : ∀ l p, φ' l = some p → φ l = none →
      l < s'.store.length ∧ PlaceVal φ' m'.heap m'.top.toNat T p (s'.read l) ∧
      ∀ i, p.slot = some i → ¬ Used m.heap m.top.toNat i)
    (hold : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none) :
    EvalOk φ' T m' s' :=
  EvalOk.ext_core hT he hx.inv hx.live hx.top hx.agree hx.noSym hx.syms (hx.links he.links)
    hg hmap hpre hglob hnew hold

/-- The kind word of a fresh mutable pair. -/
abbrev PAIRM : UInt64 := mkKind K_PAIR 0 0 ||| MUTABLE

theorem kindByte_PAIRM : kindByte PAIRM = K_PAIR := by decide

/-- The map after a fresh mutable pair at slot `i` whose car and cdr are the locations `L` and
`L + 1`. -/
def consMap (φ : LocMap) (L i : Nat) : LocMap :=
  (φ.set L (.field i 0)).set (L + 1) (.field i 1)

/-- A fresh mutable pair at a slot `i` that was not in use, whose car and cdr represent `a` and
`d`: the reference's `cons` with two fresh locations (§7.2's `cons`), whose places are the pair's
fields. -/
theorem EvalOk.consAt {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m m') {i : Nat} (hfree : ¬ Used m.heap m.top.toNat i)
    (hpos : 1 ≤ i) (hi : i < m'.top.toNat) (hi24 : i < 2 ^ 24)
    {wa wd c d : UInt64} (hslot : m'.heap[i]! = ⟨PAIRM, wa, wd, c, d⟩) {a b : Val}
    (ha : ValRep φ m.heap m.top.toNat T wa a) (hb : ValRep φ m.heap m.top.toNat T wd b) :
    let φ' := consMap φ s.store.length i
    Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T m' (s.cons a b true).2 ∧
      ValRep φ' m'.heap m'.top.toNat T (ref i) (s.cons a b true).1 := by
  intro φ'
  let L := s.store.length
  have hL : φ L = none := he.store.none_of_ge le_rfl
  have hL1 : φ (L + 1) = none := he.store.none_of_ge (by omega)
  have hiu : Used m'.heap m'.top.toNat i :=
    ⟨hpos, hi, by rw [hslot]; show kindByte PAIRM ≠ 0; decide⟩
  have hsub : φ.Sub φ' := fun l p e => by
    have h1 : l ≠ L := by rintro rfl; rw [hL] at e; cases e
    have h2 : l ≠ L + 1 := by rintro rfl; rw [hL1] at e; cases e
    show (if l = L + 1 then _ else (if l = L then _ else φ l)) = _
    rw [if_neg h2, if_neg h1]; exact e
  have hnew : ∀ l p, φ' l = some p → φ l = none → (l = L ∧ p = .field i 0) ∨
      (l = L + 1 ∧ p = .field i 1) := by
    intro l p e e'
    change (if l = L + 1 then some (Place.field i 1) else
      (if l = L then some (Place.field i 0) else φ l)) = some p at e
    by_cases h2 : l = L + 1
    · rw [if_pos h2] at e; exact Or.inr ⟨h2, (Option.some.inj e).symm⟩
    · rw [if_neg h2] at e
      by_cases h1 : l = L
      · rw [if_pos h1] at e; exact Or.inl ⟨h1, (Option.some.inj e).symm⟩
      · rw [if_neg h1] at e; rw [e] at e'; cases e'
  have hg : Grows φ φ' m.heap m.top.toNat := by
    refine ⟨hsub, fun l p e e' j hj => Or.inl ?_⟩
    rcases hnew l p e e' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (cases hj; exact hfree)
  have hmap : MapOk φ' m'.heap m'.top.toNat := by
    refine he.map.grow (hx.keep φ) hx.top hsub (fun l p e e' => ?_) (fun l l' p e e' h1 h2 => ?_)
    · rcases hnew l p e e' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact ⟨i, rfl, hfree, hiu, fun k h => by cases h⟩
    · rcases hnew l p e h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hnew l' _ e' h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> first | rfl | (cases h)
  have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
      T φ' m'.heap m'.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep φ') hg hx.top hr
  have hka := ha.keep hT' (hx.keep φ') hg hx.top
  have hkb := hb.keep hT' (hx.keep φ') hg hx.top
  have hs2 : (s.cons a b true).2.store = s.store ++ [a] ++ [b] := rfl
  have hv : (s.cons a b true).1 = .pair L (L + 1) true := by
    simp [State.cons, State.alloc, L]
  refine ⟨hg, ?_, ?_⟩
  · refine he.grow hT hx hg hmap (by rw [hs2]; simp) rfl ?_ ?_
    swap
    · intro l hl hn
      show (if l = L + 1 then _ else (if l = L then _ else φ l)) = none
      rw [ite_eq_right (show l ≠ L + 1 by omega), ite_eq_right (show l ≠ L by omega)]; exact hn
    intro l p e e'
    rcases hnew l p e e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by rw [hs2]; simp [L], ?_, fun j hj => by cases hj; exact hfree⟩
      show ValRep φ' m'.heap m'.top.toNat T (m'.heap[i]!).a ((s.cons a b true).2.read L)
      rw [hslot, show (s.cons a b true).2.read L = a by
        show (s.store ++ [a] ++ [b]).getD s.store.length .undefined = a; simp]
      exact hka
    · refine ⟨by rw [hs2]; simp [L], ?_, fun j hj => by cases hj; exact hfree⟩
      show ValRep φ' m'.heap m'.top.toNat T (m'.heap[i]!).b ((s.cons a b true).2.read (L + 1))
      rw [hslot, show (s.cons a b true).2.read (L + 1) = b by
        show (s.store ++ [a] ++ [b]).getD (s.store.length + 1) .undefined = b; simp]
      exact hkb
  · rw [hv]
    refine .pair (i := i) ⟨rfl, hpos, hi, hi24⟩ (by rw [hslot]; rfl) ?_ ?_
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


/-- The slots of a chain are slots in use. -/
theorem Chain.used {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is) :
    ∀ i ∈ is, Used h t i := by
  induction hc with
  | nil => intro i hi; exact absurd hi List.not_mem_nil
  | @cons l i is ho hk _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ho.used (by rw [hk]; decide)
    · exact ih j hj

theorem Chain.agree {h h' : Array Slot} {t t' : Nat} (hag : ∀ i, Used h t i → h'[i]! = h[i]!)
    (ht : t ≤ t') {l : UInt64} {is : List Nat} (hc : Chain h t l is) : Chain h' t' l is := by
  induction hc with
  | nil => exact .nil
  | @cons l i is ho hk _ ih =>
    have hu : Used h t i := ho.used (by rw [hk]; decide)
    rw [← hag _ hu] at hk
    exact .cons (ho.mono ht) hk (by rw [hag _ hu]; exact ih)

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


/-! ## Runs of allocations -/

/-- `m'` holds the first `n` allocations from `m`: they lie below the index of `m'`, the slots from
the index of `m` below that of `m'` are among them, the later allocations take the slots that
follow, the free slots fell by `n`, and every other slot is as in `m`. -/
structure Allocs (m m' : Machine) (n : Nat) : Prop where
  spent : room m' + n = room m
  fresh : ∀ q, Fresh m' q = Fresh m (q + n)
  top : m.top.toNat ≤ m'.top.toNat
  lt : ∀ q < n, Fresh m q < m'.top.toNat
  above : ∀ i, m.top.toNat ≤ i → i < m'.top.toNat → ∃ q < n, i = Fresh m q
  same : ∀ i, (∀ q < n, i ≠ Fresh m q) → m'.heap[i]! = m.heap[i]!

namespace Allocs

theorem refl (m : Machine) : Allocs m m 0 :=
  ⟨rfl, fun _ => rfl, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩

/-- One more allocation. -/
theorem step {m M : Machine} {n : Nat} (ha : Allocs m M n) (hM : Inv M) (h : 0 < room M)
    (kind a b c d : UInt64) : Allocs m (allocSlot M kind a b c d) (n + 1) where
  spent := by rw [allocSlot_room hM h]; have := ha.spent; omega
  fresh q := by rw [allocSlot_fresh hM h, ha.fresh]; congr 1; omega
  top := le_trans ha.top (allocSlot_top_le hM _ _ _ _ _)
  lt q hq := by
    by_cases e : q < n
    · exact lt_of_lt_of_le (ha.lt q e) (allocSlot_top_le hM _ _ _ _ _)
    · have hqn : q = n := by omega
      have := fresh_lt_allocSlot_top hM h kind a b c d
      rw [ha.fresh 0, Nat.zero_add] at this
      rw [hqn]; exact this
  above i h1 h2 := by
    by_cases e : i < M.top.toNat
    · obtain ⟨q, hq, e'⟩ := ha.above i h1 e
      exact ⟨q, by omega, e'⟩
    · have := allocSlot_above hM h kind a b c d (by omega) h2
      rw [ha.fresh 0, Nat.zero_add] at this
      exact ⟨n, by omega, this⟩
  same i hi := by
    have hne : i ≠ Fresh M 0 := by rw [ha.fresh 0, Nat.zero_add]; exact hi n (by omega)
    rw [allocSlot_get hM h, if_neg hne, ha.same i (fun q hq => hi q (by omega))]

theorem trans {m₁ m₂ m₃ : Machine} {a b : Nat} (h₁ : Allocs m₁ m₂ a) (h₂ : Allocs m₂ m₃ b) :
    Allocs m₁ m₃ (a + b) where
  spent := by have := h₁.spent; have := h₂.spent; omega
  fresh q := by rw [h₂.fresh, h₁.fresh]; congr 1; omega
  top := le_trans h₁.top h₂.top
  lt q hq := by
    by_cases e : q < a
    · exact lt_of_lt_of_le (h₁.lt q e) h₂.top
    · have := h₂.lt (q - a) (by omega)
      rw [h₁.fresh, show q - a + a = q by omega] at this
      exact this
  above i hi1 hi2 := by
    by_cases e : i < m₂.top.toNat
    · obtain ⟨q, hq, e'⟩ := h₁.above i hi1 e
      exact ⟨q, by omega, e'⟩
    · obtain ⟨q, hq, e2⟩ := h₂.above i (by omega) hi2
      rw [h₁.fresh] at e2
      exact ⟨q + a, by omega, e2⟩
  same i hi := by
    rw [h₂.same i (fun q hq e => hi (q + a) (by omega) (by rw [e, h₁.fresh])),
      h₁.same i (fun q hq => hi q (by omega))]

/-- A change of the registers that leaves the arena, the index, the capacity, and the free list. -/
theorem congr {m m' m'' : Machine} {n : Nat} (ha : Allocs m m' n) (h1 : m''.heap = m'.heap)
    (h2 : m''.cap = m'.cap) (h3 : m''.top = m'.top) (h4 : m''.free = m'.free := by rfl)
    (h5 : m''.nfree = m'.nfree := by rfl) : Allocs m m'' n := by
  have hf : ∀ q, Fresh m'' q = Fresh m' q := fun q => by
    unfold Fresh freeSlots; rw [h1, h3, h4, h5]
  have hr : room m'' = room m' := by unfold room; rw [h2, h3, h5]
  exact ⟨by rw [hr]; exact ha.spent, fun q => by rw [hf]; exact ha.fresh q,
    by rw [h3]; exact ha.top, fun q hq => by rw [h3]; exact ha.lt q hq,
    fun i hi1 hi2 => ha.above i hi1 (by rw [h3] at hi2; exact hi2),
    fun i hi => by rw [h1]; exact ha.same i hi⟩

/-- A slot in use at the start is unchanged. -/
theorem used {m M : Machine} {n : Nat} (ha : Allocs m M n) (hm : Inv m) {i : Nat}
    (hi : Used m.heap m.top.toNat i) : M.heap[i]! = m.heap[i]! :=
  ha.same i fun q _ e => fresh_not_used hm q (e ▸ hi)

theorem zero {m M : Machine} {n : Nat} (ha : Allocs m M n) (hm : Inv m) : M.heap[0]! = m.heap[0]! :=
  ha.same 0 fun q _ e => by have := fresh_pos hm q; omega

/-- A slot in use at the end that was not at the start is an allocation's. -/
theorem newIn {m M : Machine} {n : Nat} (ha : Allocs m M n) {i : Nat} (hi : NewIn m M i) :
    ∃ q < n, i = Fresh m q := by
  by_contra hn
  have hne : ∀ q < n, i ≠ Fresh m q := fun q hq e => hn ⟨q, hq, e⟩
  have he := ha.same i hne
  obtain ⟨h1, h2, h3⟩ := hi.2
  by_cases hit : i < m.top.toNat
  · exact hi.1 ⟨h1, hit, by rw [← he]; exact h3⟩
  · obtain ⟨q, hq, e⟩ := ha.above i (by omega) h2
    exact hne q hq e

/-- Allocations of slots that are no symbols and link to no slot, with no decided outcome and the
registers kept, extend the machine. -/
theorem ext {m M : Machine} {n : Nat} (ha : Allocs m M n) (hm : Inv m) (hinv : Inv M)
    (hl : M.status = 0) (hregs : EvalRegs m M) (hsy : M.syms = m.syms)
    (hplain : ∀ q < n, Plain (kindByte (M.heap[Fresh m q]!).kind))
    (hnf : ∀ q < n, kindByte (M.heap[Fresh m q]!).kind ≠ K_FRAME) : Ext m M where
  inv := hinv
  live := hl
  top := ha.top
  agree i hi := ha.used hm hi
  zero := ha.zero hm
  noSym i hi := by
    obtain ⟨q, hq, e⟩ := ha.newIn hi
    rw [e]; exact (hplain q hq).1
  regs := hregs
  syms := hsy
  links hlk := hlk.back (fun c hc => ⟨hc.1, by have := ha.top; have := hc.2.1; omega,
      by rw [ha.used hm hc]; exact hc.2.2⟩) fun i c _ hi hli => by
    by_cases hf : ∃ q, q < n ∧ i = Fresh m q
    · obtain ⟨q, hq, e⟩ := hf
      rw [e] at hli
      exact absurd hli (LinksTo.of_plain (hplain q hq))
    · have hne : ∀ q < n, i ≠ Fresh m q := fun q hq e => hf ⟨q, hq, e⟩
      refine ⟨?_, (LinksTo.congr (ha.same i hne)).mp hli⟩
      by_contra hge
      obtain ⟨q, hq, e⟩ := ha.above i (by omega) hi
      exact hne q hq e
  newOk i hi := by
    obtain ⟨q, hq, e⟩ := ha.newIn hi
    rw [e]; exact NewSlot.Ok.of_plain (hplain q hq) (FrameFree.of_kind (hnf q hq))

end Allocs

/-- The slots that an extension and then allocations put in use meet `NewSlot.Ok` when the
allocated slots do. -/
theorem NewSlot.ext_allocs {m M N : Machine} {n : Nat} (hx : Ext m M) (ha : Allocs M N n)
    (hq : ∀ q < n, NewSlot.Ok N.heap N.top.toNat (Fresh M q)) :
    ∀ i, NewIn m N i → NewSlot.Ok N.heap N.top.toNat i := by
  intro i hi
  by_cases hu : Used M.heap M.top.toNat i
  · exact (hx.newOk i ⟨hi.1, hu⟩).transfer ha.top (fun k hk => ha.used hx.inv hk) hu
  · obtain ⟨q, hq', rfl⟩ := ha.newIn ⟨hu, hi.2⟩
    exact hq q hq'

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


/-- The first `n` allocations from `m` hold fresh mutable pairs in their order: the pair of the
`j`-th holds the word `w j` and refers to the pair before it, the first to `acc`. -/
def FreshPairs (h : Array Slot) (m : Machine) (acc : UInt64) (n : Nat) (w : Nat → UInt64) :
    Prop :=
  ∀ j < n, h[Fresh m j]! = ⟨PAIRM, w j, if j = 0 then acc else ref (Fresh m (j - 1)), 0, 0⟩

/-- The last of the first `n` pairs allocated from `m`, or `acc` when there are none. -/
def freshHead (m : Machine) (acc : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then acc else ref (Fresh m (n - 1))

theorem count_succ (a : UInt64) (j : Nat) : a + UInt64.ofNat j + 1 = a + UInt64.ofNat (j + 1) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
  omega

/-- The machine `m` with the arena `H`, the index `T`, the value `V`, and the free list from `F`
of `N` slots, out of space. -/
def spaceOf (m : Machine) (H : Array Slot) (T V F N : UInt64) : Machine :=
  { m with heap := H, top := T, val := V, free := F, nfree := N, status := S_SPACE, detail := 0,
           mode := DONE }

/-- A walk along a chain of `n` pairs allocates `n` fresh pairs at the next `n` allocations' slots,
or runs out of space when fewer than `n` slots are free. -/
theorem walk_spec (g : Array Slot → UInt64 → UInt64) {m : Machine} (hm : Inv m)
    (hl : m.status = 0) {l acc c0 : UInt64} {is : List Nat} (hc : Chain m.heap m.top.toNat l is)
    (hg : ∀ h' : Array Slot, (∀ x, Used m.heap m.top.toNat x → h'[x]! = m.heap[x]!) →
      ∀ i ∈ is, g h' (ref i) = g m.heap (ref i)) :
    let st := LeanExe.repeatWhile 16777216 (m, l, acc, c0) walkCond (walkStep g)
    (is.length ≤ room m ∧ Ext m st.1 ∧ Allocs m st.1 is.length ∧ SameRegs m st.1 ∧
      FreshPairs st.1.heap m acc is.length (fun j => g m.heap (ref is[j]!)) ∧
      st.2.2.1 = freshHead m acc is.length ∧ st.2.2.2 = c0 + UInt64.ofNat is.length) ∨
    (room m < is.length ∧ st.1.status = S_SPACE ∧
      (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧ Inv st.1 ∧
      room st.1 = 0 ∧ st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree) := by
  intro st
  have hfuel : (16777216 : UInt64).toNat = 2 ^ 24 := rfl
  let slotq : Nat → Slot := fun q =>
    ⟨PAIRM, g m.heap (ref is[q]!), if q = 0 then acc else ref (Fresh m (q - 1)), 0, 0⟩
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 → Prop := fun j st =>
    j ≤ is.length ∧ st.2.1 = chainWord is j ∧
    ((Allocs m st.1 j ∧ Inv st.1 ∧
        (∃ H T V F N, st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N }) ∧
        (∀ q < j, st.1.heap[Fresh m q]! = slotq q) ∧
        st.2.2.1 = freshHead m acc j ∧ st.2.2.2 = c0 + UInt64.ofNat j) ∨
     (room m < is.length ∧ st.1.status = S_SPACE ∧
        (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧ Inv st.1 ∧
        room st.1 = 0 ∧ st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree))
  have h0 : I 0 (m, l, acc, c0) :=
    ⟨Nat.zero_le _, hc.get.1, Or.inl ⟨Allocs.refl m, hm,
      ⟨m.heap, m.top, m.val, m.free, m.nfree, rfl⟩, fun q hq => absurd hq (by omega), rfl,
      by simp⟩⟩
  have hs : ∀ j s, j < (16777216 : UInt64).toNat → I j s → walkCond s = true →
      I (j + 1) (walkStep g s) := by
    rintro j ⟨M, w, a, c⟩ _ ⟨hjn, hw, ⟨hA, hMi, ⟨H, T, V, F, N, hMe⟩, hq, ha, hcnt⟩ | hF⟩ hcond
    · simp only at hw ha hcnt hA hMi hMe hq
      subst hw ha hcnt
      have hMs : M.status = 0 := by rw [hMe]; exact hl
      have hagM : ∀ x, Used m.heap m.top.toNat x → M.heap[x]! = m.heap[x]! :=
        fun x hx => hA.used hm hx
      have hcM : Chain M.heap m.top.toNat l is := hc.agree hagM le_rfl
      have hcond' : isPair M.heap (chainWord is j) = true := by
        unfold walkCond at hcond; simp only [Bool.and_eq_true] at hcond; exact hcond.2
      rw [isPair_chainWord hcM] at hcond'
      have hj : j < is.length := of_decide_eq_true hcond'
      obtain ⟨ho, hkp, hnext⟩ := hc.get.2 j hj
      have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hj]
      have hi61 : is[j]! < 2 ^ 61 := ho.lt
      have hiu : Used m.heap m.top.toNat is[j]! := ho.used (by rw [hkp]; decide)
      have hgj : g M.heap (chainWord is j) = g m.heap (ref is[j]!) := by
        rw [hcw]; exact hg M.heap hagM _ (by rw [getElem!_pos is j hj]; exact List.getElem_mem hj)
      have hfb : fb M.heap (chainWord is j) = chainWord is (j + 1) := by
        rw [hcw, fb_ref _ hi61, hagM _ hiu, hnext]
      refine ⟨by omega, hfb, ?_⟩
      by_cases hr : 0 < room M
      · left
        have hF : Fresh M 0 = Fresh m j := by rw [hA.fresh 0, Nat.zero_add]
        refine ⟨hA.step hMi hr _ _ _ _ _, allocSlot_inv hMi (by decide) _ _ _ _, ?_, ?_, ?_,
          count_succ c0 j⟩
        · subst hMe
          exact ⟨_, _, _, _, _, allocSlot_ok hMi hr _ _ _ _ _⟩
        · intro q hq'
          show (allocSlot M PAIRM (g M.heap (chainWord is j)) (freshHead m acc j) 0 0).heap[
            Fresh m q]! = slotq q
          rw [allocSlot_get hMi hr, hF]
          by_cases e : q = j
          · subst e; rw [if_pos rfl, hgj]; rfl
          · rw [if_neg (fun h' => e (fresh_inj hm h')), hq q (by omega)]
        · show (allocSlot M PAIRM (g M.heap (chainWord is j)) (freshHead m acc j) 0 0).val = _
          rw [allocSlot_val hMi hr, hF]
          unfold freshHead; rw [if_neg (show ¬ (j + 1 = 0) by omega)]; rfl
      · right
        have hr0 : room M = 0 := by omega
        have hfl : allocSlot M PAIRM (g M.heap (chainWord is j)) (freshHead m acc j) 0 0 =
            { M with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hMi hr0, fail_of_zero hMs]
        refine ⟨by have := hA.spent; omega, ?_, ?_, allocSlot_full_inv hMi hr0 _ _ _ _ _, ?_, ?_⟩
        · show (allocSlot M PAIRM _ _ 0 0).status = S_SPACE
          rw [hfl]
        · intro x hx
          show (allocSlot M PAIRM _ _ 0 0).heap[x]! = _
          rw [hfl]; exact hagM x hx
        · show room (allocSlot M PAIRM _ _ 0 0) = 0
          rw [hfl]; exact hr0
        · have hsp : ∀ X : Machine, X = { M with status := S_SPACE, detail := 0, mode := DONE } →
              X = spaceOf m X.heap X.top X.val X.free X.nfree := by
            intro X hX; subst hX; subst hMe; rfl
          exact hsp _ hfl
    · obtain ⟨_, hst, _⟩ := hF
      unfold walkCond at hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact absurd (hst ▸ hcond.1) (show S_SPACE ≠ 0 by decide)
  have hstop : ∀ s, I (16777216 : UInt64).toNat s → walkCond s = false := by
    intro s hI
    have := hI.1
    rw [hfuel] at this
    have := hc.length_lt
    omega
  obtain ⟨j, _, ⟨hjn, hw, hS | hF⟩, hcond⟩ :=
    LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  · obtain ⟨hA, hinv, ⟨H, T, V, F, N, hst⟩, hq, ha, hcnt⟩ := hS
    have hst1 : st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N } := hst
    have hagS : ∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]! :=
      fun x hx => hA.used hm hx
    have hcH : Chain st.1.heap m.top.toNat l is := hc.agree hagS le_rfl
    have hc2 : (st.1.status == 0 && isPair st.1.heap st.2.1) = false := hcond
    have hw' : st.2.1 = chainWord is j := hw
    have hs0 : st.1.status = 0 := by rw [hst1]; exact hl
    rw [hw', hs0] at hc2
    simp only [beq_self_eq_true, Bool.true_and] at hc2
    rw [isPair_chainWord hcH] at hc2
    have hjn' : j = is.length := by have := of_decide_eq_false hc2; omega
    subst hjn'
    left
    refine ⟨by have := hA.spent; omega, ?_, hA, by rw [hst1]; rfl, hq, ha, hcnt⟩
    exact hA.ext hm hinv hs0 (by rw [hst1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [hst1])
      (fun q hq' => by rw [hq q hq']; show Plain (kindByte PAIRM); decide)
      (fun q hq' => by rw [hq q hq']; show kindByte PAIRM ≠ K_FRAME; decide)
  · right; exact hF

end Demos.Scheme.Refinement
