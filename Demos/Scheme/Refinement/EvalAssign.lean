module

public import Demos.Scheme.Refinement.EvalReturn

@[expose] public section

/-! The rules of part R3 that write the store: `set!` of a variable of a `lambda` through its cell
and of a top-level variable through its symbol (§4.1.6), and a top-level definition, which writes
an existing top-level location or binds a fresh one (§5.2.1).  `EvalOk.write` states that a store
write at a place on a slot that is no symbol keeps the invariants of evaluation, and
`EvalOk.assign` and `EvalOk.define` the writes of `setGlobal`, which set the flag `ASSIGNED` on the
symbol's kind word. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- A store write at the place of a location on a slot that is no symbol keeps the invariants of
evaluation. -/
theorem EvalOk.write {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {l : Loc} {j : Nat} {f : Fin 4} (hl : φ l = some (.field j f))
    (hf : storeField (m.heap[j]!).kind f) {w : UInt64} {v : Val}
    (hw : ValRep φ m.heap m.top.toNat T w v)
    (hns : kindByte (m.heap[j]!).kind ≠ K_SYMBOL) :
    EvalOk φ T { m with heap := m.heap.set! j ((m.heap[j]!).set f w) } (s.write l v) := by
  have hm := he.inv
  have hju : Used m.heap m.top.toNat j := he.map.below l _ j hl rfl
  have hk : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).set f w)) :=
    keep_set_place hf ⟨l, Or.inl hl⟩
  have hsz : j < m.heap.size := lt_size_of_storeField hf
  have hget : ∀ i : Nat, (m.heap.set! j ((m.heap[j]!).set f w))[i]! =
      if i = j then (m.heap[j]!).set f w else m.heap[i]! := fun i => set_get hsz _ i
  have hkind : ∀ i : Nat, ((m.heap.set! j ((m.heap[j]!).set f w))[i]!).kind = (m.heap[i]!).kind :=
    fun i => by
      rw [hget i]
      by_cases e : i = j
      · rw [if_pos e, Slot.set_kind, e]
      · rw [if_neg e]
  have hback : ∀ i : Nat, Used (m.heap.set! j ((m.heap[j]!).set f w)) m.top.toNat i →
      kindByte ((m.heap.set! j ((m.heap[j]!).set f w))[i]!).kind = K_SYMBOL →
      Used m.heap m.top.toNat i :=
    fun i hu _ => ⟨hu.1, hu.2.1, by rw [← hkind i]; exact hu.2.2⟩
  have hsym : ∀ i x, SymAt (m.heap.set! j ((m.heap[j]!).set f w)) m.top.toNat (ref i) i x →
      SymAt m.heap m.top.toNat (ref i) i x := fun i x hx => hx.of_set_place hf
  refine ⟨inv_set hm (not_free_of_kind hm hju.2.2)
      (fun _ => by rw [Slot.set_kind]; exact hm.unmarked j hju.2.1),
    he.live, he.map.mono hk le_rfl, he.store.write hT he.map hl hf hw,
    he.globals.write hl hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x ha hb
    exact he.syms a b x (hsym _ _ ha) (hsym _ _ hb)
  · intro i h1 hi hkb
    rw [hkind i] at hkb
    obtain ⟨x, hx, hb⟩ := he.symsWf i h1 hi hkb
    exact ⟨x, hx.keep hk le_rfl, hb⟩
  · exact he.chain.keep hk le_rfl hback
  · refine he.fresh.step hk le_rfl (fun _ _ => rfl) fun l' _ hn => ⟨hn, ?_⟩
    have hne : l' ≠ l := by rintro rfl; rw [hl] at hn; cases hn
    rw [State.read_write s (he.store l _ hl).1, if_neg hne]
  · refine he.links.keep hk le_rfl ?_
    intro i c h1 hi hu hli
    have hij : i ≠ j := fun e => hu (e ▸ hju)
    have he' : (m.heap.set! j ((m.heap[j]!).set f w))[i]! = m.heap[i]! := by
      rw [hget i, if_neg hij]
    rw [LinksTo.congr he'] at hli
    exact hu (hli.used h1 hi)
  · intro i x hx ha
    have hx0 := hsym i x hx
    rw [hkind i] at ha
    obtain ⟨hg, hr⟩ := he.unassigned i x hx0 ha
    refine ⟨hg, fun l' hl' => ?_⟩
    have hl0 : s.global x = some l' := hl'
    have hne : l' ≠ l := by
      intro e
      rcases he.globals i x hx0 with ⟨_, hn, _⟩ | ⟨l'', hl'', hp⟩
      · rw [hn] at hl0; cases hl0
      · rw [hl0] at hl''
        cases hl''
        rw [e, hl] at hp
        simp only [Option.some.injEq, Place.field.injEq] at hp
        rw [hp.1] at hns
        exact hns hx0.2.1.kindByte
    rw [State.read_write s (he.store l _ hl).1, if_neg hne]; exact hr l' hl0

/-- `setGlobal`'s write of the top-level location of the symbol at slot `j`, which sets the flag
`ASSIGNED`, keeps the invariants of evaluation. -/
theorem EvalOk.assign {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {j : Nat} {x : Sym} (hx : SymAt m.heap m.top.toNat (ref j) j x)
    {l : Loc} (hl : φ l = some (.field j 1)) {w : UInt64} {v : Val}
    (hw : ValRep φ m.heap m.top.toNat T w v) :
    EvalOk φ T { m with heap := m.heap.set! j ((m.heap[j]!).assign w) } (s.write l v) := by
  have hm := he.inv
  have hkb : kindByte (m.heap[j]!).kind = K_SYMBOL := hx.2.1.kindByte
  have hju : Used m.heap m.top.toNat j := hx.1.used (by rw [hkb]; decide)
  have hk : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).assign w)) :=
    keep_set_assign hkb ⟨l, Or.inl hl⟩
  have hsz : j < m.heap.size := lt_size_of_kind hju.2.2
  have hget : ∀ i : Nat, (m.heap.set! j ((m.heap[j]!).assign w))[i]! =
      if i = j then (m.heap[j]!).assign w else m.heap[i]! := fun i => set_get hsz _ i
  have hkbs : ∀ i : Nat, kindByte ((m.heap.set! j ((m.heap[j]!).assign w))[i]!).kind =
      kindByte (m.heap[i]!).kind := fun i => by
    rw [hget i]
    by_cases e : i = j
    · rw [if_pos e, e]; exact kindByte_or_assigned _
    · rw [if_neg e]
  have hback : ∀ i : Nat, Used (m.heap.set! j ((m.heap[j]!).assign w)) m.top.toNat i →
      kindByte ((m.heap.set! j ((m.heap[j]!).assign w))[i]!).kind = K_SYMBOL →
      Used m.heap m.top.toNat i :=
    fun i hu _ => ⟨hu.1, hu.2.1, by rw [← hkbs i]; exact hu.2.2⟩
  have hsym : ∀ i y, SymAt (m.heap.set! j ((m.heap[j]!).assign w)) m.top.toNat (ref i) i y →
      SymAt m.heap m.top.toNat (ref i) i y := fun i y hy => SymAt.of_assign hx hy
  refine ⟨inv_set hm (not_free_of_kind hm hju.2.2) (fun _ => by
      show ((m.heap[j]!).kind ||| ASSIGNED) &&& MARKED = 0
      rw [or_assigned_and_marked]; exact hm.unmarked j hju.2.1),
    he.live, he.map.mono hk le_rfl, he.store.assign hT he.map hl hkb hw,
    he.globals.assign hx hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b y ha hb
    exact he.syms a b y (hsym _ _ ha) (hsym _ _ hb)
  · intro i h1 hi hkb'
    rw [hkbs i] at hkb'
    obtain ⟨y, hy, hb⟩ := he.symsWf i h1 hi hkb'
    exact ⟨y, hy.keep hk le_rfl, hb⟩
  · exact he.chain.keep hk le_rfl hback
  · refine he.fresh.step hk le_rfl (fun _ _ => rfl) fun l' _ hn => ⟨hn, ?_⟩
    have hne : l' ≠ l := by rintro rfl; rw [hl] at hn; cases hn
    rw [State.read_write s (he.store l _ hl).1, if_neg hne]
  · refine he.links.keep hk le_rfl ?_
    intro i c h1 hi hu hli
    have hij : i ≠ j := fun e => hu (e ▸ hju)
    have he' : (m.heap.set! j ((m.heap[j]!).assign w))[i]! = m.heap[i]! := by
      rw [hget i, if_neg hij]
    rw [LinksTo.congr he'] at hli
    exact hu (hli.used h1 hi)
  · intro i y hy ha
    by_cases e : i = j
    · rw [hget i, if_pos e] at ha
      have : ((m.heap[j]!).kind ||| ASSIGNED) &&& ASSIGNED = 0 := ha
      rw [or_assigned_and_assigned] at this
      exact absurd this (by decide)
    · rw [hget i, if_neg e] at ha
      have hy0 := hsym i y hy
      obtain ⟨hg, hr⟩ := he.unassigned i y hy0 ha
      refine ⟨hg, fun l' hl' => ?_⟩
      have hl0 : s.global y = some l' := hl'
      have hne : l' ≠ l := by
        intro el
        rcases he.globals i y hy0 with ⟨_, hn, _⟩ | ⟨l'', hl'', hp⟩
        · rw [hn] at hl0; cases hl0
        · rw [hl0] at hl''
          cases hl''
          rw [el, hl] at hp
          simp only [Option.some.injEq, Place.field.injEq] at hp
          exact e hp.1.symm
      rw [State.read_write s (he.store l _ hl).1, if_neg hne]; exact hr l' hl0

/-- `setGlobal`'s definition of a symbol without a top-level location: the reference's fresh
location holds the value, and the symbol's field `b` becomes its place. -/
theorem EvalOk.define {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {j : Nat} {x : Sym} (hx : SymAt m.heap m.top.toNat (ref j) j x)
    (hnone : s.global x = none) {w : UInt64} {v : Val}
    (hw : ValRep φ m.heap m.top.toNat T w v) :
    EvalOk (φ.set s.store.length (.field j 1)) T
        { m with heap := m.heap.set! j ((m.heap[j]!).assign w) }
        { (s.alloc v).2 with globals := (x, s.store.length) :: (s.alloc v).2.globals } ∧
      Keep (φ.set s.store.length (.field j 1)) m.heap m.top.toNat
        (m.heap.set! j ((m.heap[j]!).assign w)) ∧
      Grows φ (φ.set s.store.length (.field j 1)) m.heap m.top.toNat := by
  have hm := he.inv
  obtain ⟨hs', hgl', hφ', hk, hg⟩ := define_new hT he.store he.globals he.map he.syms hx hnone hw
  have hkb : kindByte (m.heap[j]!).kind = K_SYMBOL := hx.2.1.kindByte
  have hju : Used m.heap m.top.toNat j := hx.1.used (by rw [hkb]; decide)
  have hsz : j < m.heap.size := lt_size_of_kind hju.2.2
  have hget : ∀ i : Nat, (m.heap.set! j ((m.heap[j]!).assign w))[i]! =
      if i = j then (m.heap[j]!).assign w else m.heap[i]! := fun i => set_get hsz _ i
  have hkbs : ∀ i : Nat, kindByte ((m.heap.set! j ((m.heap[j]!).assign w))[i]!).kind =
      kindByte (m.heap[i]!).kind := fun i => by
    rw [hget i]
    by_cases e : i = j
    · rw [if_pos e, e]; exact kindByte_or_assigned _
    · rw [if_neg e]
  have hback : ∀ i : Nat, Used (m.heap.set! j ((m.heap[j]!).assign w)) m.top.toNat i →
      kindByte ((m.heap.set! j ((m.heap[j]!).assign w))[i]!).kind = K_SYMBOL →
      Used m.heap m.top.toNat i :=
    fun i hu _ => ⟨hu.1, hu.2.1, by rw [← hkbs i]; exact hu.2.2⟩
  have hsym : ∀ i y, SymAt (m.heap.set! j ((m.heap[j]!).assign w)) m.top.toNat (ref i) i y →
      SymAt m.heap m.top.toNat (ref i) i y := fun i y hy => SymAt.of_assign hx hy
  have hglob : ∀ y, y ≠ x →
      ({ (s.alloc v).2 with globals := (x, s.store.length) :: (s.alloc v).2.globals } :
        State).global y = s.global y := fun y hyx => by
    show ((x, s.store.length) :: s.globals).lookup y = s.globals.lookup y
    have hb : (y == x) = false := by simp [hyx]
    rw [List.lookup_cons, hb]
  have hread : ∀ l, l < s.store.length →
      ({ (s.alloc v).2 with globals := (x, s.store.length) :: (s.alloc v).2.globals } :
        State).read l = s.read l := fun l hl => State.read_prefix (State.alloc_prefix s v) hl
  refine ⟨⟨inv_set hm (not_free_of_kind hm hju.2.2) (fun _ => by
      show ((m.heap[j]!).kind ||| ASSIGNED) &&& MARKED = 0
      rw [or_assigned_and_marked]; exact hm.unmarked j hju.2.1),
    he.live, hφ', hs', hgl', ?_, ?_, ?_, ?_, ?_, ?_⟩, hk, hg⟩
  · intro a b y ha hb
    exact he.syms a b y (hsym _ _ ha) (hsym _ _ hb)
  · intro i h1 hi hkb'
    rw [hkbs i] at hkb'
    obtain ⟨y, hy, hb⟩ := he.symsWf i h1 hi hkb'
    exact ⟨y, hy.keep hk le_rfl, hb⟩
  · exact he.chain.keep hk le_rfl hback
  · refine he.fresh.step hk le_rfl (fun y hy => ?_) fun l hl hn => ⟨?_, hread l hl⟩
    · exact hglob y fun hyx => hy j (hyx ▸ hx)
    · show φ.set s.store.length (.field j 1) l = none
      unfold LocMap.set; rw [if_neg (show l ≠ s.store.length by omega)]; exact hn
  · refine he.links.keep hk le_rfl ?_
    intro i c h1 hi hu hli
    have hij : i ≠ j := fun e => hu (e ▸ hju)
    have he' : (m.heap.set! j ((m.heap[j]!).assign w))[i]! = m.heap[i]! := by
      rw [hget i, if_neg hij]
    rw [LinksTo.congr he'] at hli
    exact hu (hli.used h1 hi)
  · intro i y hy ha
    by_cases e : i = j
    · rw [hget i, if_pos e] at ha
      have : ((m.heap[j]!).kind ||| ASSIGNED) &&& ASSIGNED = 0 := ha
      rw [or_assigned_and_assigned] at this
      exact absurd this (by decide)
    · rw [hget i, if_neg e] at ha
      have hy0 := hsym i y hy
      have hyx : y ≠ x := by
        rintro rfl; exact e (he.syms i j y hy0 hx)
      obtain ⟨hg0, hr⟩ := he.unassigned i y hy0 ha
      rw [hglob y hyx]
      refine ⟨hg0, fun l' hl' => ?_⟩
      rw [hread l' (init_global_lt (hg0 ▸ hl') (hr l' hl'))]; exact hr l' hl'

theorem KontRep.assign_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {x : Var} {ρ : Env} {k : List Frame} (hk : KontRep φ h t T w (.assign x ρ :: k)) :
    (∃ i n l, FrameAt h t w i E_LSET l ∧ (h[i]!).b = UInt64.ofNat n ∧ n < 2 ^ 24 ∧
      scopeIndex (ρ.map Prod.fst) x = some n ∧ EnvRep φ h t (h[i]!).c ρ ∧
      KontRep φ h t T (h[i]!).a k) ∨
    (∃ i y l, x = .id y ∧ FrameAt h t w i E_GSET l ∧ SymObj h t (h[i]!).b y ∧
      scopeIndex (ρ.map Prod.fst) (.id y) = none ∧ KontRep φ h t T (h[i]!).a k) := by
  cases hk with
  | assignL hf hn hn24 hx he hk => exact Or.inl ⟨_, _, _, hf, hn, hn24, hx, he, hk⟩
  | assignG hf hs hx hk => exact Or.inr ⟨_, _, _, rfl, hf, hs, hx, hk⟩

theorem KontRep.define_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {x : Sym} {k : List Frame} (hk : KontRep φ h t T w (.define x :: k)) :
    ∃ i l, FrameAt h t w i E_GDEF l ∧ SymObj h t (h[i]!).b x ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | define hf hs hk => exact ⟨_, _, hf, hs, hk⟩

/-- A step that writes the value register at a place on a slot that is no symbol, sets `loc` to
`lc`, and returns the unspecified value. -/
theorem stepEnd_write {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {v : Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {l : Loc} {j : Nat} {f : Fin 4} (hl : φ l = some (.field j f))
    (hf : storeField (m.heap[j]!).kind f) (hv : ValRep φ m.heap m.top.toNat T m.val v)
    {nk lc : UInt64} (hk : KontRep φ m.heap m.top.toNat T nk k)
    (hns : kindByte (m.heap[j]!).kind ≠ K_SYMBOL)
    (hnc : kindByte (m.heap[j]!).kind ≠ K_CHUNK ∧ kindByte (m.heap[j]!).kind ≠ K_VECTOR) :
    StepEnd pc T φ m
      { m with
        k := nk
        loc := lc
        heap := m.heap.set! j ((m.heap[j]!).set f m.val)
        val := UNSPEC
        mode := RETURN } c (.ret .unspecified k (s.write l v)) := by
  have hkp : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).set f m.val)) :=
    keep_set_place hf ⟨l, Or.inl hl⟩
  have hev := he.write hT hl hf hv hns
  refine ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, .unspecified, ?_,
    hev.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, by show room m ≤ room m + _; omega,
    StepNew.of_set (he.map.below l _ j hl rfl) rfl rfl (by rw [Slot.set_kind]) hnc
      (SymsAssigned.of_set_kind rfl (Slot.set_kind _ _ _))⟩⟩
  exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp (Grows.refl φ m.heap _) le_rfl hr) hkp
    (Grows.refl φ m.heap _) le_rfl

/-- A step of `setGlobal` that writes the value register at the top-level location of the symbol
at slot `j`, sets `loc` to `lc`, and returns the unspecified value. -/
theorem stepEnd_assign {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {v : Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {j : Nat} {x : Sym} (hx : SymAt m.heap m.top.toNat (ref j) j x)
    {l : Loc} (hl : φ l = some (.field j 1)) (hv : ValRep φ m.heap m.top.toNat T m.val v)
    {nk lc : UInt64} (hk : KontRep φ m.heap m.top.toNat T nk k)
    (hfr : ∃ i, Used m.heap m.top.toNat i ∧ kindByte (m.heap[i]!).kind = K_FRAME ∧
      (subOf (m.heap[i]!).kind = E_GSET ∨ subOf (m.heap[i]!).kind = E_GDEF) ∧
      (m.heap[i]!).b = ref j) :
    StepEnd pc T φ m
      { m with
        k := nk
        loc := lc
        heap := m.heap.set! j ((m.heap[j]!).assign m.val)
        val := UNSPEC
        mode := RETURN } c (.ret .unspecified k (s.write l v)) := by
  have hkp : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).assign m.val)) :=
    keep_set_assign hx.2.1.kindByte ⟨l, Or.inl hl⟩
  have hev := he.assign hT hx hl hv
  refine ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, .unspecified, ?_,
    hev.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, by show room m ≤ room m + _; omega,
    StepNew.of_set (hx.1.used (by rw [hx.2.1.kindByte]; decide)) rfl rfl
      (by show kindByte ((m.heap[j]!).kind ||| ASSIGNED) = _; rw [kindByte_or_assigned])
      (by rw [hx.2.1.kindByte]; exact ⟨by decide, by decide⟩) (SymsAssigned.of_set_frame rfl hfr)⟩⟩
  exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp (Grows.refl φ m.heap _) le_rfl hr) hkp
    (Grows.refl φ m.heap _) le_rfl

theorem setA_slot (m : Machine) {j : Nat} (hj : j < 2 ^ 61) (w : UInt64) :
    setA m (ref j) w = { m with heap := m.heap.set! j ((m.heap[j]!).set 0 w) } := setA_eq m hj w

theorem setB_slot (m : Machine) {j : Nat} (hj : j < 2 ^ 61) (w : UInt64) :
    setB m (ref j) w = { m with heap := m.heap.set! j ((m.heap[j]!).set 1 w) } := setB_eq m hj w

theorem storeField_cell (kind : UInt64) (hk : kind = mkKind K_CELL 0 0) : storeField kind 0 := by
  subst hk; decide

theorem storeField_symbol_b {kind : UInt64} (hk : kindByte kind = K_SYMBOL) :
    storeField kind 1 := by
  unfold storeField; rw [hk]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]

/-- The symbol slot of a top-level variable's word. -/
theorem SymObj.slot {h : Array Slot} {t : Nat} {w : UInt64} {y : Sym} (hs : SymObj h t w y) :
    ∃ jy, w = ref jy ∧ jy < 2 ^ 61 ∧ SymAt h t (ref jy) jy y ∧
      kindByte (h[jy]!).kind = K_SYMBOL := by
  obtain ⟨jy, hjy⟩ := hs
  exact ⟨jy, hjy.1.1, hjy.1.lt, by rw [← hjy.1.1]; exact hjy, hjy.2.1.kindByte⟩

/-- `set!` stores the value at the variable's location and returns the unspecified value
(§4.1.6): a variable of a `lambda` through its cell, and a top-level variable through its symbol,
whose flag `ASSIGNED` `setGlobal` sets; a top-level variable without a location is an error. -/
theorem ret_assign (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {x : Var} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.assign x ρ :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.assign x ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.assign x ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  have hst : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.assign x ρ :: k) s) =
      match Demos.Scheme.Semantics.varLoc ρ s x with
      | some l => .ret .unspecified k (s.write l v)
      | none => .fault (Demos.Scheme.Semantics.unboundError x) := rfl
  rw [hst]
  rcases hkr.assign_inv with ⟨i, n, lf, hf, hb, hn24, hsi, henv, hk⟩ |
    ⟨i, y, lf, rfl, hf, hsym, hsi, hk⟩
  · obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
    obtain ⟨j, l, hcell, hlk, hpl, hkc, _, hj24⟩ := henv.cellAt hn24 hsi
    have hstep : returnStep m =
        { m with
          k := (m.heap[i]!).a
          loc := locOf m (m.heap[i]!).kind
          heap := m.heap.set! j ((m.heap[j]!).set 0 m.val)
          val := UNSPEC
          mode := RETURN } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hb, hcell, Bool.false_eq_true, ite_false]
      simp only [E_FN, E_ARG, E_IF, E_SEQ, E_TOP, E_LSET, E_GSET, E_GDEF]
      simp
      rw [setA_slot _ (by omega)]; rfl
    rw [hstep]
    have hvl : Demos.Scheme.Semantics.varLoc ρ s x = some l := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    exact stepEnd_write hT he hpl (storeField_cell _ hkc) hv hk (by rw [hkc]; decide)
      (by rw [hkc]; exact ⟨by decide, by decide⟩)
  · obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
    obtain ⟨jy, hw, hjy, hsa, hkb⟩ := hsym.slot
    have hlk : ρ.lookup (.id y) = none := by
      have := scopeIndex_map_lookup (.id y) ρ
      rw [hsi] at this
      cases e : ρ.lookup (.id y) with
      | none => rfl
      | some _ => rw [e] at this; cases this
    have hvl : Demos.Scheme.Semantics.varLoc ρ s (.id y) = s.global y := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    have hg : fb m.heap (m.heap[i]!).b = (m.heap[jy]!).b := by rw [hw, fb_ref _ hjy]
    rcases he.globals jy y hsa with ⟨hub, hn, _⟩ | ⟨l, hl, hpl⟩
    · have hstep : returnStep m =
          runError { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } M_UNBOUND
            (m.heap[i]!).b := by
        unfold returnStep locOf
        simp only [hne, hslot, hsub, hg, hub, Bool.false_eq_true, ite_false]
        simp [E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET]
      rw [hstep, hn]
      show StepEnd pc T φ m _ _ (.fault (.error (.unbound y)))
      exact StepEnd.congr (m₁ := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind })
        rfl rfl rfl rfl rfl rfl
        (stepEnd_error (m := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind })
          (he.congr rfl rfl rfl rfl rfl rfl rfl rfl)
          (.unbound y) _
          fun y' e => by cases e; exact hsym)
    · have hnu' : (m.heap[jy]!).b ≠ UNBOUND := (he.store l _ hpl).2.ne_unbound
      have hstep : returnStep m =
          { m with
            k := (m.heap[i]!).a
            loc := locOf m (m.heap[i]!).kind
            heap := m.heap.set! jy ((m.heap[jy]!).assign m.val)
            val := UNSPEC
            mode := RETURN } := by
        unfold returnStep locOf
        simp only [hne, hslot, hsub, hg, Bool.false_eq_true, ite_false]
        simp [E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET, hnu']
        rw [hw, setGlobal_eq _ hjy]; rfl
      rw [hstep, hl]
      exact stepEnd_assign hT he hsa hpl hv hk (hf.names (Or.inl rfl) hw)

/-- A top-level definition (§5.2.1) stores the value at the variable's top-level location, or
binds a fresh location that holds it, and returns the unspecified value; `setGlobal` sets the
flag `ASSIGNED` of the symbol. -/
theorem ret_define (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {x : Sym} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.define x :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.define x :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.define x :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, lf, hf, hsym, hk⟩ := hkr.define_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  obtain ⟨jy, hw, hjy, hsa, hkb⟩ := hsym.slot
  have hstep : returnStep m =
      { m with
        k := (m.heap[i]!).a
        loc := locOf m (m.heap[i]!).kind
        heap := m.heap.set! jy ((m.heap[jy]!).assign m.val)
        val := UNSPEC
        mode := RETURN } := by
    unfold returnStep locOf
    simp only [hne, hslot, hsub, Bool.false_eq_true, ite_false]
    simp [E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET, E_GDEF]
    rw [hw, setGlobal_eq _ hjy]; rfl
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  have hst : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.define x :: k) s) =
      match s.global x with
      | some l => .ret .unspecified k (s.write l v)
      | none => .ret .unspecified k
          { (s.alloc v).2 with globals := (x, s.store.length) :: (s.alloc v).2.globals } := rfl
  rw [hst]
  rcases he.globals jy x hsa with ⟨_, hn, _⟩ | ⟨l, hl, hpl⟩
  · rw [hn]
    obtain ⟨hev, hkp, hg⟩ := he.define hT hsa hn hv
    refine ⟨_, hg, hkp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, .unspecified, ?_, ?_⟩,
      by show room m ≤ room m + _; omega,
      StepNew.of_set (hsa.1.used (by rw [hsa.2.1.kindByte]; decide)) rfl rfl
        (by show kindByte ((m.heap[jy]!).kind ||| ASSIGNED) = _; rw [kindByte_or_assigned])
        (by rw [hsa.2.1.kindByte]; exact ⟨by decide, by decide⟩)
        (SymsAssigned.of_set_frame rfl (hf.names (Or.inr rfl) hw))⟩⟩
    · exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp hg le_rfl hr) hkp hg le_rfl
    · exact hev.congr rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [hl]
    exact stepEnd_assign hT he hsa hpl hv hk (hf.names (Or.inr rfl) hw)

end Demos.Scheme.Refinement
