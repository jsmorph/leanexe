module

public import Demos.Scheme.Refinement.EvalReturn

@[expose] public section

/-! The rules of part R3 that write the store: `set!` of a variable of a `lambda` through its cell
and of a top-level variable through its symbol (§4.1.6), and a top-level definition, which writes
an existing top-level location or binds a fresh one (§5.2.1).  `EvalOk.write` states that a store
write at a place keeps the invariants of evaluation. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- A store write at the place of a location keeps the invariants of evaluation. -/
theorem EvalOk.write {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {l : Loc} {j : Nat} {f : Fin 4} (hl : φ l = some (.field j f))
    (hf : storeField (m.heap[j]!).kind f) {w : UInt64} {v : Val}
    (hw : ValRep φ m.heap m.top.toNat T w v) :
    EvalOk φ T { m with heap := m.heap.set! j ((m.heap[j]!).set f w) } (s.write l v) := by
  have hm := he.inv
  have hk : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).set f w)) :=
    keep_set_place hf ⟨l, Or.inl hl⟩
  refine ⟨inv_set hm _ _, he.live, he.map, he.store.write hT he.map hl hf hw,
    he.globals.write he.map hl hf, ?_, ?_, ?_, ?_,
    he.links.keep hk le_rfl fun i c h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · intro a b x ha hb
    exact he.syms a b x (ha.keep hk.symm le_rfl) (hb.keep hk.symm le_rfl)
  · intro i hi hkb
    rw [hk.kind hi] at hkb
    obtain ⟨x, hx, hb⟩ := he.symsWf i hi hkb
    exact ⟨x, hx.keep hk le_rfl, hb⟩
  · exact he.chain.keep hk le_rfl fun i h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  · refine he.fresh.step hk le_rfl (fun _ _ => rfl) fun l' _ hn => ⟨hn, ?_⟩
    have hne : l' ≠ l := by rintro rfl; rw [hl] at hn; cases hn
    rw [State.read_write s (he.store l _ hl).1, ite_eq_right hne]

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

/-- A step that writes the value register at a place, sets `loc` to `lc`, and returns the
unspecified value. -/
theorem stepEnd_write {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {v : Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {l : Loc} {j : Nat} {f : Fin 4} (hl : φ l = some (.field j f))
    (hf : storeField (m.heap[j]!).kind f) (hv : ValRep φ m.heap m.top.toNat T m.val v)
    {nk lc : UInt64} (hk : KontRep φ m.heap m.top.toNat T nk k) :
    StepEnd pc T φ m
      { m with
        k := nk
        loc := lc
        heap := m.heap.set! j ((m.heap[j]!).set f m.val)
        val := UNSPEC
        mode := RETURN } c (.ret .unspecified k (s.write l v)) := by
  have hkp : Keep φ m.heap m.top.toNat (m.heap.set! j ((m.heap[j]!).set f m.val)) :=
    keep_set_place hf ⟨l, Or.inl hl⟩
  have hev := he.write hT hl hf hv
  refine ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, .unspecified, ?_,
    hev.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, by show m.top.toNat ≤ _; omega⟩⟩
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
  refine ⟨jy, hjy.1.1, hjy.1.lt, by rw [← hjy.1.1]; exact hjy, ?_⟩
  rw [hjy.2.1]; exact kindByte_symbol _ (kwCode_lt y)

/-- `set!` stores the value at the variable's location and returns the unspecified value
(§4.1.6), and a top-level variable without a location is an error. -/
theorem ret_assign (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {x : Var} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.assign x ρ :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.assign x ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.assign x ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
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
      simp only [E_FN, E_ARG, E_IF, E_SEQ, E_TOP, E_TOPC, E_LSET, E_GSET, E_GDEF]
      simp
      rw [setA_slot _ (by omega)]; rfl
    rw [hstep]
    have hvl : Demos.Scheme.Semantics.varLoc ρ s x = some l := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    exact stepEnd_write hT he hpl (storeField_cell _ hkc) hv hk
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
            heap := m.heap.set! jy ((m.heap[jy]!).set 1 m.val)
            val := UNSPEC
            mode := RETURN } := by
        unfold returnStep locOf
        simp only [hne, hslot, hsub, hg, Bool.false_eq_true, ite_false]
        simp [E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET, hnu']
        rw [hw, setB_slot _ hjy]; rfl
      rw [hstep, hl]
      exact stepEnd_write hT he hpl (storeField_symbol_b hkb) hv hk

/-- A top-level definition (§5.2.1) stores the value at the variable's top-level location, or
binds a fresh location that holds it, and returns the unspecified value. -/
theorem ret_define (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {x : Sym} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.define x :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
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
        heap := m.heap.set! jy ((m.heap[jy]!).set 1 m.val)
        val := UNSPEC
        mode := RETURN } := by
    unfold returnStep locOf
    simp only [hne, hslot, hsub, Bool.false_eq_true, ite_false]
    simp [E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET, E_GDEF]
    rw [hw, setB_slot _ hjy]; rfl
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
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
    obtain ⟨hs', hgl', hφ', hkp, hg⟩ := define_new hT he.store he.globals he.map he.syms hsa hn hv
    refine ⟨_, hg, hkp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, .unspecified, ?_, ?_⟩,
      by show m.top.toNat ≤ _; omega⟩⟩
    · exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp hg le_rfl hr) hkp hg le_rfl
    · refine ⟨(inv_set he.inv jy ((m.heap[jy]!).set 1 m.val)).of_eq rfl rfl rfl rfl rfl rfl, he.live,
        hφ', hs', hgl', ?_, ?_, ?_, ?_,
        he.links.keep hkp le_rfl fun i c h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
      · intro a b y ha hb
        exact he.syms a b y (ha.keep hkp.symm le_rfl) (hb.keep hkp.symm le_rfl)
      · intro a ha hka
        rw [hkp.kind ha] at hka
        obtain ⟨y, hy, hb⟩ := he.symsWf a ha hka
        exact ⟨y, hy.keep hkp le_rfl, hb⟩
      · exact he.chain.keep hkp le_rfl fun i h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
      · refine he.fresh.step hkp le_rfl (fun y hy => ?_) fun l hl hn => ⟨?_, ?_⟩
        · have hyx : y ≠ x := by rintro rfl; exact hy jy hsa
          show ((x, s.store.length) :: s.globals).lookup y = s.globals.lookup y
          have hb : (y == x) = false := by simp [hyx]
          rw [List.lookup_cons, hb]
        · show φ.set s.store.length (.field jy 1) l = none
          unfold LocMap.set; rw [ite_eq_right (show l ≠ s.store.length by omega)]; exact hn
        · exact State.read_prefix (State.alloc_prefix s v) hl
  · rw [hl]
    exact stepEnd_write hT he hpl (storeField_symbol_b hkb) hv hk

end Demos.Scheme.Refinement
