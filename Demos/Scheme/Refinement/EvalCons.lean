module

public import Demos.Scheme.Refinement.EvalFind

@[expose] public section

/-! The standard procedures of `applySimple` that allocate pairs or write them (§6.3): `cons`,
`set-car!`, `set-cdr!`, `list`, and `reverse`.  A fresh pair of the machine is the reference's
`cons` with two fresh locations at its fields (`EvalOk.consAt`), and a fresh list is the
reference's `listTail` (`EvalOk.ofFresh`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- A continuation survives allocations that extend the arena and a map that grows. -/
theorem Ext.kontG {φ φ' : LocMap} {T : TopRel} {m m' : Machine} (hT : T.Stable) (hx : Ext m m')
    (hg : Grows φ φ' m.heap m.top.toNat) {w : UInt64} {k : List Frame}
    (hk : KontRep φ m.heap m.top.toNat T w k) : KontRep φ' m'.heap m'.top.toNat T w k :=
  hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep φ') hg hx.top hr) (hx.keep φ') hg hx.top

/-- `cons` (§6.3) returns a fresh mutable pair. -/
theorem simple_cons {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : Prim.cons.arity.accepts args.length = true) (hcost : 1 ≤ stepCost pc c) :
    StepEnd pc T φ m (applySimple m (primCodeOf .cons)) c (simpleRes .cons args k s) := by
  have hm := he.inv
  obtain ⟨a, b, rfl⟩ := simple_two rfl hacc
  obtain ⟨hx, hy⟩ := args_two ha
  show StepEnd pc T φ m (returnVal (allocSlot m PAIRM (argY m) (argX m) 0 0)
      (allocSlot m PAIRM (argY m) (argX m) 0 0).val) c
    (.ret (s.cons a b true).1 k (s.cons a b true).2)
  by_cases h1 : 0 < room m
  · have hx1 := Ext.alloc hm he.live h1 (kind := PAIRM) (by decide) (argY m) (argX m) 0 0
    have hs1 : (allocSlot m PAIRM (argY m) (argX m) 0 0).heap[Fresh m 0]! =
        ⟨PAIRM, argY m, argX m, 0, 0⟩ := by
      rw [allocSlot_get hm h1, ite_eq_left rfl]
    have hv1 := allocSlot_val hm h1 PAIRM (argY m) (argX m) 0 0
    have hk1 := (allocSlot_regs hm h1 PAIRM (argY m) (argX m) 0 0).2.2.2
    have hr1 := allocSlot_room hm h1 PAIRM (argY m) (argX m) 0 0
    have hF1 := fresh_lt_allocSlot_top hm h1 PAIRM (argY m) (argX m) 0 0
    generalize allocSlot m PAIRM (argY m) (argX m) 0 0 = m1 at hx1 hs1 hv1 hk1 hr1 hF1 ⊢
    obtain ⟨hg, he1, hr1'⟩ := he.consAt hT hx1 (fresh_not_used hm 0) (fresh_pos hm 0) hF1
      (fresh_lt24 hm h1) hs1 hy hx
    refine stepEnd_grow (hx1.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg he.links
      ⟨rfl, by show ValRep _ _ _ T m1.val _; rw [hv1]; exact hr1',
        by show KontRep _ _ _ T m1.k k; rw [hk1]; exact Ext.kontG hT hx1 hg hk, he1.of_regs _ _⟩
      (by show room m ≤ room m1 + _; omega)
  · have hf1 : allocSlot m PAIRM (argY m) (argX m) 0 0 =
        { m with status := S_SPACE, detail := 0, mode := DONE } := by
      rw [allocSlot_full hm (by omega), fail_of_zero he.live]
    rw [hf1]
    exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)

theorem isMutable_pair {h : Array Slot} {i : Nat} (hi : i < 2 ^ 61) {mu : Bool} {n : UInt64}
    (hk : (h[i]!).kind = pairKind mu n) : isMutable h (ref i) = mu := by
  unfold isMutable; rw [slotAt_ref h hi, hk]; exact pairKind_mutable mu n

/-- `set-car!` and `set-cdr!` (§6.3) write a field of a mutable pair, and signal an error on an
immutable pair and an error of type on any other value. -/
theorem simple_setField {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .setCar ∨ p = .setCdr) (hT : T.Stable) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  have key : ∀ (pr v : Val) (b : Bool), ValRep φ m.heap m.top.toNat T (argY m) pr →
      ValRep φ m.heap m.top.toNat T (argX m) v →
      StepEnd pc T φ m (if !isPair m.heap (argY m) then runError m M_TYPE 0
        else if !isMutable m.heap (argY m) then runError m M_IMMUTABLE 0
        else returnVal (if b then setA m (argY m) (argX m) else setB m (argY m) (argX m)) UNSPEC) c
        (simpleRes (if b then .setCar else .setCdr) [pr, v] k s) := by
    intro pr v b hy hx
    rw [hy.isPair]
    cases pr with
    | pair a d mu =>
      generalize hwy : argY m = wy at hy
      cases hy with
      | @pair _ i _ _ _ _ ho hkd hla hld =>
      rw [ho.1, isMutable_pair ho.lt hkd]
      simp only [Demos.Scheme.Semantics.isPairVal, Bool.not_true, Bool.false_eq_true, ite_false]
      cases mu with
      | false =>
        simp only [Bool.not_false, ite_true]
        cases b <;> exact stepEnd_error he .immutable 0 (fun _ h => nomatch h)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hsf : ∀ f : Fin 4, f.val < 2 → storeField (m.heap[i]!).kind f := by
          intro f hf; rw [hkd]; exact storeField_pair_mutable _ f hf
        have fin : ∀ (l : Loc) (f : Fin 4), f.val < 2 → φ l = some (.field i f) →
            StepEnd pc T φ m
              (returnVal { m with heap := m.heap.set! i ((m.heap[i]!).set f (argX m)) } UNSPEC) c
              (.ret .unspecified k (s.write l v)) := by
          intro l f hf hl
          have hkp : Keep φ m.heap m.top.toNat (m.heap.set! i ((m.heap[i]!).set f (argX m))) :=
            keep_set_place (hsf f hf) ⟨l, Or.inl hl⟩
          have hev := he.write hT hl (hsf f hf) hx (by rw [hkd, kindByte_pairKind]; decide)
          refine ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩,
            Or.inr ⟨⟨rfl, .unspecified, ?_, hev.of_regs _ _⟩, by show room m ≤ room m + _; omega,
              StepNew.of_set (he.map.below l _ i hl rfl) rfl rfl (by rw [Slot.set_kind])
                (by rw [hkd, kindByte_pairKind]; exact ⟨by decide, by decide⟩)
                (SymsAssigned.of_set_kind rfl (Slot.set_kind _ _ _))⟩⟩
          exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp (Grows.refl φ m.heap _) le_rfl hr)
            hkp (Grows.refl φ m.heap _) le_rfl
        cases b
        · rw [if_neg (by decide), setB_slot m ho.lt]
          exact fin d 1 (by decide) hld
        · rw [if_pos rfl, setA_slot m ho.lt]
          exact fin a 0 (by decide) hla
    | proc _ q => cases q <;> cases b <;> exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | _ => cases b <;> exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  rcases hp with rfl | rfl
  · obtain ⟨pr, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key pr v true hy hx
  · obtain ⟨pr, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key pr v false hy hx

/-- The fresh list of the cars of a chain, in reverse order: the reference's `list` of the reversed
cars. -/
theorem freshList_end {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {l : UInt64} {is : List Nat} {xs : List Val} {k : List Frame}
    {s : State} (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hch : Chain m.heap m.top.toNat l is)
    (hcars : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is xs)
    (hcost : xs.length ≤ stepCost pc c) :
    StepEnd pc T φ m (returnVal (reverseOnto m l NILV) (reverseOnto m l NILV).val) c
      (.ret (s.list xs.reverse).1 k (s.list xs.reverse).2) := by
  have hm := he.inv
  have hlen : is.length = xs.length := hcars.length_eq
  rcases reverseOnto_spec hm he.live hch (acc := NILV) with
    ⟨h1, hx, hA, hsr, hfp, hhead⟩ | ⟨hcap, hst, hag, hr, _⟩
  · generalize reverseOnto m l NILV = M at hx hA hsr hfp hhead
    obtain ⟨φ', hg, he', hr'⟩ := he.ofFresh hT .nil xs hx (by omega)
      (fun j hj => hA.lt j (by omega)) (by rw [← hlen]; exact hfp)
      (fun j hj => Forall₂.get hcars j (by omega))
    refine stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg he.links
      ⟨rfl, by show ValRep _ _ _ T M.val _; rw [hhead, hlen]; exact hr',
        by show KontRep _ _ _ T M.k k; rw [hsr]; exact Ext.kontG hT hx hg hk, he'.of_regs _ _⟩
      (by show room m ≤ room M + _; have := hA.spent; omega)
  · exact stepEnd_space hag hst hr (by omega)

/-- `list` (§6.3) returns a fresh list of its arguments. -/
theorem simple_list {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {tag : Loc} {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse) :
    StepEnd pc T φ m (applySimple m (primCodeOf .list)) (.apply (.proc tag (.prim .list)) args k s)
      (simpleRes .list args k s) := by
  obtain ⟨is, hch, hcars⟩ := ha.chain
  have := freshList_end (pc := pc) (c := .apply (.proc tag (.prim .list)) args k s) hT he hk hch
    hcars (by show _ ≤ 8 * (args.length + 1) + _ + _; simp; omega)
  rw [List.reverse_reverse] at this
  exact this

/-- `reverse` (§6.3) returns a fresh list of the elements of a proper list in reverse order, and
signals an error of type on another value. -/
theorem simple_reverse {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {tag : Loc} {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : Prim.reverse.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf .reverse))
      (.apply (.proc tag (.prim .reverse)) args k s) (simpleRes .reverse args k s) := by
  have hm := he.inv
  obtain ⟨v, rfl⟩ := simple_one rfl hacc
  have hx := argX_one ha
  show StepEnd pc T φ m (if (properLength m.heap m.cap (argX m)).2 then
      returnVal (reverseOnto m (argX m) NILV) (reverseOnto m (argX m) NILV).val
    else runError m M_TYPE 0) _ (simpleRes .reverse [v] k s)
  have hP := hx.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
  cases hps : s.pairs? v with
  | none =>
    rw [hps] at hP; rw [hP]
    have href : simpleRes .reverse [v] k s = .fault (.error .wrongType) := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_none]
    rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  | some ps =>
    rw [hps] at hP
    obtain ⟨is, hch, hpa, hpl⟩ := hP
    have href : simpleRes .reverse [v] k s =
        .ret (s.list (ps.map (Demos.Scheme.Semantics.carOf s)).reverse).1 k
          (s.list (ps.map (Demos.Scheme.Semantics.carOf s)).reverse).2 := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_some]
    rw [href, hpl, if_pos rfl]
    refine freshList_end hT he hk hch (PairAt.cars he.store hpa) ?_
    show _ ≤ 8 * ([v].length + 1) + 4 * copyLen s .reverse [v] + _
    simp [copyLen, elemCount, elems_eq, hps]; omega

/-! ## The numeric procedures -/

/-- The branch of `applySimple` for the codes of the numeric procedures. -/
theorem applySimple_num {m : Machine} {c : UInt64} (h1 : 100 ≤ c.toNat) (h2 : c.toNat ≤ 132) :
    applySimple m c = { Numeric.apply m c with mode := RETURN } := by
  have hne : ∀ x : UInt64, x.toNat < 100 → (c == x) = false :=
    fun x hx => beq_eq_false_iff_ne.mpr (fun e => by subst e; omega)
  have hnum : (decide (P_NUM ≤ c) && decide (c ≤ N_ROUND)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨show (100 : UInt64).toNat ≤ c.toNat from h1, show c.toNat ≤ (132 : UInt64).toNat from h2⟩
  unfold applySimple
  simp only [hne P_NOT (by decide), hne P_ISBOOLEAN (by decide), hne P_EQ (by decide),
    hne P_EQV (by decide), hne P_ISPAIR (by decide), hne P_CONS (by decide),
    hne P_CAR (by decide), hne P_CDR (by decide), hne P_SETCAR (by decide),
    hne P_SETCDR (by decide), hne P_ISNULL (by decide), hne P_ISLIST (by decide),
    hne P_LIST (by decide), hne P_LENGTH (by decide), hne P_APPEND (by decide),
    hne P_REVERSE (by decide), hne P_LISTREF (by decide), hne P_MEMQ (by decide),
    hne P_MEMV (by decide), hne P_ASSQ (by decide), hne P_ASSV (by decide),
    hnum, Bool.or_false, Bool.false_eq_true, ite_false, ite_true]

theorem numCode_range (op : Demos.Scheme.Semantics.Numeric.Op) :
    100 ≤ (numCode op).toNat ∧ (numCode op).toNat ≤ 132 := by
  cases op <;> decide

/-- The numeric layer signals no error of an unbound variable. -/
theorem applyNumeric_ne_unbound (op : Demos.Scheme.Semantics.Numeric.Op) (args : List Val)
    (x : Sym) : Demos.Scheme.Semantics.applyNumeric Demos.Scheme.Semantics.Numeric.fixnum op args ≠
      .error (.error (.unbound x)) := by
  unfold Demos.Scheme.Semantics.applyNumeric Demos.Scheme.Semantics.numResult
  split
  · split <;> simp
  · dsimp only
    split
    · simp
    · split <;> (try split) <;> simp

/-- The numeric procedures (§6.5.5) follow the numeric layer `NumSim`. -/
theorem simple_num {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {op : Demos.Scheme.Semantics.Numeric.Op} {args : List Val}
    {k : List Frame} {s : State} (hnum : NumSim) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hn : m.nargs = UInt64.ofNat args.length) (hlen : args.length < 2 ^ 24)
    (hpr : PrimRep (.num op) (numCode op))
    (hacc : (Prim.num op).arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf (.num op))) c (simpleRes (.num op) args k s) := by
  obtain ⟨r1, r2⟩ := numCode_range op
  rw [show primCodeOf (.num op) = numCode op from rfl, applySimple_num r1 r2]
  have hsim := hnum φ m.heap m.top.toNat T op (numCode op) args m.args hpr ha hlen hacc
  rw [← hn] at hsim
  unfold Numeric.apply
  cases hr : Demos.Scheme.Semantics.applyNumeric Demos.Scheme.Semantics.Numeric.fixnum op args with
  | ok v =>
    rw [hr] at hsim
    obtain ⟨h0, hv⟩ := hsim
    have href : simpleRes (.num op) args k s = .ret v k s := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hr, Except.map]
    rw [href]
    simp only [h0, beq_self_eq_true, ite_true]
    exact stepEnd_ret hk he hv
  | error f =>
    rw [hr] at hsim
    obtain ⟨h0, hst⟩ := hsim
    have href : simpleRes (.num op) args k s = .fault f := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hr, Except.map]
    rw [href]
    simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
    rw [fail_of_zero he.live]
    refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨?_, by show room m ≤ room m + _; omega,
        StepNew.of_eq rfl rfl⟩⟩
    cases f with
    | error e =>
      refine ⟨by rw [hst]; rfl, fun x hx => ?_⟩
      subst hx; exact absurd hr (applyNumeric_ne_unbound op args x)
    | restriction q => show _ = _; rw [hst]; rfl
    | «syntax» _ => exact absurd hst h0
    | read _ _ => exact absurd hst h0

end Demos.Scheme.Refinement
