module

public import Demos.Scheme.Refinement.EvalSimple

@[expose] public section

/-! The standard procedures that search a proper list (§6.3): `memq`, `memv`, `assq`, `assv`, and
`list-ref`.  The machine's walks stop at the first pair whose car, or whose car's car, is the key's
word, which `ValRep.eqv` equates with the reference's `eqv`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Walks that stop at a car -/

/-- A walk along a chain that stops at the first pair whose car fails `Q` ends at that pair, or at
`()` when every car passes. -/
theorem find_chain {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is)
    (Q : UInt64 → Bool) :
    ∃ j ≤ is.length,
      LeanExe.repeatWhile 16777216 l (fun l => isPair h l && Q (fa h l)) (fun l => fb h l) =
        chainWord is j ∧ (∀ q < j, Q (h[is[q]!]!).a = true) ∧
        (j < is.length → Q (h[is[j]!]!).a = false) := by
  have hn := hc.length_lt
  let I : Nat → UInt64 → Prop := fun j w =>
    j ≤ is.length ∧ w = chainWord is j ∧ ∀ q < j, Q (h[is[q]!]!).a = true
  have h0 : I 0 l := ⟨Nat.zero_le _, hc.get.1, fun q hq => absurd hq (by omega)⟩
  have hs : ∀ j w, j < (16777216 : UInt64).toNat → I j w →
      (isPair h w && Q (fa h w)) = true → I (j + 1) (fb h w) := by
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
  have hstop : ∀ w, I (16777216 : UInt64).toNat w → (isPair h w && Q (fa h w)) = false := by
    intro w hI; have := hI.1; rw [show (16777216 : UInt64).toNat = 2 ^ 24 from rfl] at this; omega
  obtain ⟨j, _, ⟨hj, hw, hq⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  refine ⟨j, hj, hw, hq, fun hjn => ?_⟩
  have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hjn]
  obtain ⟨ho, hk, _⟩ := hc.get.2 j hjn
  rw [hw, hcw, isPair_ref ho hk, Bool.true_and, fa_ref _ ho.lt] at hcond
  exact hcond

theorem find?_at {α : Type} [Inhabited α] (f : α → Bool) : ∀ (l : List α) (j : Nat), j ≤ l.length →
    (∀ q < j, f l[q]! = false) → (j < l.length → f l[j]! = true) →
    l.find? f = if j < l.length then some l[j]! else none
  | [], j, hj, _, _ => by simp
  | x :: l, 0, _, _, hf => by
    have := hf (by simp); simp at this; simp [this]
  | x :: l, j + 1, hj, hq, hf => by
    have hx : f x = false := by simpa using hq 0 (by omega)
    rw [List.find?_cons, hx]
    simp only
    rw [find?_at f l j (by simp at hj; omega) (fun q hq' => by simpa using hq (q + 1) (by omega))
      (fun hjl => by simpa using hf (by simp; omega))]
    simp

theorem memFind_find (s : State) (test : Val → Bool) : ∀ ps : List Val,
    ps.all Demos.Scheme.Semantics.isPairVal = true →
    Demos.Scheme.Semantics.memFind s test ps =
      (ps.find? fun p => test (Demos.Scheme.Semantics.carOf s p)).getD (.bool false)
  | [], _ => rfl
  | p :: ps, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases p with
    | pair a d mu =>
      simp only [Demos.Scheme.Semantics.memFind, List.find?_cons, Demos.Scheme.Semantics.carOf]
      cases test (s.read a)
      · exact memFind_find s test ps hall.2
      · rfl
    | _ => simp [Demos.Scheme.Semantics.isPairVal] at hall

theorem assFind_find (s : State) (test : Val → Bool) : ∀ ps : List Val,
    ps.all Demos.Scheme.Semantics.isPairVal = true →
    Demos.Scheme.Semantics.assFind s test ps =
      (ps.find? fun p => test (Demos.Scheme.Semantics.carOf s p)).getD (.bool false)
  | [], _ => rfl
  | p :: ps, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases p with
    | pair a d mu =>
      simp only [Demos.Scheme.Semantics.assFind, List.find?_cons, Demos.Scheme.Semantics.carOf]
      cases test (s.read a)
      · exact assFind_find s test ps hall.2
      · rfl
    | _ => simp [Demos.Scheme.Semantics.isPairVal] at hall

theorem PairAt.all_pairs {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} :
    ∀ {is : List Nat} {ps : List Val}, List.Forall₂ (PairAt φ h t T) is ps →
      ps.all Demos.Scheme.Semantics.isPairVal = true
  | _, _, .nil => rfl
  | _, _, .cons ⟨_, _, hp⟩ hr => by simp only [List.all_cons, hp, PairAt.all_pairs hr, Bool.and_self]

theorem chainWord_lt {is : List Nat} {j : Nat} (hj : j < is.length) : chainWord is j = ref is[j]! := by
  unfold chainWord; rw [if_pos hj]

theorem chainWord_end (is : List Nat) : chainWord is is.length = NILV := by
  unfold chainWord; rw [if_neg (Nat.lt_irrefl _)]

/-- The machine's `memFind` along the chain of a proper list's pairs is the reference's search of
the first pair whose car is `eqv` to the key. -/
theorem memFind_rep {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {l key : UInt64} {x : Val} {is : List Nat} {ps : List Val}
    (hch : Chain m.heap m.top.toNat l is) (hpa : List.Forall₂ (PairAt φ m.heap m.top.toNat T) is ps)
    (hkey : ValRep φ m.heap m.top.toNat T key x) :
    ValRep φ m.heap m.top.toNat T (memFind m.heap key l)
      (Demos.Scheme.Semantics.memFind s (Demos.Scheme.Semantics.eqv x) ps) := by
  have hcars := PairAt.cars he.store hpa
  have hlen : is.length = ps.length := hpa.length_eq
  rw [memFind_find s _ ps (PairAt.all_pairs hpa)]
  obtain ⟨j, hj, hr, hq, hf⟩ := find_chain hch (fun w => w != key)
  have htest : ∀ q < is.length, Demos.Scheme.Semantics.eqv x
      (Demos.Scheme.Semantics.carOf s ps[q]!) = !((m.heap[is[q]!]!).a != key) := by
    intro q hq'
    have hv := Forall₂.get hcars q hq'
    rw [getElem!_map_lt (by omega)] at hv
    rw [eqv_comm, ← hv.eqv he.map he.syms hkey]
    simp [bne]
  rw [find?_at _ ps j (by omega)
    (fun q hq' => by rw [htest q (by omega), hq q hq']; rfl)
    (fun hjl => by rw [htest j (by omega), hf (by omega)]; rfl)]
  unfold memFind
  simp only [hr]
  by_cases hjl : j < ps.length
  · rw [if_pos hjl, Option.getD_some, chainWord_lt (by omega)]
    have hpj := Forall₂.get hpa j (by omega)
    rw [isPair_ref hpj.1 (hch.get.2 j (by omega)).2.1, if_pos rfl]
    exact hpj.2.1
  · rw [if_neg hjl, Option.getD_none, show j = is.length by omega, chainWord_end, isPair_nil]
    exact .bool false

/-- The machine's `assFind` along the chain of a proper list of pairs is the reference's search of
the first element whose car is `eqv` to the key. -/
theorem assFind_rep {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {l key : UInt64} {x : Val} {is : List Nat} {xs : List Val}
    (hch : Chain m.heap m.top.toNat l is)
    (hcars : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is xs)
    (hall : xs.all Demos.Scheme.Semantics.isPairVal = true)
    (hkey : ValRep φ m.heap m.top.toNat T key x) :
    ValRep φ m.heap m.top.toNat T (assFind m.heap key l)
      (Demos.Scheme.Semantics.assFind s (Demos.Scheme.Semantics.eqv x) xs) := by
  have hlen : is.length = xs.length := hcars.length_eq
  rw [assFind_find s _ xs hall]
  obtain ⟨j, hj, hr, hq, hf⟩ := find_chain hch (fun w => fa m.heap w != key)
  have htest : ∀ q < is.length, Demos.Scheme.Semantics.eqv x
      (Demos.Scheme.Semantics.carOf s xs[q]!) = !(fa m.heap (m.heap[is[q]!]!).a != key) := by
    intro q hq'
    have hv := Forall₂.get hcars q hq'
    have hpq : Demos.Scheme.Semantics.isPairVal xs[q]! = true :=
      List.all_eq_true.mp hall _ (by rw [getElem!_pos xs q (by omega)]; exact List.getElem_mem _)
    obtain ⟨p', hp', _, hp61, hcar, _⟩ := hv.pair_parts he.store hpq
    rw [hp', fa_ref _ hp61, eqv_comm, ← hcar.eqv he.map he.syms hkey]
    simp [bne]
  rw [find?_at _ xs j (by omega)
    (fun q hq' => by rw [htest q (by omega), hq q hq']; rfl)
    (fun hjl => by rw [htest j (by omega), hf (by omega)]; rfl)]
  unfold assFind
  simp only [hr]
  by_cases hjl : j < xs.length
  · rw [if_pos hjl, Option.getD_some, chainWord_lt (by omega)]
    obtain ⟨ho, hk, _⟩ := hch.get.2 j (by omega)
    rw [isPair_ref ho hk, if_pos rfl, fa_ref _ ho.lt]
    exact Forall₂.get hcars j (by omega)
  · rw [if_neg hjl, Option.getD_none, show j = is.length by omega, chainWord_end, isPair_nil]
    exact .bool false

/-! ## The procedures -/

/-- `memq` and `memv` (§6.3) return the first pair of a proper list whose car is `eqv` to the key,
or `#f`, and signal an error of type on another list. -/
theorem simple_mem {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .memq ∨ p = .memv) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  have hm := he.inv
  have key : ∀ (x v : Val), ValRep φ m.heap m.top.toNat T (argX m) v →
      ValRep φ m.heap m.top.toNat T (argY m) x → ∀ q : Prim, (q = .memq ∨ q = .memv) →
      StepEnd pc T φ m (if (properLength m.heap m.cap (argX m)).2 then
          returnVal m (memFind m.heap (argY m) (argX m)) else runError m M_TYPE 0) c
        (simpleRes q [x, v] k s) := by
    intro x v hx hy q hq
    have hP := hx.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
    cases hps : s.pairs? v with
    | none =>
      rw [hps] at hP; rw [hP]
      have href : simpleRes q [x, v] k s = .fault (.error .wrongType) := by
        rcases hq with rfl | rfl <;>
          simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hps]
      rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | some ps =>
      rw [hps] at hP
      obtain ⟨is, hch, hpa, hpl⟩ := hP
      have href : simpleRes q [x, v] k s =
          .ret (Demos.Scheme.Semantics.memFind s (Demos.Scheme.Semantics.eqv x) ps) k s := by
        rcases hq with rfl | rfl <;>
          simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hps]
      rw [href, hpl, if_pos rfl]
      exact stepEnd_ret hk he (memFind_rep he hch hpa hy)
  rcases hp with rfl | rfl
  · obtain ⟨x, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key x v hx hy .memq (Or.inl rfl)
  · obtain ⟨x, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key x v hx hy .memv (Or.inr rfl)

/-- `assq` and `assv` (§6.3) return the first element of a proper list of pairs whose car is
`eqv` to the key, or `#f`, and signal an error of type on another list. -/
theorem simple_ass {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .assq ∨ p = .assv) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  have hm := he.inv
  have key : ∀ (x v : Val), ValRep φ m.heap m.top.toNat T (argX m) v →
      ValRep φ m.heap m.top.toNat T (argY m) x → ∀ q : Prim, (q = .assq ∨ q = .assv) →
      StepEnd pc T φ m (if ((properLength m.heap m.cap (argX m)).2 &&
          allPairs m.heap (argX m)) then
          returnVal m (assFind m.heap (argY m) (argX m)) else runError m M_TYPE 0) c
        (simpleRes q [x, v] k s) := by
    intro x v hx hy q hq
    have hP := hx.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
    cases hps : s.pairs? v with
    | none =>
      rw [hps] at hP; rw [hP, Bool.false_and]
      have href : simpleRes q [x, v] k s = .fault (.error .wrongType) := by
        rcases hq with rfl | rfl <;>
          simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_none]
      rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | some ps =>
      rw [hps] at hP
      obtain ⟨is, hch, hpa, hpl⟩ := hP
      have hcars := PairAt.cars he.store hpa
      have hap : allPairs m.heap (argX m) =
          (ps.map (Demos.Scheme.Semantics.carOf s)).all Demos.Scheme.Semantics.isPairVal := by
        unfold allPairs
        rw [scan_chain hch (isPair m.heap)]
        exact Forall₂.all_eq (fun _ _ hv => hv.isPair) hcars
      rw [hpl, hap, Bool.true_and]
      cases hall : (ps.map (Demos.Scheme.Semantics.carOf s)).all Demos.Scheme.Semantics.isPairVal with
      | false =>
        have href : simpleRes q [x, v] k s = .fault (.error .wrongType) := by
          rcases hq with rfl | rfl <;>
            simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps,
              Option.map_some, hall, Bool.false_eq_true, ite_false]
        rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
      | true =>
        have href : simpleRes q [x, v] k s =
            .ret (Demos.Scheme.Semantics.assFind s (Demos.Scheme.Semantics.eqv x)
              (ps.map (Demos.Scheme.Semantics.carOf s))) k s := by
          rcases hq with rfl | rfl <;>
            simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps,
              Option.map_some, hall, ite_true]
        rw [href, if_pos rfl]
        exact stepEnd_ret hk he (assFind_rep he hch hcars hall hy)
  rcases hp with rfl | rfl
  · obtain ⟨x, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key x v hx hy .assq (Or.inl rfl)
  · obtain ⟨x, v, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    exact key x v hx hy .assv (Or.inr rfl)

/-! ## `list-ref` -/

theorem ValRep.isFix {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    isFix w = (match v with | .int _ => true | _ => false) := by
  have hc := hv.class.1
  unfold Demos.Scheme.Machine.isFix; rw [hc]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

/-- A walk of `j` cdrs along a chain of at least `j` pairs. -/
theorem walk_cdrs {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat} (hc : Chain h t l is)
    {j : Nat} (hj : j ≤ is.length) :
    LeanExe.repeatWhile (UInt64.ofNat j) l (fun _ => true) (fun c => fb h c) = chainWord is j := by
  have hn := hc.length_lt
  have hfuel : (UInt64.ofNat j).toNat = j :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  let I : Nat → UInt64 → Prop := fun j' w => j' ≤ j ∧ w = chainWord is j'
  have h0 : I 0 l := ⟨Nat.zero_le _, hc.get.1⟩
  have hs : ∀ j' w, j' < (UInt64.ofNat j).toNat → I j' w → (fun _ => true) w = true →
      I (j' + 1) (fb h w) := by
    rintro j' w hj' ⟨_, rfl⟩ _
    rw [hfuel] at hj'
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j' (by omega)
    exact ⟨by omega, by rw [chainWord_lt (by omega), fb_ref _ ho.lt, hnext]⟩
  obtain ⟨j', hj', ⟨_, hw⟩, hstop⟩ := LeanExe.Dialect.repeatWhile_steps I h0 hs
  rw [hfuel] at hj' hstop
  have : j' = j := by
    by_contra hne
    exact absurd (hstop (by omega)) (by simp)
  rw [hw, this]

theorem int64_ofInt_toInt {k : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ k)
    (h2 : k ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) : (Int64.ofInt k).toInt = k := by
  rw [Int64.toInt_ofInt]
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  simp only [Int.bmod, Int64.size]
  split_ifs <;> omega

theorem int64_ofInt_toUInt64 {k : Int} (h0 : 0 ≤ k)
    (h2 : k ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    (Int64.ofInt k).toUInt64 = UInt64.ofNat k.toNat := by
  apply UInt64.toNat_inj.mp
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  show (Int64.ofInt k).toUInt64.toBitVec.toNat = _
  rw [Int64.toBitVec_toUInt64, Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
  have : k % ((2 ^ 64 : Nat) : Int) = k := Int.emod_eq_of_lt h0 (by omega)
  rw [this]

/-- `list-ref` (§6.3) returns the element at an index of a proper list, signals an error of index
outside the list and an error of type on another list or index. -/
theorem simple_listRef {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {args : List Val} {k : List Frame} {s : State}
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : Prim.listRef.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf .listRef)) c (simpleRes .listRef args k s) := by
  have hm := he.inv
  obtain ⟨v, x, rfl⟩ := simple_two rfl hacc
  obtain ⟨hx, hy⟩ := args_two ha
  show StepEnd pc T φ m (if !isFix (argX m) then runError m M_TYPE 0
    else if !(properLength m.heap m.cap (argY m)).2 then runError m M_TYPE 0
    else if fixVal (argX m) < 0 || (fixVal (argX m)).toUInt64 ≥ (properLength m.heap m.cap (argY m)).1
      then runError m M_INDEX 0
    else returnVal m (fa m.heap (cellAt m.heap (argY m) (fixVal (argX m)).toUInt64))) c
    (simpleRes .listRef [v, x] k s)
  rw [hx.isFix]
  cases x with
  | int n =>
    generalize hw : argX m = w at hx
    cases hx with
    | int h1 h2 =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, fixVal_fixWord h1 h2]
    have hP := hy.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
    cases hps : s.pairs? v with
    | none =>
      rw [hps] at hP; rw [hP]
      have href : simpleRes .listRef [v, .int n] k s = .fault (.error .wrongType) := by
        simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_none]
      rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | some ps =>
      rw [hps] at hP
      obtain ⟨is, hch, hpa, hpl⟩ := hP
      have hcars := PairAt.cars he.store hpa
      have hlen : is.length = ps.length := hpa.length_eq
      have hn24 := hch.length_lt
      rw [hpl]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
        rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2, Int64.toInt_zero]
      by_cases hin : 0 ≤ n ∧ n < ps.length
      · have href : simpleRes .listRef [v, .int n] k s =
            .ret ((ps.map (Demos.Scheme.Semantics.carOf s)).getD n.toNat .undefined) k s := by
          simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps,
            Option.map_some, List.length_map, hin, and_self, ite_true]
        rw [href, int64_ofInt_toUInt64 hin.1 h2]
        have hlt : ¬ (UInt64.ofNat n.toNat ≥ UInt64.ofNat ps.length) := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le,
            UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
            UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
          omega
        simp only [show ¬ Int64.ofInt n < 0 from fun h => by have := hneg.mp h; omega,
          decide_false, hlt, Bool.or_false, Bool.false_eq_true, ite_false]
        unfold cellAt
        rw [walk_cdrs hch (by omega), chainWord_lt (by omega)]
        obtain ⟨ho, _, _⟩ := hch.get.2 n.toNat (by omega)
        rw [fa_ref _ ho.lt]
        have hv := Forall₂.get hcars n.toNat (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
          ← getElem!_pos _ _ (by simp; omega)]
        exact stepEnd_ret hk he hv
      · have href : simpleRes .listRef [v, .int n] k s = .fault (.error .index) := by
          simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps,
            Option.map_some, List.length_map, hin, ite_false]
        rw [href]
        have hc : (decide (Int64.ofInt n < 0) ||
            decide ((Int64.ofInt n).toUInt64 ≥ UInt64.ofNat ps.length)) = true := by
          by_cases hn0 : n < 0
          · simp [hneg.mpr hn0]
          · have h0 : 0 ≤ n := by omega
            have h2' := h2
            unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2'
            rw [int64_ofInt_toUInt64 h0 h2]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            right
            rw [ge_iff_le, UInt64.le_iff_toNat_le,
              UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
              UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
            omega
        rw [if_pos hc]
        exact stepEnd_error he .index 0 (fun _ h => nomatch h)
  | proc _ q =>
    cases q <;> exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  | _ => exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)

/-! ## Compositions of `car` and `cdr` -/

def cxrNat (path : List Bool) : Nat := path.foldr (fun b q => 2 * q + if b then 1 else 0) 1

theorem cxrNat_pos : ∀ path : List Bool, 1 ≤ cxrNat path
  | [] => le_rfl
  | b :: bs => by
    have := cxrNat_pos bs
    show 1 ≤ 2 * cxrNat bs + _; omega

theorem cxrCode_toNat : ∀ path : List Bool, path.length ≤ 4 →
    (cxrCode path).toNat = cxrNat path ∧ cxrNat path < 2 ^ (path.length + 1)
  | [], _ => ⟨rfl, by decide⟩
  | b :: bs, hl => by
    obtain ⟨h1, h2⟩ := cxrCode_toNat bs (by simp at hl; omega)
    have hb : (if b then (1 : UInt64) else 0).toNat = if b then 1 else 0 := by cases b <;> rfl
    have hlen : bs.length ≤ 3 := by simp at hl; omega
    have hp : 2 ^ (bs.length + 1) ≤ 16 := by
      calc 2 ^ (bs.length + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 := rfl
    have hb1 : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
    refine ⟨?_, ?_⟩
    · show (2 * cxrCode bs + if b then 1 else 0).toNat = 2 * cxrNat bs + if b then 1 else 0
      rw [UInt64.toNat_add, UInt64.toNat_mul, h1, hb, show (2 : UInt64).toNat = 2 from rfl]
      omega
    · show 2 * cxrNat bs + (if b then 1 else 0) < 2 ^ (bs.length + 1 + 1)
      rw [Nat.pow_succ]; omega

theorem go_stop {α : Type} {cond : α → Bool} {step : α → α} {s : α} (hc : cond s = false) :
    ∀ k, LeanExe.repeatWhile.go cond step k s = s
  | 0 => rfl
  | k + 1 => by rw [LeanExe.repeatWhile.go, hc]; rfl

/-- The machine's walk of a composition of `car`s and `cdr`s is the reference's `cxrWalk`. -/
theorem cxrWalk_go {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s) :
    ∀ (path : List Bool), path.length ≤ 4 → ∀ k, path.length + 1 ≤ k → ∀ {x : UInt64} {v : Val},
    ValRep φ m.heap m.top.toNat T x v →
    let r := LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 × Bool => s.2.2 && s.1 > 1)
      (fun s => if isPair m.heap s.2.1 then
          (s.1 >>> 1, if s.1 &&& 1 == 1 then fa m.heap s.2.1 else fb m.heap s.2.1, true)
        else (s.1, s.2.1, false)) k (cxrCode path, x, true)
    match Demos.Scheme.Semantics.cxrWalk s path v with
    | .ok v' => r.2.2 = true ∧ ValRep φ m.heap m.top.toNat T r.2.1 v'
    | .error f => r.2.2 = false ∧ f = .error .wrongType
  | [], _, k, _, x, v, hv => by
    intro r
    have : r = (cxrCode [], x, true) := go_stop rfl k
    rw [this]; exact ⟨rfl, hv⟩
  | b :: bs, hl, k + 1, hk, x, v, hv => by
    intro r
    obtain ⟨h1, h2⟩ := cxrCode_toNat bs (by simp at hl; omega)
    have hq : (cxrCode (b :: bs)).toNat = 2 * cxrNat bs + if b then 1 else 0 :=
      (cxrCode_toNat (b :: bs) hl).1
    have hb1 : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
    have hcond : (true && decide (cxrCode (b :: bs) > 1)) = true := by
      simp only [Bool.true_and, decide_eq_true_eq]
      show (1 : UInt64).toNat < (cxrCode (b :: bs)).toNat
      rw [hq]; have := cxrNat_pos bs
      show 1 < _; omega
    have hr : r = LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 × Bool => s.2.2 && s.1 > 1)
      (fun s => if isPair m.heap s.2.1 then
          (s.1 >>> 1, if s.1 &&& 1 == 1 then fa m.heap s.2.1 else fb m.heap s.2.1, true)
        else (s.1, s.2.1, false)) k
      (if isPair m.heap x then (cxrCode (b :: bs) >>> 1, if cxrCode (b :: bs) &&& 1 == 1 then
          fa m.heap x else fb m.heap x, true) else (cxrCode (b :: bs), x, false)) := by
      show LeanExe.repeatWhile.go _ _ (k + 1) _ = _
      rw [LeanExe.repeatWhile.go]; simp only [hcond, ite_true]
    rw [hr, hv.isPair]
    cases v with
    | pair a d mu =>
      obtain ⟨p, hp, _, hp61, hva, hvd⟩ := hv.pair_parts he.store rfl
      simp only [Demos.Scheme.Semantics.isPairVal, ite_true]
      have hsh : cxrCode (b :: bs) >>> 1 = cxrCode bs := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_shiftRight, hq, h1, show (1 : UInt64).toNat % 64 = 1 from rfl,
          Nat.shiftRight_eq_div_pow]
        omega
      have hbit : (cxrCode (b :: bs) &&& 1 == 1) = b := by
        have : (cxrCode (b :: bs) &&& 1).toNat = if b then 1 else 0 := by
          rw [UInt64.toNat_and, hq, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
          cases b <;> simp
        cases b
        · rw [beq_eq_false_iff_ne]; intro e; rw [e] at this; exact absurd this (by decide)
        · rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [this]; rfl
      rw [hsh, hbit]
      have := cxrWalk_go he bs (by simp at hl; omega) k (by simp at hk; omega)
        (x := if b then fa m.heap x else fb m.heap x)
        (v := s.read (if b then a else d))
        (by cases b
            · rw [hp, fb_ref _ hp61]; exact hvd
            · rw [hp, fa_ref _ hp61]; exact hva)
      exact this
    | proc _ q =>
      have : LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 × Bool => s.2.2 && s.1 > 1)
        (fun s => if isPair m.heap s.2.1 then
          (s.1 >>> 1, if s.1 &&& 1 == 1 then fa m.heap s.2.1 else fb m.heap s.2.1, true)
        else (s.1, s.2.1, false)) k (cxrCode (b :: bs), x, false) = (cxrCode (b :: bs), x, false) :=
        go_stop rfl k
      cases q <;> (simp only [Demos.Scheme.Semantics.isPairVal, Bool.false_eq_true, ite_false]
                   rw [this]; exact ⟨rfl, rfl⟩)
    | _ =>
      have : LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 × Bool => s.2.2 && s.1 > 1)
        (fun s => if isPair m.heap s.2.1 then
          (s.1 >>> 1, if s.1 &&& 1 == 1 then fa m.heap s.2.1 else fb m.heap s.2.1, true)
        else (s.1, s.2.1, false)) k (cxrCode (b :: bs), x, false) = (cxrCode (b :: bs), x, false) :=
        go_stop rfl k
      simp only [Demos.Scheme.Semantics.isPairVal, Bool.false_eq_true, ite_false]
      rw [this]; exact ⟨rfl, rfl⟩

/-- The branch of `applySimple` for the codes of the compositions of `car` and `cdr`. -/
theorem applySimple_cxr {m : Machine} {c : UInt64} (h1 : 256 ≤ c.toNat) (h2 : c.toNat < 288) :
    applySimple m c = if (cxrWalk m.heap (c - P_CXR) (argX m)).2 then
      returnVal m (cxrWalk m.heap (c - P_CXR) (argX m)).1 else runError m M_TYPE 0 := by
  have hne : ∀ x : UInt64, x.toNat < 256 → (c == x) = false :=
    fun x hx => beq_eq_false_iff_ne.mpr (fun e => by subst e; omega)
  have hnum : (decide (P_NUM ≤ c) && decide (c ≤ N_ROUND)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; intro h; have : c.toNat ≤ 132 := h; omega
  have hge : c ≥ P_CXR := by show (256 : UInt64).toNat ≤ c.toNat; exact h1
  unfold applySimple
  simp only [hne P_NOT (by decide), hne P_ISBOOLEAN (by decide), hne P_EQ (by decide),
    hne P_EQV (by decide), hne P_ISPAIR (by decide), hne P_CONS (by decide),
    hne P_CAR (by decide), hne P_CDR (by decide), hne P_SETCAR (by decide),
    hne P_SETCDR (by decide), hne P_ISNULL (by decide), hne P_ISLIST (by decide),
    hne P_LIST (by decide), hne P_LENGTH (by decide), hne P_APPEND (by decide),
    hne P_REVERSE (by decide), hne P_LISTREF (by decide), hne P_MEMQ (by decide),
    hne P_MEMV (by decide), hne P_ASSQ (by decide), hne P_ASSV (by decide),
    hne P_ISPROCEDURE (by decide), hne P_ISVECTOR (by decide), hne P_LISTTOVECTOR (by decide),
    hnum, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [if_pos hge]; rfl

/-- The compositions of `car` and `cdr` (§6.3) follow their path, and signal an error of type at
an object on the way that is no pair. -/
theorem simple_cxr {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {path : List Bool} {args : List Val} {k : List Frame} {s : State}
    (hshort : path.length ≤ 4) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : (Prim.cxr path).arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf (.cxr path))) c
      (simpleRes (.cxr path) args k s) := by
  obtain ⟨v, rfl⟩ := simple_one rfl hacc
  have hx := argX_one ha
  obtain ⟨h1, h2⟩ := cxrCode_toNat path hshort
  have hp4 : 2 ^ (path.length + 1) ≤ 32 := by
    calc 2 ^ (path.length + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 32 := rfl
  have hc : (P_CXR + cxrCode path).toNat = 256 + cxrNat path := by
    rw [UInt64.toNat_add, h1, show P_CXR.toNat = 256 from rfl]; omega
  rw [show primCodeOf (.cxr path) = P_CXR + cxrCode path from rfl,
    applySimple_cxr (by omega) (by omega), UInt64.sub_eq_iff_eq_add.mpr (UInt64.add_comm _ _)]
  have hw := cxrWalk_go he path hshort 8 (by omega) hx
  unfold cxrWalk
  simp only [LeanExe.repeatWhile, show (8 : UInt64).toNat = 8 from rfl]
  cases hcw : Demos.Scheme.Semantics.cxrWalk s path v with
  | ok v' =>
    rw [hcw] at hw
    obtain ⟨hr, hv'⟩ := hw
    have href : simpleRes (.cxr path) [v] k s = .ret v' k s := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hcw, Except.map]
    rw [href, if_pos hr]
    exact stepEnd_ret hk he hv'
  | error f =>
    rw [hcw] at hw
    obtain ⟨hr, rfl⟩ := hw
    have href : simpleRes (.cxr path) [v] k s = .fault (.error .wrongType) := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hcw, Except.map]
    rw [href, if_neg (by rw [hr]; decide)]
    exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)

end Demos.Scheme.Refinement
