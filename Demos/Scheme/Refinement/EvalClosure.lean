module

public import Demos.Scheme.Refinement.EvalBind

@[expose] public section

/-! The application of a closure (§4.1.4): the fixed variables bound to fresh cells that hold the
arguments, the rest variable to a fresh cell that holds a fresh list of the surplus arguments, and
the body evaluated in the new environment; a number of arguments that the formals do not accept is
an error.

The machine allocates the rest list first, then the rest cell, then the cells of the fixed
variables from the last, while the reference allocates the locations of the fixed variables first;
the map of the new locations (`closureMap`) therefore places them out of the machine's order, and
`MapOk.extend` states the invariant of the map for any such block of new field places. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- A map that extends `φ` by field places on fresh slots from `t` below `t'`, injectively. -/
theorem MapOk.extend {φ φ' : LocMap} {t t' : Nat} (hφ : MapOk φ t) (hsub : φ.Sub φ')
    (hnew : ∀ l p, φ' l = some p → φ l = none → ∃ i f, p = .field i f ∧ t ≤ i ∧ i < t')
    (hinj : ∀ l l' p, φ' l = some p → φ' l' = some p → φ l = none → φ l' = none → l = l')
    (ht : t ≤ t') : MapOk φ' t' := by
  have hold : ∀ l p, φ' l = some p → φ l = some p ∨ φ l = none := fun l p e => by
    cases e' : φ l with
    | none => exact Or.inr rfl
    | some q => rw [hsub l q e'] at e; exact Or.inl (by rw [e])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b p ha hb
    rcases hold a p ha with ha' | ha' <;> rcases hold b p hb with hb' | hb'
    · exact hφ.inj a b p ha' hb'
    · obtain ⟨i, f, rfl, hi, _⟩ := hnew b _ hb hb'
      have := hφ.below a _ i ha' rfl; omega
    · obtain ⟨i, f, rfl, hi, _⟩ := hnew a _ ha ha'
      have := hφ.below b _ i hb' rfl; omega
    · exact hinj a b p ha hb ha' hb'
  · intro a p i e hp
    rcases hold a p e with e' | e'
    · have := hφ.below a p i e' hp; omega
    · obtain ⟨j, f, rfl, _, hj⟩ := hnew a _ e e'
      cases hp; exact hj
  · intro a b i f k ha hb
    rcases hold b _ hb with hb' | hb'
    · rcases hold a _ ha with ha' | ha'
      · exact hφ.sep a b i f k ha' hb'
      · obtain ⟨j, g, e, hj, _⟩ := hnew a _ ha ha'
        cases e
        have := hφ.below b _ i hb' rfl; omega
    · obtain ⟨j, g, e, _, _⟩ := hnew b _ hb hb'
      cases e
  · intro p c hp
    exact hsub _ _ (hφ.prims p c hp)

/-- The rest part of the values that a call appends to the store. -/
def restCells : Option Var → Nat → List Val → List Val
  | none, _, _ => []
  | some _, B, vs => cellsOf B vs .nil ++ [pairVal B .nil vs.length]

theorem bindCells_eq : ∀ (L : Nat) (fs : List Var) (r : Option Var) (vs : List Val),
    ArityFits fs r vs.length →
    bindCells L fs r vs = vs.take fs.length ++ restCells r (L + fs.length) (vs.drop fs.length)
  | L, [], none, vs, h => by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · cases vs with
      | nil => rfl
      | cons _ _ => simp at h
    · simp at h
  | L, [], some _, vs, _ => by simp [bindCells, restCells]
  | L, x :: xs, r, v :: vs, h => by
    have h' : ArityFits xs r vs.length := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by simp at h2; omega⟩
      · exact Or.inr ⟨h1, by simp at h2; omega⟩
    rw [bindCells, bindCells_eq (L + 1) xs r vs h']
    simp [Nat.add_assoc, Nat.add_comm 1]
  | L, x :: xs, r, [], h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

/-- The environment of a call is the bindings of the fixed variables before that of the rest. -/
theorem bindEnv_eq : ∀ (L : Nat) (fs : List Var) (r : Option Var) (vs : List Val) (ρ : Env),
    fs.length ≤ vs.length →
    bindEnv L fs r vs ρ = (fs.zip (List.range' L fs.length)) ++
      bindEnv (L + fs.length) [] r (vs.drop fs.length) ρ
  | L, [], r, vs, ρ, _ => by simp
  | L, x :: xs, r, v :: vs, ρ, h => by
    rw [bindEnv, bindEnv_eq (L + 1) xs r vs ρ (by simp at h; omega)]
    simp [List.range'_succ, Nat.add_assoc, Nat.add_comm 1]
  | L, x :: xs, r, [], ρ, h => by simp at h

theorem FreshK.init {kd : UInt64} {h : Array Slot} {t : Nat} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshK kd h t acc (n + 1) w) : FreshK kd h t acc n w :=
  fun j hj => hf j (by omega)

/-- Fresh cells from `t2`, the last allocated first, are the environment of the fixed variables
before the environment at `acc`. -/
theorem EnvRep.fresh {φ : LocMap} {h : Array Slot} {t' t2 : Nat} {acc : UInt64}
    {w : Nat → UInt64} {ρt : Env} (htl : EnvRep φ h t' acc ρt) (hpos : 1 ≤ t2) :
    ∀ (fs : List Var) (L : Nat), FreshK (mkKind K_CELL 0 0) h t2 acc fs.length w →
      t2 + fs.length ≤ t' → t2 + fs.length ≤ 2 ^ 24 →
      (∀ j < fs.length, φ (L + j) = some (.field (t2 + (fs.length - 1 - j)) 0)) →
      EnvRep φ h t' (freshHead t2 acc fs.length) (fs.zip (List.range' L fs.length) ++ ρt)
  | [], _, _, _, _, _ => htl
  | x :: xs, L, hf, ht, h24, hφ => by
    simp only [List.length_cons] at hf ht h24 hφ
    rw [List.length_cons, freshHead_succ, List.range'_succ, List.zip_cons_cons, List.cons_append]
    have hslot := hf xs.length (by omega)
    refine .cons ⟨rfl, by omega, by omega, by omega⟩ (by rw [hslot]) ?_ ?_
    · have := hφ 0 (by omega); simpa using this
    · rw [hslot, freshHead_eq]
      exact EnvRep.fresh htl hpos xs (L + 1) hf.init (by omega) (by omega) fun j hj => by
        have := hφ (j + 1) (by omega)
        rw [show L + (j + 1) = L + 1 + j by omega,
          show xs.length + 1 - 1 - (j + 1) = xs.length - 1 - j by omega] at this
        exact this

/-- Fresh pairs from `t` ending in `()`, whose fields are the places of the locations from `B`,
are the reference's fresh list of `listTail`. -/
theorem ValRep.restList {φ : LocMap} {h : Array Slot} {t' : Nat} {T : TopRel} {t B p : Nat}
    {w : Nat → UInt64} (hf : FreshK PAIRM h t NILV p w) (hpos : 1 ≤ t) (ht : t + p ≤ t')
    (h24 : t + p ≤ 2 ^ 24)
    (hφ : ∀ q < p, φ (B + 2 * q) = some (.field (t + q) 0) ∧
      φ (B + 2 * q + 1) = some (.field (t + q) 1)) :
    ∀ q ≤ p, ValRep φ h t' T (freshHead t NILV q) (pairVal B .nil q)
  | 0, _ => .nil
  | q + 1, hq => by
    rw [freshHead_succ]
    have hslot := hf q (by omega)
    refine .pair ⟨rfl, by omega, by omega, by omega⟩ (m := true) (by rw [hslot]; rfl) ?_ ?_
    · simpa using (hφ q (by omega)).1
    · simpa using (hφ q (by omega)).2

/-- The places of a call's new locations: the fixed variables' cells from `t2`, the last first;
the rest list's pairs from `t`; and the rest variable's cell at `t + p`. -/
def closureMap (φ : LocMap) (L n p t t2 : Nat) (hasRest : Bool) : LocMap := fun (l : Nat) =>
  if L ≤ l ∧ l < L + n then some (.field (t2 + (n - 1 - (l - L))) 0)
  else if hasRest ∧ L + n ≤ l ∧ l < L + n + 2 * p then
    some (.field (t + (l - (L + n)) / 2) ⟨(l - (L + n)) % 2, by omega⟩)
  else if hasRest ∧ l = L + n + 2 * p then some (.field (t + p) 0)
  else φ l

theorem closureMap_inj {φ : LocMap} {L n p t t2 : Nat} {hasRest : Bool}
    (ht2 : t2 = t + p + (if hasRest then 1 else 0)) :
    ∀ (a b : Nat) (q : Place), closureMap φ L n p t t2 hasRest a = some q →
      closureMap φ L n p t t2 hasRest b = some q → φ a = none → φ b = none → a = b := by
  intro a b q ha hb ha' hb'
  have e2 := ha.trans hb.symm
  unfold closureMap at e2 ha hb
  cases hasRest with
  | false =>
    simp only [Bool.false_eq_true, false_and, if_false] at e2 ha hb ht2
    split_ifs at e2 ha hb with h1 h2
    · simp only [Option.some.injEq, Place.field.injEq] at e2; have := e2.1; omega
    · rw [hb] at hb'; cases hb'
    · rw [ha] at ha'; cases ha'
    · rw [ha] at ha'; cases ha'
  | true =>
    simp only [true_and, if_true] at e2 ha hb ht2
    split_ifs at e2 ha hb <;>
      first
      | (rw [ha] at ha'; cases ha')
      | (rw [hb] at hb'; cases hb')
      | (simp only [Option.some.injEq, Place.field.injEq, Fin.ext_iff, Fin.val_zero] at e2; omega)

theorem closureMap_ok {φ : LocMap} {L n p t t2 : Nat} {hasRest : Bool} {h : Array Slot}
    (hφ : MapOk φ t) (hL : ∀ l : Nat, L ≤ l → φ l = none)
    (ht2 : t2 = t + p + (if hasRest then 1 else 0)) :
    MapOk (closureMap φ L n p t t2 hasRest) (t2 + n) ∧
      Grows φ (closureMap φ L n p t t2 hasRest) h t := by
  have hsub : φ.Sub (closureMap φ L n p t t2 hasRest) := fun (l : Nat) q e => by
    have hl : l < L := by
      by_contra hc; rw [hL l (by omega)] at e; cases e
    unfold closureMap
    rw [if_neg (show ¬ (L ≤ l ∧ l < L + n) by omega),
      if_neg (show ¬ (hasRest = true ∧ L + n ≤ l ∧ l < L + n + 2 * p) by omega),
      if_neg (show ¬ (hasRest = true ∧ l = L + n + 2 * p) by omega)]
    exact e
  have hnew : ∀ l q, closureMap φ L n p t t2 hasRest l = some q → φ l = none →
      ∃ i f, q = .field i f ∧ t ≤ i ∧ i < t2 + n := by
    intro (l : Nat) q e e'
    unfold closureMap at e
    split_ifs at e with h1 h2 h3
    · cases e; exact ⟨_, _, rfl, by omega, by omega⟩
    · cases e
      rw [h2.1] at ht2; simp only [ite_true] at ht2
      exact ⟨_, _, rfl, by omega, by omega⟩
    · cases e
      rw [h3.1] at ht2; simp only [ite_true] at ht2
      exact ⟨_, _, rfl, by omega, by omega⟩
    · rw [e] at e'; cases e'
  refine ⟨hφ.extend hsub hnew ?_ (by omega), hsub, fun l q e e' i hi => Or.inl ?_⟩
  · exact closureMap_inj ht2
  · obtain ⟨i', f, rfl, hi', _⟩ := hnew l q e e'
    cases hi; exact hi'

/-! ## The application of a closure -/

theorem fc_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fc h (ref i) = (h[i]!).c := by
  unfold fc; rw [slotAt_ref h hi]

theorem step_APPLY (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = APPLY) : step names src m = applyStep names m := by
  unfold step; simp [hm, EVAL, RETURN, APPLY]

theorem ValRep.closure_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {tag : Loc} {fs : List Var} {r : Option Var} {body : List Expr} {last : Expr} {ρ : Env}
    (hv : ValRep φ h t T w (.proc tag (.closure fs r body last ρ))) :
    ∃ i, Obj t w i ∧ (h[i]!).kind = mkKind K_CLOSURE 0 0 ∧ φ tag = some (.obj i) ∧
      RunCode φ h t (ρ.map Prod.fst) (h[i]!).a (.lam fs r body last) ∧
      EnvRep φ h t (h[i]!).b ρ := by
  cases hv with
  | closure ho hk htag hc he => exact ⟨_, ho, hk, htag, hc, he⟩

theorem CodeRep.lam_inv {h : Array Slot} {lo hi : Nat} {K : Nat → UInt64 → Const → Prop}
    {σ : List Var} {w : UInt64} {fs : List Var} {r : Option Var} {body : List Expr} {last : Expr}
    (hc : CodeRep h lo hi K σ w (.lam fs r body last)) :
    ∃ q, CodeAt h lo hi w q C_LAMBDA ∧ (h[q]!).a = UInt64.ofNat fs.length ∧
      fs.length < 2 ^ 24 ∧ (h[q]!).b = (if r.isSome then 1 else 0) ∧
      ChainRep h lo hi K (fs ++ r.toList ++ σ) (h[q]!).c (body ++ [last]) := by
  cases hc with
  | lam hat hn hlen hr hch => exact ⟨_, hat, hn, hlen, hr, hch⟩

theorem ofNat_ne_iff {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) :
    (UInt64.ofNat a != UInt64.ofNat b) = !decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · have : UInt64.ofNat a ≠ UInt64.ofNat b := fun h => e (by
      have := congrArg UInt64.toNat h
      rwa [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this)
    simp [this, e]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) :
    (decide (UInt64.ofNat a < UInt64.ofNat b)) = decide (a < b) := by
  have h1 : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have h2 : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  by_cases e : a < b
  · rw [decide_eq_true e, decide_eq_true (show UInt64.ofNat a < UInt64.ofNat b from by
      show (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat; rw [h1, h2]; exact e)]
  · rw [decide_eq_false e, decide_eq_false (show ¬ UInt64.ofNat a < UInt64.ofNat b from fun h' => e
      (by have : (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat := h'; rwa [h1, h2] at this))]

/-- The machine's test of the number of arguments of a closure is the reference's. -/
theorem arity_test {fs : List Var} {r : Option Var} {a : Nat} (ha : a < 2 ^ 24)
    (hf : fs.length < 2 ^ 24) :
    (((!((if r.isSome then (1 : UInt64) else 0) == 1) &&
        UInt64.ofNat a != UInt64.ofNat fs.length) ||
      (((if r.isSome then (1 : UInt64) else 0) == 1) &&
        decide (UInt64.ofNat a < UInt64.ofNat fs.length))) = true) ↔
      ¬ ArityFits fs r a := by
  rw [ofNat_ne_iff ha hf, ofNat_lt_iff ha hf]
  cases r with
  | none => simp [ArityFits]
  | some x => simp [ArityFits]

theorem gA_right {α : Type} [Inhabited α] {l1 l2 : List α} {k : Nat} (hk : k < l2.length) :
    (l1 ++ l2)[l1.length + k]! = l2[k]! := by
  rw [getElem!_pos (l1 ++ l2) (l1.length + k) (by simp; omega), getElem!_pos l2 k hk,
    List.getElem_append_right (by omega)]
  simp

theorem gA_left {α : Type} [Inhabited α] {l1 l2 : List α} {k : Nat} (hk : k < l1.length) :
    (l1 ++ l2)[k]! = l1[k]! := by
  rw [getElem!_pos (l1 ++ l2) k (by simp; omega), getElem!_pos l1 k hk,
    List.getElem_append_left hk]

theorem getElem!_take {α : Type} [Inhabited α] {l : List α} {n i : Nat} (hi : i < n)
    (hn : n ≤ l.length) : (l.take n)[i]! = l[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos l i (by omega)]; simp

theorem getElem!_drop {α : Type} [Inhabited α] {l : List α} {n i : Nat} (hi : n + i < l.length) :
    (l.drop n)[i]! = l[n + i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos l (n + i) hi]; simp

/-- The values that a call appends, by position: the fixed arguments, then the rest list's pairs,
then the rest list. -/
theorem bindCells_get {L : Nat} {fs : List Var} {r : Option Var} {vs : List Val}
    (hfit : ArityFits fs r vs.length) :
    (∀ i < fs.length, (bindCells L fs r vs)[i]! = vs[i]!) ∧
    (r.isSome → ∀ q < vs.length - fs.length,
      (bindCells L fs r vs)[fs.length + 2 * q]! = vs[vs.length - 1 - q]! ∧
      (bindCells L fs r vs)[fs.length + 2 * q + 1]! =
        pairVal (L + fs.length) .nil q) ∧
    (r.isSome → (bindCells L fs r vs)[fs.length + 2 * (vs.length - fs.length)]! =
      pairVal (L + fs.length) .nil (vs.length - fs.length)) ∧
    (bindCells L fs r vs).length = fs.length +
      (if r.isSome then 2 * (vs.length - fs.length) + 1 else 0) := by
  have hle : fs.length ≤ vs.length := by rcases hfit with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [bindCells_eq L fs r vs hfit]
  have htk : (vs.take fs.length).length = fs.length := by simp; omega
  have hdl : (vs.drop fs.length).length = vs.length - fs.length := by simp
  refine ⟨fun i hi => ?_, fun hr q hq => ?_, fun hr => ?_, ?_⟩
  · rw [gA_left (by omega), getElem!_take hi hle]
  · cases r with
    | none => simp at hr
    | some x =>
      have hl := cellsOf_length (L + fs.length) .nil (vs.drop fs.length)
      obtain ⟨h1, h2⟩ := cellsOf_get (L + fs.length) .nil (vs.drop fs.length) q (by omega)
      simp only [restCells]
      rw [show fs.length + 2 * q = (vs.take fs.length).length + 2 * q by rw [htk],
        show (vs.take fs.length).length + 2 * q + 1 = (vs.take fs.length).length + (2 * q + 1)
          by omega, gA_right (by simp [hl]; omega), gA_right (by simp [hl]; omega),
        gA_left (by omega), gA_left (by omega), h1, h2, hdl, getElem!_drop (by omega)]
      refine ⟨?_, rfl⟩
      congr 1; omega
  · cases r with
    | none => simp at hr
    | some x =>
      have hl := cellsOf_length (L + fs.length) .nil (vs.drop fs.length)
      simp only [restCells]
      rw [show fs.length + 2 * (vs.length - fs.length) =
          (vs.take fs.length).length + 2 * (vs.length - fs.length) by rw [htk],
        gA_right (by simp only [List.length_append, List.length_cons, List.length_nil, hl]; omega),
        show 2 * (vs.length - fs.length) =
          (cellsOf (L + fs.length) (vs.drop fs.length) .nil).length + 0 by rw [hl, hdl]; omega,
        gA_right (by simp), hdl]
      rfl
  · cases r with
    | none =>
      rcases hfit with ⟨_, h⟩ | ⟨h, _⟩
      · simp [restCells]; omega
      · simp at h
    | some x =>
      simp [restCells, cellsOf_length]; omega

theorem getElem!_reverse_lt {α : Type} [Inhabited α] {l : List α} {j : Nat} (hj : j < l.length) :
    l.reverse[j]! = l[l.length - 1 - j]! := by
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos l _ (by omega), List.getElem_reverse]

theorem slot_field0 (sl : Slot) (h : 0 < 4) : sl.field ⟨0, h⟩ = sl.a := rfl
theorem slot_field1 (sl : Slot) (h : 1 < 4) : sl.field ⟨1, h⟩ = sl.b := rfl

theorem closureMap_rest {φ : LocMap} {L n p t t2 : Nat} :
    closureMap φ L n p t t2 true (L + n + 2 * p) = some (.field (t + p) 0) := by
  simp [closureMap]

theorem closureMap_fixed {φ : LocMap} {L n p t t2 : Nat} {b : Bool} {j : Nat} (hj : j < n) :
    closureMap φ L n p t t2 b (L + j) = some (.field (t2 + (n - 1 - j)) 0) := by
  simp [closureMap, hj]

/-- The end of the application of a closure, after the machine's allocations of the rest list,
the rest cell, and the cells of the fixed variables: the body runs in the new environment, whose
locations `closureMap` places. -/
theorem closure_finish {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m M2 : Machine} {c : Config} {s : State} {fs : List Var} {r : Option Var} {body : List Expr}
    {last : Expr} {ρ : Env} {args : List Val} {k : List Frame} {is : List Nat}
    {cenv bw : UInt64} {t L p t2 : Nat} (ht : m.top.toNat = t) (hL : s.store.length = L)
    (hp : args.length - fs.length = p) (ht2 : t2 = t + p + (if r.isSome then 1 else 0))
    (hT : T.Stable) (he : EvalOk φ T m s)
    (hf2 : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is
      args.reverse)
    (hfit : ArityFits fs r args.length) (hx : Ext m M2)
    (htop2 : M2.top.toNat = t2 + fs.length) (hk2 : M2.k = m.k)
    (hpairs : FreshK PAIRM M2.heap t NILV p (fun j => (m.heap[is[j]!]!).a))
    (hcell : r.isSome = true →
      M2.heap[t + p]! = ⟨mkKind K_CELL 0 0, freshHead t NILV p, cenv, 0, 0⟩)
    (hcells : FreshK (mkKind K_CELL 0 0) M2.heap t2 (if r.isSome then ref (t + p) else cenv)
      fs.length (fun j => (m.heap[is[p + j]!]!).a))
    (henv0 : EnvRep φ m.heap m.top.toNat cenv ρ)
    (hbody : RunChain φ m.heap m.top.toNat (fs ++ r.toList ++ ρ.map Prod.fst) bw (body ++ [last]))
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hcost : M2.top.toNat + 1 ≤ m.top.toNat + stepCost pc c) :
    StepEnd pc T φ m
      (enterBody M2 bw (freshHead t2 (if r.isSome then ref (t + p) else cenv) fs.length)) c
      (Demos.Scheme.Semantics.enterBody body last (bindEnv L fs r args ρ) k
        { s with store := s.store ++ bindCells L fs r args }) := by
  have hm := he.inv
  have hle : fs.length ≤ args.length := by rcases hfit with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hlenis : is.length = args.length := by rw [hf2.length_eq, List.length_reverse]
  obtain ⟨hmap, hg0⟩ := closureMap_ok (h := m.heap) (L := L) (n := fs.length) (p := p) (t := t)
    (t2 := t2) (hasRest := r.isSome) (by rw [← ht]; exact he.map)
    (fun l hl => he.store.none_of_ge (by omega)) ht2
  have hg : Grows φ (closureMap φ L fs.length p t t2 r.isSome) m.heap m.top.toNat := by
    rw [ht]; exact hg0
  obtain ⟨hcf, hcr, hcl, hclen⟩ := bindCells_get (L := L) hfit
  have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
      T (closureMap φ L fs.length p t t2 r.isSome) M2.heap M2.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep _) hg hx.top hr
  have hval : ∀ {w : UInt64} {v : Val}, ValRep φ m.heap m.top.toNat T w v →
      ValRep (closureMap φ L fs.length p t t2 r.isSome) M2.heap M2.top.toNat T w v :=
    fun hv => hv.keep hT' (hx.keep _) hg hx.top
  have hargv : ∀ j < args.length, ValRep (closureMap φ L fs.length p t t2 r.isSome) M2.heap
      M2.top.toNat T (m.heap[is[j]!]!).a args[args.length - 1 - j]! := fun j hj => by
    have := Forall₂.get hf2 j (by omega)
    rw [getElem!_reverse_lt (by omega)] at this
    exact hval this
  have hφpair : r.isSome = true → ∀ q < p,
      closureMap φ L fs.length p t t2 r.isSome (L + fs.length + 2 * q) = some (.field (t + q) 0) ∧
      closureMap φ L fs.length p t t2 r.isSome (L + fs.length + 2 * q + 1) =
        some (.field (t + q) 1) := by
    intro hr q hq
    constructor
    · show (if _ then _ else _) = _
      rw [if_neg (show ¬ (L ≤ L + fs.length + 2 * q ∧ L + fs.length + 2 * q < L + fs.length) by
        omega), if_pos (show r.isSome = true ∧ L + fs.length ≤ L + fs.length + 2 * q ∧
          L + fs.length + 2 * q < L + fs.length + 2 * p from ⟨hr, by omega, by omega⟩)]
      simp only [Option.some.injEq, Place.field.injEq, Fin.ext_iff]; omega
    · show (if _ then _ else _) = _
      rw [if_neg (show ¬ (L ≤ L + fs.length + 2 * q + 1 ∧
          L + fs.length + 2 * q + 1 < L + fs.length) by omega),
        if_pos (show r.isSome = true ∧ L + fs.length ≤ L + fs.length + 2 * q + 1 ∧
          L + fs.length + 2 * q + 1 < L + fs.length + 2 * p from ⟨hr, by omega, by omega⟩)]
      simp only [Option.some.injEq, Place.field.injEq, Fin.ext_iff]; omega
  have hrest : r.isSome = true → ∀ q ≤ p, ValRep (closureMap φ L fs.length p t t2 r.isSome)
      M2.heap M2.top.toNat T (freshHead t NILV q) (pairVal (L + fs.length) .nil q) :=
    fun hr => ValRep.restList hpairs (by have := hm.top_pos; omega)
      (by have := hx.top; omega) (by have := hx.inv.top_le; have := hx.inv.cap_le; omega)
      (hφpair hr)
  have hread : ∀ l, L ≤ l → l - L < (bindCells L fs r args).length →
      ({ s with store := s.store ++ bindCells L fs r args } : State).read l =
        (bindCells L fs r args)[l - L]! := fun l h1 h2 => by
    show (s.store ++ bindCells L fs r args).getD l .undefined = _
    have := getD_append_right (l := s.store) h2
    rwa [hL, show L + (l - L) = l by omega] at this
  have hlen' : ({ s with store := s.store ++ bindCells L fs r args } : State).store.length =
      L + (bindCells L fs r args).length := by simp [hL]
  have hnew : ∀ (l : Nat) q, closureMap φ L fs.length p t t2 r.isSome l = some q → φ l = none →
      l < ({ s with store := s.store ++ bindCells L fs r args } : State).store.length ∧
      PlaceVal (closureMap φ L fs.length p t t2 r.isSome) M2.heap M2.top.toNat T q
        (({ s with store := s.store ++ bindCells L fs r args } : State).read l) ∧
      ∀ i, q.slot = some i → m.top.toNat ≤ i := by
    intro (l : Nat) q e e'
    unfold closureMap at e
    split_ifs at e with h1 h2 h3
    · cases e
      refine ⟨by rw [hlen', hclen]; omega, ?_, fun i hi => by
        simp only [Place.slot, Option.some.injEq] at hi; omega⟩
      have hj : fs.length - 1 - (l - L) < fs.length := by omega
      show ValRep _ _ _ T (M2.heap[t2 + (fs.length - 1 - (l - L))]!).a _
      rw [hcells _ hj, hread l (by omega) (by rw [hclen]; omega), hcf _ (by omega)]
      have := hargv (p + (fs.length - 1 - (l - L))) (by omega)
      rw [show args.length - 1 - (p + (fs.length - 1 - (l - L))) = l - L by omega] at this
      exact this
    · cases e
      have hr := h2.1
      refine ⟨by rw [hlen', hclen, hr]; simp; omega, ?_, fun i hi => by
        simp only [Place.slot, Option.some.injEq] at hi; omega⟩
      have hq : (l - (L + fs.length)) / 2 < p := by omega
      have hrd := hread l (by omega) (by rw [hclen, hr]; simp; omega)
      rcases Nat.mod_two_eq_zero_or_one (l - (L + fs.length)) with hf0 | hf1
      · have hfe : (⟨(l - (L + fs.length)) % 2, by omega⟩ : Fin 4) = ⟨0, by omega⟩ := Fin.ext hf0
        rw [hfe]
        show ValRep _ _ _ T (M2.heap[t + (l - (L + fs.length)) / 2]!).a _
        rw [hpairs _ hq, hrd, show l - L = fs.length + 2 * ((l - (L + fs.length)) / 2) by omega,
          (hcr hr _ (by omega)).1]
        exact hargv ((l - (L + fs.length)) / 2) (by omega)
      · have hfe : (⟨(l - (L + fs.length)) % 2, by omega⟩ : Fin 4) = ⟨1, by omega⟩ := Fin.ext hf1
        rw [hfe]
        show ValRep _ _ _ T (M2.heap[t + (l - (L + fs.length)) / 2]!).b _
        rw [hpairs _ hq, hrd,
          show l - L = fs.length + 2 * ((l - (L + fs.length)) / 2) + 1 by omega,
          (hcr hr _ (by omega)).2]
        show ValRep _ _ _ T (freshHead t NILV ((l - (L + fs.length)) / 2)) _
        exact hrest hr _ (by omega)
    · cases e
      have hr := h3.1
      refine ⟨by rw [hlen', hclen, hr]; simp; omega, ?_, fun i hi => by
        simp only [Place.slot, Option.some.injEq] at hi; omega⟩
      show ValRep _ _ _ T (M2.heap[t + p]!).a _
      rw [hcell hr, hread l (by omega) (by rw [hclen, hr]; simp; omega),
        show l - L = fs.length + 2 * (args.length - fs.length) by omega, hcl hr, hp]
      exact hrest hr p le_rfl
    · rw [e] at e'; cases e'
  have he' : EvalOk (closureMap φ L fs.length p t t2 r.isSome) T M2
      { s with store := s.store ++ bindCells L fs r args } :=
    he.grow hT hx hg (by rw [htop2]; exact hmap) (List.prefix_append _ _) rfl hnew
      fun (l : Nat) hl hn => by
        unfold closureMap
        rw [ite_eq_right (show ¬ (L ≤ l ∧ l < L + fs.length) by omega),
          ite_eq_right
            (show ¬ (r.isSome = true ∧ L + fs.length ≤ l ∧ l < L + fs.length + 2 * p) by omega),
          ite_eq_right (show ¬ (r.isSome = true ∧ l = L + fs.length + 2 * p) by omega)]
        exact hn
  have hsub := hg.1
  have hkeep := hx.keep (closureMap φ L fs.length p t t2 r.isSome)
  have h24 : t2 + fs.length ≤ 2 ^ 24 := by
    have := hx.inv.top_le; have := hx.inv.cap_le; omega
  have htl : EnvRep (closureMap φ L fs.length p t t2 r.isSome) M2.heap M2.top.toNat
      (if r.isSome then ref (t + p) else cenv)
      (bindEnv (L + fs.length) [] r (args.drop fs.length) ρ) := by
    have henv1 := henv0.keep hkeep hsub hx.top
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, bindEnv] at henv1 ⊢
      exact henv1
    | some x =>
      simp only [Option.isSome_some, ite_true, bindEnv, List.length_drop] at henv1 hcell ht2 ⊢
      have hc := hcell trivial
      refine .cons ⟨rfl, by have := hm.top_pos; omega, by omega, by omega⟩ (by rw [hc]) ?_
        (by rw [hc]; exact henv1)
      rw [hp]; exact closureMap_rest
  have hscope : (bindEnv L fs r args ρ).map Prod.fst = fs ++ r.toList ++ ρ.map Prod.fst := by
    rw [bindEnv_eq L fs r args ρ hle, List.map_append,
      List.map_fst_zip (by simp)]
    cases r <;> simp [bindEnv]
  rw [← hscope] at hbody
  refine enterBody_ext hT hx hg he' (hbody.keep hkeep hsub hx.top) ?_
    (by rw [hk2]; exact hk.keep hT' hkeep hg hx.top) hcost
  rw [bindEnv_eq L fs r args ρ hle]
  exact EnvRep.fresh htl (by have := hm.top_pos; omega) fs L hcells (by omega) h24
    fun j hj => closureMap_fixed hj

/-- The machine's application of a closure after its arity check, with its walks written as
counted walks. -/
def closureRun (m : Machine) (cenv n : UInt64) (rest : Bool) (body : UInt64) : Machine :=
  let st := LeanExe.loop (if rest then m.nargs - n else 0) (m, m.args, NILV)
    fun _ s => loopStep PAIRM s
  let M := if rest then allocSlot st.1 (mkKind K_CELL 0 0) st.2.2 cenv 0 0
    else { st.1 with val := cenv }
  let st2 := LeanExe.loop n (M, if rest then st.2.1 else st.1.args, M.val)
    fun _ s => loopStep (mkKind K_CELL 0 0) s
  enterBody st2.1 body st2.2.2

theorem applyClosure_eq (m : Machine) (f : UInt64) :
    applyClosure m f =
      if (!(fb m.heap (fa m.heap f) == 1) && m.nargs != fa m.heap (fa m.heap f)) ||
          ((fb m.heap (fa m.heap f) == 1) && decide (m.nargs < fa m.heap (fa m.heap f)))
      then runError m M_ARITY 0
      else closureRun m (fb m.heap f) (fa m.heap (fa m.heap f)) (fb m.heap (fa m.heap f) == 1)
        (fc m.heap (fa m.heap f)) := rfl

/-- A body entered on a machine that ran out of space changes neither the arena nor the status. -/
theorem enterBody_failed {M : Machine} (hf : M.free = NONE) (hs : M.status ≠ 0)
    (hc : ¬ M.top < M.cap)
    (body env : UInt64) :
    (enterBody M body env).heap = M.heap ∧ (enterBody M body env).status = M.status ∧
      EvalRegs M (enterBody M body env) := by
  unfold enterBody
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [pushFrameN_full_eq hf hc hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Chain.dropWord {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) (p : Nat) (hp : p ≤ is.length) :
    Chain h t (chainWord is p) (is.drop p) := by
  by_cases hlt : p < is.length
  · have := hc.drop p hlt
    unfold chainWord; rw [if_pos hlt, getElem!_pos is p hlt]; exact this
  · have e : p = is.length := by omega
    subst e
    unfold chainWord; rw [if_neg (by omega), List.drop_length]; exact .nil

theorem FreshK.agree {kd : UInt64} {h h' : Array Slot} {t : Nat} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshK kd h t acc n w) (hag : ∀ x < t + n, h'[x]! = h[x]!) :
    FreshK kd h' t acc n w :=
  fun j hj => by rw [hag _ (by omega)]; exact hf j hj

/-- A counted walk on a machine that ran out of space leaves the machine as it was. -/
theorem loop_failed {M : Machine} (hf : M.free = NONE) (hs : M.status ≠ 0) (hc : ¬ M.top < M.cap)
    (kd K l a : UInt64) : (LeanExe.loop K (M, l, a) fun _ s => loopStep kd s).1 = M := by
  have := LeanExe.Dialect.loop_induction (n := K) (init := (M, l, a))
    (f := fun _ s => loopStep kd s) (fun _ st => st.1 = M) rfl (fun j st _ h => by
      show (allocSlot st.1 kd _ _ 0 0) = M
      rw [h, allocSlot_full hf hc, fail_of_status hs])
  exact this

theorem loop_zero {α : Type} (init : α) (f : UInt64 → α → α) : LeanExe.loop 0 init f = init := by
  unfold LeanExe.loop; rw [show (0 : UInt64).toNat = 0 from rfl, Nat.fold_zero]

set_option maxHeartbeats 1000000 in
/-- The application of a closure (§4.1.4): the arguments bound to fresh locations, the surplus in a
fresh rest list, and the body in the new environment, or the error of arity. -/
theorem apply_closure (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {fs : List Var} {r : Option Var} {body : List Expr} {last : Expr} {ρ : Env}
    {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.apply (.proc tag (.closure fs r body last ρ)) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.closure fs r body last ρ)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.closure fs r body last ρ)) args k s)) := by
  obtain ⟨hmode, hf, hargs, hn, hlen, hk, he⟩ := hc
  obtain ⟨i, ho, hkind, htag, ⟨lo, hi, hlohi, hhi, hlam⟩, henv⟩ := hf.closure_inv
  obtain ⟨q, hat, hqa, hfl, hqb, hch⟩ := hlam.lam_inv
  have hm := he.inv
  have hi61 := ho.lt
  have hq61 : q < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode]
  have hprim : isPrim m.val = false := by unfold isPrim; rw [ho.1, tag_ref hi61]; rfl
  have hk1 : isKind m.heap m.val K_CLOSURE = true := by unfold isKind; rw [hf.kindAt]; rfl
  have hstep : applyStep names m = applyClosure m m.val := by
    unfold applyStep; simp only [hprim, hk1, Bool.false_eq_true, ite_false, ite_true]
  have hfa : fa m.heap m.val = ref q := by rw [ho.1, fa_ref _ hi61, hat.1]
  have hfb : fb m.heap m.val = (m.heap[i]!).b := by rw [ho.1, fb_ref _ hi61]
  have hn' : fa m.heap (ref q) = UInt64.ofNat fs.length := by rw [fa_ref _ hq61, hqa]
  have hr' : fb m.heap (ref q) = (if r.isSome then 1 else 0) := by rw [fb_ref _ hq61, hqb]
  have hb' : fc m.heap (ref q) = (m.heap[q]!).c := fc_ref _ hq61
  rw [hstep, applyClosure_eq, hfa, hfb, hn', hr', hb', hn]
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply (.proc tag (.closure fs r body last ρ)) args k s) =
      match Demos.Scheme.Semantics.bindArgs fs r args ρ s with
      | some (ρ', s') => Demos.Scheme.Semantics.enterBody body last ρ' k s'
      | none => .fault (.error .arity) := rfl
  rw [href]
  by_cases hfit : ArityFits fs r args.length
  swap
  · rw [if_pos ((arity_test hlen hfl).mpr hfit), bindArgs_none fs r args ρ s hfit]
    exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
  rw [if_neg (fun h => ((arity_test hlen hfl).mp h) hfit), bindArgs_closed fs r args ρ s hfit]
  dsimp only
  obtain ⟨is, hc, hf2⟩ := hargs.chain
  have hlenis : is.length = args.length := by rw [hf2.length_eq, List.length_reverse]
  have hle : fs.length ≤ args.length := by rcases hfit with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hcost : stepCost pc (.apply (.proc tag (.closure fs r body last ρ)) args k s) =
      8 * (args.length + 1) := rfl
  have hbody : RunChain φ m.heap m.top.toNat (fs ++ r.toList ++ ρ.map Prod.fst) (m.heap[q]!).c
      (body ++ [last]) := ⟨lo, hi, hlohi, hhi, hch⟩
  have hnf24 : fs.length ≤ is.length := by omega
  have hcap := hm.cap_le
  cases r with
  | none =>
    have hpz : args.length - fs.length = 0 := by
      rcases hfit with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · cases h
    unfold closureRun
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, loop_zero,
      show ((0 : UInt64) == 1) = false from rfl]
    have hx0 : Ext m { m with val := (m.heap[i]!).b } :=
      (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
    have hw := loopWalk_spec (mkKind K_CELL 0 0) (by decide) hx0.inv hx0.live (l := m.args)
      (acc := (m.heap[i]!).b) hc (K := UInt64.ofNat fs.length)
      (by rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega)
    have hK : (UInt64.ofNat fs.length).toNat = fs.length :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    rw [hK] at hw
    generalize LeanExe.loop (UInt64.ofNat fs.length) ({ m with val := (m.heap[i]!).b }, m.args,
      (m.heap[i]!).b) (fun _ s => loopStep (mkKind K_CELL 0 0) s) = st2 at hw ⊢
    rcases hw with ⟨_, hx2, hs2, ht2, hfr2, _, hh2⟩ | ⟨hcp, hst, hag, hle, heq⟩
    · have hh2' : st2.2.2 = freshHead m.top.toNat
          (if (none : Option Var).isSome = true then ref (m.top.toNat + 0) else (m.heap[i]!).b)
          fs.length := hh2
      rw [hh2']
      have hk2 : st2.1.k = m.k := by have := congrArg Machine.k (show st2.1 = _ from hs2); exact this
      exact closure_finish (t := m.top.toNat) (L := s.store.length) (p := 0) (t2 := m.top.toNat)
        rfl rfl hpz (by simp) hT he hf2 hfit (hx0.trans hx2) (by rw [ht2]) hk2
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun h => absurd h (by decide))
        (fun j hj => by simpa only [Nat.zero_add, Option.isSome_none, Bool.false_eq_true,
          ite_false] using hfr2 j hj)
        henv hbody hk (by rw [ht2, hcost]; show m.top.toNat + fs.length + 1 ≤ _; omega)
    · have hst' : st2.1.status ≠ 0 := by rw [hst]; decide
      have hle' : m.cap.toNat ≤ st2.1.top.toNat := hle
      have hcp' : m.cap.toNat < m.top.toNat + fs.length := hcp
      obtain ⟨hh, hs', hr⟩ := enterBody_failed (by rw [heq]; exact hx0.inv.free) hst'
        (fun h => absurd (show st2.1.top.toNat < st2.1.cap.toNat from h) (by
          rw [show st2.1.cap = m.cap by rw [heq]; rfl]; omega)) (m.heap[q]!).c st2.2.2
      exact stepEnd_space (fun x hx => by rw [hh]; exact hag x hx) (by rw [hs', hst])
        (by
          have h1 : EvalRegs m st2.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨hr.1.trans h1.1, hr.2.1.trans h1.2.1, hr.2.2.1.trans h1.2.2.1,
            hr.2.2.2.trans h1.2.2.2⟩)
        (by rw [hcost]; show m.cap.toNat < _; omega)
  | some x =>
    obtain ⟨p, hp⟩ : ∃ p, args.length - fs.length = p := ⟨_, rfl⟩
    have hK1 : (UInt64.ofNat args.length - UInt64.ofNat fs.length).toNat = p := by
      rw [UInt64.toNat_sub_of_le _ _ (by
          show (UInt64.ofNat fs.length).toNat ≤ (UInt64.ofNat args.length).toNat
          rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
            UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      exact hp
    have hK2 : (UInt64.ofNat fs.length).toNat = fs.length :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    unfold closureRun
    simp only [Option.isSome_some, ite_true, show ((1 : UInt64) == 1) = true from rfl, hn]
    have hw1 := loopWalk_spec PAIRM (by decide) hm he.live (l := m.args) (acc := NILV) hc
      (K := UInt64.ofNat args.length - UInt64.ofNat fs.length) (by rw [hK1]; omega)
    rw [hK1] at hw1
    generalize LeanExe.loop (UInt64.ofNat args.length - UInt64.ofNat fs.length)
      (m, m.args, NILV) (fun _ s => loopStep PAIRM s) = st1 at hw1 ⊢
    have hCk : Plain (kindByte (mkKind K_CELL 0 0)) := by decide
    rcases hw1 with ⟨_, hx1, hs1, ht1, hfr1, hw1, hh1⟩ | ⟨hcp, hst, hag, hle, heq⟩
    · by_cases hc1 : st1.1.top < st1.1.cap
      · have hxa := Ext.alloc hx1.inv hx1.live hc1 hCk st1.2.2 (m.heap[i]!).b 0 0
        have hta := allocSlot_top hx1.inv hc1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0
        have hsa := allocSlot_get hx1.inv hc1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0
          st1.1.top.toNat
        rw [if_pos rfl] at hsa
        have hva := allocSlot_val hx1.inv hc1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0
        have hka : (allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0).k = st1.1.k := by
          rw [allocSlot_ok hx1.inv.free hc1]
        generalize allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0 = M
          at hxa hta hsa hva hka ⊢
        have hxM := hx1.trans hxa
        have hcM : Chain M.heap M.top.toNat (chainWord is p) (is.drop p) :=
          (hc.dropWord p (by omega)).agree hxM.agree hxM.top
        have hw2 := loopWalk_spec (mkKind K_CELL 0 0) hCk hxM.inv hxM.live
          (acc := M.val) hcM (K := UInt64.ofNat fs.length) (by rw [hK2]; simp; omega)
        rw [hK2] at hw2
        rw [hw1]
        generalize LeanExe.loop (UInt64.ofNat fs.length) (M, chainWord is p, M.val)
          (fun _ s => loopStep (mkKind K_CELL 0 0) s) = st2 at hw2 ⊢
        have hMt : M.top.toNat = m.top.toNat + p + 1 := by rw [hta, ht1]
        rcases hw2 with ⟨_, hx2, hs2, ht2, hfr2, _, hh2⟩ | ⟨hcp, hst, hag, hle, heq⟩
        · have hh2' : st2.2.2 = freshHead (m.top.toNat + p + (if (some x).isSome then 1 else 0))
              (if (some x).isSome = true then ref (m.top.toNat + p) else (m.heap[i]!).b)
              fs.length := by
            rw [hh2, hMt, hva, ht1]; rfl
          rw [hh2']
          have hk2 : st2.1.k = m.k := by
            have e2 := congrArg Machine.k (show st2.1 = _ from hs2)
            have e1 := congrArg Machine.k (show st1.1 = _ from hs1)
            exact e2.trans (hka.trans e1)
          refine closure_finish (t := m.top.toNat) (L := s.store.length) (p := p)
            (t2 := m.top.toNat + p + (if (some x).isSome then 1 else 0))
            rfl rfl hp rfl hT he hf2 hfit (hxM.trans hx2)
            (by rw [ht2, hMt]; simp) hk2 ?_ ?_ ?_ henv hbody hk
            (by rw [ht2, hMt, hcost]; omega)
          · refine FreshK.agree hfr1 fun y hy => ?_
            rw [hx2.agree y (by omega), hxa.agree y (by omega)]
          · intro _
            rw [hx2.agree _ (by omega), ← ht1, hsa, hh1]
          · intro j hj
            have h := hfr2 j hj
            obtain ⟨ho', _, _⟩ := hc.get.2 (p + j) (by omega)
            dsimp only at h
            rw [hMt, hva, ht1, getElem!_drop (l := is) (n := p) (i := j) (by omega),
              hxM.agree _ ho'.2.2.1] at h
            simpa using h
        · have hst' : st2.1.status ≠ 0 := by rw [hst]; decide
          have hcM' : M.cap = m.cap := hxM.regs.2.2.1
          have hle' : M.cap.toNat ≤ st2.1.top.toNat := hle
          obtain ⟨hh, hs', hr⟩ := enterBody_failed (by rw [heq]; exact hxM.inv.free) hst'
            (fun h => absurd (show st2.1.top.toNat < st2.1.cap.toNat from h) (by
              rw [show st2.1.cap = M.cap by rw [heq]; rfl]; omega)) (m.heap[q]!).c st2.2.2
          have h1 : EvalRegs M st2.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
          exact stepEnd_space (fun y hy => by rw [hh, hag y (by omega), hxM.agree y hy])
            (by rw [hs', hst])
            ⟨hr.1.trans (h1.1.trans hxM.regs.1), hr.2.1.trans (h1.2.1.trans hxM.regs.2.1),
              hr.2.2.1.trans (h1.2.2.1.trans hxM.regs.2.2.1),
              hr.2.2.2.trans (h1.2.2.2.trans hxM.regs.2.2.2)⟩
            (by rw [hcost, ← hcM']; rw [hMt] at hcp; omega)
      · have hfl : allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0 =
            { st1.1 with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hx1.inv.free hc1, fail_of_zero hx1.live]
        let Mf : Machine := { st1.1 with status := S_SPACE, detail := 0, mode := DONE }
        have hMf : Mf.status ≠ 0 := by show S_SPACE ≠ 0; decide
        have hMc : ¬ Mf.top < Mf.cap := hc1
        rw [hfl, loop_failed (M := Mf) hx1.inv.free hMf hMc]
        obtain ⟨hh, hs', hr⟩ := enterBody_failed (M := Mf) hx1.inv.free hMf hMc (m.heap[q]!).c _
        have hc1' : ¬ st1.1.top.toNat < st1.1.cap.toNat := hc1
        exact stepEnd_space (fun y hy => by rw [hh]; exact hx1.agree y hy) (by rw [hs'])
          ⟨hr.1.trans hx1.regs.1, hr.2.1.trans hx1.regs.2.1, hr.2.2.1.trans hx1.regs.2.2.1,
            hr.2.2.2.trans hx1.regs.2.2.2⟩
          (by rw [hcost, ← hx1.regs.2.2.1]; omega)
    · have hst' : st1.1.status ≠ 0 := by rw [hst]; decide
      have hle' : m.cap.toNat ≤ st1.1.top.toNat := hle
      have hc1 : ¬ st1.1.top < st1.1.cap := fun h => by
        have : st1.1.cap = m.cap := by rw [heq]; rfl
        have h' : st1.1.top.toNat < st1.1.cap.toNat := h
        rw [this] at h'; omega
      have hf1 : st1.1.free = NONE := by rw [heq]; exact hm.free
      rw [allocSlot_full hf1 hc1, fail_of_status hst', loop_failed hf1 hst' hc1]
      obtain ⟨hh, hs', hr⟩ := enterBody_failed hf1 hst' hc1 (m.heap[q]!).c _
      have h1 : EvalRegs m st1.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      exact stepEnd_space (fun y hy => by rw [hh]; exact hag y hy) (by rw [hs', hst])
        ⟨hr.1.trans h1.1, hr.2.1.trans h1.2.1, hr.2.2.1.trans h1.2.2.1, hr.2.2.2.trans h1.2.2.2⟩
        (by rw [hcost]; omega)

end Demos.Scheme.Refinement
