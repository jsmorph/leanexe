module

public import Demos.Scheme.Refinement.EvalBind

@[expose] public section

/-! The application of a closure (§4.1.4): the fixed variables bound to fresh cells that hold the
arguments, the rest variable to a fresh cell that holds a fresh list of the surplus arguments, and
the body evaluated in the new environment; a number of arguments that the formals do not accept is
an error.

The machine allocates the rest list first, then the rest cell, then the cells of the fixed
variables from the last, while the reference allocates the locations of the fixed variables first;
the map of the new locations (`closureMap`) therefore places them out of the machine's order, on
the slots of the step's allocations, and `MapOk.extend` states the invariant of the map for any
such block of new field places. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- A map that extends `φ` by field places on slots that were not in use and are in use after the
step, injectively. -/
theorem MapOk.extend {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} (hφ : MapOk φ h t)
    (hsub : φ.Sub φ')
    (hnew : ∀ l p, φ' l = some p → φ l = none → ∃ i f, p = .field i f ∧ ¬ Used h t i ∧
      Used h' t' i)
    (hinj : ∀ l l' p, φ' l = some p → φ' l' = some p → φ l = none → φ l' = none → l = l')
    (hk : Keep ψ h t h') (ht : t ≤ t') : MapOk φ' h' t' :=
  hφ.grow hk ht hsub (fun l p e e' => by
    obtain ⟨i, f, rfl, h1, h2⟩ := hnew l p e e'
    exact ⟨i, rfl, h1, h2, fun k h => by cases h⟩) hinj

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


theorem FreshK.init {kd : UInt64} {h : Array Slot} {m : Machine} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshK kd h m acc (n + 1) w) : FreshK kd h m acc n w :=
  fun j hj => hf j (by omega)

theorem FreshK.agree {kd : UInt64} {h h' : Array Slot} {m : Machine} {acc : UInt64} {n : Nat}
    {w : Nat → UInt64} (hf : FreshK kd h m acc n w)
    (hag : ∀ q < n, h'[Fresh m q]! = h[Fresh m q]!) : FreshK kd h' m acc n w :=
  fun j hj => by rw [hag j hj]; exact hf j hj

/-- Fresh cells at the slots of the first allocations from `m`, the last allocated first, are the
environment of the fixed variables before the environment at `acc`. -/
theorem EnvRep.fresh {φ : LocMap} {h : Array Slot} {t' : Nat} {m : Machine} {acc : UInt64}
    {w : Nat → UInt64} {ρt : Env} (htl : EnvRep φ h t' acc ρt) (hm : Inv m) :
    ∀ (fs : List Var) (L : Nat), FreshK (mkKind K_CELL 0 0) h m acc fs.length w →
      fs.length ≤ room m → (∀ j < fs.length, Fresh m j < t') →
      (∀ j < fs.length, φ (L + j) = some (.field (Fresh m (fs.length - 1 - j)) 0)) →
      EnvRep φ h t' (freshHead m acc fs.length) (fs.zip (List.range' L fs.length) ++ ρt)
  | [], _, _, _, _, _ => htl
  | x :: xs, L, hf, hn, ht, hφ => by
    simp only [List.length_cons] at hf hn ht hφ
    rw [List.length_cons, freshHead_succ, List.range'_succ, List.zip_cons_cons, List.cons_append]
    have hslot := hf xs.length (by omega)
    refine .cons ⟨rfl, fresh_pos hm _, ht _ (by omega), fresh_lt24 hm (by omega)⟩
      (by rw [hslot]) ?_ ?_
    · have := hφ 0 (by omega); simpa using this
    · rw [hslot, freshHead_eq]
      exact EnvRep.fresh htl hm xs (L + 1) hf.init (by omega) (fun j hj => ht j (by omega))
        fun j hj => by
          have := hφ (j + 1) (by omega)
          rw [show L + (j + 1) = L + 1 + j by omega,
            show xs.length + 1 - 1 - (j + 1) = xs.length - 1 - j by omega] at this
          exact this

/-- Fresh pairs at the slots of the first allocations from `m`, ending in `()`, whose fields are the
places of the locations from `B`, are the reference's fresh list of `listTail`. -/
theorem ValRep.restList {φ : LocMap} {h : Array Slot} {t' : Nat} {T : TopRel} {m : Machine}
    {B p : Nat} {w : Nat → UInt64} (hf : FreshK PAIRM h m NILV p w) (hm : Inv m)
    (hn : p ≤ room m) (ht : ∀ q < p, Fresh m q < t')
    (hφ : ∀ q < p, φ (B + 2 * q) = some (.field (Fresh m q) 0) ∧
      φ (B + 2 * q + 1) = some (.field (Fresh m q) 1)) :
    ∀ q ≤ p, ValRep φ h t' T (freshHead m NILV q) (pairVal B .nil q)
  | 0, _ => .nil
  | q + 1, hq => by
    rw [freshHead_succ]
    have hslot := hf q (by omega)
    unfold pairVal
    rw [if_neg (by omega), Nat.add_sub_cancel]
    exact .pair (m := true) ⟨rfl, fresh_pos hm q, ht q (by omega), fresh_lt24 hm (by omega)⟩
      (by rw [hslot]; rfl) (hφ q (by omega)).1 (hφ q (by omega)).2

/-- The places of a call's new locations, on the slots of the step's allocations from `m`: the
rest list's pairs first, then the rest variable's cell, then from the `d`-th allocation the cells
of the fixed variables, the last variable's first. -/
def closureMap (φ : LocMap) (m : Machine) (L n p d : Nat) (hasRest : Bool) : LocMap :=
  fun (l : Nat) =>
    if L ≤ l ∧ l < L + n then some (.field (Fresh m (n - 1 - (l - L) + d)) 0)
    else if hasRest ∧ L + n ≤ l ∧ l < L + n + 2 * p then
      some (.field (Fresh m ((l - (L + n)) / 2)) (if (l - (L + n)) % 2 = 0 then 0 else 1))
    else if hasRest ∧ l = L + n + 2 * p then some (.field (Fresh m p) 0)
    else φ l

theorem closureMap_cases (φ : LocMap) (m : Machine) (L n p d : Nat) (b : Bool) (l : Nat) :
    ((l < L ∨ (L + n ≤ l ∧ (b = true → L + n + 2 * p + 1 ≤ l))) ∧
      closureMap φ m L n p d b l = φ l) ∨
    (∃ j, j < n ∧ l = L + j ∧
      closureMap φ m L n p d b l = some (.field (Fresh m (n - 1 - j + d)) 0)) ∨
    (b = true ∧ ∃ q, q < p ∧
      ((l = L + n + 2 * q ∧ closureMap φ m L n p d b l = some (.field (Fresh m q) 0)) ∨
       (l = L + n + 2 * q + 1 ∧ closureMap φ m L n p d b l = some (.field (Fresh m q) 1)))) ∨
    (b = true ∧ l = L + n + 2 * p ∧ closureMap φ m L n p d b l = some (.field (Fresh m p) 0)) := by
  by_cases h1 : L ≤ l ∧ l < L + n
  · right; left
    refine ⟨l - L, by omega, by omega, ?_⟩
    unfold closureMap; rw [if_pos h1]
  · cases b with
    | false =>
      left
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_ge l L with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, fun h' => absurd h' Bool.false_ne_true⟩
      · unfold closureMap
        rw [if_neg h1, if_neg (fun ⟨h, _⟩ => Bool.false_ne_true h),
          if_neg (fun ⟨h, _⟩ => Bool.false_ne_true h)]
    | true =>
      by_cases h2 : L + n ≤ l ∧ l < L + n + 2 * p
      · right; right; left
        refine ⟨rfl, (l - (L + n)) / 2, by omega, ?_⟩
        unfold closureMap
        rw [if_neg h1, if_pos (show true = true ∧ L + n ≤ l ∧ l < L + n + 2 * p from ⟨rfl, h2⟩)]
        by_cases h3 : (l - (L + n)) % 2 = 0
        · left; rw [if_pos h3]; exact ⟨by omega, rfl⟩
        · right; rw [if_neg h3]; exact ⟨by omega, rfl⟩
      · by_cases h3 : l = L + n + 2 * p
        · right; right; right
          refine ⟨rfl, h3, ?_⟩
          unfold closureMap
          rw [if_neg h1, if_neg (fun ⟨_, h⟩ => h2 h),
            if_pos (show true = true ∧ l = L + n + 2 * p from ⟨rfl, h3⟩)]
        · left
          refine ⟨?_, ?_⟩
          · rcases Nat.lt_or_ge l L with h | h
            · exact Or.inl h
            · exact Or.inr ⟨by omega, fun _ => by omega⟩
          · unfold closureMap
            rw [if_neg h1, if_neg (fun ⟨_, h⟩ => h2 h), if_neg (fun ⟨_, h⟩ => h3 h)]

theorem closureMap_old {φ : LocMap} {m : Machine} {L n p d : Nat} {b : Bool} {l : Nat}
    (hl : l < L) : closureMap φ m L n p d b l = φ l := by
  rcases closureMap_cases φ m L n p d b l with ⟨_, h⟩ | ⟨j, _, e, _⟩ | ⟨_, q, _, ⟨e, _⟩ | ⟨e, _⟩⟩ |
    ⟨_, e, _⟩
  · exact h
  all_goals omega

theorem closureMap_fixed {φ : LocMap} {m : Machine} {L n p d : Nat} {b : Bool} {j : Nat}
    (hj : j < n) : closureMap φ m L n p d b (L + j) = some (.field (Fresh m (n - 1 - j + d)) 0) := by
  rcases closureMap_cases φ m L n p d b (L + j) with ⟨h1, _⟩ | ⟨j', _, e, h⟩ |
    ⟨_, q, _, ⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨_, e, _⟩
  · rcases h1 with h | ⟨h, _⟩ <;> omega
  · rw [h, show j' = j by omega]
  all_goals omega

theorem closureMap_pair {φ : LocMap} {m : Machine} {L n p d : Nat} {b : Bool} (hb : b = true)
    {q : Nat} (hq : q < p) :
    closureMap φ m L n p d b (L + n + 2 * q) = some (.field (Fresh m q) 0) ∧
      closureMap φ m L n p d b (L + n + 2 * q + 1) = some (.field (Fresh m q) 1) := by
  constructor
  · rcases closureMap_cases φ m L n p d b (L + n + 2 * q) with ⟨h1, _⟩ | ⟨j, _, e, _⟩ |
      ⟨_, q', _, ⟨e, h⟩ | ⟨e, _⟩⟩ | ⟨_, e, _⟩
    · rcases h1 with h | ⟨_, h⟩ <;> [omega; (have := h hb; omega)]
    · omega
    · rw [h, show q' = q by omega]
    all_goals omega
  · rcases closureMap_cases φ m L n p d b (L + n + 2 * q + 1) with ⟨h1, _⟩ | ⟨j, _, e, _⟩ |
      ⟨_, q', _, ⟨e, _⟩ | ⟨e, h⟩⟩ | ⟨_, e, _⟩
    · rcases h1 with h | ⟨_, h⟩ <;> [omega; (have := h hb; omega)]
    · omega
    · omega
    · rw [h, show q' = q by omega]
    · omega

theorem closureMap_rest {φ : LocMap} {m : Machine} {L n p d : Nat} {b : Bool} (hb : b = true) :
    closureMap φ m L n p d b (L + n + 2 * p) = some (.field (Fresh m p) 0) := by
  rcases closureMap_cases φ m L n p d b (L + n + 2 * p) with ⟨h1, _⟩ | ⟨j, _, e, _⟩ |
    ⟨_, q', _, ⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨_, e, h⟩
  · rcases h1 with h | ⟨_, h⟩ <;> [omega; (have := h hb; omega)]
  · omega
  · omega
  · omega
  · exact h

/-- `closureMap` extends the map by places on the slots of the step's allocations from `m`, in use
after the step, injectively. -/
theorem closureMap_ok {φ : LocMap} {m M : Machine} {L n p d : Nat} {b : Bool} (hm : Inv m)
    (hφ : MapOk φ m.heap m.top.toNat) (hL : ∀ l : Nat, L ≤ l → φ l = none)
    (hd : b = true → p + 1 ≤ d) (hk : Keep φ m.heap m.top.toNat M.heap)
    (ht : m.top.toNat ≤ M.top.toNat)
    (hfix : ∀ j < n, Used M.heap M.top.toNat (Fresh m (j + d)))
    (hrest : b = true → ∀ q ≤ p, Used M.heap M.top.toNat (Fresh m q)) :
    MapOk (closureMap φ m L n p d b) M.heap M.top.toNat ∧
      Grows φ (closureMap φ m L n p d b) m.heap m.top.toNat := by
  have hsub : φ.Sub (closureMap φ m L n p d b) := fun (l : Nat) q e => by
    have hl : l < L := by
      by_contra hc; rw [hL l (by omega)] at e; cases e
    rw [closureMap_old hl]; exact e
  have hnew : ∀ (l : Nat) pl, closureMap φ m L n p d b l = some pl → φ l = none →
      ∃ x f, pl = .field (Fresh m x) f ∧ Used M.heap M.top.toNat (Fresh m x) ∧
        ((∃ j, j < n ∧ l = L + j ∧ x = n - 1 - j + d ∧ f.val = 0) ∨
         (b = true ∧ x < p ∧ ((l = L + n + 2 * x ∧ f.val = 0) ∨ (l = L + n + 2 * x + 1 ∧ f.val = 1))) ∨
         (b = true ∧ x = p ∧ l = L + n + 2 * p ∧ f.val = 0)) := by
    intro l pl e e'
    rcases closureMap_cases φ m L n p d b l with ⟨_, h⟩ | ⟨j, hj, e1, h⟩ |
      ⟨hb, q, hq, ⟨e1, h⟩ | ⟨e1, h⟩⟩ | ⟨hb, e1, h⟩
    · rw [h] at e; rw [e] at e'; cases e'
    · rw [h] at e; cases e
      exact ⟨_, _, rfl, hfix (n - 1 - j) (by omega), Or.inl ⟨j, hj, e1, rfl, rfl⟩⟩
    · rw [h] at e; cases e
      exact ⟨q, 0, rfl, hrest hb q (by omega), Or.inr (Or.inl ⟨hb, hq, Or.inl ⟨e1, rfl⟩⟩)⟩
    · rw [h] at e; cases e
      exact ⟨q, 1, rfl, hrest hb q (by omega), Or.inr (Or.inl ⟨hb, hq, Or.inr ⟨e1, rfl⟩⟩)⟩
    · rw [h] at e; cases e
      exact ⟨p, 0, rfl, hrest hb p le_rfl, Or.inr (Or.inr ⟨hb, rfl, e1, rfl⟩)⟩
  refine ⟨hφ.grow hk ht hsub (fun l pl e e' => ?_) (fun (l l' : Nat) pl e e' h1 h2 => ?_), hsub,
    fun l pl e e' i hi => Or.inl ?_⟩
  · obtain ⟨x, f, rfl, hu, -⟩ := hnew l pl e e'
    exact ⟨_, rfl, fresh_not_used hm x, hu, fun k h => by cases h⟩
  · obtain ⟨x, f, rfl, -, hc⟩ := hnew l _ e h1
    obtain ⟨y, g, hp, -, hc'⟩ := hnew l' _ e' h2
    injection hp with hxy hfg
    have hx := fresh_inj hm hxy
    have hf := congrArg Fin.val hfg
    show @Eq Nat l l'
    rcases hc with ⟨j, hj, e1, e2, e3⟩ | ⟨hb, hx', ⟨e1, e3⟩ | ⟨e1, e3⟩⟩ | ⟨hb, e2, e1, e3⟩ <;>
    rcases hc' with ⟨j', hj', e1', e2', e3'⟩ | ⟨hb', hx'', ⟨e1', e3'⟩ | ⟨e1', e3'⟩⟩ |
      ⟨hb', e2', e1', e3'⟩ <;>
    first
    | omega
    | (have := hd ‹b = true›; omega)
  · obtain ⟨x, f, rfl, -, -⟩ := hnew l pl e e'
    cases hi; exact fresh_not_used hm x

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

theorem CodeRep.lam_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {fs : List Var}
    {r : Option Var} {body : List Expr} {last : Expr}
    (hc : CodeRep h t N K σ w (.lam fs r body last)) :
    ∃ q, CodeAt h N w q C_LAMBDA ∧ (h[q]!).a = UInt64.ofNat fs.length ∧
      fs.length < 2 ^ 24 ∧ (h[q]!).b = (if r.isSome then 1 else 0) ∧
      ChainRep h t N K (fs ++ r.toList ++ σ) (h[q]!).c (body ++ [last]) := by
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

/-- The end of the application of a closure, after the machine's allocations from `m`: the rest
list's pairs and the rest cell, which end in `Mc`, then the cells of the fixed variables, which end
in `M2`.  The body runs in the new environment, whose locations `closureMap` places. -/
theorem closure_finish {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m Mc M2 : Machine} {c : Config} {s : State} {fs : List Var} {r : Option Var}
    {body : List Expr} {last : Expr} {ρ : Env} {args : List Val} {k : List Frame} {is : List Nat}
    {cenv bw : UInt64} {L p d : Nat} (hL : s.store.length = L)
    (hp : args.length - fs.length = p) (hd : d = p + (if r.isSome then 1 else 0))
    (hT : T.Stable) (he : EvalOk φ T m s)
    (hf2 : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is
      args.reverse)
    (hfit : ArityFits fs r args.length) (hxc : Ext m Mc) (hac : Allocs m Mc d)
    (hx2 : Ext Mc M2) (ha2 : Allocs Mc M2 fs.length) (hn2 : fs.length ≤ room Mc)
    (hk2 : M2.k = m.k)
    (hpairs : FreshK PAIRM Mc.heap m NILV p (fun j => (m.heap[is[j]!]!).a))
    (hcell : r.isSome = true →
      Mc.heap[Fresh m p]! = ⟨mkKind K_CELL 0 0, freshHead m NILV p, cenv, 0, 0⟩)
    (hcells : FreshK (mkKind K_CELL 0 0) M2.heap Mc (if r.isSome then ref (Fresh m p) else cenv)
      fs.length (fun j => (m.heap[is[p + j]!]!).a))
    (henv0 : EnvRep φ m.heap m.top.toNat cenv ρ)
    (hbody : RunChain φ m.heap m.top.toNat (fs ++ r.toList ++ ρ.map Prod.fst) bw (body ++ [last]))
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hcost : room m + 1 ≤ room M2 + stepCost pc c) :
    StepEnd pc T φ m
      (enterBody M2 bw (freshHead Mc (if r.isSome then ref (Fresh m p) else cenv) fs.length)) c
      (Demos.Scheme.Semantics.enterBody body last (bindEnv L fs r args ρ) k
        { s with store := s.store ++ bindCells L fs r args }) := by
  have hm := he.inv
  have hle : fs.length ≤ args.length := by rcases hfit with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hlenis : is.length = args.length := by rw [hf2.length_eq, List.length_reverse]
  have hxM : Ext m M2 := hxc.trans hx2
  have hfr : ∀ q, Fresh Mc q = Fresh m (q + d) := hac.fresh
  have hd1 : r.isSome = true → p + 1 ≤ d := fun hr => by rw [hd, hr]; simp
  have hdp : p ≤ d := by rw [hd]; omega
  have hroom : d ≤ room m := by have := hac.spent; omega
  have hpU : ∀ q < p, Used Mc.heap Mc.top.toNat (Fresh m q) := fun q hq =>
    ⟨fresh_pos hm q, hac.lt q (by omega), by
      rw [hpairs q hq]; show kindByte PAIRM ≠ 0; decide⟩
  have hcU : r.isSome = true → Used Mc.heap Mc.top.toNat (Fresh m p) := fun hr =>
    ⟨fresh_pos hm p, hac.lt p (by have := hd1 hr; omega), by
      rw [hcell hr]; show kindByte (mkKind K_CELL 0 0) ≠ 0; decide⟩
  have hcsU : ∀ j < fs.length, Used M2.heap M2.top.toNat (Fresh Mc j) := fun j hj =>
    ⟨fresh_pos hxc.inv j, ha2.lt j hj, by
      rw [hcells j hj]; show kindByte (mkKind K_CELL 0 0) ≠ 0; decide⟩
  have hfix : ∀ j < fs.length, Used M2.heap M2.top.toNat (Fresh m (j + d)) := fun j hj => by
    rw [← hfr]; exact hcsU j hj
  have hrestU : r.isSome = true → ∀ q ≤ p, Used M2.heap M2.top.toNat (Fresh m q) := by
    intro hr q hq
    rcases Nat.lt_or_ge q p with h | h
    · exact hx2.used (hpU q h)
    · rw [show q = p by omega]; exact hx2.used (hcU hr)
  obtain ⟨hmap, hg⟩ := closureMap_ok (L := L) (n := fs.length) (p := p) (d := d) (b := r.isSome)
    hm he.map (fun l hl => he.store.none_of_ge (by omega)) hd1 (hxM.keep φ) hxM.top hfix hrestU
  have hpairs2 : ∀ q < p, M2.heap[Fresh m q]! = Mc.heap[Fresh m q]! := fun q hq =>
    hx2.agree _ (hpU q hq)
  have hcell2 : r.isSome = true → M2.heap[Fresh m p]! = Mc.heap[Fresh m p]! := fun hr =>
    hx2.agree _ (hcU hr)
  obtain ⟨hcf, hcr, hcl, hclen⟩ := bindCells_get (L := L) hfit
  have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
      T (closureMap φ m L fs.length p d r.isSome) M2.heap M2.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hxM.keep _) hg hxM.top hr
  have hval : ∀ {w : UInt64} {v : Val}, ValRep φ m.heap m.top.toNat T w v →
      ValRep (closureMap φ m L fs.length p d r.isSome) M2.heap M2.top.toNat T w v :=
    fun hv => hv.keep hT' (hxM.keep _) hg hxM.top
  have hargv : ∀ j < args.length, ValRep (closureMap φ m L fs.length p d r.isSome) M2.heap
      M2.top.toNat T (m.heap[is[j]!]!).a args[args.length - 1 - j]! := fun j hj => by
    have := Forall₂.get hf2 j (by omega)
    rw [getElem!_reverse_lt (by omega)] at this
    exact hval this
  have hrest : r.isSome = true → ∀ q ≤ p, ValRep (closureMap φ m L fs.length p d r.isSome)
      M2.heap M2.top.toNat T (freshHead m NILV q) (pairVal (L + fs.length) .nil q) :=
    fun hr => ValRep.restList (FreshK.agree hpairs hpairs2) hm (by omega)
      (fun q hq => (hrestU hr q (by omega)).2.1) fun q hq => closureMap_pair hr hq
  have hread : ∀ l, L ≤ l → l - L < (bindCells L fs r args).length →
      ({ s with store := s.store ++ bindCells L fs r args } : State).read l =
        (bindCells L fs r args)[l - L]! := fun l h1 h2 => by
    show (s.store ++ bindCells L fs r args).getD l .undefined = _
    have := getD_append_right (l := s.store) h2
    rwa [hL, show L + (l - L) = l by omega] at this
  have hlen' : ({ s with store := s.store ++ bindCells L fs r args } : State).store.length =
      L + (bindCells L fs r args).length := by simp [hL]
  have hnew : ∀ (l : Nat) q, closureMap φ m L fs.length p d r.isSome l = some q → φ l = none →
      l < ({ s with store := s.store ++ bindCells L fs r args } : State).store.length ∧
      PlaceVal (closureMap φ m L fs.length p d r.isSome) M2.heap M2.top.toNat T q
        (({ s with store := s.store ++ bindCells L fs r args } : State).read l) ∧
      ∀ i, q.slot = some i → ¬ Used m.heap m.top.toNat i := by
    intro l q e e'
    rcases closureMap_cases φ m L fs.length p d r.isSome l with ⟨_, h⟩ | ⟨j, hj, e1, h⟩ |
      ⟨hr, q', hq', ⟨e1, h⟩ | ⟨e1, h⟩⟩ | ⟨hr, e1, h⟩
    · rw [h] at e; rw [e] at e'; cases e'
    · rw [h] at e; cases e
      subst e1
      refine ⟨by rw [hlen', hclen]; omega, ?_, fun i hi => by cases hi; exact fresh_not_used hm _⟩
      show ValRep _ _ _ T ((M2.heap[Fresh m (fs.length - 1 - j + d)]!).field 0) _
      rw [← hfr, hcells _ (by omega), hread (L + j) (by omega) (by rw [hclen]; omega),
        show L + j - L = j by omega, hcf j hj]
      have := hargv (p + (fs.length - 1 - j)) (by omega)
      rw [show args.length - 1 - (p + (fs.length - 1 - j)) = j by omega] at this
      exact this
    · rw [h] at e; cases e
      subst e1
      refine ⟨by rw [hlen', hclen, hr]; simp; omega, ?_,
        fun i hi => by cases hi; exact fresh_not_used hm _⟩
      show ValRep _ _ _ T ((M2.heap[Fresh m q']!).field 0) _
      rw [hpairs2 q' hq', hpairs q' hq',
        hread (L + fs.length + 2 * q') (by omega) (by rw [hclen, hr]; simp; omega),
        show L + fs.length + 2 * q' - L = fs.length + 2 * q' by omega, (hcr hr q' (by omega)).1]
      exact hargv q' (by omega)
    · rw [h] at e; cases e
      subst e1
      refine ⟨by rw [hlen', hclen, hr]; simp; omega, ?_,
        fun i hi => by cases hi; exact fresh_not_used hm _⟩
      show ValRep _ _ _ T ((M2.heap[Fresh m q']!).field 1) _
      rw [hpairs2 q' hq', hpairs q' hq',
        hread (L + fs.length + 2 * q' + 1) (by omega) (by rw [hclen, hr]; simp; omega),
        show L + fs.length + 2 * q' + 1 - L = fs.length + 2 * q' + 1 by omega,
        (hcr hr q' (by omega)).2]
      show ValRep _ _ _ T (if q' = 0 then NILV else ref (Fresh m (q' - 1))) _
      rw [freshHead_eq]
      exact hrest hr q' (by omega)
    · rw [h] at e; cases e
      subst e1
      refine ⟨by rw [hlen', hclen, hr]; simp; omega, ?_,
        fun i hi => by cases hi; exact fresh_not_used hm _⟩
      show ValRep _ _ _ T ((M2.heap[Fresh m p]!).field 0) _
      rw [hcell2 hr, hcell hr, hread (L + fs.length + 2 * p) (by omega) (by rw [hclen, hr]; simp; omega),
        show L + fs.length + 2 * p - L = fs.length + 2 * (args.length - fs.length) by omega,
        hcl hr, hp]
      exact hrest hr p le_rfl
  have he' : EvalOk (closureMap φ m L fs.length p d r.isSome) T M2
      { s with store := s.store ++ bindCells L fs r args } :=
    he.grow hT hxM hg hmap (List.prefix_append _ _) rfl hnew
      fun (l : Nat) hl hn => by rw [closureMap_old (by omega)]; exact hn
  have hsub := hg.1
  have hkeep := hxM.keep (closureMap φ m L fs.length p d r.isSome)
  have htl : EnvRep (closureMap φ m L fs.length p d r.isSome) M2.heap M2.top.toNat
      (if r.isSome then ref (Fresh m p) else cenv)
      (bindEnv (L + fs.length) [] r (args.drop fs.length) ρ) := by
    have henv1 := henv0.keep hkeep hsub hxM.top
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, bindEnv] at henv1 ⊢
      exact henv1
    | some x =>
      have hrt : (some x).isSome = true := rfl
      have hU := hrestU hrt p le_rfl
      simp only [Option.isSome_some, ite_true, bindEnv, List.length_drop]
      refine .cons ⟨rfl, fresh_pos hm p, hU.2.1, fresh_lt24 hm (by have := hd1 hrt; omega)⟩
        (by rw [hcell2 hrt, hcell hrt]) ?_ (by rw [hcell2 hrt, hcell hrt]; exact henv1)
      rw [hp]; exact closureMap_rest hrt
  have hscope : (bindEnv L fs r args ρ).map Prod.fst = fs ++ r.toList ++ ρ.map Prod.fst := by
    rw [bindEnv_eq L fs r args ρ hle, List.map_append,
      List.map_fst_zip (by simp)]
    cases r <;> simp [bindEnv]
  rw [← hscope] at hbody
  refine enterBody_ext hT hxM hg he' (hbody.keep hkeep hsub hxM.top) ?_
    (by rw [hk2]; exact hk.keep hT' hkeep hg hxM.top) hcost
  rw [bindEnv_eq L fs r args ρ hle]
  exact EnvRep.fresh htl hxc.inv fs L hcells hn2 (fun j hj => ha2.lt j hj)
    fun j hj => by rw [hfr]; exact closureMap_fixed hj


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
theorem enterBody_failed {M : Machine} (hm : Inv M) (hs : M.status ≠ 0) (hc : room M = 0)
    (body env : UInt64) :
    (enterBody M body env).heap = M.heap ∧ (enterBody M body env).status = M.status ∧
      EvalRegs M (enterBody M body env) := by
  unfold enterBody
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [pushFrameN_full_eq hm hc hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Chain.dropWord {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) (p : Nat) (hp : p ≤ is.length) :
    Chain h t (chainWord is p) (is.drop p) := by
  by_cases hlt : p < is.length
  · have := hc.drop p hlt
    unfold chainWord; rw [if_pos hlt, getElem!_pos is p hlt]; exact this
  · have e : p = is.length := by omega
    subst e
    unfold chainWord; rw [if_neg (by omega), List.drop_length]; exact .nil


/-- A counted walk on a machine that ran out of space leaves the machine as it was. -/
theorem loop_failed {M : Machine} (hm : Inv M) (hs : M.status ≠ 0) (hc : room M = 0)
    (kd K l a : UInt64) : (LeanExe.loop K (M, l, a) fun _ s => loopStep kd s).1 = M := by
  have := LeanExe.Dialect.loop_induction (n := K) (init := (M, l, a))
    (f := fun _ s => loopStep kd s) (fun _ st => st.1 = M) rfl (fun j st _ h => by
      show (allocSlot st.1 kd _ _ 0 0) = M
      rw [h, allocSlot_full hm hc, fail_of_status hs])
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
  obtain ⟨i, ho, hkind, htag, ⟨N, hN, hlam⟩, henv⟩ := hf.closure_inv
  obtain ⟨q, hat, hqa, hfl, hqb, hch⟩ := hlam.lam_inv
  have hm := he.inv
  have hi61 := ho.lt
  have hq61 : q < 2 ^ 61 := by have := hat.2.2.2.1; omega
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
      (body ++ [last]) := ⟨N, hN, hch⟩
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
    have ha0 : Allocs m { m with val := (m.heap[i]!).b } 0 := (Allocs.refl m).congr rfl rfl rfl
    have hK : (UInt64.ofNat fs.length).toNat = fs.length :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    have hw := loopWalk_spec (mkKind K_CELL 0 0) (by decide) hx0.inv hx0.live (l := m.args)
      (acc := (m.heap[i]!).b) hc (K := UInt64.ofNat fs.length) (by rw [hK]; omega)
    rw [hK] at hw
    generalize LeanExe.loop (UInt64.ofNat fs.length) ({ m with val := (m.heap[i]!).b }, m.args,
      (m.heap[i]!).b) (fun _ s => loopStep (mkKind K_CELL 0 0) s) = st2 at hw ⊢
    rcases hw with ⟨hn2, hx2, ha2, hs2, hfr2, _, hh2⟩ | ⟨hcp, hst, hag, hinv, hr0, heq⟩
    · rw [hh2]
      have hk2 : st2.1.k = m.k := by have e := congrArg Machine.k hs2; exact e
      exact closure_finish (r := none) (cenv := (m.heap[i]!).b) (bw := (m.heap[q]!).c) (M2 := st2.1)
        (Mc := { m with val := (m.heap[i]!).b }) (L := s.store.length) (p := 0)
        (d := 0) rfl hpz (by simp) hT he hf2 hfit hx0 ha0 hx2 ha2 hn2 hk2
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun h => absurd h (by decide))
        (by simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hfr2)
        henv hbody hk
        (by
          rw [hcost]
          have := ha2.spent
          show room m + 1 ≤ room st2.1 + _
          have : room ({ m with val := (m.heap[i]!).b } : Machine) = room m := rfl
          omega)
    · have hst' : st2.1.status ≠ 0 := by rw [hst]; decide
      obtain ⟨hh, hs', hr⟩ := enterBody_failed hinv hst' hr0 (m.heap[q]!).c st2.2.2
      exact stepEnd_space (fun x hx => by rw [hh]; exact hag x hx) (by rw [hs', hst])
        (by
          have h1 : EvalRegs m st2.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨hr.1.trans h1.1, hr.2.1.trans h1.2.1, hr.2.2.1.trans h1.2.2.1,
            hr.2.2.2.trans h1.2.2.2⟩)
        (by
          rw [hcost]
          have : room ({ m with val := (m.heap[i]!).b } : Machine) = room m := rfl
          omega)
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
    rcases hw1 with ⟨hn1, hx1, ha1, hs1, hfr1, hw1, hh1⟩ | ⟨hcp, hst, hag, hinv, hr0, heq⟩
    · by_cases hc1 : 0 < room st1.1
      · have hxa := Ext.alloc hx1.inv hx1.live hc1 hCk st1.2.2 (m.heap[i]!).b 0 0
        have hsa : (allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0).heap[
            Fresh st1.1 0]! = ⟨mkKind K_CELL 0 0, st1.2.2, (m.heap[i]!).b, 0, 0⟩ := by
          rw [allocSlot_get hx1.inv hc1, if_pos rfl]
        have hva := allocSlot_val hx1.inv hc1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0
        have hka : (allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0).k = st1.1.k :=
          (allocSlot_regs hx1.inv hc1 _ _ _ _ _).2.2.2
        have haa := ha1.step hx1.inv hc1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0
        have hfa : Fresh st1.1 0 = Fresh m p := by rw [ha1.fresh 0, Nat.zero_add]
        have hagr : ∀ q' < p, (allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0).heap[
            Fresh m q']! = st1.1.heap[Fresh m q']! := fun q' hq' => by
          rw [allocSlot_get hx1.inv hc1, if_neg (by
            rw [hfa]; intro e; have := fresh_inj hm e; omega)]
        generalize allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0 = M
          at hxa hsa hva hka haa hagr ⊢
        have hxM := hx1.trans hxa
        have hcM : Chain M.heap M.top.toNat (chainWord is p) (is.drop p) :=
          (hc.dropWord p (by omega)).agree hxM.agree hxM.top
        have hw2 := loopWalk_spec (mkKind K_CELL 0 0) hCk hxM.inv hxM.live
          (acc := M.val) hcM (K := UInt64.ofNat fs.length) (by rw [hK2]; simp; omega)
        rw [hK2] at hw2
        rw [hw1]
        generalize LeanExe.loop (UInt64.ofNat fs.length) (M, chainWord is p, M.val)
          (fun _ s => loopStep (mkKind K_CELL 0 0) s) = st2 at hw2 ⊢
        rcases hw2 with ⟨hn2, hx2, ha2, hs2, hfr2, _, hh2⟩ | ⟨hcp, hst, hag, hinv2, hr2, heq⟩
        · rw [hh2, hva, hfa]
          have hk2 : st2.1.k = m.k := by
            have e2 := congrArg Machine.k hs2
            have e1 := congrArg Machine.k hs1
            exact e2.trans (hka.trans e1)
          refine closure_finish (r := some x) (cenv := (m.heap[i]!).b) (bw := (m.heap[q]!).c)
            (M2 := st2.1) (Mc := M) (L := s.store.length) (p := p) (d := p + 1)
            rfl hp (by simp) hT he hf2 hfit hxM haa hx2 ha2 hn2 hk2 ?_ ?_ ?_ henv hbody hk ?_
          · exact FreshK.agree hfr1 hagr
          · intro _
            rw [← hfa, hsa, hh1]
          · intro j hj
            have h := hfr2 j hj
            obtain ⟨ho', hk', _⟩ := hc.get.2 (p + j) (by omega)
            have hu : Used m.heap m.top.toNat is[p + j]! := ho'.used (by rw [hk']; decide)
            have e1 : (List.drop p is)[j]! = is[p + j]! := getElem!_drop (by omega)
            dsimp only at h
            rw [e1, hxM.agree _ hu, hva, hfa] at h
            exact h
          · rw [hcost]
            have := ha2.spent; have := haa.spent
            show room m + 1 ≤ room st2.1 + _
            omega
        · have hst' : st2.1.status ≠ 0 := by rw [hst]; decide
          have hcM' : M.cap = m.cap := hxM.regs.2.2.1
          obtain ⟨hh, hs', hr⟩ := enterBody_failed hinv2 hst' hr2 (m.heap[q]!).c st2.2.2
          have h1 : EvalRegs M st2.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
          exact stepEnd_space (fun y hy => by rw [hh, hag y (hxM.used hy), hxM.agree y hy])
            (by rw [hs', hst])
            ⟨hr.1.trans (h1.1.trans hxM.regs.1), hr.2.1.trans (h1.2.1.trans hxM.regs.2.1),
              hr.2.2.1.trans (h1.2.2.1.trans hxM.regs.2.2.1),
              hr.2.2.2.trans (h1.2.2.2.trans hxM.regs.2.2.2)⟩
            (by rw [hcost]; have := haa.spent; omega)
      · have hfl : allocSlot st1.1 (mkKind K_CELL 0 0) st1.2.2 (m.heap[i]!).b 0 0 =
            { st1.1 with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hx1.inv (by omega), fail_of_zero hx1.live]
        let Mf : Machine := { st1.1 with status := S_SPACE, detail := 0, mode := DONE }
        have hMi : Inv Mf := hx1.inv.of_eq rfl rfl rfl rfl rfl rfl
        have hMf : Mf.status ≠ 0 := by show S_SPACE ≠ 0; decide
        have hMc : room Mf = 0 := by show room st1.1 = 0; omega
        rw [hfl, loop_failed (M := Mf) hMi hMf hMc]
        obtain ⟨hh, hs', hr⟩ := enterBody_failed (M := Mf) hMi hMf hMc (m.heap[q]!).c _
        exact stepEnd_space (fun y hy => by rw [hh]; exact hx1.agree y hy) (by rw [hs'])
          ⟨hr.1.trans hx1.regs.1, hr.2.1.trans hx1.regs.2.1, hr.2.2.1.trans hx1.regs.2.2.1,
            hr.2.2.2.trans hx1.regs.2.2.2⟩
          (by rw [hcost]; have := ha1.spent; omega)
    · have hst' : st1.1.status ≠ 0 := by rw [hst]; decide
      rw [allocSlot_full hinv hr0, fail_of_status hst', loop_failed hinv hst' hr0]
      obtain ⟨hh, hs', hr⟩ := enterBody_failed hinv hst' hr0 (m.heap[q]!).c _
      have h1 : EvalRegs m st1.1 := by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      exact stepEnd_space (fun y hy => by rw [hh]; exact hag y hy) (by rw [hs', hst])
        ⟨hr.1.trans h1.1, hr.2.1.trans h1.2.1, hr.2.2.1.trans h1.2.2.1, hr.2.2.2.trans h1.2.2.2⟩
        (by rw [hcost]; omega)

end Demos.Scheme.Refinement
