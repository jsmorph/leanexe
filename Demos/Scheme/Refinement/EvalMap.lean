module

public import Demos.Scheme.Refinement.EvalList

@[expose] public section

/-! The lists that a walk builds, as the relations read them, and the tests of `map` and
`for-each` on their lists.

`ArgList.ofFresh` reads fresh pairs as a list of the machine's own work, and `EvalOk.ofFresh` as
the reference's fresh list `State.list`, with two fresh locations for each pair, allocated in the
order of the reference's `listTail`, from the last element.  `scan_chain` states the machine's
walks that test every car of a chain, which decide whether every list of `map` and `for-each` is a
pair or every list is `()`. -/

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

theorem FreshPairs.init {h : Array Slot} {t : Nat} {acc : UInt64} {n : Nat} {w : Nat → UInt64}
    (hf : FreshPairs h t acc (n + 1) w) : FreshPairs h t acc n w :=
  fun j hj => hf j (by omega)

theorem freshHead_succ (t : Nat) (acc : UInt64) (n : Nat) :
    freshHead t acc (n + 1) = ref (t + n) := by
  unfold freshHead; rw [if_neg (by omega)]; congr 1

theorem freshHead_eq (t : Nat) (acc : UInt64) (n : Nat) :
    (if n = 0 then acc else ref (t + n - 1)) = freshHead t acc n := rfl

/-- Fresh pairs whose cars represent `vs` are the list of the machine's own work of `vs` in
reverse order before the list at `acc`. -/
theorem ArgList.ofFresh {φ : LocMap} {h : Array Slot} {t t' : Nat} {T : TopRel} (hφ : MapOk φ t)
    {acc : UInt64} {w : Nat → UInt64} {tl : List Val} (htl : ArgList φ h t' T acc tl)
    (hpos : 1 ≤ t) (vs : List Val) (hf : FreshPairs h t acc vs.length w)
    (ht : t + vs.length ≤ t') (h24 : t + vs.length ≤ 2 ^ 24)
    (hv : ∀ j < vs.length, ValRep φ h t' T (w j) vs[j]!) :
    ArgList φ h t' T (freshHead t acc vs.length) (vs.reverse ++ tl) := by
  induction vs using List.reverseRecOn with
  | nil => exact htl
  | append_singleton vs x ih =>
    simp only [List.length_append, List.length_singleton] at hf ht h24 hv
    rw [List.length_append, List.length_singleton, freshHead_succ]
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append]
    have hslot := hf vs.length (by omega)
    refine ArgList.fresh hφ (by omega) (by omega) (by omega) (by omega)
      (by rw [hslot]; exact kindByte_PAIRM) ?_ ?_
    · rw [hslot]; have := hv vs.length (by omega); rwa [getElem!_append_eq] at this
    · rw [hslot, freshHead_eq]
      exact ih hf.init (by omega) (by omega) fun j hj => by
        have := hv j (by omega); rwa [getElem!_append_lt hj] at this

theorem listTail_cons (s : State) (x : Val) (l : List Val) (tv : Val) :
    s.listTail (x :: l) tv = (s.listTail l tv).2.cons x (s.listTail l tv).1 true := rfl

/-- Fresh pairs whose cars represent `vs` are the reference's fresh list of `vs` in reverse order
before `tv`, whose pairs' locations are the pairs' fields, the last element's pair first. -/
theorem EvalOk.ofFresh {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {acc : UInt64} {tv : Val}
    (hacc : ValRep φ m.heap m.top.toNat T acc tv) {w : Nat → UInt64} (vs : List Val) :
    ∀ {m' : Machine}, Ext m m' → m'.top.toNat = m.top.toNat + vs.length →
      FreshPairs m'.heap m.top.toNat acc vs.length w →
      (∀ j < vs.length, ValRep φ m.heap m.top.toNat T (w j) vs[j]!) →
      ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T m' (s.listTail vs.reverse tv).2 ∧
        ValRep φ' m'.heap m'.top.toNat T (freshHead m.top.toNat acc vs.length)
          (s.listTail vs.reverse tv).1 := by
  induction vs using List.reverseRecOn with
  | nil =>
    intro m' hx _ _ _
    exact ⟨φ, Grows.refl φ m.heap _, hx.evalOk hT he, hx.val hT hacc⟩
  | append_singleton vs x ih =>
    intro m' hx htop hf hv
    simp only [List.length_append, List.length_singleton] at htop hf hv
    let n := vs.length
    have hn : m.top.toNat + n < 2 ^ 64 := by
      have := hx.inv.top_le; have := hx.inv.cap_le; omega
    let M : Machine := { m' with top := UInt64.ofNat (m.top.toNat + n) }
    have hMt : M.top.toNat = m.top.toNat + n := UInt64.toNat_ofNat_of_lt' hn
    have hxM : Ext m M :=
      ⟨⟨hx.inv.size, hx.inv.cap_le, by rw [hMt]; exact le_trans he.inv.top_pos (by omega),
        by show M.top.toNat ≤ max m'.cap.toNat 1; rw [hMt]; have := hx.inv.top_le; omega,
        hx.inv.out_size, hx.inv.len_le,
        hx.inv.outCap_le, hx.inv.free, hx.inv.nfree⟩, hx.live, by rw [hMt]; omega, hx.agree,
        fun i h1 h2 => hx.noSym i h1 (by rw [hMt] at h2; omega), hx.regs, hx.syms,
        fun hl => hl.keep (hx.keep (fun _ => none)) (by rw [hMt]; omega)
          fun i c h1 h2 => LinksTo.of_plain (by
            rw [hMt] at h2
            show Plain (kindByte (m'.heap[i]!).kind)
            rw [show i = m.top.toNat + (i - m.top.toNat) by omega, hf (i - m.top.toNat) (by omega)]
            show Plain (kindByte PAIRM); decide)⟩
    obtain ⟨φ1, hg1, he1, hr1⟩ := ih (m' := M) hxM hMt hf.init fun j hj => by
      have := hv j (by omega); rwa [getElem!_append_lt hj] at this
    have hxMm : Ext M m' :=
      ⟨hx.inv, hx.live, by rw [hMt]; omega, fun _ _ => rfl,
        fun i h1 h2 => by
          rw [hMt] at h1; rw [htop] at h2
          rw [show i = m.top.toNat + n by omega, hf n (by omega)]
          show kindByte PAIRM ≠ K_SYMBOL; decide, ⟨rfl, rfl, rfl, rfl⟩, rfl,
        fun hl => hl.keep (Keep.refl (fun _ => none) _ _) (by rw [hMt]; omega)
          fun i c h1 h2 => LinksTo.of_plain (by
          rw [hMt] at h1; rw [htop] at h2
          rw [show i = m.top.toNat + n by omega, hf n (by omega)]
          show Plain (kindByte PAIRM); decide)⟩
    have hslot : m'.heap[M.top.toNat]! = ⟨PAIRM, w n, freshHead m.top.toNat acc n, 0, 0⟩ := by
      rw [hMt, hf n (by omega)]; rfl
    have hkM : Keep φ1 m.heap m.top.toNat M.heap := hxM.keep φ1
    have hT1 : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
        T φ1 M.heap M.top.toNat w pending rest :=
      fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkM hg1 hxM.top hr
    have hx1 : ValRep φ1 M.heap M.top.toNat T (w n) x := by
      have := hv n (by omega); rw [getElem!_append_eq] at this
      exact this.keep hT1 hkM hg1 hxM.top
    obtain ⟨hg2, he2, hr2⟩ := he1.consAt hT hxMm (by omega) hslot hx1 hr1
    refine ⟨_, hg1.trans hg2 hxM.top fun i hi => by rw [hxM.agree i hi], ?_, ?_⟩
    · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [listTail_cons]; exact he2
    · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.length_append, List.length_singleton]
      rw [listTail_cons, freshHead_succ, ← hMt]; exact hr2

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

theorem FreshPairs.agree {h h' : Array Slot} {t : Nat} {acc : UInt64} {n : Nat} {w : Nat → UInt64}
    (hf : FreshPairs h t acc n w) (hag : ∀ x < t + n, h'[x]! = h[x]!) : FreshPairs h' t acc n w :=
  fun j hj => by rw [hag _ (by omega)]; exact hf j hj

/-- The slots of a chain of `n` fresh pairs from `t`, from the last to the first. -/
def freshSlots (t n : Nat) : List Nat := (List.range n).reverse.map (t + ·)

theorem freshSlots_length (t n : Nat) : (freshSlots t n).length = n := by simp [freshSlots]

theorem freshSlots_get {t n q : Nat} (hq : q < n) : (freshSlots t n)[q]! = t + (n - 1 - q) := by
  rw [getElem!_pos (freshSlots t n) q (by rw [freshSlots_length]; exact hq)]
  simp [freshSlots]

/-- Fresh pairs from `t` ending in `()` form a chain from the last of them. -/
theorem Chain.ofFresh {h : Array Slot} {t : Nat} {w : Nat → UInt64} (hpos : 1 ≤ t) :
    ∀ n, FreshPairs h t NILV n w → t + n ≤ 2 ^ 24 → ∀ t', t + n ≤ t' →
      Chain h t' (freshHead t NILV n) (freshSlots t n)
  | 0, _, _, _, _ => .nil
  | n + 1, hf, h24, t', ht => by
    rw [freshHead_succ, show freshSlots t (n + 1) = (t + n) :: freshSlots t n by
      simp [freshSlots, List.range_succ]]
    have hslot := hf n (by omega)
    refine .cons ⟨rfl, by omega, by omega, by omega⟩ (by rw [hslot]; exact kindByte_PAIRM) ?_
    rw [hslot, freshHead_eq]
    exact Chain.ofFresh hpos n hf.init (by omega) t' (by omega)

/-- The car and the cdr of a pair value: words in the pair's fields that represent the values at
its locations. -/
theorem ValRep.pair_parts {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {u : UInt64} {v : Val} (hv : ValRep φ h t T u v)
    (hp : Demos.Scheme.Semantics.isPairVal v = true) :
    ∃ p, u = ref p ∧ p < t ∧ p < 2 ^ 61 ∧
      ValRep φ h t T (h[p]!).a (Demos.Scheme.Semantics.carOf s v) ∧
      ValRep φ h t T (h[p]!).b (Demos.Scheme.Semantics.cdrOf s v) := by
  cases hv with
  | pair ho _ ha hd =>
    exact ⟨_, ho.1, ho.2.2.1, ho.lt, (hs _ _ ha).2, (hs _ _ hd).2⟩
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

theorem carsAndCdrs_free {m : Machine} (hf : m.free = NONE) (lists : UInt64) :
    (carsAndCdrs m lists).free = NONE := by
  have h1 := walk_free carWord hf lists NILV 0
  rw [carsAndCdrs_eq]
  dsimp only
  generalize LeanExe.repeatWhile 16777216 (m, lists, NILV, 0) walkCond (walkStep carWord) = st1
    at h1 ⊢
  have h2 := reverseOnto_free (m := { st1.1 with args := st1.2.2.1, nargs := st1.2.2.2 }) h1 lists
    NILV
  generalize reverseOnto { st1.1 with args := st1.2.2.1, nargs := st1.2.2.2 } lists NILV = M
    at h2 ⊢
  exact walk_free cdrWord h2 M.val NILV 0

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
and a fresh list of the cdrs in `aux`, in `3 n` fresh slots; or out of space when fewer slots are
free. -/
theorem carsAndCdrs_spec {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {wl : UInt64} {lists : List Val}
    (hl : ArgList φ m.heap m.top.toNat T wl lists)
    (hp : lists.all Demos.Scheme.Semantics.isPairVal = true) :
    (Ext m (carsAndCdrs m wl) ∧
      (carsAndCdrs m wl).top.toNat = m.top.toNat + 3 * lists.length ∧
      (carsAndCdrs m wl).k = m.k ∧ (carsAndCdrs m wl).nargs = UInt64.ofNat lists.length ∧
      ArgList φ (carsAndCdrs m wl).heap (carsAndCdrs m wl).top.toNat T (carsAndCdrs m wl).args
        (lists.map (Demos.Scheme.Semantics.carOf s)).reverse ∧
      ArgList φ (carsAndCdrs m wl).heap (carsAndCdrs m wl).top.toNat T (carsAndCdrs m wl).aux
        (lists.map (Demos.Scheme.Semantics.cdrOf s))) ∨
    (m.cap.toNat < m.top.toNat + 3 * lists.length ∧ (carsAndCdrs m wl).status = S_SPACE ∧
      (∀ x < m.top.toNat, (carsAndCdrs m wl).heap[x]! = m.heap[x]!) ∧
      EvalRegs m (carsAndCdrs m wl) ∧
      (carsAndCdrs m wl).cap.toNat ≤ (carsAndCdrs m wl).top.toNat) := by
  have hm := he.inv
  have hl0 := he.live
  obtain ⟨is, hc, hf2⟩ := hl.chain
  have hlen : is.length = lists.length := hf2.length_eq
  have hn24 := hc.length_lt
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  have hparts : ∀ j < is.length, ∀ h' : Array Slot, (∀ x < m.top.toNat, h'[x]! = m.heap[x]!) →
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
    obtain ⟨p, hu, hpt, hp61, hca, hcd⟩ := ValRep.pair_parts he.store hv hpj
    obtain ⟨ho, _, _⟩ := hc.get.2 j hj
    have hi := ho.2.2.1
    have hi61 := ho.lt
    have e1 : (h'[is[j]!]!).a = (m.heap[is[j]!]!).a := by rw [hag _ hi]
    have ec : carWord m.heap (ref is[j]!) = (m.heap[p]!).a := by
      unfold carWord; rw [fa_ref _ hi61, hu, fa_ref _ hp61]
    have ed : cdrWord m.heap (ref is[j]!) = (m.heap[p]!).b := by
      unfold cdrWord; rw [fa_ref _ hi61, hu, fb_ref _ hp61]
    refine ⟨e1, ?_, ?_, ?_, by rw [ec]; exact hca, by rw [ed]; exact hcd⟩
    · rw [ec]; unfold carWord; rw [fa_ref _ hi61, e1, hu, fa_ref _ hp61, hag _ hpt]
    · rw [ed]; unfold cdrWord; rw [fa_ref _ hi61, e1, hu, fb_ref _ hp61, hag _ hpt]
    · rw [ed, hu, fb_ref _ hp61, hag _ hpt]
  have hmem : ∀ i ∈ is, ∃ j < is.length, is[j]! = i := fun i hi => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hi
    exact ⟨j, hj, by rw [getElem!_pos is j hj, e]⟩
  rw [carsAndCdrs_eq]
  dsimp only
  have hw1 := walk_spec carWord hm hl0 (acc := NILV) (c0 := 0) hc fun h' hag i hi => by
    obtain ⟨j, hj, rfl⟩ := hmem i hi; exact (hparts j hj h' hag).2.1
  generalize LeanExe.repeatWhile 16777216 (m, wl, NILV, 0) walkCond (walkStep carWord) = st1 at hw1 ⊢
  rcases hw1 with ⟨hsz1, hx1, hs1, htop1, hfr1, hhd1, hcn1⟩ | ⟨hcap1, hst1, hag1, hle1, heq1⟩
  · let m2 : Machine := { st1.1 with args := st1.2.2.1, nargs := st1.2.2.2 }
    have hx2 : Ext m m2 := hx1.congr rfl rfl rfl rfl rfl rfl rfl rfl
    have hc2 : Chain m2.heap m2.top.toNat wl is := hc.agree hx1.agree hx1.top
    have hw2 := walk_spec fa hx2.inv hx2.live (acc := NILV) (c0 := 0) hc2 fun h' hag i hi => by
      obtain ⟨j, hj, rfl⟩ := hmem i hi
      obtain ⟨ho, _, _⟩ := hc.get.2 j hj
      rw [fa_ref _ ho.lt, fa_ref _ ho.lt, hag _ (by have := hx2.top; have := ho.2.2.1; omega)]
    rw [reverseOnto_eq]
    dsimp only
    generalize LeanExe.repeatWhile 16777216 (m2, wl, NILV, 0) walkCond (walkStep fa) = st2 at hw2 ⊢
    rcases hw2 with ⟨hsz2, hx2', hs2, htop2, hfr2, hhd2, _⟩ | ⟨hcap2, hst2, hag2, hle2, heq2⟩
    · let m3 : Machine := { st2.1 with val := st2.2.2.1 }
      have hx3 : Ext m2 m3 := hx2'.congr rfl rfl rfl rfl rfl rfl rfl rfl
      have hm2t : m2.top.toNat = t + is.length := by rw [ht]; exact htop1
      have hm3t : m3.top.toNat = t + 2 * is.length := by
        show st2.1.top.toNat = _; rw [htop2, hm2t]; omega
      have hpos : 1 ≤ t + is.length := by have := hm.top_pos; omega
      have h24 : t + is.length + is.length ≤ 2 ^ 24 := by
        have := hx3.inv.top_le; have := hx3.inv.cap_le
        rcases hsz2 with h0 | h0
        · omega
        · have : m2.cap = m.cap := hx2.regs.2.2.1; rw [this] at h0; have := hm.cap_le; omega
      have hc3 : Chain m3.heap m3.top.toNat (freshHead (t + is.length) NILV is.length)
          (freshSlots (t + is.length) is.length) := by
        have := Chain.ofFresh (h := m3.heap) (w := fun j => fa m2.heap (ref is[j]!)) hpos is.length
          (by rw [← hm2t]; exact hfr2) h24 m3.top.toNat (by omega)
        exact this
      have hcar3 : ∀ k < is.length, (m3.heap[t + is.length + k]!).a = (m.heap[is[k]!]!).a := by
        intro k hk
        rw [show m3.heap = st2.1.heap from rfl, ← hm2t, hfr2 k hk]
        obtain ⟨ho, _, _⟩ := hc.get.2 k hk
        show fa m2.heap (ref is[k]!) = _
        rw [fa_ref _ ho.lt, hx1.agree _ ho.2.2.1]
      have hcd3 : ∀ k < is.length, ∀ h' : Array Slot,
          (∀ x < m3.top.toNat, h'[x]! = m3.heap[x]!) →
          cdrWord h' (ref (t + is.length + k)) = cdrWord m.heap (ref is[k]!) := by
        intro k hk h' hag
        have hagm : ∀ x < m.top.toNat, h'[x]! = m.heap[x]! := fun x hx => by
          rw [hag x (by omega), hx3.agree x (by omega), hx2.agree x hx]
        have e1 : fa h' (ref (t + is.length + k)) = (m.heap[is[k]!]!).a := by
          rw [fa_ref _ (by omega), hag _ (by omega), hcar3 k hk]
        unfold cdrWord
        rw [e1, (hparts k hk h' hagm).2.2.2.1]; rfl
      have hv3 : st2.2.2.1 = freshHead (t + is.length) NILV is.length := by rw [hhd2, hm2t]
      have hw3 := walk_spec cdrWord hx3.inv (hx3.live) (acc := NILV) (c0 := 0) (hv3 ▸ hc3)
        fun h' hag i hi => by
          rw [freshSlots] at hi
          simp only [List.mem_map, List.mem_reverse, List.mem_range] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          rw [hcd3 k hk h' hag, hcd3 k hk m3.heap fun _ _ => rfl]
      generalize LeanExe.repeatWhile 16777216 (m3, st2.2.2.1, NILV, 0) walkCond
        (walkStep cdrWord) = st3 at hw3 ⊢
      simp only [dropCount]
      have hk1 := congrArg Machine.k hs1
      have hk2 := congrArg Machine.k hs2
      have ha2 := congrArg Machine.args hs2
      have hn2 := congrArg Machine.nargs hs2
      rcases hw3 with ⟨_, hx3', hs3, htop3, hfr3, hhd3, _⟩ | ⟨hcap3, hst3, hag3, hle3, heq3⟩
      · left
        have hk3 := congrArg Machine.k hs3
        have ha3 := congrArg Machine.args hs3
        have hn3 := congrArg Machine.nargs hs3
        let r : Machine := { st3.1 with aux := st3.2.2.1 }
        have hxr : Ext m r := ((hx2.trans hx3).trans hx3').congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hrt : r.top.toNat = t + 3 * is.length := by
          show st3.1.top.toNat = _; rw [htop3, hm3t, freshSlots_length]; omega
        have hpos1 : 1 ≤ t := by have := hm.top_pos; omega
        refine ⟨hxr, by rw [hrt, ht, hlen], by show st3.1.k = m.k; rw [hk3]; exact hk2.trans hk1,
          ?_, ?_, ?_⟩
        · show st3.1.nargs = _; rw [hn3]; exact hn2.trans (hcn1.trans (by rw [hlen]; exact zero_add_ofNat _))
        · show ArgList φ r.heap r.top.toNat T st3.1.args _
          rw [ha3, show m3.args = st2.1.args from rfl, ha2, show m2.args = st1.2.2.1 from rfl,
            hhd1, ← ht]
          have := ArgList.ofFresh (h := r.heap) (t' := r.top.toNat) (T := T)
            (he.map.mono (le_of_eq ht.symm |>.trans le_rfl)) (acc := NILV) (tl := [])
            (w := fun j => carWord m.heap (ref is[j]!)) .nil hpos1
            (lists.map (Demos.Scheme.Semantics.carOf s))
            (by
              rw [List.length_map, ← hlen]
              refine FreshPairs.agree (by rw [ht]; exact hfr1) fun x hx => ?_
              show st3.1.heap[x]! = st1.1.heap[x]!
              rw [hx3'.agree x (by omega), show m3.heap = st2.1.heap from rfl,
                hx2'.agree x (by show x < st1.1.top.toNat; omega)])
            (by rw [List.length_map, hrt]; omega)
            (by rw [List.length_map]; have := hxr.inv.top_le; have := hxr.inv.cap_le; omega)
            (fun j hj => by
              rw [List.length_map] at hj
              rw [getElem!_map_lt hj]
              exact hxr.val hT (hparts j (by omega) m.heap fun _ _ => rfl).2.2.2.2.1)
          rw [List.length_map, ← hlen, List.append_nil] at this
          exact this
        · show ArgList φ r.heap r.top.toNat T st3.2.2.1 _
          rw [hhd3, hm3t, freshSlots_length]
          have := ArgList.ofFresh (h := r.heap) (t := t + 2 * is.length) (t' := r.top.toNat)
            (T := T) (he.map.mono (by omega)) (acc := NILV) (tl := [])
            (w := fun q => cdrWord m3.heap (ref (freshSlots (t + is.length) is.length)[q]!)) .nil
            (by omega) (lists.map (Demos.Scheme.Semantics.cdrOf s)).reverse
            (by
              rw [List.length_reverse, List.length_map, ← hlen]
              have := hfr3; rw [hm3t, freshSlots_length] at this; exact this)
            (by rw [List.length_reverse, List.length_map, hrt]; omega)
            (by rw [List.length_reverse, List.length_map]; have := hxr.inv.top_le
                have := hxr.inv.cap_le; omega)
            (fun q hq => by
              rw [List.length_reverse, List.length_map] at hq
              rw [getElem!_reverse_map hq, freshSlots_get (by omega),
                show t + is.length + (is.length - 1 - q) = t + is.length + (lists.length - 1 - q)
                  by rw [hlen], hcd3 _ (by omega) m3.heap fun _ _ => rfl]
              exact hxr.val hT (hparts _ (by omega) m.heap fun _ _ => rfl).2.2.2.2.2)
          rw [List.length_reverse, List.length_map, ← hlen, List.append_nil,
            List.reverse_reverse] at this
          exact this
      · right
        have hc3 : m3.cap = m.cap := (hx2.trans hx3).regs.2.2.1
        have hreg : EvalRegs m st3.1 := by rw [heq3]; exact (hx2.trans hx3).regs
        refine ⟨by have := hcap3; rw [hm3t, freshSlots_length, hc3] at this; omega,
          hst3, fun x hx => ?_, hreg, ?_⟩
        · show st3.1.heap[x]! = _
          rw [hag3 x (by omega), hx3.agree x (by omega), hx2.agree x hx]
        · show st3.1.cap.toNat ≤ st3.1.top.toNat
          rw [show st3.1.cap = m3.cap by rw [heq3]; rfl]; exact hle3
    · rw [repeatWhile_stop0 (walkCond_of_status ?h3)]
      case h3 => show st2.1.status ≠ 0; rw [hst2]; decide
      simp only [dropCount]
      right
      have hc2 : m2.cap = m.cap := hx2.regs.2.2.1
      have hm2t : m2.top.toNat = m.top.toNat + is.length := htop1
      have hreg : EvalRegs m st2.1 := by rw [heq2]; exact hx2.regs
      refine ⟨by have := hcap2; rw [hm2t, hc2] at this; omega, hst2, fun x hx => ?_, hreg, ?_⟩
      · show st2.1.heap[x]! = _
        rw [hag2 x (by omega), hx2.agree x hx]
      · show st2.1.cap.toNat ≤ st2.1.top.toNat
        rw [show st2.1.cap = m2.cap by rw [heq2]; rfl]; exact hle2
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
    refine ⟨by omega, hst1, hag1, hreg, ?_⟩
    show st1.1.cap.toNat ≤ st1.1.top.toNat
    rw [show st1.1.cap = m.cap by rw [heq1]; rfl]; exact hle1

/-! ## The next call of `map` and `for-each` -/

theorem Grows.of_ext {φ φ' : LocMap} {m m' : Machine} (hx : Ext m m')
    (hg : Grows φ φ' m'.heap m'.top.toNat) : Grows φ φ' m.heap m.top.toNat :=
  (Grows.refl φ m.heap _).trans hg hx.top fun i hi => by rw [hx.agree i hi]

/-- A step that only allocates and adds locations on fresh slots. -/
theorem stepEnd_grow {pc : Prim → List Val → State → Nat} {T : TopRel} {φ φ' : LocMap}
    {m m' : Machine} {c c' : Config} (hx : Ext m m') (hg : Grows φ φ' m.heap m.top.toNat)
    (hc : ConfigRep φ' T m' c') (hcost : m'.top.toNat ≤ m.top.toNat + stepCost pc c) :
    StepEnd pc T φ m m' c c' :=
  ⟨φ', hg, hx.keep φ', hx.regs, Or.inr ⟨hc, hcost⟩⟩

theorem pushFrame_full_eq {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (hs : m.status ≠ 0) (sub b c d : UInt64) : pushFrame m sub b c d = { m with k := m.val } := by
  unfold pushFrame; rw [allocSlot_full hf h, fail_of_status hs]

theorem pushFrameN_full_eq {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (hs : m.status ≠ 0) (sub n b c d : UInt64) :
    pushFrameN m sub n b c d = { m with k := m.val } := by
  unfold pushFrameN; rw [allocSlot_full hf h, fail_of_status hs]

/-- The next call of `map`'s or `for-each`'s procedure on the cars of the lists, the result when
every list has ended, or the error of lists that end at different elements (§6.9), from a machine
`m1` that extends `m`. -/
theorem mapNext_spec {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m1 : Machine} {c : Config} {s : State} {f : Val} {lists done : List Val} {k : List Frame}
    {wf wl wd : UInt64} (isMap : Bool) (hT : T.Stable) (hx : Ext m m1) (he : EvalOk φ T m1 s)
    (hf : ValRep φ m1.heap m1.top.toNat T wf f) (hl : ArgList φ m1.heap m1.top.toNat T wl lists)
    (hd : ArgList φ m1.heap m1.top.toNat T wd done.reverse) (hdn : isMap = false → done = [])
    (hk : KontRep φ m1.heap m1.top.toNat T m1.k k)
    (hcost : m1.top.toNat + 3 * lists.length + done.length + 1 ≤ m.top.toNat + stepCost pc c) :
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
    rcases carsAndCdrs_spec hT he hl hp with ⟨hxr, htr, hkr, hnr, har, haux⟩ |
      ⟨hcap, hst, hag, hreg, hle⟩
    · generalize carsAndCdrs m1 wl = r at hxr htr hkr hnr har haux
      have hxmr := hx.trans hxr
      by_cases h1 : r.top < r.cap
      · have hrt24 : r.top.toNat < 2 ^ 24 := by
          have := hxr.inv.cap_le; have : r.top.toNat < r.cap.toNat := h1; omega
        have hgo : ∀ (sub dd : UInt64), Plain (kindByte (mkKind K_FRAME sub r.loc)) →
            let r2 := allocSlot r (mkKind K_FRAME sub r.loc) r.k wf r.aux dd
            Ext r r2 ∧ r2.top.toNat = r.top.toNat + 1 ∧
            r2.heap[r.top.toNat]! = ⟨mkKind K_FRAME sub r.loc, r.k, wf, r.aux, dd⟩ ∧
            r2.val = ref r.top.toNat ∧
            FrameAt r2.heap r2.top.toNat (ref r.top.toNat) r.top.toNat sub r.loc ∧
            r2.args = r.args ∧ r2.nargs = r.nargs := by
          intro sub dd hs
          have hx2 := Ext.alloc hxr.inv hxr.live h1 hs r.k wf r.aux dd
          have ht2 := allocSlot_top hxr.inv h1 (mkKind K_FRAME sub r.loc) r.k wf r.aux dd
          have hsl := allocSlot_get hxr.inv h1 (mkKind K_FRAME sub r.loc) r.k wf r.aux dd r.top.toNat
          rw [if_pos rfl] at hsl
          refine ⟨hx2, ht2, hsl, allocSlot_val hxr.inv h1 _ _ _ _ _, ?_,
            by rw [allocSlot_ok hxr.inv.free h1],
            by rw [allocSlot_ok hxr.inv.free h1]⟩
          rw [ht2]
          exact ⟨⟨rfl, hxr.inv.top_pos, by omega, hrt24⟩, by rw [hsl]⟩
        have hcars : (lists.map (Demos.Scheme.Semantics.carOf s)).length < 2 ^ 24 := by
          rw [List.length_map, ← hlen]; exact hn24
        cases isMap with
        | true =>
          obtain ⟨hx2, ht2, hsl, hv2, hfa, ha2, hn2⟩ := hgo E_MAP wd (by rw [kindByte_frame _ _ (by decide)]; decide)
          simp only [ite_true]
          rw [href.1]
          unfold pushFrameN
          generalize allocSlot r (mkKind K_FRAME E_MAP r.loc) r.k wf r.aux wd = r2 at hx2 ht2 hsl hv2 hfa ha2 hn2
          have hx12 := hxr.trans hx2
          have hxm' : Ext m { r2 with k := r2.val, val := wf, mode := APPLY } :=
            (hxmr.trans hx2).congr rfl rfl rfl rfl rfl rfl rfl rfl
          refine stepEnd_ext hxm' ⟨rfl, hx12.val hT hf, by rw [ha2]; exact hx2.args hT har,
            by show r2.nargs = _; rw [hn2, hnr, List.length_map], hcars, ?_,
            (hx12.evalOk hT he).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
            (by show r2.top.toNat ≤ _; rw [ht2, htr]; omega)
          show KontRep φ r2.heap r2.top.toNat T r2.val _
          rw [hv2]
          refine .map hfa ?_ ?_ ?_ ?_
          · rw [hsl]; exact hx12.val hT hf
          · rw [hsl]; exact hx2.args hT haux
          · rw [hsl]; exact hx12.args hT hd
          · rw [hsl, hkr]; exact hx12.kont hT hk
        | false =>
          obtain ⟨hx2, ht2, hsl, hv2, hfa, ha2, hn2⟩ := hgo E_FOREACH 0 (by rw [kindByte_frame _ _ (by decide)]; decide)
          simp only [Bool.false_eq_true, ite_false]
          rw [href.2]
          unfold pushFrameN
          generalize allocSlot r (mkKind K_FRAME E_FOREACH r.loc) r.k wf r.aux 0 = r2 at hx2 ht2 hsl hv2 hfa ha2 hn2
          have hx12 := hxr.trans hx2
          have hxm' : Ext m { r2 with k := r2.val, val := wf, mode := APPLY } :=
            (hxmr.trans hx2).congr rfl rfl rfl rfl rfl rfl rfl rfl
          refine stepEnd_ext hxm' ⟨rfl, hx12.val hT hf, by rw [ha2]; exact hx2.args hT har,
            by show r2.nargs = _; rw [hn2, hnr, List.length_map], hcars, ?_,
            (hx12.evalOk hT he).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
            (by show r2.top.toNat ≤ _; rw [ht2, htr]; omega)
          show KontRep φ r2.heap r2.top.toNat T r2.val _
          rw [hv2]
          refine .forEach hfa ?_ ?_ ?_
          · rw [hsl]; exact hx12.val hT hf
          · rw [hsl]; exact hx2.args hT haux
          · rw [hsl, hkr]; exact hx12.kont hT hk
      · have hrc : r.cap = m.cap := hxmr.regs.2.2.1
        have hfull : ∀ (sub dd : UInt64), pushFrameN r sub r.loc wf r.aux dd =
            { r with status := S_SPACE, detail := 0, mode := DONE, k := r.val } := by
          intro sub dd; unfold pushFrameN; rw [allocSlot_full hxr.inv.free h1, fail_eq hxr.live]
        cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false, hfull] <;>
          exact stepEnd_space (fun x hx => hxmr.agree x hx) rfl hxmr.regs
            (by have : ¬ r.top.toNat < r.cap.toNat := h1; rw [htr, hrc] at this; omega)
    · have hfr := carsAndCdrs_free hm1.free wl
      generalize carsAndCdrs m1 wl = r at hst hag hreg hle hfr ⊢
      have hfull : ∀ (sub dd : UInt64), pushFrameN r sub r.loc wf r.aux dd = { r with k := r.val } :=
        fun sub dd => pushFrameN_full_eq hfr
          (fun h => absurd (show r.top.toNat < r.cap.toNat from h) (by omega))
          (by rw [hst]; decide) _ _ _ _ _
      have hc1 : m1.cap = m.cap := hx.regs.2.2.1
      cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false, hfull] <;>
        exact stepEnd_space (fun x hx' => by rw [hag x (by have := hx.top; omega), hx.agree x hx'])
          hst ⟨hreg.1.trans hx.regs.1, hreg.2.1.trans hx.regs.2.1, hreg.2.2.1.trans hx.regs.2.2.1,
            hreg.2.2.2.trans hx.regs.2.2.2⟩
          (by rw [hc1] at hcap; omega)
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
          obtain ⟨j, hj, e⟩ := List.getElem_of_mem hi
          obtain ⟨ho, _, _⟩ := hcd.get.2 j hj
          rw [getElem!_pos isd j hj, e] at ho
          rw [fa_ref _ ho.lt, fa_ref _ ho.lt, hag _ ho.2.2.1]
        dsimp only
        generalize LeanExe.repeatWhile 16777216 (m1, wd, NILV, 0) walkCond (walkStep fa) = st at hw ⊢
        rcases hw with ⟨_, hxs, hss, hts, hfs, hhs, _⟩ | ⟨hcap, hst, hag, hle, heq⟩
        · let r : Machine := { st.1 with val := st.2.2.1 }
          have hxr : Ext m1 r := hxs.congr rfl rfl rfl rfl rfl rfl rfl rfl
          obtain ⟨φ', hg, he', hv'⟩ := EvalOk.ofFresh hT he (acc := NILV) (tv := .nil) .nil
            (w := fun j => fa m1.heap (ref isd[j]!)) done.reverse (m' := r) hxr
            (by show st.1.top.toNat = _; rw [hts, hdl, List.length_reverse])
            (by rw [List.length_reverse, ← hdl]; exact hfs)
            (fun j hj => by
              rw [List.length_reverse, ← hdl] at hj
              obtain ⟨ho, _, _⟩ := hcd.get.2 j hj
              rw [fa_ref _ ho.lt]; exact Forall₂.get hfd j hj)
          rw [List.reverse_reverse] at he' hv'
          have hkk : r.k = m1.k := by
            have := congrArg Machine.k (show st.1 = _ from hss); exact this
          have hgm := Grows.of_ext hx hg
          refine stepEnd_grow (hx.trans (hxr.congr rfl rfl rfl rfl rfl rfl rfl rfl)) hgm
            ⟨rfl, ?_, ?_, he'.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩ ?_
          · show ValRep φ' r.heap r.top.toNat T st.2.2.1 _
            rw [hhs, hdl, ← List.length_reverse]; exact hv'
          · show KontRep φ' r.heap r.top.toNat T r.k k
            rw [hkk]
            exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hxr.keep φ') hg hxr.top hr)
              (hxr.keep φ') hg hxr.top
          · show st.1.top.toNat ≤ _; rw [hts]; omega
        · exact stepEnd_space (fun x hx' => by
              show st.1.heap[x]! = _; rw [hag x (by have := hx.top; omega), hx.agree x hx'])
            hst (by show EvalRegs m st.1; rw [heq]; exact hx.regs)
            (by have : m1.cap = m.cap := hx.regs.2.2.1; rw [this] at hcap; omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have href : Demos.Scheme.Semantics.forEachNext f lists k s = .ret .unspecified k s := by
          unfold Demos.Scheme.Semantics.forEachNext; rw [if_neg hp, if_pos hn]
        rw [href]
        have hx' : Ext m (returnVal m1 UNSPEC) := hx.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hx1' : Ext m1 (returnVal m1 UNSPEC) :=
          (Ext.refl hm1 he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
        exact stepEnd_ext hx' ⟨rfl, .unspecified, hx1'.kont hT hk, hx1'.evalOk hT he⟩
          (by show m1.top.toNat ≤ _; omega)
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
        Or.inr ⟨⟨rfl, fun _ h => nomatch h⟩, by show m1.top.toNat ≤ _; omega⟩⟩

/-- The next call on a machine that ran out of space changes neither the arena nor the status. -/
theorem mapNext_failed {m1 : Machine} (hf : m1.free = NONE) (hs : m1.status ≠ 0)
    (hc : ¬ m1.top < m1.cap)
    (wf wl wd : UInt64) (isMap : Bool) :
    (mapNext m1 wf wl wd isMap).heap = m1.heap ∧ (mapNext m1 wf wl wd isMap).status = m1.status ∧
      EvalRegs m1 (mapNext m1 wf wl wd isMap) := by
  unfold mapNext
  dsimp only
  split
  · simp only [carsAndCdrs_eq, reverseOnto_eq]
    simp (disch := (apply walkCond_of_status; simpa using hs)) only [repeatWhile_stop0, dropCount]
    cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      simp (disch := first | simpa using hc | simpa using hs | simpa using hf)
        only [pushFrameN_full_eq] <;>
      simp [EvalRegs, consoleRegs]
  · split
    · cases isMap <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [reverseOnto_eq]
        simp (disch := (apply walkCond_of_status; simpa using hs)) only [repeatWhile_stop0]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold runError; rw [fail_of_status hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Demos.Scheme.Refinement
