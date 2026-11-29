module

public import Demos.Scheme.Refinement.EvalPrim

@[expose] public section

/-! The proper lists of the machine against the reference's `elems?` and `pairs?`: a value is a
proper list exactly when its word starts a chain of pairs to `()`, the machine's `properLength`
finds the chain's length within the arena's number of pairs, and the cars of the chain represent
the list's elements. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The elements of a proper list are the cars of its pairs. -/
theorem elemsAux_eq (s : State) : ∀ (fuel : Nat) (v : Val),
    s.elemsAux fuel v = (s.pairsAux fuel v).map (·.map (Demos.Scheme.Semantics.carOf s))
  | 0, v => by cases v <;> rfl
  | fuel + 1, v => by
    cases v with
    | pair a d m =>
      show (s.elemsAux fuel (s.read d)).map _ = ((s.pairsAux fuel (s.read d)).map _).map _
      rw [elemsAux_eq s fuel]
      cases s.pairsAux fuel (s.read d) <;> rfl
    | _ => rfl

theorem elems_eq (s : State) (v : Val) :
    s.elems? v = (s.pairs? v).map (·.map (Demos.Scheme.Semantics.carOf s)) :=
  elemsAux_eq s _ v

/-- A pair of a chain: the slot `i` is an object whose word represents the pair value `p`. -/
def PairAt (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) (i : Nat) (p : Val) : Prop :=
  Obj t (ref i) i ∧ ValRep φ h t T (ref i) p ∧ Demos.Scheme.Semantics.isPairVal p = true

/-- The pairs of a proper list of the reference are a chain of the machine. -/
theorem ValRep.chain_of_pairs {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) : ∀ (fuel : Nat) {w : UInt64} {v : Val} {ps : List Val},
    ValRep φ h t T w v → s.pairsAux fuel v = some ps →
    ∃ is, Chain h t w is ∧ List.Forall₂ (PairAt φ h t T) is ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro w v ps hv hp
    cases v with
    | nil =>
      change some [] = some ps at hp
      cases hp
      cases hv with
      | nil => exact ⟨[], .nil, .nil⟩
    | _ => change none = some ps at hp; cases hp
  | succ fuel ih =>
    intro w v ps hv hp
    cases v with
    | nil =>
      change some [] = some ps at hp
      cases hp
      cases hv with
      | nil => exact ⟨[], .nil, .nil⟩
    | pair a d m =>
      change (s.pairsAux fuel (s.read d)).map (Val.pair a d m :: ·) = some ps at hp
      cases hq : s.pairsAux fuel (s.read d) with
      | none => rw [hq] at hp; cases hp
      | some ps' =>
        rw [hq] at hp
        cases hp
        have hv' := hv
        cases hv with
        | pair ho hk _ hd =>
          obtain ⟨is, hc, hf⟩ := ih (hs _ _ hd).2 hq
          refine ⟨_ :: is, .cons ho (by rw [hk]; unfold pairKind; split <;> decide) hc,
            .cons ⟨⟨rfl, ho.2⟩, by rw [← ho.1]; exact hv', rfl⟩ hf⟩
    | _ => change none = some ps at hp; cases hp

theorem Forall₂.mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, hb => absurd hb (List.not_mem_nil)
  | _, _, .cons hab hr, b, hb => by
    rcases List.mem_cons.mp hb with e | hb'
    · exact ⟨_, List.mem_cons_self, e ▸ hab⟩
    · obtain ⟨a, ha, hr'⟩ := Forall₂.mem_left hr b hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr'⟩

theorem Forall₂.nodup {α β : Type} {R : α → β → Prop} (hR : ∀ a a' b, R a b → R a' b → a = a') :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → as.Nodup → bs.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons hab hr, hn => by
    have hn' := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hb => ?_, Forall₂.nodup hR hr hn'.2⟩
    obtain ⟨a, ha, hr'⟩ := Forall₂.mem_left hr _ hb
    exact hn'.1 (hR _ _ _ hab hr' ▸ ha)

/-- The locations of the cdrs of a chain's pairs are distinct locations of the store, so a chain
that represents a list has at most as many pairs as the store has locations. -/
theorem Chain.length_le_store {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {w : UInt64} {is : List Nat} (hc : Chain h t w is)
    {ps : List Val} (hf : List.Forall₂ (PairAt φ h t T) is ps) :
    is.length ≤ s.store.length := by
  have hds : ∃ ds : List Loc, List.Forall₂ (fun i d => φ d = some (.field i 1)) is ds := by
    induction hc generalizing ps with
    | nil => exact ⟨[], .nil⟩
    | @cons l i is ho _ _ ih =>
      cases hf with
      | @cons _ p _ _ hp hr =>
        obtain ⟨ds, hds⟩ := ih hr
        obtain ⟨_, hp, hpp⟩ := hp
        cases p with
        | pair a d m =>
          generalize hw : ref i = w at hp
          cases hp with
          | pair ho' _ _ hd =>
            have := obj_unique ⟨hw.symm, ho.2⟩ ho'
            exact ⟨_, .cons (by rw [this]; exact hd) hds⟩
        | _ => simp [Demos.Scheme.Semantics.isPairVal] at hpp
  obtain ⟨ds, hds⟩ := hds
  have hnd : ds.Nodup := Forall₂.nodup (fun a a' b h1 h2 => by
    rw [h1] at h2; cases h2; rfl) hds hc.nodup
  have hsub : ds ⊆ List.range s.store.length := by
    intro d hd
    obtain ⟨i, _, hi⟩ := Forall₂.mem_left hds d hd
    exact List.mem_range.mpr (hs _ _ hi).1
  have := (hnd.subperm hsub).length_le
  rw [List.length_range] at this
  rw [hds.length_eq]; exact this

/-- A chain of the machine that a value's word starts is the value's list of pairs. -/
theorem ValRep.pairs_of_chain {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {w : UInt64} {is : List Nat} (hc : Chain h t w is) :
    ∀ {v : Val}, ValRep φ h t T w v →
    ∃ ps, List.Forall₂ (PairAt φ h t T) is ps ∧
      ∀ fuel, is.length < fuel → s.pairsAux fuel v = some ps := by
  induction hc with
  | nil =>
    intro v hv
    have hn := hv.eq_nil
    rw [beq_self_eq_true] at hn
    cases v with
    | nil => exact ⟨[], .nil, fun fuel _ => by cases fuel <;> rfl⟩
    | _ => simp [Demos.Scheme.Semantics.isNilVal] at hn
  | @cons l i is ho hk hr ih =>
    intro v hv
    have hkv : valKind v = K_PAIR := by rw [← hv.kindAt, kindAt_obj h ho, hk]
    cases v with
    | pair a d m =>
      have hv' := hv
      cases hv with
      | pair ho' _ _ hd =>
        have e := obj_unique ho ho'
        subst e
        obtain ⟨ps, hf, hp⟩ := ih (hs _ _ hd).2
        refine ⟨.pair a d m :: ps, .cons ⟨⟨rfl, ho.2⟩, by rw [← ho.1]; exact hv', rfl⟩ hf,
          fun fuel hfuel => ?_⟩
        cases fuel with
        | zero => simp at hfuel
        | succ fuel =>
          show (s.pairsAux fuel (s.read d)).map _ = _
          rw [hp fuel (by simp at hfuel; omega)]; rfl
    | proc _ p => cases p <;> exact absurd hkv (by simp only [valKind]; decide)
    | _ => exact absurd hkv (by simp only [valKind]; decide)

/-- A chain through `is` below `t` has at most `t - 1` pairs. -/
theorem Chain.length_le_top {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) : is.length + 1 ≤ max t 1 := by
  have hsub : is ⊆ List.range' 1 (t - 1) := by
    intro i hi
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem hi
    obtain ⟨ho, _, _⟩ := hc.get.2 p hp
    rw [getElem!_pos is p hp, e] at ho
    have h1 := ho.2.2.1; have h3 := ho.2.1
    rw [List.mem_range']
    exact ⟨i - 1, by omega, by omega⟩
  have := (hc.nodup.subperm hsub).length_le
  rw [List.length_range'] at this
  omega

/-- `properLength` on a chain within the arena's number of pairs. -/
theorem properLength_chain {h : Array Slot} {t : Nat} {cap w : UInt64} {is : List Nat}
    (hc : Chain h t w is) (hcap : is.length ≤ cap.toNat) (hcap' : cap.toNat ≤ 2 ^ 24) :
    properLength h cap w = (UInt64.ofNat is.length, true) := by
  unfold properLength
  have hn := hc.length_lt
  have hfuel : (cap + 1).toNat = cap.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  let I : Nat → UInt64 × UInt64 → Prop := fun j st =>
    j ≤ is.length ∧ st = (chainWord is j, UInt64.ofNat j)
  have h0 : I 0 (w, 0) := ⟨Nat.zero_le _, by rw [hc.get.1]; rfl⟩
  have hs : ∀ j st, j < (cap + 1).toNat → I j st → isPair h st.1 = true →
      I (j + 1) (fb h st.1, st.2 + 1) := by
    rintro j st _ ⟨hj, rfl⟩ hp
    rw [isPair_chainWord hc] at hp
    have hjn : j < is.length := of_decide_eq_true hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hjn]
    refine ⟨hjn, ?_⟩
    rw [hcw, fb_ref _ ho.lt, hnext]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by first | omega | (simp only [UInt64.size]; omega)),
      UInt64.toNat_ofNat_of_lt' (by first | omega | (simp only [UInt64.size]; omega)),
      show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hstop : ∀ st, I (cap + 1).toNat st → isPair h st.1 = false := by
    intro st hI; have := hI.1; omega
  obtain ⟨j, _, ⟨hj, hst⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  rw [hst] at hcond ⊢
  rw [isPair_chainWord hc] at hcond
  have hje : j = is.length := by have := of_decide_eq_false hcond; omega
  subst hje
  have : chainWord is is.length = NILV := by unfold chainWord; rw [if_neg (Nat.lt_irrefl _)]
  simp only [this, beq_self_eq_true]

/-- When `properLength` finds `()`, the word starts a chain. -/
theorem ValRep.chain_of_properLength {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel}
    {s : State} (hs : StoreRep φ h t T s) {cap w : UInt64} {v : Val} (hv : ValRep φ h t T w v)
    (hp : (properLength h cap w).2 = true) : ∃ is, Chain h t w is := by
  unfold properLength at hp
  let I : Nat → UInt64 × UInt64 → Prop := fun _ st =>
    ∃ v', ValRep φ h t T st.1 v' ∧ ∀ is', Chain h t st.1 is' → ∃ is, Chain h t w is
  have h0 : I 0 (w, 0) := ⟨v, hv, fun is' hc => ⟨is', hc⟩⟩
  have hstep : ∀ j st, j < (cap + 1).toNat → I j st → Demos.Scheme.Machine.isPair h st.1 = true →
      I (j + 1) (fb h st.1, st.2 + 1) := by
    rintro j ⟨w', c⟩ _ ⟨v', hv', himp⟩ hcond
    simp only at hv' himp hcond ⊢
    rw [hv'.isPair] at hcond
    cases v' with
    | pair a d m =>
      cases hv' with
      | @pair _ i _ _ _ ho hk _ hd =>
        refine ⟨_, by rw [ho.1, fb_ref _ ho.lt]; exact (hs _ _ hd).2, fun is' hc => himp (i :: is') ?_⟩
        refine .cons ho (by rw [hk]; unfold pairKind; split <;> decide) ?_
        rw [ho.1, fb_ref _ ho.lt] at hc; exact hc
    | _ => simp [Demos.Scheme.Semantics.isPairVal] at hcond
  obtain ⟨j, _, ⟨v', _, himp⟩, _⟩ := LeanExe.Dialect.repeatWhile_steps I h0 hstep
  simp only [beq_iff_eq] at hp
  exact himp [] (by rw [hp]; exact .nil)

/-- The machine's `properLength` and the reference's `pairs?`: on a proper list, the chain of its
pairs and its length; on any other value, `false`. -/
theorem ValRep.properLength {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {cap w : UInt64} {v : Val} (hv : ValRep φ h t T w v)
    (hcap : t ≤ cap.toNat + 1) (hcap' : cap.toNat ≤ 2 ^ 24) :
    match s.pairs? v with
    | some ps => ∃ is, Chain h t w is ∧ List.Forall₂ (PairAt φ h t T) is ps ∧
        properLength h cap w = (UInt64.ofNat ps.length, true)
    | none => (properLength h cap w).2 = false := by
  cases hq : s.pairs? v with
  | some ps =>
    obtain ⟨is, hc, hf⟩ := hv.chain_of_pairs hs _ hq
    have := hc.length_le_top
    refine ⟨is, hc, hf, ?_⟩
    rw [← hf.length_eq]
    exact properLength_chain hc (by omega) hcap'
  | none =>
    cases hp : (Demos.Scheme.Machine.properLength h cap w).2 with
    | false => rfl
    | true =>
      obtain ⟨is, hc⟩ := hv.chain_of_properLength hs hp
      obtain ⟨ps, hf, hpa⟩ := hv.pairs_of_chain hs hc
      have := hc.length_le_store hs hf
      have := hpa (s.store.length + 1) (by omega)
      rw [show s.pairs? v = s.pairsAux (s.store.length + 1) v from rfl, this] at hq
      cases hq

/-- The cars of a chain's pairs represent the values at the pairs' car locations. -/
theorem PairAt.cars {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) : ∀ {is : List Nat} {ps : List Val},
    List.Forall₂ (PairAt φ h t T) is ps →
    List.Forall₂ (fun i x => ValRep φ h t T (h[i]!).a x) is
      (ps.map (Demos.Scheme.Semantics.carOf s))
  | _, _, .nil => .nil
  | _, _, .cons (a := i) (b := p) ⟨ho, hv, hp⟩ hr => by
    refine .cons ?_ (PairAt.cars hs hr)
    cases p with
    | pair a d m =>
      generalize hw : ref i = w at hv
      cases hv with
      | pair ho' _ ha _ =>
        have e := obj_unique ⟨hw.symm, ho.2⟩ ho'
        subst e
        exact (hs _ _ ha).2
    | _ => simp [Demos.Scheme.Semantics.isPairVal] at hp

theorem Chain.mem_obj {h : Array Slot} {t : Nat} {l : UInt64} {is : List Nat}
    (hc : Chain h t l is) {i : Nat} (hi : i ∈ is) : Obj t (ref i) i ∧ kindByte (h[i]!).kind = K_PAIR := by
  induction hc with
  | nil => exact absurd hi List.not_mem_nil
  | cons ho hk _ ih =>
    rcases List.mem_cons.mp hi with e | hi'
    · subst e; exact ⟨⟨rfl, ho.2⟩, hk⟩
    · exact ih hi'

/-- `reverseOnto` along a chain of `n` pairs: `n` fresh pairs that hold the cars in reverse order
before `acc`, or out of space when fewer than `n` slots are free. -/
theorem reverseOnto_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {l acc : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat l is) :
    ((is.length = 0 ∨ m.top.toNat + is.length ≤ m.cap.toNat) ∧ Ext m (reverseOnto m l acc) ∧
      SameRegs m (reverseOnto m l acc) ∧
      (reverseOnto m l acc).top.toNat = m.top.toNat + is.length ∧
      FreshPairs (reverseOnto m l acc).heap m.top.toNat acc is.length
        (fun j => (m.heap[is[j]!]!).a) ∧
      (reverseOnto m l acc).val = freshHead m.top.toNat acc is.length) ∨
    (m.cap.toNat < m.top.toNat + is.length ∧ (reverseOnto m l acc).status = S_SPACE ∧
      (∀ x < m.top.toNat, (reverseOnto m l acc).heap[x]! = m.heap[x]!) ∧
      EvalRegs m (reverseOnto m l acc) ∧
      ¬ (reverseOnto m l acc).top < (reverseOnto m l acc).cap) := by
  have hg : ∀ h' : Array Slot, (∀ x < m.top.toNat, h'[x]! = m.heap[x]!) →
      ∀ i ∈ is, fa h' (ref i) = fa m.heap (ref i) := by
    intro h' hag i hi
    have ho := (hc.mem_obj hi).1
    rw [fa_ref _ ho.lt, fa_ref _ ho.lt, hag _ ho.2.2.1]
  rw [reverseOnto_eq]
  rcases walk_spec fa hm hl hc hg (acc := acc) (c0 := 0) with
    ⟨h1, hx, hsr, htop, hfp, hhead, _⟩ | ⟨hcap, hst, hag, hle, hsp⟩
  · left
    refine ⟨h1, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, htop, ?_, hhead⟩
    · generalize LeanExe.repeatWhile 16777216 (m, l, acc, 0) walkCond (walkStep fa) = st at hsr ⊢
      show { st.1 with val := st.2.2.1 } = _
      unfold SameRegs at hsr
      rw [hsr]
    · intro j hj
      rw [hfp j hj]
      have ho := (hc.get.2 j hj).1
      simp only [fa_ref _ ho.lt]
  · right
    refine ⟨hcap, hst, hag, ?_⟩
    generalize LeanExe.repeatWhile 16777216 (m, l, acc, 0) walkCond (walkStep fa) = st at hsp hle ⊢
    refine ⟨?_, ?_⟩
    · show EvalRegs m { st.1 with val := st.2.2.1 }
      rw [hsp]; exact ⟨rfl, rfl, rfl, rfl⟩
    · show ¬ st.1.top.toNat < st.1.cap.toNat
      have : st.1.cap = m.cap := by rw [hsp]; rfl
      rw [this]; omega

end Demos.Scheme.Refinement
