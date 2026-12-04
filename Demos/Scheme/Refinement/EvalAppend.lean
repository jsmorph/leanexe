module

public import Demos.Scheme.Refinement.EvalStep

@[expose] public section

/-! `append` (§6.3): fresh copies of the lists before the last argument, which the result shares.
The machine copies each list in two walks, first into a fresh list in reverse order, which no
location names, and then from that list onto the result so far, so the pairs of the result come in
the order of the reference's `listTail`, from the last element of the last copied list. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

theorem reverseOnto_failed {M : Machine} (hs : M.status ≠ 0) (l acc : UInt64) :
    reverseOnto M l acc = { M with val := acc } := by
  rw [reverseOnto_eq]
  simp (disch := (apply walkCond_of_status; simpa using hs)) only [repeatWhile_stop0]

/-- One list of `append`: a copy of the list `Y` at the chain of `L` onto the result so far `acc`,
in `2 n` slots of the next allocations, or out of space. -/
theorem copyOnto_spec {φ : LocMap} {T : TopRel} {M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T M s) {L acc : UInt64} {tv : Val} {is : List Nat} {Y : List Val}
    (hacc : ValRep φ M.heap M.top.toNat T acc tv) (hch : Chain M.heap M.top.toNat L is)
    (hcars : List.Forall₂ (fun i v => ValRep φ M.heap M.top.toNat T (M.heap[i]!).a v) is Y) :
    let M2 := reverseOnto (reverseOnto M L NILV) (reverseOnto M L NILV).val acc
    (Ext M M2 ∧ room M2 + 2 * Y.length = room M ∧ M2.k = M.k ∧
      ∃ φ', Grows φ φ' M.heap M.top.toNat ∧ EvalOk φ' T M2 (s.listTail Y tv).2 ∧
        ValRep φ' M2.heap M2.top.toNat T M2.val (s.listTail Y tv).1) ∨
    (M2.status = S_SPACE ∧ (∀ x, Used M.heap M.top.toNat x → M2.heap[x]! = M.heap[x]!) ∧
      EvalRegs M M2 ∧ room M < 2 * Y.length) := by
  intro M2
  have hm := he.inv
  have hlen : is.length = Y.length := hcars.length_eq
  rcases reverseOnto_spec hm he.live hch (acc := NILV) with
    ⟨h1, hx1, hA1, hsr1, hfp1, hhead1⟩ | ⟨hcap1, hst1, hag1, hr1, _, _⟩
  · have hM2 : M2 = reverseOnto (reverseOnto M L NILV) (reverseOnto M L NILV).val acc := rfl
    generalize reverseOnto M L NILV = M1 at hx1 hA1 hsr1 hfp1 hhead1 hM2
    have hchT := Chain.ofFresh hm is.length hfp1 h1 M1.top.toNat hA1.lt
    rw [← hhead1] at hchT
    have he1 := hx1.evalOk hT he
    rcases reverseOnto_spec hx1.inv hx1.live hchT (acc := acc) with
      ⟨h2, hx2, hA2, hsr2, hfp2, hhead2⟩ | ⟨hcap2, hst2, hag2, hr2, _, _⟩
    · rw [← hM2] at hx2 hA2 hsr2 hfp2 hhead2
      rw [freshSlots_length] at h2 hA2 hfp2 hhead2
      have hv : ∀ j < Y.reverse.length, ValRep φ M1.heap M1.top.toNat T
          ((fun j => (M1.heap[(freshSlots M is.length)[j]!]!).a) j) Y.reverse[j]! := by
        intro j hj
        rw [List.length_reverse] at hj
        simp only
        rw [freshSlots_get (by omega), hfp1 _ (by omega)]
        show ValRep _ _ _ T (M.heap[is[is.length - 1 - j]!]!).a _
        rw [getElem!_reverse_lt (by omega)]
        have := Forall₂.get hcars (is.length - 1 - j) (by omega)
        rw [show is.length - 1 - j = Y.length - 1 - j by omega] at this ⊢
        exact hx1.val hT this
      obtain ⟨φ', hg, he2, hr2⟩ := he1.ofFresh hT (hx1.val hT hacc) Y.reverse hx2
        (by rw [List.length_reverse, ← hlen]; exact h2)
        (fun j hj => hA2.lt j (by rw [List.length_reverse, ← hlen] at hj; exact hj))
        (by rw [List.length_reverse, ← hlen]; exact hfp2) hv
      rw [List.reverse_reverse] at he2 hr2
      refine Or.inl ⟨hx1.trans hx2, by have := hA1.spent; have := hA2.spent; omega, ?_, φ',
        Grows.of_ext hx1 hg, he2,
        by rw [hhead2]; rw [List.length_reverse, ← hlen] at hr2; exact hr2⟩
      rw [hsr2, hsr1]
    · rw [← hM2] at hst2 hag2 hr2
      rw [freshSlots_length] at hcap2
      refine Or.inr ⟨hst2, fun x hx => by rw [hag2 x (hx1.used hx), hx1.agree x hx],
        ⟨hr2.1.trans hx1.regs.1, hr2.2.1.trans hx1.regs.2.1, hr2.2.2.1.trans hx1.regs.2.2.1,
          hr2.2.2.2.trans hx1.regs.2.2.2⟩, by have := hA1.spent; omega⟩
  · have hs1 : (reverseOnto M L NILV).status ≠ 0 := by rw [hst1]; decide
    have hM2 : M2 = { reverseOnto M L NILV with val := acc } := reverseOnto_failed hs1 _ _
    rw [hM2]
    exact Or.inr ⟨hst1, hag1, hr1, by omega⟩

/-! ## The reference's result -/

theorem listTail_append (s : State) : ∀ (A B : List Val) (t : Val),
    s.listTail (A ++ B) t = (s.listTail B t).2.listTail A (s.listTail B t).1
  | [], _, _ => rfl
  | a :: A, B, t => by
    show (s.listTail (A ++ B) t).2.cons a (s.listTail (A ++ B) t).1 true = _
    rw [listTail_append s A B t]; rfl

/-- The results of copying the lists `Ys` in order onto the result so far. -/
def appendFold (Ys : List (List Val)) (acc : Val × State) : Val × State :=
  Ys.foldl (fun a Y => a.2.listTail Y a.1) acc

theorem listTail_flatten : ∀ (Xs : List (List Val)) (t : Val) (s : State),
    s.listTail Xs.flatten t = appendFold Xs.reverse (t, s)
  | [], _, _ => rfl
  | X :: Xs, t, s => by
    rw [List.flatten_cons, listTail_append, listTail_flatten Xs t s, List.reverse_cons]
    unfold appendFold
    rw [List.foldl_append]
    rfl

theorem appendFold_succ (Ys : List (List Val)) (acc : Val × State) {j : Nat} (hj : j < Ys.length) :
    appendFold (Ys.take (j + 1)) acc =
      (appendFold (Ys.take j) acc).2.listTail Ys[j]! (appendFold (Ys.take j) acc).1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, appendFold,
    List.foldl_append, getElem!_pos Ys j hj]
  rfl

theorem mapM_some {f : Val → Option (List Val)} : ∀ l : List Val, (∀ v ∈ l, (f v).isSome) →
    l.mapM f = some (l.map fun v => (f v).getD [])
  | [], _ => rfl
  | v :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h v List.mem_cons_self)
    rw [List.mapM_cons, hy, mapM_some l (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    simp [hy]

theorem mapM_none {f : Val → Option (List Val)} : ∀ l : List Val, (∃ v ∈ l, f v = none) →
    l.mapM f = none
  | [], h => by simp at h
  | v :: l, h => by
    rw [List.mapM_cons]
    cases hv : f v with
    | none => rfl
    | some y =>
      have : ∃ w ∈ l, f w = none := by
        obtain ⟨w, hw, hn⟩ := h
        rcases List.mem_cons.mp hw with e | hw'
        · subst e; rw [hv] at hn; cases hn
        · exact ⟨w, hw', hn⟩
      simp [mapM_none l this]

/-! ## `append` -/

/-- The cars of a chain keep representing their values in an arena that agrees on the slots in
use. -/
theorem cars_lift {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel} {l : UInt64}
    {is : List Nat} (hc : Chain h t l is) (hag : ∀ i, Used h t i → h'[i]! = h[i]!)
    (hv : ∀ w v, ValRep φ h t T w v → ValRep φ' h' t' T w v) :
    ∀ {xs : List Val}, List.Forall₂ (fun i v => ValRep φ h t T (h[i]!).a v) is xs →
      List.Forall₂ (fun i v => ValRep φ' h' t' T (h'[i]!).a v) is xs := by
  induction hc with
  | nil => intro xs hf; cases hf; exact .nil
  | cons ho hk _ ih =>
    intro xs hf
    cases hf with
    | cons h1 h2 =>
      exact .cons (by rw [hag _ (ho.used (by rw [hk]; decide))]; exact hv _ _ h1) (ih h2)

theorem sum_take_succ (Ys : List (List Val)) {j : Nat} (hj : j < Ys.length) :
    ((Ys.take (j + 1)).map List.length).sum = ((Ys.take j).map List.length).sum + Ys[j]!.length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append, getElem!_pos Ys j hj]
  simp

theorem sum_take_le (Ys : List (List Val)) (j : Nat) :
    ((Ys.take j).map List.length).sum ≤ (Ys.map List.length).sum := by
  conv => rhs; rw [← List.take_append_drop j Ys]
  rw [List.map_append, List.sum_append]; omega

theorem Ext.valG {φ φ' : LocMap} {T : TopRel} {m m' : Machine} (hT : T.Stable) (hx : Ext m m')
    (hg : Grows φ φ' m.heap m.top.toNat) {w : UInt64} {v : Val}
    (hv : ValRep φ m.heap m.top.toNat T w v) : ValRep φ' m'.heap m'.top.toNat T w v :=
  hv.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep φ') hg hx.top hr) (hx.keep φ') hg hx.top

theorem elems_length (s : State) (v : Val) :
    ((s.elems? v).map List.length).getD 0 = ((s.elems? v).getD []).length := by
  cases s.elems? v <;> rfl

/-- `append` (§6.3) returns fresh copies of the lists before its last argument, followed by the
last argument, and signals an error of type when one of those lists is not proper. -/
theorem append_sim : SimpleSim .append := by
  intro pc T φ m tag vs k s hT he hk ha hn hlen _
  have hm := he.inv
  show StepEnd pc T φ m (appendLists m) _ (simpleRes .append vs k s)
  unfold appendLists
  rcases hrev : vs.reverse with _ | ⟨last, fr⟩
  · have hv0 : vs = [] := List.reverse_eq_nil_iff.mp hrev
    subst hv0
    have href : simpleRes .append [] k s = .ret .nil k s := rfl
    have h0 : (UInt64.ofNat ([] : List Val).length == 0) = true := rfl
    rw [href, hn, if_pos h0]
    exact stepEnd_ret hk he .nil
  · have hvl : vs.length = fr.length + 1 := by
      rw [← List.length_reverse, hrev]; rfl
    have hn0 : (m.nargs == 0) = false := by
      rw [hn, beq_eq_false_iff_ne]; intro e
      have h1 := congrArg UInt64.toNat e
      have h2 : (UInt64.ofNat vs.length).toNat = vs.length :=
        UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
      have h3 : (0 : UInt64).toNat = 0 := rfl
      omega
    simp only [hn0, Bool.false_eq_true, ite_false]
    rw [hrev] at ha
    generalize hwa : m.args = wa at ha
    cases ha with
    | @cons _ pA _ _ hoA _ _ hlast hfr =>
    have hfa : fa m.heap wa = (m.heap[pA]!).a := by rw [hoA.1, fa_ref _ hoA.lt]
    have hfb : fb m.heap wa = (m.heap[pA]!).b := by rw [hoA.1, fb_ref _ hoA.lt]
    rw [hfa, hfb]
    obtain ⟨isF, hchF, hcarsF⟩ := hfr.chain
    have hnf : isF.length = fr.length := hcarsF.length_eq
    have hnf24 := hchF.length_lt
    have hprop : ∀ (i : Nat) (v : Val), ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v →
        (properLength m.heap m.cap (m.heap[i]!).a).2 = (s.elems? v).isSome := by
      intro i v hv
      have hP := hv.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
      rw [elems_eq]
      cases hq : s.pairs? v with
      | none => rw [hq] at hP; rw [hP]; rfl
      | some ps => rw [hq] at hP; obtain ⟨_, _, _, hpl⟩ := hP; rw [hpl]; rfl
    have hok := scan_chain hchF (fun w => (properLength m.heap m.cap w).2)
    rw [hok, Forall₂.all_eq (fun i v hv => hprop i v hv) hcarsF]
    by_cases hall : fr.all (fun v => (s.elems? v).isSome) = true
    swap
    · rw [Bool.not_eq_true] at hall
      rw [hall]
      have href : simpleRes .append vs k s = .fault (.error .wrongType) := by
        obtain ⟨v, hv, hvn⟩ : ∃ v ∈ fr.reverse, s.elems? v = none := by
          rw [List.all_eq_false] at hall
          obtain ⟨v, hv, hvn⟩ := hall
          exact ⟨v, List.mem_reverse.mpr hv, by simpa using hvn⟩
        simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hrev, mapM_none _ ⟨v, hv, hvn⟩]
      rw [href]
      exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    rw [hall]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    let Ys := fr.map fun v => (s.elems? v).getD []
    have hYl : Ys.length = isF.length := by simp [Ys, hnf]
    have href : simpleRes .append vs k s =
        .ret (appendFold Ys (last, s)).1 k (appendFold Ys (last, s)).2 := by
      have hall' : ∀ v ∈ fr.reverse, (s.elems? v).isSome :=
        fun v hv => List.all_eq_true.mp hall v (List.mem_reverse.mp hv)
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, hrev, mapM_some _ hall',
        listTail_flatten, List.map_reverse, List.reverse_reverse]
      rfl
    rw [href]
    have hY : ∀ q < isF.length, ∃ isL, Chain m.heap m.top.toNat (m.heap[isF[q]!]!).a isL ∧
        List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) isL Ys[q]! := by
      intro q hq
      have hv := Forall₂.get hcarsF q hq
      have hP := hv.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
      have hsome := List.all_eq_true.mp hall fr[q]!
        (by rw [getElem!_pos fr q (by omega)]; exact List.getElem_mem _)
      rw [elems_eq] at hsome
      have hYq : Ys[q]! = (s.elems? fr[q]!).getD [] := getElem!_map_lt (by omega)
      cases hq' : s.pairs? fr[q]! with
      | none => rw [hq'] at hsome; cases hsome
      | some ps =>
        rw [hq'] at hP
        obtain ⟨isL, hch, hpa, _⟩ := hP
        refine ⟨isL, hch, ?_⟩
        rw [hYq, elems_eq, hq']
        exact PairAt.cars he.store hpa
    let I : Nat → Machine × UInt64 × UInt64 → Prop := fun j st =>
      j ≤ isF.length ∧ st.2.1 = chainWord isF j ∧
      ((Ext m st.1 ∧ st.1.k = m.k ∧
          room st.1 + 2 * ((Ys.take j).map List.length).sum = room m ∧
          ∃ φj, Grows φ φj m.heap m.top.toNat ∧
            EvalOk φj T st.1 (appendFold (Ys.take j) (last, s)).2 ∧
            ValRep φj st.1.heap st.1.top.toNat T st.2.2 (appendFold (Ys.take j) (last, s)).1) ∨
       (st.1.status = S_SPACE ∧ (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧
          EvalRegs m st.1 ∧ room m < 2 * (Ys.map List.length).sum))
    have h0 : I 0 (m, (m.heap[pA]!).b, (m.heap[pA]!).a) :=
      ⟨Nat.zero_le _, hchF.get.1, Or.inl ⟨Ext.refl hm he.live, rfl, by simp,
        φ, Grows.refl φ m.heap _, he, hlast⟩⟩
    have hs : ∀ j st, j < (16777216 : UInt64).toNat → I j st →
        (st.1.status == 0 && isPair st.1.heap st.2.1) = true →
        I (j + 1) (reverseOnto (reverseOnto st.1 (fa st.1.heap st.2.1) NILV)
            (reverseOnto st.1 (fa st.1.heap st.2.1) NILV).val st.2.2,
          fb st.1.heap st.2.1,
          (reverseOnto (reverseOnto st.1 (fa st.1.heap st.2.1) NILV)
            (reverseOnto st.1 (fa st.1.heap st.2.1) NILV).val st.2.2).val) := by
      rintro j ⟨M, w, acc⟩ _ ⟨hj, hw, hS | hF⟩ hcond
      · obtain ⟨hx, hkM, htopM, φj, hg, heM, hacc⟩ := hS
        simp only at hw hcond hx hkM htopM heM hacc ⊢
        subst hw
        have hchF' := hchF.agree hx.agree hx.top
        simp only [Bool.and_eq_true] at hcond
        rw [isPair_chainWord hchF'] at hcond
        have hjn : j < isF.length := of_decide_eq_true hcond.2
        obtain ⟨hoj, hkj, hnext⟩ := hchF.get.2 j hjn
        have huj : Used m.heap m.top.toNat isF[j]! := hoj.used (by rw [hkj]; decide)
        have hl : fa M.heap (chainWord isF j) = (m.heap[isF[j]!]!).a := by
          rw [chainWord_lt hjn, fa_ref _ hoj.lt, hx.agree _ huj]
        have hnx : fb M.heap (chainWord isF j) = chainWord isF (j + 1) := by
          rw [chainWord_lt hjn, fb_ref _ hoj.lt, hx.agree _ huj, hnext]
        rw [hl, hnx]
        obtain ⟨isL, hchL, hcarsL⟩ := hY j hjn
        have hchL' := hchL.agree hx.agree hx.top
        have hcarsL' := cars_lift hchL hx.agree (fun _ _ hv => Ext.valG hT hx hg hv) hcarsL
        have hsum := sum_take_succ Ys (j := j) (by omega)
        refine ⟨by omega, rfl, ?_⟩
        rcases copyOnto_spec hT heM hacc hchL' hcarsL' with
          ⟨hx2, htop2, hk2, φ', hg', he2, hr2⟩ | ⟨hst2, hag2, hr2, hcap2⟩
        · refine Or.inl ⟨hx.trans hx2, hk2.trans hkM, by rw [hsum]; dsimp only; omega, φ',
            hg.trans hg' (fun i hi => ⟨hx.used hi, by rw [hx.agree i hi]⟩), ?_, ?_⟩
          · rw [appendFold_succ Ys _ (by omega)]; exact he2
          · rw [appendFold_succ Ys _ (by omega)]; exact hr2
        · have := sum_take_le Ys (j + 1)
          refine Or.inr ⟨hst2, fun x hx' => by rw [hag2 x (hx.used hx'), hx.agree x hx'],
            ⟨hr2.1.trans hx.regs.1, hr2.2.1.trans hx.regs.2.1, hr2.2.2.1.trans hx.regs.2.2.1,
              hr2.2.2.2.trans hx.regs.2.2.2⟩, by omega⟩
      · obtain ⟨hst, _⟩ := hF
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact absurd hcond.1 (by simp only at hst; rw [hst]; decide)
    have hstop : ∀ st, I (16777216 : UInt64).toNat st →
        (st.1.status == 0 && isPair st.1.heap st.2.1) = false := by
      intro st hI; have := hI.1; rw [show (16777216 : UInt64).toNat = 2 ^ 24 from rfl] at this
      omega
    have hcl : (Ys.map List.length).sum ≤ copyLen s .append vs := by
      have hdl : vs.dropLast = fr.reverse := by
        rw [← List.reverse_reverse vs, hrev, List.reverse_cons, List.dropLast_concat]
      have e1 : copyLen s .append vs = (fr.map (elemCount s)).sum := by
        show (if vs.dropLast.all fun v => (s.elems? v).isSome then
          (vs.dropLast.map (elemCount s)).sum else 0) = _
        rw [hdl, List.all_reverse, hall, if_pos rfl, List.map_reverse, List.sum_reverse]
      have e2 : fr.map (elemCount s) = Ys.map List.length := by
        simp only [Ys, List.map_map]
        exact List.map_congr_left (fun v _ => elems_length s v)
      exact le_of_eq (by rw [e1, e2])
    have hcost : stepCost pc (.apply (.proc tag (.prim .append)) vs k s) =
        8 * (vs.length + 1) + 4 * copyLen s .append vs + pc .append vs s := rfl
    obtain ⟨j, _, ⟨hj, hw, hS | hF⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
    · obtain ⟨hx, hkM, htopM, φj, hg, heM, hacc⟩ := hS
      generalize LeanExe.repeatWhile _ _ _ _ = st at hx hkM htopM heM hacc hw hcond ⊢
      have hchF' := hchF.agree hx.agree hx.top
      simp only [hx.live, beq_self_eq_true, Bool.true_and] at hcond
      rw [hw, isPair_chainWord hchF'] at hcond
      have hje : j = isF.length := by have := of_decide_eq_false hcond; omega
      rw [hje, ← hYl, List.take_length] at heM hacc htopM
      refine stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg he.links
        ⟨rfl, hacc, by show KontRep _ _ _ T st.1.k k; rw [hkM]; exact Ext.kontG hT hx hg hk,
          heM.of_regs _ _⟩ (by show room m ≤ room st.1 + _; rw [hcost]; omega)
    · obtain ⟨hst, hag, hr, hcap⟩ := hF
      exact stepEnd_space hag hst hr (by rw [hcost]; omega)

end Demos.Scheme.Refinement
