module

public import Demos.Scheme.Refinement.EvalMap

@[expose] public section

/-! The returns of `map` and `for-each` (§6.9): the value of a call of `map`'s procedure joins the
results so far in a fresh pair, and the next call follows on the cars of the lists, or the list
of the results when every list has ended; `for-each` drops the value. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

theorem KontRep.map_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {f : Val} {lists done : List Val} {k : List Frame}
    (hk : KontRep φ h t T w (.map f lists done :: k)) :
    ∃ i l, FrameAt h t w i E_MAP l ∧ ValRep φ h t T (h[i]!).b f ∧ ArgList φ h t T (h[i]!).c lists ∧
      ArgList φ h t T (h[i]!).d done.reverse ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | map hf hv hl hd hk => exact ⟨_, _, hf, hv, hl, hd, hk⟩

theorem KontRep.forEach_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {f : Val} {lists : List Val} {k : List Frame}
    (hk : KontRep φ h t T w (.forEach f lists :: k)) :
    ∃ i l, FrameAt h t w i E_FOREACH l ∧ ValRep φ h t T (h[i]!).b f ∧
      ArgList φ h t T (h[i]!).c lists ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | forEach hf hv hl hk => exact ⟨_, _, hf, hv, hl, hk⟩

/-- The return of a call of `map`'s procedure: the value joins the results, and the next call
follows (§6.9). -/
theorem ret_map (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v f : Val}
    {lists done : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.map f lists done :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.map f lists done :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.map f lists done :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, lf, hf, hfv, hl, hd, hk⟩ := hkr.map_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hm := he.inv
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  have hstep : returnStep m =
      mapNext (allocSlot { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
        (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0) (m.heap[i]!).b (m.heap[i]!).c
        (allocSlot { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
          (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0).val true := by
    unfold returnStep
    simp only [hne, hslot, hsub, locOf, show (E_MAP == E_FN) = false from rfl,
      show (E_MAP == E_ARG) = false from rfl, show (E_MAP == E_TOP) = false from rfl,
      show (E_MAP == E_TOPC) = false from rfl, show (E_MAP == E_IF) = false from rfl,
      show (E_MAP == E_SEQ) = false from rfl, show (E_MAP == E_LSET) = false from rfl,
      show (E_MAP == E_GSET) = false from rfl, show (E_MAP == E_GDEF) = false from rfl,
      beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ite_false, ite_true]
  rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
    (.ret v (.map f lists done :: k) s) =
      Demos.Scheme.Semantics.mapNext f lists (done ++ [v]) k s from rfl]
  have hcost : stepCost pc (.ret v (.map f lists done :: k) s) =
      8 * (lists.length + done.length + 2) := rfl
  let m0 : Machine := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
  have hx0 : Ext m m0 := (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  have hr0 : room m0 = room m := rfl
  by_cases h1 : 0 < room m0
  · have hxa := Ext.alloc hx0.inv hx0.live (m := m0) h1 (kind := mkKind K_PAIR 0 0) (by decide)
      m.val (m.heap[i]!).d 0 0
    have hs1 : (allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0).heap[Fresh m0 0]! =
        ⟨mkKind K_PAIR 0 0, m.val, (m.heap[i]!).d, 0, 0⟩ := by
      rw [allocSlot_get hx0.inv h1, if_pos rfl]
    have hv1 : (allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0).val = ref (Fresh m0 0) :=
      allocSlot_val hx0.inv h1 _ _ _ _ _
    have hk1 : (allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0).k = (m.heap[i]!).a :=
      (allocSlot_regs hx0.inv h1 _ _ _ _ _).2.2.2
    have ht1 : Fresh m0 0 < (allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0).top.toNat :=
      fresh_lt_allocSlot_top hx0.inv h1 _ _ _ _ _
    have hr1 : room (allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0) = room m0 - 1 :=
      allocSlot_room hx0.inv h1 _ _ _ _ _
    generalize allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0 = m1
      at hxa hs1 hv1 hk1 ht1 hr1 ⊢
    have hx1 := hx0.trans hxa
    have hd1 : ArgList φ m1.heap m1.top.toNat T m1.val (done ++ [v]).reverse := by
      rw [hv1, show (done ++ [v]).reverse = v :: done.reverse by simp]
      refine ArgList.fresh he.map (fresh_pos hx0.inv 0) (fresh_not_used hx0.inv 0) ht1
        (fresh_lt24 hx0.inv h1)
        (by rw [hs1]; show kindByte (mkKind K_PAIR 0 0) = K_PAIR; decide) ?_ ?_
      · rw [hs1]; exact hx1.val hT hv
      · rw [hs1]; exact hx1.args hT hd
    have := mapNext_spec (pc := pc) (c := .ret v (.map f lists done :: k) s) true hT hx1
      (hx1.evalOk hT he) (hx1.val hT hfv) (hx1.args hT hl) hd1 (fun h => nomatch h)
      (by rw [hk1]; exact hx1.kont hT hk)
      (by rw [hr1, hcost, List.length_append, List.length_singleton, hr0]; rw [hr0] at h1; omega)
    simpa using this
  · have hf1 : allocSlot m0 (mkKind K_PAIR 0 0) m.val (m.heap[i]!).d 0 0 =
        { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
      rw [allocSlot_full hx0.inv (by omega), fail_eq hx0.live]
    rw [hf1]
    let mf : Machine := { m0 with status := S_SPACE, detail := 0, mode := DONE }
    obtain ⟨hh, hs, hr⟩ := mapNext_failed (m1 := mf) (hx0.inv.of_eq rfl rfl rfl rfl rfl rfl)
      (show S_SPACE ≠ 0 by decide) (by show room m0 = 0; omega)
      (m.heap[i]!).b (m.heap[i]!).c m.val true
    exact stepEnd_space (fun x _ => by rw [hh]) hs hr
      (by rw [hcost]; rw [hr0] at h1; omega)

/-- The return of a call of `for-each`'s procedure: the next call follows (§6.9). -/
theorem ret_forEach (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v f : Val}
    {lists : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.forEach f lists :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.forEach f lists :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.forEach f lists :: k) s)) := by
  obtain ⟨hmode, _, hkr, he⟩ := hc
  obtain ⟨i, lf, hf, hfv, hl, hk⟩ := hkr.forEach_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hm := he.inv
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  have hstep : returnStep m =
      mapNext { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } (m.heap[i]!).b
        (m.heap[i]!).c NILV false := by
    unfold returnStep
    simp only [hne, hslot, hsub, locOf, show (E_FOREACH == E_FN) = false from rfl,
      show (E_FOREACH == E_ARG) = false from rfl, show (E_FOREACH == E_TOP) = false from rfl,
      show (E_FOREACH == E_TOPC) = false from rfl, show (E_FOREACH == E_IF) = false from rfl,
      show (E_FOREACH == E_SEQ) = false from rfl, show (E_FOREACH == E_LSET) = false from rfl,
      show (E_FOREACH == E_GSET) = false from rfl, show (E_FOREACH == E_GDEF) = false from rfl,
      show (E_FOREACH == E_MAP) = false from rfl, beq_self_eq_true, Bool.or_false,
      Bool.false_eq_true, ite_false, ite_true]
  rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
    (.ret v (.forEach f lists :: k) s) = Demos.Scheme.Semantics.forEachNext f lists k s from rfl]
  have hx0 : Ext m { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } :=
    (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  have := mapNext_spec (pc := pc) (c := .ret v (.forEach f lists :: k) s) (done := [])
    false hT hx0 (hx0.evalOk hT he) (hx0.val hT hfv) (hx0.args hT hl) .nil (fun _ => rfl)
    (hx0.kont hT hk)
    (by show room m + _ + 0 + 1 ≤ room m + 8 * (lists.length + 2); omega)
  simpa using this

end Demos.Scheme.Refinement
