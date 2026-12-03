module

public import Demos.Scheme.Refinement.LiveProof

@[expose] public section

/-! The bound of lemma B between the two steps of a rule of the top level (part G8):
`liveBoundMid` proves `LiveBoundMid`.

A machine of `TopMid` before the configuration `c` is one of two.  Before the halt `.halt v s` it
represents `.ret v [] s`, whose space is that of the halt, and `liveBound` applies.  Before the
evaluation `.eval e [] (.define x :: k) s` of a definition's expression (`DefRep`), its roots are the
node `C_GDEF` in `x`, which lies in the program's slots, the environment `NONE`, and the
continuation `k`.  The cover of `.eval e [] k s`, whose space is at most that of `c`, holds the
frames of `k`, so the argument of `liveBound` applies with these roots: `live_mem_of` states it for
any configuration whose roots are words of `XW`, and `liveCount_le` counts. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

namespace LiveCover

/-! ## Configurations of one space -/

theorem rloc_of {c c' : Config} (hs : cfgState c = cfgState c')
    (hr : ∀ l ∈ cfgRoots c, l ∈ cfgRoots c') {l : Loc} (h : RLoc c l) : RLoc c' l := by
  induction h with
  | root hl => exact .root (hr _ hl)
  | step _ hst hl ih => exact .step ih (hs ▸ hst) hl

/-- Two configurations with one state, one set of roots, and one list of values outside the store
reach one set of locations, and the one of the smaller registers has the smaller space. -/
theorem space_le {c c' : Config} (hs : cfgState c = cfgState c')
    (hr : ∀ l, l ∈ cfgRoots c ↔ l ∈ cfgRoots c') (hv : cfgVals c = cfgVals c')
    (hz : cfgSize c ≤ cfgSize c') : space c ≤ space c' := by
  have hR : RLoc c = RLoc c' := funext fun l =>
    propext ⟨rloc_of hs fun l h => (hr l).mp h, rloc_of hs.symm fun l h => (hr l).mpr h⟩
  have hrl : rlocs c = rlocs c' := by unfold rlocs; rw [hR, hs]
  have hav : allVals c = allVals c' := by unfold allVals; rw [hv, hrl, hs]
  rw [space_eq, space_eq, hrl]
  unfold spellings escapes
  rw [hav]
  omega

/-! ## The live slots of a machine whose roots are explained -/

/-- Every live slot lies in the program's slots or in the cover, when the registers of the roots
are words of `XW`. -/
theorem live_mem_of {φ : LocMap} {m : Machine} {c : Config} {P ys : List Nat} {s : State}
    (C : Ctx φ m c P s) (hroots : ∀ w ∈ rootWords m, XW φ m c P w) (hpre : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) {j : Nat} (hl : Live m ys j) :
    j ∈ P ∨ j ∈ cover φ m c := by
  obtain ⟨r, hr, hreach⟩ := hl
  have h0 : SlotOk φ m c P r := by
    rcases hr with ⟨w, hw, hpt⟩ | ⟨hry, hru, hra⟩
    · exact C.xw_slot (hroots w hw) hpt
    · have hb := hpre.ys_bound r hry
      exact Or.inl ⟨C.prog.assigned r ⟨hb.1, hb.2, hru⟩ (hys r hry) hra, hb.1, hb.2, hru⟩
  have hj : SlotOk φ m c P j := by
    induction hreach with
    | refl => exact h0
    | tail _ he ih => exact C.edge_ok ih he
  rcases hj with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

open Classical in
/-- The live slots number at most the program's slots and twice the space. -/
theorem liveCount_le {φ : LocMap} {m : Machine} {c : Config} {P ys : List Nat} {s : State}
    (C : Ctx φ m c P s) (hroots : ∀ w ∈ rootWords m, XW φ m c P w) (hpre : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) :
    liveCount m ys ≤ P.length + 2 * space c := by
  have hcov := cover_length φ m c
  unfold liveCount
  refine Nat.le_trans (List.Subperm.length_le (l₂ := P ++ cover φ m c)
    (List.Nodup.subperm (List.Nodup.filter _ List.nodup_range) fun j hj => ?_)) ?_
  · have hl := of_decide_eq_true (List.mem_filter.mp hj).2
    rcases live_mem_of C hroots hpre hys hl with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  · rw [List.length_append]; omega

/-! ## The machine before the evaluation of a definition's expression -/

/-- The registers of the roots of a machine of `DefRep` are words of `XW` for the configuration
of the definition's expression above the continuation `k`. -/
theorem Ctx.defRoots {φ : LocMap} {m : Machine} {P : List Nat} {x : Sym} {e : Expr}
    {k : List Frame} {s : State} (C : Ctx φ m (.eval e [] k s) P s)
    (hd : DefRep φ TopR m x e k s) : ∀ w ∈ rootWords m, XW φ m (.eval e [] k s) P w := by
  obtain ⟨hm, ⟨N, -, htop⟩, henv, hkr, -⟩ := hd
  have ht := C.top61
  intro w hw
  rcases mem_rootWords hw with rfl | rfl | rfl | rfl | rfl
  · exact XW.kont hkr ⟨fun y hy => by unfold cover; simp only [cfgSlots] at *; simp [hy],
      fun v hv => cfgVals_mem hv, fun l hl => .root (by simp [cfgRoots, hl])⟩
  · refine xw_ite ht fun _ => XW.prog ?_
    cases htop with
    | define ha _ _ => exact C.codeAt_prog ha (by decide)
  · refine xw_ite ht fun _ => XW.prog fun j hj => ?_
    rw [henv] at hj
    exact absurd hj (no_points_none ht)
  · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
  · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)

end LiveCover

open LiveCover in
/-- The bound of lemma B at a collection between the two steps of a rule of the top level. -/
theorem liveBoundMid : LiveBoundMid := by
  intro φ m c P ys hmid hst hP hpad hend hpre hys
  rcases hmid with ⟨x, e, k, s, rfl, hd⟩ | ⟨v, s, rfl, hc⟩
  · have C : Ctx φ m (.eval e [] k s) P s := ⟨hd.2.2.2.2, rfl, hP, hpad, hend⟩
    have h1 := liveCount_le C (C.defRoots hd) hpre hys
    have h2 : space (.eval e [] k s) ≤ space (.eval e [] (.define x :: k) s) :=
      space_le rfl (fun l => by simp [cfgRoots, kontLocs, frameLocs])
        (by simp [cfgVals, kontVals, frameVals]) (by simp [cfgSize, kontSize, frameSize])
    omega
  · have h1 := liveBound φ m (.ret v [] s) P ys hc (Or.inr (Or.inl hc.1)) hst hP hpad hend hpre hys
    have h2 : space (.ret v [] s) ≤ space (.halt v s) :=
      space_le rfl (fun l => by simp [cfgRoots, kontLocs]) (by simp [cfgVals, kontVals])
        (by simp [cfgSize, kontSize])
    omega

end Demos.Scheme.Refinement
