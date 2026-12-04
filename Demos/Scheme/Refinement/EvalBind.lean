module

public import Demos.Scheme.Refinement.EvalIter

@[expose] public section

/-! The reference's bindings in closed form, and the machine's counted walks.

`bindArgs_closed` states the environment and the store of a call: the fixed variables bound to the
next locations in order, then the rest list and its location.  `loopWalk_spec` states the
machine's walks of `applyClosure`, counted loops that allocate one slot of a given kind for each
pair they pass, at the slots of the next allocations. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Bindings of the reference -/

/-- The environment of a call from location `L`: the fixed variables bound to `L`, `L + 1`, and so
on, then the rest variable to the location after the rest list. -/
def bindEnv (L : Nat) : List Var → Option Var → List Val → Env → Env
  | [], none, _, ρ => ρ
  | [], some r, vs, ρ => (r, L + 2 * vs.length) :: ρ
  | x :: xs, r, _ :: vs, ρ => (x, L) :: bindEnv (L + 1) xs r vs ρ
  | _ :: _, _, [], ρ => ρ

/-- The values that a call appends to the store: the arguments of the fixed variables, then the
rest list and the list itself. -/
def bindCells (L : Nat) : List Var → Option Var → List Val → List Val
  | [], none, _ => []
  | [], some _, vs => cellsOf L vs .nil ++ [pairVal L .nil vs.length]
  | _ :: xs, r, v :: vs => v :: bindCells (L + 1) xs r vs
  | _ :: _, _, [] => []

/-- The number of arguments fits the formals. -/
def ArityFits (fs : List Var) (r : Option Var) (n : Nat) : Prop :=
  (r = none ∧ n = fs.length) ∨ (r.isSome ∧ fs.length ≤ n)

theorem bindArgs_closed : ∀ (fs : List Var) (r : Option Var) (vs : List Val) (ρ : Env)
    (s : State), ArityFits fs r vs.length →
    Demos.Scheme.Semantics.bindArgs fs r vs ρ s =
      some (bindEnv s.store.length fs r vs ρ,
        { s with store := s.store ++ bindCells s.store.length fs r vs })
  | [], none, vs, ρ, s, h => by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · cases vs with
      | nil => simp [Demos.Scheme.Semantics.bindArgs, bindEnv, bindCells]
      | cons _ _ => simp at h
    · simp at h
  | [], some r, vs, ρ, s, _ => by
    simp only [Demos.Scheme.Semantics.bindArgs, State.list, listTail_closed, State.alloc,
      bindEnv, bindCells, List.length_append, cellsOf_length, List.append_assoc]
  | x :: xs, r, v :: vs, ρ, s, h => by
    have h' : ArityFits xs r vs.length := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by simp at h2; omega⟩
      · exact Or.inr ⟨h1, by simp at h2; omega⟩
    simp only [Demos.Scheme.Semantics.bindArgs, State.alloc]
    rw [bindArgs_closed xs r vs ρ _ h']
    simp [bindEnv, bindCells, List.append_assoc]
  | x :: xs, r, [], ρ, s, h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

theorem bindArgs_none : ∀ (fs : List Var) (r : Option Var) (vs : List Val) (ρ : Env)
    (s : State), ¬ ArityFits fs r vs.length → Demos.Scheme.Semantics.bindArgs fs r vs ρ s = none
  | [], none, [], _, _, h => absurd (Or.inl ⟨rfl, rfl⟩) h
  | [], none, _ :: _, _, _, _ => rfl
  | [], some _, vs, _, _, h => absurd (Or.inr ⟨rfl, by simp⟩) h
  | x :: xs, r, v :: vs, ρ, s, h => by
    have h' : ¬ ArityFits xs r vs.length := fun hf => h (by
      rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by simp; omega⟩
      · exact Or.inr ⟨h1, by simp; omega⟩)
    simp only [Demos.Scheme.Semantics.bindArgs, State.alloc]
    rw [bindArgs_none xs r vs ρ _ h']; rfl
  | _ :: _, _, [], _, _, _ => rfl

/-! ## Counted walks -/

/-- The first `n` allocations from `m` hold fresh slots of kind `kd` in their order: the slot of
the `j`-th holds `w j` in field `a` and refers to the slot before it in field `b`, the first to
`acc`. -/
def FreshK (kd : UInt64) (h : Array Slot) (m : Machine) (acc : UInt64) (n : Nat)
    (w : Nat → UInt64) : Prop :=
  ∀ j < n, h[Fresh m j]! = ⟨kd, w j, if j = 0 then acc else ref (Fresh m (j - 1)), 0, 0⟩

/-- One step of the counted walks of `applyClosure`: a fresh slot of kind `kd` holding the car of
the current pair and the slot before it. -/
def loopStep (kd : UInt64) (s : Machine × UInt64 × UInt64) : Machine × UInt64 × UInt64 :=
  let m := allocSlot s.1 kd (fa s.1.heap s.2.1) s.2.2 0 0
  (m, fb s.1.heap s.2.1, m.val)

/-- A counted walk of `K` steps along a chain of at least `K` pairs allocates `K` fresh slots at
the next `K` allocations' slots, or runs out of space when fewer slots are free. -/
theorem loopWalk_spec (kd : UInt64) (hkd : Plain (kindByte kd)) {m : Machine} (hm : Inv m)
    (hl : m.status = 0) {l acc : UInt64} {is : List Nat} (hc : Chain m.heap m.top.toNat l is)
    {K : UInt64} (hK : K.toNat ≤ is.length) (hkm : kd &&& MARKED = 0 := by decide)
    (hkf : kindByte kd ≠ K_FRAME := by decide) :
    let st := LeanExe.loop K (m, l, acc) fun _ s => loopStep kd s
    (K.toNat ≤ room m ∧ Ext m st.1 ∧ Allocs m st.1 K.toNat ∧ SameRegs m st.1 ∧
      FreshK kd st.1.heap m acc K.toNat (fun j => (m.heap[is[j]!]!).a) ∧
      st.2.1 = chainWord is K.toNat ∧ st.2.2 = freshHead m acc K.toNat) ∨
    (room m < K.toNat ∧ st.1.status = S_SPACE ∧
      (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧ Inv st.1 ∧
      room st.1 = 0 ∧ st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree) := by
  intro st
  let slotq : Nat → Slot := fun q =>
    ⟨kd, (m.heap[is[q]!]!).a, if q = 0 then acc else ref (Fresh m (q - 1)), 0, 0⟩
  let P : Nat → Machine × UInt64 × UInt64 → Prop := fun j st =>
    (st.2.1 = chainWord is j ∧ Allocs m st.1 j ∧ Inv st.1 ∧
        (∃ H T V F N, st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N }) ∧
        (∀ q < j, st.1.heap[Fresh m q]! = slotq q) ∧ st.2.2 = freshHead m acc j) ∨
    (room m < K.toNat ∧ st.1.status = S_SPACE ∧
        (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧ Inv st.1 ∧
        room st.1 = 0 ∧ st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree)
  have h0 : P 0 (m, l, acc) :=
    Or.inl ⟨hc.get.1, Allocs.refl m, hm, ⟨m.heap, m.top, m.val, m.free, m.nfree, rfl⟩,
      fun q hq => absurd hq (by omega), rfl⟩
  have hs : ∀ j s, j < K.toNat → P j s → P (j + 1) (loopStep kd s) := by
    rintro j ⟨M, w, a⟩ hjK
      (⟨hw, hA, hMi, ⟨H, T, V, F, N, hMe⟩, hq, ha⟩ | ⟨hlt, hst, hag, hinv, hr0, hsp⟩)
    · simp only at hw ha hA hMi hMe hq
      subst hw ha
      have hMs : M.status = 0 := by rw [hMe]; exact hl
      have hagM : ∀ x, Used m.heap m.top.toNat x → M.heap[x]! = m.heap[x]! :=
        fun x hx => hA.used hm hx
      have hj : j < is.length := by omega
      obtain ⟨ho, hkp, hnext⟩ := hc.get.2 j hj
      have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hj]
      have hi61 : is[j]! < 2 ^ 61 := ho.lt
      have hiu : Used m.heap m.top.toNat is[j]! := ho.used (by rw [hkp]; decide)
      have hfa : fa M.heap (chainWord is j) = (m.heap[is[j]!]!).a := by
        rw [hcw, fa_ref _ hi61, hagM _ hiu]
      have hfb : fb M.heap (chainWord is j) = chainWord is (j + 1) := by
        rw [hcw, fb_ref _ hi61, hagM _ hiu, hnext]
      by_cases hr : 0 < room M
      · left
        have hF : Fresh M 0 = Fresh m j := by rw [hA.fresh 0, Nat.zero_add]
        refine ⟨hfb, hA.step hMi hr _ _ _ _ _, allocSlot_inv hMi hkm _ _ _ _, ?_, ?_, ?_⟩
        · subst hMe
          exact ⟨_, _, _, _, _, allocSlot_ok hMi hr _ _ _ _ _⟩
        · intro q hq'
          show (allocSlot M kd (fa M.heap (chainWord is j)) (freshHead m acc j) 0 0).heap[
            Fresh m q]! = slotq q
          rw [allocSlot_get hMi hr, hF]
          by_cases e : q = j
          · subst e; rw [if_pos rfl, hfa]; rfl
          · rw [if_neg (fun h' => e (fresh_inj hm h')), hq q (by omega)]
        · show (allocSlot M kd (fa M.heap (chainWord is j)) (freshHead m acc j) 0 0).val = _
          rw [allocSlot_val hMi hr, hF]
          unfold freshHead; rw [if_neg (show ¬ (j + 1 = 0) by omega)]; rfl
      · right
        have hr0 : room M = 0 := by omega
        have hfl : allocSlot M kd (fa M.heap (chainWord is j)) (freshHead m acc j) 0 0 =
            { M with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hMi hr0, fail_of_zero hMs]
        refine ⟨by have := hA.spent; omega, ?_, ?_, allocSlot_full_inv hMi hr0 _ _ _ _ _, ?_, ?_⟩
        · show (allocSlot M kd _ _ 0 0).status = S_SPACE
          rw [hfl]
        · intro x hx
          show (allocSlot M kd _ _ 0 0).heap[x]! = _
          rw [hfl]; exact hagM x hx
        · show room (allocSlot M kd _ _ 0 0) = 0
          rw [hfl]; exact hr0
        · have hsp : ∀ X : Machine, X = { M with status := S_SPACE, detail := 0, mode := DONE } →
              X = spaceOf m X.heap X.top X.val X.free X.nfree := by
            intro X hX; subst hX; subst hMe; rfl
          exact hsp _ hfl
    · right
      simp only at hst hag hinv hr0 hsp
      have hfl : allocSlot M kd (fa M.heap w) a 0 0 = M := by
        rw [allocSlot_full hinv hr0, fail_of_status (by rw [hst]; decide)]
      refine ⟨hlt, ?_, ?_, ?_, ?_, ?_⟩
      · show (allocSlot M kd _ _ 0 0).status = S_SPACE
        rw [hfl]; exact hst
      · intro x hx
        show (allocSlot M kd _ _ 0 0).heap[x]! = _
        rw [hfl]; exact hag x hx
      · show Inv (allocSlot M kd _ _ 0 0)
        rw [hfl]; exact hinv
      · show room (allocSlot M kd _ _ 0 0) = 0
        rw [hfl]; exact hr0
      · have hsp' : ∀ X : Machine, X = M → X = spaceOf m X.heap X.top X.val X.free X.nfree := by
          intro X hX; subst hX; exact hsp
        exact hsp' _ hfl
  have hfin := LeanExe.Dialect.loop_induction (n := K) (f := fun _ s => loopStep kd s) P h0
    (fun j s hj hP => hs j s hj hP)
  rcases hfin with ⟨hw, hA, hinv, ⟨H, T, V, F, N, hst⟩, hq, ha⟩ | hF
  · left
    have hst1 : st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N } := hst
    have hs0 : st.1.status = 0 := by rw [hst1]; exact hl
    refine ⟨by have := hA.spent; omega, ?_, hA, by rw [hst1]; rfl, hq, hw, ha⟩
    exact hA.ext hm hinv hs0 (by rw [hst1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [hst1])
      (fun q hq' => by rw [hq q hq']; exact hkd) (fun q hq' => by rw [hq q hq']; exact hkf)
  · right; exact hF

/-! ## Bodies after allocations -/

/-- The evaluation of a body from a machine `M` that extends the step's start `m`, with a map that
grew by places on new slots: `enterBody_end` for a step that allocated before it. -/
theorem enterBody_ext {pc : Prim → List Val → State → Nat} {T : TopRel} {φ φ' : LocMap}
    {m M : Machine} {c : Config} {body env : UInt64} {cmds : List Expr} {last : Expr} {ρ : Env}
    {k : List Frame} {s : State} (hT : T.Stable) (hx : Ext m M)
    (hg : Grows φ φ' m.heap m.top.toNat) (hlm : ChunkLinks m.heap m.top.toNat)
    (he : EvalOk φ' T M s)
    (hb : RunChain φ' M.heap M.top.toNat (ρ.map Prod.fst) body (cmds ++ [last]))
    (henv : EnvRep φ' M.heap M.top.toNat env ρ) (hk : KontRep φ' M.heap M.top.toNat T M.k k)
    (hcost : room m + 1 ≤ room M + stepCost pc c) :
    StepEnd pc T φ m (enterBody M body env) c
      (Demos.Scheme.Semantics.enterBody cmds last ρ k s) := by
  obtain ⟨N, hN, hch⟩ := hb
  have hM := hx.inv
  cases cmds with
  | nil =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.1; omega
    have hnone : fb M.heap body = NONE := by rw [hatj.1, fb_ref _ hj61]; exact hrest.nil_inv
    have hstep : enterBody M body env =
        { M with x := (M.heap[j]!).a, env := env, mode := EVAL } := by
      unfold enterBody; simp only [hnone, beq_self_eq_true, ite_true]
      rw [hatj.1, fa_ref _ hj61]
    rw [hstep]
    exact stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg hlm
      ⟨rfl, ⟨N, hN, hcj⟩, henv, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
      (by show room m ≤ room M + _; omega)
  | cons c₀ cs =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.1; omega
    have hne : (fb M.heap body == NONE) = false := by
      rw [hatj.1, fb_ref _ hj61, beq_eq_false_iff_ne]; exact hrest.ne_none (by simp)
    have hfb : fb M.heap body = (M.heap[j]!).b := by rw [hatj.1, fb_ref _ hj61]
    by_cases h : 0 < room M
    · obtain ⟨hxa, hs1, hk1, hFt, hr1, -⟩ :=
        pushFrameN_spec hM hx.live h E_SEQ M.loc (fb M.heap body) env 0 (by decide)
      have hju : Used M.heap M.top.toNat j := hatj.used hN
      have hfa : fa (pushFrameN M E_SEQ M.loc (fb M.heap body) env 0).heap body =
          (M.heap[j]!).a := by
        have e := hxa.agree _ hju
        generalize (pushFrameN M E_SEQ M.loc (fb M.heap body) env 0).heap = H at e ⊢
        rw [hatj.1, fa_ref _ hj61, e]
      have hstep : enterBody M body env =
          { pushFrameN M E_SEQ M.loc (fb M.heap body) env 0 with
            x := (M.heap[j]!).a, env := env, mode := EVAL } := by
        unfold enterBody
        simp only [hne, Bool.false_eq_true, ite_false]
        rw [hfa]
      rw [hstep]
      generalize pushFrameN M E_SEQ M.loc (fb M.heap body) env 0 = M2 at hxa hs1 hk1 hFt hr1 ⊢
      have hx2 : Ext m { M2 with x := (M.heap[j]!).a, env := env, mode := EVAL } :=
        (hx.trans hxa).congr rfl rfl rfl rfl rfl rfl rfl rfl
      have hxM : Ext M { M2 with x := (M.heap[j]!).a, env := env, mode := EVAL } :=
        hxa.congr rfl rfl rfl rfl rfl rfl rfl rfl
      refine stepEnd_grow hx2 hg hlm ⟨rfl, hxM.code ⟨N, hN, hcj⟩, hxM.env henv, ?_,
        hxM.evalOk hT he⟩ (by show room m ≤ room M2 + _; omega)
      show KontRep φ' M2.heap M2.top.toNat T M2.k _
      rw [hk1]
      refine .seq ⟨⟨rfl, fresh_pos hM 0, hFt, fresh_lt24 hM h⟩, by rw [hs1]⟩ ?_ ?_ ?_
      · rw [hs1]; show RunChain φ' M2.heap M2.top.toNat _ (fb M.heap body) _
        rw [hfb]; exact hxa.chain ⟨N, hN, hrest⟩
      · rw [hs1]; exact hxa.env henv
      · rw [hs1]; exact hxa.kont hT hk
    · have hstep : enterBody M body env =
          { M with
            status := S_SPACE
            detail := 0
            mode := EVAL
            k := M.val
            x := fa M.heap body
            env := env } := by
        unfold enterBody
        simp only [hne, Bool.false_eq_true, ite_false]
        simp only [pushFrameN, allocSlot_full hM (by omega), fail_eq hx.live]
      rw [hstep]
      exact stepEnd_space (fun i hi => hx.agree i hi) rfl hx.regs (by omega)

end Demos.Scheme.Refinement
