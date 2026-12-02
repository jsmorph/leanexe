module

public import Demos.Scheme.Refinement.EvalIter

@[expose] public section

/-! The reference's fresh lists and bindings in closed form, and the machine's counted walks.

`listTail_closed` states the store after the reference's `listTail`: the pair allocated `q`-th, from
the last element, has the locations `B + 2 q` and `B + 2 q + 1`.  `bindArgs_closed` states the
environment and the store of a call: the fixed variables bound to the next locations in order,
then the rest list and its location.  `loopWalk_spec` states the machine's walks of
`applyClosure`, counted loops that allocate one slot of a given kind for each pair they pass. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Fresh lists of the reference -/

/-- The cdr of the pair allocated `q`-th from `B`: the tail for the first, and otherwise the pair
allocated before it. -/
def pairVal (B : Nat) (tv : Val) (q : Nat) : Val :=
  if q = 0 then tv else .pair (B + 2 * (q - 1)) (B + 2 * (q - 1) + 1) true

/-- The values that `listTail` appends to the store from location `B`. -/
def cellsOf (B : Nat) : List Val → Val → List Val
  | [], _ => []
  | u :: us, tv => cellsOf B us tv ++ [u, pairVal B tv us.length]

theorem cellsOf_length (B : Nat) (tv : Val) : ∀ l : List Val, (cellsOf B l tv).length = 2 * l.length
  | [] => rfl
  | u :: us => by simp [cellsOf, cellsOf_length B tv us]; omega

theorem listTail_closed (s : State) (tv : Val) : ∀ l : List Val,
    s.listTail l tv =
      (pairVal s.store.length tv l.length, { s with store := s.store ++ cellsOf s.store.length l tv })
  | [] => by simp [State.listTail, pairVal, cellsOf]
  | u :: us => by
    rw [listTail_cons, listTail_closed s tv us]
    simp only [State.cons, State.alloc, cellsOf, List.length_append, List.length_cons,
      cellsOf_length, pairVal, List.append_assoc]
    rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    simp only [List.length_nil, List.singleton_append, Nat.zero_add, Nat.add_assoc]

/-- The car and the cdr of the pair allocated `q`-th. -/
theorem cellsOf_get (B : Nat) (tv : Val) : ∀ (l : List Val) (q : Nat), q < l.length →
    (cellsOf B l tv)[2 * q]! = l[l.length - 1 - q]! ∧ (cellsOf B l tv)[2 * q + 1]! = pairVal B tv q
  | [], _, hq => absurd hq (by simp)
  | u :: us, q, hq => by
    have hlen := cellsOf_length B tv us
    by_cases hq' : q < us.length
    · obtain ⟨h1, h2⟩ := cellsOf_get B tv us q hq'
      rw [cellsOf, getElem!_pos _ (2 * q) (by simp [hlen]; omega),
        getElem!_pos _ (2 * q + 1) (by simp [hlen]; omega),
        List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        ← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega), h1, h2]
      refine ⟨?_, rfl⟩
      simp only [List.length_cons]
      rw [show us.length + 1 - 1 - q = (us.length - 1 - q) + 1 by omega]
      simp
    · have e : q = us.length := by simp at hq; omega
      subst e
      rw [cellsOf, getElem!_pos _ (2 * us.length) (by simp [hlen]),
        getElem!_pos _ (2 * us.length + 1) (by simp [hlen])]
      simp [hlen]

theorem getD_append_right {l l' : List Val} {k : Nat} (hk : k < l'.length) :
    (l ++ l').getD (l.length + k) .undefined = l'[k]! := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    getElem!_pos l' k hk, List.getElem?_eq_getElem hk]
  rfl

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

/-- The `n` slots from `t` hold fresh slots of kind `kd` in the order of their allocation: the slot
at `t + j` holds `w j` in field `a` and refers to the slot before it in field `b`, the first to
`acc`. -/
def FreshK (kd : UInt64) (h : Array Slot) (t : Nat) (acc : UInt64) (n : Nat) (w : Nat → UInt64) :
    Prop :=
  ∀ j < n, h[t + j]! = ⟨kd, w j, if j = 0 then acc else ref (t + j - 1), 0, 0⟩

/-- One step of the counted walks of `applyClosure`: a fresh slot of kind `kd` holding the car of
the current pair and the slot before it. -/
def loopStep (kd : UInt64) (s : Machine × UInt64 × UInt64) : Machine × UInt64 × UInt64 :=
  let m := allocSlot s.1 kd (fa s.1.heap s.2.1) s.2.2 0 0
  (m, fb s.1.heap s.2.1, m.val)

/-- A counted walk of `K` steps along a chain of at least `K` pairs allocates `K` fresh slots, or
runs out of space when fewer slots are free. -/
theorem loopWalk_spec (kd : UInt64) (hkd : Plain (kindByte kd)) {m : Machine} (hm : Inv m)
    (hl : m.status = 0) {l acc : UInt64} {is : List Nat} (hc : Chain m.heap m.top.toNat l is)
    {K : UInt64} (hK : K.toNat ≤ is.length) :
    let st := LeanExe.loop K (m, l, acc) fun _ s => loopStep kd s
    ((K.toNat = 0 ∨ m.top.toNat + K.toNat ≤ m.cap.toNat) ∧ Ext m st.1 ∧ SameRegs m st.1 ∧
      st.1.top.toNat = m.top.toNat + K.toNat ∧
      FreshK kd st.1.heap m.top.toNat acc K.toNat (fun j => (m.heap[is[j]!]!).a) ∧
      st.2.1 = chainWord is K.toNat ∧ st.2.2 = freshHead m.top.toNat acc K.toNat) ∨
    (m.cap.toNat < m.top.toNat + K.toNat ∧ st.1.status = S_SPACE ∧
      (∀ x < m.top.toNat, st.1.heap[x]! = m.heap[x]!) ∧ m.cap.toNat ≤ st.1.top.toNat ∧
      st.1 = spaceOf m st.1.heap st.1.top st.1.val) := by
  intro st
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  have hcap := hm.cap_le
  have hsize := hm.size
  have htl := hm.top_le
  have htp := hm.top_pos
  let slotq : Nat → Slot := fun q =>
    ⟨kd, (m.heap[is[q]!]!).a, if q = 0 then acc else ref (t + q - 1), 0, 0⟩
  let P : Nat → Machine × UInt64 × UInt64 → Prop := fun j st =>
    (st.2.1 = chainWord is j ∧ ∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧
        T.toNat = t + j ∧ H.size = m.heap.size ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
        (∀ q < j, H[t + q]! = slotq q) ∧ st.2.2 = freshHead t acc j ∧
        (j = 0 ∨ t + j ≤ m.cap.toNat)) ∨
    (∃ H T V, st.1 = spaceOf m H T V ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
        m.cap.toNat < t + K.toNat ∧ m.cap.toNat ≤ T.toNat)
  have h0 : P 0 (m, l, acc) :=
    Or.inl ⟨hc.get.1, m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
      fun q hq => absurd hq (by omega), rfl, Or.inl rfl⟩
  have hs : ∀ j s, j < K.toNat → P j s → P (j + 1) (loopStep kd s) := by
    rintro j ⟨M, w, a⟩ hjK (⟨hw, H, T, V, hM, hT, hHs, hag, hq, ha, _⟩ | ⟨H, T, V, hM, hag, hlt, hle⟩)
    · simp only at hw ha hM
      subst hw ha hM
      have hag' : ∀ x < m.top.toNat, H[x]! = m.heap[x]! := fun x hx => hag x (by omega)
      have hj : j < is.length := by omega
      obtain ⟨ho, _, hnext⟩ := hc.get.2 j hj
      have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [if_pos hj]
      have hi61 : is[j]! < 2 ^ 61 := ho.lt
      have hit : is[j]! < m.top.toNat := ho.2.2.1
      have hfa : fa H (chainWord is j) = (m.heap[is[j]!]!).a := by
        rw [hcw, fa_ref _ hi61, hag' _ hit]
      have hfb : fb H (chainWord is j) = chainWord is (j + 1) := by
        rw [hcw, fb_ref _ hi61, hag' _ hit, hnext]
      rcases em (T.toNat < m.cap.toNat) with hlt | hge
      · left
        have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hlt
        have hT1 : (T + 1).toNat = T.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        refine ⟨hfb, H.set! (t + j) (slotq j), T + 1, mkRef T, ?_, by omega, by simp [hHs], ?_, ?_,
          ?_, Or.inr (by omega)⟩
        · show allocSlot _ kd (fa H (chainWord is j)) (freshHead t acc j) 0 0 = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt', hfa]
          show _ = { m with heap := H.set! (t + j) (slotq j), top := T + 1, val := mkRef T }
          congr 2
        · intro x hx; rw [set_get hsz, if_neg (show x ≠ t + j by omega), hag x hx]
        · intro q hq'
          rw [set_get hsz]
          by_cases e : q = j
          · subst e; rw [if_pos rfl]
          · rw [if_neg (show t + q ≠ t + j by omega), hq q (by omega)]
        · show (allocSlot _ kd _ _ 0 0).val = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt']
          show mkRef T = _
          rw [mkRef_eq_ref (by omega : T.toNat < 2 ^ 61), hT]
          unfold freshHead; rw [if_neg (show ¬ (j + 1 = 0) by omega)]; congr 1
      · right
        have hge' : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hge
        refine ⟨H, T, V, ?_, hag, by omega, by omega⟩
        show allocSlot _ kd _ _ 0 0 = _
        rw [allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge',
          fail_of_zero (m := { m with heap := H, top := T, val := V }) hl]
        rfl
    · right
      simp only at hM
      subst hM
      refine ⟨H, T, V, ?_, hag, hlt, hle⟩
      show allocSlot (spaceOf m H T V) kd _ _ 0 0 = _
      rw [allocSlot_full (m := spaceOf m H T V) hm.free (show ¬ (spaceOf m H T V).top <
        (spaceOf m H T V).cap from
        fun h => absurd (show T.toNat < m.cap.toNat from h) (by omega)),
        fail_of_status (show (spaceOf m H T V).status ≠ 0 from by show S_SPACE ≠ 0; decide)]
  have hfin := LeanExe.Dialect.loop_induction (n := K) (f := fun _ s => loopStep kd s) P h0
    (fun j s hj hP => hs j s hj hP)
  rcases hfin with ⟨hw, H, T, V, hst, hT, hHs, hag, hq, ha, hjc⟩ | ⟨H, T, V, hst, hag, hlt, hle⟩
  · left
    have hst1 : st.1 = { m with heap := H, top := T, val := V } := hst
    have hag' : ∀ x < m.top.toNat, H[x]! = m.heap[x]! := fun x hx => hag x (by omega)
    refine ⟨by rcases hjc with h | h <;> [exact Or.inl h; exact Or.inr (by omega)], ?_,
      by rw [hst1]; rfl, by rw [hst1]; show T.toNat = _; omega, ?_, hw, by rw [← ht]; exact ha⟩
    · rw [hst1]
      refine ⟨⟨by simp [hHs, hsize], hcap, by show 1 ≤ T.toNat; omega,
          by show T.toNat ≤ max m.cap.toNat 1; rcases hjc with h | h <;> omega,
          hm.out_size, hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩, hl,
          by show _ ≤ T.toNat; omega, hag', ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl,
          fun hlk => hlk.keep (keep_of_agree (fun _ => none) hag') (by show _ ≤ T.toNat; omega)
            fun x c hx hx' =>
            LinksTo.of_plain (by
              have hx'' : x - t < K.toNat := by change x < T.toNat at hx'; omega
              show Plain (kindByte (H[x]!).kind)
              rw [show x = t + (x - t) by omega, hq _ hx'']; exact hkd)⟩
      intro x hx hx'
      have hx'' : x - t < K.toNat := by change x < T.toNat at hx'; omega
      show kindByte (H[x]!).kind ≠ K_SYMBOL
      rw [show x = t + (x - t) by omega, hq _ hx'']; exact hkd.1
    · rw [hst1, ← ht]; intro q hq'; exact hq q hq'
  · right
    have hst1 : st.1 = spaceOf m H T V := hst
    refine ⟨by omega, by rw [hst1]; rfl, by rw [hst1]; exact fun x hx => hag x (by omega),
      by rw [hst1]; exact hle, by rw [hst1]; rfl⟩

/-! ## Bodies after allocations -/

/-- The evaluation of a body from a machine `M` that extends the step's start `m`, with a map that
grew by fresh places: `enterBody_end` for a step that allocated before it. -/
theorem enterBody_ext {pc : Prim → List Val → State → Nat} {T : TopRel} {φ φ' : LocMap}
    {m M : Machine} {c : Config} {body env : UInt64} {cmds : List Expr} {last : Expr} {ρ : Env}
    {k : List Frame} {s : State} (hT : T.Stable) (hx : Ext m M)
    (hg : Grows φ φ' m.heap m.top.toNat) (he : EvalOk φ' T M s)
    (hb : RunChain φ' M.heap M.top.toNat (ρ.map Prod.fst) body (cmds ++ [last]))
    (henv : EnvRep φ' M.heap M.top.toNat env ρ) (hk : KontRep φ' M.heap M.top.toNat T M.k k)
    (hcost : M.top.toNat + 1 ≤ m.top.toNat + stepCost pc c) :
    StepEnd pc T φ m (enterBody M body env) c
      (Demos.Scheme.Semantics.enterBody cmds last ρ k s) := by
  obtain ⟨lo, hi, hlohi, hhi, hch⟩ := hb
  have hM := hx.inv
  cases cmds with
  | nil =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.2.1; omega
    have hnone : fb M.heap body = NONE := by rw [hatj.1, fb_ref _ hj61]; exact hrest.nil_inv
    have hstep : enterBody M body env =
        { M with x := (M.heap[j]!).a, env := env, mode := EVAL } := by
      unfold enterBody; simp only [hnone, beq_self_eq_true, ite_true]
      rw [hatj.1, fa_ref _ hj61]
    rw [hstep]
    exact stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
      ⟨rfl, ⟨lo, hi, hlohi, hhi, hcj⟩, henv, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
      (by show M.top.toNat ≤ _; omega)
  | cons c₀ cs =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.2.1; omega
    have hne : (fb M.heap body == NONE) = false := by
      rw [hatj.1, fb_ref _ hj61, beq_eq_false_iff_ne]; exact hrest.ne_none (by simp)
    have hfb : fb M.heap body = (M.heap[j]!).b := by rw [hatj.1, fb_ref _ hj61]
    by_cases h : M.top < M.cap
    · have hlt : M.top.toNat < 2 ^ 24 := by
        have := hM.cap_le; have : M.top.toNat < M.cap.toNat := h; omega
      have hjt : j < M.top.toNat := by have := hatj.2.2.2.1; omega
      have hxa := Ext.alloc hM hx.live h (kind := mkKind K_FRAME E_SEQ M.loc)
        (by rw [kindByte_frame _ _ (by decide)]; decide) M.k
        (M.heap[j]!).b env 0
      have hslot := allocSlot_get hM h (mkKind K_FRAME E_SEQ M.loc) M.k (M.heap[j]!).b env 0 M.top.toNat
      rw [if_pos rfl] at hslot
      have htop := allocSlot_top hM h (mkKind K_FRAME E_SEQ M.loc) M.k (M.heap[j]!).b env 0
      have hfa : fa (allocSlot M (mkKind K_FRAME E_SEQ M.loc) M.k (M.heap[j]!).b env 0).heap body =
          (M.heap[j]!).a := by
        rw [hatj.1, fa_ref _ hj61, allocSlot_get_lt hM _ _ _ _ _ hjt]
      have hstep : enterBody M body env =
          { allocSlot M (mkKind K_FRAME E_SEQ M.loc) M.k (M.heap[j]!).b env 0 with
            k := ref M.top.toNat, x := (M.heap[j]!).a, env := env, mode := EVAL } := by
        unfold enterBody
        simp only [hne, Bool.false_eq_true, ite_false]
        simp only [pushFrameN, allocSlot_val hM h, hfa, hfb]
      rw [hstep]
      generalize allocSlot M (mkKind K_FRAME E_SEQ M.loc) M.k (M.heap[j]!).b env 0 = M2 at hxa hslot htop
      let M3 : Machine := { M2 with
                            k := ref M.top.toNat
                            x := (M.heap[j]!).a
                            env := env
                            mode := EVAL }
      have hx2 : Ext m M3 := (hx.trans hxa).congr rfl rfl rfl rfl rfl rfl rfl rfl
      have hxM : Ext M M3 := hxa.congr rfl rfl rfl rfl rfl rfl rfl rfl
      refine stepEnd_grow hx2 hg ⟨rfl, hxM.code ⟨lo, hi, hlohi, hhi, hcj⟩, hxM.env henv, ?_,
        hxM.evalOk hT he⟩ (by show M2.top.toNat ≤ _; omega)
      show KontRep φ' M2.heap M2.top.toNat T (ref M.top.toNat) _
      rw [htop]
      refine .seq (frameAt_new hslot hM.top_pos hlt) ?_ ?_ ?_
      · rw [hslot]; exact (htop ▸ hxa.chain ⟨lo, hi, hlohi, hhi, hrest⟩ : _)
      · rw [hslot]; exact (htop ▸ hxa.env henv : _)
      · rw [hslot]; exact (htop ▸ hxa.kont hT hk : _)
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
        simp only [pushFrameN, allocSlot_full hx.inv.free h, fail_eq hx.live]
      rw [hstep]
      have hc : M.cap = m.cap := hx.regs.2.2.1
      exact stepEnd_space (fun i hi => hx.agree i hi) rfl hx.regs
        (by have : ¬ M.top.toNat < M.cap.toNat := h; rw [hc] at this; omega)

end Demos.Scheme.Refinement
