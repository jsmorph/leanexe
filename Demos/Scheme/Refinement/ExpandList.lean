module

public import Demos.Scheme.Refinement.ExpandGen

@[expose] public section

/-! The walk of a list of expressions, which the operands of a call, the arms of `if`, and every
body share: a frame `X_LIST` above its owner's frame holds the rest of the list, the current cell
of the chain, and the scope, and `listNext` stores each expression's code in the cell, then starts
the next expression in a fresh cell, and returns `LISTDONE` at `()` and `LISTIMPROPER` at a tail
that is no pair.  `list_walk` states the walk against `expandList`, the reference's expansion of
the elements in order with the first error. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- The expansions of the elements of a list in order, and whether the list is proper. -/
def expandList : Datum → Except SyntaxError (List Expr × Bool)
  | .nil => .ok ([], true)
  | .pair a d =>
    match Demos.Scheme.Semantics.expand a, expandList d with
    | .ok x, .ok (xs, p) => .ok (x :: xs, p)
    | .error e, _ => .error e
    | _, .error e => .error e
  | _ => .ok ([], false)

theorem step_EXPANDED (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXPANDED) : step names src m = expandReturn m := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED]

theorem subOf_frame (sub n : UInt64) (hs : sub < 256 := by decide) :
    subOf (mkKind K_FRAME sub n) = sub :=
  subOf_mkKind (by decide) hs

theorem countOf_frame (sub n : UInt64) (hs : sub < 65536 := by decide)
    (hn : n < 4294967296 := by decide) : countOf (mkKind K_FRAME sub n) = n :=
  countOf_mkKind (by decide) hs hn

/-- The walk at the expansion of an element `a` before the elements `rest`: the frame `X_LIST`
at slot `f` with the owner's frame `K` below it, and the current cell `c`, both allocated since the
owner's start. -/
structure WalkAt (tc : Nat) (m0 W : Machine) (f c : Nat) (K wrest : UInt64) (a r : Datum)
    (σ : List Var) : Prop where
  ext : XExt m0 W
  mode : W.mode = EXPAND
  x : DatumRep W.heap tc W.x a
  rest : DatumRep W.heap tc wrest r
  scope : ScopeRep W.heap W.top.toNat W.env σ
  k : W.k = ref f
  frame : W.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, W.env⟩
  cell : (W.heap[c]!).kind = codeKind C_CHAIN
  cellb : (W.heap[c]!).b = NONE
  f_new : NewIn m0 W f
  c_new : NewIn m0 W c
  fc : f ≠ c
  tree : (footList W.heap W.x a ++ footList W.heap wrest r).Nodup

/-- The end of a walk: out of space, the first error, or the token of the list's end returned to
the owner's frame `K` with the chain of the codes from the cell `c`, every other slot in use at the
walk's start unchanged but the frame `f`, and the literals of the chain on disjoint slots of the
representations of the walk's elements, the element `a` at `W.x` and the rest `rest` at `wrest`. -/
structure WEnd (t0 tc : Nat) (m0 W W' : Machine) (f c : Nat) (K : UInt64) (σ : List Var)
    (cost : Nat) (r : Except SyntaxError (List Expr × Bool)) (wrest : UInt64) (a rest : Datum) :
    Prop where
  inv : Inv W'
  regs : ExpRegs m0 W'
  top_le : m0.top.toNat ≤ W'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < W'.top.toNat → kindByte (W'.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m0 W'
  out : (W'.status = S_SPACE ∧ room W < cost) ∨
    (∃ es p, r = .ok (es, p) ∧ XExt m0 W' ∧ W'.mode = EXPANDED ∧ W'.k = K ∧
      W'.val = (if p then LISTDONE else LISTIMPROPER) ∧ W.top.toNat ≤ W'.top.toNat ∧
      room W ≤ room W' + cost ∧
      (∀ i, Used W.heap W.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W.heap[i]!) ∧
      ChainRep W'.heap m0.top.toNat (NewIn m0 W') (ExpConst W'.heap tc) σ (ref c) es ∧
      (chainFoot W'.heap (ref c) es).Nodup ∧
      ∀ j ∈ chainFoot W'.heap (ref c) es, j ∈ footList W.heap W.x a ++ footList W.heap wrest rest) ∨
    (∃ err, r = .error err ∧ room W ≤ room W' + cost ∧
      (∀ i, Used m0.heap m0.top.toNat i → W'.heap[i]! = m0.heap[i]!) ∧
      (∀ i, NewIn m0 W' i → SlotFixed W'.heap W'.top.toNat i) ∧
      (∀ i, Used W.heap W.top.toNat i → Used W'.heap W'.top.toNat i) ∧ SynEnd W' err)

/-! ## `listNext` -/

/-- The machine that returns the token `V` to the frame `K`. -/
def listEnd (M : Machine) (K V : UInt64) : Machine := { M with k := K, val := V, mode := EXPANDED }

/-- The first part of `listNext`: the code goes into the cell. -/
def cellSet (M : Machine) (c : Nat) : Machine :=
  { M with heap := M.heap.set! c ⟨(M.heap[c]!).kind, M.val, (M.heap[c]!).b, (M.heap[c]!).c,
                                  (M.heap[c]!).d⟩ }

theorem listNext_eq {M : Machine} {f c : Nat} {K wrest envw : UInt64} (hk : M.k = ref f)
    (hf : M.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, envw⟩) (hfc : f ≠ c)
    (hf61 : f < 2 ^ 61) (hc61 : c < 2 ^ 61) (hcsz : c < M.heap.size) :
    listNext M =
      if wrest == NILV then { cellSet M c with k := K, val := LISTDONE, mode := EXPANDED }
      else if isPair (cellSet M c).heap wrest then
        let m := node (cellSet M c) C_CHAIN 0 NONE 0
        let next := m.val
        let m := setB m (ref c) next
        let m := setC (setB m (ref f) (fb m.heap wrest)) (ref f) next
        { m with x := fa m.heap wrest, env := fd m.heap (ref f), mode := EXPAND }
      else { cellSet M c with k := K, val := LISTIMPROPER, mode := EXPANDED } := by
  have hrd : ∀ S : Slot, (M.heap.set! c S)[f]! = M.heap[f]! := fun S => by
    rw [set_get hcsz, if_neg hfc]
  unfold listNext cellSet
  simp only [hk, fc_at _ hf61, hf, setA_eq _ hc61, fb_at _ hf61, hrd, popFrame, expanded,
    fa_at _ hf61]

theorem lt_size_of_top {m : Machine} (hm : Inv m) {i : Nat} (h1 : 1 ≤ i) (h2 : i < m.top.toNat) :
    i < m.heap.size := by
  have := hm.top_le; rw [hm.size]; omega

theorem cellSet_heap {M : Machine} {c : Nat} (hcsz : c < M.heap.size) (i : Nat) :
    (cellSet M c).heap[i]! = if i = c then ⟨(M.heap[c]!).kind, M.val, (M.heap[c]!).b,
      (M.heap[c]!).c, (M.heap[c]!).d⟩ else M.heap[i]! := set_get hcsz _ i

/-- `cellSet` extends the walk's machine. -/
theorem XExt.cellSet {m0 W : Machine} {c : Nat} (hx : XExt m0 W) (hc : NewIn m0 W c)
    (hk : NewKind (W.heap[c]!).kind) (hv : Anchored W.heap W.top.toNat W.val) :
    XExt m0 (cellSet W c) := hx.write hc _ hk (FixedSlot.setA (hx.fixed c hc) hv)

/-- `listNext` before a further element, with a slot for its cell `T`, the next allocation. -/
theorem listNext_pair {m0 W1 : Machine} {f c j : Nat} {K wrest envw : UInt64}
    (hx : XExt m0 W1) (hk : W1.k = ref f)
    (hf : W1.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, envw⟩)
    (hc : (W1.heap[c]!).kind = codeKind C_CHAIN) (hfc : f ≠ c) (hfn : NewIn m0 W1 f)
    (hcn : NewIn m0 W1 c) (hj : wrest = ref j) (hjW : Used W1.heap W1.top.toNat j)
    (hjf : j ≠ f) (hjc : j ≠ c) (hne : (wrest == NILV) = false) (hp : isPair (cellSet W1 c).heap wrest = true)
    (hsp : 0 < room W1) (hv : Anchored W1.heap W1.top.toNat W1.val)
    (hjb : Anchored W1.heap W1.top.toNat (W1.heap[j]!).b) :
    ∃ W2, listNext W1 = W2 ∧ XExt m0 W2 ∧ W1.top.toNat ≤ W2.top.toNat ∧
      room W2 = room W1 - 1 ∧ NewIn m0 W2 (Fresh W1 0) ∧
      W2.mode = EXPAND ∧ W2.k = ref f ∧ W2.x = (W1.heap[j]!).a ∧ W2.env = envw ∧
      W2.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b, ref (Fresh W1 0), envw⟩ ∧
      W2.heap[c]! = ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0), (W1.heap[c]!).c,
        (W1.heap[c]!).d⟩ ∧
      W2.heap[Fresh W1 0]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ ∧
      ∀ i, i ≠ f → i ≠ c → i ≠ Fresh W1 0 → W2.heap[i]! = W1.heap[i]! := by
  have hm := hx.inv
  have htl := hm.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfn.2.2.1; omega
  have hc61 : c < 2 ^ 61 := by have := hcn.2.2.1; omega
  have hj61 : j < 2 ^ 61 := by have := hjW.2.1; omega
  have hcsz : c < W1.heap.size := lt_size_of_kind hcn.2.2.2
  have hfsz : f < W1.heap.size := lt_size_of_kind hfn.2.2.2
  have hTsz : Fresh W1 0 < W1.heap.size := by rw [hm.size]; exact fresh_lt_cap hm hsp
  have hTn : ¬ Used W1.heap W1.top.toNat (Fresh W1 0) := fresh_not_used hm 0
  have hfT : f ≠ Fresh W1 0 := fun e => hTn (e ▸ hfn.2)
  have hcT : c ≠ Fresh W1 0 := fun e => hTn (e ▸ hcn.2)
  have hjT : j ≠ Fresh W1 0 := fun e => hTn (e ▸ hjW)
  -- the machines of the steps
  obtain ⟨M1, hM1⟩ : ∃ M, M = cellSet W1 c := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = node M1 C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = setB M2 (ref c) M2.val := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = setB M3 (ref f) (fb M3.heap wrest) := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = setC M4 (ref f) M2.val := ⟨_, rfl⟩
  have hL : listNext W1 =
      { M5 with x := fa M5.heap wrest, env := fd M5.heap (ref f), mode := EXPAND } := by
    rw [listNext_eq hk hf hfc hf61 hc61 hcsz, hne, hp]
    subst hM5 hM4 hM3 hM2 hM1; rfl
  -- the cell's code
  have X1 : XExt m0 M1 := hM1 ▸ hx.cellSet hcn (by rw [hc]; exact NewKind.code _) hv
  have hM1h : M1.heap = W1.heap.set! c ⟨(W1.heap[c]!).kind, W1.val, (W1.heap[c]!).b,
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ := by rw [hM1]; rfl
  have hM1t : M1.top = W1.top := by rw [hM1]; rfl
  have hM1v : M1.val = W1.val := by rw [hM1]; rfl
  have hroom1 : room M1 = room W1 := by rw [hM1]; rfl
  have hF1 : Fresh M1 0 = Fresh W1 0 := by
    rw [hM1]; exact fresh_set hm (not_free_of_kind hm hcn.2.2.2) _ 0
  have hg1 : ∀ i, M1.heap[i]! = if i = c then ⟨codeKind C_CHAIN, W1.val, (W1.heap[c]!).b,
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ else W1.heap[i]! := fun i => by
    rw [hM1h, set_get hcsz, hc]
  -- the next cell
  have hsp1 : 0 < room M1 := by rw [hroom1]; exact hsp
  have X2 : XExt m0 M2 := by
    rw [hM2]; exact X1.alloc hsp1 (NewKind.code C_CHAIN) 0 NONE 0 0
      (FixedSlot.all (FixedKind.code _) Anchored.zero Anchored.none Anchored.zero Anchored.zero)
  have hg2 : ∀ i, M2.heap[i]! = if i = Fresh W1 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
      else M1.heap[i]! := fun i => by
    rw [hM2, ← hF1]; exact allocSlot_get X1.inv hsp1 _ _ _ _ _ i
  have hM2v : M2.val = ref (Fresh W1 0) := by
    rw [hM2, ← hF1]; exact allocSlot_val X1.inv hsp1 _ _ _ _ _
  have hM2t : W1.top.toNat ≤ M2.top.toNat := by
    rw [hM2, ← hM1t]; exact allocSlot_top_le X1.inv _ _ _ _ _
  have hroom2 : room M2 = room W1 - 1 := by
    rw [hM2, ← hroom1]; exact allocSlot_room X1.inv hsp1 _ _ _ _ _
  have hsz2 : M2.heap.size = W1.heap.size := by
    rw [X2.inv.size, hx.inv.size, hM2]; unfold node; rw [allocSlot_cap X1.inv, hM1]; rfl
  have hT2 : NewIn m0 M2 (Fresh W1 0) := by
    refine ⟨fun hu => hTn (hx.used hu), ?_⟩
    rw [hM2, ← hF1]
    exact (allocSlot_used X1.inv hsp1 (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _
      _).mpr (Or.inr rfl)
  have hc2 : M2.heap[c]! = ⟨codeKind C_CHAIN, W1.val, (W1.heap[c]!).b, (W1.heap[c]!).c,
      (W1.heap[c]!).d⟩ := by rw [hg2, ite_eq_right hcT, hg1, ite_eq_left rfl]
  have hf2 : M2.heap[f]! = W1.heap[f]! := by
    rw [hg2, ite_eq_right hfT, hg1, ite_eq_right hfc]
  have hj2 : M2.heap[j]! = W1.heap[j]! := by
    rw [hg2, ite_eq_right hjT, hg1, ite_eq_right hjc]
  -- the link of the cell to the next
  have hcn2 : NewIn m0 M2 c := hcn.mono hM2t (by rw [hc2, hc])
  have hM3e : M3 = { M2 with heap := M2.heap.set! c ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0),
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ } := by
    rw [hM3, setB_eq _ hc61, hc2, hM2v]
  have X3 : XExt m0 M3 := by
    rw [hM3e]
    exact X2.write hcn2 _ (NewKind.code _)
      (FixedSlot.setB ((X2.fixed c hcn2).of_eq hc2) (anchored_used X2.inv hT2.2))
  have hcsz2 : c < M2.heap.size := by rw [hsz2]; exact hcsz
  have hg3 : ∀ i, M3.heap[i]! = if i = c then ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0),
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ else M2.heap[i]! := fun i => by
    rw [hM3e]; exact set_get hcsz2 _ i
  have hM3t : M3.top = M2.top := by rw [hM3e]
  have hroom3 : room M3 = room M2 := by rw [hM3e]; rfl
  have hsz3 : M3.heap.size = W1.heap.size := by rw [hM3e]; simp [hsz2]
  -- the rest of the list in the frame
  have hfb : fb M3.heap wrest = (W1.heap[j]!).b := by
    rw [hj, fb_at _ hj61, hg3, ite_eq_right hjc, hj2]
  have hf3 : M3.heap[f]! = W1.heap[f]! := by rw [hg3, ite_eq_right hfc, hf2]
  have hfn3 : NewIn m0 M3 f := hfn.mono (by rw [hM3t]; exact hM2t) (by rw [hf3])
  have hfsz3 : f < M3.heap.size := by rw [hsz3]; exact hfsz
  have hM4e : M4 = { M3 with heap := M3.heap.set! f ⟨mkKind K_FRAME X_LIST 0, K,
      (W1.heap[j]!).b, ref c, envw⟩ } := by
    rw [hM4, hfb, setB_eq _ hf61, hf3, hf]
  have hU3 : ∀ i, Used W1.heap W1.top.toNat i → Used M3.heap M3.top.toNat i := fun i hi => by
    refine ⟨hi.1, by rw [hM3t]; have := hi.2.1; omega, ?_⟩
    rw [hg3]
    by_cases e : i = c
    · rw [ite_eq_left e]; show kindByte (codeKind C_CHAIN) ≠ 0
      rw [kindByte_codeKind _ (by decide)]; decide
    · rw [ite_eq_right e, hg2, ite_eq_right (fun (e' : i = Fresh W1 0) => hTn (e' ▸ hi)), hg1, ite_eq_right e]
      exact hi.2.2
  have X4 : XExt m0 M4 := by
    rw [hM4e]
    exact X3.write hfn3 _ (NewKind.frame _ _)
      (FixedSlot.setB ((X3.fixed f hfn3).of_eq (hf3.trans hf)) (hjb.mono hU3))
  have hg4 : ∀ i, M4.heap[i]! = if i = f then ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b,
      ref c, envw⟩ else M3.heap[i]! := fun i => by
    rw [hM4e]; exact set_get hfsz3 _ i
  have hM4t : M4.top = M2.top := by rw [hM4e, hM3t]
  have hroom4 : room M4 = room M2 := by rw [hM4e]; exact hroom3
  have hsz4 : M4.heap.size = W1.heap.size := by rw [hM4e]; simp [hsz3]
  -- the next cell in the frame
  have hf4 : M4.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b, ref c, envw⟩ := by
    rw [hg4, ite_eq_left rfl]
  have hfn4 : NewIn m0 M4 f := hfn3.mono (by rw [hM4t, hM3t]) (by rw [hf4, hf3, hf])
  have hfsz4 : f < M4.heap.size := by rw [hsz4]; exact hfsz
  have hM5e : M5 = { M4 with heap := M4.heap.set! f ⟨mkKind K_FRAME X_LIST 0, K,
      (W1.heap[j]!).b, ref (Fresh W1 0), envw⟩ } := by
    rw [hM5, setC_eq _ hf61, hf4, hM2v]
  have hTU4 : Used M4.heap M4.top.toNat (Fresh W1 0) :=
    ⟨hT2.2.1, by rw [hM4t]; exact hT2.2.2.1, by
      rw [hg4, ite_eq_right (Ne.symm hfT), hg3, ite_eq_right (Ne.symm hcT)]; exact hT2.2.2.2⟩
  have X5 : XExt m0 M5 := by
    rw [hM5e]
    exact X4.write hfn4 _ (NewKind.frame _ _)
      (FixedSlot.setC ((X4.fixed f hfn4).of_eq hf4) (anchored_used X4.inv hTU4))
  have hg5 : ∀ i, M5.heap[i]! = if i = f then ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b,
      ref (Fresh W1 0), envw⟩ else M4.heap[i]! := fun i => by
    rw [hM5e]; exact set_get hfsz4 _ i
  have hM5t : M5.top = M2.top := by rw [hM5e, hM4t]
  have hroom5 : room M5 = room M2 := by rw [hM5e]; exact hroom4
  -- the heap after the step
  have hgW : ∀ i, M5.heap[i]! = if i = f then ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b,
      ref (Fresh W1 0), envw⟩ else if i = c then ⟨codeKind C_CHAIN, W1.val, ref (Fresh W1 0),
      (W1.heap[c]!).c, (W1.heap[c]!).d⟩ else if i = Fresh W1 0 then
      ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ else W1.heap[i]! := fun i => by
    rw [hg5]
    by_cases e1 : i = f
    · rw [ite_eq_left e1, ite_eq_left e1]
    · rw [ite_eq_right e1, ite_eq_right e1, hg4, ite_eq_right e1, hg3]
      by_cases e2 : i = c
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2, hg2]
        by_cases e3 : i = Fresh W1 0
        · rw [ite_eq_left e3, ite_eq_left e3]
        · rw [ite_eq_right e3, ite_eq_right e3, hg1, ite_eq_right e2]
  refine ⟨_, hL, X5.upd _ _ M5.val M5.nargs EXPAND M5.k, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · show W1.top.toNat ≤ M5.top.toNat
    rw [hM5t]; exact hM2t
  · show room M5 = _
    rw [hroom5, hroom2]
  · refine hT2.mono (by rw [hM5t]) ?_
    show kindByte (M5.heap[Fresh W1 0]!).kind = _
    rw [hgW, ite_eq_right (Ne.symm hfT), ite_eq_right (Ne.symm hcT), ite_eq_left rfl, hg2,
      ite_eq_left rfl]
  · show M5.k = ref f
    rw [hM5e, hM4e, hM3e, hM2]; unfold node; rw [allocSlot_ok X1.inv hsp1, hM1]; exact hk
  · show fa M5.heap wrest = _
    rw [hj, fa_at _ hj61, hgW, ite_eq_right hjf, ite_eq_right hjc, ite_eq_right hjT]
  · show fd M5.heap (ref f) = _
    rw [fd_at _ hf61, hgW, ite_eq_left rfl]
  · show M5.heap[f]! = _
    rw [hgW, ite_eq_left rfl]
  · show M5.heap[c]! = _
    rw [hgW, ite_eq_right (Ne.symm hfc), ite_eq_left rfl]
  · show M5.heap[Fresh W1 0]! = _
    rw [hgW, ite_eq_right (Ne.symm hfT), ite_eq_right (Ne.symm hcT), ite_eq_left rfl]
  · intro i e1 e2 e3
    show M5.heap[i]! = _
    rw [hgW, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]

/-- The recursion of the walk: the statement for the elements after `rest`'s first. -/
def WalkSpec (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc N : Nat) (m0 : Machine)
    (rest : Datum) : Prop :=
  ∀ (a : Datum) (W : Machine) (f c : Nat) (K wrest : UInt64) (σ : List Var),
    datumSize (.pair a rest) < N → σ.length + datumSize (.pair a rest) < 2 ^ 24 →
    WalkAt tc m0 W f c K wrest a rest σ →
    ∃ n W', ReachOff names src n W W' ∧
      WEnd t0 tc m0 W W' f c K σ (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest))
        wrest a rest

theorem modeResult_expand {m : Machine} (hm : m.mode = EXPAND) (d : Datum) :
    modeResult m.mode m.nargs d = some (Demos.Scheme.Semantics.expand d) := by
  unfold modeResult; rw [hm]; rfl

theorem expandReturn_list {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f) (hf61 : f < 2 ^ 61)
    (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_LIST) : expandReturn M = listNext M := by
  have hx : (X_LIST == X_ARGS || X_LIST == X_LAMBDA || X_LIST == X_BEGIN || X_LIST == X_LET ||
      X_LIST == X_LETREC) = false := by decide
  unfold expandReturn
  simp only [hk, slotAt_ref _ hf61, hs, hsub, hx, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    beq_self_eq_true]

theorem expandList_cons {a d : Datum} {x : Expr} {xs : List Expr} {p : Bool}
    (h1 : Demos.Scheme.Semantics.expand a = .ok x) (h2 : expandList d = .ok (xs, p)) :
    expandList (.pair a d) = .ok (x :: xs, p) := by
  simp only [expandList, h1, h2]

theorem expandList_error {a d : Datum} {x : Expr} {err : SyntaxError}
    (h1 : Demos.Scheme.Semantics.expand a = .ok x) (h2 : expandList d = .error err) :
    expandList (.pair a d) = .error err := by
  simp only [expandList, h1, h2]

/-- One element of the walk: its expansion, then `listNext`. -/
theorem walk_one {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0) {rest a : Datum}
    {W : Machine} {f c : Nat} {K wrest : UInt64} {σ : List Var}
    (hN : datumSize (.pair a rest) < N) (hlen : σ.length + datumSize (.pair a rest) < 2 ^ 24)
    (hw : WalkAt tc m0 W f c K wrest a rest σ)
    (hrec : ∀ b r, rest = .pair b r → WalkSpec names src t0 tc N m0 r) :
    ∃ n W', ReachOff names src n W W' ∧
      WEnd t0 tc m0 W W' f c K σ (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest))
        wrest a rest := by
  have hx := hw.ext
  have hW := hx.inv
  have ht0 := hs0.t0_pos
  have htc := hs0.tc_le
  have hdc := datumCost_pos rest
  have hxt := hx.top
  have hstart : XStart t0 tc W a σ := hs0.subNodup hx (.dat hw.x) (fun _ => hw.x) hw.scope
    (by simp only [datumSize] at hlen; omega) (fun h => absurd (hw.mode.symm.trans h) (by decide))
    (List.nodup_append.mp hw.tree).1 (by rw [hw.k]; exact anchored_used hW hw.f_new.2)
  obtain ⟨n1, W1, hr1, he1, hl1⟩ := IH a (by simp only [datumSize] at hN; omega) names src t0 tc W σ _
    hstart (modeResult_expand hw.mode a)
  have htle := he1.top_le
  rcases he1.out with ⟨hst, hlt⟩ | ⟨e, hea, hst, hmode, hk1, hroom1, hag1, hkinds1, hcode⟩ |
      ⟨err, hea, hroom1, hag1, hfix, hsyn⟩
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      hx.plain_trans he1.plain, Or.inl ⟨hst, ?_⟩⟩
    unfold expCost at hlt; omega
  rotate_left
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      hx.plain_trans he1.plain,
      Or.inr (Or.inr ⟨err, by simp [expandList, hea], ?_, fun i hi => ?_,
        hx.fixed_end he1.top_le hag1 hfix,
        fun i hi => ⟨hi.1, by have := hi.2.1; omega, by rw [hag1 i hi]; exact hi.2.2⟩, hsyn⟩)⟩
    · unfold expCost at hroom1; omega
    · rw [hag1 i (hx.used hi), hx.agree i hi]
  -- the code of `a` returns to the frame `X_LIST`
  have hx1W : XExt W W1 := ⟨he1.inv, hst, he1.top_le, hag1, hkinds1, he1.regs⟩
  have hx1 : XExt m0 W1 := hx.trans hx1W
  have hW1 := he1.inv
  have hfW := hw.f_new.2
  have hcW := hw.c_new.2
  have hWt := hW.top_lt
  have hf61 : f < 2 ^ 61 := by have := hfW.2.1; omega
  have hc61 : c < 2 ^ 61 := by have := hcW.2.1; omega
  have hk1' : W1.k = ref f := by rw [hk1, hw.k]
  have hf1 : W1.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, W.env⟩ := by
    rw [hag1 f hfW]; exact hw.frame
  have hc1 : W1.heap[c]! = W.heap[c]! := hag1 c hcW
  have hfn1 : NewIn m0 W1 f := hw.f_new.mono htle (by rw [hag1 f hfW])
  have hcn1 : NewIn m0 W1 c := hw.c_new.mono htle (by rw [hc1])
  have hcsz : c < W1.heap.size := lt_size_of_kind hcn1.2.2.2
  have hstep : step names src W1 = listNext W1 :=
    (step_EXPANDED names src hmode).trans (expandReturn_list hk1' hf61 hf1 (subOf_frame _ _))
  have hng1 : NoGc W1 := ⟨by rw [hmode]; decide, by rw [hmode]; decide, by rw [hmode]; decide⟩
  have hreach1 : ReachOff names src (n1 + 1) W (listNext W1) :=
    hr1.trans (by rw [← hstep]; exact ReachOff.one hst (by rw [hmode]; decide) hng1)
  -- the cell and the frame are no data
  have hcode_c : kindByte (W1.heap[c]!).kind = K_CODE := by
    rw [hc1, hw.cell]; exact kindByte_codeKind _ (by decide)
  have hframe_f : (W1.heap[f]!).kind = mkKind K_FRAME X_LIST 0 := by rw [hf1]
  have hdata : ∀ {H : Array Slot} {i : Nat}, H[c]! = W1.heap[c]! → H[f]! = W1.heap[f]! →
      ((kindByte (H[i]!).kind ≠ K_CODE ∧ kindByte (H[i]!).kind ≠ K_FRAME) ∨
        (H[i]!).kind = mkKind K_FRAME X_SCOPE 0) → i ≠ c ∧ i ≠ f := by
    intro H i ec ef hk
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; rw [ec] at hk
      rcases hk with ⟨h1, _⟩ | h2
      · exact h1 hcode_c
      · rw [h2] at hcode_c; exact absurd hcode_c (by decide)
    · subst e; rw [ef, hframe_f] at hk
      rcases hk with ⟨_, h2⟩ | h2
      · exact h2 (kindByte_frame _ _ (by decide))
      · exact absurd h2 (by decide)
  have hrest1 : DatumRep (cellSet W1 c).heap tc wrest rest := by
    refine hw.rest.same fun i hi hk => ?_
    have hcf := hdata (H := W.heap) (i := i) hc1.symm (by rw [hag1 f hfW]) hk
    rw [cellSet_heap hcsz, ite_eq_right hcf.1, hag1 i (hi.mono (by omega))]
  -- the code of `a` in a later arena
  have hcode' : ∀ W' : Machine, XExt m0 W' →
      (∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W1.heap[i]!) →
      W1.top.toNat ≤ W'.top.toNat →
      CodeRep W'.heap m0.top.toNat (NewIn m0 W') (ExpConst W'.heap tc) σ W1.val e := by
    intro W' hx' hag' hle
    have hnew : ∀ i, NewIn W W1 i → i ≠ c ∧ i ≠ f := fun i hi =>
      ⟨fun e => hi.1 (e ▸ hcW), fun e => hi.1 (e ▸ hfW)⟩
    refine hcode.move (fun i hi => ?_) (fun i _ hi _ => hag' i hi.2 (hnew i hi).1 (hnew i hi).2)
      (fun w s hs => (((hs.keep (Keep.refl (fun _ => none) _ _) htle).back hx1W).back hx).ext hx'
        le_rfl) (fun i hi hk => ?_)
    · refine ⟨fun hu => hi.1 (hx.used hu), hi.2.1, by have := hi.2.2.1; omega, ?_⟩
      rw [hag' i hi.2 (hnew i hi).1 (hnew i hi).2]; exact hi.2.2.2
    · have hcf := hdata (H := W1.heap) (i := i) rfl rfl hk
      exact hag' i (hi.mono (by omega)) hcf.1 hcf.2
  -- the literals of the code of `a` in a later arena
  have hl : LitsIn W1.heap W1.val e (FootIn W.heap W.x a) := hl1 e hea hst
  have hfoot' : ∀ W' : Machine,
      (∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f → W'.heap[i]! = W1.heap[i]!) →
      codeFoot W'.heap W1.val e = codeFoot W1.heap W1.val e := by
    intro W' hag'
    have hnew : ∀ i, NewIn W W1 i → i ≠ c ∧ i ≠ f := fun i hi =>
      ⟨fun e => hi.1 (e ▸ hcW), fun e => hi.1 (e ▸ hfW)⟩
    refine hcode.codeFoot_same (fun i _ hi _ => hag' i hi.2 (hnew i hi).1 (hnew i hi).2)
      (fun i hi hk => ?_)
    have hcf := hdata (H := W1.heap) (i := i) rfl rfl hk
    exact hag' i (hi.mono (by omega)) hcf.1 hcf.2
  have hv1 : Anchored W1.heap W1.top.toNat W1.val := hcode.anchored fun i hi => hi.2
  have hcx : XExt m0 (cellSet W1 c) :=
    hx1.cellSet hcn1 (by rw [hc1, hw.cell]; exact NewKind.code _) hv1
  have hS : (cellSet W1 c).heap[c]! = ⟨(W.heap[c]!).kind, W1.val, NONE, (W.heap[c]!).c,
      (W.heap[c]!).d⟩ := by rw [cellSet_heap hcsz, ite_eq_left rfl, hc1, hw.cellb]
  have hS' : ∀ i, i ≠ c → (cellSet W1 c).heap[i]! = W1.heap[i]! := fun i hi => by
    rw [cellSet_heap hcsz, ite_eq_right hi]
  have hc24 : c < 2 ^ 24 := by have := hcW.2.1; omega
  -- the end of the list: the token, the chain of one cell
  have hend : ∀ (p : Bool), expandList (.pair a rest) = .ok ([e], p) →
      listNext W1 = listEnd (cellSet W1 c) K (if p then LISTDONE else LISTIMPROPER) →
      ∃ n W', ReachOff names src n W W' ∧ WEnd t0 tc m0 W W' f c K σ
        (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest)) wrest a rest := by
    intro p hres hln
    rw [hln] at hreach1
    have X' : XExt m0 (listEnd (cellSet W1 c) K (if p then LISTDONE else LISTIMPROPER)) :=
      hcx.upd _ _ _ _ _ _
    have hcnX : NewIn m0 (listEnd (cellSet W1 c) K (if p then LISTDONE else LISTIMPROPER)) c :=
      hcn1.mono le_rfl (by
        show kindByte ((cellSet W1 c).heap[c]!).kind = _
        rw [hS, hc1])
    refine ⟨n1 + 1, _, hreach1, X'.inv, X'.regs, X'.top, X'.noSyms ht0 hs0.noSyms, X'.plain,
      Or.inr (Or.inl ⟨[e], p, hres, X', rfl, rfl, rfl, htle, ?_, ?_, ?_, ?_, ?_⟩)⟩
    · show room W ≤ room (cellSet W1 c) + _
      have : room (cellSet W1 c) = room W1 := rfl
      unfold expCost at hroom1; omega
    · intro i hi hic _
      show (cellSet W1 c).heap[i]! = _
      rw [hS' i hic, hag1 i hi]
    · refine .cons ⟨rfl, hcW.1, hcnX, hc24, 0, by
          show ((cellSet W1 c).heap[c]!).kind = mkKind K_CODE C_CHAIN 0; rw [hS]; exact hw.cell⟩
        ?_ (by show ChainRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).b _; rw [hS]; exact .nil)
      show CodeRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).a _
      rw [hS]
      exact hcode' _ X' (fun i _ hic _ => hS' i hic) le_rfl
    · show (chainFoot (cellSet W1 c).heap (ref c) [e]).Nodup
      simp only [chainFoot_cons_ref _ hc61, hS, chainFoot_nil, List.append_nil]
      rw [hfoot' _ fun i _ hic _ => hS' i hic]
      exact hl.1
    · show ∀ x ∈ chainFoot (cellSet W1 c).heap (ref c) [e], _
      simp only [chainFoot_cons_ref _ hc61, hS, chainFoot_nil, List.append_nil]
      rw [hfoot' _ fun i _ hic _ => hS' i hic]
      exact fun x hx => List.mem_append_left _ (hl.2 x hx)
  by_cases hnil : rest = .nil
  · subst hnil
    have hw0 : wrest = NILV := hw.rest.eq_nil.mpr rfl
    refine hend true (expandList_cons hea rfl) ?_
    rw [listNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz, hw0]; rfl
  by_cases hpr : ∃ b r, rest = .pair b r
  · obtain ⟨b, r, rfl⟩ := hpr
    obtain ⟨j, nj, hoj, hkj, hdb, hdr⟩ := hw.rest.pair_inv
    have hkbj : kindByte (W.heap[j]!).kind = K_PAIR := by
      rw [hkj]; exact kindByte_mkKind (by decide) (by decide)
    have hjW : Used W.heap W.top.toNat j :=
      (hoj.used (by rw [hkbj]; decide)).mono (by omega)
    have hj1 : W1.heap[j]! = W.heap[j]! := hag1 j hjW
    have hjW1 : Used W1.heap W1.top.toNat j := hx1W.used hjW
    have hjcf := hdata (H := W1.heap) (i := j) rfl rfl
      (Or.inl ⟨by rw [hj1, hkbj]; decide, by rw [hj1, hkbj]; decide⟩)
    have hne : (wrest == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact absurd (hw.rest.eq_nil.mp h) (by simp)
    have hp : isPair (cellSet W1 c).heap wrest = true := by rw [isPair_datum hrest1]; rfl
    by_cases hsp : 0 < room W1
    · obtain ⟨W2, hln, hx2, htop2, hroom2, hT2, hmode2, hk2, hx2x, henv2, hf2, hc2, hT2h, hoth2⟩ :=
        listNext_pair hx1 hk1' hf1 (by rw [hc1]; exact hw.cell) hw.fc hfn1 hcn1 hoj.1 hjW1
          hjcf.2 hjcf.1 hne hp hsp hv1
          (by rw [hj1]; exact hdr.anchored.mono fun i hi => hx1W.used (hi.mono (by omega)))
      rw [hln] at hreach1
      have hTn : ¬ Used W1.heap W1.top.toNat (Fresh W1 0) := fresh_not_used hW1 0
      have hagW : ∀ i, Used W.heap W.top.toNat i → i ≠ c → i ≠ f → W2.heap[i]! = W.heap[i]! :=
        fun i hi hic hif => by
          rw [hoth2 i hif hic (fun e => hTn (e ▸ hx1W.used hi)), hag1 i hi]
      have hds : ∀ t, t ≤ W.top.toNat → DataSame W.heap W2.heap t := fun t ht i hi hk => by
        have hcf := hdata (H := W.heap) (i := i) hc1.symm (by rw [hag1 f hfW]) hk
        exact hagW i (hi.mono ht) hcf.1 hcf.2
      have hsc2 : ScopeRep W2.heap W2.top.toNat W2.env σ := by
        rw [henv2]
        exact (hw.scope.same (hds _ le_rfl)).keep (Keep.refl (fun _ => none) _ _) (by omega)
      have hfT : f ≠ Fresh W1 0 := fun e => hTn (e ▸ hfn1.2)
      have hcT : c ≠ Fresh W1 0 := fun e => hTn (e ▸ hcn1.2)
      have hfb : footList W2.heap W2.x b = footList W.heap (W.heap[j]!).a b := by
        rw [hx2x, hj1]; exact hdb.footList_same (hds _ (by omega))
      have hfr : footList W2.heap (W1.heap[j]!).b r = footList W.heap (W.heap[j]!).b r := by
        rw [hj1]; exact hdr.footList_same (hds _ (by omega))
      have hpair : footList W.heap wrest (.pair b r) =
          j :: (footList W.heap (W.heap[j]!).a b ++ footList W.heap (W.heap[j]!).b r) := by
        rw [hoj.1, footList_pair_ref _ (by have := hoj.2.2.2; omega)]
      have htree := hw.tree
      rw [hpair] at htree
      have hw2 : WalkAt tc m0 W2 f (Fresh W1 0) K (W1.heap[j]!).b b r σ :=
        ⟨hx2, hmode2, by rw [hx2x, hj1]; exact hdb.same (hds _ (by omega)),
          by rw [hj1]; exact hdr.same (hds _ (by omega)), hsc2, hk2, by rw [hf2, henv2],
          by rw [hT2h], by rw [hT2h], hfn1.mono htop2 (by rw [hf2, hf1]), hT2, hfT, by
            rw [hfb, hfr]
            exact ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).nodup htree⟩
      obtain ⟨n2, W', hr2, hwe⟩ := hrec b r rfl b W2 f (Fresh W1 0) K (W1.heap[j]!).b σ
        (by simp only [datumSize] at hN ⊢; omega) (by simp only [datumSize] at hlen ⊢; omega) hw2
      refine ⟨n1 + 1 + n2, W', hreach1.trans hr2, hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms,
        hwe.plain, ?_⟩
      rcases hwe.out with ⟨hst', hlt'⟩ |
          ⟨es, p, hres, hx', hm', hk', hv', htop', hroom', hun', hch', hnd', hsub'⟩ |
          ⟨err, hres, hroom', hag', hfix', hU', hsyn'⟩
      · refine Or.inl ⟨hst', ?_⟩
        rw [hroom2] at hlt'; unfold expCost at hroom1; simp only [datumCost]; omega
      · have hU2 : ∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f →
            Used W2.heap W2.top.toNat i ∧ i ≠ Fresh W1 0 := fun i hi hic hif => by
          have hiT : i ≠ Fresh W1 0 := fun e => hTn (e ▸ hi)
          refine ⟨⟨hi.1, by have := hi.2.1; omega, ?_⟩, hiT⟩
          rw [hoth2 i hif hic hiT]; exact hi.2.2
        have hun1 : ∀ i, Used W1.heap W1.top.toNat i → i ≠ c → i ≠ f →
            W'.heap[i]! = W1.heap[i]! := fun i hi hic hif => by
          obtain ⟨hu2, hiT⟩ := hU2 i hi hic hif
          rw [hun' i hu2 hiT hif, hoth2 i hif hic hiT]
        refine Or.inr (Or.inl ⟨e :: es, p, expandList_cons hea hres, hx', hm', hk', hv',
          by omega, ?_, fun i hi hic hif => by rw [hun1 i (hx1W.used hi) hic hif, hag1 i hi], ?_,
          ?_, ?_⟩)
        · rw [hroom2] at hroom'; unfold expCost at hroom1; simp only [datumCost]; omega
        · have hcU2 : Used W2.heap W2.top.toNat c :=
            ⟨hcn1.2.1, by have := hcn1.2.2.1; omega, by
              rw [hc2]; exact (NewKind.code C_CHAIN).ne_zero⟩
          have hWc : W'.heap[c]! = W2.heap[c]! := hun' c hcU2 hcT (Ne.symm hw.fc)
          have hcn' : NewIn m0 W' c :=
            hcn1.mono (by omega) (by rw [hWc, hc2, hc1, hw.cell])
          refine .cons ⟨rfl, hcW.1, hcn', hc24, 0, by rw [hWc, hc2]; rfl⟩ ?_
            (by rw [hWc, hc2]; exact hch')
          rw [hWc, hc2]
          exact hcode' W' hx' hun1 (by omega)
        · have hcU2 : Used W2.heap W2.top.toNat c :=
            ⟨hcn1.2.1, by have := hcn1.2.2.1; omega, by
              rw [hc2]; exact (NewKind.code C_CHAIN).ne_zero⟩
          have hWc : W'.heap[c]! = W2.heap[c]! := hun' c hcU2 hcT (Ne.symm hw.fc)
          simp only [chainFoot_cons_ref _ hc61, hWc, hc2]
          rw [hfoot' W' hun1]
          exact nodup_append_of_parts hl.1 hnd' (fun x hx => hl.2 x hx)
            (fun x hx => by have := hsub' x hx; rwa [hfb, hfr] at this)
            ((List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)).nodup htree)
        · have hcU2 : Used W2.heap W2.top.toNat c :=
            ⟨hcn1.2.1, by have := hcn1.2.2.1; omega, by
              rw [hc2]; exact (NewKind.code C_CHAIN).ne_zero⟩
          have hWc : W'.heap[c]! = W2.heap[c]! := hun' c hcU2 hcT (Ne.symm hw.fc)
          simp only [chainFoot_cons_ref _ hc61, hWc, hc2]
          rw [hfoot' W' hun1, hpair]
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (hl.2 x hx)
          · have := hsub' x hx
            rw [hfb, hfr] at this
            exact List.mem_append_right _ (List.mem_cons_of_mem _ this)
      · refine Or.inr (Or.inr ⟨err, expandList_error hea hres, ?_, hag', hfix', fun i hi => hU' i ?_,
          hsyn'⟩)
        rotate_left
        · have hi1 := hx1W.used hi
          refine ⟨hi1.1, by have := hi1.2.1; omega, ?_⟩
          by_cases e1 : i = f
          · rw [e1, hf2]; show kindByte (mkKind K_FRAME X_LIST 0) ≠ 0
            rw [kindByte_frame _ _ (by decide)]; decide
          · by_cases e2 : i = c
            · rw [e2, hc2]; exact (NewKind.code C_CHAIN).ne_zero
            · rw [hoth2 i e1 e2 (fun e => hTn (e ▸ hi1))]; exact hi1.2.2
        rw [hroom2] at hroom'; unfold expCost at hroom1; simp only [datumCost]; omega
    · have hsp0 : Spent t0 m0 (node (cellSet W1 c) C_CHAIN 0 NONE 0) :=
        Spent.of_full hcx ht0 hs0.noSyms (by show room W1 = 0; omega) _ _ _ _ _
      have hspent : Spent t0 m0 (listNext W1) := by
        rw [listNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz, hne, hp]
        simp only [Bool.false_eq_true, if_false, if_true]
        exact (((hsp0.setB _ _).setB _ _).setC _ _).upd _ _ _ _ _ _
      refine ⟨n1 + 1, _, hreach1, hspent.inv, hspent.regs, hspent.top_le, hspent.noSyms,
        hspent.plain, Or.inl ⟨hspent.status, ?_⟩⟩
      unfold expCost at hroom1; simp only [datumCost]; omega
  · have hne : (wrest == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hnil (hw.rest.eq_nil.mp h)
    have hnp : isPair (cellSet W1 c).heap wrest = false := by
      rw [isPair_datum hrest1]
      cases rest with
      | nil => exact absurd rfl hnil
      | pair b r => exact absurd ⟨b, r, rfl⟩ hpr
      | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
    have hres : expandList (.pair a rest) = .ok ([e], false) := by
      refine expandList_cons hea ?_
      cases rest with
      | nil => exact absurd rfl hnil
      | pair b r => exact absurd ⟨b, r, rfl⟩ hpr
      | _ => rfl
    refine hend false hres ?_
    rw [listNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz, hne, hnp]; rfl

/-- The walk of a list: from the expansion of an element under the frame `X_LIST`, the run ends
with the first error, out of space, or the token of the list's end above the owner's frame, the
chain of the codes of the elements from the current cell. -/
theorem list_walk {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m0 : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m0 d0 σ0) :
    ∀ rest, WalkSpec names src t0 tc N m0 rest := by
  intro rest
  induction rest with
  | pair b r _ ihr =>
    exact fun _ _ _ _ _ _ _ hN hlen hw => walk_one IH hs0 hN hlen hw fun _ _ e => by
      cases e; exact ihr
  | _ => exact fun _ _ _ _ _ _ _ hN hlen hw => walk_one IH hs0 hN hlen hw fun _ _ e => by cases e

end Demos.Scheme.Refinement
