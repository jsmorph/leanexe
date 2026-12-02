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
at slot `f` with the owner's frame `K` below it, and the current cell `c`. -/
structure WalkAt (tc : Nat) (m0 W : Machine) (f c : Nat) (K wrest : UInt64) (a rest : Datum)
    (σ : List Var) : Prop where
  ext : XExt m0 W
  mode : W.mode = EXPAND
  x : DatumRep W.heap tc W.x a
  rest : DatumRep W.heap tc wrest rest
  scope : ScopeRep W.heap W.top.toNat W.env σ
  k : W.k = ref f
  frame : W.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, W.env⟩
  cell : (W.heap[c]!).kind = codeKind C_CHAIN
  cellb : (W.heap[c]!).b = NONE
  f_lo : m0.top.toNat ≤ f
  f_lt : f < W.top.toNat
  c_lo : m0.top.toNat ≤ c
  c_lt : c < W.top.toNat
  fc : f ≠ c

/-- The end of a walk: out of space, the first error, or the token of the list's end returned to
the owner's frame `K` with the chain of the codes from the cell `c`, every other slot below the
walk's start unchanged but the frame `f`. -/
structure WEnd (t0 tc : Nat) (m0 W W' : Machine) (f c : Nat) (K : UInt64) (σ : List Var)
    (cost : Nat) (r : Except SyntaxError (List Expr × Bool)) : Prop where
  inv : Inv W'
  regs : ExpRegs m0 W'
  top_le : m0.top.toNat ≤ W'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < W'.top.toNat → kindByte (W'.heap[i]!).kind ≠ K_SYMBOL
  out : (W'.status = S_SPACE ∧ W.cap.toNat < W.top.toNat + cost) ∨
    (∃ es p, r = .ok (es, p) ∧ XExt m0 W' ∧ W'.mode = EXPANDED ∧ W'.k = K ∧
      W'.val = (if p then LISTDONE else LISTIMPROPER) ∧ W.top.toNat ≤ W'.top.toNat ∧
      W'.top.toNat ≤ W.top.toNat + cost ∧
      (∀ i < W.top.toNat, i ≠ c → i ≠ f → W'.heap[i]! = W.heap[i]!) ∧
      ChainRep W'.heap m0.top.toNat W'.top.toNat (ExpConst W'.heap tc) σ (ref c) es) ∨
    (∃ err, r = .error err ∧ W'.status ≠ 0 ∧ (∀ i < m0.top.toNat, W'.heap[i]! = m0.heap[i]!) ∧
      SynErr W'.heap W'.top.toNat W'.status W'.detail err)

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

/-- An extension along steps whose writes and allocations above the start have new kinds. -/
theorem XExt.of_heap {m0 W W' : Machine} (hx : XExt m0 W) (hinv : Inv W')
    (hlive : W'.status = 0) (htop : W.top.toNat ≤ W'.top.toNat) (hregs : ExpRegs W W')
    (hh : ∀ i < W'.top.toNat, (i < W.top.toNat ∧ W'.heap[i]! = W.heap[i]!) ∨
      (m0.top.toNat ≤ i ∧ NewKind (W'.heap[i]!).kind)) : XExt m0 W' := by
  have h0 := hx.top
  refine ⟨hinv, hlive, le_trans hx.top htop, fun i hi => ?_, fun i hi hi' => ?_,
    hx.regs.trans hregs⟩
  · rcases hh i (by omega) with ⟨_, e⟩ | ⟨h1, _⟩
    · rw [e]; exact hx.agree i hi
    · omega
  · rcases hh i hi' with ⟨h1, e⟩ | ⟨_, hk⟩
    · rw [e]; exact hx.kinds i hi h1
    · exact hk

/-- `listNext` before a further element, with a free slot for its cell `T`. -/
theorem listNext_pair {m0 W1 : Machine} {f c j : Nat} {K wrest envw : UInt64}
    (hx : XExt m0 W1) (hk : W1.k = ref f)
    (hf : W1.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, envw⟩)
    (hc : (W1.heap[c]!).kind = codeKind C_CHAIN) (hfc : f ≠ c) (hflo : m0.top.toNat ≤ f)
    (hclo : m0.top.toNat ≤ c) (hflt : f < W1.top.toNat) (hclt : c < W1.top.toNat)
    (hj : wrest = ref j) (hjc : j < m0.top.toNat) (hne : (wrest == NILV) = false)
    (hp : isPair (cellSet W1 c).heap wrest = true) (hsp : W1.top < W1.cap) :
    ∃ W2, listNext W1 = W2 ∧ XExt m0 W2 ∧ W2.top.toNat = W1.top.toNat + 1 ∧
      W2.mode = EXPAND ∧ W2.k = ref f ∧ W2.x = (W1.heap[j]!).a ∧ W2.env = envw ∧
      W2.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, (W1.heap[j]!).b, ref W1.top.toNat, envw⟩ ∧
      W2.heap[c]! = ⟨codeKind C_CHAIN, W1.val, ref W1.top.toNat, (W1.heap[c]!).c,
        (W1.heap[c]!).d⟩ ∧
      W2.heap[W1.top.toNat]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ ∧
      ∀ i, i ≠ f → i ≠ c → i ≠ W1.top.toNat → W2.heap[i]! = W1.heap[i]! := by
  have hm := hx.inv
  have h1 := hm.top_pos
  have hT : W1.top.toNat < W1.cap.toNat := hsp
  have hcap := hm.cap_le
  have hf61 : f < 2 ^ 61 := by omega
  have hc61 : c < 2 ^ 61 := by omega
  have hj61 : j < 2 ^ 61 := by omega
  have hm0 := hx.top
  have hcsz : c < W1.heap.size := by rw [hm.size]; omega
  have hfsz : f < W1.heap.size := by rw [hm.size]; omega
  have hTsz : W1.top.toNat < W1.heap.size := by rw [hm.size]; omega
  rw [listNext_eq hk hf hfc hf61 hc61 hcsz, hne, hp]
  simp only [Bool.false_eq_true, if_false, if_true]
  have hn : node (cellSet W1 c) C_CHAIN 0 NONE 0 =
      { cellSet W1 c with
          heap := (cellSet W1 c).heap.set! W1.top.toNat ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
          val := ref W1.top.toNat
          top := W1.top + 1 } := by
    unfold node; rw [allocSlot_ok (m := cellSet W1 c) hm.free hsp]
    have e : mkRef W1.top = ref W1.top.toNat := mkRef_eq_ref (by omega)
    simp only [cellSet, e]
  rw [hn]
  simp only [cellSet, setB_eq _ hc61, setB_eq _ hf61, setC_eq _ hf61, fb_at _ hj61, fa_at _ hj61,
    fd_at _ hf61, hj, set_get, Array.size_set!, hcsz, hfsz, hTsz]
  have hfT : f ≠ W1.top.toNat := by omega
  have hcT : c ≠ W1.top.toNat := by omega
  have hjf : j ≠ f := by omega
  have hjcc : j ≠ c := by omega
  have hjT : j ≠ W1.top.toNat := by omega
  simp only [hfT, hcT, hjf, hjcc, hjT, hfc, if_false, if_true, hf]
  have htop := top_succ_toNat hm hsp
  refine ⟨_, rfl, XExt.of_heap hx ⟨by simp [hm.size], hm.cap_le,
    by show 1 ≤ (W1.top + 1).toNat; omega, by show (W1.top + 1).toNat ≤ max W1.cap.toNat 1; omega, hm.out_size,
    hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩ hx.live (by show _ ≤ (W1.top + 1).toNat; omega) rfl ?_,
    htop, rfl, hk, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change i < (W1.top + 1).toNat at hi
    by_cases e1 : i = f
    · subst e1; refine Or.inr ⟨hflo, ?_⟩
      simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true]
      exact NewKind.frame _ _
    by_cases e2 : i = c
    · subst e2; refine Or.inr ⟨hclo, ?_⟩
      simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true, e1, if_false]
      rw [hc]; exact NewKind.code _
    by_cases e3 : i = W1.top.toNat
    · subst e3; refine Or.inr ⟨by omega, ?_⟩
      simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true, e1, e2, if_false]
      exact NewKind.code _
    · left; refine ⟨by omega, ?_⟩
      simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, e1, e2, e3, if_false]
  · simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true]
  · simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true, Ne.symm hfc, if_false, hc]
  · simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, if_true, Ne.symm hfT, Ne.symm hcT,
      if_false]
  · intro i e1 e2 e3
    simp only [set_get, Array.size_set!, hcsz, hfsz, hTsz, e1, e2, e3, if_false]

theorem cellSet_heap {M : Machine} {c : Nat} (hcsz : c < M.heap.size) (i : Nat) :
    (cellSet M c).heap[i]! = if i = c then ⟨(M.heap[c]!).kind, M.val, (M.heap[c]!).b,
      (M.heap[c]!).c, (M.heap[c]!).d⟩ else M.heap[i]! := set_get hcsz _ i

/-- `cellSet` extends the walk's machine. -/
theorem XExt.cellSet {m0 W : Machine} {c : Nat} (hx : XExt m0 W) (hlo : m0.top.toNat ≤ c)
    (hk : NewKind (W.heap[c]!).kind) : XExt m0 (cellSet W c) := hx.write hlo _ hk

/-- Code moved to a later arena that keeps its nodes and the slots below the owner's start `b`,
with new kinds between `b` and the code's range. -/
theorem CodeRep.move {h h' : Array Slot} {tc b lo hi : Nat} (htc : tc ≤ b) (hb : b ≤ lo)
    (hk : ∀ i, b ≤ i → i < lo → NewKind (h[i]!).kind) (hbelow : ∀ i < b, h'[i]! = h[i]!)
    (hrange : ∀ i, lo ≤ i → i < hi → h'[i]! = h[i]!) {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h lo hi (ExpConst h tc) σ w e) : CodeRep h' lo hi (ExpConst h' tc) σ w e :=
  CodeRep.frame (fun i h1 h2 _ => hrange i h1 h2)
    (fun _ _ hs => ((hs.lower hk).same (DataSame.of_agree hbelow)).keep
      (Keep.refl (fun _ => none) _ _) hb)
    (fun _ _ _ _ _ hk => hk.same fun i hi => hbelow i (by omega)) hc

/-- The recursion of the walk: the statement for the elements after `rest`'s first. -/
def WalkSpec (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc N : Nat) (m0 : Machine)
    (rest : Datum) : Prop :=
  ∀ (a : Datum) (W : Machine) (f c : Nat) (K wrest : UInt64) (σ : List Var),
    datumSize (.pair a rest) < N → σ.length + datumSize (.pair a rest) < 2 ^ 24 →
    WalkAt tc m0 W f c K wrest a rest σ →
    ∃ n W', Reach names src n W W' ∧
      WEnd t0 tc m0 W W' f c K σ (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest))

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
    ∃ n W', Reach names src n W W' ∧
      WEnd t0 tc m0 W W' f c K σ (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest)) := by
  have hx := hw.ext
  have hW := hx.inv
  have hm0 := hs0.inv
  have h0 := hm0.top_pos
  have htc := hs0.tc_le
  have hdc := datumCost_pos rest
  have hxt := hx.top
  have hclo := hw.c_lo
  have hflo := hw.f_lo
  have hstart : XStart t0 tc W a σ := hs0.sub hx (.dat hw.x) (fun _ => hw.x) hw.scope
    (by simp only [datumSize] at hlen; omega) (fun h => absurd (hw.mode.symm.trans h) (by decide))
  obtain ⟨n1, W1, hr1, he1⟩ := IH a (by simp only [datumSize] at hN; omega) names src t0 tc W σ _
    hstart (modeResult_expand hw.mode a)
  have htle := he1.top_le
  rcases he1.out with ⟨hst, hlt⟩ | ⟨e, hea, hst, hmode, hk1, htop1, hag1, hkinds1, hcode⟩ |
      ⟨err, hea, hst, hag1, hsyn⟩
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      Or.inl ⟨hst, ?_⟩⟩
    unfold expCost at hlt; omega
  rotate_left
  · refine ⟨n1, W1, hr1, he1.inv, hx.regs.trans he1.regs, by omega, he1.noSyms,
      Or.inr (Or.inr ⟨err, by simp [expandList, hea], hst, fun i hi => ?_, hsyn⟩)⟩
    rw [hag1 i (by have := hx.top; omega)]; exact hx.agree i hi
  -- the code of `a` returns to the frame `X_LIST`
  have hx1 : XExt m0 W1 := ⟨he1.inv, hst, le_trans hx.top he1.top_le,
    fun i hi => by rw [hag1 i (by have := hx.top; omega)]; exact hx.agree i hi,
    fun i hi hi' => by
      by_cases e' : i < W.top.toNat
      · rw [hag1 i e']; exact hx.kinds i hi e'
      · exact hkinds1 i (by omega) hi', hx.regs.trans he1.regs⟩
  have hW1 := he1.inv
  have hflt := hw.f_lt
  have hclt := hw.c_lt
  have hf61 : f < 2 ^ 61 := by have := hW.top_lt; omega
  have hc61 : c < 2 ^ 61 := by have := hW.top_lt; omega
  have hk1' : W1.k = ref f := by rw [hk1, hw.k]
  have hf1 : W1.heap[f]! = ⟨mkKind K_FRAME X_LIST 0, K, wrest, ref c, W.env⟩ := by
    rw [hag1 f hflt]; exact hw.frame
  have hc1 : W1.heap[c]! = W.heap[c]! := hag1 c hclt
  have hcsz : c < W1.heap.size := lt_size_of_top hW1 (by have := hw.c_lo; omega)
    (by have := he1.top_le; omega)
  have hstep : step names src W1 = listNext W1 :=
    (step_EXPANDED names src hmode).trans (expandReturn_list hk1' hf61 hf1 (subOf_frame _ _))
  have hreach1 : Reach names src (n1 + 1) W (listNext W1) :=
    hr1.trans (by rw [← hstep]; exact Reach.one hst (by rw [hmode]; decide))
  have hrest1 : DatumRep (cellSet W1 c).heap tc wrest rest := by
    refine hw.rest.same (DataSame.of_agree fun i hi => ?_)
    rw [cellSet_heap hcsz, if_neg (by have := hw.c_lo; omega), hag1 i (by omega)]
  have hcode' : ∀ (W' : Machine), (∀ i < m0.top.toNat, W'.heap[i]! = m0.heap[i]!) →
      (∀ i, W.top.toNat ≤ i → i < W1.top.toNat → W'.heap[i]! = W1.heap[i]!) →
      (∀ i, m0.top.toNat ≤ i → i < W.top.toNat → NewKind (W'.heap[i]!).kind) →
      W1.top.toNat ≤ W'.top.toNat →
      CodeRep W'.heap m0.top.toNat W'.top.toNat (ExpConst W'.heap tc) σ W1.val e := by
    intro W' hb hr hk hle
    refine CodeRep.widen (lo := W.top.toNat) hx.top h0 hle (fun _ _ hs => hs.lower hk) ?_
    refine CodeRep.move (b := m0.top.toNat) htc hx.top (fun i h1 h2 => hx1.kinds i h1 (by omega))
      (fun i hi => by rw [hb i hi, hx1.agree i hi]) hr hcode
  have hcx : XExt m0 (cellSet W1 c) :=
    hx1.cellSet hclo (by rw [hc1, hw.cell]; exact NewKind.code _)
  have hS : (cellSet W1 c).heap[c]! = ⟨(W.heap[c]!).kind, W1.val, NONE, (W.heap[c]!).c,
      (W.heap[c]!).d⟩ := by rw [cellSet_heap hcsz, if_pos rfl, hc1, hw.cellb]
  have hS' : ∀ i, i ≠ c → (cellSet W1 c).heap[i]! = W1.heap[i]! := fun i hi => by
    rw [cellSet_heap hcsz, if_neg hi]
  -- the end of the list: the token, the chain of one cell
  have hend : ∀ (p : Bool), expandList (.pair a rest) = .ok ([e], p) →
      listNext W1 = listEnd (cellSet W1 c) K (if p then LISTDONE else LISTIMPROPER) →
      ∃ n W', Reach names src n W W' ∧ WEnd t0 tc m0 W W' f c K σ
        (32 * (datumCost a + datumCost rest)) (expandList (.pair a rest)) := by
    intro p hres hln
    rw [hln] at hreach1
    have X' : XExt m0 (listEnd (cellSet W1 c) K (if p then LISTDONE else LISTIMPROPER)) :=
      hcx.upd _ _ _ _ _ _
    refine ⟨n1 + 1, _, hreach1, X'.inv, X'.regs, X'.top, X'.noSyms hs0.noSyms,
      Or.inr (Or.inl ⟨[e], p, hres, X', rfl, rfl, rfl, htle, ?_, ?_, ?_⟩)⟩
    · show W1.top.toNat ≤ _; unfold expCost at htop1; omega
    · intro i hi hic _
      show (cellSet W1 c).heap[i]! = _
      rw [hS' i hic, hag1 i hi]
    · refine .cons ⟨rfl, h0, hclo, by show c < W1.top.toNat; omega, by have := hW.top_lt; omega,
        0, by show ((cellSet W1 c).heap[c]!).kind = mkKind K_CODE C_CHAIN 0; rw [hS]; exact hw.cell⟩
        ?_
        (by show ChainRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).b _; rw [hS]; exact .nil)
      show CodeRep _ _ _ _ _ ((cellSet W1 c).heap[c]!).a _
      rw [hS]
      exact hcode' _ X'.agree (fun i h1 _ => hS' i (by omega)) (fun i h1 h2 => X'.kinds i h1
        (by show i < W1.top.toNat; omega)) le_rfl
  by_cases hnil : rest = .nil
  · subst hnil
    have hw0 : wrest = NILV := hw.rest.eq_nil.mpr rfl
    refine hend true (expandList_cons hea rfl) ?_
    rw [listNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz, hw0]; rfl
  by_cases hpr : ∃ b r, rest = .pair b r
  · obtain ⟨b, r, rfl⟩ := hpr
    obtain ⟨j, nj, hoj, hkj, hdb, hdr⟩ := hw.rest.pair_inv
    have hjt : j < tc := hoj.2.2.1
    have hne : (wrest == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact absurd (hw.rest.eq_nil.mp h) (by simp)
    have hp : isPair (cellSet W1 c).heap wrest = true := by rw [isPair_datum hrest1]; rfl
    have hj1 : W1.heap[j]! = W.heap[j]! := hag1 j (by omega)
    by_cases hsp : W1.top < W1.cap
    · obtain ⟨W2, hln, hx2, htop2, hmode2, hk2, hx2x, henv2, hf2, hc2, hT2, hoth2⟩ :=
        listNext_pair hx1 hk1' hf1 (by rw [hc1]; exact hw.cell) hw.fc hflo hclo (by omega)
          (by omega) hoj.1 (by omega) hne hp hsp
      rw [hln] at hreach1
      have hag2 : ∀ i < tc, W2.heap[i]! = W.heap[i]! := fun i hi => by
        rw [hx2.agree i (by omega), hx.agree i (by omega)]
      have hsame : DataSame W.heap W2.heap tc := DataSame.of_agree hag2
      have hds : DataSame W.heap W2.heap W.top.toNat := by
        intro i hi hk
        by_cases e1 : i = f
        · subst e1; rw [hw.frame] at hk
          rcases hk with ⟨_, h2⟩ | h2
          · exact absurd (kindByte_frame _ _ (by decide)) h2
          · exact absurd (show mkKind K_FRAME X_LIST 0 = mkKind K_FRAME X_SCOPE 0 from h2)
              (by decide)
        by_cases e2 : i = c
        · subst e2; rw [hw.cell] at hk
          rcases hk with ⟨h2, _⟩ | h2
          · exact absurd (kindByte_codeKind _ (by decide)) h2
          · exact absurd h2 (by decide)
        rw [hoth2 i e1 e2 (by omega), hag1 i hi]
      have hsc2 : ScopeRep W2.heap W2.top.toNat W2.env σ := by
        rw [henv2]; exact (hw.scope.same hds).keep (Keep.refl (fun _ => none) _ _) (by omega)
      have hw2 : WalkAt tc m0 W2 f W1.top.toNat K (W1.heap[j]!).b b r σ :=
        ⟨hx2, hmode2, by rw [hx2x, hj1]; exact hdb.same hsame,
          by rw [hj1]; exact hdr.same hsame, hsc2, hk2, by rw [hf2, henv2], by rw [hT2], by rw [hT2], hflo, by omega,
          by omega, by omega, by omega⟩
      obtain ⟨n2, W', hr2, hwe⟩ := hrec b r rfl b W2 f W1.top.toNat K (W1.heap[j]!).b σ
        (by simp only [datumSize] at hN ⊢; omega) (by simp only [datumSize] at hlen ⊢; omega) hw2
      have hcap2 : W2.cap = W.cap := hx2.regs.cap.trans hx.regs.cap.symm
      refine ⟨n1 + 1 + n2, W', hreach1.trans hr2, hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, ?_⟩
      rcases hwe.out with ⟨hst', hlt'⟩ | ⟨es, p, hres, hx', hm', hk', hv', hlo', hhi', hun', hch'⟩ |
          ⟨err, hres, hst', hag', hsyn'⟩
      · refine Or.inl ⟨hst', ?_⟩
        rw [hcap2, htop2] at hlt'; unfold expCost at htop1; simp only [datumCost]; omega
      · refine Or.inr (Or.inl ⟨e :: es, p, expandList_cons hea hres, hx', hm', hk', hv',
          by omega, by unfold expCost at htop1; simp only [datumCost]; omega, ?_, ?_⟩)
        · intro i hi hic hif
          rw [hun' i (by omega) (by omega) hif, hoth2 i hif hic (by omega), hag1 i hi]
        · have hWc : W'.heap[c]! = W2.heap[c]! := hun' c (by omega) (by omega) (Ne.symm hw.fc)
          refine .cons ⟨rfl, h0, hclo, by omega, by have := hW.top_lt; omega,
            0, (congrArg Slot.kind (hWc.trans hc2)).trans rfl⟩ ?_ (by rw [hWc, hc2]; exact hch')
          rw [hWc, hc2]
          refine hcode' W' hx'.agree (fun i h1 h2 => ?_) (fun i h1 h2 => hx'.kinds i h1 (by omega))
            (by omega)
          rw [hun' i (by omega) (by omega) (by omega), hoth2 i (by omega) (by omega) (by omega)]
      · exact Or.inr (Or.inr ⟨err, expandList_error hea hres, hst', hag', hsyn'⟩)
    · have hsp0 : Spent t0 m0 W1.top.toNat (node (cellSet W1 c) C_CHAIN 0 NONE 0) :=
        Spent.of_full hcx hs0.noSyms hsp _ _ _ _ _
      have hspent : Spent t0 m0 W1.top.toNat (listNext W1) := by
        rw [listNext_eq hk1' hf1 hw.fc hf61 hc61 hcsz, hne, hp]
        simp only [Bool.false_eq_true, if_false, if_true]
        exact (((hsp0.setB _ _).setB _ _).setC _ _).upd _ _ _ _ _ _
      refine ⟨n1 + 1, _, hreach1, hspent.inv, hspent.regs, hspent.top_le, hspent.noSyms,
        Or.inl ⟨hspent.status, ?_⟩⟩
      have h1 := hspent.full
      have h2 := hspent.bound
      have h3 : (listNext W1).cap = W.cap := hspent.regs.cap.trans hx.regs.cap.symm
      simp only [UInt64.lt_iff_toNat_lt, h3] at h1
      unfold expCost at htop1; simp only [datumCost]; omega
  · have hne : (wrest == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hnil (hw.rest.eq_nil.mp h)
    have hnp : isPair (cellSet W1 c).heap wrest = false := by
      rw [isPair_datum hrest1]
      cases rest <;> simp_all [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]
    have hres : expandList (.pair a rest) = .ok ([e], false) := by
      refine expandList_cons hea ?_
      cases rest <;> simp_all [expandList]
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
