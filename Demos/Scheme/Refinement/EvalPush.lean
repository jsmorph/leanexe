module

public import Demos.Scheme.Refinement.EvalBase

@[expose] public section

/-! The rules of part R3 that push one frame and evaluate a subexpression: a call evaluates its
operator above a frame `E_FN` (§4.1.3), `if` its test above `E_IF` (§4.1.5), and `set!` its
expression above `E_LSET` or `E_GSET` (§4.1.6).  `stepEnd_push` states the end of such a step once
for all three: the new frame lies at the slot of the allocation, every slot in use is unchanged,
and the invariants of evaluation hold with the same map. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The invariants of evaluation depend on the arena, the allocation index, the status, the
output buffer, the chain of symbols, and the free list, whose equations hold by `rfl` at every use
that keeps the free list. -/
theorem EvalOk.congr {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (he : EvalOk φ T m s)
    (h1 : m'.heap = m.heap) (h2 : m'.cap = m.cap) (h3 : m'.top = m.top) (h4 : m'.out = m.out)
    (h5 : m'.outLen = m.outLen) (h6 : m'.outCap = m.outCap) (h7 : m'.status = m.status)
    (h8 : m'.syms = m.syms) (h9 : m'.free = m.free := by rfl) (h10 : m'.nfree = m.nfree := by rfl) :
    EvalOk φ T m' s := by
  obtain ⟨hinv, hlive, hmap, hstore, hglob, hsyms, hwf, hchain, hfresh, hlinks, hun⟩ := he
  exact ⟨hinv.of_eq h1 h2 h3 h4 h5 h6 h9 h10, by rw [h7]; exact hlive, by rw [h1, h3]; exact hmap,
    by rw [h1, h3]; exact hstore, by rw [h1, h3]; exact hglob, by rw [h1, h3]; exact hsyms,
    by rw [h1, h3]; exact hwf, by rw [h1, h3, h8]; exact hchain, by rw [h1, h3]; exact hfresh,
    by rw [h1, h3]; exact hlinks, by rw [h1, h3]; exact hun⟩

/-- An allocation of a slot that is no symbol and that no location names keeps the invariants of
evaluation. -/
theorem EvalOk.alloc0 {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (h : 0 < room m) (kind a b c d : UInt64)
    (hks : Plain (kindByte kind)) (hmk : kind &&& MARKED = 0 := by decide) :
    EvalOk φ T (allocSlot m kind a b c d) s := by
  have hm := he.inv
  obtain ⟨hinv, ht, hag, -, hns, -⟩ := allocSlot_core hm h hks hmk a b c d
  obtain ⟨hst, hsy, -, -⟩ := allocSlot_regs hm h kind a b c d
  exact EvalOk.ext_core hT he hinv (by rw [hst]; exact he.live) ht hag
    (fun i hi => by rw [(hns i hi).2]; exact hks.1) hsy (allocSlot_links hm h hks a b c d he.links)
    (Grows.refl φ m.heap _) (he.map.mono (keep_of_agree φ hag) ht) (List.prefix_refl _) rfl
    (fun l q e e' => by rw [e] at e'; cases e') (fun _ _ hn => hn)

/-- The source location that a step of the evaluator takes from the kind word `kind` of a code
node or a frame: its count, or `loc` when the count is 0. -/
def locOf (m : Machine) (kind : UInt64) : UInt64 :=
  if countOf kind != 0 then countOf kind else m.loc

/-- A step that pushes a frame of subkind `sub` with the count `n` and the fields `b` and `cc`,
sets `loc` to `lc`, and evaluates the code `x` in the same environment.  `hk` builds the
continuation of the new frame, at the slot of the allocation, in the arena after it. -/
theorem stepEnd_push {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine}
    {c : Config} {sub n lc b cc x : UInt64} {e : Expr} {ρ : Env} {k' : List Frame} {s : State}
    (hT : T.Stable) (he : EvalOk φ T m s) (hmode : m.mode = EVAL) (hsub : sub < 65536)
    (hcost : stepCost pc c = 8)
    (hx : RunCode φ m.heap m.top.toNat (ρ.map Prod.fst) x e)
    (henv : EnvRep φ m.heap m.top.toNat m.env ρ)
    (hk : ∀ (h1 : Array Slot) (t1 : Nat), Keep φ m.heap m.top.toNat h1 → m.top.toNat ≤ t1 →
      h1[Fresh m 0]! = ⟨mkKind K_FRAME sub n, m.k, b, cc, 0⟩ →
      FrameAt h1 t1 (ref (Fresh m 0)) (Fresh m 0) sub n →
      KontRep φ h1 t1 T (ref (Fresh m 0)) k')
    (hsf : sub < 256 ∧ sub ≠ E_TOP ∧ sub ≠ E_GDEF ∧ (sub = E_GSET →
      ∃ j, Used m.heap m.top.toNat j ∧ kindByte (m.heap[j]!).kind = K_CODE ∧
        subOf (m.heap[j]!).kind = C_GSET ∧ (m.heap[j]!).a = b) :=
      by exact ⟨by decide, by decide, by decide, fun e => absurd e (by decide)⟩) :
    StepEnd pc T φ m { pushFrameN m sub n b cc 0 with x := x, loc := lc } c (.eval e ρ k' s) := by
  have hm := he.inv
  by_cases h : 0 < room m
  · have hka := keep_alloc φ hm (mkKind K_FRAME sub n) m.k b cc 0
    have hslot := allocSlot_get hm h (mkKind K_FRAME sub n) m.k b cc 0 (Fresh m 0)
    rw [if_pos rfl] at hslot
    have htop := allocSlot_top_le hm (mkKind K_FRAME sub n) m.k b cc 0
    have hFt := fresh_lt_allocSlot_top hm h (mkKind K_FRAME sub n) m.k b cc 0
    have hev := he.alloc0 hT h (mkKind K_FRAME sub n) m.k b cc 0
      (by rw [kindByte_frame sub n hsub]; decide) (mkKind_and_marked (by decide) hsub)
    have hpush : pushFrameN m sub n b cc 0 =
        { allocSlot m (mkKind K_FRAME sub n) m.k b cc 0 with k := ref (Fresh m 0) } := by
      simp only [pushFrameN, allocSlot_val hm h]
    have hfo : NewFrameOk (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).heap
        (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).top.toNat (Fresh m 0) := by
      intro _
      rw [hslot]
      show subOf (mkKind K_FRAME sub n) ≠ E_TOP ∧ subOf (mkKind K_FRAME sub n) ≠ E_GDEF ∧
        (subOf (mkKind K_FRAME sub n) = E_GSET → _)
      rw [subOf_mkKind (by decide) hsf.1]
      refine ⟨hsf.2.1, hsf.2.2.1, fun e => ?_⟩
      obtain ⟨j, hj, hjk, hjs, hja⟩ := hsf.2.2.2 e
      have hkf : kindByte (mkKind K_FRAME sub n) ≠ 0 := by rw [kindByte_frame sub n hsub]; decide
      exact ⟨j, (allocSlot_used hm h hkf _ _ _ _ j).mpr (Or.inl hj),
        by rw [allocSlot_get_used hm _ _ _ _ _ hj]; exact hjk,
        by rw [allocSlot_get_used hm _ _ _ _ _ hj]; exact hjs,
        by rw [allocSlot_get_used hm _ _ _ _ _ hj]; exact hja⟩
    rw [hpush]
    refine ⟨φ, Grows.refl φ m.heap _, hka,
      by rw [allocSlot_ok hm h]; exact ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, StepNew.alloc' hm h
        (by rw [kindByte_frame sub n hsub]; decide) _ _ _ _ hfo⟩⟩
    · show (allocSlot m _ _ _ _ _).mode = EVAL
      rw [allocSlot_ok hm h]; exact hmode
    · show RunCode φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat _ x e
      exact hx.keep hka (fun _ _ e => e) htop
    · show EnvRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat
        (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).env ρ
      rw [show (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).env = m.env by
        rw [allocSlot_ok hm h]]
      exact henv.keep hka (fun _ _ e => e) htop
    · show KontRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T _ k'
      exact hk _ _ hka htop hslot ⟨⟨rfl, fresh_pos hm 0, hFt, fresh_lt24 hm h⟩, by rw [hslot]⟩
    · exact hev.congr rfl rfl rfl rfl rfl rfl rfl rfl
    · show room m ≤ room (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0) + _
      rw [allocSlot_room hm h, hcost]; omega
  · have hf : pushFrameN m sub n b cc 0 =
        { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val } := by
      unfold pushFrameN; rw [allocSlot_full hm (by omega), fail_eq he.live]
    rw [hf]
    refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, ?_⟩⟩
    rw [hcost]; omega

/-- The code node of `m.x` at slot `i` with subkind `sub`. -/
theorem evalStep_slot {m : Machine} {N : Nat → Prop} {i : Nat} {sub : UInt64}
    (hat : CodeAt m.heap N m.x i sub) (hsub : sub < 256) :
    slotAt m.heap m.x = m.heap[i]! ∧ subOf (m.heap[i]!).kind = sub := by
  have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.1; omega
  exact ⟨by rw [hat.1]; exact slotAt_ref _ hi24, hat.sub_eq hsub⟩

/-- A new frame at slot `i` below the bound `t`. -/
theorem frameAt_new {h1 : Array Slot} {t i : Nat} {sub n : UInt64} {a b c d : UInt64}
    (hslot : h1[i]! = ⟨mkKind K_FRAME sub n, a, b, c, d⟩) (hpos : 1 ≤ i) (hit : i < t)
    (hlt : i < 2 ^ 24) : FrameAt h1 t (ref i) i sub n :=
  ⟨⟨rfl, hpos, hit, hlt⟩, by rw [hslot]⟩

/-- A call evaluates its operator first (§4.1.3), above a frame `E_FN` that holds the operands. -/
theorem eval_app (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {f : Expr}
    {args : List Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.app f args) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.app f args) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.app f args) ρ k s)) := by
  obtain ⟨hmode, ⟨N, hN, hcode⟩, henv, hkr, he⟩ := hc
  cases hcode with
  | @app _ _ i _ _ hat hf hargs hlen =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    have hstep : evalStep m = { pushFrameN m E_FN (locOf m (m.heap[i]!).kind) (m.heap[i]!).b m.env 0
        with x := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } := by
      unfold evalStep locOf; simp only [hslot, hsub]; simp [C_CONST, C_LREF, C_GREF, C_APP]
    refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep]
    refine stepEnd_push hT he hmode (by decide) rfl ⟨N, hN, hf⟩ henv
      fun h1 t1 hka ht1 hslot1 hfr => ?_
    exact .fn hfr
      (by rw [hslot1]; exact (show RunChain φ m.heap m.top.toNat _ _ _ from
        ⟨N, hN, hargs⟩).keep hka (fun _ _ e => e) ht1) hlen
      (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) ht1)
      (by rw [hslot1]; exact hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka
        (Grows.refl φ m.heap _) ht1 hr) hka (Grows.refl φ m.heap _) ht1)

theorem ChainRep.cons_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {e : Expr} {es : List Expr}
    (hc : ChainRep h t N K σ w (e :: es)) :
    ∃ j, CodeAt h N w j C_CHAIN ∧ CodeRep h t N K σ (h[j]!).a e ∧
      ChainRep h t N K σ (h[j]!).b es := by
  cases hc with
  | cons hat he hes => exact ⟨_, hat, he, hes⟩

/-- `if` evaluates its test (§4.1.5), above a frame `E_IF` that holds the chain of the three
expressions. -/
theorem eval_ite (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {c a b : Expr}
    {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.ite c a b) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.ite c a b) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.ite c a b) ρ k s)) := by
  obtain ⟨hmode, ⟨N, hN, hcode⟩, henv, hkr, he⟩ := hc
  cases hcode with
  | @ite _ _ i _ _ _ hat hch =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    obtain ⟨j, hatj, hcj, _⟩ := hch.cons_inv
    · have hfa : fa m.heap (m.heap[i]!).a = (m.heap[j]!).a := by
        unfold fa; rw [hatj.1, slotAt_ref _ (by have := hatj.2.2.2.1; omega)]
      have hstep : evalStep m =
          { pushFrameN m E_IF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a m.env 0
            with x := (m.heap[j]!).a, loc := locOf m (m.heap[i]!).kind } := by
        unfold evalStep locOf; simp only [hslot, hsub, hfa]
        simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF]
      refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
      rw [step_EVAL names src hmode, hstep]
      refine stepEnd_push hT he hmode (by decide) rfl ⟨N, hN, hcj⟩ henv
        fun h1 t1 hka ht1 hslot1 hfr => ?_
      exact .branch hfr
        (by rw [hslot1]; exact (show RunChain φ m.heap m.top.toNat _ _ _ from
          ⟨N, hN, hch⟩).keep hka (fun _ _ e => e) ht1)
        (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) ht1)
        (by rw [hslot1]; exact hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka
          (Grows.refl φ m.heap _) ht1 hr) hka (Grows.refl φ m.heap _) ht1)

/-- `set!` evaluates its expression (§4.1.6), above a frame `E_LSET` that holds the variable's
lexical address or `E_GSET` that holds its symbol. -/
theorem eval_set (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {x : Var}
    {e : Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.set x e) ρ k s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.set x e) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.set x e) ρ k s)) := by
  obtain ⟨hmode, ⟨N, hN, hcode⟩, henv, hkr, he⟩ := hc
  have hkr' : ∀ (h1 : Array Slot) (t1 : Nat), Keep φ m.heap m.top.toNat h1 → m.top.toNat ≤ t1 →
      KontRep φ h1 t1 T m.k k := fun h1 t1 hka ht1 =>
    hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka (Grows.refl φ m.heap _) ht1 hr) hka
      (Grows.refl φ m.heap _) ht1
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_EVAL names src hmode]
  cases hcode with
  | @lset _ _ i _ n _ hat ha hn24 hsi he' =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    have hstep : evalStep m =
        { pushFrameN m E_LSET (locOf m (m.heap[i]!).kind) (m.heap[i]!).a m.env 0
          with x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind } := by
      unfold evalStep locOf; simp only [hslot, hsub]
      simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF, C_LSET]
    rw [hstep]
    refine stepEnd_push hT he hmode (by decide) rfl ⟨N, hN, he'⟩ henv
      fun h1 t1 hka ht1 hslot1 hfr => ?_
    exact .assignL hfr (by rw [hslot1]; exact ha) hn24 hsi
      (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) ht1)
      (by rw [hslot1]; exact hkr' h1 t1 hka ht1)
  | @gset _ _ i y _ hat hsym hsi he' =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    have hstep : evalStep m =
        { pushFrameN m E_GSET (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0
          with x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind } := by
      unfold evalStep locOf; simp only [hslot, hsub]
      simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF, C_LSET, C_GSET]
    rw [hstep]
    refine stepEnd_push hT he hmode (by decide) rfl ⟨N, hN, he'⟩ henv
      (fun h1 t1 hka ht1 hslot1 hfr => ?_)
      ⟨by decide, by decide, by decide, fun _ => ⟨i, ⟨hat.2.1, hN i hat.2.2.1,
        by rw [hat.kind_byte (by decide)]; decide⟩, hat.kind_byte (by decide), hsub, rfl⟩⟩
    exact .assignG hfr (by rw [hslot1]; exact hsym.keep hka ht1) hsi
      (by rw [hslot1]; exact hkr' h1 t1 hka ht1)

end Demos.Scheme.Refinement
