module

public import Demos.Scheme.Refinement.EvalBase

@[expose] public section

/-! The rules of part R3 that push one frame and evaluate a subexpression: a call evaluates its
operator above a frame `E_FN` (§4.1.3), `if` its test above `E_IF` (§4.1.5), and `set!` its
expression above `E_LSET` or `E_GSET` (§4.1.6).  `stepEnd_push` states the end of such a step once
for all three: the new frame lies at the old allocation index, every older slot is unchanged, and
the invariants of evaluation hold with the same map. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The invariants of evaluation depend on the arena, the allocation index, the status, the
output buffer, the chain of symbols, and the free list, which no step changes and whose equation
holds by `rfl` at every use. -/
theorem EvalOk.congr {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (he : EvalOk φ T m s)
    (h1 : m'.heap = m.heap) (h2 : m'.cap = m.cap) (h3 : m'.top = m.top) (h4 : m'.out = m.out)
    (h5 : m'.outLen = m.outLen) (h6 : m'.outCap = m.outCap) (h7 : m'.status = m.status)
    (h8 : m'.syms = m.syms) (h9 : m'.free = m.free := by rfl) (h10 : m'.nfree = m.nfree := by rfl) :
    EvalOk φ T m' s := by
  obtain ⟨hinv, hlive, hmap, hstore, hglob, hsyms, hwf, hchain, hfresh, hlinks⟩ := he
  exact ⟨hinv.of_eq h1 h2 h3 h4 h5 h6 h9 h10, by rw [h7]; exact hlive, by rw [h3]; exact hmap,
    by rw [h1, h3]; exact hstore, by rw [h1, h3]; exact hglob, by rw [h1, h3]; exact hsyms,
    by rw [h1, h3]; exact hwf, by rw [h1, h3, h8]; exact hchain, by rw [h1, h3]; exact hfresh,
    by rw [h1, h3]; exact hlinks⟩

theorem MapOk.mono {φ : LocMap} {t t' : Nat} (hφ : MapOk φ t) (ht : t ≤ t') : MapOk φ t' :=
  ⟨hφ.inj, fun l p i e hp => by have := hφ.below l p i e hp; omega, hφ.sep, hφ.prims⟩

/-- An allocation of a slot that is no symbol and that no location names keeps the invariants of
evaluation. -/
theorem EvalOk.alloc0 {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (h : m.top < m.cap) (kind a b c d : UInt64)
    (hks : Plain (kindByte kind)) :
    EvalOk φ T (allocSlot m kind a b c d) s := by
  have hm := he.inv
  have htop := allocSlot_top hm h kind a b c d
  have hag : ∀ i < m.top.toNat, (allocSlot m kind a b c d).heap[i]! = m.heap[i]! :=
    fun i hi => allocSlot_get_lt hm _ _ _ _ _ hi
  have hsym := fun {i x}
      (hx : SymAt (allocSlot m kind a b c d).heap (m.top.toNat + 1) (ref i) i x) =>
    symAt_alloc hm h hks.1 he.symsWf hx
  have hka := keep_alloc (fun _ => none) hm kind a b c d
  refine ⟨allocSlot_inv hm _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [allocSlot_ok hm.free h]; exact he.live
  · rw [htop]; exact he.map.mono (by omega)
  · rw [htop]
    exact StoreRep.grow hT he.store hag (Grows.refl φ m.heap _) (by omega) he.map
      (List.prefix_refl _) fun l q e e' => by rw [e] at e'; cases e'
  · rw [htop]
    exact GlobalsRep.grow he.globals hag (Grows.refl φ m.heap _) (fun i x hx => hsym hx) rfl
      fun l q e e' => by rw [e] at e'; cases e'
  · rw [htop]
    intro i j x hi hj
    exact he.syms i j x (hsym hi) (hsym hj)
  · rw [htop]
    intro i hi hk
    have hne : i ≠ m.top.toNat := by
      rintro rfl
      rw [allocSlot_get hm h, if_pos rfl] at hk; exact hks.1 hk
    have hlt : i < m.top.toNat := by omega
    rw [hag i hlt] at hk
    obtain ⟨x, hx, hb⟩ := he.symsWf i hlt hk
    exact ⟨x, hx.keep hka (by omega), hb⟩
  · rw [htop, show (allocSlot m kind a b c d).syms = m.syms by rw [allocSlot_ok hm.free h]]
    exact he.chain.keep hka (by omega) fun i h1 h2 => by
      rw [show i = m.top.toNat by omega, allocSlot_get hm h, ite_eq_left rfl]; exact hks.1
  · rw [htop]
    exact he.fresh.grow hka (by omega) (List.prefix_refl _) rfl fun _ _ hn => hn
  · rw [htop]
    exact he.links.keep hka (by omega) fun i c h1 h2 => LinksTo.of_plain (by
      rw [show i = m.top.toNat by omega, allocSlot_get hm h, ite_eq_left rfl]; exact hks)

/-- The source location that a step of the evaluator takes from the kind word `kind` of a code
node or a frame: its count, or `loc` when the count is 0. -/
def locOf (m : Machine) (kind : UInt64) : UInt64 :=
  if countOf kind != 0 then countOf kind else m.loc

/-- A step that pushes a frame of subkind `sub` with the count `n` and the fields `b` and `cc`,
sets `loc` to `lc`, and evaluates the code `x` in the same environment.  `hk` builds the
continuation of the new frame in the arena after the allocation. -/
theorem stepEnd_push {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine}
    {c : Config} {sub n lc b cc x : UInt64} {e : Expr} {ρ : Env} {k' : List Frame} {s : State}
    (hT : T.Stable) (he : EvalOk φ T m s) (hmode : m.mode = EVAL) (hsub : sub < 65536)
    (hcost : stepCost pc c = 8)
    (hx : RunCode φ m.heap m.top.toNat (ρ.map Prod.fst) x e)
    (henv : EnvRep φ m.heap m.top.toNat m.env ρ)
    (hk : ∀ h1 : Array Slot, Keep φ m.heap m.top.toNat h1 →
      h1[m.top.toNat]! = ⟨mkKind K_FRAME sub n, m.k, b, cc, 0⟩ → m.top.toNat < 2 ^ 24 →
      KontRep φ h1 (m.top.toNat + 1) T (ref m.top.toNat) k') :
    StepEnd pc T φ m { pushFrameN m sub n b cc 0 with x := x, loc := lc } c (.eval e ρ k' s) := by
  have hm := he.inv
  by_cases h : m.top < m.cap
  · have hlt : m.top.toNat < 2 ^ 24 := by
      have := hm.top_le; have := hm.cap_le
      have : m.top.toNat < m.cap.toNat := h
      omega
    have hka := keep_alloc φ hm (mkKind K_FRAME sub n) m.k b cc 0
    have hslot := allocSlot_get hm h (mkKind K_FRAME sub n) m.k b cc 0 m.top.toNat
    rw [if_pos rfl] at hslot
    have htop := allocSlot_top hm h (mkKind K_FRAME sub n) m.k b cc 0
    have hev := he.alloc0 hT h (mkKind K_FRAME sub n) m.k b cc 0
      (by rw [kindByte_frame sub n hsub]; decide)
    have hpush : pushFrameN m sub n b cc 0 =
        { allocSlot m (mkKind K_FRAME sub n) m.k b cc 0 with k := ref m.top.toNat } := by
      simp only [pushFrameN, allocSlot_val hm h]
    rw [hpush]
    refine ⟨φ, Grows.refl φ m.heap _, hka,
      by rw [allocSlot_ok hm.free h]; exact ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · show (allocSlot m _ _ _ _ _).mode = EVAL
      rw [allocSlot_ok hm.free h]; exact hmode
    · show RunCode φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat _ x e
      rw [htop]; exact hx.keep hka (fun _ _ e => e) (by omega)
    · show EnvRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat
        (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).env ρ
      rw [htop, show (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).env = m.env by
        rw [allocSlot_ok hm.free h]]
      exact henv.keep hka (fun _ _ e => e) (by omega)
    · show KontRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T _ k'
      rw [htop]; exact hk _ hka hslot hlt
    · exact hev.congr rfl rfl rfl rfl rfl rfl rfl rfl
    · show (allocSlot m (mkKind K_FRAME sub n) m.k b cc 0).top.toNat ≤ _
      rw [htop, hcost]; omega
  · have hf : pushFrameN m sub n b cc 0 =
        { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val } := by
      unfold pushFrameN; rw [allocSlot_full hm.free h, fail_eq he.live]
    rw [hf]
    refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, ?_⟩⟩
    have : ¬ m.top.toNat < m.cap.toNat := h
    rw [hcost]; omega

/-- The code node of `m.x` at slot `i` with subkind `sub`. -/
theorem evalStep_slot {m : Machine} {lo hi i : Nat} {sub : UInt64}
    (hat : CodeAt m.heap lo hi m.x i sub) (hsub : sub < 256) :
    slotAt m.heap m.x = m.heap[i]! ∧ subOf (m.heap[i]!).kind = sub := by
  have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
  refine ⟨by rw [hat.1]; exact slotAt_ref _ hi24, ?_⟩
  exact hat.sub_eq hsub

/-- The frame at the allocation index in the arena after the allocation. -/
theorem frameAt_new {h1 : Array Slot} {t : Nat} {sub n : UInt64} {a b c d : UInt64}
    (hslot : h1[t]! = ⟨mkKind K_FRAME sub n, a, b, c, d⟩) (hpos : 1 ≤ t) (hlt : t < 2 ^ 24) :
    FrameAt h1 (t + 1) (ref t) t sub n := ⟨⟨rfl, hpos, by omega, hlt⟩, by rw [hslot]⟩

/-- A call evaluates its operator first (§4.1.3), above a frame `E_FN` that holds the operands. -/
theorem eval_app (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {f : Expr}
    {args : List Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.app f args) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.app f args) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.app f args) ρ k s)) := by
  obtain ⟨hmode, ⟨lo, hi, hlohi, hhi, hcode⟩, henv, hkr, he⟩ := hc
  cases hcode with
  | @app _ _ i _ _ hat hf hargs hlen =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    have hstep : evalStep m = { pushFrameN m E_FN (locOf m (m.heap[i]!).kind) (m.heap[i]!).b m.env 0
        with x := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } := by
      unfold evalStep locOf; simp only [hslot, hsub]; simp [C_CONST, C_LREF, C_GREF, C_APP]
    refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep]
    refine stepEnd_push hT he hmode (by decide) rfl ⟨lo, hi, hlohi, hhi, hf⟩ henv
      fun h1 hka hslot1 hlt => ?_
    exact .fn (frameAt_new hslot1 he.inv.top_pos hlt)
      (by rw [hslot1]; exact (show RunChain φ m.heap m.top.toNat _ _ _ from
        ⟨lo, hi, hlohi, hhi, hargs⟩).keep hka (fun _ _ e => e) (by omega)) hlen
      (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) (by omega))
      (by rw [hslot1]; exact hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka
        (Grows.refl φ m.heap _) (by omega) hr) hka (Grows.refl φ m.heap _) (by omega))

theorem ChainRep.cons_inv {h : Array Slot} {lo hi : Nat} {K : Nat → UInt64 → Const → Prop}
    {σ : List Var} {w : UInt64} {e : Expr} {es : List Expr}
    (hc : ChainRep h lo hi K σ w (e :: es)) :
    ∃ j, CodeAt h lo hi w j C_CHAIN ∧ CodeRep h lo hi K σ (h[j]!).a e ∧
      ChainRep h lo hi K σ (h[j]!).b es := by
  cases hc with
  | cons hat he hes => exact ⟨_, hat, he, hes⟩

/-- `if` evaluates its test (§4.1.5), above a frame `E_IF` that holds the chain of the three
expressions. -/
theorem eval_ite (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {c a b : Expr}
    {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.ite c a b) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.ite c a b) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.ite c a b) ρ k s)) := by
  obtain ⟨hmode, ⟨lo, hi, hlohi, hhi, hcode⟩, henv, hkr, he⟩ := hc
  cases hcode with
  | @ite _ _ i _ _ _ hat hch =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    obtain ⟨j, hatj, hcj, _⟩ := hch.cons_inv
    · have hfa : fa m.heap (m.heap[i]!).a = (m.heap[j]!).a := by
        unfold fa; rw [hatj.1, slotAt_ref _ (by have := hatj.2.2.2.2.1; omega)]
      have hstep : evalStep m =
          { pushFrameN m E_IF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a m.env 0
            with x := (m.heap[j]!).a, loc := locOf m (m.heap[i]!).kind } := by
        unfold evalStep locOf; simp only [hslot, hsub, hfa]
        simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF]
      refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
      rw [step_EVAL names src hmode, hstep]
      refine stepEnd_push hT he hmode (by decide) rfl ⟨lo, hi, hlohi, hhi, hcj⟩ henv
        fun h1 hka hslot1 hlt => ?_
      exact .branch (frameAt_new hslot1 he.inv.top_pos hlt)
        (by rw [hslot1]; exact (show RunChain φ m.heap m.top.toNat _ _ _ from
          ⟨lo, hi, hlohi, hhi, hch⟩).keep hka (fun _ _ e => e) (by omega))
        (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) (by omega))
        (by rw [hslot1]; exact hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka
          (Grows.refl φ m.heap _) (by omega) hr) hka (Grows.refl φ m.heap _) (by omega))

/-- `set!` evaluates its expression (§4.1.6), above a frame `E_LSET` that holds the variable's
lexical address or `E_GSET` that holds its symbol. -/
theorem eval_set (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {x : Var}
    {e : Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.set x e) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.set x e) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.set x e) ρ k s)) := by
  obtain ⟨hmode, ⟨lo, hi, hlohi, hhi, hcode⟩, henv, hkr, he⟩ := hc
  have hkr' : ∀ h1 : Array Slot, Keep φ m.heap m.top.toNat h1 →
      KontRep φ h1 (m.top.toNat + 1) T m.k k := fun h1 hka =>
    hkr.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka (Grows.refl φ m.heap _) (by omega) hr) hka
      (Grows.refl φ m.heap _) (by omega)
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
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
    refine stepEnd_push hT he hmode (by decide) rfl ⟨lo, hi, hlohi, hhi, he'⟩ henv
      fun h1 hka hslot1 hlt => ?_
    exact .assignL (frameAt_new hslot1 he.inv.top_pos hlt) (by rw [hslot1]; exact ha) hn24 hsi
      (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) (by omega))
      (by rw [hslot1]; exact hkr' h1 hka)
  | @gset _ _ i y _ hat hsym hsi he' =>
    obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
    have hstep : evalStep m =
        { pushFrameN m E_GSET (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0
          with x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind } := by
      unfold evalStep locOf; simp only [hslot, hsub]
      simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF, C_LSET, C_GSET]
    rw [hstep]
    refine stepEnd_push hT he hmode (by decide) rfl ⟨lo, hi, hlohi, hhi, he'⟩ henv
      fun h1 hka hslot1 hlt => ?_
    exact .assignG (frameAt_new hslot1 he.inv.top_pos hlt)
      (by rw [hslot1]; exact hsym.keep (hka.mono (fun _ _ e => e)
        (by have := hat.2.2.1; have := hat.2.2.2.1; omega)) (by omega)) hsi
      (by rw [hslot1]; exact hkr' h1 hka)

end Demos.Scheme.Refinement
