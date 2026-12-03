module

public import Demos.Scheme.Refinement.EvalAssign

@[expose] public section

/-! The rule of part R3 of an escape: an escape procedure delivers its one argument to the
continuation it holds, in the store of its call (§6.9, §7.2's `cwcc`).  `EvalOk.extend` states the
invariants of evaluation after steps that keep every slot in use and allocate slots that are no
symbols, with the same map. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

theorem KontRep.fn_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {args : List Expr} {ρ : Env} {k : List Frame} (hk : KontRep φ h t T w (.fn args ρ :: k)) :
    ∃ i l, FrameAt h t w i E_FN l ∧ RunChain φ h t (ρ.map Prod.fst) (h[i]!).b args ∧
      args.length < 2 ^ 24 ∧ EnvRep φ h t (h[i]!).c ρ ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | fn hf hc hlen he hk => exact ⟨_, _, hf, hc, hlen, he, hk⟩

theorem ArgList.single_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (ha : ArgList φ h t T w [v]) :
    ∃ p, w = ref p ∧ p < 2 ^ 61 ∧ ValRep φ h t T (h[p]!).a v := by
  cases ha with
  | cons ho _ _ hv _ => exact ⟨_, ho.1, ho.lt, hv⟩

theorem ValRep.escape_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {tag : Loc} {k : List Frame} (hv : ValRep φ h t T w (.proc tag (.escape k))) :
    ∃ e, Obj t w e ∧ (h[e]!).kind = mkKind K_ESCAPE 0 0 ∧ φ tag = some (.obj e) ∧
      KontRep φ h t T (h[e]!).a k := by
  cases hv with
  | escape ho hk htag hke => exact ⟨_, ho, hk, htag, hke⟩

/-- An escape procedure called with one argument delivers it to the continuation that it holds
(§6.9); with another number of arguments the call is an error. -/
theorem apply_escape (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {k' : List Frame} {args : List Val} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.apply (.proc tag (.escape k')) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.escape k')) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.escape k')) args k s)) := by
  obtain ⟨hmode, hf, hargs, hn, hlen, _, he⟩ := hc
  have hstepA : step names src m = applyStep names m := by
    unfold step; simp [hmode, EVAL, RETURN, APPLY]
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [hstepA]
  obtain ⟨e, ho, hkind, _, hke⟩ := hf.escape_inv
  · have hcls := hf.class
    have hprim : isPrim m.val = false := by
      unfold isPrim; rw [ho.1, tag_ref ho.lt]; rfl
    have hk1 : isKind m.heap m.val K_CLOSURE = false := by
      unfold isKind; rw [hf.kindAt]; rfl
    have hk2 : isKind m.heap m.val K_ESCAPE = true := by
      unfold isKind; rw [hf.kindAt]; rfl
    cases args with
    | cons v rest =>
      cases rest with
      | nil =>
        obtain ⟨p, hp, hp61, hv⟩ := hargs.single_inv
        have hn1 : (m.nargs == 1) = true := by rw [hn]; rfl
        have hstep : applyStep names m =
            { m with val := (m.heap[p]!).a, k := (m.heap[e]!).a, mode := RETURN } := by
          unfold applyStep
          simp only [hprim, hk1, hk2, hn1, Bool.false_eq_true, ite_false, ite_true]
          rw [hp, fa_ref _ hp61, ho.1, fa_ref _ ho.lt]
        rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.escape k')) [v] k s) = .ret v k' s from rfl]
        exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
          Or.inr ⟨⟨rfl, hv, hke, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩,
            by show room m ≤ room m + _; omega⟩⟩
      | cons v2 rest2 =>
        have hn1 : (m.nargs == 1) = false := by
          rw [hn, beq_eq_false_iff_ne]; intro e1
          have := congrArg UInt64.toNat e1
          rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
          simp at this
        have hstep : applyStep names m = runError m (errEntry .arity) 0 := by
          unfold applyStep
          simp only [hprim, hk1, hk2, hn1, Bool.false_eq_true, ite_false, ite_true]; rfl
        rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.escape k')) (v :: v2 :: rest2) k s) = .fault (.error .arity) from rfl]
        exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
    | nil =>
      have hn1 : (m.nargs == 1) = false := by rw [hn]; rfl
      have hstep : applyStep names m = runError m (errEntry .arity) 0 := by
        unfold applyStep
        simp only [hprim, hk1, hk2, hn1, Bool.false_eq_true, ite_false, ite_true]; rfl
      rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
        (.apply (.proc tag (.escape k')) [] k s) = .fault (.error .arity) from rfl]
      exact stepEnd_error he .arity 0 (fun _ h => nomatch h)

/-- A machine whose arena agrees with that of `m` on the slots in use at the start and on slot 0,
whose new slots are no symbols, and whose chain of symbols starts where that of `m` does keeps the
invariants of evaluation with the same map. -/
theorem EvalOk.extend {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hinv : Inv m') (hlive : m'.status = 0)
    (ht : m.top.toNat ≤ m'.top.toNat)
    (hag : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!)
    (h0 : m'.heap[0]! = m.heap[0]!)
    (hns : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL)
    (hsy : m'.syms = m.syms)
    (hlk : ChunkLinks m.heap m.top.toNat → ChunkLinks m'.heap m'.top.toNat) : EvalOk φ T m' s :=
  EvalOk.ext_core hT he hinv hlive ht hag h0 hns hsy (hlk he.links) (Grows.refl φ m.heap _)
    (he.map.mono (keep_of_agree φ hag) ht) (List.prefix_refl _) rfl
    (fun l q e e' => by rw [e] at e'; cases e') (fun _ _ hn => hn)

theorem pushFrameN_eq (m : Machine) (sub n b c d : UInt64) :
    pushFrameN m sub n b c d =
      { allocSlot m (mkKind K_FRAME sub n) m.k b c d with
        k := (allocSlot m (mkKind K_FRAME sub n) m.k b c d).val } := rfl

end Demos.Scheme.Refinement
