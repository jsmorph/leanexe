module

public import Demos.Scheme.Refinement.EvalAssign

@[expose] public section

/-! The rules of part R3 of a call's operator and of an escape: the operator's value goes to the
operands, the first of them under the frames `E_FNV` and `E_ARG`, or straight to the call when
there are none (§4.1.3), and an escape procedure delivers its one argument to the continuation it
holds, in the store of its call (§6.9, §7.2's `cwcc`). -/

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
            by show m.top.toNat ≤ _; omega⟩⟩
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

/-- A machine whose arena agrees with that of `m` below `m`'s allocation index, that holds no new
symbol, and whose chain of symbols starts where that of `m` does keeps the invariants of evaluation
with the same map. -/
theorem EvalOk.extend {φ : LocMap} {T : TopRel} {m m' : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hinv : Inv m') (hlive : m'.status = 0)
    (ht : m.top.toNat ≤ m'.top.toNat) (hag : ∀ i < m.top.toNat, m'.heap[i]! = m.heap[i]!)
    (hns : ∀ i, m.top.toNat ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL)
    (hsy : m'.syms = m.syms)
    (hlk : ChunkLinks m.heap m.top.toNat → ChunkLinks m'.heap m'.top.toNat) : EvalOk φ T m' s := by
  have hk : Keep φ m.heap m.top.toNat m'.heap := keep_of_agree φ hag
  have hsym : ∀ {i x}, SymAt m'.heap m'.top.toNat (ref i) i x →
      SymAt m.heap m.top.toNat (ref i) i x := by
    intro i x hx
    have hit : i < m'.top.toNat := hx.1.2.2.1
    have hkb : kindByte (m'.heap[i]!).kind = K_SYMBOL := by
      rw [hx.2.1]; exact kindByte_symbol _ (kwCode_lt x)
    have hlt : i < m.top.toNat := by
      by_contra hn; exact hns i (by omega) hit hkb
    rw [hag i hlt] at hkb
    obtain ⟨x', hx', -⟩ := he.symsWf i hlt hkb
    have : x' = x := SymObj.unique ⟨i, hx'.keep hk ht⟩ ⟨i, hx⟩
    rw [← this]; exact hx'
  refine ⟨hinv, hlive, he.map.mono ht, ?_, ?_, ?_, ?_, ?_, ?_, hlk he.links⟩
  · exact StoreRep.grow hT he.store hag (Grows.refl φ m.heap _) ht he.map (List.prefix_refl _)
      fun l q e e' => by rw [e] at e'; cases e'
  · exact GlobalsRep.grow he.globals hag (Grows.refl φ m.heap _) (fun i x hx => hsym hx) rfl
      fun l q e e' => by rw [e] at e'; cases e'
  · intro i j x hi hj; exact he.syms i j x (hsym hi) (hsym hj)
  · intro i hi hkb
    have hlt : i < m.top.toNat := by
      by_contra hn; exact hns i (by omega) hi hkb
    rw [hag i hlt] at hkb
    obtain ⟨x, hx, hb⟩ := he.symsWf i hlt hkb
    exact ⟨x, hx.keep hk ht, hb⟩
  · rw [hsy]; exact he.chain.keep hk ht hns
  · exact he.fresh.grow hk ht (List.prefix_refl _) rfl fun _ _ hn => hn

/-- The operator's value goes to the call when there are no operands, and otherwise to the
first operand's evaluation under the frames `E_FNV`, which holds the value, and `E_ARG`
(§4.1.3). -/
theorem ret_fn (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {args : List Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.fn args ρ :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.fn args ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.fn args ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, lf, hf, ⟨lo, hi, hlohi, hhi, hch⟩, hlen, henv, hk⟩ := hkr.fn_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hm := he.inv
  have d1 : (E_FN == E_ARG) = false := rfl
  have d2 : (E_FN == E_IF) = false := rfl
  have d3 : (E_FN == E_LSET) = false := rfl
  have d4 : (E_FN == E_GSET) = false := rfl
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  cases args with
  | nil =>
    have hb : (m.heap[i]!).b = NONE := hch.nil_inv
    have hstep : returnStep m =
        { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind, args := NILV, nargs := 0,
                 mode := APPLY } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hb, d1, d2, d3, d4, beq_self_eq_true, Bool.true_or,
        Bool.false_eq_true, ite_false, ite_true]
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.fn [] ρ :: k) s) = .apply v [] k s from rfl]
    exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨⟨rfl, hv, .nil, rfl, by decide, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩,
        by show m.top.toNat ≤ _; omega⟩⟩
  | cons a as =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.2.1; omega
    have hbne : ((m.heap[i]!).b == NONE) = false := by
      rw [beq_eq_false_iff_ne]; exact hatj.ne_none
    have hfirst : fa m.heap (m.heap[i]!).b = (m.heap[j]!).a := by rw [hatj.1, fa_ref _ hj61]
    have hrst : fb m.heap (m.heap[i]!).b = (m.heap[j]!).b := by rw [hatj.1, fb_ref _ hj61]
    have hstep : returnStep m =
        { pushFrameN (pushFrameN { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
            E_FNV (countOf (m.heap[i]!).kind) m.val 0 0) E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV with
          x := (m.heap[j]!).a
          env := (m.heap[i]!).c
          mode := EVAL } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hbne, hfirst, hrst, d1, d2, d3, d4, beq_self_eq_true,
        Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.fn (a :: as) ρ :: k) s) = .eval a ρ (.arg v [] as ρ :: k) s from rfl]
    let L := locOf m (m.heap[i]!).kind
    let N := countOf (m.heap[i]!).kind
    have hm1 : Inv { m with k := (m.heap[i]!).a, loc := L } := hm.of_eq rfl rfl rfl rfl rfl rfl rfl
    have he1 : EvalOk φ T { m with k := (m.heap[i]!).a, loc := L } s :=
      he.congr rfl rfl rfl rfl rfl rfl rfl rfl
    let b := (m.heap[j]!).b
    let cc := (m.heap[i]!).c
    let S1 : Slot := ⟨mkKind K_FRAME E_FNV N, (m.heap[i]!).a, m.val, 0, 0⟩
    by_cases h1 : m.top < m.cap
    · rw [pushFrameN_ok hm1 h1]
      have htop1 := top_succ_toNat hm h1
      have ht1 : m.top.toNat < m.cap.toNat := h1
      let M2 : Machine := { m with
                            heap := m.heap.set! m.top.toNat S1
                            val := ref m.top.toNat
                            top := m.top + 1
                            k := ref m.top.toNat
                            loc := L }
      have hinv2 : Inv M2 := by
        have := allocSlot_inv hm1 (mkKind K_FRAME E_FNV N) (m.heap[i]!).a m.val 0 0
        rw [allocSlot_ok hm.free (m := { m with k := (m.heap[i]!).a, loc := L }) h1] at this
        exact this.of_eq rfl rfl rfl rfl rfl rfl rfl
      have hsz1 : m.top.toNat < m.heap.size := by rw [hm.size]; exact ht1
      have hget1 : ∀ x, M2.heap[x]! = if x = m.top.toNat then S1 else m.heap[x]! :=
        fun x => set_get hsz1 S1 x
      have hns2 : ∀ x, m.top.toNat ≤ x → x < M2.top.toNat → kindByte (M2.heap[x]!).kind ≠ K_SYMBOL := by
        intro x hx hx'
        have : x = m.top.toNat := by change x < (m.top + 1).toNat at hx'; rw [htop1] at hx'; omega
        rw [hget1 x, if_pos this]; show kindByte (mkKind K_FRAME E_FNV N) ≠ K_SYMBOL
        rw [kindByte_frame _ _ (by decide)]; decide
      have hev2 : EvalOk φ T M2 s :=
        he.extend hT hinv2 he.live (by show _ ≤ (m.top + 1).toNat; omega)
          (fun x hx => by rw [hget1 x, if_neg (by omega)]) hns2 rfl
          fun hl => hl.keep (keep_of_agree (fun _ => none) fun x hx => by
              rw [hget1 x, if_neg (by omega)]) (by show _ ≤ (m.top + 1).toNat; omega)
            fun x c hx hx' => LinksTo.of_plain (by
              have : x = m.top.toNat := by
                change x < (m.top + 1).toNat at hx'; rw [htop1] at hx'; omega
              rw [hget1 x, if_pos this]; show Plain (kindByte (mkKind K_FRAME E_FNV N))
              rw [kindByte_frame _ _ (by decide)]; decide)
      by_cases h2 : M2.top < M2.cap
      · rw [pushFrameN_ok hinv2 h2]
        have ht2 : (m.top + 1).toNat < m.cap.toNat := h2
        rw [htop1] at ht2
        let S2 : Slot := ⟨mkKind K_FRAME E_ARG 0, ref m.top.toNat, b, cc, NILV⟩
        have hsz2 : m.top.toNat + 1 < M2.heap.size := by
          show m.top.toNat + 1 < (m.heap.set! m.top.toNat S1).size; simp [hm.size]; omega
        have hget : ∀ x, (M2.heap.set! (m.top.toNat + 1) S2)[x]! =
            if x = m.top.toNat + 1 then S2 else if x = m.top.toNat then S1 else m.heap[x]! := by
          intro x; rw [set_get hsz2 S2 x, hget1 x]
        have hM2top : M2.top.toNat = m.top.toNat + 1 := htop1
        have hM2k : M2.k = ref m.top.toNat := rfl
        simp only [hM2top, hM2k]
        have hag : ∀ x < m.top.toNat, (M2.heap.set! (m.top.toNat + 1) S2)[x]! = m.heap[x]! :=
          fun x hx => by rw [hget x, if_neg (by omega), if_neg (by omega)]
        have hka : Keep φ m.heap m.top.toNat (M2.heap.set! (m.top.toNat + 1) S2) :=
          keep_of_agree φ hag
        have htop3 : (M2.top + 1).toNat = m.top.toNat + 2 := by
          rw [top_succ_toNat hinv2 h2, hM2top]
        have hinv3 : Inv { M2 with
                           heap := M2.heap.set! (m.top.toNat + 1) S2
                           val := ref (m.top.toNat + 1)
                           top := M2.top + 1
                           k := ref (m.top.toNat + 1) } := by
          have := allocSlot_inv hinv2 (mkKind K_FRAME E_ARG 0) M2.k b cc NILV
          rw [allocSlot_ok hinv2.free h2] at this
          exact this.of_eq (by rw [hM2top]) rfl rfl rfl rfl rfl rfl
        have hev3 := hev2.extend (m' := { M2 with
                                          heap := M2.heap.set! (m.top.toNat + 1) S2
                                          val := ref (m.top.toNat + 1)
                                          top := M2.top + 1
                                          k := ref (m.top.toNat + 1) }) hT hinv3
          hev2.live (by show _ ≤ (M2.top + 1).toNat; omega)
          (fun x hx => by
            show (M2.heap.set! (m.top.toNat + 1) S2)[x]! = M2.heap[x]!
            rw [set_get hsz2 S2 x, if_neg (by rw [hM2top] at hx; omega)])
          (fun x hx hx' => by
            show kindByte ((M2.heap.set! (m.top.toNat + 1) S2)[x]!).kind ≠ K_SYMBOL
            have : x = m.top.toNat + 1 := by
              change x < (M2.top + 1).toNat at hx'; rw [htop3] at hx'; rw [hM2top] at hx; omega
            rw [hget x, if_pos this]; show kindByte (mkKind K_FRAME E_ARG 0) ≠ K_SYMBOL; decide)
          rfl
          (fun hl => hl.keep (keep_of_agree (fun _ => none) fun x hx => by
              show (M2.heap.set! (m.top.toNat + 1) S2)[x]! = M2.heap[x]!
              rw [set_get hsz2 S2 x, if_neg (by rw [hM2top] at hx; omega)])
            (by show _ ≤ (M2.top + 1).toNat; omega)
            fun x c hx hx' => LinksTo.of_plain (by
              show Plain (kindByte ((M2.heap.set! (m.top.toNat + 1) S2)[x]!).kind)
              have : x = m.top.toNat + 1 := by
                change x < (M2.top + 1).toNat at hx'; rw [htop3] at hx'; rw [hM2top] at hx; omega
              rw [hget x, if_pos this]; show Plain (kindByte (mkKind K_FRAME E_ARG 0)); decide))
        have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
            T φ (M2.heap.set! (m.top.toNat + 1) S2) (m.top.toNat + 2) w pending rest :=
          fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka (Grows.refl φ m.heap _) (by omega) hr
        have hlt1 : m.top.toNat + 1 < 2 ^ 24 := by have := hm.cap_le; omega
        refine ⟨φ, Grows.refl φ m.heap _, hka, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
        · show RunCode φ (M2.heap.set! (m.top.toNat + 1) S2) (M2.top + 1).toNat _ (m.heap[j]!).a a
          rw [htop3]
          exact (show RunCode φ m.heap m.top.toNat _ _ a from ⟨lo, hi, hlohi, hhi, hcj⟩).keep hka
            (fun _ _ e => e) (by omega)
        · show EnvRep φ (M2.heap.set! (m.top.toNat + 1) S2) (M2.top + 1).toNat cc ρ
          rw [htop3]; exact henv.keep hka (fun _ _ e => e) (by omega)
        · show KontRep φ (M2.heap.set! (m.top.toNat + 1) S2) (M2.top + 1).toNat T
            (ref (m.top.toNat + 1)) _
          rw [htop3]
          have hs2 : (M2.heap.set! (m.top.toNat + 1) S2)[m.top.toNat + 1]! = S2 := by
            rw [hget, if_pos rfl]
          have hs1 : (M2.heap.set! (m.top.toNat + 1) S2)[m.top.toNat]! = S1 := by
            rw [hget, if_neg (by omega), if_pos rfl]
          refine .arg (j := m.top.toNat) (l := N) ⟨⟨rfl, by omega, by omega, hlt1⟩, by rw [hs2]; rfl⟩
            (by simp at hlen ⊢; omega) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [hs2]
            exact (show RunChain φ m.heap m.top.toNat _ _ as from
              ⟨lo, hi, hlohi, hhi, hrest⟩).keep hka (fun _ _ e => e) (by omega)
          · rw [hs2]; exact henv.keep hka (fun _ _ e => e) (by omega)
          · rw [hs2]; exact .nil
          · rw [hs2]; exact ⟨⟨rfl, hm.top_pos, by omega, by omega⟩, by rw [hs1]⟩
          · rw [hs1]; exact hv.keep hT' hka (Grows.refl φ m.heap _) (by omega)
          · rw [hs1]; exact hk.keep hT' hka (Grows.refl φ m.heap _) (by omega)
        · exact hev3.congr rfl rfl rfl rfl rfl rfl rfl rfl
        · show (M2.top + 1).toNat ≤ _
          rw [htop3]; show _ ≤ m.top.toNat + 8; omega
      · have hf2 : pushFrameN M2 E_ARG 0 b cc NILV =
            { M2 with status := S_SPACE, detail := 0, mode := DONE, k := M2.val } := by
          unfold pushFrameN; rw [allocSlot_full hinv2.free h2, fail_eq hev2.live]
        rw [hf2]
        refine ⟨φ, Grows.refl φ m.heap _, keep_set_above φ le_rfl S1, ⟨rfl, rfl, rfl, rfl⟩,
          Or.inl ⟨rfl, ?_⟩⟩
        have : ¬ (m.top + 1).toNat < m.cap.toNat := h2
        rw [htop1] at this
        show m.cap.toNat < m.top.toNat + 8; omega
    · have hf1 : pushFrameN { m with k := (m.heap[i]!).a, loc := L } E_FNV N m.val 0 0 =
          { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val, loc := L } := by
        unfold pushFrameN
        rw [allocSlot_full (m := { m with k := (m.heap[i]!).a, loc := L }) hm.free h1,
          fail_eq he1.live]
      rw [hf1]
      have hf2 : pushFrameN { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val, loc := L }
          E_ARG 0 b cc NILV =
          { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val, loc := L } := by
        unfold pushFrameN
        rw [allocSlot_full
            (m := { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val, loc := L })
            hm.free h1,
          fail_of_status (show S_SPACE ≠ 0 by decide)]
      rw [hf2]
      refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      have : ¬ m.top.toNat < m.cap.toNat := h1
      show m.cap.toNat < m.top.toNat + 8; omega

end Demos.Scheme.Refinement
