module

public import Demos.Scheme.Refinement.EvalPush

@[expose] public section

/-! The rules of part R3 that return a value to a frame without allocating more than one frame:
the branch of `if` (§4.1.5) and the next command of a sequence (§4.2.3).  `enterBody_end` states
the evaluation of a body, which the rule of a sequence and the application of a closure share: its
commands with a frame `E_SEQ`, then its last expression with the body's continuation. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

theorem fa_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fa h (ref i) = (h[i]!).a := by
  unfold fa; rw [slotAt_ref h hi]

theorem fb_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fb h (ref i) = (h[i]!).b := by
  unfold fb; rw [slotAt_ref h hi]

theorem step_RETURN (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = RETURN) : step names src m = returnStep m := by
  unfold step; simp [hm, EVAL, RETURN]

theorem ChainRep.nil_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64}
    (hc : ChainRep h t N K σ w []) : w = NONE := by
  cases hc; rfl

theorem CodeAt.ne_none {h : Array Slot} {N : Nat → Prop} {w : UInt64} {i : Nat} {sub : UInt64}
    (hc : CodeAt h N w i sub) : w ≠ NONE := by
  rw [hc.1, NONE_eq_ref, Ne, ref_inj (by have := hc.2.2.2.1; omega) (by omega)]
  have := hc.2.1; omega

/-- A node of a code whose nodes lie below `t` is a slot in use. -/
theorem CodeAt.used {h : Array Slot} {N : Nat → Prop} {t : Nat} {w : UInt64} {i : Nat}
    {sub : UInt64} (hc : CodeAt h N w i sub) (hN : ∀ j, N j → j < t)
    (hsub : sub < 65536 := by decide) : Used h t i :=
  ⟨hc.2.1, hN i hc.2.2.1, by rw [hc.kind_byte hsub]; decide⟩

theorem ChainRep.ne_none {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep h t N K σ w es) (hes : es ≠ []) : w ≠ NONE := by
  cases hc with
  | nil => exact absurd rfl hes
  | cons hat _ _ => exact hat.ne_none

/-- `#f` is the word of the false value alone. -/
theorem ValRep.eq_false {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    (w == FALSE) = Demos.Scheme.Semantics.isFalse v := by
  have hc := hv.class
  cases hv with
  | bool b => cases b <;> rfl
  | nil => rfl
  | unspecified => rfl
  | undefined => rfl
  | eof => rfl
  | _ =>
    simp only [Demos.Scheme.Semantics.isFalse, beq_eq_false_iff_ne]
    intro e
    have h1 := hc.1
    rw [e] at h1
    exact absurd h1 (by simp only [valTag]; decide)

/-- A step that ends in a machine that differs from `m` only in registers of the evaluator ends
the same way from `m`. -/
theorem StepEnd.congr {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m₁ m' : Machine} {c c' : Config} (h1 : m₁.heap = m.heap) (h2 : m₁.top = m.top)
    (h3 : m₁.cap = m.cap) (h4 : m₁.forms = m.forms) (h5 : m₁.runMode = m.runMode)
    (h6 : consoleRegs m₁ = consoleRegs m) (he : StepEnd pc T φ m₁ m' c c')
    (h7 : m₁.nfree = m.nfree := by rfl) : StepEnd pc T φ m m' c c' := by
  obtain ⟨φ', hg, hk, ⟨r1, r2, r3, r4⟩, hout⟩ := he
  rw [h1, h2] at hg hk
  refine ⟨φ', hg, hk, ⟨r1.trans h4, r2.trans h5, r3.trans h3, r4.trans h6⟩, ?_⟩
  have hr : room m₁ = room m := by unfold room; rw [h2, h3, h7]
  have hn : ∀ i, NewIn m m' i → NewIn m₁ m' i := fun i hi => by unfold NewIn; rw [h1, h2]; exact hi
  rw [hr] at hout
  rcases hout with hout | ⟨hc, hcost, hnew⟩
  · exact Or.inl hout
  · exact Or.inr ⟨hc, hcost, fun i hi => hnew i (hn i hi)⟩

/-- The evaluation of a body whose chain of expressions is `cmds ++ [last]`, in the environment
`env`, with the continuation of `m`. -/
theorem enterBody_end {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {body env : UInt64} {cmds : List Expr} {last : Expr} {ρ : Env}
    {k : List Frame} {s : State} (hT : T.Stable) (he : EvalOk φ T m s)
    (hcost : stepCost pc c = 8)
    (hb : RunChain φ m.heap m.top.toNat (ρ.map Prod.fst) body (cmds ++ [last]))
    (henv : EnvRep φ m.heap m.top.toNat env ρ) (hk : KontRep φ m.heap m.top.toNat T m.k k) :
    StepEnd pc T φ m (enterBody m body env) c
      (Demos.Scheme.Semantics.enterBody cmds last ρ k s) := by
  obtain ⟨N, hN, hch⟩ := hb
  have hm := he.inv
  cases cmds with
  | nil =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj24 : j < 2 ^ 61 := by have := hatj.2.2.2.1; omega
    have hnone : fb m.heap body = NONE := by rw [hatj.1, fb_ref _ hj24]; exact hrest.nil_inv
    have hstep : enterBody m body env =
        { m with x := (m.heap[j]!).a, env := env, mode := EVAL } := by
      unfold enterBody; simp only [hnone, beq_self_eq_true, ite_true]
      rw [hatj.1, fa_ref _ hj24]
    rw [hstep]
    exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨⟨rfl, ⟨N, hN, hcj⟩, henv, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩,
        by show room m ≤ room m + _; omega, fun i hi => absurd hi (NewSlot.not_of_eq rfl rfl i)⟩⟩
  | cons c₀ cs =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj24 : j < 2 ^ 61 := by have := hatj.2.2.2.1; omega
    have hne : (fb m.heap body == NONE) = false := by
      rw [hatj.1, fb_ref _ hj24, beq_eq_false_iff_ne]; exact hrest.ne_none (by simp)
    by_cases h : 0 < room m
    · have hju : Used m.heap m.top.toNat j := hatj.used hN
      have hka := keep_alloc φ hm (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0
      have hslot1 := allocSlot_get hm h (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0
        (Fresh m 0)
      rw [if_pos rfl] at hslot1
      have htop := allocSlot_top_le hm (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0
      have hFt := fresh_lt_allocSlot_top hm h (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0
      have hev := he.alloc0 hT h (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0
        (by rw [kindByte_frame E_SEQ m.loc (by decide)]; decide)
        (mkKind_and_marked (by decide) (by decide))
      have hfa : fa (allocSlot m (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0).heap body =
          (m.heap[j]!).a := by
        rw [hatj.1, fa_ref _ hj24, allocSlot_get_used hm _ _ _ _ _ hju]
      have hstep : enterBody m body env =
          { allocSlot m (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0 with
            k := ref (Fresh m 0), x := (m.heap[j]!).a, env := env, mode := EVAL } := by
        unfold enterBody
        simp only [hne, Bool.false_eq_true, ite_false]
        simp only [pushFrameN, allocSlot_val hm h]
        rw [show fb m.heap body = (m.heap[j]!).b by rw [hatj.1, fb_ref _ hj24]]
        simp only [hfa]
      rw [hstep]
      have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
          T φ (allocSlot m (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0).heap
            (allocSlot m (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0).top.toNat w pending
            rest :=
        fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka (Grows.refl φ m.heap _) htop hr
      refine ⟨φ, Grows.refl φ m.heap _, hka,
        by rw [allocSlot_ok hm h]; exact ⟨rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨⟨rfl, ?_, ?_, ?_, hev.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, ?_,
          fun i hi => (NewSlot.alloc hm h (by rw [kindByte_frame E_SEQ m.loc (by decide)]; decide)
            _ _ _ _ i hi).1⟩⟩
      · show RunCode φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat _ _ c₀
        exact (show RunCode φ m.heap m.top.toNat _ _ c₀ from ⟨N, hN, hcj⟩).keep hka
          (fun _ _ e => e) htop
      · show EnvRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat env ρ
        exact henv.keep hka (fun _ _ e => e) htop
      · show KontRep φ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T
          (ref (Fresh m 0)) _
        exact .seq (frameAt_new hslot1 (fresh_pos hm 0) hFt (fresh_lt24 hm h))
          (by rw [hslot1]; exact (show RunChain φ m.heap m.top.toNat _ _ (cs ++ [last]) from
            ⟨N, hN, hrest⟩).keep hka (fun _ _ e => e) htop)
          (by rw [hslot1]; exact henv.keep hka (fun _ _ e => e) htop)
          (by rw [hslot1]; exact hk.keep hT' hka (Grows.refl φ m.heap _) htop)
      · show room m ≤ room (allocSlot m (mkKind K_FRAME E_SEQ m.loc) m.k (m.heap[j]!).b env 0) + _
        rw [allocSlot_room hm h, hcost]; omega
    · have hfull : pushFrameN m E_SEQ m.loc (fb m.heap body) env 0 =
          { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val } := by
        unfold pushFrameN; rw [allocSlot_full hm (by omega), fail_eq he.live]
      have hstep : enterBody m body env =
          { m with status := S_SPACE, detail := 0, mode := EVAL, k := m.val,
                   x := fa m.heap body, env := env } := by
        unfold enterBody
        simp only [hne, Bool.false_eq_true, ite_false]
        simp only [hfull]
      rw [hstep]
      refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      rw [hcost]; omega

theorem KontRep.branch_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {a b : Expr} {ρ : Env} {k : List Frame} (hk : KontRep φ h t T w (.branch a b ρ :: k)) :
    ∃ i c l, FrameAt h t w i E_IF l ∧ RunChain φ h t (ρ.map Prod.fst) (h[i]!).b [c, a, b] ∧
      EnvRep φ h t (h[i]!).c ρ ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | branch hf hch henv hk => exact ⟨_, _, _, hf, hch, henv, hk⟩

theorem KontRep.seq_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {cmds : List Expr} {last : Expr} {ρ : Env} {k : List Frame}
    (hk : KontRep φ h t T w (.seq cmds last ρ :: k)) :
    ∃ i l, FrameAt h t w i E_SEQ l ∧ RunChain φ h t (ρ.map Prod.fst) (h[i]!).b (cmds ++ [last]) ∧
      EnvRep φ h t (h[i]!).c ρ ∧ KontRep φ h t T (h[i]!).a k := by
  cases hk with
  | seq hf hch henv hk => exact ⟨_, _, hf, hch, henv, hk⟩

/-- The frame on top of the continuation of `m` at slot `i` with subkind `sub`. -/
theorem returnStep_frame {m : Machine} {i : Nat} {sub n : UInt64} {t : Nat}
    (hf : FrameAt m.heap t m.k i sub n) (hs : sub < 256) :
    (m.k == NONE) = false ∧ slotAt m.heap m.k = m.heap[i]! ∧ subOf (m.heap[i]!).kind = sub := by
  refine ⟨by rw [beq_eq_false_iff_ne]; exact hf.1.ne_none, by rw [hf.1.1]; exact slotAt_ref _ hf.1.lt,
    ?_⟩
  rw [hf.2]; exact subOf_mkKind (by decide) hs

/-- The branch of `if` (§4.1.5): the alternative when the test's value is `#f`, and the
consequent otherwise, with the continuation of `if`. -/
theorem ret_branch (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {a b : Expr} {ρ : Env} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.ret v (.branch a b ρ :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.branch a b ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.branch a b ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, c₀, l, hf, hch, henv, hk⟩ := hkr.branch_inv
  · obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
    obtain ⟨N, hN, hch⟩ := hch
    obtain ⟨j0, hat0, _, hr0⟩ := hch.cons_inv
    obtain ⟨j1, hat1, hc1, hr1⟩ := hr0.cons_inv
    obtain ⟨j2, hat2, hc2, _⟩ := hr1.cons_inv
    have h0 : j0 < 2 ^ 61 := by have := hat0.2.2.2.1; omega
    have h1 : j1 < 2 ^ 61 := by have := hat1.2.2.2.1; omega
    have h2 : j2 < 2 ^ 61 := by have := hat2.2.2.2.1; omega
    have hthen : fa m.heap (fb m.heap (m.heap[i]!).b) = (m.heap[j1]!).a := by
      rw [hat0.1, fb_ref _ h0, hat1.1, fa_ref _ h1]
    have helse : fa m.heap (fb m.heap (fb m.heap (m.heap[i]!).b)) = (m.heap[j2]!).a := by
      rw [hat0.1, fb_ref _ h0, hat1.1, fb_ref _ h1, hat2.1, fa_ref _ h2]
    have hstep : returnStep m = { m with
        k := (m.heap[i]!).a
        loc := locOf m (m.heap[i]!).kind
        x := if m.val == FALSE then (m.heap[j2]!).a else (m.heap[j1]!).a
        env := (m.heap[i]!).c
        mode := EVAL } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hthen, helse, Bool.false_eq_true, ite_false]
      simp [E_FN, E_ARG, E_IF]
    refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_RETURN names src hmode, hstep]
    refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨?_, ?_, fun i hi => absurd hi (NewSlot.not_of_eq rfl rfl i)⟩⟩
    · have hst : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.branch a b ρ :: k) s) =
          if Demos.Scheme.Semantics.isFalse v then .eval b ρ k s else .eval a ρ k s := rfl
      rw [hst, hv.eq_false]
      cases Demos.Scheme.Semantics.isFalse v with
      | true =>
        exact ⟨rfl, ⟨N, hN, hc2⟩, henv, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
      | false =>
        exact ⟨rfl, ⟨N, hN, hc1⟩, henv, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · show room m ≤ room m + _; omega

/-- The next command of a body (§4.2.3), or its last expression with the body's continuation. -/
theorem ret_seq (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {cmds : List Expr} {last : Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.seq cmds last ρ :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.seq cmds last ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.seq cmds last ρ :: k) s)) := by
  obtain ⟨hmode, _, hkr, he⟩ := hc
  obtain ⟨i, l, hf, hch, henv, hk⟩ := hkr.seq_inv
  · obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
    have hstep : returnStep m = enterBody { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
        (m.heap[i]!).b (m.heap[i]!).c := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, Bool.false_eq_true, ite_false]
      simp [E_FN, E_ARG, E_IF, E_SEQ]
    refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_RETURN names src hmode, hstep]
    have he1 : EvalOk φ T { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } s :=
      he.congr rfl rfl rfl rfl rfl rfl rfl rfl
    have hend := enterBody_end (pc := pc) (c := .ret v (.seq cmds last ρ :: k) s) hT he1 rfl hch
      henv hk
    exact StepEnd.congr (m₁ := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }) rfl
      rfl rfl rfl rfl rfl hend

end Demos.Scheme.Refinement
