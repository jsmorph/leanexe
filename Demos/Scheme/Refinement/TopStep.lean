module

public import Demos.Scheme.Refinement.TopProof
public import Demos.Scheme.Refinement.EvalStep

@[expose] public section

/-! The rules of the frame of the top level in mode 2 (part R7).

At a configuration `.ret v (.top pending rest :: k) s`, which `ConfigRep` relates through `TopR`
with `k = []`, the machine returns `val` to the frame `E_TOP` at the bottom of the continuation.
With a pending expression, it evaluates the expression above a new frame `E_TOP` of the forms after
it.  With no pending form, it takes the next entry of the prepared program: the chain of a datum's
forms, which it puts in a new frame `E_TOP`, or the record of a syntax error, which ends the run
with that error.  After the last entry, the value returns to no frame and then goes to the printer.
A definition takes two steps: the first evaluates its node `C_GDEF` above a new frame `E_TOP`
(`DefRep`), and the second pushes the frame `E_GDEF` and evaluates the definition's expression.
Each step allocates at most one slot, a frame, which is less than the rule's cost
`stepCost pc c = 8`.

`StepTo` states the end of one step with an allocation bound and a predicate of the machine after
it; `StepEnd` is the case of a configuration.  The rules of one step end in `StepTo 1` of the
reference's next configuration.  The first step of a rule of two steps ends at `TopMid`, a machine
that represents no configuration of the reference's run, which a collection keeps
(`collect_defRep`, and `collect_configRep` for the return to no frame).  `topSpec_gc` combines the
rules with the collection that `runStep` may make before each step, beside `stepSpec_gc` for the
evaluator's rules. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

/-! ## Ends of a step -/

/-- The end of a step from `m` to `m'` that allocates at most `cost` slots, toward a machine that
meets `P`: the step keeps the slots in use (`Keep`) and the registers of `EvalRegs`, and either
runs out of space, only when fewer than `cost` slots are free, or ends at a machine that meets `P`
under a map that grows `φ`, with every slot that it put in use meeting `NewSlotOk`.
`StepEnd pc T φ m m' c c'` is `StepTo (stepCost pc c) φ m m'` of `ConfigRep · T · c'`. -/
def StepTo (cost : Nat) (φ : LocMap) (m m' : Machine) (P : LocMap → Machine → Prop) : Prop :=
  ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ Keep φ' m.heap m.top.toNat m'.heap ∧ EvalRegs m m' ∧
    ((m'.status = S_SPACE ∧ room m < cost) ∨
     (P φ' m' ∧ room m ≤ room m' + cost ∧ ∀ i, NewIn m m' i → NewSlotOk m'.heap m'.top.toNat i))

theorem stepEnd_iff {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} :
    StepEnd pc T φ m m' c c' ↔
      StepTo (stepCost pc c) φ m m' fun φ' m'' => ConfigRep φ' T m'' c' := Iff.rfl

theorem StepTo.mono {a b : Nat} {φ : LocMap} {m m' : Machine} {P Q : LocMap → Machine → Prop}
    (h : StepTo a φ m m' P) (hab : a ≤ b) (hPQ : ∀ φ' m'', P φ' m'' → Q φ' m'') :
    StepTo b φ m m' Q := by
  obtain ⟨φ', hg, hk, hr, hend⟩ := h
  refine ⟨φ', hg, hk, hr, ?_⟩
  rcases hend with ⟨hs, hc⟩ | ⟨hp, hc, hn⟩
  · exact Or.inl ⟨hs, by omega⟩
  · exact Or.inr ⟨hPQ _ _ hp, by omega, hn⟩

/-- The machine at the end of a step keeps the console's world, whose registers `EvalRegs`
keeps. -/
theorem StepTo.world {cost : Nat} {φ : LocMap} {m m' : Machine} {P : LocMap → Machine → Prop}
    {src : LeanExe.Bytes} {w : Demos.Scheme.Semantics.Ports.World} (h : StepTo cost φ m m' P)
    (hw : WorldRep src m w) : StepTo cost φ m m' fun φ' m'' => P φ' m'' ∧ WorldRep src m'' w := by
  obtain ⟨φ', hg, hk, hr, hend⟩ := h
  refine ⟨φ', hg, hk, hr, ?_⟩
  rcases hend with h | ⟨hp, hc, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨hp, hw.congr hr.2.2.2⟩, hc, hn⟩

/-- An end toward a configuration with at most one slot allocated is an end of `StepEnd` for a
rule of cost 8. -/
theorem StepTo.stepEnd {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} (h : StepTo 1 φ m m' fun φ' m'' => ConfigRep φ' T m'' c')
    (hc : stepCost pc c = 8) : StepEnd pc T φ m m' c c' :=
  h.mono (by omega) fun _ _ h => h

/-- A step that only extends the arena. -/
theorem stepTo_ext {cost : Nat} {φ : LocMap} {m m' : Machine} {P : LocMap → Machine → Prop}
    (he : Ext m m') (hP : P φ m') (hcost : room m ≤ room m' + cost) : StepTo cost φ m m' P :=
  ⟨φ, Grows.refl φ m.heap _, he.keep φ, he.regs, Or.inr ⟨hP, hcost, fun i hi => (he.newOk i hi).1⟩⟩

/-- A step that keeps the arena, the allocation index, and the free list. -/
theorem stepTo_same {cost : Nat} {φ : LocMap} {m m' : Machine} {P : LocMap → Machine → Prop}
    (h1 : m'.heap = m.heap) (h2 : m'.top = m.top) (h3 : m'.nfree = m.nfree) (h4 : m'.cap = m.cap)
    (hregs : EvalRegs m m') (hP : P φ m') : StepTo cost φ m m' P := by
  refine ⟨φ, Grows.refl φ m.heap _, by rw [h1]; exact Keep.refl φ m.heap _, hregs,
    Or.inr ⟨hP, ?_, fun i hi => absurd hi (NewSlot.not_of_eq h1 h2 i)⟩⟩
  unfold room; rw [h2, h3, h4]; omega

/-- A step that runs out of space with the arena unchanged. -/
theorem stepTo_space {cost : Nat} {φ : LocMap} {m m' : Machine} {P : LocMap → Machine → Prop}
    (h1 : m'.heap = m.heap) (hst : m'.status = S_SPACE) (hregs : EvalRegs m m')
    (hcap : room m < cost) : StepTo cost φ m m' P :=
  ⟨φ, Grows.refl φ m.heap _, by rw [h1]; exact Keep.refl φ m.heap _, hregs, Or.inl ⟨hst, hcap⟩⟩

/-! ## Pushes of a frame -/

/-- A frame pushed from a machine without a decided outcome: out of space when no slot is free, and
otherwise an extension with the frame at the slot of the allocation on top and one slot fewer
free. -/
theorem pushFrameN_cases {m : Machine} (hm : Inv m) (hl : m.status = 0) (sub n b c d : UInt64)
    (hsub : sub < 65536) :
    (room m = 0 ∧ pushFrameN m sub n b c d =
        { m with status := S_SPACE, detail := 0, mode := DONE, k := m.val }) ∨
    (0 < room m ∧ Ext m (pushFrameN m sub n b c d) ∧
      (pushFrameN m sub n b c d).heap[Fresh m 0]! = ⟨mkKind K_FRAME sub n, m.k, b, c, d⟩ ∧
      (pushFrameN m sub n b c d).k = ref (Fresh m 0) ∧
      FrameAt (pushFrameN m sub n b c d).heap (pushFrameN m sub n b c d).top.toNat
        (ref (Fresh m 0)) (Fresh m 0) sub n ∧
      room (pushFrameN m sub n b c d) = room m - 1) := by
  by_cases h : 0 < room m
  · obtain ⟨hx, hslot, hk, hlt, hroom, -⟩ := pushFrameN_spec hm hl h sub n b c d hsub
    exact Or.inr ⟨h, hx, hslot, hk, frameAt_new hslot (fresh_pos hm 0) hlt (fresh_lt24 hm h), hroom⟩
  · refine Or.inl ⟨by omega, ?_⟩
    unfold pushFrameN; rw [allocSlot_full hm (by omega), fail_eq hl]

/-- The frame `E_TOP` with the count `l` and the fields `b` and `c` pushed above no frame from `m`,
whose `loc` the step sets to `L`. -/
theorem pushTop_cases {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    (L l b c : UInt64) :
    (room m = 0 ∧ pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0 =
        { m with k := m.val, loc := L, status := S_SPACE, detail := 0, mode := DONE }) ∨
    (0 < room m ∧ Ext m (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0) ∧
      (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0).heap[Fresh m 0]! =
        ⟨mkKind K_FRAME E_TOP l, NONE, b, c, 0⟩ ∧
      (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0).k = ref (Fresh m 0) ∧
      FrameAt (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0).heap
        (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0).top.toNat
        (ref (Fresh m 0)) (Fresh m 0) E_TOP l ∧
      room (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0) = room m - 1) := by
  have hx1 : Ext m { m with k := NONE, loc := L } :=
    (Ext.refl he.inv he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  rcases pushFrameN_cases hx1.inv hx1.live E_TOP l b c 0 (by decide) with
    ⟨h0, hp⟩ | ⟨h, hx, hslot, hk, hfr, hroom⟩
  · exact Or.inl ⟨h0, hp⟩
  · exact Or.inr ⟨h, hx1.trans hx, hslot, hk, hfr, hroom⟩

/-- `TopR` of a frame `E_TOP` above no frame in an extension of `m`, whose fields `b` and `c` held
the pending forms and the prepared program in `m`. -/
theorem topR_new {φ : LocMap} {m M : Machine} {F : Nat} {l b c : UInt64} {tfs : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} (hx : Ext m M)
    (hslot : M.heap[F]! = ⟨mkKind K_FRAME E_TOP l, NONE, b, c, 0⟩)
    (hfr : FrameAt M.heap M.top.toNat (ref F) F E_TOP l)
    (hb : RunTopChain φ m.heap m.top.toNat b tfs) (hc : PrepRep φ m.heap m.top.toNat c rest) :
    TopR φ M.heap M.top.toNat (ref F) tfs rest :=
  ⟨F, l, hfr, by rw [hslot], by rw [hslot]; exact hb.keep (hx.keep φ) (fun _ _ e => e) hx.top,
    by rw [hslot]; exact hc.keep (hx.keep φ) (fun _ _ e => e) hx.top⟩

/-! ## The machine at the frame `E_TOP` -/

theorem KontRep.nil_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    (hk : KontRep φ h t T w []) : w = NONE := by
  cases hk; rfl

theorem KontRep.top_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {pending : List TopForm} {rest : List (Except SyntaxError (List TopForm))} {k : List Frame}
    (hk : KontRep φ h t T w (.top pending rest :: k)) : k = [] ∧ T φ h t w pending rest := by
  cases hk with
  | top hr => exact ⟨rfl, hr⟩

/-- A machine that represents a return to the frame of the top level: the continuation is the
frame alone, and the frame `E_TOP` at slot `i` above no frame holds the pending forms and the
prepared program that remains. -/
theorem ConfigRep.top_inv {φ : LocMap} {m : Machine} {v : Val} {pending : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopR m (.ret v (.top pending rest :: k) s)) :
    k = [] ∧ m.mode = RETURN ∧ ValRep φ m.heap m.top.toNat TopR m.val v ∧ EvalOk φ TopR m s ∧
      ∃ i n, FrameAt m.heap m.top.toNat m.k i E_TOP n ∧ (m.heap[i]!).a = NONE ∧
        RunTopChain φ m.heap m.top.toNat (m.heap[i]!).b pending ∧
        PrepRep φ m.heap m.top.toNat (m.heap[i]!).c rest := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨hk, hr⟩ := hkr.top_inv
  exact ⟨hk, hmode, hv, he, hr⟩

/-- The test of `returnStep` for the record of a syntax error fails at the chain of a datum's
forms: the chain is `NONE` for a datum without forms, and otherwise a chain cell. -/
theorem RunTopChain.not_synErr {φ : LocMap} {h : Array Slot} {t : Nat} {w : UInt64}
    {fs : List TopForm} (hc : RunTopChain φ h t w fs) :
    (w != NONE && subOf (slotAt h w).kind == C_SYNERR) = false := by
  obtain ⟨N, -, hc⟩ := hc
  cases fs with
  | nil => rw [hc.nil_inv]; simp
  | cons f fs =>
    obtain ⟨j, hat, -, -⟩ := hc.cons_inv
    rw [hat.1, slotAt_ref h (by have := hat.2.2.2.1; omega), hat.sub_eq,
      show (C_CHAIN == C_SYNERR) = false by decide, Bool.and_false]

/-! ## The rules of one step -/

/-- A pending expression (§5.1): its evaluation in the empty environment above a new frame
`E_TOP` of the forms after it. -/
theorem ret_topExpr (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {e : Expr} {tfs : List TopForm} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopR m (.ret v (.top (.expr e :: tfs) rest :: k) s)) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 1 φ m (step names src m) fun φ' m' => ConfigRep φ' TopR m' (Demos.Scheme.Semantics.step
        Demos.Scheme.Semantics.Numeric.fixnum (.ret v (.top (.expr e :: tfs) rest :: k) s)) := by
  obtain ⟨rfl, hmode, -, he, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.top_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  obtain ⟨j, hat, hfj, hrest⟩ := hch.cons_inv
  have hj : j < 2 ^ 61 := by have := hat.2.2.2.1; omega
  have hfa : fa m.heap (m.heap[i]!).b = (m.heap[j]!).a := by rw [hat.1, fa_ref _ hj]
  have hfb : fb m.heap (m.heap[i]!).b = (m.heap[j]!).b := by rw [hat.1, fb_ref _ hj]
  have hstep : returnStep m =
      { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind } E_TOP
          (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL } := by
    unfold returnStep locOf
    simp [hne, hslot, hsub, ha, hat.ne_none, hfa, hfb, E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET,
      E_GDEF, E_TOP]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (locOf m (m.heap[i]!).kind) (m.heap[j]!).b
      (m.heap[i]!).c with ⟨h0, hp⟩ | ⟨hr, hx, hslot', hk', hfr, hroom⟩
  · rw [hp]
    exact stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
  · have hx' := hx.congr (m'' := { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind }
        E_TOP (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL }) rfl rfl rfl rfl rfl rfl rfl rfl
    refine stepTo_ext hx' ⟨rfl, hx'.code ⟨N, hN, hfj.expr_inv⟩, .nil, ?_, hx'.evalOk topR_stable he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega)
    show KontRep φ _ _ TopR (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top (topR_new hx' hslot' hfr ⟨N, hN, hrest⟩ hpr)

/-- The next entry of the prepared program, the chain of a datum's forms (§5.1): the value
returns to a new frame `E_TOP` of those forms. -/
theorem ret_topNext (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {tfs : List TopForm} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopR m (.ret v (.top [] (.ok tfs :: rest) :: k) s)) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 1 φ m (step names src m) fun φ' m' => ConfigRep φ' TopR m' (Demos.Scheme.Semantics.step
        Demos.Scheme.Semantics.Numeric.fixnum (.ret v (.top [] (.ok tfs :: rest) :: k) s)) := by
  obtain ⟨rfl, hmode, hv, he, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.top_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hbn : (m.heap[i]!).b = NONE := hch.nil_inv
  obtain ⟨p, np, hop, hkp, hx, hrest⟩ := hpr.cons_inv
  have hx : RunTopChain φ m.heap m.top.toNat (m.heap[p]!).a tfs := hx
  have hp : p < 2 ^ 61 := hop.lt
  have hpair : isPair m.heap (m.heap[i]!).c = true := by
    rw [hop.1]
    exact isPair_ref ⟨rfl, hop.2⟩ (by rw [hkp]; exact kindByte_mkKind (by decide) (by decide))
  have hfa : fa m.heap (m.heap[i]!).c = (m.heap[p]!).a := by rw [hop.1, fa_ref _ hp]
  have hfb : fb m.heap (m.heap[i]!).c = (m.heap[p]!).b := by rw [hop.1, fb_ref _ hp]
  have hsl : slotAt m.heap (m.heap[i]!).c = m.heap[p]! := by rw [hop.1, slotAt_ref _ hp]
  have hsyn := hx.not_synErr
  have hstep : returnStep m =
      returnVal (pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind } E_TOP
        (countOf (m.heap[p]!).kind) (m.heap[p]!).a (m.heap[p]!).b 0) m.val := by
    unfold returnStep locOf
    simp [hne, hslot, hsub, ha, hbn, hpair, hfa, hfb, hsl, hsyn, E_FN, E_ARG, E_IF, E_SEQ, E_LSET,
      E_GSET, E_GDEF, E_TOP]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (countOf (m.heap[p]!).kind) (m.heap[p]!).a
      (m.heap[p]!).b with ⟨h0, hp⟩ | ⟨hr, hx', hslot', hk', hfr, hroom⟩
  · rw [hp]
    exact stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
  · have hx'' := hx'.congr (m'' := returnVal (pushFrameN
        { m with k := NONE, loc := locOf m (m.heap[i]!).kind } E_TOP (countOf (m.heap[p]!).kind)
        (m.heap[p]!).a (m.heap[p]!).b 0) m.val) rfl rfl rfl rfl rfl rfl rfl rfl
    refine stepTo_ext hx'' ⟨rfl, hx''.val topR_stable hv, ?_, hx''.evalOk topR_stable he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega)
    show KontRep φ _ _ TopR (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top (topR_new hx'' hslot' hfr hx hrest)

/-- The next entry of the prepared program, the record of a syntax error: the error is the run's
outcome. -/
theorem ret_topError (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {er : SyntaxError} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopR m (.ret v (.top [] (.error er :: rest) :: k) s)) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 0 φ m (step names src m) fun φ' m' => ConfigRep φ' TopR m' (Demos.Scheme.Semantics.step
        Demos.Scheme.Semantics.Numeric.fixnum (.ret v (.top [] (.error er :: rest) :: k) s)) := by
  obtain ⟨rfl, hmode, -, he, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.top_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hbn : (m.heap[i]!).b = NONE := hch.nil_inv
  obtain ⟨p, np, hop, hkp, hx, -⟩ := hpr.cons_inv
  obtain ⟨q, nq, hoq, hkq, -, -, hse⟩ := (hx : SynNode m.heap m.top.toNat (m.heap[p]!).a er)
  have hp : p < 2 ^ 61 := hop.lt
  have hpair : isPair m.heap (m.heap[i]!).c = true := by
    rw [hop.1]
    exact isPair_ref ⟨rfl, hop.2⟩ (by rw [hkp]; exact kindByte_mkKind (by decide) (by decide))
  have hfa : fa m.heap (m.heap[i]!).c = (m.heap[p]!).a := by rw [hop.1, fa_ref _ hp]
  have hsl : slotAt m.heap (m.heap[p]!).a = m.heap[q]! := by rw [hoq.1, slotAt_ref _ hoq.lt]
  have hsq : subOf (m.heap[q]!).kind = C_SYNERR := by
    rw [hkq]; exact subOf_mkKind (by decide) (by decide)
  have hstep : returnStep m =
      fail { m with k := NONE, loc := countOf (m.heap[q]!).kind } (m.heap[q]!).c
        (m.heap[q]!).d := by
    unfold returnStep
    simp [hne, hslot, hsub, ha, hbn, hpair, hfa, hsl, hsq, hoq.ne_none, E_FN, E_ARG, E_IF, E_SEQ,
      E_LSET, E_GSET, E_GDEF, E_TOP]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep,
    fail_eq (m := { m with k := NONE, loc := countOf (m.heap[q]!).kind }) he.live]
  exact stepTo_same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨hse.status_ne, hse⟩

/-! ## The rules of two steps -/

/-- The end of the program: the value returns to no frame.  The machine represents `.ret v [] s`,
whose rule `ret_nil` gives the reference's `.halt v s`. -/
theorem ret_topEnd (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {k : List Frame} {s : State} (hc : ConfigRep φ TopR m (.ret v (.top [] [] :: k) s)) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 0 φ m (step names src m) fun φ' m' => ConfigRep φ' TopR m' (.ret v [] s) := by
  obtain ⟨rfl, hmode, hv, he, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.top_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hbn : (m.heap[i]!).b = NONE := hch.nil_inv
  have hcn : (m.heap[i]!).c = NILV := hpr.nil_inv
  have hstep : returnStep m =
      { m with k := NONE, loc := locOf m (m.heap[i]!).kind, val := m.val, mode := RETURN } := by
    unfold returnStep locOf returnVal
    simp [hne, hslot, hsub, ha, hbn, hcn, isPair_nil, E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET,
      E_GDEF, E_TOP]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  exact stepTo_same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, hv, .nil, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- A return to no frame in the run of the export `run`: the value goes to the printer, the
reference's `.halt` (§7.2). -/
theorem ret_nil (names : Array UInt64) (src : LeanExe.Bytes) {T : TopRel} {φ : LocMap}
    {m : Machine} {v : Val} {s : State} (hc : ConfigRep φ T m (.ret v [] s)) (hh : m.host = H_RUN) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 0 φ m (step names src m) fun φ' m' => ConfigRep φ' T m' (.halt v s) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  have hk : m.k = NONE := hkr.nil_inv
  have hstep : returnStep m = { m with x := m.val, aux := DONE, mode := PRINT } := by
    unfold returnStep; simp [hk, hh]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  exact stepTo_same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, hv, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- The machine between the two steps of a top-level definition `(define x e)` with the
continuation `k`: mode `EVAL` at the definition's node `C_GDEF` under the evaluator's constants, no
environment, the continuation `k`, and the invariants of evaluation of the state `s`.  The next step
pushes the frame `E_GDEF` and evaluates `e`. -/
def DefRep (φ : LocMap) (T : TopRel) (m : Machine) (x : Sym) (e : Expr) (k : List Frame)
    (s : State) : Prop :=
  m.mode = EVAL ∧
    (∃ N : Nat → Prop, (∀ i, N i → i < m.top.toNat) ∧
      TopRep m.heap m.top.toNat N (RunConst φ m.heap m.top.toNat) m.x (.define x e)) ∧
    m.env = NONE ∧ KontRep φ m.heap m.top.toNat T m.k k ∧ EvalOk φ T m s

/-- A pending definition (§5.2): the evaluation of its node `C_GDEF` above a new frame `E_TOP` of
the forms after it. -/
theorem ret_topDefine (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {x : Sym} {e : Expr} {tfs : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopR m (.ret v (.top (.define x e :: tfs) rest :: k) s)) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 1 φ m (step names src m) fun φ' m' =>
        DefRep φ' TopR m' x e (.top tfs rest :: k) s := by
  obtain ⟨rfl, hmode, -, he, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.top_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  obtain ⟨j, hat, hfj, hrest⟩ := hch.cons_inv
  have hj : j < 2 ^ 61 := by have := hat.2.2.2.1; omega
  have hfa : fa m.heap (m.heap[i]!).b = (m.heap[j]!).a := by rw [hat.1, fa_ref _ hj]
  have hfb : fb m.heap (m.heap[i]!).b = (m.heap[j]!).b := by rw [hat.1, fb_ref _ hj]
  have hstep : returnStep m =
      { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind } E_TOP
          (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL } := by
    unfold returnStep locOf
    simp [hne, hslot, hsub, ha, hat.ne_none, hfa, hfb, E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET,
      E_GDEF, E_TOP]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (locOf m (m.heap[i]!).kind) (m.heap[j]!).b
      (m.heap[i]!).c with ⟨h0, hp⟩ | ⟨hr, hx, hslot', hk', hfr, hroom⟩
  · rw [hp]
    exact stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
  · have hx' := hx.congr (m'' := { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind }
        E_TOP (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL }) rfl rfl rfl rfl rfl rfl rfl rfl
    refine stepTo_ext hx' ⟨rfl, ⟨N, fun i hi => lt_of_lt_of_le (hN i hi) hx'.top,
      hfj.keepRun (hx'.keep φ) (fun _ _ e => e) hx'.top hN⟩, rfl, ?_, hx'.evalOk topR_stable he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega)
    show KontRep φ _ _ TopR (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top (topR_new hx' hslot' hfr ⟨N, hN, hrest⟩ hpr)

/-- The second step of a top-level definition: the frame `E_GDEF` that holds the symbol, and the
evaluation of the expression in the empty environment. -/
theorem defRep_step (names : Array UInt64) (src : LeanExe.Bytes) {T : TopRel} {φ : LocMap}
    {m : Machine} {x : Sym} {e : Expr} {k : List Frame} {s : State} (hT : T.Stable)
    (hd : DefRep φ T m x e k s) :
    RuleReach names src 1 m (step names src m) ∧
      StepTo 1 φ m (step names src m) fun φ' m' =>
        ConfigRep φ' T m' (.eval e [] (.define x :: k) s) := by
  obtain ⟨hmode, ⟨N, hN, htop⟩, henv, hkr, he⟩ := hd
  obtain ⟨i, hat, hsym, hcode⟩ := htop.define_inv
  obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
  have hstep : evalStep m =
      { pushFrameN m E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0 with
        x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind } := by
    unfold evalStep locOf; simp only [hslot, hsub]
    simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF, C_LSET, C_GSET, C_GDEF]
  refine ⟨RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_EVAL names src hmode, hstep]
  rcases pushFrameN_cases he.inv he.live E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0
      (by decide) with ⟨h0, hp⟩ | ⟨hr, hx, hslot', hk', hfr, hroom⟩
  · rw [hp]
    exact stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
  · have hx' := hx.congr (m'' := { pushFrameN m E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a
        0 0 with x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind }) rfl rfl rfl rfl rfl rfl
        rfl rfl
    refine stepTo_ext hx' ⟨?_, hx'.code ⟨N, hN, hcode⟩, ?_, ?_, hx'.evalOk hT he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega)
    · show (pushFrameN m E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0).mode = EVAL
      rw [pushFrameN_ok he.inv hr]; exact hmode
    · show EnvRep φ _ _ (pushFrameN _ _ _ _ _ _).env _
      rw [show (pushFrameN m E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0).env = m.env by
        rw [pushFrameN_ok he.inv hr], henv]
      exact .nil
    · show KontRep φ _ _ T (pushFrameN _ _ _ _ _ _).k _
      rw [hk']
      refine .define hfr (by rw [hslot']; exact hsym.keep (hx'.keep φ) hx'.top) ?_
      rw [hslot']
      exact hx'.kont hT hkr

/-- A collection keeps the machine between the two steps of a top-level definition, under the map
that the collection keeps: its roots are the node `C_GDEF` in `x` and the continuation `k`. -/
theorem collect_defRep {φ : LocMap} {T : TopRel} {m : Machine} {x : Sym} {e : Expr}
    {k : List Frame} {s : State} (hT : T.StableGc) (hd : DefRep φ T m x e k s) :
    ∃ ys, GcPre m ys ∧ Collected m ys (collect m) ∧
      DefRep (gcMap φ m ys) T (collect m) x e k s := by
  obtain ⟨hmode, ⟨N, hN, htop⟩, henv, hkr, he⟩ := hd
  obtain ⟨ys, hp, hys⟩ := gcPre_of_evalOk he
  have hC := collect_spec hp
  have G := gcRun_collect hp hys
  have R := gcMap_restricts φ m ys
  have hx : m.x ∈ rootWords m := by simp [rootWords, hmode]
  refine ⟨ys, hp, hC, by rw [GcRel.mode_eq hC]; exact hmode, ⟨N, ?_, ?_⟩,
    by rw [GcRel.env_eq hC]; exact henv, ?_, evalOk_collect hT hp he⟩
  · rw [GcRel.top_eq hC]; exact hN
  · rw [GcRel.top_eq hC, GcRel.x_eq hC]
    exact G.topRep (G.runConstGc R) hN htop (GcRel.liveW_root hx)
  · rw [GcRel.top_eq hC, GcRel.k_eq hC]
    exact kontRep_collect hT hp hys he.map (GcRel.liveW_root List.mem_cons_self) hkr

/-! ## The machine between two steps -/

/-- The machine between the two steps of a rule of the top level whose next configuration is `c`:
`DefRep` before the evaluation of a definition's expression, and the return of `v` to no frame
before `.halt v s`.  A machine of `DefRep` represents no configuration, and `.ret v [] s` is no
configuration of the reference's run, whose rule at `.top [] []` gives `.halt v s` at once. -/
def TopMid (φ : LocMap) (T : TopRel) (m : Machine) (c : Config) : Prop :=
  (∃ x e k s, c = .eval e [] (.define x :: k) s ∧ DefRep φ T m x e k s) ∨
    (∃ v s, c = .halt v s ∧ ConfigRep φ T m (.ret v [] s))

/-- The second step of a rule of the top level from `m`, which meets `TopMid` of the rule's next
configuration `c` under `φ`, in the world `w`: `runStep` collects first or not, `gcStart m` meets
`TopMid` and represents the world under a restriction `φ₀` of `φ`, and one step of `runStep`, which
allocates at most one slot, reaches a machine that represents `c` and `w`. -/
def TopFinish (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World) : Prop :=
  ∃ φ₀ m', LocMap.Sub φ₀ φ ∧
    ((gcStart m = m ∧ φ₀ = φ) ∨
      ∃ ys, GcPre m ys ∧ Collected m ys (gcStart m) ∧ φ₀ = gcMap φ m ys) ∧
    TopMid φ₀ T (gcStart m) c ∧ WorldRep src (gcStart m) w ∧ RunReach names src 1 m m' ∧
    StepTo 1 φ₀ (gcStart m) m' fun φ' m'' => ConfigRep φ' T m'' c ∧ WorldRep src m'' w

/-- The machine from which `runStep` steps meets a predicate `P` of the map and the machine that
`m` meets and that a collection keeps: `m` under `φ`, or `collect m` under `gcMap φ m ys`. -/
theorem gcStart_cases {φ : LocMap} {m : Machine} {P : LocMap → Machine → Prop} (hP : P φ m)
    (hgc : (m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) →
      ∃ ys, GcPre m ys ∧ Collected m ys (collect m) ∧ P (gcMap φ m ys) (collect m)) :
    ∃ φ₀, LocMap.Sub φ₀ φ ∧
      ((gcStart m = m ∧ φ₀ = φ) ∨
        ∃ ys, GcPre m ys ∧ Collected m ys (gcStart m) ∧ φ₀ = gcMap φ m ys) ∧
      P φ₀ (gcStart m) := by
  by_cases hg : ((m.mode == EVAL || m.mode == RETURN || m.mode == APPLY) && collectDue m) = true
  · have e : gcStart m = collect m := by unfold gcStart; rw [ite_eq_left hg]
    have hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
      rcases hg.1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨ys, hp, hC, hP'⟩ := hgc hb
    rw [e]
    exact ⟨gcMap φ m ys, gcMap_sub φ m ys, Or.inr ⟨ys, hp, hC, rfl⟩, hP'⟩
  · have e : gcStart m = m := by unfold gcStart; rw [ite_eq_right hg]
    rw [e]
    exact ⟨φ, fun _ _ h => h, Or.inl ⟨rfl, rfl⟩, hP⟩

/-- One step of `runStep` from a machine without a decided outcome whose mode is not `DONE`. -/
theorem runReach_one {src : LeanExe.Bytes} {m : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE) :
    RunReach names src 1 m (step names src (gcStart m)) :=
  .next hs hd (by rw [runStep_eq]; exact .refl _)

/-- The second step of a rule of the top level, with the collection that `runStep` may make
first. -/
theorem topMid_gc {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (hT : T.Stable) (hTg : T.StableGc)
    (hmid : TopMid φ T m c) (hw : WorldRep src m w) : TopFinish T src φ m c w := by
  rcases hmid with ⟨x, e, k, s, rfl, hd⟩ | ⟨v, s, rfl, hc⟩
  · have he := hd.2.2.2.2
    obtain ⟨φ₀, hsub, hg, hd₀, hw₀⟩ :=
      gcStart_cases (P := fun φ m => DefRep φ T m x e k s ∧ WorldRep src m w) ⟨hd, hw⟩ fun _ => by
        obtain ⟨ys, hp, hC, hd'⟩ := collect_defRep hTg hd
        exact ⟨ys, hp, hC, hd', collect_worldRep he.inv hp hw⟩
    exact ⟨φ₀, _, hsub, hg, Or.inl ⟨x, e, k, s, rfl, hd₀⟩, hw₀,
      runReach_one he.live (by rw [hd.1]; decide), (defRep_step names src hT hd₀).2.world hw₀⟩
  · have he := hc.2.2.2
    obtain ⟨φ₀, hsub, hg, hc₀, hw₀⟩ :=
      gcStart_cases (P := fun φ m => ConfigRep φ T m (.ret v [] s) ∧ WorldRep src m w) ⟨hc, hw⟩
        fun hb => by
          obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep hTg hc hb he.live
          exact ⟨ys, hp, hC, hc', collect_worldRep he.inv hp hw⟩
    exact ⟨φ₀, _, hsub, hg, Or.inr ⟨v, s, rfl, hc₀⟩, hw₀,
      runReach_one he.live (by rw [hc.1]; decide),
      ((ret_nil names src hc₀ hw₀.1).2.mono (by omega) fun _ _ h => h).world hw₀⟩

/-! ## The rules with the collections of `runStep` -/

/-- An end toward a configuration with at most one slot allocated, in the console's world, which
the step keeps, is an end of `StepEndIO` for a rule of cost 8. -/
theorem StepTo.io {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c c' : Config} {w : Demos.Scheme.Semantics.Ports.World}
    (h : StepTo 1 φ m m' fun φ' m'' => ConfigRep φ' T m'' c') (hw : WorldRep src m w)
    (hc : stepCost pc c = 8) : StepEndIO pc T src φ m m' c w (c', w) :=
  (h.stepEnd hc).io hw

/-- The rule of a configuration at the frame of the top level, from a machine that represents it
and the console's world: one step that ends as `StepEndIO` states, or the first of two steps, which
allocates at most one slot and reaches `TopMid` of the next configuration, from which `TopFinish`
gives the second. -/
theorem top_rule {pc : Prim → List Val → State → Nat} {src : LeanExe.Bytes} {φ : LocMap}
    {m : Machine} {v : Val} {pending : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World}
    (hc : ConfigRep φ TopR m (.ret v (.top pending rest :: k) s)) (hw : WorldRep src m w) :
    StepEndIO pc TopR src φ m (step names src m) (.ret v (.top pending rest :: k) s) w
        (stepIO (.ret v (.top pending rest :: k) s) w) ∨
      StepTo 1 φ m (step names src m) fun φ₁ m₁ =>
        TopMid φ₁ TopR m₁ (stepIO (.ret v (.top pending rest :: k) s) w).1 ∧
        WorldRep src m₁ (stepIO (.ret v (.top pending rest :: k) s) w).2 ∧
        TopFinish TopR src φ₁ m₁ (stepIO (.ret v (.top pending rest :: k) s) w).1
          (stepIO (.ret v (.top pending rest :: k) s) w).2 := by
  match pending, rest, hc with
  | .expr e :: tfs, rest, hc => exact Or.inl ((ret_topExpr names src hc).2.io hw rfl)
  | .define x e :: tfs, rest, hc =>
    refine Or.inr (((ret_topDefine names src hc).2.world hw).mono le_rfl
      fun φ₁ m₁ ⟨hd, hw₁⟩ => ?_)
    have hmid : TopMid φ₁ TopR m₁ (.eval e [] (.define x :: .top tfs rest :: k) s) :=
      Or.inl ⟨x, e, _, s, rfl, hd⟩
    exact ⟨hmid, hw₁, topMid_gc topR_stable topR_stableGc hmid hw₁⟩
  | [], [], hc =>
    refine Or.inr (((ret_topEnd names src hc).2.world hw).mono (by omega)
      fun φ₁ m₁ ⟨hc₁, hw₁⟩ => ?_)
    have hmid : TopMid φ₁ TopR m₁ (.halt v s) := Or.inr ⟨v, s, rfl, hc₁⟩
    exact ⟨hmid, hw₁, topMid_gc topR_stable topR_stableGc hmid hw₁⟩
  | [], .ok tfs :: rest, hc => exact Or.inl ((ret_topNext names src hc).2.io hw rfl)
  | [], .error er :: rest, hc =>
    exact Or.inl (((ret_topError names src hc).2.mono (by omega) fun _ _ h => h).io hw rfl)

/-- The rules of the frame of the top level as steps of `runStep`, beside `stepSpec_gc` for the
evaluator's rules.  From a machine that represents a configuration `.ret v (.top pending rest :: k)
s` and the console's world, `runStep` takes its first step from `gcStart m`, the machine collected
or not, which represents the configuration and the world under a restriction `φ₀` of `φ`.  That
step allocates at most one slot.  It ends as `StepEndIO` states for the rule (a pending
expression, and the next entry of the prepared program, a datum's forms or a syntax error), or it
ends at `TopMid` of the rule's next configuration (a pending definition, and the end of the
program), from which `TopFinish` gives the second step of `runStep`, which allocates at most one
slot and reaches a machine that represents the next configuration and the world. -/
theorem topSpec_gc {pc : Prim → List Val → State → Nat} {src : LeanExe.Bytes} {φ : LocMap}
    {m : Machine} {v : Val} {pending : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World}
    (hc : ConfigRep φ TopR m (.ret v (.top pending rest :: k) s)) (hw : WorldRep src m w) :
    ∃ φ₀ m', LocMap.Sub φ₀ φ ∧
      ((gcStart m = m ∧ φ₀ = φ) ∨
        ∃ ys, GcPre m ys ∧ Collected m ys (gcStart m) ∧ φ₀ = gcMap φ m ys) ∧
      ConfigRep φ₀ TopR (gcStart m) (.ret v (.top pending rest :: k) s) ∧
      WorldRep src (gcStart m) w ∧ RunReach names src 1 m m' ∧
      (StepEndIO pc TopR src φ₀ (gcStart m) m' (.ret v (.top pending rest :: k) s) w
          (stepIO (.ret v (.top pending rest :: k) s) w) ∨
        StepTo 1 φ₀ (gcStart m) m' fun φ₁ m₁ =>
          TopMid φ₁ TopR m₁ (stepIO (.ret v (.top pending rest :: k) s) w).1 ∧
          WorldRep src m₁ (stepIO (.ret v (.top pending rest :: k) s) w).2 ∧
          TopFinish TopR src φ₁ m₁ (stepIO (.ret v (.top pending rest :: k) s) w).1
            (stepIO (.ret v (.top pending rest :: k) s) w).2) := by
  have he := hc.2.2.2
  obtain ⟨φ₀, hsub, hg, hc₀, hw₀⟩ := gcStart_cases
    (P := fun φ m => ConfigRep φ TopR m (.ret v (.top pending rest :: k) s) ∧ WorldRep src m w)
    ⟨hc, hw⟩ fun hb => by
      obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep topR_stableGc hc hb he.live
      exact ⟨ys, hp, hC, hc', collect_worldRep he.inv hp hw⟩
  exact ⟨φ₀, _, hsub, hg, hc₀, hw₀, runReach_one he.live (by rw [hc.1]; decide), top_rule hc₀ hw₀⟩

end Demos.Scheme.Refinement
