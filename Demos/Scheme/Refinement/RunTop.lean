module

public import Demos.Scheme.Refinement.TopStep
public import Demos.Scheme.Refinement.Families
public import Demos.Scheme.Refinement.Render
public import Demos.Scheme.Refinement.RunRef

@[expose] public section

/-! The rules of a run in mode 2 as steps of `runStep` (part R7).

`TopK` is `TopR` with the condition that the errors of the remaining entries of the prepared program
name keywords only (`RestKw`).  The condition concerns the reference's entries alone, so `TopK` is
stable under `Keep` and under a collection whenever `TopR` is.  It carries the fact from the start
of the run, where `restKw_prepare` gives it, to the rule that reaches a syntax error, possibly
through the continuation of an escape procedure, so that `render_fault` receives `FaultKw`.  The
store of `prepare ds initState` holds no escape procedure, so its relation under `TopR` is its
relation under `TopK` (`EvalOk.anyTop`).

The rules of the frame of the top level are those of `TopStep.lean` with `TopK` in place of
`TopR`, whose statements give no `RestKw` after the step.  `RunRep` adds to `ConfigRep` and
`WorldRep` the facts that the end of a run needs: a fault's keyword is one of the 20, and the
machine of a final value has no frame.  `RunEnd` states the end of the steps of one rule.
`rule_end` gives it for every configuration that is no final value and no fault: `stepSpec_gc` for
the evaluator's rules, and the rules of the frame of the top level, of one or two steps, with the
collection that `runStep` may make before each step. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

/-! ## The relation of the frame of the top level -/

/-- `TopR` with the errors of the remaining entries naming keywords only. -/
def TopK : TopRel := fun φ h t w pending rest => TopR φ h t w pending rest ∧ RestKw rest

theorem topK_stable : TopK.Stable :=
  fun φ φ' h h' t t' w pending rest hk hg ht hr =>
    ⟨topR_stable φ φ' h h' t t' w pending rest hk hg ht hr.1, hr.2⟩

theorem topK_stableGc : TopK.StableGc :=
  fun φ m ys m' w pending rest hp hys hC hmap hw hr =>
    ⟨topR_stableGc φ m ys m' w pending rest hp hys hC hmap hw hr.1, hr.2⟩

theorem topK_bottom : TopK.Bottom :=
  fun φ h t w pending rest hr => topR_bottom φ h t w pending rest hr.1

/-! ## The store of the start -/

/-- A value that is no escape procedure has its relation under every relation of the frames of the
top level. -/
theorem ValRep.anyTop {φ : LocMap} {h : Array Slot} {t : Nat} {T T' : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) (he : NotEsc v) : ValRep φ h t T' w v := by
  cases hv with
  | bool b => exact .bool b
  | int h1 h2 => exact .int h1 h2
  | char hc => exact .char hc
  | sym hs => exact .sym hs
  | nil => exact .nil
  | unspecified => exact .unspecified
  | undefined => exact .undefined
  | eof => exact .eof
  | pair ho hk ha hd => exact .pair ho hk ha hd
  | vec hs ht hl => exact .vec hs ht hl
  | str hs ht hl => exact .str hs ht hl
  | prim hp ht => exact .prim hp ht
  | closure ho hk ht hc he' => exact .closure ho hk ht hc he'
  | escape => exact absurd he id

/-- The invariants of evaluation of a store without escape procedures hold under every relation of
the frames of the top level. -/
theorem EvalOk.anyTop {φ : LocMap} {T T' : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    (hs : NoEsc s) : EvalOk φ T' m s where
  inv := he.inv
  live := he.live
  map := he.map
  store l p hl := by
    obtain ⟨hlt, hpv⟩ := he.store l p hl
    refine ⟨hlt, ?_⟩
    cases p with
    | field i f => exact ValRep.anyTop hpv (hs.read l)
    | byte i k => exact hpv
    | obj i => trivial
    | prim c => trivial
  globals := he.globals
  syms := he.syms
  symsWf := he.symsWf
  chain := he.chain
  fresh := he.fresh
  links := he.links
  unassigned := he.unassigned

/-! ## The rules of the frame of the top level -/

/-- A machine that represents a return to the frame of the top level under `TopK`. -/
theorem ConfigRep.topK_inv {φ : LocMap} {m : Machine} {v : Val} {pending : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top pending rest :: k) s)) :
    k = [] ∧ m.mode = RETURN ∧ ValRep φ m.heap m.top.toNat TopK m.val v ∧ EvalOk φ TopK m s ∧
      RestKw rest ∧ ∃ i n, FrameAt m.heap m.top.toNat m.k i E_TOP n ∧ (m.heap[i]!).a = NONE ∧
        RunTopChain φ m.heap m.top.toNat (m.heap[i]!).b pending ∧
        PrepRep φ m.heap m.top.toNat (m.heap[i]!).c rest := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨hk, hr, hkw⟩ := hkr.top_inv
  exact ⟨hk, hmode, hv, he, hkw, hr⟩

/-- A pending expression: its evaluation above a new frame `E_TOP` of the forms after it. -/
theorem ret_topExprK (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {e : Expr} {tfs : List TopForm} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top (.expr e :: tfs) rest :: k) s)) :
    (StepTo 1 φ m (step names src m) fun φ' m' =>
      ConfigRep φ' TopK m' (.eval e [] (.top tfs rest :: k) s)) ∧ TopNew m (step names src m) := by
  obtain ⟨rfl, hmode, -, he, hkw, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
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
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (locOf m (m.heap[i]!).kind) (m.heap[j]!).b
      (m.heap[i]!).c with ⟨h0, hp⟩ | ⟨hr, hx, hslot', hk', hfr, hroom, hnew⟩
  · rw [hp]
    exact ⟨stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega), TopNew.of_eq rfl rfl⟩
  · have hx' := hx.congr (m'' := { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind }
        E_TOP (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL }) rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨stepTo_ext hx' ⟨rfl, hx'.code ⟨N, hN, hfj.expr_inv⟩, .nil, ?_,
      hx'.evalOk topK_stable he⟩ (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega),
      TopNew.push he.links hx' (fun i hi => hnew i hi)
        (TopFrameOk.top hf hslot' (Or.inl ⟨j, hat.1, rfl, rfl⟩))⟩
    show KontRep φ _ _ TopK (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top ⟨topR_new hx' hslot' hfr ⟨N, hN, hrest⟩ hpr, hkw⟩

/-- The next entry of the prepared program, the chain of a datum's forms: the value returns to a
new frame `E_TOP` of those forms. -/
theorem ret_topNextK (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {tfs : List TopForm} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top [] (.ok tfs :: rest) :: k) s)) :
    (StepTo 1 φ m (step names src m) fun φ' m' =>
      ConfigRep φ' TopK m' (.ret v (.top tfs rest :: k) s)) ∧ TopNew m (step names src m) := by
  obtain ⟨rfl, hmode, hv, he, hkw, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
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
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (countOf (m.heap[p]!).kind) (m.heap[p]!).a
      (m.heap[p]!).b with ⟨h0, hp⟩ | ⟨hr, hx', hslot', hk', hfr, hroom, hnew⟩
  · rw [hp]
    exact ⟨stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega), TopNew.of_eq rfl rfl⟩
  · have hx'' := hx'.congr (m'' := returnVal (pushFrameN
        { m with k := NONE, loc := locOf m (m.heap[i]!).kind } E_TOP (countOf (m.heap[p]!).kind)
        (m.heap[p]!).a (m.heap[p]!).b 0) m.val) rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨stepTo_ext hx'' ⟨rfl, hx''.val topK_stable hv, ?_, hx''.evalOk topK_stable he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega),
      TopNew.push he.links hx'' (fun i hi => hnew i hi)
        (TopFrameOk.top hf hslot' (Or.inr ⟨p, hop.1, rfl, rfl⟩))⟩
    show KontRep φ _ _ TopK (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top ⟨topR_new hx'' hslot' hfr hx hrest, hkw.tail⟩

/-- The next entry of the prepared program, the record of a syntax error: the error is the run's
outcome. -/
theorem ret_topErrorK (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {er : SyntaxError} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top [] (.error er :: rest) :: k) s)) :
    (StepTo 0 φ m (step names src m) fun φ' m' => ConfigRep φ' TopK m' (.fault (.syntax er))) ∧
      TopNew m (step names src m) := by
  obtain ⟨rfl, hmode, -, he, -, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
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
  rw [step_RETURN names src hmode, hstep,
    fail_eq (m := { m with k := NONE, loc := countOf (m.heap[q]!).kind }) he.live]
  exact ⟨stepTo_same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨hse.status_ne, hse⟩,
    TopNew.of_eq rfl rfl⟩

/-- The end of the program: the value returns to no frame. -/
theorem ret_topEndK (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {k : List Frame} {s : State} (hc : ConfigRep φ TopK m (.ret v (.top [] [] :: k) s)) :
    (StepTo 0 φ m (step names src m) fun φ' m' => ConfigRep φ' TopK m' (.ret v [] s)) ∧
      TopNew m (step names src m) := by
  obtain ⟨rfl, hmode, hv, he, -, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hbn : (m.heap[i]!).b = NONE := hch.nil_inv
  have hcn : (m.heap[i]!).c = NILV := hpr.nil_inv
  have hstep : returnStep m =
      { m with k := NONE, loc := locOf m (m.heap[i]!).kind, val := m.val, mode := RETURN } := by
    unfold returnStep locOf returnVal
    simp [hne, hslot, hsub, ha, hbn, hcn, isPair_nil, E_FN, E_ARG, E_IF, E_SEQ, E_LSET, E_GSET,
      E_GDEF, E_TOP]
  rw [step_RETURN names src hmode, hstep]
  exact ⟨stepTo_same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, hv, .nil, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, TopNew.of_eq rfl rfl⟩

/-- A pending definition: the evaluation of its node `C_GDEF` above a new frame `E_TOP` of the
forms after it. -/
theorem ret_topDefineK (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {v : Val} {x : Sym} {e : Expr} {tfs : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top (.define x e :: tfs) rest :: k) s)) :
    (StepTo 1 φ m (step names src m) fun φ' m' =>
      DefRep φ' TopK m' x e (.top tfs rest :: k) s) ∧ TopNew m (step names src m) := by
  obtain ⟨rfl, hmode, -, he, hkw, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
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
  rw [step_RETURN names src hmode, hstep]
  rcases pushTop_cases he (locOf m (m.heap[i]!).kind) (locOf m (m.heap[i]!).kind) (m.heap[j]!).b
      (m.heap[i]!).c with ⟨h0, hp⟩ | ⟨hr, hx, hslot', hk', hfr, hroom, hnew⟩
  · rw [hp]
    exact ⟨stepTo_space rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega), TopNew.of_eq rfl rfl⟩
  · have hx' := hx.congr (m'' := { pushFrameN { m with k := NONE, loc := locOf m (m.heap[i]!).kind }
        E_TOP (locOf m (m.heap[i]!).kind) (m.heap[j]!).b (m.heap[i]!).c 0 with
        x := (m.heap[j]!).a, env := NONE, mode := EVAL }) rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨stepTo_ext hx' ⟨rfl, ⟨N, fun i hi => lt_of_lt_of_le (hN i hi) hx'.top,
      hfj.keepRun (hx'.keep φ) (fun _ _ e => e) hx'.top hN⟩, rfl, ?_, hx'.evalOk topK_stable he⟩
      (by show room m ≤ room (pushFrameN _ _ _ _ _ _) + 1; omega),
      TopNew.push he.links hx' (fun i hi => hnew i hi)
        (TopFrameOk.top hf hslot' (Or.inl ⟨j, hat.1, rfl, rfl⟩))⟩
    show KontRep φ _ _ TopK (pushFrameN _ _ _ _ _ _).k _
    rw [hk']
    exact .top ⟨topR_new hx' hslot' hfr ⟨N, hN, hrest⟩ hpr, hkw⟩

/-! ## The ends of the rules -/

/-- The machine `m` represents the configuration `c` and the world `w` under `φ`, with the facts
that the end of a run needs: the keyword of a syntax error is one of the 20, and the machine of a
final value has no frame. -/
def RunRep (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World) : Prop :=
  ConfigRep φ TopK m c ∧ WorldRep src m w ∧ (∀ f, c = .fault f → FaultKw f) ∧
    ∀ v s, c = .halt v s → m.k = NONE

/-- The end of the steps of one rule from `m` toward the configuration and the world `r`: one or
more steps of `runStep` reach a machine that is out of space, at the output limit, or represents
`r`. -/
def RunEnd (src : LeanExe.Bytes) (m : Machine)
    (r : Config × Demos.Scheme.Semantics.Ports.World) : Prop :=
  ∃ n m', 0 < n ∧ RunReach names src n m m' ∧
    (m'.status = S_SPACE ∨ m'.status = S_OUTPUT ∨ ∃ φ', RunRep src φ' m' r.1 r.2)

/-- One step of the run is `runStep`. -/
theorem RunReach.one_inv {src : LeanExe.Bytes} {m m' : Machine} (h : RunReach names src 1 m m') :
    m' = runStep names src m := by
  cases h with
  | next _ _ h' => cases h'; rfl

/-- A return to no frame in the run of `run` leaves the frame chain empty. -/
theorem returnStep_nil_k {m : Machine} (hk : m.k = NONE) (hh : m.host = H_RUN) :
    (returnStep m).k = NONE := by
  have hstep : returnStep m = { m with x := m.val, aux := DONE, mode := PRINT } := by
    unfold returnStep; simp [hk, hh]
  rw [hstep]; exact hk

/-- The second step of a rule of the top level reaches a machine out of space or one that
represents the rule's next configuration with `RunRep`. -/
theorem topFinish_end {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (h : TopFinish TopK src φ m c w) :
    ∃ m', RunReach names src 1 m m' ∧ (m'.status = S_SPACE ∨ ∃ φ', RunRep src φ' m' c w) := by
  obtain ⟨φ₀, m', -, -, hmid, hw₀, hreach, ⟨φ', -, -, -, hend⟩, -⟩ := h
  refine ⟨m', hreach, ?_⟩
  rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
  · exact Or.inl hs
  · refine Or.inr ⟨φ', hc', hw', fun f hf => ?_, fun v s hv => ?_⟩
    · rcases hmid with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hf
    · rcases hmid with ⟨_, _, _, _, rfl, -⟩ | ⟨v', s', e, hc₀⟩
      · cases hv
      · rw [hv] at e
        cases e
        have hk : (gcStart m).k = NONE := hc₀.2.2.1.nil_inv
        rw [hreach.one_inv, runStep_eq, step_RETURN names src hc₀.1]
        exact returnStep_nil_k hk hw₀.1

/-- The rule of a configuration that the evaluator's part covers, by `stepSpec_gc`. -/
theorem eval_end (hnum : NumSim) {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (h : RunRep src φ m c w) (hr : EvalRule c) :
    RunEnd src m (stepIO c w) := by
  obtain ⟨hc, hw, -, -⟩ := h
  obtain ⟨φ₀, n, m', -, -, -, -, hn, hreach, -, hend⟩ :=
    stepSpec_gc (stepSpec familyCost) hnum topK_stable topK_stableGc topK_bottom hc hw hr
      (familySim c)
  refine ⟨n, m', hn, hreach, ?_⟩
  have hnext := stepIO_next c w hr
  rcases hend with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨φ', -, -, hc', hw', -⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · refine Or.inr (Or.inr ⟨φ', hc', hw', fun f hf => ?_, fun v s hv => ?_⟩)
    · rw [hf] at hnext
      cases f with
      | «syntax» e => exact absurd hnext id
      | _ => trivial
    · rw [hv] at hnext; exact absurd hnext id

/-- A return to no frame: one step to the final value. -/
theorem nil_end {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {v : Val} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World} (h : RunRep src φ m (.ret v [] s) w) :
    RunEnd src m (stepIO (.ret v [] s) w) := by
  obtain ⟨hc, hw, -, -⟩ := h
  obtain ⟨m', hreach, hend⟩ :=
    topFinish_end (topMid_gc topK_stable topK_stableGc (Or.inr ⟨v, s, rfl, hc⟩) hw)
  refine ⟨1, m', Nat.one_pos, hreach, ?_⟩
  rcases hend with hs | hr
  · exact Or.inl hs
  · exact Or.inr (Or.inr hr)

/-- A rule of the frame of the top level: one step, or two for a definition and for the end of
the program, each with the collection that `runStep` may make first. -/
theorem top_end {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {v : Val}
    {pending : List TopForm} {rest : List (Except SyntaxError (List TopForm))} {k : List Frame}
    {s : State} {w : Demos.Scheme.Semantics.Ports.World}
    (h : RunRep src φ m (.ret v (.top pending rest :: k) s) w) :
    RunEnd src m (stepIO (.ret v (.top pending rest :: k) s) w) := by
  obtain ⟨hc, hw, -, -⟩ := h
  have he := hc.2.2.2
  have hkw : RestKw rest := hc.topK_inv.2.2.2.2.1
  obtain ⟨φ₀, -, -, hc₀, hw₀⟩ := gcStart_cases
    (P := fun φ m => ConfigRep φ TopK m (.ret v (.top pending rest :: k) s) ∧ WorldRep src m w)
    ⟨hc, hw⟩ fun hb => by
      obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep topK_stableGc hc hb he.live
      exact ⟨ys, hp, hC, hc', collect_worldRep he.inv hp hw⟩
  have h1 : RunReach names src 1 m (step names src (gcStart m)) :=
    runReach_one he.live (by rw [hc.1]; decide)
  match pending, rest, hc₀, hkw with
  | .expr e :: tfs, rest, hc₀, _ =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topExprK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inr ⟨φ', hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩)
  | .define x e :: tfs, rest, hc₀, _ =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topDefineK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, -⟩ | ⟨⟨hd, hw₁⟩, -, -⟩
    · exact ⟨1, _, Nat.one_pos, h1, Or.inl hs⟩
    · obtain ⟨m₂, h2, hend2⟩ :=
        topFinish_end (topMid_gc topK_stable topK_stableGc (Or.inl ⟨x, e, _, s, rfl, hd⟩) hw₁)
      refine ⟨1 + 1, m₂, by omega, h1.trans h2, ?_⟩
      rcases hend2 with hs | hr
      · exact Or.inl hs
      · exact Or.inr (Or.inr hr)
  | [], [], hc₀, _ =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topEndK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc₁, hw₁⟩, -, -⟩
    · exact ⟨1, _, Nat.one_pos, h1, Or.inl hs⟩
    · obtain ⟨m₂, h2, hend2⟩ :=
        topFinish_end (topMid_gc topK_stable topK_stableGc (Or.inr ⟨v, s, rfl, hc₁⟩) hw₁)
      refine ⟨1 + 1, m₂, by omega, h1.trans h2, ?_⟩
      rcases hend2 with hs | hr
      · exact Or.inl hs
      · exact Or.inr (Or.inr hr)
  | [], .ok tfs :: rest, hc₀, _ =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topNextK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inr ⟨φ', hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩)
  | [], .error er :: rest, hc₀, hkw =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topErrorK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
    · exact Or.inl hs
    · refine Or.inr (Or.inr ⟨φ', hc', hw', fun f hf => ?_, fun v s hv => (by cases hv)⟩)
      cases hf
      exact hkw er List.mem_cons_self

/-- The rule of every configuration that is no final value and no fault, from a machine that
represents it: one or more steps of `runStep` to a machine out of space, at the output limit, or
that represents the configuration and the world after the rule. -/
theorem rule_end (hnum : NumSim) {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (h : RunRep src φ m c w) (hrun : Running c) :
    RunEnd src m (stepIO c w) := by
  match c, h, hrun with
  | .eval .., h, _ => exact eval_end hnum h trivial
  | .apply .., h, _ => exact eval_end hnum h trivial
  | .ret v [] s, h, _ => exact nil_end h
  | .ret v (.top pending rest :: k) s, h, _ => exact top_end h
  | .ret v (.fn .. :: k) s, h, _ | .ret v (.arg .. :: k) s, h, _
  | .ret v (.branch .. :: k) s, h, _ | .ret v (.seq .. :: k) s, h, _
  | .ret v (.assign .. :: k) s, h, _ | .ret v (.define .. :: k) s, h, _
  | .ret v (.map .. :: k) s, h, _ | .ret v (.forEach .. :: k) s, h, _ =>
    exact eval_end hnum h trivial

end Demos.Scheme.Refinement
