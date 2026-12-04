module

public import Demos.Scheme.Refinement.LemmaBBase

@[expose] public section

/-! Lemma B along a run (part G8): `lemmaB_of` proves `LemmaB 268 81` from `PrepFixed`, the slots
in use at the end of the preparation fixed.

The run reads the program and prepares it through steps from modes other than the evaluator's, so
`runStep` collects before none of them.  The step after the preparation pushes the frame `E_TOP`
and starts the evaluation at a machine that represents the reference's initial configuration
(`start_step`), with the program's slots `P` the slots in use then (`start_prog`), at most
`readCost src + prepCost ds + 1 ≤ 268 |src| + 17` of them.  From a machine that represents the
reference's configuration after `j` rules with the invariant `ProgOk` (`Bnd`), the steps of the
next rule reach a machine with a decided outcome or one that represents the configuration after
`j + 1` rules with the invariant (`Seg`).  The rules of the evaluator keep the invariant by the facts
of the successful end of `StepEndIO` (`stepSpec`).  Every machine strictly inside the steps of a
rule is in a mode other than the evaluator's, but the machine between the two steps of a top-level
definition and of the end of the program, a machine of `TopMid`.  So a machine of the run at which
`runStep` collects represents the configuration after some `j` rules, where `liveBound` bounds the
slots that the collection keeps, or meets `TopMid` of it, where `liveBoundMid` bounds them
(`good_from`).

The steps of the top level are single steps of the machine whose frames this module reads off the
steps themselves (`top_pending_prog`, `top_next_prog`, `def_prog`); they push `E_TOP` with field
`c` of the frame on top or field `b` of the next pair, and `E_GDEF` with field `a` of the node
`C_GDEF`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

namespace LemmaB

/-! ## From `TopK` to `TopR` -/

section Relax

variable {φ : LocMap} {h : Array Slot} {t : Nat} {T T' : TopRel}

mutual

theorem ValRep.relax (hT : ∀ w pending rest, T φ h t w pending rest → T' φ h t w pending rest)
    {w : UInt64} {v : Val} : ValRep φ h t T w v → ValRep φ h t T' w v
  | .bool b => .bool b
  | .int h1 h2 => .int h1 h2
  | .char hc => .char hc
  | .sym hs => .sym hs
  | .nil => .nil
  | .unspecified => .unspecified
  | .undefined => .undefined
  | .eof => .eof
  | .pair ho hk ha hd => .pair ho hk ha hd
  | .vec hs ht hl => .vec hs ht hl
  | .str hs ht hl => .str hs ht hl
  | .prim hp ht => .prim hp ht
  | .closure ho hk ht hc he => .closure ho hk ht hc he
  | .escape ho hk ht hkr => .escape ho hk ht (KontRep.relax hT hkr)

theorem ArgList.relax (hT : ∀ w pending rest, T φ h t w pending rest → T' φ h t w pending rest)
    {w : UInt64} {vs : List Val} : ArgList φ h t T w vs → ArgList φ h t T' w vs
  | .nil => .nil
  | .cons ho hk hn hv hr => .cons ho hk hn (ValRep.relax hT hv) (ArgList.relax hT hr)

theorem KontRep.relax (hT : ∀ w pending rest, T φ h t w pending rest → T' φ h t w pending rest)
    {w : UInt64} {k : List Frame} : KontRep φ h t T w k → KontRep φ h t T' w k
  | .nil => .nil
  | .fn hf hc hl he hk => .fn hf hc hl he (KontRep.relax hT hk)
  | .arg hf hl hc he hd hfv hv hk =>
    .arg hf hl hc he (ArgList.relax hT hd) hfv (ValRep.relax hT hv) (KontRep.relax hT hk)
  | .branch hf hc he hk => .branch hf hc he (KontRep.relax hT hk)
  | .seq hf hc he hk => .seq hf hc he (KontRep.relax hT hk)
  | .assignL hf hb hn hx he hk => .assignL hf hb hn hx he (KontRep.relax hT hk)
  | .assignG hf hs hx hk => .assignG hf hs hx (KontRep.relax hT hk)
  | .define hf hs hk => .define hf hs (KontRep.relax hT hk)
  | .map hf hv hl hd hk =>
    .map hf (ValRep.relax hT hv) (ArgList.relax hT hl) (ArgList.relax hT hd) (KontRep.relax hT hk)
  | .forEach hf hv hl hk =>
    .forEach hf (ValRep.relax hT hv) (ArgList.relax hT hl) (KontRep.relax hT hk)
  | .top hr => .top (hT _ _ _ hr)

end

end Relax

theorem topK_topR {φ : LocMap} {h : Array Slot} {t : Nat} :
    ∀ w pending rest, TopK φ h t w pending rest → TopR φ h t w pending rest :=
  fun _ _ _ hr => hr.1

theorem EvalOk.relax {φ : LocMap} {m : Machine} {s : State} (he : EvalOk φ TopK m s) :
    EvalOk φ TopR m s where
  inv := he.inv
  live := he.live
  map := he.map
  store l p hl := by
    obtain ⟨hlt, hpv⟩ := he.store l p hl
    refine ⟨hlt, ?_⟩
    cases p with
    | field i f => exact ValRep.relax topK_topR hpv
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

theorem ConfigRep.relax {φ : LocMap} {m : Machine} {c : Config} (hc : ConfigRep φ TopK m c) :
    ConfigRep φ TopR m c := by
  cases c with
  | eval e ρ k s =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    exact ⟨h1, h2, h3, KontRep.relax topK_topR h4, (EvalOk.relax h5)⟩
  | apply f args k s =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    exact ⟨h1, ValRep.relax topK_topR h2, ArgList.relax topK_topR h3, h4, h5,
      KontRep.relax topK_topR h6, (EvalOk.relax h7)⟩
  | ret v k s =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨h1, ValRep.relax topK_topR h2, KontRep.relax topK_topR h3, (EvalOk.relax h4)⟩
  | halt v s =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨h1, h2, ValRep.relax topK_topR h3, (EvalOk.relax h4)⟩
  | fault f => exact hc

theorem TopMid.relax {φ : LocMap} {m : Machine} {c : Config} (h : TopMid φ TopK m c) :
    TopMid φ TopR m c := by
  rcases h with ⟨x, e, k, s, hc, hd⟩ | ⟨v, s, hc, hr⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hd
    exact Or.inl ⟨x, e, k, s, hc, h1, h2, h3, KontRep.relax topK_topR h4, (EvalOk.relax h5)⟩
  · exact Or.inr ⟨v, s, hc, ConfigRep.relax hr⟩

/-! ## Machines without a decided outcome -/

theorem faultRep_status {m : Machine} {f : Demos.Scheme.Semantics.Fault} (h : FaultRep m f) :
    m.status ≠ 0 := by
  cases f with
  | error e =>
    rw [h.1]
    cases e <;> simp only [errEntry] <;> decide
  | restriction r =>
    rw [show m.status = S_RESTRICTION + restrEntry r from h]
    cases r <;> simp only [restrEntry] <;> decide
  | «syntax» e => exact h.1
  | read _ _ => exact h.elim

theorem ConfigRep.inv_of_live {φ : LocMap} {T : TopRel} {m : Machine} {c : Config}
    (hc : ConfigRep φ T m c) (hs : m.status = 0) : Inv m := by
  cases c with
  | eval _ _ _ s => exact hc.2.2.2.2.inv
  | apply _ _ _ s => exact hc.2.2.2.2.2.2.inv
  | ret _ _ s => exact hc.2.2.2.inv
  | halt _ s => exact hc.2.2.2.inv
  | fault f => exact absurd hs (faultRep_status hc)

/-! ## The slots after a collection -/

/-- The slots in use after a collection are the live slots. -/
theorem inUse_collect {m : Machine} {ys : List Nat} (hp : GcPre m ys) :
    inUse (collect m) = liveCount m ys := by
  have hC := collect_spec hp
  unfold inUse liveCount
  rw [GcRel.top_eq hC]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  by_cases h1 : 1 ≤ i
  · have e := hC.inUse i h1 hi
    simp only [h1, true_and, decide_eq_decide]
    exact e
  · have hl : ¬ Live m ys i := fun hl => h1 (hl.use hp).1
    simp [h1, hl]

/-! ## Positions in a run -/

theorem RunReach.split {src : LeanExe.Bytes} {a : Nat} {M m₁ : Machine}
    (h₁ : RunReach names src a M m₁) :
    ∀ {b : Nat} {m₂ : Machine}, RunReach names src b M m₂ → a ≤ b →
      RunReach names src (b - a) m₁ m₂ := by
  induction h₁ with
  | refl => intro b m₂ h₂ _; simpa using h₂
  | next hs hd _ ih =>
    intro b m₂ h₂ hab
    cases h₂ with
    | refl => omega
    | next _ _ h₂' =>
      have := ih h₂' (by omega)
      rwa [Nat.add_sub_add_right]

theorem RunReach.zero_eq {src : LeanExe.Bytes} {A B : Machine} (h : RunReach names src 0 A B) :
    B = A := by
  cases h; rfl

/-- A machine at a position before the end of steps from modes other than the evaluator's is in
such a mode. -/
theorem ReachOff.noGc_at {src : LeanExe.Bytes} {N : Nat} {A B : Machine}
    (h : ReachOff names src N A B) :
    ∀ {k : Nat} {mm : Machine}, RunReach names src k A mm → k < N → NoGc mm := by
  induction h with
  | refl => intro k mm _ hk; omega
  | next hs hd hn _ ih =>
    intro k mm hr hk
    cases hr with
    | refl => exact hn
    | next _ _ hr' =>
      rw [runStep_eq, gcStart_of_noGc hn] at hr'
      exact ih hr' (by omega)

/-- The modes of the evaluator. -/
def EvMode (m : Machine) : Prop := m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY

theorem not_noGc {m : Machine} (hm : EvMode m) (hn : NoGc m) : False := by
  obtain ⟨h1, h2, h3⟩ := hn
  rcases hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- A machine of the evaluator's modes that a run reaches lies at or after the end of steps from
other modes. -/
theorem after_off {src : LeanExe.Bytes} {N n : Nat} {A M' m : Machine}
    (h : ReachOff names src N A M') (hr : RunReach names src n A m) (hm : EvMode m) :
    N ≤ n ∧ RunReach names src (n - N) M' m := by
  by_cases hn : n < N
  · exact (not_noGc hm (ReachOff.noGc_at h hr hn)).elim
  · exact ⟨by omega, RunReach.split h.runReach hr (by omega)⟩

/-- No machine of the evaluator's modes without a decided outcome lies at or after a machine with
a decided outcome. -/
theorem not_after_stop {src : LeanExe.Bytes} {N n : Nat} {A M' m : Machine}
    (h : ReachOff names src N A M') (hst : M'.status ≠ 0) (hr : RunReach names src n A m)
    (hm : EvMode m) (hs : m.status = 0) : False := by
  obtain ⟨-, hr'⟩ := after_off h hr hm
  obtain ⟨-, rfl⟩ := hr'.stopped_eq fun h => hst h.1
  exact hst hs

/-! ## Collections before a step -/

/-- The machine from which `runStep` steps keeps the invariant, with the program's slots
restricted to the live ones after a collection. -/
theorem gcStart_prog {φ : LocMap} {T : TopRel} {m : Machine} {P : List Nat} {s : State}
    (hP : ProgOk m P) (he : EvalOk φ T m s) :
    ∃ P', ProgOk (gcStart m) P' ∧ P'.length ≤ P.length := by
  unfold gcStart
  split
  · obtain ⟨ys, hp, hys⟩ := gcPre_of_evalOk he
    exact ⟨liveP m ys P, hP.gc hp hys, liveP_length m ys P⟩
  · exact ⟨P, hP, le_rfl⟩

/-! ## The steps of the top level -/

/-- A push of one frame whose program fields hold words of the program. -/
theorem ProgOk.pushOne {m M : Machine} {P : List Nat} {kind a b c d : UInt64} (hP : ProgOk m P)
    (hl : ChunkLinks m.heap m.top.toNat) (hx : ExtT m M) (hone : ∀ i, NewIn m M i → i = Fresh m 0)
    (hk : kindByte kind = K_FRAME) (hslot : M.heap[Fresh m 0]! = ⟨kind, a, b, c, d⟩)
    (hw : ∀ f, ProgField kind f → ProgWord m P ((⟨kind, a, b, c, d⟩ : Slot).field f)) :
    ProgOk M P :=
  hP.push hx hl hone (by rw [hslot]; exact hk) (fun f hf => by rw [hslot] at hf ⊢; exact hw f hf)

/-- A push of the frame `E_TOP` above no frame whose field `c` holds a word of the program. -/
theorem prog_pushTop {φ : LocMap} {T : TopRel} {m : Machine} {s : State} {P : List Nat}
    (hP : ProgOk m P) (he : EvalOk φ T m s) (L l b c : UInt64) (hc : ProgWord m P c) :
    (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0).status ≠ 0 ∨
      ProgOk (pushFrameN { m with k := NONE, loc := L } E_TOP l b c 0) P := by
  have hx1 : Ext m { m with k := NONE, loc := L } :=
    (Ext.refl he.inv he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  rcases pushFrameN_cases hx1.inv hx1.live E_TOP l b c 0 (by decide) with
    ⟨-, hp⟩ | ⟨-, hx, hslot, -, -, -, hnew⟩
  · left; rw [hp]; exact (by decide : S_SPACE ≠ 0)
  · right
    refine (hP.congr (M := { m with k := NONE, loc := L }) rfl rfl).pushOne he.links hx hnew
      (kindByte_frame _ _ (by decide)) hslot fun f hf => ?_
    have hsub : subOf (mkKind K_FRAME E_TOP l) = E_TOP := subOf_mkKind (by decide) (by decide)
    rcases hf with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact hc
    · rw [hsub] at h; rcases h with h | h <;> exact absurd h (by decide)

/-- Field `c` of the frame `E_TOP` on top holds a word of the program. -/
theorem progWord_topC {m : Machine} {P : List Nat} {i : Nat} {n : UInt64} (hP : ProgOk m P)
    (hf : FrameAt m.heap m.top.toNat m.k i E_TOP n) : ProgWord m P (m.heap[i]!).c := by
  have hk : kindByte (m.heap[i]!).kind = K_FRAME := by
    rw [hf.2]; exact kindByte_frame _ _ (by decide)
  have hu : Used m.heap m.top.toNat i := hf.1.used (by rw [hk]; decide)
  have hpf : ProgField (m.heap[i]!).kind 2 :=
    Or.inl ⟨by rw [hf.2]; exact subOf_mkKind (by decide) (by decide), rfl⟩
  exact ⟨hP.frameAnch i hu hk 2 hpf, fun j hj => hP.prog.frames i hu hk 2 hpf j hj⟩

/-- The step to a pending form of the top level, an expression or a definition, pushes `E_TOP`
with field `c` of the frame on top. -/
theorem top_pending_prog (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {P : List Nat} {v : Val} {f : TopForm} {tfs : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top (f :: tfs) rest :: k) s)) (hP : ProgOk m P) :
    (step names src m).status ≠ 0 ∨ ProgOk (step names src m) P := by
  obtain ⟨rfl, hmode, -, he, -, i, n, hf, ha, ⟨N, hN, hch⟩, -⟩ := hc.topK_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  obtain ⟨j, hat, -, -⟩ := hch.cons_inv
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
  rcases prog_pushTop hP he (locOf m (m.heap[i]!).kind) (locOf m (m.heap[i]!).kind)
      (m.heap[j]!).b (m.heap[i]!).c (progWord_topC hP hf) with h | h
  · exact Or.inl h
  · exact Or.inr (h.congr rfl rfl)

/-- The step to the next entry of the prepared program, a datum's forms, pushes `E_TOP` with
field `b` of the entry's pair. -/
theorem top_next_prog (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {P : List Nat} {v : Val} {tfs : List TopForm} {rest : List (Except SyntaxError (List TopForm))}
    {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top [] (.ok tfs :: rest) :: k) s)) (hP : ProgOk m P) :
    (step names src m).status ≠ 0 ∨ ProgOk (step names src m) P := by
  obtain ⟨rfl, hmode, hv, he, -, i, n, hf, ha, ⟨N, hN, hch⟩, hpr⟩ := hc.topK_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hbn : (m.heap[i]!).b = NONE := hch.nil_inv
  obtain ⟨p, np, hop, hkp, hx, -⟩ := hpr.cons_inv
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
  have hkb : kindByte (m.heap[p]!).kind = K_PAIR := by
    rw [hkp]; exact kindByte_mkKind (by decide) (by decide)
  have hpu : Used m.heap m.top.toNat p := hop.used (by rw [hkb]; decide)
  have hpP : p ∈ (P : List Nat) := (progWord_topC hP hf).2 p ⟨hop.1, hpu.1, hpu.2.1, hpu.2.2⟩
  have hns : ¬ (kindByte (m.heap[p]!).kind = K_SYMBOL ∧ (1 : Fin 4) = 1) := fun h' =>
    absurd h'.1 (by rw [hkb]; decide)
  have hw : ProgWord m P (m.heap[p]!).b :=
    ⟨hP.anch p hpP 1 (traced_pair_b hkb) hns,
      fun x hx' => hP.prog.closed p hpP hpu 1 (traced_pair_b hkb) hns x hx'⟩
  rcases prog_pushTop hP he (locOf m (m.heap[i]!).kind) (countOf (m.heap[p]!).kind)
      (m.heap[p]!).a (m.heap[p]!).b hw with h | h
  · exact Or.inl h
  · exact Or.inr (h.congr rfl rfl)

/-- The step after the last entry returns the value to no frame and keeps the arena. -/
theorem top_end_prog (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {m : Machine}
    {P : List Nat} {v : Val} {k : List Frame} {s : State}
    (hc : ConfigRep φ TopK m (.ret v (.top [] [] :: k) s)) (hP : ProgOk m P) :
    ProgOk (step names src m) P := by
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
  exact hP.congr rfl rfl

/-- The second step of a top-level definition pushes `E_GDEF` with field `a` of the node
`C_GDEF`. -/
theorem def_prog (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {T : TopRel}
    {m : Machine} {P : List Nat} {x : Sym} {e : Expr} {k : List Frame} {s : State}
    (hd : DefRep φ T m x e k s) (hP : ProgOk m P) :
    (step names src m).status ≠ 0 ∨ ProgOk (step names src m) P := by
  obtain ⟨hmode, ⟨N, hN, htop⟩, -, -, he⟩ := hd
  obtain ⟨i, hat, -, -⟩ := htop.define_inv
  obtain ⟨hslot, hsub⟩ := evalStep_slot hat (by decide)
  have hstep : evalStep m =
      { pushFrameN m E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0 with
        x := (m.heap[i]!).b, loc := locOf m (m.heap[i]!).kind } := by
    unfold evalStep locOf; simp only [hslot, hsub]
    simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA, C_IF, C_LSET, C_GSET, C_GDEF]
  rw [step_EVAL names src hmode, hstep]
  rcases pushFrameN_cases he.inv he.live E_GDEF (locOf m (m.heap[i]!).kind) (m.heap[i]!).a 0 0
      (by decide) with ⟨-, hp⟩ | ⟨-, hx, hslot', -, -, -, hnew⟩
  · left; rw [hp]; exact (by decide : S_SPACE ≠ 0)
  · right
    obtain ⟨n, hkind⟩ := hat.2.2.2.2
    have hkc : kindByte (m.heap[i]!).kind = K_CODE := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hu : Used m.heap m.top.toNat i := ⟨hat.2.1, hN i hat.2.2.1, by rw [hkc]; decide⟩
    have hiP := hP.prog.code i hu hkc
    have htr := traced_gdef_a hkc hsub
    have hns : ¬ (kindByte (m.heap[i]!).kind = K_SYMBOL ∧ (0 : Fin 4) = 1) := fun h' =>
      absurd h'.2 (by decide)
    have hw : ProgWord m P (m.heap[i]!).a :=
      ⟨hP.anch i hiP 0 htr hns, fun x hx' => hP.prog.closed i hiP hu 0 htr hns x hx'⟩
    refine (hP.pushOne he.links hx hnew (kindByte_frame _ _ (by decide)) hslot'
      fun f hf => ?_).congr rfl rfl
    have hsub' : subOf (mkKind K_FRAME E_GDEF (locOf m (m.heap[i]!).kind)) = E_GDEF :=
      subOf_mkKind (by decide) (by decide)
    rcases hf with ⟨h, -⟩ | ⟨-, rfl⟩
    · rw [hsub'] at h; exact absurd h (by decide)
    · exact hw

/-- The return to no frame keeps the arena. -/
theorem nil_prog (names : Array UInt64) (src : LeanExe.Bytes) {φ : LocMap} {T : TopRel}
    {m : Machine} {P : List Nat} {v : Val} {s : State} (hc : ConfigRep φ T m (.ret v [] s))
    (hh : m.host = H_RUN) (hP : ProgOk m P) : ProgOk (step names src m) P := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  have hk : m.k = NONE := hkr.nil_inv
  have hstep : returnStep m = { m with x := m.val, aux := DONE, mode := PRINT } := by
    unfold returnStep; simp [hk, hh]
  rw [step_RETURN names src hmode, hstep]
  exact hP.congr rfl rfl

/-- The second step of a rule of the top level, with the collection that `runStep` may make
first, keeps the invariant. -/
theorem finish_prog (names : Array UInt64) {src : LeanExe.Bytes} {φ : LocMap} {M : Machine}
    {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {P : List Nat} {T : TopRel} {s0 : State}
    (h : TopFinish TopK src φ M c w) (hP : ProgOk M P) (he : EvalOk φ T M s0) :
    ∃ P', P'.length ≤ P.length ∧
      ((step names src (gcStart M)).status ≠ 0 ∨ ProgOk (step names src (gcStart M)) P') := by
  obtain ⟨φ₀, m', -, -, hmid, hw₀, -, -⟩ := h
  obtain ⟨P', hP', hl⟩ := gcStart_prog hP he
  refine ⟨P', hl, ?_⟩
  rcases hmid with ⟨x, e, k, s, -, hd⟩ | ⟨v, s, -, hc⟩
  · exact def_prog names src hd hP'
  · exact Or.inr (nil_prog names src hc hw₀.1 hP')

/-! ## The start of the evaluation -/

theorem anchored_none {h : Array Slot} {t : Nat} : Anchored h t NONE :=
  fun _ h1 hj e => absurd e.symm (ref_ne_none h1 hj)

theorem anchored_zero {h : Array Slot} {t : Nat} : Anchored h t 0 :=
  fun _ _ hj e => absurd e.symm (ref_ne_zero hj)

theorem PrepX.anchored {h : Array Slot} {t : Nat} {w : UInt64} {ds : List Datum} {F : List Nat}
    (hp : PrepX h t w ds F) : Anchored h t w := by
  cases hp with
  | nil => intro j _ hj e; exact absurd e (ne_ref_of_tag (by decide) hj)
  | cons ho hk _ _ _ =>
    intro j _ hj e
    obtain rfl := (ref_inj ho.lt hj).mp (ho.1.symm.trans e)
    exact ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)

/-- The step that starts the evaluation pushes the frame `E_TOP` of the prepared program; with
`SlotsFixed` at the end of the preparation, the slots in use after it meet the invariant, and they
are at most one more than before it. -/
theorem start_prog (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine} {ds : List Datum}
    {F : List Nat} (hok : PrepOk m ds F) (hS : SlotsFixed m) (hmode : m.mode = PREP)
    (hforms : m.forms = NILV) (hk : m.k = NONE) :
    (step names src m).status ≠ 0 ∨
      (ProgOk (step names src m) (usedSlots (step names src m)) ∧
        (usedSlots (step names src m)).length ≤ (usedSlots m).length + 1) := by
  have hstep : step names src m = returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC := by
    rw [step_PREP names src hmode]
    simp only [prepNext, hforms, isPair_nil, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep]
  rcases pushFrameN_cases hok.inv hok.live E_TOP 0 NONE m.args 0 (by decide) with
    ⟨-, hp⟩ | ⟨-, hx, hslot, -, -, -, hnew⟩
  · left; rw [hp]; exact (by decide : S_SPACE ≠ 0)
  · right
    have hx' := hx.congr (m'' := returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC) rfl rfl
      rfl rfl rfl rfl rfl rfl
    have hone : ∀ i, NewIn m (returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC) i →
        i = Fresh m 0 := fun i hi => hnew i hi
    have hslot' : (returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC).heap[Fresh m 0]! =
        ⟨mkKind K_FRAME E_TOP 0, m.k, NONE, m.args, 0⟩ := hslot
    have hfr : kindByte ((returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC).heap[Fresh m 0]!).kind
        = K_FRAME := by
      rw [hslot']; exact kindByte_frame _ _ (by decide)
    have hS' := slotsFixed_push hS hx' hone hfr fun f => by
      rw [hslot']
      match f with
      | 0 => show Anchored _ _ m.k; rw [hk]; exact anchored_none
      | 1 => exact anchored_none
      | 2 => exact PrepX.anchored hok.prep
      | 3 => exact anchored_zero
    refine ⟨ProgOk.ofFixed hS' (VecPadAll.ext (vecPadAll_of hok.pad) hx' hok.links ?_)
      (ChunkEndAll.ext (chunkEndAll_of hok.ends) hx' hok.links ?_), usedSlots_push hone⟩
    · intro i hi; rw [hone i hi, hfr]; decide
    · intro i hi; rw [hone i hi, hfr]; exact ⟨by decide, by decide⟩

/-- The slots in use at the end of the preparation number at most the costs of the reading and
the preparation. -/
theorem prep_used_le {src : LeanExe.Bytes} {m1 m2 : Machine} {ds : List Datum}
    (hok : ReadOk src m1 ds) (h1 : Inv m1) (h2 : Inv m2) (hcap : m2.cap = m1.cap)
    (hroom : room m1 ≤ room m2 + prepCost ds) :
    (usedSlots m2).length ≤ readCost src + prepCost ds := by
  have hu := used_free_le h2
  have hn1 := h1.nfree_zero hok.free
  have ht1 := hok.used
  have ht1' := h1.top_le
  have ht2' := h2.top_le
  unfold room at hroom
  rw [hcap] at hroom ht2'
  omega

/-! ## The reference's run and the conclusion at a collection -/

/-- The reference's configuration and world after `j` rules of the run of `src`. -/
def refCW (src : LeanExe.Bytes) (j : Nat) : Config × Demos.Scheme.Semantics.Ports.World :=
  Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum j
    (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
     Demos.Scheme.Semantics.Ports.World.start [])

theorem refCW_succ {src : LeanExe.Bytes} {j : Nat} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (hj : refCW src j = (c, w)) (hrun : Running c) :
    refCW src (j + 1) = stepIO c w :=
  runIO_next Demos.Scheme.Semantics.Numeric.fixnum hj hrun

theorem running_of_evalRule {c : Config} (hr : EvalRule c) : Running c := by
  cases c with
  | halt => exact hr.elim
  | fault => exact hr.elim
  | _ => trivial

/-- A boundary of the rules: the machine represents the reference's configuration and world after
`j` rules, with the program's slots `P`, at most `B` of them. -/
def Bnd (src : LeanExe.Bytes) (B j : Nat) (M : Machine) : Prop :=
  ∃ φ P, RunRep src φ M (refCW src j).1 (refCW src j).2 ∧ ProgOk M P ∧ P.length ≤ B

/-- The conclusion of lemma B at `m`, with the bound `8 * space c + B + 64`. -/
def Good (src : LeanExe.Bytes) (B : Nat) (m : Machine) : Prop :=
  ∃ k φ, (ConfigRep φ TopR m (refConfig (srcBytes src) k) ∨
      TopMid φ TopR m (refConfig (srcBytes src) k)) ∧
    inUse (collect m) ≤ 8 * space (refConfig (srcBytes src) k) + B + 64

/-- At a boundary, `liveBound` bounds the slots that a collection keeps. -/
theorem good_bnd (hL : LiveBound) {src : LeanExe.Bytes} {B j : Nat} {M : Machine}
    (hb : Bnd src B j M) (hm : EvMode M) (hs : M.status = 0) : Good src B M := by
  obtain ⟨φ, P, ⟨hc, -, -, -⟩, hP, hlen⟩ := hb
  have e : refConfig (srcBytes src) j = (refCW src j).1 := rfl
  have hcR := ConfigRep.relax hc
  obtain ⟨s, he⟩ := GcRel.evalOk_of hc hm hs
  obtain ⟨ys, hp, hys⟩ := gcPre_of_evalOk he
  have h1 := hL φ M _ P ys hcR hm hs hP.prog hP.pad hP.ends hp hys
  refine ⟨j, φ, Or.inl (by rw [e]; exact hcR), ?_⟩
  rw [inUse_collect hp, e]
  omega

/-- Between the two steps of a rule of the top level, `liveBoundMid` bounds the slots that a
collection keeps. -/
theorem good_mid (hLM : LiveBoundMid) {src : LeanExe.Bytes} {B k : Nat} {φ : LocMap}
    {T : TopRel} {m : Machine} {P : List Nat} {s0 : State}
    (hmid : TopMid φ TopR m (refConfig (srcBytes src) k)) (hs : m.status = 0) (hP : ProgOk m P)
    (hlen : P.length ≤ B) (he : EvalOk φ T m s0) : Good src B m := by
  obtain ⟨ys, hp, hys⟩ := gcPre_of_evalOk he
  have h1 := hLM φ m _ P ys hmid hs hP.prog hP.pad hP.ends hp hys
  refine ⟨k, φ, Or.inr hmid, ?_⟩
  rw [inUse_collect hp]
  omega

/-! ## The steps of one rule -/

/-- The steps of the rule from the boundary `M` after `j` rules: `n₁` steps reach a machine with
a decided outcome or the boundary after `j + 1` rules, and every machine strictly between at which
`runStep` collects meets the conclusion. -/
def Seg (src : LeanExe.Bytes) (B j : Nat) (M : Machine) : Prop :=
  ∃ n₁ m₁, 0 < n₁ ∧ RunReach names src n₁ M m₁ ∧
    (∀ a mm, 0 < a → a < n₁ → RunReach names src a M mm → mm.status = 0 → EvMode mm →
      collectDue mm = true → Good src B mm) ∧
    (m₁.status ≠ 0 ∨ Bnd src B (j + 1) m₁)

theorem seg_one {src : LeanExe.Bytes} {B j : Nat} {M m₁ : Machine}
    (hr : RunReach names src 1 M m₁) (hend : m₁.status ≠ 0 ∨ Bnd src B (j + 1) m₁) :
    Seg src B j M :=
  ⟨1, m₁, Nat.one_pos, hr, fun _ _ h0 h1 => absurd h1 (by omega), hend⟩

theorem bnd_next {src : LeanExe.Bytes} {B j : Nat} {M : Machine} {φ : LocMap} {P : List Nat}
    {c c' : Config} {w w' : Demos.Scheme.Semantics.Ports.World} (hj : refCW src j = (c, w))
    (hrun : Running c) (hstep : stepIO c w = (c', w')) (hrep : RunRep src φ M c' w')
    (hP : ProgOk M P) (hlen : P.length ≤ B) : Bnd src B (j + 1) M := by
  refine ⟨φ, P, ?_, hP, hlen⟩
  rw [refCW_succ hj hrun, hstep]
  exact hrep

/-- A rule of the evaluator, by `stepSpec` with the facts of its successful end. -/
theorem seg_eval (hnum : NumSim) {src : LeanExe.Bytes} {B j : Nat}
    {M : Machine} {φ : LocMap} {P : List Nat} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (hj : refCW src j = (c, w))
    (hrep : RunRep src φ M c w) (hP : ProgOk M P) (hlen : P.length ≤ B) (hr : EvalRule c) :
    Seg src B j M := by
  obtain ⟨hc, hw, -, -⟩ := hrep
  obtain ⟨hs, hb, hinv⟩ := GcRel.evalRule_state hc hr
  obtain ⟨s0, he⟩ := GcRel.evalOk_of hc hb hs
  obtain ⟨P₀, hP₀, hl₀⟩ := gcStart_prog hP he
  obtain ⟨φ₀, -, -, hc₀, hw₀⟩ := gcStart_cases
    (P := fun φ m => ConfigRep φ TopK m c ∧ WorldRep src m w) ⟨hc, hw⟩ fun hb' => by
      obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep topK_stableGc hc hb' hs
      exact ⟨ys, hp, hC, hc', collect_worldRep hinv hp hw⟩
  obtain ⟨hs₀, hb₀, -⟩ := GcRel.evalRule_state hc₀ hr
  obtain ⟨s1, he₀⟩ := GcRel.evalOk_of hc₀ hb₀ hs₀
  obtain ⟨n₁, m₁, ⟨hn, -, -, hoff⟩, hend⟩ := stepSpec familyCost hnum TopK src φ₀ (gcStart M) c w
    topK_stable topK_bottom hc₀ hw₀ hr (familySim c)
  have hd : M.mode ≠ DONE := by rcases hb with h | h | h <;> rw [h] <;> decide
  obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by omega⟩
  have hr₁ : RunReach names src (k + 1) M m₁ :=
    .next hs hd (by rw [runStep_eq]; exact hoff.runReach)
  refine ⟨k + 1, m₁, by omega, hr₁, ?_, ?_⟩
  · intro a mm ha0 hak hra _ hm _
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    cases hra with
    | next _ _ hra' =>
      rw [runStep_eq] at hra'
      exact (not_noGc hm (ReachOff.noGc_at hoff hra' (by omega))).elim
  · obtain ⟨-, hend⟩ := hend
    rcases hend with ⟨hs', -⟩ | ⟨hs', -⟩ | ⟨φ', -, hk, hc', hw', -, hnew, hfr, hsa, hvp, htop⟩
    · left; rw [hs']; decide
    · left; rw [hs']; decide
    · by_cases hz : m₁.status = 0
      · right
        have hP₁ := hP₀.rule hk (ConfigRep.inv_of_live hc' hz).top_le61 he₀.links hnew hfr hsa hvp
          htop
        have hnext := stepIO_next c w hr
        refine bnd_next (c' := (stepIO c w).1) (w' := (stepIO c w).2) hj (running_of_evalRule hr)
          rfl ⟨hc', hw', fun f hf => ?_, fun v s hv => ?_⟩ hP₁ (hl₀.trans hlen)
        · rw [hf] at hnext
          cases f with
          | «syntax» e => exact absurd hnext id
          | _ => trivial
        · rw [hv] at hnext; exact absurd hnext id
      · exact Or.inl hz

/-- The return to no frame: one step to the final value. -/
theorem seg_nil {src : LeanExe.Bytes} {B j : Nat} {M : Machine} {φ : LocMap} {P : List Nat}
    {v : Val} {s : State} {w : Demos.Scheme.Semantics.Ports.World}
    (hj : refCW src j = (.ret v [] s, w)) (hrep : RunRep src φ M (.ret v [] s) w)
    (hP : ProgOk M P) (hlen : P.length ≤ B) : Seg src B j M := by
  obtain ⟨hc, hw, -, -⟩ := hrep
  have he := hc.2.2.2
  have hfin := topMid_gc topK_stable topK_stableGc (Or.inr ⟨v, s, rfl, hc⟩) hw
  obtain ⟨m₁, h1, hend⟩ := topFinish_end hfin
  obtain ⟨P₁, hl₁, hP₁⟩ := finish_prog names hfin hP he
  have e1 : m₁ = step names src (gcStart M) := by rw [h1.one_inv, runStep_eq]
  refine seg_one h1 ?_
  rcases hend with hs | ⟨φ', hr'⟩
  · left; rw [hs]; decide
  · rcases hP₁ with hs | hP₁
    · left; rw [e1]; exact hs
    · right; exact bnd_next hj trivial rfl hr' (by rw [e1]; exact hP₁) (hl₁.trans hlen)

/-- A rule of two steps of the top level: the first reaches `M₁`, a machine of `TopMid` of the
next configuration `c'`. -/
theorem seg_two (hLM : LiveBoundMid) {src : LeanExe.Bytes} {B j : Nat} {M M₁ : Machine}
    {φ₁ : LocMap} {P₀ : List Nat} {c c' : Config} {w : Demos.Scheme.Semantics.Ports.World}
    (hj : refCW src j = (c, w)) (hrun : Running c) (hstep : stepIO c w = (c', w))
    (h1 : RunReach names src 1 M M₁) (hmid : TopMid φ₁ TopK M₁ c') (hw₁ : WorldRep src M₁ w)
    (hP₁ : M₁.status ≠ 0 ∨ ProgOk M₁ P₀) (hlen : P₀.length ≤ B) : Seg src B j M := by
  have he₁ : ∃ s1, EvalOk φ₁ TopK M₁ s1 := by
    rcases hmid with ⟨_, _, _, s1, -, hd⟩ | ⟨_, s1, -, hc⟩
    · exact ⟨s1, hd.2.2.2.2⟩
    · exact ⟨s1, hc.2.2.2⟩
  obtain ⟨s1, he₁⟩ := he₁
  have hP₁' : ProgOk M₁ P₀ := hP₁.resolve_left fun h => h he₁.live
  have hfin := topMid_gc topK_stable topK_stableGc hmid hw₁
  obtain ⟨m₂, h2, hend⟩ := topFinish_end hfin
  obtain ⟨P₂, hl₂, hP₂⟩ := finish_prog names hfin hP₁' he₁
  have e2 : m₂ = step names src (gcStart M₁) := by rw [h2.one_inv, runStep_eq]
  have hk' : refConfig (srcBytes src) (j + 1) = c' := by
    show (refCW src (j + 1)).1 = c'
    rw [refCW_succ hj hrun, hstep]
  refine ⟨2, m₂, by omega, h1.trans h2, ?_, ?_⟩
  · intro a mm ha0 ha2 hra hs _ _
    obtain rfl : a = 1 := by omega
    have h0 := RunReach.split h1 hra le_rfl
    rw [Nat.sub_self] at h0
    obtain rfl := RunReach.zero_eq h0
    exact good_mid hLM (k := j + 1) (by rw [hk']; exact TopMid.relax hmid) hs hP₁' hlen he₁
  · rcases hend with hs | ⟨φ', hr'⟩
    · left; rw [hs]; decide
    · rcases hP₂ with hs | hP₂
      · left; rw [e2]; exact hs
      · right; exact bnd_next hj hrun hstep hr' (by rw [e2]; exact hP₂) (hl₂.trans hlen)

/-- A rule of the frame of the top level: one step, or two for a definition and for the end of
the program. -/
theorem seg_top (hLM : LiveBoundMid) {src : LeanExe.Bytes} {B j : Nat} {M : Machine}
    {φ : LocMap} {P : List Nat} {v : Val} {pending : List TopForm}
    {rest : List (Except SyntaxError (List TopForm))} {k : List Frame} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World}
    (hj : refCW src j = (.ret v (.top pending rest :: k) s, w))
    (hrep : RunRep src φ M (.ret v (.top pending rest :: k) s) w) (hP : ProgOk M P)
    (hlen : P.length ≤ B) : Seg src B j M := by
  obtain ⟨hc, hw, -, -⟩ := hrep
  have he := hc.2.2.2
  obtain ⟨P₀, hP₀, hl₀⟩ := gcStart_prog hP he
  have hlen₀ : P₀.length ≤ B := hl₀.trans hlen
  obtain ⟨φ₀, -, -, hc₀, hw₀⟩ := gcStart_cases
    (P := fun φ m => ConfigRep φ TopK m (.ret v (.top pending rest :: k) s) ∧ WorldRep src m w)
    ⟨hc, hw⟩ fun hb => by
      obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep topK_stableGc hc hb he.live
      exact ⟨ys, hp, hC, hc', collect_worldRep he.inv hp hw⟩
  have h1 : RunReach names src 1 M (step names src (gcStart M)) :=
    runReach_one he.live (by rw [hc.1]; decide)
  have hrun : Running (.ret v (.top pending rest :: k) s) := trivial
  match pending, rest, hc₀, hj, hrun with
  | .expr e :: tfs, rest, hc₀, hj, hrun =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topExprK names src hc₀).1.world hw₀
    refine seg_one h1 ?_
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
    · left; rw [hs]; decide
    · rcases top_pending_prog names src hc₀ hP₀ with hs | hP'
      · exact Or.inl hs
      · exact Or.inr (bnd_next hj hrun rfl
          ⟨hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩ hP' hlen₀)
  | .define x e :: tfs, rest, hc₀, hj, hrun =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topDefineK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, -⟩ | ⟨⟨hd, hw₁⟩, -, -⟩
    · exact seg_one h1 (Or.inl (by rw [hs]; decide))
    · exact seg_two hLM hj hrun rfl h1 (Or.inl ⟨x, e, _, s, rfl, hd⟩) hw₁
        (top_pending_prog names src hc₀ hP₀) hlen₀
  | [], [], hc₀, hj, hrun =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topEndK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc₁, hw₁⟩, -, -⟩
    · exact seg_one h1 (Or.inl (by rw [hs]; decide))
    · exact seg_two hLM hj hrun rfl h1 (Or.inr ⟨v, s, rfl, hc₁⟩) hw₁
        (Or.inr (top_end_prog names src hc₀ hP₀)) hlen₀
  | [], .ok tfs :: rest, hc₀, hj, hrun =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topNextK names src hc₀).1.world hw₀
    refine seg_one h1 ?_
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', hw'⟩, -, -⟩
    · left; rw [hs]; decide
    · rcases top_next_prog names src hc₀ hP₀ with hs | hP'
      · exact Or.inl hs
      · exact Or.inr (bnd_next hj hrun rfl
          ⟨hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩ hP' hlen₀)
  | [], .error er :: rest, hc₀, hj, hrun =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topErrorK names src hc₀).1.world hw₀
    refine seg_one h1 (Or.inl ?_)
    rcases hend with ⟨hs, -⟩ | ⟨⟨hc', -⟩, -, -⟩
    · rw [hs]; decide
    · exact faultRep_status (show FaultRep _ (.syntax er) from hc')

/-- The rule of every configuration that is no final value and no fault. -/
theorem seg (hLM : LiveBoundMid) (hnum : NumSim) {src : LeanExe.Bytes}
    {B j : Nat} {M : Machine} {φ : LocMap} {P : List Nat} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} (hj : refCW src j = (c, w))
    (hrep : RunRep src φ M c w) (hP : ProgOk M P) (hlen : P.length ≤ B) (hrun : Running c) :
    Seg src B j M :=
  match c, hj, hrep, hrun with
  | .eval .., hj, hrep, _ => seg_eval hnum hj hrep hP hlen trivial
  | .apply .., hj, hrep, _ => seg_eval hnum hj hrep hP hlen trivial
  | .ret _ [] _, hj, hrep, _ => seg_nil hj hrep hP hlen
  | .ret _ (.top _ _ :: _) _, hj, hrep, _ => seg_top hLM hj hrep hP hlen
  | .ret _ (.fn .. :: _) _, hj, hrep, _ | .ret _ (.arg .. :: _) _, hj, hrep, _
  | .ret _ (.branch .. :: _) _, hj, hrep, _ | .ret _ (.seq .. :: _) _, hj, hrep, _
  | .ret _ (.assign .. :: _) _, hj, hrep, _ | .ret _ (.define .. :: _) _, hj, hrep, _
  | .ret _ (.map .. :: _) _, hj, hrep, _ | .ret _ (.forEach .. :: _) _, hj, hrep, _ =>
    seg_eval hnum hj hrep hP hlen trivial

/-! ## The run from a boundary -/

/-- Every machine that the run reaches from a boundary and at which `runStep` collects meets the
conclusion of lemma B. -/
theorem good_from (hL : LiveBound) (hLM : LiveBoundMid) (hnum : NumSim)
    {src : LeanExe.Bytes} {B : Nat} :
    ∀ n j M m, Bnd src B j M → RunReach names src n M m → m.status = 0 → EvMode m →
      collectDue m = true → Good src B m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j M m hb hr hs hm hdue
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl := RunReach.zero_eq hr
    exact good_bnd hL hb hm hs
  obtain ⟨φ, P, hrep, hP, hlen⟩ := hb
  have hMs : M.status = 0 := by
    cases hr with
    | refl => omega
    | next h _ _ => exact h
  rcases hcw : refCW src j with ⟨c, w⟩
  rw [hcw] at hrep
  dsimp only at hrep
  by_cases hrun : Running c
  · obtain ⟨n₁, m₁, hn₁, hr₁, hmid, hend⟩ := seg hLM hnum hcw hrep hP hlen hrun
    by_cases hlt : n < n₁
    · exact hmid n m hn hlt hr hs hm hdue
    · have hr' := RunReach.split hr₁ hr (by omega)
      rcases hend with hst | hb'
      · obtain ⟨-, rfl⟩ := hr'.stopped_eq fun h => hst h.1
        exact absurd hs hst
      · exact ih (n - n₁) (by omega) (j + 1) m₁ m hb' hr' hs hm hdue
  · obtain ⟨hc, hw, -, hk⟩ := hrep
    cases c with
    | fault f => exact absurd hMs (faultRep_status (show FaultRep M f from hc))
    | halt v s =>
      obtain ⟨n', M', hoff, hend⟩ :=
        render_halt (size := M.outCap) topK_stable hc hw (hk v s rfl) le_rfl
      have hst : Stopped M' := by
        rcases hend with ⟨-, hd, -⟩ | ⟨hs', -⟩ | ⟨hs', -⟩
        · exact fun h => h.2 hd
        · exact fun h => by rw [h.1] at hs'; exact absurd hs' (by decide)
        · exact fun h => by rw [h.1] at hs'; exact absurd hs' (by decide)
      obtain ⟨-, hr'⟩ := after_off hoff hr hm
      obtain ⟨-, rfl⟩ := hr'.stopped_eq hst
      exact (hst ⟨hs, by rcases hm with h | h | h <;> rw [h] <;> decide⟩).elim
    | eval => exact absurd trivial hrun
    | apply => exact absurd trivial hrun
    | ret => exact absurd trivial hrun

/-! ## Lemma B -/

/-- The end of the reading: a decided outcome, or the program's data. -/
theorem readEnd_cases {src : LeanExe.Bytes} {A m1 : Machine}
    {r : Except Demos.Scheme.Semantics.ReadFault (List Datum)} (h : ReadEnd src A m1 r) :
    m1.status ≠ 0 ∨ ∃ ds, r = .ok ds ∧ ReadOk src m1 ds := by
  rcases h.out with ⟨hs, -⟩ | ⟨e, pos, -, hs, -⟩ | ⟨rr, -, hs⟩ | hok
  · left; rw [hs]; decide
  · left; rw [hs]; cases e <;> simp only [readEntry] <;> decide
  · left; rw [hs]; cases rr <;> simp only [restrEntry] <;> decide
  · exact Or.inr hok

/-- Lemma B at the constants 268 and 81, given that the slots in use at the end of the
preparation are fixed (`PrepFixed`).  The program's slots are at most
`readCost src + prepCost ds + 1 ≤ 268 |src| + 17`, and `liveBound` and `liveBoundMid` bound the
slots that a collection keeps by `8 * space c` and those and 64 more. -/
theorem lemmaB_of (hF : PrepFixed) : LemmaB 268 81 := by
  intro hnum src cap outCap n m hsrc hreach hs hmode hdue
  have hm : EvMode m := hmode
  suffices h : Good src (268 * src.data.size + 17) m by
    obtain ⟨k, φ, hrep, hb⟩ := h
    exact ⟨k, φ, hrep, by omega⟩
  obtain ⟨n1, m1, hr1, hend1⟩ := readSpec src cap outCap 2 (by omega)
  rcases readEnd_cases hend1 with hst | ⟨ds, hrd, hok⟩
  · exact (not_after_stop hr1 hst hreach hm hs).elim
  have hrd' : Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
      (srcBytes src) = .ok ds := hrd
  have hinv1 := hend1.inv
  have hregs1 := hend1.regs
  have hrm : m1.runMode = 2 := by
    rw [congrArg Machine.runMode hregs1]; exact (initMachine_host cap outCap 2).2
  have hl : (srcBytes src).length = src.data.size := by
    unfold srcBytes; rw [Array.length_toList]; rfl
  obtain ⟨n2, m2, hr2, hregs2, hend2⟩ := prepSpec names src m1 ds hrm hinv1 hok fun d hd => by
    have := readProgram_size _ _ ds hrd' d hd
    omega
  have hr12 := hr1.trans hr2
  rcases hend2 with ⟨hs2, -⟩ | ⟨hmode2, hforms, hk2, hroom, F, hpok⟩
  · exact (not_after_stop hr12 (by rw [hs2]; decide) hreach hm hs).elim
  obtain ⟨φ, hpr, hev⟩ := startSpec m2 ds F hpok (readProgram_ascii _ _ ds hrd')
  have i := RenderPf.init_facts cap outCap 2
  have hw2 : WorldRep src m2 (Demos.Scheme.Semantics.Ports.World.start []) := by
    have e1 := congrArg Machine.host hregs2
    have e2 := congrArg Machine.flags hregs2
    have e3 := congrArg Machine.pos hregs2
    have e4 := congrArg Machine.outMark hregs2
    have e5 := congrArg Machine.outLen hregs2
    have e6 := congrArg Machine.out hregs2
    have f1 := congrArg Machine.host hregs1
    have f2 := congrArg Machine.flags hregs1
    have f4 := congrArg Machine.outMark hregs1
    have f5 := congrArg Machine.outLen hregs1
    have f6 := congrArg Machine.out hregs1
    simp only at e1 e2 e3 e4 e5 e6 f1 f2 f4 f5 f6
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rw [e1, f1]; exact (initMachine_host cap outCap 2).1
    · rw [e2, f2]; exact i.2.2.2
    · rw [e3]; exact hok.pos
    · rw [e4, e5, f4, f5, i.1, i.2.1]
    · rw [e5, f5, i.2.1]; rfl
    · rw [e6, f6]; exact initMachine_out cap outCap 2
  have hev' : EvalOk φ TopK m2
      (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2 :=
    hev.anyTop (noEsc_prepare ds noEsc_initState)
  obtain ⟨-, hend3, -⟩ := start_step src hpok hmode2 hforms hk2 hpr hev' hw2
  have hoff3 : ReachOff names src (n1 + n2 + 1) (initMachine H_RUN cap outCap 2)
      (step names src m2) :=
    hr12.trans (ReachOff.one hpok.live (by rw [hmode2]; decide) (by rw [NoGc, hmode2]; decide))
  rcases hend3 with hs3 | hrep
  · exact (not_after_stop hoff3 (by rw [hs3]; decide) hreach hm hs).elim
  have hst3 : (step names src m2).status = 0 := hrep.1.2.2.2.live
  rcases start_prog names src hpok (hF m2 ds F hpok) hmode2 hforms hk2 with hs' | ⟨hP3, hl3⟩
  · exact absurd hst3 hs'
  have hcap : m2.cap = m1.cap := by
    have e := congrArg Machine.cap hregs2
    simp only at e
    exact e
  have hu2 := prep_used_le hok hinv1 hpok.inv hcap hroom
  have hcost := readCost_prepCost_le src ds hrd'
  have hstart0 :
      Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src) =
      .ret .unspecified
        [.top [] (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1]
        (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2 := by
    unfold Demos.Scheme.Semantics.start; rw [hrd']
  have hb3 : Bnd src (268 * src.data.size + 17) 0 (step names src m2) := by
    refine ⟨φ, usedSlots (step names src m2), ?_, hP3, by omega⟩
    show RunRep src φ (step names src m2)
      (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
        Demos.Scheme.Semantics.Ports.World.start []).1
      (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
        Demos.Scheme.Semantics.Ports.World.start []).2
    rw [hstart0]
    exact hrep
  obtain ⟨-, hr'⟩ := after_off hoff3 hreach hm
  exact good_from liveBound liveBoundMid hnum _ 0 _ m hb3 hr' hs hm hdue

end LemmaB

end Demos.Scheme.Refinement
