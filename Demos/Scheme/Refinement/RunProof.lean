module

public import Demos.Scheme.Refinement.RunTop
public import Demos.Scheme.Refinement.RunSpec
public import Demos.Scheme.Refinement.PrepSpec
public import Demos.Scheme.Refinement.ReadAll

@[expose] public section

/-! The composition of part R7: `RunSound` from the statements of the preparation and of the start
of the evaluation (`runSound_of`).

The bytes of `run` in mode 2 are `finish` of the machine `M` at which the loop of `runStep` from
the initial machine stops or runs out of fuel (`runStepFrom_reach`).  A machine that has not
stopped gives the byte 6, out of space 5, and the output limit `[7]` (`render_resource`), so `M`
has stopped with neither of the two statuses.  The run is deterministic: a machine that the run
reaches lies on the way to `M` (`RunReach.det`), and a stopped machine on the way is `M`
(`RunReach.stopped_eq`).

The run reads the program (`readSpec`): a read error or a restriction gives the bytes of the
reference's initial configuration (`render_read`).  Otherwise it prepares the data (`PrepSpec`) and takes the step
of `PREP` after the last pair (`start_step`), whose machine represents the reference's initial
configuration under the map of `StartSpec`.  From there, each rule's steps (`rule_end`) lead to a
machine that represents the next configuration and world of `Console.runIO`, until a final value,
whose printer gives `Console.renderWith` (`render_halt`), or a fault (`render_fault`), whose bytes
are then the reference's outcome after as many rules (`follow`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

/-! ## The loop and its determinism -/

/-- The run has stopped at `m`: an outcome is decided or the phase is `DONE`. -/
def Stopped (m : Machine) : Prop := ¬ (m.status = 0 ∧ m.mode ≠ DONE)

/-- The loop of `runWith` from `m` ends at a machine that steps of `runStep` reach. -/
theorem runStepFrom_reach (src : LeanExe.Bytes) : ∀ (fuel : Nat) (m : Machine),
    ∃ n, RunReach names src n m (runStepFrom names src fuel m)
  | 0, m => ⟨0, .refl m⟩
  | f + 1, m => by
    unfold runStepFrom
    rw [LeanExe.repeatWhile.go]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨n, hn⟩ := runStepFrom_reach src f (runStep names src m)
      exact ⟨n + 1, .next h.1 h.2 hn⟩
    · exact ⟨0, .refl m⟩

/-- A machine that the run reaches lies on the way to the machine `M` where the run stops. -/
theorem RunReach.det {src : LeanExe.Bytes} {n k : Nat} {m M m' : Machine}
    (h : RunReach names src n m M) (hM : Stopped M) (h' : RunReach names src k m m') :
    k ≤ n ∧ RunReach names src (n - k) m' M := by
  induction h' generalizing n with
  | refl => exact ⟨Nat.zero_le _, by simpa using h⟩
  | @next k m₁ m₂ hs hd _ ih =>
    cases h with
    | refl => exact absurd ⟨hs, hd⟩ hM
    | next _ _ hrest =>
      obtain ⟨hle, hr⟩ := ih hrest
      exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact hr⟩

/-- No step leaves a stopped machine. -/
theorem RunReach.stopped_eq {src : LeanExe.Bytes} {n : Nat} {m M : Machine}
    (h : RunReach names src n m M) (hm : Stopped m) : n = 0 ∧ M = m := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | next hs hd _ => exact absurd ⟨hs, hd⟩ hm

/-! ## The start -/

theorem initMachine_host (cap outCap runMode : UInt64) :
    (initMachine H_RUN cap outCap runMode).host = H_RUN ∧
      (initMachine H_RUN cap outCap runMode).runMode = runMode := by
  simp only [initMachine, emit, fail]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem initMachine_out (cap outCap runMode : UInt64) :
    (initMachine H_RUN cap outCap runMode).out[0]! = 0 := by
  have h1 : (0 : UInt64) < outSize outCap := by
    unfold outSize; split
    · decide
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [UInt64.lt_iff_toNat_lt]
      have : outCap.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
      show 0 < (min outCap MAXCAP).toNat
      rw [RenderPf.toNat_min]
      simp [MAXCAP]; omega
  unfold initMachine
  simp only [show (H_RUN == H_RUN) = true from rfl, ↓reduceIte]
  unfold emit
  simp only [h1, ↓reduceIte]
  refine RenderPf.set_zero ?_ 0
  rw [LeanExe.Dialect.build_size]
  have : (outSize outCap).toNat ≤ 2 ^ 24 := (initMachine_frame cap outCap runMode).outCap_le.trans'
    (by rw [(RenderPf.init_facts cap outCap runMode).2.2.1])
  rw [UInt64.lt_iff_toNat_lt] at h1
  rw [UInt64.toNat_add]
  have hc : (min cap MAXCAP).toNat ≤ 2 ^ 24 := by
    rw [RenderPf.toNat_min]; simp [MAXCAP]
  simp only [UInt64.toNat_zero] at h1
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem step_PREP (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = PREP) :
    step names src m = prepNext m := by
  unfold step
  simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ, CASECL,
    TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT, PRINT, PRINTK, LINE, RCHAR, WRITEOUT, RTOP, WAIT,
    FORMDONE, PREP]

/-- The step of `PREP` after the last pair: the frame `E_TOP` of the prepared program with no
pending form, and the value `UNSPEC` returned to it, which represents the reference's initial
configuration; or out of space.  The step meets `TopNew`. -/
theorem start_step (src : LeanExe.Bytes) {m : Machine} {ds : List Datum} {F : List Nat}
    {φ : LocMap} {w : Demos.Scheme.Semantics.Ports.World} (hok : PrepOk m ds F)
    (hmode : m.mode = PREP) (hforms : m.forms = NILV) (hk : m.k = NONE)
    (hpr : PrepRep φ m.heap m.top.toNat m.args
      (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1)
    (hev : EvalOk φ TopK m (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2)
    (hw : WorldRep src m w) :
    RunReach names src 1 m (step names src m) ∧
      ((step names src m).status = S_SPACE ∨
        RunRep src φ (step names src m)
          (.ret .unspecified
            [.top [] (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1]
            (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2) w) ∧
      TopNew m (step names src m) := by
  have hno : NoGc m := by rw [NoGc, hmode]; decide
  have hd : m.mode ≠ DONE := by rw [hmode]; decide
  refine ⟨(ReachOff.one (names := names) (src := src) hok.live hd hno).runReach, ?_⟩
  have hstep : step names src m = returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC := by
    rw [step_PREP names src hmode]
    simp only [prepNext, hforms, isPair_nil, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep]
  rcases pushFrameN_cases hok.inv hok.live E_TOP 0 NONE m.args 0 (by decide) with
    ⟨-, hp⟩ | ⟨-, hx, hslot, hk', hfr, -, hnew⟩
  · rw [hp]; exact ⟨Or.inl rfl, TopNew.of_eq rfl rfl⟩
  · have hx' := hx.congr (m'' := returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC) rfl rfl rfl
      rfl rfl rfl rfl rfl
    have hslot' : (returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC).heap[Fresh m 0]! =
        ⟨mkKind K_FRAME E_TOP 0, NONE, NONE, m.args, 0⟩ := by
      show (pushFrameN m E_TOP 0 NONE m.args 0).heap[Fresh m 0]! = _
      rw [hslot, hk]
    refine ⟨Or.inr ⟨⟨rfl, .unspecified, ?_, hx'.evalOk topK_stable hev⟩, hw.congr hx'.regs.2.2.2,
      fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩,
      TopNew.push hev.links hx' (fun i hi => hnew i hi) (TopFrameOk.start hslot')⟩
    show KontRep φ _ _ TopK (pushFrameN m E_TOP 0 NONE m.args 0).k _
    rw [hk']
    exact .top ⟨topR_new hx' hslot' hfr ⟨fun _ => False, fun _ h => h.elim, .nil⟩ hpr,
      restKw_prepare ds _⟩

/-! ## The rules of the run -/

/-- From a machine that represents the configuration and the world after `j` rules of the
reference's run from `cw₀` and that the run reaches on its way to `M`, the bytes of `M` are the
reference's bytes after some number of rules.  The bytes of `M` do not begin with 7, and `M` has
stopped with neither out of space nor the output limit. -/
theorem follow (hnum : NumSim) {src : LeanExe.Bytes} {M : Machine} {size : UInt64} {b : UInt8}
    {bs : List UInt8} (hstop : Stopped M) (hsp : M.status ≠ S_SPACE) (hout : M.status ≠ S_OUTPUT)
    (hbytes : (finish names size M).data.data.toList = b :: bs) (h7 : b ≠ 7)
    (hsize : M.outCap.toNat ≤ size.toNat) (cw₀ : Config × Demos.Scheme.Semantics.Ports.World) :
    ∀ n m φ c w j, RunReach names src n m M → OutFrame m → RunRep src φ m c w →
      Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum j cw₀ = (c, w) →
      ∃ j', Demos.Scheme.Semantics.Console.renderWith
          (Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum j' cw₀).2.out
          (Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum j' cw₀).1 =
        some (b :: bs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m φ c w j hreach hfm hrep hj
  have hsz : m.outCap.toNat ≤ size.toNat := by
    rw [← (RunFrame.RunReach.keeps hreach).outCap]; exact hsize
  by_cases hrun : Running c
  · obtain ⟨n', m', hn', hr', hend⟩ := rule_end hnum hrep hrun
    obtain ⟨hle, hrest⟩ := hreach.det hstop hr'
    have hfm' : OutFrame m' := (hr'.frame hfm).2.2
    rcases hend with hs | hs | ⟨φ', hrep'⟩
    · obtain ⟨-, rfl⟩ := hrest.stopped_eq fun h => by rw [h.1] at hs; exact absurd hs (by decide)
      exact absurd hs hsp
    · obtain ⟨-, rfl⟩ := hrest.stopped_eq fun h => by rw [h.1] at hs; exact absurd hs (by decide)
      exact absurd hs hout
    · exact ih (n - n') (by omega) m' φ' _ _ (j + 1) hrest hfm' hrep'
        (runIO_next Demos.Scheme.Semantics.Numeric.fixnum hj hrun)
  · obtain ⟨hc, hw, hkw, hk⟩ := hrep
    cases c with
    | fault f =>
      obtain ⟨hs, bs', hbs, hcase⟩ := render_fault hfm hc (hkw f rfl) hw.outRep hsz
      obtain ⟨-, rfl⟩ := hreach.stopped_eq fun h => hs h.1
      refine ⟨j, ?_⟩
      rw [hj]
      show Demos.Scheme.Semantics.Console.renderWith w.out (.fault f) = _
      rcases hcase with ⟨-, hfin⟩ | ⟨-, hfin⟩
      · rw [hbs, ← hfin, hbytes]
      · rw [hbytes] at hfin
        exact absurd (List.cons.inj hfin).1 h7
    | halt v s =>
      obtain ⟨k, m', hr, hend⟩ := render_halt (size := size) topK_stable hc hw (hk v s rfl) hsz
      have hst' : Stopped m' := by
        rcases hend with ⟨-, hd, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
        · exact fun h => h.2 hd
        · exact fun h => by rw [h.1] at hs; exact absurd hs (by decide)
        · exact fun h => by rw [h.1] at hs; exact absurd hs (by decide)
      obtain ⟨-, hrest⟩ := hreach.det hstop hr.runReach
      obtain ⟨-, rfl⟩ := hrest.stopped_eq hst'
      rcases hend with ⟨-, -, bs', hbs, -, hfin⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
      · refine ⟨j, ?_⟩
        rw [hj]
        show Demos.Scheme.Semantics.Console.renderWith w.out (.halt v s) = _
        rw [hbs, ← hfin, hbytes]
      · exact absurd hs hout
      · exact absurd hs hsp
    | eval => exact absurd trivial hrun
    | apply => exact absurd trivial hrun
    | ret => exact absurd trivial hrun

/-! ## The theorem -/

/-- Part R7: the outcome of `run` in mode 2 other than the resource outcomes is the reference's
outcome, given the statements of the preparation and of the start of the evaluation. -/
theorem runSound_of (hprep : PrepSpec) (hstart : StartSpec) : RunSound := by
  intro hnum src cap outCap fuel b bs hsrc hrun h5 h6 h7
  have hl : (srcBytes src).length = src.data.size := by
    unfold srcBytes; rw [Array.length_toList]; rfl
  obtain ⟨nM, hM⟩ := runStepFrom_reach src fuel.toNat (initMachine H_RUN cap outCap 2)
  have hbytes : (finish names (outSize outCap)
      (runStepFrom names src fuel.toNat (initMachine H_RUN cap outCap 2))).data.data.toList =
        b :: bs := by
    rw [← hrun]; unfold runBytes; rw [runWith_eq]
  generalize runStepFrom names src fuel.toNat (initMachine H_RUN cap outCap 2) = M at hM hbytes
  have i := RenderPf.init_facts cap outCap 2
  have hframe : OutFrame M := hM.frame_init
  have hsize : M.outCap.toNat ≤ (outSize outCap).toNat := by
    rw [(hM.frame (initMachine_frame cap outCap 2)).2.1, i.2.2.1]
  have hres := render_resource hframe hsize
  have hstop : Stopped M := fun ⟨h1, h2⟩ => by
    obtain ⟨x, hx⟩ := hres.2.1 h1 h2
    rw [hbytes] at hx
    exact h6 (List.cons.inj hx).1
  have hsp : M.status ≠ S_SPACE := fun h => by
    obtain ⟨x, hx⟩ := hres.1 h
    rw [hbytes] at hx
    exact h5 (List.cons.inj hx).1
  have hout : M.status ≠ S_OUTPUT := fun h => by
    have hx := hres.2.2 h
    rw [hbytes] at hx
    exact h7 (List.cons.inj hx).1
  have hst : ∀ {m : Machine}, (m.status = S_SPACE ∨ m.status ≠ 0) → Stopped m :=
    fun h h' => by
      rcases h with h | h
      · rw [h'.1] at h; exact absurd h (by decide)
      · exact h h'.1
  obtain ⟨n1, m1, hr1, hend1⟩ := readSpec src cap outCap 2 (by omega)
  obtain ⟨-, hrest1⟩ := hM.det hstop hr1.runReach
  cases hrd : Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
      (srcBytes src) with
  | error f =>
    obtain ⟨hs1, hcase⟩ := render_read (by omega) hrd hend1
    obtain ⟨-, rfl⟩ := hrest1.stopped_eq (hst (Or.inr hs1))
    refine ⟨0, ?_⟩
    rcases hcase with ⟨-, -, hfin⟩ | ⟨bs', hbs, (⟨-, hfin⟩ | ⟨-, hfin⟩)⟩
    · rw [hbytes] at hfin; exact absurd (List.cons.inj hfin).1 h5
    · show Demos.Scheme.Semantics.Console.renderWith []
        (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum
          src.data.data.toList) = _
      rw [hbs, ← hfin, hbytes]
    · rw [hbytes] at hfin; exact absurd (List.cons.inj hfin).1 h7
  | ok ds =>
    have hend1' := hend1
    rw [show src.data.data.toList = srcBytes src from rfl, hrd] at hend1'
    obtain ⟨hinv1, hregs1, hout1⟩ := hend1'
    rcases hout1 with ⟨hs, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨ds', he, hok⟩
    · obtain ⟨-, rfl⟩ := hrest1.stopped_eq (hst (Or.inl hs))
      exact absurd hs hsp
    · cases he
    · cases he
    cases he
    have hrm : m1.runMode = 2 := by
      rw [congrArg Machine.runMode hregs1]; exact (initMachine_host cap outCap 2).2
    obtain ⟨n2, m2, hr2, hregs2, hend2⟩ := hprep names src m1 ds hrm hinv1 hok fun d hd => by
      have := readProgram_size _ _ ds hrd d hd
      omega
    have hr12 := hr1.runReach.trans hr2.runReach
    obtain ⟨-, hrest2⟩ := hM.det hstop hr12
    rcases hend2 with ⟨hs, -⟩ | ⟨hmode, hforms, hk, -, F, hpok⟩
    · obtain ⟨-, rfl⟩ := hrest2.stopped_eq (hst (Or.inl hs))
      exact absurd hs hsp
    obtain ⟨φ, hpr, hev⟩ := hstart m2 ds F hpok (readProgram_ascii _ _ ds hrd)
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
    obtain ⟨hr3, hend3, -⟩ := start_step src hpok hmode hforms hk hpr hev' hw2
    obtain ⟨-, hrest3⟩ := hM.det hstop (hr12.trans hr3)
    have hfr3 : OutFrame (step names src m2) :=
      ((hr12.trans hr3).frame (initMachine_frame cap outCap 2)).2.2
    rcases hend3 with hs | hrep
    · obtain ⟨-, rfl⟩ := hrest3.stopped_eq (hst (Or.inl hs))
      exact absurd hs hsp
    have hstart0 :
        Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src) =
        .ret .unspecified
          [.top [] (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1]
          (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2 := by
      unfold Demos.Scheme.Semantics.start; rw [hrd]
    obtain ⟨j, hj⟩ := follow hnum hstop hsp hout hbytes h7 hsize
      (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
        Demos.Scheme.Semantics.Ports.World.start []) _ _ φ _ _ 0 hrest3 hfr3 hrep
      (by rw [hstart0]; rfl)
    exact ⟨j, hj⟩

end Demos.Scheme.Refinement
