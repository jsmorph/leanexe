module

public import Demos.Scheme.Refinement.ReadStr
public import Demos.Scheme.Refinement.ReadVec

@[expose] public section

/-! The main theorem of part R4: `readSpec : ReadSpec`.  `step_ok` matches one step of the
machine's reader with the step `rstep` of the reference reader, from a machine that `RS` relates to
the reference's configuration; `run_ok` follows the reference's steps (`Reaches`) to its result,
and `readProgram_reaches` gives the result of `readProgram` from the empty configuration at offset
0, which the initial machine of `run` represents. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-- One step of the machine's reader against the reference's step. -/
theorem step_ok {src : LeanExe.Bytes} {m0 m : Machine} {K : List RF}
    {prog : List Datum} (hs : src.data.size < 2 ^ 32) (h0 : Start m0) (hcap : m.cap = m0.cap)
    (hRS : RS src m0 m K prog) :
    StepOk src m0 (step names src m)
      (rstep Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src) K prog m.pos.toNat) := by
  obtain ⟨F, G, hH⟩ := hRS.holds
  rw [step_read names src hRS.mode]
  obtain ⟨lc, tl, e⟩ := readStep_eq names src hRS.flags
  rw [e]
  obtain ⟨hpq, hqs, hsk, hP⟩ := skip_m hs hRS.pos
  have hH1 := holds_loc hH lc (skipAtmosphere src m.pos) tl tl
  have hctx : (skipAtmosphere src m.pos).toNat < src.data.size → Ctx src m0
      { m with lcol := lc, lpos := skipAtmosphere src m.pos, tloc := tl, loc := tl } K prog F G
      m.pos.toNat (skipAtmosphere src m.pos).toNat := fun hlt =>
    ⟨hs, h0, hH1, regs_trans hRS.regs rfl, hRS.flags, hRS.mode, hcap, hRS.wf, hRS.cost, hpq, hlt⟩
  have hr1 : ReadRegs m0
      { m with lcol := lc, lpos := skipAtmosphere src m.pos, tloc := tl, loc := tl } :=
    regs_trans hRS.regs rfl
  have hcost : ({ m with lcol := lc, lpos := skipAtmosphere src m.pos, tloc := tl, loc := tl } :
      Machine).top.toNat - 1 + pot K ≤ 8 * m.pos.toNat := hRS.cost
  have hposs := hRS.pos
  generalize { m with lcol := lc, lpos := skipAtmosphere src m.pos, tloc := tl, loc := tl } = M
    at hH1 hctx hr1 hcost ⊢
  rw [hP]
  generalize hq : (skipAtmosphere src m.pos).toNat = q at hpq hqs hsk hctx
  cases hb : (srcBytes src).drop q with
  | nil =>
    have hsq : src.data.size ≤ q := by
      rw [← srcBytes_length]; exact List.drop_eq_nil_iff.mp hb
    rw [rstep_nil (by rw [hsk, hb])]
    by_cases hK : K = []
    · subst hK
      rw [ite_eq_left rfl]
      exact step_end names hs hH1 hr1 hsq (by omega)
        (by have := hH1.inv; simp only [pot] at hcost; omega) tl
    · rw [ite_eq_right hK]
      exact step_incomplete names hs hH1 hr1 hK hsq (by omega) tl
  | cons c rest =>
    have hlt : q < src.data.size := by
      rw [← srcBytes_length]; by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hb; cases hb
    have hc := hctx hlt
    rw [rstep_cons (by rw [hsk, hb]), readBody_eq names hs hH1.frames hb hlt tl]
    unfold rbody
    have hq1 : q + 1 ≤ src.data.size := by omega
    have hdq1 : (srcBytes src).drop (q + 1) = rest := by rw [← List.drop_drop, hb]; rfl
    by_cases h1 : topTl K = true ∧ c ≠ 41
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact end_error hc.holds.inv hc.holds.live hc.regs .badDot q
    rw [ite_eq_right h1, ite_eq_right h1]
    have ht : c ≠ 41 → topTl K = false := fun hc41 => by
      cases e : topTl K
      · rfl
      · exact absurd ⟨e, hc41⟩ h1
    by_cases c40 : c = 40
    · rw [ite_eq_left c40, ite_eq_left c40]
      exact step_open hc (ht (by rw [c40]; decide)) tl
    rw [ite_eq_right c40, ite_eq_right c40]
    by_cases c41 : c = 41
    · rw [ite_eq_left c41, ite_eq_left c41]
      by_cases hv : ∃ acc K2, K = .vec acc :: K2
      · obtain ⟨acc, K2, rfl⟩ := hv; exact step_vclose hc
      · exact step_close hc (fun acc K2 e => hv ⟨acc, K2, e⟩)
    rw [ite_eq_right c41, ite_eq_right c41]
    have ht' := ht c41
    by_cases c39 : c = 39
    · rw [ite_eq_left c39, ite_eq_left c39]
      exact step_abb hc ht' (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) hq1 tl
    rw [ite_eq_right c39, ite_eq_right c39]
    by_cases c96 : c = 96
    · rw [ite_eq_left c96, ite_eq_left c96]
      exact step_abb hc ht' (Or.inr (Or.inl ⟨rfl, rfl⟩)) le_rfl (by omega) hq1 tl
    rw [ite_eq_right c96, ite_eq_right c96]
    by_cases c44 : c = 44 ∧ rest.head? = some 64
    · rw [ite_eq_left c44, ite_eq_left c44]
      have hq2 : q + 2 ≤ src.data.size := by
        cases rest with
        | nil => simp at c44
        | cons x xs =>
          have := congrArg List.length hb
          rw [List.length_drop, srcBytes_length] at this
          simp at this; omega
      exact step_abb hc ht' (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by omega) le_rfl hq2 tl
    rw [ite_eq_right c44, ite_eq_right c44]
    by_cases c44' : c = 44
    · rw [ite_eq_left c44', ite_eq_left c44']
      exact step_abb hc ht' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) le_rfl (by omega) hq1 tl
    rw [ite_eq_right c44', ite_eq_right c44']
    by_cases c34 : c = 34
    · subst c34
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact step_string hc ht' hb
    rw [ite_eq_right c34, ite_eq_right c34]
    by_cases c35 : c = 35
    · subst c35
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases rest with
      | nil =>
        exact end_error hc.holds.inv hc.holds.live hc.regs .incomplete (q + 1)
      | cons e r =>
        dsimp only
        have hq2 : q + 2 ≤ src.data.size := by
          have := congrArg List.length hb
          rw [List.length_drop, srcBytes_length] at this
          simp at this; omega
        by_cases e40 : e = 40
        · subst e40; rw [ite_eq_left rfl, ite_eq_left rfl]
          exact step_vec hc ht' hq2
        rw [ite_eq_right e40, ite_eq_right e40]
        by_cases e92 : e = 92
        · subst e92; rw [ite_eq_left rfl, ite_eq_left rfl]
          exact step_char hc ht' hb
        rw [ite_eq_right e92, ite_eq_right e92]
        exact step_hash hc ht' hb e40 e92
    rw [ite_eq_right c35, ite_eq_right c35]
    by_cases hd : Demos.Scheme.Semantics.atDot (c :: rest) = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      unfold dotR
      by_cases hdt : dotsTop K = true
      · rw [ite_eq_left hdt]
        match K, hdt, hc with
        | .lst (a :: acc) :: K2, _, hc => exact step_dot hc
      · rw [ite_eq_right hdt]
        have hend := end_error (src := src) hc.holds.inv hc.holds.live hc.regs .badDot q
        rcases K with _ | ⟨_ | _ | _ | _ | _, K⟩
        · exact hend
        · rename_i acc
          cases acc with
          | nil => exact hend
          | cons => simp [dotsTop] at hdt
        all_goals exact hend
    rw [ite_eq_right hd, ite_eq_right hd]
    exact step_atom hc ht' hb c40 c41 c39 c96 c44' c34 c35 hd

/-! ## The run -/

/-- The steps of the reference reader from a configuration that the machine represents reach its
result, through steps of the machine from the reader's mode. -/
theorem run_ok {src : LeanExe.Bytes} {m0 : Machine}
    (hs : src.data.size < 2 ^ 32) (h0 : Start m0) :
    ∀ {K : List RF} {prog : List Datum} {p : Nat} {r : Except ReadFault (List Datum)},
      Reaches Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src) K prog p r →
      ∀ m, RS src m0 m K prog → m.pos.toNat = p → m.cap = m0.cap →
        ∃ n m', ReachOff names src n m m' ∧ ReadEnd src m0 m' r := by
  intro K prog p r hreach
  induction hreach with
  | @stop K prog p r e =>
    intro m hRS hp hcap
    have hst := step_ok hs h0 hcap hRS
    rw [hp, e] at hst
    obtain ⟨F, G, hH⟩ := hRS.holds
    refine ⟨1, _, ReachOff.one hH.live (by rw [hRS.mode]; decide)
      ⟨by rw [hRS.mode]; decide, by rw [hRS.mode]; decide, by rw [hRS.mode]; decide⟩, hst⟩
  | @next K K' prog prog' p p' r e _ ih =>
    intro m hRS hp hcap
    have hst := step_ok hs h0 hcap hRS
    rw [hp, e] at hst
    obtain ⟨F, G, hH⟩ := hRS.holds
    have h1 : ReachOff names src 1 m (step names src m) := ReachOff.one hH.live
      (by rw [hRS.mode]; decide)
      ⟨by rw [hRS.mode]; decide, by rw [hRS.mode]; decide, by rw [hRS.mode]; decide⟩
    rcases hst with ⟨hRS', hp'⟩ | ⟨hsp, hroom⟩
    · obtain ⟨n, m', hr, he⟩ := ih (step names src m) hRS' hp' (regs_cap hRS'.regs)
      exact ⟨1 + n, m', h1.trans hr, he⟩
    · exact ⟨1, _, h1, hsp.inv, hsp.regs, Or.inl ⟨hsp.status, hroom⟩⟩

/-- The initial machine of `run`. -/
theorem init_ok (cap outCap runMode : UInt64) :
    Start (initMachine H_RUN cap outCap runMode) ∧
      RS src (initMachine H_RUN cap outCap runMode) (initMachine H_RUN cap outCap runMode) [] [] ∧
      (initMachine H_RUN cap outCap runMode).pos.toNat = 0 := by
  have hout : (0 : UInt64) < outSize outCap := by
    unfold outSize; split
    · decide
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [UInt64.lt_iff_toNat_lt]
      have : outCap.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
      show 0 < (if outCap ≤ MAXCAP then outCap else MAXCAP).toNat
      split
      · omega
      · decide
  have hcap : (min cap MAXCAP).toNat ≤ 2 ^ 24 := by
    show (if cap ≤ MAXCAP then cap else MAXCAP).toNat ≤ 2 ^ 24
    split
    · rename_i h; rw [UInt64.le_iff_toNat_le] at h; exact h
    · decide
  have hoc : (outSize outCap).toNat ≤ 2 ^ 24 := by
    unfold outSize; split
    · decide
    · show (if outCap ≤ MAXCAP then outCap else MAXCAP).toNat ≤ 2 ^ 24
      split
      · rename_i _ h; rw [UInt64.le_iff_toNat_le] at h; exact h
      · decide
  have hpos : 1 ≤ (outSize outCap).toNat := by rw [UInt64.lt_iff_toNat_lt] at hout; exact hout
  have hadd : (outSize outCap + min cap MAXCAP).toNat = (outSize outCap).toNat + (min cap MAXCAP).toNat := by
    rw [UInt64.toNat_add]; omega
  have hf : (initMachine H_RUN cap outCap runMode).heap =
        LeanExe.build (min cap MAXCAP) (fun _ => ⟨0, 0, 0, 0, 0⟩) ∧
      (initMachine H_RUN cap outCap runMode).top = 1 ∧
      (initMachine H_RUN cap outCap runMode).cap = min cap MAXCAP ∧
      (initMachine H_RUN cap outCap runMode).out.size =
        (outSize outCap).toNat + (min cap MAXCAP).toNat ∧
      (initMachine H_RUN cap outCap runMode).outLen = 1 ∧
      (initMachine H_RUN cap outCap runMode).outCap = outSize outCap ∧
      (initMachine H_RUN cap outCap runMode).mode = READ ∧
      (initMachine H_RUN cap outCap runMode).status = 0 ∧
      (initMachine H_RUN cap outCap runMode).pos = 0 ∧
      (initMachine H_RUN cap outCap runMode).k = NONE ∧
      (initMachine H_RUN cap outCap runMode).forms = NONE ∧
      (initMachine H_RUN cap outCap runMode).syms = NONE ∧
      (initMachine H_RUN cap outCap runMode).flags = F_CIN_EOF ∧
      (initMachine H_RUN cap outCap runMode).free = NONE ∧
      (initMachine H_RUN cap outCap runMode).nfree = 0 := by
    unfold initMachine
    simp only [show (H_RUN == H_RUN) = true from rfl, ↓reduceIte,
      show (H_RUN == H_REPL) = false from rfl, Bool.false_eq_true]
    unfold emit
    simp only [hout, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
      LeanExe.Dialect.build_size, hadd]
    simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hf
  generalize initMachine H_RUN cap outCap runMode = m0 at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  have hk0 : (m0.heap[0]!).kind = 0 := by
    rw [h1]
    by_cases h : 0 < (min cap MAXCAP).toNat
    · rw [LeanExe.Dialect.build_get h]
    · rw [LeanExe.Dialect.build_get_out h]; rfl
  have ht1 : m0.top.toNat = 1 := by rw [h2]; rfl
  have hfs : freeSlots m0 = [] := by unfold freeSlots; rw [h15]; rfl
  have hinv : Inv m0 := by
    refine ⟨by rw [h1, LeanExe.Dialect.build_size, h3], by rw [h3]; exact hcap, by omega,
      by rw [ht1]; omega, by rw [h4, h6, h3], by rw [h5, h6]; exact hpos, by rw [h6]; exact hoc,
      by rw [hfs, h14]; rfl, by rw [hfs, h15]; rfl,
      fun i hi => absurd (hfs ▸ hi) List.not_mem_nil, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this; rw [hk0]; rfl
  refine ⟨⟨hinv, h14, ht1⟩, ⟨⟨[], [], hinv, h8, h14, by rw [h10]; exact .nil,
    Or.inl ⟨rfl, h11, rfl⟩, List.nodup_nil, ?_⟩, h7, rfl, h13, by rw [h9]; exact Nat.zero_le _,
    fun f hf => by simp at hf, by simp only [pot]; rw [ht1]; omega⟩, by rw [h9]; rfl⟩
  refine ⟨fun i j x hi _ => absurd hi.1.2.2.1 (by have := hi.1.2.1; omega),
    fun i h1 h2 _ => absurd h2 (by omega),
    ⟨[], h12, List.nodup_nil, fun i h1 h2 _ => absurd h2 (by omega)⟩,
    ⟨fun i c h1 h2 _ _ => absurd h2 (by omega),
      fun i j c h1 _ h2 _ _ _ _ _ => absurd h2 (by omega)⟩,
    fun i h1 h2 => absurd h2 (by omega),
    fun i cs h1 h2 _ _ _ _ _ _ => absurd h2 (by omega),
    fun i h1 h2 _ => absurd h2 (by omega), fun i hu => absurd hu.2.1 (by have := hu.1; omega)⟩

/-- The main theorem of part R4. -/
theorem readSpec_aux : ReadSpec := by
  intro src cap outCap runMode hs
  obtain ⟨h0, hRS, hp⟩ := init_ok (src := src) cap outCap runMode
  obtain ⟨n, m', hr, he⟩ := run_ok hs h0
    (readProgram_reaches Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src)) _ hRS hp rfl
  exact ⟨n, m', hr, he⟩

end ReadM

/-- The machine's reader reads the program of the export `run` to the end that the reference
reader `readProgram` gives (`ReadSpec`). -/
theorem readSpec : ReadSpec := ReadM.readSpec_aux

end Demos.Scheme.Refinement
