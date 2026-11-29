module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `Agrees` and `AgreesAll` for the floating-point forms of `LeanExe/A64/Machine.lean`:
`FMOV Xd, Dn`, `FMOV Dd, Xn`, and `UCVTF Dd, Xn`, from the traces of `tests/isla/tcg` under the
profile `tcg` with the arguments `fp` of `tests/isla/traces.sh`.  The module holds these theorems of
the former `Float.lean`, which the modules `Float<profile><group>.lean`, for the profiles `Tcg`,
`Kvm`, and `Vhe` and the groups `Arith`, `MulDiv`, and `MoveConvert`, hold by profile and operation,
so that the check elaborates them at once.  The rest of this text describes the forms of all nine
modules.  Each theorem holds for every value of every register field, register 31 included, and
every state.  The two traces of a form differ in their reads of `FeatureImpl`, `HCR_EL2`,
`PSTATE.nRW`, `CPTR_EL2`, and `CPTR_EL3`, so each profile has its own proof.
`tests/isla/theorems.sh` elaborates the module and prints the axioms of its theorems.

`FMOV Xd, Dn` writes a general register and has one outcome, and its theorem states `Agrees`.  Every
other form writes a D register through `V_set`, whose CONSTRAINED UNPREDICTABLE choice to zero or
keep the bits of the register's element of `_Z` above bit 127 gives two outcomes that differ in
those bits, so its theorem states `AgreesAll` with `_Z` among the changed registers.  The arithmetic
forms and UCVTF call the abstract wrapper of an Arm function, and the theorem takes the wrapper's
equation of `LeanExe/A64/Isla/Float.lean` as a hypothesis on the meanings `A`.  Such a theorem lists
FPSR among the changed registers: Arm's function sets FPSR's cumulative exception bits, which the
abstract call leaves out of the trace.

The proofs walk the traces with the tactics of `LeanExe/A64/Isla/Walk.lean` and
`LeanExe/A64/Isla/Float.lean`.  The forward lemma of a form takes every path to `exec`'s state, and
the backward lemma builds one path, after a case split on each condition on the fields that the
trace tests: register 31 as the zero register, the source of `FMOV Dd, Xn` and UCVTF and the
destination of `FMOV Xd, Dn`, and the bits of `Rm` that the decoder tests on its way to FMUL and
FDIV.  The theorem joins them: the backward lemma gives an outcome, and the forward lemma states
that it and every other outcome are `exec`'s state.
-/

namespace TestSupport.A64.Isla

open LeanExe.A64 LeanExe.A64.Isla

/- The lemmas elaborate one after another, so that one lemma's walk runs at a time.  A module's
memory still grows with the forms that it has elaborated: at one thread, one form took at most
3.0 GiB, and the 13 forms of the former FloatSSme.lean took 7.3 GiB.  The traces compute masks of
2048 bits, whose powers of 2 `simp` evaluates only below the threshold. -/
set_option Elab.async false
set_option exponentiation.threshold 4096

attribute [local congr] run_congr runSome_congr

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Xd, Dn` under the profile `tcg`. -/
def fmovXdTcg : Footprint := isla_trace% "tests/isla/tcg/fmov-xd"

isla_nodes fmovXdTcg

set_option maxRecDepth 100000 in
theorem fmovXdTcg_n0 : fmovXdTcg.trace = fmovXdTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovXdTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovXdTcg` ends in `exec`'s state. -/
theorem fmovXdTcg_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovXdTcg.ctx σ u)
    (h : fmovXdTcg.Run P .el1 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovXdTcg_n0, show fmovXdTcg.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ]
    all_goals xreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovXdTcg` has a path to an outcome. -/
theorem fmovXdTcg_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovXdTcg.ctx σ u) :
    fmovXdTcg.Run P .el1 (fpFields2 d n) s σ (.done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295))) := by
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fmovXdTcg_n0, show fmovXdTcg.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ]
    all_goals first
      | (apply Eq.symm; xreg_end; done)
      | fp_side hσ []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Xd, Dn` under `tcg` agrees with `exec` for every register number and
every state. -/
theorem fmovXd_tcg (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    Agrees P .el1 (tcg.sys .fp u) ["SEE", "__BranchTaken"] fmovXdTcg
      (fpFields2 d n) (.fmovXD d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovXdTcg, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovXdTcg.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovXdTcg_fwd hc h, fun h => h ▸ fmovXdTcg_bwd hc⟩,
        by frame_end⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Dd, Xn` under the profile `tcg`. -/
def fmovDxTcg : Footprint := isla_trace% "tests/isla/tcg/fmov-dx"

isla_nodes fmovDxTcg

set_option maxRecDepth 100000 in
theorem fmovDxTcg_n0 : fmovDxTcg.trace = fmovDxTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovDxTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovDxTcg` ends in `exec`'s state. -/
theorem fmovDxTcg_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovDxTcg.ctx σ u)
    (h : fmovDxTcg.Run P .el1 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovDxTcg_n0, show fmovDxTcg.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovDxTcg` has a path to an outcome. -/
theorem fmovDxTcg_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovDxTcg.ctx σ u) :
    ∃ o, fmovDxTcg.Run P .el1 (fpFields2 d n) s σ o := by
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : n.val = 31
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fmovDxTcg_n0, show fmovDxTcg.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ]
    all_goals first
      | rfl
      | fp_side hσ []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Dd, Xn` under `tcg` agrees with `exec` for every register number and
every state. -/
theorem fmovDx_tcg (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 noAbstract (tcg.sys .fp u) ["SEE", "__BranchTaken", "_Z"] fmovDxTcg
      (fpFields2 d n) (.fmovDX d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovDxTcg, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovDxTcg.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovDxTcg_bwd (P := P) (d := d) (n := n) (s := s) hc
      obtain ⟨σ', rfl, -⟩ := fmovDxTcg_fwd hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovDxTcg_fwd hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `UCVTF Dd, Xn` under the profile `tcg`. -/
def ucvtfTcg : Footprint := isla_trace% "tests/isla/tcg/ucvtf"

isla_nodes ucvtfTcg

set_option maxRecDepth 100000 in
theorem ucvtfTcg_n0 : ucvtfTcg.trace = ucvtfTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfTcg` ends in `exec`'s state. -/
theorem ucvtfTcg_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFPEq A) (hσ : ucvtfTcg.ctx σ u)
    (h : ucvtfTcg.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64ConvertI64U (s.x n)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFPEq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [ucvtfTcg_n0, show ucvtfTcg.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfTcg` has a path to an outcome. -/
theorem ucvtfTcg_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFPEq A) (hσ : ucvtfTcg.ctx σ u) :
    ∃ o, ucvtfTcg.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFPEq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    by_cases h0 : n.val = 31
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [ucvtfTcg_n0, show ucvtfTcg.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Dd, Xn` under `tcg` agrees with `exec` for every register number and
every state, where `A` satisfies `FixedToFPEq`. -/
theorem ucvtf_tcg (P : Platform) (A : Abstract) (hA : FixedToFPEq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (tcg.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfTcg
      (fpFields2 d n) (.ucvtf d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfTcg, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfTcg.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfTcg_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := ucvtfTcg_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfTcg_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovXd_tcg
#print axioms TestSupport.A64.Isla.fmovDx_tcg
#print axioms TestSupport.A64.Isla.ucvtf_tcg
