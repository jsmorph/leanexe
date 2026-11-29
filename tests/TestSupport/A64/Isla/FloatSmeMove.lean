module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
The theorems of `tests/TestSupport/A64/Isla/FloatKvmMoveConvert.lean` for `FMOV Xd, Dn` and
`FMOV Dd, Xn` under the profile `sme`, from the traces of `tests/isla/sme`: the forms of `kvm` on a
processor that implements FEAT_SME and FEAT_SME_FA64, with `PSTATE.SM`, `SMCR_EL1`, and `SMCR_EL2`
unknown and the settings that Linux's boot protocol requires of such a processor.  The module holds
these theorems of the former `FloatSme.lean`, which the modules `FloatSme<group>.lean`, for the
groups `Move`, `Arith`, `Sqrt`, `Mul`, `Div`, and `Convert`, hold by operation, so that the check
elaborates them at once.  The rest of this text describes the forms of all six modules.  Each trace
branches on `PSTATE.SM` in `IsMerging` and in the vector length of `V_set`, and, in Streaming SVE
mode, on the FA64 bits of `SMCR_EL1` and `SMCR_EL2` in `IsFullA64Enabled`.  Each theorem states that
every branch ends in `exec`'s state, so the model's meaning of the form holds for either value of
`PSTATE.SM` and of those bits.  The backward lemma splits on them besides the fields.
`tests/isla/theorems.sh` elaborates the module and prints the axioms of its theorems.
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
/-- The footprint of `FMOV Xd, Dn` under the profile `sme`. -/
def fmovXdSme : Footprint := isla_trace% "tests/isla/sme/fmov-xd"

isla_nodes fmovXdSme

set_option maxRecDepth 100000 in
theorem fmovXdSme_n0 : fmovXdSme.trace = fmovXdSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovXdSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovXdSme` ends in `exec`'s state. -/
theorem fmovXdSme_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovXdSme.ctx σ u)
    (h : fmovXdSme.Run P .el1 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovXdSme_n0, show fmovXdSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ]
    all_goals xreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovXdSme` has a path to an outcome. -/
theorem fmovXdSme_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovXdSme.ctx σ u) :
    fmovXdSme.Run P .el1 (fpFields2 d n) s σ (.done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295))) := by
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : d.val = 31
    by_cases h1 : u.sm.toNat = 1
    by_cases h2 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h3 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    by_cases h4 : u.sm.toNat = 1
    by_cases h5 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h6 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fmovXdSme_n0, show fmovXdSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ]
    all_goals first
      | (apply Eq.symm; xreg_end; done)
      | fp_side hσ []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Xd, Dn` under `sme` agrees with `exec` for every register number and
every state. -/
theorem fmovXd_sme (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    Agrees P .el1 (sme.sys .fp u) ["SEE", "__BranchTaken"] fmovXdSme
      (fpFields2 d n) (.fmovXD d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovXdSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovXdSme.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovXdSme_fwd hc h, fun h => h ▸ fmovXdSme_bwd hc⟩,
        by frame_end⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Dd, Xn` under the profile `sme`. -/
def fmovDxSme : Footprint := isla_trace% "tests/isla/sme/fmov-dx"

isla_nodes fmovDxSme

set_option maxRecDepth 100000 in
theorem fmovDxSme_n0 : fmovDxSme.trace = fmovDxSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovDxSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovDxSme` ends in `exec`'s state. -/
theorem fmovDxSme_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovDxSme.ctx σ u)
    (h : fmovDxSme.Run P .el1 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovDxSme_n0, show fmovDxSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovDxSme` has a path to an outcome. -/
theorem fmovDxSme_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovDxSme.ctx σ u) :
    ∃ o, fmovDxSme.Run P .el1 (fpFields2 d n) s σ o := by
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : n.val = 31
    by_cases h1 : u.sm.toNat = 1
    by_cases h2 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h3 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    by_cases h4 : u.sm.toNat = 1
    by_cases h5 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h6 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fmovDxSme_n0, show fmovDxSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ]
    all_goals first
      | rfl
      | fp_side hσ []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Dd, Xn` under `sme` agrees with `exec` for every register number and
every state. -/
theorem fmovDx_sme (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 noAbstract (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z"] fmovDxSme
      (fpFields2 d n) (.fmovDX d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovDxSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovDxSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovDxSme_bwd (P := P) (d := d) (n := n) (s := s) hc
      obtain ⟨σ', rfl, -⟩ := fmovDxSme_fwd hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovDxSme_fwd hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovXd_sme
#print axioms TestSupport.A64.Isla.fmovDx_sme
