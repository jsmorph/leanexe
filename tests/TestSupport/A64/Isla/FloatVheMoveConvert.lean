module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `Agrees` and `AgreesAll` for the floating-point forms of `LeanExe/A64/Machine.lean`:
`FMOV Xd, Dn`, `FMOV Dd, Xn`, and `UCVTF Dd, Xn`, from the traces of `tests/isla/linux-vhe`, those
of a Linux process at EL0 under the host's kernel, with the stack pointer `.el0` and the profile
`linux u` of `LeanExe/A64/Isla/Linux.lean`, for every `u` with `u.Holds .vhe`, Linux's values of the
bits that the reset constraints fix: among them `FPEN` 0b11 and `ZEN` 0b01 of `CPTR_EL2`, `TFP` of
`CPTR_EL3` clear, and the LEN field of `ZCR_EL2` 0.  Their lemmas follow those of
`FloatKvmMoveConvert.lean`, with the premise's bits among the facts of the walk.  The module holds
these theorems of the former `Float.lean`, which the modules `Float<profile><group>.lean`, for the
profiles `Tcg`, `Kvm`, and `Vhe` and the groups `Arith`, `MulDiv`, and `MoveConvert`, hold by
profile and operation, so that the check elaborates them at once.  The rest of this text describes
the forms of all nine modules.  Each theorem holds for every value of every register field, register
31 included, and every state.  The two traces of a form differ in their reads of `FeatureImpl`,
`HCR_EL2`, `PSTATE.nRW`, `CPTR_EL2`, and `CPTR_EL3`, so each profile has its own proof.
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
/-- The footprint of `FMOV Xd, Dn` of a Linux process at EL0 under the host's kernel. -/
def fmovXdVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fmov-xd"

isla_nodes fmovXdVhe

set_option maxRecDepth 100000 in
theorem fmovXdVhe_n0 : fmovXdVhe.trace = fmovXdVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovXdVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovXdVhe` ends in `exec`'s state. -/
theorem fmovXdVhe_fwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovXdVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fmovXdVhe.Run P .el0 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovXdVhe_n0, show fmovXdVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals xreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovXdVhe` has a path to an outcome. -/
theorem fmovXdVhe_bwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovXdVhe.ctx σ u) (hu : u.Holds .vhe) :
    fmovXdVhe.Run P .el0 (fpFields2 d n) s σ (.done { s.setX d (s.dregs n) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295))) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fmovXdVhe_n0, show fmovXdVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | (apply Eq.symm; xreg_end; done)
      | fp_side hσ [h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Xd, Dn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state. -/
theorem fmovXd_vhe (P : Platform)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    Agrees P .el0 (linux u) ["SEE", "__BranchTaken"] fmovXdVhe
      (fpFields2 d n) (.fmovXD d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovXdVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovXdVhe.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovXdVhe_fwd hc hu h, fun h => h ▸ fmovXdVhe_bwd hc hu⟩,
        by frame_end⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Dd, Xn` of a Linux process at EL0 under the host's kernel. -/
def fmovDxVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fmov-dx"

isla_nodes fmovDxVhe

set_option maxRecDepth 100000 in
theorem fmovDxVhe_n0 : fmovDxVhe.trace = fmovDxVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovDxVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovDxVhe` ends in `exec`'s state. -/
theorem fmovDxVhe_fwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovDxVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fmovDxVhe.Run P .el0 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovDxVhe_n0, show fmovDxVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovDxVhe` has a path to an outcome. -/
theorem fmovDxVhe_bwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovDxVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fmovDxVhe.Run P .el0 (fpFields2 d n) s σ o := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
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
      rw [fmovDxVhe_n0, show fmovDxVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Dd, Xn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state. -/
theorem fmovDx_vhe (P : Platform)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 noAbstract (linux u) ["SEE", "__BranchTaken", "_Z"] fmovDxVhe
      (fpFields2 d n) (.fmovDX d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovDxVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovDxVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovDxVhe_bwd (P := P) (d := d) (n := n) (s := s) hc hu
      obtain ⟨σ', rfl, -⟩ := fmovDxVhe_fwd hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovDxVhe_fwd hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `UCVTF Dd, Xn` of a Linux process at EL0 under the host's kernel. -/
def ucvtfVhe : Footprint := isla_trace% "tests/isla/linux-vhe/ucvtf"

isla_nodes ucvtfVhe

set_option maxRecDepth 100000 in
theorem ucvtfVhe_n0 : ucvtfVhe.trace = ucvtfVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfVhe` ends in `exec`'s state. -/
theorem ucvtfVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFPEq A) (hσ : ucvtfVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : ucvtfVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64ConvertI64U (s.x n)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFPEq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [ucvtfVhe_n0, show ucvtfVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfVhe` has a path to an outcome. -/
theorem ucvtfVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFPEq A) (hσ : ucvtfVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, ucvtfVhe.Run P .el0 (fpFields2 d n) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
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
      rw [ucvtfVhe_n0, show ucvtfVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Dd, Xn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state, where `A` satisfies `FixedToFPEq`. -/
theorem ucvtf_vhe (P : Platform) (A : Abstract) (hA : FixedToFPEq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfVhe
      (fpFields2 d n) (.ucvtf d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfVhe_bwd (P := P) (d := d) (n := n) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := ucvtfVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfVhe_fwd hA hc hu h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovXd_vhe
#print axioms TestSupport.A64.Isla.fmovDx_vhe
#print axioms TestSupport.A64.Isla.ucvtf_vhe
