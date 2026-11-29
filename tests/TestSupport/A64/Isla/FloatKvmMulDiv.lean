module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the floating-point forms of `LeanExe/A64/Machine.lean`:
`FMUL Dd, Dn, Dm` and `FDIV Dd, Dn, Dm`, from the traces of `tests/isla/kvm` under the profile `kvm`
with the arguments `fp` of `tests/isla/traces.sh`.  The module holds these theorems of the former
`Float.lean`, which the modules `Float<profile><group>.lean`, for the profiles `Tcg`, `Kvm`, and
`Vhe` and the groups `Arith`, `MulDiv`, and `MoveConvert`, hold by profile and operation, so that
the check elaborates them at once.  The rest of this text describes the forms of all nine modules.
Each theorem holds for every value of every register field, register 31 included, and every state.
The two traces of a form differ in their reads of `FeatureImpl`, `HCR_EL2`, `PSTATE.nRW`,
`CPTR_EL2`, and `CPTR_EL3`, so each profile has its own proof.  `tests/isla/theorems.sh` elaborates
the module and prints the axioms of its theorems.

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
/-- The footprint of `FMUL Dd, Dn, Dm` under the profile `kvm`. -/
def fmulKvm : Footprint := isla_trace% "tests/isla/kvm/fmul"

isla_nodes fmulKvm

set_option maxRecDepth 100000 in
theorem fmulKvm_n0 : fmulKvm.trace = fmulKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmulKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmulKvm` ends in `exec`'s state. -/
theorem fmulKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPMulEq A) (hσ : fmulKvm.ctx σ u)
    (h : fmulKvm.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Mul (s.dregs n) (s.dregs m)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPMulEq at hA
    unfold Footprint.Run at h
    rw [fmulKvm_n0, show fmulKvm.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmulKvm` has a path to an outcome. -/
theorem fmulKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPMulEq A) (hσ : fmulKvm.ctx σ u) :
    ∃ o, fmulKvm.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPMulEq at hA
    by_cases h0 : m.val / 2 % 16 = 1
    rotate_left
    by_cases h1 : m.val / 16 % 2 = 0
    by_cases h2 : m.val / 2 % 4 = 3
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fmulKvm_n0, show fmulKvm.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMUL Dd, Dn, Dm` under `kvm` agrees with `exec` for every register number and
every state, where `A` satisfies `FPMulEq`. -/
theorem fmul_kvm (P : Platform) (A : Abstract) (hA : FPMulEq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fmulKvm
      (fpFields3 d n m) (.fmul d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmulKvm, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmulKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmulKvm_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fmulKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fmulKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FDIV Dd, Dn, Dm` under the profile `kvm`. -/
def fdivKvm : Footprint := isla_trace% "tests/isla/kvm/fdiv"

isla_nodes fdivKvm

set_option maxRecDepth 100000 in
theorem fdivKvm_n0 : fdivKvm.trace = fdivKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fdivKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fdivKvm` ends in `exec`'s state. -/
theorem fdivKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPDivEq A) (hσ : fdivKvm.ctx σ u)
    (h : fdivKvm.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Div (s.dregs n) (s.dregs m)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDivEq at hA
    unfold Footprint.Run at h
    rw [fdivKvm_n0, show fdivKvm.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fdivKvm` has a path to an outcome. -/
theorem fdivKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPDivEq A) (hσ : fdivKvm.ctx σ u) :
    ∃ o, fdivKvm.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDivEq at hA
    by_cases h0 : m.val / 2 % 16 = 1
    rotate_left
    by_cases h1 : m.val / 16 % 2 = 0
    by_cases h2 : m.val / 2 % 4 = 3
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fdivKvm_n0, show fdivKvm.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FDIV Dd, Dn, Dm` under `kvm` agrees with `exec` for every register number and
every state, where `A` satisfies `FPDivEq`. -/
theorem fdiv_kvm (P : Platform) (A : Abstract) (hA : FPDivEq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fdivKvm
      (fpFields3 d n m) (.fdiv d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fdivKvm, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fdivKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fdivKvm_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fdivKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fdivKvm_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmul_kvm
#print axioms TestSupport.A64.Isla.fdiv_kvm
