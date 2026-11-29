module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the floating-point forms of `LeanExe/A64/Machine.lean`:
`FADD Dd, Dn, Dm`, `FSUB Dd, Dn, Dm`, and `FSQRT Dd, Dn`, from the traces of `tests/isla/tcg` under
the profile `tcg` with the arguments `fp` of `tests/isla/traces.sh`.  The module holds these
theorems of the former `Float.lean`, which the modules `Float<profile><group>.lean`, for the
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
/-- The footprint of `FADD Dd, Dn, Dm` under the profile `tcg`. -/
def faddTcg : Footprint := isla_trace% "tests/isla/tcg/fadd"

isla_nodes faddTcg

set_option maxRecDepth 100000 in
theorem faddTcg_n0 : faddTcg.trace = faddTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx faddTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `faddTcg` ends in `exec`'s state. -/
theorem faddTcg_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPAddEq A) (hσ : faddTcg.ctx σ u)
    (h : faddTcg.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Add (s.dregs n) (s.dregs m)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAddEq at hA
    unfold Footprint.Run at h
    rw [faddTcg_n0, show faddTcg.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `faddTcg` has a path to an outcome. -/
theorem faddTcg_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPAddEq A) (hσ : faddTcg.ctx σ u) :
    ∃ o, faddTcg.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAddEq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [faddTcg_n0, show faddTcg.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FADD Dd, Dn, Dm` under `tcg` agrees with `exec` for every register number and
every state, where `A` satisfies `FPAddEq`. -/
theorem fadd_tcg (P : Platform) (A : Abstract) (hA : FPAddEq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (tcg.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] faddTcg
      (fpFields3 d n m) (.fadd d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, faddTcg, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := faddTcg.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := faddTcg_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := faddTcg_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => faddTcg_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSUB Dd, Dn, Dm` under the profile `tcg`. -/
def fsubTcg : Footprint := isla_trace% "tests/isla/tcg/fsub"

isla_nodes fsubTcg

set_option maxRecDepth 100000 in
theorem fsubTcg_n0 : fsubTcg.trace = fsubTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsubTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsubTcg` ends in `exec`'s state. -/
theorem fsubTcg_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSubEq A) (hσ : fsubTcg.ctx σ u)
    (h : fsubTcg.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Sub (s.dregs n) (s.dregs m)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSubEq at hA
    unfold Footprint.Run at h
    rw [fsubTcg_n0, show fsubTcg.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsubTcg` has a path to an outcome. -/
theorem fsubTcg_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPSubEq A) (hσ : fsubTcg.ctx σ u) :
    ∃ o, fsubTcg.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSubEq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsubTcg_n0, show fsubTcg.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSUB Dd, Dn, Dm` under `tcg` agrees with `exec` for every register number and
every state, where `A` satisfies `FPSubEq`. -/
theorem fsub_tcg (P : Platform) (A : Abstract) (hA : FPSubEq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (tcg.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsubTcg
      (fpFields3 d n m) (.fsub d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsubTcg, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsubTcg.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsubTcg_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsubTcg_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsubTcg_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSQRT Dd, Dn` under the profile `tcg`. -/
def fsqrtTcg : Footprint := isla_trace% "tests/isla/tcg/fsqrt"

isla_nodes fsqrtTcg

set_option maxRecDepth 100000 in
theorem fsqrtTcg_n0 : fsqrtTcg.trace = fsqrtTcg.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsqrtTcg .el1 (tcg.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsqrtTcg` ends in `exec`'s state. -/
theorem fsqrtTcg_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSqrtEq A) (hσ : fsqrtTcg.ctx σ u)
    (h : fsqrtTcg.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Sqrt (s.dregs n)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrtEq at hA
    unfold Footprint.Run at h
    rw [fsqrtTcg_n0, show fsqrtTcg.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsqrtTcg` has a path to an outcome. -/
theorem fsqrtTcg_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPSqrtEq A) (hσ : fsqrtTcg.ctx σ u) :
    ∃ o, fsqrtTcg.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrtEq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsqrtTcg_n0, show fsqrtTcg.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSQRT Dd, Dn` under `tcg` agrees with `exec` for every register number and
every state, where `A` satisfies `FPSqrtEq`. -/
theorem fsqrt_tcg (P : Platform) (A : Abstract) (hA : FPSqrtEq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (tcg.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsqrtTcg
      (fpFields2 d n) (.fsqrt d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsqrtTcg, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsqrtTcg.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsqrtTcg_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsqrtTcg_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsqrtTcg_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fadd_tcg
#print axioms TestSupport.A64.Isla.fsub_tcg
#print axioms TestSupport.A64.Isla.fsqrt_tcg
