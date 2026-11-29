module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
The theorems of `tests/TestSupport/A64/Isla/FloatKvmMulDiv.lean` for `FDIV Dd, Dn, Dm` under the
profile `sme`, from the traces of `tests/isla/sme`: the forms of `kvm` on a processor that
implements FEAT_SME and FEAT_SME_FA64, with `PSTATE.SM`, `SMCR_EL1`, and `SMCR_EL2` unknown and the
settings that Linux's boot protocol requires of such a processor.  The module holds these theorems
of the former `FloatSme.lean`, which the modules `FloatSme<group>.lean`, for the groups `Move`,
`Arith`, `Sqrt`, `Mul`, `Div`, and `Convert`, hold by operation, so that the check elaborates them
at once.  The rest of this text describes the forms of all six modules.  Each trace branches on
`PSTATE.SM` in `IsMerging` and in the vector length of `V_set`, and, in Streaming SVE mode, on the
FA64 bits of `SMCR_EL1` and `SMCR_EL2` in `IsFullA64Enabled`.  Each theorem states that every branch
ends in `exec`'s state, so the model's meaning of the form holds for either value of `PSTATE.SM` and
of those bits.  The backward lemma splits on them besides the fields.  `tests/isla/theorems.sh`
elaborates the module and prints the axioms of its theorems.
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
/-- The footprint of `FDIV Dd, Dn, Dm` under the profile `sme`. -/
def fdivSme : Footprint := isla_trace% "tests/isla/sme/fdiv"

isla_nodes fdivSme

set_option maxRecDepth 100000 in
theorem fdivSme_n0 : fdivSme.trace = fdivSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fdivSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fdivSme` ends in `exec`'s state. -/
theorem fdivSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPDivEq A) (hσ : fdivSme.ctx σ u)
    (h : fdivSme.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f64Div (s.dregs n) (s.dregs m)) with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDivEq at hA
    unfold Footprint.Run at h
    rw [fdivSme_n0, show fdivSme.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fdivSme` has a path to an outcome. -/
theorem fdivSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPDivEq A) (hσ : fdivSme.ctx σ u) :
    ∃ o, fdivSme.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDivEq at hA
    by_cases h0 : m.val / 2 % 16 = 1
    by_cases h1 : u.sm.toNat = 1
    by_cases h2 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h3 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    by_cases h4 : m.val / 16 % 2 = 0
    by_cases h5 : m.val / 2 % 4 = 3
    by_cases h6 : u.sm.toNat = 1
    by_cases h7 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h8 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    by_cases h9 : u.sm.toNat = 1
    by_cases h10 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h11 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    by_cases h12 : u.sm.toNat = 1
    by_cases h13 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h14 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fdivSme_n0, show fdivSme.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA]
    all_goals first
      | rfl
      | fp_side hσ [hA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FDIV Dd, Dn, Dm` under `sme` agrees with `exec` for every register number and
every state, where `A` satisfies `FPDivEq`. -/
theorem fdiv_sme (P : Platform) (A : Abstract) (hA : FPDivEq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fdivSme
      (fpFields3 d n m) (.fdiv d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fdivSme, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fdivSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fdivSme_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fdivSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fdivSme_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fdiv_sme
