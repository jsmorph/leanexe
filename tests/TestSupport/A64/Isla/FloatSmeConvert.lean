module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
The theorems of `tests/TestSupport/A64/Isla/FloatKvmMoveConvert.lean` for `UCVTF Dd, Xn` under the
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
/-- The footprint of `UCVTF Dd, Xn` under the profile `sme`. -/
def ucvtfSme : Footprint := isla_trace% "tests/isla/sme/ucvtf"

isla_nodes ucvtfSme

set_option maxRecDepth 100000 in
theorem ucvtfSme_n0 : ucvtfSme.trace = ucvtfSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfSme` ends in `exec`'s state. -/
theorem ucvtfSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFPEq A) (hσ : ucvtfSme.ctx σ u)
    (h : ucvtfSme.Run P .el1 (fpFields2 d n) s σ o A) :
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
    rw [ucvtfSme_n0, show ucvtfSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0]
    all_goals dreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfSme` has a path to an outcome. -/
theorem ucvtfSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFPEq A) (hσ : ucvtfSme.ctx σ u) :
    ∃ o, ucvtfSme.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFPEq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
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
      rw [ucvtfSme_n0, show ucvtfSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Dd, Xn` under `sme` agrees with `exec` for every register number and
every state, where `A` satisfies `FixedToFPEq`. -/
theorem ucvtf_sme (P : Platform) (A : Abstract) (hA : FixedToFPEq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfSme
      (fpFields2 d n) (.ucvtf d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfSme_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := ucvtfSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfSme_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.ucvtf_sme
