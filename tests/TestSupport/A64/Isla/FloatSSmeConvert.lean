module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `UCVTF Sd, Xn`, `SCVTF Sd, Wn`,
`FCVTZU Xd, Sn`, and `FCVTZS Wd, Sn` of `LeanExe/A64/Machine.lean`, from the traces of
`tests/isla/sme` under the profile `sme` with the arguments `fp` of `tests/isla/traces.sh`.  The
module holds these theorems of the former `FloatSSme.lean`, which the modules
`FloatSSme<group>.lean`, for the groups `Move`, `Arith`, `SqrtRound`, `Mul`, `Div`, and `Convert`,
hold by operation, so that the check elaborates them at once.  The rest of this text describes the
forms of all six modules.  Each theorem holds for every value of every register field, register 31
included, and every state.  A form reads the low 32 bits of its D registers, which the traces
extract from the elements of `_Z`, and writes its result zero-extended, so the walks add `low32_eq`
and `ofNat_u32` to the rules of `LeanExe/A64/Isla/Float.lean`.  `FMOV Sd, Wn`, `UCVTF Sd, Xn`, and
`SCVTF Sd, Wn` write the D register with a width of 32 bits, and their walks add `rwchain_eq`,
`ofNat_and32_or`, and `ofNat_and32`.  The arithmetic forms, `FRINTN`, the conversions, and `FCMP`
call an abstract 32-bit wrapper of Arm's function, or `FPCompare` itself, and their theorems take
its equation as a hypothesis on the meanings `A` and list FPSR among the changed registers.  The
forms that write a D register leave `V_set`'s choice above bit 127, so their theorems list `_Z`, and
`FMOV Wd`, `FCVTZU`, `FCVTZS`, and `FCMP` have one outcome.  The case splits of each backward lemma
follow the conditions on the fields that the trace tests, which are those of the double-precision
form of the same shape.  `tests/isla/theorems.sh` elaborates the module and prints the axioms of its
theorems.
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
/-- The footprint of `UCVTF Sd, Xn` under the profile `sme`. -/
def ucvtfSxSme : Footprint := isla_trace% "tests/isla/sme/ucvtf-sx"

isla_nodes ucvtfSxSme

set_option maxRecDepth 100000 in
theorem ucvtfSxSme_n0 : ucvtfSxSme.trace = ucvtfSxSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfSxSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfSxSme` ends in `exec`'s state. -/
theorem ucvtfSxSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxSme.ctx σ u)
    (h : ucvtfSxSme.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32ConvertI64U (s.x n)).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP64_32Eq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [ucvtfSxSme_n0, show ucvtfSxSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfSxSme` has a path to an outcome. -/
theorem ucvtfSxSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxSme.ctx σ u) :
    ∃ o, ucvtfSxSme.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP64_32Eq at hA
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
      rw [ucvtfSxSme_n0, show ucvtfSxSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI64U_zero, UInt32.toNat_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Sd, Xn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FixedToFP64_32Eq`. -/
theorem ucvtfSx_sme (P : Platform) (A : Abstract) (hA : FixedToFP64_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfSxSme
      (fpFields2 d n) (.ucvtfSX d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfSxSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfSxSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfSxSme_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := ucvtfSxSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfSxSme_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `SCVTF Sd, Wn` under the profile `sme`. -/
def scvtfSwSme : Footprint := isla_trace% "tests/isla/sme/scvtf-sw"

isla_nodes scvtfSwSme

set_option maxRecDepth 100000 in
theorem scvtfSwSme_n0 : scvtfSwSme.trace = scvtfSwSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx scvtfSwSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `scvtfSwSme` ends in `exec`'s state. -/
theorem scvtfSwSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwSme.ctx σ u)
    (h : scvtfSwSme.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32ConvertI32S (s.x n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP32_32Eq at hA
    have hA0 := hA 0
    simp only [UInt32.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [scvtfSwSme_n0, show scvtfSwSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `scvtfSwSme` has a path to an outcome. -/
theorem scvtfSwSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwSme.ctx σ u) :
    ∃ o, scvtfSwSme.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP32_32Eq at hA
    have hA0 := hA 0
    simp only [UInt32.toNat_zero] at hA0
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
      rw [scvtfSwSme_n0, show scvtfSwSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI32S_zero, UInt32.toNat_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `SCVTF Sd, Wn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FixedToFP32_32Eq`. -/
theorem scvtfSw_sme (P : Platform) (A : Abstract) (hA : FixedToFP32_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] scvtfSwSme
      (fpFields2 d n) (.scvtfSW d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, scvtfSwSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := scvtfSwSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := scvtfSwSme_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := scvtfSwSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => scvtfSwSme_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZU Xd, Sn` under the profile `sme`. -/
def fcvtzuXsSme : Footprint := isla_trace% "tests/isla/sme/fcvtzu-xs"

isla_nodes fcvtzuXsSme

set_option maxRecDepth 100000 in
theorem fcvtzuXsSme_n0 : fcvtzuXsSme.trace = fcvtzuXsSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzuXsSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzuXsSme` ends in `exec`'s state. -/
theorem fcvtzuXsSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsSme.ctx σ u)
    (h : fcvtzuXsSme.Run P .el1 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzuXsSme_n0, show fcvtzuXsSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzuXsSme` has a path to `exec`'s state. -/
theorem fcvtzuXsSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsSme.ctx σ u) :
    fcvtzuXsSme.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293))) A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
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
      rw [fcvtzuXsSme_n0, show fcvtzuXsSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZU Xd, Sn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPToFixed32_64Eq`. -/
theorem fcvtzuXs_sme (P : Platform) (A : Abstract) (hA : FPToFixed32_64Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcvtzuXsSme
      (fpFields2 d n) (.fcvtzuXS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzuXsSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzuXsSme.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzuXsSme_bwd hA hc⟩, fun o h => ⟨_, fcvtzuXsSme_fwd hA hc h, by frame_end⟩⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZS Wd, Sn` under the profile `sme`. -/
def fcvtzsWsSme : Footprint := isla_trace% "tests/isla/sme/fcvtzs-ws"

isla_nodes fcvtzsWsSme

set_option maxRecDepth 100000 in
theorem fcvtzsWsSme_n0 : fcvtzsWsSme.trace = fcvtzsWsSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzsWsSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzsWsSme` ends in `exec`'s state. -/
theorem fcvtzsWsSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsSme.ctx σ u)
    (h : fcvtzsWsSme.Run P .el1 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzsWsSme_n0, show fcvtzsWsSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzsWsSme` has a path to `exec`'s state. -/
theorem fcvtzsWsSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsSme.ctx σ u) :
    fcvtzsWsSme.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292))) A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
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
      rw [fcvtzsWsSme_n0, show fcvtzsWsSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZS Wd, Sn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPToFixed32_32Eq`. -/
theorem fcvtzsWs_sme (P : Platform) (A : Abstract) (hA : FPToFixed32_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcvtzsWsSme
      (fpFields2 d n) (.fcvtzsWS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzsWsSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzsWsSme.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzsWsSme_bwd hA hc⟩, fun o h => ⟨_, fcvtzsWsSme_fwd hA hc h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.ucvtfSx_sme
#print axioms TestSupport.A64.Isla.scvtfSw_sme
#print axioms TestSupport.A64.Isla.fcvtzuXs_sme
#print axioms TestSupport.A64.Isla.fcvtzsWs_sme
