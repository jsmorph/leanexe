module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll`, or of `Agrees` for `FMOV Wd, Sn`, for the single-precision forms
`FMOV Sd, Wn`, `FMOV Wd, Sn`, `UCVTF Sd, Xn`, `SCVTF Sd, Wn`, `FCVTZU Xd, Sn`, and `FCVTZS Wd, Sn`
of `LeanExe/A64/Machine.lean`, from the traces of `tests/isla/kvm` under the profile `kvm` with the
arguments `fp` of `tests/isla/traces.sh`.  The module holds these theorems of the former
`FloatS.lean`, which the modules `FloatS<profile><group>.lean`, for the profiles `Tcg`, `Kvm`, and
`Vhe` and the groups `Arith`, `MulDiv`, and `MoveConvert`, hold by profile and operation, so that
the check elaborates them at once.  The rest of this text describes the forms of all nine modules.
Each theorem holds for every value of every register field, register 31 included, and every state.
A form reads the low 32 bits of its D registers, which the traces extract from the elements of `_Z`,
and writes its result zero-extended, so the walks add `low32_eq` and `ofNat_u32` to the rules of
`LeanExe/A64/Isla/Float.lean`.  `FMOV Sd, Wn`, `UCVTF Sd, Xn`, and `SCVTF Sd, Wn` write the D
register with a width of 32 bits, and their walks add `rwchain_eq`, `ofNat_and32_or`, and
`ofNat_and32`.  The arithmetic forms, `FRINTN`, the conversions, and `FCMP` call an abstract 32-bit
wrapper of Arm's function, or `FPCompare` itself, and their theorems take its equation as a
hypothesis on the meanings `A` and list FPSR among the changed registers.  The forms that write a D
register leave `V_set`'s choice above bit 127, so their theorems list `_Z`, and `FMOV Wd`, `FCVTZU`,
`FCVTZS`, and `FCMP` have one outcome.  The case splits of each backward lemma follow the conditions
on the fields that the trace tests, which are those of the double-precision form of the same shape.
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
/-- The footprint of `FMOV Sd, Wn` under the profile `kvm`. -/
def fmovSwKvm : Footprint := isla_trace% "tests/isla/kvm/fmov-sw"

isla_nodes fmovSwKvm

set_option maxRecDepth 100000 in
theorem fmovSwKvm_n0 : fmovSwKvm.trace = fmovSwKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovSwKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovSwKvm` ends in `exec`'s state. -/
theorem fmovSwKvm_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovSwKvm.ctx σ u)
    (h : fmovSwKvm.Run P .el1 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n).toUInt32.toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovSwKvm_n0, show fmovSwKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovSwKvm` has a path to an outcome. -/
theorem fmovSwKvm_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovSwKvm.ctx σ u) :
    ∃ o, fmovSwKvm.Run P .el1 (fpFields2 d n) s σ o := by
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
      rw [fmovSwKvm_n0, show fmovSwKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Sd, Wn` under `kvm` agrees with `exec` for every register number and every
state. -/
theorem fmovSw_kvm (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 noAbstract (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z"] fmovSwKvm
      (fpFields2 d n) (.fmovSW d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovSwKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovSwKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovSwKvm_bwd (P := P) (d := d) (n := n) (s := s) hc
      obtain ⟨σ', rfl, -⟩ := fmovSwKvm_fwd hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovSwKvm_fwd hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Wd, Sn` under the profile `kvm`. -/
def fmovWsKvm : Footprint := isla_trace% "tests/isla/kvm/fmov-ws"

isla_nodes fmovWsKvm

set_option maxRecDepth 100000 in
theorem fmovWsKvm_n0 : fmovWsKvm.trace = fmovWsKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovWsKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovWsKvm` ends in `exec`'s state. -/
theorem fmovWsKvm_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovWsKvm.ctx σ u)
    (h : fmovWsKvm.Run P .el1 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovWsKvm_n0, show fmovWsKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovWsKvm` has a path to `exec`'s state. -/
theorem fmovWsKvm_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovWsKvm.ctx σ u) :
    fmovWsKvm.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295))) := by
  without_info
    have := d.isLt
    have := n.isLt
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fmovWsKvm_n0, show fmovWsKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Wd, Sn` under `kvm` agrees with `exec` for every register number and every
state. -/
theorem fmovWs_kvm (P : Platform) (u : Unknown) (d n : Fin 32) (s : State) :
    Agrees P .el1 (kvm.sys .fp u) ["SEE", "__BranchTaken"] fmovWsKvm (fpFields2 d n) (.fmovWS d n)
      s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovWsKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovWsKvm.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovWsKvm_fwd hc h, fun h => h ▸ fmovWsKvm_bwd hc⟩, by frame_end⟩

set_option maxRecDepth 100000 in
/-- The footprint of `UCVTF Sd, Xn` under the profile `kvm`. -/
def ucvtfSxKvm : Footprint := isla_trace% "tests/isla/kvm/ucvtf-sx"

isla_nodes ucvtfSxKvm

set_option maxRecDepth 100000 in
theorem ucvtfSxKvm_n0 : ucvtfSxKvm.trace = ucvtfSxKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfSxKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfSxKvm` ends in `exec`'s state. -/
theorem ucvtfSxKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxKvm.ctx σ u)
    (h : ucvtfSxKvm.Run P .el1 (fpFields2 d n) s σ o A) :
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
    rw [ucvtfSxKvm_n0, show ucvtfSxKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfSxKvm` has a path to an outcome. -/
theorem ucvtfSxKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxKvm.ctx σ u) :
    ∃ o, ucvtfSxKvm.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP64_32Eq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    by_cases h0 : n.val = 31
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [ucvtfSxKvm_n0, show ucvtfSxKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI64U_zero, UInt32.toNat_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Sd, Xn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FixedToFP64_32Eq`. -/
theorem ucvtfSx_kvm (P : Platform) (A : Abstract) (hA : FixedToFP64_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfSxKvm
      (fpFields2 d n) (.ucvtfSX d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfSxKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfSxKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfSxKvm_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := ucvtfSxKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfSxKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `SCVTF Sd, Wn` under the profile `kvm`. -/
def scvtfSwKvm : Footprint := isla_trace% "tests/isla/kvm/scvtf-sw"

isla_nodes scvtfSwKvm

set_option maxRecDepth 100000 in
theorem scvtfSwKvm_n0 : scvtfSwKvm.trace = scvtfSwKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx scvtfSwKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `scvtfSwKvm` ends in `exec`'s state. -/
theorem scvtfSwKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwKvm.ctx σ u)
    (h : scvtfSwKvm.Run P .el1 (fpFields2 d n) s σ o A) :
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
    rw [scvtfSwKvm_n0, show scvtfSwKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `scvtfSwKvm` has a path to an outcome. -/
theorem scvtfSwKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwKvm.ctx σ u) :
    ∃ o, scvtfSwKvm.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP32_32Eq at hA
    have hA0 := hA 0
    simp only [UInt32.toNat_zero] at hA0
    by_cases h0 : n.val = 31
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [scvtfSwKvm_n0, show scvtfSwKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI32S_zero, UInt32.toNat_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `SCVTF Sd, Wn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FixedToFP32_32Eq`. -/
theorem scvtfSw_kvm (P : Platform) (A : Abstract) (hA : FixedToFP32_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] scvtfSwKvm
      (fpFields2 d n) (.scvtfSW d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, scvtfSwKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := scvtfSwKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := scvtfSwKvm_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := scvtfSwKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => scvtfSwKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZU Xd, Sn` under the profile `kvm`. -/
def fcvtzuXsKvm : Footprint := isla_trace% "tests/isla/kvm/fcvtzu-xs"

isla_nodes fcvtzuXsKvm

set_option maxRecDepth 100000 in
theorem fcvtzuXsKvm_n0 : fcvtzuXsKvm.trace = fcvtzuXsKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzuXsKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzuXsKvm` ends in `exec`'s state. -/
theorem fcvtzuXsKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsKvm.ctx σ u)
    (h : fcvtzuXsKvm.Run P .el1 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzuXsKvm_n0, show fcvtzuXsKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzuXsKvm` has a path to `exec`'s state. -/
theorem fcvtzuXsKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsKvm.ctx σ u) :
    fcvtzuXsKvm.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293))) A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fcvtzuXsKvm_n0, show fcvtzuXsKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZU Xd, Sn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPToFixed32_64Eq`. -/
theorem fcvtzuXs_kvm (P : Platform) (A : Abstract) (hA : FPToFixed32_64Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcvtzuXsKvm
      (fpFields2 d n) (.fcvtzuXS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzuXsKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzuXsKvm.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzuXsKvm_bwd hA hc⟩, fun o h => ⟨_, fcvtzuXsKvm_fwd hA hc h, by frame_end⟩⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZS Wd, Sn` under the profile `kvm`. -/
def fcvtzsWsKvm : Footprint := isla_trace% "tests/isla/kvm/fcvtzs-ws"

isla_nodes fcvtzsWsKvm

set_option maxRecDepth 100000 in
theorem fcvtzsWsKvm_n0 : fcvtzsWsKvm.trace = fcvtzsWsKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzsWsKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzsWsKvm` ends in `exec`'s state. -/
theorem fcvtzsWsKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsKvm.ctx σ u)
    (h : fcvtzsWsKvm.Run P .el1 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzsWsKvm_n0, show fcvtzsWsKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzsWsKvm` has a path to `exec`'s state. -/
theorem fcvtzsWsKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsKvm.ctx σ u) :
    fcvtzsWsKvm.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292))) A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fcvtzsWsKvm_n0, show fcvtzsWsKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZS Wd, Sn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPToFixed32_32Eq`. -/
theorem fcvtzsWs_kvm (P : Platform) (A : Abstract) (hA : FPToFixed32_32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcvtzsWsKvm
      (fpFields2 d n) (.fcvtzsWS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzsWsKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzsWsKvm.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzsWsKvm_bwd hA hc⟩, fun o h => ⟨_, fcvtzsWsKvm_fwd hA hc h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovSw_kvm
#print axioms TestSupport.A64.Isla.fmovWs_kvm
#print axioms TestSupport.A64.Isla.ucvtfSx_kvm
#print axioms TestSupport.A64.Isla.scvtfSw_kvm
#print axioms TestSupport.A64.Isla.fcvtzuXs_kvm
#print axioms TestSupport.A64.Isla.fcvtzsWs_kvm
