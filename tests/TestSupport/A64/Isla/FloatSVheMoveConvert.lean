module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll`, or of `Agrees` for `FMOV Wd, Sn`, for the single-precision forms
`FMOV Sd, Wn`, `FMOV Wd, Sn`, `UCVTF Sd, Xn`, `SCVTF Sd, Wn`, `FCVTZU Xd, Sn`, and `FCVTZS Wd, Sn`
of `LeanExe/A64/Machine.lean`, from the traces of `tests/isla/linux-vhe`, those of a Linux process
at EL0 under the host's kernel, with the stack pointer `.el0` and the profile `linux u` of
`LeanExe/A64/Isla/Linux.lean`, for every `u` with `u.Holds .vhe`, Linux's values of the bits that
the reset constraints fix: among them `FPEN` 0b11 and `ZEN` 0b01 of `CPTR_EL2`, `TFP` of `CPTR_EL3`
clear, and the LEN field of `ZCR_EL2` 0.  Their lemmas follow those of `FloatSKvmMoveConvert.lean`,
with the premise's bits among the facts of the walk.  The module holds these theorems of the former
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
/-- The footprint of `FMOV Sd, Wn` of a Linux process at EL0 under the host's kernel. -/
def fmovSwVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fmov-sw"

isla_nodes fmovSwVhe

set_option maxRecDepth 100000 in
theorem fmovSwVhe_n0 : fmovSwVhe.trace = fmovSwVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovSwVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovSwVhe` ends in `exec`'s state. -/
theorem fmovSwVhe_fwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovSwVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fmovSwVhe.Run P .el0 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n).toUInt32.toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovSwVhe_n0, show fmovSwVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovSwVhe` has a path to an outcome. -/
theorem fmovSwVhe_bwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovSwVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fmovSwVhe.Run P .el0 (fpFields2 d n) s σ o := by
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
      rw [fmovSwVhe_n0, show fmovSwVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Sd, Wn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state. -/
theorem fmovSw_vhe (P : Platform)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 noAbstract (linux u) ["SEE", "__BranchTaken", "_Z"] fmovSwVhe
      (fpFields2 d n) (.fmovSW d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovSwVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovSwVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovSwVhe_bwd (P := P) (d := d) (n := n) (s := s) hc hu
      obtain ⟨σ', rfl, -⟩ := fmovSwVhe_fwd hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovSwVhe_fwd hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Wd, Sn` of a Linux process at EL0 under the host's kernel. -/
def fmovWsVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fmov-ws"

isla_nodes fmovWsVhe

set_option maxRecDepth 100000 in
theorem fmovWsVhe_n0 : fmovWsVhe.trace = fmovWsVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovWsVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovWsVhe` ends in `exec`'s state. -/
theorem fmovWsVhe_fwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovWsVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fmovWsVhe.Run P .el0 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovWsVhe_n0, show fmovWsVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovWsVhe` has a path to `exec`'s state. -/
theorem fmovWsVhe_bwd {P : Platform} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovWsVhe.ctx σ u) (hu : u.Holds .vhe) :
    fmovWsVhe.Run P .el0 (fpFields2 d n) s σ
      (.done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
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
      rw [fmovWsVhe_n0, show fmovWsVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Wd, Sn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state. -/
theorem fmovWs_vhe (P : Platform) (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    Agrees P .el0 (linux u) ["SEE", "__BranchTaken"] fmovWsVhe (fpFields2 d n) (.fmovWS d n)
      s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovWsVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovWsVhe.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovWsVhe_fwd hc hu h, fun h => h ▸ fmovWsVhe_bwd hc hu⟩, by frame_end⟩

set_option maxRecDepth 100000 in
/-- The footprint of `UCVTF Sd, Xn` of a Linux process at EL0 under the host's kernel. -/
def ucvtfSxVhe : Footprint := isla_trace% "tests/isla/linux-vhe/ucvtf-sx"

isla_nodes ucvtfSxVhe

set_option maxRecDepth 100000 in
theorem ucvtfSxVhe_n0 : ucvtfSxVhe.trace = ucvtfSxVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx ucvtfSxVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `ucvtfSxVhe` ends in `exec`'s state. -/
theorem ucvtfSxVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : ucvtfSxVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32ConvertI64U (s.x n)).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP64_32Eq at hA
    have hA0 := hA 0
    simp only [UInt64.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [ucvtfSxVhe_n0, show ucvtfSxVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `ucvtfSxVhe` has a path to an outcome. -/
theorem ucvtfSxVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP64_32Eq A) (hσ : ucvtfSxVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, ucvtfSxVhe.Run P .el0 (fpFields2 d n) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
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
      rw [ucvtfSxVhe_n0, show ucvtfSxVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI64U_zero, UInt32.toNat_zero, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `UCVTF Sd, Xn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state, where `A` satisfies `FixedToFP64_32Eq`. -/
theorem ucvtfSx_vhe (P : Platform) (A : Abstract) (hA : FixedToFP64_32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] ucvtfSxVhe
      (fpFields2 d n) (.ucvtfSX d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, ucvtfSxVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := ucvtfSxVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := ucvtfSxVhe_bwd (P := P) (d := d) (n := n) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := ucvtfSxVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => ucvtfSxVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `SCVTF Sd, Wn` of a Linux process at EL0 under the host's kernel. -/
def scvtfSwVhe : Footprint := isla_trace% "tests/isla/linux-vhe/scvtf-sw"

isla_nodes scvtfSwVhe

set_option maxRecDepth 100000 in
theorem scvtfSwVhe_n0 : scvtfSwVhe.trace = scvtfSwVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx scvtfSwVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `scvtfSwVhe` ends in `exec`'s state. -/
theorem scvtfSwVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : scvtfSwVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32ConvertI32S (s.x n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FixedToFP32_32Eq at hA
    have hA0 := hA 0
    simp only [UInt32.toNat_zero] at hA0
    unfold Footprint.Run at h
    rw [scvtfSwVhe_n0, show scvtfSwVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `scvtfSwVhe` has a path to an outcome. -/
theorem scvtfSwVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FixedToFP32_32Eq A) (hσ : scvtfSwVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, scvtfSwVhe.Run P .el0 (fpFields2 d n) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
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
      rw [scvtfSwVhe_n0, show scvtfSwVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hA0, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hA0, hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32, f32ConvertI32S_zero, UInt32.toNat_zero, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `SCVTF Sd, Wn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state, where `A` satisfies `FixedToFP32_32Eq`. -/
theorem scvtfSw_vhe (P : Platform) (A : Abstract) (hA : FixedToFP32_32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] scvtfSwVhe
      (fpFields2 d n) (.scvtfSW d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, scvtfSwVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := scvtfSwVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := scvtfSwVhe_bwd (P := P) (d := d) (n := n) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := scvtfSwVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => scvtfSwVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZU Xd, Sn` of a Linux process at EL0 under the host's kernel. -/
def fcvtzuXsVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fcvtzu-xs"

isla_nodes fcvtzuXsVhe

set_option maxRecDepth 100000 in
theorem fcvtzuXsVhe_n0 : fcvtzuXsVhe.trace = fcvtzuXsVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzuXsVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzuXsVhe` ends in `exec`'s state. -/
theorem fcvtzuXsVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fcvtzuXsVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293)) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzuXsVhe_n0, show fcvtzuXsVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzuXsVhe` has a path to `exec`'s state. -/
theorem fcvtzuXsVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_64Eq A) (hσ : fcvtzuXsVhe.ctx σ u) (hu : u.Holds .vhe) :
    fcvtzuXsVhe.Run P .el0 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i64TruncSatF32U (s.dregs n).toUInt32) with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 293))) A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_64Eq at hA
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fcvtzuXsVhe_n0, show fcvtzuXsVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZU Xd, Sn` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPToFixed32_64Eq`. -/
theorem fcvtzuXs_vhe (P : Platform) (A : Abstract) (hA : FPToFixed32_64Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "FPSR"] fcvtzuXsVhe
      (fpFields2 d n) (.fcvtzuXS d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzuXsVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzuXsVhe.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzuXsVhe_bwd hA hc hu⟩, fun o h => ⟨_, fcvtzuXsVhe_fwd hA hc hu h, by frame_end⟩⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCVTZS Wd, Sn` of a Linux process at EL0 under the host's kernel. -/
def fcvtzsWsVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fcvtzs-ws"

isla_nodes fcvtzsWsVhe

set_option maxRecDepth 100000 in
theorem fcvtzsWsVhe_n0 : fcvtzsWsVhe.trace = fcvtzsWsVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcvtzsWsVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcvtzsWsVhe` ends in `exec`'s state. -/
theorem fcvtzsWsVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fcvtzsWsVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    o = .done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292)) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
    unfold Footprint.Run at h
    rw [fcvtzsWsVhe_n0, show fcvtzsWsVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcvtzsWsVhe` has a path to `exec`'s state. -/
theorem fcvtzsWsVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPToFixed32_32Eq A) (hσ : fcvtzsWsVhe.ctx σ u) (hu : u.Holds .vhe) :
    fcvtzsWsVhe.Run P .el0 (fpFields2 d n) s σ
      (.done { s.setX d (Wasm.i32TruncSatF32S (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 292))) A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPToFixed32_32Eq at hA
    by_cases h0 : d.val = 31
    rotate_left
    rotate_left
    all_goals
      unfold Footprint.Run
      rw [fcvtzsWsVhe_n0, show fcvtzsWsVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCVTZS Wd, Sn` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPToFixed32_32Eq`. -/
theorem fcvtzsWs_vhe (P : Platform) (A : Abstract) (hA : FPToFixed32_32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "FPSR"] fcvtzsWsVhe
      (fpFields2 d n) (.fcvtzsWS d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcvtzsWsVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcvtzsWsVhe.ctx_of σ u hσ
      exact ⟨⟨_, fcvtzsWsVhe_bwd hA hc hu⟩, fun o h => ⟨_, fcvtzsWsVhe_fwd hA hc hu h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovSw_vhe
#print axioms TestSupport.A64.Isla.fmovWs_vhe
#print axioms TestSupport.A64.Isla.ucvtfSx_vhe
#print axioms TestSupport.A64.Isla.scvtfSw_vhe
#print axioms TestSupport.A64.Isla.fcvtzuXs_vhe
#print axioms TestSupport.A64.Isla.fcvtzsWs_vhe
