module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `FADD Sd, Sn, Sm`, `FSUB Sd, Sn, Sm`,
`FSQRT Sd, Sn`, `FRINTN Sd, Sn`, and `FCMP Sn, Sm` of `LeanExe/A64/Machine.lean`, from the traces of
`tests/isla/linux-vhe`, those of a Linux process at EL0 under the host's kernel, with the stack
pointer `.el0` and the profile `linux u` of `LeanExe/A64/Isla/Linux.lean`, for every `u` with
`u.Holds .vhe`, Linux's values of the bits that the reset constraints fix: among them `FPEN` 0b11
and `ZEN` 0b01 of `CPTR_EL2`, `TFP` of `CPTR_EL3` clear, and the LEN field of `ZCR_EL2` 0.  Their
lemmas follow those of `FloatSKvmArith.lean`, with the premise's bits among the facts of the walk.
The module holds these theorems of the former `FloatS.lean`, which the modules
`FloatS<profile><group>.lean`, for the profiles `Tcg`, `Kvm`, and `Vhe` and the groups `Arith`,
`MulDiv`, and `MoveConvert`, hold by profile and operation, so that the check elaborates them at
once.  The rest of this text describes the forms of all nine modules.  Each theorem holds for every
value of every register field, register 31 included, and every state.  A form reads the low 32 bits
of its D registers, which the traces extract from the elements of `_Z`, and writes its result
zero-extended, so the walks add `low32_eq` and `ofNat_u32` to the rules of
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
/-- The footprint of `FADD Sd, Sn, Sm` of a Linux process at EL0 under the host's kernel. -/
def faddSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fadd-s"

isla_nodes faddSVhe

set_option maxRecDepth 100000 in
theorem faddSVhe_n0 : faddSVhe.trace = faddSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx faddSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `faddSVhe` ends in `exec`'s state. -/
theorem faddSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPAdd32Eq A) (hσ : faddSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : faddSVhe.Run P .el0 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Add (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAdd32Eq at hA
    unfold Footprint.Run at h
    rw [faddSVhe_n0, show faddSVhe.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `faddSVhe` has a path to an outcome. -/
theorem faddSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPAdd32Eq A) (hσ : faddSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, faddSVhe.Run P .el0 (fpFields3 d n m) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAdd32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [faddSVhe_n0, show faddSVhe.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FADD Sd, Sn, Sm` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPAdd32Eq`. -/
theorem faddS_vhe (P : Platform) (A : Abstract) (hA : FPAdd32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n m : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] faddSVhe
      (fpFields3 d n m) (.faddS d n m) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, faddSVhe, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := faddSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := faddSVhe_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := faddSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => faddSVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSUB Sd, Sn, Sm` of a Linux process at EL0 under the host's kernel. -/
def fsubSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fsub-s"

isla_nodes fsubSVhe

set_option maxRecDepth 100000 in
theorem fsubSVhe_n0 : fsubSVhe.trace = fsubSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsubSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsubSVhe` ends in `exec`'s state. -/
theorem fsubSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSub32Eq A) (hσ : fsubSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fsubSVhe.Run P .el0 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Sub (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSub32Eq at hA
    unfold Footprint.Run at h
    rw [fsubSVhe_n0, show fsubSVhe.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsubSVhe` has a path to an outcome. -/
theorem fsubSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPSub32Eq A) (hσ : fsubSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fsubSVhe.Run P .el0 (fpFields3 d n m) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSub32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsubSVhe_n0, show fsubSVhe.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSUB Sd, Sn, Sm` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPSub32Eq`. -/
theorem fsubS_vhe (P : Platform) (A : Abstract) (hA : FPSub32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n m : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsubSVhe
      (fpFields3 d n m) (.fsubS d n m) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsubSVhe, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsubSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsubSVhe_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := fsubSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fsubSVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSQRT Sd, Sn` of a Linux process at EL0 under the host's kernel. -/
def fsqrtSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fsqrt-s"

isla_nodes fsqrtSVhe

set_option maxRecDepth 100000 in
theorem fsqrtSVhe_n0 : fsqrtSVhe.trace = fsqrtSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsqrtSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsqrtSVhe` ends in `exec`'s state. -/
theorem fsqrtSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSqrt32Eq A) (hσ : fsqrtSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fsqrtSVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Sqrt (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    unfold Footprint.Run at h
    rw [fsqrtSVhe_n0, show fsqrtSVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsqrtSVhe` has a path to an outcome. -/
theorem fsqrtSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPSqrt32Eq A) (hσ : fsqrtSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fsqrtSVhe.Run P .el0 (fpFields2 d n) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsqrtSVhe_n0, show fsqrtSVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSQRT Sd, Sn` at EL0 under the host's kernel agrees with `exec` for every register
number and every state, where `A` satisfies `FPSqrt32Eq`. -/
theorem fsqrtS_vhe (P : Platform) (A : Abstract) (hA : FPSqrt32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsqrtSVhe
      (fpFields2 d n) (.fsqrtS d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsqrtSVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsqrtSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsqrtSVhe_bwd (P := P) (d := d) (n := n) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := fsqrtSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fsqrtSVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FRINTN Sd, Sn` of a Linux process at EL0 under the host's kernel. -/
def frintnSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/frintn-s"

isla_nodes frintnSVhe

set_option maxRecDepth 100000 in
theorem frintnSVhe_n0 : frintnSVhe.trace = frintnSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx frintnSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `frintnSVhe` ends in `exec`'s state. -/
theorem frintnSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPRoundInt32Eq A) (hσ : frintnSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : frintnSVhe.Run P .el0 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Nearest (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    unfold Footprint.Run at h
    rw [frintnSVhe_n0, show frintnSVhe.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `frintnSVhe` has a path to an outcome. -/
theorem frintnSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPRoundInt32Eq A) (hσ : frintnSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, frintnSVhe.Run P .el0 (fpFields2 d n) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [frintnSVhe_n0, show frintnSVhe.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FRINTN Sd, Sn` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPRoundInt32Eq`. -/
theorem frintnS_vhe (P : Platform) (A : Abstract) (hA : FPRoundInt32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] frintnSVhe
      (fpFields2 d n) (.frintnS d n) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, frintnSVhe, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := frintnSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := frintnSVhe_bwd (P := P) (d := d) (n := n) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := frintnSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => frintnSVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCMP Sn, Sm` of a Linux process at EL0 under the host's kernel. -/
def fcmpSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fcmp-s"

isla_nodes fcmpSVhe

set_option maxRecDepth 100000 in
theorem fcmpSVhe_n0 : fcmpSVhe.trace = fcmpSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcmpSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcmpSVhe` ends in `exec`'s state. -/
theorem fcmpSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPCompare32Eq A) (hσ : fcmpSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fcmpSVhe.Run P .el0 (fcmpFields n m) s σ o A) :
    o = .done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272)) := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    unfold Footprint.Run at h
    rw [fcmpSVhe_n0, show fcmpSVhe.vars (fcmpFields n m) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals flags32_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcmpSVhe` has a path to `exec`'s state. -/
theorem fcmpSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPCompare32Eq A) (hσ : fcmpSVhe.ctx σ u) (hu : u.Holds .vhe) :
    fcmpSVhe.Run P .el0 (fcmpFields n m) s σ
      (.done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272))) A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    all_goals
      unfold Footprint.Run
      rw [fcmpSVhe_n0, show fcmpSVhe.vars (fcmpFields n m) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | (apply Eq.symm; flags32_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, fcmpNZCV32_lt, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCMP Sn, Sm` at EL0 under the host's kernel agrees with `exec` for every register
number and every state, where `A` satisfies `FPCompare32Eq`. -/
theorem fcmpS_vhe (P : Platform) (A : Abstract) (hA : FPCompare32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (n m : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "FPSR"] fcmpSVhe
      (fcmpFields n m) (.fcmpS n m) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcmpSVhe, fcmpFields, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcmpSVhe.ctx_of σ u hσ
      exact ⟨⟨_, fcmpSVhe_bwd hA hc hu⟩, fun o h => ⟨_, fcmpSVhe_fwd hA hc hu h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.faddS_vhe
#print axioms TestSupport.A64.Isla.fsubS_vhe
#print axioms TestSupport.A64.Isla.fsqrtS_vhe
#print axioms TestSupport.A64.Isla.frintnS_vhe
#print axioms TestSupport.A64.Isla.fcmpS_vhe
