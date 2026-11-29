module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `FADD Sd, Sn, Sm`, `FSUB Sd, Sn, Sm`,
`FSQRT Sd, Sn`, `FRINTN Sd, Sn`, and `FCMP Sn, Sm` of `LeanExe/A64/Machine.lean`, from the traces of
`tests/isla/kvm` under the profile `kvm` with the arguments `fp` of `tests/isla/traces.sh`.  The
module holds these theorems of the former `FloatS.lean`, which the modules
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
/-- The footprint of `FADD Sd, Sn, Sm` under the profile `kvm`. -/
def faddSKvm : Footprint := isla_trace% "tests/isla/kvm/fadd-s"

isla_nodes faddSKvm

set_option maxRecDepth 100000 in
theorem faddSKvm_n0 : faddSKvm.trace = faddSKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx faddSKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `faddSKvm` ends in `exec`'s state. -/
theorem faddSKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPAdd32Eq A) (hσ : faddSKvm.ctx σ u)
    (h : faddSKvm.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Add (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAdd32Eq at hA
    unfold Footprint.Run at h
    rw [faddSKvm_n0, show faddSKvm.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `faddSKvm` has a path to an outcome. -/
theorem faddSKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPAdd32Eq A) (hσ : faddSKvm.ctx σ u) :
    ∃ o, faddSKvm.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAdd32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [faddSKvm_n0, show faddSKvm.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FADD Sd, Sn, Sm` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPAdd32Eq`. -/
theorem faddS_kvm (P : Platform) (A : Abstract) (hA : FPAdd32Eq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] faddSKvm
      (fpFields3 d n m) (.faddS d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, faddSKvm, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := faddSKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := faddSKvm_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := faddSKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => faddSKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSUB Sd, Sn, Sm` under the profile `kvm`. -/
def fsubSKvm : Footprint := isla_trace% "tests/isla/kvm/fsub-s"

isla_nodes fsubSKvm

set_option maxRecDepth 100000 in
theorem fsubSKvm_n0 : fsubSKvm.trace = fsubSKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsubSKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsubSKvm` ends in `exec`'s state. -/
theorem fsubSKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSub32Eq A) (hσ : fsubSKvm.ctx σ u)
    (h : fsubSKvm.Run P .el1 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Sub (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSub32Eq at hA
    unfold Footprint.Run at h
    rw [fsubSKvm_n0, show fsubSKvm.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsubSKvm` has a path to an outcome. -/
theorem fsubSKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPSub32Eq A) (hσ : fsubSKvm.ctx σ u) :
    ∃ o, fsubSKvm.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSub32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsubSKvm_n0, show fsubSKvm.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSUB Sd, Sn, Sm` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPSub32Eq`. -/
theorem fsubS_kvm (P : Platform) (A : Abstract) (hA : FPSub32Eq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsubSKvm
      (fpFields3 d n m) (.fsubS d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsubSKvm, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsubSKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsubSKvm_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsubSKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsubSKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSQRT Sd, Sn` under the profile `kvm`. -/
def fsqrtSKvm : Footprint := isla_trace% "tests/isla/kvm/fsqrt-s"

isla_nodes fsqrtSKvm

set_option maxRecDepth 100000 in
theorem fsqrtSKvm_n0 : fsqrtSKvm.trace = fsqrtSKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsqrtSKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsqrtSKvm` ends in `exec`'s state. -/
theorem fsqrtSKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSqrt32Eq A) (hσ : fsqrtSKvm.ctx σ u)
    (h : fsqrtSKvm.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Sqrt (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    unfold Footprint.Run at h
    rw [fsqrtSKvm_n0, show fsqrtSKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsqrtSKvm` has a path to an outcome. -/
theorem fsqrtSKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPSqrt32Eq A) (hσ : fsqrtSKvm.ctx σ u) :
    ∃ o, fsqrtSKvm.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsqrtSKvm_n0, show fsqrtSKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSQRT Sd, Sn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPSqrt32Eq`. -/
theorem fsqrtS_kvm (P : Platform) (A : Abstract) (hA : FPSqrt32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsqrtSKvm
      (fpFields2 d n) (.fsqrtS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsqrtSKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsqrtSKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsqrtSKvm_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsqrtSKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsqrtSKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FRINTN Sd, Sn` under the profile `kvm`. -/
def frintnSKvm : Footprint := isla_trace% "tests/isla/kvm/frintn-s"

isla_nodes frintnSKvm

set_option maxRecDepth 100000 in
theorem frintnSKvm_n0 : frintnSKvm.trace = frintnSKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx frintnSKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `frintnSKvm` ends in `exec`'s state. -/
theorem frintnSKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPRoundInt32Eq A) (hσ : frintnSKvm.ctx σ u)
    (h : frintnSKvm.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Nearest (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    unfold Footprint.Run at h
    rw [frintnSKvm_n0, show frintnSKvm.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `frintnSKvm` has a path to an outcome. -/
theorem frintnSKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPRoundInt32Eq A) (hσ : frintnSKvm.ctx σ u) :
    ∃ o, frintnSKvm.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [frintnSKvm_n0, show frintnSKvm.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FRINTN Sd, Sn` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPRoundInt32Eq`. -/
theorem frintnS_kvm (P : Platform) (A : Abstract) (hA : FPRoundInt32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] frintnSKvm
      (fpFields2 d n) (.frintnS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, frintnSKvm, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := frintnSKvm.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := frintnSKvm_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := frintnSKvm_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => frintnSKvm_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCMP Sn, Sm` under the profile `kvm`. -/
def fcmpSKvm : Footprint := isla_trace% "tests/isla/kvm/fcmp-s"

isla_nodes fcmpSKvm

set_option maxRecDepth 100000 in
theorem fcmpSKvm_n0 : fcmpSKvm.trace = fcmpSKvm.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcmpSKvm .el1 (kvm.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcmpSKvm` ends in `exec`'s state. -/
theorem fcmpSKvm_fwd {P : Platform} {A : Abstract} {u : Unknown} {n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPCompare32Eq A) (hσ : fcmpSKvm.ctx σ u)
    (h : fcmpSKvm.Run P .el1 (fcmpFields n m) s σ o A) :
    o = .done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272)) := by
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    unfold Footprint.Run at h
    rw [fcmpSKvm_n0, show fcmpSKvm.vars (fcmpFields n m) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals flags32_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcmpSKvm` has a path to `exec`'s state. -/
theorem fcmpSKvm_bwd {P : Platform} {A : Abstract} {u : Unknown} {n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPCompare32Eq A) (hσ : fcmpSKvm.ctx σ u) :
    fcmpSKvm.Run P .el1 (fcmpFields n m) s σ
      (.done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272))) A := by
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    all_goals
      unfold Footprint.Run
      rw [fcmpSKvm_n0, show fcmpSKvm.vars (fcmpFields n m) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; flags32_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, fcmpNZCV32_lt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCMP Sn, Sm` under `kvm` agrees with `exec` for every register number and every
state, where `A` satisfies `FPCompare32Eq`. -/
theorem fcmpS_kvm (P : Platform) (A : Abstract) (hA : FPCompare32Eq A)
    (u : Unknown) (n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (kvm.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcmpSKvm
      (fcmpFields n m) (.fcmpS n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcmpSKvm, fcmpFields, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcmpSKvm.ctx_of σ u hσ
      exact ⟨⟨_, fcmpSKvm_bwd hA hc⟩, fun o h => ⟨_, fcmpSKvm_fwd hA hc h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.faddS_kvm
#print axioms TestSupport.A64.Isla.fsubS_kvm
#print axioms TestSupport.A64.Isla.fsqrtS_kvm
#print axioms TestSupport.A64.Isla.frintnS_kvm
#print axioms TestSupport.A64.Isla.fcmpS_kvm
