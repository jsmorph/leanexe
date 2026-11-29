module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `FMUL Sd, Sn, Sm` and `FDIV Sd, Sn, Sm` of
`LeanExe/A64/Machine.lean`, from the traces of `tests/isla/linux-vhe`, those of a Linux process at
EL0 under the host's kernel, with the stack pointer `.el0` and the profile `linux u` of
`LeanExe/A64/Isla/Linux.lean`, for every `u` with `u.Holds .vhe`, Linux's values of the bits that
the reset constraints fix: among them `FPEN` 0b11 and `ZEN` 0b01 of `CPTR_EL2`, `TFP` of `CPTR_EL3`
clear, and the LEN field of `ZCR_EL2` 0.  Their lemmas follow those of `FloatSKvmMulDiv.lean`, with
the premise's bits among the facts of the walk.  The module holds these theorems of the former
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
/-- The footprint of `FMUL Sd, Sn, Sm` of a Linux process at EL0 under the host's kernel. -/
def fmulSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fmul-s"

isla_nodes fmulSVhe

set_option maxRecDepth 100000 in
theorem fmulSVhe_n0 : fmulSVhe.trace = fmulSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmulSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmulSVhe` ends in `exec`'s state. -/
theorem fmulSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPMul32Eq A) (hσ : fmulSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fmulSVhe.Run P .el0 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Mul (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPMul32Eq at hA
    unfold Footprint.Run at h
    rw [fmulSVhe_n0, show fmulSVhe.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmulSVhe` has a path to an outcome. -/
theorem fmulSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPMul32Eq A) (hσ : fmulSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fmulSVhe.Run P .el0 (fpFields3 d n m) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPMul32Eq at hA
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
      rw [fmulSVhe_n0, show fmulSVhe.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMUL Sd, Sn, Sm` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPMul32Eq`. -/
theorem fmulS_vhe (P : Platform) (A : Abstract) (hA : FPMul32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n m : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fmulSVhe
      (fpFields3 d n m) (.fmulS d n m) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmulSVhe, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmulSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmulSVhe_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := fmulSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fmulSVhe_fwd hA hc hu h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FDIV Sd, Sn, Sm` of a Linux process at EL0 under the host's kernel. -/
def fdivSVhe : Footprint := isla_trace% "tests/isla/linux-vhe/fdiv-s"

isla_nodes fdivSVhe

set_option maxRecDepth 100000 in
theorem fdivSVhe_n0 : fdivSVhe.trace = fdivSVhe.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fdivSVhe .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fdivSVhe` ends in `exec`'s state. -/
theorem fdivSVhe_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPDiv32Eq A) (hσ : fdivSVhe.ctx σ u) (hu : u.Holds .vhe)
    (h : fdivSVhe.Run P .el0 (fpFields3 d n m) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Div (s.dregs n).toUInt32 (s.dregs m).toUInt32).toUInt64 with
        pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDiv32Eq at hA
    unfold Footprint.Run at h
    rw [fdivSVhe_n0, show fdivSVhe.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fdivSVhe` has a path to an outcome. -/
theorem fdivSVhe_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPDiv32Eq A) (hσ : fdivSVhe.ctx σ u) (hu : u.Holds .vhe) :
    ∃ o, fdivSVhe.Run P .el0 (fpFields3 d n m) s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPDiv32Eq at hA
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
      rw [fdivSVhe_n0, show fdivSVhe.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, h1, h2, h3, h4, f1, f2, f3, f4, f5, len_min]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FDIV Sd, Sn, Sm` at EL0 under the host's kernel agrees with `exec` for every
register number and every state, where `A` satisfies `FPDiv32Eq`. -/
theorem fdivS_vhe (P : Platform) (A : Abstract) (hA : FPDiv32Eq A)
    (u : LinuxUnknown) (hu : u.Holds .vhe) (d n m : Fin 32) (s : State) :
    AgreesAll P .el0 A (linux u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fdivSVhe
      (fpFields3 d n m) (.fdivS d n m) s := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_vhe hu
  obtain ⟨f1, f2, f3, f4, f5⟩ := holds_vhe_fp hu
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fdivSVhe, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fdivSVhe.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fdivSVhe_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc hu
      obtain ⟨σ', rfl, -⟩ := fdivSVhe_fwd hA hc hu ho
      exact ⟨⟨σ', ho⟩, fun o h => fdivSVhe_fwd hA hc hu h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmulS_vhe
#print axioms TestSupport.A64.Isla.fdivS_vhe
