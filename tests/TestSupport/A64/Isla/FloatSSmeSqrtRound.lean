module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `FSQRT Sd, Sn` and `FRINTN Sd, Sn` of
`LeanExe/A64/Machine.lean`, from the traces of `tests/isla/sme` under the profile `sme` with the
arguments `fp` of `tests/isla/traces.sh`.  The module holds these theorems of the former
`FloatSSme.lean`, which the modules `FloatSSme<group>.lean`, for the groups `Move`, `Arith`,
`SqrtRound`, `Mul`, `Div`, and `Convert`, hold by operation, so that the check elaborates them at
once.  The rest of this text describes the forms of all six modules.  Each theorem holds for every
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
/-- The footprint of `FSQRT Sd, Sn` under the profile `sme`. -/
def fsqrtSSme : Footprint := isla_trace% "tests/isla/sme/fsqrt-s"

isla_nodes fsqrtSSme

set_option maxRecDepth 100000 in
theorem fsqrtSSme_n0 : fsqrtSSme.trace = fsqrtSSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsqrtSSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsqrtSSme` ends in `exec`'s state. -/
theorem fsqrtSSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSqrt32Eq A) (hσ : fsqrtSSme.ctx σ u)
    (h : fsqrtSSme.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Sqrt (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    unfold Footprint.Run at h
    rw [fsqrtSSme_n0, show fsqrtSSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsqrtSSme` has a path to an outcome. -/
theorem fsqrtSSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPSqrt32Eq A) (hσ : fsqrtSSme.ctx σ u) :
    ∃ o, fsqrtSSme.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPSqrt32Eq at hA
    by_cases h0 : u.sm.toNat = 1
    by_cases h1 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h2 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [fsqrtSSme_n0, show fsqrtSSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSQRT Sd, Sn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPSqrt32Eq`. -/
theorem fsqrtS_sme (P : Platform) (A : Abstract) (hA : FPSqrt32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsqrtSSme
      (fpFields2 d n) (.fsqrtS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsqrtSSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsqrtSSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsqrtSSme_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsqrtSSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsqrtSSme_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FRINTN Sd, Sn` under the profile `sme`. -/
def frintnSSme : Footprint := isla_trace% "tests/isla/sme/frintn-s"

isla_nodes frintnSSme

set_option maxRecDepth 100000 in
theorem frintnSSme_n0 : frintnSSme.trace = frintnSSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx frintnSSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `frintnSSme` ends in `exec`'s state. -/
theorem frintnSSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPRoundInt32Eq A) (hσ : frintnSSme.ctx σ u)
    (h : frintnSSme.Run P .el1 (fpFields2 d n) s σ o A) :
    ∃ σ', o = .done
      { s.setD d (Wasm.f32Nearest (s.dregs n).toUInt32).toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z", "FPSR"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    unfold Footprint.Run at h
    rw [frintnSSme_n0, show frintnSSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `frintnSSme` has a path to an outcome. -/
theorem frintnSSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hA : FPRoundInt32Eq A) (hσ : frintnSSme.ctx σ u) :
    ∃ o, frintnSSme.Run P .el1 (fpFields2 d n) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold FPRoundInt32Eq at hA
    by_cases h0 : u.sm.toNat = 1
    by_cases h1 : u.smcr1.toNat / 2147483648 % 2 = 0
    rotate_left
    by_cases h2 : u.smcr2.toNat / 2147483648 % 2 = 0
    rotate_left
    rotate_left
    rotate_left
    all_goals
      refine ⟨?_, ?_⟩
      rotate_left
      unfold Footprint.Run
      rw [frintnSSme_n0, show frintnSSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FRINTN Sd, Sn` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPRoundInt32Eq`. -/
theorem frintnS_sme (P : Platform) (A : Abstract) (hA : FPRoundInt32Eq A)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] frintnSSme
      (fpFields2 d n) (.frintnS d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, frintnSSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := frintnSSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := frintnSSme_bwd (P := P) (d := d) (n := n) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := frintnSSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => frintnSSme_fwd hA hc h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fsqrtS_sme
#print axioms TestSupport.A64.Isla.frintnS_sme
