module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll` for the single-precision forms `FADD Sd, Sn, Sm`, `FSUB Sd, Sn, Sm`, and
`FCMP Sn, Sm` of `LeanExe/A64/Machine.lean`, from the traces of `tests/isla/sme` under the profile
`sme` with the arguments `fp` of `tests/isla/traces.sh`.  The module holds these theorems of the
former `FloatSSme.lean`, which the modules `FloatSSme<group>.lean`, for the groups `Move`, `Arith`,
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
/-- The footprint of `FADD Sd, Sn, Sm` under the profile `sme`. -/
def faddSSme : Footprint := isla_trace% "tests/isla/sme/fadd-s"

isla_nodes faddSSme

set_option maxRecDepth 100000 in
theorem faddSSme_n0 : faddSSme.trace = faddSSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx faddSSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `faddSSme` ends in `exec`'s state. -/
theorem faddSSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPAdd32Eq A) (hσ : faddSSme.ctx σ u)
    (h : faddSSme.Run P .el1 (fpFields3 d n m) s σ o A) :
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
    rw [faddSSme_n0, show faddSSme.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `faddSSme` has a path to an outcome. -/
theorem faddSSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPAdd32Eq A) (hσ : faddSSme.ctx σ u) :
    ∃ o, faddSSme.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPAdd32Eq at hA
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
      rw [faddSSme_n0, show faddSSme.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FADD Sd, Sn, Sm` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPAdd32Eq`. -/
theorem faddS_sme (P : Platform) (A : Abstract) (hA : FPAdd32Eq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] faddSSme
      (fpFields3 d n m) (.faddS d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, faddSSme, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := faddSSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := faddSSme_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := faddSSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => faddSSme_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FSUB Sd, Sn, Sm` under the profile `sme`. -/
def fsubSSme : Footprint := isla_trace% "tests/isla/sme/fsub-s"

isla_nodes fsubSSme

set_option maxRecDepth 100000 in
theorem fsubSSme_n0 : fsubSSme.trace = fsubSSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fsubSSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fsubSSme` ends in `exec`'s state. -/
theorem fsubSSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPSub32Eq A) (hσ : fsubSSme.ctx σ u)
    (h : fsubSSme.Run P .el1 (fpFields3 d n m) s σ o A) :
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
    rw [fsubSSme_n0, show fsubSSme.vars (fpFields3 d n m) =
      Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
        (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fsubSSme` has a path to an outcome. -/
theorem fsubSSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {d n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPSub32Eq A) (hσ : fsubSSme.ctx σ u) :
    ∃ o, fsubSSme.Run P .el1 (fpFields3 d n m) s σ o A := by
  without_info
    have := d.isLt
    have := n.isLt
    have := m.isLt
    unfold FPSub32Eq at hA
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
      rw [fsubSSme_n0, show fsubSSme.vars (fpFields3 d n m) =
        Vars.set (Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val)) 2
          (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | rfl
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FSUB Sd, Sn, Sm` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPSub32Eq`. -/
theorem fsubS_sme (P : Platform) (A : Abstract) (hA : FPSub32Eq A)
    (u : Unknown) (d n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z", "FPSR"] fsubSSme
      (fpFields3 d n m) (.fsubS d n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fsubSSme, fpFields3, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fsubSSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fsubSSme_bwd (P := P) (d := d) (n := n) (m := m) (s := s) hA hc
      obtain ⟨σ', rfl, -⟩ := fsubSSme_fwd hA hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fsubSSme_fwd hA hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FCMP Sn, Sm` under the profile `sme`. -/
def fcmpSSme : Footprint := isla_trace% "tests/isla/sme/fcmp-s"

isla_nodes fcmpSSme

set_option maxRecDepth 100000 in
theorem fcmpSSme_n0 : fcmpSSme.trace = fcmpSSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fcmpSSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fcmpSSme` ends in `exec`'s state. -/
theorem fcmpSSme_fwd {P : Platform} {A : Abstract} {u : Unknown} {n m : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hA : FPCompare32Eq A) (hσ : fcmpSSme.ctx σ u)
    (h : fcmpSSme.Run P .el1 (fcmpFields n m) s σ o A) :
    o = .done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272)) := by
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    unfold Footprint.Run at h
    rw [fcmpSSme_n0, show fcmpSSme.vars (fcmpFields n m) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals flags32_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fcmpSSme` has a path to `exec`'s state. -/
theorem fcmpSSme_bwd {P : Platform} {A : Abstract} {u : Unknown} {n m : Fin 32} {s : State}
    {σ : Sys} (hA : FPCompare32Eq A) (hσ : fcmpSSme.ctx σ u) :
    fcmpSSme.Run P .el1 (fcmpFields n m) s σ
      (.done { s.fcmpS (s.dregs n).toUInt32 (s.dregs m).toUInt32 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 272))) A := by
  without_info
    have := n.isLt
    have := m.isLt
    unfold FPCompare32Eq at hA
    all_goals
      unfold Footprint.Run
      rw [fcmpSSme_n0, show fcmpSSme.vars (fcmpFields n m) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 m.val)) 1 (.bits 5 n.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hA, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; flags32_end; done)
      | fp_side hσ [hA, hi_lo_mod32, low32_eq, u32_mod, schain_eq, fcmpNZCV32_lt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FCMP Sn, Sm` under `sme` agrees with `exec` for every register number and every
state, where `A` satisfies `FPCompare32Eq`. -/
theorem fcmpS_sme (P : Platform) (A : Abstract) (hA : FPCompare32Eq A)
    (u : Unknown) (n m : Fin 32) (s : State) :
    AgreesAll P .el1 A (sme.sys .fp u) ["SEE", "__BranchTaken", "FPSR"] fcmpSSme
      (fcmpFields n m) (.fcmpS n m) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fcmpSSme, fcmpFields, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fcmpSSme.ctx_of σ u hσ
      exact ⟨⟨_, fcmpSSme_bwd hA hc⟩, fun o h => ⟨_, fcmpSSme_fwd hA hc h, by frame_end⟩⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.faddS_sme
#print axioms TestSupport.A64.Isla.fsubS_sme
#print axioms TestSupport.A64.Isla.fcmpS_sme
