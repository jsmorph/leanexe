module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.TraceElab

@[expose] public section

/-!
Theorems of `AgreesAll`, or of `Agrees` for `FMOV Wd, Sn`, for the single-precision forms
`FMOV Sd, Wn` and `FMOV Wd, Sn` of `LeanExe/A64/Machine.lean`, from the traces of
`tests/isla/sme` under the profile `sme` with the arguments `fp` of `tests/isla/traces.sh`.  The
module holds these theorems of the former `FloatSSme.lean`, which the modules
`FloatSSme<group>.lean`, for the groups `Move`, `Arith`, `SqrtRound`, `Mul`, `Div`, and
`Convert`, hold by operation, so that the check elaborates them at once.  The rest of this text
describes the forms of all six modules.  Each theorem holds for every value of every register
field, register 31 included, and every state.  A form reads the low 32 bits of its D registers,
which the traces extract from the elements of `_Z`, and writes its result zero-extended, so the
walks add `low32_eq` and `ofNat_u32` to the rules of `LeanExe/A64/Isla/Float.lean`.
`FMOV Sd, Wn`, `UCVTF Sd, Xn`, and `SCVTF Sd, Wn` write the D register with a width of 32 bits,
and their walks add `rwchain_eq`, `ofNat_and32_or`, and `ofNat_and32`.  The arithmetic forms,
`FRINTN`, the conversions, and `FCMP` call an abstract 32-bit wrapper of Arm's function, or
`FPCompare` itself, and their theorems take its equation as a hypothesis on the meanings `A` and
list FPSR among the changed registers.  The forms that write a D register leave `V_set`'s choice
above bit 127, so their theorems list `_Z`, and `FMOV Wd`, `FCVTZU`, `FCVTZS`, and `FCMP` have
one outcome.  The case splits of each backward lemma follow the conditions on the fields that the
trace tests, which are those of the double-precision form of the same shape.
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
/-- The footprint of `FMOV Sd, Wn` under the profile `sme`. -/
def fmovSwSme : Footprint := isla_trace% "tests/isla/sme/fmov-sw"

isla_nodes fmovSwSme

set_option maxRecDepth 100000 in
theorem fmovSwSme_n0 : fmovSwSme.trace = fmovSwSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovSwSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovSwSme` ends in `exec`'s state. -/
theorem fmovSwSme_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovSwSme.ctx σ u)
    (h : fmovSwSme.Run P .el1 (fpFields2 d n) s σ o) :
    ∃ σ', o = .done
      { s.setD d (s.x n).toUInt32.toUInt64 with pc := s.pc + 4 } σ' ∧
      ∀ r, r ∉ ["SEE", "__BranchTaken", "_Z"] → σ' r = σ r := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovSwSme_n0, show fmovSwSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals sreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovSwSme` has a path to an outcome. -/
theorem fmovSwSme_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovSwSme.ctx σ u) :
    ∃ o, fmovSwSme.Run P .el1 (fpFields2 d n) s σ o := by
  without_info
    have := d.isLt
    have := n.isLt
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
      rw [fmovSwSme_n0, show fmovSwSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]
    all_goals first
      | rfl
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq, rwchain_eq, ofNat_and32_or, ofNat_and32]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Sd, Wn` under `sme` agrees with `exec` for every register number and every
state. -/
theorem fmovSw_sme (P : Platform)
    (u : Unknown) (d n : Fin 32) (s : State) :
    AgreesAll P .el1 noAbstract (sme.sys .fp u) ["SEE", "__BranchTaken", "_Z"] fmovSwSme
      (fpFields2 d n) (.fmovSW d n) s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovSwSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovSwSme.ctx_of σ u hσ
      obtain ⟨o, ho⟩ := fmovSwSme_bwd (P := P) (d := d) (n := n) (s := s) hc
      obtain ⟨σ', rfl, -⟩ := fmovSwSme_fwd hc ho
      exact ⟨⟨σ', ho⟩, fun o h => fmovSwSme_fwd hc h⟩

set_option maxRecDepth 100000 in
/-- The footprint of `FMOV Wd, Sn` under the profile `sme`. -/
def fmovWsSme : Footprint := isla_trace% "tests/isla/sme/fmov-ws"

isla_nodes fmovWsSme

set_option maxRecDepth 100000 in
theorem fmovWsSme_n0 : fmovWsSme.trace = fmovWsSme.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx fmovWsSme .el1 (sme.sys .fp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `fmovWsSme` ends in `exec`'s state. -/
theorem fmovWsSme_fwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} {o : Outcome} (hσ : fmovWsSme.ctx σ u)
    (h : fmovWsSme.Run P .el1 (fpFields2 d n) s σ o) :
    o = .done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295)) := by
  without_info
    have := d.isLt
    have := n.isLt
    unfold Footprint.Run at h
    rw [fmovWsSme_n0, show fmovWsSme.vars (fpFields2 d n) =
      Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl] at h
    fp_fwd h using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals wreg_end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `fmovWsSme` has a path to `exec`'s state. -/
theorem fmovWsSme_bwd {P : Platform} {u : Unknown} {d n : Fin 32} {s : State}
    {σ : Sys} (hσ : fmovWsSme.ctx σ u) :
    fmovWsSme.Run P .el1 (fpFields2 d n) s σ
      (.done { s.setX d (s.dregs n).toUInt32.toUInt64 with pc := s.pc + 4 }
      ((σ.set "__BranchTaken" (.bool false)).set "SEE" (.bits 128 295))) := by
  without_info
    have := d.isLt
    have := n.isLt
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
      rw [fmovWsSme_n0, show fmovWsSme.vars (fpFields2 d n) =
        Vars.set (Vars.set (fun _ => none) 0 (.bits 5 n.val)) 1 (.bits 5 d.val) from rfl]
      fp_bwd using mem_omega with [Opaque.out hσ, hi_lo_mod32, low32_eq, u32_mod, ofNat_u32, zero_u32, schain_eq, wchain_eq]
    all_goals first
      | (apply Eq.symm; wreg_end; done)
      | fp_side hσ [hi_lo_mod32, low32_eq, u32_mod, schain_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The trace of `FMOV Wd, Sn` under `sme` agrees with `exec` for every register number and every
state. -/
theorem fmovWs_sme (P : Platform) (u : Unknown) (d n : Fin 32) (s : State) :
    Agrees P .el1 (sme.sys .fp u) ["SEE", "__BranchTaken"] fmovWsSme (fpFields2 d n) (.fmovWS d n)
      s := by
  without_info
    refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
    · simp only [Opcode.word, Opcode.wordFrom, fmovWsSme, fpFields2, encodeNat, List.lookup,
        String.reduceBEq, Option.getD, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
    · simp only [exec, Option.some.injEq] at hs
      subst hs
      have hc := fmovWsSme.ctx_of σ u hσ
      exact ⟨_, fun o => ⟨fun h => fmovWsSme_fwd hc h, fun h => h ▸ fmovWsSme_bwd hc⟩, by frame_end⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.fmovSw_sme
#print axioms TestSupport.A64.Isla.fmovWs_sme
