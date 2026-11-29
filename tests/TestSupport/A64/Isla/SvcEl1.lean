module

public import LeanExe.A64.Isla.Float
public import LeanExe.A64.Isla.Linux
public import LeanExe.A64.Linux
public import LeanExe.A64.Isla.TraceElab
public import TestSupport.A64.IslaSvc

@[expose] public section

/-!
The theorem `svc_el1` of `SVC #0` of a Linux process at EL0 under a kernel at EL1 under KVM on a
host with VHE, from the trace `tests/isla/linux-el1/svc`, which the former
`tests/TestSupport/A64/Isla/Svc.lean` held with `svc_vhe`.  `tests/TestSupport/A64/IslaSvc.lean`
gives `SvcAgrees`, which the theorem states, and describes the theorems and their proofs, and
`SvcVhe.lean` holds `svc_vhe`, which the check elaborates at the same time.
`tests/isla/theorems.sh` elaborates the module and prints the axioms of its theorem.
-/

namespace TestSupport.A64.Isla

/- `LeanExe.A64.Linux`, which gives `svcWord`, imports the boot model, whose `Sys` would make the
name of the semantics' registers ambiguous. -/
open LeanExe.A64 hiding Sys
open LeanExe.A64.Isla

/- The lemmas elaborate one after another, so that one lemma's walk runs at a time.  A module's
memory still grows with the forms that it has elaborated: at one thread, one form took at most
3.0 GiB, and the 13 forms of the former FloatSSme.lean took 7.3 GiB. -/
set_option Elab.async false

attribute [local congr] run_congr runSome_congr

/-- The registers outside the model that `SVC #0` writes under a kernel at EL1. -/
def svcEl1W : List String :=
  ["SEE", "__BranchTaken", "Branchtypetaken", "ESR_EL1", "FAR_EL1", "PSTATE",
    "SPSR_EL1", "ELR_EL1"]

set_option maxRecDepth 100000 in
/-- The footprint of `SVC #0` of a Linux process at EL0 under a kernel at EL1. -/
def svcEl1 : Footprint := isla_trace% "tests/isla/linux-el1/svc"

isla_nodes svcEl1

set_option maxRecDepth 100000 in
theorem svcEl1_n0 : svcEl1.trace = svcEl1.n0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
isla_ctx svcEl1 .el0 linux [linux_get, linux]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every path of `svcEl1` ends in the exception's entry at EL1. -/
theorem svcEl1_fwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {s : State} {σ : Sys}
    {o : Outcome} (hA : A "MaybeZeroSVEUppers" [.bits 2 1] = some (.bits 0 0))
    (hσ : svcEl1.ctx σ u) (hps : σ "PSTATE" = linux u "PSTATE") (hu : u.Holds .el1)
    (hv : u.vbar1.toNat / 2 ^ 55 = 511) (h : svcEl1.Run P .el0 [] s σ o A) :
    ∃ σ', o = .done { s with pc := lowerSync u.vbar1 } σ' ∧
      SvcEntry 1 "ELR_EL1" "ESR_EL1" "SPSR_EL1" s σ' ∧
      ∀ r, r ∉ svcEl1W → σ' r = σ r := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_el1 hu
  have h5 : u.mdcr.toNat / 256 % 2 = 0 := hu.tde
  have h6 : u.mdscr.toNat % 2 = 0 := hu.ss
  have h7 : u.hfgitr.toNat / 4503599627370496 % 2 = 0 := hu.svc
  have h8 : u.hcr.toNat / 2147483648 % 2 = 1 := hu.hcrRw
  have hv' : u.vbar1.toNat / 36028797018963968 = 511 := hv
  have hps' : σ "PSTATE" = some (.struct [("EL", .bits 2 0), ("SP", .bits 1 0),
      ("nRW", .bits 1 0), ("A", bv u.a), ("D", bv u.d), ("F", bv u.f), ("I", bv u.i),
      ("IL", bv u.il), ("SS", bv u.ss), ("BTYPE", bv u.btype), ("DIT", bv u.dit),
      ("SSBS", bv u.ssbs), ("UAO", bv u.uao), ("PAN", bv u.pan)]) := by rw [hps]; rfl
  without_info
    unfold Footprint.Run at h
    rw [svcEl1_n0, show svcEl1.vars [] = fun _ => none from rfl] at h
    mem_fwd h using mem_omega with [Opaque.out hσ, hps', RVal.evalAll, hA, h1, h2, h3, h4, h5, h6,
      h7, h8]
    all_goals
      simp only [finish, Sys.set_apply, String.reduceEq, ↓reduceIte]
      refine ⟨_, done_eq ?_, ⟨?_, ?_, ?_, ?_⟩, by unfold svcEl1W; frame_end⟩
    all_goals try simp only [List.lookup, String.reduceBEq, Option.some.injEq,
      Val.struct.injEq, Val.bits.injEq, List.cons.injEq, Prod.mk.injEq, exists_eq_left',
      Nat.reducePow, and_true, true_and, Sys.set_apply, String.reduceEq, ↓reduceIte]
    all_goals try (guard_target = And _ _; refine ⟨?_, ?_⟩)
    all_goals svc_end hv'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `svcEl1` has a path that ends. -/
theorem svcEl1_bwd {P : Platform} {A : Abstract} {u : LinuxUnknown} {s : State} {σ : Sys}
    (hA : A "MaybeZeroSVEUppers" [.bits 2 1] = some (.bits 0 0))
    (hσ : svcEl1.ctx σ u) (hps : σ "PSTATE" = linux u "PSTATE") (hu : u.Holds .el1)
    (hv : u.vbar1.toNat / 2 ^ 55 = 511) :
    ∃ o, svcEl1.Run P .el0 [] s σ o A := by
  obtain ⟨h1, h2, h3, h4⟩ := holds_el1 hu
  have h5 : u.mdcr.toNat / 256 % 2 = 0 := hu.tde
  have h6 : u.mdscr.toNat % 2 = 0 := hu.ss
  have h7 : u.hfgitr.toNat / 4503599627370496 % 2 = 0 := hu.svc
  have h8 : u.hcr.toNat / 2147483648 % 2 = 1 := hu.hcrRw
  have hv' : u.vbar1.toNat / 36028797018963968 = 511 := hv
  have hps' : σ "PSTATE" = some (.struct [("EL", .bits 2 0), ("SP", .bits 1 0),
      ("nRW", .bits 1 0), ("A", bv u.a), ("D", bv u.d), ("F", bv u.f), ("I", bv u.i),
      ("IL", bv u.il), ("SS", bv u.ss), ("BTYPE", bv u.btype), ("DIT", bv u.dit),
      ("SSBS", bv u.ssbs), ("UAO", bv u.uao), ("PAN", bv u.pan)]) := by rw [hps]; rfl
  without_info
    unfold Footprint.Run
    rw [svcEl1_n0, show svcEl1.vars [] = fun _ => none from rfl]
    by_cases b21 : u.sctlr1.toNat / 2097152 % 2 = 1
    all_goals first
      | (guard_hyp b21 : ¬u.sctlr1.toNat / 2097152 % 2 = 1
         by_cases bea : u.scr.toNat / 8 % 2 * 2 + u.scr.toNat / 1048576 % 2 = 3)
      | skip
    all_goals
      by_cases b23 : u.sctlr1.toNat / 8388608 % 2 = 0 <;>
      by_cases b38 : u.tcr1.toNat / 274877906944 % 2 = 1 <;>
      by_cases b52 : u.tcr1.toNat / 4503599627370496 % 2 = 0
    all_goals
      apply Exists.intro
      mem_bwd using mem_omega with [Opaque.out hσ, hps', RVal.evalAll, hA, h1, h2, h3, h4, h5,
        h6, h7, h8]
    all_goals try rfl
    all_goals try (mem_side hσ [hps', RVal.evalAll, hA, h1, h2, h3, h4, h5, h6, h7, h8])

/-- The trace of `SVC #0` at EL0 under a kernel at EL1 takes the exception to EL1 from every
state, where `A` gives `MaybeZeroSVEUppers` the unit result, for every `u` with Linux's values
of the bits that the reset constraints fix and whose `VBAR_EL1` has bits 63 to 55 set. -/
theorem svc_el1 (P : Platform) (A : Abstract)
    (hA : A "MaybeZeroSVEUppers" [.bits 2 1] = some (.bits 0 0)) (u : LinuxUnknown)
    (hu : u.Holds .el1) (hv : u.vbar1.toNat / 2 ^ 55 = 511) (s : State) :
    SvcAgrees P A (linux u) svcEl1W svcEl1 1 "ELR_EL1" "ESR_EL1" "SPSR_EL1"
      (lowerSync u.vbar1) s := by
  refine ⟨by decide, fun σ hσ hps => ?_⟩
  have hc := svcEl1.ctx_of σ u hσ
  exact ⟨svcEl1_bwd hA hc hps hu hv, fun o h => svcEl1_fwd hA hc hps hu hv h⟩

end TestSupport.A64.Isla

#print axioms TestSupport.A64.Isla.svc_el1
