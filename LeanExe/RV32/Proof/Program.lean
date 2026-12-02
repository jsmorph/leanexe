module

public import LeanExe.RV32.Proof.Function
public import LeanExe.RV32.Proof.Layout
public import LeanExe.RV32.Proof.StepCall

@[expose] public section

/-!
The simulation of the step that the generator's program calls and the call of the step, after
`LeanExe/M7/Proof/Program.lean` and `LeanExe/M7/Proof/Step.lean`.  `calls_ok` proves `CallsOk` at
every fuel for a table of functions whose code the generator placed, by strong induction on the
fuel with `fun_sim`.  `step_sim` combines `program_layout` of `Proof/Layout.lean` with `calls_ok`
and `fun_sim`: the step's code, from its entry after `main`, simulates a call of the step at every
fuel, with the bound `stackBound` of the stack that the call uses, as `StepSim` states.
`step_call_steps` and `step_call` prove `StepCallStepsStatement` and `StepCallStatement` from
`step_sim` and `step_call_steps_of` of `Proof/StepCall.lean`.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Pipeline

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The functions of a table whose code `genFunction` places at their entries, multiples of 4, in a
module that imports nothing, with covered bodies, simulate at every fuel, with bounds `need` of the
stack that their calls use, when the code of `udivmod64` lies at its shared address. -/
theorem calls_ok {callee : Table} {S : Shared} {m : Module} (hm : m.imports = [])
    (hdiv : DivAt code S)
    (htab : ∀ k c, callee k = some c → ∃ f is, m.funcs[k]? = some f ∧
      c.2 = (f.params, f.results) ∧ coveredList f.body = true ∧
      genFunction callee S c.1 f = .ok is ∧ CodeAt code c.1 is ∧ c.1.toNat % 4 = 0)
    {need : Nat → Nat}
    (hneed : ∀ k f, m.funcs[k]? = some f →
      NeedOk need ((frameOf (sigOf callee) f).size + divFrame) f.body (need k)) :
    ∀ F, CallsOk P σ code F m callee S need := by
  intro F
  induction F using Nat.strongRecOn with
  | _ F ih =>
      intro k c hk g hg
      obtain ⟨f, is, hf, hc2, hcov, hgen, hcode, hev⟩ := htab k c hk
      obtain ⟨e, p, r⟩ := c
      simp only [Prod.mk.injEq] at hc2
      obtain ⟨rfl, rfl⟩ := hc2
      exact fun_sim hm hf hcov hgen hcode hev hdiv (ih g hg) (hneed k f hf)

/-- The simulation of a call of the step `k` of the generator's program, placed at the address
`base`, a multiple of 4, in a module that imports nothing and whose functions that calls reach
from `k` have the covered forms: `StepSim`, the step's `FunSim` from its entry after `main` at
every fuel, with the bound `stackBound m k` of its stack. -/
theorem step_sim {m : Module} {k : Nat} {s0 : List UInt64} {base limit dev header : UInt32}
    {pages : Nat} {is : List Instr} (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is)
    (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true) :
    StepSim P σ code m k s0 base limit header pages := by
  obtain ⟨f, fs', area, sig, first, callee, S, hfs, hkf, hps, hrs, -, hsig, hfirst, hcallee, -,
    htab, hSl, hSb, hdiv, hmem, hents, -, -, hno, hyes⟩ := program_layout hg hcode hal
  let need : Nat → Nat :=
    stackNeedOf m (fun f => (frameOf sig f).size + divFrame) m.funcs.length
  have hneed : ∀ j f', m.funcs[j]? = some f' →
      NeedOk need ((frameOf (sigOf callee) f').size + divFrame) f'.body (need j) :=
    fun j f' hj => by
      rw [htab]
      exact stackNeedOf_ok hj _
  have hcovj : ∀ j, j ∈ reachFrom m k → ∀ f', m.funcs[j]? = some f' →
      coveredList f'.body = true := fun j hj f' hf => by
    have := List.all_eq_true.mp hcov j hj
    rw [hf] at this
    simpa using this
  have hcl := calls_ok (P := P) (σ := σ) (code := code) hm hdiv (need := need)
    (fun j c hc => by
      rw [hcallee] at hc
      simp only [tableOf] at hc
      split at hc
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
        have hxj := List.find?_some hx
        simp only [decide_eq_true_eq] at hxj
        obtain ⟨f', fis, hm', hp', hgen, hcd, hev'⟩ := hents x (List.mem_of_find?_eq_some hx)
        rw [hxj] at hm'
        have hjf : m.funcs[j]? = some f' := mapM_funcOf hfs _ hm'
        exact ⟨f', fis, hjf, hp', hcovj j (mapM_funcOf_mem hfs _ hm') f' hjf, hgen, hcd, hev'⟩
      · cases hc)
    hneed
  obtain ⟨f', fis, hm', hp', hgen, hcd, hev'⟩ := hents (k, first, f.params, f.results) hmem
  have hkf' : m.funcs[k]? = some f' := mapM_funcOf hfs _ hm'
  rw [hkf] at hkf'
  cases hkf'
  refine ⟨f, S, need, hkf, hSl, hSb, hps, hrs, ?_, hno, fun h => ?_, fun g => ?_⟩
  · show stackNeedOf m (fun f => (frameOf sig f).size + divFrame) m.funcs.length k =
      stackBound m k
    unfold stackBound
    rw [hfs, hsig]
  · obtain ⟨A, hA, hhd, hpg, hgt, h64, -⟩ := hyes h
    exact ⟨h64, A, hA, hhd, hpg, hgt⟩
  · rw [← hfirst]
    exact fun_sim hm hkf (hcovj k (mem_reachFrom m k) f hkf) hgen hcd hev' hdiv (hcl g)
      (hneed k f hkf)

/-- `step_call_steps`: the call of the step returns in at most the steps that `costRun` gives
for Talos's run of the step at some fuel. -/
theorem step_call_steps : StepCallStepsStatement P σ code := by
  intro G m k s0 base limit dev header pages is words tick J J' st heap s v ms hp
  exact step_call_steps_of (step_sim hp.imports hp.gen hp.placed hp.aligned hp.covered) hp

/-- `step_call`: the call of the step returns. -/
theorem step_call : StepCallStatement P σ code := by
  intro G m k s0 base limit dev header pages is words tick J J' st heap s v ms hp
  obtain ⟨_, ms', hr, hres⟩ :=
    step_call_steps m k s0 base limit dev header pages is words tick J J' st heap s v ms hp
  exact ⟨ms', hr.reach, hres⟩

end LeanExe.RV32
