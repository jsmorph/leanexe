module

public import LeanExe.RV32.Proof.Bound
public import LeanExe.RV32.Proof.Program

@[expose] public section

/-!
The static bounds of `LeanExe/RV32/Bound.lean` on the steps that `step_call_steps` counts.
`step_call_static` states that the call of the step returns within `staticCost m k` steps of the
model, and `step_call_path` within `pathCost m k dec` steps when the state and the value in the
outgoing area give each test of `dec` its outcome, each with the result that `step_call` states.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.Pipeline

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The call of the step returns within the steps of its static bound. -/
theorem step_call_static {G : Type} {m : Module} {k c : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    {tick : G → UInt64 → G × UInt64} {J J' : Heap → Store Unit → Prop} {st : Store Unit}
    {heap : Heap} {s : G} {v : UInt64} {ms : State}
    (hp : StepCallPremises P code m k s0 base limit dev header pages is words tick J J' st heap s v
      ms)
    (hc : staticCost m k = some c) :
    ∃ ms', Steps P σ code c ms ms' ∧
      StepCallResult P m k s0 limit header pages words tick J' st s v ms ms' := by
  obtain ⟨F, ms', hs, hr⟩ := step_call_steps (σ := σ) m k s0 base limit dev header pages is words
    tick J J' st heap s v ms hp
  exact ⟨ms', hs.mono (costRun_le_staticCost hp.imports hc F st _), hr⟩

/-- The call of the step returns within the steps of `pathCost m k dec` when the state `s` and the
value `v` give each test of `dec` its outcome. -/
theorem step_call_path {G : Type} {m : Module} {k c : Nat} {dec : List (Program × Bool)}
    {s0 : List UInt64} {base limit dev header : UInt32} {pages : Nat} {is : List Instr}
    {words : G → List UInt64} {tick : G → UInt64 → G × UInt64} {J J' : Heap → Store Unit → Prop}
    {st : Store Unit} {heap : Heap} {s : G} {v : UInt64} {ms : State}
    (hp : StepCallPremises P code m k s0 base limit dev header pages is words tick J J' st heap s v
      ms)
    (hc : pathCost m k dec = some c)
    (hn : (m.funcs[k]?).map Function.numParams = some ((words s).length + 1))
    (hd : TestsOk m ({} : HostEnv Unit) ((words s ++ [v]).map Value.i64) dec) :
    ∃ ms', Steps P σ code c ms ms' ∧
      StepCallResult P m k s0 limit header pages words tick J' st s v ms ms' := by
  obtain ⟨F, ms', hs, hr⟩ := step_call_steps (σ := σ) m k s0 base limit dev header pages is words
    tick J J' st heap s v ms hp
  exact ⟨ms', hs.mono (costRun_step_le_pathCost hp.imports hc hn hd F st), hr⟩

end LeanExe.RV32
