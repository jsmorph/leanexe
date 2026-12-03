module

public import LeanExe.RV32.Proof.Simulation
public import LeanExe.RV32.Proof.Step

@[expose] public section

/-!
The call of a step from Talos's run of the step, after `step_call_steps` of
`LeanExe/M7/Proof/Step.lean`.  `StepSim` is what the simulation of the generator's program gives
of its step: the step's function, the addresses that the functions share, a bound on the stack
of each call whose value for the step is `stackBound`, the area of a program that `usesArea`
names, and the step's `FunSim` from its entry after `main` at every fuel.  `step_call_steps_of`
derives the call of `StepCallStepsStatement` from `StepSim` and the premises: Talos's run of the
step at a fuel from which it makes only aligned accesses, the step's `FunSim` at that fuel, and the
words of the result in the outgoing area.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Pipeline

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

theorem typed_i64 : ∀ ws : List UInt64,
    Typed (List.replicate ws.length .i64) (ws.map Value.i64)
  | [] => trivial
  | _ :: ws => ⟨trivial, typed_i64 ws⟩

/-- What the simulation of the program that `genProgram` gives `m` at `base` gives of the call of
its step `k`: the step's function `f`, with `s0.length + 1` parameters and results of type
`i64`, the addresses `S` that the functions share, with the stack's limit `limit` and the
program's bias, a bound `need` of the stack of each call whose value for `k` is `stackBound m k`,
the area at `header` exactly when `usesArea m k` holds, with the module's globals and 32-bit
addresses, and the step's `FunSim` from its entry after `main` at every fuel. -/
def StepSim (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (m : Module)
    (k : Nat) (s0 : List UInt64) (base limit header : UInt32) (pages : Nat) : Prop :=
  ∃ (f : Function) (S : Shared) (need : Nat → Nat), m.funcs[k]? = some f ∧ S.limit = limit ∧
    S.bias = biasOf m k s0 ∧ f.params = List.replicate (s0.length + 1) .i64 ∧
    f.results = List.replicate (s0.length + 1) .i64 ∧ need k = stackBound m k ∧
    (usesArea m k = false → S.area = none) ∧
    (usesArea m k = true → m.memIs64 = false ∧
      ∃ A, S.area = some A ∧ A.header = header ∧ A.pages = pages ∧
        globalTypesOf m = some A.globals) ∧
    ∀ g, FunSim P σ code m S need g k
      (after base (mainSize s0 (biasOf m k s0)), f.params, f.results)

/-- The call of the step from the simulation of the program and the premises of
`StepCallPremises`, in at most the steps that `costRun` gives for Talos's run of the step at some
fuel. -/
theorem step_call_steps_of {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    {tick : G → UInt64 → G × UInt64} {J J' : Heap → Store Unit → Prop} {st : Store Unit}
    {heap : Heap} {s : G} {v : UInt64} {ms : State}
    (hsim : StepSim P σ code m k s0 base limit header pages)
    (hp : StepCallPremises P code m k s0 base limit dev header pages is words tick J J' st heap s v
      ms) :
    ∃ (F : Nat) (ms' : State), Steps P σ code (costRun F m k st (stepArgs words s v) {}) ms ms' ∧
      StepCallResult P m k s0 limit header pages words tick J' st s v ms ms' := by
  obtain ⟨f, S, need, hk, hSl, hSb, hps, hrs, hneedk, hno, hyes, hsim⟩ := hsim
  have hlen := hp.len
  have hl1 : (words s ++ [v]).length = s0.length + 1 := by simp [hlen]
  -- Talos's call
  obtain ⟨hal, N, hN⟩ := hp.call heap st s v hp.heapAt hp.inv hp.cap
  obtain ⟨Na, hNa⟩ : ∃ Na, usesArea m k = true →
      ∀ fuel ≥ Na, AlignedRun fuel m k st (stepArgs words s v) {} := by
    by_cases hu : usesArea m k = true
    · obtain ⟨Na, h⟩ := hal hu
      exact ⟨Na, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hu⟩
  rcases hN (N + Na) (by omega) with ⟨vals, final, hrun, heap', hat', hJ', hcaps, hvals⟩ | habs
  swap
  · exact habs.elim
  -- the store and the alignment for the simulation
  have hsrS : StoreOk P S st ms := fun A hA => by
    cases hu : usesArea m k
    · rw [hno hu] at hA
      cases hA
    · obtain ⟨-, A', hA', hhd, hpg, hgt⟩ := hyes hu
      obtain ⟨gts, hgt', hsr'⟩ := hp.area hu
      rw [hA'] at hA
      cases hA
      rw [hgt] at hgt'
      cases hgt'
      rw [hSl, hhd, hpg]
      exact hsr'
  have halS : S.area.isSome = true →
      m.memIs64 = false ∧ AlignedRun (N + Na) m k st (stepArgs words s v) {} := fun h => by
    cases hu : usesArea m k
    · rw [hno hu] at h
      cases h
    · exact ⟨(hyes hu).1, hNa hu (N + Na) (by omega)⟩
  -- the simulation of the call
  generalize hvs : stepArgs words s v = vs at hrun halS
  have hvsl : vs.length = s0.length + 1 := by rw [← hvs]; simp [stepArgs, hlen]
  have hstk : StackOk P S.bias S.limit (max f.params.length f.results.length) (need k) ms := by
    rw [hSb, hSl, hps, hrs, List.length_replicate, Nat.max_self, hneedk]
    exact hp.stack
  have hcr : CallResult P σ code S f.params f.results vs (Wasm.run (N + Na) m k st vs)
      (costRun (N + Na) m k st vs {}) ms := by
    refine (hsim (N + Na)).2.2 st vs ms (by rw [hps, List.length_replicate]; omega) ?_ hp.pc
      hp.ra hstk ?_ hsrS halS
    · have h1 := (typed_i64 (words s ++ [v])).reverse
      rw [List.reverse_replicate, hl1] at h1
      rw [hps, List.length_replicate, List.reverse_replicate, ← hvs, stepArgs,
        List.take_of_length_le (by simp [hlen])]
      exact h1
    · rw [hSb, hps, List.length_replicate, ← hvs, stepArgs,
        List.take_of_length_le (by simp [hlen])]
      intro i w hw
      rw [List.reverse_reverse, List.getElem?_map] at hw
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
      exact hp.args i hi'
  rw [hrun] at hcr
  obtain ⟨ms', hr, hpc', hsp', hra', htr', hrd', hmem', hlen', -, hargs', -, hsr'⟩ := hcr
  have hvl : vals.length = s0.length + 1 := by
    have := congrArg List.length hvals
    simp [hlen] at this
    exact this
  rw [hrs, List.length_replicate, List.take_of_length_le (by omega)] at hargs'
  rw [hps, hrs, List.length_replicate, Nat.max_self, hSb] at hmem'
  rw [hSb] at hargs'
  refine ⟨N + Na, ms', by subst hvs; exact hr, hpc', hsp', hra', htr', hrd', hmem', fun i hi => ?_,
    final, heap', hat', hJ', hcaps, fun hu => ?_⟩
  · apply hargs' i
    rw [hvals, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · obtain ⟨-, A, hA, hhd, hpg, hgt⟩ := hyes hu
    refine ⟨A.globals, hgt, ?_⟩
    have := hsr' A hA
    rwa [hSl, hhd, hpg] at this

end LeanExe.RV32
