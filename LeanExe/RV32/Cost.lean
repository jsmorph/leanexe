module

public import LeanExe.RV32.Div
public import Interpreter.Wasm.Semantics

@[expose] public section

/-!
The instructions that the generated RV32IM code executes for a run of Talos, after
`LeanExe/M7/Cost.lean`.  `costOne fuel m st s ar inst env` follows the recursion of Talos's
`execOne` and takes every intermediate state from Talos's `execOne` and `exec`.  It bounds the
instructions that the code of `inst`, which `genInstr` emits under constructs whose branches carry
`ar` values, executes from a state that the simulation relates to Talos's `st` and `s`, until the
code falls through, branches, or returns.  A straight-line form costs its instructions from
`instrSize`, which count the `JAL` of a branch over it that is not taken, a division its 9
instructions without the `JAL` to the trap stub and `udivmod64`'s `divBound`, an `if` its test,
the branch that it takes, and for the then-branch the `JAL` over the else-branch, a block its body,
a loop its body and, after a branch back to its head, the loop again, and a call the copies of its
arguments and results, `JAL`, and the callee's run.  `costRun` adds a function's prologue,
clearing, and epilogue to its body's cost, charging the longest prologue and epilogue, since their
lengths depend on the frame's size, which depends on the callees' signatures.
-/

namespace LeanExe.RV32

open Wasm

variable {α : Type}

/-- The instructions of a call of function `id` of `m` besides the callee's: the copies of the
arguments and of the results and `JAL`. -/
def callCost (m : Module) (id : Nat) : Nat :=
  match m.funcs[id - m.imports.length]? with
  | some f => 4 * f.params.length + 1 + 4 * f.results.length
  | none => 0

/-- A bound on the instructions of the prologue, the clearing of the named locals, and the
epilogue of `f`, whose return `JALR` the epilogue's count includes. -/
def frameCost (f : Function) : Nat :=
  prologueMax + clearSize (frameOf (fun _ => none) f) + epilogueMax f.results.length

mutual

/-- The instructions that the code of `inst` executes for `execOne fuel m st s inst env`. -/
def costOne (fuel : Nat) (m : Module) (st : Store α) (s : Locals) (ar : List Nat)
    (inst : Instruction) (env : HostEnv α) : Nat :=
  match fuel, inst with
  | 0, _ => 0
  | f + 1, .block _ ra body _ _ => costExec f m st s (ra :: ar) body env
  | f + 1, .loop pa ra body pt rt =>
    costExec f m st s (0 :: ar) body env +
      match Wasm.exec f m st s body env with
      | .Break 0 r' s' =>
        costOne f m r' { s' with values := s'.values.take pa ++ s.values.drop pa } ar
          (.loop pa ra body pt rt) env
      | _ => 0
  | f + 1, .iff _ ra thn els _ _ => match s.values with
    | .i32 c :: vs =>
      3 + if c ≠ 0 then costExec f m st { s with values := vs } (ra :: ar) thn env + 1
        else costExec f m st { s with values := vs } (ra :: ar) els env
    | _ => 0
  | f + 1, .call id => callCost m id + costRun f m id st s.values env
  | _ + 1, .divUI64 => 9 + divBound
  | _ + 1, .remUI64 => 9 + divBound
  | _ + 1, i => (instrSize (fun _ => none) ar 0 i).1
termination_by (fuel, 0, sizeOf inst)
decreasing_by
  all_goals simp_wf
  all_goals (apply Prod.Lex.left; omega)

/-- The instructions that the code of `p` executes for `exec fuel m st s p env`. -/
def costExec (fuel : Nat) (m : Module) (st : Store α) (s : Locals) (ar : List Nat) (p : Program)
    (env : HostEnv α) : Nat :=
  match p with
  | [] => 0
  | inst :: rest =>
    costOne fuel m st s ar inst env +
      match Wasm.execOne fuel m st s inst env with
      | .Fallthrough st' s' => costExec fuel m st' s' ar rest env
      | _ => 0
termination_by (fuel, 0, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-- The instructions that the code of function `id` of `m` executes for
`run fuel m id st params env`, from its entry to its return. -/
def costRun (fuel : Nat) (m : Module) (id : Nat) (st : Store α) (params : List Value)
    (env : HostEnv α) : Nat :=
  match m.imports[id]? with
  | some _ => 0
  | none =>
    match m.funcs[id - m.imports.length]? with
    | some f => frameCost f +
        costExec fuel m st (f.toLocals (params.take f.numParams).reverse) [f.results.length]
          f.body env
    | none => 0
termination_by (fuel, 2, 0)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

end

end LeanExe.RV32
