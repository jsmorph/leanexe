module

public import Lean
public import Demos.Scheme.MachineSteps
public meta import Demos.Scheme.MachineSteps

@[expose] public section

/-! The command `machine_segments (every := n) p := runWith names mode cap outCap fuel src` runs the
machine natively, states the initial machine as the literal `p.state_0` and its state after every
`n` steps as the literal `p.state_i`, proves `p.step_0 : initMachine cap outCap mode = p.state_0`
and `p.step_i : go running (step names src) n p.state_(i-1) = p.state_i` by `decide +kernel`, each
in a declaration of its own, and joins the segments in
`p.run : go running (step names src) fuel.toNat (initMachine cap outCap mode) =
go running (step names src) r p.state_k`, where `r` is the fuel that the `k` segments leave.  A
theorem about the run then rewrites with `runWith_eq_go` and `p.run` and evaluates the last
segment and `finish`, so that no declaration evaluates more than `n` steps of the run. -/

namespace Demos.Scheme.Machine

open Lean Elab Command Term Meta

syntax (name := machineSegments) "machine_segments " "(" &"every" " := " num ")" ident " := " term :
  command

private unsafe def evalWordsUnsafe (e : Lean.Expr) : TermElabM (Array UInt64) :=
  evalExpr (Array UInt64) (mkApp (mkConst ``Array [.zero]) (mkConst ``UInt64)) e

@[implemented_by evalWordsUnsafe]
private meta opaque evalWords (e : Lean.Expr) : TermElabM (Array UInt64)

private unsafe def evalWordUnsafe (e : Lean.Expr) : TermElabM UInt64 :=
  evalExpr UInt64 (mkConst ``UInt64) e

@[implemented_by evalWordUnsafe]
private meta opaque evalWord (e : Lean.Expr) : TermElabM UInt64

private unsafe def evalBytesUnsafe (e : Lean.Expr) : TermElabM LeanExe.Bytes :=
  evalExpr LeanExe.Bytes (mkConst ``LeanExe.Bytes) e

@[implemented_by evalBytesUnsafe]
private meta opaque evalBytes (e : Lean.Expr) : TermElabM LeanExe.Bytes

@[command_elab machineSegments]
meta def elabMachineSegments : CommandElab
  | `(machine_segments (every := $n) $p := $run) => do
    let every := n.getNat
    unless every > 0 do throwErrorAt n "machine_segments: the segments need at least one step"
    let base := (← getCurrNamespace) ++ p.getId
    liftTermElabM do
      let e ← elabTerm run (some (Lean.mkConst ``LeanExe.Bytes))
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let (``runWith, #[namesE, modeE, capE, outCapE, fuelE, srcE]) := e.getAppFnArgs
        | throwError "machine_segments: {e} is not an application of runWith"
      let names ← evalWords namesE
      let mode ← evalWord modeE
      let cap ← evalWord capE
      let outCap ← evalWord outCapE
      let fuel ← evalWord fuelE
      let src ← evalBytes srcE
      let next := step names src
      -- The steps of the whole run, as `LeanExe.repeatWhile.go` counts them.
      let mut s := initMachine cap outCap mode
      let mut steps := 0
      while steps < fuel.toNat && running s do
        s := next s
        steps := steps + 1
      let k := steps / every
      let nextE := mkApp2 (Lean.mkConst ``step) namesE srcE
      let goE (fuel : Nat) (s : Lean.Expr) : MetaM Lean.Expr :=
        mkAppM ``LeanExe.repeatWhile.go #[Lean.mkConst ``running, nextE, mkNatLit fuel, s]
      let initE := mkApp3 (Lean.mkConst ``initMachine) capE outCapE modeE
      let machine := Lean.mkConst ``Machine
      -- Adds the literal `p.state_i` of `value` and `p.step_i : lhs = p.state_i`, which the
      -- kernel checks by comparing the machines field by field (`Machine.eq_of_same`), each with
      -- the heartbeats of a declaration of its own.
      let addState (i : Nat) (value : Machine) (lhs : Lean.Expr) : TermElabM Lean.Expr :=
        withCurrHeartbeats do
          let name := base ++ Name.mkSimple s!"state_{i}"
          let e := toExpr value
          addDecl (forceExpose := true) (.defnDecl (mkDefinitionValEx name [] machine e
            (.regular (getMaxHeight (← getEnv) e + 1)) .safe [name]))
          let same ← mkEq (← mkAppM ``Machine.same #[lhs, Lean.mkConst name])
            (Lean.mkConst ``true)
          let proof ← elabTermEnsuringType (← `(by decide +kernel)) same
          synthesizeSyntheticMVarsNoPostponing
          let stepName := base ++ Name.mkSimple s!"step_{i}"
          let type ← mkEq lhs (Lean.mkConst name)
          let value ← mkAppM ``Machine.eq_of_same #[← instantiateMVars proof]
          addDecl (.thmDecl { name := stepName, levelParams := [], type, value })
          return Lean.mkConst stepName
      let mut state := initMachine cap outCap mode
      let step0 ← addState 0 state initE
      let mut prevE := Lean.mkConst (base ++ `state_0)
      -- `join : go running next fuel.toNat init = go running next left prev`.
      let mut left := fuel.toNat
      let mut join ← mkCongrArg
        (← mkAppM ``LeanExe.repeatWhile.go #[Lean.mkConst ``running, nextE, mkNatLit left]) step0
      for i in [1:k + 1] do
        state := LeanExe.repeatWhile.go running next every state
        let stepI ← addState i state (← goE every prevE)
        let stateI := Lean.mkConst (base ++ Name.mkSimple s!"state_{i}")
        -- `go (every + rest) prev = go rest (go every prev) = go rest state_i`.
        let rest := left - every
        join ← withCurrHeartbeats do
          let split ← mkAppM ``go_add
            #[Lean.mkConst ``running, nextE, mkNatLit every, mkNatLit rest, prevE]
          let goRest ← mkAppM ``LeanExe.repeatWhile.go
            #[Lean.mkConst ``running, nextE, mkNatLit rest]
          let link ← mkEqTrans split (← mkCongrArg goRest stepI)
          let linkClaim ← mkEq (← goE left prevE) (← goE rest stateI)
          mkEqTrans join (← mkExpectedTypeHint link linkClaim)
        left := rest
        prevE := stateI
      let fuelNat ← mkAppM ``UInt64.toNat #[fuelE]
      let runClaim ← mkEq
        (← mkAppM ``LeanExe.repeatWhile.go #[Lean.mkConst ``running, nextE, fuelNat, initE])
        (← goE left prevE)
      withCurrHeartbeats do
        let value ← mkExpectedTypeHint join runClaim
        addDecl (.thmDecl { name := base ++ `run, levelParams := [], type := runClaim, value })
  | _ => throwUnsupportedSyntax

end Demos.Scheme.Machine
