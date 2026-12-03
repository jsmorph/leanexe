module

public import LeanExe.Native.Subset
public import LeanExe.Native.Proof.Parts
public import Verified.Native
public import Verified.Reflect.Definitions
public import Verified.Reflect.TailDefinition
public import Verified.Reflect.TailOptions
public import Verified.Reflect.CommandOptions
public import Verified.Reflect.RecursiveTypes
public import Verified.Reflect.ScalarProof
public import Verified.ProgramStatic
public import Verified.AlignedProgram
public import Verified.AlignedNative
public import Verified.Exports
public import Verified.CompileStated
public import LeanExe.Encoding.Completeness.Into
public import LeanExe.Pipeline.FileBytes
public meta import Verified.Reflect.Definitions
public meta import Verified.Reflect.TailDefinition
public meta import Verified.Reflect.TailOptions
public meta import Verified.Reflect.CommandOptions
public meta import Verified.Reflect.ScalarProof
public meta import Verified.Reflect.WasmToExpr
public meta import Verified.Exports
public meta import LeanExe.Native.Translate
public meta import LeanExe.Native.Proof.Parts
public meta import LeanExe.Pipeline.FileBytes

@[expose] public section

namespace Verified.Reflect

open Lean Meta Elab Command Term

/-- The list of the addresses and names of the tables `idxs` among the program's tables `tables`,
named `tableNames`, which a wrapper's theorems state. -/
meta def tableEntries (tables : Name) (tableNames : Array Name) (idxs : List Nat) :
    MetaM Lean.Expr := do
  let entryTy ← mkAppM ``Prod #[mkConst ``UInt64,
    mkApp (mkConst ``Array [.zero]) (mkConst ``UInt64)]
  let entries ← idxs.mapM fun i => do
    let addr ← kernelWhnf (← mkAppM ``UInt64.toNat
      #[← mkAppM ``tableAddr #[mkConst tables, mkNatLit i]])
    let some a := natOf addr
      | throwError "verified_compile: cannot evaluate the address of table {i}"
    mkAppM ``Prod.mk #[toExpr (UInt64.ofNat a), mkConst tableNames[i]!]
  return listExpr entryTy entries

/-- The definition of `r` as a function of the tuple of its arguments. -/
meta def leanFun (r : Reflected) : MetaM Lean.Expr :=
  withLocalDeclD `x r.argsType fun x => do
    let projs ← argProjsE x (paramModes r.params r.modes) r.params.length
    mkLambdaFVars #[x] (mkAppN (mkConst r.name) projs.toArray)

/-- The proof of `b = r.flatResult (F y)` from the equation `r.meaningEq` at the projections `ps`
of the argument tuple `y`, whose left side is `b` up to the kernel's reduction.  `F y` is a beta
redex of `r.name ps`, which the kernel reduces at the top of the equation `r.name ps = F y` before
`congrArg` applies the flattening.  Under the flattening, the kernel would unfold `r.name` and the
head of its body before it reduces the redex (see the rule for beta redexes in `reflect`). -/
meta def meaningAt (r : Reflected) (F y b : Lean.Expr) : MetaM Lean.Expr := do
  let ps ← argProjsE y (paramModes r.params r.modes) r.params.length
  let lean := mkAppN (mkConst r.name) ps.toArray
  let hbeta ← mkExpectedTypeHint (← mkEqRefl lean) (← mkEq lean (mkApp F y))
  let eq ← transHint (mkAppN (mkConst r.meaningEq) ps.toArray) (← mkCongrArg r.flatResult hbeta)
  mkExpectedTypeHint eq (← mkEq b (mkApp r.flatResult (mkApp F y)))

/-- The proof of the theorem `claim` that the module computes the definition of `r`: the
compiler's theorem `h` for its source function, transferred to Lean's instances by `transfer`, which
is `ImplementsA.transferAgree`, or `ImplementsAligned.transferAgree` for `p.f.aligned`.  The
constant `funs` of the functions' meanings has the value `funsVal`, a chain of `Funs.cons`.  The
proof uses the definition's equation `r.meaningEq` through `Funs.get_there` and `Funs.get_here`,
which take `funs.get` to the meaning of the definition's function, and through plain lambdas for the
flattenings, so that the kernel checks each step by matching terms and by beta reduction and never
unfolds the definition or its loops. -/
meta def implementsProof (funs : Name) (funsVal h F : Lean.Expr) (r : Reflected)
    (argsAgree resultAgree : Name) (transfer : Name := ``ImplementsA.transferAgree) :
    MetaM Lean.Expr := do
  let hTy ← inferType h
  let #[α, γ, ia, ic, aborts, m, entry, f, pre, post] := hTy.getAppArgs
    | throwError "verified_compile: the compiler's theorem {hTy}"
  let β := r.argsType
  let δ := r.resultType
  let hF ← withLocalDeclD `y β fun y => do
    let a := mkApp f (mkApp r.flatArgs y)
    let get := a.headBeta
    let #[_, _, _, fv, env] := get.getAppArgs
      | throwError "verified_compile: the meaning {get}"
    let get' := get.replace fun e => if e.isConstOf funs then some funsVal else none
    let step ← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a get')
    let chain ← getChain funsVal fv env
    let some (_, _, b) := (← inferType chain).eq?
      | throwError "verified_compile: the meaning of {get}"
    mkLambdaFVars #[y] (← transHint (← transHint step chain) (← meaningAt r F y b))
  return mkAppN (mkConst transfer)
    #[α, β, γ, δ, ia, ← userInst β, ic, ← userInst δ, aborts, m, entry, f, pre, post, h,
      r.flatArgs, r.flatResult, F, hF, mkConst argsAgree, mkConst resultAgree]

/-- `implementsProof` for a wrapper, whose theorem `h` is `ImplementsTables`, or, with
`ImplementsTablesAligned.transferAgree` for `transfer`, `ImplementsTablesAligned`. -/
meta def wrapperProof (funs : Name) (funsVal h F : Lean.Expr) (r : Reflected)
    (argsAgree resultAgree : Name) (transfer : Name := ``ImplementsTables.transferAgree) :
    MetaM Lean.Expr := do
  let hTy ← inferType h
  let #[α, γ, ia, ic, aborts, m, entry, f, tables, pre, post] := hTy.getAppArgs
    | throwError "verified_compile: the wrapper's theorem {hTy}"
  let β := r.argsType
  let δ := r.resultType
  let hF ← withLocalDeclD `y β fun y => do
    let a := mkApp f (mkApp r.flatArgs y)
    let get := a.headBeta
    let #[_, _, _, fv, env] := get.getAppArgs
      | throwError "verified_compile: the meaning {get}"
    let get' := get.replace fun e => if e.isConstOf funs then some funsVal else none
    let step ← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a get')
    -- The callee, a projection of the wrapper's record.
    let chain ← getChain funsVal (← whnf fv) env
    let some (_, _, b) := (← inferType chain).eq?
      | throwError "verified_compile: the meaning of {get}"
    mkLambdaFVars #[y] (← transHint (← transHint step chain) (← meaningAt r F y b))
  return mkAppN (mkConst transfer)
    #[α, β, γ, δ, ia, ← userInst β, ic, ← userInst δ, aborts, m, entry, f, tables, pre, post,
      h, r.flatArgs, r.flatResult, F, hF, mkConst argsAgree, mkConst resultAgree]

meta def staticProof (funs : Name) (funsVal h F : Lean.Expr) (r : Reflected)
    (argsAgree resultAgree : Name) : MetaM Lean.Expr := do
  let hTy ← inferType h
  let #[α, γ, ia, ic, pool, aborts, m, entry, f, tables, pre, post] := hTy.getAppArgs
    | throwError "verified_compile: the static theorem {hTy}"
  let β := r.argsType
  let δ := r.resultType
  let hF ← withLocalDeclD `y β fun y => do
    let a := mkApp f (mkApp r.flatArgs y)
    let get := a.headBeta
    let #[_, _, _, fv, env] := get.getAppArgs
      | throwError "verified_compile: the meaning {get}"
    let get' := get.replace fun e => if e.isConstOf funs then some funsVal else none
    let step ← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a get')
    let chain ← getChain funsVal (← whnf fv) env
    let some (_, _, b) := (← inferType chain).eq?
      | throwError "verified_compile: the meaning of {get}"
    mkLambdaFVars #[y] (← transHint (← transHint step chain) (← meaningAt r F y b))
  return mkAppN (mkConst ``ImplementsStatic.transferAgree)
    #[α, β, γ, δ, ia, ← userInst β, ic, ← userInst δ, pool, aborts, m, entry, f,
      tables, pre, post, h, r.flatArgs, r.flatResult, F, hF, mkConst argsAgree,
      mkConst resultAgree]

/-- The theorem `proof` about the module of `compileWith` carried to the module that keeps the
exports of `alloc`, `release`, and the names `names?` (`Verified.selectExports`), when the option
`(exports := …)` gives them, and `proof` itself otherwise. -/
meta def selectProof (names? : Option Lean.Expr) (proof : Lean.Expr) : MetaM Lean.Expr := do
  let some names := names? | return proof
  let ty ← instantiateMVars (← inferType proof)
  let transfer ← match ty.getAppFn.constName? with
    | some ``LeanExe.Pipeline.ImplementsA => pure ``LeanExe.Pipeline.ImplementsA.selectExports
    | some ``LeanExe.Pipeline.ImplementsAligned =>
      pure ``LeanExe.Pipeline.ImplementsAligned.selectExports
    | some ``Verified.ImplementsTables => pure ``Verified.ImplementsTables.selectExports
    | some ``Verified.ImplementsTablesAligned =>
      pure ``Verified.ImplementsTablesAligned.selectExports
    | some ``Verified.ImplementsStatic => pure ``Verified.ImplementsStatic.selectExports
    | _ => throwError "verified_compile: no theorem carries {ty} to the selected exports"
  mkAppM transfer #[names, proof]

/-- `h` with `Prog.depthFuns prog` in its type replaced by `Prog.depthFunsStated prog`
(`Prog.depthFuns_eq_stated`), and `h` itself when its type holds no `Prog.depthFuns`.  A wrapper's
theorem states its index as `2 + S.length + prog.depthFuns.length + j`, and the kernel compared
that index with the claim's numeral by computing the flag `depth` from the body of every function
of the program. -/
meta def statedIndex (h : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← instantiateMVars (← inferType h)
  let some df := ty.find? (·.isAppOfArity ``Prog.depthFuns 2) | return h
  let stated := mkAppN (Lean.mkConst ``Prog.depthFunsStated) df.getAppArgs
  let motive ← withLocalDeclD `l (← inferType df) fun l =>
    mkLambdaFVars #[l] (ty.replace fun e => if e == df then some l else none)
  let cast ← mkEqNDRec motive h (← mkAppM ``Prog.depthFuns_eq_stated #[df.appArg!])
  mkExpectedTypeHint cast (ty.replace fun e => if e == df then some stated else none)

meta def addStaticTheorem (base name : Name) (funsVal h : Lean.Expr) (r : Reflected)
    (index : Nat) (tables? : Option Lean.Expr := none) (names? : Option Lean.Expr := none) :
    MetaM Unit := do
  let h ← statedIndex (← mkAppM ``ImplementsStatic.lean #[h])
  let simple := Name.mkSimple r.name.getString!
  let proof ← selectProof names? (← staticProof (base ++ `funs) funsVal h (← leanFun r) r
    (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree))
  let ty ← inferType proof
  let args := ty.getAppArgs
  let tables := tables?.getD args[9]!
  let claim := mkAppN ty.getAppFn (args.set! 4 (mkConst (base ++ `literalPool))
    |>.set! 6 (mkConst (base ++ `module)) |>.set! 7 (mkNatLit index)
    |>.set! 9 tables |>.set! 10 (← Core.betaReduce args[10]!)
    |>.set! 11 (← Core.betaReduce args[11]!))
  addTheorem name claim proof

/-- The callee and the tables of a wrapper definition `fun params => g T₁ … Tₖ params`: `g` is a
listed definition and each `Tᵢ` a constant of type `Array UInt64`, which `g` takes as borrowed
arrays of words before the definition's own parameters. -/
meta def wrapperShape? (name : Name) (callees : List Callee) : MetaM (Option (Callee × List Name)) := do
  let info ← getConstInfoDefn name
  lambdaTelescope (← instantiateMVars info.value) fun params body => do
    let .const fn _ := body.getAppFn | return none
    let some callee := callees.find? (·.name == fn) | return none
    let args := body.getAppArgs
    unless params.size < args.size do return none
    let k := args.size - params.size
    unless args.extract k args.size == params do return none
    let words := mkApp (mkConst ``Array [.zero]) (mkConst ``UInt64)
    let mut tables := #[]
    for t in args.extract 0 k do
      let .const c _ := t | return none
      unless ← isDefEq (← inferType t) words do return none
      tables := tables.push c
    unless callee.sig.params.take k == List.replicate k (.array .word) &&
        (callee.sig.modes.take k).all (· == .borrowed) do
      throwError "verified_compile: {fn} must take the tables of {name} as borrowed arrays of \
        words before its other parameters"
    return some (callee, tables.toList)

/-- Reflects the wrapper definition `name`, which applies `callee` to the tables `tables` and its
own parameters, and adds `base.denote_eq`: the callee's meaning at the tables and the parameters
is the flattening of `name` at the parameters, from the callee's own equation. -/
meta def reflectWrapper (base name : Name) (callee : Callee) (tables : List Name) :
    MetaM Reflected := do
  let info ← getConstInfoDefn name
  lambdaTelescope (← instantiateMVars info.value) fun params body => do
    let types ← params.toList.mapM fun p => do tyOf (← inferType p)
    let resultShape ← shapeOf (← inferType body)
    let calleeEq := mkAppN (Lean.mkConst callee.denoteEq)
      (tables.toArray.map Lean.mkConst ++ params)
    let some (_, lhs, _) := (← inferType calleeEq).eq?
      | throwError "verified_compile: the equation of {callee.name}"
    let eq ← mkEq lhs (resultShape.apply (mkAppN (mkConst name) params))
    addTheorem (base ++ `denote_eq) (← mkForallFVars params eq)
      (← mkLambdaFVars params (← mkExpectedTypeHint calleeEq eq))
    let k := tables.length
    finishReflected base name params types resultShape.ty (← inferType body) callee.sig.aborts
      (callee.sig.modes.drop k) callee.sig.depth (base ++ `denote_eq)

/-- Adds `base.bound_eq` for the wrapper `name` of `callee`, whose bound is `boundName`: the
wrapper's bound at its arguments is the callee's bound at the tables and the arguments, or the
numeral that the callee's own equation states.  The proof is the chain of `Prog.bounds` from the
callee's index, which the kernel checks against the wrapper's bound by unfolding `Wrapper.bound`
and comparing the callee's index and environments. -/
meta def wrapperBoundEquation (base name boundName : Name) (callee : Callee)
    (progVal funsVal : Lean.Expr) : MetaM Unit := do
  let cb := callee.bound
  let info ← getConstInfoDefn name
  lambdaTelescope (← instantiateMVars info.value) fun params body => do
    let args := body.getAppArgs
    let k := args.size - params.size
    let owned (i : Nat) := callee.sig.mode i == .owned && !callee.sig.params[i]!.scalar
    let wTuple ← argsTuple
      (params.toList.zip ((List.range params.size).map fun i => owned (k + i)))
    let lhs := mkApp (mkConst boundName) wTuple
    let target := mkApp (mkConst cb.bound)
      (← argsTuple (args.toList.zip ((List.range args.size).map owned)))
    -- `Wrapper.bound tables w flags bounds env` unfolds to the credits of the callee's paid
    -- owned parameters plus `bounds.get w.callee env'`.  For a callee with a paid parameter, the
    -- sum is the callee's `bound`, the credits plus its entry `cost`, and otherwise the credits
    -- are 0.
    let some sum ← unfoldDefinition? ((← getConstInfoDefn boundName).value.beta #[wTuple])
      | throwError "verified_compile: the bound of {name}"
    let sum := sum.headBeta
    let (``HAdd.hAdd, #[_, _, _, _, credit, get]) := sum.getAppFnArgs
      | throwError "verified_compile: the bound of {name}: {sum}"
    let (``Env.credit, #[sel, _, envC]) := credit.getAppFnArgs
      | throwError "verified_compile: the credits of {name}: {credit}"
    let (``Sig.paidSel, #[g, pf]) := sel.getAppFnArgs
      | throwError "verified_compile: the credits of {name}: {sel}"
    let notFn := Lean.mkLambda `b .default (mkConst ``Bool)
      (mkApp (mkConst ``Bool.not) (.bvar 0))
    let unpaid := mkApp3 (mkConst ``List.all [Level.zero]) (mkConst ``Bool) pf notFn
    let unpaidV ← evalBool m!"whether {callee.name} has no paid parameter" unpaid
    let #[_, _, bounds, fv, env] := get.getAppArgs
      | throwError "verified_compile: the bound of {name}: {get}"
    let chain ← tableChain false progVal funsVal (← whnfR fv) env bounds.appArg!
    let some (_, _, chainRhs) := (← inferType chain).eq?
      | throwError "verified_compile: the bounds of {name}"
    checkEntryTarget m!"{name}" chainRhs target
    let hget ← mkExpectedTypeHint chain (← mkEq get target)
    let hlhs ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs sum)
    let (rhs, h) ← match unpaidV, cb.credited?, cb.numeralEq with
      | false, some credited, _ => do
        -- The kernel unfolds the callee's `bound` to compare it with the credits plus `cost`.
        let full := mkApp (mkConst credited) target.appArg!
        let hsum ← congr2 natAdd credit credit get target none (some hget)
        let hfull ← mkExpectedTypeHint (← mkEqRefl full) (← mkEq (mkApp2 natAdd credit target) full)
        pure (full, ← mkEqTrans hlhs (← mkEqTrans hsum hfull))
      | false, none, _ =>
        throwError "verified_compile: {callee.name} has a paid parameter but no bound with credits"
      | true, _, numeralEq? => do
        let hnone ← mkAppOptM ``Sig.paidSel_none
          #[some g, some pf, some (← evalEq unpaid (boolConst true))]
        let hzero ← mkAppM ``Env.credit_eq_zero #[hnone, envC]
        let hsum ← congr2 natAdd credit natZero get target (some hzero) (some hget)
        let h ← mkEqTrans hlhs (← mkEqTrans hsum (← mkAppM ``Nat.zero_add #[target]))
        match numeralEq? with
        | some n => do
          let hn := mkAppN (mkConst n) args
          let some (_, _, c) := (← inferType hn).eq?
            | throwError "verified_compile: the bound equation of {callee.name}"
          pure (c, ← mkEqTrans h hn)
        | none => pure (target, h)
    addTheorem (base ++ `bound_eq) (← mkForallFVars params (← mkEq lhs rhs))
      (← mkLambdaFVars params h)

/-- `h0` with `old`, a table's entry `table.get f` in its statement, replaced by the function's own
entry, from `chainAt env : old env = own`.  The kernel then never compares the table's entry with
the function's own, which would unfold the compiler's bound. -/
meta def rewriteEntry (h0 old : Lean.Expr) (chainAt : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  let .forallE _ envTy _ _ ← inferType old
    | throwError "verified_compile: the table entry {old}"
  let hfun ← withLocalDeclD `env envTy fun env => do
    let chain ← chainAt env
    let some (_, _, own) := (← inferType chain).eq?
      | throwError "verified_compile: the table entry {old}"
    mkLambdaFVars #[env] (← mkExpectedTypeHint chain (← mkEq (mkApp old env) own))
  let hfun ← mkAppM ``funext #[hfun]
  let some (_, _, new) := (← inferType hfun).eq?
    | throwError "verified_compile: the table entry {old}"
  let ty ← instantiateMVars (← inferType h0)
  let motive ← withLocalDeclD `B (← inferType old) fun B => do
    mkLambdaFVars #[B] (ty.replace fun e => if e == old then some B else none)
  let h ← mkAppM ``Eq.mp #[← mkCongrArg motive hfun, h0]
  mkExpectedTypeHint h (ty.replace fun e => if e == old then some new else none)

/-- The most positions that the reflector accepts in a function whose code takes the call depth.
Wasmtime 44 on aarch64 keeps 8 bytes for each value live across a call and 16 bytes per frame, so
`depthLimit` frames of 32 positions take at most 272,000 bytes of its 512 KiB default stack, and
the rest holds the functions without the depth parameter at the top of the chain.  The example
`Recursion.deep` runs a frame of 32 positions, 26 of them live across the self-call, at depth 999,
and its deepest frame calls two functions without the depth parameter. -/
meta def depthPositions : Nat := 32

/-- Rejects a function whose code takes the call depth and needs more than `depthPositions`
positions, from its body `body`. -/
meta def checkPositions (name : Name) (body : Lean.Expr) : MetaM Unit := do
  let n ← kernelWhnf (← mkAppM ``positions #[body, toExpr true])
  let some k := natOf n
    | throwError "verified_compile: cannot evaluate the positions of {name}"
  if k > depthPositions then
    throwError "verified_compile: the code of {name} takes the call depth and needs {k} \
      positions, more than the {depthPositions} that {depthLimit} nested calls may use"

/-- `FVar.there (… (FVar.there FVar.here))` with `k` applications of `there`. -/
meta def fvarStx {m : Type → Type} [Monad m] [MonadQuotation m] : Nat → m Term
  | 0 => `(Verified.FVar.here)
  | k + 1 => do `(Verified.FVar.there $(← fvarStx k))

structure ProgramReflection where
  sigs : List Sig := []
  /-- The term of `sigs`.  Each definition extends it by one `List.cons`, so that the terms of all
  the program's declarations share it: a new list literal for each definition gave each term its
  own copy of every earlier signature. -/
  sigsExpr : Lean.Expr := listExpr (Lean.mkConst ``Sig) []
  prog : Lean.Expr := Lean.mkConst ``Prog.nil
  funs : Lean.Expr := Lean.mkConst ``Funs.nil
  meaning : Lean.Expr := Lean.mkConst ``Prog.Meaning.nil
  out : Array Reflected := #[]
  callees : List Callee := []
  wraps : Array (Reflected × Callee × List Nat) := #[]
  tableNames : Array Name := #[]

private meta def closedReflectionExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasLevelMVar || e.hasFVar then
    throwError "verified_compile: an expression remains open between definitions: {e}"
  return e

private meta def closeReflected (r : Reflected) : MetaM Reflected := do
  return { r with
    argsType := ← closedReflectionExpr r.argsType
    resultType := ← closedReflectionExpr r.resultType
    flatArgs := ← closedReflectionExpr r.flatArgs
    flatResult := ← closedReflectionExpr r.flatResult }

private meta def closeReflection (state : ProgramReflection) : MetaM ProgramReflection := do
  return { state with
    prog := ← closedReflectionExpr state.prog
    funs := ← closedReflectionExpr state.funs
    meaning := ← closedReflectionExpr state.meaning
    out := ← state.out.mapM closeReflected
    wraps := ← state.wraps.mapM fun (r, callee, indices) => do
      return (← closeReflected r, callee, indices) }

/-- Adds `fbase.sig_eq : f.sig = f.sigWith aborts depth` for the function or tail loop `f` over the
signatures `sigs`, with `sig` and `sigWith` its kind's, and returns the flags as literals and the
theorem.  Its check evaluates the body's flags once; the program's terms hold the stated flags. -/
meta def addSigEq (fbase sig sigWith : Name) (sigs f : Lean.Expr) (aborts depth : Bool) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let a := toExpr aborts
  let d := toExpr depth
  let lhs := mkApp2 (mkConst sig) sigs f
  let stmt ← mkEq lhs (mkApp4 (mkConst sigWith) sigs f a d)
  addTheorem (fbase ++ `sig_eq) stmt (← mkExpectedTypeHint (← mkEqRefl lhs) stmt)
  return (a, d, mkConst (fbase ++ `sig_eq))

meta def reflectProgramFunction (base name : Name) (state : ProgramReflection) :
    TermElabM ProgramReflection := do
  let mut sigs := state.sigs
  let mut prog := state.prog
  let mut funs := state.funs
  let mut meaning := state.meaning
  let mut out := state.out
  let mut callees := state.callees
  let mut wraps := state.wraps
  let mut tableNames := state.tableNames
  let start ← IO.monoMsNow
  trace[Verified.reflect] "reflect {name}, {(← getRemainingHeartbeats) / 1000} heartbeats remaining"
  let sigsExpr := state.sigsExpr
  let fbase := base ++ Name.mkSimple name.getString!
  -- A wrapper passes constant tables to a listed function; it is no function of the
  -- program, and the module exports it after the entries.
  if let some (callee, tnames) ← wrapperShape? name callees then
    let mut idxs := #[]
    for t in tnames do
      match tableNames.findIdx? (· == t) with
      | some i => idxs := idxs.push i
      | none =>
        idxs := idxs.push tableNames.size
        tableNames := tableNames.push t
    wraps := wraps.push (← reflectWrapper fbase name callee tnames, callee, idxs.toList)
    return ← closeReflection { sigs, sigsExpr, prog, funs, meaning, out, callees, wraps, tableNames }
  let f := Lean.mkConst (fbase ++ `func)
  -- `getUnfoldEqnFor?` also returns the unfolding equation of a definition that is not
  -- recursive when an imported module has generated it, so recursion is tested first.
  let eqn? ← if ← isRecursiveDefinition name then getUnfoldEqnFor? name else pure none
  let (r, sigE, kind) ← match eqn? with
    | none =>
      let r ← reflectDefinition fbase name sigsExpr funs prog callees
      if r.depth then checkPositions name (mkApp2 (mkConst ``Func.body) sigsExpr f)
      let sig := sigExpr ⟨r.params, r.result, r.aborts, r.modes, r.depth⟩
      let (a, d, hs) ← addSigEq fbase ``Func.sig ``Func.sigWith sigsExpr f r.aborts r.depth
      meaning := mkAppN (Lean.mkConst ``Prog.Meaning.cons)
        #[sigsExpr, f, a, d, hs, prog, funs, meaning]
      funs := mkAppN (Lean.mkConst ``Funs.cons) #[sigsExpr, sig,
        mkAppN (Lean.mkConst ``Func.denote) #[sigsExpr, f, funs], funs]
      prog := mkAppN (Lean.mkConst ``Prog.cons) #[sigsExpr, f, a, d, hs, prog]
      pure (r, sig, ``Func)
    | some eqName =>
      if verified.tailLoops.get (← getOptions) && (← isTailDefinition name eqName) then
        let r ← reflectTailSource fbase name eqName sigsExpr funs prog callees
        if r.depth then
          let positions ← kernelWhnf (← mkAppM ``TailFunc.positions #[f])
          let some n := natOf positions
            | throwError "verified_compile: cannot evaluate the tail positions of {name}"
          if n > depthPositions then
            throwError "verified_compile: tail function {name} takes call depth and needs {n} positions, more than {depthPositions}"
        let sig := sigExpr ⟨r.params, r.result, r.aborts, r.modes, r.depth⟩
        let (a, d, hs) ← addSigEq fbase ``TailFunc.sig ``TailFunc.sigWith sigsExpr f r.aborts r.depth
        let M := Lean.mkConst (fbase ++ `meaning)
        meaning := mkAppN (Lean.mkConst ``Prog.Meaning.consTail)
          #[sigsExpr, f, a, d, hs, prog, funs, M, meaning, Lean.mkConst (fbase ++ `decreases),
            Lean.mkConst (fbase ++ `fixed)]
        funs := mkAppN (Lean.mkConst ``Funs.cons) #[sigsExpr, sig, M, funs]
        prog := mkAppN (Lean.mkConst ``Prog.consTail) #[sigsExpr, f, a, d, hs, prog]
        pure (r, sig, ``TailFunc)
      else
        let r ← reflectRecursive fbase name eqName sigsExpr funs prog meaning callees
        checkPositions name (mkApp2 (mkConst ``RecFunc.body) sigsExpr f)
        let sig := sigExpr ⟨r.params, r.result, r.aborts, r.modes, r.depth⟩
        let M := Lean.mkConst (fbase ++ `meaning)
        meaning := mkAppN (Lean.mkConst ``Prog.Meaning.consRec)
          #[sigsExpr, f, prog, funs, M, meaning, Lean.mkConst (fbase ++ `fixed)]
        funs := mkAppN (Lean.mkConst ``Funs.cons) #[sigsExpr, sig, M, funs]
        prog := mkAppN (Lean.mkConst ``Prog.consRec) #[sigsExpr, f, prog]
        pure (r, sig, ``RecFunc)
  let sig : Sig := ⟨r.params, r.result, r.aborts, r.modes, r.depth⟩
  sigs := sig :: sigs
  let sigsExpr := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) (Lean.mkConst ``Sig) sigE sigsExpr
  -- The kernel checks a chain of `Prog.cons` node by node in every declaration that holds it, so
  -- the chain is named prefix by prefix and each later term holds a constant, whose type the
  -- kernel takes as declared.
  let prefixName := base ++ Name.mkSimple s!"prefix_{sigs.length - 1}"
  addDefinition prefixName (mkApp (Lean.mkConst ``Prog) sigsExpr) prog
  prog := Lean.mkConst prefixName
  -- The flags of the new prefix as a literal, for the evaluations of the definitions after it
  -- (`flagsFor`), from those of the prefix before it.
  let prevFlags ← flagsFor state.sigsExpr state.prog
  let ps ← evalBoolList m!"the parameter flags of {name}"
    (← mkAppM (kind ++ `paidParams) #[f, prevFlags])
  let pr ← evalBool m!"whether the result of {name} is paid"
    (← mkAppM (kind ++ `paidResult) #[f, prevFlags])
  let literal := mkAppN (Lean.mkConst ``Flags.cons) #[state.sigsExpr, sigE, toExpr ps, toExpr pr,
    if prevFlags.isAppOf ``Flags.cons then prevFlags else Lean.mkConst ``Flags.nil]
  modifyEnv fun env => flagsLiterals.modifyState env (·.insert prefixName literal)
  let some bound := r.bound? | throwError "verified_compile: the bound of {name}"
  callees := { name := name, sig := sig, denoteEq := r.meaningEq, bound } :: callees
  out := out.push r
  trace[Verified.reflect] "reflected {name} in {(← IO.monoMsNow) - start} ms, \
    {(← getRemainingHeartbeats) / 1000} heartbeats remaining"
  closeReflection { sigs, sigsExpr, prog, funs, meaning, out, callees, wraps, tableNames }

structure MaterializedProgram where
  base : Name

meta def materializeProgram (base : Name) (state : ProgramReflection)
    (poolOverride? : Option Lean.Expr := none) (minPages : Nat := 16)
    (exports? : Option Lean.Expr := none) : TermElabM MaterializedProgram := do
  let prog := state.prog
  let funs := state.funs
  let meaning := state.meaning
  let out := state.out
  let wraps := state.wraps
  let tableNames := state.tableNames
  let sigsExpr := state.sigsExpr
  addDefinition (base ++ `program) (mkApp (Lean.mkConst ``Prog) sigsExpr) prog
  addDefinition (base ++ `funs) (mkApp (Lean.mkConst ``Funs) sigsExpr) funs
  addTheorem (base ++ `meaning)
    (mkApp3 (Lean.mkConst ``Prog.Meaning) sigsExpr (Lean.mkConst (base ++ `program))
      (Lean.mkConst (base ++ `funs))) meaning
  let words := mkApp (Lean.mkConst ``Array [.zero]) (Lean.mkConst ``UInt64)
  addDefinition (base ++ `tables) (mkApp (Lean.mkConst ``List [.zero]) words)
    (listExpr words (tableNames.toList.map Lean.mkConst))
  let T := mkApp2 (Lean.mkConst ``List.length [.zero]) words
    (Lean.mkConst (base ++ `tables))
  let mut wexprs : Array Lean.Expr := #[]
  for (r, callee, idxs) in wraps do
    let some pos := out.findIdx? (·.name == callee.name)
      | throwError "verified_compile: the callee {callee.name}"
    let fvarTy := mkApp2 (Lean.mkConst ``FVar) sigsExpr (sigExpr callee.sig)
    let fvar ← Term.elabTermEnsuringType (← fvarStx (out.size - 1 - pos)) (some fvarTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let fvar ← instantiateMVars fvar
    let fins ← idxs.mapM fun i => do
      mkAppM ``Fin.mk #[mkNatLit i, ← mkDecideProof (← mkLt (mkNatLit i) T)]
    wexprs := wexprs.push (mkAppN (Lean.mkConst ``Wrapper.mk)
      #[sigsExpr, T, toExpr r.name.getString!, listExpr (mkApp (Lean.mkConst ``Fin) T) fins,
        ctxExpr r.params, tyExpr r.result, toExpr callee.sig.aborts,
        modesExpr callee.sig.modes, toExpr callee.sig.depth, fvar, ← mkEqRefl (toExpr true)])
  let wrapperTy := mkApp2 (Lean.mkConst ``Wrapper) sigsExpr T
  addDefinition (base ++ `wrappers) (mkApp (Lean.mkConst ``List [.zero]) wrapperTy)
    (listExpr wrapperTy wexprs.toList)
  let pool ← match poolOverride? with
    | none => mkAppM ``Prog.literalPool #[Lean.mkConst (base ++ `program),
        ← mkAppM ``tablesEnd #[Lean.mkConst (base ++ `tables)]]
    | some pool => do
      let expected ← mkExpectedTypeHint pool (Lean.mkConst ``Bytes.LiteralPool)
      closedReflectionExpr expected
  addDefinition (base ++ `literalPool) (Lean.mkConst ``Bytes.LiteralPool) pool
  let compiled := mkAppN (Lean.mkConst ``compileWith) #[sigsExpr, Lean.mkConst (base ++ `program),
    Lean.mkConst (base ++ `tables), Lean.mkConst (base ++ `wrappers),
    Lean.mkConst (base ++ `literalPool), mkNatLit minPages]
  addDefinition (base ++ `module) (Lean.mkConst ``Wasm.Module) <| match exports? with
    | none => compiled
    | some names => mkApp2 (Lean.mkConst ``selectExports) names compiled
  return { base }

/-- The names under which `Verified.compileWith` exports the runtime's functions, globals, and
memory, which no exported definition may take. -/
meta def runtimeExports : List String := ["alloc", "release", "allocCount", "freeCount", "memory"]

/-- The tables of the wrappers among `names`: the constants of type `Array UInt64` to which a
listed definition's value applies another listed definition before its own parameters.  The test
accepts any listed callee, where `wrapperShape?` accepts only one reflected before the wrapper, so
it may evaluate the tables of a definition that the reflector then rejects. -/
meta def wrapperTables (names : Array Name) : MetaM (List Name) := do
  let words := mkApp (mkConst ``Array [.zero]) (mkConst ``UInt64)
  let mut tables := []
  for name in names do
    let info ← getConstInfoDefn name
    let found ← lambdaTelescope (← instantiateMVars info.value) fun params body => do
      let .const fn _ := body.getAppFn | return []
      unless names.contains fn do return []
      let args := body.getAppArgs
      unless params.size < args.size do return []
      let k := args.size - params.size
      unless args.extract k args.size == params do return []
      let mut found := []
      for t in args.extract 0 k do
        let .const c _ := t | return []
        unless ← isDefEq (← inferType t) words do return []
        found := found ++ [c]
      return found
    tables := tables ++ found.filter (!tables.contains ·)
  return tables

/-- Rejects, before the reflection, an exported definition named like an export of the runtime and
a table that the interpreter cannot evaluate, such as a table of another module that the program's
module imports without `public meta import`.  The command would otherwise report the table after
the reflection of every definition, when it evaluates the literal pool, and the name only when a
tool validates the emitted module. -/
meta def checkBeforeReflection (names exported : Array Name) : MetaM Unit := do
  for name in exported do
    if runtimeExports.contains name.getString! then
      throwError "verified_compile: {name.getString!} is a reserved module export"
  for t in ← wrapperTables names do
    try discard <| evalTable t catch e =>
      throwError "verified_compile: cannot evaluate the table {t}: {e.toMessageData}"

/-- Adds `p.code_eq_k : p.module.funcs[k]? = some p.code_k` for the program `p` named `base`.  The
proof is `rfl` on `p.moduleStated` (`p.module_eq_stated`), so the kernel computes the function once,
in this check, and compares it with the literal `p.code_k`. -/
meta def addCodeEq (base : Name) (k : Nat) : MetaM Unit := do
  let lookup (m : Lean.Expr) : MetaM Lean.Expr := do
    mkAppM ``GetElem?.getElem? #[← mkAppM ``Wasm.Module.funcs #[m], mkNatLit k]
  let code ← mkAppM ``Option.some #[Lean.mkConst (codeName base k)]
  let stated ← mkExpectedTypeHint (← mkEqRefl code)
    (← mkEq (← lookup (Lean.mkConst (base ++ `moduleStated))) code)
  let motive ← withLocalDeclD `m (Lean.mkConst ``Wasm.Module) fun m => do
    mkLambdaFVars #[m] (← lookup m)
  let proof ← mkEqTrans (← mkCongrArg motive (Lean.mkConst (base ++ `module_eq_stated))) stated
  addTheorem (codeEqName base k) (← mkEq (← lookup (Lean.mkConst (base ++ `module))) code) proof

/-- The kind of a function's theorem, from which `verified_compile` states its native one. -/
inductive NativeKind where
  | plain
  | tables
  | static

syntax (name := verifiedCompile) "verified_compile " (atomic("(" &"pages") " := " num ")")?
  (atomic("(" &"cap") " := " num ")")? (atomic("(" &"exports") " := " "[" ident,* "]" ")")?
  ident " := " "[" ident,* "]" : command

/-- `verified_compile p := [f, g, …]` adds the program `p.program` of the listed definitions, in
order, each of which may call those before it and, when recursive, itself; the meanings
`p.funs` of its functions and the proof `p.meaning : Prog.Meaning p.program p.funs`; the module
`p.module`; the tables `p.tables` and the wrappers `p.wrappers`; for each definition `f`, the
theorem `p.f.implements` that the module computes `f`, at the function's index, at its exported
entry when its code takes the call depth, or, for a wrapper, at the wrapper's entry from a store
that holds the tables; for each definition `f` of a program without byte literals, the theorem
`p.f.aligned`, with the arguments of `p.f.implements`, that from an input whose heap, consumed
objects, and read regions are aligned, the run of the entry at every fuel from some bound on makes
only aligned 64-bit accesses inside memory, and the final heap and the result's blocks are
aligned; `p.initial`, that the store in which the module starts satisfies the allocator invariant
and holds the tables; for each function `k` of the module, the literal `p.code_k` and
`p.code_eq_k : p.module.funcs[k]? = some p.code_k`, on which the checks of one function evaluate;
`p.inSubset`, that the module is in the subset that the translator to C accepts, when it is, from
the theorems `p.native_part_k`, one per function, which also give the callees of each function's C
function as `p.translation_infos` lists them; when the module
translates, its translation `p.translation` to C, with `lx_mem` of `nativeCap` pages or of the
`cap` that the option `(cap := C)` gives, the list
`p.translation_funcs` of the functions that the translation contains, the equation
`p.translation_eq`, and, for each definition `f` whose function the translation contains, the
theorem `p.f.native` that the C function computes `f` as `p.f.implements` states, for an
`ImplementsA`, an `ImplementsTables`, or an `ImplementsStatic` theorem; with the option
`verified_compile.alignedNative`, for a program without byte literals, the translation
`p.translationAligned` without the test of alignment, the equation `p.translationAligned_eq`, and,
for each definition `f` whose function it contains, the theorem `p.f.nativeAligned` that the C
function computes `f` as `p.f.implements` states from an aligned input, as `NativeAlignedImpl` or
`NativeTablesAlignedImpl` states it; and `p.bytes`, the module's bytes with all the functions'
theorems.  The option `(pages := N)` starts the module's memory with `N` pages, 16 by default, or
more when its static data needs them, `(cap := C)` gives the translation `C` pages of `lx_mem`, and
`(exports := [f, g, …])`, whose definitions must be among the listed ones, makes `p.module` the
module of `compileWith` with only the exports of `alloc`, `release`, and the chosen definitions
(`Verified.selectExports`).  The module's functions, entries, and indices are those without the
option, and every theorem of a definition, exported or not, states the same claim of `p.module`,
carried from the module of `compileWith` by `LeanExe.Pipeline.ImplementsA.selectExports` and its
counterparts, since a run of a module does not read its exports.  `p.initial` then states its claim
of `p.module` too.  Each option may appear alone, and the options appear in this order. -/
@[command_elab verifiedCompile]
meta def elabVerifiedCompile : CommandElab
  | `(verified_compile $[(pages := $pages?)]? $[(cap := $cap?)]? $[(exports := [$chosen?,*])]?
      $target := [$sources,*]) => do
    let minPages : Nat := (pages?.map (·.getNat)).getD 16
    let pagesLit : Term := Syntax.mkNumLit (toString minPages)
    let capNat : Nat := (cap?.map (·.getNat)).getD LeanExe.Native.nativeCap
    let capTerm : Term ← match cap? with
      | some c => pure c
      | none => `(LeanExe.Native.nativeCap)
    let names ← sources.getElems.mapM fun s => liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    -- The option `(exports := …)`: the names of the chosen definitions, each one of the list.
    let exported? ← chosen?.mapM fun chosen => chosen.getElems.mapM fun c => do
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
      unless names.contains name do
        throwErrorAt c "verified_compile: {name} is not among the listed definitions"
      return name
    let names? : Option Lean.Expr := exported?.map fun exported =>
      toExpr (exported.toList.map (·.getString!))
    let start ← IO.monoMsNow
    let base := (← getCurrNamespace) ++ target.getId
    liftTermElabM <| checkBeforeReflection names (exported?.getD names)
    requireRecursiveTypes "verified_compile" names
    let mut state : ProgramReflection := {}
    for name in names do
      state ← liftTermElabM (reflectProgramFunction base name state)
    discard <| liftTermElabM
      (materializeProgram base state (minPages := minPages) (exports? := names?))
    let reflected := state.out
    let wraps := state.wraps
    let tableNames := state.tableNames
    let funsVal := state.funs
    let pool ← try liftTermElabM (evalPool (base ++ `literalPool)) catch e =>
      throwError "verified_compile: cannot evaluate the literal pool: {e.toMessageData}"
    -- The pool's values are the program's nonempty byte literals without repetitions, so compiled
    -- code decides whether the program has any, where Meta's test that `Prog.literals` of the
    -- program is `[]` walked every body (1.8 s for the 44 functions of the pump step).
    let hasLiterals := !pool.values.isEmpty
    let noLiteralsName := base ++ `noLiterals
    unless hasLiterals do
      liftTermElabM do
        let literals ← mkAppM ``Prog.literals #[mkConst (base ++ `program)]
        let empty := listExpr (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) []
        let proposition ← mkEq literals empty
        let proof ← Term.elabTermEnsuringType (← `(by decide +kernel)) proposition
        Term.synthesizeSyntheticMVarsNoPostponing
        addTheorem noLiteralsName proposition (← instantiateMVars proof)
    let noLiterals := mkIdent noLiteralsName
    -- The literal pool as a literal, `p.literalPoolStated`, and the module of `compileWithStated`
    -- at it, `p.moduleStated`, with `p.module_eq_stated : p.module = p.moduleStated`.  The checks
    -- by evaluation below rewrite `p.module` to `p.moduleStated` before `decide +kernel`, so that
    -- the kernel neither evaluates the pool again nor computes a function's flag `depth` from its
    -- body (`Verified.CompileStated`).
    let poolEqId := mkIdent (base ++ `literalPool_eq)
    let moduleEqId := mkIdent (base ++ `module_eq_stated)
    let poolOptions := maxRecDepth.set (← getOptions) 100000
    liftCoreM <| withReader (fun ctx => { ctx.setOptions poolOptions with maxRecDepth := 100000 }) do
      addLiteral (base ++ `literalPoolStated) (Lean.mkConst ``Bytes.LiteralPool)
        (mkApp2 (Lean.mkConst ``Bytes.LiteralPool.mk) (mkNatLit pool.base) (toExpr pool.values))
    let valuesProof ← if hasLiterals then `(by decide +kernel) else
      `(congrArg Verified.Bytes.LiteralPool.values (Verified.Prog.literalPool_of_literals_nil
        $noLiterals (Verified.tablesEnd $(mkIdent (base ++ `tables)))))
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $(mkIdent (target.getId ++ `literalPool_eq)) :
          $(mkIdent (base ++ `literalPool)) = $(mkIdent (base ++ `literalPoolStated)) :=
        Verified.Bytes.LiteralPool.eq_mk (by decide +kernel) $valuesProof))
    liftTermElabM do
      let progE := Lean.mkConst (base ++ `program)
      let sigsE := (← inferType progE).appArg!
      let args := #[sigsE, progE, Lean.mkConst (base ++ `tables), Lean.mkConst (base ++ `wrappers)]
      let stated := mkAppN (Lean.mkConst ``compileWithStated)
        (args ++ #[Lean.mkConst (base ++ `literalPoolStated), mkNatLit minPages])
      let eq ← mkAppOptM ``compileWith_eq_stated ((args ++ #[Lean.mkConst (base ++ `literalPool),
        Lean.mkConst (base ++ `literalPoolStated), Lean.mkConst (base ++ `literalPool_eq),
        mkNatLit minPages]).map some)
      let (stated, eq) ← match names? with
        | none => pure (stated, eq)
        | some names => do
          let select := mkApp (Lean.mkConst ``selectExports) names
          pure (mkApp select stated, ← mkCongrArg select eq)
      addLiteral (base ++ `moduleStated) (Lean.mkConst ``Wasm.Module) stated
      let claim ← mkEq (Lean.mkConst (base ++ `module)) (Lean.mkConst (base ++ `moduleStated))
      addTheorem (base ++ `module_eq_stated) claim (← mkExpectedTypeHint eq claim)
    -- Each function of the module as a literal, `p.code_k`, from compiled code, and
    -- `p.code_eq_k`.  The checks by evaluation of one function, `p.func_ok_k`, `p.native_part_k`,
    -- and `p.f.uniform`, evaluate the literal, where each computed the function again.
    let evaluated ← try liftTermElabM (evalModule (base ++ `module)) catch e =>
      throwError "verified_compile: cannot evaluate the module: {e.toMessageData}"
    -- A literal of `n` instructions or bytes is a term nested `n` deep, which the kernel checks
    -- recursively.
    let literalOptions := maxRecDepth.set (← getOptions) 100000
    for k in [0:evaluated.funcs.length] do
      liftCoreM <| withReader (fun ctx => { ctx.setOptions literalOptions with maxRecDepth := 100000 }) do
        addLiteral (codeName base k) (Lean.mkConst ``Wasm.Function) (toExpr evaluated.funcs[k]!)
      liftTermElabM <| addCodeEq base k
    -- The proofs by evaluation of a statement about `p.module` and of one about the program's
    -- entries, `p.program.depthFuns`.
    let moduleDecide ← `(by rw [$moduleEqId:ident]; decide +kernel)
    let depthDecide ← `(by rw [Verified.Prog.depthFuns_eq_stated]; decide +kernel)
    -- The store in which the module starts.
    let initialProof ← if hasLiterals then
        `(Verified.compileWith_initialStaticStore (minPages := $pagesLit)
          $(mkIdent (base ++ `program)) $(mkIdent (base ++ `tables)) $(mkIdent (base ++ `wrappers))
          $(mkIdent (base ++ `literalPool)) rfl (by rw [$poolEqId:ident]; decide +kernel))
      else
        `(Verified.compileWith_initialStore (minPages := $pagesLit) $(mkIdent (base ++ `program))
          $(mkIdent (base ++ `tables)) $(mkIdent (base ++ `wrappers))
          (by decide +kernel) $noLiterals)
    match names? with
    | none =>
      elabCommand (← `(theorem $(mkIdent (target.getId ++ `initial)) : type_of% $initialProof :=
        $initialProof))
    | some _ =>
      -- The same theorem about `p.module`, whose store and memory cap do not depend on the
      -- exports.
      liftTermElabM do
        let proof ← Term.elabTerm initialProof none
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        let claim := (← instantiateMVars (← inferType proof)).replace fun e =>
          if e.isAppOf ``compileWith then some (mkConst (base ++ `module)) else none
        addTheorem (base ++ `initial) claim proof
    let progId := mkIdent (base ++ `program)
    let funsId := mkIdent (base ++ `funs)
    let meaningId := mkIdent (base ++ `meaning)
    let moduleId := mkIdent (base ++ `module)
    let tablesId := mkIdent (base ++ `tables)
    let wrappersId := mkIdent (base ++ `wrappers)
    let poolId := mkIdent (base ++ `literalPool)
    let staticCalls ← `(Verified.Prog.correctStaticWith (minPages := $pagesLit) $progId $funsId
      $meaningId $tablesId $wrappersId $poolId (Verified.Prog.covered_literalPool _ _))
    let n := reflected.size
    let mut claims : Array Term := #[]
    let mut proofs : Array Term := #[]
    let mut entries := 0
    let mut scalarCallees : List (Nat × Lean.Expr) := []
    -- Each function's simple name, the index of its theorem, and the kind of that theorem:
    -- `ImplementsA`, `ImplementsTables` for a wrapper, or `ImplementsStatic` with literals.
    let mut natives : Array (Name × Nat × NativeKind) := #[]
    for k in [0:n] do
      let r := reflected[k]!
      trace[Verified.reflect] "prove {r.name}, {(← IO.monoMsNow) - start} ms after the \
        command's start"
      let simple := Name.mkSimple r.name.getString!
      let implName := base ++ simple ++ `implements
      let fvar ← fvarStx (n - 1 - k)
      if hasLiterals then
        let index := if r.depth then 2 + n + entries else 2 + k
        let hEntry := depthDecide
        let (hImpl, hFree) ← if r.depth then
            let j := entries
            entries := entries + 1
            let impl ← `(Verified.Prog.correct_entryStaticWith (minPages := $pagesLit)
              $progId $funsId $meaningId $tablesId $wrappersId $fvar rfl (j := $(Lean.quote j))
              $hEntry $poolId (Verified.Prog.covered_literalPool _ _))
            let free ← if r.paid then
                `(Verified.Prog.entry_trapFreeStaticWith (minPages := $pagesLit)
                  $progId $funsId $meaningId $tablesId $wrappersId $fvar rfl (j := $(Lean.quote j))
                  $hEntry $poolId (Verified.Prog.covered_literalPool _ _))
              else
                `(Verified.Prog.entry_trapFreeStaticWith_unpaid (minPages := $pagesLit)
                  $progId $funsId $meaningId $tablesId $wrappersId $fvar rfl (j := $(Lean.quote j))
                  $hEntry (by decide +kernel) $poolId (Verified.Prog.covered_literalPool _ _))
            pure (impl, free)
          else if r.paid then
            pure (← `(Verified.FunSpec.implementsStaticBounded ($staticCalls $fvar 0) rfl),
              ← `(Verified.FunSpec.trapFreeStatic ($staticCalls $fvar 0) rfl))
          else
            pure (← `(Verified.FunSpec.implementsStaticBounded_unpaid ($staticCalls $fvar 0)
                rfl (by decide +kernel)),
              ← `(Verified.FunSpec.trapFreeStatic_unpaid ($staticCalls $fvar 0)
                rfl (by decide +kernel)))
        liftTermElabM do
          let impl ← Term.elabTerm hImpl none
          Term.synthesizeSyntheticMVarsNoPostponing
          addStaticTheorem base implName funsVal (← instantiateMVars impl) r index
            (names? := names?)
          let free ← Term.elabTerm hFree none
          Term.synthesizeSyntheticMVarsNoPostponing
          addStaticTheorem base (base ++ simple ++ `trapFree) funsVal
            (← instantiateMVars free) r index (names? := names?)
        claims := claims.push (← `(type_of% $(mkIdent implName)))
        proofs := proofs.push (mkIdent implName)
        natives := natives.push (simple, index, .static)
        continue
      -- The compiler's theorem at the function's index, or at its entry, the `j`-th, when its
      -- code takes the call depth.
      let (hStx, index) ← if r.depth then
          let j := entries
          entries := entries + 1
          pure (← `(Verified.Prog.correct_entryWith (minPages := $pagesLit)
            $progId $funsId $meaningId $tablesId $wrappersId $fvar rfl (j := $(Lean.quote j))
            $depthDecide $noLiterals), 2 + n + j)
        else if r.paid then
          pure (← `(Verified.ImplementsB.implementsA (Verified.FunSpec.implementsB
            (Verified.Prog.correctWith (minPages := $pagesLit) $progId $funsId $meaningId
              $tablesId $wrappersId $noLiterals $fvar 0)
            rfl)), 2 + k)
        else
          pure (← `(Verified.ImplementsB.implementsA (Verified.FunSpec.implementsB_unpaid
            (Verified.Prog.correctWith (minPages := $pagesLit) $progId $funsId $meaningId
              $tablesId $wrappersId $noLiterals $fvar 0)
            rfl (by decide +kernel))), 2 + k)
      -- The theorem for the flattened types, transferred to Lean's types: each argument is
      -- represented as its flattening is, and the flattening of the result represents it.
      liftTermElabM do
        let h ← Term.elabTerm (← `(Verified.ImplementsA.lean $hStx)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let h ← instantiateMVars h
        let F ← leanFun r
        let proof ← selectProof names? (← implementsProof (base ++ `funs) funsVal h F r
          (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree))
        -- The statement with the trap flag, the module, and the index as constants, and the
        -- precondition and postcondition beta-reduced.
        let ty ← inferType proof
        let args := ty.getAppArgs
        let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr r.aborts)
          |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit index)
          |>.set! 8 (← Core.betaReduce args[8]!) |>.set! 9 (← Core.betaReduce args[9]!))
        addTheorem implName claim proof
      -- The alignment theorem with the arguments of `p.f.implements`: from an aligned input, the
      -- run at every fuel from some bound on makes only aligned 64-bit accesses inside memory,
      -- and the final heap and the result's blocks are aligned.
      let alignedStx ← if r.depth then
          `(Verified.Prog.entry_alignedWith (minPages := $pagesLit)
            $progId $funsId $meaningId $tablesId $wrappersId
            $fvar rfl (j := $(Lean.quote (index - 2 - n))) $depthDecide $noLiterals)
        else
          `(Verified.Prog.implementsAlignedWith (minPages := $pagesLit)
            $progId $funsId $meaningId $tablesId $wrappersId $noLiterals $fvar rfl)
      liftTermElabM do
        let h ← Term.elabTerm (← `(Verified.ImplementsAligned.lean $alignedStx)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let h ← instantiateMVars h
        let proof ← selectProof names? (← implementsProof (base ++ `funs) funsVal h (← leanFun r) r
          (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree)
          ``ImplementsAligned.transferAgree)
        let ty ← inferType proof
        let args := ty.getAppArgs
        let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr r.aborts)
          |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit index)
          |>.set! 8 (← Core.betaReduce args[8]!) |>.set! 9 (← Core.betaReduce args[9]!))
        addTheorem (base ++ simple ++ `aligned) claim proof
      let uniform? ← liftTermElabM <| addScalarProof base r index fun i =>
        (scalarCallees.find? (fun pair => pair.1 == i)).map Prod.snd
      if let some uniform := uniform? then scalarCallees := (index, uniform) :: scalarCallees
      claims := claims.push (← `(type_of% $(mkIdent implName)))
      proofs := proofs.push (mkIdent implName)
      natives := natives.push (simple, index, .plain)
      -- The theorem without a trap, with the growth of `top` bounded by the function's bound on
      -- Lean's argument tuple.  For a function whose code takes no call depth, it holds when the
      -- bound fits, if the function may trap; for one whose code does, with the frames that the
      -- entry's depth 0 leaves, when its calls have enough frames and the bound fits.
      let boundId := mkIdent (base ++ simple ++ `bound)
      liftTermElabM do
        let progVal := (← getConstInfoDefn (base ++ `program)).value
        let (h, pre?, post) ← if r.depth then
            let frames ← evalNat (mkApp (mkConst ``framesAt) (toExpr (0 : UInt64)))
            let h0 ← Term.elabTerm (← if r.paid then
                `(Verified.Prog.entry_trapFreeWith (minPages := $pagesLit) $progId $funsId
                  $meaningId $tablesId $wrappersId $fvar rfl (hNoLiterals := $noLiterals) (j := $(Lean.quote (index - 2 - n)))
                  $depthDecide)
              else
                `(Verified.Prog.entry_trapFreeWith_unpaid (minPages := $pagesLit) $progId $funsId
                  $meaningId $tablesId $wrappersId $fvar rfl (hNoLiterals := $noLiterals) (j := $(Lean.quote (index - 2 - n)))
                  $depthDecide (by decide +kernel))) none
            Term.synthesizeSyntheticMVarsNoPostponing
            let h0 ← instantiateMVars h0
            -- The precondition
            -- `fun x heap store => fits.get f x = true ∧ Within … (bounds.get f x)`, with the
            -- credits before `bounds.get f x` for a function with a paid parameter.
            let (fitsFn, boundFn) ← lambdaTelescope (← inferType h0).getAppArgs[8]! fun _ pre => do
              let (``And, #[l, w]) := pre.getAppFnArgs
                | throwError "verified_compile: the precondition {pre}"
              let some (_, fl, _) := l.eq? | throwError "verified_compile: the precondition {pre}"
              let entry := if r.paid then w.appArg!.appArg! else w.appArg!
              return (fl.appFn!, entry.appFn!)
            let fv := boundFn.appArg!
            -- The chains hold the numeral of `framesAt 0`, which the kernel compares with
            -- `framesAt 0` by evaluating the subtraction of two words' values.
            let h0 ← rewriteEntry h0 boundFn fun env =>
              tableChain false progVal funsVal fv env frames
            let h0 ← rewriteEntry h0 fitsFn fun env => tableChain true progVal funsVal fv env frames
            let fitsId := mkIdent (base ++ simple ++ `fits)
            let fr := Lean.quote (natOf frames).get!
            pure (← mkAppM ``ImplementsA.lean #[h0],
              some (← `(fun x heap store => $fitsId $fr x = true ∧
                LeanExe.Pipeline.Heap.Within heap store $moduleId ($boundId $fr x))),
              ← `(fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + $boundId $fr x))
          else
            let h0 ← Term.elabTerm (← if r.paid then
                `(Verified.FunSpec.implementsB
                  (Verified.Prog.correctWith (minPages := $pagesLit) $progId $funsId $meaningId
                    $tablesId $wrappersId $noLiterals $fvar 0) rfl)
              else
                `(Verified.FunSpec.implementsB_unpaid
                  (Verified.Prog.correctWith (minPages := $pagesLit) $progId $funsId $meaningId
                    $tablesId $wrappersId $noLiterals $fvar 0) rfl (by decide +kernel))) none
            Term.synthesizeSyntheticMVarsNoPostponing
            let h0 ← instantiateMVars h0
            let #[_, _, _, _, _, _, _, _, boundFn] := (← inferType h0).getAppArgs
              | throwError "verified_compile: the bounded theorem {← inferType h0}"
            -- The table's entry `bounds.get f`, after the credits for a function with a paid
            -- parameter.
            let boundEnv ← if r.paid then
                lambdaTelescope boundFn fun _ body => pure body.appArg!.appFn!
              else pure boundFn
            let h0 ← rewriteEntry h0 boundEnv fun env =>
              tableChain false progVal funsVal boundEnv.appArg! env boundEnv.appFn!.appArg!.appArg!
            let h0 ←
              mkAppM (if r.aborts then ``ImplementsB.trapFree else ``ImplementsB.noTrap) #[h0]
            pure (← mkAppM ``ImplementsA.lean #[h0],
              ← if r.aborts then
                  some <$> `(fun x heap store =>
                    LeanExe.Pipeline.Heap.Within heap store $moduleId ($boundId x))
                else pure none,
              ← `(fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + $boundId x))
        let proof ← selectProof names? (← implementsProof (base ++ `funs) funsVal h (← leanFun r) r
          (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree))
        let ty ← inferType proof
        let args := ty.getAppArgs
        let pre ← match pre? with
          | some stx => Term.elabTermEnsuringType stx (← inferType args[8]!)
          | none => Core.betaReduce args[8]!
        let post ← Term.elabTermEnsuringType post (← inferType args[9]!)
        Term.synthesizeSyntheticMVarsNoPostponing
        let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr false)
          |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit index)
          |>.set! 8 (← instantiateMVars pre) |>.set! 9 (← instantiateMVars post))
        addTheorem (base ++ simple ++ `trapFree) claim proof
    -- The wrappers' theorems, at their positions after the entries.
    let mut j := 0
    for (r, callee, idxs) in wraps do
      let simple := Name.mkSimple r.name.getString!
      let implName := base ++ simple ++ `implements
      if hasLiterals then
        let index := 2 + n + entries + j
        let hImpl ← `(Verified.Prog.correct_wrapperStatic (minPages := $pagesLit)
          $progId $funsId $meaningId $tablesId $wrappersId (j := $(Lean.quote j)) rfl $poolId
          (Verified.Prog.covered_literalPool _ _))
        let hFree ← `(Verified.Prog.wrapper_trapFreeStatic (minPages := $pagesLit)
          $progId $funsId $meaningId $tablesId $wrappersId (j := $(Lean.quote j)) rfl $poolId
          (Verified.Prog.covered_literalPool _ _))
        liftTermElabM do
          let tables ← tableEntries (base ++ `tables) tableNames idxs
          let impl ← Term.elabTerm hImpl none
          Term.synthesizeSyntheticMVarsNoPostponing
          addStaticTheorem base implName funsVal (← instantiateMVars impl) r index (some tables)
            names?
          let free ← Term.elabTerm hFree none
          Term.synthesizeSyntheticMVarsNoPostponing
          addStaticTheorem base (base ++ simple ++ `trapFree) funsVal
            (← instantiateMVars free) r index (some tables) names?
        claims := claims.push (← `(type_of% $(mkIdent implName)))
        proofs := proofs.push (mkIdent implName)
        natives := natives.push (simple, index, .static)
        j := j + 1
        continue
      let hStx ← `(Verified.Prog.correct_wrapper (minPages := $pagesLit)
        $progId $funsId $meaningId $tablesId $wrappersId
        (j := $(Lean.quote j)) rfl (hNoLiterals := $noLiterals))
      liftTermElabM do
        let h ← Term.elabTerm (← `(Verified.ImplementsTables.lean $hStx)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let h ← statedIndex (← instantiateMVars h)
        let F ← leanFun r
        let proof ← selectProof names? (← wrapperProof (base ++ `funs) funsVal h F r
          (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree))
        -- The statement with the trap flag, the module, the index, and the tables' addresses
        -- and names as constants.
        let ty ← inferType proof
        let args := ty.getAppArgs
        let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr (r.aborts || r.depth))
          |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit (2 + n + entries + j))
          |>.set! 8 (← tableEntries (base ++ `tables) tableNames idxs)
          |>.set! 9 (← Core.betaReduce args[9]!) |>.set! 10 (← Core.betaReduce args[10]!))
        addTheorem implName claim proof
      -- The alignment theorem with the arguments of `p.f.implements`.
      liftTermElabM do
        let h ← Term.elabTerm (← `(Verified.ImplementsTablesAligned.lean
          (Verified.Prog.wrapper_alignedWith (minPages := $pagesLit)
            $progId $funsId $meaningId $tablesId $wrappersId
            (j := $(Lean.quote j)) rfl (hNoLiterals := $noLiterals)))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let h ← statedIndex (← instantiateMVars h)
        let proof ← selectProof names? (← wrapperProof (base ++ `funs) funsVal h (← leanFun r) r
          (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree)
          ``ImplementsTablesAligned.transferAgree)
        let ty ← inferType proof
        let args := ty.getAppArgs
        let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr (r.aborts || r.depth))
          |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit (2 + n + entries + j))
          |>.set! 8 (← tableEntries (base ++ `tables) tableNames idxs)
          |>.set! 9 (← Core.betaReduce args[9]!) |>.set! 10 (← Core.betaReduce args[10]!))
        addTheorem (base ++ simple ++ `aligned) claim proof
      claims := claims.push (← `(type_of% $(mkIdent implName)))
      proofs := proofs.push (mkIdent implName)
      natives := natives.push (simple, 2 + n + entries + j, .tables)
      -- For a wrapper whose callee's code takes no call depth, its bound and its theorem without
      -- a trap, as for a function.
      unless r.depth do
        let boundName := base ++ simple ++ `bound
        liftTermElabM do
          let h0Stx ← if r.aborts then
              `(Verified.Prog.wrapper_trapFree (minPages := $pagesLit)
                $progId $funsId $meaningId $tablesId $wrappersId
                (j := $(Lean.quote j)) rfl rfl (hNoLiterals := $noLiterals))
            else
              `(Verified.Prog.wrapper_noTrap (minPages := $pagesLit)
                $progId $funsId $meaningId $tablesId $wrappersId
                (j := $(Lean.quote j)) rfl rfl rfl (hNoLiterals := $noLiterals))
          let h0 ← Term.elabTerm h0Stx none
          Term.synthesizeSyntheticMVarsNoPostponing
          let h0 ← statedIndex (← instantiateMVars h0)
          let h0Ty ← instantiateMVars (← inferType h0)
          let #[_, _, ia, _, _, _, _, _, _, _, post] := h0Ty.getAppArgs
            | throwError "verified_compile: the wrapper's bounded theorem {h0Ty}"
          let #[ps, ms] := ia.getAppArgs
            | throwError "verified_compile: the instance {ia}"
          -- The wrapper's bound on the source arguments, `Wrapper.bound` in the postcondition.
          let boundEnv ← lambdaTelescope post fun xs body => do
            let some (_, _, rhs) := body.le?
              | throwError "verified_compile: the wrapper's postcondition {body}"
            mkLambdaFVars #[xs[0]!] rhs.appArg!
          let boundVal ← withLocalDeclD `x r.argsType fun x =>
            mkLambdaFVars #[x] (mkApp boundEnv
              (mkAppN (mkConst ``Env.ofArgs) #[ps, ms, (mkApp r.flatArgs x).headBeta])).headBeta
          addDefinition boundName (← mkArrow r.argsType (mkConst ``Nat)) boundVal
          wrapperBoundEquation (base ++ simple) r.name boundName callee
            (← getConstInfoDefn (base ++ `program)).value funsVal
          let h ← mkAppM ``ImplementsTables.lean #[h0]
          let proof ← selectProof names? (← wrapperProof (base ++ `funs) funsVal h (← leanFun r) r
            (base ++ simple ++ `argsAgree) (base ++ simple ++ `resultAgree))
          let ty ← inferType proof
          let args := ty.getAppArgs
          let boundId := mkIdent boundName
          let pre ← if r.aborts then
              Term.elabTermEnsuringType (← `(fun x heap store =>
                LeanExe.Pipeline.Heap.Within heap store $moduleId ($boundId x)))
                (← inferType args[9]!)
            else Core.betaReduce args[9]!
          let post ← Term.elabTermEnsuringType (← `(fun x heap _ heap' _ =>
            heap'.top.toNat ≤ heap.top.toNat + $boundId x)) (← inferType args[10]!)
          Term.synthesizeSyntheticMVarsNoPostponing
          let claim := mkAppN ty.getAppFn (args.set! 4 (toExpr false)
            |>.set! 5 (mkConst (base ++ `module)) |>.set! 6 (mkNatLit (2 + n + entries + j))
            |>.set! 8 (← tableEntries (base ++ `tables) tableNames idxs)
            |>.set! 9 (← instantiateMVars pre) |>.set! 10 (← instantiateMVars post))
          addTheorem (base ++ simple ++ `trapFree) claim proof
      j := j + 1
    -- The encoding, part by part: the native encoder gives the bytes of each part, and the kernel
    -- checks each function's body in its own theorem, so that one check holds one function.
    let parts ← match Wasm.Encoding.encodeParts evaluated with
      | .ok parts => pure parts
      | .error e => throwError "verified_compile: the module does not encode: {e}"
    let (secs, bodies, data) := parts
    let bytesTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``UInt8)
    let bytesListTy := mkApp (Lean.mkConst ``List [.zero]) bytesTy
    liftCoreM <| withReader (fun ctx => { ctx.setOptions literalOptions with maxRecDepth := 100000 }) do
      addLiteral (base ++ `sections) bytesListTy (toExpr secs)
      addLiteral (base ++ `bodies) bytesListTy (toExpr bodies)
      addLiteral (base ++ `data) bytesTy (toExpr data)
    let sectionsId := mkIdent (base ++ `sections)
    let bodiesId := mkIdent (base ++ `bodies)
    let dataId := mkIdent (base ++ `data)
    -- Declarations take names relative to the current namespace, as `bytes` does.
    let restId := mkIdent (target.getId ++ `rest_ok)
    let dataOkId := mkIdent (target.getId ++ `data_ok)
    let countId := mkIdent (target.getId ++ `funcs_count)
    let lengthId := mkIdent (target.getId ++ `funcs_length)
    let codesId := mkIdent (target.getId ++ `codes_ok)
    let nb := bodies.length
    -- The kernel processes lists of bytes recursively, as the file theorems' comparisons do.
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $restId : Wasm.Encoding.restOk $moduleId $sectionsId = true := $moduleDecide))
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $dataOkId : Wasm.Encoding.dataOk $moduleId $dataId = true := $moduleDecide))
    elabCommand (← `(theorem $countId : ($moduleId).funcs.length = $(Lean.quote nb) :=
      $moduleDecide))
    elabCommand (← `(theorem $lengthId : ($moduleId).funcs.length = ($bodiesId).length :=
      $moduleDecide))
    -- The length of the code payload from groups of bodies, `p.payload_length`, each group's sum in
    -- a declaration of its own (`LeanExe.Pipeline.payloadLength`): `codesOk` evaluated the whole
    -- payload in one.  `file_theorems` reuses it.
    liftTermElabM do
      let lens := bodies.toArray.map List.length
      let hN ← LeanExe.Pipeline.payloadLength (base ++ `payload_sum)
        (Lean.mkConst (base ++ `bodies)) lens (LeanExe.Pipeline.bodyGroups lens 32768)
      addTheorem (base ++ `payload_length) (← inferType hN) hN
    elabCommand (← `(theorem $codesId : Wasm.Encoding.codesOk $bodiesId = true :=
      LeanExe.Pipeline.codesOk_of_length $(mkIdent (base ++ `payload_length)) (by decide +kernel)))
    let P ← `(fun k : Nat => Wasm.Encoding.funcOk ($moduleId).funcs[k]! ($bodiesId)[k]! = true)
    let mut chain ← `(Wasm.Encoding.forall_lt_zero $P)
    for k in [0:nb] do
      trace[Verified.reflect] "encode function {k}"
      let funcId := mkIdent (target.getId ++ Name.mkSimple s!"func_ok_{k}")
      -- The encoding of the literal through `Wasm.Encoding.funcOkInto`, which the kernel evaluates
      -- in time linear in the bytes (`LeanExe.Encoding.Completeness.Into`).
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $funcId :
          Wasm.Encoding.funcOk ($moduleId).funcs[$(Lean.quote k)]! ($bodiesId)[$(Lean.quote k)]! =
            true :=
          Wasm.Encoding.funcOk_of_getElem? $(mkIdent (codeEqName base k)) (by decide +kernel)))
      chain ← `(Wasm.Encoding.forall_lt_succ (P := $P) (n := $(Lean.quote k)) $chain $funcId)
    let encodingId := mkIdent (target.getId ++ `encoding)
    let encodedId := mkIdent (target.getId ++ `encoded)
    elabCommand (← `(noncomputable def $encodingId : List UInt8 :=
      Wasm.Encoding.assemble $sectionsId $bodiesId $dataId))
    elabCommand (← `(theorem $encodedId : Wasm.Encoding.encode $moduleId = .ok ⟨($encodingId).toArray⟩ ∧
        ∀ f ∈ ($moduleId).funcs, f.locals.length ≤ Wasm.Encoding.Decoder.maxLocals :=
      Wasm.Encoding.encode_of_parts $moduleId $sectionsId $bodiesId $dataId $restId $dataOkId $lengthId
        $codesId
        (by rw [$countId:ident]; exact $chain)))
    let bytesId := mkIdent (target.getId ++ `bytes)
    let conj ← claims.pop.foldrM (fun c acc => `($c ∧ $acc)) claims.back!
    let impls ← proofs.pop.foldrM (fun p acc => `(⟨$p, $acc⟩)) proofs.back!
    elabCommand (← `(theorem $bytesId : ∃ bytes, Wasm.Encoding.encode $moduleId = .ok bytes ∧
        Wasm.Encoding.decode bytes = .ok $moduleId ∧ $conj := by
      obtain ⟨success, locals⟩ := $encodedId
      exact ⟨_, success, Wasm.Encoding.decode_encode $moduleId _ locals success, $impls⟩))
    -- The subset of WebAssembly that the translator to C accepts, and the translation to C.  The
    -- native check gives the reason for a module outside the subset, which has no native path.
    -- The kernel checks each function's part of both in its own theorem, as it checks the
    -- encoding, and the module's theorems follow from the parts.
    match LeanExe.Native.violation evaluated with
    | some reason =>
        logWarning m!"verified_compile: the module is outside the subset of the translator to C: \
          {reason}"
    | none =>
        let infos := LeanExe.Native.callInfos capNat evaluated
        liftCoreM <| addLiteral (base ++ `translation_infos) (toTypeExpr (List (Option (List Nat))))
          (toExpr infos)
        let infosId := mkIdent (base ++ `translation_infos)
        let P ← `(fun k : Nat => LeanExe.Native.functionViolation k ($moduleId).funcs[k]! = none ∧
          LeanExe.Native.callInfo $capTerm $moduleId k = ($infosId)[k]?.join)
        let mut nativeChain ← `(Wasm.Encoding.forall_lt_zero $P)
        for k in [0:nb] do
          trace[Verified.reflect] "native part of function {k}"
          let partId := mkIdent (target.getId ++ Name.mkSimple s!"native_part_{k}")
          let kq := Lean.quote k
          elabCommand (← `(set_option maxRecDepth 100000 in
            theorem $partId :
                LeanExe.Native.functionViolation $kq ($moduleId).funcs[$kq]! = none ∧
                  LeanExe.Native.callInfo $capTerm $moduleId $kq =
                    ($infosId)[$kq]?.join :=
              LeanExe.Native.part_of_getElem? $(mkIdent (codeEqName base k)) $moduleDecide))
          nativeChain ← `(Wasm.Encoding.forall_lt_succ (P := $P) (n := $kq) $nativeChain $partId)
        let partsId := mkIdent (target.getId ++ `native_parts)
        elabCommand (← `(theorem $partsId : ∀ k < $(Lean.quote nb),
            LeanExe.Native.functionViolation k ($moduleId).funcs[k]! = none ∧
              LeanExe.Native.callInfo $capTerm $moduleId k = ($infosId)[k]?.join :=
          $nativeChain))
        let inSubsetId := mkIdent (target.getId ++ `inSubset)
        elabCommand (← `(set_option maxRecDepth 100000 in
          theorem $inSubsetId : LeanExe.Native.InSubset $moduleId :=
            LeanExe.Native.inSubset_of_parts $moduleDecide $moduleDecide $countId
              fun k hk => ($partsId k hk).1))
        -- The translation to C.  The list of the functions that it contains follows from the
        -- parts (`LeanExe.Native.funcsOfParts`); each function's theorem then follows from the
        -- function's theorem and its membership in that list.
        match LeanExe.Native.funcsOfParts capNat evaluated infos with
        | none =>
            logWarning m!"verified_compile: the module does not translate to C with \
              {capNat} pages"
        | some funcs =>
            let funcsId := mkIdent (target.getId ++ `translation_funcs)
            let translationId := mkIdent (target.getId ++ `translation)
            let eqId := mkIdent (target.getId ++ `translation_eq)
            elabCommand (← `(set_option maxRecDepth 100000 in
              theorem $funcsId : (LeanExe.Native.translate $capTerm $moduleId).map
                  LeanExe.Native.Translation.funcs = some $(Lean.quote funcs) :=
                LeanExe.Native.translate_funcs_of_parts (infos := $infosId) $inSubsetId
                  $moduleDecide $moduleDecide $countId (by decide +kernel)
                  (fun k hk => ($partsId k hk).2) (by decide +kernel) (by decide +kernel)))
            elabCommand (← `(noncomputable def $translationId : LeanExe.Native.Translation :=
              (LeanExe.Native.translate $capTerm $moduleId).get
                (LeanExe.Native.translate_isSome $funcsId)))
            elabCommand (← `(theorem $eqId :
                LeanExe.Native.translate $capTerm $moduleId = some $translationId :=
              (Option.some_get _).symm))
            elabCommand (← `(attribute [irreducible] $translationId:ident))
            for (simple, index, kind) in natives do
              unless funcs.contains index do continue
              let implId := mkIdent (base ++ simple ++ `implements)
              let nativeId := mkIdent (target.getId ++ simple ++ `native)
              let hk ← `(LeanExe.Native.translate_mem_funcs $eqId $funcsId (by decide))
              match kind with
              | .tables =>
                  elabCommand (← `(theorem $nativeId (A : LClight.Archi) (X : LClight.ExtSem) :
                      Verified.NativeTablesImpl $implId A X $capTerm
                        $translationId :=
                    Verified.ImplementsTables.nativeImpl _ $eqId $hk))
              | .static =>
                  elabCommand (← `(theorem $nativeId (A : LClight.Archi) (X : LClight.ExtSem) :
                      Verified.NativeStaticImpl $implId A X $capTerm
                        $translationId :=
                    Verified.ImplementsStatic.nativeImpl _ $eqId $hk))
              | .plain =>
                  elabCommand (← `(theorem $nativeId (A : LClight.Archi) (X : LClight.ExtSem) :
                      LeanExe.Native.NativeImpl $implId A X $capTerm
                        $translationId :=
                    LeanExe.Native.ImplementsA.nativeImpl _ $eqId $hk))
        -- Under the option, the translation without the test of alignment, from parts with the
        -- flag as above, and each function's theorem for it from `p.f.implements` and
        -- `p.f.aligned`.  A program with byte literals has no aligned theorems.
        if verified_compile.alignedNative.get (← getOptions) && !hasLiterals then
          let infosA := LeanExe.Native.callInfos capNat evaluated true
          match LeanExe.Native.funcsOfParts capNat evaluated infosA with
          | none =>
              logWarning m!"verified_compile: the module does not translate to C without the \
                test of alignment with {capNat} pages"
          | some funcs =>
              let infosAId ← if infosA == infos then pure infosId else do
                liftCoreM <| addLiteral (base ++ `translationAligned_infos)
                  (toTypeExpr (List (Option (List Nat)))) (toExpr infosA)
                pure (mkIdent (base ++ `translationAligned_infos))
              let PA ← `(fun k : Nat =>
                LeanExe.Native.callInfo $capTerm $moduleId k true =
                  ($infosAId)[k]?.join)
              let mut chainA ← `(Wasm.Encoding.forall_lt_zero $PA)
              for k in [0:nb] do
                trace[Verified.reflect] "aligned native part of function {k}"
                let partId :=
                  mkIdent (target.getId ++ Name.mkSimple s!"translationAligned_part_{k}")
                let kq := Lean.quote k
                elabCommand (← `(set_option maxRecDepth 100000 in
                  theorem $partId :
                      LeanExe.Native.callInfo $capTerm $moduleId $kq true =
                        ($infosAId)[$kq]?.join :=
                    LeanExe.Native.callInfo_of_getElem? $(mkIdent (codeEqName base k))
                      $moduleDecide))
                chainA ← `(Wasm.Encoding.forall_lt_succ (P := $PA) (n := $kq) $chainA $partId)
              let partsAId := mkIdent (target.getId ++ `translationAligned_parts)
              elabCommand (← `(theorem $partsAId : ∀ k < $(Lean.quote nb),
                  LeanExe.Native.callInfo $capTerm $moduleId k true =
                    ($infosAId)[k]?.join :=
                $chainA))
              let funcsAId := mkIdent (target.getId ++ `translationAligned_funcs)
              let translationAId := mkIdent (target.getId ++ `translationAligned)
              let eqAId := mkIdent (target.getId ++ `translationAligned_eq)
              elabCommand (← `(set_option maxRecDepth 100000 in
                theorem $funcsAId : (LeanExe.Native.translate $capTerm $moduleId
                    true).map LeanExe.Native.Translation.funcs = some $(Lean.quote funcs) :=
                  LeanExe.Native.translate_funcs_of_parts (infos := $infosAId) $inSubsetId
                    $moduleDecide $moduleDecide $countId (by decide +kernel)
                    $partsAId (by decide +kernel) (by decide +kernel)))
              elabCommand (← `(noncomputable def $translationAId : LeanExe.Native.Translation :=
                (LeanExe.Native.translate $capTerm $moduleId true).get
                  (LeanExe.Native.translate_isSome $funcsAId)))
              elabCommand (← `(theorem $eqAId :
                  LeanExe.Native.translate $capTerm $moduleId true =
                    some $translationAId :=
                (Option.some_get _).symm))
              elabCommand (← `(attribute [irreducible] $translationAId:ident))
              for (simple, index, kind) in natives do
                unless funcs.contains index do continue
                let implId := mkIdent (base ++ simple ++ `implements)
                let alignedId := mkIdent (base ++ simple ++ `aligned)
                let nativeId := mkIdent (target.getId ++ simple ++ `nativeAligned)
                let hk ← `(LeanExe.Native.translate_mem_funcs $eqAId $funcsAId (by decide))
                match kind with
                | .tables =>
                    elabCommand (← `(theorem $nativeId (A : LClight.Archi) (X : LClight.ExtSem) :
                        Verified.NativeTablesAlignedImpl $implId A X $capTerm
                          $translationAId :=
                      Verified.ImplementsTablesAligned.nativeImpl $implId $alignedId $eqAId $hk))
                | .plain =>
                    elabCommand (← `(theorem $nativeId (A : LClight.Archi) (X : LClight.ExtSem) :
                        LeanExe.Native.NativeAlignedImpl $implId A X $capTerm
                          $translationAId :=
                      LeanExe.Native.ImplementsAligned.nativeImpl $implId $alignedId $eqAId $hk))
                | .static => pure ()
  | _ => throwUnsupportedSyntax

end Verified.Reflect
