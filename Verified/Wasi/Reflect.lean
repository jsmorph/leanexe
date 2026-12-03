module

public import Verified.Wasi.ReflectDefinitions
public import Verified.Wasi.EffectAnalysis
public import Verified.Wasi.ReflectSysCalls
public import Verified.Wasi.ReflectBracket
public import Verified.Wasi.Foreign

@[expose] public section

namespace Verified.Wasi.Reflect

open Lean Meta
open Verified.Reflect
open LeanExe.Wasi

/-- The typed flat call of `function`: the hand-written ones, and the generated ones of
`generatedSysOperations`. -/
def sysOperation? (function : Name) : Option SysOperation :=
  if function == ``LeanExe.Wasi.clockTimeGet then
    some ⟨``LeanExe.Wasi.Call.clockTimeGet, flatForm 1 false, [.word, .word],
      ``Verified.Wasi.Reflect.clockTimeGet_eq⟩
  else if function == ``LeanExe.Wasi.randomGet then
    some ⟨``LeanExe.Wasi.Call.randomGet, flatForm 0 true, [.buffer, .word, .word],
      ``Verified.Wasi.Reflect.randomGet_eq⟩
  else if function == ``LeanExe.Wasi.argsSizesGet then
    some ⟨``LeanExe.Wasi.Call.argsSizesGet, flatForm 2 false, [],
      ``Verified.Wasi.Reflect.argsSizesGet_eq⟩
  else if function == ``LeanExe.Wasi.args then
    some ⟨``LeanExe.Wasi.Call.argsGet, mkConst ``Verified.Wasi.SysForm.reported, [],
      ``Verified.Wasi.Reflect.args_eq⟩
  else if function == ``LeanExe.Wasi.environ then
    some ⟨``LeanExe.Wasi.Call.environGet, mkConst ``Verified.Wasi.SysForm.reported, [],
      ``Verified.Wasi.Reflect.environ_eq⟩
  else generatedSysOperations.lookup function

partial def reflect (context : Ctx) (expression : Lean.Expr) : MetaM Reflection := do
  let expression ← projReduce expression
  if expression.isAppOf ``LeanExe.Wasi.withOpen then return ← reflectWithOpen expression
  let nativeType ← actionResultType (← inferType expression)
  let result ← resultShapeOf nativeType
  if let some reflected ← reflectCall? expression then return reflected
  if let .letE name type value body _ := expression then
    if (← whnfR type).isAppOf ``Action then
      return ← reflectAs (body.instantiate1 value) expression
    let first ← mkAppM ``Action.pure #[value]
    let next := Lean.mkLambda name .default type body
    return ← reflectBind first next expression
  let (function, args) := expression.getAppFnArgs
  if function == ``Action.pure || function == ``Pure.pure then
    let value := args.back!
    match result with
    | .unit =>
      let source ← mkAppOptM ``Command.unit
        #[some context.pure.sigs, some context.sigs, some context.pure.ctx]
      let equation ← mkAppM ``unit_eq #[context.pure.funs, context.funs, context.pure.env, value]
      return ← fromEquation context result expression source equation
    | .value shape =>
      let valueReflection ← pureOperand context value
      let source ← mkAppOptM ``Command.ret
        #[some context.pure.sigs, some context.sigs, some context.pure.ctx,
          some (tyExpr shape.ty), some valueReflection.src]
      let equation ← mkAppM ``ret_eq
        #[context.pure.funs, context.funs, context.pure.env, valueReflection.src,
          ← shape.fn nativeType, value, ← userProof context.pure valueReflection]
      return ← fromEquation context result expression source equation
  if function == ``Action.bind || function == ``Bind.bind then
    return ← reflectBind args[args.size - 2]! args.back! expression
  if function == ``readStdin then
    unless args.size == 3 do
      throwError "verified_compile_wasi: readStdin requires all 3 arguments"
    let reflected ← args.toList.mapM (pureOperand context)
    let bind := reflected.map fun argument => !argument.src.isAppOf ``Expr.var
    if bind.any id then
      return ← reflectAs (← bindArgs expression.getAppFn args.toList bind #[] #[]) expression
    let places := reflected.map fun argument => argument.src.getAppArgs.back!
    let source ← mkAppOptM ``Command.read
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx,
        some places[0]!, some places[1]!, some places[2]!]
    let proofs ← reflected.mapM (userProof context.pure)
    let equation ← mkAppM ``read_eq
      (#[context.pure.funs, context.funs, context.pure.env] ++ places.toArray ++ args ++
        proofs.toArray)
    return ← fromEquation context result expression source equation
  if function == ``readAll then
    let limit := args.back!
    let reflected ← pureOperand context limit
    let source ← mkAppOptM ``Command.readAll
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx, some reflected.src]
    let equation ← mkAppM ``readAll_eq
      #[context.pure.funs, context.funs, context.pure.env, reflected.src, limit,
        ← userProof context.pure reflected]
    return ← fromEquation context result expression source equation
  if function == ``writeStdout || function == ``writeStderr then
    unless args.size == 3 do
      throwError "verified_compile_wasi: {function} requires all 3 arguments"
    let output := mkConst (if function == ``writeStdout then ``Output.stdout else ``Output.stderr)
    let reflected ← args.toList.mapM (pureOperand context)
    let bind := reflected.map fun argument => !argument.src.isAppOf ``Expr.var
    if bind.any id then
      return ← reflectAs (← bindArgs expression.getAppFn args.toList bind #[] #[]) expression
    let places := reflected.map fun argument => argument.src.getAppArgs.back!
    let source ← mkAppOptM ``Command.write
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx, some output,
        some places[0]!, some places[1]!, some places[2]!]
    let proofs ← reflected.mapM (userProof context.pure)
    let equation ← mkAppM ``write_eq
      (#[context.pure.funs, context.funs, context.pure.env, output] ++ places.toArray ++ args ++
        proofs.toArray)
    return ← fromEquation context result expression source equation
  if function == ``LeanExe.Wasi.exit || function == ``Action.exit then
    let code := args.back!
    let reflected ← pureOperand context code
    let source ← mkAppOptM ``Command.exit
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx,
        some (resultTyExpr result.ty), some reflected.src]
    let equation ← mkAppM ``exit_eq
      #[context.pure.funs, context.funs, context.pure.env, reflected.src, code,
        ← result.fn nativeType, ← userProof context.pure reflected]
    return ← fromEquation context result expression source equation
  if let some operation := sysOperation? function then
    return ← reflectSys operation expression
  if function == ``Verified.Wasi.foreign || function == ``Verified.Wasi.foreignFill then
    return ← reflectForeign (function == ``Verified.Wasi.foreignFill) expression
  match function, args with
  | ``cond, #[_, condition, yes, no] =>
    return ← reflectBranch condition yes no none expression
  | ``ite, #[_, proposition, decision, yes, no] =>
    let condition ← mkAppOptM ``Decidable.decide #[some proposition, some decision]
    return ← reflectBranch condition yes no (some (proposition, decision)) expression
  | ``dite, #[type, proposition, decision, yes, no] =>
    let .lam _ _ yesBody _ := yes.consumeMData
      | throwError "verified_compile_wasi: unsupported conditional {expression}"
    let .lam _ _ noBody _ := no.consumeMData
      | throwError "verified_compile_wasi: unsupported conditional {expression}"
    if yesBody.hasLooseBVars || noBody.hasLooseBVars then
      throwError "verified_compile_wasi: conditional branches use the proof of {proposition}"
    let normalized ← mkAppOptM ``ite
      #[some type, some proposition, some decision, some yesBody, some noBody]
    return ← reflectAs normalized expression
  | ``LeanExe.Wasi.loop, #[type, count, initial, test, step] =>
    return ← reflectLoop type count initial test step expression
  | _, _ =>
    if let .const name _ := expression.getAppFn then
      if Lean.Compiler.hasInlineAttribute (← getEnv) name then
        if let some unfolded ← unfoldDefinition? expression then
          return ← reflectAs unfolded.headBeta expression
    throwError "verified_compile_wasi: unsupported action {expression}"
where
  reflectAs (normalized original : Lean.Expr) : MetaM Reflection := do
    let reflected ← reflect context normalized
    checkedReflection context reflected.result original reflected.src reflected.proof

  /-- `Action.bind firstNative nextNative`, related to `original`.  The bound value of a pair type
  is split into its components unless `whole` holds. -/
  reflectBind (firstNative nextNative original : Lean.Expr) (whole : Bool := false) :
      MetaM Reflection := do
    let first ← reflect context firstNative
    let firstType ← actionResultType (← inferType firstNative)
    withResultValue context first.result firstType fun value bodyContext => do
      let split := match first.result, whole with
        | .value _, false => [value]
        | _, _ => []
      let next ← splitThen bodyContext split (nextNative.beta #[value]) reflect
      if next.src.containsFVar value.fvarId! then
        throwError "verified_compile_wasi: an action binding escaped its source context"
      let nextProof ← mkLambdaFVars #[value] next.proof
      let source ← mkAppM ``Command.bind #[first.src, next.src]
      let resultType ← actionResultType (← inferType original)
      let proof ← mkAppM ``bind_rel
        #[context.pure.funs, context.funs, context.pure.env, first.src, next.src,
          firstNative, nextNative, ← first.result.fn firstType, ← next.result.fn resultType,
          first.proof, nextProof]
      checkedReflection context next.result original source proof

  reflectSys (operation : SysOperation) (original : Lean.Expr) : MetaM Reflection := do
    let nativeArgs := original.getAppArgs
    unless nativeArgs.size == operation.arity do
      throwError "verified_compile_wasi: {original.getAppFn} requires all {operation.arity} arguments"
    let reflected ← nativeArgs.toList.mapM (pureOperand context)
    let bind := reflected.map fun argument => !argument.src.isAppOf ``Expr.var
    if bind.any id then
      return ← reflectAs (← bindArgs original.getAppFn nativeArgs.toList bind #[] #[]) original
    let places := reflected.map fun argument => argument.src.getAppArgs.back!
    let kinds := places.zip operation.kinds
    let ofKind := fun (kind : ArgKind) =>
      kinds.filterMap fun (place, other) => if other == kind then some place else none
    let wordType := mkApp2 (mkConst ``Var) context.pure.ctx (tyExpr .word)
    let bytesType := mkApp2 (mkConst ``Var) context.pure.ctx (tyExpr .bytes)
    let source ← mkAppOptM ``Command.sys
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx,
        some (mkConst operation.call), some operation.form, some (listExpr wordType (ofKind .word)),
        some (listExpr bytesType (ofKind .input)), some (listExpr bytesType (ofKind .buffer))]
    let proofs ← reflected.mapM (userProof context.pure)
    let equation ← mkAppM operation.equation
      (#[context.pure.funs, context.funs, context.pure.env] ++ places.toArray ++ nativeArgs ++
        proofs.toArray)
    let nativeType ← actionResultType (← inferType original)
    fromEquation context (← resultShapeOf nativeType) original source equation

  /-- A call of a C function, `foreign call words inputs` or `foreignFill call buffer words
  inputs`, as one `sys` command of the flat form, which `foreign_eq` or `foreignFill_eq` relates to
  it.  The words and the inputs are list literals, and an operand that is not a variable is bound
  to one first. -/
  reflectForeign (fill : Bool) (original : Lean.Expr) : MetaM Reflection := do
    let nativeArgs := original.getAppArgs
    let arity := if fill then 4 else 3
    unless nativeArgs.size == arity do
      throwError "verified_compile_wasi: {original.getAppFn} requires all {arity} arguments"
    let call := nativeArgs[0]!
    let some (wordType, words) := nativeArgs[arity - 2]!.listLit?
      | throwError "verified_compile_wasi: the words of a C call must be a list literal"
    let some (inputType, inputs) := nativeArgs[arity - 1]!.listLit?
      | throwError "verified_compile_wasi: the inputs of a C call must be a list literal"
    let buffers := if fill then [nativeArgs[1]!] else []
    let operands := (buffers.map (0, ·)) ++ (words.map (1, ·)) ++ (inputs.map (2, ·))
    let reflected ← operands.mapM fun (_, operand) => pureOperand context operand
    let rebuild := fun (group index : Nat) (replacement : Lean.Expr) =>
      match group with
      | 0 => mkAppN original.getAppFn (nativeArgs.set! 1 replacement)
      | 1 => mkAppN original.getAppFn
          (nativeArgs.set! (arity - 2) (listExpr wordType (words.set index replacement)))
      | _ => mkAppN original.getAppFn
          (nativeArgs.set! (arity - 1) (listExpr inputType (inputs.set index replacement)))
    let groupStart := fun (group : Nat) => if group == 0 then 0
      else if group == 1 then buffers.length else buffers.length + words.length
    for ((group, operand), (reflection, position)) in operands.zip (reflected.zipIdx) do
      unless reflection.src.isAppOf ``Expr.var do
        let body := rebuild group (position - groupStart group) (.bvar 0)
        return ← reflectBind (← mkAppM ``Action.pure #[operand])
          (Lean.mkLambda `x .default (← inferType operand) body) original (whole := true)
    let places := reflected.map fun argument => argument.src.getAppArgs.back!
    let proofs ← reflected.mapM (userProof context.pure)
    let bufferPlaces := places.take buffers.length
    let wordPlaces := (places.drop buffers.length).take words.length
    let inputPlaces := places.drop (buffers.length + words.length)
    let wordProofs := (proofs.drop buffers.length).take words.length
    let inputProofs := proofs.drop (buffers.length + words.length)
    let mapProof := fun (type : Ty) (valueType : Lean.Expr)
        (places values proofs : List Lean.Expr) => do
        let varType := mkApp2 (mkConst ``Var) context.pure.ctx (tyExpr type)
        let mut placesExpr := listExpr varType []
        let mut valuesExpr := listExpr valueType []
        let mut proof ← mkAppM ``map_get_nil #[context.pure.env, tyExpr type]
        for (place, value, h) in (places.zip (values.zip proofs)).reverse do
          proof ← mkAppM ``map_get_cons
            #[context.pure.env, place, placesExpr, value, valuesExpr, h, proof]
          placesExpr := mkApp3 (mkConst ``List.cons [.zero]) varType place placesExpr
          valuesExpr := mkApp3 (mkConst ``List.cons [.zero]) valueType value valuesExpr
        return proof
    let hWords ← mapProof .word wordType wordPlaces words wordProofs
    let hInputs ← mapProof .bytes inputType inputPlaces inputs inputProofs
    let wordVar := mkApp2 (mkConst ``Var) context.pure.ctx (tyExpr .word)
    let bytesVar := mkApp2 (mkConst ``Var) context.pure.ctx (tyExpr .bytes)
    let form := if fill then flatForm 0 true else flatForm 1 false
    let source ← mkAppOptM ``Command.sys
      #[some context.pure.sigs, some context.sigs, some context.pure.ctx, some call, some form,
        some (listExpr wordVar wordPlaces), some (listExpr bytesVar inputPlaces),
        some (listExpr bytesVar bufferPlaces)]
    let wordsNative := nativeArgs[arity - 2]!
    let inputsNative := nativeArgs[arity - 1]!
    let equation ← if fill then
        mkAppM ``foreignFill_eq
          #[call, context.pure.funs, context.funs, context.pure.env, bufferPlaces[0]!,
            listExpr wordVar wordPlaces, listExpr bytesVar inputPlaces, nativeArgs[1]!,
            wordsNative, inputsNative, proofs[0]!, hWords, hInputs]
      else
        mkAppM ``foreign_eq
          #[call, context.pure.funs, context.funs, context.pure.env, listExpr wordVar wordPlaces,
            listExpr bytesVar inputPlaces, wordsNative, inputsNative, hWords, hInputs]
    let nativeType ← actionResultType (← inferType original)
    fromEquation context (← resultShapeOf nativeType) original source equation

  /-- `withOpen` as the expansion that `withOpen_rel_mk` or `withOpen_rel_pair` relates to it: the
  arguments other than the continuations bound to variables first, then the open, the error
  continuation applied to the errno of the open's result, and the body applied to the handle,
  each followed by the pair of its result with a word, `mk` when the result is an element and
  `pair` otherwise, as `shapeOf` gives the type of the pair.  `Unit × UInt64` has no source type,
  since `Ty` has no unit, so this function refuses a body that returns `Unit`.  `reflect` calls it
  before it reads the type of the pair, so that the refusal names `withOpen`. -/
  reflectWithOpen (original : Lean.Expr) : MetaM Reflection := do
    let nativeArgs := original.getAppArgs
    unless nativeArgs.size == 10 do
      throwError "verified_compile_wasi: withOpen requires all its arguments"
    let valueType := nativeArgs[0]!
    if ← isDefEq valueType (mkConst ``Unit) then
      throwError "verified_compile_wasi: the body of withOpen must return a value, and it \
        returns Unit"
    let data := (nativeArgs.extract 1 8).toList
    let reflected ← data.mapM (pureOperand context)
    let bind := reflected.map fun argument => !argument.src.isAppOf ``Expr.var
    if bind.any id then
      return ← reflectAs (← bindArgs original.getAppFn nativeArgs.toList
        (false :: bind ++ [false, false]) #[] #[]) original
    let places := reflected.map fun argument => argument.src.getAppArgs.back!
    let proofs ← reflected.mapM (userProof context.pure)
    let onErrorNative := nativeArgs[8]!
    let bodyNative := nativeArgs[9]!
    let valueShape ← shapeOf valueType
    let nativeType ← actionResultType (← inferType original)
    let shape ← resultShapeOf nativeType
    let word := mkConst ``UInt64
    let openedType ← mkAppM ``Prod #[word, word]
    let handleType := mkConst ``LeanExe.Wasi.Handle
    let openedShape ← shapeOf openedType
    let handleShape ← shapeOf handleType
    withResultValue context (.value openedShape) openedType fun opened openedContext => do
      let onError ← reflect openedContext (onErrorNative.beta #[← mkAppM ``Prod.fst #[opened]])
      withResultValue openedContext (.value handleShape) handleType fun handle handleContext => do
        let body ← reflect handleContext (bodyNative.beta #[handle])
        for source in [onError.src, body.src] do
          if source.containsFVar opened.fvarId! || source.containsFVar handle.fvarId! then
            throwError "verified_compile_wasi: a withOpen continuation escaped its source context"
        let onErrorProof ← mkLambdaFVars #[opened] onError.proof
        let bodyProof ← mkLambdaFVars #[opened, handle] body.proof
        let equation := match valueShape.ty with
          | .elem _ => ``withOpen_rel_mk
          | _ => ``withOpen_rel_pair
        let proof ← mkAppM equation (#[context.pure.funs, context.funs, context.pure.env] ++
          places.toArray ++ #[onError.src, body.src] ++ data.toArray ++
          #[onErrorNative, bodyNative, ← valueShape.fn valueType] ++ proofs.toArray ++
          #[onErrorProof, bodyProof])
        let type ← instantiateMVars (← inferType proof)
        let some denoted := type.find? (·.isAppOfArity ``Command.denote 8)
          | throwError "verified_compile_wasi: the withOpen equation has no source"
        checkedReflection context shape original denoted.getAppArgs[6]! proof

  reflectBranch (condition yesNative noNative : Lean.Expr)
      (proposition : Option (Lean.Expr × Lean.Expr)) (original : Lean.Expr) : MetaM Reflection := do
    let conditionReflection ← pureOperand context condition
    let yes ← reflect context yesNative
    let no ← reflect context noNative
    let source ← mkAppM ``Command.ite #[conditionReflection.src, yes.src, no.src]
    let nativeType ← actionResultType (← inferType original)
    let flatten ← yes.result.fn nativeType
    let hCondition ← userProof context.pure conditionReflection
    let proof ← match proposition with
      | none =>
        mkAppM ``ite_rel
          #[context.pure.funs, context.funs, context.pure.env, conditionReflection.src,
            yes.src, no.src, condition, yesNative, noNative, flatten, hCondition, yes.proof, no.proof]
      | some (predicate, decision) =>
        mkAppM ``ite_prop_rel
          #[context.pure.funs, context.funs, context.pure.env, conditionReflection.src,
            yes.src, no.src, predicate, decision, yesNative, noNative, flatten,
            hCondition, yes.proof, no.proof]
    checkedReflection context yes.result original source proof

  reflectLoop (type count initial testNative stepNative original : Lean.Expr) : MetaM Reflection := do
    let shape ← shapeOf type
    let countReflection ← pureOperand context count
    let initialReflection ← pureOperand context initial
    withLoopState context type shape fun index state callbackContext => do
      let test ← pureOperand callbackContext (testNative.beta #[index, state])
      let step ← splitThen callbackContext [state] (stepNative.beta #[index, state]) reflect
      if test.src.containsFVar index.fvarId! || test.src.containsFVar state.fvarId! ||
          step.src.containsFVar index.fvarId! || step.src.containsFVar state.fvarId! then
        throwError "verified_compile_wasi: a loop callback escaped its source context"
      let testProof ← mkLambdaFVars #[index, state] (← userProof callbackContext.pure test)
      let stepProof ← mkLambdaFVars #[index, state] step.proof
      let source ← mkAppM ``Command.loop #[countReflection.src, initialReflection.src, test.src, step.src]
      let proof ← mkAppM ``loop_rel
        #[context.pure.funs, context.funs, context.pure.env, countReflection.src, initialReflection.src,
          test.src, step.src, count, initial, testNative, stepNative, ← shape.fn type,
          ← userProof context.pure countReflection, ← userProof context.pure initialReflection,
          testProof, stepProof]
      checkedReflection context (.value shape) original source proof

  reflectCall? (expression : Lean.Expr) : MetaM (Option Reflection) := do
    let .const name _ := expression.getAppFn | return none
    let some index := context.callees.findIdx? (·.name == name) | return none
    let some callee := context.callees[index]? | return none
    let nativeArgs := expression.getAppArgs
    let tableArgs ← callee.tableNames.mapM (tableTerm context.tables)
    let args := tableArgs.toArray ++ nativeArgs
    unless args.size == callee.signature.params.length do
      throwError "verified_compile_wasi: {name} requires all {callee.signature.params.length} arguments"
    let bind ← (args.toList.zip callee.signature.params).zipIdx.mapM fun ((arg, type), index) => do
      if type.scalar then return false
      if callee.signature.mode index = .owned then return !(← projReduce arg).isFVar
      return !(← isPlace arg)
    if bind.any id then
      -- A tuple argument at an owned parameter is bound whole, after the arguments before it: a
      -- binding of a pair type would be split into its components, and the call would bind them
      -- again.
      let whole := (List.range args.size).find? fun index =>
        bind.getD index false && callee.signature.mode index == .owned &&
          (callee.signature.params.getD index .word matches .pair _ _)
      if let some index := whole then
        if (bind.take index).any id then
          return some (← reflectAs (← bindArgs expression.getAppFn nativeArgs.toList
            ((bind.take index).drop tableArgs.length) #[] #[]) expression)
        let value := args[index]!
        let body := mkAppN expression.getAppFn (nativeArgs.set! (index - tableArgs.length) (.bvar 0))
        return some (← reflectBind (← mkAppM ``Action.pure #[value])
          (Lean.mkLambda `x .default (← inferType value) body) expression (whole := true))
      let visibleBind := bind.drop tableArgs.length
      return some (← reflectAs
        (← bindArgs expression.getAppFn nativeArgs.toList visibleBind #[] #[]) expression)
    let reflected ← args.toList.mapM (pureOperand context)
    let sourceBind ← (reflected.zip callee.signature.params).zipIdx.mapM fun ((arg, type), index) => do
      if type.scalar then return false
      if callee.signature.mode index = .owned then return !arg.src.isAppOf ``Expr.var
      return !(← evalBool m!"argument placement for {name}" (← mkAppM ``Expr.isPlace #[arg.src]))
    if sourceBind.any id then
      if (sourceBind.take tableArgs.length).any id then
        throwError "verified_compile_wasi: hidden table arguments of {name} are not borrowed places"
      return some (← reflectAs (← bindArgs expression.getAppFn nativeArgs.toList
        (sourceBind.drop tableArgs.length) #[] #[]) expression)
    let nilArgs ← mkAppOptM ``Args.nil #[some context.pure.sigs, some context.pure.ctx]
    let sourceArgs ← reflected.foldrM (fun arg rest => mkAppM ``Args.cons #[arg.src, rest]) nilArgs
    let nilProof ← mkAppOptM ``ofFn_nil_eq
      #[some context.pure.sigs, some context.pure.ctx, some context.pure.funs, some context.pure.env]
    let argsProof ← reflected.foldrM
      (fun arg rest => do mkAppM ``ofFn_cons_eq #[← userProof context.pure arg, rest]) nilProof
    let values ← envExpr (args.toList.zip callee.signature.params)
    let sourceVar ← effectVarAt context.sigs index
    let sourceArgs ← mkAppM ``Args.get #[sourceArgs]
    let source ← mkAppM ``Command.call #[sourceVar, sourceArgs]
    let nativeType ← actionResultType (← inferType expression)
    let shape ← resultShapeOf nativeType
    let calleeProof := mkAppN (mkConst callee.meaning) nativeArgs
    let expected ← mkAppM ``Action.Rel
      #[← graphExpr shape nativeType, expression, ← mkAppM ``EffectFuns.get #[context.funs, sourceVar, values]]
    let calleeProof ← mkExpectedTypeHint calleeProof expected
    let proof ← mkAppM ``call_rel
      #[context.pure.funs, context.funs, context.pure.env, sourceVar, sourceArgs, values,
        expression, ← shape.fn nativeType, argsProof, calleeProof]
    return some (← checkedReflection context shape expression source proof)

end Verified.Wasi.Reflect
