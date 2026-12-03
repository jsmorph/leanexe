module

public import Verified.Reflect.Command
public import Verified.Foreign.Native
public import Verified.Wasi.SyntaxCheck
public meta import Verified.Reflect.Command
public meta import Verified.Foreign.Native

@[expose] public section

/-!
`verified_compile (foreign := [b, …]) p := [f, …]` compiles a program that calls C functions.
Each `b` is a constant of type `Verified.Foreign.Fn α β`: a C function with its contract.  A listed
definition of the form `def f (x : α) : γ := g (b x)`, where `g` is a listed definition and `b` one
of the C functions, is a foreign entry.  The other listed definitions form the program `p.pure`,
which `verified_compile p.pure := […]` compiles with all its declarations.  The command then adds
the bindings `p.bindings`, the entries `p.entries`, the module `p.module`, which `link` builds from
`p.pure.module`, the profile `p.profile` that the relocation needs, for each entry `f` the theorem
`p.f.implements`, which `entry_implements` proves from the contract of `b` and `p.pure.g.pure`, and
the translation `p.translation` of the module to C.  This form accepts entries of one word
parameter and one word result, whose C function replies with one word.
-/

namespace Verified.Reflect.Foreign

open Lean Elab Command Meta Term

syntax (name := verifiedCompileForeign) "verified_compile " "(" &"foreign" " := " "[" ident,* "]"
  ")" ident " := " "[" ident,* "]" : command

/-- The callee and the C function of a definition `fun x => g (b x)` for a constant `g` and a C
function `b` among `fns`, or `none` for a definition of another form. -/
meta def entryForm? (fns : Array Name) (name : Name) : MetaM (Option (Name × Name)) := do
  let info ← getConstInfo name
  let some value := info.value? | return none
  lambdaTelescope value fun xs body => do
    unless xs.size == 1 do return none
    let body ← instantiateMVars body
    let .const g _ := body.getAppFn | return none
    unless body.getAppNumArgs == 1 do return none
    let call := body.appArg!
    unless call.isAppOfArity ``Verified.Foreign.Fn.meaning 6 do return none
    let .const fn _ := call.getArg! 4 | return none
    unless fns.contains fn && call.getArg! 5 == xs[0]! do return none
    return some (g, fn)

/-- Whether `type` is a type of one word: `UInt64`, `Int64`, or `Bool`. -/
meta def oneWord (type : Lean.Expr) : Bool :=
  type.isConstOf ``UInt64 || type.isConstOf ``Int64 || type.isConstOf ``Bool

@[command_elab verifiedCompileForeign]
meta def elabVerifiedCompileForeign : CommandElab
  | `(verified_compile (foreign := [$fnIds,*]) $target := [$sources,*]) => do
    let fns ← fnIds.getElems.mapM fun s => liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    let names ← sources.getElems.mapM fun s => liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    let mut pureSources : Array Ident := #[]
    let mut entries : Array (Ident × Name × Name × Nat) := #[]
    for (source, name) in sources.getElems.zip names do
      match ← liftTermElabM (entryForm? fns name) with
      | some (callee, fn) =>
          unless names.contains callee do
            throwErrorAt source "verified_compile: the callee {callee} of {name} is not listed"
          liftTermElabM do
            let info ← getConstInfo name
            forallTelescope info.type fun xs result => do
              unless xs.size == 1 && oneWord (← inferType xs[0]!) && oneWord result do
                throwErrorAt source "verified_compile: the foreign entry {name} must take one \
                  word and return one word"
          entries := entries.push (source, callee, fn, fns.idxOf fn)
      | none => pureSources := pureSources.push source
    if entries.isEmpty then
      throwError "verified_compile: no listed definition applies a listed definition to a C \
        function of (foreign := […])"
    let base := (← getCurrNamespace) ++ target.getId
    let pureId := mkIdent (target.getId ++ `pure)
    elabCommand (← `(verified_compile $pureId := [$pureSources,*]))
    let pureBase := base ++ `pure
    let id (suffix : Name) : Ident := mkIdent (target.getId ++ suffix)
    let pureModule := id (`pure ++ `module)
    let moduleEq := id (`pure ++ `module_eq_stated)
    let bindingTerms ← fnIds.getElems.mapM fun fn => `(($fn).binding)
    elabCommand (← `(def $(id `bindings) : List Verified.Foreign.Binding := [$bindingTerms,*]))
    let mut entryTerms : Array Term := #[]
    let mut theorems : Array (Ident × Nat × Term × Ident × Term × Ident) := #[]
    for (source, callee, fn, binding) in entries do
      let calleePure := pureBase ++ Name.mkSimple callee.getString! ++ `pure
      let some info := (← getEnv).find? calleePure
        | throwErrorAt source "verified_compile: {callee} has no theorem {calleePure}, which a \
            foreign entry needs: its function must be scalar and its code store-independent"
      let args := info.type.getAppArgs
      unless info.type.isAppOfArity ``LeanExe.Pipeline.ImplementsPureA 8 do
        throwErrorAt source "verified_compile: unexpected statement of {calleePure}"
      let aborts ← liftTermElabM <| PrettyPrinter.delab args[4]!
      let index ← liftTermElabM <| PrettyPrinter.delab args[6]!
      let name := Name.mkSimple (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source).getString!
      let entry ← `(Verified.Foreign.Entry.mk $(quote name.toString) 1 $(quote binding) $index 1)
      theorems := theorems.push (id (name ++ `implements), entryTerms.size,
        entry, mkIdent fns[binding]!, aborts,
        id (`pure ++ Name.mkSimple callee.getString! ++ `pure))
      entryTerms := entryTerms.push entry
    elabCommand (← `(def $(id `entries) : List Verified.Foreign.Entry := [$entryTerms,*]))
    elabCommand (← `(def $(id `module) : Wasm.Module :=
      Verified.Foreign.link $pureModule $(id `bindings) $(id `entries)))
    elabCommand (← `(theorem $(id `pure_imports) : ($pureModule).imports = [] := by
      rw [$moduleEq:ident]; rfl))
    elabCommand (← `(theorem $(id `profile) : Verified.Wasi.Relocation.Profile $pureModule := by
      rw [$moduleEq:ident]
      exact Verified.Wasi.Relocation.checkProfile_sound (by decide +kernel)))
    let pureFunctions := (← liftTermElabM <| evalModule (pureBase ++ `module)).funcs.length
    for ((theoremId, position, entry, fn, aborts, calleePure), (source, _, _, binding)) in
        theorems.zip entries do
      let positionLit := Syntax.mkNumLit (toString position)
      let bindingLit := Syntax.mkNumLit (toString binding)
      let indexLit := Syntax.mkNumLit (toString (fns.size + pureFunctions + position))
      elabCommand (← `(theorem $theoremId :
          Verified.Foreign.ImplementsPureIn (($fn).Holds $bindingLit) $aborts $(id `module)
            $indexLit ($fn).domain $source := by
        have h := Verified.Foreign.entry_implements (bindings := $(id `bindings))
          (entries := $(id `entries)) (j := $positionLit) (e := $entry)
          $(id `pure_imports) $(id `profile) $fn rfl rfl (by rw [$moduleEq:ident]; decide +kernel)
          $calleePure (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rw [show ($(id `bindings)).length + ($pureModule).funcs.length + $positionLit = $indexLit by
          rw [$moduleEq:ident]; decide +kernel] at h
        exact h))
    elabCommand (← `(def $(id `translation) : Except String LeanExe.Native.Translation :=
      Verified.Foreign.translate LeanExe.Native.nativeCap $pureModule $(id `bindings)
        $(id `entries)))
  | _ => throwUnsupportedSyntax

end Verified.Reflect.Foreign
