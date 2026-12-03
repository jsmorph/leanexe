module

public import Verified.Foreign.Binding
public import Verified.Foreign.Relocation
public import Verified.Correct

@[expose] public section

/-!
The module of a program that calls C functions.  `link source bindings entries` imports the
C functions of `bindings` first, then holds the functions of `source`, a module of the verified
compiler without imports, relocated past the imports, and then one entry for each element of
`entries`.  An entry passes its parameters to the C function at the import `binding` and the
reply to the function `callee` of `source`, and returns that function's results.

`ImplementsPureIn` is `LeanExe.Pipeline.ImplementsPureA` for the host environments that a
predicate admits and the arguments that a precondition admits.  `entry_implements` proves it for
an entry from the contract of its C function, `Fn.Holds`, and the theorem `ImplementsPureA` of its
callee in `source`, which the relocation carries to the linked module.
-/

namespace Verified.Foreign

open Wasm LeanExe.Pipeline

/-- An entry of the linked module: its export name, its number of parameters, the import that it
calls on its parameters, the function of the module without imports that it calls on the reply,
and that function's number of results. -/
structure Entry where
  name : String
  arity : Nat
  binding : Nat
  callee : Nat
  results : Nat
  deriving DecidableEq, Repr

def Entry.funcType (e : Entry) : FuncType :=
  { params := List.replicate e.arity .i64, results := List.replicate e.results .i64 }

/-- The parameters in order, the call of the import, and the call of the callee, which the shift
moves past the imports. -/
def Entry.code (shift : Nat) (e : Entry) : Program :=
  (List.range' 0 e.arity).map Instruction.localGet ++ [.call e.binding, .call (shift + e.callee)]

def Entry.function (shift typeIdx : Nat) (e : Entry) : Function :=
  { params := e.funcType.params, results := e.funcType.results, body := e.code shift,
    typeIdx := some typeIdx }

/-- The functions of the entries, after the relocated functions of `source`, with their types
after those of `source` and of the imports. -/
def entryFunctions (source : Module) (bindings : List Binding) (entries : List Entry) :
    List Function :=
  entries.zipIdx.map fun (e, i) =>
    e.function bindings.length (source.types.length + bindings.length + i)

def link (source : Module) (bindings : List Binding) (entries : List Entry) : Module :=
  let shift := bindings.length
  let types := source.types ++ bindings.map Binding.funcType ++ entries.map Entry.funcType
  { source with
    imports := bindings.map Binding.decl
    types := types
    gcTypes := types.map fun type => { comp := .func type }
    funcs := source.funcs.map (Relocation.function shift) ++
      entryFunctions source bindings entries
    exports := source.exports.map (fun x => { x with funcIdx := shift + x.funcIdx }) ++
      entries.zipIdx.map fun (e, i) =>
        { name := e.name, funcIdx := shift + source.funcs.length + i } }

theorem link_layout (source : Module) (bindings : List Binding) (entries : List Entry)
    (hImports : source.imports = []) :
    Relocation.Layout bindings.length source (link source bindings entries) where
  sourceImports := hImports
  targetImports := by simp [link]
  functions := by
    intro index f h
    have hIndex : index < source.funcs.length := (List.getElem?_eq_some_iff.mp h).1
    simp only [link]
    rw [List.getElem?_append_left (by simpa using hIndex), List.getElem?_map, h]
    rfl
  memory64 := rfl
  memoryCap := rfl

/-- `ImplementsPureA` for the host environments that `Hosts` admits and the arguments that `pre`
admits: from any store, with arguments that represent `x`, the call returns the values of `f x`
and leaves the store unchanged, or, when `aborts`, traps at `unreachable`. -/
def ImplementsPureIn [Scalar α] [Scalar β] (Hosts : HostEnv Unit → Prop) (aborts : Bool)
    (m : Module) (entry : Nat) (pre : α → Prop) (f : α → β) : Prop :=
  ∀ env, Hosts env → ∀ (store : Store Unit) (x : α), pre x →
    Runs aborts env m entry store (Scalar.values x).reverse fun final values =>
      final = store ∧ values.reverse = Scalar.values (f x)

theorem run_import {m : Module} {env : HostEnv Unit} {index fuel : Nat} {decl : ImportDecl}
    {h : HostFn Unit} {store final : Store Unit} {args rest results : List Value}
    (hDecl : m.imports[index]? = some decl) (hFn : env.funcs[index]? = some h)
    (hArgs : args.length = decl.params.length) (hResults : results.length = decl.results.length)
    (hInvoke : h.invoke store args = .Return results final) :
    run fuel m index store (args.reverse ++ rest) env = .Success (results ++ rest) final := by
  simp only [run, hDecl, hFn]
  have hTake : (args.reverse ++ rest).take decl.params.length = args.reverse := by
    rw [List.take_append_of_le_length (by simp [hArgs]), List.take_of_length_le (by simp [hArgs])]
  have hDrop : (args.reverse ++ rest).drop decl.params.length = rest := by
    rw [List.drop_append_of_le_length (by simp [hArgs]), List.drop_of_length_le (by simp [hArgs]),
      List.nil_append]
  rw [hTake, hDrop, List.reverse_reverse, hInvoke]
  simp only [List.take_of_length_le (show results.length ≤ decl.results.length by omega)]

/-- An entry computes its callee on the reply of its C function, for every host environment in
which the import meets the C function's contract and every argument of its domain. -/
theorem entry_implements {α β γ : Type} [Scalar α] [Scalar β] [Scalar γ] {aborts : Bool}
    {source : Module} {bindings : List Binding} {entries : List Entry}
    (hImports : source.imports = []) (profile : Wasi.Relocation.Profile source)
    (fn : Fn α β) {g : β → γ} {j : Nat} {e : Entry} (he : entries[j]? = some e)
    (hBinding : bindings[e.binding]? = some fn.binding)
    (hCallee : e.callee < source.funcs.length)
    (hg : ImplementsPureA aborts source e.callee g)
    (hArity : ∀ x : α, (Scalar.values x).length = e.arity)
    (hReply : ∀ y : β, (Scalar.values y).length = 1)
    (hResults : ∀ z : γ, (Scalar.values z).length = e.results) :
    ImplementsPureIn (fn.Holds e.binding) aborts (link source bindings entries)
      (bindings.length + source.funcs.length + j) fn.domain (fun x => g (fn.meaning x)) := by
  intro env ⟨h, hFn, hMeets⟩ store x hx
  have hj : j < entries.length := (List.getElem?_eq_some_iff.mp he).1
  have hFunction : (link source bindings entries).funcs[
      bindings.length + source.funcs.length + j -
        (link source bindings entries).imports.length]? =
      some (e.function bindings.length (source.types.length + bindings.length + j)) := by
    have hSub : bindings.length + source.funcs.length + j -
        (link source bindings entries).imports.length = source.funcs.length + j := by
      simp [link]; omega
    rw [hSub]
    simp only [link]
    rw [List.getElem?_append_right (by simp)]
    simp [entryFunctions, he]
  have hImport : (link source bindings entries).imports[
      bindings.length + source.funcs.length + j]? = none :=
    List.getElem?_eq_none (by simp [link]; omega)
  apply Runs.of_wp_entry_for hFunction ?_ hImport
  have hWidth : (Scalar.values x).length = e.arity := hArity x
  have hParams : fn.binding.params.length = (Scalar.values x).length :=
    (fn.args_fit x hx).length_eq
  simp only [Entry.function, Entry.funcType, Function.numParams, List.length_replicate,
    Function.toLocals]
  rw [List.take_of_length_le (by simp [hWidth]), List.reverse_reverse]
  simp only [Entry.code, ← hWidth]
  refine wp_localGets (Scalar.values x) 0 _ (fun i hi => ?_) ?_
  · simp [Locals.get, hi]
  · simp only [List.append_nil]
    have hDecl : (link source bindings entries).imports[e.binding]? = some fn.binding.decl := by
      simp [link, hBinding]
    refine wp_call_at (Post := fun final values =>
        final = store ∧ values = (Scalar.values (fn.meaning x)).reverse) ⟨0, fun fuel _ => ?_⟩ ?_
    · refine ⟨_, _, ?_, rfl, rfl⟩
      have hRun := run_import (fuel := fuel) (rest := []) hDecl hFn
        (by simp [Binding.decl, Binding.funcType, hParams])
        (by simp [Binding.decl, Binding.funcType, hReply]) (hMeets store x hx)
      simpa only [List.append_nil] using hRun
    · rintro final values ⟨hFinal, hValues⟩
      subst hValues
      rw [hFinal]
      have hTransported := Relocation.runs_transport
        (link_layout source bindings entries hImports) profile hCallee
        (targetHost := env) (hg env store (fn.meaning x))
      refine wp_call_runs hTransported ?_ ?_
      · cases aborts <;> simp [TrapOK, TrapMsg]
      · rintro final results ⟨rfl, hValues⟩
        rw [wp_nil]
        have hLength : results.length = e.results := by
          rw [← List.length_reverse, hValues, hResults]
        refine ⟨rfl, ?_⟩
        rw [List.take_of_length_le (by simp [hLength]),
          List.drop_of_length_le (by simp), List.append_nil]
        exact hValues

end Verified.Foreign
