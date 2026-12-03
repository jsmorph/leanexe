module

public import Verified.Examples.WasiForeign

@[expose] public section

/-!
The native executable of the programs of `Verified/Examples/WasiForeign.lean`.  It runs their
actions with Lean's interpreter of actions, `LeanExe.Wasi.Action.run`, whose host serves each call
of a C function through the bridge that the first argument names, by the glue of
`tests/foreign/native_glue.c`, and traps on any other flat call.  `foreign-native BRIDGE classify
WORD` prints the value of `classify` on the decimal word, and `foreign-native BRIDGE main` runs
`main` on the standard streams and exits with its status.
-/

namespace TestSupport.Foreign

open LeanExe LeanExe.Wasi

@[extern "leanexe_foreign_load"]
opaque foreignLoad (path : @& String) : IO Unit

@[extern "leanexe_foreign_call"]
opaque foreignCall (module name : @& String) (words : @& Array UInt64)
    (inputs : @& Array ByteArray) (capacities : @& Array UInt64) : IO (UInt32 × Array ByteArray)

/-- A call of a C function through the bridge: the call's words, inputs, and output capacities in
the order of its parameters, and the bridge's errno and outputs. -/
def serve (call : Call) (args : List Arg) : IO (Transfer (List Bytes)) := do
  unless call.foreign do
    return .trapped s!"{call.name}: the native executable serves only C functions" []
  let words := args.filterMap fun | .word value => some value | _ => none
  let inputs := args.filterMap fun | .bytes value => some value.data | _ => none
  let capacities := args.filterMap fun | .space capacity => some capacity | _ => none
  let (errno, outputs) ← foreignCall call.module call.name words.toArray inputs.toArray
    capacities.toArray
  return .returned errno.toUInt64 (outputs.toList.map fun data => ⟨data⟩)

def host : IO NativeHost := do
  let streams ← NativeHost.stdio
  return { streams with sys := serve }

def main : List String → IO UInt32
  | [bridge, "classify", word] => do
    foreignLoad bridge
    let some value := word.toNat? | throw (IO.userError s!"not a decimal word: {word}")
    match ← (Verified.Examples.WasiForeign.classify (UInt64.ofNat value)).run (← host) with
    | .returned result =>
      IO.println result
      return 0
    | .exited code => return code.toUInt32
    | .trapped message =>
      IO.eprintln message
      return 2
  | [bridge, "main"] => do
    foreignLoad bridge
    match ← Verified.Examples.WasiForeign.main.run (← host) with
    | .returned status | .exited status => return status.toUInt32 &&& 255
    | .trapped message =>
      IO.eprintln message
      return 2
  | _ => throw (IO.userError "usage: foreign-native BRIDGE classify WORD | BRIDGE main")

end TestSupport.Foreign

def main (args : List String) : IO UInt32 := TestSupport.Foreign.main args
