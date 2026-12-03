module

public import Verified.Wasi.ReflectLemmas

@[expose] public section

/-!
Calls of C functions from WASI actions.  A program reaches a C function through a bridge, C that
`Verified.Wasi.bridgeText` generates and that the Wasmtime host and the native executable load,
and it calls the function as a flat call whose description names the bridge's module
(`LeanExe.Wasi.Call.foreign`).  The call's parameters are words (`word64`), bytes that the function
reads (`input`), a window of a buffer that it fills (`output`), and result words (`result64`), so
`verified_compile_wasi` compiles it to one `Command.sys` of the flat form, as for a flat call of
WASI, and the generated theorems take its contract as `sysContract` in `hostSpecWith`.

`foreign call words inputs` calls a function with words and inputs and one result word, and
`foreignFill call buffer words inputs` one that fills a window of `buffer` and has no result word.
`foreign_eq` and `foreignFill_eq` state the `sys` command of each, and the reflector uses them.
`CFunction` gives the C declaration of the function that the bridge calls.
-/

namespace Verified.Wasi

open LeanExe.Wasi LeanExe.Pipeline

/-- A call of the C function of `call` with the words `words` and the inputs `inputs`, each in the
order of the call's parameters, and one result word: the reply's errno and its first result word,
which is 0 after an errno. -/
def foreign (call : Call) (words : List UInt64) (inputs : List LeanExe.Bytes) :
    Action WordResult :=
  .sys call (sysArgs call.params words inputs []) fun reply =>
    .pure ⟨reply.errno, (resultWords call.params reply 0).headD 0⟩

/-- A call of the C function of `call` that fills a window of `buffer`.  The words hold the
window's start and count at the position of the call's output parameter, and the other words in
the order of the parameters.  The result holds the errno, the window's length as the count, and
`buffer` with the window's bytes replaced by those that the function wrote, or set to 0 after an
errno, as `FillResult.of` states. -/
def foreignFill (call : Call) (buffer : LeanExe.Bytes) (words : List UInt64)
    (inputs : List LeanExe.Bytes) : Action FillResult :=
  .sys call (sysArgs call.params words inputs [buffer]) fun reply =>
    .pure (flatFill call.params words buffer reply)

/-- The C type of a word argument, of a buffer's length, or of a result. -/
inductive CType where
  | int
  | uint
  | long
  | ulong
  | longLong
  | ulongLong
  | size
  deriving DecidableEq, Repr

def CType.spelling : CType → String
  | .int => "int"
  | .uint => "unsigned int"
  | .long => "long"
  | .ulong => "unsigned long"
  | .longLong => "long long"
  | .ulongLong => "unsigned long long"
  | .size => "size_t"

/-- A parameter of a C function: the call's word argument `index` converted to `type`, the address
of the call's buffer `index` as the C pointer type `pointer`, or the length of buffer `index`
converted to `type`.  The buffers are the call's inputs and outputs in the order of its
parameters. -/
inductive CParam where
  | word (type : CType) (index : Nat)
  | address (pointer : String) (index : Nat)
  | length (type : CType) (index : Nat)
  deriving DecidableEq, Repr

/-- The result of a C function: a value of `type`, which becomes the call's result word, or a value
of the C type `spelling` that the bridge ignores, such as the pointer that `memset` returns. -/
inductive CResult where
  | word (type : CType)
  | ignored (spelling : String)
  deriving DecidableEq, Repr

/-- A C function that a program calls: the flat call that reaches it, the header that declares it,
its symbol, its parameters, and its result. -/
structure CFunction where
  call : Call
  header : String
  symbol : String
  params : List CParam
  result : CResult
  deriving Repr

namespace Reflect

variable {pureSigs : List Sig} {effectSigs : List EffectSig} {context : List Ty}

theorem map_get_nil (env : Env context) (type : Ty) :
    ([] : List (Var context type)).map env.get = [] := rfl

theorem map_get_cons (env : Env context) {type : Ty} (place : Var context type)
    (places : List (Var context type)) (value : type.denote) (values : List type.denote)
    (h : env.get place = value) (hs : places.map env.get = values) :
    (place :: places).map env.get = value :: values := by
  rw [List.map_cons, h, hs]

theorem foreign_eq (call : Call) (pureFuns : Funs pureSigs) (effectFuns : EffectFuns effectSigs)
    (env : Env context) (words : List (Var context .word)) (inputs : List (Var context .bytes))
    (wordValues : List UInt64) (inputValues : List LeanExe.Bytes)
    (hWords : words.map env.get = wordValues) (hInputs : inputs.map env.get = inputValues) :
    (Command.sys (pureSigs := pureSigs) (effectSigs := effectSigs) call (.flat 1 false) words
      inputs []).denote pureFuns effectFuns env =
      flattenAction (Flat.flat : WordResult → UInt64 × UInt64)
        (foreign call wordValues inputValues) := by
  subst hWords hInputs
  rfl

theorem foreignFill_eq (call : Call) (pureFuns : Funs pureSigs)
    (effectFuns : EffectFuns effectSigs) (env : Env context) (buffer : Var context .bytes)
    (words : List (Var context .word)) (inputs : List (Var context .bytes))
    (bufferValue : LeanExe.Bytes) (wordValues : List UInt64) (inputValues : List LeanExe.Bytes)
    (hBuffer : env.get buffer = bufferValue) (hWords : words.map env.get = wordValues)
    (hInputs : inputs.map env.get = inputValues) :
    (Command.sys (pureSigs := pureSigs) (effectSigs := effectSigs) call (.flat 0 true) words
      inputs [buffer]).denote pureFuns effectFuns env =
      flattenAction (Flat.flat : FillResult → UInt64 × UInt64 × LeanExe.Bytes)
        (foreignFill call bufferValue wordValues inputValues) := by
  subst hBuffer hWords hInputs
  rfl

end Reflect

end Verified.Wasi
