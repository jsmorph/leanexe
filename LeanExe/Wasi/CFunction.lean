module

public import LeanExe.Wasi.Calls

@[expose] public section

/-!
The C declaration of a function that a program calls through a flat call (`Call.foreign`): its
symbol, the header that declares it, its parameters, each a word argument of the call, the address
of one of the call's buffers, or the length of one, and its result.  The Wasmtime bridge of
`Verified/Wasi/ForeignBridge.lean` and the bridge that the C translator generates
(`LeanExe/Native/Foreign.lean`) call the function from this description.
-/

namespace LeanExe.Wasi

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

/-- A C pointer type of the forms `void *`, `const void *`, `char *`, `const char *`,
`unsigned char *`, and `const unsigned char *`. -/
def isPointer (s : String) : Bool :=
  ["void *", "const void *", "char *", "const char *", "unsigned char *",
    "const unsigned char *"].contains s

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
  deriving DecidableEq, Repr

end LeanExe.Wasi
