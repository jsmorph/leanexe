module

public import LeanExe.Pipeline.Implements

@[expose] public section

/-!
A C function that a program calls, and its contract.  `Binding` names the function: the module and
name of the WebAssembly import, the C header and symbol, and the C types of the parameters and the
result.  `Fn` adds the contract: the arguments on which the program may call the function, its
`domain`, and the value that it returns on them, its `meaning`, a Lean function.  The contract also
states that the domain's arguments and the meaning's results lie within the ranges of the C types,
so that the conversions of the bridge, which reject a word outside its C type's range, never reject
an argument of the domain.  `Fn.Meets` states the contract of a Talos host function, which models
the C function behind the import: on the words of an argument of the domain it returns the words of
the meaning and leaves the store unchanged.
-/

namespace Verified.Foreign

open Wasm LeanExe.Pipeline

/-- The C type of a parameter or result.  Every one travels as one `i64` word. -/
inductive CType where
  | int
  | uint
  | long
  | ulong
  | longLong
  | ulongLong
  deriving DecidableEq, Repr

def CType.spelling : CType → String
  | .int => "int"
  | .uint => "unsigned int"
  | .long => "long"
  | .ulong => "unsigned long"
  | .longLong => "long long"
  | .ulongLong => "unsigned long long"

/-- The word `w` holds a value of the C type: for `int`, `w` read as a two's-complement integer
lies in the range of a 32-bit `int`, and for `unsigned int` below `2^32`.  The 64-bit types hold
every word, since the bridge requires `long` and `long long` of 64 bits. -/
def CType.Holds (t : CType) (w : UInt64) : Prop :=
  match t with
  | .int => -2 ^ 31 ≤ w.toInt64.toInt ∧ w.toInt64.toInt < 2 ^ 31
  | .uint => w.toNat < 2 ^ 32
  | .long | .ulong | .longLong | .ulongLong => True

def CType.HoldsValue (t : CType) : Value → Prop
  | .i64 w => t.Holds w
  | _ => False

/-- The import of a C function: the module and name of the WebAssembly import, the C header that
declares the function, its symbol, and the C types of its parameters and its result. -/
structure Binding where
  «module» : String
  name : String
  header : String
  symbol : String
  params : List CType
  result : CType
  deriving DecidableEq, Repr

/-- The WebAssembly signature of the import: one `i64` for each parameter and one for the
result. -/
def Binding.funcType (b : Binding) : FuncType :=
  { params := b.params.map fun _ => .i64, results := [.i64] }

def Binding.decl (b : Binding) : ImportDecl :=
  { «module» := b.module, name := b.name, params := b.funcType.params,
    results := b.funcType.results }

/-- A C function with its contract: the binding, the arguments on which a program may call it,
the value that it returns on them, and the facts that both lie within the ranges of the C types,
parameter by parameter. -/
structure Fn (α β : Type) [Scalar α] [Scalar β] where
  binding : Binding
  domain : α → Prop
  meaning : α → β
  args_fit : ∀ x, domain x → List.Forall₂ CType.HoldsValue binding.params (Scalar.values x)
  result_fits : ∀ x, domain x →
    List.Forall₂ CType.HoldsValue [binding.result] (Scalar.values (meaning x))

instance [Scalar α] [Scalar β] : CoeFun (Fn α β) (fun _ => α → β) := ⟨Fn.meaning⟩

/-- The Talos host function `h` meets the contract of `fn`: from every store, on the words of an
argument of the domain, in the order of the parameters, it returns the words of the meaning, the
last word first, as Talos places results on the stack, and leaves the store unchanged. -/
def Fn.Meets [Scalar α] [Scalar β] (fn : Fn α β) (h : HostFn Unit) : Prop :=
  ∀ (store : Store Unit) (x : α), fn.domain x →
    h.invoke store (Scalar.values x) = .Return (Scalar.values (fn.meaning x)).reverse store

/-- The host environment's function at the import index `index` meets the contract of `fn`. -/
def Fn.Holds [Scalar α] [Scalar β] (fn : Fn α β) (index : Nat) (env : HostEnv Unit) : Prop :=
  ∃ h, env.funcs[index]? = some h ∧ fn.Meets h

end Verified.Foreign
