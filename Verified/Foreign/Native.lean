module

public import Verified.Foreign.Module
public import LeanExe.Native.CText

@[expose] public section

/-!
The translation to C of a module that `link` builds, and the C text of its bridge.

The translation keeps WebAssembly's function index space, imports first: import `i` is the Clight
function `funId i`, declared `EF_external` with the C name `lxi_<i>`, and defined function `k`
is `funId (imports + k)`, so every `call` translates to the function of the same index.  The
functions translate with `trFunction` and the signatures of the imports and the defined
functions in that order, and the globals, the memory, and `lx_init` are those of `translate` for
the module without functions.

The bridge is C that the translation does not cover.  For import `i` it defines
`lxb_<i>(args, result)`, which converts the words `args` to the C types of the binding's
parameters with the checked conversions of `hosts/foreign/word_abi.h`, returns 1 without calling
the C function when a word lies outside its type's range, and otherwise calls the function
through a pointer of the binding's C type, converts the result to a word, and returns 0.  The
assignment of the symbol to that pointer makes a C compiler that treats warnings as errors reject
a binding whose types disagree with the header's declaration.  The table `lx_foreign_imports`
names each import for the Wasmtime host.  Compiled with `LX_NATIVE`, the bridge also defines
`lxi_<i>`, which the native executable's translated code calls: it calls `lxb_<i>`, and on a
rejected word stores `lx_foreign_rejected` in `lx_status` and returns 0, after which the
translated code returns at once, as after a trap.
-/

namespace Verified.Foreign

open Wasm LeanExe.Native LClight

def importName (i : Nat) : String := s!"lxi_{i}"

/-- The Clight declaration of import `i` with `arity` parameters: an external function of
`unsigned long long` words. -/
def externalDef (i arity : Nat) : fundef function :=
  .External (.EF_external (importName i) ⟨List.replicate arity .Xlong, .Xlong, cc_default⟩)
    (List.replicate arity tulong) tulong cc_default

/-- The translation of `link source bindings entries` to C with `lx_mem` of `cap` pages. -/
def translate (cap : Nat) (source : Wasm.Module) (bindings : List Binding)
    (entries : List Entry) : Except String Translation := do
  let m := link source bindings entries
  if let some err := LeanExe.Native.violation source then throw err
  let some base := LeanExe.Native.translate cap { m with funcs := [], imports := [], exports := [] }
    | throw "the memory, the globals, or the capacity have no translation"
  let shift := bindings.length
  let sigs := bindings.map (fun b => some (b.params.map fun _ => VT.i64, [VT.i64])) ++
    m.funcs.map signatureOf
  let defs ← m.funcs.zipIdx.mapM fun (f, k) => do
    let some body := trFunction cap sigs m.globals.length f
      | throw s!"function {shift + k} has no translation"
    pure (funId (shift + k), globdef.Gfun (fundef.Internal body))
  let externs := bindings.zipIdx.map fun (b, i) =>
    (funId i, globdef.Gfun (externalDef i b.params.length))
  let nres := m.funcs.foldl (fun acc f =>
    if 2 ≤ f.results.length then max acc f.results.length else acc) 0
  let names := bindings.zipIdx.map (fun (_, i) => (funId i, importName i)) ++
    m.funcs.zipIdx.map fun (_, k) => (funId (shift + k), functionName m (shift + k))
  let all := base.cprogram.prog_defs ++ resDefs nres ++ externs ++ defs
  pure { base with
    names := base.names ++ resNames nres ++ names
    funcs := (List.range m.funcs.length).map (shift + ·)
    nres := nres
    cprogram := { base.cprogram with prog_defs := all, prog_public := all.map (·.1) } }

/-- The C prototype of import `i` with `arity` parameters. -/
def importPrototype (i arity : Nat) : String :=
  let params := if arity = 0 then "void" else
    ", ".intercalate (List.replicate arity "unsigned long long")
  s!"unsigned long long {importName i}({params})"

/-- The C text of the translation, after the declarations of the imports, which the printer of
Clight leaves out since it prints no external function. -/
def programText (t : Translation) (bindings : List Binding) : Except String String := do
  let declarations := bindings.zipIdx.map fun (b, i) =>
    s!"extern {importPrototype i b.params.length};\n"
  pure (String.join declarations ++ (← t.text))

/-- The checked conversion of argument `j` of the C type `t` from `args[j]` into `a<j>`. -/
def argumentText (t : CType) (j : Nat) : String :=
  let convert := match t with
    | .int => "lx_word_int"
    | .uint => "lx_word_uint"
    | .long => "lx_word_long"
    | .ulong => "lx_word_ulong"
    | .longLong => "lx_word_llong"
    | .ulongLong => "lx_word_ullong"
  s!"  {t.spelling} a{j};\n  if (!{convert}(args[{j}], &a{j})) return 1;\n"

def resultText (t : CType) : String :=
  match t with
  | .int => "lx_int_word"
  | .uint => "lx_uint_word"
  | .long => "lx_long_word"
  | .ulong => "lx_ulong_word"
  | .longLong => "lx_llong_word"
  | .ulongLong => "lx_ullong_word"

def bridgeFunction (b : Binding) (i : Nat) : String :=
  let params := if b.params.isEmpty then "void" else
    ", ".intercalate (b.params.map CType.spelling)
  let args := ", ".intercalate ((List.range b.params.length).map fun j => s!"a{j}")
  s!"int lxb_{i}(const unsigned long long *args, unsigned long long *result) \{\n" ++
    s!"  {b.result.spelling} (*const target)({params}) = &{b.symbol};\n" ++
    String.join (b.params.zipIdx.map fun (t, j) => argumentText t j) ++
    s!"  *result = {resultText b.result}(target({args}));\n  return 0;\n}\n"

def nativeFunction (b : Binding) (i : Nat) : String :=
  let params := (List.range b.params.length).map fun j => s!"unsigned long long w{j}"
  let words := ", ".intercalate ((List.range b.params.length).map fun j => s!"w{j}")
  let array := if b.params.isEmpty then "  const unsigned long long *args = 0;\n"
    else s!"  const unsigned long long args[] = \{{words}};\n"
  s!"unsigned long long {importName i}({if params.isEmpty then "void" else ", ".intercalate params}) \{\n" ++
    array ++
    s!"  unsigned long long result;\n" ++
    s!"  if (lxb_{i}(args, &result) != 0) \{\n    lx_status = lx_foreign_rejected;\n    return 0;\n  }\n" ++
    "  return result;\n}\n"

/-- A C string literal of `s`, which holds no quote, backslash, or control character. -/
def cString (s : String) : Except String String :=
  if s.all fun c => c ≠ '"' && c ≠ '\\' && 32 ≤ c.toNat && c.toNat < 127 then pure s!"\"{s}\""
  else throw s!"the name {s} needs escapes in C"

/-- Whether `s` is a C identifier. -/
def isIdentifier (s : String) : Bool :=
  match s.toList with
  | c :: rest => isIdentStart c && rest.all isIdentChar
  | [] => false

/-- Whether `s` names a header by a relative path of letters, digits, `_`, `-`, and `.`. -/
def isHeader (s : String) : Bool :=
  !s.isEmpty && (s.splitOn "/").all fun part =>
    !part.isEmpty && part != "." && part != ".." &&
      part.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

def bridgeText (bindings : List Binding) : Except String String := do
  for b in bindings do
    unless isIdentifier b.symbol && isHeader b.header do
      throw s!"the binding of {b.name} has an invalid symbol or header"
  let headers := (bindings.map (·.header)).eraseDups.map fun h => s!"#include <{h}>\n"
  let entries ← bindings.zipIdx.mapM fun (b, i) => do
    pure s!"  \{{← cString b.module}, {← cString b.name}, {b.params.length}, lxb_{i}},\n"
  pure ("/* Generated by verified_compile: the bridge of the program's imports. */\n" ++
    "#include \"word_abi.h\"\n" ++ String.join headers ++ "\n" ++
    String.join (bindings.zipIdx.map fun (b, i) => bridgeFunction b i) ++
    "\nconst lx_foreign_import lx_foreign_imports[] = {\n" ++ String.join entries ++ "};\n" ++
    s!"const unsigned lx_foreign_import_count = {bindings.length};\n" ++
    "\n#ifdef LX_NATIVE\nextern unsigned int lx_status;\n\n" ++
    String.join (bindings.zipIdx.map fun (b, i) => nativeFunction b i) ++ "#endif\n")

end Verified.Foreign
