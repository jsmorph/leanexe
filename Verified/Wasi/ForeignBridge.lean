module

public import Verified.Wasi.Foreign

@[expose] public section

/-!
The C text of the bridge of a program's C functions.  For the function `k` of the list,
`bridgeText` writes `lxb_<k>(words, buffers, lengths, results)`, which receives the call's word
arguments, the addresses and lengths of its buffers (its inputs and outputs, in the order of its
parameters), and room for its result words.  It converts each word and length that the function
takes to the parameter's C type with the checked conversions of `hosts/foreign/word_abi.h`, returns
errno 61 (`overflow`) without calling the function when a value lies outside its type's range,
calls the function through a pointer of the declared type, stores a word result in `results[0]`,
and returns 0.  The assignment of the symbol to that pointer makes a C compiler that treats
warnings as errors reject a declaration whose types disagree with the header's.

The table `lx_foreign_imports` gives the module, the name, and the kinds of the parameters of each
call, one letter each: `w` for a word, `i` for an input, `o` for an output, and `r` for a result
word.  The Wasmtime host and the native executable read the call's core arguments by these kinds,
check that each buffer and result word lies in memory, and call the bridge.
-/

namespace Verified.Wasi

open LeanExe.Wasi

def _root_.LeanExe.Wasi.Param.kindLetter : Param → Option Char
  | .word64 => some 'w'
  | .input => some 'i'
  | .output => some 'o'
  | .result64 => some 'r'
  | _ => none

/-- The checked conversion of `hosts/foreign/word_abi.h` from a word to the C type. -/
def _root_.LeanExe.Wasi.CType.fromWordName : CType → String
  | .int => "lx_word_int"
  | .uint => "lx_word_uint"
  | .long => "lx_word_long"
  | .ulong => "lx_word_ulong"
  | .longLong => "lx_word_llong"
  | .ulongLong => "lx_word_ullong"
  | .size => "lx_word_size"

/-- The conversion of `hosts/foreign/word_abi.h` from the C type to a word. -/
def _root_.LeanExe.Wasi.CType.toWordName : CType → String
  | .int => "lx_int_word"
  | .uint => "lx_uint_word"
  | .long => "lx_long_word"
  | .ulong => "lx_ulong_word"
  | .longLong => "lx_llong_word"
  | .ulongLong => "lx_ullong_word"
  | .size => "lx_size_word"

/-- A C string literal of `s`, which holds no quote, backslash, or control character. -/
def cString (s : String) : Except String String :=
  if s.all fun c => c ≠ '"' && c ≠ '\\' && 32 ≤ c.toNat && c.toNat < 127 then pure s!"\"{s}\""
  else throw s!"the name {s} needs escapes in C"

def isIdentifier (s : String) : Bool :=
  match s.toList with
  | c :: rest => (c.isAlpha || c == '_') && rest.all fun c => c.isAlphanum || c == '_'
  | [] => false

/-- A header named by a relative path of letters, digits, `_`, `-`, and `.`. -/
def isHeader (s : String) : Bool :=
  !s.isEmpty && (s.splitOn "/").all fun part =>
    !part.isEmpty && part != "." && part != ".." &&
      part.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- A C pointer type of the forms `void *`, `const void *`, `char *`, `const char *`,
`unsigned char *`, and `const unsigned char *`. -/
def isPointer (s : String) : Bool :=
  ["void *", "const void *", "char *", "const char *", "unsigned char *",
    "const unsigned char *"].contains s

/-- The kinds of the call's parameters, or an error for a parameter that a C call does not
have. -/
def _root_.LeanExe.Wasi.CFunction.kinds (f : CFunction) : Except String String := do
  let letters ← f.call.params.mapM fun param => match param.kindLetter with
    | some letter => pure letter
    | none => throw s!"{f.call.name}: a parameter that a C call does not have"
  pure (String.ofList letters)

/-- The checks of a function's description: a call of a C function, a symbol, a header, pointer
types of the listed forms, indices of words and buffers that the call has, and a word result
exactly when the call has one result word. -/
def _root_.LeanExe.Wasi.CFunction.check (f : CFunction) : Except String Unit := do
  unless f.call.foreign do throw s!"{f.call.name}: not a call of a C function"
  unless isIdentifier f.symbol && isHeader f.header do
    throw s!"{f.call.name}: an invalid symbol or header"
  let words := f.call.params.count .word64
  let buffers := f.call.params.countP fun param => param == .input || param == .output
  for param in f.params do
    match param with
    | .word _ index =>
      unless index < words do throw s!"{f.call.name}: word {index} does not exist"
    | .address pointer index =>
      unless isPointer pointer do throw s!"{f.call.name}: the pointer type {pointer}"
      unless index < buffers do throw s!"{f.call.name}: buffer {index} does not exist"
    | .length _ index =>
      unless index < buffers do throw s!"{f.call.name}: buffer {index} does not exist"
  let results := f.call.params.count .result64
  match f.result with
  | .word _ => unless results == 1 do throw s!"{f.call.name}: a word result needs one result word"
  | .ignored spelling =>
    unless results == 0 && (spelling == "void" || isPointer spelling) do
      throw s!"{f.call.name}: an ignored result of {spelling}"

def _root_.LeanExe.Wasi.CParam.spelling : CParam → String
  | .word type _ | .length type _ => type.spelling
  | .address pointer _ => pointer

/-- The statements that compute argument `position` of the function into `a<position>`. -/
def _root_.LeanExe.Wasi.CParam.text (position : Nat) : CParam → String
  | .word type index =>
    s!"  {type.spelling} a{position};\n" ++
      s!"  if (!{type.fromWordName}(words[{index}], &a{position})) \{\n    return 61;\n  }\n"
  | .address pointer index => s!"  {pointer} a{position} = ({pointer})buffers[{index}];\n"
  | .length type index =>
    s!"  {type.spelling} a{position};\n" ++
      s!"  if (!{type.fromWordName}(lengths[{index}], &a{position})) \{\n    return 61;\n  }\n"

def _root_.LeanExe.Wasi.CFunction.text (f : CFunction) (k : Nat) : String :=
  let resultType := match f.result with
    | .word type => type.spelling
    | .ignored spelling => spelling
  let paramTypes := if f.params.isEmpty then "void"
    else ", ".intercalate (f.params.map CParam.spelling)
  let args := ", ".intercalate ((List.range f.params.length).map fun position => s!"a{position}")
  let usesWords := f.params.any fun | .word .. => true | _ => false
  let usesBuffers := f.params.any fun | .address .. => true | _ => false
  let usesLengths := f.params.any fun | .length .. => true | _ => false
  let unused :=
    (if usesWords then "" else "  (void)words;\n") ++
    (if usesBuffers then "" else "  (void)buffers;\n") ++
    (if usesLengths then "" else "  (void)lengths;\n")
  let call := match f.result with
    | .word type => s!"  results[0] = {type.toWordName}(target({args}));\n"
    | .ignored _ => s!"  (void)results;\n  (void)target({args});\n"
  s!"int lxb_{k}(const unsigned long long *words, unsigned char *const *buffers,\n" ++
    s!"    const unsigned long long *lengths, unsigned long long *results) \{\n" ++
    unused ++
    s!"  {resultType} (*const target)({paramTypes}) = &{f.symbol};\n" ++
    String.join (f.params.zipIdx.map fun (param, position) => param.text position) ++
    call ++ "  return 0;\n}\n"

/-- The bridge of the C functions `functions`. -/
def bridgeText (functions : List CFunction) : Except String String := do
  if functions.isEmpty then throw "a bridge needs a C function"
  for f in functions do f.check
  let headers := (functions.map (·.header)).eraseDups.map fun header => s!"#include <{header}>\n"
  let entries ← functions.zipIdx.mapM fun (f, k) => do
    let kinds ← cString (← f.kinds)
    pure s!"  \{{← cString f.call.module}, {← cString f.call.name}, {kinds}, lxb_{k}},\n"
  pure ("/* Generated by verified_compile_wasi: the bridge of the program's C functions. */\n" ++
    "#define _POSIX_C_SOURCE 200809L\n" ++
    "#include \"word_abi.h\"\n" ++ String.join headers ++ "\n" ++
    String.join (functions.zipIdx.map fun (f, k) => f.text k ++ "\n") ++
    "const lx_foreign_import lx_foreign_imports[] = {\n" ++ String.join entries ++ "};\n" ++
    s!"const unsigned lx_foreign_import_count = {functions.length};\n")

end Verified.Wasi
