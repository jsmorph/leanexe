module

public import LeanExe.Native.Clight.Cop
public import LeanExe.Native.Clight.Events
public import LeanExe.Wasi.CFunction

@[expose] public section

/-!
The C functions that a translated program calls, as the translation declares them, and the premise
on the external semantics `X : LClight.ExtSem` that the native theorems take for each,
`ExtSem.Realizes X f R`.

The translation declares the C function of a `CFunction` `f` with the types of its header
(`CFunction.declaration`), whose Clight types `CParam.ctype` and `CResult.ctype` give, and calls it
as `EF_external f.symbol f.sig`.  The request of a call at the C level, `CRequest`, holds the call's
words and the bytes of its buffers, inputs and outputs in the order of the call's parameters, an
output with the bytes of its window before the call.  A reply, `CReply`, holds the word of the C
function's result and the bytes of each output after the call.  `R` is a relation from a request
to the trace of the call and its reply.

`ExtSem.Realizes X f R` states, for every memory `m` that holds the request's buffers in one block
at addresses below `2^32` (`Layout`), with every argument converted to its C type (`CFunction.args`):
(a) every execution of `X` on the arguments replies as `R` permits, its result has the reply's word,
and its memory is `m` with the outputs written at the addresses of their buffers (`fillOutputs`);
and (b) every reply that `R` permits is the reply of an execution of `X`.  The premise thus
describes the C function at the level of the program's memory, and part (a) excludes any other
change of memory, of permissions, or of the next block.  The simulation of a call uses part (b);
part (a) describes every execution of the C function, which the theorems on whole runs use.

CompCert's `extcall_properties` (`common/Events.v` of CompCert 3.18, lines 619 to 717) constrain the
`X` of an external function: at most one event, determinism up to `match_traces`, receptiveness, and
preservation of memory extensions and injections.  An `X` that meets `Realizes` with a relation
whose trace is empty and whose reply is a function of the request reads only bytes that `Byte`
values hold and writes only its output windows, as the memory operations of CompCert's own
`memcpy` do, and `Verified.Examples.WasiForeign.X₀` gives such an `X` for the three C functions of
the example.  A function whose reply the request does not determine must emit an event and accept
every result of its type that the event allows (`ec_receptive`), so its relation must have that
form.
-/

namespace LeanExe.Wasi

open LClight

/-! ## C types -/

/-- The Clight type of a C type on an LP64 target: `long`, `long long`, and `size_t` are 64-bit. -/
def CType.ctype : CType → type
  | .int => .Tint .I32 .Signed noattr
  | .uint => .Tint .I32 .Unsigned noattr
  | .long | .longLong => .Tlong .Signed noattr
  | .ulong | .ulongLong | .size => .Tlong .Unsigned noattr

/-- The argument and result type of a C type in a signature, `argtype_of_type` and
`rettype_of_type` of CompCert's `cfrontend/Ctypes.v`. -/
def CType.xtype : CType → xtype
  | .int | .uint => .Xint
  | _ => .Xlong

/-- The value of C type `ty` of the word `w`, as `hosts/foreign/word_abi.h` converts it, or `none`
when `w` lies outside the range of `ty`: an `int` is the two's-complement value of `w` in
`[-2^31, 2^31)`, an `unsigned int` a value below `2^32`, and a 64-bit type takes every word.  The
value is the cast of `w` from `unsigned long long` to `ty`. -/
def CType.ofWord : CType → UInt64 → Option val
  | .int, w => if w + 0x80000000 < 0x100000000 then some (.Vint (UInt32.ofNat (w.toNat % 2 ^ 32)))
    else none
  | .uint, w => if w < 0x100000000 then some (.Vint (UInt32.ofNat (w.toNat % 2 ^ 32))) else none
  | _, w => some (.Vlong w)

/-- The word of a value `v` of C type `ty`: the sign extension of an `int`, the zero extension of
an `unsigned int`, and the bits of a 64-bit value, or `none` when `v` does not have type `ty`. -/
def CType.toWord : CType → val → Option UInt64
  | .int, .Vint n => some (cast_int_long .Signed n)
  | .uint, .Vint n => some (cast_int_long .Unsigned n)
  | .int, _ | .uint, _ => none
  | _, .Vlong n => some n
  | _, _ => none

/-- The Clight type that a pointer type of `isPointer` points to, as `clightgen` gives it: without
`const`, and with `char` signed when `signedChar` holds, as CompCert's `cparser/Machine.ml` makes it
on x86-64, and unsigned otherwise, as on AArch64 Linux. -/
def pointee (signedChar : Bool) (s : String) : type :=
  if s == "char *" || s == "const char *" then
    .Tint .I8 (if signedChar then .Signed else .Unsigned) noattr
  else if s == "unsigned char *" || s == "const unsigned char *" then .Tint .I8 .Unsigned noattr
  else .Tvoid

def CParam.ctype (signedChar : Bool) : CParam → type
  | .word ty _ | .length ty _ => ty.ctype
  | .address pointer _ => .Tpointer (pointee signedChar pointer) noattr

def CParam.xtype : CParam → xtype
  | .word ty _ | .length ty _ => ty.xtype
  | .address _ _ => .Xptr

/-- The Clight type of a result: an ignored result is `void` or a pointer type. -/
def CResult.ctype (signedChar : Bool) : CResult → type
  | .word ty => ty.ctype
  | .ignored spelling =>
      if spelling = "void" then .Tvoid else .Tpointer (pointee signedChar spelling) noattr

def CResult.xtype : CResult → xtype
  | .word ty => ty.xtype
  | .ignored spelling => if spelling = "void" then .Xvoid else .Xptr

/-- The spelling of a C type in the translation, which includes no header: `size_t` is
`unsigned long`, its type in glibc on both LP64 targets. -/
def CType.declSpelling : CType → String
  | .size => "unsigned long"
  | ty => ty.spelling

def CParam.declSpelling : CParam → String
  | .word ty _ | .length ty _ => ty.declSpelling
  | .address pointer _ => pointer

/-- The translation's declaration of the C function, with the types of its header. -/
def CFunction.declaration (f : CFunction) : String :=
  let result := match f.result with
    | .word ty => ty.declSpelling
    | .ignored spelling => spelling
  let params := if f.params.isEmpty then "void"
    else ", ".intercalate (f.params.map CParam.declSpelling)
  let gap := if result.endsWith "*" then "" else " "
  s!"{result}{gap}{f.symbol}({params});\n"

/-- The signature of the C function, which `clightgen` derives from its declaration
(`signature_of_type`). -/
def CFunction.sig (f : CFunction) : signature :=
  { sig_args := f.params.map CParam.xtype, sig_res := f.result.xtype, sig_cc := cc_default }

/-- The C result `v` has the word `w`; an ignored result has every word. -/
def CResult.Gives : CResult → val → UInt64 → Prop
  | .word ty, v, w => ty.toWord v = some w
  | .ignored _, _, _ => True

/-- Whether each buffer of the call is an output, in the order of the call's parameters. -/
def CFunction.bufferOutputs (f : CFunction) : List Bool :=
  f.call.params.filterMap fun
    | .input => some false
    | .output => some true
    | _ => none

end LeanExe.Wasi

namespace LeanExe.Native

open LClight LeanExe.Wasi

/-! ## Requests and replies -/

/-- The entries of `xs` whose buffer is an output. -/
def outputsOf {α : Type} (kinds : List Bool) (xs : List α) : List α :=
  (kinds.zip xs).filterMap fun (output, x) => if output then some x else none

/-- A call of a C function at the C level: the call's words and the bytes of its buffers. -/
structure CRequest where
  words : List UInt64
  buffers : List (List UInt8)

/-- The reply of a C function: the word of its result, which an ignored result does not use, and
the bytes of each output after the call. -/
structure CReply where
  result : UInt64
  outputs : List (List UInt8)

/-- `m` holds `bytes` at offset `a` of block `b`, each with permission `p`. -/
def HoldsAt (m : mem) (b : block) (a : Nat) (bytes : List UInt8) (p : permission) : Prop :=
  Mem.getN bytes.length a (Mem.contents_of m b) = bytes.map .Byte ∧
    Mem.range_perm m b a (a + bytes.length) .Cur p

/-- `m` holds the buffers of `req`, at the addresses `addrs` of block `b`: an input can be read and
an output written, and each lies below `2^32`. -/
structure Layout (f : CFunction) (b : block) (req : CRequest) (addrs : List Nat) (m : mem) :
    Prop where
  words : req.words.length = f.call.params.count .word64
  buffers : req.buffers.length = f.bufferOutputs.length
  naddrs : addrs.length = req.buffers.length
  holds : ∀ (i : Nat) (output : Bool) (bytes : List UInt8) (a : Nat),
    f.bufferOutputs[i]? = some output → req.buffers[i]? = some bytes →
    addrs[i]? = some a →
    a + bytes.length ≤ 2 ^ 32 ∧ HoldsAt m b a bytes (if output then .Writable else .Readable)

/-- The argument of a parameter: a word or a buffer's length converted to its C type, or the
address of a buffer in block `b`. -/
def _root_.LeanExe.Wasi.CParam.arg (b : block) (req : CRequest) (addrs : List Nat) : CParam → Option val
  | .word ty i => ty.ofWord (req.words.getD i 0)
  | .address _ i => some (.Vptr b (UInt64.ofNat (addrs.getD i 0)))
  | .length ty i => ty.ofWord (UInt64.ofNat (req.buffers.getD i []).length)

/-- The arguments of the C function, or `none` when a word or a length lies outside the range of
its C type. -/
def _root_.LeanExe.Wasi.CFunction.args (f : CFunction) (b : block) (req : CRequest) (addrs : List Nat) :
    Option (List val) :=
  f.params.mapM (CParam.arg b req addrs)

/-- The word or the length of a parameter lies in the range of its C type. -/
def _root_.LeanExe.Wasi.CParam.converts (req : CRequest) : CParam → Bool
  | .word ty i => (ty.ofWord (req.words.getD i 0)).isSome
  | .length ty i => (ty.ofWord (UInt64.ofNat (req.buffers.getD i []).length)).isSome
  | .address _ _ => true

/-- The words and lengths of the request lie in the ranges of their C types. -/
def _root_.LeanExe.Wasi.CFunction.converts (f : CFunction) (req : CRequest) : Bool := f.params.all (CParam.converts req)

/-- `m` with `bytes` at offset `a` of block `b`. -/
def fillAt (m : mem) (b : block) (a : Nat) (bytes : List UInt8) : mem :=
  { m with
    mem_contents := m.mem_contents.insert b (Mem.setN (bytes.map .Byte) a (Mem.contents_of m b)) }

/-- `m` with each output's bytes at its address of block `b`, in order. -/
def fillOutputs (m : mem) (b : block) : List (Nat × List UInt8) → mem
  | [] => m
  | (a, bytes) :: rest => fillOutputs (fillAt m b a bytes) b rest

/-- The premise on `X` for the C function `f`, whose calls reply as `R` relates a request to the
call's trace and reply. -/
structure _root_.LClight.ExtSem.Realizes (X : ExtSem) (f : CFunction)
    (R : CRequest → trace → CReply → Prop) : Prop where
  sound : ∀ {b req addrs m vargs symb t vres m'}, Layout f b req addrs m →
    f.args b req addrs = some vargs →
    X.external_functions_sem f.symbol f.sig symb vargs m t vres m' →
    ∃ r, R req t r ∧ f.result.Gives vres r.result ∧
      m' = fillOutputs m b ((outputsOf f.bufferOutputs addrs).zip r.outputs)
  complete : ∀ {b req addrs m vargs symb t r}, Layout f b req addrs m →
    f.args b req addrs = some vargs → R req t r →
    ∃ vres, f.result.Gives vres r.result ∧
      X.external_functions_sem f.symbol f.sig symb vargs m t vres
        (fillOutputs m b ((outputsOf f.bufferOutputs addrs).zip r.outputs))

end LeanExe.Native
