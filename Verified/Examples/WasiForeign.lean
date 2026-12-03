module

public import Verified.Wasi
public import LeanExe.Wasi.WriteAll

@[expose] public section

/-!
WASI programs that call C functions of the C library through a bridge.  `classify c` calls
`toupper` on `c` and gives a negative reply, `EOF`, to `recover`.  `main` reads up to 16 bytes of
standard input into a buffer, finds with `strnlen`, which reads the buffer, the bytes before the
first zero byte, upper-cases each of them with `toupper`, fills the rest of the 16 bytes with `.`
with `memset`, which writes a window of the buffer, and writes the 16 bytes to standard output.

Each C function's contract comes from its standard: `toupper` from C11 7.4.2.2 in the "C" locale,
in which every C program starts (C11 7.11.1.1), on its domain of C11 7.4 paragraph 1, `EOF` and
the values of `unsigned char`, with -1 for `EOF` as in glibc and musl; `strnlen` from POSIX.1-2017
(The Open Group Base Specifications Issue 7, `strlen`, `strnlen`); and `memset` from C11 7.24.6.1.
The generated `.implements` and `.start` theorems take the contract of each call's import as
`sysContract` in `hostSpecWith`: the import changes memory only in the call's output regions and
replies as the host's relation `Host.sys` permits.  `ToupperContract`, `StrnlenContract`, and
`MemsetContract` state what each function's standard requires of that relation, and
`classify_exec` proves from `ToupperContract` what `classify` returns.
-/

namespace Verified.Examples.WasiForeign

open LeanExe LeanExe.Wasi Verified.Wasi

/-- `int toupper(int c)` of `<ctype.h>`: one word, converted to `int`, and the result word. -/
def toupperC : CFunction where
  call := { name := "toupper", params := [.word64, .result64], «module» := "libc" }
  header := "ctype.h"
  symbol := "toupper"
  params := [.word .int 0]
  result := .word .int

/-- `size_t strnlen(const char *s, size_t maxlen)` of `<string.h>`: an input, whose address and
length are `s` and `maxlen`, and the result word. -/
def strnlenC : CFunction where
  call := { name := "strnlen", params := [.input, .result64], «module» := "libc" }
  header := "string.h"
  symbol := "strnlen"
  params := [.address "const char *" 0, .length .size 0]
  result := .word .size

/-- `void *memset(void *s, int c, size_t n)` of `<string.h>`: an output, whose address and length
are `s` and `n`, and one word, converted to `int`; the bridge ignores the returned pointer. -/
def memsetC : CFunction where
  call := { name := "memset", params := [.output, .word64], «module» := "libc" }
  header := "string.h"
  symbol := "memset"
  params := [.address "void *" 0, .word .int 0, .length .size 0]
  result := .ignored "void *"

def functions : List CFunction := [toupperC, strnlenC, memsetC]

def recover (r : UInt64) : UInt64 := r + 100

/-- `toupper` of `c`, or `recover` of a negative reply, or 999 after an errno. -/
def classify (c : UInt64) : Action UInt64 := do
  let reply ← foreign toupperC.call [c] []
  if reply.errno != 0 then
    pure 999
  else if reply.value.toInt64 < 0 then
    pure (recover reply.value)
  else
    pure reply.value

def main : Action UInt64 := do
  let input ← readStdin (Bytes.build 16 fun _ => 0) 0 16
  if input.errno != 0 then
    pure input.errno
  else
    let length ← foreign strnlenC.call [] [input.buffer]
    if length.errno != 0 then
      pure length.errno
    else
      let upper ← loop length.value input.buffer (fun _ _ => true) fun index buffer => do
        let letter ← foreign toupperC.call [buffer.get index] []
        pure (buffer.set index letter.value)
      let filled ← foreignFill memsetC.call upper [length.value, 16 - length.value, 46] []
      if filled.errno != 0 then
        pure filled.errno
      else
        let written ← writeAll filled.buffer 0 16
        pure (if written == 16 then 0 else 77)

verified_compile_wasi callable := [recover, classify]
verified_compile_wasi command (main := main) := [writeAll, main]

/-- The value of `toupper` in the "C" locale on a word of its domain. -/
def toupperSpec (c : UInt64) : UInt64 := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

/-- The domain of `toupper`, C11 7.4 paragraph 1: `EOF`, -1, and the values of `unsigned char`. -/
def ToupperDomain (c : UInt64) : Prop := c = 18446744073709551615 ∨ c ≤ 255

/-- The contract of `toupper` as a property of the host's replies: a call on a word of the domain
returns errno 0 and the result word of `toupperSpec`, and leaves the world unchanged. -/
def ToupperContract {World : Type} (host : Host World) : Prop :=
  ∀ world c reply world', ToupperDomain c →
    host.sys world toupperC.call [.word c] reply world' →
      ∃ outputs, reply = .returned 0 outputs ∧
        (⟨0, outputs⟩ : Reply).word 0 = toupperSpec c ∧ world' = world

def classifySpec (c : UInt64) : UInt64 :=
  if (toupperSpec c).toInt64 < 0 then recover (toupperSpec c) else toupperSpec c

/-- The bytes before the first zero byte of `s`, or all of them: the value of `strnlen` on `s` and
its size. -/
def strnlenSpec (s : Bytes) : UInt64 := UInt64.ofNat ((s.data.toList.idxOf? 0).getD s.data.size)

/-- The contract of `strnlen` as a property of the host's replies: a call on the bytes `s` returns
errno 0 and the result word of `strnlenSpec`, and leaves the world unchanged.  POSIX.1-2017 states
that `strnlen` examines at most `maxlen` bytes, here the input's size. -/
def StrnlenContract {World : Type} (host : Host World) : Prop :=
  ∀ world s reply world', host.sys world strnlenC.call [.bytes s] reply world' →
    ∃ outputs, reply = .returned 0 outputs ∧
      (⟨0, outputs⟩ : Reply).word 0 = strnlenSpec s ∧ world' = world

/-- A word inside the range of `int`, read as two's complement. -/
def IntRange (c : UInt64) : Prop := -2 ^ 31 ≤ c.toInt64.toInt ∧ c.toInt64.toInt < 2 ^ 31

/-- The contract of `memset` as a property of the host's replies: a call that fills `n` bytes with
a word inside the range of `int` returns errno 0 and `n` bytes of the word's low eight bits, the
value of `c` converted to `unsigned char` (C11 7.24.6.1), and leaves the world unchanged; a word
outside the range returns errno 61, the bridge's rejection. -/
def MemsetContract {World : Type} (host : Host World) : Prop :=
  ∀ world n c reply world', host.sys world memsetC.call [.space n, .word c] reply world' →
    (IntRange c → reply = .returned 0 [Bytes.build n fun _ => c] ∧ world' = world) ∧
      (¬IntRange c → ∃ outputs, reply = .returned 61 outputs ∧ world' = world)

theorem toupper_args (c : UInt64) : sysArgs toupperC.call.params [c] [] [] = [.word c] := rfl

/-- Under the contract of `toupper`, every run of `classify` on a word of its domain returns
`classifySpec` and leaves the world unchanged. -/
theorem classify_exec {World : Type} (host : Host World) (contract : ToupperContract host)
    (c : UInt64) (hc : ToupperDomain c) {world final : World} {trace : List Event}
    {outcome : Outcome UInt64} (run : Exec host (classify c) world trace outcome final) :
    outcome = .returned (classifySpec c) ∧ final = world := by
  obtain ⟨after, first, middle, rest, hFirst, hRest, -⟩ := Exec.unbind _ run
  unfold foreign at hFirst
  rw [toupper_args] at hFirst
  cases hFirst with
  | sys_reject hFits _ =>
    exact absurd (show toupperC.call.reject [.word c] = 0 from rfl) hFits
  | sys_trap hFits hHost =>
    obtain ⟨outputs, hReply, -, -⟩ := contract _ c _ _ hc hHost
    cases hReply
  | sys_return hFits hHost hNext =>
    obtain ⟨outputs, hReply, hWord, rfl⟩ := contract _ c _ _ hc hHost
    cases hReply
    rename_i committed
    cases hNext
    simp only [Continue] at hRest
    have hErrno : (sysReply 0 committed).errno = 0 := rfl
    have hValue : (resultWords toupperC.call.params (sysReply 0 committed) 0).headD 0 =
        toupperSpec c := hWord
    rw [hErrno, hValue] at hRest
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hRest
    unfold classifySpec
    split at hRest <;> rename_i hSign <;> simp only [hSign, ite_true, ite_false] <;>
      cases hRest <;> exact ⟨rfl, rfl⟩

#print axioms callable.classify.implements
#print axioms command.start
#print axioms classify_exec

end Verified.Examples.WasiForeign
