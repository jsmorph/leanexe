module

public import Verified.Reflect.Foreign

@[expose] public section

/-!
A program that calls the C library's `toupper` and branches on its reply.  `classify c` passes
`c` to `toupper` and gives a negative reply, `EOF`, to the helper `recover`.  The contract of
`toupper` is that of C11 7.4.2.2 in the "C" locale, in which every C program starts (C11
7.11.1.1): on `EOF`, -1 in the C libraries that the tests use, and on the values of
`unsigned char`, it returns the upper-case letter of a lower-case one and the argument otherwise.
C11 7.4 leaves `toupper` undefined on other arguments, so they lie outside the domain.
-/

namespace Verified.Examples.Foreign

open Verified.Foreign LeanExe.Pipeline

/-- `toupper` in the "C" locale on `EOF` and the values of `unsigned char`. -/
def toupperC (c : Int64) : Int64 := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

theorem holds_int {c : Int64} (h : -2 ^ 31 ≤ c.toInt ∧ c.toInt < 2 ^ 31) :
    CType.HoldsValue .int (.i64 c.toUInt64) := by
  simpa only [CType.HoldsValue, CType.Holds, Int64.toInt64_toUInt64] using h

theorem domain_toInt {c : Int64} (h : c = -1 ∨ (0 ≤ c ∧ c ≤ 255)) :
    c.toInt = -1 ∨ (0 ≤ c.toInt ∧ c.toInt ≤ 255) := by
  rcases h with rfl | ⟨h0, h1⟩
  · left; decide
  · simp only [Int64.le_iff_toInt_le] at h0 h1
    simp at h0 h1
    omega

theorem toupperC_toInt {c : Int64} (h : c.toInt = -1 ∨ (0 ≤ c.toInt ∧ c.toInt ≤ 255)) :
    -2 ^ 31 ≤ (toupperC c).toInt ∧ (toupperC c).toInt < 2 ^ 31 := by
  unfold toupperC
  split
  · rename_i hr
    simp only [Int64.le_iff_toInt_le] at hr
    simp at hr
    rw [Int64.toInt_sub, Int.bmod_def]
    simp
    omega
  · omega

def upper : Fn Int64 Int64 where
  binding :=
    { «module» := "libc", name := "toupper", header := "ctype.h", symbol := "toupper",
      params := [.int], result := .int }
  domain c := c = -1 ∨ (0 ≤ c ∧ c ≤ 255)
  meaning := toupperC
  args_fit _ h := .cons (holds_int (by have := domain_toInt h; omega)) .nil
  result_fits _ h := .cons (holds_int (toupperC_toInt (domain_toInt h))) .nil

def recover (r : Int64) : Int64 := r + 100

def classifyReply (r : Int64) : Int64 := if r < 0 then recover r else r

def classify (c : Int64) : Int64 := classifyReply (upper c)

verified_compile (foreign := [upper]) compiled := [recover, classifyReply, classify]

/-- A Talos host function that models the bridge of `toupper`: it rejects a word outside the range
of `int` with a trap, as `lx_word_int` of `hosts/foreign/word_abi.h` does, and returns `toupperC`
of any other. -/
def upperModel : Wasm.HostFn Unit where
  params := [.i64]
  results := [.i64]
  invoke store args := match args with
    | [.i64 w] =>
      if -2 ^ 31 ≤ w.toInt64.toInt ∧ w.toInt64.toInt < 2 ^ 31 then
        .Return [.i64 (toupperC w.toInt64).toUInt64] store
      else .Trap store "foreign call: an argument lies outside its C type"
    | _ => .Trap store "foreign call: the arguments are not one word"

/-- The model meets the contract, so the premise of `compiled.classify.implements` holds of a
host environment whose import is the model. -/
theorem upperModel_meets : upper.Meets upperModel := by
  intro store x hx
  have hRange : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
    have := domain_toInt hx
    omega
  show (if -2 ^ 31 ≤ x.toUInt64.toInt64.toInt ∧ x.toUInt64.toInt64.toInt < 2 ^ 31 then
      Wasm.HostResult.Return [.i64 (toupperC x.toUInt64.toInt64).toUInt64] store
    else .Trap store "foreign call: an argument lies outside its C type") = _
  rw [Int64.toInt64_toUInt64, if_pos hRange]
  rfl

/-- In every host environment whose `toupper` meets its contract, the export `classify` returns
`'A'` on `'a'` and leaves the store unchanged. -/
theorem classify_lower (env : Wasm.HostEnv Unit) (hHost : upper.Holds 0 env)
    (store : Wasm.Store Unit) :
    Wasm.Runs false env compiled.module 5 store [.i64 97] fun final values =>
      final = store ∧ values = [.i64 65] := by
  refine (compiled.classify.implements env hHost store 97 (.inr ⟨by decide, by decide⟩)).mono ?_
  rintro final values ⟨hFinal, hValues⟩
  have hValue : classify 97 = 65 := by decide
  refine ⟨hFinal, ?_⟩
  rw [← List.reverse_reverse values, hValues, hValue]
  rfl

/-- On `EOF`, -1, `toupper` replies -1, and `classify` returns `recover (-1)`, 99. -/
theorem classify_eof (env : Wasm.HostEnv Unit) (hHost : upper.Holds 0 env)
    (store : Wasm.Store Unit) :
    Wasm.Runs false env compiled.module 5 store [.i64 (-1 : Int64).toUInt64] fun final values =>
      final = store ∧ values = [.i64 99] := by
  refine (compiled.classify.implements env hHost store (-1) (.inl rfl)).mono ?_
  rintro final values ⟨hFinal, hValues⟩
  have hValue : classify (-1) = 99 := by decide
  refine ⟨hFinal, ?_⟩
  rw [← List.reverse_reverse values, hValues, hValue]
  rfl

#print axioms compiled.classify.implements
#print axioms upperModel_meets
#print axioms classify_lower
#print axioms classify_eof

end Verified.Examples.Foreign
