module

public import Library.Numerics.Decimal.Scratch.Compiled
public import Library.Numerics.Decimal.Scratch.ScratchPrint
public import Library.Numerics.Decimal.ParseFloat.ParseFloatBytes
public import Library.Numerics.Decimal.PrintFloat.PrintFloatTheorem
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Decimal.Scratch

open LeanExe.Pipeline
open Library.Numerics.Decimal.Shared.StrconvGrammar Library.Numerics.Decimal.Shared.StrconvRound

/-- The export `parse64With`, called on the flag `general` of the general grammar, a scratch of at
least `SIZE` words that the caller moves, and an array that holds the bytes `s` one to a word,
raises the allocator's `top` by nothing and returns a scratch of the same size and `(true, round64 n)` when `s` is a
number `n` of the grammar, or `(false, 0)` when `s` is no number of the grammar, whatever the
scratch held. -/
theorem parse64With_master :
    Verified.Master compiled.module compiled.tables "parse64With" (fun _ => 0)
      (fun x => SIZE.toNat ≤ x.2.1.val.size)
      (fun (x : Bool × Moved (Array UInt64) × Array UInt64) (y : (Bool × UInt64) × Array UInt64) =>
        y.2.size = x.2.1.val.size ∧
        ∀ s : List UInt8, (s.map UInt8.toUInt64).toArray = x.2.2 →
          (∀ n, Derives x.1 s n → y.1 = (true, round64 n)) ∧
          ((∀ n, ¬ Derives x.1 s n) → y.1 = (false, 0))) :=
  .of_trapFree (.ofA compiled.parse64With.trapFree) nofun parse64With_export
    (fun ⟨_, ⟨_⟩, _⟩ _ _ _ h => by rwa [compiled.parse64With.bound_eq])
    (fun ⟨_, ⟨_⟩, _⟩ _ _ _ _ h => by rwa [compiled.parse64With.bound_eq] at h)
    fun _ _ _ ⟨general, ⟨xs⟩, ws⟩ ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ hD => by
      obtain ⟨e1, e2⟩ := ScratchParse.parse64With_eq general xs ws hD
      refine ⟨e2, fun s hs => ?_⟩
      obtain rfl : (s.map UInt8.toUInt64).toArray = ws := hs
      have hlen : s.length < 2 ^ 32 := by
        have := hb.values.size_lt_memory32
        rw [List.size_toArray, List.length_map] at this
        omega
      rw [e1]
      exact ⟨fun n hn => ParseFloat.ParseFloatTheorem.parse64_accept general s n hlen hn,
        ParseFloat.ParseFloatTheorem.parse64_reject general s hlen⟩

#print axioms parse64With_master

/-- The export `print64EcmaWith`, called on a scratch of at least `SIZE` words that the caller
moves and a binary64 word `w`, raises the allocator's `top` by nothing and returns a scratch of
the same size and the length of `s`, where the scratch's words from `RX` on, as many as that
length, hold the bytes `s`, one to a word, of a
number `n` of the general grammar with `round64 n = canon64 w`, whatever the scratch held; for
finite `w`, `s` is also a number of RFC 8259's grammar, and for finite nonzero `w` it is the
layout of ECMA-262's Number::toString of a `Shortest64` decimal `t · 10 ^ k` with no trailing
zero.  These are the properties of `print64Ecma_master`. -/
theorem print64EcmaWith_master :
    Verified.Master compiled.module compiled.tables "print64EcmaWith" (fun _ => 0)
      (fun x => SIZE.toNat ≤ x.1.val.size)
      (fun (x : Moved (Array UInt64) × UInt64) (y : UInt64 × Array UInt64) =>
        y.2.size = x.1.val.size ∧
        ∃ s n, y.1.toNat = s.length ∧
          y.2.extract RX.toNat (RX.toNat + y.1.toNat) = (s.map UInt8.toUInt64).toArray ∧
          Derives true s n ∧ round64 n = canon64 x.2 ∧
          (Wasm.IEEE64.isFinite x.2 = true → Derives false s n) ∧
          (Wasm.IEEE64.isFinite x.2 = true → Wasm.IEEE64.scaledMagnitude x.2 ≠ 0 →
            ∃ neg t k, t % 10 ≠ 0 ∧ Shortest64 x.2 neg t k ∧ s = ecmaLayout neg t k)) :=
  .of_trapFree (.ofA compiled.print64EcmaWith.trapFree) nofun print64EcmaWith_export
    (fun ⟨⟨_⟩, _⟩ _ _ _ h => by rwa [compiled.print64EcmaWith.bound_eq])
    (fun ⟨⟨_⟩, _⟩ _ _ _ _ h => by rwa [compiled.print64EcmaWith.bound_eq] at h)
    fun _ _ _ x _ hD => by
      obtain ⟨e0, e1, e2⟩ := ScratchPrint.print64EcmaWith_eq x.1.val x.2 hD
      obtain ⟨s, n, h1, h2, h3, h4, -, h6⟩ := PrintFloat.PrintFloatTheorem.derives64 true x.2
      have hl : (PrintFloat.print64Ecma x.2).size = s.length := by
        rw [show PrintFloat.print64Ecma x.2 = PrintFloat.print64With true x.2 from rfl, h1]
        simp [words]
      exact ⟨e2, s, n, e0.trans hl, e1.trans h1, h2, h4, h3, h6⟩

#print axioms print64EcmaWith_master

end Library.Numerics.Decimal.Scratch
