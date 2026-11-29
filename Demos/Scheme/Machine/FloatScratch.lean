module

public import Demos.Scheme.Machine.Numeric
public import Library.Numerics.Decimal.Scratch.ScratchPrint

@[expose] public section

/-! The machine's numerals and binary64 texts in its scratch against the definitions without it.
`Flonum.decimalBitsWith` reads the normalized numeral from the source, and each of its scanner's
functions is the library's function on `tok src q e`, the array that `Flonum.decimalBits` builds,
by `limb_tok` and `tok_size`, so `parse64B_eq` reduces it to `Scratch.parse64With`, which
`ScratchParse.parse64With_eq` equates with `parse64`.  `Flonum.finiteTextWith` writes the text of
`print64Ecma` at `Scratch.RX` and `.0` after it when it has neither a point nor an exponent, which
fits since the text has at most 42 bytes. -/

namespace Demos.Scheme.Machine.FloatScratch

open Demos.Scheme.Machine Library.Numerics.Arithmetic.Uscale LeanExe.Dialect
open Library.Numerics.Decimal Library.Numerics.Decimal.ParseFloat
open Library.Numerics.Decimal.Scratch Library.Numerics.Decimal.Scratch.ScratchArith
open Library.Numerics.Decimal.PrintFloat (byte1)

/-- The normalized numeral from `q` to `e`, as `Flonum.decimalBits` builds it. -/
def tok (src : LeanExe.Bytes) (q e : UInt64) : Array UInt64 :=
  LeanExe.build (e - q) fun i => Flonum.normalizeB (src.get (q + i))

theorem tok_size (src : LeanExe.Bytes) (q e : UInt64) : (tok src q e).size.toUInt64 = e - q := by
  apply UInt64.toNat_inj.mp
  rw [size_toUInt64 _ (by rw [tok, build_size]; exact (e - q).toNat_lt), tok, build_size]

theorem limb_tok (src : LeanExe.Bytes) (q e j : UInt64) :
    limb (tok src q e) j = Flonum.tokB src q e j := by
  unfold limb Flonum.tokB
  rw [tok_size]
  split
  · rename_i h
    rw [tok, build_get (UInt64.lt_iff_toNat_lt.mp h), UInt64.ofNat_toNat]
  · rfl

theorem spanB_eq (src : LeanExe.Bytes) (q e : UInt64) (hex : Bool) (i : UInt64) :
    Flonum.spanB src q e hex i = span (tok src q e) hex i := by
  simp only [Flonum.spanB, span, tok_size, limb_tok]

theorem expPartB_eq (src : LeanExe.Bytes) (q e i : UInt64) :
    Flonum.expPartB src q e i = expPart (tok src q e) i := by
  simp only [Flonum.expPartB, expPart, Flonum.expDigitsB, expDigits, spanB_eq, tok_size, limb_tok]

theorem decParseAtB_eq (general : Bool) (K : UInt64) (src : LeanExe.Bytes) (q e i0 : UInt64)
    (x : Array UInt64) :
    Flonum.decParseAtB general K src q e i0 x = decParseAt general K (tok src q e) i0 x := by
  simp only [Flonum.decParseAtB, decParseAt, spanB_eq, expPartB_eq, tok_size, limb_tok,
    Flonum.leadingZerosB, leadingZeros, Flonum.anyNonzeroB, anyNonzero, Flonum.digitsValAtB,
    digitsValAt, Flonum.chunkValB, chunkVal]

theorem hexParseB_eq (nu : UInt64) (src : LeanExe.Bytes) (q e i : UInt64) :
    Flonum.hexParseB nu src q e i = hexParse nu (tok src q e) i := by
  simp only [Flonum.hexParseB, hexParse, spanB_eq, expPartB_eq, tok_size, limb_tok,
    Flonum.leadingZerosB, leadingZeros, Flonum.anyNonzeroB, anyNonzero, Flonum.hexValB, hexVal]

theorem parse64B_eq (general : Bool) (x : Array UInt64) (src : LeanExe.Bytes) (q e : UInt64) :
    Flonum.parse64B general x src q e = parse64With general x (tok src q e) := by
  simp only [Flonum.parse64B, parse64With, limb_tok, Flonum.matchLowerB, matchLower, tok_size,
    hexParseB_eq, decParseAtB_eq]

/-- `Flonum.decimalBitsWith` returns `Flonum.decimalBits`'s word and a scratch of the same size,
whatever the scratch of at least `SIZE` words held. -/
theorem decimalBitsWith_eq (x : Array UInt64) (src : LeanExe.Bytes) (q e : UInt64)
    (hx : SIZE.toNat ≤ x.size) :
    (Flonum.decimalBitsWith x src q e).1 = Flonum.decimalBits src q e ∧
      (Flonum.decimalBitsWith x src q e).2.size = x.size := by
  obtain ⟨h1, h2⟩ := ScratchParse.parse64With_eq true x (tok src q e) hx
  unfold Flonum.decimalBitsWith Flonum.decimalBits
  rw [parse64B_eq]
  dsimp only
  exact ⟨by rw [h1]; rfl, h2⟩

theorem hasPointOrExpAt_eq (x t : Array UInt64) (n : UInt64) (h : Holds x 1160 t)
    (hn : n.toNat = t.size) (hs : t.size ≤ 42) :
    Flonum.hasPointOrExpAt x n = Flonum.hasPointOrExp t := by
  have ht : t.size.toUInt64 = n := size_word hn
  have hr : ∀ i : UInt64, i < n → x[(RX + i).toNat]! = t[i.toNat]! := fun i hi => by
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    rw [toNat_add _ _ (by rw [RX_toNat]; omega), RX_toNat]
    exact h.2 _ (by omega)
  have hgo : ∀ k (i : UInt64), LeanExe.repeatWhile.go
      (fun i => i < n && x[(RX + i).toNat]! != 46 && x[(RX + i).toNat]! != 101) (fun i => i + 1)
        k i = LeanExe.repeatWhile.go
      (fun i => i < n && t[i.toNat]! != 46 && t[i.toNat]! != 101) (fun i => i + 1) k i := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [LeanExe.repeatWhile.go, LeanExe.repeatWhile.go]
      by_cases hi : i < n
      · rw [hr i hi, ih]
      · simp [hi]
  unfold Flonum.hasPointOrExpAt Flonum.hasPointOrExp LeanExe.repeatWhile
  rw [ht, hgo]

/-- `Flonum.finiteTextWith` returns the length of `Flonum.finiteText`'s text and a scratch of the
same size that holds the text from `Scratch.RX` on, whatever the scratch of at least `SIZE` words
held. -/
theorem finiteTextWith_eq (x : Array UInt64) (b : UInt64) (hx : SIZE.toNat ≤ x.size) :
    (Flonum.finiteTextWith x b).1.toNat = (Flonum.finiteText b).size ∧
      (Flonum.finiteTextWith x b).2.extract RX.toNat
          (RX.toNat + (Flonum.finiteTextWith x b).1.toNat) = Flonum.finiteText b ∧
      (Flonum.finiteTextWith x b).2.size = x.size := by
  obtain ⟨p1, p2, p3⟩ := ScratchPrint.print64EcmaWith_holds x b hx
  have hle := ScratchPrint.print64Ecma_size_le b
  rw [SIZE_toNat] at hx
  unfold Flonum.finiteTextWith Flonum.finiteText
  generalize print64EcmaWith x b = r at p1 p2 p3 ⊢
  generalize PrintFloat.print64Ecma b = t at p1 p2 hle ⊢
  obtain ⟨n, y⟩ := r
  dsimp only at p1 p2 p3 ⊢
  rw [hasPointOrExpAt_eq y t n p2 p1 hle]
  split
  · rw [RX_toNat, p1]; exact ⟨rfl, ScratchPrint.extract_of_holds p2, p3⟩
  · have h1 : (RX + n).toNat = 1160 + t.size := by
      rw [toNat_add _ _ (by rw [RX_toNat, p1]; omega), RX_toNat, p1]
    have h2 : (RX + n + 1).toNat = 1160 + t.size + 1 := by
      rw [toNat_add _ _ (by rw [h1]; simp; omega), h1]; rfl
    have hn2 : (n + 2).toNat = t.size + 2 := by
      rw [toNat_add _ _ (by rw [p1]; simp; omega), p1]; rfl
    have w1 := ScratchPrint.writes_byte y (1160 + t.size) 46 (by omega)
    have w2 := ScratchPrint.writes_byte (y.set! (1160 + t.size) 46) (1160 + t.size + 1) 48
      (by simp; omega)
    have w := ScratchPrint.writes_trans w1 (ScratchPrint.writes_at w2 (by
      rw [ScratchPrint.byte1_size]))
    have hp : Holds ((y.set! (1160 + t.size) 46).set! (1160 + t.size + 1) 48) 1160
        ((t.push 46).push 48) := by
      have ht := holds_frame p2 w.2 (by omega)
      have := ScratchPrint.holds_append ht w.1
      have hb : ∀ v : UInt64, byte1 v = #[v] := fun v => by
        apply Array.ext
        · simp [byte1, build_size]
        · intro i h1 h2
          simp at h2
          subst h2
          simp [byte1, LeanExe.build]
      have e : t ++ (byte1 46 ++ byte1 48) = (t.push 46).push 48 := by
        rw [hb, hb]
        first
          | (apply Array.toList_inj.mp; simp)
          | (apply Array.ext'; simp)
      rwa [e] at this
    rw [h1, h2, RX_toNat, hn2]
    refine ⟨by simp, ?_, by simp [p3]⟩
    have := ScratchPrint.extract_of_holds hp
    simp only [Array.size_push] at this
    rwa [show 1160 + (t.size + 2) = 1160 + (t.size + 1 + 1) by omega]

theorem range_test {α : Type} (neg : Bool) (a : UInt64) (A B : α) :
    (if (neg && decide (a > Numeric.LIMIT) || !neg && decide (a ≥ Numeric.LIMIT)) = true then A
      else B) = if (if neg = true then a > Numeric.LIMIT else a ≥ Numeric.LIMIT) then A else B := by
  cases neg <;> simp

/-- `Numeric.readNumeralWith` returns `Numeric.readNumeral`'s status and word and a scratch of the
same size, whatever the scratch of at least `SIZE` words held. -/
theorem readNumeralWith_eq (x : Array UInt64) (src : LeanExe.Bytes) (p e : UInt64)
    (hx : SIZE.toNat ≤ x.size) :
    (Numeric.readNumeralWith x src p e).1 = Numeric.readNumeral src p e ∧
      (Numeric.readNumeralWith x src p e).2.size = x.size := by
  have hd : ∀ q e, (Flonum.decimalBitsWith x src q e).1 = Flonum.decimalBits src q e :=
    fun q e => (decimalBitsWith_eq x src q e hx).1
  have hs : ∀ q e, (Flonum.decimalBitsWith x src q e).2.size = x.size :=
    fun q e => (decimalBitsWith_eq x src q e hx).2
  unfold Numeric.readNumeralWith Numeric.readNumeral
  dsimp only
  generalize LeanExe.repeatWhile 4 (p, (0 : UInt64), (0 : UInt64), false) _ _ = pre
  simp only [range_test, apply_ite Prod.fst, apply_ite Prod.snd, apply_ite Array.size, hd, hs,
    ite_self, and_self]

#print axioms decimalBitsWith_eq
#print axioms finiteTextWith_eq
#print axioms readNumeralWith_eq

end Demos.Scheme.Machine.FloatScratch
