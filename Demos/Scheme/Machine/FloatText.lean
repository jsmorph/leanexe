module

public import Demos.Scheme.Machine.Text
public import Library.Numerics.Decimal.ParseFloat.Program
public import Library.Numerics.Decimal.PrintFloat.Program
public import Library.Numerics.Decimal.Scratch.Program

@[expose] public section

/-! The external representation of binary64 values in the executable interpreter: the decimal
numerals of radix 10, which `Library.Numerics.Decimal.ParseFloat.parse64` reads, the names
`+inf.0`, `-inf.0`, `+nan.0`, and `-nan.0`, and the written form, which
`Library.Numerics.Decimal.PrintFloat.print64Ecma` gives.  The functions follow
`Demos.Scheme.Semantics.Binary64`'s `isDecimal`, `decimalValue`, `infNan`, and `write`.

The machine's steps call `decimalBitsWith` and `finiteTextWith`, which compute `decimalBits` and
`finiteText` in the machine's scratch with `Library.Numerics.Decimal.Scratch`, so that they
allocate nothing.  `decimalBitsWith` reads the normalized bytes of the numeral from the source
through `tokB` in place of the array that `decimalBits` builds: `spanB` through `parse64B` are
`Library.Numerics.Decimal.ParseFloat`'s scanner and `Scratch.parse64With` with that read and the
numeral's length in place of the array's, and
`Demos.Scheme.Machine.FloatScratch.decimalBitsWith_eq` and `finiteTextWith_eq` state that the
results are those of `decimalBits` and `finiteText`. -/

namespace Demos.Scheme.Machine.Flonum

open Demos.Scheme.Machine

/-- The status with which `Numeric.readNumeral` returns the bits of an inexact number, which the
reader stores in a fresh flonum.  No outcome has it, since every outcome's status is at least
256. -/
def R_FLONUM : UInt64 := 1

/-- Whether the bits are those of a NaN. -/
@[inline] def nanBits (b : UInt64) : Bool := b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000

/-- Whether a byte is an exponent marker `e s f d l` in either case. -/
@[inline] def isMarkerB (c : UInt64) : Bool :=
  let k := foldByte c
  k == 101 || k == 115 || k == 102 || k == 100 || k == 108

/-- One transition of the automaton of `Demos.Scheme.Semantics.Binary64.decimalStep`. -/
@[inline] def decimalStepB (s c : UInt64) : UInt64 :=
  let digit := isDigitB c
  let hash := c == 35
  let point := c == 46
  let marker := isMarkerB c
  if s == 0 then (if digit then 1 else if point then 5 else 10)
  else if s == 1 then
    (if digit then 1 else if hash then 2 else if point then 3 else if marker then 7 else 10)
  else if s == 2 then (if hash then 2 else if point then 4 else if marker then 7 else 10)
  else if s == 3 then (if digit then 3 else if hash then 4 else if marker then 7 else 10)
  else if s == 4 then (if hash then 4 else if marker then 7 else 10)
  else if s == 5 then (if digit then 6 else 10)
  else if s == 6 then (if digit then 6 else if hash then 4 else if marker then 7 else 10)
  else if s == 7 then (if c == 43 || c == 45 then 8 else if digit then 9 else 10)
  else if s == 8 || s == 9 then (if digit then 9 else 10)
  else 10

/-- Whether the source bytes from `q` to `e`, a sign and the rest, form a decimal numeral of
radix 10. -/
def isDecimalB (src : LeanExe.Bytes) (q e : UInt64) : Bool :=
  let c := src.get q
  let s := if c == 43 || c == 45 then q + 1 else q
  let f := (LeanExe.repeatWhile src.size (s, (0 : UInt64)) (fun st => st.1 < e)
    fun st => (st.1 + 1, decimalStepB st.2 (src.get st.1))).2
  f == 1 || f == 2 || f == 3 || f == 4 || f == 6 || f == 9

/-- The byte of `parse64`'s grammar for a byte of a decimal numeral: `0` for `#` and `e` for an
exponent marker. -/
@[inline] def normalizeB (c : UInt64) : UInt64 := if c == 35 then 48 else if isMarkerB c then 101 else c

/-- The bits of the decimal numeral from `q` to `e`: `parse64` of its normalized bytes. -/
def decimalBits (src : LeanExe.Bytes) (q e : UInt64) : UInt64 :=
  let s := LeanExe.build (e - q) fun i => normalizeB (src.get (q + i))
  (Library.Numerics.Decimal.ParseFloat.parse64 true s).2

/-! ### The numeral read in place -/

section
open Library.Numerics.Arithmetic.Uscale (wordBits pow10Word)
open Library.Numerics.Decimal.ParseFloat (isDigitW isHexW hexValW lowerW digitPos roundUnits)
open Library.Numerics.Decimal.Scratch (RA mulSmallTo bitLenAt fastPathAt decRoundAt)

/-- Byte `j` of the normalized numeral from `q` to `e`, 0 past its end: `limb` of the array that
`decimalBits` builds. -/
def tokB (src : LeanExe.Bytes) (q e j : UInt64) : UInt64 :=
  if j < e - q then normalizeB (src.get (q + j)) else 0

/-- `ParseFloat.span` of the normalized numeral. -/
def spanB (src : LeanExe.Bytes) (q e : UInt64) (hex : Bool) (i : UInt64) : UInt64 :=
  LeanExe.repeatWhile (e - q) i
    (fun j => j < e - q && (if hex then isHexW (tokB src q e j) else isDigitW (tokB src q e j)))
    (fun j => j + 1)

/-- `ParseFloat.matchLower` of the normalized numeral. -/
def matchLowerB (src : LeanExe.Bytes) (q e i len w : UInt64) : Bool :=
  (e - q) - i == len &&
    LeanExe.loop len true fun k ok => ok && lowerW (tokB src q e (i + k)) == ((w >>> (8 * k)) &&& 0xFF)

/-- `ParseFloat.expDigits` of the normalized numeral. -/
def expDigitsB (src : LeanExe.Bytes) (q e j k : UInt64) : UInt64 :=
  LeanExe.loop (k - j) 0 fun t acc => min (10 * acc + (tokB src q e (j + t) - 0x30)) 100000000000

/-- `ParseFloat.expPart` of the normalized numeral. -/
def expPartB (src : LeanExe.Bytes) (q e i : UInt64) : Bool × Bool × UInt64 :=
  let c := tokB src q e i
  let j := if c == 0x2D || c == 0x2B then i + 1 else i
  let k := spanB src q e false j
  (j < k && k == e - q, c == 0x2D, expDigitsB src q e j k)

/-- `ParseFloat.leadingZeros` of the normalized numeral. -/
def leadingZerosB (src : LeanExe.Bytes) (q e i0 ni total : UInt64) : UInt64 :=
  LeanExe.repeatWhile total 0 (fun z => z < total && tokB src q e (digitPos i0 ni z) == 0x30)
    (fun z => z + 1)

/-- `ParseFloat.anyNonzero` of the normalized numeral. -/
def anyNonzeroB (src : LeanExe.Bytes) (q e i0 ni a b : UInt64) : Bool :=
  LeanExe.loop (b - a) false fun t x => x || tokB src q e (digitPos i0 ni (a + t)) != 0x30

/-- `ParseFloat.chunkVal` of the normalized numeral. -/
def chunkValB (src : LeanExe.Bytes) (q e i0 ni k len : UInt64) : UInt64 :=
  LeanExe.loop len 0 fun t acc => 10 * acc + (tokB src q e (digitPos i0 ni (k + t)) - 0x30)

/-- `Scratch.digitsValAt` of the normalized numeral. -/
def digitsValAtB (src : LeanExe.Bytes) (q e i0 ni z kept : UInt64) (x : Array UInt64) :
    Array UInt64 :=
  LeanExe.loop ((kept + 8) / 9) x fun c x =>
    mulSmallTo x RA c RA (pow10Word (min 9 (kept - 9 * c)))
      (chunkValB src q e i0 ni (z + 9 * c) (min 9 (kept - 9 * c)))

/-- `ParseFloat.hexVal` of the normalized numeral. -/
def hexValB (src : LeanExe.Bytes) (q e i0 ni k len : UInt64) : UInt64 :=
  LeanExe.loop len 0 fun t acc => 16 * acc + hexValW (tokB src q e (digitPos i0 ni (k + t)))

/-- `Scratch.decParseAt` of the normalized numeral. -/
def decParseAtB (general : Bool) (K : UInt64) (src : LeanExe.Bytes) (q e i0 : UInt64)
    (x : Array UInt64) : (Bool × UInt64 × UInt64 × Bool) × Array UInt64 :=
  let i1 := spanB src q e false i0
  let pt := tokB src q e i1 == 0x2E
  let i2 := if pt then spanB src q e false (i1 + 1) else i1
  let ni := i1 - i0
  let nf := if pt then i2 - i1 - 1 else 0
  let ex := expPartB src q e (i2 + 1)
  let z := leadingZerosB src q e i0 ni (ni + nf)
  let kept := min (ni + nf - z) K
  (((if general then ni + nf != 0
      else (ni == 1 || (1 < ni && tokB src q e i0 != 0x30)) && (!pt || nf != 0)) &&
    (i2 == e - q || ((tokB src q e i2 ||| 0x20) == 0x65 && ex.1)),
   kept,
   (if i2 != e - q && ex.2.1 then 0x4000000000000000 - ex.2.2
    else if i2 == e - q then 0x4000000000000000 else 0x4000000000000000 + ex.2.2) -
     nf + (ni + nf - z - kept),
   anyNonzeroB src q e i0 ni (z + kept) (ni + nf)),
   digitsValAtB src q e i0 ni z kept x)

/-- `ParseFloat.hexParse` of the normalized numeral. -/
def hexParseB (nu : UInt64) (src : LeanExe.Bytes) (q e i : UInt64) :
    Bool × UInt64 × Bool × UInt64 :=
  let i1 := spanB src q e true i
  let pt := tokB src q e i1 == 0x2E
  let i2 := if pt then spanB src q e true (i1 + 1) else i1
  let ni := i1 - i
  let nf := if pt then i2 - i1 - 1 else 0
  let ex := expPartB src q e (i2 + 1)
  let z := leadingZerosB src q e i ni (ni + nf)
  let kept := min (ni + nf - z) 15
  (ni + nf != 0 && (tokB src q e i2 ||| 0x20) == 0x70 && ex.1,
   hexValB src q e i ni z kept,
   anyNonzeroB src q e i ni (z + kept) (ni + nf),
   (if ex.2.1 then 0x4000000000000000 - ex.2.2 else 0x4000000000000000 + ex.2.2) - 4 * nf +
     4 * (ni + nf - z - kept) + nu)

/-- `Scratch.parse64With` of the normalized numeral. -/
def parse64B (general : Bool) (x : Array UInt64) (src : LeanExe.Bytes) (q e : UInt64) :
    (Bool × UInt64) × Array UInt64 :=
  let neg := tokB src q e 0 == 0x2D
  let i0 := if neg || (general && tokB src q e 0 == 0x2B) then 1 else 0
  let sign := if neg then 0x8000000000000000 else 0
  if general && (matchLowerB src q e i0 3 0x666E69 || matchLowerB src q e i0 8 0x7974696E69666E69)
  then ((true, sign ||| 0x7FF0000000000000), x)
  else if general && matchLowerB src q e i0 3 0x6E616E then ((true, 0x7FF8000000000000), x)
  else if general && tokB src q e i0 == 0x30 && (tokB src q e (i0 + 1) ||| 0x20) == 0x78 then
    let h := hexParseB 1074 src q e (i0 + 2)
    if h.1 then ((true, sign ||| roundUnits 53 2047 h.2.1 h.2.2.1 h.2.2.2), x)
    else ((false, 0), x)
  else
    let d := decParseAtB general 768 src q e i0 x
    if !d.1.1 then ((false, 0), d.2)
    else if !d.1.2.2.2 && bitLenAt d.2 RA ((d.1.2.1 + 8) / 9) ≤ 53 &&
        0x3FFFFFFFFFFFFFEA ≤ d.1.2.2.1 && d.1.2.2.1 ≤ 0x4000000000000016 then
      ((true, sign ||| fastPathAt d.2 ((d.1.2.1 + 8) / 9) d.1.2.2.1), d.2)
    else
      let r := decRoundAt 53 2047 1074 309 325 d.2 d.1.2.1 d.1.2.2.1 d.1.2.2.2
      ((true, sign ||| r.1), r.2)

/-- `decimalBits src q e` and the scratch. -/
def decimalBitsWith (x : Array UInt64) (src : LeanExe.Bytes) (q e : UInt64) :
    UInt64 × Array UInt64 :=
  let r := parse64B true x src q e
  (r.1.2, r.2)

end

/-- The exact integer of the decimal numeral from `q` to `e`, as
`Demos.Scheme.Semantics.Binary64.exactDecimal` gives it: the status 0 and its fixnum, or the
status of the restriction for a value that is no integer or lies outside the range.  The scan keeps
the significand's digits up to its last nonzero digit, at most 19 of them, the zeros after that
digit, the digits after the point, and the exponent, saturated at `2^40`. -/
def exactDecimalB (src : LeanExe.Bytes) (q e : UInt64) : UInt64 × UInt64 :=
  let c := src.get q
  let neg := c == 45
  let s := if c == 43 || c == 45 then q + 1 else q
  -- (position, point seen, digits kept, their count, zeros pending, digits after the point,
  -- too many digits)
  let st := LeanExe.repeatWhile src.size
    (s, false, (0 : UInt64), (0 : UInt64), (0 : UInt64), (0 : UInt64), false)
    (fun st => st.1 < e && !isMarkerB (src.get st.1))
    fun st =>
      let b := src.get st.1
      let pt := st.2.1
      let acc := st.2.2.1
      let len := st.2.2.2.1
      let pend := st.2.2.2.2.1
      let frac := st.2.2.2.2.2.1
      let over := st.2.2.2.2.2.2
      if b == 46 then (st.1 + 1, true, acc, len, pend, frac, over)
      else
        let v := if b == 35 then 0 else b - 48
        let frac := if pt then frac + 1 else frac
        if v == 0 then
          if len == 0 then (st.1 + 1, pt, acc, len, pend, frac, over)
          else (st.1 + 1, pt, acc, len, pend + 1, frac, over)
        else if over || len + pend + 1 > 19 then (st.1 + 1, pt, acc, len, 0, frac, true)
        else
          let scaled := LeanExe.loop pend acc fun _ a => a * 10
          (st.1 + 1, pt, scaled * 10 + v, len + pend + 1, 0, frac, over)
  let acc := st.2.2.1
  let len := st.2.2.2.1
  let pend := st.2.2.2.2.1
  let frac := st.2.2.2.2.2.1
  let over := st.2.2.2.2.2.2
  let m := st.1
  let es := if m + 1 < e && (src.get (m + 1) == 43 || src.get (m + 1) == 45) then m + 2 else m + 1
  let eneg := m + 1 < e && src.get (m + 1) == 45
  let ev := (LeanExe.repeatWhile src.size (es, (0 : UInt64)) (fun st => st.1 < e)
    fun st => (st.1 + 1, if st.2 > 1099511627776 then st.2 else st.2 * 10 + (src.get st.1 - 48))).2
  let expo : Int64 := if m < e then (if eneg then 0 - ev.toInt64 else ev.toInt64) else 0
  let qe : Int64 := expo - frac.toInt64 + pend.toInt64
  if len == 0 && !over then (0, mkFix 0)
  else if qe < 0 then (S_RESTRICTION + M_NOTINT, 0)
  else if over || len + qe.toUInt64 > 19 then (S_RESTRICTION + M_RANGE, 0)
  else
    let n := LeanExe.loop qe.toUInt64 acc fun _ a => a * 10
    if n > (if neg then 1152921504606846976 else 1152921504606846975) then
      (S_RESTRICTION + M_RANGE, 0)
    else (0, mkFix (if neg then 0 - n.toInt64 else n.toInt64))

/-- Whether the source bytes from `q` to `e` spell `+inf.0`, `-inf.0`, `+nan.0`, or `-nan.0` in
any case, and the bits of the value they name. -/
def infNan (src : LeanExe.Bytes) (q e : UInt64) : Bool × UInt64 :=
  let w := sourceWord src q e 0
  if e != q + 6 then (false, 0)
  else if w == 52975845140779 then (true, 0x7FF0000000000000)
  else if w == 52975845140781 then (true, 0xFFF0000000000000)
  else if w == 52975978507819 || w == 52975978507821 then (true, 0x7FF8000000000000)
  else (false, 0)

/-- Whether the text has a point or an exponent marker. -/
def hasPointOrExp (t : Array UInt64) : Bool :=
  LeanExe.repeatWhile t.size.toUInt64 (0 : UInt64)
    (fun i => i < t.size.toUInt64 && t[i.toNat]! != 46 && t[i.toNat]! != 101) (fun i => i + 1)
    < t.size.toUInt64

/-- The written form of the finite value with the bits `b`, as
`Demos.Scheme.Semantics.Binary64.write` gives it: the text of `print64Ecma` and, when it has
neither a point nor an exponent, `.0`. -/
def finiteText (b : UInt64) : Array UInt64 :=
  let t := Library.Numerics.Decimal.PrintFloat.print64Ecma b
  if hasPointOrExp t then t else (t.push 46).push 48

/-- Whether the `n` words of the scratch from `Scratch.RX` on have a point or an exponent
marker. -/
def hasPointOrExpAt (x : Array UInt64) (n : UInt64) : Bool :=
  LeanExe.repeatWhile n (0 : UInt64)
    (fun i => i < n && x[(Library.Numerics.Decimal.Scratch.RX + i).toNat]! != 46 &&
      x[(Library.Numerics.Decimal.Scratch.RX + i).toNat]! != 101) (fun i => i + 1) < n

/-- The length of `finiteText b` and the scratch, which holds the text from `Scratch.RX` on. -/
def finiteTextWith (x : Array UInt64) (b : UInt64) : UInt64 × Array UInt64 :=
  let r := Library.Numerics.Decimal.Scratch.print64EcmaWith x b
  if hasPointOrExpAt r.2 r.1 then r
  else (r.1 + 2, (r.2.set! (Library.Numerics.Decimal.Scratch.RX + r.1).toNat 46).set!
    (Library.Numerics.Decimal.Scratch.RX + r.1 + 1).toNat 48)

end Demos.Scheme.Machine.Flonum

namespace Demos.Scheme.Machine

open Demos.Scheme.Semantics (bytes)

/-- The words that `Flonum.infNan` compares with the folded source bytes. -/
theorem infnan_words :
    packWord (bytes "+inf.0") 0 = 52975845140779 ∧ packWord (bytes "-inf.0") 0 = 52975845140781 ∧
      packWord (bytes "+nan.0") 0 = 52975978507819 ∧
      packWord (bytes "-nan.0") 0 = 52975978507821 := by decide +kernel

end Demos.Scheme.Machine
