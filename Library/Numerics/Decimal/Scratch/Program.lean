module

public import Library.Numerics.Decimal.ParseFloat.Program
public import Library.Numerics.Decimal.PrintFloat.Program

@[expose] public section

/-! `parse64` and `print64Ecma` in a scratch array that the caller allocates once and passes as an
owned parameter, which each function returns: `parse64With general x s` returns
`parse64 general s` and the scratch, and `print64EcmaWith x w` returns the length of the text of
`print64Ecma w` and the scratch, which holds the text from position `RX` on.  The scratch must
hold at least `SIZE` words, whatever they are.

The functions follow the definitions of `ParseFloat`, `PrintFloat`, and `Uscale` step by step.  A
number is a region of the scratch, an offset and a count of limbs, in place of an array of limbs:
`limbAt` reads limb `j`, 0 past the count, `mulSmallTo` writes the limbs of `mulSmall` of one
region into another region or into the same one, `shlTo` those of `shl`, `subAt` subtracts in
place, and `leAt` and `bitLenAt` read.  The parser keeps its significand in region `RA` and the
divisor in `RB`, and the printer the two sides of each quotient there; `scaledQuotAt` shifts them
into `RN` and `RD` and divides with the shifted divisor of each step in `RT`.  Every region holds
the largest array that the corresponding definition builds on any input, so the functions
allocate nothing.  The search of `searchW` keeps the scratch in its state, since the condition of
`PrintFloat.shortest`'s search calls `found`. -/

namespace Library.Numerics.Decimal.Scratch
open Library.Numerics.Arithmetic.Uscale
open Library.Numerics.Decimal.ParseFloat
  (span matchLower expPart leadingZeros anyNonzero chunkVal hexParse roundUnits pow10Float)
open Library.Numerics.Decimal.PrintFloat (nearest clamp startExp numDigits digitAt)

/-! ## Regions -/

/-- The significand of the parser, and the dividend side of a quotient of the printer: at most
261 limbs. -/
def RA : UInt64 := 0
/-- The divisor side: at most 123 limbs. -/
def RB : UInt64 := 264
/-- The shifted dividend and then the remainder: at most 325 limbs. -/
def RN : UInt64 := 392
/-- The shifted divisor: at most 212 limbs. -/
def RD : UInt64 := 720
/-- The shifted divisor of a step of the division: at most 214 limbs. -/
def RT : UInt64 := 936
/-- The text of the printer: at most 42 bytes, one to a word. -/
def RX : UInt64 := 1160
/-- The number of words of a scratch. -/
def SIZE : UInt64 := 1208

/-! ## Limb arithmetic on regions -/

/-- Limb `j` of the number of `n` limbs at `o`, 0 past them. -/
def limbAt (x : Array UInt64) (o n j : UInt64) : UInt64 := if j < n then x[(o + j).toNat]! else 0

/-- The `n + 1` limbs of `mulSmall` of the `n` limbs at `so` by `m` with `c` added, written at
`dst`, which is `so` or lies apart from the source. -/
def mulSmallTo (x : Array UInt64) (so n dst m c : UInt64) : Array UInt64 :=
  let s := LeanExe.loop n (x, c) fun i (s : Array UInt64 × UInt64) =>
    let t := s.1[(so + i).toNat]! * m + s.2
    (s.1.set! (dst + i).toNat (t &&& 0xFFFFFFFF), t >>> 32)
  s.1.set! (dst + n).toNat s.2

/-- The `n + 1 + k / 32` limbs of `shl` of the `n` limbs at `so` by `k`, written at `dst`, apart
from the source. -/
def shlTo (x : Array UInt64) (so n dst k : UInt64) : Array UInt64 :=
  let x := mulSmallTo x so n (dst + (k >>> 5)) ((1 : UInt64) <<< (k &&& 31)) 0
  LeanExe.loop (k >>> 5) x fun i x => x.set! (dst + i).toNat 0

/-- `cmpStep` of limb `j` of two regions. -/
def cmpStepAt (x : Array UInt64) (oa na ob nb j s : UInt64) : UInt64 :=
  if s != 0 then s
  else if limbAt x oa na j < limbAt x ob nb j then 1
  else if limbAt x ob nb j < limbAt x oa na j then 2 else 0

/-- `le` of two regions. -/
def leAt (x : Array UInt64) (oa na ob nb : UInt64) : Bool :=
  let n := max na nb
  LeanExe.loop n (0 : UInt64) (fun i s => cmpStepAt x oa na ob nb (n - 1 - i) s) != 2

/-- `sub` of the region at `ob` from the region at `oa`, in place. -/
def subAt (x : Array UInt64) (oa na ob nb : UInt64) : Array UInt64 :=
  (LeanExe.loop na (x, (0 : UInt64)) fun i (s : Array UInt64 × UInt64) =>
    let d : UInt64 := s.1[(oa + i).toNat]! + 0x100000000 - limbAt s.1 ob nb i - s.2
    (s.1.set! (oa + i).toNat (d &&& 0xFFFFFFFF), (1 : UInt64) - (d >>> 32))).1

/-- `bitLen` of a region. -/
def bitLenAt (x : Array UInt64) (o n : UInt64) : UInt64 :=
  LeanExe.loop n (0 : UInt64) fun i s =>
    if x[(o + i).toNat]! != 0 then 32 * i + wordBits x[(o + i).toNat]! else s

/-- `divStep` with the divisor of `nd` limbs at `RD` and the remainder of `nr` limbs at `RN`; the
shifted divisor goes to `RT`. -/
def divStepAt (nd nr j : UInt64) (s : UInt64 × Array UInt64) : UInt64 × Array UInt64 :=
  let x := shlTo s.2 RD nd RT j
  let nt := nd + (1 : UInt64) + (j >>> 5)
  if leAt x RT nt RN nr then (s.1 + ((1 : UInt64) <<< j), subAt x RN nr RT nt) else (s.1, x)

/-- `divBits` of the region at `RN` by the region at `RD`, with the remainder left at `RN`. -/
def divBitsAt (nd nr bits : UInt64) (x : Array UInt64) : UInt64 × Array UInt64 :=
  LeanExe.loop bits ((0 : UInt64), x) fun i s => divStepAt nd nr (bits - 1 - i) s

/-- `scaledQuot` of the `na` limbs at `RA` by the `nb` limbs at `RB`. -/
def scaledQuotAt (x : Array UInt64) (na nb sn sd bits : UInt64) :
    (UInt64 × Bool) × Array UInt64 :=
  let x := shlTo x RA na RN sn
  let x := shlTo x RB nb RD sd
  let r := divBitsAt (nb + (1 : UInt64) + (sd >>> 5)) (na + (1 : UInt64) + (sn >>> 5)) bits x
  ((r.1, bitLenAt r.2 RN (na + (1 : UInt64) + (sn >>> 5)) != 0), r.2)

/-- `mulPow10` of the `n` limbs at `o`, in place: `n + k / 9 + 1` limbs. -/
def mulPow10At (x : Array UInt64) (o n k : UInt64) : Array UInt64 :=
  let x := LeanExe.loop (k / 9) x fun i x => mulSmallTo x o (n + i) o 1000000000 0
  mulSmallTo x o (n + k / 9) o (pow10Word (k % 9)) 0

/-! ## The parser -/

/-- `ParseFloat.digitsVal` at `RA`: `(kept + 8) / 9` limbs. -/
def digitsValAt (s : Array UInt64) (i0 ni z kept : UInt64) (x : Array UInt64) : Array UInt64 :=
  LeanExe.loop ((kept + 8) / 9) x fun c x =>
    mulSmallTo x RA c RA (pow10Word (min 9 (kept - 9 * c)))
      (chunkVal s i0 ni (z + 9 * c) (min 9 (kept - 9 * c)))

/-- `ParseFloat.decRound` of the significand of `kept` digits at `RA`. -/
def decRoundAt (p F nu emax emin : UInt64) (x : Array UInt64) (kept qb : UInt64)
    (sticky : Bool) : UInt64 × Array UInt64 :=
  if kept == 0 then (0, x)
  else if qb + kept ≥ 0x4000000000000001 + emax then (F <<< (p - 1), x)
  else if qb + kept + emin ≤ 0x4000000000000000 then (0, x)
  else
    let nD := (kept + 8) / 9
    let x := if sticky then mulSmallTo x RA nD RA 2 1 else x
    let n1 := if sticky then nD + 1 else nD
    let x := if qb ≥ 0x4000000000000000 then mulPow10At x RA n1 (qb - 0x4000000000000000)
      else x
    let na := if qb ≥ 0x4000000000000000 then n1 + (qb - 0x4000000000000000) / 9 + 1 else n1
    let x := x.set! RB.toNat (if sticky then 2 else 1)
    let x := if qb ≥ 0x4000000000000000 then x
      else mulPow10At x RB 1 (0x4000000000000000 - qb)
    let nb := if qb ≥ 0x4000000000000000 then 1 else 1 + (0x4000000000000000 - qb) / 9 + 1
    let bn := bitLenAt x RA na
    let bd := bitLenAt x RB nb
    let sn := if bn ≤ bd + p + 2 then bd + p + 2 - bn else 0
    let sd := if bn ≤ bd + p + 2 then 0 else bn - bd - p - 2
    let r := scaledQuotAt x na nb sn sd (p + 3)
    (roundUnits p F r.1.1 r.1.2 (0x4000000000000000 + nu + sd - sn), r.2)

/-- `ParseFloat.decParse` with the significand at `RA`: whether the decimal is well formed, the
number of digits kept, the biased exponent, and whether a dropped digit is nonzero. -/
def decParseAt (general : Bool) (K : UInt64) (s : Array UInt64) (i0 : UInt64)
    (x : Array UInt64) : (Bool × UInt64 × UInt64 × Bool) × Array UInt64 :=
  let i1 := span s false i0
  let pt := limb s i1 == 0x2E
  let i2 := if pt then span s false (i1 + 1) else i1
  let ni := i1 - i0
  let nf := if pt then i2 - i1 - 1 else 0
  let e := expPart s (i2 + 1)
  let z := leadingZeros s i0 ni (ni + nf)
  let kept := min (ni + nf - z) K
  (((if general then ni + nf != 0
      else (ni == 1 || (1 < ni && limb s i0 != 0x30)) && (!pt || nf != 0)) &&
    (i2 == s.size.toUInt64 || ((limb s i2 ||| 0x20) == 0x65 && e.1)),
   kept,
   (if i2 != s.size.toUInt64 && e.2.1 then 0x4000000000000000 - e.2.2
    else if i2 == s.size.toUInt64 then 0x4000000000000000 else 0x4000000000000000 + e.2.2) -
     nf + (ni + nf - z - kept),
   anyNonzero s i0 ni (z + kept) (ni + nf)),
   digitsValAt s i0 ni z kept x)

/-- `ParseFloat.fastPath` of the `n` limbs at `RA`. -/
def fastPathAt (x : Array UInt64) (n qb : UInt64) : UInt64 :=
  if qb ≥ 0x4000000000000000 then
    ((limbAt x RA n 0 ||| (limbAt x RA n 1 <<< 32)).toFloat *
      pow10Float (qb - 0x4000000000000000)).toBits
  else ((limbAt x RA n 0 ||| (limbAt x RA n 1 <<< 32)).toFloat /
      pow10Float (0x4000000000000000 - qb)).toBits

/-- `ParseFloat.parse64 general s` and the scratch. -/
def parse64With (general : Bool) (x s : Array UInt64) : (Bool × UInt64) × Array UInt64 :=
  let neg := limb s 0 == 0x2D
  let i0 := if neg || (general && limb s 0 == 0x2B) then 1 else 0
  let sign := if neg then 0x8000000000000000 else 0
  if general && (matchLower s i0 3 0x666E69 || matchLower s i0 8 0x7974696E69666E69) then
    ((true, sign ||| 0x7FF0000000000000), x)
  else if general && matchLower s i0 3 0x6E616E then ((true, 0x7FF8000000000000), x)
  else if general && limb s i0 == 0x30 && (limb s (i0 + 1) ||| 0x20) == 0x78 then
    let h := hexParse 1074 s (i0 + 2)
    if h.1 then ((true, sign ||| roundUnits 53 2047 h.2.1 h.2.2.1 h.2.2.2), x)
    else ((false, 0), x)
  else
    let d := decParseAt general 768 s i0 x
    if !d.1.1 then ((false, 0), d.2)
    else if !d.1.2.2.2 && bitLenAt d.2 RA ((d.1.2.1 + 8) / 9) ≤ 53 &&
        0x3FFFFFFFFFFFFFEA ≤ d.1.2.2.1 && d.1.2.2.1 ≤ 0x4000000000000016 then
      ((true, sign ||| fastPathAt d.2 ((d.1.2.1 + 8) / 9) d.1.2.2.1), d.2)
    else
      let r := decRoundAt 53 2047 1074 309 325 d.2 d.1.2.1 d.1.2.2.1 d.1.2.2.2
      ((true, sign ||| r.1), r.2)

/-! ## The printer -/

/-- `PrintFloat.quotAt` with the limbs of `N` and of the power of ten at `RA` and `RB`. -/
def quotAtW (x : Array UInt64) (N sn sd jb : UInt64) : (UInt64 × Bool) × Array UInt64 :=
  let x := (x.set! RA.toNat (N &&& 0xFFFFFFFF)).set! (RA + 1).toNat (N >>> 32)
  if jb ≥ 0x4000000000000000 then
    let x := mulPow10At (x.set! RB.toNat 1) RB 1 (jb - 0x4000000000000000)
    scaledQuotAt x 2 (1 + (jb - 0x4000000000000000) / 9 + 1) sn sd 63
  else
    let x := mulPow10At x RA 2 (0x4000000000000000 - jb)
    scaledQuotAt (x.set! RB.toNat 1) (2 + (0x4000000000000000 - jb) / 9 + 1) 1 sn sd 63

/-- `PrintFloat.range` and the scratch. -/
def rangeW (x : Array UInt64) (Nl Nh sn sd jb : UInt64) (closed : Bool) :
    (UInt64 × UInt64) × Array UInt64 :=
  let l := quotAtW x Nl sn sd jb
  let h := quotAtW l.2 Nh sn sd jb
  ((if closed && !l.1.2 then l.1.1 else l.1.1 + 1, if !closed && !h.1.2 then h.1.1 else h.1.1 + 1),
    h.2)

/-- `PrintFloat.found` and the scratch. -/
def foundW (x : Array UInt64) (Nl Nh sn sd jb : UInt64) (closed : Bool) : Bool × Array UInt64 :=
  let r := rangeW x Nl Nh sn sd jb closed
  (r.1.1 < r.1.2, r.2)

/-- The search of `PrintFloat.shortest` from `j0` down, and the scratch.  Its state holds the
count of exponents tried, whether a multiple was found, and the scratch, since the condition of
`shortest`'s search calls `found`. -/
def searchW (x : Array UInt64) (Nl Nh sn sd j0 : UInt64) (closed : Bool) :
    UInt64 × Array UInt64 :=
  let st := LeanExe.repeatWhile 2000 ((0 : UInt64), false, x) (fun st => !st.2.1) fun st =>
    let f := foundW st.2.2 Nl Nh sn sd (j0 - st.1) closed
    if f.1 then (st.1, true, f.2) else (st.1 + 1, false, f.2)
  (st.1, st.2.2)

/-- `PrintFloat.shortest` and the scratch. -/
def shortestW (x : Array UInt64) (Q E nu : UInt64) (low : Bool) :
    (UInt64 × UInt64) × Array UInt64 :=
  let Nv := 4 * Q
  let Nh := 4 * Q + 2
  let Nl := if low then 4 * Q - 1 else 4 * Q - 2
  let sn := E - 1
  let sd := nu + 2
  let closed := Q &&& 1 == 0
  let j0 := startExp Nh sn sd
  let st := searchW x Nl Nh sn sd j0 closed
  let J := j0 - st.1
  let r := rangeW st.2 Nl Nh sn sd J closed
  let v := quotAtW r.2 Nv (sn + 1) sd J
  let m := clamp (nearest v.1.1 v.1.2) r.1.1 r.1.2
  if m < 10 then
    let r' := rangeW v.2 Nl Nh sn sd (J - 1) closed
    let hi' := min r'.1.2 10
    if r'.1.1 < hi' then
      let v' := quotAtW r'.2 Nv (sn + 1) sd (J - 1)
      let m' := clamp (nearest v'.1.1 v'.1.2) r'.1.1 hi'
      if v'.1.1 < m' + 10 * m then ((m', J - 1), v'.2) else ((m, J), v'.2)
    else ((m, J), r'.2)
  else ((m, J), v.2)

/-- `cnt` digits of `t`, from digit `s` of its `nd` digits, written from `pos` on. -/
def putDigits (x : Array UInt64) (pos t nd s cnt : UInt64) : Array UInt64 :=
  LeanExe.loop cnt x fun i x => x.set! (pos + i).toNat (digitAt t nd (s + i))

/-- `n` zero digits written from `pos` on. -/
def putZeros (x : Array UInt64) (pos n : UInt64) : Array UInt64 :=
  LeanExe.loop n x fun i x => x.set! (pos + i).toNat 0x30

/-- The `len` bytes of `w`, least significant first, written from `pos` on. -/
def putFixed (x : Array UInt64) (pos w len : UInt64) : Array UInt64 :=
  LeanExe.loop len x fun i x => x.set! (pos + i).toNat ((w >>> (8 * i)) &&& 0xFF)

/-- `PrintFloat.ecmaLayoutW neg t kb` written from `RX` on, and its length. -/
def ecmaLayoutAt (x : Array UInt64) (neg : Bool) (t kb : UInt64) : UInt64 × Array UInt64 :=
  let nd := numDigits t
  let nb := kb + nd
  let xpos : Bool := nb ≥ 0x4000000000000001
  let xa := if xpos then nb - 0x4000000000000001 else 0x4000000000000001 - nb
  let nx := numDigits xa
  let x := if neg then x.set! RX.toNat 0x2D else x
  let p := if neg then RX + 1 else RX
  if nb ≥ 0x4000000000000000 + nd && nb ≤ 0x4000000000000015 then
    let x := putDigits x p t nd 0 nd
    (p + nd + (nb - 0x4000000000000000 - nd) - RX,
      putZeros x (p + nd) (nb - 0x4000000000000000 - nd))
  else if nb > 0x4000000000000000 && nb ≤ 0x4000000000000015 then
    let x := putDigits x p t nd 0 (nb - 0x4000000000000000)
    let x := x.set! (p + (nb - 0x4000000000000000)).toNat 0x2E
    (p + nd + 1 - RX, putDigits x (p + (nb - 0x4000000000000000) + 1) t nd
      (nb - 0x4000000000000000) (nd - (nb - 0x4000000000000000)))
  else if nb + 6 > 0x4000000000000000 && nb ≤ 0x4000000000000000 then
    let x := (x.set! p.toNat 0x30).set! (p + 1).toNat 0x2E
    let x := putZeros x (p + 2) (0x4000000000000000 - nb)
    (p + 2 + (0x4000000000000000 - nb) + nd - RX,
      putDigits x (p + 2 + (0x4000000000000000 - nb)) t nd 0 nd)
  else
    let x := putDigits x p t nd 0 1
    let q := if nd == 1 then p + 1 else p + 1 + nd
    let x := if nd == 1 then x else putDigits (x.set! (p + 1).toNat 0x2E) (p + 2) t nd 1 (nd - 1)
    let x := (x.set! q.toNat 0x65).set! (q + 1).toNat (if xpos then 0x2B else 0x2D)
    (q + 2 + nx - RX, putDigits x (q + 2) xa nx 0 nx)

/-- `PrintFloat.special neg inf nan true` written from `RX` on, and its length. -/
def specialAt (x : Array UInt64) (neg inf nan : Bool) : UInt64 × Array UInt64 :=
  if nan then (3, putFixed x RX 0x4E614E 3)
  else if inf then
    (if neg then (9, putFixed (x.set! RX.toNat 0x2D) (RX + 1) 0x7974696E69666E49 8)
     else (8, putFixed x RX 0x7974696E69666E49 8))
  else if neg then (2, putFixed x RX 0x302D 2) else (1, putFixed x RX 0x30 1)

/-- The length of the text of `PrintFloat.print64Ecma w`, and the scratch, which holds the text
from `RX` on. -/
def print64EcmaWith (x : Array UInt64) (w : UInt64) : UInt64 × Array UInt64 :=
  let neg := w >>> 63 == 1
  let ef := (w >>> 52) &&& 0x7FF
  let fr := w &&& 0xFFFFFFFFFFFFF
  if ef == 0x7FF then specialAt x neg true (fr != 0)
  else if ef == 0 && fr == 0 then specialAt x neg false false
  else
    let Q := if ef == 0 then fr else fr + 0x10000000000000
    let E := if ef == 0 then 1 else ef
    let s := shortestW x Q E 1074 (ef ≥ 2 && fr == 0)
    ecmaLayoutAt s.2 neg s.1.1 s.1.2

end Library.Numerics.Decimal.Scratch
