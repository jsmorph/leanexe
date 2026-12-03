module

public import LeanExe.Dialect.Loop
public import Library.Numerics.Arithmetic.Fma.Program

@[expose] public section

/-! Error-free transformations and compensated sums of binary64 values, in the verified
compiler's dialect.  `twoSum` is Knuth's six-operation sum (TAOCP §4.2.2, Theorem B, after
Møller), `fastTwoSum` Dekker's three-operation sum, `split` Veltkamp's splitting with the constant
`2^27 + 1`, `twoProduct` Dekker's product on that splitting, and `twoProductFma` the product's error
by the library's software fused multiply-add.  `kahanSum` is Kahan's compensated summation,
`sum2` the cascaded summation Sum2 of Ogita, Rump, and Oishi (their Algorithm 4.4), and `dot2`
their dot product Dot2 (their Algorithm 5.3).  Every operation rounds to nearest, ties to even. -/

namespace Library.Numerics.ErrorFree

/-- Knuth's TwoSum: the rounded sum `s` of `a` and `b` and its error `(a - a') + (b - b')`, where
`a' = s - b` and `b' = s - a'`, in six operations and for operands of either order. -/
def twoSum (a b : Float) : Float × Float :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  let da := a - a'
  let db := b - b'
  (s, da + db)

/-- Dekker's Fast2Sum: the rounded sum `s` of `a` and `b` and its error `b - (s - a)`, in three
operations, for an `a` that is an integer multiple of the spacing of the binade of `b`, which
holds when the exponent of `a` is at least that of `b`. -/
def fastTwoSum (a b : Float) : Float × Float :=
  let s := a + b
  let z := s - a
  (s, b - z)

/-- Veltkamp's splitting: `x` as a high part and a low part of 26 significant bits each, from
`γ = (2^27 + 1) x`, `δ = x - γ`, `hi = γ + δ`, and `lo = x - hi`. -/
def split (x : Float) : Float × Float :=
  let g := 134217729.0 * x
  let d := x - g
  let hi := g + d
  (hi, x - hi)

/-- Dekker's product: the rounded product `p` of `a` and `b` and its error, from the products of
the parts of their splittings, `((((ah bh - p) + ah bl) + al bh) + al bl)`, as the Handbook of
Floating-Point Arithmetic, §4.4.2, orders them. -/
def twoProduct (a b : Float) : Float × Float :=
  let p := a * b
  let (ah, al) := split a
  let (bh, bl) := split b
  let t1 := ah * bh - p
  let t2 := t1 + ah * bl
  let t3 := t2 + al * bh
  (p, t3 + al * bl)

/-- The rounded product `p` of `a` and `b` and its error `fma (a, b, -p)`, by the library's
software fused multiply-add. -/
def twoProductFma (a b : Float) : Float × Float :=
  let p := a * b
  (p, Library.Numerics.Arithmetic.Fma.fma a b (-p))

/-- One step of Kahan's summation: from the sum `s` and the correction `c`, `y = x - c`,
`t = s + y`, the new correction `(t - s) - y`, and the new sum `t`. -/
def kahanStep (st : Float × Float) (x : Float) : Float × Float :=
  let (s, c) := st
  let y := x - c
  let t := s + y
  (t, (t - s) - y)

/-- Kahan's compensated summation of the elements from the left, from the sum 0 and the
correction 0. -/
def kahanSum (xs : Array Float) : Float :=
  (xs.foldl kahanStep (0.0, 0.0)).1

/-- One step of Sum2: the TwoSum of the running sum and the next element, with its error added to
the running sum of errors. -/
def sum2Step (st : Float × Float) (x : Float) : Float × Float :=
  let (p, s) := st
  let (p', q) := twoSum p x
  (p', s + q)

/-- Sum2 of Ogita, Rump, and Oishi: the running sum by TwoSum, the sum of its errors by
recursive summation, and their rounded sum.  The fold starts from the sum 0, so that its first
TwoSum returns the first element with error 0. -/
def sum2 (xs : Array Float) : Float :=
  let (p, s) := xs.foldl sum2Step (0.0, 0.0)
  p + s

/-- One step of Dot2 at index `i`: the TwoProduct of the elements, the TwoSum of the running sum
and the product, and the sum of both errors added to the running sum of errors. -/
def dot2Step (xs ys : Array Float) (i : UInt64) (st : Float × Float) : Float × Float :=
  let (p, s) := st
  let (h, r) := twoProduct xs[i.toNat]! ys[i.toNat]!
  let (p', q) := twoSum p h
  (p', s + (q + r))

/-- Dot2 of Ogita, Rump, and Oishi: the dot product of `xs` and `ys` over the indices of `xs`, a
missing element of `ys` reading as 0.  The loop starts from the sum 0, so that its first TwoSum
returns the first product with error 0. -/
def dot2 (xs ys : Array Float) : Float :=
  let (p, s) := LeanExe.loop xs.size.toUInt64 (0.0, 0.0) (dot2Step xs ys)
  p + s

end Library.Numerics.ErrorFree
