module

public import Library.Numerics.ErrorFree.Program
public import TestSupport.Host

@[expose] public section

/-!
The cases of the module `errorfree`, one line per call of an export in the form of
`tests/verified/cases.py`, with the result that the program's own functions give in native Lean.
The pair results use the host kind `list:f64,f64`, and every call allocates nothing beyond the
host's arrays, which stay allocated.  The operands of `twoSum`, `fastTwoSum`, `twoProduct`, and
`twoProductFma` are every pair of `special`, which holds both zeros, both infinities, the NaN, the
least and greatest subnormals, the least normal value, the largest finite value and its neighbor,
powers of two, the operands of ties at 1 and at `2 ^ 53`, a value next to the splitting bound, and
the operand `-3 · 2 ^ 970` whose sum with the largest finite value makes TwoSum's second step
overflow, followed by pairs of arbitrary bit patterns and of arbitrary finite values.  `split`
takes the special values, arbitrary finite values, and the values around the splitting bound
`2 ^ 997 - 2 ^ 970`, at which `(2 ^ 27 + 1) x` reaches the overflow threshold.  The sums take the
empty array, single elements, sums that cancel exactly, sums of a large term and many small terms
whose rounding a compensated sum recovers, five terms whose sum by Kahan's method errs by
`2.2499999999999984 u Σ |x_i|`, sums with infinities and NaNs, and arbitrary arrays, and
`dot2` takes those arrays against arrays of the same, a shorter, and a longer length; an element of
`ys` past its end reads as 0, and native Lean reports the read.
-/

namespace TestSupport.ErrorFree.Cases

open Library.Numerics.ErrorFree
open TestSupport.Host

def f (w : UInt64) : Float := Float.ofBits w

/-- Special operands. -/
def special : List Float :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 3.0, inf, -inf, nan,
    f 1, f 0x800FFFFFFFFFFFFF, f 0x0010000000000000,
    f 0x7FEFFFFFFFFFFFFF, f 0xFFEFFFFFFFFFFFFE, f 0x7FE0000000000000,
    f 0x3CA0000000000000, f 0x3CB8000000000000, f 0x4340000000000000,
    f 0x7E3FFFFFFBFFFFFF, f 0xFCC8000000000000]

/-- Finite values of every exponent: arbitrary significands with exponent fields spread over the
whole range. -/
def finite (i : Nat) : Float :=
  let w := rw i
  let e := UInt64.ofNat ((i * 2654435761) % 2047)
  f ((w &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (e <<< (52 : UInt64)))

/-- Values around the splitting bound `2 ^ 997 - 2 ^ 970`. -/
def splitBound : List Float :=
  [f 0x7E3FFFFFFBFFFFFE, f 0x7E3FFFFFFBFFFFFF, f 0x7E3FFFFFFC000000, f 0x7E3FFFFFFC000001,
    f 0xFE3FFFFFFBFFFFFF, f 0xFE3FFFFFFC000000]

def floatArrays : List (List Float) :=
  [[], [1.0], [-0.0], [f 1], [1.0, -1.0], [-0.0, -0.0],
    [1.0, f 0x3CA0000000000000, f 0x3CA0000000000000],
    [f 0x3CA0000000000000, f 0x3CA0000000000000, 1.0],
    [1.0e16, 1.0, -1.0e16], [1.0e100, 1.0, -1.0e100, 1.0],
    [f 0x3C8FFFFFFFFFFFFF, f 0xBFE0000000000006, f 0xBC90000000000001, f 0xBFF0000000000003,
      f 0xBFDFFFFFFFFFFFFF],
    [0.1, 0.2, 0.3, -0.6], [3.0, inf, 1.0], [inf, -inf], [nan, 1.0],
    [f 0x7FEFFFFFFFFFFFFF, f 0xFCC8000000000000],
    [f 0x7FEFFFFFFFFFFFFF, f 0x7FEFFFFFFFFFFFFF],
    (List.range 100).map fun i => if i == 0 then 1.0 else f 0x3C90000000000000,
    (List.range 64).map fun i => f 1 * (UInt64.ofNat i).toFloat,
    (List.range 40).map fun i => small i,
    (List.range 30).map fun i => finite (i + 500),
    (List.range 25).map fun i => (small i) * (f 0x4330000000000000) + small (i + 7),
    (List.range 20).map fun i => if i % 2 == 0 then (UInt64.ofNat i).toFloat * 1.0e20 + 0.25
      else -((UInt64.ofNat (i - 1)).toFloat * 1.0e20)]

def pair (r : Float × Float) : String := s!"{r.1.toBits} {r.2.toBits}"

def operandPairs : List (Float × Float) :=
  (special.flatMap fun a => special.map fun b => (a, b)) ++
    ((List.range 40).map fun i => (rf i, rf (i + 1000))) ++
    ((List.range 80).map fun i => (finite i, finite (i + 3000)))

def cases : IO Unit := do
  for (a, b) in operandPairs do
    line "errorfree" "twoSum" "list:f64,f64" [fl a, fl b] s!"{pair (twoSum a b)}|0|0"
    line "errorfree" "fastTwoSum" "list:f64,f64" [fl a, fl b] s!"{pair (fastTwoSum a b)}|0|0"
    line "errorfree" "twoProduct" "list:f64,f64" [fl a, fl b] s!"{pair (twoProduct a b)}|0|0"
    line "errorfree" "twoProductFma" "list:f64,f64" [fl a, fl b]
      s!"{pair (twoProductFma a b)}|0|0"
  for x in special ++ splitBound ++ (List.range 60).map finite do
    line "errorfree" "split" "list:f64,f64" [fl x] s!"{pair (split x)}|0|0"
  for xs in floatArrays do
    let v := xs.toArray
    line "errorfree" "kahanSum" "f64" [arrF xs] s!"{(kahanSum v).toBits}|1|1"
    line "errorfree" "sum2" "f64" [arrF xs] s!"{(sum2 v).toBits}|1|1"
    for ys in [xs, xs.reverse, xs.drop 1, xs ++ [2.0]] do
      line "errorfree" "dot2" "f64" [arrF xs, arrF ys] s!"{(dot2 v ys.toArray).toBits}|2|2"

end TestSupport.ErrorFree.Cases
