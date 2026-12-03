module

public import Mathlib.Tactic
public import Mathlib.Order.WithBot

@[expose] public section

/-! The specification of the sorting of binary64 values: IEEE 754-2019's `totalOrder` predicate,
§5.10, on the bits of binary64 encodings, and the results of sorting, selection, binary search, a
stable argsort, a gather, and the merging of sorted runs in that order.  The definitions name no
function of the program.

A binary64 encoding is a word of 64 bits: the sign bit `S`, the biased exponent `E` of 11 bits, and
the trailing significand `T` of 52 bits, from the most significant bit, with the format's
parameters `p = 53`, `emax = 1023`, `emin = 1 - emax = -1022`, and `bias = 1023` (§3.4 and the
binary interchange format parameters of §3.6).  §3.4 infers the value from the fields:

> a) If E = 2^w − 1 and T ≠ 0, then r is qNaN or sNaN and v is NaN regardless of S and then d1
> shall exclusively distinguish between qNaN and sNaN (see 6.2.1).
> b) If E = 2^w − 1 and T = 0, then r and v = (−1)^S × (+∞).
> c) If 1 ≤ E ≤ 2^w − 2, then r is (S, (E − bias), (1 + 2^(1−p) × T)); the value of the
> corresponding floating-point number is v = (−1)^S × 2^(E−bias) × (1 + 2^(1−p) × T); thus normal
> numbers have an implicit leading significand bit of 1.
> d) If E = 0 and T ≠ 0, then r is (S, emin, (0 + 2^(1−p) × T)); the value of the corresponding
> floating-point number is v = (−1)^S × 2^emin × (0 + 2^(1−p) × T); thus subnormal numbers have an
> implicit leading significand bit of 0.
> e) If E = 0 and T = 0, then r is (S, emin, 0) and v = (−1)^S × (+0) (signed zero, see 6.3).

§3.4 a) requires only that `d1`, the first bit of the trailing significand, distinguish a quiet NaN
from a signaling NaN, and §6.2.1 states the preferred encoding:

> A quiet NaN bit string should be encoded with the first bit (d1) of the trailing significand
> field T being 1.  A signaling NaN bit string should be encoded with the first bit of the trailing
> significand field being 0.

The specification follows this encoding, which WebAssembly's canonical NaN and the x86-64 and
AArch64 processors use, and an implementation with the opposite polarity orders signaling and quiet
NaNs the other way.  The payload is the other 51 bits of the trailing significand, its `p - 2`
least significant bits (§6.2.1).
Every binary64 value is a dyadic rational, so `finiteValue` computes the value of cases c), d), and
e) in `ℚ`, and `value` adds the infinities of case b) as the bottom and top of
`WithBot (WithTop ℚ)`, which order the values as the extended reals do.

The quotations of §3.4, §5.10, and §6.2.1 in this module were written from the standard's text
without a copy of the document, and [the review](review.md) records their comparison with an
independent recollection of the text. -/

namespace Library.Sorting.FloatKeys

/-! ### The fields and the value of an encoding, §3.4 -/

/-- The sign bit `S`, 0 or 1. -/
def signBit (x : UInt64) : Nat := x.toNat / 2 ^ 63

/-- The biased exponent `E`, the 11 bits after the sign bit. -/
def biasedExponent (x : UInt64) : Nat := x.toNat / 2 ^ 52 % 2 ^ 11

/-- The trailing significand `T`, the low 52 bits. -/
def trailingSignificand (x : UInt64) : Nat := x.toNat % 2 ^ 52

/-- The quiet bit `d1`, the first bit of the trailing significand, 1 in a quiet NaN and 0 in a
signaling NaN by the preferred encoding of §6.2.1. -/
def quietBit (x : UInt64) : Nat := trailingSignificand x / 2 ^ 51

/-- The payload, the trailing significand without the quiet bit, as an integer (§6.2.1). -/
def payload (x : UInt64) : Nat := trailingSignificand x % 2 ^ 51

/-- §3.4 a): the encoding is a NaN. -/
def IsNaN (x : UInt64) : Prop := biasedExponent x = 2047 ∧ trailingSignificand x ≠ 0

/-- §3.4 e): the encoding is a zero, `+0` or `-0`. -/
def IsZero (x : UInt64) : Prop := biasedExponent x = 0 ∧ trailingSignificand x = 0

instance (x : UInt64) : Decidable (IsNaN x) := by unfold IsNaN; infer_instance
instance (x : UInt64) : Decidable (IsZero x) := by unfold IsZero; infer_instance

/-- The value `v` of an encoding with `E < 2047`: §3.4 c) when `1 ≤ E`, and §3.4 d) and e) when
`E = 0`. -/
def finiteValue (x : UInt64) : ℚ :=
  if biasedExponent x = 0 then
    (-1) ^ signBit x * 2 ^ (-1022 : ℤ) * (0 + 2 ^ (1 - 53 : ℤ) * (trailingSignificand x : ℚ))
  else
    (-1) ^ signBit x * 2 ^ ((biasedExponent x : ℤ) - 1023) *
      (1 + 2 ^ (1 - 53 : ℤ) * (trailingSignificand x : ℚ))

/-- The value of an encoding that is not a NaN: `-∞` or `+∞` when `E = 2047`, §3.4 b), and
`finiteValue` otherwise.  On a NaN, which has no value, it gives an infinity that no statement of
this module reads. -/
def value (x : UInt64) : WithBot (WithTop ℚ) :=
  if biasedExponent x = 2047 then (if signBit x = 1 then ⊥ else ⊤)
  else ((finiteValue x : WithTop ℚ) : WithBot (WithTop ℚ))

/-- The exponent of the representation `r` of §3.4: `E - bias` when `1 ≤ E`, and `emin` when
`E = 0`.  An infinity has no exponent in `r`, and the definition gives it `E - bias`, which only
§5.10 c) 3) reads, for two infinities of the same sign. -/
def exponentOf (x : UInt64) : ℤ :=
  if biasedExponent x = 0 then -1022 else (biasedExponent x : ℤ) - 1023

/-! ### `totalOrder`, §5.10 -/

/-- IEEE 754-2019's `totalOrder(x, y)` on binary64 encodings, §5.10:

> totalOrder(x, y) imposes a total ordering on canonical members of the format of x and y:
> a) If x < y, totalOrder(x, y) is true.
> b) If x > y, totalOrder(x, y) is false.
> c) If x = y:
>    1) totalOrder(−0, +0) is true.
>    2) totalOrder(+0, −0) is false.
>    3) If x and y represent the same floating-point datum:
>       i) If x and y have negative sign, totalOrder(x, y) is true if and only if the exponent of
>          x ≥ the exponent of y.
>       ii) Otherwise, totalOrder(x, y) is true if and only if the exponent of x ≤ the exponent
>           of y.
> d) If x and y are unordered numerically because x or y is a NaN:
>    1) totalOrder(−NaN, y) is true where −NaN represents a NaN with negative sign bit and y is a
>       floating-point number.
>    2) totalOrder(x, +NaN) is true where +NaN represents a NaN with positive sign bit and x is a
>       floating-point number.
>    3) If x and y are both NaNs, then totalOrder reflects a total ordering based on:
>       i) negative sign orders below positive sign
>       ii) signaling orders below quiet for +NaN, reverse for −NaN
>       iii) lesser payload, when regarded as an integer, orders below greater payload for +NaN,
>            reverse for −NaN.
> Neither signaling NaNs nor quiet NaNs signal an exception. For canonical x and y,
> totalOrder(x, y) and totalOrder(y, x) are both true if x and y are bitwise identical.

The quotation leaves out the clause's preamble, which requires the predicate for each supported
arithmetic format, and its note on encodings that are not canonical, which binary64 does not have:
every binary64 encoding is canonical.  The branches follow the clauses in this order:

* Two NaNs, d) 3): signs that differ give the order of i), so the NaN with the sign bit 1 comes
  first.  Two NaNs with the sign bit 0 compare by ii) and then iii): the quiet bit, 0 for signaling
  and 1 for quiet, and then the payload, each in increasing order.  Two NaNs with the sign bit 1
  compare in the reverse order.  Two NaNs with the same sign, quiet bit, and payload are bitwise
  identical, and the order holds in both directions, as the clause's last sentence states.
* A NaN `x` and a number `y`, d) 1) and d) 2): `x` comes first exactly when its sign bit is 1.
  Clause d) 1) gives the order for the sign bit 1, and for the sign bit 0, d) 2) gives
  `totalOrder(y, x)`, so a total ordering, in which two operands that are not bitwise identical
  hold in one direction only, excludes `totalOrder(x, y)`.
* A number `x` and a NaN `y`: `x` comes first exactly when the sign bit of `y` is 0, by d) 2) and,
  for the sign bit 1, by d) 1) in the same way.
* Two numbers, a) and b), compare by `value`, the order of the extended reals.
* Two numbers of equal value, c): two zeros of different signs follow c) 1) and c) 2).  Otherwise
  the two encodings have the same sign, exponent, and significand, so they represent the same
  datum, and c) 3) compares the exponents of their representations, which are equal, so the order
  holds. -/
def totalOrder (x y : UInt64) : Prop :=
  if IsNaN x ∧ IsNaN y then
    if signBit x ≠ signBit y then signBit x = 1
    else if signBit x = 0 then
      quietBit x < quietBit y ∨ (quietBit x = quietBit y ∧ payload x ≤ payload y)
    else
      quietBit y < quietBit x ∨ (quietBit y = quietBit x ∧ payload y ≤ payload x)
  else if IsNaN x then signBit x = 1
  else if IsNaN y then signBit y = 0
  else if value x < value y then True
  else if value y < value x then False
  else if IsZero x ∧ IsZero y ∧ signBit x ≠ signBit y then signBit x = 1
  else if signBit x = 1 ∧ signBit y = 1 then exponentOf y ≤ exponentOf x
  else exponentOf x ≤ exponentOf y

instance : DecidableRel totalOrder := fun x y => by unfold totalOrder; infer_instance

/-- `x` comes strictly before `y` in `totalOrder`. -/
def Before (x y : UInt64) : Prop := totalOrder x y ∧ x ≠ y

instance : DecidableRel Before := fun x y => by unfold Before; infer_instance

/-! ### Sorting, selection, and binary search -/

/-- The array's elements in nondecreasing `totalOrder`, as Lean's `List.mergeSort` arranges them
with the comparison by `totalOrder`. -/
def sorted (xs : Array UInt64) : Array UInt64 :=
  (xs.toList.mergeSort fun a b => decide (totalOrder a b)).toArray

/-- The element of rank `k`: the element at position `k` of `sorted xs`, and 0, the encoding of
`+0`, when `k` is not a position of the array. -/
def selected (xs : Array UInt64) (k : UInt64) : UInt64 := (sorted xs)[k.toNat]!

/-- The array is in nondecreasing `totalOrder`. -/
def SortedTotal (xs : Array UInt64) : Prop :=
  ∀ i j, i ≤ j → j < xs.size → totalOrder xs[i]! xs[j]!

/-- The result of binary search for `v`: the number of elements strictly before `v` in
`totalOrder`, which on an array in nondecreasing `totalOrder` is the least index whose element is
not before `v`, or the array's length when there is none. -/
def position (xs : Array UInt64) (v : UInt64) : UInt64 :=
  UInt64.ofNat (xs.toList.countP fun y => decide (Before y v))

/-! ### The stable argsort and the gather -/

/-- The order of the argsort on the indices of `xs`: index `i` comes before index `j` when the
element at `i` is strictly before the element at `j` in `totalOrder`, or the two elements have the
same bits and `i ≤ j`. -/
def ArgLe (xs : Array UInt64) (i j : UInt64) : Prop :=
  Before xs[i.toNat]! xs[j.toNat]! ∨ (xs[i.toNat]! = xs[j.toNat]! ∧ i ≤ j)

instance (xs : Array UInt64) : DecidableRel (ArgLe xs) := fun i j => by unfold ArgLe; infer_instance

/-- The indices `0, …, n - 1` of `xs` as words. -/
def indices (xs : Array UInt64) : List UInt64 := (List.range xs.size).map UInt64.ofNat

/-- The stable argsort's permutation: `p` is a permutation of the indices, the elements taken in
its order are in nondecreasing `totalOrder`, and of two indices whose elements have the same bits,
the smaller comes first. -/
def IsArgsort (xs : Array UInt64) (p : List UInt64) : Prop :=
  p.Perm (indices xs) ∧
    p.Pairwise fun i j => totalOrder xs[i.toNat]! xs[j.toNat]! ∧ (xs[i.toNat]! = xs[j.toNat]! → i < j)

/-- The permutation that `IsArgsort` describes, which is unique: the indices in the order of
`ArgLe`, as `List.mergeSort` arranges them. -/
def argsorted (xs : Array UInt64) : Array UInt64 :=
  ((indices xs).mergeSort fun i j => decide (ArgLe xs i j)).toArray

/-- The gather of `ys` by `p`: the element of `ys` at each index of `p`, in the order of `p`, and 0
for an index that is not a position of `ys`. -/
def gathered (p ys : Array UInt64) : Array UInt64 := p.map fun i => ys[i.toNat]!

/-! ### Merging sorted runs -/

/-- Run `r` of `xs` by the boundaries `bounds`: the elements at the positions from `bounds[r]` up to
`bounds[r + 1]`. -/
def run (xs bounds : Array UInt64) (r : Nat) : List UInt64 :=
  (xs.toList.drop bounds[r]!.toNat).take (bounds[r + 1]!.toNat - bounds[r]!.toNat)

/-- The concatenation of the runs `0, …, bounds.size - 2`. -/
def runs (xs bounds : Array UInt64) : List UInt64 :=
  (List.range (bounds.size - 1)).flatMap (run xs bounds)

/-- The boundaries describe runs that cover `xs`: there is at least one boundary, the first is 0,
the last is the size of `xs`, and they do not decrease.  `bounds.size - 1` runs, some of which may
be empty, then cover the array in order. -/
def ValidRuns (xs bounds : Array UInt64) : Prop :=
  0 < bounds.size ∧ bounds[0]! = 0 ∧ bounds[bounds.size - 1]!.toNat = xs.size ∧
    ∀ r, r + 1 < bounds.size → bounds[r]! ≤ bounds[r + 1]!

/-- Each run is in nondecreasing unsigned order. -/
def RunsSorted (xs bounds : Array UInt64) : Prop :=
  ∀ r, r + 1 < bounds.size → (run xs bounds r).Pairwise (· ≤ ·)

/-- Each run is in nondecreasing `totalOrder`. -/
def RunsSortedTotal (xs bounds : Array UInt64) : Prop :=
  ∀ r, r + 1 < bounds.size → (run xs bounds r).Pairwise totalOrder

/-- The merge of word runs: the sorted permutation of the concatenation of the runs, in
nondecreasing unsigned order, as `List.mergeSort` arranges it. -/
def merged (xs bounds : Array UInt64) : Array UInt64 :=
  ((runs xs bounds).mergeSort fun a b => a ≤ b).toArray

/-- The merge of binary64 runs: the sorted permutation of the concatenation of the runs in
nondecreasing `totalOrder`, as `List.mergeSort` arranges it. -/
def mergedTotal (xs bounds : Array UInt64) : Array UInt64 :=
  ((runs xs bounds).mergeSort fun a b => decide (totalOrder a b)).toArray

end Library.Sorting.FloatKeys
