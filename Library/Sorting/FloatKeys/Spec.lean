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
binary interchange format parameters of §3.6).  The cases of §3.4 determine what the fields encode,
as the definitions below state them:

* a) `E = 2047` and `T ≠ 0`: a NaN, whatever `S` is, quiet or signaling by the first bit `d1` of
  `T` alone;
* b) `E = 2047` and `T = 0`: the infinity of sign `S`;
* c) `1 ≤ E ≤ 2046`: the normal number `(-1)^S · 2^(E - 1023) · (1 + T · 2^-52)`, whose
  representation has the exponent `E - 1023`;
* d) `E = 0` and `T ≠ 0`: the subnormal number `(-1)^S · 2^-1022 · (T · 2^-52)`, whose
  representation has the exponent `-1022`;
* e) `E = 0` and `T = 0`: the zero of sign `S`, whose representation has the exponent `-1022`.

§3.4 a) asks only that `d1` tell a quiet NaN from a signaling one, and §6.2.1 recommends, without
requiring it, `d1 = 1` in a quiet NaN and `d1 = 0` in a signaling NaN.  The specification follows
that recommendation, which WebAssembly's canonical NaN and the x86-64 and AArch64 processors
follow.  On encodings of the opposite polarity, which §3.4 a) permits, `quietBit` reads a signaling
NaN as quiet, and `totalOrder` puts signaling and quiet NaNs in the reverse of the order that
§5.10 d) 5) requires.  The payload is the other 51 bits of `T`, its `p - 2` least significant bits
(§6.2.1).  Every binary64 value is a dyadic rational, so `finiteValue` computes the value of cases
c), d), and e) in `ℚ`, and `value` adds the infinities of case b) as the bottom and top of
`WithBot (WithTop ℚ)`, which order the values as the extended reals do.

These statements of §3.4 and §6.2.1, and the statement of §5.10 in the docstring of `totalOrder`,
give the clauses in the development's own words, and [the review](review.md) records their
comparison with the standard's text. -/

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

/-- IEEE 754-2019's `totalOrder(x, y)` on binary64 encodings, §5.10, stated in the development's
own words.  The clause defines a total ordering of the members of a format, every one of which is
canonical in binary64, by these rules:

* a) and b): of two numbers, encodings that are not NaNs, the predicate holds when the value of `x`
  is below the value of `y` and fails when it is above.
* c): of two numbers of equal value, c) 1) and c) 2) put `-0` before `+0` and not after it, and
  c) 3) orders two encodings of the same datum by the exponents of their representations: when
  both have the sign bit 1, the predicate holds exactly when the exponent of `x` is at least that
  of `y`, and otherwise exactly when it is at most that of `y`.
* d) 1) to d) 4): a NaN with the sign bit 1 comes before every number, d) 1) and d) 2), and every
  number comes before a NaN with the sign bit 0, d) 3) and d) 4).
* d) 5): two NaNs are ordered first by sign, the sign bit 1 first, and then by the quiet bit,
  signaling before quiet when the sign bit is 0 and quiet before signaling when it is 1.  The
  clause leaves the order of two NaNs of the same sign and kind to the implementation, and the
  definition orders them by the payload read as an integer, in increasing order when the sign
  bit is 0 and in decreasing order when it is 1.
* Two bitwise identical operands satisfy the predicate in both directions.

The clause's requirement that each supported format provide the predicate, its statement that NaN
operands signal no exception, its recommendation for unsigned NaNs, which binary64 does not have,
and its remark on encodings that are not canonical have no counterpart in the definition.  The
branches follow the rules in this order:

* Two NaNs, d) 5): signs that differ put the NaN with the sign bit 1 first.  Two NaNs with the sign
  bit 0 compare by the quiet bit and then by the payload, each in increasing order, and two NaNs
  with the sign bit 1 compare in the reverse order.  Two NaNs with the same sign, quiet bit, and
  payload are bitwise identical, and the predicate holds in both directions.
* A NaN `x` and a number `y`: `x` comes first exactly when its sign bit is 1, by d) 1) for the
  sign bit 1 and by d) 4) for the sign bit 0.
* A number `x` and a NaN `y`: `x` comes first exactly when the sign bit of `y` is 0, by d) 3) for
  the sign bit 0 and by d) 2) for the sign bit 1.
* Two numbers, a) and b), compare by `value`, the order of the extended reals.
* Two numbers of equal value, c): two zeros of different signs follow c) 1) and c) 2).  Otherwise
  the two encodings have the same sign, exponent, and significand, so they encode the same datum,
  and c) 3) compares the exponents of their representations, which are equal, so the predicate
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
