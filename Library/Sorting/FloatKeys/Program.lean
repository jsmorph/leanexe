module

public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build
public import Library.Sorting.RadixSort.Program
public import Library.Sorting.Find.Program

@[expose] public section

/-! Sorting binary64 values by a word key.  An array holds the bits of binary64 encodings as words,
so that NaN payloads, the quiet bit, and the signs of zeros pass through unchanged.  `key` maps an
encoding to a word whose unsigned order is IEEE 754-2019's `totalOrder`: an encoding with the sign
bit 0 gains the sign bit, and an encoding with the sign bit 1 is complemented, so the negative
encodings come first, in the reverse order of their magnitudes, and the positive encodings follow
in the order of theirs.  `unkey` inverts it. -/

namespace Library.Sorting.FloatKeys

/-- The key of an encoding: `x + 2^63` when the sign bit is 0, which sets the sign bit, and
`2^64 - 1 - x`, the complement, when it is 1. -/
def key (x : UInt64) : UInt64 :=
  if x < 0x8000000000000000 then x + 0x8000000000000000 else 0xFFFFFFFFFFFFFFFF - x

/-- The encoding of a key: the complement of a key below `2^63`, and the key less `2^63`
otherwise. -/
def unkey (k : UInt64) : UInt64 :=
  if k < 0x8000000000000000 then 0xFFFFFFFFFFFFFFFF - k else k - 0x8000000000000000

/-- The key of a `Float`, from its bits. -/
def keyOfFloat (x : Float) : UInt64 := key x.toBits

/-! ### Sorting, selection, and binary search through the key -/

/-- The keys of the encodings of an array, in the array's own block. -/
def keyAll (xs : Array UInt64) : Array UInt64 :=
  LeanExe.loop xs.size.toUInt64 xs fun i a => a.set! i.toNat (key a[i.toNat]!)

/-- The encodings of an array of keys, in the array's own block. -/
def unkeyAll (xs : Array UInt64) : Array UInt64 :=
  LeanExe.loop xs.size.toUInt64 xs fun i a => a.set! i.toNat (unkey a[i.toNat]!)

/-- The encodings in nondecreasing `totalOrder`: the keys, sorted by the library's radix sort, and
mapped back to encodings. -/
def sortF64 (xs : Array UInt64) : Array UInt64 :=
  unkeyAll (Library.Sorting.RadixSort.radixSort (keyAll xs))

/-- The encoding of rank `k` in `totalOrder`, by the library's FIND on the keys, and 0 when `k` is
not a position of the array. -/
def selectF64 (xs : Array UInt64) (k : UInt64) : UInt64 :=
  if k < xs.size.toUInt64 then unkey (Library.Sorting.Find.select (keyAll xs) k) else 0

/-- The library's binary search, `Library.Arrays.BinarySearch.search`, with the element at the
midpoint read through `key`: on `[lo, hi)` of an array in nondecreasing `totalOrder`, the least
index whose element's key is at least `kv`, or `hi` when there is none.  The program writes the
midpoint out in each place, as the library's search does, because the compiler's termination proof
of the loop matches the branch conditions syntactically. -/
def searchF64 (xs : Array UInt64) (kv lo hi : UInt64) : UInt64 :=
  if lo < hi then
    if key xs[(lo + (hi - lo) / 2).toNat]! < kv then searchF64 xs kv (lo + (hi - lo) / 2 + 1) hi
    else searchF64 xs kv lo (lo + (hi - lo) / 2)
  else lo
termination_by (hi - lo).toNat
decreasing_by
  all_goals
    have hlt : lo < hi := by assumption
    have := UInt64.toNat_lt lo
    have := UInt64.toNat_lt hi
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_div,
      UInt64.reduceToNat] at hlt ⊢
    omega

/-- Binary search for `v` in an array in nondecreasing `totalOrder`: the least index whose element
is not before `v`, or the array's length when there is none. -/
def lowerBoundF64 (xs : Array UInt64) (v : UInt64) : UInt64 :=
  searchF64 xs (key v) 0 xs.size.toUInt64

end Library.Sorting.FloatKeys
