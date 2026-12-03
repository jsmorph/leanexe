module

public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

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

end Library.Sorting.FloatKeys
