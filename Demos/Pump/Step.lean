module

public import Demos.Pump.Exact
public import Demos.Pump.Lines

@[expose] public section

/-!
The pump's step functions for a processor without floating point, for a program with requests
that reads the lines of the patch's command one byte at a time over a UART.  The counts of the
eight patterns live in two words, `c0` for patterns 0 to 3 and `c1` for 4 to 7, 16 bits each.
`readByte` of `Lines.lean` reads a line's bytes into the reader's state, and at the line's LF
`lineDone` gives the new counts, whether the program stops, and the output line.  For a line of
the grammar with fewer lines than the bound, it counts the line's pattern and computes the
posterior's four places from the new counts with `countDigits`: `A` and `B` with the bignum
library, `A = 2^a2 · 3^a3 · 5^a5` and `B = 2^b2 · 3^b3 · 5^b5`, since every entry of the table
factors over 2, 3, and 5, and the digits with `limbDigits` of `Exact.lean`.  For an invalid line,
or a line past the bound, the output line is an error line with the line's number, and the
program then reads no more input, as the patch's command stops with status 2.

An output line is one word: its position in bits 0 to 7, its value in bits 8 to 23, the digits of
a result or the number of the line of an error, and its kind in bits 24 and 25, 0 for a result, 1
for an invalid line, and 2 for a line past the bound.  `outByte` gives its bytes and `outLen` its
length.
-/

namespace Demos.Pump

open Library.Numerics.Bignum

/-- `b ^ e` on limbs, from the top bit of `e` down: the accumulator is squared at each bit below
the top one and multiplied by `b` at each set bit. -/
def natPow (b : Array UInt64) (e : UInt64) : Array UInt64 :=
  LeanExe.loop 64 #[1] fun k acc =>
    let i := 63 - k
    let bit := (e >>> i) &&& 1 == 1
    if e >>> i >>> 1 == 0 then (if bit then b else acc)
    else
      let sq := natMul acc acc
      if bit then natMul sq b else sq

/-- `2 ^ x · 3 ^ y · 5 ^ z` on limbs. -/
def smooth (x y z : UInt64) : Array UInt64 :=
  natMul (natMul (natPow #[2] x) (natPow #[3] y)) (natPow #[5] z)

/-- Count `i` of the 16-bit fields of `w`. -/
def field16 (w i : UInt64) : UInt64 := (w >>> (16 * i)) &&& 65535

/-- The number of lines that the counts in `c0` and `c1` count. -/
def total (c0 c1 : UInt64) : UInt64 :=
  field16 c0 0 + field16 c0 1 + field16 c0 2 + field16 c0 3 +
    field16 c1 0 + field16 c1 1 + field16 c1 2 + field16 c1 3

/-- The posterior's rounding to four places, in ten-thousandths, for the counts in `c0` and `c1`:
`limbDigits` of `A` and `B`, from the exponents of 2, 3, and 5 that the table's entries give. -/
def countDigits (c0 c1 : UInt64) : UInt64 :=
  let n0 := field16 c0 0
  let n1 := field16 c0 1
  let n2 := field16 c0 2
  let n3 := field16 c0 3
  let n4 := field16 c1 0
  let n5 := field16 c1 1
  let n6 := field16 c1 2
  let n7 := field16 c1 3
  let a := smooth (2 * n2 + 2 * n3 + 2 * n4 + 3 * n5 + 3 * n6 + 2 * n7) (n0 + 2 * n7)
    (n0 + n1 + n4)
  let b := smooth (2 * n0 + 3 * n2 + n3 + n4 + 2 * n5 + 2 * n6) (n0 + 2 * n1 + n7) (n0 + n4)
  smallValue (limbDigits a b)

/-- The word of the line reader's state at an LF: `8` plus the pattern for a line of the grammar,
and 0 otherwise, as `lineEnd` gives it. -/
def lineEndW (st : UInt64) : UInt64 :=
  if st % 8 == 5 || st % 8 == 6 then 8 + st / 8 % 8 else 0

/-- Byte `i` of the eight bytes of the word `w`, the lowest first. -/
def wordByte (w i : UInt64) : UInt64 := (w >>> (8 * i)) &&& 255

/-- Byte `i` of " must contain three comma-separated 0/1 flags" and LF, 46 bytes. -/
def invalidText (i : UInt64) : UInt64 :=
  if i < 8 then wordByte 0x6f63207473756d20 i
  else if i < 16 then wordByte 0x6874206e6961746e (i - 8)
  else if i < 24 then wordByte 0x6d6d6f6320656572 (i - 16)
  else if i < 32 then wordByte 0x6172617065732d61 (i - 24)
  else if i < 40 then wordByte 0x20312f3020646574 (i - 32)
  else wordByte 0xa7367616c66 (i - 40)

/-- Byte `i` of " is past the line bound" and LF, 24 bytes. -/
def boundText (i : UInt64) : UInt64 :=
  if i < 8 then wordByte 0x7473617020736920 i
  else if i < 16 then wordByte 0x6e696c2065687420 (i - 8)
  else wordByte 0xa646e756f622065 (i - 16)

/-- The number of decimal digits of `n`, for `n` below 100,000. -/
def digitCount5 (n : UInt64) : UInt64 :=
  if n < 10 then 1 else if n < 100 then 2 else if n < 1000 then 3 else if n < 10000 then 4 else 5

/-- `10 ^ k` for `k` below 5. -/
def pow10 (k : UInt64) : UInt64 :=
  if k == 0 then 1 else if k == 1 then 10 else if k == 2 then 100 else if k == 3 then 1000
  else 10000

/-- The length of the output line `out`. -/
def outLen (out : UInt64) : UInt64 :=
  let kind := out >>> 24 &&& 3
  let n := out >>> 8 &&& 65535
  if kind == 0 then 7 else if kind == 1 then 5 + digitCount5 n + 46 else 5 + digitCount5 n + 24

/-- Byte `i` of the output line `out`: the six bytes of `decimalWords` and LF for a result, and
"line ", the line's number, and the text of its kind for an error. -/
def outByte (out i : UInt64) : UInt64 :=
  let kind := out >>> 24 &&& 3
  let n := out >>> 8 &&& 65535
  if kind == 0 then
    if i == 0 then 48 + n / 10000 else if i == 1 then 46 else if i == 2 then 48 + n / 1000 % 10
    else if i == 3 then 48 + n / 100 % 10 else if i == 4 then 48 + n / 10 % 10
    else if i == 5 then 48 + n % 10 else 10
  else
    let d := digitCount5 n
    if i < 5 then wordByte 0x20656e696c i
    else if i < 5 + d then 48 + n / pow10 (d - 1 - (i - 5)) % 10
    else if kind == 1 then invalidText (i - 5 - d) else boundText (i - 5 - d)

/-- The counts after a line of the pattern `p`, below 8. -/
def observeW (c0 c1 p : UInt64) : UInt64 × UInt64 :=
  if p < 4 then (c0 + (1 <<< (16 * p)), c1) else (c0, c1 + (1 <<< (16 * (p - 4))))

/-- The counts in `c0` and `c1`, the stop flag, and the output line after the LF of a line whose
bytes left the reader in the state `rd`, for the bound `bound` on the number of lines. -/
def lineDone (bound c0 c1 rd : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let n := total c0 c1
  let w := lineEndW rd
  if w == 0 then (c0, c1, 1, ((1 : UInt64) <<< 24) ||| ((n + 1) <<< 8))
  else if n < bound then
    let c := observeW c0 c1 (w - 8)
    (c.1, c.2, 0, countDigits c.1 c.2 <<< 8)
  else (c0, c1, 1, ((2 : UInt64) <<< 24) ||| ((n + 1) <<< 8))

end Demos.Pump
