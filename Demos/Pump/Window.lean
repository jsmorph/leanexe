module

public import Demos.Pump.Exact

@[expose] public section

/-!
The pump's posterior over a sliding window of the last 32 patterns, in fixed-width words, for a
step that allocates nothing.  The window lives in a ring of two words, four bits for each pattern,
the newest in the lowest bits: `pushRing` shifts a pattern in, and `nib` reads the pattern that
lies `j` places before the newest.  `windowPQ` multiplies the odds' numerator `P`, from 1, by the
leaking column's entry and the denominator `Q`, from 9, by the healthy column's entry of each
pattern of the window, so that `P / Q` is the odds of a leak with the patch's prior of 1 to 9.
`windowDigits` gives the posterior's four places with ties upward, `(20001 P + Q) / (2 (P + Q))`,
with a division `quot14` whose quotient lies below `2 ^ 14`.

The numbers are `W8`s, eight limbs of 32 bits in words, the lowest first, 256 bits.  `P` is at most
`36 ^ 32 < 2 ^ 166` and `Q` at most `9 · 60 ^ 32 < 2 ^ 193`, so `20001 P + Q` and `2 (P + Q)` lie
below `2 ^ 195`, and the products that `quot14` forms, below `2 ^ 209`.

`condOf` and `drawPattern` simulate the pump: healthy for 40 cycles and leaking for 40, repeating,
and each cycle's pattern drawn from the current column of the table by a number below 100 against
the column's cumulative counts.
-/

namespace Demos.Pump

/-- A number of 256 bits: eight limbs of 32 bits, each in a word, the lowest first. -/
structure W8 where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  a6 : UInt64
  a7 : UInt64
  deriving Inhabited, DecidableEq, Repr

/-- A limb of the product of a number by `c` and the carry out, from the limb `x` and the carry
`k` in. -/
def mulStep (x c k : UInt64) : UInt64 × UInt64 :=
  let t := x * c + k
  (t &&& 0xFFFFFFFF, t >>> 32)

/-- A limb of a sum and the carry out, from the limbs `x` and `y` and the carry `k` in. -/
def addStep (x y k : UInt64) : UInt64 × UInt64 :=
  let t := x + y + k
  (t &&& 0xFFFFFFFF, t >>> 32)

/-- The product of `x` by `c`, below `2 ^ 32`. -/
def mulSmall8 (x : W8) (c : UInt64) : W8 :=
  let s0 := mulStep x.a0 c 0
  let s1 := mulStep x.a1 c s0.2
  let s2 := mulStep x.a2 c s1.2
  let s3 := mulStep x.a3 c s2.2
  let s4 := mulStep x.a4 c s3.2
  let s5 := mulStep x.a5 c s4.2
  let s6 := mulStep x.a6 c s5.2
  let s7 := mulStep x.a7 c s6.2
  ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1⟩

/-- The sum of `x` and `y`. -/
def add8 (x y : W8) : W8 :=
  let s0 := addStep x.a0 y.a0 0
  let s1 := addStep x.a1 y.a1 s0.2
  let s2 := addStep x.a2 y.a2 s1.2
  let s3 := addStep x.a3 y.a3 s2.2
  let s4 := addStep x.a4 y.a4 s3.2
  let s5 := addStep x.a5 y.a5 s4.2
  let s6 := addStep x.a6 y.a6 s5.2
  let s7 := addStep x.a7 y.a7 s6.2
  ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1⟩

/-- Whether `x ≤ y`, from the highest limb down. -/
def le8 (x y : W8) : Bool :=
  if x.a7 != y.a7 then x.a7 < y.a7
  else if x.a6 != y.a6 then x.a6 < y.a6
  else if x.a5 != y.a5 then x.a5 < y.a5
  else if x.a4 != y.a4 then x.a4 < y.a4
  else if x.a3 != y.a3 then x.a3 < y.a3
  else if x.a2 != y.a2 then x.a2 < y.a2
  else if x.a1 != y.a1 then x.a1 < y.a1
  else x.a0 ≤ y.a0

/-- The quotient `n / d` when it lies below `2 ^ 14`: the bits of the quotient from bit 13 down,
each kept when `d` times the quotient with the bit is at most `n`. -/
def quot14 (n d : W8) : UInt64 :=
  LeanExe.loop 14 0 fun k q =>
    let t := q + ((1 : UInt64) <<< (13 - k))
    if le8 (mulSmall8 d t) n then t else q

/-- Entry `p` of the leaking column. -/
def leakW (p : UInt64) : UInt64 :=
  if p == 0 then 15 else if p == 1 then 5 else if p == 2 then 4 else if p == 3 then 4
  else if p == 4 then 20 else if p == 5 then 8 else if p == 6 then 8 else 36

/-- Entry `p` of the healthy column. -/
def healthyW (p : UInt64) : UInt64 :=
  if p == 0 then 60 else if p == 1 then 9 else if p == 2 then 8 else if p == 3 then 2
  else if p == 4 then 10 else if p == 5 then 4 else if p == 6 then 4 else 3

/-- The ring after the pattern `p` comes in: every pattern moves four bits up, and the pattern 32
places before the newest leaves. -/
def pushRing (r0 r1 p : UInt64) : UInt64 × UInt64 :=
  (r0 * (16 : UInt64) + p, r1 * (16 : UInt64) + (r0 >>> (60 : UInt64)))

/-- The pattern `j` places before the newest, for `j` below 32. -/
def nib (r0 r1 j : UInt64) : UInt64 :=
  if j < 16 then (r0 >>> (4 * j)) &&& 15 else (r1 >>> (4 * (j - 16))) &&& 15

/-- The odds' numerator and denominator over the `len` newest patterns of the ring. -/
def windowPQ (r0 r1 len : UInt64) : W8 × W8 :=
  LeanExe.loop 32 (⟨1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨9, 0, 0, 0, 0, 0, 0, 0⟩) fun j acc =>
    if j < len then
      let p := nib r0 r1 j
      (mulSmall8 acc.1 (leakW p), mulSmall8 acc.2 (healthyW p))
    else acc

/-- The posterior's four places with ties upward, in ten-thousandths, over the `len` newest
patterns of the ring. -/
def windowDigits (r0 r1 len : UInt64) : UInt64 :=
  let pq := windowPQ r0 r1 len
  quot14 (add8 (mulSmall8 pq.1 20001) pq.2) (mulSmall8 (add8 pq.1 pq.2) 2)

/-- The simulated pump's condition in cycle `n`, from 1: 0, healthy, for cycles 1 to 40, 1,
leaking, for 41 to 80, and so on. -/
def condOf (n : UInt64) : UInt64 := (n - 1) / 40 % 2

/-- The pattern that the number `r % 100` draws from the column of the condition `c`: the first
pattern whose cumulative count exceeds it. -/
def drawPattern (c r : UInt64) : UInt64 :=
  let x := r % 100
  if c == 0 then
    if x < 60 then 0 else if x < 69 then 1 else if x < 77 then 2 else if x < 79 then 3
    else if x < 89 then 4 else if x < 93 then 5 else if x < 97 then 6 else 7
  else
    if x < 15 then 0 else if x < 20 then 1 else if x < 24 then 2 else if x < 28 then 3
    else if x < 48 then 4 else if x < 56 then 5 else if x < 64 then 6 else 7

end Demos.Pump
