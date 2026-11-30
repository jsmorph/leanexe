module

public import TestSupport.LibraryCases
public import TestSupport.Hashing.Sha256Cases
public import TestSupport.Hashing.Sha512Cases
public import TestSupport.Hashing.HmacCases
public import TestSupport.Hashing.Sha3Cases
public import TestSupport.Hashing.CrcCases
public import TestSupport.Hashing.CrcBitwiseCases
public import TestSupport.Hashing.SipHashCases
public import TestSupport.Hashing.XxHash64Cases
public import TestSupport.Regex.Cases
public import TestSupport.Slew.Cases
public import TestSupport.Energy.Cases
public import TestSupport.OrderBook.Cases
public import TestSupport.Rcv.Cases
public import TestSupport.Rcv.MaineCases
public import TestSupport.Conjunction.Cases
public import TestSupport.Conjunction.AccuracyCases
public import TestSupport.Conjunction.AdaptiveCases
public import TestSupport.Sgp4.Cases
public import Verified.Examples.Poly
public import Verified.Examples.Mix
public import Verified.Examples.Lets
public import Verified.Examples.Select
public import Verified.Examples.Calls
public import Verified.Examples.Frontend
public import Verified.Examples.Fold
public import Verified.Examples.TreeCopyCases
public import Verified.Examples.TreeCases
public import Verified.Examples.ListsCases
public import Verified.Examples.SignedCases
public import Verified.Examples.CompositionCases
public import Verified.Examples.ScalarCompositionCases
public import Verified.Examples.RelocationCases
public import Verified.Examples.WgslCases
public import Demos.Gpt32.VerifiedCases
public import Verified.Examples.ListRecursionCases
public import Verified.Examples.ListLoopsCases
public import Verified.Examples.ListTailCases
public import Verified.Examples.RecursiveTypesCases
public import Verified.Examples.TaggedTypesCases
public import Verified.Examples.HeapSumsCases
public import Verified.Examples.TypedTreesCases
public import TestSupport.Numerics.FunctionCases
public import Verified.Examples.TailCore
public import Verified.Examples.Tail
public import Verified.Examples.TailConditions
public import Verified.Examples.Pairs
public import Verified.Examples.Loops
public import Verified.Examples.Arrays
public import Verified.Examples.Owned
public import Verified.Examples.Updates
public import Verified.Examples.Grow
public import Verified.Examples.Modes
public import Verified.Examples.Floats
public import Verified.Examples.Floats32
public import Verified.Examples.Sums
public import Examples.Shape.Cases
public import Verified.Examples.Elements
public import Verified.Examples.Tuples
public import Verified.Examples.OwnedTuples
public import Verified.Examples.Records
public import Verified.Examples.Grids
public import Verified.Examples.Repeat
public import Verified.Examples.Enums
public import Verified.Examples.Recursion
public import Verified.Examples.Fields
public import Library.Numerics.Float64.Trig.Program
public import Library.Numerics.Fourier.Program
public import Verified.Examples.Insert
public import Verified.Examples.Tables
public import Library.Numerics.Float64.Exp.Program
public import Library.Numerics.Float64.Tanh.Program
public import Library.Numerics.Float64.Log.Program
public import Demos.Drone.Program
public import Library.Random.Lcg.Program
public import Library.Random.ParkMiller.Program
public import Library.Random.Xorshift.Program
public import Examples.Increment.Cases
public import Examples.Below100.Cases
public import Examples.Below100.Program
public import Examples.RemoveZero.Cases
public import Examples.Binary32.Cases
public import Examples.Lookup.Cases
public import Examples.TreeLookup.Samples
public import Examples.TreeLookup.Spec
public import Examples.Lookup.Spec
public import Examples.RunningMax.Spec
public import Examples.RunningMax.Samples
public import Demos.RandomHistogram.Spec
public import Demos.RandomHistogram.Samples
public import Demos.ManifestCheck.Spec
public import Demos.ManifestCheck.Samples
public import Demos.RandomChoice.Spec
public import Demos.RandomChoice.Samples
public import Demos.RandomChoice.PicksSpec
public import Demos.RandomChoice.PicksSamples
public import Examples.Axpy.Cases
public import Examples.Bools.Cases
public import Examples.Bucket.Cases
public import Examples.Calc.Cases
public import Examples.Grids.Cases
public import Examples.Lists.Cases
public import Examples.PairSum.Cases
public import Examples.Piecewise.Cases
public import Examples.Scale.Cases
public import Examples.ScaledHypot.Cases
public import Examples.SumArray.Cases
public import Examples.SumCount.Cases
public import Examples.Trees.Cases
public import Examples.Updates.Cases
public import Verified.Examples.Forms
public import Verified.Examples.Patterns

@[expose] public section

/-! The cases of the verified compiler's examples, computed by native Lean, one line per case:
`module|export|result kind|host arguments|expected result`, as `tests/verified/cases.py` reads
them, with a sixth field for the cases that check the allocation counters: the number of blocks
live after the call, the arrays of the result and the host's arrays at borrowed parameters, and a
seventh field for the cases that bound the number of allocations, the host's included.  The
expected result `trap` stands for a trap at `unreachable`.  Run with `lake env lean --run`. -/

namespace Verified.Examples

def words : List UInt64 :=
  [0, 1, 2, 7, 8, 255, 4294967295, 4294967296, 9223372036854775807, 9223372036854775808,
    18446744073709551614, 18446744073709551615]

def polyCases : List (UInt64 × UInt64 × UInt64) :=
  (words.flatMap fun a => words.map fun b => (a, b, b + a)) ++
    (List.range 40).map fun i =>
      let k := UInt64.ofNat i
      (k * 0x9e3779b97f4a7c15, (k + 1) * 0xbf58476d1ce4e5b9, (k + 2) * 0x94d049bb133111eb)

/-- Zero divisors where `b` or `c` is 0, and shift amounts of 64 or more where `b` or `c` is at
least 64. -/
def mixCases : List (UInt64 × UInt64 × UInt64) :=
  (words.flatMap fun a => words.map fun b => (a, b, a - b)) ++
    (List.range 40).map fun i =>
      let k := UInt64.ofNat i
      (k * 0xd6e8feb86659fd93, (k + 3) * 0xa0761d6478bd642f, k % 70)

/-- `a = 2^64 - 7` makes the remainder's divisor `a + 7` zero. -/
def letsCases : List (UInt64 × UInt64) :=
  (words.flatMap fun a => words.map fun b => (a, b)) ++
    (words.map fun b => (18446744073709551609, b)) ++
    (List.range 40).map fun i =>
      let k := UInt64.ofNat i
      (k * 0xc2b2ae3d27d4eb4f, (k + 5) * 0x165667b19e3779f9)

/-- Each pair of words with a third chosen from the pair's positions, and every order of four
triples, three of them with equal words. -/
def selectCases : List (UInt64 × UInt64 × UInt64) :=
  ((words.zipIdx.flatMap fun (a, i) => words.zipIdx.map fun (b, j) =>
      (a, b, words.getD ((5 * i + 7 * j) % words.length) 0))) ++
    ([(1, 2, 3), (5, 5, 1), (5, 1, 5), (0, 0, 0)].flatMap fun (a, b, c) =>
      [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)])

/-- Loop counts: none, one, a few, and enough to wrap the Fibonacci numbers and the powers.
`sumPowers` takes time quadratic in its count and runs only on the counts up to 100. -/
def counts : List UInt64 := [0, 1, 2, 3, 7, 8, 64, 65, 100, 1000, 65537]

def tailCoreCases : List (UInt64 × Array UInt64 × Array UInt64) :=
  ([0, 1, 2, 7, 63, 999, 1000, 1024, 4096].flatMap fun n : Nat =>
    let weights := (List.range n).toArray.map fun i => UInt64.ofNat (3 * i + 1)
    [(UInt64.ofNat n, #[], weights), (UInt64.ofNat n, #[3, 4, 5], weights)]) ++
      [(3, #[9], #[]), (3, #[], #[7])]

/-- Arrays: empty, one element, a few, the words, and 100 elements. -/
def arrays : List (Array UInt64) :=
  [#[], #[5], #[1, 2, 3], words.toArray, (List.range 100).toArray.map UInt64.ofNat]

/-- The host's argument for an array. -/
def arrayArg (xs : Array UInt64) : String :=
  "array-u64:" ++ ",".intercalate (xs.toList.map toString)

/-- The host's output for an array result. -/
def arrayOut (xs : Array UInt64) : String :=
  "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

/-- Inputs of `Modes.parse`: empty, one line without a newline, lines of three bytes or more,
a short line, empty lines, and 40 lines. -/
def modesManifests : List LeanExe.Bytes :=
  (["", "abc", "abcd\nefg\n", "abcd\nef\n", "\n\nabc\n\n",
    String.join (List.replicate 40 "a line of text\n")]).map fun s => ⟨s.toUTF8⟩
def boolArg (b : Bool) : String := if b then "i64:1" else "i64:0"

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Floats: both zeros, small and large magnitudes of each sign, the smallest subnormal, both
infinities, and NaN. -/
def floats : List Float :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, -3.25, 2.0, 1e300, -1e-300, Float.ofBits 1, 1.0 / 0.0,
    -1.0 / 0.0, 0.0 / 0.0]

/-- Floats for the functions of two or three floats: both zeros, both infinities, NaN, and
values of each sign. -/
def someFloats : List Float := [0.0, -0.0, 1.0, -1.5, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 1e300]

/-- Bands for the functions of a float and a band: ordinary, reversed, empty, unbounded, from
`-0` to `0`, and with a NaN bound. -/
def bands : List (Float × Float) :=
  [(0.0, 1.0), (-1.0, 2.0), (1.0, 0.0), (1.5, 1.5), (-1.0 / 0.0, 1.0 / 0.0), (-0.0, 0.0),
    (0.0 / 0.0, 1.0)]

def floatArg (x : Float) : String := s!"f64:{x.toBits}"

def floats32 : List Float32 :=
  ([0, 0x80000000, 1, 0x007fffff, 0x00800000, 0x3f000000, 0x3f800000, 0xbf800000,
    0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000] : List UInt32).map Float32.ofBits

def float32Arg (x : Float32) : String := s!"f32:{x.toBits}"

def float32Words (xs : Array Float32) : Array UInt64 := xs.map fun x => x.toBits.toUInt64

def float32Arrays : List (Array Float32) :=
  [#[], #[Float32.ofBits 1], floats32.toArray,
    (List.range 64).toArray.map fun i => Float32.ofBits (UInt32.ofNat (0x3f000000 + i))]

def sumShapes : List _root_.Examples.Shape.Shape :=
  [.circle 0, .circle (-0.0), .circle (0.0 / 0.0),
    .rect 7 9, .rect 18446744073709551615 2, .point]

def sumShapeArg (s : _root_.Examples.Shape.Shape) : String :=
  " ".intercalate (_root_.Examples.Shape.shapeArgs s)

def sumShapeOut (s : _root_.Examples.Shape.Shape) : String :=
  " ".intercalate ((_root_.Examples.Shape.shapeWords s).map toString)

def sumShapeWords (xs : Array _root_.Examples.Shape.Shape) : Array UInt64 :=
  (xs.toList.flatMap _root_.Examples.Shape.shapeWords).toArray

def sumPacketArg : Sums.Packet → String
  | .value x mode => s!"i64:0 {float32Arg x} i64:{if mode == .raw then 0 else 9} i64:0"
  | .word x => s!"i64:1 f32:0 i64:0 i64:{x}"
  | .empty => "i64:2 f32:0 i64:0 i64:0"

def sumPacketOut : Sums.Packet → String
  | .value x mode => s!"0 {x.toBits} {if mode == .raw then 0 else 9} 0"
  | .word x => s!"1 0 0 {x}"
  | .empty => "2 0 0 0"

/-- Arrays of floats: empty, one element, a few, the special floats, and 50 elements. -/
def floatArrays : List (Array Float) :=
  [#[], #[1.5], #[1.0, -2.0, 0.5], floats.toArray,
    (List.range 50).toArray.map fun i => (UInt64.ofNat i).toFloat * 0.25 - 3.0]

/-- Arrays of `Bool`s: empty, one element, a few, and 40 elements. -/
def boolArrays : List (Array Bool) :=
  [#[], #[true], #[false, true, true], (List.range 40).toArray.map fun i => i % 3 == 0]

/-- The host's argument and output for an array of floats, by bit patterns. -/
def floatArrayArg (xs : Array Float) : String := arrayArg (xs.map Float.toBits)

def floatArrayOut (xs : Array Float) : String := arrayOut (xs.map Float.toBits)

/-- The host's argument and output for an array of `Bool`s, as 1 or 0. -/
def boolArrayArg (bs : Array Bool) : String := arrayArg (bs.map fun b => if b then 1 else 0)

def boolArrayOut (bs : Array Bool) : String := arrayOut (bs.map fun b => if b then 1 else 0)

/-- Arrays of tuples of a float and a word: empty, one element, special floats, and built ones. -/
def pointArrays : List (Array (Float × UInt64)) :=
  [#[], #[(1.5, 7)], #[(0.0 / 0.0, 1), (-0.0, 18446744073709551615), (1.0 / 0.0, 0)],
    Tuples.points 10]

/-- The host's argument and output for an array of tuples, by their words. -/
def pointWords (xs : Array (Float × UInt64)) : Array UInt64 :=
  (xs.toList.flatMap fun (x, k) => [x.toBits, k]).toArray

def nestedWords (xs : Array ((UInt64 × Bool) × Float)) : Array UInt64 :=
  (xs.toList.flatMap fun ((k, b), x) => [k, if b then 1 else 0, x.toBits]).toArray

open Records in
/-- Structures of three floats: ordinary, with both zeros, and with NaN and a large value. -/
def conserveds : List Conserved :=
  [⟨1.0, 2.0, 3.0⟩, ⟨0.0, -0.0, 1.5⟩, ⟨0.0 / 0.0, 1e300, -2.5⟩]

open Records in
/-- The host's arguments and output for a `Conserved` and a `Cell`, field by field. -/
def conservedArg (c : Conserved) : String :=
  s!"f64:{c.density.toBits} f64:{c.momentum.toBits} f64:{c.energy.toBits}"

open Records in
def conservedOut (c : Conserved) : String :=
  s!"{c.density.toBits} {c.momentum.toBits} {c.energy.toBits}"

open Records in
def cellArg (c : Cell) : String :=
  s!"i64:{c.index} {conservedArg c.state} f64:{c.pressure.toBits} {boolArg c.ok}"

open Records in
def cellOut (c : Cell) : String :=
  s!"{c.index} {conservedOut c.state} {c.pressure.toBits} {bit c.ok}"

open Records in
/-- The host's arguments and outputs for arrays of structures, by their words. -/
def conservedWords (us : Array Conserved) : Array UInt64 :=
  (us.toList.flatMap fun u => [u.density.toBits, u.momentum.toBits, u.energy.toBits]).toArray

open Records in
def cellWords (cs : Array Cell) : Array UInt64 :=
  (cs.toList.flatMap fun c => c.index :: (conservedWords #[c.state]).toList ++
    [c.pressure.toBits, if c.ok then 1 else 0]).toArray

open Records in
/-- Arrays of structures: empty, one element, the special structures, and built ones. -/
def conservedArrays : List (Array Conserved) :=
  [#[], #[⟨1.0, 2.0, 3.0⟩], conserveds.toArray, Grids.ramp 10]

/-! Book sides for the level functions of `Insert`: sides of up to eight levels with descending
prices, sides whose arrays differ in length, and a level of the largest size, with command streams
of the three kinds at positions inside, at, and past the end of a side. -/

def levelBelow (n i : Nat) : UInt64 := UInt64.ofNat ((i * 2654435761 + 7) % n)

def levelBook (n top seed : Nat) : Array UInt64 × Array UInt64 :=
  ((List.range n).toArray.map fun k => UInt64.ofNat (top - 3 * k - (seed + k) % 3),
    (List.range n).toArray.map fun k => 1 + levelBelow 20 (seed + 5 * k))

def levelBooks : List (Array UInt64 × Array UInt64) :=
  [(#[], #[]), (#[100], #[5]), (#[105, 102, 101, 100, 98], #[4, 4, 6, 7, 10]), (#[100, 98], #[5]),
    (#[100], #[5, 6]), (#[100, 99], #[18446744073709551615, 2])] ++
    (List.range 30).map fun i => levelBook (i % 9) (200 + 7 * i) i

def levelCommands (ps : Array UInt64) (count seed : Nat) : Array UInt64 :=
  ((List.range count).flatMap fun j =>
    [levelBelow 3 (seed + 7 * j), levelBelow (ps.size + 3) (seed + 5 * j),
      90 + levelBelow 20 (seed + j), 1 + levelBelow 9 (seed + 3 * j)]).toArray

def pairOut (r : Array UInt64 × Array UInt64) : String := s!"{arrayOut r.1} {arrayOut r.2}"

/-! The host's words for enumerations and a calculator, by their `Flat` instances. -/

open Enums in
def opWord (o : Op) : UInt64 := LeanExe.Pipeline.Flat.flat o

open Enums in
def phaseWord (p : Phase) : UInt64 := LeanExe.Pipeline.Flat.flat p

open Enums in
def calcArg (c : Calc) : String := s!"i64:{c.value} i64:{c.steps} i64:{opWord c.last}"

open Enums in
def calcOut (c : Calc) : String := s!"{c.value} {c.steps} {opWord c.last}"

open Enums in
def allOps : List Op := [.add, .sub, .mul, .neg]

open Enums in
def allPhases : List Phase := [.solid, .liquid, .gas]

/-- Words for `Float.ofBits`: NaN patterns with either sign and a signaling one, both
infinities, both zeros, the smallest subnormal, and words. -/
def floatWords : List UInt64 :=
  [0x7FF0000000000001, 0x7FF8000000000001, 0xFFF8000000000000, 0xFFFFFFFFFFFFFFFF,
    0x7FF0000000000000, 0xFFF0000000000000, 0x8000000000000000, 0x3FF0000000000000] ++ words

/-- The host's arguments and output for a `Fields.Book`: its tuple's arrays and word. -/
def bookArg (b : Fields.Book) : String :=
  s!"{arrayArg b.prices} {arrayArg b.sizes} i64:{b.fills}"

def bookOut (b : Fields.Book) : String := s!"{arrayOut b.prices} {arrayOut b.sizes} {b.fills}"

/-- The words of an array of `Fields.Cell`s: each cell's level bits and count. -/
def fieldCellWords (cs : Array Fields.Cell) : Array UInt64 :=
  cs.flatMap fun c => #[c.level.toBits, c.count]

/-- The host's arguments and output for a `Fields.Grid`: its cells' words, time, and steps. -/
def gridArg (g : Fields.Grid) : String :=
  s!"{arrayArg (fieldCellWords g.cells)} {floatArg g.time} i64:{g.steps}"

def gridOut (g : Fields.Grid) : String :=
  s!"{arrayOut (fieldCellWords g.cells)} {g.time.toBits} {g.steps}"

/-- Arguments for `Library.Numerics.Float64.Trig.sin` and `Library.Numerics.Float64.Trig.cos`: zeros, infinities, NaN, the smallest subnormal, the
doubles at and around the high words where fdlibm's branches change, the doubles next to
`k · π/2` for `k` up to 8, large arguments up to the largest double, among them the double closest
to a multiple of `π/2`, hashed values spread over the exponents from `2 ^ -30` to `2 ^ 21` and from
there to the largest double, and the negatives of all of these. -/
def trigArgs : List Float :=
  let special := [0.0, 1.0 / 0.0, 0.0 / 0.0, Float.ofBits 1, Float.ofBits 0x000FFFFFFFFFFFFF,
    1.0, 2.0, 3.0, 0.5, 1e6, 1e7, 1e22, 1e300, Float.ofBits 0x7FEFFFFFFFFFFFFF,
    Float.ofBits (((1872 : UInt64) <<< (52 : UInt64)) ||| (6381956970095103 - 4503599627370496))]
  let highWords : List UInt64 := [0x3e46a09e, 0x3e500000, 0x3fe921fb, 0x4002d97c, 0x400f6a7a,
    0x4012d97c, 0x4015fdbc, 0x401921fb, 0x401c463b, 0x413921fb]
  let thresholds := highWords.flatMap fun w =>
    [Float.ofBits (w <<< (32 : UInt64)), Float.ofBits ((w <<< (32 : UInt64)) ||| 0xFFFFFFFF),
      Float.ofBits ((w + 1) <<< (32 : UInt64))]
  let multiples := (List.range 8).flatMap fun k =>
    let b := ((UInt64.ofNat (k + 1)).toFloat * 1.5707963267948966).toBits
    [b - 2, b - 1, b, b + 1, b + 2].map Float.ofBits
  let hashed := (List.range 200).map fun i =>
    let h := (UInt64.ofNat i + 1) * 0x9e3779b97f4a7c15
    let e : UInt64 := 993 + (h >>> (58 : UInt64)) % 52
    Float.ofBits ((e <<< (52 : UInt64)) ||| (h &&& 0xFFFFFFFFFFFFF))
  let huge := (List.range 100).map fun i =>
    let h := (UInt64.ofNat i + 3) * 0xbf58476d1ce4e5b9
    let e : UInt64 := 1044 + (h >>> (52 : UInt64)) % 1003
    Float.ofBits ((e <<< (52 : UInt64)) ||| (h &&& 0xFFFFFFFFFFFFF))
  let all := special ++ thresholds ++ multiples ++ hashed ++ huge
  all ++ all.map (- ·)

open _root_.Demos.Drone in
/-- The words of an array of choices, three for each. -/
def choiceWords (cs : Array Choice) : Array UInt64 :=
  (cs.toList.flatMap fun c => [c.time, c.excess, c.parent]).toArray

open _root_.Demos.Drone in
def choiceArg (c : Choice) : String := s!"i64:{c.time} i64:{c.excess} i64:{c.parent}"

open _root_.Demos.Drone in
def choiceOut (c : Choice) : String := s!"{c.time} {c.excess} {c.parent}"

open _root_.Demos.Drone in
/-- The cases of the drone planner: `compute` on the terrains of `tests/drone/corpus.txt`, which
leave the host's terrain and the result live, and each other export on terrains, rows, and tables
from native runs of the planner. -/
def droneCases : IO Unit := do
  let terrains ← (← IO.FS.lines "tests/drone/corpus.txt").toList.mapM fun line => do
    let t := (line.splitOn "|").headD ""
    let terrain : Array UInt64 :=
      if t.isEmpty then #[] else (t.splitOn ",").toArray.map fun w => w.toNat!.toUInt64
    return terrain
  for terrain in terrains do
    IO.println s!"drone|compute|array-u64|{arrayArg terrain}|{arrayOut (compute terrain)}|2"
  for n in [0, 1, 2, 3, 100, 101, 1000, 65535, 65536, 4294967296] do
    IO.println s!"drone|ceilSqrt|i64|i64:{n}|{ceilSqrt n}"
    IO.println s!"drone|restSeconds|i64|i64:{n}|{restSeconds n}"
  for (r0, r1) in [(0, 0), (0, 100), (100, 0), (500, 525)] do
    for (z0, z1) in [(0, 0), (100, 125), (200, 100), (700, 900)] do
      for (u, v) in [(0, 0), (0, 5), (10, 15), (20, 20), (5, 20)] do
        let t := edgeTicks r0 r1 (r0 + z0) (r1 + z1) u v
        IO.println s!"drone|edgeTicks|i64|i64:{r0} i64:{r1} i64:{r0 + z0} i64:{r1 + z1} \
          i64:{u} i64:{v}|{t}"
  for (a, b) in [(0, 0), (5, 100), (100, 5), (0, 18446744073709551615)] do
    IO.println s!"drone|distance|i64|i64:{a} i64:{b}|{distance a b}"
  for state in [0, 4, 5, 23, 44] do
    IO.println s!"drone|altitude|i64|i64:100 i64:{state}|{altitude 100 state}"
    IO.println s!"drone|speed|i64|i64:{state}|{speed state}"
  let choices : List Choice := [⟨0, 0, 0⟩, ⟨840, 100, 3⟩, ⟨840, 50, 7⟩, ⟨840, 100, 9⟩,
    ⟨1000000000000, 1000000000000, 0⟩]
  for a in choices do
    for b in choices do
      IO.println s!"drone|choose|list:i64,i64,i64|{choiceArg a} {choiceArg b}|\
        {choiceOut (choose a b)}"
  IO.println s!"drone|initial|array-u64||{arrayOut (choiceWords initial)}|1"
  let samples := [#[0, 100, 50, 0], #[500], #[0, 2000000, 0]] ++ terrains.take 4
  for terrain in samples do
    let a := arrayArg terrain
    let n := terrain.size.toUInt64
    let count := if 0 < n && n ≤ 64 && validHeights terrain then n else 0
    IO.println s!"drone|validHeights|i64|{a}|{bit (validHeights terrain)}|1"
    for i in List.range terrain.size do
      IO.println s!"drone|floorAt|i64|{a} i64:{i}|{floorAt terrain i.toUInt64}|1"
    let (status, next, table) := forward terrain count
    let w := arrayArg (choiceWords table)
    IO.println s!"drone|forward|list:i64,i64,array-u64|{a} i64:{count}|{status} {next} \
      {arrayOut (choiceWords table)}|2"
    IO.println s!"drone|output|array-u64|{a} {w} i64:{count}|\
      {arrayOut (output terrain table count)}|3"
    for i in [1, count.toNat] do
      let rows := table.extract 0 (45 * max i 1)
      let (s1, s2, t) := extend terrain count i.toUInt64 rows
      IO.println s!"drone|extend|list:i64,i64,array-u64|{a} i64:{count} i64:{i} \
        {arrayArg (choiceWords rows)}|{s1} {s2} {arrayOut (choiceWords t)}|2"
    for k in (List.range (min 3 terrain.size)).drop 1 do
      let r0 := floorAt terrain (k - 1).toUInt64
      let r1 := floorAt terrain k.toUInt64
      let base := (45 * (k - 1)).toUInt64
      let last := k + 1 == terrain.size
      IO.println s!"drone|advance|array-u64|i64:{r0} i64:{r1} {boolArg last} {w} i64:{base}|\
        {arrayOut (choiceWords (advance r0 r1 last table base))}|2"
      for target in [0, 7, 44] do
        for sources in [0, 20, 45] do
          IO.println s!"drone|best|list:i64,i64,i64|i64:{r0} i64:{r1} {w} i64:{base} \
            i64:{target} i64:{sources}|{choiceOut (best r0 r1 table base target sources)}|1"
        for source in [0, 6, 44] do
          let old := table[(base + source).toNat]!
          IO.println s!"drone|predecessor|list:i64,i64,i64|i64:{r0} i64:{r1} {choiceArg old} \
            i64:{target} i64:{source}|{choiceOut (predecessor r0 r1 old target source)}"


/-- The cases of the array literals and of the conjunctions and disjunctions of `Forms`, with the
allocation counters: a literal of one element allocates two blocks, the empty array and its first
growth, and a literal of two or three elements three. -/
def formCases : IO Unit := do
  let ws := [(0 : UInt64), 1, 7, 100, 4294967296, 18446744073709551615]
  let bits (bs : Array Bool) : Array UInt64 := bs.map fun b => if b then 1 else 0
  for a in ws do
    IO.println s!"forms|single|array-u64|i64:{a}|{arrayOut (Forms.single a)}|1|2"
    for b in ws do
      IO.println s!"forms|pair|array-u64|i64:{a} i64:{b}|{arrayOut (Forms.pair a b)}|1|3"
      IO.println s!"forms|flags|array-u64|i64:{a} i64:{b}|\
        {arrayOut (bits (Forms.flags a b))}|1|3"
      IO.println s!"forms|decided|i64|i64:{a} i64:{b}|{bit (Forms.decided a b)}|0|0"
      for c in ws do
        let args := s!"i64:{a} i64:{b} i64:{c}"
        IO.println s!"forms|inside|i64|{args}|{Forms.inside a b c}|0|0"
        IO.println s!"forms|outside|i64|{args}|{Forms.outside a b c}|0|0"
        IO.println s!"forms|ordered|i64|{args}|{Forms.ordered a b c}|0|0"
  for x in floats do
    IO.println s!"forms|floats|array-u64|{floatArg x}|{floatArrayOut (Forms.floats x)}|1|3"
    for (lo, hi) in [((0.0 : Float), (1.0 : Float)), (-1.0, 1.0), (1.0, -1.0), (0.0 / 0.0, 1.0)] do
      let args := s!"{floatArg x} {floatArg lo} {floatArg hi}"
      IO.println s!"forms|within|f64|{args}|{(Forms.within x lo hi).toBits}|0|0"
  for xs in arrays.take 5 do
    for i in [(0 : UInt64), 1, 5, 18446744073709551615] do
      IO.println s!"forms|window|array-u64|{arrayArg xs} i64:{i}|\
        {arrayOut (Forms.window xs i)}|2|4"
    for (lo, hi) in [((0 : UInt64), (10 : UInt64)), (5, 5), (10, 0), (0, 18446744073709551615)] do
      IO.println s!"forms|marks|array-u64|{arrayArg xs} i64:{lo} i64:{hi}|\
        {arrayOut (Forms.marks xs lo hi)}|2|2"
  for n in [(0 : UInt64), 1, 2, 7, 100] do
    IO.println s!"forms|lastTwo|array-u64|i64:{n}|\
      {arrayOut (Forms.lastTwo n)}|1|{3 * (n + 1)}"
  for n in [(0 : UInt64), 1, 2, 999, 1000, 4096, 18446744073709551615] do
    for acc in [(0 : UInt64), 5, 999, 1000] do
      IO.println s!"forms|countDown|i64|i64:{n} i64:{acc}|{Forms.countDown n acc}|0|0"
      IO.println s!"forms|climb|i64|i64:{n} i64:{acc}|{Forms.climb n acc}|0|0"

/-- The cases of the matches on structure patterns of `Patterns`, at every combination of the
fixed fields' constructors.  Only `record` allocates: it borrows the host's array and allocates one
array for its result, so two blocks stay allocated. -/
def patternCases : IO Unit := do
  let mode (m : Patterns.Mode) : UInt64 := LeanExe.Pipeline.Flat.flat m
  let dir (d : Patterns.Dir) : UInt64 := LeanExe.Pipeline.Flat.flat d
  let arg (m : Patterns.Machine) : String := s!"i64:{m.count} i64:{mode m.mode} i64:{dir m.dir}"
  let out (m : Patterns.Machine) : String := s!"{m.count} {mode m.mode} {dir m.dir}"
  for md in [Patterns.Mode.idle, .run, .halt] do
    for d in [Patterns.Dir.up, .down] do
      IO.println s!"patterns|rank|i64|i64:{dir d} i64:{mode md}|{Patterns.rank ⟨md, d⟩}|0|0"
      for k in [(0 : UInt64), 7] do
        IO.println s!"patterns|parts|i64|i64:{mode md} i64:{dir d} i64:{k}|\
          {Patterns.parts md d k}|0|0"
      for k in [(0 : UInt64), 1, 7, 18446744073709551615] do
        let m : Patterns.Machine := ⟨md, d, k⟩
        IO.println s!"patterns|tick|list:i64,i64,i64|{arg m}|{out (Patterns.tick m)}|0|0"
        IO.println s!"patterns|code|i64|{arg m}|{Patterns.code m}|0|0"
        IO.println s!"patterns|steer|i64|{arg m}|{Patterns.steer m}|0|0"
        IO.println s!"patterns|after|i64|{arg m}|{Patterns.after m}|0|0"
        for n in [(0 : UInt64), 1, 2, 5] do
          IO.println s!"patterns|ticks|list:i64,i64,i64|i64:{n} {arg m}|\
            {out (Patterns.ticks n m)}|0|0"
    for xs in arrays.take 3 do
      for x in [(0 : UInt64), 9] do
        let r := Patterns.record ⟨md, xs⟩ x
        IO.println s!"patterns|record|list:i64,array-u64|i64:{mode md} {arrayArg xs} i64:{x}|\
          {mode r.mode} {arrayOut r.items}|1|2"

/-- The cases of the verified modules of the examples of `Examples/` and of the verified-request
skill: the inputs of their `Cases.lean` or their samples, against the specification `expected`
where the example has one, with the allocation counters. -/
def portCases : IO Unit := do
  for xs in _root_.Examples.Increment.samples do
    let a := arrayArg xs.toArray
    IO.println s!"increment|compute|array-u64|{a}|\
      {arrayOut (_root_.Examples.Increment.expected xs.toArray)}|2|2"
  for xs in _root_.Examples.Below100.samples do
    let a := arrayArg xs.toArray
    IO.println s!"below100|compute|array-u64|{a}|\
      {arrayOut (_root_.Examples.Below100.expected xs.toArray)}|2"
    for i in [0, 1, xs.length.toUInt64, 18446744073709551615] do
      for out in [(#[] : Array UInt64), #[7, 8]] do
        let (j, out') := _root_.Examples.Below100.keep xs.toArray i out
        IO.println s!"below100|keep|list:i64,array-u64|{a} i64:{i} {arrayArg out}|\
          {j} {arrayOut out'}|2"
  for xs in _root_.Examples.RemoveZero.samples do
    let a := arrayArg xs.toArray
    IO.println s!"removeZero|compute|array-u64|{a}|\
      {arrayOut (_root_.Examples.RemoveZero.expected xs.toArray)}|2|2"
    for count in [0, xs.length.toUInt64, xs.length.toUInt64 + 1] do
      IO.println s!"removeZero|firstZero|i64|{a} i64:{count}|\
        {_root_.Library.Arrays.Search.firstZero xs.toArray count}|1|1"
  for (a, x, y) in _root_.Examples.Binary32.float32Triples do
    let args := s!"{float32Arg a} {float32Arg x} {float32Arg y}"
    IO.println s!"binary32|axpy32|f32|{args}|{(_root_.Examples.Binary32.axpy32 a x y).toBits}|0|0"
    IO.println s!"binary32|hypot32|f32|{float32Arg a} {float32Arg x}|\
      {(_root_.Examples.Binary32.hypot32 a x).toBits}|0|0"
    IO.println s!"binary32|ratio32|f32|{args}|{(_root_.Examples.Binary32.ratio32 a x y).toBits}|0|0"
  for (x, lo, hi) in _root_.Examples.Binary32.piecewiseArgs do
    IO.println s!"binary32|piecewise32|f32|{float32Arg x} {float32Arg lo} {float32Arg hi}|\
      {(_root_.Examples.Binary32.piecewise32 x lo hi).toBits}|0|0"
  for (a, x, y) in _root_.Examples.Binary32.vectorArgs do
    let xa := arrayArg (float32Words x.toArray)
    let r := _root_.Library.Numerics.LinearAlgebra.Binary32.scale32 a x.toArray
    IO.println s!"binary32|scale32|array-u64|{float32Arg a} {xa}|{arrayOut (float32Words r)}|2|2"
    let r := _root_.Library.Numerics.LinearAlgebra.Binary32.axpyArray32 a x.toArray y.toArray
    IO.println s!"binary32|axpyArray32|array-u64|{float32Arg a} {xa} \
      {arrayArg (float32Words y.toArray)}|{arrayOut (float32Words r)}|3|3"
  for (m, v, rows, cols) in _root_.Examples.Binary32.matVecArgs do
    let r := _root_.Library.Numerics.LinearAlgebra.Binary32.matVec32 m.toArray v.toArray rows cols
    IO.println s!"binary32|matVec32|array-u64|{arrayArg (float32Words m.toArray)} \
      {arrayArg (float32Words v.toArray)} i64:{rows} i64:{cols}|{arrayOut (float32Words r)}|3|3"
  for (x, lo, hi, n) in _root_.Examples.Binary32.condMixArgs do
    let r := _root_.Examples.Binary32.condMix32 x.toArray lo hi n
    IO.println s!"binary32|condMix32|array-u64|{arrayArg (float32Words x.toArray)} \
      {float32Arg lo} {float32Arg hi} i64:{n}|{arrayOut (float32Words r)}|2|2"
  for xs in _root_.Examples.Lookup.samples do
    IO.println s!"lookup|compute|array-u64|{arrayArg xs.toArray}|\
      {arrayOut (_root_.Examples.Lookup.expected xs.toArray)}|2|4"
  for xs in _root_.Examples.TreeLookup.samples do
    IO.println s!"treeLookup|compute|array-u64|{arrayArg xs}|\
      {arrayOut (_root_.Examples.TreeLookup.expected xs)}|2|4"
  for xs in _root_.Examples.RunningMax.samples do
    IO.println s!"runningMax|compute|array-u64|{arrayArg xs}|\
      {arrayOut (_root_.Examples.RunningMax.expected xs)}|2"
  for b in _root_.Demos.RandomHistogram.parseSamples do
    IO.println s!"randomHistogram|parseN|i64|bytes:{HeapSums.hex b}|\
      {_root_.Demos.RandomHistogram.parseSpec b}"
  for ws in _root_.Demos.RandomHistogram.histogramSamples do
    IO.println s!"randomHistogram|histogram|array-u64|{arrayArg ws}|\
      {arrayOut (_root_.Demos.RandomHistogram.histogramSpec ws)}|2"
  for counts in _root_.Demos.RandomHistogram.renderSamples do
    IO.println s!"randomHistogram|render|bytes|{arrayArg counts}|\
      {HeapSums.hex (_root_.Demos.RandomHistogram.renderSpec counts)}|2"
  for m in _root_.Demos.ManifestCheck.parseSamples do
    IO.println s!"manifestCheck|parse|array-u64|bytes:{HeapSums.hex m}|\
      {arrayOut (_root_.Demos.ManifestCheck.parseSpec m)}|2"
  for (m, start, d) in _root_.Demos.ManifestCheck.hexMatchesSamples do
    IO.println s!"manifestCheck|hexMatches|i64|bytes:{HeapSums.hex m} i64:{start} i64:{d.w0} \
      i64:{d.w1} i64:{d.w2} i64:{d.w3}|\
      {if _root_.Demos.ManifestCheck.hexMatchesSpec (m, start, d) then 1 else 0}|1"
  for (name, ok) in _root_.Demos.ManifestCheck.renderSamples do
    IO.println s!"manifestCheck|render|bytes|bytes:{HeapSums.hex name} i64:{if ok then 1 else 0}|\
      {HeapSums.hex (_root_.Demos.ManifestCheck.renderSpec (name, ok))}|2"
  for (b, i) in _root_.Demos.RandomChoice.parseSamples do
    IO.println s!"randomChoice|parseArg|i64|bytes:{HeapSums.hex b} i64:{i}|\
      {_root_.Demos.RandomChoice.parseSpec (b, i)}"
  for (n, w) in _root_.Demos.RandomChoice.pickSamples do
    IO.println s!"randomChoice|pick|i64|i64:{n} i64:{w}|{_root_.Demos.RandomChoice.pickSpec (n, w)}|0"
  -- An empty buffer has no block, so the render of no values leaves only the argument's block.
  for values in _root_.Demos.RandomChoice.renderSamples do
    IO.println s!"randomChoice|render|bytes|{arrayArg values}|\
      {HeapSums.hex (_root_.Demos.RandomChoice.renderSpec values)}|\
      {if values.isEmpty then 1 else 2}"
  -- The moved buffer becomes the result's block, and the draw's block stays the host's.
  for (out, n, draw, limit) in _root_.Demos.RandomChoice.putPicksSamples do
    let r := _root_.Demos.RandomChoice.putPicksSpec (out, n, draw, limit)
    IO.println s!"randomChoice|putPicks|list:bytes,i64,i64|bytes:{HeapSums.hex out} i64:{n} \
      bytes:{HeapSums.hex draw} i64:{limit}|{HeapSums.hex r.1} {r.2.1} {r.2.2}|2"
  for (a, x, y) in _root_.Examples.Axpy.samples do
    IO.println s!"axpy|axpy|f64|{floatArg a} {floatArg x} {floatArg y}|\
      {(_root_.Examples.Axpy.axpy a x y).toBits}|0|0"
  for (x, lo, width) in _root_.Examples.Bucket.samples do
    IO.println s!"bucket|bucket|i64|{floatArg x} {floatArg lo} {floatArg width}|\
      {_root_.Examples.Bucket.bucket x lo width}|0|0"
  for (a, b, c) in _root_.Examples.Scale.samples do
    IO.println s!"scale|scale|i64|i64:{a} i64:{b} i64:{c}|{_root_.Examples.Scale.scale a b c}|0|0"
  for (x, y, s) in _root_.Examples.ScaledHypot.samples do
    IO.println s!"scaledHypot|scaledHypot|f64|{floatArg x} {floatArg y} {floatArg s}|\
      {(_root_.Examples.ScaledHypot.scaledHypot x y s).toBits}|0|0"
  for (x, lo, hi) in _root_.Examples.Piecewise.samples do
    IO.println s!"piecewise|piecewise|f64|{floatArg x} {floatArg lo} {floatArg hi}|\
      {(_root_.Examples.Piecewise.piecewise x lo hi).toBits}|0|0"
  for (a, b) in _root_.Examples.PairSum.samples do
    IO.println s!"pairSum|pairSum|i64|i64:{a} i64:{b}|{_root_.Examples.PairSum.pairSum a b}|0|3"
  for xs in _root_.Examples.SumArray.samples do
    let a := arrayArg xs.toArray
    IO.println s!"sumArray|sumArray|i64|{a}|\
      {_root_.Library.Numerics.Reductions.Word.sumArray xs.toArray}|1|1"
    IO.println s!"folds|productArray|i64|{a}|\
      {_root_.Library.Numerics.Reductions.Word.productArray xs.toArray}|1|1"
    IO.println s!"folds|xorArray|i64|{a}|\
      {_root_.Library.Numerics.Reductions.Word.xorArray xs.toArray}|1|1"
  for xs in _root_.Examples.SumCount.samples do
    IO.println s!"sumCount|sumCount|array-u64|{arrayArg xs.toArray}|\
      {arrayOut (_root_.Examples.SumCount.sumCount xs.toArray)}|2|4"
  for x in _root_.Examples.Bools.wordArgs do
    let m := _root_.Examples.Bools.mark x
    IO.println s!"bools|isPositive|i64|i64:{x}|{bit (_root_.Examples.Bools.isPositive x)}|0|0"
    IO.println s!"bools|mark|list:i64,i64|i64:{x}|{bit m.flag} {m.value}|0|0"
    for y in _root_.Examples.Bools.wordArgs do
      IO.println s!"bools|same|i64|i64:{x} i64:{y}|{bit (_root_.Examples.Bools.same x y)}|0|0"
      IO.println s!"bools|differ|i64|i64:{x} i64:{y}|{bit (_root_.Examples.Bools.differ x y)}|0|0"
  for a in [false, true] do
    IO.println s!"bools|negate|i64|{boolArg a}|{bit (_root_.Examples.Bools.negate a)}|0|0"
    for c in [false, true] do
      let args := s!"{boolArg a} {boolArg c}"
      IO.println s!"bools|both|i64|{args}|{bit (_root_.Examples.Bools.both a c)}|0|0"
      IO.println s!"bools|either|i64|{args}|{bit (_root_.Examples.Bools.either a c)}|0|0"
      IO.println s!"bools|agree|i64|{args}|{bit (_root_.Examples.Bools.agree a c)}|0|0"
    for x in _root_.Examples.Bools.flagArgs do
      IO.println s!"bools|flagOf|i64|{boolArg a} i64:{x}|\
        {bit (_root_.Examples.Bools.flagOf ⟨a, x⟩)}|0|0"
      for y in _root_.Examples.Bools.pickArgs do
        IO.println s!"bools|pick|i64|{boolArg a} i64:{x} i64:{y}|\
          {_root_.Examples.Bools.pick a x y}|0|0"
  for x in _root_.Examples.Bools.floatArgs do
    for y in _root_.Examples.Bools.floatArgs do
      IO.println s!"bools|floatSame|i64|{floatArg x} {floatArg y}|\
        {bit (_root_.Examples.Bools.floatSame x y)}|0|0"
  for (lo, hi) in _root_.Examples.Bools.rangeArgs do
    for x in _root_.Examples.Bools.floatArgs do
      IO.println s!"bools|inRange|i64|{floatArg lo} {floatArg hi} {floatArg x}|\
        {bit (_root_.Examples.Bools.inRange lo hi x)}|0|0"
  for (n, k) in _root_.Examples.Bools.anyEqualArgs do
    IO.println s!"bools|anyEqual|i64|i64:{n} i64:{k}|{bit (_root_.Examples.Bools.anyEqual n k)}|0|0"
  for size in _root_.Examples.Grids.gridSizes do
    let (grid, flags, masses) := _root_.Examples.Grids.gridArgs size
    let g := arrayArg (grid.toList.flatMap _root_.Examples.Grids.cellWords).toArray
    let f := arrayArg (flags.map fun x => if x then 1 else 0)
    let ms := arrayArg (masses.map (·.value.toBits))
    IO.println s!"exampleGrids|count|i64|{g}|{_root_.Examples.Grids.count grid}|1|1"
    IO.println s!"exampleGrids|flagCount|i64|{f}|{_root_.Examples.Grids.flagCount flags}|1|1"
    for i in _root_.Examples.Grids.indexArgs size do
      IO.println s!"exampleGrids|density|f64|{g} i64:{i}|\
        {(_root_.Examples.Grids.density grid i).toBits}|1|1"
      IO.println s!"exampleGrids|pressure|f64|{g} i64:{i}|\
        {(_root_.Examples.Grids.pressure grid i).toBits}|1|1"
      IO.println s!"exampleGrids|indexAt|i64|{g} i64:{i}|{_root_.Examples.Grids.indexAt grid i}|1|1"
      IO.println s!"exampleGrids|okAt|i64|{g} i64:{i}|{bit (_root_.Examples.Grids.okAt grid i)}|1|1"
      IO.println s!"exampleGrids|isGas|i64|{g} i64:{i}|{bit (_root_.Examples.Grids.isGas grid i)}|1|1"
      IO.println s!"exampleGrids|flagAt|i64|{f} i64:{i}|{bit (_root_.Examples.Grids.flagAt flags i)}|1|1"
      IO.println s!"exampleGrids|massAt|f64|{ms} i64:{i}|\
        {(_root_.Examples.Grids.massAt masses i).toBits}|1|1"
      for j in _root_.Examples.Grids.secondIndexArgs do
        IO.println s!"exampleGrids|energySum|f64|{g} i64:{i} i64:{j}|\
          {(_root_.Examples.Grids.energySum grid i j).toBits}|1|1"
    let states := grid.map (·.state)
    let stateArray (xs : Array _root_.Examples.Grids.Conserved) : Array UInt64 :=
      (xs.toList.flatMap _root_.Examples.Grids.stateWords).toArray
    let s := arrayArg (stateArray states)
    for a in _root_.Examples.Grids.scaleArgs do
      IO.println s!"exampleGrids|scaled|array-u64|{s} {floatArg a}|\
        {arrayOut (stateArray (_root_.Examples.Grids.scaled states a))}|2|2"
    IO.println s!"exampleGrids|totalDensity|f64|{s}|\
      {(_root_.Examples.Grids.totalDensity states).toBits}|1|1"
    IO.println s!"exampleGrids|ramp|array-u64|i64:{size}|\
      {arrayOut (stateArray (_root_.Examples.Grids.ramp size.toUInt64))}|1|1"
    let built := _root_.Examples.Grids.flags size.toUInt64
    IO.println s!"exampleGrids|flags|array-u64|i64:{size}|\
      {arrayOut (built.map fun x => if x then 1 else 0)}|1|1"
  for xs in _root_.Examples.Lists.listArgs do
    let n := xs.length
    IO.println s!"exampleLists|listSum|i64|{TestSupport.Host.chain xs}|\
      {_root_.Library.Lists.Word.listSum xs}|{n}|{n}"
  for n in _root_.Examples.Lists.rangeArgs do
    let r := _root_.Examples.Lists.listRange n
    IO.println s!"exampleLists|listRange|chain-u64|i64:{n}|{arrayOut r.toArray}|{n}|{n}"
    IO.println s!"exampleLists|sumRange|i64|i64:{n}|{_root_.Examples.Lists.sumRange n}|0|{n}"
  for (xs, a) in _root_.Examples.Updates.pushArgs do
    let x := arrayArg xs.toArray
    IO.println s!"exampleUpdates|pushTwo|array-u64|{x} i64:{a} i64:{a + 1}|\
      {arrayOut (_root_.Examples.Updates.pushTwo xs.toArray a (a + 1))}|1|3"
    let (ys, zs) := _root_.Examples.Updates.pushCopy xs.toArray a
    IO.println s!"exampleUpdates|pushCopy|list:array-u64,array-u64|{x} i64:{a}|\
      {arrayOut ys} {arrayOut zs}|2|2"
  for (xs, i, j, a) in _root_.Examples.Updates.updateArgs do
    let args := s!"{arrayArg xs.toArray} i64:{i} i64:{j} i64:{a}"
    IO.println s!"exampleUpdates|setTwice|array-u64|{args}|\
      {arrayOut (_root_.Examples.Updates.setTwice xs.toArray i j a)}|2|2"
    IO.println s!"exampleUpdates|insertErase|array-u64|{args}|\
      {arrayOut (_root_.Examples.Updates.insertErase xs.toArray i j a)}|1|2"
  let state (c : _root_.Examples.Calc.Calc) : String :=
    " ".intercalate (_root_.Examples.Calc.calcArgs c)
  let words (c : _root_.Examples.Calc.Calc) : String := s!"{c.value} {c.steps} {c.last.ctorIdx}"
  for op in _root_.Examples.Calc.ops do
    IO.println s!"calculator|inverse|i64|i64:{op.ctorIdx}|{op.inverse.ctorIdx}|0|0"
    for (a, b) in _root_.Examples.Calc.operands do
      IO.println s!"calculator|apply|i64|i64:{op.ctorIdx} i64:{a} i64:{b}|{op.apply a b}|0|0"
  for w in _root_.Examples.Calc.wordArgs do
    IO.println s!"calculator|ofWord|i64|i64:{w}|{(_root_.Examples.Calc.Op.ofWord w).ctorIdx}|0|0"
  for c in _root_.Examples.Calc.states do
    for x in _root_.Examples.Calc.operandArgs do
      IO.println s!"calculator|undo|list:i64,i64,i64|{state c} i64:{x}|{words (c.undo x)}|0|0"
      for op in _root_.Examples.Calc.ops do
        IO.println s!"calculator|step|list:i64,i64,i64|{state c} i64:{op.ctorIdx} i64:{x}|\
          {words (c.step op x)}|0|0"
  for ws in _root_.Examples.Calc.runArgs do
    IO.println s!"calculator|calcRun|list:i64,i64,i64|{arrayArg ws.toArray}|\
      {words (_root_.Examples.Calc.calcRun ws.toArray)}|1|1"

open _root_.Examples.Trees TestSupport.Host in
/-- The cases of `exampleTrees`, the verified module of the operations of `Examples/Trees`, on the
trees of `keyTreeArgs` and the pairs of `keyTreePairs`: each result with the blocks left allocated
and a bound on the allocations, the host's records included.  A consumed tree's records end in the
result or are released, a borrowed tree's records stay allocated, and a copy allocates one record
for each node.  A case whose deepest call has depth 1,000 or more must trap at `unreachable`: the
entry starts at depth 0, each call of a function whose code takes the call depth adds 1, and a
recursion below a call at depth `d` reaches `d` plus the height, the path of left children, or the
search path of its tree. -/
def exampleTreeCases : IO Unit := do
  let arg (x : KeyTree) : String := s!"tree-u64:{KeyTree.describe x}"
  let out (x : KeyTree) : String := KeyTree.describe x
  let n (x : KeyTree) : Nat := x.size.toNat
  let emit (f kind args expected : String) (live allocs depth : Nat) : IO Unit :=
    if depth < 1000 then
      IO.println s!"exampleTrees|{f}|{kind}|{args}|{expected}|{live}|{allocs}"
    else IO.println s!"exampleTrees|{f}|{kind}|{args}|trap"
  for x in keyTreeArgs do
    let h := x.height.toNat
    let r := KeyTree.dropRight x
    emit "dropRight" "tree-u64" (arg x) (out r) (n r) (n x) 0
    for c in [0, 1, maxU] do
      let r := KeyTree.keepIf c x
      emit "keepIf" "tree-u64" s!"{u c} {arg x}" (out r) (n r) (n x) 0
    let r := KeyTree.trim x
    emit "trim" "tree-u64" (arg x) (out r) (n r) (n x) 0
    emit "addLeft" "tree-u64" (arg x) (out (KeyTree.addLeft x)) (n x) (n x + n x.leftChild) 0
    let (k, k1) := KeyTree.keyPair x
    emit "keyPair" "list:i64,i64" (arg x) s!"{k} {k1}" (n x) (n x) 0
    let (k, rest) := KeyTree.rootAndRest x
    emit "rootAndRest" "list:i64,tree-u64" (arg x) s!"{k} {out rest}" (n x) (n x) 0
    let (a, b) := KeyTree.keepOld x
    emit "keepOld" "list:tree-u64,tree-u64" (arg x) s!"{out a} {out b}" (2 * n x) (2 * n x) (h + 1)
    emit "addSelf" "tree-u64" (arg x) (out (KeyTree.addSelf x)) (2 * n x) (3 * n x) 0
    emit "sizeSum" "i64" (arg x) s!"{KeyTree.sizeSum x}" (n x) (n x) (h + 1)
    emit "leftSizes" "tree-u64" (arg x) (out (KeyTree.leftSizes x)) (n x) (n x) h
    emit "leftHeavy" "i64" (arg x) s!"{KeyTree.leftHeavy x}" (n x) (n x) h
    emit "wide" "i64" (arg x) s!"{KeyTree.wide x}" (n x) (n x) h
    for xs in [(#[] : Array UInt64), #[7], #[1, 2, 3]] do
      let (ys, s) := KeyTree.pushSum xs x
      emit "pushSum" "list:array-u64,i64" s!"{arrayArg xs} {arg x}" s!"{arrayOut ys} {s}"
        (n x + 1) (n x + 2) (h + 1)
    for c in ([0, 1, 7] : List UInt64) do
      emit "sumSizes" "i64" s!"{u c} {arg x}" s!"{KeyTree.sumSizes c x}" (n x) (n x)
        (if c = 0 then 0 else h + 1)
    for (a, b) in [(0, maxU), (maxU, 0), (5, 5), ((KeyTree.keyPair x).1, (KeyTree.keyPair x).1)] do
      let r := KeyTree.insertTwo a b x
      let depth := max (KeyTree.searchDepth a x) (KeyTree.searchDepth b (x.insert a)) + 1
      emit "insertTwo" "tree-u64" s!"{u a} {u b} {arg x}" (out r) (n r) (n r) depth
    for m in [0, x.size, x.size + 1, maxU] do
      let r := KeyTree.dropSmall m x
      emit "dropSmall" "tree-u64" s!"{u m} {arg x}" (out r) (n r) (n x) (h + 1)
      let (s, v) := KeyTree.sizeDrop m x
      emit "sizeDrop" "list:i64,tree-u64" s!"{u m} {arg x}" s!"{s} {out v}" (n v) (n x) (h + 1)
      let (s, v) := KeyTree.sizeDropNext m x
      emit "sizeDropNext" "list:i64,tree-u64" s!"{u m} {arg x}" s!"{s} {out v}" (n v) (n x) (h + 2)
      emit "sizeAfterDrop" "i64" s!"{u m} {arg x}" s!"{KeyTree.sizeAfterDrop m x}" 0 (n x) (h + 2)
      let r := KeyTree.sizeDropSmall m x
      emit "sizeDropSmall" "tree-u64" s!"{u m} {arg x}" (out r) (n r) (n x) (h + 2)
      emit "sizeFirst" "i64" s!"{u m} {arg x}" s!"{KeyTree.sizeFirst m x}" 0 (n x) (h + 2)
      emit "droppedSize" "i64" s!"{u m} {arg x}" s!"{KeyTree.droppedSize m x}" 0 (n x) (h + 2)
      let (s, v) := KeyTree.dropWithSize m x
      emit "dropWithSize" "list:i64,tree-u64" s!"{u m} {arg x}" s!"{s} {out v}" (n v) (n x) (h + 2)
  for (a, b) in keyTreePairs do
    let r := KeyTree.addRoot a b
    emit "addRoot" "tree-u64" s!"{arg a} {arg b}" (out r) (n b) (n a + n b) 0
    let r := KeyTree.addAll a b
    emit "addAll" "tree-u64" s!"{arg a} {arg b}" (out r) (n a + n b) (n a + n b) b.height.toNat
    let r := KeyTree.leftSpine a b
    emit "leftSpine" "tree-u64" s!"{arg a} {arg b}" (out r) (n a + n r) (n a + n b)
      (KeyTree.spine b)
    for c in [0, 1, maxU] do
      let (p, q) := KeyTree.pickPair c a b
      emit "pickPair" "list:tree-u64,tree-u64" s!"{u c} {arg a} {arg b}" s!"{out p} {out q}"
        (n a + n b) (n a + n b) 0
    let (p, q) := KeyTree.splitOr a b
    emit "splitOr" "list:tree-u64,tree-u64" s!"{arg a} {arg b}" s!"{out p} {out q}"
      (n p + n q) (n a + n b) 0

end Verified.Examples

open Verified.Examples in
def main : IO Unit := do
  TestSupport.LibraryCases.cases
  TestSupport.Hashing.Sha256Cases.cases
  TestSupport.Hashing.Sha512Cases.cases
  TestSupport.Hashing.HmacCases.cases
  TestSupport.Hashing.Sha3Cases.cases
  TestSupport.Hashing.CrcCases.cases
  TestSupport.Hashing.CrcBitwiseCases.cases
  TestSupport.Hashing.SipHashCases.cases
  TestSupport.Hashing.XxHash64Cases.cases
  TestSupport.Regex.Cases.cases
  TestSupport.Slew.Cases.cases
  TestSupport.Energy.Cases.cases
  TestSupport.OrderBook.Cases.cases
  TestSupport.Rcv.Cases.cases
  TestSupport.Rcv.MaineCases.cases
  TestSupport.Conjunction.Cases.cases
  TestSupport.Conjunction.AccuracyCases.cases
  TestSupport.Conjunction.AdaptiveCases.cases
  TestSupport.Sgp4.Cases.cases
  TestSupport.Numerics.FunctionCases.cases
  Verified.Examples.TreeCopy.cases
  Verified.Examples.TreeCore.cases
  Verified.Examples.Lists.cases
  Verified.Examples.Signed.cases
  Verified.Examples.Composition.cases
  Verified.Examples.ScalarComposition.cases
  Verified.Examples.Relocation.cases
  Verified.Examples.WgslCases.runCases false
  Demos.Gpt32.VerifiedCases.runCases .wasm
  Verified.Examples.ListRecursion.cases
  Verified.Examples.ListLoops.cases
  Verified.Examples.ListTail.cases
  Verified.Examples.RecursiveTypes.cases
  Verified.Examples.TaggedTypes.cases
  Verified.Examples.HeapSums.cases
  Verified.Examples.TypedTrees.cases
  for n in ([0, 1, 2, 7, 999, 1000, 1024, 4096] : List UInt64) do
    for acc in [(0 : UInt64), 18446744073709551615] do
      IO.println s!"tailconditions|boolCount|i64|i64:{n} i64:{acc}|\
        {TailConditions.boolCount n acc}|0|0"
      IO.println s!"tailconditions|neCount|i64|i64:{n} i64:{acc}|\
        {TailConditions.neCount n acc}|0|0"
      IO.println s!"tailconditions|diteCount|i64|i64:{n} i64:{acc}|\
        {TailConditions.diteCount n acc}|0|0"
    let (word, value) := TailConditions.tupleCount n (7, -2.5)
    IO.println s!"tailconditions|tupleCount|list:i64,f64|i64:{n} i64:7 {floatArg (-2.5)}|\
      {word} {value.toBits}|0|0"
    let xs := (List.range n.toNat).toArray.map fun i => UInt64.ofNat (3 * i + 1)
    IO.println s!"tailconditions|pairRead|i64|i64:{n} {arrayArg xs} i64:7|\
      {TailConditions.pairRead n (xs, 7)}|1|1"
    IO.println s!"tailconditions|recordRead|i64|i64:{n} {arrayArg xs} i64:7|\
      {TailConditions.recordRead n ⟨xs, 7⟩}|1|1"
  for n in ([0, 1, 2, 7, 999, 1000, 1024, 4096] : List UInt64) do
    for acc in [(0 : UInt64), 18446744073709551615] do
      IO.println s!"tail|tailCount|i64|i64:{n} i64:{acc}|{TailReflection.tailCount n acc}|0|0"
    IO.println s!"tail|callsTail|i64|i64:{n} i64:7|{Tail.callsTail n 7}|0|0"
    IO.println s!"tail|guardLoop|i64|i64:{n} i64:7|{Tail.guardLoop n 7}|0|0"
    let left := #[1, 2, 3]
    let right := #[9, 8]
    IO.println s!"tail|rotate|array-u64|i64:{n} {arrayArg left} {arrayArg right}|\
      {arrayOut (Tail.rotate n left right)}|1|2"
    IO.println s!"tail|replace|array-u64|i64:{n} {arrayArg left}|\
      {arrayOut (Tail.replace n left)}|1|{n.toNat + 1}"
    let weights := (List.range (n.toNat + 1)).toArray.map fun i => UInt64.ofNat (3 * i + 1)
    for xs in [#[], left] do
      IO.println s!"tail|tailGrow|array-u64|{arrayArg weights} i64:{n} {arrayArg xs}|\
        {arrayOut (TailReflection.tailGrow weights n xs)}|2|32"
    IO.println s!"tail|sharedSeed|array-u64|i64:{n} {arrayArg weights}|\
      {arrayOut (Tail.sharedSeed n weights)}|2|32"
    let seed : Array TailReflection.Entry := #[⟨7, -2.5⟩]
    let entryWords := fun xs : Array TailReflection.Entry =>
      xs.flatMap fun e => #[e.key, e.value.toBits]
    IO.println s!"tail|tailEntries|array-u64|i64:{n} {arrayArg (entryWords seed)}|\
      {arrayOut (entryWords (TailReflection.tailEntries n seed))}|1|32"
    for f in [0.0, -0.0, 1.0 / 0.0, 0.0 / 0.0] do
      let (word, value) := TailReflection.tailScalarPair n (7, f)
      IO.println s!"tail|tailScalarPair|list:i64,f64|i64:{n} i64:7 {floatArg f}|\
        {word} {value.toBits}|0|0"
  for (n, xs, weights) in [(3, #[9], #[]), (3, #[], #[7])] do
    IO.println s!"tail|tailGrow|array-u64|{arrayArg weights} i64:{n} {arrayArg xs}|\
      {arrayOut (TailReflection.tailGrow weights n xs)}|2|32"
  IO.println s!"tail|guardedCount|i64|i64:999|{Tail.guardedCount 999}|0|0"
  IO.println "tail|guardedCount|i64|i64:1000|trap"
  for (n, xs, weights) in tailCoreCases do
    IO.println s!"tailcore|grow|array-u64|i64:{n} {arrayArg xs} {arrayArg weights}|\
      {arrayOut (TailCore.growNative n xs weights)}|2|32"
  for xs in arrays do
    for seed in [(0 : UInt64), 7, 18446744073709551615] do
      IO.println s!"fold|words|i64|{arrayArg xs} i64:{seed}|{Fold.words xs seed}|1|1"
    IO.println s!"fold|calls|i64|{arrayArg xs}|{Fold.calls xs}|1|1"
    let (sum, ys) := Fold.pair xs
    let bound := 3 + Nat.log2 (xs.size + 1)
    IO.println s!"fold|pair|list:i64,array-u64|{arrayArg xs}|{sum} {arrayOut ys}|2|{bound}"
    IO.println s!"fold|selfSeed|array-u64|{arrayArg xs}|{arrayOut (Fold.selfSeed xs)}|2|{bound}"
    for seed in arrays do
      IO.println s!"fold|owned|array-u64|{arrayArg xs} {arrayArg seed}|\
        {arrayOut (Fold.owned xs seed)}|2|{bound}"
  for xs in floatArrays do
    for seed in someFloats do
      IO.println s!"fold|floats|f64|{floatArrayArg xs} {floatArg seed}|\
        {(Fold.floats xs seed).toBits}|1|1"
  for n in [(0 : UInt64), 1, 3, 8] do
    let xs := LeanExe.build n fun i => i % 5
    IO.println s!"fold|nested|i64|{arrayArg xs}|{Fold.nested xs}|1|10"
    let es : Array Fold.Entry := LeanExe.build n fun i => ⟨i, i.toFloat, i % 2 == 0⟩
    let ws := es.flatMap fun e => #[e.key, e.price.toBits, if e.active then 1 else 0]
    let r := Fold.records es
    IO.println s!"fold|records|list:i64,f64,i64|{arrayArg ws}|\
      {r.key} {r.price.toBits} {bit r.active}|1|1"
  for xs in [#[], #[0], #[1, 2, 3], #[998]] do
    IO.println s!"fold|recursiveCalls|i64|{arrayArg xs}|{Fold.recursiveCalls xs}|1|1"
  IO.println "fold|recursiveCalls|i64|array-u64:999|trap"
  for a in [false, true] do
    for b in [false, true] do
      let args := s!"{boolArg a} {boolArg b}"
      IO.println s!"frontend|boolEq|i64|{args}|{bit (Frontend.boolEq a b)}"
      IO.println s!"frontend|boolNe|i64|{args}|{bit (Frontend.boolNe a b)}"
      IO.println s!"frontend|boolDecide|i64|{args}|{bit (Frontend.boolDecide a b)}"
      IO.println s!"frontend|boolIf|i64|{args}|{Frontend.boolIf a b}"
      IO.println s!"frontend|boolIfNe|i64|{args}|{Frontend.boolIfNe a b}"
      let r := Frontend.boolRecord a b
      IO.println s!"frontend|boolRecord|list:i64,f64,i64|{args}|\
        {r.key} {r.price.toBits} {bit r.active}|0|0"
      let rs := (Frontend.boolRecords a b).flatMap fun e =>
        #[e.key, e.price.toBits, if e.active then 1 else 0]
      IO.println s!"frontend|boolRecords|array-u64|{args}|{arrayOut rs}|1|1"
      for xs in arrays do
        IO.println s!"frontend|boolCalls|i64|{arrayArg xs} {args}|\
          {bit (Frontend.boolCalls xs a b)}|0|4"
  IO.println s!"frontend|emptyWords|array-u64||{arrayOut Frontend.emptyWords}|1|1"
  IO.println s!"frontend|emptyFloats|array-u64||{floatArrayOut Frontend.emptyFloats}|1|1"
  for n in [(0 : UInt64), 1, 3] do
    let (status, xs) := Frontend.entries n
    let ws := xs.flatMap fun e => #[e.key, e.price.toBits, if e.active then 1 else 0]
    IO.println s!"frontend|entries|list:i64,array-u64|i64:{n}|{status} {arrayOut ws}|1|1"
  for x in words do
    IO.println s!"frontend|inlineScalar|i64|i64:{x}|{Frontend.inlineScalar x}"
    IO.println s!"frontend|listedCall|i64|i64:{x}|{Frontend.listedCall x}"
  for n in counts do
    IO.println s!"frontend|inlineLoop|i64|i64:{n}|{Frontend.inlineLoop n}"
  for xs in arrays do
    let positions := ([(0 : UInt64), 1, xs.size.toUInt64, (xs.size + 1).toUInt64,
      18446744073709551615]).eraseDups
    for i in positions do
      let a := arrayArg xs
      IO.println s!"frontend|setDirect|array-u64|{a} i64:{i} i64:9|\
        {arrayOut (Frontend.setDirect xs i 9)}|1|1"
      IO.println s!"frontend|insertDirect|array-u64|{a} i64:{i} i64:9|\
        {arrayOut (Frontend.insertDirect xs i 9)}|1|2"
      IO.println s!"frontend|insertChecked|array-u64|{a} i64:{i} i64:9|\
        {arrayOut (Frontend.insertChecked xs i 9)}|1|2"
      IO.println s!"frontend|insertFresh|array-u64|{a} i64:{i} i64:9|\
        {arrayOut (Frontend.insertFresh xs i 9)}|1|3"
      let (inserted, original) := Frontend.insertBorrowed xs i 9
      IO.println s!"frontend|insertBorrowed|list:array-u64,array-u64|{a} i64:{i} i64:9|\
        {arrayOut inserted} {arrayOut original}|2|3"
      let (readInserted, length) := Frontend.insertRead xs i 9
      IO.println s!"frontend|insertRead|list:array-u64,i64|{a} i64:{i} i64:9|\
        {arrayOut readInserted} {length}|2|2"
      let fs := xs.map UInt64.toFloat
      IO.println s!"frontend|insertFloat|array-u64|{floatArrayArg fs} i64:{i} {floatArg (-2.5)}|\
        {floatArrayOut (Frontend.insertFloat fs i (-2.5))}|1|2"
      let rs := xs.map fun key => Frontend.Entry.mk key key.toFloat (key % 2 == 0)
      let ws := rs.flatMap fun r => #[r.key, r.price.toBits, if r.active then 1 else 0]
      let result := (Frontend.insertRecord rs i 9).flatMap fun r =>
        #[r.key, r.price.toBits, if r.active then 1 else 0]
      IO.println s!"frontend|insertRecord|array-u64|{arrayArg ws} i64:{i} i64:9|\
        {arrayOut result}|1|2"
      IO.println s!"frontend|eraseDirect|array-u64|{a} i64:{i}|\
        {arrayOut (Frontend.eraseDirect xs i)}|1|1"
      IO.println s!"frontend|inlineArray|array-u64|{a} i64:{i} i64:9|\
        {arrayOut (Frontend.inlineArray xs i 9)}|1|2"
  for (a, b, c) in polyCases do
    IO.println s!"poly|poly|i64|i64:{a} i64:{b} i64:{c}|{Poly.poly a b c}"
  for (a, b, c) in mixCases do
    IO.println s!"mix|mix|i64|i64:{a} i64:{b} i64:{c}|{Mix.mix a b c}"
  for (a, b) in letsCases do
    IO.println s!"lets|scramble|i64|i64:{a} i64:{b}|{Lets.scramble a b}"
  for x in words ++ [99, 100, 101] do
    IO.println s!"calls|sq|i64|i64:{x}|{Calls.sq x}"
    IO.println s!"calls|small|i64|i64:{x}|{if Calls.small x then 1 else 0}"
  for (a, b, c) in selectCases ++ [(99, 7, 3), (100, 7, 3), (5, 3, 7)] do
    IO.println s!"calls|sumSq|i64|i64:{a} i64:{b}|{Calls.sumSq a b}"
    IO.println s!"calls|pick|i64|i64:{a} i64:{b} i64:{c}|{Calls.pick a b c}"
  for (a, b, c) in selectCases do
    let (q, r) := Pairs.divMod a b
    IO.println s!"pairs|divMod|list:i64,i64|i64:{a} i64:{b}|{q} {r}"
    let (x, y) := Pairs.swapAdd (a, b)
    IO.println s!"pairs|swapAdd|list:i64,i64|i64:{a} i64:{b}|{x} {y}"
    IO.println s!"pairs|sumPair|i64|i64:{a} i64:{b}|{Pairs.sumPair (a, b)}"
    let (lo, hi) := Pairs.minMax a b
    IO.println s!"pairs|minMax|list:i64,i64|i64:{a} i64:{b}|{lo} {hi}"
    IO.println s!"pairs|spread|i64|i64:{a} i64:{b} i64:{c}|{Pairs.spread a b c}"
    let ((n1, n2), n3) := Pairs.nested a b
    let n2w := if n2 then 1 else 0
    IO.println s!"pairs|nested|list:i64,i64,i64|i64:{a} i64:{b}|{n1} {n2w} {n3}"
    for flag in [false, true] do
      let f := if flag then 1 else 0
      IO.println s!"pairs|unnest|i64|i64:{a} i64:{f} i64:{b}|{Pairs.unnest ((a, flag), b)}"
    let (t1, t2, t3) := Pairs.triple a
    IO.println s!"pairs|triple|list:i64,i64,i64|i64:{a}|{t1} {t2} {t3}"
    IO.println s!"pairs|sumTriple|i64|i64:{a}|{Pairs.sumTriple a}"
    IO.println s!"pairs|leftNested|i64|i64:{a} i64:{b}|{Pairs.leftNested a b}"
    IO.println s!"pairs|skipMiddle|i64|i64:{a}|{Pairs.skipMiddle a}"
    IO.println s!"pairs|keepPair|i64|i64:{a}|{Pairs.keepPair a}"
    IO.println s!"pairs|literalTwice|i64|i64:{a} i64:{b}|{Pairs.literalTwice a b}"
    IO.println s!"pairs|literalCall|i64|i64:{a} i64:{b}|{Pairs.literalCall a b}"
  for xs in arrays do
    IO.println s!"pairs|sizesOf|i64|{arrayArg xs}|{Pairs.sizesOf xs}"
  for (a, b, c) in selectCases do
    IO.println s!"select|median|i64|i64:{a} i64:{b} i64:{c}|{Select.median a b c}"
    IO.println s!"select|inBand|i64|i64:{a} i64:{b} i64:{c}|{if Select.inBand a b c then 1 else 0}"
    IO.println s!"select|clamp|i64|i64:{a} i64:{b} i64:{c}|{Select.clamp a b c}"
    for flag in [false, true] do
      let f := if flag then 1 else 0
      IO.println s!"select|pickNe|i64|i64:{a} i64:{b} i64:{f}|{Select.pickNe a b flag}"
  for n in counts do
    IO.println s!"loops|triangle|i64|i64:{n}|{Loops.triangle n}"
    IO.println s!"loops|fib|i64|i64:{n}|{Loops.fib n}"
    for x in words do
      IO.println s!"loops|power|i64|i64:{x} i64:{n}|{Loops.power x n}"
      IO.println s!"loops|collatz|i64|i64:{x} i64:{n}|{Loops.collatz x n}"
      let (found, seen) := Loops.firstAbove x n
      let seenWord := if seen then 1 else 0
      IO.println s!"loops|firstAbove|list:i64,i64|i64:{x} i64:{n}|{found} {seenWord}"
  for n in counts.filter (· ≤ 100) do
    for x in [0, 1, 2, 3, 18446744073709551615] do
      IO.println s!"loops|sumPowers|i64|i64:{x} i64:{n}|{Loops.sumPowers x n}"
  for n in [0, 1, 3, 10, 50] do
    for k in [0, 1, 3, 10, 50] do
      IO.println s!"loops|grid|i64|i64:{n} i64:{k}|{Loops.grid n k}"
  for xs in arrays do
    IO.println s!"arrays|sum|i64|{arrayArg xs}|{Arrays.sum xs}"
    for key in [0, 1, 2, 5, 255] do
      IO.println s!"arrays|count|i64|{arrayArg xs} i64:{key}|{Arrays.count xs key}"
    for limit in [0, 2, 50, 255, 18446744073709551615] do
      let (found, seen) := Arrays.firstAbove xs limit
      let seenWord := if seen then 1 else 0
      IO.println s!"arrays|firstAbove|list:i64,i64|{arrayArg xs} i64:{limit}|{found} {seenWord}"
    for i in [0, 1, 2, 3, 11, 99, 100, 18446744073709551615] do
      IO.println s!"arrays|at3|i64|{arrayArg xs} i64:{i}|{Arrays.at3 xs i}"
    for ys in arrays do
      IO.println s!"arrays|dot|i64|{arrayArg xs} {arrayArg ys}|{Arrays.dot xs ys}"
      IO.println s!"arrays|sumBoth|i64|{arrayArg xs} {arrayArg ys}|{Arrays.sumBoth (xs, ys)}"
      IO.println s!"arrays|larger|i64|{arrayArg xs} {arrayArg ys}|{Arrays.larger xs ys}"
  for xs in arrays do
    let a := arrayArg xs
    IO.println s!"owned|copy|array-u64|{a}|{arrayOut (Owned.copy xs)}|1"
    let (t1, t2) := Owned.twice xs
    IO.println s!"owned|twice|list:array-u64,array-u64|{a}|{arrayOut t1} {arrayOut t2}|2"
    let (w, n) := Owned.withSize xs
    IO.println s!"owned|withSize|list:array-u64,i64|{a}|{arrayOut w} {n}|2"
    IO.println s!"owned|sizeOfCopy|i64|{a}|{Owned.sizeOfCopy xs}|0"
    IO.println s!"owned|sumCopy|i64|{a}|{Owned.sumCopy xs}|0"
    IO.println s!"owned|unused|i64|{a}|{Owned.unused xs}|0"
    IO.println s!"owned|moved|array-u64|{a}|{arrayOut (Owned.moved xs)}|1"
    for b in [false, true] do
      IO.println s!"owned|branch|i64|{boolArg b} {a}|{Owned.branch b xs}|0"
    for n in [0, 1, 2, 3, 10] do
      IO.println s!"owned|grow|array-u64|{a} i64:{n}|{arrayOut (Owned.grow xs n)}|1"
    for ys in arrays do
      let c := arrayArg ys
      for b in [false, true] do
        IO.println s!"owned|pick|array-u64|{boolArg b} {a} {c}|{arrayOut (Owned.pick b xs ys)}|1"
      let (s1, s2) := Owned.swap xs ys
      IO.println s!"owned|swap|list:array-u64,array-u64|{a} {c}|{arrayOut s1} {arrayOut s2}|2"
  for n in [0, 1, 5, 100] do
    IO.println s!"owned|squares|array-u64|i64:{n}|{arrayOut (Owned.squares n)}|1"
    IO.println s!"owned|sumSquares|i64|i64:{n}|{Owned.sumSquares n}|0"
  for n in [0, 1, 4, 20] do
    IO.println s!"owned|rowSums|array-u64|i64:{n}|{arrayOut (Owned.rowSums n)}|1"
  -- An array of `2 ^ 29` words does not fit in 32-bit memory, so the module traps; native Lean
  -- does not compute it.
  IO.println "owned|squares|array-u64|i64:536870912|trap"
  for xs in arrays do
    let a := arrayArg xs
    IO.println s!"owned|bothSides|array-u64|{a}|{arrayOut (Owned.bothSides xs)}|1"
    for k in [0, 3] do
      IO.println s!"owned|scaled|array-u64|{a} i64:{k}|{arrayOut (Owned.scaled xs k)}|2"
    for n in [0, 3] do
      IO.println s!"owned|onlyInside|array-u64|{a} i64:{n}|{arrayOut (Owned.onlyInside xs n)}|1"
  let positions : List UInt64 := [0, 1, 2, 4, 100, 9223372036854775808, 18446744073709551615]
  for xs in arrays do
    let a := arrayArg xs
    IO.println s!"updates|swapEnds|array-u64|{a}|{arrayOut (Updates.swapEnds xs)}|2|3"
    for b in [0, 1, 3, 16] do
      let h := arrayOut (Updates.histogram xs b)
      IO.println s!"updates|histogram|array-u64|{a} i64:{b}|{h}|2|2"
    for i in positions do
      let u := arrayOut (Updates.setParam xs i 77)
      IO.println s!"updates|setParam|array-u64|{a} i64:{i} i64:77|{u}|1|1"
  for n in [0, 1, 3, 10] do
    for i in positions do
      let u := arrayOut (Updates.setBuilt n i 5)
      IO.println s!"updates|setBuilt|array-u64|i64:{n} i64:{i} i64:5|{u}|1|1"
      let (k1, k2) := Updates.keepBoth n i 5
      let kinds := "list:array-u64,array-u64"
      IO.println s!"updates|keepBoth|{kinds}|i64:{n} i64:{i} i64:5|{arrayOut k1} {arrayOut k2}|2|2"
  -- Growth by doubling: a loop of `n` pushes allocates at most `2 + log₂ (n + 1)` blocks.
  let counts : List UInt64 := [0, 1, 2, 3, 7, 8, 64, 65, 1000]
  for n in counts do
    let bound := 2 + Nat.log2 (n.toNat + 1)
    IO.println s!"grow|evens|array-u64|i64:{n}|{arrayOut (Grow.evens n)}|1|{bound}"
    IO.println s!"grow|pushBuilt|array-u64|i64:{n} i64:9|{arrayOut (Grow.pushBuilt n 9)}|1|2"
    let two := arrayOut (Grow.pushTwo n 5 6)
    IO.println s!"grow|pushTwo|array-u64|i64:{n} i64:5 i64:6|{two}|1|3"
    IO.println s!"grow|pushSize|array-u64|i64:{n}|{arrayOut (Grow.pushSize n)}|1|2"
    let (k1, k2) := Grow.pushKeep n 4
    let kinds := "list:array-u64,array-u64"
    IO.println s!"grow|pushKeep|{kinds}|i64:{n} i64:4|{arrayOut k1} {arrayOut k2}|2|2"
    IO.println s!"grow|appendSelfOwned|array-u64|i64:{n}|{arrayOut (Grow.appendSelfOwned n)}|1|2"
  for xs in arrays do
    let a := arrayArg xs
    IO.println s!"grow|pushParam|array-u64|{a} i64:3|{arrayOut (Grow.pushParam xs 3)}|1|2"
    IO.println s!"grow|appendSelf|array-u64|{a}|{arrayOut (Grow.appendSelf xs)}|2|2"
    for n in [0, 1, 5] do
      let r := arrayOut (Grow.appendOwnedRight xs n)
      IO.println s!"grow|appendOwnedRight|array-u64|{a} i64:{n}|{r}|1|3"
      let b := arrayOut (Grow.appendBuilt n xs)
      IO.println s!"grow|appendBuilt|array-u64|i64:{n} {a}|{b}|2|3"
      let room := arrayOut (Grow.appendRoom n xs)
      IO.println s!"grow|appendRoom|array-u64|i64:{n} {a}|{room}|2|4"
    for n in [0, 1, 3, 20] do
      let bound := 4 + Nat.log2 (n.toNat * xs.size + 1)
      let r := arrayOut (Grow.repeated xs n)
      IO.println s!"grow|repeated|array-u64|{a} i64:{n}|{r}|2|{bound}"
    for ys in arrays do
      let r := arrayOut (Grow.appendParams xs ys)
      IO.println s!"grow|appendParams|array-u64|{a} {arrayArg ys}|{r}|2|3"
  for xs in arrays do
    let a := arrayArg xs
    IO.println s!"modes|same|array-u64|{a}|{arrayOut (Modes.same xs)}|1|1"
    let (c, w) := Modes.withCount xs
    IO.println s!"modes|withCount|list:i64,array-u64|{a}|{c} {arrayOut w}|1|1"
    for i in [0, 1, 5, 18446744073709551615] do
      IO.println s!"modes|bump|array-u64|{a} i64:{i}|{arrayOut (Modes.bump xs i)}|1|1"
    IO.println s!"modes|bumpFirst|array-u64|{a}|{arrayOut (Modes.bumpFirst xs)}|1|1"
    IO.println s!"modes|bumpTwice|array-u64|{a}|{arrayOut (Modes.bumpTwice xs)}|1|1"
    IO.println s!"modes|bumpLast|array-u64|{a}|{arrayOut (Modes.bumpLast xs)}|1|1"
    IO.println s!"modes|bumpAll|array-u64|{a}|{arrayOut (Modes.bumpAll xs)}|1|1"
    IO.println s!"modes|addSelf|array-u64|{a}|{arrayOut (Modes.addSelf xs)}|2|2"
    let (s, p) := Modes.pairArg xs
    IO.println s!"modes|pairArg|list:i64,array-u64|{a}|{s} {arrayOut p}|1|1"
    let (t1, t2) := Modes.twoSame xs
    let kinds := "list:array-u64,array-u64"
    IO.println s!"modes|twoSame|{kinds}|{a}|{arrayOut t1} {arrayOut t2}|3|3"
    let (k1, k2) := Modes.bumpKeep xs
    IO.println s!"modes|bumpKeep|{kinds}|{a}|{arrayOut k1} {arrayOut k2}|2|2"
    IO.println s!"byhand|dropArg|i64|{a} i64:7|7|0|1"
    IO.println s!"byhand|sizeOwned|i64|{a}|{xs.size}|0|1"
    for k in ([0, 7, 18446744073709551615] : List UInt64) do
      let pushed := arrayOut (OwnedTuples.pushPair (xs, k))
      IO.println s!"ownedtuples|pushPair|array-u64|{a} i64:{k}|{pushed}|1|2"
      IO.println s!"ownedtuples|countPair|i64|{a} i64:{k}|{OwnedTuples.countPair (xs, k)}|0|1"
    for ys in arrays do
      let c := arrayArg ys
      let (s1, s2) := Modes.swapPair (xs, ys)
      IO.println s!"modes|swapPair|{kinds}|{a} {c}|{arrayOut s1} {arrayOut s2}|2|2"
      let (b1, b2) := Modes.both xs ys
      IO.println s!"modes|both|{kinds}|{a} {c}|{arrayOut b1} {arrayOut b2}|2|2"
  for m in modesManifests do
    IO.println s!"modes|parse|array-u64|bytes:{HeapSums.hex m}|{arrayOut (Modes.parse m)}|2|\
      {5 + Nat.log2 (m.data.size + 1)}"
  for s in sumShapes do
    for n in ([0, 1, 2, 17, 1000] : List UInt64) do
      IO.println s!"sums|spin|list:i64,f64,i64,i64|i64:{n} {sumShapeArg s}|\
        {sumShapeOut (Sums.spin n s)}|0|0"
  for xs in [#[], #[_root_.Examples.Shape.Shape.point], sumShapes.toArray] do
    let a := arrayArg (sumShapeWords xs)
    IO.println s!"sums|areaSum|f64|{a}|{(Sums.areaSum xs).toBits}|1|1"
    for i in [0, 1, xs.size.toUInt64, 18446744073709551615] do
      IO.println s!"sums|read|list:i64,f64,i64,i64|{a} i64:{i}|{sumShapeOut (Sums.read xs i)}|1|1"
    for s in sumShapes do
      IO.println s!"sums|push|array-u64|{a} {sumShapeArg s}|\
        {arrayOut (sumShapeWords (Sums.push xs s))}|1|2"
      for i in [0, 1, xs.size.toUInt64, 18446744073709551615] do
        IO.println s!"sums|replace|array-u64|{a} i64:{i} {sumShapeArg s}|\
          {arrayOut (sumShapeWords (Sums.replace xs i s))}|1|1"
  let packets := Sums.Packet.empty :: words.map Sums.Packet.word ++
    floats32.flatMap fun x => [Sums.Packet.value x .raw, .value x .rounded]
  for p in packets do
    let a := sumPacketArg p
    IO.println s!"sums|packetRead|f32|{a}|{(Sums.packetRead p).toBits}|0|0"
    IO.println s!"sums|packetTurn|list:i64,f32,i64,i64|{a}|{sumPacketOut (Sums.packetTurn p)}|0|0"
    IO.println s!"sums|packetDefault|i64|{a}|{Sums.packetDefault p}|0|0"
  for k in ([0, 1, 2, 18446744073709551615] : List UInt64) do
    for x in [(0 : Float32), -1.5, Float32.ofBits 0x7fc00000] do
      for w in ([0, 7, 18446744073709551615] : List UInt64) do
        IO.println s!"sums|packetMake|list:i64,f32,i64,i64|i64:{k} {float32Arg x} i64:{w}|\
          {sumPacketOut (Sums.packetMake k x w)}|0|0"
  for tag in ([0, 1, 2, 3, 4, 5, 6, 18446744073709551615] : List UInt64) do
    IO.println s!"floats32|literal|f32|i64:{tag}|{(Floats32.literal tag).toBits}|0|0"
  for w in ([0, 1, 16777215, 16777216, 16777217, 16777219, 0x7fffffff, 0x80000000,
      0xffffffff, 0x100000001, 0x7f800001, 0xffc00001, 0xffffffffffffffff] : List UInt64) do
    IO.println s!"floats32|convert|f32|i64:{w}|{(Floats32.convert w).toBits}|0|0"
    IO.println s!"floats32|ofBits|f32|i64:{w}|{(Floats32.ofBits w).toBits}|0|0"
    IO.println s!"floats32|signedConvert|f32|i64:{w}|{(Floats32.signedConvert w).toBits}|0|0"
    IO.println s!"floats32|roundTrip|i64|i64:{w}|{Floats32.roundTrip w}|0|0"
  for x in floats32 ++ [-2.5, -1.5, -0.5, 0.5, 1.5, 2.5, 3.5,
      2147483520, 2147483648, -2147483648, -2147483904, 18446744073709551616] do
    let a := float32Arg x
    IO.println s!"floats32|nearest|f32|{a}|{(Floats32.nearest x).toBits}|0|0"
    IO.println s!"floats32|truncate|i64|{a}|{Floats32.truncate x}|0|0"
    IO.println s!"floats32|signedTruncate|i64|{a}|{Floats32.signedTruncate x}|0|0"
  for n in ([0, 1, 7, 999] : List UInt64) do
    IO.println s!"floats32|guarded|f32|i64:{n} f32:1065353216|\
      {(Floats32.guarded n 1).toBits}|0|0"
    let (a, b, c) := Floats32.deep n 1.25 (-2.5)
    IO.println s!"floats32|deep|list:f32,f64,i64|i64:{n} f32:1067450368 f64:13836183955189006336|\
      {a.toBits} {b.toBits} {c}|0|0"
  IO.println "floats32|guarded|f32|i64:1000 f32:1065353216|trap"
  IO.println "floats32|deep|list:f32,f64,i64|i64:1000 f32:1067450368 f64:13836183955189006336|trap"
  for x in floats32 do
    let a := float32Arg x
    IO.println s!"floats32|identity|f32|{a}|{(Floats32.identity x).toBits}|0|0"
    IO.println s!"floats32|negate|f32|{a}|{(Floats32.negate x).toBits}|0|0"
    IO.println s!"floats32|absolute|f32|{a}|{(Floats32.absolute x).toBits}|0|0"
    IO.println s!"floats32|bits|i64|{a}|{Floats32.bits x}|0|0"
    for y in floats32 do
      let args := s!"{a} {float32Arg y}"
      IO.println s!"floats32|least|f32|{args}|{(Floats32.least x y).toBits}|0|0"
      IO.println s!"floats32|most|f32|{args}|{(Floats32.most x y).toBits}|0|0"
      for z in [(0 : Float32), 1.5] do
        let triple := s!"{args} {float32Arg z}"
        IO.println s!"floats32|arithmetic|f32|{triple}|{(Floats32.arithmetic x y z).toBits}|0|0"
        IO.println s!"floats32|hypot|f32|{triple}|{(Floats32.hypot x y z).toBits}|0|0"
        IO.println s!"floats32|piecewise|f32|{triple}|{(Floats32.piecewise x y z).toBits}|0|0"
        IO.println s!"floats32|inBand|i64|{triple}|{bit (Floats32.inBand x y z)}|0|0"
        IO.println s!"floats32|clamp|f32|{triple}|{(Floats32.clamp x y z).toBits}|0|0"
    for y in [(0.0 : Float), -3.25] do
      let (f, value, word) := Floats32.mixed x y 18446744073709551615
      IO.println s!"floats32|mixed|list:f64,f32,i64|{a} {floatArg y} \
        i64:18446744073709551615|{f.toBits} {value.toBits} {word}|0|0"
    for n in ([0, 1, 2, 7, 1024, 4096] : List UInt64) do
      IO.println s!"floats32|count|f32|i64:{n} {a}|{(Floats32.count n x).toBits}|0|0"
      IO.println s!"floats32|tailSign|f32|i64:{n} {a}|{(Floats32.tailSign n x).toBits}|0|0"
      IO.println s!"floats32|indexSum|f32|i64:{n} {a}|{(Floats32.indexSum n x).toBits}|0|0"
    for n in ([0, 1, 7, 64] : List UInt64) do
      IO.println s!"floats32|build|array-u64|i64:{n} {a}|\
        {arrayOut (float32Words (Floats32.build n x))}|1|1"
    let pairs : Array Floats32.PairValue := #[⟨x, -2.5⟩, ⟨x, 1.0⟩]
    let pairWords := (pairs.toList.flatMap fun p => [p.lo.toBits.toUInt64, p.hi.toBits]).toArray
    for i in ([0, 1, 2, 18446744073709551615] : List UInt64) do
      let pair := Floats32.paired pairs i
      IO.println s!"floats32|paired|list:f32,f64|{arrayArg pairWords} i64:{i}|\
        {pair.lo.toBits} {pair.hi.toBits}|1|1"
  for xs in float32Arrays do
    let a := arrayArg (float32Words xs)
    IO.println s!"floats32|same|array-u64|{a}|{arrayOut (float32Words (Floats32.same xs))}|1|1"
    let (first, second) := Floats32.duplicate xs
    IO.println s!"floats32|duplicate|list:array-u64,array-u64|{a}|\
      {arrayOut (float32Words first)} {arrayOut (float32Words second)}|2|2"
    IO.println s!"floats32|collect|array-u64|{a}|\
      {arrayOut (float32Words (Floats32.collect xs))}|2"
    for seed in [(0 : Float32), -1.25] do
      IO.println s!"floats32|total|f32|{a} {float32Arg seed}|\
        {(Floats32.total xs seed).toBits}|1|1"
      let result := Floats32.affine xs seed 0.5
      IO.println s!"floats32|affine|array-u64|{a} {float32Arg seed} f32:1056964608|\
        {arrayOut (float32Words result)}|2|2"
    for i in [0, 1, xs.size.toUInt64, 18446744073709551615] do
      IO.println s!"floats32|read|f32|{a} i64:{i}|{(Floats32.read xs i).toBits}|1|1"
    for x in floats32 do
      let args := s!"{a} {float32Arg x}"
      IO.println s!"floats32|push|array-u64|{args}|\
        {arrayOut (float32Words (Floats32.push xs x))}|1|2"
      let (values, size) := Floats32.borrowedPush xs x
      IO.println s!"floats32|borrowedPush|list:array-u64,i64|{args}|\
        {arrayOut (float32Words values)} {size}|2|2"
    for i in [0, 1, xs.size.toUInt64, xs.size.toUInt64 + 1, 18446744073709551615] do
      for x in [Float32.ofBits 0, Float32.ofBits 0x7fc00000] do
        IO.println s!"floats32|replace|array-u64|{a} i64:{i} {float32Arg x}|\
          {arrayOut (float32Words (Floats32.replace xs i x))}|1|1"
  for x in floats do
    let a := floatArg x
    IO.println s!"floats|negate|f64|{a}|{(Floats.negate x).toBits}"
    for (lo, hi) in bands do
      let band := s!"{a} {floatArg lo} {floatArg hi}"
      IO.println s!"floats|piecewise|f64|{band}|{(Floats.piecewise x lo hi).toBits}"
      IO.println s!"floats|inBand|i64|{band}|{bit (Floats.inBand x lo hi)}"
      IO.println s!"floats|clamp|f64|{band}|{(Floats.clamp x lo hi).toBits}"
      IO.println s!"floats|hypot|f64|{band}|{(Floats.hypot x lo hi).toBits}"
  for a in someFloats do
    for b in someFloats do
      let ab := s!"{floatArg a} {floatArg b}"
      IO.println s!"floats|least|f64|{ab}|{(Floats.least a b).toBits}"
      IO.println s!"floats|most|f64|{ab}|{(Floats.most a b).toBits}"
      IO.println s!"floats|combined|f64|{ab}|{(Floats.combined a b).toBits}"
      for c in [0.0, -0.0, 0.0 / 0.0, 2.5] do
        IO.println s!"floats|minSum|f64|{ab} {floatArg c}|{(Floats.minSum a b c).toBits}"
  for n in counts do
    IO.println s!"floats|harmonic|f64|i64:{n}|{(Floats.harmonic n).toBits}"
    IO.println s!"floats|mean|f64|i64:{n}|{(Floats.mean n).toBits}"
  for x in floats ++ [0.0005, 0.9994, 1.8446744073709552e16, 1.8446744073709552e19, -0.5] do
    let a := floatArg x
    IO.println s!"floats|truncate|i64|{a}|{Floats.truncate x}"
    IO.println s!"floats|bits|i64|{a}|{Floats.bits x}"
    let (l1, l2) := Floats.literals x
    IO.println s!"floats|literals|list:f64,f64|{a}|{l1.toBits} {l2.toBits}"
    for k in [0, 1, 52, 1023] do
      IO.println s!"floats|scaleByPower|f64|{a} i64:{k}|{(Floats.scaleByPower x k).toBits}"
  for w in floatWords do
    IO.println s!"floats|ofBits|f64|i64:{w}|{(Floats.ofBits w).toBits}"
    IO.println s!"floats|roundTrip|i64|i64:{w}|{Floats.roundTrip w}"
  for x in someFloats do
    for xs in [#[], #[1, 2, 3]] do
      for (y, k) in [(2.0, 5), (0.0 / 0.0, 18446744073709551615), (-0.0, 0)] do
        for n in [0, 18446744073709551615] do
          let (r, m) := Floats.mixed n x xs (y, k)
          let args := s!"i64:{n} {floatArg x} {arrayArg xs} {floatArg y} i64:{k}"
          IO.println s!"floats|mixed|list:f64,i64|{args}|{r.toBits} {m}"
  for xs in floatArrays do
    let a := floatArrayArg xs
    IO.println s!"elements|total|f64|{a}|{(Elements.total xs).toBits}|1"
    IO.println s!"elements|largest|f64|{a}|{(Elements.largest xs).toBits}|1"
    IO.println s!"elements|negatives|array-u64|{a}|{boolArrayOut (Elements.negatives xs)}|2"
    for x in [0.0, -0.0, 2.5, 0.0 / 0.0] do
      let r := floatArrayOut (Elements.extend xs x)
      IO.println s!"elements|extend|array-u64|{a} {floatArg x}|{r}|2"
    for ys in floatArrays do
      let c := floatArrayArg ys
      IO.println s!"elements|dot|f64|{a} {c}|{(Elements.dot xs ys).toBits}|2"
      let r := floatArrayOut (Elements.axpy 2.0 xs ys)
      IO.println s!"elements|axpy|array-u64|{floatArg 2.0} {a} {c}|{r}|2|2"
    for bs in boolArrays do
      IO.println s!"elements|select|f64|{boolArrayArg bs} {a}|{(Elements.select bs xs).toBits}|2"
  for n in [0, 1, 5, 100] do
    for (x0, dx) in [(0.0, 1.0), (-1.5, 0.1), (1e300, 1e300)] do
      let g := floatArrayOut (Elements.grid n x0 dx)
      IO.println s!"elements|grid|array-u64|i64:{n} {floatArg x0} {floatArg dx}|{g}|1"
  for bs in boolArrays do
    let a := boolArrayArg bs
    IO.println s!"elements|countTrue|i64|{a}|{Elements.countTrue bs}|1"
    for b in [false, true] do
      let r := boolArrayOut (Elements.pushFlag bs b)
      IO.println s!"elements|pushFlag|array-u64|{a} {boolArg b}|{r}|1"
    for i in [0, 1, 2, 39, 40, 18446744073709551615] do
      IO.println s!"elements|flip|array-u64|{a} i64:{i}|{boolArrayOut (Elements.flip bs i)}|1|1"
  for n in [0, 1, 2, 10, 30] do
    IO.println s!"elements|sieve|array-u64|i64:{n}|{boolArrayOut (Elements.sieve n)}|1|1"
  -- `exp` over its whole range, at its thresholds, and at the special values.
  let expArgs := floats ++ [-746.0, -745.2, -740.0, -708.5, -708.3, -100.0, -1.0, -0.5, 1e-20,
    -1e-20, 0.5, 1.0, 2.0, 10.0, 100.0, 511.9, 512.0, 600.0, 709.7, 709.8, 710.0, 1023.0,
    1024.0] ++ (List.range 300).map fun i => -750.0 + i.toFloat * 4.9
  for x in expArgs do
    IO.println s!"exp|exp|f64|{floatArg x}|{(Library.Numerics.Float64.Exp.exp x).toBits}"
  -- `expm1` and `tanh` at the thresholds of the code, where `k` changes the form of `expm1`'s
  -- result, and over their ranges.
  let tanhArgs := floats ++ [1e-300, -1e-300, 1e-17, 3e-9, -3e-9, 0.2, 0.3466, -0.3466, 0.44,
    0.6, 1.0397, -1.0397, 1.5, -1.5, 5.0, 13.5, 14.5, 22.0, -22.0, 25.0, 38.8, 39.0, -38.9,
    -39.0, 40.0, 700.0, 709.4, 709.78, 709.79, -800.0] ++
    (List.range 200).map fun i => -45.0 + i.toFloat * 0.47
  for x in tanhArgs do
    IO.println s!"tanh|expm1|f64|{floatArg x}|{(Library.Numerics.Float64.Tanh.expm1 x).toBits}"
    IO.println s!"tanh|tanh|f64|{floatArg x}|{(Library.Numerics.Float64.Tanh.tanh x).toBits}"
  -- `log` near 1, at the ends of that path, over the exponents, at subnormals, and at the special
  -- values.
  let logArgs := floats ++ [0.9375, 0.93749999999999989, 1.0646972656249998, 1.064697265625,
    1.0000000000000002, 0.99999999999999989, 1e-310, 5e-324, 1e-300, 1e300, 1.7976931348623157e308,
    0.6875, 1.375, 2.0, 0.5, -2.0] ++
    (List.range 200).map fun i =>
      Float.ofBits (((UInt64.ofNat i * 10 + 13) <<< 52) + 0x8765432112345)
  for x in logArgs do
    IO.println s!"log|log|f64|{floatArg x}|{(Library.Numerics.Float64.Log.log x).toBits}"
  droneCases
  -- Constant tables, read in range and past the end, and an update of an owned array from one.
  for k in [0, 1, 3, 5, 7, 8, 100, 18446744073709551615] do
    IO.println s!"tables|square|i64|i64:{k}|{Tables.square k}"
    IO.println s!"tables|sum|i64|i64:{k}|{Tables.sum k}"
    for xs in arrays do
      let r := arrayOut (Tables.setSquare xs k)
      IO.println s!"tables|setSquare|array-u64|{arrayArg xs} i64:{k}|{r}|1|1"
  -- Insertions and removals, out of range as well.
  for xs in arrays do
    let a := arrayArg xs
    for i in [0, 1, 2, 5, 11, 12, 13, 99, 100, 101, 18446744073709551615] do
      let r := arrayOut (Insert.insertParam xs i 7)
      IO.println s!"insert|insertParam|array-u64|{a} i64:{i} i64:7|{r}|1|2"
      IO.println s!"insert|eraseParam|array-u64|{a} i64:{i}|{arrayOut (Insert.eraseParam xs i)}|1|1"
    let bound := 3 + Nat.log2 (xs.size + 1)
    IO.println s!"insert|sortInsert|array-u64|{a}|{arrayOut (Insert.sortInsert xs)}|2|{bound}"
    for v in [0, 1, 5, 255] do
      IO.println s!"insert|removeAll|array-u64|{a} i64:{v}|{arrayOut (Insert.removeAll xs v)}|1|1"
  for n in [0, 1, 3, 10] do
    for i in [0, 1, 2, 3, 9, 10, 11, 18446744073709551615] do
      let r := arrayOut (Insert.insertBuilt n i 7)
      IO.println s!"insert|insertBuilt|array-u64|i64:{n} i64:{i} i64:7|{r}|1|2"
      let r := arrayOut (Insert.eraseBuilt n i)
      IO.println s!"insert|eraseBuilt|array-u64|i64:{n} i64:{i}|{r}|1|1"
      let (k1, k2) := Insert.insertKeep n i 7
      let kinds := "list:array-u64,array-u64"
      IO.println s!"insert|insertKeep|{kinds}|i64:{n} i64:{i} i64:7|{arrayOut k1} {arrayOut k2}|2|2"
      let t := Insert.pointTotal n i 2.5 9
      IO.println s!"insert|pointTotal|i64|i64:{n} i64:{i} {floatArg 2.5} i64:9|{t}|0|2"
  for us in conservedArrays do
    let a := arrayArg (conservedWords us)
    let u : Records.Conserved := ⟨4.0, -0.0, 0.0 / 0.0⟩
    for i in [0, 1, 2, 3, 4, 10, 11, 18446744073709551615] do
      let r := arrayOut (conservedWords (Insert.insertConserved us i u))
      IO.println s!"insert|insertConserved|array-u64|{a} i64:{i} {conservedArg u}|{r}|1|2"
      let r := arrayOut (conservedWords (Insert.eraseConserved us i))
      IO.println s!"insert|eraseConserved|array-u64|{a} i64:{i}|{r}|1|1"
  -- The levels of a book side, in range and past the end, and command streams, the last with a
  -- trailing partial command, which the loop ignores.
  let two := "list:array-u64,array-u64"
  for (i, (p, s)) in (List.range levelBooks.length).zip levelBooks do
    let (ap, as) := (arrayArg p, arrayArg s)
    for k in [0, p.size / 2, p.size, p.size + 2].map UInt64.ofNat do
      let r := pairOut (Insert.insertLevel p s k 97 3)
      IO.println s!"insert|insertLevel|{two}|{ap} {as} i64:{k} i64:97 i64:3|{r}|2|4"
      IO.println s!"insert|removeLevel|{two}|{ap} {as} i64:{k}|{pairOut (Insert.removeLevel p s k)}|2|2"
      for kind in [0, 1, 2] do
        let r := pairOut (Insert.applyLevel p s kind k 97 3)
        IO.println s!"insert|applyLevel|{two}|{ap} {as} i64:{kind} i64:{k} i64:97 i64:3|{r}|2|4"
    for cs in [0, 1, 4, 13].map (levelCommands p · i) ++ [levelCommands p 2 i ++ #[0, 5, 9]] do
      let r := pairOut (Insert.runLevels p s cs)
      IO.println s!"insert|runLevels|{two}|{ap} {as} {arrayArg cs}|{r}|3"
  for n in [0, 1, 5, 100] do
    IO.println s!"tuples|points|array-u64|i64:{n}|{arrayOut (pointWords (Tuples.points n))}|1"
    IO.println s!"tuples|flags|array-u64|i64:{n}|{arrayOut (nestedWords (Tuples.flags n))}|1"
    for i in [0, 1, 4, 5, 18446744073709551615] do
      let fs := Tuples.flags n
      let a := arrayArg (nestedWords fs)
      IO.println s!"tuples|flagAt|i64|{a} i64:{i}|{bit (Tuples.flagAt fs i)}|1"
  for xs in pointArrays do
    let a := arrayArg (pointWords xs)
    IO.println s!"tuples|sumFirst|f64|{a}|{(Tuples.sumFirst xs).toBits}|1"
    IO.println s!"tuples|count|i64|{a}|{Tuples.count xs}|1"
    for i in [0, 1, 2, 9, 10, 18446744073709551615] do
      let r := arrayOut (pointWords (Tuples.bump xs i))
      IO.println s!"tuples|bump|array-u64|{a} i64:{i}|{r}|1|1"
    let r := arrayOut (pointWords (Tuples.pushPoint xs 2.5 9))
    IO.println s!"tuples|pushPoint|array-u64|{a} {floatArg 2.5} i64:9|{r}|1"
    for ys in pointArrays do
      let j := arrayOut (pointWords (Tuples.joined xs ys))
      IO.println s!"tuples|joined|array-u64|{a} {arrayArg (pointWords ys)}|{j}|2"
  let three := "list:f64,f64,f64"
  let cellKinds := "list:i64,f64,f64,f64,f64,i64"
  for c in conserveds do
    let a := conservedArg c
    IO.println s!"records|kinetic|f64|{a}|{(Records.kinetic c).toBits}"
    IO.println s!"records|reversed|{three}|{a}|{conservedOut (Records.reversed c)}"
    for x in [2.0, -0.5, 0.0 / 0.0] do
      IO.println s!"records|scale|{three}|{floatArg x} {a}|{conservedOut (Records.scale x c)}"
    for n in [0, 1, 5] do
      IO.println s!"records|repeated|{three}|i64:{n} {a}|{conservedOut (Records.repeated n c)}"
    for d in conserveds do
      let b := conservedArg d
      IO.println s!"records|add|{three}|{a} {b}|{conservedOut (Records.add c d)}"
      for f in [false, true] do
        let r := conservedOut (Records.pick f c d)
        IO.println s!"records|pick|{three}|{boolArg f} {a} {b}|{r}"
    for i in [0, 7, 18446744073709551615] do
      for p in [1.5, -1.0, -0.0, 0.0 / 0.0] do
        let cell := Records.mkCell i c p
        let args := s!"i64:{i} {a} {floatArg p}"
        IO.println s!"records|mkCell|{cellKinds}|{args}|{cellOut cell}"
        IO.println s!"records|cellEnergy|f64|{cellArg cell}|{(Records.cellEnergy cell).toBits}"
        let r := cellOut (Records.bumpIndex cell)
        IO.println s!"records|bumpIndex|{cellKinds}|{cellArg cell}|{r}"
        let (b, k) := Records.withCount cell
        IO.println s!"records|withCount|{cellKinds},i64|{cellArg cell}|{cellOut b} {k}"
  for n in [0, 1, 5, 100] do
    IO.println s!"grids|ramp|array-u64|i64:{n}|{arrayOut (conservedWords (Grids.ramp n))}|1"
    IO.println s!"grids|pairTotal|f64|i64:{n}|{(Grids.pairTotal n).toBits}|0"
  for us in conservedArrays do
    let a := arrayArg (conservedWords us)
    IO.println s!"grids|totalEnergy|f64|{a}|{(Grids.totalEnergy us).toBits}|1"
    for x in [2.0, -0.5] do
      let r := arrayOut (conservedWords (Grids.scaled x us))
      IO.println s!"grids|scaled|array-u64|{floatArg x} {a}|{r}|1|1"
    let (ws, t) := Grids.withTotal us
    let r := s!"{arrayOut (conservedWords ws)} {t.toBits}"
    IO.println s!"grids|withTotal|list:array-u64,f64|{a}|{r}|1|1"
    for vs in conservedArrays do
      let r := arrayOut (conservedWords (Grids.joined us vs))
      IO.println s!"grids|joined|array-u64|{a} {arrayArg (conservedWords vs)}|{r}|2"
    let grid := Grids.cells us
    let g := arrayArg (cellWords grid)
    IO.println s!"grids|cells|array-u64|{a}|{arrayOut (cellWords grid)}|2"
    IO.println s!"grids|allOk|i64|{g}|{bit (Grids.allOk grid)}|1"
    IO.println s!"grids|count|i64|{g}|{Grids.count grid}|1"
    for i in [0, 1, 2, 9, 10, 18446744073709551615] do
      IO.println s!"grids|density|f64|{g} i64:{i}|{(Grids.density grid i).toBits}|1"
    for p in [1.5, -1.0] do
      let r := arrayOut (cellWords (Grids.addCell grid ⟨1.0, 2.0, 3.0⟩ p))
      let args := s!"{g} {conservedArg ⟨1.0, 2.0, 3.0⟩} {floatArg p}"
      IO.println s!"grids|addCell|array-u64|{args}|{r}|1"
  for n in [0, 1, 2, 3, 6, 7, 27, 97, 18446744073709551615] do
    IO.println s!"repeat|collatzSteps|i64|i64:{n}|{Repeat.collatzSteps n}"
  for k in [1, 2, 7, 1000] do
    for x in [0, 1, 999, 18446744073709551615] do
      IO.println s!"repeat|firstMultiple|i64|i64:{k} i64:{x}|{Repeat.firstMultiple k x}"
  IO.println s!"repeat|firstMultiple|i64|i64:0 i64:0|{Repeat.firstMultiple 0 0}"
  for a in [2.0, 0.0, 1e10, 0.25, 0.0 / 0.0, -1.0, 1.0 / 0.0, 1e-300] do
    IO.println s!"repeat|newtonSqrt|f64|{floatArg a}|{(Repeat.newtonSqrt a).toBits}"
  for xs in arrays do
    let a := arrayArg xs
    for limit in [0, 50, 1000000] do
      for count in [0, 3, 100] do
        let r := arrayOut (Repeat.below xs limit count)
        IO.println s!"repeat|below|array-u64|{a} i64:{limit} i64:{count}|{r}|2"
    for v in [0, 1, 7] do
      IO.println s!"repeat|clearUntil|array-u64|{a} i64:{v}|{arrayOut (Repeat.clearUntil xs v)}|1|1"
  for h0 in [10.0, 0.0, -1.0, 100.0] do
    for dt in [0.01, 0.1] do
      let f := Repeat.fall h0 dt
      let r := s!"{f.height.toBits} {f.speed.toBits} {f.steps}"
      IO.println s!"repeat|fall|list:f64,f64,i64|{floatArg h0} {floatArg dt}|{r}"
  for xs in arrays.take 3 do
    let (ys, n) := Repeat.countUp xs
    IO.println s!"repeat|countUp|list:array-u64,i64|{arrayArg xs}|{arrayOut ys} {n}|1"
    IO.println s!"repeat|rest|i64|{arrayArg xs}|{Repeat.rest xs}"
  for k in [0, 7] do
    IO.println s!"repeat|sumTo|i64|i64:{k}|{Repeat.sumTo k}"
    IO.println s!"repeat|fallSteps|i64|i64:{k}|{Repeat.fallSteps k}"
  for x in [0, 5, 18446744073709551615] do
    IO.println s!"repeat|offset|i64|i64:{x}|{Repeat.offset x}"
  for op in allOps do
    for (a, b) in [((5 : UInt64), (3 : UInt64)), (0, 1), (18446744073709551615, 2)] do
      IO.println s!"enums|apply|i64|i64:{opWord op} i64:{a} i64:{b}|{Enums.apply op a b}"
    for op2 in allOps do
      let args := s!"i64:{opWord op} i64:{opWord op2}"
      IO.println s!"enums|same|i64|{args}|{bit (Enums.same op op2)}"
      IO.println s!"enums|differ|i64|{args}|{bit (Enums.differ op op2)}"
    for c in [(⟨7, 2, .mul⟩ : Enums.Calc), ⟨0, 0, .add⟩] do
      let r := calcOut (Enums.step c op 3)
      IO.println s!"enums|step|list:i64,i64,i64|{calcArg c} i64:{opWord op} i64:3|{r}"
    let c : Enums.Calc := ⟨10, 1, op⟩
    IO.println s!"enums|lastOp|i64|{calcArg c}|{opWord (Enums.lastOp c)}"
    IO.println s!"enums|undo|i64|{calcArg c}|{Enums.undo c}"
    IO.println s!"enums|opCode|i64|i64:{opWord op}|{Enums.opCode op}"
    let (t, n) := Enums.tagged op 41
    IO.println s!"enums|tagged|list:i64,i64|i64:{opWord op} i64:41|{opWord t} {n}"
    for op2 in allOps do
      let args := s!"i64:{opWord op} i64:{opWord op2}"
      IO.println s!"enums|notSame|i64|{args}|{bit (Enums.notSame op op2)}"
      IO.println s!"enums|ifDiffer|i64|{args} i64:9|{Enums.ifDiffer op op2 9}"
      IO.println s!"enums|combine|i64|{args}|{Enums.combine op op2}"
  for t in [0.0, 273.15, 300.0, 373.15, 500.0, -1.0 / 0.0, 0.0 / 0.0] do
    IO.println s!"enums|phaseOf|i64|{floatArg t}|{phaseWord (Enums.phaseOf t)}"
    IO.println s!"enums|phaseHeat|f64|{floatArg t}|{(Enums.phaseHeat t).toBits}"
  for p in allPhases do
    IO.println s!"enums|isGas|i64|i64:{phaseWord p}|{bit (Enums.isGas p)}"
    IO.println s!"enums|heat|f64|i64:{phaseWord p}|{(Enums.heat p).toBits}"
    for k in [0, 3] do
      IO.println s!"enums|cool|i64|i64:{phaseWord p} i64:{k}|{phaseWord (Enums.cool p k)}"
  for (x, y) in [((0 : UInt64), (0 : UInt64)), (1, 2),
      (18446744073709551615, 18446744073709551615)] do
    IO.println s!"enums|wordsDiffer|i64|i64:{x} i64:{y}|{bit (Enums.wordsDiffer x y)}"
  IO.println s!"enums|onlyWord|i64|i64:0|{Enums.onlyWord .only}"
  for l in [Enums.Level.low, .high] do
    let w : UInt64 := LeanExe.Pipeline.Flat.flat l
    IO.println s!"enums|raise|i64|i64:{w}|{(LeanExe.Pipeline.Flat.flat (Enums.raise l) : UInt64)}"
    IO.println s!"enums|isHigh|i64|i64:{w}|{bit (Enums.isHigh l)}"
  for w in [0, 1, 2, 3, 4, 18446744073709551615] do
    IO.println s!"enums|ofWord|i64|i64:{w}|{opWord (Enums.ofWord w)}"
  let opArrays : List (Array Enums.Op) :=
    [#[], #[.add], #[.add, .mul, .sub, .neg],
      (Array.range 10).map fun i => Enums.ofWord (i % 4).toUInt64]
  for ops in opArrays do
    for xs in arrays.take 4 do
      let args := s!"{arrayArg (ops.map opWord)} {arrayArg xs}"
      IO.println s!"enums|run|list:i64,i64,i64|{args}|{calcOut (Enums.run ops xs)}|2"
  for ts in floatArrays ++ [#[250.0, 300.0, 400.0, 373.15, 273.15]] do
    let ps := Enums.phases ts
    IO.println s!"enums|phases|array-u64|{floatArrayArg ts}|{arrayOut (ps.map phaseWord)}|2"
    let a := arrayArg (ps.map phaseWord)
    IO.println s!"enums|countGas|i64|{a}|{Enums.countGas ps}|1"
    IO.println s!"enums|firstPhase|i64|{a}|{phaseWord (Enums.firstPhase ps)}|1"
    for i in [0, 1, 5, 18446744073709551615] do
      let r := arrayOut ((Enums.melt ps i).map phaseWord)
      IO.println s!"enums|melt|array-u64|{a} i64:{i}|{r}|1|1"
  -- `firstOfCopy` reads past the end of an empty array, which native Lean reports.
  for xs in arrays.filter (·.size > 0) do
    IO.println s!"owned|firstOfCopy|i64|{arrayArg xs}|{Owned.firstOfCopy xs}|0"
  for a in words do
    for b in words do
      IO.println s!"recursion|gcd|i64|i64:{a} i64:{b}|{Recursion.gcd a b}"
      IO.println s!"recursion|pow|i64|i64:{a} i64:{b}|{Recursion.pow a b}"
      IO.println s!"recursion|powGcd|i64|i64:{a} i64:{b}|{Recursion.powGcd a b}"
  -- Consecutive Fibonacci numbers make Euclid's algorithm take the most steps.
  for (a, b) in [((12200160415121876738 : UInt64), (7540113804746346429 : UInt64)),
      (7540113804746346429, 12200160415121876738)] do
    IO.println s!"recursion|gcd|i64|i64:{a} i64:{b}|{Recursion.gcd a b}"
  for xs in floatArrays do
    for (lo, hi) in [((0 : UInt64), xs.size.toUInt64), (1, 3), (2, 5), (3, 3), (0, 0),
        (18446744073709551615, 1)] do
      let r := (Recursion.sumRange xs lo hi).toBits
      IO.println s!"recursion|sumRange|f64|{floatArrayArg xs} i64:{lo} i64:{hi}|{r}|1"
  for xs in arrays.take 4 do
    for (i, n) in [((0 : UInt64), (0 : UInt64)), (0, 5), (3, 10), (7, 2), (0, 300)] do
      let r := arrayOut (Recursion.fill xs i n)
      IO.println s!"recursion|fill|array-u64|{arrayArg xs} i64:{i} i64:{n}|{r}|1"
  for n in [0, 1, 2, 500, 999] do
    IO.println s!"recursion|chain|i64|i64:{n}|{Recursion.chain n}"
  for n in [1000, 1001, 18446744073709551615] do
    IO.println s!"recursion|chain|i64|i64:{n}|trap"
  for (a, b) in [((0 : UInt64), (1 : UInt64)), (5, 8), (18446744073709551615, 2)] do
    for k in [0, 1, 2, 10, 93, 200, 999] do
      let (x, y) := Recursion.fibPair (a, b) k
      IO.println s!"recursion|fibPair|list:i64,i64|i64:{a} i64:{b} i64:{k}|{x} {y}"
      let p := Recursion.walk ⟨a, b⟩ k
      IO.println s!"recursion|walk|list:i64,i64|i64:{a} i64:{b} i64:{k}|{p.x} {p.y}"
  for (a, b) in [((0 : UInt64), (1 : UInt64)), (5, 8)] do
    IO.println s!"recursion|fibPair|list:i64,i64|i64:{a} i64:{b} i64:1000|trap"
  let pointArrays : List (Array Recursion.Point) :=
    [#[], #[⟨3, 4⟩], #[⟨1, 2⟩, ⟨18446744073709551615, 0⟩, ⟨5, 5⟩],
      (Array.range 60).map fun i => ⟨i.toUInt64 * 7, i.toUInt64⟩]
  for ps in pointArrays do
    let a := arrayArg (ps.flatMap fun p => #[p.x, p.y])
    for i in [0, 1, 2, 59, 60, 18446744073709551615] do
      IO.println s!"recursion|sumXs|i64|{a} i64:{i}|{Recursion.sumXs ps i}|1"
  for (a, b) in [((1 : UInt64), (2 : UInt64)), (18446744073709551615, 3)] do
    IO.println s!"recursion|top1|i64|i64:{a} i64:{b}|{Recursion.top1 a b}"
    for n in [0, 1, 998, 999] do
      IO.println s!"recursion|deep|i64|i64:{n} i64:{a} i64:{b}|{Recursion.deep n a b}"
    IO.println s!"recursion|deep|i64|i64:1000 i64:{a} i64:{b}|trap"
  for xs in floatArrays.take 3 do
    for n in [0, 1, 5, 12] do
      IO.println s!"recursion|spread|i64|i64:{n} {floatArrayArg xs}|{Recursion.spread n xs}|1"
  for n in [0, 1, 500, 995] do
    IO.println s!"recursion|countdown|i64|i64:{n}|{Recursion.countdown n}"
  IO.println s!"recursion|countdown|i64|i64:996|trap"
  let bookKinds := "array-u64,array-u64,i64"
  let books : List Fields.Book :=
    [⟨#[], #[], 0⟩, ⟨#[5], #[3], 1⟩, Fields.mkBook 4, ⟨#[1, 2, 3], #[10], 7⟩]
  for n in [0, 1, 5] do
    IO.println s!"fields|mkBook|list:{bookKinds}|i64:{n}|{bookOut (Fields.mkBook n)}|2"
  for b in books do
    IO.println s!"fields|bookTotal|i64|{bookArg b}|{Fields.bookTotal b}|2"
    IO.println s!"fields|bookValue|i64|{bookArg b}|{Fields.bookValue b}|2"
    IO.println s!"fields|bookShape|i64|{bookArg b}|{Fields.bookShape b}|2"
    let (b', t) := Fields.withTotal b
    IO.println s!"fields|withTotal|list:{bookKinds},i64|{bookArg b}|{bookOut b'} {t}|4"
    for (i, q) in [((0 : UInt64), (9 : UInt64)), (2, 4), (100, 1)] do
      let r := bookOut (Fields.fillOrder b i q)
      IO.println s!"fields|fillOrder|list:{bookKinds}|{bookArg b} i64:{i} i64:{q}|{r}|2"
    for c in [true, false] do
      let other := Fields.mkBook 2
      let r := bookOut (Fields.pickBook c b other)
      IO.println s!"fields|pickBook|list:{bookKinds}|{boolArg c} {bookArg b} {bookArg other}|{r}|2"
    for n in [(0 : UInt64), 3, 1000] do
      IO.println s!"fields|pushPrices|list:{bookKinds}|{bookArg b} i64:{n}|\
        {bookOut (Fields.pushPrices b n)}|2"
      IO.println s!"fields|heavyPick|list:{bookKinds}|{bookArg b} i64:{n}|\
        {bookOut (Fields.heavyPick b n)}|2"
  for t in [(⟨#[], 0⟩ : Fields.Tape), ⟨#[4, 5, 6], 1⟩] do
    for k in [(0 : UInt64), 7] do
      let r := Fields.moveHead t k
      IO.println s!"fields|moveHead|list:array-u64,i64|{arrayArg t.marks} i64:{t.head} i64:{k}|\
        {arrayOut r.marks} {r.head}|1"
  for (xs, lo, hi) in [((#[] : Array UInt64), (0 : UInt64), (0 : UInt64)), (#[4, 5, 6], 1, 9),
      (#[7], 0, 2)] do
    IO.println s!"fields|spanOf|i64|{arrayArg xs} i64:{lo} i64:{hi}|{Fields.spanOf xs lo hi}|1|1"
  let grids : List Fields.Grid :=
    [⟨#[], 0.0, 0⟩, ⟨#[⟨1.5, 2⟩], 0.25, 3⟩,
      ⟨(Array.range 5).map fun i => ⟨i.toUInt64.toFloat, i.toUInt64⟩, -1.0, 7⟩]
  for g in grids do
    for (k, dt) in [((0 : UInt64), (0.5 : Float)), (1, 0.5), (7, 0.125), (100, 1e-3)] do
      let r := gridOut (Fields.advance g k dt)
      IO.println s!"fields|advance|list:array-u64,f64,i64|{gridArg g} i64:{k} {floatArg dt}|{r}|1|2"
    IO.println s!"fields|gridLevel|f64|{gridArg g}|{(Fields.gridLevel g).toBits}|1"
    let cells := arrayOut (fieldCellWords (Fields.gridCells g))
    IO.println s!"fields|gridCells|array-u64|{gridArg g}|{cells}|1"
    for label in [(0 : UInt64), 5] do
      let w : Fields.World := ⟨g, label⟩
      IO.println s!"fields|worldLevel|f64|{gridArg g} i64:{label}|{(Fields.worldLevel w).toBits}|1"
      let w' := Fields.relabel w 3
      let r := s!"{gridOut w'.grid} {w'.label}"
      IO.println s!"fields|relabel|list:array-u64,f64,i64,i64|{gridArg g} i64:{label} i64:3|{r}|1"
  for x in trigArgs do
    IO.println s!"trig|sin|f64|{floatArg x}|{(Library.Numerics.Float64.Trig.sin x).toBits}"
    IO.println s!"trig|cos|f64|{floatArg x}|{(Library.Numerics.Float64.Trig.cos x).toBits}"
  for xs in floatArrays ++ [0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 31, 64, 100].map (Library.Numerics.Fourier.signal · 1) do
    let a := floatArrayArg xs
    IO.println s!"fourier|dft|array-u64|{a}|{floatArrayOut (Library.Numerics.Fourier.dft xs)}|2|3"
    IO.println s!"fourier|inverse|array-u64|{a}|{floatArrayOut (Library.Numerics.Fourier.inverse xs)}|2|3"
    let p := floatArrayOut (Library.Numerics.Fourier.powerSpectrum xs)
    IO.println s!"fourier|powerSpectrum|array-u64|{a}|{p}|2|5"
  for n in [(1 : UInt64), 2, 3, 4, 8, 12, 360, 1000] do
    for m in [0, 1, n / 8, n / 4, n / 2, n - 1, n, 3 * n + 1] do
      let (c, s) := Library.Numerics.Fourier.twiddle n m
      IO.println s!"fourier|twiddle|list:f64,f64|i64:{n} i64:{m}|{c.toBits} {s.toBits}"
  for x in words do
    IO.println s!"lcg|affine|i64|i64:{x} i64:{x * 3} i64:{x + 1}|\
      {_root_.Library.Random.Lcg.affine x (x * 3) (x + 1)}"
    IO.println s!"lcg|step|i64|i64:{x}|{_root_.Library.Random.Lcg.step x}"
    IO.println s!"parkmiller|step|i64|i64:{x}|{_root_.Library.Random.ParkMiller.step x}"
    IO.println s!"parkmiller|seed|i64|i64:{x}|{_root_.Library.Random.ParkMiller.seed x}"
    IO.println s!"xorshift|step|i64|i64:{x}|{_root_.Library.Random.Xorshift.step x}"
    for n in [(0 : UInt64), 1, 2, 1000] do
      IO.println s!"lcg|advance|i64|i64:{n} i64:{x}|{_root_.Library.Random.Lcg.advance n x}"
      let s := _root_.Library.Random.ParkMiller.seed x
      IO.println s!"parkmiller|advance|i64|i64:{n} i64:{s}|{_root_.Library.Random.ParkMiller.advance n s}"
      IO.println s!"xorshift|advance|i64|i64:{n} i64:{x}|{_root_.Library.Random.Xorshift.advance n x}"
  IO.println s!"parkmiller|advance|i64|i64:10000 i64:1|{_root_.Library.Random.ParkMiller.advance 10000 1}"
  for s in [(2147483646 : UInt64), 2147483647, 2147483648, 4294967294, 4294967295] do
    IO.println s!"parkmiller|seed|i64|i64:{s}|{_root_.Library.Random.ParkMiller.seed s}"
  let cols := LeanExe.build 64 fun i => _root_.Library.Random.Xorshift.step ((1 : UInt64) <<< i)
  for x in words do
    for n in [(0 : UInt64), 1, 2, 1000, 123456789, 9223372036854775808, 18446744073709551615] do
      IO.println s!"lcg|jump|i64|i64:{n} i64:{x}|{_root_.Library.Random.Lcg.jump n x}"
      IO.println s!"xorshift|jump|i64|i64:{n} i64:{x}|{_root_.Library.Random.Xorshift.jump n x}|0|65"
    IO.println s!"xorshift|applyCols|i64|{arrayArg cols} i64:{x}|\
      {_root_.Library.Random.Xorshift.applyCols cols x}|1|1"
    for i in [(0 : UInt64), 5, 63] do
      let st := (x, x * 3 + 1, 6364136223846793005, x ^^^ 1442695040888963407)
      let r := _root_.Library.Random.Lcg.jumpPass 1000 i st
      IO.println s!"lcg|jumpPass|list:i64,i64,i64,i64|i64:1000 i64:{i} i64:{st.1} i64:{st.2.1} \
        i64:{st.2.2.1} i64:{st.2.2.2}|{r.1} {r.2.1} {r.2.2.1} {r.2.2.2}"
      let p := _root_.Library.Random.Xorshift.jumpPass 1000 i (x, cols)
      IO.println s!"xorshift|jumpPass|list:i64,array-u64|i64:1000 i64:{i} i64:{x} {arrayArg cols}|\
        {p.1} {arrayOut p.2}|2|2"
  IO.println s!"xorshift|square|array-u64|{arrayArg cols}|\
    {arrayOut (_root_.Library.Random.Xorshift.square cols)}|2|2"
  portCases
  exampleTreeCases
  formCases
  patternCases
