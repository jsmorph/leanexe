module

public import Library.Sorting.FloatKeys.Spec
public import Library.Random.SplitMix64.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the sorting of binary64 keys. -/

namespace Library.Sorting.FloatKeys

open TestSupport.Host

/-- Encodings of special values: of both signs, quiet NaNs with the payloads 0, 1, and `2^51 - 1`
and signaling NaNs with the payloads 1, `2^50`, and `2^51 - 1`; both zeros; both infinities; the
least and the largest subnormal values and a subnormal with only its highest bit, of both signs;
the least normal value of both signs; the largest finite value of both signs; and 1, -1, 2, 0.5,
and -2. -/
def specials : List UInt64 :=
  [0x7FF8000000000000, 0x7FF8000000000001, 0x7FFFFFFFFFFFFFFF, 0x7FF0000000000001,
    0x7FF4000000000000, 0x7FF7FFFFFFFFFFFF, 0xFFF8000000000000, 0xFFF8000000000001,
    0xFFFFFFFFFFFFFFFF, 0xFFF0000000000001, 0xFFF4000000000000, 0xFFF7FFFFFFFFFFFF,
    0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
    1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x800FFFFFFFFFFFFF, 0x0008000000000000,
    0x8008000000000000, 0x0010000000000000, 0x8010000000000000, 0x7FEFFFFFFFFFFFFF,
    0xFFEFFFFFFFFFFFFF, 0x3FF0000000000000, 0xBFF0000000000000, 0x4000000000000000,
    0x3FE0000000000000, 0xC000000000000000]

/-- The second word of SplitMix64 from the seed `k`. -/
def draw (k : Nat) : UInt64 := (Library.Random.SplitMix64.splitMix (UInt64.ofNat k)).2

/-- `n` arbitrary bit patterns. -/
def randomWords (n seed : Nat) : List UInt64 := (List.range n).map fun k => draw (seed + k)

/-- The key of an encoding, written from the bits: the sign bit set for a positive encoding and
every bit complemented for a negative one. -/
def keyBits (x : UInt64) : UInt64 :=
  if x >>> 63 == 0 then x ||| 0x8000000000000000 else x ^^^ 0xFFFFFFFFFFFFFFFF

/-- The encoding of a key: the sign bit cleared for a key with the high bit set and every bit
complemented otherwise. -/
def unkeyBits (k : UInt64) : UInt64 :=
  if k >>> 63 == 1 then k &&& 0x7FFFFFFFFFFFFFFF else k ^^^ 0xFFFFFFFFFFFFFFFF

/-- The words of the cases of `key` and `unkey`: the special encodings and 60 arbitrary words. -/
def keyWords : List UInt64 := specials ++ randomWords 60 1000

/-- The floats of the cases of `keyOfFloat`: the special encodings that are not NaNs, as floats,
and 40 arbitrary finite values. -/
def keyFloats : List Float :=
  (specials.filter fun (x : UInt64) => x >>> 52 &&& 0x7FF != 0x7FF || x &&& 0xFFFFFFFFFFFFF == 0).map
      Float.ofBits ++
    (randomWords 40 2000).map fun w => Float.ofBits (w &&& 0xBFFFFFFFFFFFFFFF)

/-- The arrays of the cases of the sort and the argsort: the empty array, the two zeros in both
orders, a positive and a negative quiet NaN, the special encodings in their order, reversed, in
`totalOrder`, and in reverse `totalOrder`, the special encodings repeated, 400 encodings drawn from
the first eight special encodings, 50 copies each of four encodings, arbitrary bit patterns of 1 to
3,000 words, 500 values of magnitude in `[1, 2)` with arbitrary signs, and 200 zeros and subnormal
values with arbitrary signs. -/
def sortInputs : List (List UInt64) :=
  let sp := specials
  let srt := (sorted sp.toArray).toList
  [[], [0], [0x8000000000000000, 0], [0, 0x8000000000000000],
    [0x7FF8000000000000, 0xFFF8000000000000], sp, sp.reverse, srt, srt.reverse,
    sp ++ sp ++ sp.take 10, (List.range 400).map (fun k => sp[(draw (k + 9000)).toNat % 8]!),
    List.replicate 50 0x7FF8000000000000 ++ List.replicate 50 0xFFF8000000000000 ++
      List.replicate 50 0 ++ List.replicate 50 0x8000000000000000,
    randomWords 1 100, randomWords 2 200, randomWords 10 300, randomWords 100 400,
    randomWords 1000 5000, randomWords 3000 20000,
    (randomWords 500 30000).map fun w => (w &&& 0x800FFFFFFFFFFFFF) ||| 0x3FF0000000000000,
    (randomWords 200 40000).map fun w => w &&& 0x800000000000000F]

/-- The pairs of an array and a rank of the cases of the selection: each array of the sort's cases
of at most 40 encodings takes every rank from 0 to its length, the first rank that is not a
position, and each longer array takes the ranks 0, `⌊n / 2⌋`, `n - 1`, and `n`.  The special
encodings also take the rank `2^32 + 1`, whose low 32 bits are 1, and `2^64 - 1`. -/
def selectInputs : List (List UInt64 × UInt64) :=
  let ranks := fun (xs : List UInt64) => if xs.length ≤ 40 then List.range (xs.length + 1)
    else [0, xs.length / 2, xs.length - 1, xs.length]
  sortInputs.flatMap (fun xs => (ranks xs).map fun k => (xs, UInt64.ofNat k)) ++
    [(specials, 4294967297), (specials, maxU)]

/-- The pairs of a sorted array and an encoding of the cases of the binary search: each array of
the sort's cases of at most 1,000 encodings, in `totalOrder`, is searched for each special encoding
and for every 17th of its elements, or every 97th in an array of more than 100, and the words on
either side of each. -/
def searchInputs : List (List UInt64 × UInt64) :=
  (sortInputs.filter fun xs => xs.length ≤ 1000).flatMap fun xs =>
    let s := (sorted xs.toArray).toList
    let step := if s.length ≤ 100 then 17 else 97
    let picks : List UInt64 := ((List.range s.length).filter (· % step = 0)).flatMap fun i =>
      let x : UInt64 := s[i]!
      [x - 1, x, x + 1]
    (specials ++ picks).map fun v => (s, v)

/-- The pairs of an array of indices and an array of the cases of the gather: the argsort's
permutation of each array of the sort's cases of at most 1,000 encodings, with an array of
arbitrary words of the same size, and indices past the end of the array, which give 0. -/
def gatherInputs : List (List UInt64 × List UInt64) :=
  (sortInputs.filter fun xs => xs.length ≤ 1000).map (fun xs =>
    ((argsorted xs.toArray).toList, randomWords xs.length 777777)) ++
    [([0, 5, 2, maxU], [10, 20, 30]), ([], [1, 2]), ([1, 1, 0], [7, 8])]

/-- Runs of words: `nruns` runs of up to `len` words each, drawn by `gen` and each in
nondecreasing order by `sortRun`, as one array with the boundaries `0, …, n`.  A run's length is
drawn from 0 to `len`, so some runs are empty. -/
def runsOf (seed nruns len : Nat) (gen : Nat → UInt64) (sortRun : List UInt64 → List UInt64) :
    List UInt64 × List UInt64 :=
  (List.range nruns).foldl (fun (acc : List UInt64 × List UInt64) r =>
      let m := (draw (seed * 1000 + r)).toNat % (len + 1)
      let run := sortRun ((List.range m).map fun i => gen (seed * 100000 + r * 1000 + i))
      (acc.1 ++ run, acc.2 ++ [UInt64.ofNat (acc.1.length + run.length)]))
    ([], [0])

/-- The counts of runs of the cases of the merges: 1 to 9, 15 to 17, 31 to 33, and 63 and 64. -/
def runCounts : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64]

/-- The cases of the merge of words: for each count of runs, runs of arbitrary words and runs of
words from 0 to 4, which repeat within and across runs; no run (the boundaries `[0]`), two and
five empty runs, one run of 300 words, and three runs of the same word. -/
def mergeInputs : List (List UInt64 × List UInt64) :=
  let up := fun (l : List UInt64) => l.mergeSort fun a b => decide (a ≤ b)
  runCounts.flatMap (fun c =>
    [runsOf c c 12 draw up, runsOf (c + 500) c 12 (fun k => draw k % 5) up]) ++
    [([], [0]), ([], [0, 0, 0]), ([], [0, 0, 0, 0, 0, 0]),
      (up (randomWords 300 60000), [0, 300]), ([7, 7, 7, 7, 7, 7], [0, 2, 3, 6])]

/-- The cases of the merge of encodings: for each count of runs, runs drawn from the special
encodings and runs of arbitrary bit patterns, each in `totalOrder`. -/
def mergeF64Inputs : List (List UInt64 × List UInt64) :=
  let tot := fun (l : List UInt64) => (sorted l.toArray).toList
  runCounts.flatMap (fun c =>
    [runsOf (c + 1000) c 10 (fun k => specials[(draw k).toNat % specials.length]!) tot,
      runsOf (c + 2000) c 10 draw tot]) ++
    [([], [0]), ([0x8000000000000000, 0], [0, 1, 2]), ([0, 0x8000000000000000], [0, 1, 2])]

end Library.Sorting.FloatKeys
