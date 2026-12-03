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
not a position of the array.  The size is read before the keys replace the array, so that the
array's last use is `keyAll` and the selection runs in the array's own block. -/
def selectF64 (xs : Array UInt64) (k : UInt64) : UInt64 :=
  let n := xs.size.toUInt64
  let r := Library.Sorting.Find.select (keyAll xs) k
  if k < n then unkey r else 0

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

/-! ### The stable argsort and the gather -/

/-- The byte at bit `s` of the key of the element at index `i`. -/
def keyDigit (xs : Array UInt64) (s i : UInt64) : UInt64 :=
  Library.Sorting.RadixSort.digit s (key xs[i.toNat]!)

/-- Steps D1 to D4 of Algorithm D, TAOCP §5.2, on an array of indices: for an array of 256 counts,
`count[v]` becomes the number of indices of `src` whose element's key has the byte `v` or less at
bit `s`. -/
def countIdx (xs : Array UInt64) (s : UInt64) (src count : Array UInt64) : Array UInt64 :=
  let n := src.size.toUInt64
  let zeroed := LeanExe.loop 256 count fun v c => c.set! v.toNat 0
  let counted := LeanExe.loop n zeroed fun j c =>
    let d := keyDigit xs s src[j.toNat]!
    c.set! d.toNat (c[d.toNat]! + 1)
  LeanExe.loop 255 counted fun v c => c.set! (v + 1).toNat (c[(v + 1).toNat]! + c[v.toNat]!)

/-- Steps D5 and D6 on an array of indices: for `j` from `n - 1` down to 0, the index `src[j]` is
written to position `count[d] - 1` of `dst`, where `d` is the byte of its element's key, and
`count[d]` decreases. -/
def distributeIdx (xs : Array UInt64) (s : UInt64) (src dst count : Array UInt64) :
    Array UInt64 × Array UInt64 :=
  let n := src.size.toUInt64
  LeanExe.loop n (dst, count) fun k st =>
    let x := src[(n - 1 - k).toNat]!
    let d := keyDigit xs s x
    let i := st.2[d.toNat]! - 1
    (st.1.set! i.toNat x, st.2.set! d.toNat i)

/-- The passes on the bytes of the keys from bit `s`: each distributes the indices of `src` into
`dst`, and the next pass distributes the result back into `src`. -/
def idxPasses (xs : Array UInt64) (s : UInt64) (src dst count : Array UInt64) : Array UInt64 :=
  if s < 64 then
    let (out, count') := distributeIdx xs s src dst (countIdx xs s src count)
    idxPasses xs (s + 8) out src count'
  else src
termination_by 64 - s.toNat
decreasing_by
  have h : s < 64 := by assumption
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h1
  have e : (s + 8).toNat = s.toNat + 8 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]
    omega
  rw [e]
  omega

/-- The stable argsort: the indices `0, …, n - 1`, sorted by the keys of their elements with eight
stable passes of distribution counting, one for each byte of the key from the least significant,
from an array of indices into a second one and back. -/
def argsortF64 (xs : Array UInt64) : Array UInt64 :=
  let n := xs.size.toUInt64
  idxPasses xs 0 (LeanExe.build n fun i => i) (LeanExe.build n fun _ => 0)
    (LeanExe.build 256 fun _ => 0)

/-- The gather of `ys` by `p`: the element of `ys` at each index of `p`, in the order of `p`. -/
def gather (p ys : Array UInt64) : Array UInt64 :=
  LeanExe.build p.size.toUInt64 fun i => ys[p[i.toNat]!.toNat]!

/-! ### Merging sorted runs with a tree of losers -/

/-- Run `a` comes before run `b` at the positions `pos`, where run `r` holds the words of `xs` from
`pos[r]` up to `bounds[r + 1]`: both runs have a word left and the word of `a` is less, or equal
with `a < b`, or `a` has a word left and `b` has none, or neither has a word left and `a < b`. -/
def beats (xs bounds pos : Array UInt64) (a b : UInt64) : Bool :=
  let pa := pos[a.toNat]!
  let pb := pos[b.toNat]!
  if pa < bounds[(a + 1).toNat]! then
    if pb < bounds[(b + 1).toNat]! then
      decide (xs[pa.toNat]! < xs[pb.toNat]! ∨ (xs[pa.toNat]! = xs[pb.toNat]! ∧ a < b))
    else true
  else if pb < bounds[(b + 1).toNat]! then false else decide (a < b)

/-- The replay of TAOCP §5.4.1 after the winner has advanced: from node `v`, with `c` the winner
below it on the path from the winner's leaf, each node on the path to the root keeps the loser of
the match between its stored loser and the candidate, and the candidate that wins goes up.  Node 0
receives the new winner. -/
def replay (xs bounds pos : Array UInt64) (v c : UInt64) (tree : Array UInt64) : Array UInt64 :=
  if 0 < v then
    if beats xs bounds pos tree[v.toNat]! c then
      replay xs bounds pos (v / 2) tree[v.toNat]! (tree.set! v.toNat c)
    else replay xs bounds pos (v / 2) c tree
  else tree.set! (0 : UInt64).toNat c
termination_by v.toNat
decreasing_by
  all_goals
    have h : 0 < v := by assumption
    have := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt64.toNat_div, UInt64.reduceToNat] at this ⊢
    omega

/-- The winner below node `u` of a tree with `k` leaves: the run `u - k` of leaf `u` when `u ≥ k`,
and `wins[u]` otherwise. -/
def winAt (k u : UInt64) (wins : Array UInt64) : UInt64 := if u < k then wins[u.toNat]! else u - k

/-- The tree of losers of `k` runs, TAOCP §5.4.1, Fig. 62: leaf `k + r` stands for run `r`, node
`v` from 1 to `k - 1` has the children `2v` and `2v + 1`, and its entry holds the loser of the match
between the winners below them.  The nodes are filled from `k - 1` down to 1, with the winners of
the nodes in a second array, and entry 0 receives the winner of the whole tree. -/
def initTree (xs bounds pos : Array UInt64) (k : UInt64) : Array UInt64 :=
  let st := LeanExe.loop (k - 1) (LeanExe.build k fun _ => (0 : UInt64), LeanExe.build k fun _ => (0 : UInt64))
    fun i st =>
      let v := k - 1 - i
      let a := winAt k (2 * v) st.1
      let b := winAt k (2 * v + 1) st.1
      if beats xs bounds pos a b then (st.1.set! v.toNat a, st.2.set! v.toNat b)
      else (st.1.set! v.toNat b, st.2.set! v.toNat a)
  st.2.set! (0 : UInt64).toNat (winAt k 1 st.1)

/-- The merge of the runs of `xs` that `bounds` delimits, run `r` from `bounds[r]` up to
`bounds[r + 1]`: for each of the `n` positions of the result, the winner's next word is output, the
winner's position advances, and the replay from the winner's leaf restores the tree.  An array of
fewer than two boundaries has no run, and the merge returns the empty array. -/
def mergeRuns (xs bounds : Array UInt64) : Array UInt64 :=
  if 1 < bounds.size.toUInt64 then
    let k := bounds.size.toUInt64 - 1
    let pos := LeanExe.build k fun r => bounds[r.toNat]!
    let tree := initTree xs bounds pos k
    let r := LeanExe.loop xs.size.toUInt64 (LeanExe.build xs.size.toUInt64 fun _ => (0 : UInt64), pos, tree)
      fun t st =>
        let w := st.2.2[(0 : UInt64).toNat]!
        let p := st.2.1[w.toNat]!
        let pos' := st.2.1.set! w.toNat (p + 1)
        let tree' := replay xs bounds pos' ((k + w) / 2) w st.2.2
        (st.1.set! t.toNat xs[p.toNat]!, pos', tree')
    r.1
  else #[]

/-- The merge of runs of encodings, each in nondecreasing `totalOrder`: the keys merged by
`mergeRuns`, and mapped back to encodings. -/
def mergeF64 (xs bounds : Array UInt64) : Array UInt64 :=
  unkeyAll (mergeRuns (keyAll xs) bounds)

end Library.Sorting.FloatKeys
