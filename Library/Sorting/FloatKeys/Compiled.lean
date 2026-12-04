module

public import Library.Sorting.FloatKeys.MergeProof
public import Verified.Reflect.Command
public import Verified.Call
public import Verified.Congr

@[expose] public section

/-! The verified compiler's module of the sorting of binary64 keys.  The program lists the library's
radix sort and FIND with their helpers before the functions that call them.  The compiler translates
the loops and the tail recursions of `passes`, `part`, `find`, `searchF64`, `idxPasses`, and
`replay` into loops, so no theorem of the module has a call-depth premise.  `sortF64`, `selectF64`,
and `mergeF64` consume their array, which the caller moves as `Moved (Array UInt64)`, and replace it
by its keys in its own block.  The call theorems compose the generated `trapFree` theorems with the
equations of the proofs, and the bound theorems state the generated bounds as sums of
`Verified.blockCost`: the sort's second array and 256 counts, the argsort's two arrays of indices
and 256 counts, the gather's result, and the merge's result, its positions, its tree, and the
array of winners that builds the tree. -/

namespace Library.Sorting.FloatKeys

open Wasm LeanExe.Pipeline LeanExe.Dialect
open Library.Sorting.RadixSort (digit countDigits distribute passes radixSort)
open Library.Sorting.Heapsort (swap)
open Library.Sorting.Quicksort (scanUp scanDown part)
open Library.Sorting.Find (find select)

verified_compile compiled := [key, unkey, keyOfFloat, keyAll, unkeyAll, digit, countDigits,
  distribute, passes, radixSort, sortF64, swap, scanUp, scanDown, part, find, select, selectF64,
  searchF64, lowerBoundF64, keyDigit, countIdx, distributeIdx, idxPasses, argsortF64, gather, beats,
  replay, winAt, initTree, mergeRuns, mergeF64]

theorem key_export :
    ({ name := "key", funcIdx := 2 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem unkey_export :
    ({ name := "unkey", funcIdx := 3 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem keyOfFloat_export :
    ({ name := "keyOfFloat", funcIdx := 4 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem sortF64_export :
    ({ name := "sortF64", funcIdx := 12 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem selectF64_export :
    ({ name := "selectF64", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem lowerBoundF64_export :
    ({ name := "lowerBoundF64", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem argsortF64_export :
    ({ name := "argsortF64", funcIdx := 26 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem gather_export :
    ({ name := "gather", funcIdx := 27 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem mergeRuns_export :
    ({ name := "mergeRuns", funcIdx := 32 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem mergeF64_export :
    ({ name := "mergeF64", funcIdx := 33 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Calls -/

/-- Function 12, the export `sortF64`, called with an array that the caller moves, from a heap with
the allocator invariant, a memory cap of at most 65,535 pages, and room for
`compiled.sortF64.bound`, returns without a trap the owned array `sorted xs`, the encodings in
nondecreasing `totalOrder`, and raises `top` by at most the bound. -/
theorem sortF64_implements :
    ImplementsA false compiled.module 12 (fun x : Moved (Array UInt64) => sorted x.val)
      (fun x heap store => heap.Within store compiled.module (compiled.sortF64.bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.sortF64.bound x) :=
  Verified.implementsA_congr compiled.sortF64.trapFree fun _ _ _ x ⟨_, _, hxs⟩ =>
    sortF64_eq x.val (show _ < 2 ^ 64 from hxs.values.size_lt)

/-- Function 19, the export `selectF64`, called with an array that the caller moves and a rank
`k`, returns without a trap `selected xs k`, the encoding at position `k` of the sorted array, or 0
when `k` is not a position, and raises `top` by at most the bound. -/
theorem selectF64_implements :
    ImplementsA false compiled.module 19
      (fun x : Moved (Array UInt64) × UInt64 => selected x.1.val x.2)
      (fun x heap store => heap.Within store compiled.module (compiled.selectF64.bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.selectF64.bound x) :=
  Verified.implementsA_congr compiled.selectF64.trapFree fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ =>
    selectF64_eq x.1.val x.2 (show _ < 2 ^ 64 from hxs.values.size_lt)

/-- Function 21, the export `lowerBoundF64`, called from a ready store with an array in
nondecreasing `totalOrder` and an encoding `v`, returns without a trap `position xs v`, the number
of elements strictly before `v`, and leaves a ready store. -/
theorem lowerBoundF64_call :
    Verified.Call compiled.module compiled.tables 21 (fun x : Array UInt64 × UInt64 => position x.1 x.2)
      (fun x _ _ => SortedTotal x.1)
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.lowerBoundF64.bound x) :=
  Verified.call_on (fun x => SortedTotal x.1)
    (Verified.ImplementsTables.call (.ofA compiled.lowerBoundF64.trapFree) compiled.tables nofun)
    (fun _ _ _ h => ⟨h, trivial⟩)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ hs => lowerBoundF64_eq x.1 x.2 hs hxs.values.size_lt

/-- Function 26, the export `argsortF64`, called with an array that it borrows, returns without a
trap the owned array `argsorted xs`, the stable argsort's permutation of the indices. -/
theorem argsortF64_implements :
    ImplementsA false compiled.module 26 (fun xs : Array UInt64 => argsorted xs)
      (fun x heap store => heap.Within store compiled.module (compiled.argsortF64.bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.argsortF64.bound x) :=
  Verified.implementsA_congr compiled.argsortF64.trapFree fun _ _ _ x ⟨_, _, hxs⟩ =>
    argsortF64_eq x (show _ < 2 ^ 64 from hxs.values.size_lt)

/-- Function 27, the export `gather`, called with two arrays that it borrows, returns without a
trap the owned array `gathered p ys`. -/
theorem gather_implements :
    ImplementsA false compiled.module 27 (fun x : Array UInt64 × Array UInt64 => gathered x.1 x.2)
      (fun x heap store => heap.Within store compiled.module (compiled.gather.bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.gather.bound x) :=
  Verified.implementsA_congr compiled.gather.trapFree fun _ _ _ x ⟨_, _, _, ⟨_, _, hp⟩, _⟩ =>
    gather_eq x.1 x.2 (show _ < 2 ^ 64 from hp.values.size_lt)

/-- Function 32, the export `mergeRuns`, called from a ready store with room for its bound, with
an array and valid boundaries of runs in nondecreasing order, returns without a trap
`merged xs bounds`, the sorted permutation of the concatenation of the runs. -/
theorem mergeRuns_call :
    Verified.Call compiled.module compiled.tables 32
      (fun x : Array UInt64 × Array UInt64 => merged x.1 x.2)
      (fun x heap store => (ValidRuns x.1 x.2 ∧ RunsSorted x.1 x.2) ∧
        heap.Within store compiled.module (compiled.mergeRuns.bound x))
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.mergeRuns.bound x) :=
  Verified.call_on (fun x => ValidRuns x.1 x.2 ∧ RunsSorted x.1 x.2)
    (Verified.ImplementsTables.call (.ofA compiled.mergeRuns.trapFree) compiled.tables nofun)
    (fun _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, ⟨_, _, hbs⟩⟩ ⟨hv, hs⟩ =>
      mergeRuns_eq x.1 x.2 hv hs hxs.values.size_lt
        (lt_of_lt_of_le hbs.values.size_lt_memory32 (by norm_num))

/-! ### Bounds -/

theorem keyAll_size (xs : Array UInt64) (hn : xs.size < 2 ^ 64) : (keyAll xs).size = xs.size := by
  rw [keyAll_eq xs hn, Array.size_map]

/-- The sort allocates a second array of the array's size and 256 counts. -/
theorem sortF64_bound (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    compiled.sortF64.bound { val := xs } = Verified.blockCost xs.size + Verified.blockCost 256 := by
  rw [compiled.sortF64.bound_eq, compiled.radixSort.bound_eq,
    size_toUInt64 _ (by rw [keyAll_size xs hn]; exact hn), keyAll_size xs hn]
  rfl

/-- The selection allocates nothing. -/
theorem selectF64_bound (xs : Array UInt64) (k : UInt64) :
    compiled.selectF64.bound ({ val := xs }, k) = 0 :=
  compiled.selectF64.bound_eq xs k

/-- The binary search allocates nothing. -/
theorem lowerBoundF64_bound (xs : Array UInt64) (v : UInt64) :
    compiled.lowerBoundF64.bound (xs, v) = 0 :=
  compiled.lowerBoundF64.bound_eq xs v

/-- The argsort allocates two arrays of indices of the array's size and 256 counts. -/
theorem argsortF64_bound (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    compiled.argsortF64.bound xs =
      2 * Verified.blockCost xs.size + Verified.blockCost 256 := by
  rw [compiled.argsortF64.bound_eq, size_toUInt64 xs hn]
  simp only [UInt64.reduceToNat]
  omega

/-- The gather allocates its result. -/
theorem gather_bound (p ys : Array UInt64) (hn : p.size < 2 ^ 64) :
    compiled.gather.bound (p, ys) = Verified.blockCost p.size := by
  rw [compiled.gather.bound_eq, size_toUInt64 p hn]

/-- With at least one run, the merge allocates its result, the positions of the runs, the tree,
and the array of winners that builds it. -/
theorem mergeRuns_bound (xs bounds : Array UInt64) (hn : xs.size < 2 ^ 64)
    (hb : bounds.size < 2 ^ 64) (h1 : 1 < bounds.size) :
    compiled.mergeRuns.bound (xs, bounds) =
      Verified.blockCost xs.size + 3 * Verified.blockCost (bounds.size - 1) := by
  have hbs := size_toUInt64 bounds hb
  have h1' : 1 < bounds.size.toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by rw [hbs]; simpa using h1)
  have hk : (bounds.size.toUInt64 - 1).toNat = bounds.size - 1 := by
    simp only [UInt64.toNat_sub, hbs, UInt64.reduceToNat]; omega
  rw [compiled.mergeRuns.bound_eq, ite_eq_left h1', compiled.initTree.bound_eq, hk,
    size_toUInt64 xs hn]
  omega

/-- The merge of encodings allocates as the merge of words does. -/
theorem mergeF64_bound (xs bounds : Array UInt64) (hn : xs.size < 2 ^ 64)
    (hb : bounds.size < 2 ^ 64) (h1 : 1 < bounds.size) :
    compiled.mergeF64.bound ({ val := xs }, bounds) =
      Verified.blockCost xs.size + 3 * Verified.blockCost (bounds.size - 1) := by
  rw [compiled.mergeF64.bound_eq, mergeRuns_bound _ _ (by rw [keyAll_size xs hn]; exact hn) hb h1,
    keyAll_size xs hn]

#print axioms sortF64_implements
#print axioms selectF64_implements
#print axioms lowerBoundF64_call
#print axioms argsortF64_implements
#print axioms gather_implements
#print axioms mergeRuns_call

end Library.Sorting.FloatKeys
