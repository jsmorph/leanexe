module

public import Library.Sorting.FloatKeys.KeyProof
public import Library.Sorting.RadixSort.Proof
public import Library.Sorting.Find.Proof
public import Library.Arrays.BinarySearch.Proof

@[expose] public section

/-! The proofs that the sort, the selection, and the binary search of encodings compute the
specification.  The key is an order isomorphism from `totalOrder` to the unsigned order of words,
so `List.map_mergeSort` carries `List.mergeSort` with the comparison by `totalOrder` to
`List.mergeSort` of the keys with the unsigned comparison, which the library's radix sort and FIND
compute (`radixSort_eq`, `select_eq`), and `unkey_key` maps the keys back.  The binary search
`searchF64` equals the library's `search` on the array of keys (`searchF64_eq`), so
`lowerBound_eq` gives its result on an array in nondecreasing `totalOrder`. -/

namespace Library.Sorting.FloatKeys

open LeanExe.Dialect

/-- A loop that replaces each element of an array by its image under `f` gives `xs.map f`. -/
theorem mapLoop_eq (f : UInt64 → UInt64) (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    LeanExe.loop xs.size.toUInt64 xs (fun i a => a.set! i.toNat (f a[i.toNat]!)) = xs.map f := by
  have hN := size_toUInt64 xs hn
  obtain ⟨h1, h2⟩ := loop_induction (n := xs.size.toUInt64) (init := xs)
    (f := fun i a => a.set! i.toNat (f a[i.toNat]!))
    (fun k (a : Array UInt64) => a.size = xs.size ∧
      ∀ i, i < xs.size → a[i]! = if i < k then f xs[i]! else xs[i]!)
    ⟨rfl, fun i _ => by rw [ite_eq_right (Nat.not_lt_zero i)]⟩
    (by
      intro k a hk ⟨a1, a2⟩
      rw [hN] at hk
      have hk' : (UInt64.ofNat k).toNat = k :=
        UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)
      simp only [hk']
      refine ⟨by rw [Array.size_set!]; exact a1, fun i hi => ?_⟩
      rw [get_set a k _ i (by omega)]
      by_cases e : i = k
      · subst e
        rw [ite_eq_left rfl, a2 i hi, ite_eq_right (Nat.lt_irrefl i),
          ite_eq_left (Nat.lt_succ_self i)]
      · rw [ite_eq_right e, a2 i hi]
        by_cases h : i < k
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)])
  rw [hN] at h2
  apply Array.ext
  · rw [h1, Array.size_map]
  · intro i hi1 hi2
    have h := h2 i (by omega)
    rw [getElem!_pos _ i hi1, ite_eq_left (by omega), getElem!_pos xs i (by omega)] at h
    rw [h, Array.getElem_map]

theorem keyAll_eq (xs : Array UInt64) (hn : xs.size < 2 ^ 64) : keyAll xs = xs.map key :=
  mapLoop_eq key xs hn

theorem unkeyAll_eq (xs : Array UInt64) (hn : xs.size < 2 ^ 64) : unkeyAll xs = xs.map unkey :=
  mapLoop_eq unkey xs hn

/-- The comparison by `totalOrder` and the unsigned comparison of keys agree. -/
theorem decide_totalOrder (a b : UInt64) : decide (totalOrder a b) = decide (key a ≤ key b) :=
  decide_eq_decide.mpr (key_le_iff a b).symm

/-- The keys of the list sorted by `totalOrder` are the keys sorted in unsigned order. -/
theorem map_key_mergeSort (l : List UInt64) :
    (l.mergeSort fun a b => decide (totalOrder a b)).map key =
      (l.map key).mergeSort fun a b => decide (a ≤ b) :=
  List.map_mergeSort fun a _ b _ => decide_totalOrder a b

/-- The list sorted by `totalOrder` is the keys sorted in unsigned order and mapped back. -/
theorem mergeSort_eq_unkey (l : List UInt64) :
    (l.mergeSort fun a b => decide (totalOrder a b)) =
      ((l.map key).mergeSort fun a b => decide (a ≤ b)).map unkey := by
  rw [← map_key_mergeSort, List.map_map]
  conv_lhs => rw [← List.map_id (l.mergeSort _)]
  exact List.map_congr_left fun a _ => (unkey_key a).symm

/-- The sort of encodings returns `sorted xs`. -/
theorem sortF64_eq (xs : Array UInt64) (hn : xs.size < 2 ^ 64) : sortF64 xs = sorted xs := by
  unfold sortF64 sorted
  rw [keyAll_eq xs hn, Library.Sorting.RadixSort.radixSort_eq _ (by simpa using hn)]
  unfold Library.Sorting.RadixSort.expected
  rw [unkeyAll_eq _ (by simpa using hn), Array.toList_map, mergeSort_eq_unkey, List.map_toArray]

/-- The selection of encodings returns `selected xs k`. -/
theorem selectF64_eq (xs : Array UInt64) (k : UInt64) (hn : xs.size < 2 ^ 64) :
    selectF64 xs k = selected xs k := by
  unfold selectF64 selected sorted
  by_cases hk : k < xs.size.toUInt64
  · have hk' : k.toNat < xs.size := by
      have := UInt64.lt_iff_toNat_lt.mp hk
      rwa [size_toUInt64 xs hn] at this
    rw [ite_eq_left hk, keyAll_eq xs hn,
      Library.Sorting.Find.select_eq _ _ (by simpa using hn), mergeSort_eq_unkey]
    unfold Library.Sorting.Find.expected
    rw [Array.toList_map, ← List.map_toArray]
    have hlen : k.toNat < ((xs.toList.map key).mergeSort fun a b => decide (a ≤ b)).length := by
      simpa using hk'
    rw [getElem!_pos _ k.toNat (by simpa using hlen), getElem!_pos _ k.toNat (by simpa using hlen)]
    simp
  · rw [ite_eq_right hk]
    have hk' : xs.size ≤ k.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hk
      rw [size_toUInt64 xs hn] at this
      omega
    rw [getElem!_neg _ k.toNat (by simpa using hk')]
    rfl

/-- `searchF64` is the library's binary search on the array of keys. -/
theorem searchF64_eq (xs : Array UInt64) (kv lo hi : UInt64) (hhi : hi.toNat ≤ xs.size) :
    searchF64 xs kv lo hi = Library.Arrays.BinarySearch.search (xs.map key) kv lo hi := by
  rw [searchF64, Library.Arrays.BinarySearch.search]
  by_cases hlt : lo < hi
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hm := Library.Arrays.BinarySearch.mid_toNat hlt
    have hlo := UInt64.lt_iff_toNat_lt.mp hlt
    have hmx : (lo + (hi - lo) / 2).toNat < xs.size := by rw [hm]; omega
    have hget : (xs.map key)[(lo + (hi - lo) / 2).toNat]! = key xs[(lo + (hi - lo) / 2).toNat]! := by
      rw [getElem!_pos _ _ (by simpa using hmx), getElem!_pos xs _ hmx, Array.getElem_map]
    rw [hget]
    by_cases hk : key xs[(lo + (hi - lo) / 2).toNat]! < kv
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact searchF64_eq xs kv _ hi hhi
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact searchF64_eq xs kv lo _ (by rw [hm]; omega)
  · rw [ite_eq_right hlt, ite_eq_right hlt]
termination_by (hi - lo).toNat
decreasing_by
  all_goals
    have := UInt64.toNat_lt lo
    have := UInt64.toNat_lt hi
    simp only [UInt64.lt_iff_toNat_lt] at hlt
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_div, UInt64.reduceToNat]
    omega

/-- On an array in nondecreasing `totalOrder`, the binary search returns `position xs v`, the
number of elements strictly before `v`. -/
theorem lowerBoundF64_eq (xs : Array UInt64) (v : UInt64) (hs : SortedTotal xs)
    (hn : xs.size < 2 ^ 64) : lowerBoundF64 xs v = position xs v := by
  unfold lowerBoundF64
  rw [searchF64_eq _ _ _ _ (by rw [size_toUInt64 xs hn])]
  have hs' : Library.Arrays.BinarySearch.Sorted (xs.map key) := by
    intro i j hij hj
    rw [Array.size_map] at hj
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ j (by simpa using hj),
      Array.getElem_map, Array.getElem_map]
    have h := hs i j hij hj
    rw [getElem!_pos xs i (by omega), getElem!_pos xs j hj] at h
    exact (key_le_iff _ _).mpr h
  have h := Library.Arrays.BinarySearch.lowerBound_eq (xs.map key) (key v) hs' (by simpa using hn)
  unfold Library.Arrays.BinarySearch.lowerBound at h
  rw [Array.size_map] at h
  rw [h]
  unfold Library.Arrays.BinarySearch.expected position
  rw [Array.toList_map, List.countP_map]
  congr 2
  funext y
  exact decide_eq_decide.mpr (key_lt_iff_before y v)

end Library.Sorting.FloatKeys
