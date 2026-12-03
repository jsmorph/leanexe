module

public import Library.Sorting.FloatKeys.Compiled
public import Verified.Master

@[expose] public section

/-! The master theorems of the sorting of binary64 keys.  Each states, for one export, the result
of a call from a ready store with room for the generated bound through the specification's
definitions of `Library/Sorting/FloatKeys/Spec.lean` and Lean's `List.mergeSort`, without the
program's functions. -/

namespace Library.Sorting.FloatKeys

open LeanExe.Pipeline

theorem toArray_getElem!_eq_getD (l : List UInt64) (k : Nat) : l.toArray[k]! = l.getD k 0 :=
  List.getElem!_toArray.trans (List.getElem!_eq_getElem?_getD.trans List.getD_eq_getElem?_getD.symm)

/-- The export `key`, called on the bits of a binary64 encoding, returns the number of encodings
strictly before it in `totalOrder`, so that the unsigned order of the results is `totalOrder`. -/
theorem key_master :
    Verified.Master compiled.module compiled.tables "key" compiled.key.bound (fun _ => True)
      (fun (x : UInt64) (y : UInt64) => y.toNat = Nat.card {z : UInt64 // Before z x}) :=
  .of_trapFree (.ofA compiled.key.trapFree) nofun key_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ _ => key_toNat_eq_card x

/-- The export `unkey`, called on a word `k`, returns the encoding with exactly `k` encodings
strictly before it in `totalOrder`. -/
theorem unkey_master :
    Verified.Master compiled.module compiled.tables "unkey" compiled.unkey.bound (fun _ => True)
      (fun (k : UInt64) (y : UInt64) => Nat.card {z : UInt64 // Before z y} = k.toNat) :=
  .of_trapFree (.ofA compiled.unkey.trapFree) nofun unkey_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ k _ _ => card_before_unkey k

/-- The export `keyOfFloat`, called on a `Float`, returns the number of encodings strictly before
its bits in `totalOrder`. -/
theorem keyOfFloat_master :
    Verified.Master compiled.module compiled.tables "keyOfFloat" compiled.keyOfFloat.bound
      (fun _ => True)
      (fun (x : Float) (y : UInt64) => y.toNat = Nat.card {z : UInt64 // Before z x.toBits}) :=
  .of_trapFree (.ofA compiled.keyOfFloat.trapFree) nofun keyOfFloat_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ _ => key_toNat_eq_card x.toBits

/-- The export `sortF64`, called on an array of encodings that the caller moves, returns its
elements in nondecreasing `totalOrder`, as `List.mergeSort` orders them with that comparison. -/
theorem sortF64_master :
    Verified.Master compiled.module compiled.tables "sortF64" compiled.sortF64.bound
      (fun _ => True)
      (fun (xs : Moved (Array UInt64)) ys =>
        ys = (xs.val.toList.mergeSort fun a b => decide (totalOrder a b)).toArray) :=
  .of_trapFree (.ofA compiled.sortF64.trapFree) nofun sortF64_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs ⟨_, _, hxs⟩ _ => sortF64_eq xs.val hxs.values.size_lt

/-- The export `selectF64`, called on an array of encodings that the caller moves and a rank `k`,
returns the element at position `k` of the array in nondecreasing `totalOrder`, and 0 when `k` is
not below the size of the array. -/
theorem selectF64_master :
    Verified.Master compiled.module compiled.tables "selectF64" compiled.selectF64.bound
      (fun _ => True)
      (fun (x : Moved (Array UInt64) × UInt64) y =>
        y = (x.1.val.toList.mergeSort fun a b => decide (totalOrder a b)).getD x.2.toNat 0) :=
  .of_trapFree (.ofA compiled.selectF64.trapFree) nofun selectF64_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ =>
      (selectF64_eq x.1.val x.2 hxs.values.size_lt).trans
        (toArray_getElem!_eq_getD _ _)

/-- The export `lowerBoundF64`, called on an array of encodings in nondecreasing `totalOrder` and
an encoding `v`, returns the number of elements strictly before `v` in `totalOrder`, which is the
least index whose element is not before `v`, or the size of the array when there is none. -/
theorem lowerBoundF64_master :
    Verified.Master compiled.module compiled.tables "lowerBoundF64" compiled.lowerBoundF64.bound
      (fun x : Array UInt64 × UInt64 => ∀ i j, i ≤ j → j < x.1.size → totalOrder x.1[i]! x.1[j]!)
      (fun x y => y = UInt64.ofNat (x.1.toList.countP fun z => decide (totalOrder z x.2 ∧ z ≠ x.2))) :=
  .of_trapFree (.ofA compiled.lowerBoundF64.trapFree) nofun lowerBoundF64_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ hs => lowerBoundF64_eq x.1 x.2 hs hxs.values.size_lt

/-- The export `argsortF64`, called on an array of encodings, returns the stable argsort's
permutation: a permutation of the indices `0, …, n - 1` in whose order the elements are in
nondecreasing `totalOrder`, with the smaller of two indices of elements with the same bits first. -/
theorem argsortF64_master :
    Verified.Master compiled.module compiled.tables "argsortF64" compiled.argsortF64.bound
      (fun _ => True)
      (fun (xs : Array UInt64) (p : Array UInt64) =>
        p.toList.Perm ((List.range xs.size).map UInt64.ofNat) ∧
          p.toList.Pairwise fun i j => totalOrder xs[i.toNat]! xs[j.toNat]! ∧
            (xs[i.toNat]! = xs[j.toNat]! → i < j)) :=
  .of_trapFree (.ofA compiled.argsortF64.trapFree) nofun argsortF64_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs ⟨_, _, hxs⟩ _ => by
      rw [argsortF64_eq xs hxs.values.size_lt]
      exact argsorted_isArgsort xs hxs.values.size_lt

/-- The export `gather`, called on an array of indices `p` and an array `ys`, returns the element of
`ys` at each index of `p`, in the order of `p`, and 0 for an index that is not a position of `ys`. -/
theorem gather_master :
    Verified.Master compiled.module compiled.tables "gather" compiled.gather.bound
      (fun _ => True)
      (fun (x : Array UInt64 × Array UInt64) r => r = x.1.map fun i => x.2[i.toNat]!) :=
  .of_trapFree (.ofA compiled.gather.trapFree) nofun gather_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hp⟩, _⟩ _ => gather_eq x.1 x.2 hp.values.size_lt

/-- The export `mergeRuns`, called on an array of words and valid boundaries of runs in
nondecreasing order, returns the concatenation of the runs in nondecreasing order, as
`List.mergeSort` orders it. -/
theorem mergeRuns_master :
    Verified.Master compiled.module compiled.tables "mergeRuns" compiled.mergeRuns.bound
      (fun x : Array UInt64 × Array UInt64 => ValidRuns x.1 x.2 ∧ RunsSorted x.1 x.2)
      (fun x y => y = ((runs x.1 x.2).mergeSort fun a b => a ≤ b).toArray) :=
  .of_trapFree (.ofA compiled.mergeRuns.trapFree) nofun mergeRuns_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, ⟨_, _, hbs⟩⟩ ⟨hv, hs⟩ =>
      mergeRuns_eq x.1 x.2 hv hs hxs.values.size_lt
        (lt_of_lt_of_le hbs.values.size_lt_memory32 (by norm_num))

/-- The export `mergeF64`, called on an array of encodings that the caller moves and valid
boundaries of runs in nondecreasing `totalOrder`, returns the concatenation of the runs in
nondecreasing `totalOrder`, as `List.mergeSort` orders it with that comparison. -/
theorem mergeF64_master :
    Verified.Master compiled.module compiled.tables "mergeF64" compiled.mergeF64.bound
      (fun x : Moved (Array UInt64) × Array UInt64 =>
        ValidRuns x.1.val x.2 ∧ RunsSortedTotal x.1.val x.2)
      (fun x y => y = ((runs x.1.val x.2).mergeSort fun a b => decide (totalOrder a b)).toArray) :=
  .of_trapFree (.ofA compiled.mergeF64.trapFree) nofun mergeF64_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, ⟨_, _, hbs⟩⟩ ⟨hv, hs⟩ =>
      mergeF64_eq x.1.val x.2 hv hs hxs.values.size_lt
        (lt_of_lt_of_le hbs.values.size_lt_memory32 (by norm_num))

#print axioms key_master
#print axioms unkey_master
#print axioms keyOfFloat_master
#print axioms sortF64_master
#print axioms selectF64_master
#print axioms lowerBoundF64_master
#print axioms argsortF64_master
#print axioms gather_master
#print axioms mergeRuns_master
#print axioms mergeF64_master

end Library.Sorting.FloatKeys
