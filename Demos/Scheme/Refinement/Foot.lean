module

public import Demos.Scheme.Refinement.Rep

@[expose] public section

/-! The slots of the representation of a datum.  `footList h w d` lists the slots that represent
the datum `d` at the word `w`: a pair's slot and those of its car and its cdr, a string's or a
vector's slot and its chunks, and the slots of a vector's elements.  A symbol, which interning
shares among data, and an atom have none.  The representation is a tree when the list has no
repeats: no slot serves two parts of the datum.  The reader builds every datum of the program as
such a tree, distinct data share no slot, and the literals that an expansion takes from a datum
are disjoint parts of it, so that part R7 can place the locations of each literal of the reference
on slots of its own. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum)

/-- The slot that a reference word names. -/
def refIdx (w : UInt64) : Nat := (w >>> 3).toNat

/-- The number of elements of a list datum before its first part that is no pair. -/
def listLen : Datum → Nat
  | .pair _ d => listLen d + 1
  | _ => 0

mutual

/-- The slots of the representation of the datum `d` at the word `w`, in a fixed order. -/
def footList (h : Array Slot) : UInt64 → Datum → List Nat
  | w, .pair a d => refIdx w :: (footList h (h[refIdx w]!).a a ++ footList h (h[refIdx w]!).b d)
  | w, .str bs => refIdx w :: chainSlots h Slot.a ((bs.length + 23) / 24) (h[refIdx w]!).b
  | w, .vec e =>
    refIdx w :: (chainSlots h Slot.a ((listLen e + 2) / 3) (h[refIdx w]!).b ++
      elemFoot h (chainSlots h Slot.a ((listLen e + 2) / 3) (h[refIdx w]!).b) 0 e)
  | _, _ => []

/-- The slots of the elements of a vector from element `k`, whose chunks are `cs`, for the list
datum of the remaining elements. -/
def elemFoot (h : Array Slot) (cs : List Nat) : Nat → Datum → List Nat
  | k, .pair a d => footList h (payload h cs k) a ++ elemFoot h cs (k + 1) d
  | _, _ => []

end

/-- The slots of the representation of `d` at `w`, as a set. -/
def FootIn (h : Array Slot) (w : UInt64) (d : Datum) (j : Nat) : Prop := j ∈ footList h w d

end Demos.Scheme.Refinement
