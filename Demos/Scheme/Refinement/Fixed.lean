module

public import Demos.Scheme.Refinement.Collect

@[expose] public section

/-! The slots that the reading and the preparation leave fixed (question 38).  Lemma B counts the
program's slots `P`, the slots in use at the start of the evaluation, apart from the space of a
configuration; it needs that no rule writes a traced field of these slots but a symbol's value
(`Keep` writes only the fields that `storeField` admits, and `FixedKind` admits only a symbol's
field `b`) and that their traced fields refer to slots in use (`Anchored`), so that no allocation
turns such a field into a reference out of `P`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine

/-- The word `w` refers to no slot, or to a slot in use below `t`. -/
def Anchored (h : Array Slot) (t : Nat) (w : UInt64) : Prop :=
  ∀ j, 1 ≤ j → j < 2 ^ 61 → w = ref j → Used h t j

/-- No store write changes a field of a slot of the kind word `kind` but a symbol's value: no cell,
no mutable pair, and no mutable chunk. -/
def FixedKind (kind : UInt64) : Prop :=
  ∀ f, storeField kind f = true → kindByte kind = K_SYMBOL ∧ f = 1

/-- The slot `i` is fixed: its kind is `FixedKind`, and its traced fields but a symbol's value refer
to slots in use. -/
def SlotFixed (h : Array Slot) (t : Nat) (i : Nat) : Prop :=
  FixedKind (h[i]!).kind ∧
    ∀ f, Traced (h[i]!).kind f → ¬ (kindByte (h[i]!).kind = K_SYMBOL ∧ f = 1) →
      Anchored h t ((h[i]!).field f)

/-- Every slot in use is fixed. -/
def SlotsFixed (m : Machine) : Prop :=
  ∀ i, Used m.heap m.top.toNat i → SlotFixed m.heap m.top.toNat i

end Demos.Scheme.Refinement
