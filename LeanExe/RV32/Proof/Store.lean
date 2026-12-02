module

public import LeanExe.RV32.Proof.Relation

@[expose] public section

/-!
Facts about the relation `StoreRel` of Talos's store to the area, after
`LeanExe/M7/Proof/Store.lean`: `StoreRel.congr` states that the relation survives every change of
memory that keeps the bytes below the stack's limit, under which the area lies.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

theorem StoreRel.congr {P : Platform} {area lim : UInt32} {cap : Nat} {gts : List ValueType}
    {α : Type} {st : Store α} {s t : State} (h : StoreRel P area lim cap gts st s)
    (hmem : ∀ a : UInt32, a.toNat < lim.toNat → t.mem a = s.mem a) :
    StoreRel P area lim cap gts st t := by
  have hb := h.below
  have hl := toNat_lt32 lim
  have hk : ∀ j < areaSize cap, t.mem (area + UInt32.ofNat j) = s.mem (area + UInt32.ofNat j) :=
    fun j hj => hmem _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hgl := h.types.length
  have hg := h.glen
  refine ⟨h.caps, h.cap_lt, h.glen, h.pages, ?_, h.types, fun i hi => ?_, fun j hj => ?_, h.ram,
    h.below⟩
  · rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk' => hk k (by unfold areaSize; omega)]
    exact h.size
  · rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk' => by
        rw [add_ofNat_add]; exact hk _ (by unfold areaSize; omega),
      load32_congr (m := s.mem) (m' := t.mem) fun k hk' => by
        rw [add_ofNat_add]; exact hk _ (by unfold areaSize; omega)]
    exact h.globals i hi
  · rw [hk _ (by unfold areaSize; omega)]
    exact h.bytes j hj

end LeanExe.RV32
