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
    h.below, h.aligned⟩
  · rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk' => hk k (by unfold areaSize; omega)]
    exact h.size
  · rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk' => by
        rw [add_ofNat_add]; exact hk _ (by unfold areaSize; omega),
      load32_congr (m := s.mem) (m' := t.mem) fun k hk' => by
        rw [add_ofNat_add]; exact hk _ (by unfold areaSize; omega)]
    exact h.globals i hi
  · rw [hk _ (by unfold areaSize; omega)]
    exact h.bytes j hj

/-- The number of the word of four bytes, the lowest first. -/
theorem toNat_bytes32 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [Nat.reducePow] at h0 h1 h2 h3
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
    toNat_shiftLeft32 _ 8 8 rfl (by decide) (by rw [UInt8.toNat_toUInt32]; omega),
    toNat_shiftLeft32 _ 16 16 rfl (by decide) (by rw [UInt8.toNat_toUInt32]; omega),
    toNat_shiftLeft32 _ 24 24 rfl (by decide) (by rw [UInt8.toNat_toUInt32]; omega),
    UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
    or_add_shift (x := b0.toNat) (y := b1.toNat) (k := 8) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8) (y := b2.toNat) (k := 16) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) (y := b3.toNat) (k := 24)
      (by omega)]
  omega

/-- The number of the word that `load32` reads from four bytes that `f` gives. -/
theorem toNat_load32_of {m : UInt32 → UInt8} {a : UInt32} {f : Nat → UInt8}
    (h : ∀ k < 4, m (a + UInt32.ofNat k) = f k) :
    (load32 m a).toNat =
      (f 0).toNat + 256 * (f 1).toNat + 65536 * (f 2).toNat + 16777216 * (f 3).toNat := by
  have e0 : m a = f 0 := by
    have := h 0 (by decide)
    rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] at this
  have e1 : m (a + 1) = f 1 := h 1 (by decide)
  have e2 : m (a + 2) = f 2 := h 2 (by decide)
  have e3 : m (a + 3) = f 3 := h 3 (by decide)
  unfold load32
  rw [e0, e1, e2, e3]
  exact toNat_bytes32 _ _ _ _

/-- A store of the word that a load read leaves the memory as it was. -/
theorem store32_load32 (m : UInt32 → UInt8) (a : UInt32) : store32 m a (load32 m a) = m := by
  funext b
  simp only [store32]
  split
  · rename_i hlt
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ b = a + UInt32.ofNat k := by
      refine ⟨(b - a).toNat, ?_, ?_⟩
      · rw [UInt32.lt_iff_toNat_lt] at hlt; exact hlt
      · apply UInt32.toNat_inj.mp
        have := toNat_lt32 a
        have := toNat_lt32 b
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_sub]
        simp only [Nat.reducePow]
        omega
    have hd : a + UInt32.ofNat k - a = UInt32.ofNat k := by
      rw [UInt32.add_comm, UInt32.add_sub_cancel]
    rw [hd]
    apply UInt8.toNat_inj.mp
    have e := toNat_byte (load32 m a) (UInt32.ofNat k) k
      (by rw [UInt32.toNat_ofNat']; simp only [Nat.reducePow]; omega) hk
    rw [UInt8.toNat_toUInt32] at e
    rw [e, toNat_load32_of (f := fun j => m (a + UInt32.ofNat j)) fun j _ => rfl]
    have h0 := (m (a + UInt32.ofNat 0)).toNat_lt
    have h1 := (m (a + UInt32.ofNat 1)).toNat_lt
    have h2 := (m (a + UInt32.ofNat 2)).toNat_lt
    have h3 := (m (a + UInt32.ofNat 3)).toNat_lt
    simp only [Nat.reducePow] at h0 h1 h2 h3
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.mul_zero, Nat.reduceMul, Nat.reducePow] <;> omega
  · rfl

end LeanExe.RV32
