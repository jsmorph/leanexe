module

public import LeanExe.RV32.Proof.Area

@[expose] public section

/-!
The simulation of `load64` and `store64`, after `LeanExe/M7/Proof/Access.lean` and the memory
lemmas of `LeanExe/M7/Proof/Store.lean`.  `run_bounds` runs the bounds test of `boundsList`: from
a state whose address has a high word of 0 and a low word that `off` leaves within the size word,
both long branches skip their jumps to the stub of an access outside memory, and x5 ends with the
memory's address plus the address.  `StoreRel.load` and `StoreRel.write` relate the two words at
the memory's byte `y` to Talos's `read64` and `write64`.  An access outside memory traps in Talos,
whose outcome gives no claim, so the proofs follow the model only through accesses inside memory,
whose address has a high word of 0.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Words of 64 bits -/

/-- Byte `k` of a 64-bit word. -/
def byte8 (w : UInt64) (k : Nat) : UInt8 := (w >>> UInt64.ofNat (8 * k)).toUInt8

theorem toNat_byte8 (x : UInt64) {k : Nat} (hk : k < 8) :
    (byte8 x k).toNat = x.toNat / 2 ^ (8 * k) % 256 := by
  unfold byte8
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, show 8 * k % 2 ^ 64 % 64 = 8 * k by omega]

/-- The low word of a 64-bit word whose bytes, the lowest first, lie from `a`. -/
theorem toNat_load32_lo {m : UInt32 → UInt8} {a : UInt32} {x : UInt64}
    (h : ∀ k < 4, m (a + UInt32.ofNat k) = byte8 x k) :
    (load32 m a).toNat = x.toNat % 4294967296 := by
  rw [toNat_load32_of h, toNat_byte8 x (by decide), toNat_byte8 x (by decide),
    toNat_byte8 x (by decide), toNat_byte8 x (by decide)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.reduceMul, Nat.reducePow]
  omega

/-- The high word of a 64-bit word whose bytes 4 to 7 lie from `a`. -/
theorem toNat_load32_hi {m : UInt32 → UInt8} {a : UInt32} {x : UInt64}
    (h : ∀ k < 4, m (a + UInt32.ofNat k) = byte8 x (4 + k)) :
    (load32 m a).toNat = x.toNat / 4294967296 % 4294967296 := by
  rw [toNat_load32_of h, toNat_byte8 x (by decide), toNat_byte8 x (by decide),
    toNat_byte8 x (by decide), toNat_byte8 x (by decide)]
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  omega

/-- The two words of the slot at `a` whose bytes are those of `x` are `x`'s low and high words. -/
theorem load32_slot {m : UInt32 → UInt8} {a : UInt32} {x : UInt64}
    (h : ∀ k < 8, m (a + UInt32.ofNat k) = byte8 x k) :
    load32 m a = x.toUInt32 ∧ load32 m (a + UInt32.ofNat 4) = (x >>> 32).toUInt32 := by
  have hx : x.toNat < 18446744073709551616 := x.toNat_lt_size
  constructor <;> apply UInt32.toNat_inj.mp
  · rw [toNat_load32_lo fun k hk => h k (by omega), UInt64.toNat_toUInt32]
  · rw [toNat_load32_hi fun k hk => by rw [add_ofNat_add]; exact h (4 + k) (by omega),
      toNat_hi64]
    omega

theorem toNat_shiftLeft64 (x j : UInt64) (n : Nat) (hj : j.toNat = n) (hn : n < 64)
    (hx : x.toNat * 2 ^ n < 18446744073709551616) : (x <<< j).toNat = x.toNat * 2 ^ n := by
  rw [UInt64.toNat_shiftLeft, hj, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]
  exact Nat.mod_eq_of_lt hx

/-- The number of the 8 bytes from `b` that `read64` reads, the lowest first. -/
theorem toNat_read64 (m : Mem) (b : UInt32) :
    (m.read64 b).toNat = (m.bytes b.toNat).toNat + 256 * (m.bytes (b.toNat + 1)).toNat +
      65536 * (m.bytes (b.toNat + 2)).toNat + 16777216 * (m.bytes (b.toNat + 3)).toNat +
      4294967296 * (m.bytes (b.toNat + 4)).toNat +
      1099511627776 * (m.bytes (b.toNat + 5)).toNat +
      281474976710656 * (m.bytes (b.toNat + 6)).toNat +
      72057594037927936 * (m.bytes (b.toNat + 7)).toNat := by
  simp only [Mem.read64]
  generalize m.bytes b.toNat = b0
  generalize m.bytes (b.toNat + 1) = b1
  generalize m.bytes (b.toNat + 2) = b2
  generalize m.bytes (b.toNat + 3) = b3
  generalize m.bytes (b.toNat + 4) = b4
  generalize m.bytes (b.toNat + 5) = b5
  generalize m.bytes (b.toNat + 6) = b6
  generalize m.bytes (b.toNat + 7) = b7
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  have h7 := b7.toNat_lt
  simp only [Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
    UInt64.toNat_or, UInt64.toNat_or,
    toNat_shiftLeft64 _ 8 8 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 16 16 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 24 24 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 32 32 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 40 40 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 48 48 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    toNat_shiftLeft64 _ 56 56 rfl (by decide) (by rw [UInt8.toNat_toUInt64]; omega),
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
    or_add_shift (x := b0.toNat) (y := b1.toNat) (k := 8) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8) (y := b2.toNat) (k := 16) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) (y := b3.toNat) (k := 24)
      (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24)
      (y := b4.toNat) (k := 32) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32) (y := b5.toNat) (k := 40) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40) (y := b6.toNat) (k := 48) (by omega),
    or_add_shift (x := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48) (y := b7.toNat) (k := 56)
      (by omega)]
  omega

/-- Byte `k` of the word that `read64` reads from `b` is the memory's byte `b + k`. -/
theorem byte8_read64 (m : Mem) (b : UInt32) {k : Nat} (hk : k < 8) :
    byte8 (m.read64 b) k = m.bytes (b.toNat + k) := by
  apply UInt8.toNat_inj.mp
  rw [toNat_byte8 _ hk, toNat_read64]
  have h0 := (m.bytes b.toNat).toNat_lt
  have h1 := (m.bytes (b.toNat + 1)).toNat_lt
  have h2 := (m.bytes (b.toNat + 2)).toNat_lt
  have h3 := (m.bytes (b.toNat + 3)).toNat_lt
  have h4 := (m.bytes (b.toNat + 4)).toNat_lt
  have h5 := (m.bytes (b.toNat + 5)).toNat_lt
  have h6 := (m.bytes (b.toNat + 6)).toNat_lt
  have h7 := (m.bytes (b.toNat + 7)).toNat_lt
  simp only [Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.add_zero, Nat.mul_zero, Nat.reduceMul, Nat.reducePow] <;> omega

/-- Byte `k` of the 8 bytes that `write64` writes from `y`, as a number. -/
theorem toNat_write64_at (m : Mem) (y : UInt32) (v : UInt64) {k : Nat} (hk : k < 8) :
    ((m.write64 y v).bytes (y.toNat + k)).toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  have and255 : ∀ x : Nat, x &&& 255 = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [Mem.write64, and255, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow] <;> omega

theorem write64_outside (m : Mem) (y : UInt32) (v : UInt64) {j : Nat}
    (h : j < y.toNat ∨ y.toNat + 8 ≤ j) : (m.write64 y v).bytes j = m.bytes j := by
  have h0 : j ≠ y.toNat := by omega
  have h1 : j ≠ y.toNat + 1 := by omega
  have h2 : j ≠ y.toNat + 2 := by omega
  have h3 : j ≠ y.toNat + 3 := by omega
  have h4 : j ≠ y.toNat + 4 := by omega
  have h5 : j ≠ y.toNat + 5 := by omega
  have h6 : j ≠ y.toNat + 6 := by omega
  have h7 : j ≠ y.toNat + 7 := by omega
  simp only [Mem.write64, h0, h1, h2, h3, h4, h5, h6, h7, ite_false]

/-- The byte at the offset `o` within the four bytes of a word store at the offset `x` from `c`, as
a number. -/
theorem toNat_store32_off_at {m : UInt32 → UInt8} {c v : UInt32} {x o : Nat}
    (hx : x + 4 ≤ 4294967296) (h1 : x ≤ o) (h2 : o < x + 4) :
    (store32 m (c + UInt32.ofNat x) v (c + UInt32.ofNat o)).toNat =
      v.toNat / 2 ^ (8 * (o - x)) % 256 := by
  have hd : c + UInt32.ofNat o - (c + UInt32.ofNat x) = UInt32.ofNat (o - x) := by
    apply UInt32.toNat_inj.mp
    rw [toNat_sub_offsets c (by omega) (by omega), UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  have hlt : c + UInt32.ofNat o - (c + UInt32.ofNat x) < 4 := by
    rw [hd, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', show (4 : UInt32).toNat = 4 from rfl]
    simp only [Nat.reducePow]
    omega
  have e := toNat_byte v (UInt32.ofNat (o - x)) (o - x)
    (by rw [UInt32.toNat_ofNat']; simp only [Nat.reducePow]; omega) (by omega)
  rw [UInt8.toNat_toUInt32] at e
  simp only [store32, hlt, ↓reduceIte]
  rw [hd]
  exact e

/-! ## The store relation and Talos's memory -/

/-- The two words of the memory's 8 bytes from `y`, within its size, are those of Talos's
`read64`. -/
theorem StoreRel.load {area lim : UInt32} {cap : Nat} {gts : List ValueType}
    {α : Type} {st : Store α} {s : State} (h : StoreRel P area lim cap gts st s) {y : Nat}
    (hy : y + 8 ≤ st.mem.pages * 65536) :
    load32 s.mem (area + UInt32.ofNat (4096 + y)) = (st.mem.read64 (UInt32.ofNat y)).toUInt32 ∧
      load32 s.mem (area + UInt32.ofNat (4096 + y + 4)) =
        (st.mem.read64 (UInt32.ofNat y) >>> 32).toUInt32 := by
  have hcap : st.mem.pages * 65536 ≤ cap * 65536 := Nat.mul_le_mul_right _ h.pages.2
  have hc := h.cap_lt
  have hyn : (UInt32.ofNat y).toNat = y := by
    rw [UInt32.toNat_ofNat']; simp only [Nat.reducePow]; omega
  have e := load32_slot (m := s.mem) (a := area + UInt32.ofNat (4096 + y))
    (x := st.mem.read64 (UInt32.ofNat y)) fun k hk => by
      rw [add_ofNat_add, show 4096 + y + k = 4096 + (y + k) by omega, h.bytes _ (by omega),
        byte8_read64 _ _ hk, hyn]
  rwa [add_ofNat_add] at e

/-- The relation after the stores of the two words of `v` at byte `y` of the memory, within its
size, which Talos's `write64` writes. -/
theorem StoreRel.write {area lim : UInt32} {cap : Nat} {gts : List ValueType}
    {α : Type} {st : Store α} {s t : State} (h : StoreRel P area lim cap gts st s) {y : Nat}
    (hy : y + 8 ≤ st.mem.pages * 65536) {v : UInt64}
    (hmem : t.mem = store32 (store32 s.mem (area + UInt32.ofNat (4096 + y)) v.toUInt32)
      (area + UInt32.ofNat (4096 + y + 4)) (v >>> 32).toUInt32) :
    StoreRel P area lim cap gts { st with mem := st.mem.write64 (UInt32.ofNat y) v } t := by
  have hcap : st.mem.pages * 65536 ≤ cap * 65536 := Nat.mul_le_mul_right _ h.pages.2
  have hc := h.cap_lt
  have hgl := h.glen
  have hlen := h.types.length
  have hyn : (UInt32.ofNat y).toNat = y := by
    rw [UInt32.toNat_ofNat']; simp only [Nat.reducePow]; omega
  have hfar : ∀ o, o < 4096 + y ∨ 4096 + y + 8 ≤ o → o < 4294967296 →
      t.mem (area + UInt32.ofNat o) = s.mem (area + UInt32.ofNat o) := fun o ho ho' => by
    rw [hmem, store32_off_far (by omega) ho' (by omega), store32_off_far (by omega) ho' (by omega)]
  refine ⟨h.caps, h.cap_lt, h.glen, h.pages, ?_, h.types, fun i hi => ?_, fun j hj => ?_, h.ram,
    h.below, h.aligned⟩
  · rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk => hfar k (by omega) (by omega)]
    exact h.size
  · change i < st.globals.globals.length at hi
    have hi' : i < gts.length := by omega
    rw [load32_congr (m := s.mem) (m' := t.mem) fun k hk => by
        rw [add_ofNat_add]; exact hfar _ (by omega) (by omega),
      load32_congr (m := s.mem) (m' := t.mem) fun k hk => by
        rw [add_ofNat_add]; exact hfar _ (by omega) (by omega)]
    exact h.globals i hi
  · show t.mem (area + UInt32.ofNat (4096 + j)) = (st.mem.write64 (UInt32.ofNat y) v).bytes j
    by_cases hin : y ≤ j ∧ j < y + 8
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ j = y + k := ⟨j - y, by omega, by omega⟩
      have hv := UInt64.toNat_lt v
      simp only [Nat.reducePow] at hv
      have hT : ((st.mem.write64 (UInt32.ofNat y) v).bytes (y + k)).toNat =
          v.toNat / 2 ^ (8 * k) % 256 := by
        have := toNat_write64_at st.mem (UInt32.ofNat y) v hk
        rwa [hyn] at this
      apply UInt8.toNat_inj.mp
      rw [hT, hmem]
      by_cases hk4 : k < 4
      · rw [store32_off_far (by omega) (by omega) (by omega),
          toNat_store32_off_at (by omega) (by omega) (by omega), UInt64.toNat_toUInt32,
          show 4096 + (y + k) - (4096 + y) = k by omega]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [Nat.mul_zero, Nat.reduceMul, Nat.reducePow] <;> omega
      · rw [toNat_store32_off_at (by omega) (by omega) (by omega), toNat_hi64,
          show 4096 + (y + k) - (4096 + y + 4) = k - 4 by omega]
        rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [Nat.mul_zero, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] <;> omega
    · rw [hfar _ (by omega) (by omega), write64_outside _ _ _ (by rw [hyn]; omega)]
      exact h.bytes j hj

/-- The size word's number, the memory's size in bytes less 8, for a memory of one page. -/
theorem StoreRel.size_toNat {area lim : UInt32} {gts : List ValueType} {α : Type}
    {st : Store α} {s : State} (h : StoreRel P area lim areaPages gts st s) :
    (load32 s.mem area).toNat = st.mem.pages * 65536 - 8 ∧ 1 ≤ st.mem.pages ∧
      st.mem.pages ≤ 1 := by
  have hp := h.pages
  have hp1 : st.mem.pages ≤ 1 := hp.2
  refine ⟨?_, hp.1, hp1⟩
  rw [h.size, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- Byte `w + off` of the memory: the memory's address plus `w` plus `off` is the area's byte
`4096 + w + off`. -/
theorem memAddr (A : AreaShared) (w : UInt32) (off : Nat) :
    A.memory + w + UInt32.ofNat off = A.header + UInt32.ofNat (4096 + (w.toNat + off)) := by
  unfold AreaShared.memory
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat, UInt32.toNat_ofNat', Nat.reducePow,
    Nat.reduceMod]
  omega

/-! ## Aligned accesses -/

theorem alignedOne_load64 {α : Type} {f : Nat} {m : Module} {st : Store α} {sl : Locals}
    {off : UInt32} {env : HostEnv α} (h : AlignedOne (f + 1) m st sl (.load64 off) env) :
    (∀ a vs, sl.values = .i32 a :: vs → a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536 →
      (a.toNat + off.toNat) % 8 = 0) ∧
    (∀ a vs, sl.values = .i64 a :: vs → a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536 →
      (a.toUInt32.toNat + off.toNat) % 8 = 0) := by
  refine ⟨fun a vs hv => ?_, fun a vs hv => ?_⟩ <;> simp only [AlignedOne, hv] at h <;> exact h

theorem alignedOne_store64 {α : Type} {f : Nat} {m : Module} {st : Store α} {sl : Locals}
    {off : UInt32} {env : HostEnv α} (h : AlignedOne (f + 1) m st sl (.store64 off) env) :
    (∀ v a vs, sl.values = .i64 v :: .i32 a :: vs →
      a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536 → (a.toNat + off.toNat) % 8 = 0) ∧
    (∀ v a vs, sl.values = .i64 v :: .i64 a :: vs →
      a.toNat + off.toNat + 8 ≤ st.mem.pages * 65536 → (a.toUInt32.toNat + off.toNat) % 8 = 0) := by
  refine ⟨fun v a vs hv => ?_, fun v a vs hv => ?_⟩ <;> simp only [AlignedOne, hv] at h <;>
    exact h

/-! ## The bounds test -/

/-- A conditional branch that `Instr.bTo` builds, taken. -/
theorem steps_bTo_taken {u : State} {mk : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr} {off : Int}
    (hc : CodeAt code u.pc [Instr.bTo mk off])
    (he : exec P σ (Instr.bTo mk off) u = jump u (u.pc + UInt32.ofInt off))
    (h4 : (u.pc + UInt32.ofInt off) % 4 = 0) :
    Steps P σ code 1 u { u with pc := u.pc + UInt32.ofInt off } := by
  rw [jump_ok u h4] at he
  exact steps_exec hc he (Steps.refl _)

theorem slotRun_add (d r1 r2 : Fin 8) (s : State) :
    slotRun P σ [.add d r1 r2] s = { s.setX d (s.x r1 + s.x r2) with pc := s.pc + 4 } :=
  rfl

/-- The bounds test of an access at the offset `off`, at most 2,040, from the address whose words
lie in the slot at the offset `x` from the frame's base: when the address's high word is 0 and its
low word plus `off` is at most the size word, the model passes both long branches and reaches the
test's end with the memory's address plus the address in x5 and with what `Keeps` names and the
memory unchanged, in 11 steps. -/
theorem run_bounds {b : Nat} {A : AreaShared} {x off : Nat} {a : UInt32} {o1 o2 : Int}
    (hc : CodeAt code a (boundsList b A x off o1 o2)) {s : State} (hpc : s.pc = a)
    (ha : a.toNat % 4 = 0) (hx0 : b ≤ x + 2048) (hx1 : x + 4 < b + 2048)
    (hw0 : WordOk P (s.base b + UInt32.ofNat x))
    (hw1 : WordOk P (s.base b + UInt32.ofNat (x + 4))) (hwh : WordOk P A.header)
    (hoff : off ≤ 2040)
    (hhi : load32 s.mem (s.base b + UInt32.ofNat (x + 4)) = 0)
    (hin : (load32 s.mem (s.base b + UInt32.ofNat x)).toNat + off ≤
      (load32 s.mem A.header).toNat) :
    ∃ t, Steps P σ code 11 s t ∧ t.pc = after a 13 ∧ Keeps s t ∧ t.mem = s.mem ∧
      t.x 5 = A.memory + load32 s.mem (s.base b + UInt32.ofNat x) := by
  unfold boundsList at hc
  rw [← hpc] at hc
  obtain ⟨c6, c7⟩ := CodeAt.append.mp hc
  obtain ⟨c5, c6'⟩ := CodeAt.append.mp c6
  obtain ⟨c4, c5'⟩ := CodeAt.append.mp c5
  obtain ⟨c3, c4'⟩ := CodeAt.append.mp c4
  obtain ⟨c2, c3'⟩ := CodeAt.append.mp c3
  obtain ⟨cL, cA⟩ := CodeAt.cons.mp c3'
  -- the address's words and the header's address
  have hok : SlotsOk P s.sp (ld2 b 3 4 x ++ liWord 5 A.header.toNat) :=
    slotsOk_append
      (slotsOk_lw (t := 3) (by decide) hx0 (by omega) hw0
      (slotsOk_lw (t := 4) (by decide) (by omega) hx1 hw1 (slotsOk_nil _)))
      (slotsOk_ops (liWord_ops 5 (by decide) _))
  obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok c2
  obtain ⟨m0, s0, x30, x40, -⟩ := slotRun_ld34 (P := P) (σ := σ) s hx0 hx1
  obtain ⟨m1, -⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.header.toNat)
    (slotRun P σ (ld2 b 3 4 x) s)
  obtain ⟨x51, xo⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.header)
    (slotRun P σ (ld2 b 3 4 x) s)
  rw [UInt32.ofNat_toNat] at x51
  have x31 := xo 3 (by decide)
  have x41 := xo 4 (by decide)
  rw [x30] at x31
  rw [x40, hhi] at x41
  rw [← slotRun_append] at m1 x51 x31 x41
  rw [m0] at m1
  generalize hu1 : slotRun P σ (ld2 b 3 4 x ++ liWord 5 A.header.toNat) s = u1
    at r1 p1 k1 m1 x51 x31 x41
  generalize hlo : load32 s.mem (s.base b + UInt32.ofNat x) = lo at x31 hin ⊢
  have hp1 : u1.pc = after a 4 := by rw [p1, hpc]; addr_eq
  -- the size word, less `off`
  rw [show s.pc + UInt32.ofNat (4 * (ld2 b 3 4 x ++ liWord 5 A.header.toNat).length) = u1.pc by
    rw [p1]] at cL
  have e2 := exec_lw_ok (P := P) (σ := σ) (s := u1) (t := 6) (n := 5) (imm := 0)
    (by show WordOk P (u1.x 5 + sext 12 0); rw [sext_small (by decide), x51]; simpa using hwh)
  rw [show sext 12 (0 : Fin 4096).val = 0 from sext_small (k := 0) (by decide), x51,
    UInt32.add_zero, m1] at e2
  generalize hu2 : ({ u1.setX 6 (load32 s.mem A.header) with pc := u1.pc + 4 } : State) = u2
    at e2
  have r2 : Steps P σ code 1 u1 u2 := steps_exec cL e2 (.refl _)
  have k2 : Keeps u1 u2 := by
    rw [← hu2]; exact ((Keeps.refl u1).setX _ (by decide) (by decide)).withPc _
  have hp2 : u2.pc = after a 5 := by rw [← hu2]; show u1.pc + 4 = _; rw [hp1]; addr_eq
  have u2m : u2.mem = s.mem := by rw [← hu2]; exact (State.setX_mem _ _ _).trans m1
  have u23 : u2.x 3 = lo := by rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (by decide), x31]
  have u24 : u2.x 4 = 0 := by rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (by decide), x41]
  have u26 : u2.x 6 = load32 s.mem A.header := by
    rw [← hu2, State.x_withPc, State.x_setX_same _ _ _ (by decide)]
  rw [show s.pc + UInt32.ofNat (4 * (ld2 b 3 4 x ++ liWord 5 A.header.toNat).length) + 4 =
    u2.pc by rw [hp2, hpc]; addr_eq] at cA
  have hokA : SlotsOk P u2.sp [.addi 6 6 (imm12 (-(off : Int)))] :=
    slotsOk_ops rfl
  obtain ⟨r3, p3, k3⟩ := steps_slots (σ := σ) hokA cA
  rw [slotRun_addi, sext_imm12 (by omega) (by omega)] at r3 p3 k3
  generalize hu3 : ({ u2.setX 6 (u2.x 6 + UInt32.ofInt (-(off : Int))) with pc := u2.pc + 4 } :
    State) = u3 at r3 p3 k3
  have hp3 : u3.pc = after a 6 := by rw [p3, hp2]; addr_eq
  have u3m : u3.mem = s.mem := by rw [← hu3]; exact (State.setX_mem _ _ _).trans u2m
  have u33 : u3.x 3 = lo := by rw [← hu3, State.x_withPc, State.x_setX_ne _ _ (by decide), u23]
  have u34 : u3.x 4 = 0 := by rw [← hu3, State.x_withPc, State.x_setX_ne _ _ (by decide), u24]
  have u36 : u3.x 6 = load32 s.mem A.header - UInt32.ofNat off := by
    rw [← hu3, State.x_withPc, State.x_setX_same _ _ _ (by decide), u26]
    apply UInt32.toNat_inj.mp
    have := toNat_lt32 (load32 s.mem A.header)
    rw [UInt32.toNat_add, toNat_ofInt32, UInt32.toNat_sub, UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  -- `BEQ x4, x0` over the jump to the stub
  obtain ⟨cB1, cJ1⟩ := CodeAt.cons.mp c4'
  replace cB1 := cB1.at_eq (b := u3.pc) (by rw [hp3, hpc]; addr_eq)
  have hp4' : u3.pc + UInt32.ofInt 8 = after a 8 := by rw [hp3]; addr_eq
  have r4 := steps_bTo_taken (P := P) (σ := σ) cB1
    (by rw [exec_bTo_beq 4 0 (by decide) (by decide) (by decide) u3, u34, State.x_zero]; rfl)
    (by rw [hp4']; exact mod4_of_toNat (after_mod4 ha 8))
  rw [hp4'] at r4
  -- `BGEU x6, x3` over the jump to the stub
  obtain ⟨cB2, cJ2⟩ := CodeAt.cons.mp c5'
  replace cB2 := cB2.at_eq (b := ({ u3 with pc := after a 8 } : State).pc)
    (by show _ = after a 8; rw [hpc]; addr_eq)
  have hle : u3.x 3 ≤ u3.x 6 := by
    rw [u33, u36, UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']
      simp only [Nat.reducePow]
      omega), UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  have hp5' : ({ u3 with pc := after a 8 } : State).pc + UInt32.ofInt 8 = after a 10 := by
    show after a 8 + _ = _; addr_eq
  have r5 := steps_bTo_taken (P := P) (σ := σ) cB2
    (by
      rw [exec_bTo_bgeu 6 3 (by decide) (by decide) (by decide)]
      exact ite_eq_left hle)
    (by rw [hp5']; exact mod4_of_toNat (after_mod4 ha 10))
  rw [hp5'] at r5
  -- the memory's address plus the address
  replace c6' := c6'.at_eq
    (b := ({ ({ u3 with pc := after a 8 } : State) with pc := after a 10 } : State).pc)
    (by show _ = after a 10; rw [hpc]; addr_eq)
  have hokM : SlotsOk P u3.sp (liWord 5 A.memory.toNat ++ [.add 5 5 3]) :=
    slotsOk_ops (by
      rw [List.all_append, liWord_ops 5 (by decide)]
      rfl)
  have c6'' : CodeAt code ({ ({ u3 with pc := after a 8 } : State) with pc := after a 10 } :
      State).pc (liWord 5 A.memory.toNat ++ [.add 5 5 3]) :=
    CodeAt.append.mpr ⟨c6', c7.at_eq (by
      show _ = after a 10 + UInt32.ofNat (4 * (liWord 5 A.memory.toNat).length)
      rw [hpc]; addr_eq)⟩
  obtain ⟨r6, p6, k6⟩ := steps_slots (σ := σ) hokM (s := { ({ u3 with pc := after a 8 } : State)
    with pc := after a 10 }) c6''
  have hu6 := slotRun_append (P := P) (σ := σ) (liWord 5 A.memory.toNat) [.add 5 5 3]
    { ({ u3 with pc := after a 8 } : State) with pc := after a 10 }
  obtain ⟨x56, xo6⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.memory)
    { ({ u3 with pc := after a 8 } : State) with pc := after a 10 }
  obtain ⟨m6, -⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.memory.toNat)
    { ({ u3 with pc := after a 8 } : State) with pc := after a 10 }
  rw [UInt32.ofNat_toNat] at x56
  refine ⟨_, (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))).mono (by
    simp only [ld2, liWord, List.length_append, List.length_cons, List.length_nil]; omega),
    by rw [p6]; show after a 10 + _ = _; addr_eq,
    k1.trans (k2.trans (k3.trans (((Keeps.refl u3).withPc _).trans
      (((Keeps.refl _).withPc _).trans k6)))), ?_, ?_⟩
  · rw [hu6, slotRun_add]
    exact (State.setX_mem _ _ _).trans (m6.trans u3m)
  · rw [hu6, slotRun_add, State.x_withPc, State.x_setX_same _ _ _ (by decide), x56,
      xo6 3 (by decide)]
    show A.memory + u3.x 3 = _
    rw [u33]

end LeanExe.RV32
