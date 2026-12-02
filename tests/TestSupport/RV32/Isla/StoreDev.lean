module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
The theorem of `Agrees` for `SW` with its address in the configuration's MMIO window, from the trace
`sw-dev` of `tests/isla/rv32` under the profile `sys` of `LeanExe/RV32/Isla/Profile.lean`.  The
trace's reset constraint keeps the address word-aligned and from `0x10000000` to `0x11fffffc`, and
the theorem takes the same premise.  It holds for every register of x0 to x7 in each field, every
immediate, every state, every platform, and every sequence of device values, whether the platform
names the address a device's or memory's.  `rv_mem` proves it for each base register in turn; the
trace reads the stored register through Isla's linearized `rX`, which `chainX` states as the
model's.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of `SW` for the registers `n` and `m` and the immediate's parts `imm7` and `imm5`. -/
def sFields (n m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) : Fields :=
  [("imm7", imm7.val), ("rs2", m.val), ("rs1", n.val), ("imm5", imm5.val)]

rv_trace swDevT "tests/isla/rv32/sw-dev"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x0. -/
theorem sw_dev_x0 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 0 < 8)
    (ha : (s.x ⟨0, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨0, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨0, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨0, hk⟩ m imm7 imm5)
      (.sw m ⟨0, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (sext 12 (imm7.val * 32 + imm5.val)) (toNat_sextS imm7 imm5)
      [sFields, fin8_eq] [← toNat_sextS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x1. -/
theorem sw_dev_x1 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 1 < 8)
    (ha : (s.x ⟨1, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨1, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨1, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨1, hk⟩ m imm7 imm5)
      (.sw m ⟨1, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 0 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 0) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x2. -/
theorem sw_dev_x2 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 2 < 8)
    (ha : (s.x ⟨2, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨2, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨2, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨2, hk⟩ m imm7 imm5)
      (.sw m ⟨2, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 1 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 1) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x3. -/
theorem sw_dev_x3 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 3 < 8)
    (ha : (s.x ⟨3, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨3, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨3, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨3, hk⟩ m imm7 imm5)
      (.sw m ⟨3, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 2 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 2) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x4. -/
theorem sw_dev_x4 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 4 < 8)
    (ha : (s.x ⟨4, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨4, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨4, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨4, hk⟩ m imm7 imm5)
      (.sw m ⟨4, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 3 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 3) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x5. -/
theorem sw_dev_x5 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 5 < 8)
    (ha : (s.x ⟨5, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨5, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨5, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨5, hk⟩ m imm7 imm5)
      (.sw m ⟨5, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 4 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 4) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x6. -/
theorem sw_dev_x6 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 6 < 8)
    (ha : (s.x ⟨6, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨6, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨6, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨6, hk⟩ m imm7 imm5)
      (.sw m ⟨6, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 5 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 5) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `sw_dev_agrees` with the base register x7. -/
theorem sw_dev_x7 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (m : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32) (s : State) (hk : 7 < 8)
    (ha : (s.x ⟨7, hk⟩ + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨7, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x ⟨7, hk⟩ + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields ⟨7, hk⟩ m imm7 imm5)
      (.sw m ⟨7, hk⟩ imm7 imm5) s := by
  rv_mem swDevT ha s (regIdx s 6 + sext 12 (imm7.val * 32 + imm5.val))
      (toNat_addrS (regIdx s 6) imm7 imm5) [sFields, fin8_eq]
      [← toNat_addrS, immS_mod32, chainX, writeBytes_store32]

/-- The trace of `SW` in the MMIO window agrees with `exec` for every register of x0 to x7 in each
field, every immediate, and every state whose address is word-aligned and from `0x10000000` to
`0x11fffffc`. -/
theorem sw_dev_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8)
    (imm7 : Fin 128) (imm5 : Fin 32) (s : State)
    (ha : (s.x n + sext 12 (imm7.val * 32 + imm5.val)) % 4 = 0 ∧
      0x10000000 ≤ s.x n + sext 12 (imm7.val * 32 + imm5.val) ∧
      s.x n + sext 12 (imm7.val * 32 + imm5.val) ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] swDevT (sFields n m imm7 imm5) (.sw m n imm7 imm5) s := by
  rcases n with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · exact sw_dev_x0 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x1 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x2 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x3 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x4 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x5 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x6 P δ u m imm7 imm5 s hk ha
  · exact sw_dev_x7 P δ u m imm7 imm5 s hk ha
  · omega

#print axioms sw_dev_agrees

end TestSupport.RV32.Isla
