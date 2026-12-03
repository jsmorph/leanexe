module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
The theorem of `Agrees` for `LW` with its address in the configuration's MMIO window, from the trace
`lw-dev` of `tests/isla/rv32` under the profile `sys` of `LeanExe/RV32/Isla/Profile.lean`.  The
trace's reset constraint keeps the address word-aligned and from `0x10000000` to `0x11fffffc`, and
the theorem takes the same premise.  It holds for every register of x0 to x7 in each field, every
immediate, every state, every platform, and every sequence of device values, whether the platform
names the address a device's or memory's.  `rv_mem` proves it for each base register in turn.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of `LW` for the registers `d` and `n` and the immediate `imm`. -/
def iFields (d n : Fin 8) (imm : Fin 4096) : Fields :=
  [("imm", imm.val), ("rs1", n.val), ("rd", d.val)]

rv_trace lwDevT "tests/isla/rv32/lw-dev"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x0. -/
theorem lw_dev_x0 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 0 < 8)
    (ha : (s.x ⟨0, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨0, hk⟩ + sext 12 imm.val ∧
      s.x ⟨0, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨0, hk⟩ imm) (.lw d ⟨0, hk⟩ imm) s := by
  rv_mem lwDevT ha s (sext 12 imm.val) (toNat_sext12 imm) [iFields] [← toNat_sext12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x1. -/
theorem lw_dev_x1 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 1 < 8)
    (ha : (s.x ⟨1, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨1, hk⟩ + sext 12 imm.val ∧
      s.x ⟨1, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨1, hk⟩ imm) (.lw d ⟨1, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 0 + sext 12 imm.val) (toNat_addr (regIdx s 0) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x2. -/
theorem lw_dev_x2 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 2 < 8)
    (ha : (s.x ⟨2, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨2, hk⟩ + sext 12 imm.val ∧
      s.x ⟨2, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨2, hk⟩ imm) (.lw d ⟨2, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 1 + sext 12 imm.val) (toNat_addr (regIdx s 1) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x3. -/
theorem lw_dev_x3 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 3 < 8)
    (ha : (s.x ⟨3, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨3, hk⟩ + sext 12 imm.val ∧
      s.x ⟨3, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨3, hk⟩ imm) (.lw d ⟨3, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 2 + sext 12 imm.val) (toNat_addr (regIdx s 2) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x4. -/
theorem lw_dev_x4 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 4 < 8)
    (ha : (s.x ⟨4, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨4, hk⟩ + sext 12 imm.val ∧
      s.x ⟨4, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨4, hk⟩ imm) (.lw d ⟨4, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 3 + sext 12 imm.val) (toNat_addr (regIdx s 3) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x5. -/
theorem lw_dev_x5 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 5 < 8)
    (ha : (s.x ⟨5, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨5, hk⟩ + sext 12 imm.val ∧
      s.x ⟨5, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨5, hk⟩ imm) (.lw d ⟨5, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 4 + sext 12 imm.val) (toNat_addr (regIdx s 4) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x6. -/
theorem lw_dev_x6 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 6 < 8)
    (ha : (s.x ⟨6, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨6, hk⟩ + sext 12 imm.val ∧
      s.x ⟨6, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨6, hk⟩ imm) (.lw d ⟨6, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 5 + sext 12 imm.val) (toNat_addr (regIdx s 5) imm) [iFields]
      [← toNat_addr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The case of `lw_dev_agrees` with the base register x7. -/
theorem lw_dev_x7 (P : Platform) (δ : Nat → UInt32) (u : Unknown)
    (d : Fin 8) (imm : Fin 4096) (s : State) (hk : 7 < 8)
    (ha : (s.x ⟨7, hk⟩ + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x ⟨7, hk⟩ + sext 12 imm.val ∧
      s.x ⟨7, hk⟩ + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d ⟨7, hk⟩ imm) (.lw d ⟨7, hk⟩ imm) s := by
  rv_mem lwDevT ha s (regIdx s 6 + sext 12 imm.val) (toNat_addr (regIdx s 6) imm) [iFields]
      [← toNat_addr]

/-- The trace of `LW` in the MMIO window agrees with `exec` for every register of x0 to x7 in each
field, every immediate, and every state whose address is word-aligned and from `0x10000000` to
`0x11fffffc`. -/
theorem lw_dev_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State)
    (ha : (s.x n + sext 12 imm.val) % 4 = 0 ∧
      0x10000000 ≤ s.x n + sext 12 imm.val ∧
      s.x n + sext 12 imm.val ≤ 0x11fffffc) :
    Agrees P δ (sys u) ["nextPC"] lwDevT (iFields d n imm) (.lw d n imm) s := by
  rcases n with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  · exact lw_dev_x0 P δ u d imm s hk ha
  · exact lw_dev_x1 P δ u d imm s hk ha
  · exact lw_dev_x2 P δ u d imm s hk ha
  · exact lw_dev_x3 P δ u d imm s hk ha
  · exact lw_dev_x4 P δ u d imm s hk ha
  · exact lw_dev_x5 P δ u d imm s hk ha
  · exact lw_dev_x6 P δ u d imm s hk ha
  · exact lw_dev_x7 P δ u d imm s hk ha
  · omega

#print axioms lw_dev_agrees

end TestSupport.RV32.Isla
