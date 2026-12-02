module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
Theorems of `Agrees` for the immediate forms of `LeanExe/RV32/Machine.lean`: `ADDI`, `ANDI`, `ORI`,
`XORI`, `SLTI`, `SLTIU`, `SLLI`, `SRLI`, `SRAI`, and `LUI`, from the traces of `tests/isla/rv32`
under the profile `sys` of `LeanExe/RV32/Isla/Profile.lean`.  Each theorem holds for every register
of x0 to x7 in each field, every immediate, every state, every platform, and every sequence of
device values.  The trace sign-extends the 12-bit immediate as a natural number, which
`toNat_sext12` states as the model's `sext 12`.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of an I-type form for the registers `d` and `n` and the immediate `imm`. -/
def iFields (d n : Fin 8) (imm : Fin 4096) : Fields :=
  [("imm", imm.val), ("rs1", n.val), ("rd", d.val)]

/-- The fields of a shift by an immediate for the registers `d` and `n` and the amount `k`. -/
def shFields (d n : Fin 8) (k : Fin 32) : Fields :=
  [("shamt", k.val), ("rs1", n.val), ("rd", d.val)]

rv_trace addiT "tests/isla/rv32/addi"
rv_trace andiT "tests/isla/rv32/andi"
rv_trace oriT "tests/isla/rv32/ori"
rv_trace xoriT "tests/isla/rv32/xori"
rv_trace sltiT "tests/isla/rv32/slti"
rv_trace sltiuT "tests/isla/rv32/sltiu"
rv_trace slliT "tests/isla/rv32/slli"
rv_trace srliT "tests/isla/rv32/srli"
rv_trace sraiT "tests/isla/rv32/srai"
rv_trace luiT "tests/isla/rv32/lui"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `ADDI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem addi_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] addiT (iFields d n imm) (.addi d n imm) s := by
  rv_agrees addiT s [iFields, ← toNat_sext12, ofNat_add32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `ANDI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem andi_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] andiT (iFields d n imm) (.andi d n imm) s := by
  rv_agrees andiT s [iFields, ← toNat_sext12, ofNat_and32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `ORI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem ori_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] oriT (iFields d n imm) (.ori d n imm) s := by
  rv_agrees oriT s [iFields, ← toNat_sext12, ofNat_or32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `XORI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem xori_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] xoriT (iFields d n imm) (.xori d n imm) s := by
  rv_agrees xoriT s [iFields, ← toNat_sext12, ofNat_xor32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLTI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem slti_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sltiT (iFields d n imm) (.slti d n imm) s := by
  rv_agrees sltiT s [iFields, ← toNat_sext12, sint128_ext32, flag, ofNat_zero32, ofNat_one32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLTIU` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem sltiu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (imm : Fin 4096) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sltiuT (iFields d n imm) (.sltiu d n imm) s := by
  rv_agrees sltiuT s [iFields, ← toNat_sext12, sint128_toNat, Int.ofNat_lt, lt_toNat, flag,
    ofNat_zero32, ofNat_one32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLLI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem slli_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (k : Fin 32) (s : State) :
    Agrees P δ (sys u) ["nextPC"] slliT (shFields d n k) (.slli d n k) s := by
  rv_agrees slliT s [shFields, ofNat_slli32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SRLI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem srli_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (k : Fin 32) (s : State) :
    Agrees P δ (sys u) ["nextPC"] srliT (shFields d n k) (.srli d n k) s := by
  rv_agrees srliT s [shFields, ofNat_srli32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SRAI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem srai_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8)
    (k : Fin 32) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sraiT (shFields d n k) (.srai d n k) s := by
  rv_agrees sraiT s [shFields, ofNat_srai32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `LUI` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem lui_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d : Fin 8)
    (imm : Fin 1048576) (s : State) :
    Agrees P δ (sys u) ["nextPC"] luiT ([("imm", imm.val), ("rd", d.val)]) (.lui d imm) s := by
  rv_agrees luiT s [Nat.mul_zero, Nat.add_zero]

#print axioms addi_agrees
#print axioms andi_agrees
#print axioms ori_agrees
#print axioms xori_agrees
#print axioms slti_agrees
#print axioms sltiu_agrees
#print axioms slli_agrees
#print axioms srli_agrees
#print axioms srai_agrees
#print axioms lui_agrees

end TestSupport.RV32.Isla
