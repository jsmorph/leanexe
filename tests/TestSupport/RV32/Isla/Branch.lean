module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
Theorems of `Agrees` for the branches and jumps of `LeanExe/RV32/Machine.lean`: `BEQ`, `BNE`, `BLT`,
`BGE`, `BLTU`, `BGEU`, `JAL`, and `JALR`, from the traces of `tests/isla/rv32` under the profile
`sys` of `LeanExe/RV32/Isla/Profile.lean`.  Each theorem holds for every register of x0 to x7 in
each field, every offset, every state, every platform, and every sequence of device values.  The
trace writes the target as a natural number, which `bTarget`, `jTarget`, and `jalrTarget` state as
the model's.  The model stops at a target that is not a multiple of 4, where the trace continues or
raises Sail's exception, so the theorems cover the targets that are multiples of 4.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of a B-type branch for the registers `n` and `m` and the offset's fields. -/
def bFields (n m : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) : Fields :=
  [("b12", b12.val), ("imm6", imm6.val), ("rs2", m.val), ("rs1", n.val), ("imm4", imm4.val),
    ("b11", b11.val)]

/-- The fields of `JAL` for the register `d` and the offset's fields. -/
def jFields (d : Fin 8) (b20 : Fin 2) (imm10 : Fin 1024) (b11 : Fin 2) (imm8 : Fin 256) : Fields :=
  [("b20", b20.val), ("imm10", imm10.val), ("b11", b11.val), ("imm8", imm8.val), ("rd", d.val)]

/-- The fields of `JALR` for the registers `d` and `n` and the immediate `imm`. -/
def iFields (d n : Fin 8) (imm : Fin 4096) : Fields :=
  [("imm", imm.val), ("rs1", n.val), ("rd", d.val)]

rv_trace beqT "tests/isla/rv32/beq"
rv_trace bneT "tests/isla/rv32/bne"
rv_trace bltT "tests/isla/rv32/blt"
rv_trace bgeT "tests/isla/rv32/bge"
rv_trace bltuT "tests/isla/rv32/bltu"
rv_trace bgeuT "tests/isla/rv32/bgeu"
rv_trace jalT "tests/isla/rv32/jal"
rv_trace jalrT "tests/isla/rv32/jalr"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BEQ` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem beq_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] beqT (bFields n m b12 imm6 imm4 b11)
      (.beq n m b12 imm6 imm4 b11) s := by
  rv_branch beqT s (s.x n = s.x m) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BNE` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem bne_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] bneT (bFields n m b12 imm6 imm4 b11)
      (.bne n m b12 imm6 imm4 b11) s := by
  rv_branch bneT s (s.x n ≠ s.x m) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BLT` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem blt_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] bltT (bFields n m b12 imm6 imm4 b11)
      (.blt n m b12 imm6 imm4 b11) s := by
  rv_branch bltT s (sint (s.x n) < sint (s.x m)) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget, sint128_ext32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BGE` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem bge_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] bgeT (bFields n m b12 imm6 imm4 b11)
      (.bge n m b12 imm6 imm4 b11) s := by
  rv_branch bgeT s (sint (s.x m) ≤ sint (s.x n)) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget, sint128_ext32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BLTU` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem bltu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] bltuT (bFields n m b12 imm6 imm4 b11)
      (.bltu n m b12 imm6 imm4 b11) s := by
  rv_branch bltuT s (s.x n < s.x m) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget, sint128_toNat, Int.ofNat_lt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `BGEU` agrees with `exec` for every register of x0 to x7 in each field, every
offset, and every state. -/
theorem bgeu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (n m : Fin 8) (b12 : Fin 2)
    (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) (s : State) :
    Agrees P δ (sys u) ["nextPC"] bgeuT (bFields n m b12 imm6 imm4 b11)
      (.bgeu n m b12 imm6 imm4 b11) s := by
  rv_branch bgeuT s (s.x m ≤ s.x n) (s.pc + bOffset b12 imm6 imm4 b11)
    [bFields, bTarget, sint128_toNat, Int.ofNat_le]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `JAL` agrees with `exec` for every register of x0 to x7, every offset, and every
state. -/
theorem jal_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d : Fin 8) (b20 : Fin 2)
    (imm10 : Fin 1024) (b11 : Fin 2) (imm8 : Fin 256) (s : State) :
    Agrees P δ (sys u) ["nextPC"] jalT (jFields d b20 imm10 b11 imm8) (.jal d b20 imm10 b11 imm8)
      s := by
  rv_jump jalT (s.pc + jOffset b20 imm10 b11 imm8) [jFields, jTarget]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `JALR` agrees with `exec` for every register of x0 to x7 in each field, every
immediate, and every state. -/
theorem jalr_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n : Fin 8) (imm : Fin 4096)
    (s : State) :
    Agrees P δ (sys u) ["nextPC"] jalrT (iFields d n imm) (.jalr d n imm) s := by
  rv_jump jalrT ((s.x n + sext 12 imm.val) &&& 0xFFFFFFFE) [iFields, jalrTarget]

#print axioms beq_agrees
#print axioms bne_agrees
#print axioms blt_agrees
#print axioms bge_agrees
#print axioms bltu_agrees
#print axioms bgeu_agrees
#print axioms jal_agrees
#print axioms jalr_agrees

end TestSupport.RV32.Isla
