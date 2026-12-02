module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
Theorems of `Agrees` for the register forms of `LeanExe/RV32/Machine.lean` other than those of the
M extension, from the traces of `tests/isla/rv32` under the profile `sys` of
`LeanExe/RV32/Isla/Profile.lean`.  Each theorem holds for every register of x0 to x7 in each field,
every state, every platform, and every sequence of device values.  `make rv32-isla` elaborates the
module and prints the axioms of its theorems.  `rv_agrees` of `LeanExe/RV32/Isla/Check.lean`
proves each theorem with the lemmas of `LeanExe/RV32/Isla/Arith.lean` that turn the trace's value
into the model's.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of an R-type form for the registers `d`, `n`, and `m`. -/
def rFields (d n m : Fin 8) : Fields := [("rs2", m.val), ("rs1", n.val), ("rd", d.val)]

rv_trace addT "tests/isla/rv32/add"
rv_trace subT "tests/isla/rv32/sub"
rv_trace andT "tests/isla/rv32/and"
rv_trace orT "tests/isla/rv32/or"
rv_trace xorT "tests/isla/rv32/xor"
rv_trace sllT "tests/isla/rv32/sll"
rv_trace srlT "tests/isla/rv32/srl"
rv_trace sraT "tests/isla/rv32/sra"
rv_trace sltT "tests/isla/rv32/slt"
rv_trace sltuT "tests/isla/rv32/sltu"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `ADD` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem add_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] addT (rFields d n m) (.add d n m) s := by
  rv_agrees addT s [rFields, ofNat_add32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SUB` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem sub_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] subT (rFields d n m) (.sub d n m) s := by
  rv_agrees subT s [rFields, ofNat_sub32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `AND` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem and_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] andT (rFields d n m) (.and d n m) s := by
  rv_agrees andT s [rFields, ofNat_and32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `OR` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem or_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] orT (rFields d n m) (.or d n m) s := by
  rv_agrees orT s [rFields, ofNat_or32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `XOR` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem xor_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] xorT (rFields d n m) (.xor d n m) s := by
  rv_agrees xorT s [rFields, ofNat_xor32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLL` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem sll_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sllT (rFields d n m) (.sll d n m) s := by
  rv_agrees sllT s [rFields, ofNat_sll32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SRL` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem srl_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] srlT (rFields d n m) (.srl d n m) s := by
  rv_agrees srlT s [rFields, ofNat_srl32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SRA` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem sra_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sraT (rFields d n m) (.sra d n m) s := by
  rv_agrees sraT s [rFields, ofNat_sra32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLT` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem slt_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sltT (rFields d n m) (.slt d n m) s := by
  rv_agrees sltT s [rFields, sint128_ext32, flag, ofNat_zero32, ofNat_one32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `SLTU` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem sltu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] sltuT (rFields d n m) (.sltu d n m) s := by
  rv_agrees sltuT s [rFields, sint128_toNat, Int.ofNat_lt, lt_toNat, flag, ofNat_zero32,
    ofNat_one32]

#print axioms add_agrees
#print axioms sub_agrees
#print axioms and_agrees
#print axioms or_agrees
#print axioms xor_agrees
#print axioms sll_agrees
#print axioms srl_agrees
#print axioms sra_agrees
#print axioms slt_agrees
#print axioms sltu_agrees

end TestSupport.RV32.Isla
