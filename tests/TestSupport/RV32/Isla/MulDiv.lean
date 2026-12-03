module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
Theorems of `Agrees` for `MUL`, `MULHU`, `DIVU`, and `REMU` of `LeanExe/RV32/Machine.lean`, from the
traces of `tests/isla/rv32` under the profile `sys` of `LeanExe/RV32/Isla/Profile.lean`, in which
`misa` has its M bit set.  Each theorem holds for every register of x0 to x7 in each field, every
state, every platform, and every sequence of device values.  The Sail model computes the product
and the quotient on integers of 128 bits, and the theorems of `DIVU` and `REMU` take the cases of
a zero divisor, for which the trace gives all ones and the dividend.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The fields of an R-type form for the registers `d`, `n`, and `m`. -/
def mFields (d n m : Fin 8) : Fields := [("rs2", m.val), ("rs1", n.val), ("rd", d.val)]

rv_trace mulT "tests/isla/rv32/mul"
rv_trace mulhuT "tests/isla/rv32/mulhu"
rv_trace divuT "tests/isla/rv32/divu"
rv_trace remuT "tests/isla/rv32/remu"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `MUL` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem mul_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] mulT (mFields d n m) (.mul d n m) s := by
  rv_agrees mulT s [mFields, ofNat_mul32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `MULHU` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem mulhu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] mulhuT (mFields d n m) (.mulhu d n m) s := by
  rv_agrees mulhuT s [mFields, ofNat_mulhu32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `DIVU` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem divu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] divuT (mFields d n m) (.divu d n m) s := by
  rv_agrees divuT s [mFields, ext64_32, ofNat_divu32, ofNat_max32, eq_zero_toNat]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `REMU` agrees with `exec` for every register of x0 to x7 in each field, and
every state. -/
theorem remu_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (d n m : Fin 8) (s : State) :
    Agrees P δ (sys u) ["nextPC"] remuT (mFields d n m) (.remu d n m) s := by
  rv_agrees remuT s [mFields, ext64_32, ofNat_remu32, ofNat_toNat_mod32, eq_zero_toNat]

#print axioms mul_agrees
#print axioms mulhu_agrees
#print axioms divu_agrees
#print axioms remu_agrees

end TestSupport.RV32.Isla
