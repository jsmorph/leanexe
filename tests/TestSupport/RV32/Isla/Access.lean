module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
Theorems of `Runs` for the harnesses `isla_footprint_rx` and `isla_footprint_wx` of
`tests/isla/sail-riscv-rv32.diff`, from the traces `rx` and `wx` of `tests/isla/rv32` under the
profile `sys` of `LeanExe/RV32/Isla/Profile.lean`.  The traces of the other forms leave the Sail
model's `rX` and `wX` abstract, and `run` of `LeanExe/RV32/Isla/Trace.lean` gives an abstract call
of `rX` on the register `k` the value `xIdx s k` and one of `wX` the state `setXIdx s k v`.  These
harnesses run the two functions themselves on a register number of 5 symbolic bits, and the
theorems state that the meanings hold for every register of x0 to x31 and every state.  Each proof
takes the 32 registers one at a time, so that the evaluation keeps one path of the trace's 32.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

/-- The field of a harness: the register number `r`. -/
def aFields (r : Fin 32) : Fields := [("r", r.val)]

rv_trace rxT "tests/isla/rv32/rx"
rv_trace wxT "tests/isla/rv32/wx"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `rX` on the register `r` reads `xIdx s r`: the harness sets `nextPC` to it and leaves the state
as it is. -/
theorem rx_runs (P : Platform) (δ : Nat → UInt32) (u : Unknown) (r : Fin 32) (s : State) :
    Runs P δ (sys u) rxT (aFields r) s s
      (fun σ => σ.set "nextPC" (.bits 32 (xIdx s r.val).toNat)) := by
  obtain ⟨k, hk⟩ := r
  iterate 32
    rcases k with _ | k
    rv_runs rxT [aFields, xIdx, Nat.reduceEqDiff, Nat.reduceSub]
  exact absurd hk (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `wX` of the value `v` on the register `r` gives the state `setXIdx s r v`: the harness writes
`nextPC`, whose value the profile leaves unknown, to the register and leaves the registers outside
the model as they are. -/
theorem wx_runs (P : Platform) (δ : Nat → UInt32) (u : Unknown) (r : Fin 32) (s : State) :
    Runs P δ (sys u) wxT (aFields r) s (setXIdx s r.val (.ofNat u.nextPC.toNat)) id := by
  obtain ⟨k, hk⟩ := r
  iterate 32
    rcases k with _ | k
    rv_runs wxT [aFields, setXIdx, Nat.reduceEqDiff, id_eq]
  exact absurd hk (by omega)

#print axioms rx_runs
#print axioms wx_runs

end TestSupport.RV32.Isla
