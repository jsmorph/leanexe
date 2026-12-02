module

public import LeanExe.RV32.Isla.Arith
public import LeanExe.RV32.Isla.TraceDef

@[expose] public section

/-!
The theorem of `Agrees` for `FENCE.I` of `LeanExe/RV32/Machine.lean`, from the trace of
`tests/isla/rv32/fencei` under the profile `sys` of `LeanExe/RV32/Isla/Profile.lean`.  The opcode
has no field.  The Sail model's execution of `FENCE.I` calls the primitive `sail_barrier` with
`Barrier_RISCV_i`, which Isla records as an `abstract-primop` event and the trace semantics steps
over without effect, so the trace writes `nextPC` and the program counter and nothing else.
`rv_agrees` does not apply: the opcode has no field, so the word's equation holds by `rfl`, and
the proof opens `Agrees` with the steps of `rv_agrees` otherwise.
-/

namespace TestSupport.RV32.Isla

open LeanExe.RV32 LeanExe.RV32.Isla
open LeanExe.A64.Isla (Footprint Fields Opcode)

rv_trace fenceiT "tests/isla/rv32/fencei"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The trace of `FENCE.I` agrees with `exec` for every state. -/
theorem fencei_agrees (P : Platform) (δ : Nat → UInt32) (u : Unknown) (s : State) :
    Agrees P δ (sys u) ["nextPC"] fenceiT [] .fencei s := by
  refine ⟨by decide, by decide, decode_word (by rfl), fun σ hσ _ hs => ?_⟩
  rv_reads [fenceiT, sys_get, sys] at hσ
  simp only [exec, Option.some.injEq] at hs
  subst hs
  rv_outcome fenceiT σ hσ (((State.pc s).toNat + 4) % 4294967296) []

#print axioms fencei_agrees

end TestSupport.RV32.Isla
