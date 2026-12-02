module

public import LeanExe.RV32.Proof.Access
public import LeanExe.RV32.Proof.Call
public import LeanExe.RV32.Proof.Divrem
public import LeanExe.RV32.Proof.Pages

@[expose] public section

/-!
The simulation theorem of the RV32IM back end, after `instr_sim` and `list_sim` of
`LeanExe/M7/Proof/Constructs.lean`.  `instr_sim` gives the simulation of every covered form at a
fuel from that of the covered lists at every lower fuel, form by form, and `list_sim` the
simulation of the covered lists at every fuel by strong induction on the fuel with `prog_sim`.
`simulation` states the two as `SimulationStatement`.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The simulation of every covered instruction at fuel `F`, given that of covered lists at every
fuel below `F`. -/
theorem instr_sim {F : Nat} (hP : ∀ g < F, ListSim P σ code g) (inst : Instruction)
    (hcov : coveredInstr inst = true) : InstrSim P σ code F inst := by
  cases inst <;> simp only [coveredInstr, Bool.false_eq_true] at hcov
  case localGet i => exact sim_localGet F i
  case localSet i => exact sim_localSet F i
  case localTee i => exact sim_localTee F i
  case constI64 v => exact sim_constI64 F v
  case const v => exact sim_const F v
  case andI64 => exact sim_andI64 F
  case orI64 => exact sim_orI64 F
  case xorI64 => exact sim_xorI64 F
  case addI64 => exact sim_addI64 F
  case subI64 => exact sim_subI64 F
  case mulI64 => exact sim_mulI64 F
  case eqI64 => exact sim_eqI64 F
  case eq => exact sim_eq F
  case neI64 => exact sim_neI64 F
  case ltUI64 => exact sim_ltUI64 F
  case leUI64 => exact sim_leUI64 F
  case geUI64 => exact sim_geUI64 F
  case ltSI64 => exact sim_ltSI64 F
  case leSI64 => exact sim_leSI64 F
  case eqzI64 => exact sim_eqzI64 F
  case extendUI32 => exact sim_extendUI32 F
  case wrapI64 => exact sim_wrapI64 F
  case shlI64 => exact sim_shlI64 F
  case shrUI64 => exact sim_shrUI64 F
  case shrSI64 => exact sim_shrSI64 F
  case divUI64 => exact sim_divUI64 F
  case remUI64 => exact sim_remUI64 F
  case load64 off => exact sim_load64 F off
  case store64 off => exact sim_store64 F off
  case globalGet i => exact sim_globalGet F i
  case globalSet i => exact sim_globalSet F i
  case memorySize => exact sim_memorySize F
  case memoryGrow => exact sim_memoryGrow F
  case unreachable => exact sim_unreachable F
  case iff pa ra thn els pts rts =>
    simp only [Bool.and_eq_true] at hcov
    cases F with
    | zero => exact sim_zero _
    | succ f => exact sim_iff (hP f (by omega)) pa ra thn els pts rts hcov.1 hcov.2
  case br n => exact sim_br F n
  case br_if n => exact sim_br_if F n
  case ret => exact sim_ret F
  case block pa ra body pts rts =>
    cases F with
    | zero => exact sim_zero _
    | succ f => exact sim_block (hP f (by omega)) pa ra body pts rts hcov
  case loop pa ra body pts rts => exact sim_loop hP pa ra body pts rts hcov
  case call k =>
    cases F with
    | zero => exact sim_zero _
    | succ f => exact sim_call f k

/-- The simulation of covered instruction lists at every fuel. -/
theorem list_sim (F : Nat) : ListSim P σ code F := by
  induction F using Nat.strongRecOn with
  | _ F ih => exact prog_sim (instr_sim ih)

/-- The simulation theorem: at every fuel the lists of covered forms simulate, and every covered
form simulates when the lists simulate at every lower fuel. -/
theorem simulation : SimulationStatement P σ code :=
  fun F => ⟨list_sim F, fun hP inst hcov => instr_sim hP inst hcov⟩

end LeanExe.RV32
