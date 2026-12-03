module

public import Demos.Scheme.Verified
public import Demos.Scheme.MachineResults
public import Verified.Call
public import Verified.ChargeFacts

@[expose] public section

/-! The call of the compiled interpreter.  Function 177, the export `run`, called from a ready store
with the words `mode`, `cap`, `outCap`, and `fuel` and a borrowed buffer of source bytes, returns
without a trap a new buffer that holds `run mode cap outCap fuel src`, the bytes that native Lean
computes, and leaves a ready store.  The heap's top rises by at most `runBound cap outCap` bytes:
the arena's block of five words for each of `min cap 2^24` slots, the block of the output buffer's
`outSize outCap` words followed by the mark stack's word for each slot, and the result's buffer of
at most `outSize outCap` bytes, for every program and every number of steps, where `outSize outCap`
is `min outCap 2^24` or 1 when `outCap` is 0.  `repeatedEscape_call` states that the export returns
status 0 and `(13 3)` for the bytes of the repeated-escape program, the outcome that the reference
semantics gives it (`Demos.Scheme.MachineResults.repeatedEscape_agrees`). -/

namespace Demos.Scheme.Machine

open Wasm LeanExe.Pipeline

theorem run_export :
    ({ name := "run", funcIdx := 177 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The module has one export named `run`. -/
theorem run_export_unique :
    compiled.module.exports.filter (fun e => e.name == "run") =
      [({ name := "run", funcIdx := 177 } : Wasm.Export)] := by
  decide +kernel

/-- The allocation bound of `run`. -/
def runBound (cap outCap : UInt64) : Nat :=
  Verified.blockCost ((min cap MAXCAP).toNat * 5) +
    Verified.blockCost (outSize outCap + min cap MAXCAP).toNat +
    Verified.Bytes.allocationCost (outSize outCap).toNat

/-- The bound of the repeated-escape call's arguments. -/
theorem runBound_512_64 : runBound 512 64 = 25312 := by decide

/-- A step allocates nothing. -/
theorem step_bound (src : LeanExe.Bytes) (m : Machine) :
    compiled.step.bound (names, src, { val := m }) = 0 :=
  compiled.step.bound_eq names src m

/-- The size of the result's buffer is at most the output buffer's. -/
theorem toNat_min_le (a b : UInt64) : (min a b).toNat ≤ b.toNat := by
  rw [UInt64.min_def]
  split
  · exact UInt64.le_iff_toNat_le.mp ‹_›
  · exact le_rfl

/-- `run` allocates at most `runBound cap outCap` bytes. -/
theorem run_bound (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) :
    compiled.run.bound (mode, cap, outCap, fuel, src) ≤ runBound cap outCap := by
  rw [compiled.run.bound_eq, compiled.runWith.bound_eq, compiled.initMachine.bound_eq,
    compiled.finish.bound_eq]
  exact Nat.add_le_add_left (Verified.allocationCost_mono (toNat_min_le _ _)) _

/-- Function 177, called with the words and a borrowed buffer of source bytes, returns `run` of
them without a trap. -/
theorem run_callSpec :
    Verified.CallSpec compiled.module compiled.tables 177
      (fun x : UInt64 × UInt64 × UInt64 × UInt64 × LeanExe.Bytes =>
        run x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) compiled.run.bound :=
  Verified.ImplementsTables.call compiled.run.trapFree compiled.tables
    (Verified.tables_at [0] (by decide) rfl)

/-- The bytes of `compiled.module` decode to the module, whose export `run` is function 177 and
whose start store is ready.  Called from a ready store with the words `mode`, `cap`, `outCap`, and
`fuel`, the source bytes `src` at the root `root` with the length `len`, and room for `top` to
rise by `runBound cap outCap` bytes, function 177 returns without a trap the root and the length
of a buffer that holds `run mode cap outCap fuel src`.  It leaves a ready store in which every
region of the heap before the call keeps its bytes, and `top` rises by at most the bound. -/
theorem run_call :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
    ({ name := "run", funcIdx := 177 } : Wasm.Export) ∈ compiled.module.exports ∧
    Verified.Ready compiled.module compiled.tables (Verified.initialHeap compiled.tables)
      compiled.module.initialStore ∧
    ∀ (env : HostEnv Unit) (heap : Heap) (store : Store Unit) (mode cap outCap fuel root len : UInt64)
      (src : LeanExe.Bytes),
      Verified.Ready compiled.module compiled.tables heap store →
      Bytes.Rep heap store root len src →
      heap.Within store compiled.module (runBound cap outCap) →
      Runs false env compiled.module 177 store
        [.i64 len, .i64 root, .i64 fuel, .i64 outCap, .i64 cap, .i64 mode] fun final values =>
          ∃ root' len' : UInt64, values = [.i64 len', .i64 root'] ∧ ∃ heap' : Heap,
            Bytes.Rep heap' final root' len' (run mode cap outCap fuel src) ∧
            Verified.Ready compiled.module compiled.tables heap' final ∧
            (∀ r, heap.Region r → 0 < r.2 →
              (∀ a, r.1 ≤ a → a < r.1 + r.2 → final.mem.bytes a = store.mem.bytes a) ∧
                heap'.Region r) ∧
            heap'.top.toNat ≤ heap.top.toNat + runBound cap outCap := by
  obtain ⟨bytes, henc, hdec, _⟩ := compiled.bytes
  refine ⟨⟨bytes, henc, hdec⟩, run_export, Verified.Ready.initial rfl compiled.initial,
    fun env heap store mode cap outCap fuel root len src hR hsrc hroom => ?_⟩
  have hb := run_bound mode cap outCap fuel src
  refine (run_callSpec env heap store
    [.i64 mode, .i64 cap, .i64 outCap, .i64 fuel, .i64 root, .i64 len]
    (mode, cap, outCap, fuel, src) hR
    ⟨[.i64 mode], [.i64 cap, .i64 outCap, .i64 fuel, .i64 root, .i64 len], rfl, rfl,
      ⟨[.i64 cap], [.i64 outCap, .i64 fuel, .i64 root, .i64 len], rfl, rfl,
        ⟨[.i64 outCap], [.i64 fuel, .i64 root, .i64 len], rfl, rfl,
          ⟨[.i64 fuel], [.i64 root, .i64 len], rfl, rfl, ⟨root, len, rfl, hsrc⟩⟩⟩⟩⟩
    rfl (hroom.mono hb)).mono ?_
  intro final values ⟨heap', ⟨root', len', hv, hrep⟩, hR', _, hkeep, _, htop⟩
  refine ⟨root', len', ?_, heap', hrep, hR', hkeep, by omega⟩
  have := congrArg List.reverse hv
  simpa using this

/-- The bytes of `compiled.module` decode to the module, whose export `run` is function 177.
Called from a ready store on the bytes of the repeated-escape program, with an arena of 512 slots,
an output buffer of 64 bytes, 1,000 steps, and room for `runBound 512 64` bytes, function 177
returns a buffer that holds status 0 and `(13 3)`. -/
theorem repeatedEscape_call :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
    ({ name := "run", funcIdx := 177 } : Wasm.Export) ∈ compiled.module.exports ∧
    ∀ (env : HostEnv Unit) (heap : Heap) (store : Store Unit) (root len : UInt64),
      Verified.Ready compiled.module compiled.tables heap store →
      Bytes.Rep heap store root len MachineResults.repeatedEscapeSrc →
      heap.Within store compiled.module (runBound 512 64) →
      Runs false env compiled.module 177 store
        [.i64 len, .i64 root, .i64 1000, .i64 64, .i64 512, .i64 2] fun final values =>
          ∃ root' len' : UInt64, values = [.i64 len', .i64 root'] ∧ ∃ heap' : Heap,
            ∃ out : LeanExe.Bytes, Bytes.Rep heap' final root' len' out ∧
              out.data.data.toList = 0 :: Demos.Scheme.Semantics.bytes "(13 3)" := by
  refine ⟨run_call.1, run_export, fun env heap store root len hR hsrc hroom => ?_⟩
  refine (run_call.2.2.2 env heap store 2 512 64 1000 root len _ hR hsrc hroom).mono ?_
  intro final values ⟨root', len', hv, heap', hrep, _⟩
  exact ⟨root', len', hv, heap', _, hrep, MachineResults.repeatedEscape_runWith⟩

#print axioms run_bound
#print axioms runBound_512_64
#print axioms run_export_unique
#print axioms run_callSpec
#print axioms run_call
#print axioms repeatedEscape_call

end Demos.Scheme.Machine
