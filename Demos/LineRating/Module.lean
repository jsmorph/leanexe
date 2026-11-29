module

public import Demos.LineRating.NetworkTheorems
public import Demos.LineRating.Verified
public import Verified.Call

@[expose] public section

/-! The module of `Demos/LineRating/Verified.lean`.  `linerating_exports` names the functions of
the exports `rate`, `short`, and `check`, and `rate_call`, `short_call`, and `check_call` state
that each returns, without a trap and from every ready store, the program's result.
`linerating_rate`, `linerating_short`, and `linerating_check` add that the module's bytes decode
to the module, that its start store is ready, and that the accepted results satisfy
`rate_sound`, `short_sound`, and `check_sound`. -/

namespace Demos.LineRating.Module

open _root_.Demos.LineRating.Verified
open _root_.Demos.LineRating.Spec _root_.Demos.LineRating.Words
open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open Set

theorem linerating_exports :
    ({ name := "rate", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "short", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "check", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "checkWscc", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem rate_call :
    _root_.Verified.Call compiled.module compiled.tables 21 rate (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.rate.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

theorem short_call :
    _root_.Verified.Call compiled.module compiled.tables 22 short (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.short.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

theorem check_call :
    _root_.Verified.Call compiled.module compiled.tables 23 Network.check (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.check.implements compiled.tables
    (fun _ ht => ⟨1, by decide, List.mem_singleton.mp ht⟩)

theorem checkWscc_call :
    _root_.Verified.Call compiled.module compiled.tables 24 Network.checkWscc (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.checkWscc.implements compiled.tables
    (fun _ ht => ⟨2, by decide, List.mem_singleton.mp ht⟩)

theorem linerating_ready :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore := by
  obtain ⟨bytes, henc, hdec, _⟩ := compiled.bytes
  exact ⟨⟨bytes, henc, hdec⟩, _root_.Verified.Ready.initial rfl compiled.initial⟩

/-- The module's bytes decode to the module, whose export `rate` is function 21, whose start
store is ready, and whose function 21 computes `rate`, whose accepted ratings keep the conductor
at or below `T_max`. -/
theorem linerating_rate :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "rate", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 21 rate (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (rate xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ), x.ModelUntil (profileOf line) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (rate xs).rating.toNat t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf line).tMax :=
  ⟨linerating_ready.1, linerating_exports.1, linerating_ready.2, rate_call,
    fun _ h _ _ hx hI => Theorems.rate_sound h hx hI⟩

/-- The module's bytes decode to the module, whose export `short` is function 22, whose start
store is ready, and whose function 22 computes `short`, whose accepted durations keep the
conductor at or below `T_max`. -/
theorem linerating_short :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "short", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 22 short (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (short xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ), t ≤ (snapshotOf xs).time + (short xs).duration.toNat →
          x.ShortUntil (profileOf line) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (currentOf xs) t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf line).tMax :=
  ⟨linerating_ready.1, linerating_exports.2.1, linerating_ready.2, short_call,
    fun _ h _ _ ht hx hI => Theorems.short_sound h ht hx hI⟩

/-- The module's bytes decode to the module, whose export `check` is function 23, whose start
store is ready, and whose function 23 computes `check`, whose accepted boxes keep every line's DC
flow within its limit. -/
theorem linerating_check :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "check", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 23 Network.check (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (Network.check xs).status = .accepted →
        ∀ p : ℕ → ℝ, InBox (gridOf Network.grid) (boxOf Network.grid xs) p →
          ∀ l < 5, |flow (gridOf Network.grid) p l| ≤ (boxOf Network.grid xs).limit l :=
  ⟨linerating_ready.1, linerating_exports.2.2.1, linerating_ready.2, check_call,
    fun _ h _ hp => Network.Theorems.check_sound h hp⟩

end Demos.LineRating.Module
