module

public import Demos.LineRating.NetworkTheorems
public import Demos.LineRating.NetworkWscc
public import Demos.LineRating.Verified
public import Verified.Call

@[expose] public section

/-! The module of `Demos/LineRating/Verified.lean`.  `linerating_exports` names the functions of
the exports `rate`, `short`, `check`, and `checkWscc`, and `rate_call`, `short_call`,
`check_call`, and `checkWscc_call` state that each returns, without a trap and from every ready
store, the program's result.  `linerating_rate`, `linerating_short`, `linerating_check`, and
`linerating_checkWscc` add that the module's bytes decode to the module, that its start store is
ready, and that the accepted results satisfy `rate_sound`, `short_sound`, `check_sound`, and
`checkWscc_sound_dc`.  `check_call` and `checkWscc_call` raise `maxRecDepth`, since their proofs
that the grids' tables follow the test lines' table evaluate the size of that table. -/

namespace Demos.LineRating.Module

open _root_.Demos.LineRating.Verified
open _root_.Demos.LineRating.Spec _root_.Demos.LineRating.Words
open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open _root_.Demos.LineRating.Network.DC
open Set

theorem linerating_exports :
    ({ name := "rate", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "short", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "check", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "checkWscc", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem rate_call :
    _root_.Verified.Call compiled.module compiled.tables 22 rate (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.rate.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

theorem short_call :
    _root_.Verified.Call compiled.module compiled.tables 23 short (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.short.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

set_option maxRecDepth 100000 in
theorem check_call :
    _root_.Verified.Call compiled.module compiled.tables 24 Network.check (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.check.implements compiled.tables
    (fun _ ht => ⟨1, by decide, List.mem_singleton.mp ht⟩)

set_option maxRecDepth 100000 in
theorem checkWscc_call :
    _root_.Verified.Call compiled.module compiled.tables 25 Network.checkWscc (fun _ _ _ => True)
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

/-- The module's bytes decode to the module, whose export `rate` is function 22, whose start
store is ready, and whose function 22 computes `rate`, whose accepted ratings keep the conductor
of the line that the input names at or below `T_max`. -/
theorem linerating_rate :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "rate", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 22 rate (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (rate xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ),
          x.ModelUntil (Theorems.lineProfile (lineOf xs)) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (rate xs).rating.toNat t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t,
            x.temp u ≤ (Theorems.lineProfile (lineOf xs)).tMax :=
  ⟨linerating_ready.1, linerating_exports.1, linerating_ready.2, rate_call,
    fun _ h _ _ hx hI => Theorems.rate_sound h hx hI⟩

/-- The module's bytes decode to the module, whose export `short` is function 23, whose start
store is ready, and whose function 23 computes `short`, whose accepted durations keep the
conductor of the line that the input names at or below `T_max`. -/
theorem linerating_short :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "short", funcIdx := 23 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 23 short (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (short xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ), t ≤ (snapshotOf xs).time + (short xs).duration.toNat →
          x.ShortUntil (Theorems.lineProfile (lineOf xs)) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (currentOf xs) t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t,
            x.temp u ≤ (Theorems.lineProfile (lineOf xs)).tMax :=
  ⟨linerating_ready.1, linerating_exports.2.1, linerating_ready.2, short_call,
    fun _ h _ _ ht hx hI => Theorems.short_sound h ht hx hI⟩

/-- The module's bytes decode to the module, whose export `check` is function 24, whose start
store is ready, and whose function 24 computes `check`, whose accepted boxes keep every line's DC
flow within its limit. -/
theorem linerating_check :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "check", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 24 Network.check (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (Network.check xs).status = .accepted →
        ∀ p : ℕ → ℝ, InBox (gridOf Network.grid) (boxOf Network.grid xs) p →
          ∀ l < 5, |flow (gridOf Network.grid) p l| ≤ (boxOf Network.grid xs).limit l :=
  ⟨linerating_ready.1, linerating_exports.2.2.1, linerating_ready.2, check_call,
    fun _ h _ hp => Network.Theorems.check_sound h hp⟩

/-- The module's bytes decode to the module, whose export `checkWscc` is function 25, whose start
store is ready, and whose function 25 computes `checkWscc`, whose accepted boxes keep every
line's flow in the DC model of the WSCC grid's reactances within its limit plus the margin. -/
theorem linerating_checkWscc :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "checkWscc", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 25 Network.checkWscc
        (fun _ _ _ => True) (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (Network.checkWscc xs).status = .accepted →
        ∀ p θ : ℕ → ℝ, InBox (gridOf Network.wscc) (boxOf Network.wscc xs) p →
          Network.Wscc.model.Solves p θ →
          ∀ l < 9, |Network.Wscc.model.flow θ l| ≤ (boxOf Network.wscc xs).limit l +
            margin (gridOf Network.wscc) (boxOf Network.wscc xs) :=
  ⟨linerating_ready.1, linerating_exports.2.2.2, linerating_ready.2, checkWscc_call,
    fun _ h _ _ hp hθ => Network.Wscc.checkWscc_sound_dc h hp hθ⟩

end Demos.LineRating.Module
