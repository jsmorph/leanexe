module

public import Demos.LineRating.NetworkTheorems
public import Demos.LineRating.NetworkWscc
public import Demos.LineRating.AssessTheorems
public import Demos.LineRating.Verified
public import Verified.Call

@[expose] public section

/-! The module of `Demos/LineRating/Verified.lean`.  `linerating_exports` names the functions of
the exports `rate`, `short`, `check`, and `checkWscc`, and `rate_call`, `short_call`,
`check_call`, and `checkWscc_call` state that each returns, without a trap and from every ready
store, the program's result.  `linerating_rate`, `linerating_short`, `linerating_check`, and
`linerating_checkWscc` add that the module's bytes decode to the module, that its start store is
ready, and that the accepted results satisfy `rate_sound`, `short_sound`, `check_sound`, and
`checkWscc_sound_dc`.  `assess_export`, `assess_callSpec`, and `linerating_assess` state the same
of the export `assess`, which allocates the inputs of its calls, so its call theorem has a premise
on free memory, and whose accepted results satisfy `Demos.LineRating.Assess.assess_safe`.
`check_call` and `checkWscc_call` raise `maxRecDepth`, since their proofs
that the grids' tables follow the test lines' table evaluate the size of that table. -/

namespace Demos.LineRating.Module

open _root_.Demos.LineRating.Verified
open _root_.Demos.LineRating.Spec _root_.Demos.LineRating.Words
open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open _root_.Demos.LineRating.Network.DC
open Set

theorem linerating_exports :
    ({ name := "rate", funcIdx := 31 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "short", funcIdx := 32 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "check", funcIdx := 33 } : Wasm.Export) ∈ compiled.module.exports ∧
      ({ name := "checkWscc", funcIdx := 34 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem rate_call :
    _root_.Verified.Call compiled.module compiled.tables 31 rate (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.rate.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

theorem short_call :
    _root_.Verified.Call compiled.module compiled.tables 32 short (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.short.implements compiled.tables
    (fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩)

set_option maxRecDepth 100000 in
theorem check_call :
    _root_.Verified.Call compiled.module compiled.tables 33 Network.check (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) :=
  _root_.Verified.ImplementsTables.call compiled.check.implements compiled.tables
    (fun _ ht => ⟨1, by decide, List.mem_singleton.mp ht⟩)

set_option maxRecDepth 100000 in
theorem checkWscc_call :
    _root_.Verified.Call compiled.module compiled.tables 34 Network.checkWscc (fun _ _ _ => True)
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

/-- The module's bytes decode to the module, whose export `rate` is function 31, whose start
store is ready, and whose function 31 computes `rate`, whose accepted ratings keep the conductor
of the line that the input names at or below `T_max`. -/
theorem linerating_rate :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "rate", funcIdx := 31 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 31 rate (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (rate xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ),
          x.ModelUntil (Theorems.lineProfile (lineOf xs)) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (rate xs).rating.toNat t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t,
            x.temp u ≤ (Theorems.lineProfile (lineOf xs)).tMax :=
  ⟨linerating_ready.1, linerating_exports.1, linerating_ready.2, rate_call,
    fun _ h _ _ hx hI => Theorems.rate_sound h hx hI⟩

/-- The module's bytes decode to the module, whose export `short` is function 32, whose start
store is ready, and whose function 32 computes `short`, whose accepted durations keep the
conductor of the line that the input names at or below `T_max`. -/
theorem linerating_short :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "short", funcIdx := 32 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 32 short (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (short xs).status = .accepted →
        ∀ (x : Trajectory) (t : ℝ), t ≤ (snapshotOf xs).time + (short xs).duration.toNat →
          x.ShortUntil (Theorems.lineProfile (lineOf xs)) (snapshotOf xs) t →
          x.Carries (snapshotOf xs) (currentOf xs) t →
          ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t,
            x.temp u ≤ (Theorems.lineProfile (lineOf xs)).tMax :=
  ⟨linerating_ready.1, linerating_exports.2.1, linerating_ready.2, short_call,
    fun _ h _ _ ht hx hI => Theorems.short_sound h ht hx hI⟩

/-- The module's bytes decode to the module, whose export `check` is function 33, whose start
store is ready, and whose function 33 computes `check`, whose accepted boxes keep every line's DC
flow within its limit. -/
theorem linerating_check :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "check", funcIdx := 33 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 33 Network.check (fun _ _ _ => True)
        (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (Network.check xs).status = .accepted →
        ∀ p : ℕ → ℝ, InBox (gridOf Network.grid) (boxOf Network.grid xs) p →
          ∀ l < 5, |flow (gridOf Network.grid) p l| ≤ (boxOf Network.grid xs).limit l :=
  ⟨linerating_ready.1, linerating_exports.2.2.1, linerating_ready.2, check_call,
    fun _ h _ hp => Network.Theorems.check_sound h hp⟩

/-- The module's bytes decode to the module, whose export `checkWscc` is function 34, whose start
store is ready, and whose function 34 computes `checkWscc`, whose accepted boxes keep every
line's flow in the DC model of the WSCC grid's reactances within its limit plus the margin. -/
theorem linerating_checkWscc :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "checkWscc", funcIdx := 34 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.Call compiled.module compiled.tables 34 Network.checkWscc
        (fun _ _ _ => True) (fun _ _ _ _ _ => True) ∧
      ∀ xs : Array UInt64, (Network.checkWscc xs).status = .accepted →
        ∀ p θ : ℕ → ℝ, InBox (gridOf Network.wscc) (boxOf Network.wscc xs) p →
          Network.Wscc.model.Solves p θ →
          ∀ l < 9, |Network.Wscc.model.flow θ l| ≤ (boxOf Network.wscc xs).limit l +
            margin (gridOf Network.wscc) (boxOf Network.wscc xs) :=
  ⟨linerating_ready.1, linerating_exports.2.2.2, linerating_ready.2, checkWscc_call,
    fun _ h _ _ hp hθ => Network.Wscc.checkWscc_sound_dc h hp hθ⟩

theorem assess_export :
    ({ name := "assess", funcIdx := 35 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Function 35 returns `assess xs` from every ready store in which `top` can rise by
`compiled.assess.bound xs` bytes within the memory cap, and `top` rises by at most that much. -/
theorem assess_callSpec :
    _root_.Verified.CallSpec compiled.module compiled.tables 35 assess compiled.assess.bound :=
  _root_.Verified.ImplementsTables.call compiled.assess.trapFree compiled.tables
    (_root_.Verified.tables_at [0, 2, 3] (by decide) rfl)

/-- The module's bytes decode to the module, whose export `assess` is function 35, and its start
store is ready.  Function 35 returns `assess xs` within the bound of its allocation, and every
accepted assessment keeps each line 0 to 5 of the WSCC grid at or below its `T_max` under the
premises of `Demos.LineRating.Assess.assess_safe`. -/
theorem linerating_assess :
    (∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module) ∧
      ({ name := "assess", funcIdx := 35 } : Wasm.Export) ∈ compiled.module.exports ∧
      _root_.Verified.Ready compiled.module compiled.tables
        (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
      _root_.Verified.CallSpec compiled.module compiled.tables 35 assess compiled.assess.bound ∧
      ∀ xs : Array UInt64, (assess xs).status = .accepted →
        ∀ (X : ℕ → Trajectory) (inj : ℝ → ℕ → ℝ) (t : ℝ),
          (∀ l < 6, (X l).ModelUntil (LineRating.Theorems.lineProfile l)
            (snapshotOf (Assess.snapshot xs l)) t) →
          (∀ l < 6, ∀ u ∈ Icc ((snapshotOf (Assess.snapshot xs l)).time : ℝ) t,
            ∃ θ, Network.Wscc.model.Solves (inj u) θ ∧
              |(X l).current u| ≤ Assess.kappa * |Network.Wscc.model.flow θ l|) →
          (∀ l < 6, ∀ u ∈ Icc ((snapshotOf (Assess.snapshot xs l)).time : ℝ) t,
            InBox (gridOf Network.wscc) (boxOf Network.wscc (Assess.checkInput xs)) (inj u)) →
          ∀ l < 6, ∀ u ∈ Icc ((snapshotOf (Assess.snapshot xs l)).time : ℝ) t,
            (X l).temp u ≤ (LineRating.Theorems.lineProfile l).tMax :=
  ⟨linerating_ready.1, assess_export, linerating_ready.2, assess_callSpec,
    fun _ h _ _ _ hx hcur hinj => Assess.assess_safe h hx hcur hinj⟩

end Demos.LineRating.Module
