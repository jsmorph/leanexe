module

public import Demos.Scheme.Refinement.PrepSpec
public import Demos.Scheme.Refinement.ReadSpec
public import Demos.Scheme.Refinement.ReadLex
public import Demos.Scheme.Refinement.ExpandBase

@[expose] public section

/-! The costs of the reading and the preparation against the program's length (part G8).

The data that the reference reader gives from `n` bytes have at most `4 * n` constructors and data
together (`readProgram_weight`): `readDatum` takes at least `(datumSize d + 3) / 4` bytes for the
datum `d` (`RefReach.read_size`), so each datum's constructors and the datum itself fit in its
bytes.  The preparation's cost `prepCost` is at most 65 times that weight, since a datum's
expansion weight `datumCost` is at most twice its constructors (`datumCost_le`), so at most
`260 * n` (`prepCost_le`).  The reading's cost `readCost` is `8 * n + 16` by its definition, and
the two together are at most `268 * n + 16` for the program of the export `run`
(`readCost_prepCost_le`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Datum readAll readDatum skipAtmosphere)
open RefReach

/-- The data that `readAll` reads from `input` after the data `acc` weigh at most `acc`'s weight
and four for each byte of `input`, a datum weighing its constructors and 1 (`accW`). -/
theorem readAll_accW (fuel : Nat) : ∀ (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat)
    (input : List UInt8) (acc ds : List Datum), readAll fuel P p input acc = .ok ds →
    accW ds ≤ accW acc + 4 * input.length := by
  induction fuel with
  | zero => intro P p input acc ds h; simp [readAll] at h
  | succ fuel ih =>
    intro P p0 input acc ds h
    have hs := skip_length false p0 input
    rcases hsk : skipAtmosphere false p0 input with ⟨p, bs⟩
    rw [hsk] at hs
    simp only at hs
    simp only [readAll, hsk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; rw [accW_reverse]; omega)
      | (have h1 := (read_size fuel).1 _ _ _ _ _ _ ‹readDatum _ _ _ _ = _›
         have h2 := ih _ _ _ _ _ h
         rw [accW_cons] at h2
         omega)

/-- The data of a program of `n` bytes that the reference reader reads have at most `4 * n`
constructors and data together. -/
theorem readProgram_weight (P : Demos.Scheme.Semantics.Numeric.Profile) (src : List UInt8)
    (ds : List Datum) (h : Demos.Scheme.Semantics.readProgram P src = .ok ds) :
    (ds.map fun d => datumSize d + 1).sum ≤ 4 * src.length := by
  have := readAll_accW _ P 0 src [] ds h
  simpa [accW] using this

/-- The preparation's cost is at most 65 times the data's constructors and data together. -/
theorem prepCost_le_accW (ds : List Datum) : prepCost ds ≤ 65 * accW ds := by
  induction ds with
  | nil => simp [prepCost, accW]
  | cons d ds ih =>
    have h1 : prepCost (d :: ds) = topCost d + 1 + prepCost ds := by simp [prepCost]
    have h2 := datumCost_le d
    rw [h1, accW_cons]
    unfold topCost expCost
    omega

/-- The preparation's cost of the data of a program of `n` bytes that the reference reader reads
is at most `260 * n`. -/
theorem prepCost_le (P : Demos.Scheme.Semantics.Numeric.Profile) (src : List UInt8)
    (ds : List Datum) (h : Demos.Scheme.Semantics.readProgram P src = .ok ds) :
    prepCost ds ≤ 260 * src.length := by
  have h1 := prepCost_le_accW ds
  have h2 := readAll_accW _ P 0 src [] ds h
  rw [accW_nil] at h2
  omega

/-- The reading's cost of a program of `n` bytes is `8 * n + 16`. -/
theorem readCost_eq (src : LeanExe.Bytes) : readCost src = 8 * src.data.size + 16 := rfl

/-- The reading's and the preparation's costs of the program of the export `run`, whose data the
reference reader gives, are at most `268 * n + 16` for a program of `n` bytes. -/
theorem readCost_prepCost_le (src : LeanExe.Bytes) (ds : List Datum)
    (h : Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src) =
      .ok ds) :
    readCost src + prepCost ds ≤ 268 * src.data.size + 16 := by
  have h1 := prepCost_le _ _ ds h
  have h2 : (srcBytes src).length = src.data.size := by simp [srcBytes]
  rw [h2] at h1
  rw [readCost_eq]
  omega

end Demos.Scheme.Refinement
