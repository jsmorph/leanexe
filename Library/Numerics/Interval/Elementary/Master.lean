module

public import Library.Numerics.Interval.Elementary.Compiled
public import Library.Numerics.Interval.Elementary.SetProof
public import Library.Numerics.Interval.Elementary.ExpLogProof
public import Library.Numerics.Interval.Elementary.InverseTrigProof
public import Library.Numerics.Interval.Elementary.HyperbolicProof
public import Library.Numerics.Interval.Elementary.ErfProof
public import Library.Numerics.Interval.Elementary.PowerProof
public import Library.Numerics.Interval.Elementary.TanProof
public import Library.Numerics.Interval.Elementary.Atan2Proof
public import Library.Numerics.Interval.Elementary.HypotProof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the exports of `compiled`.  Each theorem of a function states, for the
export called on its operands, that the status is 0 or 1, never the status 2 of the empty set; the
enclosure of the function's values at every point of the operands with the domain facts that an
accepted result gives; and the acceptance of operands that contain a point, lie in the domain,
and keep the function within `2 ^ 1023` in magnitude, for `tanI` operands of width at most 1 or
within the principal branch, and for `pownI` exponents of magnitude at most `2 ^ 53`.  The
theorems of `hypotI` and `hypotCore` state no acceptance.  The theorems of the set operations
state their rules for the empty set and for rejected operands and the ends of their results.
-/

namespace Library.Numerics.Interval.Elementary

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open CodeLib.IEEE64 (value Finite)

set_option maxRecDepth 100000

/-! ### Exports -/

theorem hull_export :
    ({ name := "hull", funcIdx := 129 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem intersection_export :
    ({ name := "intersection", funcIdx := 130 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem meet_export :
    ({ name := "meet", funcIdx := 131 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem outward3_export :
    ({ name := "outward3", funcIdx := 132 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem increasing4_export :
    ({ name := "increasing4", funcIdx := 133 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem expm1I_export :
    ({ name := "expm1I", funcIdx := 135 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem log1pI_export :
    ({ name := "log1pI", funcIdx := 138 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem log10I_export :
    ({ name := "log10I", funcIdx := 140 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem atanI_export :
    ({ name := "atanI", funcIdx := 141 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem asinI_export :
    ({ name := "asinI", funcIdx := 142 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem acosI_export :
    ({ name := "acosI", funcIdx := 143 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem tanhI_export :
    ({ name := "tanhI", funcIdx := 145 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem atan2I_export :
    ({ name := "atan2I", funcIdx := 154 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem hypotCore_export :
    ({ name := "hypotCore", funcIdx := 155 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem hypotI_export :
    ({ name := "hypotI", funcIdx := 156 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem expI_export :
    ({ name := "expI", funcIdx := 157 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem exp2I_export :
    ({ name := "exp2I", funcIdx := 158 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem exp10I_export :
    ({ name := "exp10I", funcIdx := 159 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem log2I_export :
    ({ name := "log2I", funcIdx := 160 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem sinhI_export :
    ({ name := "sinhI", funcIdx := 161 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem erfI_export :
    ({ name := "erfI", funcIdx := 162 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem erfcI_export :
    ({ name := "erfcI", funcIdx := 163 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem coshI_export :
    ({ name := "coshI", funcIdx := 164 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem pownI_export :
    ({ name := "pownI", funcIdx := 165 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem powI_export :
    ({ name := "powI", funcIdx := 166 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem tanI_export :
    ({ name := "tanI", funcIdx := 167 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Master theorems -/

/-- Within the operand `a`: `value a.lo ≤ t ≤ value a.hi`. -/
abbrev Within (a : Interval) (t : ℝ) : Prop := value a.lo.toBits ≤ t ∧ t ≤ value a.hi.toBits

/-- The export `expI`, called on an interval `a`, returns an interval that, when accepted, comes
from an accepted `a` and contains `exp x` for every `x` in `a`; it accepts every `a` that
contains a point and on which `exp` stays at most `2 ^ 1023`. -/
theorem expI_master :
    Verified.Master compiled.module compiled.tables "expI" compiled.expI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.exp x)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |Real.exp t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.expI.trapFree (Verified.tables_at [0] (by decide) rfl) expI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨expI_status _, expI_sound, fun _ hx hb => expI_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms expI_master

/-- The export `expm1I`: the same for `exp x - 1`. -/
theorem expm1I_master :
    Verified.Master compiled.module compiled.tables "expm1I" compiled.expm1I.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.exp x - 1)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |Real.exp t - 1| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree (.ofA compiled.expm1I.trapFree) nofun expm1I_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨expm1I_status _, expm1I_sound, fun _ hx hb => expm1I_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms expm1I_master

/-- The export `exp2I`: the same for `2 ^ x`. -/
theorem exp2I_master :
    Verified.Master compiled.module compiled.tables "exp2I" compiled.exp2I.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r ((2 : ℝ) ^ x)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |(2 : ℝ) ^ t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.exp2I.trapFree (Verified.tables_at [0] (by decide) rfl) exp2I_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨exp2I_status _, exp2I_sound, fun _ hx hb => exp2I_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms exp2I_master

/-- The export `exp10I`: the same for `10 ^ x`. -/
theorem exp10I_master :
    Verified.Master compiled.module compiled.tables "exp10I" compiled.exp10I.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r ((10 : ℝ) ^ x)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |(10 : ℝ) ^ t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.exp10I.trapFree (Verified.tables_at [0] (by decide) rfl) exp10I_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨exp10I_status _, exp10I_sound, fun _ hx hb => exp10I_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms exp10I_master

/-- The export `log1pI`: an accepted result comes from an accepted `a` above -1 and contains `log (1
+ x)` for every `x` in `a`; it accepts every `a` above -1 that contains a point and on which the
function stays at most `2 ^ 1023` in magnitude. -/
theorem log1pI_master :
    Verified.Master compiled.module compiled.tables "log1pI" compiled.log1pI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x →
          -1 < x ∧ Contains r (Real.log (1 + x))) ∧
        (∀ x, Contains a x →
          -1 < value a.lo.toBits →
          (∀ t, Within a t → |Real.log (1 + t)| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree (.ofA compiled.log1pI.trapFree) nofun log1pI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨log1pI_status _, log1pI_sound, fun _ hx hd hb => log1pI_accepted hx hd
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms log1pI_master

/-- The export `log2I`: an accepted result comes from an accepted `a` above 0 and contains `logb 2
x` for every `x` in `a`; it accepts every `a` above 0 that contains a point and on which the
function stays at most `2 ^ 1023` in magnitude. -/
theorem log2I_master :
    Verified.Master compiled.module compiled.tables "log2I" compiled.log2I.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x →
          0 < x ∧ Contains r (Real.logb 2 x)) ∧
        (∀ x, Contains a x →
          0 < value a.lo.toBits →
          (∀ t, Within a t → |Real.logb 2 t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.log2I.trapFree (Verified.tables_at [1, 2] (by decide) rfl) log2I_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨log2I_status _, log2I_sound, fun _ hx hd hb => log2I_accepted hx hd
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms log2I_master

/-- The export `log10I`: the same for `logb 10 x`. -/
theorem log10I_master :
    Verified.Master compiled.module compiled.tables "log10I" compiled.log10I.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x →
          0 < x ∧ Contains r (Real.logb 10 x)) ∧
        (∀ x, Contains a x →
          0 < value a.lo.toBits →
          (∀ t, Within a t → |Real.logb 10 t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree (.ofA compiled.log10I.trapFree) nofun log10I_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨log10I_status _, log10I_sound, fun _ hx hd hb => log10I_accepted hx hd
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms log10I_master

/-- The export `atanI`: an accepted result comes from an accepted `a` and contains `arctan x` for
every `x` in `a`; it accepts every `a` that contains a point. -/
theorem atanI_master :
    Verified.Master compiled.module compiled.tables "atanI" compiled.atanI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.arctan x)) ∧
        (∀ x, Contains a x → r.status = 0)) :=
  .of_trapFree (.ofA compiled.atanI.trapFree) nofun atanI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨atanI_status _, atanI_sound, fun _ hx => atanI_accepted hx⟩

#print axioms atanI_master

/-- The export `asinI`: an accepted result comes from an accepted `a` within `[-1, 1]` and contains
`arcsin x` for every `x` in `a`; it accepts every `a` within `[-1, 1]` that contains a point. -/
theorem asinI_master :
    Verified.Master compiled.module compiled.tables "asinI" compiled.asinI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x →
          (-1 ≤ x ∧ x ≤ 1) ∧ Contains r (Real.arcsin x)) ∧
        (∀ x, Contains a x →
          -1 ≤ value a.lo.toBits ∧ value a.hi.toBits ≤ 1 → r.status = 0)) :=
  .of_trapFree (.ofA compiled.asinI.trapFree) nofun asinI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨asinI_status _, asinI_sound, fun _ hx hd => asinI_accepted hx hd⟩

#print axioms asinI_master

/-- The export `acosI`: the same for `arccos x`. -/
theorem acosI_master :
    Verified.Master compiled.module compiled.tables "acosI" compiled.acosI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x →
          (-1 ≤ x ∧ x ≤ 1) ∧ Contains r (Real.arccos x)) ∧
        (∀ x, Contains a x →
          -1 ≤ value a.lo.toBits ∧ value a.hi.toBits ≤ 1 → r.status = 0)) :=
  .of_trapFree (.ofA compiled.acosI.trapFree) nofun acosI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨acosI_status _, acosI_sound, fun _ hx hd => acosI_accepted hx hd⟩

#print axioms acosI_master

/-- The export `sinhI`: an accepted result comes from an accepted `a` and contains `sinh x` for
every `x` in `a`; it accepts every `a` that contains a point and on which `sinh` stays at most
`2 ^ 1023` in magnitude. -/
theorem sinhI_master :
    Verified.Master compiled.module compiled.tables "sinhI" compiled.sinhI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.sinh x)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |Real.sinh t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.sinhI.trapFree (Verified.tables_at [0] (by decide) rfl) sinhI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨sinhI_status _, sinhI_sound, fun _ hx hb => sinhI_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms sinhI_master

/-- The export `coshI`: the same for `cosh x`. -/
theorem coshI_master :
    Verified.Master compiled.module compiled.tables "coshI" compiled.coshI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.cosh x)) ∧
        (∀ x, Contains a x →
          (∀ t, Within a t → |Real.cosh t| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.coshI.trapFree (Verified.tables_at [0] (by decide) rfl) coshI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨coshI_status _, coshI_sound, fun _ hx hb => coshI_accepted hx
        fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms coshI_master

/-- The export `tanhI`: an accepted result comes from an accepted `a` and contains `tanh x` for
every `x` in `a`; it accepts every `a` that contains a point. -/
theorem tanhI_master :
    Verified.Master compiled.module compiled.tables "tanhI" compiled.tanhI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (Real.tanh x)) ∧
        (∀ x, Contains a x → r.status = 0)) :=
  .of_trapFree (.ofA compiled.tanhI.trapFree) nofun tanhI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨tanhI_status _, tanhI_sound, fun _ hx => tanhI_accepted hx⟩

#print axioms tanhI_master

/-- The export `erfI`: the same for `erf x`. -/
theorem erfI_master :
    Verified.Master compiled.module compiled.tables "erfI" compiled.erfI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (RealErf.erf x)) ∧
        (∀ x, Contains a x → r.status = 0)) :=
  .of_trapFree compiled.erfI.trapFree (Verified.tables_at [0] (by decide) rfl) erfI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨erfI_status _, erfI_sound, fun _ hx => erfI_accepted hx⟩

#print axioms erfI_master

/-- The export `erfcI`: the same for `erfc x`. -/
theorem erfcI_master :
    Verified.Master compiled.module compiled.tables "erfcI" compiled.erfcI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → Contains r (RealErf.erfc x)) ∧
        (∀ x, Contains a x → r.status = 0)) :=
  .of_trapFree compiled.erfcI.trapFree
    (Verified.tables_at [3, 4, 5, 6, 7, 8, 9] (by decide) rfl) erfcI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨erfcI_status _, erfcI_sound, fun _ hx => erfcI_accepted hx⟩

#print axioms erfcI_master

/-- The export `tanI`, called on an interval `a`, returns an interval that, when accepted, comes
from an accepted `a` that holds no pole `π/2 + kπ` of the tangent and contains `tan x` for every
`x` in `a`; it accepts every `a` that contains a point, holds no pole, has width at most 1 or lies
within `[-c, c]` for the double `c` below `π / 2`, and keeps the tangent within `2 ^ 1023` in
magnitude. -/
theorem tanI_master :
    Verified.Master compiled.module compiled.tables "tanI" compiled.tanI.bound (fun _ => True)
      (fun (a : Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ x, Contains a x → ¬ IsPole x ∧ Contains r (Real.tan x)) ∧
        (∀ x, Contains a x → (value a.hi.toBits - value a.lo.toBits ≤ 1 ∨
            (-(7074237752028440 / 2 ^ 52) ≤ value a.lo.toBits ∧
              value a.hi.toBits ≤ 7074237752028440 / 2 ^ 52)) →
          (∀ t, Within a t → ¬ IsPole t) → (∀ t, Within a t → |Real.tan t| ≤ 2 ^ 1023) →
          r.status = 0)) :=
  .of_trapFree compiled.tanI.trapFree (Verified.tables_at [11, 12] (by decide) rfl) tanI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨tanI_status _, tanI_sound,
        fun _ hx hw hp hb => tanI_accepted hx hw (fun t t1 t2 => hp t ⟨t1, t2⟩)
          fun t t1 t2 => hb t ⟨t1, t2⟩⟩

#print axioms tanI_master

/-- The export `pownI`, called on an interval `a` and an `Int64` exponent `n`, returns status 0 or
1 and, when accepted, comes from an accepted `a` that holds no 0 for a negative `n` and contains
`x ^ n` for every `x` in `a`; it accepts every such `a` that contains a point and on which the
power stays at most `2 ^ 1023` in magnitude, for `|n| ≤ 2 ^ 53`. -/
theorem pownI_master :
    Verified.Master compiled.module compiled.tables "pownI" compiled.pownI.bound (fun _ => True)
      (fun (x : Interval × Int64) (r : Interval) =>
        let a := x.1
        let n := x.2.toInt
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ ∀ t, Contains a t → (n < 0 → t ≠ 0) ∧ Contains r (t ^ n)) ∧
        (∀ t, Contains a t → n.natAbs ≤ 2 ^ 53 →
          (n < 0 → 0 < value a.lo.toBits ∨ value a.hi.toBits < 0) →
          (∀ s, Within a s → |s ^ n| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.pownI.trapFree (Verified.tables_at [10, 0] (by decide) rfl) pownI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨pownI_status _ _, pownI_sound,
        fun _ ht hn hz hb => pownI_accepted ht hn hz fun s s1 s2 => hb s ⟨s1, s2⟩⟩

#print axioms pownI_master

/-- The export `powI`, called on intervals `a` of bases and `b` of exponents, returns an interval
that, when accepted, comes from accepted operands whose points satisfy `x ≥ 0` and `x > 0` or
`y > 0`, and contains `x ^ y` for every such pair; it accepts every such box that contains a
point and on which the power stays at most `2 ^ 1023` in magnitude. -/
theorem powI_master :
    Verified.Master compiled.module compiled.tables "powI" compiled.powI.bound (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        let a := x.1
        let b := x.2
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → a.status = 0 ∧ b.status = 0 ∧ ∀ s t, Contains a s → Contains b t →
          (0 ≤ s ∧ (0 < s ∨ 0 < t)) ∧ Contains r (s ^ t)) ∧
        (∀ s t, Contains a s → Contains b t →
          (0 < value a.lo.toBits ∨ (0 ≤ value a.lo.toBits ∧ 0 < value b.lo.toBits)) →
          (∀ u v, Within a u → Within b v → |u ^ v| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree compiled.powI.trapFree (Verified.tables_at [10, 0] (by decide) rfl) powI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨powI_status _ _, powI_sound, fun _ _ hs ht hd hb => powI_accepted hs ht hd
        fun u v u1 u2 v1 v2 => hb u v ⟨u1, u2⟩ ⟨v1, v2⟩⟩

#print axioms powI_master

/-- The export `atan2I`, called on intervals `y` and `x`, returns an interval that, when accepted,
comes from accepted operands whose points `(t, s)` lie off the origin and the negative x-axis,
and contains `atan2 s t` for every such point; it accepts every box that contains a point and
lies right of the y-axis, above the x-axis, or below it. -/
theorem atan2I_master :
    Verified.Master compiled.module compiled.tables "atan2I" compiled.atan2I.bound (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        let y := x.1
        let w := x.2
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → y.status = 0 ∧ w.status = 0 ∧ ∀ s t, Contains y s → Contains w t →
          (0 < t ∨ s ≠ 0) ∧ Contains r (atan2 s t)) ∧
        (∀ s t, Contains y s → Contains w t →
          (0 < value w.lo.toBits ∨ 0 < value y.lo.toBits ∨ value y.hi.toBits < 0) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.atan2I.trapFree) nofun atan2I_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨atan2I_status _ _, atan2I_sound, fun _ _ hs ht hd => atan2I_accepted hs ht hd⟩

#print axioms atan2I_master

/-- The export `hypotI`, called on intervals `a` and `b`, returns an interval that, when accepted,
comes from accepted operands and contains `√(x² + y²)` for every `x` in `a` and `y` in `b`. -/
theorem hypotI_master :
    Verified.Master compiled.module compiled.tables "hypotI" compiled.hypotI.bound (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧
        (r.status = 0 → x.1.status = 0 ∧ x.2.status = 0 ∧ ∀ s t, Contains x.1 s →
          Contains x.2 t → Contains r (Real.sqrt (s ^ 2 + t ^ 2)))) :=
  .of_trapFree (.ofA compiled.hypotI.trapFree) nofun hypotI_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ => ⟨hypotI_status _ _, hypotI_sound⟩

#print axioms hypotI_master

/-- The export `hypotCore`, called on intervals `a` and `b`, returns status 0 or 1 and an interval
that, when accepted, comes from accepted operands and contains `√(x² + y²)` for every `x` in `a`
and `y` in `b`. -/
theorem hypotCore_master :
    Verified.Master compiled.module compiled.tables "hypotCore" compiled.hypotCore.bound
      (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        (r.status = 0 ∨ r.status = 1) ∧ (r.status = 0 → x.1.status = 0 ∧ x.2.status = 0) ∧
        ∀ s t, Contains x.1 s → Contains x.2 t → r.status = 0 →
          Contains r (Real.sqrt (s ^ 2 + t ^ 2))) :=
  .of_trapFree (.ofA compiled.hypotCore.trapFree) nofun hypotCore_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨hypotCore_status _ _, hypotCore_operands,
        fun _ _ hs ht h => encloses_hypotCore (fun _ => hs) (fun _ => ht) h⟩

#print axioms hypotCore_master

/-- The export `hull`, called on intervals `a` and `b`, returns an interval that, when accepted,
comes from operands that are accepted or empty and contains every point of both.  Two operands
that each contain a point give the accepted interval from the smaller lower end to the larger
upper end; an empty `a` gives `b`, and an empty `b` gives `a`; any other pair with a rejected
operand gives a rejection. -/
theorem hull_master :
    Verified.Master compiled.module compiled.tables "hull" compiled.hull.bound (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        let a := x.1
        let b := x.2
        (r.status = 0 → (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2) ∧
          (∀ t, Contains a t → Contains r t) ∧ (∀ t, Contains b t → Contains r t)) ∧
        (∀ s t, Contains a s → Contains b t → r.status = 0 ∧
          value r.lo.toBits = min (value a.lo.toBits) (value b.lo.toBits) ∧
          value r.hi.toBits = max (value a.hi.toBits) (value b.hi.toBits)) ∧
        (a.status = 2 → r = b) ∧ (b.status = 2 → a.status ≠ 2 → r = a) ∧
        (a.status ≠ 2 → b.status ≠ 2 → ¬ (a.status = 0 ∧ b.status = 0) → r.status = 1)) :=
  .of_trapFree (.ofA compiled.hull.trapFree) nofun hull_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨hull_sound, fun _ _ hs ht => ⟨hull_accepted hs ht, hull_values hs ht⟩, hull_left_empty,
        hull_empty_right, hull_rejected⟩

#print axioms hull_master

/-- The export `intersection`, called on intervals `a` and `b`, returns an interval that, when
accepted, comes from accepted operands and contains every real in both, from the larger lower end
to the smaller upper end when both contain a point.  Status 2, the empty set, means that no real
lies in both, and it is the result for two intervals that contain a point each and share none and
for an empty operand with an accepted or empty one; a rejected operand gives a rejection. -/
theorem intersection_master :
    Verified.Master compiled.module compiled.tables "intersection" compiled.intersection.bound
      (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        let a := x.1
        let b := x.2
        (r.status = 0 → a.status = 0 ∧ b.status = 0 ∧
          ∀ t, Contains a t → Contains b t → Contains r t) ∧
        (r.status = 2 → (a.status = 0 ∨ a.status = 2) ∧ (b.status = 0 ∨ b.status = 2) ∧
          ∀ t, Contains a t → Contains b t → False) ∧
        (∀ t, Contains a t → Contains b t → r.status = 0) ∧
        (∀ s t, Contains a s → Contains b t → (∀ u, Contains a u → Contains b u → False) →
          r.status = 2) ∧
        ((a.status = 0 ∨ a.status = 2) → (b.status = 0 ∨ b.status = 2) →
          (a.status = 2 ∨ b.status = 2) → r.status = 2) ∧
        (¬ (a.status = 0 ∨ a.status = 2) ∨ ¬ (b.status = 0 ∨ b.status = 2) → r.status = 1) ∧
        (∀ s t, Contains a s → Contains b t → r.status = 0 →
          value r.lo.toBits = max (value a.lo.toBits) (value b.lo.toBits) ∧
          value r.hi.toBits = min (value a.hi.toBits) (value b.hi.toBits))) :=
  .of_trapFree (.ofA compiled.intersection.trapFree) nofun intersection_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨intersection_sound, intersection_empty, fun _ ha hb => intersection_accepted ha hb,
        fun _ _ hs ht hd => intersection_disjoint hs ht hd, intersection_empty_operand,
        intersection_rejected, fun _ _ hs ht h => intersection_values hs ht h⟩

#print axioms intersection_master

/-- The export `meet`, called on two enclosures `a` and `b` of one real, returns an enclosure of
that real, which is accepted when both contain it: the other operand when one is rejected, and
`intersection a b` otherwise. -/
theorem meet_master :
    Verified.Master compiled.module compiled.tables "meet" compiled.meet.bound (fun _ => True)
      (fun (x : Interval × Interval) (r : Interval) =>
        let a := x.1
        let b := x.2
        (∀ t, Encloses a t → Encloses b t → Encloses r t) ∧
        (∀ t, Contains a t → Contains b t → r.status = 0) ∧
        (¬ (a.status = 0 ∨ a.status = 2) → r = b) ∧
        ((a.status = 0 ∨ a.status = 2) → ¬ (b.status = 0 ∨ b.status = 2) → r = a) ∧
        ((a.status = 0 ∨ a.status = 2) → (b.status = 0 ∨ b.status = 2) →
          r = intersection a b)) :=
  .of_trapFree (.ofA compiled.meet.trapFree) nofun meet_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ =>
      ⟨fun _ ha hb => encloses_meet ha hb, fun _ ha hb => meet_accepted ha hb,
        fun h => by rw [meet_cases, ite_eq_right h],
        fun h1 h2 => by rw [meet_cases, ite_eq_left h1, ite_eq_right h2],
        fun h1 h2 => by rw [meet_cases, ite_eq_left h1, ite_eq_left h2]⟩

#print axioms meet_master

/-- The export `outward3`, called on a direction `up` and a float `w`, returns a checked value
that, when accepted, lies at or above every real `t` for `up`, and at or below it otherwise, when
`w` is within two steps of the nearest-even rounding of `t`; it accepts such a `w` for `t` of
magnitude at most `2 ^ 1023`. -/
theorem outward3_master :
    Verified.Master compiled.module compiled.tables "outward3" compiled.outward3.bound
      (fun _ => True)
      (fun (x : Bool × Float) (c : Checked) =>
        (c.status = 0 ∨ c.status = 1) ∧
        ∀ t, F64SignedRounding.WithinSteps 2 t x.2.toBits →
          (c.status = 0 → if x.1 then t ≤ value c.value.toBits else value c.value.toBits ≤ t) ∧
          (|t| ≤ 2 ^ 1023 → c.status = 0)) :=
  .of_trapFree (.ofA compiled.outward3.trapFree) nofun outward3_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ =>
      ⟨outward3_status _ _,
      fun _ hw => ⟨fun h => by
        rcases x with ⟨up, w⟩
        cases up
        · exact (outward3_lower hw h).2
        · exact (outward3_upper hw h).2,
        fun hb => outward3_accepted_of hw hb⟩⟩

#print axioms outward3_master

/-- The export `increasing4`, called on an interval `a` and floats `flo` and `fhi`, returns an
interval that, when accepted, contains `f x` for every `x` in `a` and every `f` increasing on the
values of `a` with `flo` and `fhi` within three steps of the nearest-even rounding of `f` at the
values of the finite ends; it accepts an accepted `a` for such `f` of magnitude at most
`2 ^ 1023` at the ends. -/
theorem increasing4_master :
    Verified.Master compiled.module compiled.tables "increasing4" compiled.increasing4.bound
      (fun _ => True)
      (fun (x : Interval × Float × Float) (r : Interval) =>
        let a := x.1
        let flo := x.2.1.toBits
        let fhi := x.2.2.toBits
        (r.status = 0 ∨ r.status = 1) ∧ (r.status = 0 → a.status = 0) ∧
        ∀ f : ℝ → ℝ,
          (Finite a.lo.toBits → F64SignedRounding.WithinSteps 3 (f (value a.lo.toBits)) flo) →
          (Finite a.hi.toBits → F64SignedRounding.WithinSteps 3 (f (value a.hi.toBits)) fhi) →
          (r.status = 0 → MonotoneOn f (Set.Icc (value a.lo.toBits) (value a.hi.toBits)) →
            ∀ t, Contains a t → Contains r (f t)) ∧
          (∀ t, Contains a t → (∀ s, Within a s → |f s| ≤ 2 ^ 1023) → r.status = 0)) :=
  .of_trapFree (.ofA compiled.increasing4.trapFree) nofun increasing4_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ =>
      ⟨increasing4_status_01 _ _ _, increasing4_status,
        fun _ hlo hhi => ⟨fun h hf => (increasing4_sound h hf hlo hhi).2,
        fun _ ht hb => increasing4_accepted_on ht hlo hhi fun s s1 s2 => hb s ⟨s1, s2⟩⟩⟩

#print axioms increasing4_master

end Library.Numerics.Interval.Elementary
