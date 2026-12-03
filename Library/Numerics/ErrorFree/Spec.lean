module

public import LeanExe.ProofKit.F64SignedRounding
public import Mathlib.Data.Int.Log
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The specification of the error-free transformations and compensated sums.  A binary64 float
`x` has the real value `val x`, the value of its word, and the theorems compare these values with
real arithmetic and Mathlib's sums.  `rn r` is the value of the binary64 rounding of `r` to
nearest, ties to even, which `F64SignedRounding.roundNearestEven` defines, positive or negative
infinity from the overflow threshold `2^1024 - 2^970` on.  `expo r` is the exponent of the binade
of `r`, with the subnormal values in the binade of exponent `-1022`, and `ulp r` the spacing of the
binary64 values in that binade.  `Bits k r` states that `r` is an integer of fewer than `2^k`
in magnitude times a power of two on the binary64 grid, a binary64 value of at most `k` significant
bits when it lies below the overflow threshold. -/

namespace Library.Numerics.ErrorFree.Spec

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit

/-- The real value of a binary64 float. -/
noncomputable def val (x : Float) : ℝ := value x.toBits

/-- The unit roundoff of binary64, `2^-53`. -/
noncomputable def u : ℝ := 1 / 2 ^ 53

/-- Higham's `γ_k = k u / (1 - k u)`. -/
noncomputable def gamma (k : ℕ) : ℝ := k * u / (1 - k * u)

/-- The value of the binary64 rounding of `r` to nearest, ties to even. -/
noncomputable def rn (r : ℝ) : ℝ := value (F64SignedRounding.roundNearestEven r)

/-- The overflow threshold: `r` rounds to a finite value exactly when `|r|` lies below it. -/
noncomputable def overflow : ℝ := 2 ^ 1024 - 2 ^ 970

/-- The largest finite binary64 value, `2^1024 - 2^971`. -/
noncomputable def maxFinite : ℝ := 2 ^ 1024 - 2 ^ 971

/-- The exponent of the binade of `r`: `⌊log₂ |r|⌋` from the least normal magnitude `2^-1022`
on, and `-1022` below it. -/
noncomputable def expo (r : ℝ) : ℤ :=
  if |r| < (2 : ℝ) ^ (-1022 : ℤ) then -1022 else Int.log 2 |r|

/-- The spacing of the binary64 values in the binade of `r`, `2^(expo r - 52)`. -/
noncomputable def ulp (r : ℝ) : ℝ := (2 : ℝ) ^ (expo r - 52)

/-- `r` is an integer of magnitude below `2^k` times a power of two of exponent at least
`-1074`. -/
def Bits (k : ℕ) (r : ℝ) : Prop :=
  ∃ m e : ℤ, |m| < 2 ^ k ∧ -1074 ≤ e ∧ r = m * (2 : ℝ) ^ e

/-- `r = (s, e)` is an error-free transformation of the real number `x`: `s` is finite and has
the value of the nearest-even rounding of `x`, `e` is finite, and `s + e = x` exactly. -/
def Eft (x : ℝ) (r : Float × Float) : Prop :=
  Finite r.1.toBits ∧ val r.1 = rn x ∧ Finite r.2.toBits ∧ val r.1 + val r.2 = x

/-- `r = (hi, lo)` splits `x` into a high and a low part: both parts are finite, `hi + lo = x`
exactly, each part has at most 26 significant bits, and `|lo| ≤ 2 ^ -26 |x|`. -/
def Splits (x : ℝ) (r : Float × Float) : Prop :=
  Finite r.1.toBits ∧ Finite r.2.toBits ∧ val r.1 + val r.2 = x ∧ Bits 26 (val r.1) ∧
    Bits 26 (val r.2) ∧ |val r.2| * 2 ^ 26 ≤ |x|

/-- The exact sum of the elements' values. -/
noncomputable def total (xs : Array Float) : ℝ := ∑ i : Fin xs.size, val xs[i]

/-- The sum of the elements' magnitudes. -/
noncomputable def absTotal (xs : Array Float) : ℝ := ∑ i : Fin xs.size, |val xs[i]|

/-- The exact dot product over the indices of `xs`, an element of `ys` past its end reading as
0. -/
noncomputable def dot (xs ys : Array Float) : ℝ := ∑ i : Fin xs.size, val xs[i] * val ys[i.1]!

/-- The sum of the magnitudes of the products of `dot`. -/
noncomputable def absDot (xs ys : Array Float) : ℝ :=
  ∑ i : Fin xs.size, |val xs[i] * val ys[i.1]!|

end Library.Numerics.ErrorFree.Spec
