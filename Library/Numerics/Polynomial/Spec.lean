module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Derivative
public import CodeLib.IEEE64.Roundoff

@[expose] public section

/-!
The specification of the polynomial family against Mathlib.  `poly a` is the polynomial whose
coefficient of `X^i` is the value of the binary64 word `a[i]`, and `chebyshev c` is the series
`Σₖ c[k] Tₖ` with Mathlib's Chebyshev polynomials of the first kind and weight 1 for `c[0]`.  The
bounds use Higham's `γ_k = k u / (1 - k u)` with the unit roundoff `u = 2^-53`, the underflow term
`η = 2^-1075` of a rounded product, and the sums `Σᵢ |aᵢ| |x|^i` and `Σᵢ i |aᵢ| |x|^(i-1)`, the
values at `|x|` of the polynomial of the magnitudes of the coefficients and of its derivative.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value)

/-- The polynomial `Σᵢ aᵢ Xⁱ` whose coefficients are the values of the binary64 words of `a`. -/
noncomputable def poly (a : Array Float) : Polynomial ℝ :=
  ∑ i ∈ Finset.range a.size, Polynomial.C (value a[i]!.toBits) * Polynomial.X ^ i

/-- The Chebyshev series `Σₖ cₖ Tₖ`, with weight 1 for `c₀`. -/
noncomputable def chebyshev (c : Array Float) : Polynomial ℝ :=
  ∑ k ∈ Finset.range c.size, Polynomial.C (value c[k]!.toBits) * Polynomial.Chebyshev.T ℝ k

/-- The unit roundoff of binary64, `2^-53`. -/
noncomputable def unit : ℝ := 1 / 2 ^ 53

/-- Higham's `γ_k = k u / (1 - k u)`. -/
noncomputable def gamma (k : ℕ) : ℝ := k * unit / (1 - k * unit)

/-- The bound `2^-1075` on the absolute error of a rounded product below the normal range. -/
noncomputable def eta : ℝ := 1 / 2 ^ 1075

/-- `Σᵢ |aᵢ| |x|^i`. -/
noncomputable def absSum (a : Array Float) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, |value a[i]!.toBits| * |x| ^ i

/-- `Σᵢ i |aᵢ| |x|^(i-1)`. -/
noncomputable def absDerivSum (a : Array Float) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, i * |value a[i]!.toBits| * |x| ^ (i - 1)

/-- `Σₖ |cₖ|`. -/
noncomputable def coeffSum (c : Array Float) : ℝ :=
  ∑ k ∈ Finset.range c.size, |value c[k]!.toBits|

/-- `Σᵢ |aᵢ| max(1, |x|)^i`, which bounds every partial sum of Horner's rule over `|aᵢ|`. -/
noncomputable def wSum (a : Array Float) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, |value a[i]!.toBits| * max 1 |x| ^ i

/-- `Σᵢ (i + 1) |aᵢ| max(1, |x|)^i`, which also bounds the partial sums of the derivative. -/
noncomputable def wDerivSum (a : Array Float) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, ((i : ℝ) + 1) * |value a[i]!.toBits| * max 1 |x| ^ i

/-- `Σᵢ (|aᵢ| + 2^-1072) w^i`, which bounds the ends of the states of the interval Horner
rule on an interval within `[-w, w]`, up to a factor that the outward rounding adds. -/
noncomputable def raisedSum (a : Array Float) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, (|value a[i]!.toBits| + 1 / 2 ^ 1072) * w ^ i

/-- `Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i`, which also bounds the ends of the derivative's states. -/
noncomputable def raisedDerivSum (a : Array Float) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range a.size, ((i : ℝ) + 1) * (|value a[i]!.toBits| + 1 / 2 ^ 1072) * w ^ i

/-- The degree bound `n` of an array of `n + 1` coefficients, 0 for the empty array. -/
def degree (a : Array Float) : ℕ := a.size - 1

end Library.Numerics.Polynomial
