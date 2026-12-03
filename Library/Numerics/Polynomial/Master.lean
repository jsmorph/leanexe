module

public import Library.Numerics.Polynomial.Compiled
public import Library.Numerics.Polynomial.IntervalAccept
public import Library.Numerics.Polynomial.ClenshawProof
public import Library.Numerics.Polynomial.CompHornerProof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the polynomial family: each export of `compiled.module`, called from a
ready store on any arguments, returns without a trap a result that the theorem relates to Mathlib's
`Polynomial.eval`, `Polynomial.derivative`, and `Polynomial.Chebyshev.T`.  The relative error
bounds hold when the result is finite, a hypothesis equivalent to the absence of overflow in every
step, and each theorem also states input conditions under which the result is finite.  The interval
forms state the inclusion of the exact values for an accepted result and input conditions under
which the result is accepted.  An array argument
in memory has fewer than `2^29` elements, which gives the conditions on the degree that the
proofs need.
-/

namespace Library.Numerics.Polynomial

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval

set_option exponentiation.threshold 4096

theorem horner_export :
    ({ name := "horner", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem hornerDeriv_export :
    ({ name := "hornerDeriv", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem hornerI_export :
    ({ name := "hornerI", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem hornerDerivI_export :
    ({ name := "hornerDerivI", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem centered_export :
    ({ name := "centered", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem clenshaw_export :
    ({ name := "clenshaw", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem compHorner_export :
    ({ name := "compHorner", funcIdx := 29 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_small {xs : Array Float} (h : (xs.map Float.toBits).size < 536870912) :
    xs.size < 2 ^ 64 ∧ 2 * degree xs * unit < 1 := by
  have h' : xs.size < 536870912 := by simpa using h
  refine ⟨by omega, ?_⟩
  have hd : (degree xs : ℝ) ≤ 536870912 := by unfold degree; exact_mod_cast (by omega)
  unfold unit
  have : (2 : ℝ) * degree xs * (1 / 2 ^ 53) ≤ 2 * 536870912 * (1 / 2 ^ 53) := by gcongr
  linarith [show (2 : ℝ) * 536870912 * (1 / 2 ^ 53) < 1 by norm_num]

theorem size_four {xs : Array Float} (h : (xs.map Float.toBits).size < 536870912) :
    4 * degree xs * unit ≤ 1 := by
  have h' : xs.size < 536870912 := by simpa using h
  have hd : (degree xs : ℝ) ≤ 536870912 := by unfold degree; exact_mod_cast (by omega)
  unfold unit
  have : (4 : ℝ) * degree xs * (1 / 2 ^ 53) ≤ 4 * 536870912 * (1 / 2 ^ 53) := by gcongr
  linarith [show (4 : ℝ) * 536870912 * (1 / 2 ^ 53) ≤ 1 by norm_num]

/-! ### Horner's rule -/

/-- The export `horner`, called on an array `a` of `n + 1` floats and a float `x`, returns a float
`y`.  When `y` is finite, it lies within `γ_{2n} Σᵢ |aᵢ| |x|^i + (1 + γ_{2n}) η Σ_{j<n} |x|^j` of
`p(x)`, the value at `x` of the polynomial whose coefficients are the values of `a`.  For finite
coefficients and `x` with `(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j) < 2^1024 - 2^970`, where
`w = max(1, |x|)`, `y` is finite. -/
theorem horner_master :
    Verified.Master compiled.module compiled.tables "horner" compiled.horner.bound
      (fun _ : Array Float × Float => True)
      (fun x (y : Float) =>
        (Finite y.toBits →
          |value y.toBits - (poly x.1).eval (value x.2.toBits)| ≤
            gamma (2 * degree x.1) * absSum x.1 (value x.2.toBits) +
              (1 + gamma (2 * degree x.1)) * eta *
                ∑ j ∈ Finset.range (degree x.1), |value x.2.toBits| ^ j) ∧
        ((∀ w ∈ x.1, Finite w.toBits) → Finite x.2.toBits →
          (1 + gamma (2 * degree x.1)) * (wSum x.1 (value x.2.toBits) +
            eta * ∑ j ∈ Finset.range (degree x.1), max 1 |value x.2.toBits| ^ j) <
              2 ^ 1024 - 2 ^ 970 →
          Finite y.toBits)) :=
  .of_trapFree (.ofA compiled.horner.trapFree) nofun horner_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ => by
      obtain ⟨hs, hn⟩ := size_small hxs.values.size_lt_memory32
      exact ⟨horner_error x.1 x.2 hs hn, horner_finite x.1 x.2 hs hn⟩

#print axioms horner_master

/-- The export `hornerDeriv`, called on an array `a` of `n + 1` floats and a float `x`, returns a
pair `(y, d)`.  When `y` is finite, it lies within the bound of `horner_master` of `p(x)`; when
`d` is finite, it lies within `γ_{2n-1} Σᵢ i |aᵢ| |x|^(i-1) + (1 + γ_{2n}) η Σ_{j<n} (j + 2) |x|^j`
of `p'(x)`.  For finite coefficients and `x` with
`(1 + γ_{2n}) (Σᵢ (i + 1) |aᵢ| w^i + η Σ_{j<n} (j + 2) w^j) < 2^1024 - 2^970`, where
`w = max(1, |x|)`, both are finite. -/
theorem hornerDeriv_master :
    Verified.Master compiled.module compiled.tables "hornerDeriv" compiled.hornerDeriv.bound
      (fun _ : Array Float × Float => True)
      (fun x (y : Float × Float) =>
        (Finite y.1.toBits →
          |value y.1.toBits - (poly x.1).eval (value x.2.toBits)| ≤
            gamma (2 * degree x.1) * absSum x.1 (value x.2.toBits) +
              (1 + gamma (2 * degree x.1)) * eta *
                ∑ j ∈ Finset.range (degree x.1), |value x.2.toBits| ^ j) ∧
        (Finite y.2.toBits →
          |value y.2.toBits - (poly x.1).derivative.eval (value x.2.toBits)| ≤
            gamma (2 * degree x.1 - 1) * absDerivSum x.1 (value x.2.toBits) +
              (1 + gamma (2 * degree x.1)) * eta *
                ∑ j ∈ Finset.range (degree x.1), ((j : ℝ) + 2) * |value x.2.toBits| ^ j) ∧
        ((∀ w ∈ x.1, Finite w.toBits) → Finite x.2.toBits →
          (1 + gamma (2 * degree x.1)) * (wDerivSum x.1 (value x.2.toBits) +
            eta * ∑ j ∈ Finset.range (degree x.1), ((j : ℝ) + 2) * max 1 |value x.2.toBits| ^ j) <
              2 ^ 1024 - 2 ^ 970 →
          Finite y.1.toBits ∧ Finite y.2.toBits)) :=
  .of_trapFree (.ofA compiled.hornerDeriv.trapFree) nofun hornerDeriv_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ => by
      obtain ⟨hs, hn⟩ := size_small hxs.values.size_lt_memory32
      refine ⟨fun hf => ?_, hornerDeriv_error x.1 x.2 hs hn, hornerDeriv_finite x.1 x.2 hs hn⟩
      rw [hornerDeriv_fst x.1 x.2 hs] at hf ⊢
      exact horner_error x.1 x.2 hs hn hf

#print axioms hornerDeriv_master

/-! ### Interval forms -/

/-- The export `hornerI`, called on an array `a` of `n + 1` floats and an interval `X`, returns
an interval `r`.  When `r` is accepted, `X` is accepted, every coefficient is finite, and `r`
contains `p(x)` for every real `x` that `X` contains.  When `X` is accepted with finite ends, every
coefficient is finite, and `(1 + 2^-51)^(2n) Σᵢ (|aᵢ| + 2^-1072) w^i ≤ 2^899`, where
`w = max(1, |X.lo|, |X.hi|)`, `r` is accepted. -/
theorem hornerI_master :
    Verified.Master compiled.module compiled.tables "hornerI" compiled.hornerI.bound
      (fun _ : Array Float × Interval => True)
      (fun x (r : Interval) =>
        (r.status = 0 →
          x.2.status = 0 ∧ (∀ i < x.1.size, Finite x.1[i]!.toBits) ∧
            ∀ t, Contains x.2 t → Contains r ((poly x.1).eval t)) ∧
        (x.2.status = 0 → Finite x.2.lo.toBits → Finite x.2.hi.toBits →
          (∀ w ∈ x.1, Finite w.toBits) →
          (1 + 1 / 2 ^ 51) ^ (2 * degree x.1) *
            raisedSum x.1 (max 1 (max |value x.2.lo.toBits| |value x.2.hi.toBits|)) ≤ 2 ^ 899 →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.hornerI.trapFree) nofun hornerI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ => by
      obtain ⟨hs, -⟩ := size_small hxs.values.size_lt_memory32
      refine ⟨fun hr => ?_, hornerI_accepts x.1 x.2 hs⟩
      obtain ⟨hX, hc⟩ := hornerI_accepted x.1 x.2 hs hr
      exact ⟨hX, hc, fun t ht => hornerI_encloses x.1 x.2 hs (fun _ => ht) hr⟩

#print axioms hornerI_master

/-- The export `hornerDerivI`, called on an array `a` of `n + 1` floats and an interval `X`,
returns a pair of intervals `(r, d)`.  When `r` is accepted, `X` is accepted, every coefficient is
finite, and `r` contains `p(x)` for every real `x` that `X` contains; when `d` is accepted, `X` is
accepted, the coefficients `a[1], …, a[n]` are finite, and `d` contains `p'(x)` for every such
`x`.  When `X` is accepted with finite ends, every coefficient is finite, and
`2 (1 + 2^-51)^(2n) Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i ≤ 2^898`, where `w = max(1, |X.lo|, |X.hi|)`,
both are accepted. -/
theorem hornerDerivI_master :
    Verified.Master compiled.module compiled.tables "hornerDerivI" compiled.hornerDerivI.bound
      (fun _ : Array Float × Interval => True)
      (fun x (r : Interval × Interval) =>
        (r.1.status = 0 →
          x.2.status = 0 ∧ (∀ i < x.1.size, Finite x.1[i]!.toBits) ∧
            ∀ t, Contains x.2 t → Contains r.1 ((poly x.1).eval t)) ∧
        (r.2.status = 0 →
          x.2.status = 0 ∧ (∀ i, 1 ≤ i → i < x.1.size → Finite x.1[i]!.toBits) ∧
            ∀ t, Contains x.2 t → Contains r.2 ((poly x.1).derivative.eval t)) ∧
        (x.2.status = 0 → Finite x.2.lo.toBits → Finite x.2.hi.toBits →
          (∀ w ∈ x.1, Finite w.toBits) →
          2 * (1 + 1 / 2 ^ 51) ^ (2 * degree x.1) *
            raisedDerivSum x.1 (max 1 (max |value x.2.lo.toBits| |value x.2.hi.toBits|)) ≤
              2 ^ 898 →
          r.1.status = 0 ∧ r.2.status = 0)) :=
  .of_trapFree (.ofA compiled.hornerDerivI.trapFree) nofun hornerDerivI_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ => by
      obtain ⟨hs, -⟩ := size_small hxs.values.size_lt_memory32
      obtain ⟨ha1, ha2⟩ := hornerDerivI_accepted x.1 x.2 hs
      refine ⟨fun hr => ?_, fun hr => ?_, hornerDerivI_accepts x.1 x.2 hs⟩
      · obtain ⟨hX, hc⟩ := ha1 hr
        exact ⟨hX, hc, fun t ht => (hornerDerivI_encloses x.1 x.2 hs (fun _ => ht)).1 hr⟩
      · obtain ⟨hX, hc⟩ := ha2 hr
        exact ⟨hX, hc, fun t ht => (hornerDerivI_encloses x.1 x.2 hs (fun _ => ht)).2 hr⟩

#print axioms hornerDerivI_master

/-- The export `centered`, called on an array `a` of `n + 1` floats and an interval `X`, returns
an interval `r`, the centered form `p(c) + p'(X) (X - c)` at the point `c = center X`.  When `r` is
accepted, `X` is accepted, every coefficient is finite, and `r` contains `p(x)` for every real `x`
that `X` contains.  When `X` is accepted with finite ends `lo ≤ hi`, every coefficient is finite,
`w ≤ 2^890`, and `(1 + 2^-51)^(2n) w Σᵢ (i + 1) (|aᵢ| + 2^-1072) w^i ≤ 2^890`, where
`w = max(1, |X.lo|, |X.hi|)`, `r` is accepted. -/
theorem centered_master :
    Verified.Master compiled.module compiled.tables "centered" compiled.centered.bound
      (fun _ : Array Float × Interval => True)
      (fun x (r : Interval) =>
        (r.status = 0 →
          x.2.status = 0 ∧ (∀ i < x.1.size, Finite x.1[i]!.toBits) ∧
            ∀ t, Contains x.2 t → Contains r ((poly x.1).eval t)) ∧
        (x.2.status = 0 → Finite x.2.lo.toBits → Finite x.2.hi.toBits →
          value x.2.lo.toBits ≤ value x.2.hi.toBits → (∀ w ∈ x.1, Finite w.toBits) →
          max 1 (max |value x.2.lo.toBits| |value x.2.hi.toBits|) ≤ 2 ^ 890 →
          (1 + 1 / 2 ^ 51) ^ (2 * degree x.1) *
            (max 1 (max |value x.2.lo.toBits| |value x.2.hi.toBits|) *
              raisedDerivSum x.1 (max 1 (max |value x.2.lo.toBits| |value x.2.hi.toBits|))) ≤
                2 ^ 890 →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.centered.trapFree) nofun centered_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ => by
      obtain ⟨hs, -⟩ := size_small hxs.values.size_lt_memory32
      refine ⟨fun hr => ?_, centered_accepts x.1 x.2 hs⟩
      obtain ⟨hX, hc⟩ := centered_accepted x.1 x.2 hs hr
      exact ⟨hX, hc, fun t ht => centered_encloses x.1 x.2 hs (fun _ => ht) hr⟩

#print axioms centered_master

/-! ### Clenshaw's recurrence -/

/-- The export `clenshaw`, called on an array `c` of `n + 1` floats and a float `x`, returns a
float `y`.  When `|x| ≤ 1`, `n ≤ 2^20`, and `y` is finite, `y` lies within
`(6 n² + 3) u Σₖ |cₖ| + 2 (n + 1) η` of `Σₖ cₖ Tₖ(x)`, with weight 1 for `c₀`.  For finite
coefficients and a finite `x` with `|x| ≤ 1`, `n ≤ 2^20`, and `(n + 1) Σₖ |cₖ| ≤ 2^1020`, `y` is
finite. -/
theorem clenshaw_master :
    Verified.Master compiled.module compiled.tables "clenshaw" compiled.clenshaw.bound
      (fun _ : Array Float × Float => True)
      (fun x (y : Float) => |value x.2.toBits| ≤ 1 → degree x.1 ≤ 2 ^ 20 →
        (Finite y.toBits →
          |value y.toBits - (chebyshev x.1).eval (value x.2.toBits)| ≤
            (6 * (degree x.1 : ℝ) ^ 2 + 3) * unit * coeffSum x.1 +
              2 * ((degree x.1 : ℝ) + 1) * eta) ∧
        ((∀ w ∈ x.1, Finite w.toBits) → Finite x.2.toBits →
          ((degree x.1 : ℝ) + 1) * coeffSum x.1 ≤ 2 ^ 1020 → Finite y.toBits)) :=
  .of_trapFree (.ofA compiled.clenshaw.trapFree) nofun clenshaw_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ hy hn => by
      obtain ⟨hs, -⟩ := size_small hxs.values.size_lt_memory32
      exact ⟨clenshaw_error x.1 x.2 hs hn hy, clenshaw_finite x.1 x.2 hs hn hy⟩

#print axioms clenshaw_master

/-! ### Compensated Horner -/

/-- The export `compHorner`, called on an array `a` of `n + 1` floats and a float `x`, returns a
float `y`.  For finite coefficients and a finite `x` with `|x| ≤ 2^996` and
`(1 + γ_{2n}) (Σᵢ |aᵢ| w^i + η Σ_{j<n} w^j) ≤ 2^996`, where `w = max(1, |x|)`, `y` is finite and
lies within `u |p(x)| + γ_{2n}² Σᵢ |aᵢ| |x|^i + (1 + γ_{2n}) 2^-1071 Σ_{j<n} |x|^j` of `p(x)`. -/
theorem compHorner_master :
    Verified.Master compiled.module compiled.tables "compHorner" compiled.compHorner.bound
      (fun _ : Array Float × Float => True)
      (fun x (y : Float) => (∀ w ∈ x.1, Finite w.toBits) → Finite x.2.toBits →
        |value x.2.toBits| ≤ 2 ^ 996 →
        (1 + gamma (2 * degree x.1)) * (wSum x.1 (value x.2.toBits) +
          eta * ∑ j ∈ Finset.range (degree x.1), max 1 |value x.2.toBits| ^ j) ≤ 2 ^ 996 →
        Finite y.toBits ∧
          |value y.toBits - (poly x.1).eval (value x.2.toBits)| ≤
            unit * |(poly x.1).eval (value x.2.toBits)| +
              gamma (2 * degree x.1) ^ 2 * absSum x.1 (value x.2.toBits) +
              (1 + gamma (2 * degree x.1)) * (1 / 2 ^ 1071) *
                ∑ j ∈ Finset.range (degree x.1), |value x.2.toBits| ^ j) :=
  .of_trapFree (.ofA compiled.compHorner.trapFree) nofun compHorner_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hxs⟩, _⟩ _ ha hx hxb hT => by
      obtain ⟨hs, -⟩ := size_small hxs.values.size_lt_memory32
      exact compHorner_error x.1 x.2 hs (size_four hxs.values.size_lt_memory32) ha hx hxb hT

#print axioms compHorner_master

end Library.Numerics.Polynomial
