module

public import Library.Numerics.ErrorFree.Compiled
public import Library.Numerics.ErrorFree.TwoSum
public import Library.Numerics.ErrorFree.TwoProductErr
public import Library.Numerics.ErrorFree.TwoProductFma
public import Library.Numerics.ErrorFree.Sum2
public import Library.Numerics.ErrorFree.Dot2Dekker
public import Library.Numerics.ErrorFree.Kahan
public import Verified.Master

@[expose] public section

/-!
The master theorems of the error-free transformations and compensated sums.  Each states, for an
export of `compiled.module`, the specification of `Library.Numerics.ErrorFree.Spec` over the
values of its arguments: the exact transformations of TwoSum, Fast2Sum, the splitting, and both
TwoProducts, and the error bounds of Kahan's summation, Sum2, and Dot2.  The domains state the
conditions on overflow and on `n u` in the specification's terms, and the results of the
TwoProducts state the conditions on the exponents under which `p + e = a b`.
-/

namespace Library.Numerics.ErrorFree

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Spec

/-- The second operation of TwoSum, `s - b`, is finite exactly when `rn (a + b) - b` lies below the
overflow threshold. -/
theorem finite_sub_sum (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) (h : |rn (val a + val b) - val b| < overflow) :
    Finite (a + b - b).toBits := by
  rw [F64Bits.toBits_sub, Grid.sub_eq, F64Bits.toBits_add]
  rw [F64Bits.toBits_add] at hs
  obtain ⟨hnb, hnbv⟩ := F64Magnitude.negate_value b.toBits hb
  apply (Rounding.finite_add_iff _ _ hs hnb).mpr
  rw [hnbv, Rounding.value_add _ _ ha hb, ← sub_eq_add_neg]
  exact h

theorem finite_sum (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |val a + val b| < overflow) : Finite (a + b).toBits := by
  rw [F64Bits.toBits_add]
  exact (Rounding.finite_add_iff _ _ ha hb).mpr h

/-- The export `twoSum`, called on finite `a` and `b` whose sum and `rn (a + b) - b` lie below the
overflow threshold in magnitude, returns `(s, e)` with `s` finite and the nearest-even rounding of `a + b`, `e`
finite, and `s + e = a + b`. -/
theorem twoSum_master :
    Verified.Master compiled.module compiled.tables "twoSum" compiled.twoSum.bound
      (fun x : Float × Float => Finite x.1.toBits ∧ Finite x.2.toBits ∧
        |val x.1 + val x.2| < overflow ∧ |rn (val x.1 + val x.2) - val x.2| < overflow)
      (fun x (y : Float × Float) => Eft (val x.1 + val x.2) y) :=
  .of_trapFree (.ofA compiled.twoSum.trapFree) nofun twoSum_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨ha, hb, hs, hs2⟩ =>
      TwoSumProof.twoSum_eft x.1 x.2 ha hb (finite_sum _ _ ha hb hs)
        (finite_sub_sum _ _ ha hb (finite_sum _ _ ha hb hs) hs2)

#print axioms twoSum_master

/-- The export `fastTwoSum`, called on finite `a` and `b` whose sum lies below the overflow
threshold and with `a` an integer multiple of the spacing of the binade of `b`, returns `(s, e)`
with `s` finite and the nearest-even rounding of `a + b`, `e` finite, and `s + e = a + b`. -/
theorem fastTwoSum_master :
    Verified.Master compiled.module compiled.tables "fastTwoSum" compiled.fastTwoSum.bound
      (fun x : Float × Float => Finite x.1.toBits ∧ Finite x.2.toBits ∧
        |val x.1 + val x.2| < overflow ∧ ∃ k : ℤ, val x.1 = k * ulp (val x.2))
      (fun x (y : Float × Float) => Eft (val x.1 + val x.2) y) :=
  .of_trapFree (.ofA compiled.fastTwoSum.trapFree) nofun fastTwoSum_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨ha, hb, hs, hk⟩ =>
      TwoSumProof.fastTwoSum_eft x.1 x.2 ha hb (finite_sum _ _ ha hb hs) hk

#print axioms fastTwoSum_master

/-- The export `split`, called on a finite `x` with `(2 ^ 27 + 1) |x|` below the overflow
threshold, returns `(hi, lo)`, both finite, with `hi + lo = x`, at most 26 significant bits in
each, and `|lo| ≤ 2 ^ -26 |x|`. -/
theorem split_master :
    Verified.Master compiled.module compiled.tables "split" compiled.split.bound
      (fun x : Float => Finite x.toBits ∧ |val x| * (2 ^ 27 + 1) < overflow)
      (fun x (y : Float × Float) => Splits (val x) y) :=
  .of_trapFree (.ofA compiled.split.trapFree) nofun split_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨hx, hb⟩ => SplitProof.split_splits x hx hb

#print axioms split_master

/-- The export `twoProduct`, Dekker's product, called on finite `a` and `b` whose splittings do
not overflow and whose product times `(1 + 2 ^ -26) ^ 2` lies below the overflow threshold,
returns `(p, e)` with `p` finite and the nearest-even rounding of `a b`, `e` finite, `p + e` within
`2 ^ -1073` of `a b`, and `p + e = a b` when a factor is zero or `expo a + expo b ≥ -970`. -/
theorem twoProduct_master :
    Verified.Master compiled.module compiled.tables "twoProduct" compiled.twoProduct.bound
      (fun x : Float × Float => Finite x.1.toBits ∧ Finite x.2.toBits ∧
        |val x.1| * (2 ^ 27 + 1) < overflow ∧ |val x.2| * (2 ^ 27 + 1) < overflow ∧
        |val x.1 * val x.2| * (1 + 1 / 2 ^ 26) ^ 2 < overflow)
      (fun x (y : Float × Float) => Finite y.1.toBits ∧ val y.1 = rn (val x.1 * val x.2) ∧
        Finite y.2.toBits ∧ |val y.1 + val y.2 - val x.1 * val x.2| ≤ 1 / 2 ^ 1073 ∧
        (val x.1 * val x.2 = 0 ∨ -970 ≤ expo (val x.1) + expo (val x.2) →
          val y.1 + val y.2 = val x.1 * val x.2)) :=
  .of_trapFree (.ofA compiled.twoProduct.trapFree) nofun twoProduct_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨ha, hb, hsa, hsb, hp⟩ =>
      let h := TwoProductErrProof.twoProduct_err x.1 x.2 ha hb hsa hsb hp
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun hc =>
        (TwoProductProof.twoProduct_eft x.1 x.2 ha hb hsa hsb hp hc).2.2.2⟩

#print axioms twoProduct_master

/-- The export `twoProductFma`, called on finite `a` and `b` whose product lies below the overflow
threshold in magnitude, returns `(p, e)` with `p` finite and the nearest-even rounding of `a b`,
`e` finite, `p + e` within `2 ^ -1075` of `a b`, and `p + e = a b` exactly when `a b` is an integer
multiple of `2 ^ -1074`, which a zero factor or `expo a + expo b ≥ -970` implies
(`TwoProductFmaProof.grid_of_expo`). -/
theorem twoProductFma_master :
    Verified.Master compiled.module compiled.tables "twoProductFma" compiled.twoProductFma.bound
      (fun x : Float × Float => Finite x.1.toBits ∧ Finite x.2.toBits ∧
        |val x.1 * val x.2| < overflow)
      (fun x (y : Float × Float) => Finite y.1.toBits ∧ val y.1 = rn (val x.1 * val x.2) ∧
        Finite y.2.toBits ∧ |val y.1 + val y.2 - val x.1 * val x.2| ≤ 1 / 2 ^ 1075 ∧
        (val y.1 + val y.2 = val x.1 * val x.2 ↔ ∃ k : ℤ, val x.1 * val x.2 = k / 2 ^ 1074)) :=
  .of_trapFree (.ofA compiled.twoProductFma.trapFree) nofun twoProductFma_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨ha, hb, hp⟩ => TwoProductFmaProof.twoProductFma_spec x.1 x.2 ha hb hp

#print axioms twoProductFma_master

/-- The export `kahanSum`, called on an array of `n` finite floats with `n u ≤ 1/10` and
`(1 + 8 u) Σ |x_i|` below the largest finite value, returns a finite float within
`(5/2 u + 7 n u²) Σ |x_i|` of the exact sum.  The leading constant is `5/2`, where the bound that
the request gives has `2`: five terms make Kahan's summation err by `2.2499999999999984 u Σ |x_i|`.
-/
theorem kahanSum_master :
    Verified.Master compiled.module compiled.tables "kahanSum" compiled.kahanSum.bound
      (fun xs : Array Float => (∀ x ∈ xs, Finite x.toBits) ∧ xs.size * u ≤ 1 / 10 ∧
        (1 + 8 * u) * absTotal xs < maxFinite)
      (fun xs (y : Float) => Finite y.toBits ∧
        |val y - total xs| ≤ (5 / 2 * u + 7 * xs.size * u ^ 2) * absTotal xs) :=
  .of_trapFree (.ofA compiled.kahanSum.trapFree) nofun kahanSum_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs _ ⟨hf, hn, hov⟩ => KahanProof.kahan_bound xs hf hn hov

#print axioms kahanSum_master

/-- The export `sum2`, called on an array of `n` finite floats with `n u < 1` and
`(1 + u) ^ (2 (n - 1)) Σ |x_i|` below the largest finite value, returns a finite float within
`u |Σ x_i| + γ_(n-1)² Σ |x_i|` of the exact sum. -/
theorem sum2_master :
    Verified.Master compiled.module compiled.tables "sum2" compiled.sum2.bound
      (fun xs : Array Float => (∀ x ∈ xs, Finite x.toBits) ∧ xs.size * u < 1 ∧
        (1 + u) ^ (2 * (xs.size - 1)) * absTotal xs < maxFinite)
      (fun xs (y : Float) => Finite y.toBits ∧
        |val y - total xs| ≤ u * |total xs| + gamma (xs.size - 1) ^ 2 * absTotal xs) :=
  .of_trapFree (.ofA compiled.sum2.trapFree) nofun sum2_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs _ ⟨hf, hn, hov⟩ => Sum2Proof.sum2_bound xs hf hn hov

#print axioms sum2_master

/-- The export `dot2`, called on arrays `xs` and `ys` of `n = |xs|` pairs `(x_i, y_i)`, an element
of `ys` past its end reading as 0, whose elements are finite, whose splittings do not overflow, and
whose products times `(1 + 2 ^ -26) ^ 2` lie below the overflow threshold, with `n u < 1` and
`(1 + u) ^ (2 n) (Σ |x_i y_i| + n (2 ^ -1073 + 1))` below the largest finite value, returns a finite
float within `u |xᵀy| + γ_n² Σ |x_i y_i| + (1 + u) n (η + γ_n ((γ_n + 1) 2 ^ -1075 + η))` of the
exact dot product `xᵀy`, where `η = 2 ^ -1073`. -/
theorem dot2_master :
    Verified.Master compiled.module compiled.tables "dot2" compiled.dot2.bound
      (fun x : Array Float × Array Float =>
        (∀ i : Fin x.1.size, Finite x.1[i].toBits ∧ Finite x.2[i.1]!.toBits ∧
          |val x.1[i]| * (2 ^ 27 + 1) < overflow ∧ |val x.2[i.1]!| * (2 ^ 27 + 1) < overflow ∧
          |val x.1[i] * val x.2[i.1]!| * (1 + 1 / 2 ^ 26) ^ 2 < overflow) ∧
        x.1.size * u < 1 ∧
        (1 + u) ^ (2 * x.1.size) * (absDot x.1 x.2 + x.1.size * (1 / 2 ^ 1073 + 1)) < maxFinite)
      (fun x (y : Float) => Finite y.toBits ∧
        |val y - dot x.1 x.2| ≤ u * |dot x.1 x.2| + gamma x.1.size ^ 2 * absDot x.1 x.2 +
          (1 + u) * x.1.size * (1 / 2 ^ 1073 +
            gamma x.1.size * ((gamma x.1.size + 1) * (1 / 2 ^ 1075) + 1 / 2 ^ 1073))) :=
  .of_trapFree (.ofA compiled.dot2.trapFree) nofun dot2_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ ⟨hp, hn, hov⟩ => Dot2DekkerProof.dot2_bound x.1 x.2 hp hn hov

#print axioms dot2_master

end Library.Numerics.ErrorFree
