module

public import Library.Numerics.Float64.LogSumExp.LogSumExpTerm
public import Library.Numerics.Float64.LogSumExp.Program
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The loops of `logsumexp`.  `scan_inv` states what `scan` returns: whether the array holds a NaN,
and, when it holds none, a word that is negative infinity or an element and that no element
exceeds in value.  The values of the infinities are `±2 ^ 1024`, so the comparison `x > a` of two
words other than NaNs compares their values (`gt_iff`).  `sum_inv` bounds the sum of
`sumShiftedWith`: for elements that are finite and at most `m`, or negative infinity, the result
approximates the exact sum `T` of the computed terms within `n (1 + 2 ^ -28) T / 2 ^ 53` for
`n ≤ 2 ^ 24` elements, which is the bound of recursive summation of nonnegative terms.
-/

namespace Library.Numerics.Float64.LogSumExp.LogSumExpLoops

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx StepError

set_option exponentiation.threshold 4096

theorem value_neg_inf : value (0xFFF0000000000000 : UInt64) = -(2 : ℝ) ^ 1024 := by
  have h : Wasm.IEEE64.scaledValue (0xFFF0000000000000 : UInt64) = -(2 : Int) ^ 2098 := by
    decide +kernel
  rw [value, h]
  norm_num

theorem neg_inf_bits : (Float.ofBits 0xFFF0000000000000).toBits = 0xFFF0000000000000 := by
  rw [F64Bits.toBits_ofBits]; decide

/-- A finite word has magnitude below `2 ^ 1024`. -/
theorem abs_value_lt (w : UInt64) (hw : Finite w) : |value w| < (2 : ℝ) ^ 1024 := by
  rw [← F64UpperWord.value_abs]
  apply F64Magnitude.finite_below_overflow
  obtain ⟨he, hf, hs⟩ := F64Sign.fields_abs w
  have hwf := hw
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hwf
  rw [← he] at hwf
  have ha := (Wasm.IEEE64.abs w).toNat_lt
  unfold Wasm.IEEE64.exponent at hwf
  unfold Wasm.IEEE64.sign at hs
  simp only [bne_iff_ne, ne_eq, decide_eq_false_iff_not, not_le] at hwf hs
  change (Wasm.IEEE64.abs w).toNat < 0x7FF0000000000000
  omega

/-- On words other than NaNs, `a < b` compares values. -/
theorem lt_iff (a b : Float) (ha : Wasm.IEEE64.isNaN a.toBits = false)
    (hb : Wasm.IEEE64.isNaN b.toBits = false) : a < b ↔ value a.toBits < value b.toBits := by
  rw [F64Bits.lt_iff]
  simp only [Wasm.IEEE64.lt, ha, hb, Bool.or_false, Bool.false_eq_true, ite_false,
    decide_eq_true_eq, value]
  constructor
  · intro h; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  · intro h
    have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 1074)).mp h
    exact_mod_cast this

/-- The NaN test of `scan`. -/
theorem nan_test (w : UInt64) :
    decide ((w &&& 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000) = Wasm.IEEE64.isNaN w := by
  have hw := w.toNat_lt
  have hand : (w &&& 0x7FFFFFFFFFFFFFFF).toNat = w.toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and]
    have : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  unfold Wasm.IEEE64.isNaN Wasm.IEEE64.exponent Wasm.IEEE64.fraction
  by_cases h : w.toNat % 2 ^ 63 > 0x7FF0000000000000
  · have h1 : (w &&& 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hand]; simpa using h
    simp only [h1, decide_true]
    symm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    omega
  · have h1 : ¬ (w &&& 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hand]; simpa using h
    simp only [h1, decide_false]
    symm
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq]
    omega

/-- The state of `scan` after `k` elements. -/
def ScanInv (xs : Array Float) (k : Nat) (acc : Float × Bool) : Prop :=
  (acc.2 = true ↔ ∃ j < k, Wasm.IEEE64.isNaN xs[j]!.toBits = true) ∧
  ((∀ j < k, Wasm.IEEE64.isNaN xs[j]!.toBits = false) →
    Wasm.IEEE64.isNaN acc.1.toBits = false ∧
    (acc.1.toBits = 0xFFF0000000000000 ∨ ∃ j < k, acc.1 = xs[j]!) ∧
    ∀ j < k, value xs[j]!.toBits ≤ value acc.1.toBits)

theorem scan_inv (xs : Array Float) (hn : xs.size < 2 ^ 64) : ScanInv xs xs.size (scan xs) := by
  have hsz : xs.size.toUInt64.toNat = xs.size := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hn)]
  rw [← hsz]
  unfold scan
  refine LeanExe.Dialect.loop_induction (P := ScanInv xs) ?_ ?_
  · refine ⟨by simp, fun _ => ⟨by rw [neg_inf_bits]; decide, Or.inl neg_inf_bits, by simp⟩⟩
  · intro k acc hk ih
    have hkk : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by rw [hsz] at hk; simp [UInt64.size]; omega)
    obtain ⟨ih1, ih2⟩ := ih
    simp only [hkk]
    set x := xs[k]! with hxd
    refine ⟨?_, fun hno => ?_⟩
    · simp only [Bool.or_eq_true, nan_test, ih1]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨k, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact Or.inl ⟨j, hjk, h⟩
        · have : j = k := by omega
          subst this
          exact Or.inr h
    · obtain ⟨ha, hor, hle⟩ := ih2 (fun j hj => hno j (by omega))
      have hx : Wasm.IEEE64.isNaN x.toBits = false := hno k (by omega)
      by_cases hgt : x > acc.1
      · simp only [hgt, ite_true]
        have hlt := (lt_iff acc.1 x ha hx).mp hgt
        refine ⟨hx, Or.inr ⟨k, by omega, rfl⟩, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact (hle j hjk).trans hlt.le
        · have : j = k := by omega
          subst this; exact le_rfl
      · simp only [hgt, ite_false]
        have hge : value x.toBits ≤ value acc.1.toBits := by
          by_contra hc
          push Not at hc
          exact hgt ((lt_iff acc.1 x ha hx).mpr hc)
        refine ⟨ha, ?_, fun j hj => ?_⟩
        · rcases hor with h | ⟨j, hj, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, by omega, h⟩
        · rcases Nat.lt_or_ge j k with hjk | hjk
          · exact hle j hjk
          · have : j = k := by omega
            subst this; exact hge

/-- The computed term of element `x`, 0 for negative infinity. -/
noncomputable def computed (x m : Float) : ℝ :=
  if x.toBits = 0xFFF0000000000000 then 0 else value (Exp.exp (x - m)).toBits

/-- The exact term of element `x`, 0 for negative infinity. -/
noncomputable def shifted (x m : Float) : ℝ :=
  if x.toBits = 0xFFF0000000000000 then 0 else Real.exp (value x.toBits - value m.toBits)

/-- Elements that are negative infinity, or finite and at most `m`. -/
def Admissible (xs : Array Float) (m : Float) : Prop :=
  ∀ j < xs.size, xs[j]!.toBits = 0xFFF0000000000000 ∨
    (Finite xs[j]!.toBits ∧ value xs[j]!.toBits ≤ value m.toBits)

theorem term_facts (x m : Float) (hm : Finite m.toBits)
    (h : x.toBits = 0xFFF0000000000000 ∨ (Finite x.toBits ∧ value x.toBits ≤ value m.toBits)) :
    0 ≤ computed x m ∧ computed x m ≤ 2 ∧ 0 ≤ shifted x m ∧ shifted x m ≤ 1 ∧
      |computed x m - shifted x m| ≤ 3 * shifted x m / 2 ^ 53 + (3 / 8) / 2 ^ 53 := by
  unfold computed shifted
  by_cases hx : x.toBits = 0xFFF0000000000000
  · simp only [hx, ite_true, sub_self, abs_zero, mul_zero, zero_div, zero_add]
    exact ⟨le_rfl, by norm_num, le_rfl, by norm_num, by positivity⟩
  · simp only [hx, ite_false]
    obtain ⟨hf, hle⟩ := h.resolve_left hx
    obtain ⟨-, h0, h2, he⟩ := LogSumExpTerm.term_bound x m hf hm hle
    exact ⟨h0, h2, (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith), he⟩

/-- The state of the summation after `k` elements. -/
def SumInv (xs : Array Float) (m : Float) (k : Nat) (s : Float) : Prop :=
  FApprox s (∑ j ∈ Finset.range k, computed xs[j]! m)
    (k * (1 + 1 / 2 ^ 28) / 2 ^ 53 * ∑ j ∈ Finset.range k, computed xs[j]! m)

theorem sum_inv (xs : Array Float) (m : Float) (hm : Finite m.toBits) (hn : xs.size ≤ 2 ^ 24)
    (hxs : Admissible xs m) :
    SumInv xs m xs.size (sumShiftedWith Exp.expTable xs m) := by
  have hsz : xs.size.toUInt64.toNat = xs.size := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  rw [← hsz]
  unfold sumShiftedWith
  refine LeanExe.Dialect.loop_induction (P := SumInv xs m) ?_ ?_
  · unfold SumInv
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    have h := approx_self (0.0 : Float).toBits (by rw [zero_bits]; exact zero_finite)
    rw [zero_bits, F64Magnitude.value_zero] at h
    unfold FApprox
    rw [zero_bits]
    exact h
  · intro k s hk ih
    rw [hsz] at hk
    have hkk : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    simp only [hkk]
    unfold SumInv at ih ⊢
    rw [Finset.sum_range_succ]
    set T := ∑ j ∈ Finset.range k, computed xs[j]! m with hT
    have hfacts := fun j (hj : j < xs.size) => term_facts xs[j]! m hm (hxs j hj)
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j hj => (hfacts j (by
      simp at hj; omega)).1)
    have hT2 : T ≤ 2 * k := by
      have := Finset.sum_le_sum (s := Finset.range k) (f := fun j => computed xs[j]! m)
        (g := fun _ => (2 : ℝ)) (fun j hj => (hfacts j (by simp at hj; omega)).2.1)
      simpa [mul_comm] using this
    have hkr : (k : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (by omega : k ≤ 2 ^ 24)
    obtain ⟨hc0, hc2, -, -, -⟩ := hfacts k hk
    set c := computed xs[k]! m with hcd
    have hc : (1 : ℝ) + 1 / 2 ^ 28 ≥ 0 := by norm_num
    by_cases hneg : xs[k]!.toBits = 0xFFF0000000000000
    · have hbeq : (xs[k]!.toBits == 0xFFF0000000000000) = true := by simp [hneg]
      simp only [hbeq, ite_true]
      have hc0' : c = 0 := by rw [hcd, computed, if_pos hneg]
      rw [hc0', add_zero]
      refine ih.mono ?_
      have : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 ≤ ((k + 1 : ℕ) : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hc
        push_cast; linarith
      exact mul_le_mul_of_nonneg_right this hT0
    · have hbeq : (xs[k]!.toBits == 0xFFF0000000000000) = false := by simp [hneg]
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have hfin := ((hxs k hk).resolve_left hneg).1
      obtain ⟨hτf, -, -, -⟩ := LogSumExpTerm.term_bound xs[k]! m hfin hm
        ((hxs k hk).resolve_left hneg).2
      have hcv : c = value (Exp.exp (xs[k]! - m)).toBits := by rw [hcd, computed, if_neg hneg]
      have hτ : FApprox (Exp.expWith Exp.expTable (xs[k]! - m)) c 0 := by
        rw [hcv]; exact approx_self _ hτf
      set E := (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T with hE
      have hE0 : 0 ≤ E := by positivity
      have hE1 : E ≤ T := by
        rw [hE]
        have : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        nlinarith
      have hr := fapprox_add ih hτ (T + c + E) (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by nlinarith)
      refine hr.mono ?_
      -- `E + (T + c + E) u ≤ (k + 1) (1 + 2 ^ -28) u (T + c)`
      push_cast
      rw [hE]
      have hku : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 ≤ 1 / 2 ^ 28 := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ^ 24 * (1 + 1 / 2 ^ 28) ≤ 1 / 2 ^ 28 * 2 ^ 53 := by norm_num
        nlinarith
      have key : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T * (1 / 2 ^ 53) ≤
          1 / 2 ^ 28 * (1 / 2 ^ 53) * (T + c) := by
        have h1 : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T ≤ 1 / 2 ^ 28 * T :=
          mul_le_mul_of_nonneg_right hku hT0
        nlinarith
      have hsplit : ((k : ℝ) + 1) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * (T + c) =
          (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * (T + c) + (1 + 1 / 2 ^ 28) / 2 ^ 53 * (T + c) := by
        ring
      rw [hsplit]
      have h2 : (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T ≤ (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * (T + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (T + c + (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T) / 2 ^ 53 =
          (T + c) * (1 / 2 ^ 53) + (k : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T * (1 / 2 ^ 53) := by ring
      rw [h3]
      have h4 : (1 + 1 / 2 ^ 28) / 2 ^ 53 * (T + c) = (T + c) * (1 / 2 ^ 53) +
          1 / 2 ^ 28 * (1 / 2 ^ 53) * (T + c) := by ring
      linarith

end Library.Numerics.Float64.LogSumExp.LogSumExpLoops
