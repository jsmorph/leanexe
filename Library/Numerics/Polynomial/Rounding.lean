module

public import LeanExe.ProofKit.F64TopPack
public import LeanExe.ProofKit.F64TopMul
public import LeanExe.ProofKit.F64Saturate
public import LeanExe.ProofKit.F64PackingFinite
public import LeanExe.ProofKit.F64Bits
public import LeanExe.ProofKit.F64Magnitude

@[expose] public section

/-!
Rounded sums and products whose results are finite.  A sum or a product of finite words whose exact
value reaches `2^1024 - 2^970` in magnitude rounds to an infinity (`add_overflow`, `mul_overflow`),
and an operation with an infinite or NaN operand returns an infinity or a NaN (`add_nonfinite`,
`mul_nonfinite`, `sub_nonfinite`).  A finite result of finite operands therefore has the relative
error of a rounding below the overflow threshold (`add_rel`, `sub_rel`, `mul_rel`), and a finite
result of a chain of operations has finite operands at every step.  `fma_step` bounds the error of
`x * r + b` from bounds of the form `(ρ - 1) M + γ` on the errors of `r` and `b`, the form of
Higham's `γ_k` with an absolute term for underflow, and `fma_step_finite` gives a finite result
when those bounds stay below the threshold.
-/

namespace Library.Numerics.Polynomial.Rounding

open CodeLib.IEEE64 LeanExe.ProofKit

set_option exponentiation.threshold 4096

/-! ### Finite and nonfinite words -/

theorem finite_iff (w : UInt64) :
    Finite w ↔ Wasm.IEEE64.isNaN w = false ∧ Wasm.IEEE64.isInfinite w = false := by
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.isNaN Wasm.IEEE64.isInfinite
  by_cases h : Wasm.IEEE64.exponent w = 0x7FF <;> by_cases hf : Wasm.IEEE64.fraction w = 0 <;>
    simp [h, hf]

theorem not_finite_of_nan {w : UInt64} (h : Wasm.IEEE64.isNaN w = true) : ¬Finite w := by
  rw [finite_iff, h]; simp

theorem not_finite_of_infinite {w : UInt64} (h : Wasm.IEEE64.isInfinite w = true) : ¬Finite w := by
  rw [finite_iff, h]; simp

theorem canonicalNaN_not_finite : ¬Finite Wasm.IEEE64.canonicalNaN := by
  unfold CodeLib.IEEE64.Finite; decide

/-- A sum with an infinite or NaN operand is an infinity or a NaN. -/
theorem add_nonfinite {a b : UInt64} (h : ¬Finite a ∨ ¬Finite b) :
    ¬Finite (Wasm.IEEE64.add a b) := by
  unfold Wasm.IEEE64.add
  split
  · exact canonicalNaN_not_finite
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · rename_i hia
      split
      · exact canonicalNaN_not_finite
      · exact not_finite_of_infinite hia
    · rename_i hia
      split
      · rename_i hib
        exact not_finite_of_infinite hib
      · rename_i hib
        exfalso
        simp only [Bool.not_eq_true] at hia hib
        rcases h with h | h
        · exact h ((finite_iff a).mpr ⟨hn.1, hia⟩)
        · exact h ((finite_iff b).mpr ⟨hn.2, hib⟩)

/-- A product with an infinite or NaN operand is an infinity or a NaN. -/
theorem mul_nonfinite {a b : UInt64} (h : ¬Finite a ∨ ¬Finite b) :
    ¬Finite (Wasm.IEEE64.mul a b) := by
  unfold Wasm.IEEE64.mul
  dsimp only
  split
  · exact canonicalNaN_not_finite
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · split
      · exact canonicalNaN_not_finite
      · exact F64Packing.infinity_not_finite _
    · rename_i hia
      split
      · split
        · exact canonicalNaN_not_finite
        · exact F64Packing.infinity_not_finite _
      · rename_i hib
        exfalso
        simp only [Bool.not_eq_true] at hia hib
        rcases h with h | h
        · exact h ((finite_iff a).mpr ⟨hn.1, hia⟩)
        · exact h ((finite_iff b).mpr ⟨hn.2, hib⟩)

theorem negate_finite_iff (b : UInt64) : Finite (Wasm.IEEE64.negate b) ↔ Finite b := by
  have he : Wasm.IEEE64.exponent b < 2048 := Nat.mod_lt _ (by norm_num)
  have hf : Wasm.IEEE64.fraction b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have hE := F64Source.exponent_encodeFinite (!Wasm.IEEE64.sign b) (Wasm.IEEE64.exponent b)
    (Wasm.IEEE64.fraction b) he hf
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.negate
  rw [hE]

/-- A difference with an infinite or NaN operand is an infinity or a NaN. -/
theorem sub_nonfinite {a b : UInt64} (h : ¬Finite a ∨ ¬Finite b) :
    ¬Finite (Wasm.IEEE64.sub a b) := by
  unfold Wasm.IEEE64.sub
  refine add_nonfinite ?_
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun h' => h ((negate_finite_iff b).mp h')

/-! ### Overflow -/

/-- A positive magnitude of at least `2^1024 - 2^970` in units of `2^-2148` rounds to an
infinity. -/
theorem dyadic_overflow (neg : Bool) (n : ℕ) (hn : 2 ^ 3172 - 2 ^ 3118 ≤ n) :
    Wasm.IEEE64.roundDyadicMagnitude neg n 1074 = Wasm.IEEE64.infinity neg := by
  have hbig : (2 : ℕ) ^ 3171 < 2 ^ 3172 - 2 ^ 3118 := by norm_num
  have hn0 : n ≠ 0 := by omega
  have hL1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  have hL2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hL : 3171 ≤ Nat.log2 n := by
    by_contra h
    push Not at h
    have : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 3171 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hne : (n == 0) = false := by simpa using hn0
  have hsh : (Nat.log2 n - (1074 + 52) == 0) = false := by simp; omega
  unfold Wasm.IEEE64.roundDyadicMagnitude
  simp only [hne, hsh, Bool.false_eq_true, ite_false]
  apply F64Saturate.round_overflow
  set o := Nat.log2 n - (1074 + 52) with ho
  by_cases hL' : Nat.log2 n = 3171
  · have hoe : o = 2045 := by omega
    rw [hoe]
    have hlt : n < 2 ^ 3172 := by rw [hL'] at hL2; exact hL2
    have hq : n / 2 ^ 3119 = 2 ^ 53 - 1 := by
      apply Nat.div_eq_of_lt_le
      · have : (2 ^ 53 - 1) * 2 ^ 3119 = 2 ^ 3172 - 2 ^ 3119 := by norm_num
        have h2 : (2 : ℕ) ^ 3172 - 2 ^ 3119 ≤ 2 ^ 3172 - 2 ^ 3118 := by norm_num
        omega
      · have : (2 ^ 53 - 1 + 1) * 2 ^ 3119 = 2 ^ 3172 := by norm_num
        omega
    have hrem : 2 ^ 3119 / 2 ≤ n % 2 ^ 3119 := by
      have h1 := Nat.div_add_mod n (2 ^ 3119)
      rw [hq] at h1
      have h3 : (2 : ℕ) ^ 3119 / 2 = 2 ^ 3118 := by norm_num
      have h4 : 2 ^ 3119 * (2 ^ 53 - 1) = 2 ^ 3172 - 2 ^ 3119 := by norm_num
      have h5 : (2 : ℕ) ^ 3172 - 2 ^ 3118 = 2 ^ 3172 - 2 ^ 3119 + 2 ^ 3118 := by norm_num
      omega
    have hr : Wasm.IEEE32.roundShift n (1074 + 2045) = 2 ^ 53 := by
      rw [show 1074 + 2045 = 3119 by norm_num,
        F64Saturate.roundShift_up n 3119 (2 ^ 53 - 1) hq (by norm_num) hrem]
      norm_num
    rw [hr]
    norm_num
  · have ho2 : 2046 ≤ o := by omega
    have hs : 1074 + o = Nat.log2 n - 52 := by omega
    have hq : 2 ^ 52 ≤ n / 2 ^ (1074 + o) := by
      rw [hs, Nat.le_div_iff_mul_le (by positivity), ← pow_add,
        show 52 + (Nat.log2 n - 52) = Nat.log2 n by omega]
      exact hL1
    have hr : n / 2 ^ (1074 + o) ≤ Wasm.IEEE32.roundShift n (1074 + o) :=
      (CodeLib.IEEE32.roundShift_bounds n (1074 + o)).1
    have hp : 2 ^ 52 * 2 ^ 2046 ≤ Wasm.IEEE32.roundShift n (1074 + o) * 2 ^ o :=
      Nat.mul_le_mul (hq.trans hr) (Nat.pow_le_pow_right (by norm_num) ho2)
    have : (2 : ℕ) ^ 2098 - 2 ^ 2044 ≤ 2 ^ 52 * 2 ^ 2046 := by norm_num
    omega

theorem add_overflow {a b : UInt64} (ha : Finite a) (hb : Finite b)
    (h : 2 ^ 1024 - 2 ^ 970 ≤ |value a + value b|) : ¬Finite (Wasm.IEEE64.add a b) := by
  set z := Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b with hz
  have hp : (0 : ℝ) < 2 ^ 1074 := by positivity
  have hzv : value a + value b = (z : ℝ) / 2 ^ 1074 := by
    simp only [value, hz, Int.cast_add]; ring
  have hzn : (2 ^ 2098 - 2 ^ 2044 : ℕ) ≤ z.natAbs := by
    rw [hzv, abs_div, abs_of_pos hp, le_div_iff₀ hp] at h
    have h1 : ((2 ^ 2098 - 2 ^ 2044 : ℕ) : ℝ) ≤ |(z : ℝ)| := by
      have : ((2 ^ 2098 - 2 ^ 2044 : ℕ) : ℝ) = (2 ^ 1024 - 2 ^ 970) * 2 ^ 1074 := by norm_num
      rw [this]; exact h
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
    exact_mod_cast h1
  have hz0 : (z == 0) = false := by
    have : z ≠ 0 := by
      intro h0
      rw [h0] at hzn
      norm_num at hzn
    simpa using this
  unfold Wasm.IEEE64.add
  simp only [not_nan_of_finite ha, not_nan_of_finite hb, not_infinite_of_finite ha,
    not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true, ite_false, ← hz, hz0]
  rw [F64Saturate.round_overflow _ _ hzn]
  exact F64Packing.infinity_not_finite _

theorem mul_overflow {a b : UInt64} (ha : Finite a) (hb : Finite b)
    (h : 2 ^ 1024 - 2 ^ 970 ≤ |value a * value b|) : ¬Finite (Wasm.IEEE64.mul a b) := by
  rw [mul_finite_rounder a b ha hb]
  have hp : (0 : ℝ) < 2 ^ 2148 := by positivity
  rw [F64MulBounds.product_abs_scaled, le_div_iff₀ hp] at h
  have hn : 2 ^ 3172 - 2 ^ 3118 ≤
      Wasm.IEEE64.scaledMagnitude a * Wasm.IEEE64.scaledMagnitude b := by
    have h1 : ((2 ^ 3172 - 2 ^ 3118 : ℕ) : ℝ) ≤
        ((Wasm.IEEE64.scaledMagnitude a * Wasm.IEEE64.scaledMagnitude b : ℕ) : ℝ) := by
      have : ((2 ^ 3172 - 2 ^ 3118 : ℕ) : ℝ) = (2 ^ 1024 - 2 ^ 970) * 2 ^ 2148 := by norm_num
      rw [this]; exact h
    exact_mod_cast h1
  rw [dyadic_overflow _ _ hn]
  exact F64Packing.infinity_not_finite _

/-! ### Finite results -/

theorem add_lt {a b : UInt64} (ha : Finite a) (hb : Finite b) (hs : Finite (Wasm.IEEE64.add a b)) :
    |value a + value b| < 2 ^ 1024 - 2 ^ 970 :=
  lt_of_not_ge fun h => add_overflow ha hb h hs

theorem mul_lt {a b : UInt64} (ha : Finite a) (hb : Finite b) (hs : Finite (Wasm.IEEE64.mul a b)) :
    |value a * value b| < 2 ^ 1024 - 2 ^ 970 :=
  lt_of_not_ge fun h => mul_overflow ha hb h hs

/-- A finite sum of finite words lies within `u` of the exact sum, relative to its magnitude. -/
theorem add_rel {a b : UInt64} (ha : Finite a) (hb : Finite b) (hs : Finite (Wasm.IEEE64.add a b)) :
    |value (Wasm.IEEE64.add a b) - (value a + value b)| ≤ unitRoundoff64 * |value a + value b| :=
  (F64TopPack.add_real_relative_top a b ha hb (add_lt ha hb hs)).2

/-- A finite product of finite words lies within `u` of the exact product, relative to its
magnitude, plus the underflow term `2^-1075`. -/
theorem mul_rel {a b : UInt64} (ha : Finite a) (hb : Finite b) (hs : Finite (Wasm.IEEE64.mul a b)) :
    |value (Wasm.IEEE64.mul a b) - value a * value b| ≤
      unitRoundoff64 * |value a * value b| + multiplicationUnderflowEpsilon :=
  (F64TopMul.mul_real_top a b ha hb (mul_lt ha hb hs)).2

theorem sub_rel {a b : UInt64} (ha : Finite a) (hb : Finite b) (hs : Finite (Wasm.IEEE64.sub a b)) :
    |value (Wasm.IEEE64.sub a b) - (value a - value b)| ≤ unitRoundoff64 * |value a - value b| := by
  obtain ⟨hnf, hnv⟩ := F64Magnitude.negate_value b hb
  have h := add_rel ha hnf hs
  rw [hnv, ← sub_eq_add_neg] at h
  exact h

/-! ### Floats -/

/-- The value of a float. -/
noncomputable abbrev v (x : Float) : ℝ := value x.toBits

/-- The unit roundoff `2^-53` and the underflow term `2^-1075`. -/
noncomputable abbrev u : ℝ := unitRoundoff64
noncomputable abbrev η : ℝ := multiplicationUnderflowEpsilon

theorem u_eq : u = 1 / 2 ^ 53 := rfl

theorem η_eq : η = 1 / 2 ^ 1075 := by
  norm_num [η, multiplicationUnderflowEpsilon, unitRoundoff64, minNormal64]

theorem u_nonneg : 0 ≤ u := by rw [u_eq]; positivity

theorem η_nonneg : 0 ≤ η := by rw [η_eq]; positivity

theorem fadd_rel {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a + b).toBits) : |v (a + b) - (v a + v b)| ≤ u * |v a + v b| := by
  simp only [v, u]
  rw [F64Bits.toBits_add] at hs ⊢
  exact add_rel ha hb hs

theorem fsub_rel {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a - b).toBits) : |v (a - b) - (v a - v b)| ≤ u * |v a - v b| := by
  simp only [v, u]
  rw [F64Bits.toBits_sub] at hs ⊢
  exact sub_rel ha hb hs

theorem fmul_rel {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hs : Finite (a * b).toBits) : |v (a * b) - v a * v b| ≤ u * |v a * v b| + η := by
  simp only [v, u, η]
  rw [F64Bits.toBits_mul] at hs ⊢
  exact mul_rel ha hb hs

theorem fadd_finite {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v a + v b| < 2 ^ 1024 - 2 ^ 970) : Finite (a + b).toBits := by
  rw [F64Bits.toBits_add]
  exact (F64TopPack.add_real_relative_top _ _ ha hb h).1

theorem fsub_finite {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v a - v b| < 2 ^ 1024 - 2 ^ 970) : Finite (a - b).toBits := by
  rw [F64Bits.toBits_sub]
  exact (F64TopPack.sub_real_relative_top _ _ ha hb h).1

theorem fmul_finite {a b : Float} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v a * v b| < 2 ^ 1024 - 2 ^ 970) : Finite (a * b).toBits := by
  rw [F64Bits.toBits_mul]
  exact (F64TopMul.mul_real_top _ _ ha hb h).1

theorem fadd_nonfinite {a b : Float} (h : ¬Finite a.toBits ∨ ¬Finite b.toBits) :
    ¬Finite (a + b).toBits := by
  rw [F64Bits.toBits_add]; exact add_nonfinite h

theorem fsub_nonfinite {a b : Float} (h : ¬Finite a.toBits ∨ ¬Finite b.toBits) :
    ¬Finite (a - b).toBits := by
  rw [F64Bits.toBits_sub]; exact sub_nonfinite h

theorem fmul_nonfinite {a b : Float} (h : ¬Finite a.toBits ∨ ¬Finite b.toBits) :
    ¬Finite (a * b).toBits := by
  rw [F64Bits.toBits_mul]; exact mul_nonfinite h

/-- `x * r + b` is an infinity or a NaN when one of its operands is. -/
theorem fma_nonfinite {x r b : Float} (h : ¬Finite x.toBits ∨ ¬Finite r.toBits ∨ ¬Finite b.toBits) :
    ¬Finite (x * r + b).toBits := by
  rcases h with h | h | h
  · exact fadd_nonfinite (Or.inl (fmul_nonfinite (Or.inl h)))
  · exact fadd_nonfinite (Or.inl (fmul_nonfinite (Or.inr h)))
  · exact fadd_nonfinite (Or.inr h)

/-- The error of `x * r + b` from errors `(ρ - 1) MR + γ` of `r` and `(σ - 1) MB + δ` of `b`,
when the result is finite. -/
theorem fma_step {x r b : Float} {R B MR MB ρ σ γ δ : ℝ}
    (hx : Finite x.toBits) (hrf : Finite r.toBits) (hbf : Finite b.toBits)
    (hr : |v r - R| ≤ (ρ - 1) * MR + γ) (hR : |R| ≤ MR)
    (hb : |v b - B| ≤ (σ - 1) * MB + δ) (hB : |B| ≤ MB)
    (hs : Finite (x * r + b).toBits) :
    |v (x * r + b) - (v x * R + B)| ≤
      ((1 + u) ^ 2 * ρ - 1) * (|v x| * MR) + ((1 + u) * σ - 1) * MB +
        (1 + u) * (η + (1 + u) * |v x| * γ + δ) := by
  have hm : Finite (x * r).toBits := by
    by_contra h
    exact fadd_nonfinite (Or.inl h) hs
  have e1 := fmul_rel hx hrf hm
  have e2 := fadd_rel hm hbf hs
  have hu := u_nonneg
  have hη := η_nonneg
  have hMR : 0 ≤ MR := (abs_nonneg _).trans hR
  have hMB : 0 ≤ MB := (abs_nonneg _).trans hB
  have hX := abs_nonneg (v x)
  -- magnitudes of the computed operands
  have hrm : |v r| ≤ ρ * MR + γ := by
    have := abs_sub_abs_le_abs_sub (v r) R; nlinarith
  have hbm : |v b| ≤ σ * MB + δ := by
    have := abs_sub_abs_le_abs_sub (v b) B; nlinarith
  have hxr : |v x * v r| ≤ |v x| * (ρ * MR + γ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrm hX
  have hmm : |v (x * r)| ≤ (1 + u) * (|v x| * (ρ * MR + γ)) + η := by
    have := abs_sub_abs_le_abs_sub (v (x * r)) (v x * v r)
    nlinarith
  -- the error of the product against `x R`
  have hmR : |v (x * r) - v x * R| ≤ ((1 + u) * ρ - 1) * (|v x| * MR) + (1 + u) * |v x| * γ + η := by
    have h1 : |v x * v r - v x * R| ≤ |v x| * ((ρ - 1) * MR + γ) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hr hX
    calc |v (x * r) - v x * R| ≤ |v (x * r) - v x * v r| + |v x * v r - v x * R| := abs_sub_le _ _ _
      _ ≤ (u * |v x * v r| + η) + |v x| * ((ρ - 1) * MR + γ) := add_le_add e1 h1
      _ ≤ (u * (|v x| * (ρ * MR + γ)) + η) + |v x| * ((ρ - 1) * MR + γ) := by
          have := mul_le_mul_of_nonneg_left hxr hu; linarith
      _ = ((1 + u) * ρ - 1) * (|v x| * MR) + (1 + u) * |v x| * γ + η := by ring
  calc |v (x * r + b) - (v x * R + B)|
      ≤ |v (x * r + b) - (v (x * r) + v b)| + (|v (x * r) - v x * R| + |v b - B|) := by
        have := abs_sub_le (v (x * r + b)) (v (x * r) + v b) (v x * R + B)
        have h2 : |v (x * r) + v b - (v x * R + B)| ≤ |v (x * r) - v x * R| + |v b - B| := by
          rw [show v (x * r) + v b - (v x * R + B) = (v (x * r) - v x * R) + (v b - B) by ring]
          exact abs_add_le _ _
        linarith
    _ ≤ u * (|v (x * r)| + |v b|) + ((((1 + u) * ρ - 1) * (|v x| * MR) + (1 + u) * |v x| * γ + η) +
          ((σ - 1) * MB + δ)) := by
        have := abs_add_le (v (x * r)) (v b)
        have := mul_le_mul_of_nonneg_left this hu
        linarith
    _ ≤ u * (((1 + u) * (|v x| * (ρ * MR + γ)) + η) + (σ * MB + δ)) +
          ((((1 + u) * ρ - 1) * (|v x| * MR) + (1 + u) * |v x| * γ + η) + ((σ - 1) * MB + δ)) := by
        have := mul_le_mul_of_nonneg_left (add_le_add hmm hbm) hu
        linarith
    _ = ((1 + u) ^ 2 * ρ - 1) * (|v x| * MR) + ((1 + u) * σ - 1) * MB +
          (1 + u) * (η + (1 + u) * |v x| * γ + δ) := by ring

/-- `x * r + b` is finite when the bounds of `fma_step` stay below the overflow threshold. -/
theorem fma_step_finite {x r b : Float} {R B MR MB ρ σ γ δ : ℝ}
    (hx : Finite x.toBits) (hrf : Finite r.toBits) (hbf : Finite b.toBits)
    (hr : |v r - R| ≤ (ρ - 1) * MR + γ) (hR : |R| ≤ MR) (hρ : 1 ≤ ρ) (hγ : 0 ≤ γ)
    (hb : |v b - B| ≤ (σ - 1) * MB + δ) (hB : |B| ≤ MB) (hσ : 1 ≤ σ) (hδ : 0 ≤ δ)
    (hT : (1 + u) ^ 2 * ρ * (|v x| * MR) + (1 + u) * σ * MB +
      (1 + u) * (η + (1 + u) * |v x| * γ + δ) < 2 ^ 1024 - 2 ^ 970) :
    Finite (x * r + b).toBits := by
  have hu := u_nonneg
  have hη := η_nonneg
  have hMR : 0 ≤ MR := (abs_nonneg _).trans hR
  have hMB : 0 ≤ MB := (abs_nonneg _).trans hB
  have hX := abs_nonneg (v x)
  have hrm : |v r| ≤ ρ * MR + γ := by
    have := abs_sub_abs_le_abs_sub (v r) R; nlinarith
  have hbm : |v b| ≤ σ * MB + δ := by
    have := abs_sub_abs_le_abs_sub (v b) B; nlinarith
  have hxr : |v x * v r| ≤ |v x| * (ρ * MR + γ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrm hX
  have hk1 : 0 ≤ u * (|v x| * (ρ * MR)) := by positivity
  have hk2 : 0 ≤ ((1 + u) ^ 2 - 1) * ρ * (|v x| * MR) := by
    have : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
    positivity
  have hk3 : 0 ≤ u * σ * MB := by positivity
  have hk4 : 0 ≤ u * δ + u * η + ((1 + u) ^ 2 - 1) * |v x| * γ := by
    have : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
    positivity
  have hm : Finite (x * r).toBits := fmul_finite hx hrf (by nlinarith)
  have e1 := fmul_rel hx hrf hm
  have hmm : |v (x * r)| ≤ (1 + u) * (|v x| * (ρ * MR + γ)) + η := by
    have := abs_sub_abs_le_abs_sub (v (x * r)) (v x * v r)
    nlinarith
  refine fadd_finite hm hbf ?_
  have := abs_add_le (v (x * r)) (v b)
  nlinarith

end Library.Numerics.Polynomial.Rounding
