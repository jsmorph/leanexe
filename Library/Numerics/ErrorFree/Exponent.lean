module

public import Library.Numerics.ErrorFree.Spec
public import Library.Numerics.ErrorFree.Grid

@[expose] public section

/-!
The exponent and spacing of the specification on words.  For a word `w`, `Spec.expo` of its
value is `gx w - 1022`, where `Grid.gx w` is its exponent field less one, 0 for the subnormal words
(`expo_value`), so `Spec.ulp` of its value is `2 ^ gx w` scaled units (`ulp_value`), and a real
number is an integer multiple of that spacing exactly when it lies on the grid `2 ^ gx w`
(`onGrid_iff`).  `bits_of_grid` reads `Spec.Bits k` off a grid number of fewer than `2 ^ k` steps.
-/

namespace Library.Numerics.ErrorFree.Exponent

open CodeLib.IEEE64 LeanExe.ProofKit Grid Spec

set_option exponentiation.threshold 4096

theorem scaled_zpow (n : ℕ) : (2 : ℝ) ^ n / 2 ^ 1074 = (2 : ℝ) ^ ((n : ℤ) - 1074) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  norm_num

/-- The exponent of a word's value is its grid exponent less 1022. -/
theorem expo_value (w : UInt64) : expo (value w) = (gx w : ℤ) - 1022 := by
  unfold expo
  by_cases he : Wasm.IEEE64.exponent w = 0
  · have hg : gx w = 0 := by unfold gx; omega
    have hm : Wasm.IEEE64.scaledMagnitude w < 2 ^ 52 := by
      have hf : Wasm.IEEE64.fraction w < 2 ^ 52 := Nat.mod_lt _ (by positivity)
      simp only [Wasm.IEEE64.scaledMagnitude, he, beq_self_eq_true, ite_true]
      exact hf
    have h : |value w| < (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [F64RoundNearest.abs_value, show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 / 2 ^ 1074 by
        rw [scaled_zpow]; norm_num]
      exact div_lt_div_of_pos_right (by exact_mod_cast hm) (by positivity)
    rw [ite_eq_left h, hg]
    norm_num
  · have he1 : 1 ≤ Wasm.IEEE64.exponent w := by omega
    have hlo := word_ge w he1
    have hhi := word_lt w
    rw [scaled_zpow] at hlo hhi
    have hpos : 0 < |value w| := lt_of_lt_of_le (by positivity) hlo
    rw [ite_eq_right (by
      push Not
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (((52 + gx w : ℕ) : ℤ) - 1074) :=
            zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
        _ ≤ |value w| := hlo)]
    have h1 : |value w| < ((2 : ℕ) : ℝ) ^ ((gx w : ℤ) - 1022 + 1) := by
      rw [Nat.cast_ofNat, show ((gx w : ℤ) - 1022 + 1) = (((53 + gx w : ℕ) : ℤ) - 1074) by
        push_cast; ring]
      exact hhi
    have h2 : ((2 : ℕ) : ℝ) ^ ((gx w : ℤ) - 1022) ≤ |value w| := by
      rw [Nat.cast_ofNat, show ((gx w : ℤ) - 1022) = (((52 + gx w : ℕ) : ℤ) - 1074) by
        push_cast; ring]
      exact hlo
    have l1 := (Int.lt_zpow_iff_log_lt (by norm_num) hpos).mp h1
    have l2 := (Int.zpow_le_iff_le_log (by norm_num) hpos).mp h2
    omega

/-- The spacing of the binade of a word's value is `2 ^ gx w` scaled units. -/
theorem ulp_value (w : UInt64) : ulp (value w) = 2 ^ gx w / 2 ^ 1074 := by
  unfold ulp
  rw [expo_value w, scaled_zpow]
  congr 1
  ring

/-- A multiple of the spacing of a word's binade lies on the word's grid. -/
theorem onGrid_iff (r : ℝ) (w : UInt64) :
    OnGrid r (gx w) ↔ ∃ k : ℤ, r = k * ulp (value w) := by
  rw [ulp_value w]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; ring⟩

/-- A grid number of fewer than `2 ^ k` steps has at most `k` significant bits. -/
theorem bits_of_grid (r : ℝ) (g k : ℕ) (n : ℤ) (hn : r = (n : ℝ) * 2 ^ g / 2 ^ 1074)
    (hk : |n| < 2 ^ k) : Bits k r :=
  ⟨n, (g : ℤ) - 1074, hk, by omega, by rw [hn, mul_div_assoc, scaled_zpow]⟩

#print axioms expo_value
#print axioms ulp_value

end Library.Numerics.ErrorFree.Exponent
