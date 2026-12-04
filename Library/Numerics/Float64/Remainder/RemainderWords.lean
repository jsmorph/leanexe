module

public import Library.Numerics.Float64.Remainder.Program
public import Library.Numerics.Float64.Remainder.Spec
public import Library.Numerics.Float64.Rounding.ExponentTheorem
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The words of the Remainder program.  `shiftRem x y d` is `(x · 2 ^ d) mod y` with the low word of
`(x · 2 ^ d) / y` (`shiftRem_spec`), by induction over the loop with `x · 2 ^ (11 k) = Q y + R`
after `k` steps: a shift of `R < y < 2 ^ 53` by at most 11 bits fits a word, and
`(Q y + R) 2 ^ j = (Q 2 ^ j) y + R 2 ^ j`.  `packExact s r e` is the word of value
`(-1) ^ s r 2 ^ (e - 1075)` (`packExact_spec`), and `divRem` divides the magnitudes on the grid of
the smaller operand (`divRem_spec`).
-/

namespace Library.Numerics.Float64.Remainder.RemainderWords

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Arithmetic.Fma FmaDecode FmaWords
  Library.Numerics.Float64.Rounding.RoundingWords Library.Numerics.Float64.Rounding.ExponentTheorem

/-- One step of `shiftStep`: from `x 2 ^ j = Q y + R` with the remainder and the low word of the
quotient, to the same for `x 2 ^ (j + k)`. -/
theorem shiftStep_spec (y k : UInt64) (s : UInt64 × UInt64) (X : ℕ) (hy0 : 0 < y.toNat)
    (hy : y.toNat < 2 ^ 53) (hk : k.toNat ≤ 11) (h1 : s.1.toNat = X % y.toNat)
    (h2 : s.2.toNat = X / y.toNat % 2 ^ 64) :
    (shiftStep y k s).1.toNat = X * 2 ^ k.toNat % y.toNat ∧
      (shiftStep y k s).2.toNat = X * 2 ^ k.toNat / y.toNat % 2 ^ 64 := by
  have hr : X % y.toNat < y.toNat := Nat.mod_lt _ hy0
  have hk64 : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
  have hpk : 2 ^ k.toNat ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hk
  have ht : (s.1 <<< k).toNat = X % y.toNat * 2 ^ k.toNat := by
    rw [shl_toNat, h1, hk64]
    apply Nat.mod_eq_of_lt
    calc X % y.toNat * 2 ^ k.toNat < 2 ^ 53 * 2 ^ 11 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) hpk (by positivity)
      _ = 2 ^ 64 := by norm_num
  have hdecomp : X * 2 ^ k.toNat =
      (X / y.toNat * 2 ^ k.toNat) * y.toNat + X % y.toNat * 2 ^ k.toNat := by
    have := Nat.div_add_mod X y.toNat
    calc X * 2 ^ k.toNat = (y.toNat * (X / y.toNat) + X % y.toNat) * 2 ^ k.toNat := by rw [this]
      _ = _ := by ring
  have hmod : X * 2 ^ k.toNat % y.toNat = X % y.toNat * 2 ^ k.toNat % y.toNat := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hdiv : X * 2 ^ k.toNat / y.toNat =
      X / y.toNat * 2 ^ k.toNat + X % y.toNat * 2 ^ k.toNat / y.toNat := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hy0, Nat.add_comm]
  constructor
  · show (s.1 <<< k % y).toNat = _
    rw [UInt64.toNat_mod, ht, hmod]
  · show ((s.2 <<< k) + (s.1 <<< k) / y).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_div, ht, shl_toNat, h2, hk64, hdiv, Nat.mod_mul_mod,
      Nat.mod_add_mod]

/-- `shiftRem x y d` is `(x · 2 ^ d) mod y` with the low word of `(x · 2 ^ d) / y`. -/
theorem shiftRem_spec (x y d : UInt64) (hy0 : 0 < y.toNat) (hy : y.toNat < 2 ^ 53) :
    (shiftRem x y d).1.toNat = x.toNat * 2 ^ d.toNat % y.toNat ∧
      (shiftRem x y d).2.toNat = x.toNat * 2 ^ d.toNat / y.toNat % 2 ^ 64 := by
  simp only [shiftRem]
  have hloop := LeanExe.Dialect.loop_induction (n := d / 11) (init := (x % y, x / y))
    (f := fun _ s => shiftStep y 11 s)
    (fun k (s : UInt64 × UInt64) => s.1.toNat = x.toNat * 2 ^ (11 * k) % y.toNat ∧
      s.2.toNat = x.toNat * 2 ^ (11 * k) / y.toNat % 2 ^ 64)
    (by
      refine ⟨?_, ?_⟩
      · show (x % y).toNat = _
        rw [UInt64.toNat_mod]; simp
      · show (x / y).toNat = _
        rw [UInt64.toNat_div]; simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
        exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt)).symm)
    (fun k s _ ⟨h1, h2⟩ => by
      obtain ⟨a, b⟩ := shiftStep_spec y 11 s (x.toNat * 2 ^ (11 * k)) hy0 hy (by decide) h1 h2
      have e : x.toNat * 2 ^ (11 * k) * 2 ^ (11 : UInt64).toNat = x.toNat * 2 ^ (11 * (k + 1)) := by
        rw [show (11 : UInt64).toNat = 11 from rfl, Nat.mul_assoc, ← pow_add]; ring_nf
      rw [e] at a b
      exact ⟨a, b⟩)
  obtain ⟨h1, h2⟩ := hloop
  have hk : (d % 11).toNat ≤ 11 := by rw [UInt64.toNat_mod]; simp; omega
  obtain ⟨a, b⟩ := shiftStep_spec y (d % 11) _ _ hy0 hy hk h1 h2
  have e : x.toNat * 2 ^ (11 * (d / 11).toNat) * 2 ^ (d % 11).toNat = x.toNat * 2 ^ d.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mod, Nat.mul_assoc, ← pow_add]
    simp only [show (11 : UInt64).toNat = 11 from rfl]
    rw [show 11 * (d.toNat / 11) + d.toNat % 11 = d.toNat by omega]
  rw [e] at a b
  exact ⟨a, b⟩

theorem sign_or (s G : UInt64) (hs : s.toNat ≤ 1) (hG : G.toNat < 2 ^ 63) :
    ((s <<< 63) ||| G).toNat = s.toNat * 2 ^ 63 + G.toNat := by
  rw [UInt64.toNat_or, shl_toNat]
  have h63 : (63 : UInt64).toNat % 64 = 63 := rfl
  rw [h63, Nat.mod_eq_of_lt (by
    calc s.toNat * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hs
      _ < 2 ^ 64 := by norm_num)]
  exact or_add _ _ 63 hG (by simp)

/-- The fields, sign, and value of a word of toNat `s 2 ^ 63 + G`, `G < 2 ^ 63`, whose exponent
field is not 2047. -/
theorem word_of (W s : UInt64) (G : ℕ) (hs : s.toNat ≤ 1) (hG : G < 2 ^ 63)
    (hW : W.toNat = s.toNat * 2 ^ 63 + G) (hf : G / 2 ^ 52 < 2047) :
    Finite W ∧ Wasm.IEEE64.isNaN W = false ∧ (Wasm.IEEE64.sign W = true ↔ s.toNat = 1) ∧
      Wasm.IEEE64.exponent W = G / 2 ^ 52 ∧ Wasm.IEEE64.fraction W = G % 2 ^ 52 := by
  have hE : Wasm.IEEE64.exponent W = G / 2 ^ 52 := by
    unfold Wasm.IEEE64.exponent; rw [hW]
    rcases (show s.toNat = 0 ∨ s.toNat = 1 by omega) with h | h <;> rw [h] <;> omega
  have hF : Wasm.IEEE64.fraction W = G % 2 ^ 52 := by
    unfold Wasm.IEEE64.fraction; rw [hW]
    rcases (show s.toNat = 0 ∨ s.toNat = 1 by omega) with h | h <;> rw [h] <;> omega
  have hfin : Finite W := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; rw [hE]; simp; omega
  refine ⟨hfin, not_nan_of_finite W hfin, ?_, hE, hF⟩
  unfold Wasm.IEEE64.sign; rw [hW]
  rcases (show s.toNat = 0 ∨ s.toNat = 1 by omega) with h | h <;> rw [h] <;> simp <;> omega

/-- `packExact s r e` is the word of value `(-1) ^ s · r · 2 ^ (e - 1075)`, with the sign `s`. -/
theorem packExact_spec (s r e : UInt64) (hs : s.toNat ≤ 1) (hr : r.toNat < 2 ^ 53)
    (he1 : 1 ≤ e.toNat) (he2 : e.toNat ≤ 2046) :
    Finite (packExact s r e) ∧ Wasm.IEEE64.isNaN (packExact s r e) = false ∧
      (Wasm.IEEE64.sign (packExact s r e) = true ↔ s.toNat = 1) ∧
      Wasm.IEEE64.scaledMagnitude (packExact s r e) = r.toNat * 2 ^ (e.toNat - 1) := by
  unfold packExact
  by_cases h0 : r == 0
  · rw [ite_eq_left h0]
    have hr0 : r.toNat = 0 := by rw [beq_toNat] at h0; exact h0
    have hW := sign_or s 0 hs (by simp)
    rw [UInt64.or_zero] at hW
    obtain ⟨hf, hn, hsg, hE, hF⟩ := word_of (s <<< 63) s 0 hs (by norm_num) (by simpa using hW)
      (by norm_num)
    refine ⟨hf, hn, hsg, ?_⟩
    rw [hr0, Nat.zero_mul]
    unfold Wasm.IEEE64.scaledMagnitude
    rw [hE, hF]; rfl
  · rw [ite_eq_right h0]
    have hr0 : r.toNat ≠ 0 := by rw [beq_toNat] at h0; exact h0
    obtain ⟨hp64, hp1, hp2⟩ := msb64_spec r hr0
    generalize msb64 r = p at hp64 hp1 hp2 ⊢
    have hp52 : p.toNat ≤ 52 := by
      by_contra hc
      have : 2 ^ 53 ≤ 2 ^ p.toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hep : (e + p).toNat = e.toNat + p.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hn : e + p ≥ 53
    · rw [ite_eq_left hn]
      have hn' : 53 ≤ e.toNat + p.toNat := by
        rw [← hep]; exact (le_lit _ 53 (by norm_num)).mp hn
      set E := e.toNat + p.toNat - 52 with hEdef
      have hEw : ((e + p - 52) <<< 52).toNat = E * 2 ^ 52 := by
        rw [shl_toNat, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hep]; simp; omega),
          hep]
        simp only [UInt64.reduceToNat]
        exact Nat.mod_eq_of_lt (by
          calc (e.toNat + p.toNat - 52) * 2 ^ 52 ≤ 2046 * 2 ^ 52 :=
                Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 64 := by norm_num)
      have hsh : (r <<< (52 - p)).toNat = r.toNat * 2 ^ (52 - p.toNat) := by
        rw [shl_toNat, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        simp only [UInt64.reduceToNat]
        rw [show (52 - p.toNat) % 64 = 52 - p.toNat by omega]
        apply Nat.mod_eq_of_lt
        calc r.toNat * 2 ^ (52 - p.toNat) < 2 ^ (p.toNat + 1) * 2 ^ (52 - p.toNat) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ = 2 ^ 53 := by rw [← pow_add, show p.toNat + 1 + (52 - p.toNat) = 53 by omega]
          _ < 2 ^ 64 := by norm_num
      have hlo : 2 ^ 52 ≤ r.toNat * 2 ^ (52 - p.toNat) := by
        calc 2 ^ 52 = 2 ^ p.toNat * 2 ^ (52 - p.toNat) := by
              rw [← pow_add, show p.toNat + (52 - p.toNat) = 52 by omega]
          _ ≤ _ := Nat.mul_le_mul_right _ hp1
      have hhi : r.toNat * 2 ^ (52 - p.toNat) < 2 ^ 53 := by
        calc r.toNat * 2 ^ (52 - p.toNat) < 2 ^ (p.toNat + 1) * 2 ^ (52 - p.toNat) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ = 2 ^ 53 := by rw [← pow_add, show p.toNat + 1 + (52 - p.toNat) = 53 by omega]
      have hF : ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF).toNat =
          r.toNat * 2 ^ (52 - p.toNat) - 2 ^ 52 := by
        rw [UInt64.toNat_and, hsh]
        have : (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hG : (((e + p - 52) <<< 52) ||| ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF)).toNat =
          E * 2 ^ 52 + (r.toNat * 2 ^ (52 - p.toNat) - 2 ^ 52) := by
        rw [UInt64.toNat_or, hEw, hF]
        exact or_add _ _ 52 (by omega) (by simp)
      have hW := sign_or s (((e + p - 52) <<< 52) ||| ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF)) hs
        (by rw [hG]; omega)
      rw [hG] at hW
      have hWor : (s <<< 63) ||| ((e + p - 52) <<< 52) |||
          ((r <<< (52 - p)) &&& (0xFFFFFFFFFFFFF : UInt64)) =
          (s <<< 63) ||| (((e + p - 52) <<< 52) |||
            ((r <<< (52 - p)) &&& (0xFFFFFFFFFFFFF : UInt64))) :=
        UInt64.or_assoc _ _ _
      rw [hWor]
      obtain ⟨hf, hnn, hsg, hE, hFr⟩ := word_of _ s _ hs (by omega) hW (by omega)
      refine ⟨hf, hnn, hsg, ?_⟩
      have hE' : Wasm.IEEE64.exponent ((s <<< 63) ||| (((e + p - 52) <<< 52) |||
          ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF))) = E := by rw [hE]; omega
      have hF' : Wasm.IEEE64.fraction ((s <<< 63) ||| (((e + p - 52) <<< 52) |||
          ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF))) = r.toNat * 2 ^ (52 - p.toNat) - 2 ^ 52 := by
        rw [hFr]; omega
      unfold Wasm.IEEE64.scaledMagnitude
      rw [hE', hF', ite_eq_right (by simp; omega)]
      rw [show 2 ^ 52 + (r.toNat * 2 ^ (52 - p.toNat) - 2 ^ 52) = r.toNat * 2 ^ (52 - p.toNat) by
        omega, Nat.mul_assoc, ← pow_add, show 52 - p.toNat + (E - 1) = e.toNat - 1 by omega]
    · rw [ite_eq_right hn]
      have hn' : e.toNat + p.toNat < 53 := by
        by_contra hc; exact hn ((le_lit _ 53 (by norm_num)).mpr (by rw [hep]; omega))
      have hsh : (r <<< (e - 1)).toNat = r.toNat * 2 ^ (e.toNat - 1) := by
        rw [shl_toNat, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        simp only [UInt64.reduceToNat]
        rw [show (e.toNat - 1) % 64 = e.toNat - 1 by omega]
        apply Nat.mod_eq_of_lt
        calc r.toNat * 2 ^ (e.toNat - 1) < 2 ^ (p.toNat + 1) * 2 ^ (e.toNat - 1) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ ≤ 2 ^ 52 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 2 ^ 64 := by norm_num
      have hsmall : r.toNat * 2 ^ (e.toNat - 1) < 2 ^ 52 := by
        calc r.toNat * 2 ^ (e.toNat - 1) < 2 ^ (p.toNat + 1) * 2 ^ (e.toNat - 1) :=
              Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
          _ ≤ 2 ^ 52 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hW := sign_or s (r <<< (e - 1)) hs (by rw [hsh]; omega)
      rw [hsh] at hW
      obtain ⟨hf, hnn, hsg, hE, hFr⟩ := word_of _ s _ hs (by omega) hW (by omega)
      refine ⟨hf, hnn, hsg, ?_⟩
      unfold Wasm.IEEE64.scaledMagnitude
      rw [hE, hFr, Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hsmall]
      rfl

#print axioms shiftRem_spec
#print axioms packExact_spec

end Library.Numerics.Float64.Remainder.RemainderWords
