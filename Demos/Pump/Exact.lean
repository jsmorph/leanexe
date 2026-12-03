module

public import Demos.Pump.Soundness
public import Library.Numerics.Bignum.NatProof

@[expose] public section

/-!
The pump's posterior in exact integers, for a processor without floating point.  For a histogram
with counts `n_i` and the table's columns `L_i` (leaking) and `H_i` (healthy), `leakProduct` is
`A = Π L_i ^ n_i` and `healthyProduct` is `B = Π H_i ^ n_i`.  The odds of leakage are `A / (9 B)`
(`odds_eq`), so the posterior is `A / (A + 9 B)` (`exactPosterior_eq`), and its rounding to four
places with ties upward is the natural quotient `(20000 A + D) / (2 D)` for `D = A + 9 B`, which
`roundedNat` computes.  `roundedNat_eq` states that it equals `round4 (exactPosterior h)`, the
number whose meaning `step_correct` and `digits_conditional` of `Soundness.lean` state.  A line
multiplies `A` by the observed pattern's `L` and `B` by its `H` (`leakProduct_observe` and
`healthyProduct_observe`).

`limbDigits` computes the same quotient from the limbs of `A` and `B` with the bignum library's
`natAdd`, `natMul`, and `natDivMod`, and `limbDigits_eq` states that on the canonical limbs of `A`
and `B` it returns the canonical limbs of `roundedNat A B`, which is at most 10,000
(`roundedNat_le`).  `natMul_entry` states a line's update of `A` or `B` on limbs.  `lines h` is the
number of lines that a histogram counts, `operands_lt` bounds every operand of `limbDigits` after
`n` lines by `2 ^ (6 n + 15)`, from `A ≤ 36 ^ n` and `B ≤ 60 ^ n`, and `limbs_le` bounds their
limbs by `(6 n + 46) / 32`.  `limbDigits_histogram` joins these: for fewer than `2 ^ 31` lines, the
number that `limbDigits` returns from the limbs of a histogram's `A` and `B` is the patch's
`digits h`, so `digits_conditional` gives its meaning.
-/

namespace Demos.Pump

open Library.Numerics.Bignum
open Library.Numerics.MultiPrecision (value Digits base)

/-- Entry `i` of the leaking column. -/
def leakEntry (i : Nat) : Nat := leaking[i]!.toNat

/-- Entry `i` of the healthy column. -/
def healthyEntry (i : Nat) : Nat := healthy[i]!.toNat

/-- `A = Π L_i ^ n_i` over the eight patterns. -/
def leakProduct (h : Histogram) : Nat := ∏ i ∈ Finset.range 8, leakEntry i ^ frequency h i

/-- `B = Π H_i ^ n_i` over the eight patterns. -/
def healthyProduct (h : Histogram) : Nat := ∏ i ∈ Finset.range 8, healthyEntry i ^ frequency h i

/-- `a / (a + 9 b)` rounded to four places with ties upward, in ten-thousandths. -/
def roundedNat (a b : Nat) : Nat := (20000 * a + (a + 9 * b)) / (2 * (a + 9 * b))

/-- The number of lines that the histogram counts. -/
def lines (h : Histogram) : Nat := ∑ i ∈ Finset.range 8, frequency h i

theorem entries (i : Nat) (hi : i < 8) :
    leaking[i]!.toInt64.toInt = (leakEntry i : ℤ) ∧
      healthy[i]!.toInt64.toInt = (healthyEntry i : ℤ) ∧
      0 < healthyEntry i ∧ leakEntry i ≤ 36 ∧ healthyEntry i ≤ 60 := by
  interval_cases i <;> decide +kernel

theorem factor_eq {i : Nat} (hi : i < 8) : factor i = (leakEntry i : ℚ) / healthyEntry i := by
  obtain ⟨hl, hh, -⟩ := entries i hi
  simp only [factor, hl, hh, Int.cast_natCast]

theorem healthyProduct_pos (h : Histogram) : 0 < healthyProduct h :=
  Finset.prod_pos fun i hi => pow_pos (entries i (Finset.mem_range.mp hi)).2.2.1 _

theorem odds_eq (h : Histogram) :
    odds h 8 = (leakProduct h : ℚ) / (9 * healthyProduct h) := by
  have hf : ∏ i ∈ Finset.range 8, factor i ^ frequency h i =
      ∏ i ∈ Finset.range 8, ((leakEntry i : ℚ) / healthyEntry i) ^ frequency h i :=
    Finset.prod_congr rfl fun i hi => by rw [factor_eq (Finset.mem_range.mp hi)]
  rw [odds_eq_product, hf]
  simp only [leakProduct, healthyProduct, Nat.cast_prod, Nat.cast_pow, div_pow,
    Finset.prod_div_distrib]
  ring

theorem exactPosterior_eq (h : Histogram) :
    exactPosterior h = (leakProduct h : ℚ) / (leakProduct h + 9 * healthyProduct h) := by
  have hb : (0 : ℚ) < healthyProduct h := by exact_mod_cast healthyProduct_pos h
  have ha : (0 : ℚ) ≤ leakProduct h := by positivity
  simp only [exactPosterior, odds_eq]
  field_simp
  ring

theorem roundedNat_eq (h : Histogram) :
    roundedNat (leakProduct h) (healthyProduct h) = round4 (exactPosterior h) := by
  have hb := healthyProduct_pos h
  have hd : (0 : ℚ) < (leakProduct h : ℚ) + 9 * healthyProduct h := by positivity
  have key : (10000 : ℚ) * ((leakProduct h : ℚ) / (leakProduct h + 9 * healthyProduct h)) +
      1 / 2 = ((20000 * leakProduct h + (leakProduct h + 9 * healthyProduct h) : ℕ) : ℚ) /
        ((2 * (leakProduct h + 9 * healthyProduct h) : ℕ) : ℚ) := by
    push_cast
    field_simp
    ring
  change _ = (⌊10000 * exactPosterior h + 1 / 2⌋ : ℤ).toNat
  rw [exactPosterior_eq, key, Rat.floor_natCast_div_natCast]
  exact (Int.toNat_natCast _).symm

theorem roundedNat_le (a b : Nat) : roundedNat a b ≤ 10000 := by
  unfold roundedNat
  rcases Nat.eq_zero_or_pos (a + 9 * b) with h0 | hpos
  · rw [h0]
    simp
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith))

theorem frequency_observe (h : Histogram) (r : Pattern) {i : Nat} (hi : i < 8) :
    frequency (observe h r) i = frequency h i + if i = r.val then 1 else 0 := by
  rw [show frequency (observe h r) i = (observe h r)[i] from frequency_eq _ ⟨i, hi⟩,
    show frequency h i = h[i] from frequency_eq _ ⟨i, hi⟩]
  unfold observe
  by_cases hr : i = r.val
  · subst hr
    simp
  · simp [hr, Ne.symm hr]

theorem prod_observe (e : Nat → Nat) (h : Histogram) (r : Pattern) :
    ∏ i ∈ Finset.range 8, e i ^ frequency (observe h r) i =
      (∏ i ∈ Finset.range 8, e i ^ frequency h i) * e r.val := by
  rw [Finset.prod_congr rfl fun i hi => by rw [frequency_observe h r (Finset.mem_range.mp hi)],
    Finset.prod_congr rfl fun i _ => pow_add (e i) _ _, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r.val]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hr
    exact absurd (Finset.mem_range.mpr r.isLt) hr

theorem leakProduct_observe (h : Histogram) (r : Pattern) :
    leakProduct (observe h r) = leakProduct h * leakEntry r.val :=
  prod_observe leakEntry h r

theorem healthyProduct_observe (h : Histogram) (r : Pattern) :
    healthyProduct (observe h r) = healthyProduct h * healthyEntry r.val :=
  prod_observe healthyEntry h r

theorem lines_observe (h : Histogram) (r : Pattern) : lines (observe h r) = lines h + 1 := by
  unfold lines
  rw [Finset.sum_congr rfl fun i hi => frequency_observe h r (Finset.mem_range.mp hi),
    Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 8) r.val (fun _ => 1)]
  simp [r.isLt]

theorem leakProduct_le (h : Histogram) : leakProduct h ≤ 36 ^ lines h := by
  unfold leakProduct lines
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i hi =>
    Nat.pow_le_pow_left (entries i (Finset.mem_range.mp hi)).2.2.2.1 _

theorem healthyProduct_le (h : Histogram) : healthyProduct h ≤ 60 ^ lines h := by
  unfold healthyProduct lines
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i hi =>
    Nat.pow_le_pow_left (entries i (Finset.mem_range.mp hi)).2.2.2.2 _

/-- Every operand of `limbDigits` after `lines h` lines lies below `2 ^ (6 · lines h + 15)`:
`20001 A + 18 B ≤ 20019 · 60 ^ n < 2 ^ 15 · 64 ^ n`. -/
theorem operands_lt (h : Histogram) :
    20001 * leakProduct h + 18 * healthyProduct h < 2 ^ (6 * lines h + 15) := by
  have ha := leakProduct_le h
  have hb := healthyProduct_le h
  have h36 : 36 ^ lines h ≤ 60 ^ lines h := Nat.pow_le_pow_left (by norm_num) _
  have h60 : 60 ^ lines h ≤ 64 ^ lines h := Nat.pow_le_pow_left (by norm_num) _
  have h64 : (2 : Nat) ^ (6 * lines h + 15) = 32768 * 64 ^ lines h := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [h64]
  have hp : 0 < 64 ^ lines h := by positivity
  nlinarith

/-! ## Limbs -/

theorem limbsOf_small {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 32) :
    limbsOf n = #[UInt64.ofNat n] := by
  simp [limbsOf, Nat.digits_of_lt base n h0 (by rw [base]; exact h)]

theorem size_lt {M n : Nat} (hM : (limbsOf M).size < 2 ^ 32) (h : n ≤ M) :
    (limbsOf n).size < 2 ^ 32 := by
  rw [size_limbsOf] at hM ⊢
  exact lt_of_le_of_lt (Nat.le_length_digits_le base n M h) hM

/-- `roundedNat` on limbs, with the bignum library's functions. -/
def limbDigits (a b : Array UInt64) : Array UInt64 :=
  let d := natAdd a (natMul #[9] b)
  (natDivMod (natAdd (natMul #[20000] a) d) (natMul #[2] d)).1

theorem limbDigits_eq (A B : Nat) (hs : (limbsOf (20001 * A + 18 * B)).size < 2 ^ 32) :
    limbDigits (limbsOf A) (limbsOf B) = limbsOf (roundedNat A B) := by
  have dg (n : Nat) : Digits (limbsOf n) := (canonical_limbsOf n).1
  have sz (n : Nat) (hn : n ≤ 20001 * A + 18 * B) : (limbsOf n).size < 2 ^ 32 := size_lt hs hn
  have k (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 32) : (limbsOf n).size < 2 ^ 32 := by
    rw [limbsOf_small h0 h]
    simp
  have e9 : #[(9 : UInt64)] = limbsOf 9 := (limbsOf_small (by decide) (by decide)).symm
  have e2 : #[(2 : UInt64)] = limbsOf 2 := (limbsOf_small (by decide) (by decide)).symm
  have e20000 : #[(20000 : UInt64)] = limbsOf 20000 :=
    (limbsOf_small (by decide) (by decide)).symm
  have m9 : natMul #[9] (limbsOf B) = limbsOf (9 * B) := by
    rw [e9, natMul_eq (dg 9) (dg B) (k 9 (by decide) (by decide)) (sz B (by omega)),
      value_limbsOf, value_limbsOf]
  have aD : natAdd (limbsOf A) (limbsOf (9 * B)) = limbsOf (A + 9 * B) := by
    rw [natAdd_eq (dg A) (dg _) (sz A (by omega)) (sz _ (by omega)), value_limbsOf,
      value_limbsOf]
  have m20000 : natMul #[20000] (limbsOf A) = limbsOf (20000 * A) := by
    rw [e20000, natMul_eq (dg 20000) (dg A) (k 20000 (by decide) (by decide)) (sz A (by omega)),
      value_limbsOf, value_limbsOf]
  have aN : natAdd (limbsOf (20000 * A)) (limbsOf (A + 9 * B)) =
      limbsOf (20000 * A + (A + 9 * B)) := by
    rw [natAdd_eq (dg _) (dg _) (sz _ (by omega)) (sz _ (by omega)), value_limbsOf,
      value_limbsOf]
  have m2 : natMul #[2] (limbsOf (A + 9 * B)) = limbsOf (2 * (A + 9 * B)) := by
    rw [e2, natMul_eq (dg 2) (dg _) (k 2 (by decide) (by decide)) (sz _ (by omega)),
      value_limbsOf, value_limbsOf]
  have dm : (natDivMod (limbsOf (20000 * A + (A + 9 * B))) (limbsOf (2 * (A + 9 * B)))).1 =
      limbsOf (roundedNat A B) := by
    rw [natDivMod_eq (canonical_limbsOf _) (canonical_limbsOf _) (sz _ (by omega))
      (sz _ (by omega)), value_limbsOf, value_limbsOf]
    rfl
  simp only [limbDigits, m9, aD, m20000, aN, m2, dm]

/-- The word of an array of at most one limb: its limb, or 0 for the empty array. -/
def smallValue (u : Array UInt64) : UInt64 :=
  if u.size.toUInt64 == 0 then 0 else u[(0 : UInt64).toNat]!

theorem smallValue_limbsOf {n : Nat} (h : n < 2 ^ 32) :
    smallValue (limbsOf n) = UInt64.ofNat n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [smallValue, limbsOf_zero]
  · rw [limbsOf_small (by omega) h]
    simp [smallValue]

/-- Every operand of `limbDigits` after `n` lines has at most `(6 n + 46) / 32` limbs, the
number of 32-bit limbs of `6 n + 15` bits rounded up. -/
theorem limbs_le (h : Histogram) :
    (limbsOf (20001 * leakProduct h + 18 * healthyProduct h)).size ≤ (6 * lines h + 46) / 32 := by
  rw [size_limbsOf, Nat.digits_length_le_iff one_lt_base]
  refine lt_of_lt_of_le (operands_lt h) ?_
  rw [base, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A line's update of `A` or `B` on limbs: the product with the observed pattern's entry `e`. -/
theorem natMul_entry {A e : Nat} (h0 : e ≠ 0) (he : e < 2 ^ 32)
    (hs : (limbsOf (A * e)).size < 2 ^ 32) :
    natMul (limbsOf A) #[UInt64.ofNat e] = limbsOf (A * e) := by
  have hA : (limbsOf A).size < 2 ^ 32 := by
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · simp [limbsOf_zero]
    · exact size_lt hs (Nat.le_mul_of_pos_right A (by omega))
  rw [← limbsOf_small h0 he, natMul_eq (canonical_limbsOf A).1 (canonical_limbsOf e).1 hA
    (by rw [limbsOf_small h0 he]; simp), value_limbsOf, value_limbsOf]

/-- The digits that `limbDigits` gives from the limbs of `A` and `B` of a histogram of fewer than
`2 ^ 31` lines are the patch's `digits`, the rounding of the exact posterior. -/
theorem limbDigits_histogram (h : Histogram) (hn : lines h < 2 ^ 31) :
    (smallValue (limbDigits (limbsOf (leakProduct h)) (limbsOf (healthyProduct h)))).toNat =
      digits h := by
  have hs : (limbsOf (20001 * leakProduct h + 18 * healthyProduct h)).size < 2 ^ 32 :=
    lt_of_le_of_lt (limbs_le h) (by omega)
  have hr := roundedNat_le (leakProduct h) (healthyProduct h)
  rw [limbDigits_eq _ _ hs, smallValue_limbsOf (by omega), digits_correct, ← roundedNat_eq,
    UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt hr (by decide))]

#print axioms roundedNat_eq
#print axioms leakProduct_observe
#print axioms healthyProduct_observe
#print axioms operands_lt
#print axioms limbDigits_eq
#print axioms limbs_le
#print axioms natMul_entry
#print axioms limbDigits_histogram

end Demos.Pump
