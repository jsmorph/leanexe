module

public import Demos.Pump.Step
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The pump's step functions compute the patch's `digits` of the histogram of the lines read.
`natPow_eq` states that `natPow` gives the canonical limbs of `b ^ e`, and `smooth_eq` that
`smooth` gives those of `2 ^ x · 3 ^ y · 5 ^ z`, when they have fewer than `2 ^ 32` limbs.
`leakProduct_smooth` and `healthyProduct_smooth` factor `A` and `B` over 2, 3, and 5 with the
exponents `a2` to `b5`, sums of the counts.  `countWord h j` packs the counts of patterns `j` to
`j + 3` in 16-bit fields, and `countDigits_eq` states that on the two words of a histogram `h` of
fewer than 65,536 lines `countDigits` is `digits h`.

At a line's LF, with the reader's state after the line's bytes, `lineDone_line` states that a line
of the pattern `p` below the bound gives the counts of `observe h p` and the output line of
`digits (observe h p)`, and `lineDone_invalid` and `lineDone_bound` give the error lines of kind 1
and 2 with the line's number.  `outByte_result` states that the bytes of a result's output line
are `decimalWords` of the digits and LF.
-/

namespace Demos.Pump

open Library.Numerics.Bignum
open Library.Numerics.MultiPrecision (value Digits base)

/-! ## Powers on limbs -/

theorem toNat_ofNat64 {n : Nat} (h : n < 18446744073709551616) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem toNat_sub_ofNat63 {k : Nat} (hk : k < 64) : (63 - UInt64.ofNat k).toNat = 63 - k := by
  have h1 : (UInt64.ofNat k).toNat = k := toNat_ofNat64 (by omega)
  have h2 : UInt64.ofNat k ≤ 63 := by
    rw [UInt64.le_iff_toNat_le, h1]
    show k ≤ 63
    omega
  rw [UInt64.toNat_sub_of_le _ _ h2, h1]
  rfl

theorem shiftRight_63 (e : UInt64) {k : Nat} (hk : k < 64) :
    (e >>> (63 - UInt64.ofNat k)).toNat = e.toNat / 2 ^ (63 - k) := by
  rw [UInt64.toNat_shiftRight, toNat_sub_ofNat63 hk, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]

theorem size_limbsOf_le {M n : Nat} (h : n ≤ M) : (limbsOf n).size ≤ (limbsOf M).size := by
  rw [size_limbsOf, size_limbsOf]
  exact Nat.le_length_digits_le base n M h

theorem natMul_limbs {x y M : Nat} (hx : x ≤ M) (hy : y ≤ M) (hM : (limbsOf M).size < 2 ^ 32) : natMul (limbsOf x) (limbsOf y) = limbsOf (x * y) := by
  rw [natMul_eq (canonical_limbsOf x).1 (canonical_limbsOf y).1
    (lt_of_le_of_lt (size_limbsOf_le hx) hM) (lt_of_le_of_lt (size_limbsOf_le hy) hM),
    value_limbsOf, value_limbsOf]

/-- `natPow` on the limbs of `b`, from 2 below `2 ^ 32`, gives the limbs of `b ^ e` when those
have fewer than `2 ^ 32` limbs. -/
theorem natPow_eq {b : Nat} (hb2 : 2 ≤ b) (hb : b < 2 ^ 32) (e : UInt64)
    (hs : (limbsOf (b ^ e.toNat)).size < 2 ^ 32) :
    natPow (limbsOf b) e = limbsOf (b ^ e.toNat) := by
  have hpos : 0 < b := by omega
  have hmono : ∀ {x y : Nat}, x ≤ y → b ^ x ≤ b ^ y := fun h => Nat.pow_le_pow_right hpos h
  have key := LeanExe.Dialect.loop_induction (n := 64) (init := #[(1 : UInt64)])
    (f := fun k acc =>
      let i := 63 - k
      let bit := (e >>> i) &&& 1 == 1
      if e >>> i >>> 1 == 0 then (if bit then limbsOf b else acc)
      else
        let sq := natMul acc acc
        if bit then natMul sq (limbsOf b) else sq)
    (fun k acc => k ≤ 64 → acc = limbsOf (b ^ (e.toNat / 2 ^ (64 - k))))
    (fun _ => by
      rw [show e.toNat / 2 ^ (64 - 0) = 0 from Nat.div_eq_of_lt e.toNat_lt_size, pow_zero,
        limbsOf_small (by decide) (by decide)]
      rfl)
    (fun k acc hk ih _ => by
      have hk' : k < 64 := by simpa using hk
      have hacc := ih (by omega)
      have he := e.toNat_lt_size
      have hsplit : e.toNat / 2 ^ (63 - k) = 2 * (e.toNat / 2 ^ (64 - k)) +
          e.toNat / 2 ^ (63 - k) % 2 := by
        have : 2 ^ (64 - k) = 2 ^ (63 - k) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [this, ← Nat.div_div_eq_div_mul]
        omega
      have hle : e.toNat / 2 ^ (63 - k) ≤ e.toNat := Nat.div_le_self _ _
      have hbit : ((e >>> (63 - UInt64.ofNat k)) &&& 1 == 1) =
          decide (e.toNat / 2 ^ (63 - k) % 2 = 1) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
          UInt64.toNat_and, shiftRight_63 e hk', show (1 : UInt64).toNat = 1 from rfl,
          Nat.and_one_is_mod]
      have htop : (e >>> (63 - UInt64.ofNat k) >>> 1 == 0) =
          decide (e.toNat / 2 ^ (64 - k) = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
          UInt64.toNat_shiftRight, shiftRight_63 e hk', show (1 : UInt64).toNat % 64 = 1 from rfl,
          Nat.shiftRight_eq_div_pow, show (0 : UInt64).toNat = 0 from rfl, Nat.div_div_eq_div_mul,
          ← pow_succ, show 63 - k + 1 = 64 - k by omega]
      show (if e >>> (63 - UInt64.ofNat k) >>> 1 == 0 then
          (if (e >>> (63 - UInt64.ofNat k)) &&& 1 == 1 then limbsOf b else acc)
        else if (e >>> (63 - UInt64.ofNat k)) &&& 1 == 1 then natMul (natMul acc acc) (limbsOf b)
          else natMul acc acc) = limbsOf (b ^ (e.toNat / 2 ^ (64 - (k + 1))))
      rw [htop, hbit, show 64 - (k + 1) = 63 - k by omega, hacc]
      have hbig : b ^ (e.toNat / 2 ^ (63 - k)) ≤ b ^ e.toNat := hmono hle
      by_cases h0 : e.toNat / 2 ^ (64 - k) = 0
      · rw [h0] at hsplit
        simp only [h0, decide_true, ↓reduceIte]
        by_cases h1 : e.toNat / 2 ^ (63 - k) % 2 = 1
        · simp only [h1, decide_true, ↓reduceIte]
          rw [show e.toNat / 2 ^ (63 - k) = 1 by omega, pow_one]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, pow_zero]
          rw [show e.toNat / 2 ^ (63 - k) = 0 by omega, pow_zero]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hhalf : b ^ (e.toNat / 2 ^ (64 - k)) ≤ b ^ e.toNat := hmono (by
          have := Nat.div_le_self e.toNat (2 ^ (64 - k)); omega)
        rw [natMul_limbs hhalf hhalf hs, ← pow_add]
        by_cases h1 : e.toNat / 2 ^ (63 - k) % 2 = 1
        · simp only [h1, decide_true, ↓reduceIte]
          have hb1 : b ≤ b ^ e.toNat := by
            calc b = b ^ 1 := (pow_one b).symm
              _ ≤ b ^ e.toNat := hmono (by omega)
          rw [natMul_limbs (hmono (by omega)) hb1 hs, ← pow_succ]
          congr 2
          omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 2
          omega)
  have := key (by decide)
  rw [show (64 : UInt64).toNat = 64 from rfl, Nat.sub_self, pow_zero, Nat.div_one] at this
  exact this

/-- `smooth x y z` gives the limbs of `2 ^ x · 3 ^ y · 5 ^ z` when those have fewer than `2 ^ 32`
limbs. -/
theorem smooth_eq (x y z : UInt64)
    (hs : (limbsOf (2 ^ x.toNat * 3 ^ y.toNat * 5 ^ z.toNat)).size < 2 ^ 32) :
    smooth x y z = limbsOf (2 ^ x.toNat * 3 ^ y.toNat * 5 ^ z.toNat) := by
  have p2 : 1 ≤ 2 ^ x.toNat := Nat.one_le_two_pow
  have p3 : 1 ≤ 3 ^ y.toNat := Nat.one_le_pow _ _ (by decide)
  have p5 : 1 ≤ 5 ^ z.toNat := Nat.one_le_pow _ _ (by decide)
  have h23 : 2 ^ x.toNat * 3 ^ y.toNat ≤ 2 ^ x.toNat * 3 ^ y.toNat * 5 ^ z.toNat :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 ^ x.toNat ≤ 2 ^ x.toNat * 3 ^ y.toNat := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 3 ^ y.toNat ≤ 2 ^ x.toNat * 3 ^ y.toNat := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 5 ^ z.toNat ≤ 2 ^ x.toNat * 3 ^ y.toNat * 5 ^ z.toNat :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold smooth
  rw [show #[(2 : UInt64)] = limbsOf 2 from (limbsOf_small (by decide) (by decide)).symm,
    show #[(3 : UInt64)] = limbsOf 3 from (limbsOf_small (by decide) (by decide)).symm,
    show #[(5 : UInt64)] = limbsOf 5 from (limbsOf_small (by decide) (by decide)).symm,
    natPow_eq (by decide) (by decide) x (size_lt hs (h2.trans h23)),
    natPow_eq (by decide) (by decide) y (size_lt hs (h3.trans h23)),
    natPow_eq (by decide) (by decide) z (size_lt hs h5),
    natMul_limbs (h2.trans h23) (h3.trans h23) hs, natMul_limbs h23 h5 hs]

theorem smooth_eq' {x y z : UInt64} {X Y Z : Nat} (hx : x.toNat = X) (hy : y.toNat = Y)
    (hz : z.toNat = Z) (hs : (limbsOf (2 ^ X * 3 ^ Y * 5 ^ Z)).size < 2 ^ 32) :
    smooth x y z = limbsOf (2 ^ X * 3 ^ Y * 5 ^ Z) := by
  subst hx hy hz
  exact smooth_eq x y z hs

/-! ## The table's entries over 2, 3, and 5 -/

/-- The exponents of 2, 3, and 5 in `A` of the histogram `h`. -/
def a2 (h : Histogram) : Nat :=
  2 * frequency h 2 + 2 * frequency h 3 + 2 * frequency h 4 + 3 * frequency h 5 +
    3 * frequency h 6 + 2 * frequency h 7
def a3 (h : Histogram) : Nat := frequency h 0 + 2 * frequency h 7
def a5 (h : Histogram) : Nat := frequency h 0 + frequency h 1 + frequency h 4

/-- The exponents of 2, 3, and 5 in `B` of the histogram `h`. -/
def b2 (h : Histogram) : Nat :=
  2 * frequency h 0 + 3 * frequency h 2 + frequency h 3 + frequency h 4 + 2 * frequency h 5 +
    2 * frequency h 6
def b3 (h : Histogram) : Nat := frequency h 0 + 2 * frequency h 1 + frequency h 7
def b5 (h : Histogram) : Nat := frequency h 0 + frequency h 4

theorem leakProduct_smooth (h : Histogram) :
    leakProduct h = 2 ^ a2 h * 3 ^ a3 h * 5 ^ a5 h := by
  unfold leakProduct a2 a3 a5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [show leakEntry 0 = 3 * 5 from rfl, show leakEntry 1 = 5 from rfl,
    show leakEntry 2 = 2 ^ 2 from rfl, show leakEntry 3 = 2 ^ 2 from rfl,
    show leakEntry 4 = 2 ^ 2 * 5 from rfl, show leakEntry 5 = 2 ^ 3 from rfl,
    show leakEntry 6 = 2 ^ 3 from rfl, show leakEntry 7 = 2 ^ 2 * 3 ^ 2 from rfl]
  simp only [mul_pow, ← pow_mul]
  ring

theorem healthyProduct_smooth (h : Histogram) :
    healthyProduct h = 2 ^ b2 h * 3 ^ b3 h * 5 ^ b5 h := by
  unfold healthyProduct b2 b3 b5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [show healthyEntry 0 = 2 ^ 2 * 3 * 5 from rfl, show healthyEntry 1 = 3 ^ 2 from rfl,
    show healthyEntry 2 = 2 ^ 3 from rfl, show healthyEntry 3 = 2 from rfl,
    show healthyEntry 4 = 2 * 5 from rfl, show healthyEntry 5 = 2 ^ 2 from rfl,
    show healthyEntry 6 = 2 ^ 2 from rfl, show healthyEntry 7 = 3 from rfl]
  simp only [mul_pow, ← pow_mul]
  ring

/-! ## Counts in words -/

/-- The word of the counts of patterns `j` to `j + 3` of `h`, 16 bits each. -/
def countWord (h : Histogram) (j : Nat) : UInt64 :=
  UInt64.ofNat (frequency h j + 65536 * frequency h (j + 1) +
    4294967296 * frequency h (j + 2) + 281474976710656 * frequency h (j + 3))

theorem frequency_le_lines (h : Histogram) {i : Nat} (hi : i < 8) : frequency h i ≤ lines h :=
  Finset.single_le_sum (f := frequency h) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem lines_eq (h : Histogram) : lines h = frequency h 0 + frequency h 1 + frequency h 2 +
    frequency h 3 + frequency h 4 + frequency h 5 + frequency h 6 + frequency h 7 := by
  unfold lines
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem toNat_countWord (h : Histogram) {j : Nat} (hj : j + 3 < 8) (hn : lines h < 65536) :
    (countWord h j).toNat = frequency h j + 65536 * frequency h (j + 1) +
      4294967296 * frequency h (j + 2) + 281474976710656 * frequency h (j + 3) := by
  have := frequency_le_lines h (i := j) (by omega)
  have := frequency_le_lines h (i := j + 1) (by omega)
  have := frequency_le_lines h (i := j + 2) (by omega)
  have := frequency_le_lines h (i := j + 3) (by omega)
  unfold countWord
  rw [toNat_ofNat64 (by omega)]

theorem toNat_field16 (w : UInt64) {i : Nat} (hi : i < 4) :
    (field16 w (UInt64.ofNat i)).toNat = w.toNat / 2 ^ (16 * i) % 65536 := by
  unfold field16
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_mul,
    toNat_ofNat64 (by omega), show (16 : UInt64).toNat = 16 from rfl,
    show (65535 : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := 16 * i) (by omega),
    Nat.mod_eq_of_lt (a := 16 * i) (by omega)]

theorem field16_countWord (h : Histogram) {j i : Nat} (hj : j + 3 < 8) (hi : i < 4)
    (hn : lines h < 65536) :
    (field16 (countWord h j) (UInt64.ofNat i)).toNat = frequency h (j + i) := by
  have := frequency_le_lines h (i := j) (by omega)
  have := frequency_le_lines h (i := j + 1) (by omega)
  have := frequency_le_lines h (i := j + 2) (by omega)
  have := frequency_le_lines h (i := j + 3) (by omega)
  rw [toNat_field16 _ hi, toNat_countWord h hj hn]
  interval_cases i <;> (try simp only [Nat.add_zero]) <;> omega

theorem field16_eq (h : Histogram) {j i : Nat} (hj : j + 3 < 8) (hi : i < 4)
    (hn : lines h < 65536) :
    field16 (countWord h j) (UInt64.ofNat i) = UInt64.ofNat (frequency h (j + i)) := by
  apply UInt64.toNat_inj.mp
  rw [field16_countWord h hj hi hn, toNat_ofNat64]
  have := frequency_le_lines h (i := j + i) (by omega)
  omega

/-- The eight counts of `h` as the words of `countWord h 0` and `countWord h 4`. -/
theorem fields (h : Histogram) (hn : lines h < 65536) :
    field16 (countWord h 0) 0 = UInt64.ofNat (frequency h 0) ∧
    field16 (countWord h 0) 1 = UInt64.ofNat (frequency h 1) ∧
    field16 (countWord h 0) 2 = UInt64.ofNat (frequency h 2) ∧
    field16 (countWord h 0) 3 = UInt64.ofNat (frequency h 3) ∧
    field16 (countWord h 4) 0 = UInt64.ofNat (frequency h 4) ∧
    field16 (countWord h 4) 1 = UInt64.ofNat (frequency h 5) ∧
    field16 (countWord h 4) 2 = UInt64.ofNat (frequency h 6) ∧
    field16 (countWord h 4) 3 = UInt64.ofNat (frequency h 7) :=
  ⟨field16_eq h (j := 0) (i := 0) (by decide) (by decide) hn,
    field16_eq h (j := 0) (i := 1) (by decide) (by decide) hn,
    field16_eq h (j := 0) (i := 2) (by decide) (by decide) hn,
    field16_eq h (j := 0) (i := 3) (by decide) (by decide) hn,
    field16_eq h (j := 4) (i := 0) (by decide) (by decide) hn,
    field16_eq h (j := 4) (i := 1) (by decide) (by decide) hn,
    field16_eq h (j := 4) (i := 2) (by decide) (by decide) hn,
    field16_eq h (j := 4) (i := 3) (by decide) (by decide) hn⟩

theorem total_countWord (h : Histogram) (hn : lines h < 65536) :
    total (countWord h 0) (countWord h 4) = UInt64.ofNat (lines h) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := fields h hn
  unfold total
  rw [f0, f1, f2, f3, f4, f5, f6, f7, lines_eq]
  simp only [UInt64.ofNat_add]

theorem toNat_total (h : Histogram) (hn : lines h < 65536) :
    (total (countWord h 0) (countWord h 4)).toNat = lines h := by
  rw [total_countWord h hn, toNat_ofNat64 (by omega)]

/-- On the counts of a histogram of fewer than 65,536 lines, `countDigits` gives the patch's
`digits`. -/
theorem countDigits_eq (h : Histogram) (hn : lines h < 65536) :
    (countDigits (countWord h 0) (countWord h 4)).toNat = digits h := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := fields h hn
  have hl := lines_eq h
  have c2 : (2 : UInt64) = UInt64.ofNat 2 := rfl
  have c3 : (3 : UInt64) = UInt64.ofNat 3 := rfl
  have ea2 : (2 * field16 (countWord h 0) 2 + 2 * field16 (countWord h 0) 3 +
      2 * field16 (countWord h 4) 0 + 3 * field16 (countWord h 4) 1 +
      3 * field16 (countWord h 4) 2 + 2 * field16 (countWord h 4) 3).toNat = a2 h := by
    rw [f2, f3, f4, f5, f6, f7, c2, c3]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have ea3 : (field16 (countWord h 0) 0 + 2 * field16 (countWord h 4) 3).toNat = a3 h := by
    rw [f0, f7, c2]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have ea5 : (field16 (countWord h 0) 0 + field16 (countWord h 0) 1 +
      field16 (countWord h 4) 0).toNat = a5 h := by
    rw [f0, f1, f4]
    simp only [← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have eb2 : (2 * field16 (countWord h 0) 0 + 3 * field16 (countWord h 0) 2 +
      field16 (countWord h 0) 3 + field16 (countWord h 4) 0 + 2 * field16 (countWord h 4) 1 +
      2 * field16 (countWord h 4) 2).toNat = b2 h := by
    rw [f0, f2, f3, f4, f5, f6, c2, c3]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have eb3 : (field16 (countWord h 0) 0 + 2 * field16 (countWord h 0) 1 +
      field16 (countWord h 4) 3).toNat = b3 h := by
    rw [f0, f1, f7, c2]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have eb5 : (field16 (countWord h 0) 0 + field16 (countWord h 4) 0).toNat = b5 h := by
    rw [f0, f4]
    simp only [← UInt64.ofNat_add]
    rw [toNat_ofNat64 (by omega)]
    rfl
  have hs : (limbsOf (20001 * leakProduct h + 18 * healthyProduct h)).size < 2 ^ 32 :=
    lt_of_le_of_lt (limbs_le h) (by omega)
  have hA : (limbsOf (2 ^ a2 h * 3 ^ a3 h * 5 ^ a5 h)).size < 2 ^ 32 := by
    rw [← leakProduct_smooth]; exact size_lt hs (by omega)
  have hB : (limbsOf (2 ^ b2 h * 3 ^ b3 h * 5 ^ b5 h)).size < 2 ^ 32 := by
    rw [← healthyProduct_smooth]; exact size_lt hs (by omega)
  unfold countDigits
  simp only
  rw [smooth_eq' ea2 ea3 ea5 hA, smooth_eq' eb2 eb3 eb5 hB, ← leakProduct_smooth,
    ← healthyProduct_smooth]
  exact limbDigits_histogram h (by omega)

/-! ## A line's end -/

theorem lineEndW_some {st : UInt64} {p : Pattern} (h : lineEnd st = some p) :
    lineEndW st = 8 + UInt64.ofNat p.val := by
  unfold lineEnd at h
  unfold lineEndW
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    injection h with h
    subst h
    congr 1
    apply UInt64.toNat_inj.mp
    rw [toNat_ofNat64 (by omega), UInt64.toNat_mod]
    rfl
  · cases h

theorem lineEndW_none {st : UInt64} (h : lineEnd st = none) : lineEndW st = 0 := by
  unfold lineEnd at h
  unfold lineEndW
  split at h
  · cases h
  · rename_i hc
    rw [ite_eq_right hc]

theorem observeW_countWord (h : Histogram) (p : Pattern) (hn : lines h + 1 < 65536) :
    observeW (countWord h 0) (countWord h 4) (UInt64.ofNat p.val) =
      (countWord (observe h p) 0, countWord (observe h p) 4) := by
  have hl := lines_observe h p
  have t0 := toNat_countWord h (j := 0) (by decide) (by omega)
  have t4 := toNat_countWord h (j := 4) (by decide) (by omega)
  have u0 := toNat_countWord (observe h p) (j := 0) (by decide) (by omega)
  have u4 := toNat_countWord (observe h p) (j := 4) (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.zero_add] at t0 t4 u0 u4
  rw [frequency_observe h p (i := 0) (by decide), frequency_observe h p (i := 1) (by decide),
    frequency_observe h p (i := 2) (by decide), frequency_observe h p (i := 3) (by decide)] at u0
  rw [frequency_observe h p (i := 4) (by decide), frequency_observe h p (i := 5) (by decide),
    frequency_observe h p (i := 6) (by decide), frequency_observe h p (i := 7) (by decide)] at u4
  have b0 := frequency_le_lines h (i := 0) (by decide)
  have b1 := frequency_le_lines h (i := 1) (by decide)
  have b2 := frequency_le_lines h (i := 2) (by decide)
  have b3 := frequency_le_lines h (i := 3) (by decide)
  have b4 := frequency_le_lines h (i := 4) (by decide)
  have b5 := frequency_le_lines h (i := 5) (by decide)
  have b6 := frequency_le_lines h (i := 6) (by decide)
  have b7 := frequency_le_lines h (i := 7) (by decide)
  rw [lines_eq] at hn
  obtain ⟨k, hk⟩ := p
  unfold observeW
  interval_cases k <;>
    simp only [Nat.reduceEqDiff, Nat.add_zero, UInt64.reduceOfNat,
      UInt64.reduceLT, ↓reduceIte, UInt64.reduceMul, UInt64.reduceSub, UInt64.reduceShiftLeft]
      at u0 u4 ⊢ <;>
    refine Prod.ext (UInt64.toNat_inj.mp ?_) (UInt64.toNat_inj.mp ?_) <;>
    simp only [UInt64.toNat_add, UInt64.reduceToNat, u0, u4, t0, t4] <;>
    omega

theorem total_lt {h : Histogram} {bound : UInt64} (hn : lines h < 65536) :
    total (countWord h 0) (countWord h 4) < bound ↔ lines h < bound.toNat := by
  rw [UInt64.lt_iff_toNat_lt, toNat_total h hn]

theorem total_succ (h : Histogram) (hn : lines h < 65535) :
    total (countWord h 0) (countWord h 4) + 1 = UInt64.ofNat (lines h + 1) := by
  rw [total_countWord h (by omega), UInt64.ofNat_add]
  rfl

/-- At the LF of a line of the grammar, with fewer lines than the bound, `lineDone` counts the
line's pattern, does not stop, and gives the output line of `digits` of the new histogram. -/
theorem lineDone_line (h : Histogram) {bs : List UInt64} {p : Pattern} {bound : UInt64}
    (hb : bound.toNat ≤ 65535) (hn : lines h < bound.toNat) (hp : linePattern bs = some p) :
    lineDone bound (countWord h 0) (countWord h 4) (bs.foldl readByte 0) =
      (countWord (observe h p) 0, countWord (observe h p) 4, (0 : UInt64),
        UInt64.ofNat (digits (observe h p)) <<< 8) := by
  have hw := lineEndW_some ((lineEnd_fold bs).trans hp)
  have h8 : (8 + UInt64.ofNat p.val == 0) = false := by fin_cases p <;> decide
  have hs : 8 + UInt64.ofNat p.val - 8 = UInt64.ofNat p.val := by fin_cases p <;> decide
  have hd : countDigits (countWord (observe h p) 0) (countWord (observe h p) 4) =
      UInt64.ofNat (digits (observe h p)) := by
    rw [← countDigits_eq (observe h p) (by rw [lines_observe]; omega), UInt64.ofNat_toNat]
  unfold lineDone
  simp only [hw, h8, Bool.false_eq_true, ↓reduceIte, (total_lt (by omega)).mpr hn, hs,
    observeW_countWord h p (by omega), hd]

/-- At the LF of a line outside the grammar, `lineDone` keeps the counts, stops, and gives the
error line of kind 1 with the line's number. -/
theorem lineDone_invalid (h : Histogram) {bs : List UInt64} {bound : UInt64}
    (hn : lines h < 65535) (hp : linePattern bs = none) :
    lineDone bound (countWord h 0) (countWord h 4) (bs.foldl readByte 0) =
      (countWord h 0, countWord h 4, (1 : UInt64),
        ((1 : UInt64) <<< 24) ||| (UInt64.ofNat (lines h + 1) <<< 8)) := by
  have hw := lineEndW_none ((lineEnd_fold bs).trans hp)
  unfold lineDone
  simp only [hw, beq_self_eq_true, ↓reduceIte, total_succ h hn]

/-- At the LF of a line of the grammar past the bound, `lineDone` keeps the counts, stops, and
gives the error line of kind 2 with the line's number. -/
theorem lineDone_bound (h : Histogram) {bs : List UInt64} {p : Pattern} {bound : UInt64}
    (hn : lines h < 65535) (hb : bound.toNat ≤ lines h) (hp : linePattern bs = some p) :
    lineDone bound (countWord h 0) (countWord h 4) (bs.foldl readByte 0) =
      (countWord h 0, countWord h 4, (1 : UInt64),
        ((2 : UInt64) <<< 24) ||| (UInt64.ofNat (lines h + 1) <<< 8)) := by
  have hw := lineEndW_some ((lineEnd_fold bs).trans hp)
  have h8 : (8 + UInt64.ofNat p.val == 0) = false := by fin_cases p <;> decide
  have hlt : ¬ total (countWord h 0) (countWord h 4) < bound := by
    rw [total_lt (by omega)]; omega
  unfold lineDone
  simp only [hw, h8, Bool.false_eq_true, ↓reduceIte, hlt, total_succ h hn]

/-! ## Output lines -/

theorem shifted_fields {d : Nat} (hd : d < 65536) :
    (UInt64.ofNat d <<< 8) >>> 24 &&& 3 = 0 ∧
      (UInt64.ofNat d <<< 8) >>> 8 &&& 65535 = UInt64.ofNat d := by
  have m3 : ∀ x : Nat, x &&& 3 = x % 4 := fun x => Nat.and_two_pow_sub_one_eq_mod x 2
  have m16 : ∀ x : Nat, x &&& 65535 = x % 65536 := fun x => Nat.and_two_pow_sub_one_eq_mod x 16
  constructor <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      toNat_ofNat64 (show d < 18446744073709551616 by omega), UInt64.reduceToNat, Nat.reduceMod,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow, m3, m16] <;>
    omega

/-- The output line of `d` ten-thousandths, for `d ≤ 10000`, has 7 bytes: those of
`decimalWords d` and LF. -/
theorem outByte_result {d : Nat} (hd : d ≤ 10000) :
    outLen (UInt64.ofNat d <<< 8) = 7 ∧
      (List.range 7).map (fun i => outByte (UInt64.ofNat d <<< 8) (UInt64.ofNat i)) =
        decimalWords (UInt64.ofNat d) ++ [10] := by
  obtain ⟨k, n⟩ := shifted_fields (d := d) (by omega)
  refine ⟨by simp only [outLen, k, beq_self_eq_true, ↓reduceIte], ?_⟩
  simp only [outByte, k, n, beq_self_eq_true, ↓reduceIte]
  rfl

#print axioms natPow_eq
#print axioms smooth_eq
#print axioms leakProduct_smooth
#print axioms healthyProduct_smooth
#print axioms countDigits_eq
#print axioms lineDone_line
#print axioms lineDone_invalid
#print axioms lineDone_bound
#print axioms outByte_result

end Demos.Pump
