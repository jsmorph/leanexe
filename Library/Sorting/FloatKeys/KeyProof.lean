module

public import Library.Sorting.FloatKeys.Program
public import Library.Sorting.FloatKeys.Spec

@[expose] public section

/-! The proof that `key` orders the encodings as `totalOrder` does.  On natural numbers the key is
`keyNat`: `n + 2^63` below `2^63` and `2^64 - 1 - n` from there on.  Every clause of `totalOrder`
reduces to arithmetic on the fields, which are quotients and remainders of the encoding by powers
of 2, except the comparison of values in clauses a) and b).  `value_lt_iff` reduces that
comparison to the comparison of `scaled`, the value in units of `2^-1074` with the infinities at
`±2^2098`, and `magOf_lt_iff` states that the magnitude in those units increases with the low 63
bits of an encoding that is not a NaN.  `totalOrder_iff` then follows by cases on the clauses, and
the theorems about `key` follow from it and from `keyNat`. -/

namespace Library.Sorting.FloatKeys

/-! ### The key on natural numbers -/

/-- The key of an encoding as a natural number. -/
def keyNat (n : Nat) : Nat := if n < 2 ^ 63 then n + 2 ^ 63 else 2 ^ 64 - 1 - n

theorem key_toNat (x : UInt64) : (key x).toNat = keyNat x.toNat := by
  have hx := UInt64.toNat_lt x
  unfold key keyNat
  by_cases h : x < 0x8000000000000000
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt64.reduceToNat] at h'
    rw [ite_eq_left h, ite_eq_left (by norm_num; omega), UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  · have h' : ¬ x.toNat < 9223372036854775808 := fun h'' =>
      h (UInt64.lt_iff_toNat_lt.mpr (by simpa using h''))
    rw [ite_eq_right h, ite_eq_right (by norm_num; omega),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]
    norm_num

theorem unkey_toNat (k : UInt64) :
    (unkey k).toNat = if k.toNat < 2 ^ 63 then 2 ^ 64 - 1 - k.toNat else k.toNat - 2 ^ 63 := by
  have hk := UInt64.toNat_lt k
  unfold unkey
  by_cases h : k < 0x8000000000000000
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt64.reduceToNat] at h'
    rw [ite_eq_left h, ite_eq_left (by norm_num; omega),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]
    norm_num
  · have h' : ¬ k.toNat < 9223372036854775808 := fun h'' =>
      h (UInt64.lt_iff_toNat_lt.mpr (by simpa using h''))
    rw [ite_eq_right h, ite_eq_right (by norm_num; omega),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]
    norm_num

/-- `unkey` inverts `key`. -/
theorem unkey_key (x : UInt64) : unkey (key x) = x := by
  apply UInt64.toNat_inj.mp
  have hx := UInt64.toNat_lt x
  rw [unkey_toNat, key_toNat]
  unfold keyNat
  norm_num
  split_ifs <;> omega

/-- `key` inverts `unkey`. -/
theorem key_unkey (k : UInt64) : key (unkey k) = k := by
  apply UInt64.toNat_inj.mp
  have hk := UInt64.toNat_lt k
  rw [key_toNat, unkey_toNat]
  unfold keyNat
  norm_num
  split_ifs <;> omega

theorem key_injective : Function.Injective key := fun x y h => by
  rw [← unkey_key x, ← unkey_key y, h]

/-- The key is a bijection of words. -/
theorem key_bijective : Function.Bijective key :=
  ⟨key_injective, fun k => ⟨unkey k, key_unkey k⟩⟩

/-! ### Magnitudes in units of `2^-1074` -/

/-- The magnitude of an encoding whose low 63 bits are `u`, in units of `2^-1074`: `T` when
`E = 0`, and `(2^52 + T) · 2^(E - 1)` otherwise, which gives an infinity `2^2098`. -/
def magOf (u : Nat) : Nat :=
  if u / 2 ^ 52 = 0 then u % 2 ^ 52 else (2 ^ 52 + u % 2 ^ 52) * 2 ^ (u / 2 ^ 52 - 1)

theorem magOf_succ (u : Nat) (hu : u < 0x7FF0000000000000) : magOf u < magOf (u + 1) := by
  unfold magOf
  simp only [Nat.reducePow]
  obtain ⟨E, T, hT, rfl⟩ : ∃ E T, T < 4503599627370496 ∧ u = E * 4503599627370496 + T :=
    ⟨u / 4503599627370496, u % 4503599627370496, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases hT1 : T + 1 < 4503599627370496
  · have e1 : (E * 4503599627370496 + T) / 4503599627370496 = E := by clear * - hT hT1; omega
    have e2 : (E * 4503599627370496 + T + 1) / 4503599627370496 = E := by clear * - hT hT1; omega
    have e3 : (E * 4503599627370496 + T) % 4503599627370496 = T := by clear * - hT hT1; omega
    have e4 : (E * 4503599627370496 + T + 1) % 4503599627370496 = T + 1 := by clear * - hT hT1; omega
    rw [e1, e2, e3, e4]
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hT2 : T = 4503599627370495 := by clear * - hT hT1; omega
    subst hT2
    have e1 : (E * 4503599627370496 + 4503599627370495) / 4503599627370496 = E := by clear * - hT hT1; omega
    have e2 : (E * 4503599627370496 + 4503599627370495 + 1) / 4503599627370496 = E + 1 := by clear * -; omega
    have e3 : (E * 4503599627370496 + 4503599627370495) % 4503599627370496 = 4503599627370495 := by clear * -; omega
    have e4 : (E * 4503599627370496 + 4503599627370495 + 1) % 4503599627370496 = 0 := by clear * -; omega
    rw [e1, e2, e3, e4, ite_eq_right (show E + 1 ≠ 0 by omega), Nat.add_sub_cancel, Nat.add_zero]
    split
    · rename_i hE
      subst hE
      norm_num
    · rename_i hE
      obtain ⟨F, rfl⟩ : ∃ F, E = F + 1 := ⟨E - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      have hP := Nat.two_pow_pos F
      generalize 2 ^ F = P at *
      omega

theorem magOf_lt_magOf {u v : Nat} (huv : u < v) (hv : v ≤ 0x7FF0000000000000) :
    magOf u < magOf v := by
  obtain ⟨d, rfl⟩ : ∃ d, v = u + d + 1 := ⟨v - u - 1, by omega⟩
  induction d with
  | zero => exact magOf_succ u (by omega)
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega)) (magOf_succ (u + d + 1) (by omega))

theorem magOf_lt_iff {u v : Nat} (hu : u ≤ 0x7FF0000000000000) (hv : v ≤ 0x7FF0000000000000) :
    magOf u < magOf v ↔ u < v := by
  refine ⟨fun h => ?_, fun h => magOf_lt_magOf h hv⟩
  by_contra h'
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp h') with h'' | h''
  · exact absurd (magOf_lt_magOf h'' hu) (Nat.lt_asymm h)
  · subst h''
    exact Nat.lt_irrefl _ h

theorem magOf_zero : magOf 0 = 0 := by decide

theorem magOf_eq_zero_iff {u : Nat} (hu : u ≤ 0x7FF0000000000000) : magOf u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ magOf_zero⟩
  by_contra h'
  have := magOf_lt_magOf (u := 0) (v := u) (by omega) hu
  rw [magOf_zero, h] at this
  exact Nat.lt_irrefl _ this

theorem magOf_top : magOf 0x7FF0000000000000 = 2 ^ 2098 := by
  have h1 : (0x7FF0000000000000 : ℕ) / 2 ^ 52 = 2047 := by norm_num
  have h2 : (0x7FF0000000000000 : ℕ) % 2 ^ 52 = 0 := by norm_num
  unfold magOf
  rw [h1, h2, ite_eq_right (by norm_num), Nat.add_zero, show 2047 - 1 = 2046 from rfl, ← pow_add]

theorem cast_top : ((2 ^ 2098 : ℕ) : ℤ) = 2 ^ 2098 := by rw [Nat.cast_pow, Nat.cast_ofNat]

theorem magOf_lt_top {u : Nat} (hu : u < 0x7FF0000000000000) : magOf u < 2 ^ 2098 := by
  rw [← magOf_top]
  exact magOf_lt_magOf hu le_rfl

/-- The value of an encoding in units of `2^-1074`, with the infinities at `±2^2098`. -/
def scaled (x : UInt64) : ℤ :=
  if signBit x = 1 then -(magOf (x.toNat % 2 ^ 63) : ℤ) else (magOf (x.toNat % 2 ^ 63) : ℤ)

/-! ### Values -/

/-- An extended rational from a value in units of `2^-1074`, with the infinities at `±2^2098`. -/
def ofScaled (z : ℤ) : WithBot (WithTop ℚ) :=
  if z ≤ -2 ^ 2098 then ⊥
  else if 2 ^ 2098 ≤ z then ⊤
  else (((z : ℚ) / 2 ^ 1074 : ℚ) : WithTop ℚ)

theorem ofScaled_lt {a b : ℤ} (ha : -2 ^ 2098 ≤ a) (hab : a < b) (hb : b ≤ 2 ^ 2098) :
    ofScaled a < ofScaled b := by
  unfold ofScaled
  by_cases h1 : a ≤ -2 ^ 2098
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    split
    · exact WithBot.bot_lt_coe _
    · exact WithBot.bot_lt_coe _
  · rw [ite_eq_right h1, ite_eq_right (show ¬ 2 ^ 2098 ≤ a by omega), ite_eq_right (by omega)]
    split
    · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    · refine WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ?_)
      exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

theorem signBit_le (x : UInt64) : signBit x ≤ 1 := by
  have := UInt64.toNat_lt x
  unfold signBit
  omega

theorem low_le_of_not_nan {x : UInt64} (hx : ¬ IsNaN x) : x.toNat % 2 ^ 63 ≤ 0x7FF0000000000000 := by
  have := UInt64.toNat_lt x
  simp only [IsNaN, biasedExponent, trailingSignificand, not_and, not_not] at hx
  omega

theorem scaled_bounds {x : UInt64} (hx : ¬ IsNaN x) :
    -2 ^ 2098 ≤ scaled x ∧ scaled x ≤ 2 ^ 2098 := by
  have h := low_le_of_not_nan hx
  have hm : magOf (x.toNat % 2 ^ 63) ≤ 2 ^ 2098 := by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact (magOf_lt_top h').le
    · rw [h', magOf_top]
  have hm' : ((magOf (x.toNat % 2 ^ 63) : ℕ) : ℤ) ≤ 2 ^ 2098 := by
    rw [← cast_top]; exact_mod_cast hm
  unfold scaled
  split <;> omega

/-- The §3.4 value of a finite encoding in units of `2^-1074`. -/
theorem finiteValue_eq (x : UInt64) (hE : biasedExponent x ≠ 2047) :
    finiteValue x = (scaled x : ℚ) / 2 ^ 1074 := by
  have hx := UInt64.toNat_lt x
  have hs := signBit_le x
  have eE : (x.toNat % 2 ^ 63) / 2 ^ 52 = biasedExponent x := by
    unfold biasedExponent; omega
  have eT : (x.toNat % 2 ^ 63) % 2 ^ 52 = trailingSignificand x := by
    unfold trailingSignificand; omega
  unfold finiteValue scaled magOf
  rw [eE, eT]
  generalize biasedExponent x = E at hE ⊢
  generalize trailingSignificand x = T
  have hsign : ∀ q : ℚ, (if signBit x = 1 then -q else q) = (-1) ^ signBit x * q := by
    intro q
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h | h <;> simp [h]
  have hcast : ∀ m : ℕ, (((if signBit x = 1 then -(m : ℤ) else (m : ℤ)) : ℤ) : ℚ) =
      (-1) ^ signBit x * (m : ℚ) := by
    intro m
    rw [← hsign]
    split <;> simp
  by_cases h0 : E = 0
  · rw [ite_eq_left h0, ite_eq_left h0, hcast]
    rw [show (1 - 53 : ℤ) = -52 by norm_num, zpow_neg, zpow_neg]
    simp only [zpow_ofNat]
    rw [show (2 : ℚ) ^ 1074 = 2 ^ 1022 * 2 ^ 52 by rw [← pow_add]]
    field_simp
    ring
  · rw [ite_eq_right h0, ite_eq_right h0, hcast]
    obtain ⟨F, rfl⟩ : ∃ F, E = F + 1 := ⟨E - 1, by omega⟩
    rw [Nat.add_sub_cancel, show ((F + 1 : ℕ) : ℤ) - 1023 = (F : ℤ) - 1022 by push_cast; ring,
      zpow_sub₀ (by norm_num), show (1 - 53 : ℤ) = -52 by norm_num, zpow_neg, zpow_natCast]
    simp only [zpow_ofNat]
    rw [show (2 : ℚ) ^ 1074 = 2 ^ 1022 * 2 ^ 52 by rw [← pow_add]]
    push_cast
    field_simp
    ring

theorem value_eq_ofScaled {x : UInt64} (hx : ¬ IsNaN x) : value x = ofScaled (scaled x) := by
  have hxl := UInt64.toNat_lt x
  have hlow := low_le_of_not_nan hx
  unfold value
  by_cases hE : biasedExponent x = 2047
  · rw [ite_eq_left hE]
    have hu : x.toNat % 2 ^ 63 = 0x7FF0000000000000 := by
      simp only [IsNaN, biasedExponent, trailingSignificand, not_and, not_not] at hx hE
      have := hx hE
      omega
    unfold ofScaled scaled
    rw [hu, magOf_top, cast_top]
    split
    · rw [ite_eq_left le_rfl]
    · have hp : (0 : ℤ) < 2 ^ 2098 := by positivity
      rw [ite_eq_right (by intro h; generalize (2 : ℤ) ^ 2098 = B at h hp; omega),
        ite_eq_left le_rfl]
  · rw [ite_eq_right hE, finiteValue_eq x hE]
    have hu : x.toNat % 2 ^ 63 < 0x7FF0000000000000 := by
      simp only [biasedExponent] at hE
      omega
    have hm := magOf_lt_top hu
    have hm' : ((magOf (x.toNat % 2 ^ 63) : ℕ) : ℤ) < 2 ^ 2098 := by
      rw [← cast_top]; exact_mod_cast hm
    have hb : -2 ^ 2098 < scaled x ∧ scaled x < 2 ^ 2098 := by
      unfold scaled
      split <;> omega
    unfold ofScaled
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- On encodings that are not NaNs, the order of the values is the order of `scaled`. -/
theorem value_lt_iff {x y : UInt64} (hx : ¬ IsNaN x) (hy : ¬ IsNaN y) :
    value x < value y ↔ scaled x < scaled y := by
  rw [value_eq_ofScaled hx, value_eq_ofScaled hy]
  obtain ⟨hx1, hx2⟩ := scaled_bounds hx
  obtain ⟨hy1, hy2⟩ := scaled_bounds hy
  refine ⟨fun h => ?_, fun h => ofScaled_lt hx1 h hy2⟩
  by_contra h'
  rcases lt_or_eq_of_le (not_lt.mp h') with h'' | h''
  · exact absurd h (not_lt.mpr (ofScaled_lt hy1 h'' hx2).le)
  · rw [h''] at h
    exact lt_irrefl _ h

/-- The order of `scaled` on encodings that are not NaNs, by the sign bits and the low 63 bits:
a negative encoding is below a positive one unless both are zeros, and two encodings of the same
sign compare by their low bits, in reverse for the sign bit 1. -/
theorem scaled_lt_iff {x y : UInt64} (hx : ¬ IsNaN x) (hy : ¬ IsNaN y) :
    scaled x < scaled y ↔
      (signBit x = 1 ∧ signBit y = 0 ∧ (x.toNat % 2 ^ 63 ≠ 0 ∨ y.toNat % 2 ^ 63 ≠ 0)) ∨
      (signBit x = 0 ∧ signBit y = 0 ∧ x.toNat % 2 ^ 63 < y.toNat % 2 ^ 63) ∨
      (signBit x = 1 ∧ signBit y = 1 ∧ y.toNat % 2 ^ 63 < x.toNat % 2 ^ 63) := by
  have hux := low_le_of_not_nan hx
  have huy := low_le_of_not_nan hy
  have hsx := signBit_le x
  have hsy := signBit_le y
  have l1 := magOf_lt_iff hux huy
  have l2 := magOf_lt_iff huy hux
  have z1 := magOf_eq_zero_iff hux
  have z2 := magOf_eq_zero_iff huy
  unfold scaled
  generalize magOf (x.toNat % 2 ^ 63) = a at l1 l2 z1
  generalize magOf (y.toNat % 2 ^ 63) = b at l1 l2 z2
  generalize x.toNat % 2 ^ 63 = u at *
  generalize y.toNat % 2 ^ 63 = v at *
  generalize signBit x = s at *
  generalize signBit y = t at *
  have k1 : (a < b ∧ u < v) ∨ (a = b ∧ u = v) ∨ (b < a ∧ v < u) := by
    rcases lt_trichotomy u v with h | h | h
    · exact .inl ⟨l1.mpr h, h⟩
    · subst h
      have := mt l1.mp (lt_irrefl _)
      have := mt l2.mp (lt_irrefl _)
      exact .inr (.inl ⟨by omega, rfl⟩)
    · exact .inr (.inr ⟨l2.mpr h, h⟩)
  have k2 : (a = 0 ∧ u = 0) ∨ (0 < a ∧ 0 < u) := by
    by_cases h : u = 0
    · exact .inl ⟨z1.mpr h, h⟩
    · exact .inr ⟨Nat.pos_of_ne_zero (mt z1.mp h), Nat.pos_of_ne_zero h⟩
  have k3 : (b = 0 ∧ v = 0) ∨ (0 < b ∧ 0 < v) := by
    by_cases h : v = 0
    · exact .inl ⟨z2.mpr h, h⟩
    · exact .inr ⟨Nat.pos_of_ne_zero (mt z2.mp h), Nat.pos_of_ne_zero h⟩
  clear l1 l2 z1 z2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsx with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsy with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero, zero_ne_one, true_and, false_and, and_false, or_false,
      false_or] <;> constructor <;> intro h <;> first | omega | exact h.elim

/-! ### `totalOrder` and the key -/

/-- `totalOrder` is the order of `keyNat` on the encodings' natural numbers. -/
theorem totalOrder_iff (x y : UInt64) : totalOrder x y ↔ keyNat x.toNat ≤ keyNat y.toNat := by
  have hx := UInt64.toNat_lt x
  have hy := UInt64.toNat_lt y
  have hsx := signBit_le x
  have hsy := signBit_le y
  unfold totalOrder
  by_cases hxN : IsNaN x <;> by_cases hyN : IsNaN y
  · rw [ite_eq_left ⟨hxN, hyN⟩]
    simp only [IsNaN, biasedExponent, trailingSignificand] at hxN hyN
    simp only [signBit, quietBit, payload, trailingSignificand, keyNat] at *
    norm_num at *
    split_ifs <;> omega
  · rw [ite_eq_right (fun h => hyN h.2), ite_eq_left hxN]
    have hly := low_le_of_not_nan hyN
    simp only [IsNaN, biasedExponent, trailingSignificand] at hxN
    simp only [signBit, keyNat] at *
    norm_num at *
    split_ifs <;> omega
  · rw [ite_eq_right (fun h => hxN h.1), ite_eq_right hxN, ite_eq_left hyN]
    have hlx := low_le_of_not_nan hxN
    simp only [IsNaN, biasedExponent, trailingSignificand] at hyN
    simp only [signBit, keyNat] at *
    norm_num at *
    split_ifs <;> omega
  · rw [ite_eq_right (fun h => hxN h.1), ite_eq_right hxN, ite_eq_right hyN]
    have e1 := (value_lt_iff hxN hyN).trans (scaled_lt_iff hxN hyN)
    have e2 := (value_lt_iff hyN hxN).trans (scaled_lt_iff hyN hxN)
    have hlx := low_le_of_not_nan hxN
    have hly := low_le_of_not_nan hyN
    by_cases h1 : value x < value y
    · rw [ite_eq_left h1]
      have h := e1.mp h1
      simp only [signBit, keyNat] at h hsx hsy ⊢
      norm_num at h hsx hsy ⊢
      split_ifs <;> omega
    · rw [ite_eq_right h1]
      have h1' := mt e1.mpr h1
      by_cases h2 : value y < value x
      · rw [ite_eq_left h2]
        have h := e2.mp h2
        simp only [signBit, keyNat] at h h1' hsx hsy ⊢
        norm_num at h h1' hsx hsy ⊢
        split_ifs <;> omega
      · rw [ite_eq_right h2]
        have h2' := mt e2.mpr h2
        by_cases hxy : x = y
        · subst hxy
          refine iff_of_true ?_ le_rfl
          split_ifs <;> first | exact le_rfl | omega
        · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt64.toNat_inj.mp h)
          simp only [IsZero, biasedExponent, trailingSignificand, signBit, keyNat] at h1' h2' hsx hsy ⊢
          norm_num at h1' h2' hsx hsy ⊢
          split_ifs <;> omega

/-- The key's order is `totalOrder`. -/
theorem key_le_iff (x y : UInt64) : key x ≤ key y ↔ totalOrder x y := by
  rw [totalOrder_iff, UInt64.le_iff_toNat_le, key_toNat, key_toNat]

/-- The key's strict order is `totalOrder` between encodings that differ. -/
theorem key_lt_iff (x y : UInt64) : key x < key y ↔ totalOrder x y ∧ x ≠ y := by
  rw [UInt64.lt_iff_le_and_ne, key_le_iff]
  exact and_congr_right fun _ => key_injective.ne_iff

theorem key_lt_iff_before (x y : UInt64) : key x < key y ↔ Before x y := key_lt_iff x y

theorem totalOrder_refl (x : UInt64) : totalOrder x x := (key_le_iff x x).mp (UInt64.le_refl _)

theorem totalOrder_antisymm {x y : UInt64} (h1 : totalOrder x y) (h2 : totalOrder y x) : x = y :=
  key_injective (UInt64.le_antisymm ((key_le_iff x y).mpr h1) ((key_le_iff y x).mpr h2))

theorem totalOrder_trans {x y z : UInt64} (h1 : totalOrder x y) (h2 : totalOrder y z) :
    totalOrder x z :=
  (key_le_iff x z).mp (UInt64.le_trans ((key_le_iff x y).mpr h1) ((key_le_iff y z).mpr h2))

theorem totalOrder_total (x y : UInt64) : totalOrder x y ∨ totalOrder y x :=
  (UInt64.le_total (key x) (key y)).imp (key_le_iff x y).mp (key_le_iff y x).mp

/-- On encodings that are not NaNs, a smaller value gives a smaller key. -/
theorem key_lt_of_value_lt {x y : UInt64} (hx : ¬ IsNaN x) (hy : ¬ IsNaN y)
    (h : value x < value y) : key x < key y := by
  rw [key_lt_iff, ← key_le_iff]
  have hk := (key_le_iff x y).mpr
  refine ⟨hk ?_, fun hxy => ?_⟩
  · unfold totalOrder
    rw [ite_eq_right (fun h' => hx h'.1), ite_eq_right hx, ite_eq_right hy, ite_eq_left h]
    trivial
  · subst hxy
    exact lt_irrefl _ h

/-- On finite encodings, a smaller real value gives a smaller key: the key refines `≤` of the
reals. -/
theorem key_lt_of_real_lt {x y : UInt64} (hx : biasedExponent x ≠ 2047)
    (hy : biasedExponent y ≠ 2047) (h : (finiteValue x : ℝ) < finiteValue y) : key x < key y := by
  have hx' : ¬ IsNaN x := fun h' => hx h'.1
  have hy' : ¬ IsNaN y := fun h' => hy h'.1
  refine key_lt_of_value_lt hx' hy' ?_
  unfold value
  rw [ite_eq_right hx, ite_eq_right hy]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by exact_mod_cast h))

/-- `-0` comes before `+0`. -/
theorem key_negZero_lt_posZero : key 0x8000000000000000 < key 0 := by decide

/-- The key of `x` is its rank: the number of encodings strictly before `x` in `totalOrder`. -/
theorem key_toNat_eq_card (x : UInt64) : (key x).toNat = Nat.card {z : UInt64 // Before z x} := by
  have hk := UInt64.toNat_lt (key x)
  let e1 : {z : UInt64 // Before z x} ≃ {k : UInt64 // k < key x} :=
    { toFun := fun z => ⟨key z.1, (key_lt_iff_before z.1 x).mpr z.2⟩
      invFun := fun k => ⟨unkey k.1, by rw [← key_lt_iff_before, key_unkey]; exact k.2⟩
      left_inv := fun z => Subtype.ext (unkey_key z.1)
      right_inv := fun k => Subtype.ext (key_unkey k.1) }
  let e2 : {k : UInt64 // k < key x} ≃ Fin (key x).toNat :=
    { toFun := fun k => ⟨k.1.toNat, UInt64.lt_iff_toNat_lt.mp k.2⟩
      invFun := fun i => ⟨UInt64.ofNat i.1, by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show i.1 < 2 ^ 64 by omega)]
        exact i.2⟩
      left_inv := fun k => Subtype.ext (UInt64.ofNat_toNat (x := k.1))
      right_inv := fun i => Fin.ext (UInt64.toNat_ofNat_of_lt' (show i.1 < 2 ^ 64 by omega)) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `unkey k` is the encoding with exactly `k` encodings strictly before it in `totalOrder`. -/
theorem card_before_unkey (k : UInt64) :
    Nat.card {z : UInt64 // Before z (unkey k)} = k.toNat := by
  rw [← key_toNat_eq_card, key_unkey]

end Library.Sorting.FloatKeys
