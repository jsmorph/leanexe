module

public import Library.Numerics.Float64.Rounding.Spec

@[expose] public section

/-!
The integer roundings of `Spec` at a real number `q + d` with an integer `q` and `0 ≤ d < 1`, and at
the quotient `m / 2 ^ s` of naturals, whose integer part and remainder the program computes with a
shift.  Each rounding of `-v` is the negation of the rounding of `v` in the opposite direction:
`⌊-v⌋ = -⌈v⌉`, `truncR`, `roundAway`, and `roundEven` commute with negation.
-/

namespace Library.Numerics.Float64.Rounding.RoundingReal

open Spec

theorem floor_of (q : ℤ) (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) : ⌊(q : ℝ) + d⌋ = q := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem ceil_of (q : ℤ) (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) :
    ⌈(q : ℝ) + d⌉ = if d = 0 then q else q + 1 := by
  split_ifs with hd
  · rw [hd, add_zero, Int.ceil_intCast]
  · rw [Int.ceil_eq_iff]
    have : 0 < d := lt_of_le_of_ne h0 (Ne.symm hd)
    push_cast
    constructor <;> linarith

theorem roundEven_of (q : ℤ) (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) :
    roundEven ((q : ℝ) + d) =
      if d < 1 / 2 then q else if 1 / 2 < d then q + 1 else if Even q then q else q + 1 := by
  unfold roundEven
  rw [floor_of q d h0 h1, ceil_of q d h0 h1]
  have hsub : (q : ℝ) + d - q = d := by ring
  rw [hsub]
  by_cases ha : d < 1 / 2
  · rw [ite_eq_left ha, ite_eq_left ha]
  · rw [ite_eq_right ha, ite_eq_right ha]
    have hd : d ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
    rw [ite_eq_right hd]
    have hc : ((q + 1 : ℤ) : ℝ) - ((q : ℝ) + d) = 1 - d := by push_cast; ring
    rw [hc]
    by_cases hb : 1 / 2 < d
    · rw [ite_eq_left (by linarith : 1 - d < 1 / 2), ite_eq_left hb]
    · rw [ite_eq_right (by linarith : ¬ (1 - d < 1 / 2)), ite_eq_right hb]

theorem roundAway_of_nonneg (v : ℝ) (hv : 0 ≤ v) : roundAway v = ⌊v + 1 / 2⌋ := by
  rw [roundAway, ite_eq_left hv]

theorem truncR_of_nonneg (v : ℝ) (hv : 0 ≤ v) : truncR v = ⌊v⌋ := by
  rw [truncR, ite_eq_left hv]

theorem truncR_neg (v : ℝ) (hv : 0 ≤ v) : truncR (-v) = -⌊v⌋ := by
  unfold truncR
  by_cases h0 : v = 0
  · subst h0
    simp
  · rw [ite_eq_right (by intro h; apply h0; linarith), Int.ceil_neg]

theorem roundAway_neg (v : ℝ) (hv : 0 ≤ v) : roundAway (-v) = -⌊v + 1 / 2⌋ := by
  unfold roundAway
  by_cases h0 : v = 0
  · subst h0
    norm_num
  · rw [ite_eq_right (by intro h; apply h0; linarith), show -v - 1 / 2 = -(v + 1 / 2) by ring,
      Int.ceil_neg]

theorem roundEven_neg (v : ℝ) : roundEven (-v) = -roundEven v := by
  set q := ⌊v⌋ with hq
  set d := v - q with hd
  have h0 : 0 ≤ d := by rw [hd]; linarith [Int.floor_le v]
  have h1 : d < 1 := by rw [hd]; linarith [Int.lt_floor_add_one v]
  have hv : v = (q : ℝ) + d := by rw [hd]; ring
  rw [hv, roundEven_of q d h0 h1]
  by_cases hz : d = 0
  · rw [hz, add_zero, ← Int.cast_neg, show ((-q : ℤ) : ℝ) = ((-q : ℤ) : ℝ) + 0 by ring,
      roundEven_of (-q) 0 le_rfl (by norm_num)]
    norm_num
  · have hpos : 0 < d := lt_of_le_of_ne h0 (Ne.symm hz)
    have hn : -((q : ℝ) + d) = ((-q - 1 : ℤ) : ℝ) + (1 - d) := by push_cast; ring
    rw [hn, roundEven_of (-q - 1) (1 - d) (by linarith) (by linarith)]
    by_cases ha : d < 1 / 2
    · rw [ite_eq_left ha, ite_eq_right (by linarith : ¬ (1 - d < 1 / 2)), ite_eq_left (by linarith)]
      ring
    · rw [ite_eq_right ha]
      by_cases hb : 1 / 2 < d
      · rw [ite_eq_left hb, ite_eq_left (by linarith)]
        ring
      · rw [ite_eq_right hb, ite_eq_right (by linarith : ¬ (1 - d < 1 / 2)),
          ite_eq_right (by linarith : ¬ (1 / 2 < 1 - d))]
        have hpar : Even (-q - 1) ↔ ¬ Even q := by
          rw [Int.even_sub_one, even_neg]
        by_cases he : Even q
        · rw [ite_eq_left he, ite_eq_right (by rw [hpar]; exact not_not.mpr he)]
          ring
        · rw [ite_eq_right he, ite_eq_left (hpar.mpr he)]
          ring

/-- `m / 2 ^ s` as its integer part `m / 2 ^ s` and its fraction `(m % 2 ^ s) / 2 ^ s`. -/
theorem parts (m s : ℕ) :
    (m : ℝ) / 2 ^ s = ((m / 2 ^ s : ℕ) : ℤ) + ((m % 2 ^ s : ℕ) : ℝ) / 2 ^ s := by
  have h := Nat.div_add_mod m (2 ^ s)
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  have hc : (m : ℝ) = 2 ^ s * (m / 2 ^ s : ℕ) + (m % 2 ^ s : ℕ) := by exact_mod_cast h.symm
  rw [Int.cast_natCast, hc]
  field_simp

theorem frac_bounds (m s : ℕ) :
    0 ≤ ((m % 2 ^ s : ℕ) : ℝ) / 2 ^ s ∧ ((m % 2 ^ s : ℕ) : ℝ) / 2 ^ s < 1 := by
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  have hl : m % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hl' : ((m % 2 ^ s : ℕ) : ℝ) < 2 ^ s := by exact_mod_cast hl
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hp]
  exact hl'

/-- The fraction `r / 2 ^ s` against `1/2`, for `s ≥ 1`. -/
theorem frac_half (r s : ℕ) (hs : 1 ≤ s) :
    ((r : ℝ) / 2 ^ s < 1 / 2 ↔ r < 2 ^ (s - 1)) ∧ ((r : ℝ) / 2 ^ s = 1 / 2 ↔ r = 2 ^ (s - 1)) ∧
      (1 / 2 < (r : ℝ) / 2 ^ s ↔ 2 ^ (s - 1) < r) := by
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  have h2 : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hp, h2]
    constructor
    · intro h
      have : (r : ℝ) < 2 ^ (s - 1) := by linarith
      exact_mod_cast this
    · intro h
      have : (r : ℝ) < 2 ^ (s - 1) := by exact_mod_cast h
      linarith
  · rw [div_eq_iff hp.ne', h2]
    constructor
    · intro h
      have : (r : ℝ) = 2 ^ (s - 1) := by linarith
      exact_mod_cast this
    · intro h
      have : (r : ℝ) = 2 ^ (s - 1) := by exact_mod_cast h
      linarith
  · rw [lt_div_iff₀ hp, h2]
    constructor
    · intro h
      have : (2 : ℝ) ^ (s - 1) < r := by linarith
      exact_mod_cast this
    · intro h
      have : (2 : ℝ) ^ (s - 1) < r := by exact_mod_cast h
      linarith

/-- The four roundings of `m / 2 ^ s`, `s ≥ 1`, from its integer part `q` and remainder `r`. -/
theorem quotient_roundings (m s : ℕ) (hs : 1 ≤ s) :
    let q := m / 2 ^ s
    let r := m % 2 ^ s
    ⌊(m : ℝ) / 2 ^ s⌋ = q ∧
      ⌈(m : ℝ) / 2 ^ s⌉ = (if r = 0 then q else q + 1 : ℕ) ∧
      ⌊(m : ℝ) / 2 ^ s + 1 / 2⌋ = (if r < 2 ^ (s - 1) then q else q + 1 : ℕ) ∧
      roundEven ((m : ℝ) / 2 ^ s) =
        (if r < 2 ^ (s - 1) ∨ (r = 2 ^ (s - 1) ∧ q % 2 = 0) then q else q + 1 : ℕ) := by
  intro q r
  obtain ⟨f0, f1⟩ := frac_bounds m s
  obtain ⟨hlt, heq, hgt⟩ := frac_half r s hs
  rw [parts m s]
  refine ⟨floor_of _ _ f0 f1, ?_, ?_, ?_⟩
  · rw [ceil_of _ _ f0 f1]
    have hz : ((r : ℕ) : ℝ) / 2 ^ s = 0 ↔ r = 0 := by
      rw [div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exact_mod_cast h
        · exact absurd h (by positivity)
      · intro h; left; exact_mod_cast h
    by_cases h : r = 0
    · rw [ite_eq_left (hz.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hz.mp h')), ite_eq_right h]
      omega
  · rw [add_assoc]
    have hb : 0 ≤ ((r : ℕ) : ℝ) / 2 ^ s + 1 / 2 := by linarith
    by_cases h : r < 2 ^ (s - 1)
    · rw [ite_eq_left h, floor_of _ _ hb (by linarith [hlt.mpr h])]
    · rw [ite_eq_right h, show ((q : ℤ) : ℝ) + (((r : ℕ) : ℝ) / 2 ^ s + 1 / 2) =
          ((q + 1 : ℤ) : ℝ) + (((r : ℕ) : ℝ) / 2 ^ s - 1 / 2) by
            rw [Int.cast_add, Int.cast_one]; ring,
        floor_of _ _ (by
          have : ¬ (((r : ℕ) : ℝ) / 2 ^ s < 1 / 2) := fun h' => h (hlt.mp h')
          linarith) (by linarith)]
      omega
  · rw [roundEven_of _ _ f0 f1]
    have hev : Even (q : ℤ) ↔ q % 2 = 0 := by
      rw [Int.even_natCast, Nat.even_iff]
    by_cases h1 : r < 2 ^ (s - 1)
    · rw [ite_eq_left (hlt.mpr h1), ite_eq_left (Or.inl h1)]
    · rw [ite_eq_right (fun h' => h1 (hlt.mp h'))]
      by_cases h2 : 2 ^ (s - 1) < r
      · rw [ite_eq_left (hgt.mpr h2), ite_eq_right (by omega)]
        omega
      · have h3 : r = 2 ^ (s - 1) := by omega
        rw [ite_eq_right (fun h' => h2 (hgt.mp h'))]
        by_cases h4 : q % 2 = 0
        · rw [ite_eq_left (hev.mpr h4), ite_eq_left (Or.inr ⟨h3, h4⟩)]
        · rw [ite_eq_right (fun h' => h4 (hev.mp h')), ite_eq_right (by omega)]
          omega

end Library.Numerics.Float64.Rounding.RoundingReal
