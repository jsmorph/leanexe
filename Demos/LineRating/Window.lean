module

public import Demos.LineRating.Spec

@[expose] public section

/-! The safety theorems of the two tests.  `steady_safe` states that a current that passes the
steady-state test keeps the conductor temperature at or below `T_max` at every time up to `t`,
for every trajectory that meets `ModelUntil` until `t` and carries at most that current.  At a
time at which the temperature equals `T_max`, the heat balance and the premises bound the heating
below the cooling, so the temperature's right derivative is negative there, and Mathlib's
`image_le_of_deriv_right_lt_deriv_boundary` keeps the temperature at or below the constant
`T_max`.  `short_safe` states the same for a current that passes the short-term test for `d`
seconds, at every time up to `t ≤ t_m + d`, for every trajectory that meets `ShortUntil`.  Its
boundary is the ramp from the start temperature `T₀` at `t_m` to `T_max` at `t_m + d`: on the
ramp the conductor is at or above ambient, so its cooling is at least 0, and the heating, bounded
without credit for cooling, raises the temperature more slowly than the ramp. -/

namespace Demos.LineRating.Spec

open Set Trajectory

/-- A fold that keeps the larger of its state and `c j` when `s j ≤ v` returns 0 or `c j` for an
index `j` below the count with `s j ≤ v`. -/
theorem fold_max_cases (s c : ℕ → ℕ) (v n : ℕ) :
    Nat.fold n (fun j _ h => if s j ≤ v then max h (c j) else h) 0 = 0 ∨
      ∃ j < n, s j ≤ v ∧
        Nat.fold n (fun j _ h => if s j ≤ v then max h (c j) else h) 0 = c j := by
  induction n with
  | zero => exact Or.inl (Nat.fold_zero _ _)
  | succ n ih =>
    simp only [Nat.fold_succ]
    split_ifs with hs
    · rcases ih with h0 | ⟨j, hj, hjs, hjc⟩
      · exact Or.inr ⟨n, by omega, hs, by rw [h0]; simp⟩
      · rw [hjc]
        rcases le_total (c j) (c n) with h | h
        · exact Or.inr ⟨n, by omega, hs, max_eq_right h⟩
        · exact Or.inr ⟨j, by omega, hjs, max_eq_left h⟩
    · rcases ih with h0 | ⟨j, hj, hjs, hjc⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, by omega, hjs, hjc⟩

/-- The cooling coefficient is 0 or the coefficient of an entry whose speed is at most `v`. -/
theorem coolCoeff_cases (p : Profile) (v : ℕ) :
    coolCoeff p v = 0 ∨ ∃ j < p.entries, p.speed j ≤ v ∧ coolCoeff p v = p.coeff j :=
  fold_max_cases p.speed p.coeff v p.entries

/-- A current that passes the steady-state test has an entry of the table that the wind bound
selects, an ambient bound below `T_max`, and the test in reals with that entry's coefficient. -/
theorem passes_entry {p : Profile} {q : Snapshot} {i : ℕ} (h : Passes p q i) :
    ∃ j < p.entries, p.speed j ≤ q.windLow ∧ q.ambHigh < p.tMax ∧
      (i : ℝ) ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh <
        p.coeff j * ((p.tMax : ℝ) - q.ambHigh) := by
  have hpos : 0 < coolCoeff p q.windLow * (p.tMax - q.ambHigh) :=
    lt_of_le_of_lt (Nat.zero_le _) h
  have hc : coolCoeff p q.windLow ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hd : q.ambHigh < p.tMax := by
    by_contra hle
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hle), Nat.mul_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨j, hj, hjs, hjc⟩ := (coolCoeff_cases p q.windLow).resolve_left hc
  refine ⟨j, hj, hjs, hd, ?_⟩
  have h' := h
  unfold Passes heatOut solarHigh at h'
  rw [hjc] at h'
  have hR : ((i ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh : ℕ) : ℝ) <
      ((p.coeff j * (p.tMax - q.ambHigh) : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast [Nat.cast_sub hd.le] at hR
  exact hR

/-- The heating at a time of the window is at most the heating at the bounds: Joule heating at
`i` and `R_max`, and solar heating at the irradiance bound. -/
theorem heating_le {x : Trajectory} {p : Profile} {q : Snapshot} {t u T : ℝ} {i : ℕ}
    (hx : x.ModelUntil p q t) (hu : u ∈ Icc (q.time : ℝ) t) (hI : |x.current u| ≤ i)
    (hT : T ∈ Icc (p.ambMin : ℝ) p.tMax) :
    x.current u ^ 2 * x.resistance T + x.solar u ≤
      (i : ℝ) ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh := by
  obtain ⟨hr0, hr1⟩ := hx.resistance T hT
  have hsq : x.current u ^ 2 ≤ (i : ℝ) ^ 2 := sq_le_sq' (abs_le.mp hI).1 (abs_le.mp hI).2
  have hj : x.current u ^ 2 * x.resistance T ≤ (i : ℝ) ^ 2 * p.resMax :=
    mul_le_mul hsq hr1 hr0 (by positivity)
  have hs : x.solar u ≤ 1000 * p.absorb * q.irrHigh :=
    (hx.solar u hu).trans (mul_le_mul_of_nonneg_left (hx.irradiance u hu) (by positivity))
  linarith

/-- A current that passes the steady-state test keeps the conductor at or below `T_max` at every
time from the snapshot's time to `t`. -/
theorem steady_safe {p : Profile} {q : Snapshot} {x : Trajectory} {t : ℝ} {i : ℕ}
    (hpass : Passes p q i) (hhot : q.tempHigh ≤ p.tMax)
    (hamb : p.ambMin ≤ q.ambLow ∧ q.ambHigh ≤ p.ambMax)
    (hx : x.ModelUntil p q t) (hI : x.Carries q i t) :
    ∀ u ∈ Icc (q.time : ℝ) t, x.temp u ≤ p.tMax := by
  obtain ⟨j, hj, hjs, hd, hR⟩ := passes_entry hpass
  have hdR : (q.ambHigh : ℝ) < p.tMax := by exact_mod_cast hd
  have hstart : x.temp q.time ≤ p.tMax := hx.temp_start.trans (by exact_mod_cast hhot)
  refine image_le_of_deriv_right_lt_deriv_boundary hx.continuous hx.deriv
    (B := fun _ => (p.tMax : ℝ)) (B' := fun _ => 0) hstart (fun _ => hasDerivAt_const _ _) ?_
  intro u hu heq
  have heq' : x.temp u = p.tMax := heq
  show x.rate u < 0
  have huI : u ∈ Icc (q.time : ℝ) t := Ico_subset_Icc_self hu
  obtain ⟨ha0, ha1⟩ := hx.ambient u huI
  have hlow : (p.ambMin : ℝ) ≤ x.ambient u := le_trans (by exact_mod_cast hamb.1) ha0
  have hhigh : x.ambient u ≤ p.ambMax := le_trans ha1 (by exact_mod_cast hamb.2)
  have hcool := hx.cooling j hj u huI
    (le_trans (by exact_mod_cast hjs) (hx.wind u huI)) hlow hhigh
  have hcool' : (p.coeff j : ℝ) * (p.tMax - q.ambHigh) ≤ x.cooling u p.tMax :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hcool
  have hheat := heating_le hx huI (hI u huI) (T := p.tMax) ⟨by linarith, le_rfl⟩
  have hb := hx.balance u hu
  rw [heq'] at hb
  by_contra hr
  have := mul_nonneg hx.capacity.le (not_lt.mp hr)
  linarith

/-- A current that passes the short-term test for `d` seconds keeps the conductor at or below
`T_max` at every time from the snapshot's time to `t ≤ t_m + d`. -/
theorem short_safe {p : Profile} {q : Snapshot} {x : Trajectory} {t : ℝ} {i d : ℕ}
    (hok : ShortOk p q i d) (hhot : q.tempHigh ≤ p.tMax)
    (hamb : p.ambMin ≤ q.ambLow ∧ q.ambHigh ≤ p.ambMax) (ht : t ≤ q.time + d)
    (hx : x.ShortUntil p q t) (hI : x.Carries q i t) :
    ∀ u ∈ Icc (q.time : ℝ) t, x.temp u ≤ p.tMax := by
  have hstart : (x.temp q.time) ≤ p.tMax :=
    hx.temp_start.trans (by exact_mod_cast hhot)
  rcases Nat.eq_zero_or_pos d with h0 | hdpos
  · intro u hu
    have : u = q.time := le_antisymm (by simpa [h0] using hu.2.trans ht) hu.1
    rw [this]
    exact hstart
  have hlt : (i ^ 2 * p.resMax + solarHigh p q) * d < p.capMin * (p.tMax - start q) :=
    hok.resolve_left (Nat.pos_iff_ne_zero.mp hdpos)
  have hsl : start q < p.tMax := by
    by_contra hle
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hle), Nat.mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  set T₀ : ℝ := (start q : ℝ) with hT₀
  set s : ℝ := ((p.tMax : ℝ) - T₀) / d with hs
  have hT₀max : T₀ < p.tMax := by rw [hT₀]; exact_mod_cast hsl
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hdR.le
  have hsd : s * d = (p.tMax : ℝ) - T₀ := by rw [hs, div_mul_cancel₀ _ hdR.ne']
  have hhigh : (q.tempHigh : ℝ) ≤ T₀ := by rw [hT₀]; exact_mod_cast le_max_left _ _
  have hamb0 : (q.ambHigh : ℝ) ≤ T₀ := by rw [hT₀]; exact_mod_cast le_max_right _ _
  have hheatR : ((i : ℝ) ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh) * d <
      p.capMin * ((p.tMax : ℝ) - T₀) := by
    unfold solarHigh at hlt
    have h' : (((i ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh) * d : ℕ) : ℝ) <
        ((p.capMin * (p.tMax - start q) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast [Nat.cast_sub hsl.le] at h'
    rw [hT₀]
    exact h'
  have hheat_s : (i : ℝ) ^ 2 * p.resMax + 1000 * p.absorb * q.irrHigh < p.capMin * s := by
    rw [hs, mul_div_assoc', lt_div_iff₀ hdR]
    exact hheatR
  have hB : ∀ u, HasDerivAt (fun v => T₀ + s * (v - q.time)) s u := by
    intro u
    have := (((hasDerivAt_id u).sub_const (q.time : ℝ)).const_mul s).const_add T₀
    simpa using this
  have hbound : ∀ u ∈ Ico (q.time : ℝ) t, x.temp u = T₀ + s * (u - q.time) → x.rate u < s := by
    intro u hu heq
    have huI : u ∈ Icc (q.time : ℝ) t := Ico_subset_Icc_self hu
    obtain ⟨ha0, ha1⟩ := hx.ambient u huI
    have hramp0 : T₀ ≤ T₀ + s * (u - q.time) := by
      have := mul_nonneg hs0 (sub_nonneg.mpr hu.1)
      linarith
    have hramp1 : T₀ + s * (u - q.time) ≤ p.tMax := by
      have : s * (u - q.time) ≤ s * d := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hs0
      linarith
    have hcool := hx.cooling_nonneg u huI (x.temp u) (by rw [heq]; linarith)
    have hTr : x.temp u ∈ Icc (p.ambMin : ℝ) p.tMax := by
      rw [heq]
      refine ⟨?_, hramp1⟩
      have : (p.ambMin : ℝ) ≤ q.ambLow := by exact_mod_cast hamb.1
      linarith
    have hheat := heating_le hx.toModelUntil huI (hI u huI) hTr
    have hb := hx.balance u hu
    have hcap : (p.capMin : ℝ) * s ≤ x.capacity * s :=
      mul_le_mul_of_nonneg_right hx.capacity_low hs0
    have hlt' : x.capacity * x.rate u < x.capacity * s := by linarith
    exact lt_of_mul_lt_mul_left hlt' hx.capacity.le
  have key := image_le_of_deriv_right_lt_deriv_boundary hx.continuous hx.deriv
    (B := fun v => T₀ + s * (v - q.time)) (B' := fun _ => s)
    (by simpa using hx.temp_start.trans hhigh) hB hbound
  intro u hu
  refine (key hu).trans ?_
  show T₀ + s * (u - q.time) ≤ p.tMax
  have : s * (u - q.time) ≤ s * d := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hs0
  linarith

/-- A conductor held at temperature `c` in still air at the ambient bound, with no sun and no
current, whose cooling at temperature `T` is `2 ^ 30 (T - c)` nW/m. -/
def still (p : Profile) (q : Snapshot) (c : ℝ) : Trajectory where
  temp _ := c
  rate _ := 0
  current _ := 0
  ambient _ := q.ambHigh
  wind _ := q.windLow
  irradiance _ := 0
  solar _ := 0
  resistance _ := p.resMax
  cooling _ T := 2 ^ 30 * (T - c)
  capacity := p.capMin + 1

/-- For a snapshot whose ambient interval is ordered and lies below `T_max`, and a table whose
coefficients are at most `2 ^ 30`, the conductor `still` at the lesser of the conductor bound and
the ambient bound meets the premises of both rules until every time `t` and carries no current,
so that `steady_safe` and `short_safe` are not vacuous. -/
theorem admitted_exists {p : Profile} {q : Snapshot} (ho : q.ambLow ≤ q.ambHigh)
    (hb : q.ambHigh < p.tMax) (hc : ∀ j < p.entries, p.coeff j ≤ 2 ^ 30) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil p q t ∧ ∀ i, x.Carries q i t := by
  set c : ℝ := min (q.tempHigh : ℝ) q.ambHigh with hcdef
  have hcA : c ≤ q.ambHigh := min_le_right _ _
  have hbR : (q.ambHigh : ℝ) < p.tMax := by exact_mod_cast hb
  refine ⟨still p q c, ⟨⟨min_le_left _ _, continuousOn_const,
    fun u _ => hasDerivWithinAt_const _ _ _, fun u _ => by simp [still],
    by simp only [still]; positivity, fun T _ => ⟨Nat.cast_nonneg _, le_rfl⟩,
    fun u _ => ⟨show (q.ambLow : ℝ) ≤ q.ambHigh by exact_mod_cast ho, le_rfl⟩, fun u _ => le_rfl,
    fun u _ => Nat.cast_nonneg _, fun u _ => by simp [still], ?_⟩, ?_, ?_⟩, ?_⟩
  · intro j hj u _ _ _ _
    have h1 : (p.coeff j : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hc j hj
    have h0 : (0 : ℝ) ≤ p.coeff j := Nat.cast_nonneg _
    show (p.coeff j : ℝ) * (p.tMax - q.ambHigh) ≤ 2 ^ 30 * (p.tMax - c)
    nlinarith
  · intro u _ T hT
    have hT' : (q.ambHigh : ℝ) ≤ T := hT
    show (0 : ℝ) ≤ 2 ^ 30 * (T - c)
    have : 0 ≤ T - c := by linarith
    positivity
  · show (p.capMin : ℝ) ≤ p.capMin + 1
    linarith
  · intro i u _
    simp [still]

end Demos.LineRating.Spec
