module

public import Demos.LineRating.Words
public import Demos.LineRating.Window
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-! The theorems about `rateWith` and `shortWith` under a valid profile table.  Each states its
premises and results under `profileOf tab (lineOf xs)`, the profile of the line that the input's
word 9 names.

`rateWith_iff` states that the authorizer returns a rating exactly when the input is valid, the
conductor bound is at most `T_max`, and current 0 passes the steady-state test.  `rateWith_rating`
states that the rating passes the test and that every current below `2 ^ 14` A that passes is at
most the rating, and `rateWith_sound` that every trajectory that meets the model's premises and
carries at most the rating stays at or below `T_max`.  `shortWith_iff`, `shortWith_duration`, and
`shortWith_sound` state the same of the short-term duration: it passes the short-term test, every
duration up to the window that passes is at most it, and a trajectory that carries at most the
proposed current stays at or below `T_max` until the snapshot's time plus the duration. -/

namespace Demos.LineRating.Rate

open Spec Words Set
open LeanExe.Dialect (loop_induction)

/-! ### Words -/

theorem toNat_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem toNat_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem toNat_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  show (if a ≤ b then b else a).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

theorem word_eq (xs : Array UInt64) (i : UInt64) : word xs i = xs[i.toNat]! := rfl

/-! ### The checks -/

theorem rangeOk_iff (xs : Array UInt64) : rangeOk xs = true ↔
    xs[1]!.toNat < 2 ^ 40 ∧ xs[2]!.toNat ≤ 2 ^ 16 ∧ xs[3]!.toNat ≤ 2 ^ 16 ∧
      xs[4]!.toNat ≤ 2 ^ 16 ∧ xs[5]!.toNat ≤ 2 ^ 16 ∧ xs[6]!.toNat ≤ 2 ^ 11 ∧
      xs[7]!.toNat < 3600 ∧ xs[8]!.toNat ≤ 3600 := by
  simp only [rangeOk, word_eq, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, timeBound, tempBound, irrBound, dirBound, UInt64.toNat_ofNat,
    Nat.reduceMod, Nat.reducePow]
  constructor <;> intro h <;> omega

theorem ambientOk_iff (tab xs : Array UInt64) : ambientOk tab xs = true ↔
    tab[4]!.toNat ≤ xs[3]!.toNat ∧ xs[4]!.toNat ≤ tab[5]!.toNat := by
  simp only [ambientOk, word_eq, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow]

theorem inputValid_of {tab xs : Array UInt64} (h0 : xs[0]! = 3) (hr : rangeOk xs = true)
    (hl : xs[9]!.toNat < tab[9]!.toNat) (ho : xs[3]!.toNat ≤ xs[4]!.toNat)
    (ha : ambientOk tab xs = true) : InputValid tab xs := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := (rangeOk_iff xs).mp hr
  exact ⟨h0, r1, r2, r3, r4, r5, r6, r7, r8, hl, ho, (ambientOk_iff tab xs).mp ha⟩

theorem rangeOk_of {tab xs : Array UInt64} (hv : InputValid tab xs) : rangeOk xs = true :=
  (rangeOk_iff xs).mpr
    ⟨hv.time, hv.tempHigh, hv.ambLow, hv.ambHigh, hv.wind, hv.irr, hv.dirStart, hv.dirWidth⟩

theorem ambientOk_of {tab xs : Array UInt64} (hv : InputValid tab xs) :
    ambientOk tab xs = true :=
  (ambientOk_iff tab xs).mpr hv.ambRange

/-! ### Cooling, heating, and the steady-state test -/

variable {tab xs : Array UInt64}

theorem index_toNat {a n : ℕ} (hn : n < 256) (ha : a < 16) :
    ((UInt64.ofNat a) + 3 * UInt64.ofNat n).toNat = a + 3 * n := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat,
    Nat.reducePow]
  omega

theorem coolCoeff_eq (hs : LineValid tab) (m : ℕ) (v φ : UInt64) :
    (coolCoeff tab v φ).toNat = Spec.coolCoeff (profileOf tab m) v.toNat φ.toNat ∧
      (coolCoeff tab v φ).toNat ≤ 2 ^ 30 := by
  have hn : (word tab 8).toNat ≤ 256 := hs.entries
  have key := loop_induction (n := word tab 8) (init := (0 : UInt64))
    (f := fun j h => if (word tab (10 + 3 * j) ≤ v && word tab (11 + 3 * j) ≤ φ) = true then
      max h (word tab (12 + 3 * j)) else h)
    (P := fun k (h : UInt64) => h.toNat = Nat.fold k (fun j _ h =>
      if (profileOf tab m).speed j ≤ v.toNat ∧ (profileOf tab m).angle j ≤ φ.toNat then
        max h ((profileOf tab m).coeff j) else h) 0 ∧
      h.toNat ≤ 2 ^ 30) ⟨by simp, by simp⟩ ?_
  · exact key
  intro k s hk ⟨hsk, hsb⟩
  have hk256 : k < 256 := by omega
  have i10 : (10 + 3 * UInt64.ofNat k).toNat = 10 + 3 * k :=
    index_toNat (a := 10) hk256 (by omega)
  have i11 : (11 + 3 * UInt64.ofNat k).toNat = 11 + 3 * k :=
    index_toNat (a := 11) hk256 (by omega)
  have i12 : (12 + 3 * UInt64.ofNat k).toNat = 12 + 3 * k :=
    index_toNat (a := 12) hk256 (by omega)
  have hc := hs.coeff k hk
  simp only [Nat.fold_succ]
  rw [← hsk]
  simp only [word_eq, i10, i11, i12, profileOf, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le]
  by_cases hcond : tab[10 + 3 * k]!.toNat ≤ v.toNat ∧ tab[11 + 3 * k]!.toNat ≤ φ.toNat
  · simp only [hcond, and_self, ↓reduceIte]
    rw [toNat_max]
    exact ⟨rfl, by omega⟩
  · simp only [hcond, ↓reduceIte, true_and]
    exact hsb

/-- The azimuth of the line that the input names, in words. -/
theorem lineAzimuth_eq (hs : LineValid tab) (hv : InputValid tab xs) :
    (lineAzimuth tab xs).toNat = (profileOf tab (lineOf xs)).azimuth ∧
      (lineAzimuth tab xs).toNat < 1800 := by
  have he := hs.entries
  have hl := hs.lines
  have hk := hv.line
  have w8 : (word tab 8).toNat = tab[8]!.toNat := rfl
  have w9 : (word xs 9).toNat = xs[9]!.toNat := rfl
  have hidx : (10 + 3 * word tab 8 + word xs 9).toNat = 10 + 3 * tab[8]!.toNat + xs[9]!.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow, w8, w9]
    omega
  have e : (lineAzimuth tab xs).toNat = tab[10 + 3 * tab[8]!.toNat + xs[9]!.toNat]!.toNat := by
    unfold lineAzimuth
    rw [word_eq, hidx]
  exact ⟨e, e ▸ hs.azimuth _ hk⟩

theorem attack_eq (hs : LineValid tab) (hv : InputValid tab xs) :
    (attack tab xs).toNat = leastAttack (profileOf tab (lineOf xs)).azimuth
      (snapshotOf xs).dirStart (snapshotOf xs).dirWidth := by
  obtain ⟨ha, hab⟩ := lineAzimuth_eq hs hv
  have w7 : (word xs 7).toNat = (snapshotOf xs).dirStart := rfl
  have w8 : (word xs 8).toNat = (snapshotOf xs).dirWidth := rfl
  have hst : (snapshotOf xs).dirStart < 3600 := hv.dirStart
  have c36 : (3600 : UInt64).toNat = 3600 := rfl
  have c18 : (1800 : UInt64).toNat = 1800 := rfl
  unfold attack leastAttack
  dsimp only
  generalize lineAzimuth tab xs = A at ha hab
  generalize (profileOf tab (lineOf xs)).azimuth = az at ha hab
  generalize (snapshotOf xs).dirStart = S at w7 hst
  generalize (snapshotOf xs).dirWidth = W at w8
  have hsum : (A + 3600).toNat = az + 3600 := by
    rw [toNat_add (by rw [c36]; omega), ha, c36]
  have hsub : (A + 3600 - word xs 7).toNat = az + 3600 - S := by
    rw [toNat_sub (by rw [hsum, w7]; omega), hsum, w7]
  have hd : ((A + 3600 - word xs 7) % 1800).toNat = (az + 3600 - S) % 1800 := by
    rw [UInt64.toNat_mod, hsub, c18]
  have hdlt : (az + 3600 - S) % 1800 < 1800 := Nat.mod_lt _ (by norm_num)
  generalize (A + 3600 - word xs 7) % 1800 = D at hd
  generalize (az + 3600 - S) % 1800 = d at hd hdlt
  by_cases hdw : d ≤ W
  · have hDw : D ≤ word xs 8 := UInt64.le_iff_toNat_le.mpr (by rw [hd, w8]; exact hdw)
    simp [hDw, hdw]
  · have hDw : ¬ D ≤ word xs 8 := fun h =>
      hdw (by rw [← hd, ← w8]; exact UInt64.le_iff_toNat_le.mp h)
    have e1 : ((1800 : UInt64) - D).toNat = 1800 - d := by
      rw [toNat_sub (by rw [hd, c18]; omega), hd, c18]
    have e2 : (D - word xs 8).toNat = d - W := by
      rw [toNat_sub (by rw [hd, w8]; omega), hd, w8]
    simp only [hDw, hdw, ↓reduceIte]
    rw [toNat_min, e1, e2]

theorem heatOut_eq (hs : LineValid tab) (hv : InputValid tab xs) :
    (heatOut tab xs).toNat = Spec.heatOut (profileOf tab (lineOf xs)) (snapshotOf xs) ∧
      (heatOut tab xs).toNat ≤ 2 ^ 46 := by
  obtain ⟨hc, hcb⟩ := coolCoeff_eq hs (lineOf xs) (word xs 5) (attack tab xs)
  have h1 := hs.tMax
  have h45 := hs.ambBelow
  have ha : xs[4]!.toNat ≤ tab[5]!.toNat := hv.ambRange.2
  have w1 : (word tab 1).toNat = tab[1]!.toNat := rfl
  have w4 : (word xs 4).toNat = xs[4]!.toNat := rfl
  have hsub : (word tab 1 - word xs 4).toNat = tab[1]!.toNat - xs[4]!.toNat := by
    rw [toNat_sub (by rw [w1, w4]; omega), w1, w4]
  have hsb : tab[1]!.toNat - xs[4]!.toNat ≤ 2 ^ 16 := by omega
  have hm : (coolCoeff tab (word xs 5) (attack tab xs)).toNat * (word tab 1 - word xs 4).toNat ≤
      2 ^ 46 := by
    rw [hsub]
    calc _ ≤ 2 ^ 30 * 2 ^ 16 := Nat.mul_le_mul hcb hsb
      _ = 2 ^ 46 := by norm_num
  have e : (heatOut tab xs).toNat =
      (coolCoeff tab (word xs 5) (attack tab xs)).toNat * (word tab 1 - word xs 4).toNat :=
    toNat_mul (lt_of_le_of_lt hm (by norm_num))
  refine ⟨?_, e ▸ hm⟩
  rw [e, hc, attack_eq hs hv, hsub]
  rfl

theorem solarIn_eq (hs : LineValid tab) (hv : InputValid tab xs) :
    (solarIn tab xs).toNat = solarHigh (profileOf tab (lineOf xs)) (snapshotOf xs) ∧
      (solarIn tab xs).toNat ≤ 2 ^ 38 := by
  have h3 := hs.absorb
  have h6 := hv.irr
  have w3 : (word tab 3).toNat = tab[3]!.toNat := rfl
  have w6 : (word xs 6).toNat = xs[6]!.toNat := rfl
  have c : (1000 : UInt64).toNat = 1000 := rfl
  have hb : 1000 * tab[3]!.toNat * xs[6]!.toNat ≤ 2 ^ 38 := by
    calc _ ≤ 1000 * 2 ^ 17 * 2 ^ 11 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) h3) h6
      _ ≤ 2 ^ 38 := by norm_num
  have e1 : ((1000 : UInt64) * word tab 3).toNat = 1000 * tab[3]!.toNat := by
    rw [toNat_mul (by rw [c, w3]; omega), c, w3]
  have e2 : (solarIn tab xs).toNat = 1000 * tab[3]!.toNat * xs[6]!.toNat := by
    unfold solarIn
    rw [toNat_mul (by rw [e1, w6]; exact lt_of_le_of_lt hb (by norm_num)), e1, w6]
  rw [e2]
  exact ⟨rfl, hb⟩

/-- Joule heating at a current up to `2 ^ 14` A and the resistance bound, in words. -/
theorem joule_eq (hs : LineValid tab) {i : UInt64} (hi : i.toNat ≤ 2 ^ 14) :
    (i * i * word tab 2).toNat = i.toNat ^ 2 * tab[2]!.toNat ∧
      i.toNat ^ 2 * tab[2]!.toNat ≤ 2 ^ 48 := by
  have h2 := hs.resMax
  have w2 : (word tab 2).toNat = tab[2]!.toNat := rfl
  have hii : i.toNat * i.toNat ≤ 2 ^ 28 := by
    calc _ ≤ 2 ^ 14 * 2 ^ 14 := Nat.mul_le_mul hi hi
      _ = 2 ^ 28 := by norm_num
  have hb : i.toNat * i.toNat * tab[2]!.toNat ≤ 2 ^ 48 := by
    calc _ ≤ 2 ^ 28 * 2 ^ 20 := Nat.mul_le_mul hii h2
      _ = 2 ^ 48 := by norm_num
  have e1 : (i * i).toNat = i.toNat * i.toNat := toNat_mul (lt_of_le_of_lt hii (by norm_num))
  have e2 : (i * i * word tab 2).toNat = i.toNat * i.toNat * tab[2]!.toNat := by
    rw [toNat_mul (by rw [e1, w2]; exact lt_of_le_of_lt hb (by norm_num)), e1, w2]
  rw [e2, Nat.pow_two]
  exact ⟨rfl, hb⟩

theorem passes_iff (hs : LineValid tab) (hv : InputValid tab xs) {i : UInt64}
    (hi : i.toNat ≤ 2 ^ 14) :
    passes tab (solarIn tab xs) (heatOut tab xs) i = true ↔
      Passes (profileOf tab (lineOf xs)) (snapshotOf xs) i.toNat := by
  obtain ⟨hj, hjb⟩ := joule_eq hs hi
  obtain ⟨hsol, hsolb⟩ := solarIn_eq hs hv
  obtain ⟨hout, _⟩ := heatOut_eq hs hv
  have hsum : i.toNat ^ 2 * tab[2]!.toNat + (solarIn tab xs).toNat < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.add_le_add hjb hsolb) (by norm_num)
  have hadd : (i * i * word tab 2 + solarIn tab xs).toNat =
      i.toNat ^ 2 * tab[2]!.toNat + (solarIn tab xs).toNat := by
    rw [toNat_add (by rw [hj]; exact hsum), hj]
  unfold passes Passes
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hadd, hsol, hout]
  rfl

/-- A current at most one that passes the steady-state test also passes it. -/
theorem passes_mono {p : Profile} {q : Snapshot} {i j : ℕ} (h : Passes p q i) (hj : j ≤ i) :
    Passes p q j := by
  unfold Passes at *
  have : j ^ 2 * p.resMax ≤ i ^ 2 * p.resMax :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hj 2)
  omega

/-! ### The bisection -/

/-- The bisection's invariant after `k` steps: the first component passes, the second is `2 ^ 14`
or fails, and they lie at most `2 ^ (14 - k)` apart. -/
abbrev SearchInv (P : ℕ → Prop) (k : ℕ) (s : UInt64 × UInt64) : Prop :=
  s.1.toNat < s.2.toNat ∧ s.2.toNat ≤ 2 ^ 14 ∧ P s.1.toNat ∧
    (s.2.toNat = 2 ^ 14 ∨ ¬ P s.2.toNat) ∧ s.2.toNat - s.1.toNat ≤ 2 ^ (14 - k)

theorem mid_toNat {a b : UInt64} (ha : a.toNat ≤ 2 ^ 14) (hb : b.toNat ≤ 2 ^ 14) :
    ((a + b) / 2).toNat = (a.toNat + b.toNat) / 2 := by
  rw [UInt64.toNat_div, toNat_add (by omega)]
  rfl

theorem search_step (f : UInt64 → Bool) (P : ℕ → Prop)
    (hf : ∀ i : UInt64, i.toNat ≤ 2 ^ 14 → (f i = true ↔ P i.toNat)) {k : ℕ} (hk : k < 14)
    {s : UInt64 × UInt64} (h : SearchInv P k s) :
    SearchInv P (k + 1) (if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
      else (s.1, (s.1 + s.2) / 2)) := by
  obtain ⟨hlt, hle, hp, hq, hg⟩ := h
  have hm := mid_toNat (a := s.1) (b := s.2) (by omega) hle
  have hpow : 2 ^ (14 - k) = 2 * 2 ^ (14 - (k + 1)) := by
    rw [show 14 - k = 14 - (k + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  unfold SearchInv
  generalize 2 ^ (14 - (k + 1)) = E at hpow ⊢
  split_ifs with hf'
  · have hpm := (hf _ (by omega)).mp hf'
    exact ⟨by dsimp only; omega, hle, hpm, hq, by dsimp only; omega⟩
  · have hnm : ¬ P ((s.1 + s.2) / 2).toNat := fun hpm => hf' ((hf _ (by omega)).mpr hpm)
    have hlo : s.1.toNat < ((s.1 + s.2) / 2).toNat := by
      by_contra hc
      have : ((s.1 + s.2) / 2).toNat = s.1.toNat := by omega
      exact hnm (this ▸ hp)
    exact ⟨hlo, by dsimp only; omega, hp, Or.inr hnm, by dsimp only; omega⟩

/-- The bisection from `(0, 2 ^ 14)` returns a value below `2 ^ 14` that passes, whose successor
is `2 ^ 14` or fails. -/
theorem bisect_spec (f : UInt64 → Bool) (P : ℕ → Prop)
    (hf : ∀ i : UInt64, i.toNat ≤ 2 ^ 14 → (f i = true ↔ P i.toNat)) (h0 : P 0) :
    P (LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
        if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2) else (s.1, (s.1 + s.2) / 2)).1.toNat ∧
      (LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
        if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
        else (s.1, (s.1 + s.2) / 2)).1.toNat + 1 ≤ 2 ^ 14 ∧
      ((LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
        if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
        else (s.1, (s.1 + s.2) / 2)).1.toNat + 1 = 2 ^ 14 ∨
        ¬ P ((LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
          if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
          else (s.1, (s.1 + s.2) / 2)).1.toNat + 1)) := by
  have h := loop_induction (n := 14) (P := SearchInv P) (init := ((0 : UInt64), currentBound))
    (f := fun _ s => if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
      else (s.1, (s.1 + s.2) / 2))
    ⟨by decide, by decide, by simpa using h0, Or.inl (by decide), by decide⟩
    (fun k s hk hs => search_step f P hf (by simpa using hk) hs)
  have h14 : (14 : UInt64).toNat = 14 := rfl
  rw [h14] at h
  obtain ⟨hlt, hle, hp, hq, hg⟩ := h
  have hgap : (LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
      if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
      else (s.1, (s.1 + s.2) / 2)).2.toNat =
      (LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
        if f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
        else (s.1, (s.1 + s.2) / 2)).1.toNat + 1 := by
    simp only [Nat.sub_self, Nat.pow_zero] at hg
    omega
  rw [hgap] at hq hle
  exact ⟨hp, hle, hq⟩

/-! ### The steady-state rating -/

theorem search_spec (hs : LineValid tab) (hv : InputValid tab xs)
    (h0 : Passes (profileOf tab (lineOf xs)) (snapshotOf xs) 0) :
    Passes (profileOf tab (lineOf xs)) (snapshotOf xs)
        (search tab (solarIn tab xs) (heatOut tab xs)).toNat ∧
      (search tab (solarIn tab xs) (heatOut tab xs)).toNat + 1 ≤ 2 ^ 14 ∧
      ((search tab (solarIn tab xs) (heatOut tab xs)).toNat + 1 = 2 ^ 14 ∨
        ¬ Passes (profileOf tab (lineOf xs)) (snapshotOf xs)
          ((search tab (solarIn tab xs) (heatOut tab xs)).toNat + 1)) :=
  bisect_spec (passes tab (solarIn tab xs) (heatOut tab xs)) _
    (fun _ hi => passes_iff hs hv hi) h0

theorem size_eq {xs : Array UInt64} {n : UInt64} (h : ¬ (xs.size.toUInt64 != n) = true) :
    xs.size.toUInt64 = n := by
  simpa using h

/-- The checks before the steady-state test pass on a valid input of the right length whose
conductor bound is at most `T_max`. -/
theorem checks_pass (hv : InputValid tab xs) :
    word xs 0 = 3 ∧ rangeOk xs = true ∧ word xs 9 < word tab 9 ∧ word xs 3 ≤ word xs 4 ∧
      ambientOk tab xs = true :=
  ⟨hv.version, rangeOk_of hv, UInt64.lt_iff_toNat_lt.mpr hv.line,
    UInt64.le_iff_toNat_le.mpr hv.ambOrder, ambientOk_of hv⟩

theorem rateWith_eq (h1 : xs.size.toUInt64 = 10) (hv : InputValid tab xs)
    (hhot : xs[2]!.toNat ≤ tab[1]!.toNat)
    (hp : passes tab (solarIn tab xs) (heatOut tab xs) 0 = true) :
    rateWith tab xs =
      ⟨.accepted, search tab (solarIn tab xs) (heatOut tab xs), word xs 1 + word tab 6⟩ := by
  obtain ⟨h0, hr, hl, ho, ha⟩ := checks_pass hv
  have ht : word xs 2 ≤ word tab 1 := UInt64.le_iff_toNat_le.mpr hhot
  unfold rateWith
  simp [h1, h0, hr, hl, ho, ha, ht, hp]

/-- The authorizer returns a rating exactly when the input is valid, the conductor's bound is at
most `T_max`, and current 0 passes the steady-state test under the profile of the line that the
input names. -/
theorem rateWith_iff (hs : LineValid tab) : (rateWith tab xs).status = .accepted ↔
    xs.size.toUInt64 = 10 ∧ InputValid tab xs ∧
      (snapshotOf xs).tempHigh ≤ (profileOf tab (lineOf xs)).tMax ∧
      Passes (profileOf tab (lineOf xs)) (snapshotOf xs) 0 := by
  constructor
  · intro h
    unfold rateWith at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp only [reject, reduceCtorEq] at h
    have hv : InputValid tab xs := inputValid_of (by simpa [word_eq] using h2)
      (by simpa using h3) (by simpa [word_eq, UInt64.lt_iff_toNat_lt] using h4)
      (by simpa [word_eq, UInt64.le_iff_toNat_le] using h5) (by simpa using h6)
    refine ⟨size_eq h1, hv, ?_, ?_⟩
    · have : word xs 2 ≤ word tab 1 := by simpa using h7
      exact UInt64.le_iff_toNat_le.mp this
    · have := (passes_iff hs hv (i := 0) (by decide)).mp (by simpa using h8)
      exact this
  · rintro ⟨h1, hv, hhot, h0⟩
    rw [rateWith_eq h1 hv hhot ((passes_iff hs hv (i := 0) (by decide)).mpr h0)]

/-- An accepted rating passes the steady-state test, lies below `2 ^ 14` A, and is at least every
current below `2 ^ 14` A that passes, and the rating expires at the end of the window. -/
theorem rateWith_rating (hs : LineValid tab) (h : (rateWith tab xs).status = .accepted) :
    Passes (profileOf tab (lineOf xs)) (snapshotOf xs) (rateWith tab xs).rating.toNat ∧
      (rateWith tab xs).rating.toNat < 2 ^ 14 ∧
      (∀ i < 2 ^ 14, Passes (profileOf tab (lineOf xs)) (snapshotOf xs) i →
        i ≤ (rateWith tab xs).rating.toNat) ∧
      (rateWith tab xs).expiry.toNat =
        (snapshotOf xs).time + (profileOf tab (lineOf xs)).window := by
  obtain ⟨h1, hv, hhot, h0⟩ := (rateWith_iff hs).mp h
  rw [rateWith_eq h1 hv hhot ((passes_iff hs hv (i := 0) (by decide)).mpr h0)]
  dsimp only
  obtain ⟨hpass, hlt, hmax⟩ := search_spec hs hv h0
  refine ⟨hpass, by omega, ?_, ?_⟩
  · intro i hi hpi
    by_contra hc
    rcases hmax with he | hn
    · omega
    · exact hn (passes_mono hpi (by omega))
  · have ht := hv.time
    have hw := hs.window
    have w1 : (word xs 1).toNat = xs[1]!.toNat := rfl
    have w6 : (word tab 6).toNat = tab[6]!.toNat := rfl
    show (word xs 1 + word tab 6).toNat = xs[1]!.toNat + tab[6]!.toNat
    rw [toNat_add (by rw [w1, w6]; omega), w1, w6]

/-- Every trajectory that meets the model's premises until `t` under the profile of the line that
the input names and carries at most an accepted rating stays at or below `T_max` at every time
from the snapshot's time to `t`. -/
theorem rateWith_sound (hs : LineValid tab) (h : (rateWith tab xs).status = .accepted)
    {x : Trajectory} {t : ℝ} (hx : x.ModelUntil (profileOf tab (lineOf xs)) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (rateWith tab xs).rating.toNat t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf tab (lineOf xs)).tMax := by
  obtain ⟨_, hv, hhot, _⟩ := (rateWith_iff hs).mp h
  obtain ⟨hpass, _, _, _⟩ := rateWith_rating hs h
  exact steady_safe hpass hhot hv.ambRange hx hI

/-- For a valid table and a valid input, some trajectory meets the short-term premises until every
time `t` and carries no current. -/
theorem inputValid_admits (hs : LineValid tab) (hv : InputValid tab xs) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil (profileOf tab (lineOf xs)) (snapshotOf xs) t ∧
      ∀ i, x.Carries (snapshotOf xs) i t :=
  admitted_exists hv.ambOrder
    (lt_of_le_of_lt hv.ambRange.2
      (show (profileOf tab (lineOf xs)).ambMax < (profileOf tab (lineOf xs)).tMax from
        hs.ambBelow)) hs.coeff t

/-- When every entry below 50 cm/s has the angle 0, the cooling coefficient of each line's profile
at a wind speed bound below 50 cm/s does not depend on the attack angle bound. -/
theorem lowWind_of
    (htab : ∀ j < tab[8]!.toNat, tab[10 + 3 * j]!.toNat < 50 → tab[11 + 3 * j]!.toNat = 0)
    {v : ℕ} (hv : v < 50) (k φ : ℕ) :
    Spec.coolCoeff (profileOf tab k) v φ = Spec.coolCoeff (profileOf tab k) v 0 :=
  coolCoeff_angle_zero (fun j hj hs => htab j hj (lt_of_le_of_lt hs hv)) φ

/-! ### The short-term duration -/

theorem heat_eq (hs : LineValid tab) (hv : InputValid tab xs) {i : UInt64}
    (hi : i.toNat ≤ 2 ^ 14) :
    (i * i * word tab 2 + solarIn tab xs).toNat =
      i.toNat ^ 2 * (profileOf tab (lineOf xs)).resMax +
        solarHigh (profileOf tab (lineOf xs)) (snapshotOf xs) ∧
      (i * i * word tab 2 + solarIn tab xs).toNat ≤ 2 ^ 49 := by
  obtain ⟨hj, hjb⟩ := joule_eq hs hi
  obtain ⟨hsol, hsolb⟩ := solarIn_eq hs hv
  rw [toNat_add (by rw [hj, hsol]; omega), hj, hsol]
  exact ⟨rfl, by omega⟩

theorem budget_eq (hs : LineValid tab) (hv : InputValid tab xs)
    (hhot : xs[2]!.toNat ≤ tab[1]!.toNat) :
    (word tab 7 * (word tab 1 - max (word xs 2) (word xs 4))).toNat =
      (profileOf tab (lineOf xs)).capMin *
        ((profileOf tab (lineOf xs)).tMax - start (snapshotOf xs)) := by
  have h7 := hs.capMin
  have h1 := hs.tMax
  have h45 := hs.ambBelow
  have ha : xs[4]!.toNat ≤ tab[5]!.toNat := hv.ambRange.2
  have w1 : (word tab 1).toNat = tab[1]!.toNat := rfl
  have w2 : (word xs 2).toNat = xs[2]!.toNat := rfl
  have w4 : (word xs 4).toNat = xs[4]!.toNat := rfl
  have w7 : (word tab 7).toNat = tab[7]!.toNat := rfl
  have hsub : (word tab 1 - max (word xs 2) (word xs 4)).toNat =
      tab[1]!.toNat - max xs[2]!.toNat xs[4]!.toNat := by
    rw [toNat_sub (by rw [toNat_max, w1, w2, w4]; omega), toNat_max, w1, w2, w4]
  have hb : tab[7]!.toNat * (tab[1]!.toNat - max xs[2]!.toNat xs[4]!.toNat) ≤ 2 ^ 52 := by
    calc _ ≤ 2 ^ 36 * 2 ^ 16 := Nat.mul_le_mul h7 (by omega)
      _ = 2 ^ 52 := by norm_num
  rw [toNat_mul (by rw [w7, hsub]; exact lt_of_le_of_lt hb (by norm_num)), w7, hsub]
  rfl

/-- The duration passes the short-term test, lies within the window, and is at least every
duration within the window that passes. -/
theorem duration_spec (hs : LineValid tab) (hv : InputValid tab xs)
    (hhot : xs[2]!.toNat ≤ tab[1]!.toNat) {i : UInt64} (hi : i.toNat ≤ 2 ^ 14) :
    ShortOk (profileOf tab (lineOf xs)) (snapshotOf xs) i.toNat (duration tab xs i).toNat ∧
      (duration tab xs i).toNat ≤ (profileOf tab (lineOf xs)).window ∧
      ∀ e ≤ (profileOf tab (lineOf xs)).window,
        ShortOk (profileOf tab (lineOf xs)) (snapshotOf xs) i.toNat e →
          e ≤ (duration tab xs i).toNat := by
  obtain ⟨hheat, _⟩ := heat_eq hs hv hi
  have hbud := budget_eq hs hv hhot
  have hw : (word tab 6).toNat = (profileOf tab (lineOf xs)).window := rfl
  unfold duration ShortOk
  dsimp only
  generalize hH : i * i * word tab 2 + solarIn tab xs = H at hheat
  generalize hB : word tab 7 * (word tab 1 - max (word xs 2) (word xs 4)) = B at hbud
  split_ifs with hb0 hh0
  · have hB0 : B.toNat = 0 := by simpa using congrArg UInt64.toNat (eq_of_beq hb0)
    refine ⟨Or.inl rfl, by simp, fun e _ he => ?_⟩
    rcases he with he | he
    · omega
    · rw [← hbud, hB0] at he
      exact absurd he (Nat.not_lt_zero _)
  · have hH0 : H.toNat = 0 := by simpa using congrArg UInt64.toNat (eq_of_beq hh0)
    have hB0 : B.toNat ≠ 0 := fun h0 => hb0 (by
      have : B = 0 := UInt64.toNat_inj.mp (by simpa using h0)
      simp [this])
    refine ⟨Or.inr ?_, by rw [hw], fun e he _ => by rw [hw]; exact he⟩
    rw [← hheat, ← hbud, hH0, Nat.zero_mul]
    omega
  · have hH0 : H.toNat ≠ 0 := fun h0 => hh0 (by
      have : H = 0 := UInt64.toNat_inj.mp (by simpa using h0)
      simp [this])
    have hB0 : B.toNat ≠ 0 := fun h0 => hb0 (by
      have : B = 0 := UInt64.toNat_inj.mp (by simpa using h0)
      simp [this])
    have hsub : (B - 1).toNat = B.toNat - 1 := toNat_sub (by simp; omega)
    rw [toNat_min, UInt64.toNat_div, hsub, hw]
    refine ⟨Or.inr ?_, Nat.min_le_left _ _, fun e he hok => ?_⟩
    · rw [← hheat, ← hbud]
      have h1 : min (profileOf tab (lineOf xs)).window ((B.toNat - 1) / H.toNat) * H.toNat ≤
          (B.toNat - 1) / H.toNat * H.toNat :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      have h2 : (B.toNat - 1) / H.toNat * H.toNat ≤ B.toNat - 1 := Nat.div_mul_le_self _ _
      rw [Nat.mul_comm]
      omega
    · rcases hok with h0 | hlt
      · rw [h0]
        exact Nat.zero_le _
      · rw [← hheat, ← hbud] at hlt
        have : e ≤ (B.toNat - 1) / H.toNat :=
          (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hH0)).mpr (by rw [Nat.mul_comm]; omega)
        exact Nat.le_min.mpr ⟨he, this⟩

theorem shortWith_eq (h1 : xs.size.toUInt64 = 11) (hv : InputValid tab xs)
    (hc : word xs 10 < currentBound) (hhot : xs[2]!.toNat ≤ tab[1]!.toNat) :
    shortWith tab xs =
      ⟨.accepted, duration tab xs (word xs 10), word xs 1 + duration tab xs (word xs 10)⟩ := by
  obtain ⟨h0, hr, hl, ho, ha⟩ := checks_pass hv
  have ht : word xs 2 ≤ word tab 1 := UInt64.le_iff_toNat_le.mpr hhot
  unfold shortWith
  simp [h1, h0, hr, hl, ho, ha, ht, hc]

/-- The short-term rule returns a duration exactly when the input of eleven words is valid, the
proposed current lies below `2 ^ 14` A, and the conductor's bound is at most `T_max`. -/
theorem shortWith_iff : (shortWith tab xs).status = .accepted ↔
    xs.size.toUInt64 = 11 ∧ InputValid tab xs ∧ currentOf xs < 2 ^ 14 ∧
      (snapshotOf xs).tempHigh ≤ (profileOf tab (lineOf xs)).tMax := by
  have hcb : ∀ w : UInt64, w < currentBound ↔ w.toNat < 2 ^ 14 := fun w => UInt64.lt_iff_toNat_lt
  constructor
  · intro h
    unfold shortWith at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;> simp only [rejectShort, reduceCtorEq] at h
    have hr : rangeOk xs = true ∧ word xs 10 < currentBound := by simpa using h3
    have hv : InputValid tab xs := inputValid_of (by simpa [word_eq] using h2) hr.1
      (by simpa [word_eq, UInt64.lt_iff_toNat_lt] using h4)
      (by simpa [word_eq, UInt64.le_iff_toNat_le] using h5) (by simpa using h6)
    refine ⟨size_eq h1, hv, (hcb _).mp hr.2, ?_⟩
    have : word xs 2 ≤ word tab 1 := by simpa using h7
    exact UInt64.le_iff_toNat_le.mp this
  · rintro ⟨h1, hv, hc, hhot⟩
    rw [shortWith_eq h1 hv ((hcb _).mpr hc) hhot]

/-- An accepted duration passes the short-term test for the proposed current, lies within the
window, is at least every duration within the window that passes, and ends at the snapshot's time
plus the duration. -/
theorem shortWith_duration (hs : LineValid tab) (h : (shortWith tab xs).status = .accepted) :
    ShortOk (profileOf tab (lineOf xs)) (snapshotOf xs) (currentOf xs)
        (shortWith tab xs).duration.toNat ∧
      (shortWith tab xs).duration.toNat ≤ (profileOf tab (lineOf xs)).window ∧
      (∀ e ≤ (profileOf tab (lineOf xs)).window,
        ShortOk (profileOf tab (lineOf xs)) (snapshotOf xs) (currentOf xs) e →
          e ≤ (shortWith tab xs).duration.toNat) ∧
      (shortWith tab xs).ends.toNat =
        (snapshotOf xs).time + (shortWith tab xs).duration.toNat := by
  obtain ⟨h1, hv, hc, hhot⟩ := shortWith_iff.mp h
  have hc' : word xs 10 < currentBound := UInt64.lt_iff_toNat_lt.mpr hc
  rw [shortWith_eq h1 hv hc' hhot]
  have hi : (word xs 10).toNat ≤ 2 ^ 14 := by
    have : (word xs 10).toNat = currentOf xs := rfl
    omega
  obtain ⟨hok, hle, hmax⟩ := duration_spec hs hv hhot hi
  refine ⟨hok, hle, hmax, ?_⟩
  have ht := hv.time
  have hw := hs.window
  have w1 : (word xs 1).toNat = xs[1]!.toNat := rfl
  have hd : (duration tab xs (word xs 10)).toNat ≤ tab[6]!.toNat := hle
  show (word xs 1 + duration tab xs (word xs 10)).toNat =
    xs[1]!.toNat + (duration tab xs (word xs 10)).toNat
  rw [toNat_add (by rw [w1]; omega), w1]

/-- Every trajectory that meets the short-term premises until `t`, no later than the end of an
accepted duration, and carries at most the proposed current stays at or below `T_max` at every
time from the snapshot's time to `t`. -/
theorem shortWith_sound (hs : LineValid tab) (h : (shortWith tab xs).status = .accepted)
    {x : Trajectory} {t : ℝ}
    (ht : t ≤ (snapshotOf xs).time + (shortWith tab xs).duration.toNat)
    (hx : x.ShortUntil (profileOf tab (lineOf xs)) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (currentOf xs) t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf tab (lineOf xs)).tMax := by
  obtain ⟨_, hv, _, hhot⟩ := shortWith_iff.mp h
  obtain ⟨hok, _, _, _⟩ := shortWith_duration hs h
  exact short_safe hok hhot hv.ambRange (by exact_mod_cast ht) hx hI

end Demos.LineRating.Rate
