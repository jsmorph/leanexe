module

public import Demos.LineRating.AssessRule
public import Demos.LineRating.NetworkRamp
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-! The combined assessment under the test lines, the WSCC grid, and its conversion rule.
`assess_lines` states each line's result and the check's result as the results of `rate` on the
line's input and of `checkWscc` on the check's input that the assessment builds, and
`checkInput_box` states that input's box and limits.  `assess_iff` states when the assessment
accepts, and `assess_length`, `assess_version`, `assess_rating`, `assess_index`,
`assess_saturated`, and `assess_check_rejected` what each rejection reports.  `power_lt_iff`
states that a power below the margin means a rating of 0 A, `fault_limit` that a line with a
fault has limit 0, and `assess_zero_limit` that an accepted check gives a line with limit 0 no
flow in the table's model.  `assess_limit_premise` proves, from the
conversion, the premise on the limits of `network_wscc_safe` and `network_wscc_ramp_safe` for the
factor `kappa`, and `kappa_bound` states that a line's current is at most `kappa` times its real
power at a voltage and a power factor at or above the conversion's bounds.  `assess_safe` and
`assess_ramp_safe` restate `network_wscc_safe` and `network_wscc_ramp_safe` for accepted
assessments, with the premises on the ratings, the line indices, and the limits discharged. -/

set_option autoImplicit false

namespace Demos.LineRating.Assess

open Set (Icc)
open _root_.Demos.LineRating.Network (wscc checkWscc)
open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open _root_.Demos.LineRating.Network.DC _root_.Demos.LineRating.Network.Wscc
open _root_.Demos.LineRating.Network.Ramp
open Demos.LineRating.Spec (Trajectory)

/-- Line `l`'s rating input in the assessment's input `xs`, input words `1 + 10 l` to
`10 + 10 l`. -/
def snapshot (xs : Array UInt64) (l : ℕ) : Array UInt64 := snapshotAt xs (UInt64.ofNat l)

/-- The power in kW of a rating of `r` A under the WSCC grid's rule, `⌊215,718,267 r / 10⁶⌋`. -/
def power (r : ℕ) : ℕ := r * 215718267 / 1000000

/-- The network check's input that the assessment of `xs` builds: the box of input words 61 to
76, each line's limit, and the transformers' limits. -/
def checkInput (xs : Array UInt64) : Array UInt64 :=
  checkInputOf wsccRule xs (lineResult line wsccRule xs 0).limit
    (lineResult line wsccRule xs 1).limit (lineResult line wsccRule xs 2).limit
    (lineResult line wsccRule xs 3).limit (lineResult line wsccRule xs 4).limit
    (lineResult line wsccRule xs 5).limit

/-- The result of line `l` in an assessment, for `l` from 0 to 5. -/
def lineAt (a : Assessment) : ℕ → LineResult
  | 0 => a.line0
  | 1 => a.line1
  | 2 => a.line2
  | 3 => a.line3
  | 4 => a.line4
  | _ => a.line5

/-- The factor, A per kW, that bounds the current of a three-phase line by its real power at a
line-to-line voltage of at least 0.95 · 138 kV and a power factor of at least 0.95. -/
noncomputable def kappa : ℝ := 1 / (Real.sqrt 3 * (0.95 * 138) * 0.95)

/-! ### Words of the assessment -/

open LeanExe.Dialect (build_get build_size)

theorem snapshot_get (xs : Array UInt64) {l j : ℕ} (hl : l < 6) (hj : j < 10) :
    (snapshot xs l)[j]! = xs[1 + 10 * l + j]! := by
  unfold snapshot snapshotAt
  rw [build_get (by simpa using hj)]
  show xs[(1 + 10 * UInt64.ofNat l + UInt64.ofNat j).toNat]! = _
  have c1 : (1 : UInt64).toNat = 1 := rfl
  have c10 : (10 : UInt64).toNat = 10 := rfl
  congr 1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', c1, c10]
  omega

theorem lineOf_snapshot (xs : Array UInt64) {l : ℕ} (hl : l < 6) :
    LineRating.Words.lineOf (snapshot xs l) = xs[10 + 10 * l]!.toNat := by
  unfold LineRating.Words.lineOf
  rw [snapshot_get xs hl (by norm_num : 9 < 10)]
  have e : 1 + 10 * l + 9 = 10 + 10 * l := by omega
  rw [e]

theorem index_word (xs : Array UInt64) {l : ℕ} (hl : l < 6) :
    (word xs (10 + 10 * UInt64.ofNat l) == UInt64.ofNat l) =
      decide (LineRating.Words.lineOf (snapshot xs l) = l) := by
  rw [lineOf_snapshot xs hl]
  have c10 : (10 : UInt64).toNat = 10 := rfl
  have hl' : (UInt64.ofNat l).toNat = l := UInt64.toNat_ofNat_of_lt' (by
    show l < 2 ^ 64
    omega)
  have e : (10 + 10 * UInt64.ofNat l).toNat = 10 + 10 * l := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, hl', c10]
    omega
  show (xs[(10 + 10 * UInt64.ofNat l).toNat]! == UInt64.ofNat l) = _
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    rw [h, hl']
  · intro h
    apply UInt64.toNat_inj.mp
    rw [h, hl']

theorem rate_cases (ys : Array UInt64) :
    (rate ys).status = .accepted ∨ (rate ys).rating = 0 := by
  unfold rate rateWith
  dsimp only
  split_ifs <;> simp [reject]

theorem rate_rejected {ys : Array UInt64} (h : (rate ys).status ≠ .accepted) :
    (rate ys).rating = 0 :=
  (rate_cases ys).resolve_left h

theorem rating_lt (ys : Array UInt64) : (rate ys).rating.toNat < 2 ^ 14 := by
  by_cases h : (rate ys).status = .accepted
  · exact (LineRating.Theorems.rate_rating h).2.1
  · rw [rate_rejected h]
    decide

theorem ratedPower_toNat {r : UInt64} (hr : r.toNat < 2 ^ 14) :
    (ratedPower wsccRule r).toNat = power r.toNat := by
  have h1 : word wsccRule 1 = 215718267 := rfl
  unfold ratedPower power
  rw [h1, UInt64.toNat_div, UInt64.toNat_mul]
  have : (215718267 : UInt64).toNat = 215718267 := rfl
  have : (1000000 : UInt64).toNat = 1000000 := rfl
  simp only [*]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem convertLimit_toNat {r : UInt64} (hr : r.toNat < 2 ^ 14) :
    (convertLimit wsccRule r).toNat = power r.toNat - 68 := by
  have h2 : word wsccRule 2 = 68 := rfl
  unfold convertLimit
  rw [h2]
  split_ifs with h
  · rw [UInt64.lt_iff_toNat_lt, ratedPower_toNat hr] at h
    have : (68 : UInt64).toNat = 68 := rfl
    simp only [this] at h
    show (0 : UInt64).toNat = _
    simp only [UInt64.toNat_zero]
    omega
  · have hle : (68 : UInt64) ≤ ratedPower wsccRule r := by
      rw [UInt64.le_iff_toNat_le]
      rw [UInt64.lt_iff_toNat_lt] at h
      omega
    rw [UInt64.toNat_sub_of_le _ _ hle, ratedPower_toNat hr]
    rfl

/-- Line `l`'s limit in the check's input. -/
theorem lineResult_limit (xs : Array UInt64) {l : ℕ} (hl : l < 6) :
    (lineResult line wsccRule xs (UInt64.ofNat l)).limit.toNat =
      if LineRating.Words.lineOf (snapshot xs l) = l then
        power (rate (snapshot xs l)).rating.toNat - 68
      else 0 := by
  unfold lineResult
  dsimp only
  rw [index_word xs hl]
  by_cases h : LineRating.Words.lineOf (snapshot xs l) = l
  · simp only [h, decide_true, ↓reduceIte]
    exact convertLimit_toNat (rating_lt _)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem checkInput_low (xs : Array UInt64) {k : ℕ} (hk : k < 8) :
    (checkInput xs)[1 + 2 * k]! = xs[61 + 2 * k]! := by
  unfold checkInput checkInputOf
  rw [build_get (by simp; omega)]
  interval_cases k <;> rfl

theorem checkInput_high (xs : Array UInt64) {k : ℕ} (hk : k < 8) :
    (checkInput xs)[2 + 2 * k]! = xs[62 + 2 * k]! := by
  unfold checkInput checkInputOf
  rw [build_get (by simp; omega)]
  interval_cases k <;> rfl

theorem checkInput_limit (xs : Array UInt64) {l : ℕ} (hl : l < 6) :
    (checkInput xs)[17 + l]! = (lineResult line wsccRule xs (UInt64.ofNat l)).limit := by
  unfold checkInput checkInputOf
  rw [build_get (by simp; omega)]
  interval_cases l <;> rfl

theorem checkInput_transformers (xs : Array UInt64) :
    (checkInput xs)[23]! = 237500 ∧ (checkInput xs)[24]! = 427500 ∧
      (checkInput xs)[25]! = 308750 := by
  unfold checkInput checkInputOf
  refine ⟨?_, ?_, ?_⟩ <;> rw [build_get (by decide)] <;> rfl

/-- A line whose current `i` A, voltage `v` kV, power factor `pf`, and real power `f` kW satisfy
`|i| √3 v pf ≤ |f|`, at a voltage of at least 0.95 · 138 kV and a power factor of at least 0.95,
carries at most `kappa` times the magnitude of its real power. -/
theorem kappa_bound {i f v pf : ℝ} (hv : 0.95 * 138 ≤ v) (hpf : 0.95 ≤ pf)
    (h : |i| * (Real.sqrt 3 * v * pf) ≤ |f|) : |i| ≤ kappa * |f| := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hD : 0 < Real.sqrt 3 * (0.95 * 138) * 0.95 := by positivity
  have hvp : (0.95 * 138 : ℝ) * 0.95 ≤ v * pf := by nlinarith
  have hge : Real.sqrt 3 * (0.95 * 138) * 0.95 ≤ Real.sqrt 3 * v * pf := by nlinarith
  have h1 : |i| * (Real.sqrt 3 * (0.95 * 138) * 0.95) ≤ |f| :=
    le_trans (mul_le_mul_of_nonneg_left hge (abs_nonneg i)) h
  unfold kappa
  rw [one_div_mul_eq_div, le_div_iff₀ hD]
  exact h1

/-- A rating's power is below the margin of 68 kW exactly when the rating is 0 A. -/
theorem power_lt_iff {r : ℕ} : power r < 68 ↔ r = 0 := by
  unfold power
  omega

/-- Line `l` has a fault in the assessment of `xs`: its rating is rejected, its input names
another line, or its power is below 68 kW, that is, its rating is 0 A. -/
def Fault (xs : Array UInt64) (l : ℕ) : Prop :=
  (rate (snapshot xs l)).status ≠ .accepted ∨ LineRating.Words.lineOf (snapshot xs l) ≠ l ∨
    power (rate (snapshot xs l)).rating.toNat < 68

/-- The fault word of line `l`. -/
abbrev fw (xs : Array UInt64) (l : ℕ) : UInt64 :=
  faultOf wsccRule xs (UInt64.ofNat l) (lineResult line wsccRule xs (UInt64.ofNat l))

theorem ratedPower_lt (r : UInt64) (hr : r.toNat < 2 ^ 14) :
    ratedPower wsccRule r < 68 ↔ power r.toNat < 68 := by
  rw [UInt64.lt_iff_toNat_lt, ratedPower_toNat hr]
  rfl

theorem fw_spec (xs : Array UInt64) {l : ℕ} (hl : l < 6) :
    fw xs l = if (rate (snapshot xs l)).status = .accepted then
      (if LineRating.Words.lineOf (snapshot xs l) = l then
        (if power (rate (snapshot xs l)).rating.toNat < 68 then 3 else 0) else 2) else 1 := by
  have hw := index_word xs hl
  have hpl := ratedPower_lt _ (rating_lt (snapshot xs l))
  have h2 : word wsccRule 2 = 68 := rfl
  simp only [fw, faultOf, lineResult, h2, bne, hw]
  simp only [rate, snapshot] at hpl ⊢
  by_cases ha : (rateWith line (snapshotAt xs (UInt64.ofNat l))).status = .accepted <;>
    by_cases hi : LineRating.Words.lineOf (snapshotAt xs (UInt64.ofNat l)) = l <;>
    by_cases hp : power (rateWith line (snapshotAt xs (UInt64.ofNat l))).rating.toNat < 68 <;>
    simp [ha, hi, hpl, hp]

theorem fw_zero (xs : Array UInt64) {l : ℕ} (hl : l < 6) : fw xs l = 0 ↔ ¬ Fault xs l := by
  rw [fw_spec xs hl]
  unfold Fault
  by_cases ha : (rate (snapshot xs l)).status = .accepted <;>
    by_cases hi : LineRating.Words.lineOf (snapshot xs l) = l <;>
    by_cases hp : power (rate (snapshot xs l)).rating.toNat < 68 <;> simp [ha, hi, hp]

theorem faultStatus_ne (f : UInt64) :
    faultStatus f ≠ .accepted ∧ faultStatus f ≠ .length ∧ faultStatus f ≠ .version ∧
      faultStatus f ≠ .check := by
  unfold faultStatus
  split_ifs <;> simp

theorem faultStatus_rating {f : UInt64} : faultStatus f = .rating ↔ f = 1 := by
  unfold faultStatus
  split_ifs with h1 h2 <;> simp_all

theorem faultStatus_index {f : UInt64} : faultStatus f = .index ↔ f ≠ 1 ∧ f = 2 := by
  unfold faultStatus
  split_ifs with h1 h2 <;> simp_all

theorem faultStatus_saturated {f : UInt64} : faultStatus f = .saturated ↔ f ≠ 1 ∧ f ≠ 2 := by
  unfold faultStatus
  split_ifs with h1 h2 <;> simp_all

/-- The cases of the assessment's status for an input of 77 words with version 1: the least line
with a fault and its fault, or no fault and the check's result. -/
theorem status_cases {xs : Array UInt64} (hs : xs.size.toUInt64 = 77) (hv : xs[0]! = 1) :
    (∃ l < 6, (∀ m < l, fw xs m = 0) ∧ fw xs l ≠ 0 ∧
      (assess xs).status = faultStatus (fw xs l) ∧ (assess xs).line = UInt64.ofNat l) ∨
    ((∀ l < 6, fw xs l = 0) ∧
      (((assess xs).check.status = .accepted ∧ (assess xs).status = .accepted) ∨
        ((assess xs).check.status ≠ .accepted ∧ (assess xs).status = .check ∧
          (assess xs).line = (assess xs).check.line))) := by
  have h77 : (xs.size.toUInt64 != 77) = false := by simp [hs]
  have h1 : (word xs 0 != 1) = false := by simp [word, hv]
  unfold assess assessWith
  simp only [h77, h1, Bool.false_eq_true, ↓reduceIte]
  split_ifs with e0 e1 e2 e3 e4 e5 ec <;> simp only [bne_iff_ne, ne_eq, not_not] at *
  · exact Or.inl ⟨0, by omega, fun m hm => absurd hm (by omega), e0, rfl, rfl⟩
  · refine Or.inl ⟨1, by omega, fun m hm => ?_, e1, rfl, rfl⟩
    interval_cases m
    exact e0
  · refine Or.inl ⟨2, by omega, fun m hm => ?_, e2, rfl, rfl⟩
    interval_cases m
    · exact e0
    · exact e1
  · refine Or.inl ⟨3, by omega, fun m hm => ?_, e3, rfl, rfl⟩
    interval_cases m
    · exact e0
    · exact e1
    · exact e2
  · refine Or.inl ⟨4, by omega, fun m hm => ?_, e4, rfl, rfl⟩
    interval_cases m
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · refine Or.inl ⟨5, by omega, fun m hm => ?_, e5, rfl, rfl⟩
    interval_cases m
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · refine Or.inr ⟨fun l hl => ?_, Or.inl ⟨ec, by simp⟩⟩
    interval_cases l
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · refine Or.inr ⟨fun l hl => ?_, Or.inr ⟨ec, by simp, by simp⟩⟩
    interval_cases l
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5

/-- For an input of 77 words with version 1, line `l`'s result is `lineResult`'s, and the check's
result is `checkWscc` on the check's input. -/
theorem assess_parts {xs : Array UInt64} (hs : xs.size.toUInt64 = 77) (hv : xs[0]! = 1) :
    (∀ l < 6, lineAt (assess xs) l = lineResult line wsccRule xs (UInt64.ofNat l)) ∧
      (assess xs).check = Network.checkWscc (checkInput xs) := by
  have h77 : (xs.size.toUInt64 != 77) = false := by simp [hs]
  have h1 : (word xs 0 != 1) = false := by simp [word, hv]
  unfold assess assessWith
  simp only [h77, h1, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun l hl => ?_, rfl⟩
  interval_cases l <;> rfl

theorem boxOf_limit (xs : Array UInt64) (l : ℕ) :
    (boxOf wscc (checkInput xs)).limit l = (checkInput xs)[17 + l]!.toNat := by
  simp only [boxOf]
  have : wscc[2]!.toNat = 8 := rfl
  rw [this]

/-- For an input of 77 words with version 1, each line's result holds the status, rating, and
expiry of `rate` on the line's input, and its limit, which is the limit of line `l` in the
check's input.  The check's result is that of `checkWscc` on the check's input. -/
theorem assess_lines {xs : Array UInt64} (hs : xs.size.toUInt64 = 77) (hv : xs[0]! = 1) :
    (∀ l < 6, (lineAt (assess xs) l).status = (rate (snapshot xs l)).status ∧
      (lineAt (assess xs) l).rating = (rate (snapshot xs l)).rating ∧
      (lineAt (assess xs) l).expiry = (rate (snapshot xs l)).expiry ∧
      (lineAt (assess xs) l).limit.toNat = (boxOf wscc (checkInput xs)).limit l) ∧
    (assess xs).check = checkWscc (checkInput xs) := by
  obtain ⟨hl, hc⟩ := assess_parts hs hv
  refine ⟨fun l hl' => ?_, hc⟩
  rw [hl l hl', boxOf_limit, checkInput_limit xs hl']
  simp only [lineResult, rate, snapshot, and_self]

/-- The check's input holds the box of input words 61 to 76; for each line, a limit that is the
power of the line's rating less 68 kW, or 0, when its input names the line, and 0 otherwise; and
the transformers' limits 237,500 kW, 427,500 kW, and 308,750 kW. -/
theorem checkInput_box (xs : Array UInt64) :
    (∀ k < 8, (boxOf wscc (checkInput xs)).low k = signed xs[61 + 2 * k]! ∧
      (boxOf wscc (checkInput xs)).high k = signed xs[62 + 2 * k]!) ∧
    (∀ l < 6, (boxOf wscc (checkInput xs)).limit l =
      if LineRating.Words.lineOf (snapshot xs l) = l then
        power (rate (snapshot xs l)).rating.toNat - 68
      else 0) ∧
    (boxOf wscc (checkInput xs)).limit 6 = 237500 ∧
    (boxOf wscc (checkInput xs)).limit 7 = 427500 ∧
    (boxOf wscc (checkInput xs)).limit 8 = 308750 := by
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun l hl => ?_, ?_, ?_, ?_⟩
  · simp only [boxOf]
    rw [checkInput_low xs hk]
  · simp only [boxOf]
    rw [checkInput_high xs hk]
  · rw [boxOf_limit, checkInput_limit xs hl, lineResult_limit xs hl]
  · rw [boxOf_limit, (checkInput_transformers xs).1]
    rfl
  · rw [boxOf_limit, (checkInput_transformers xs).2.1]
    rfl
  · rw [boxOf_limit, (checkInput_transformers xs).2.2]
    rfl

theorem assess_bad_length {xs : Array UInt64} (hs : xs.size.toUInt64 ≠ 77) :
    (assess xs).status = .length := by
  unfold assess assessWith
  simp [hs, rejectAssess]

theorem assess_bad_version {xs : Array UInt64} (hs : xs.size.toUInt64 = 77) (hv : xs[0]! ≠ 1) :
    (assess xs).status = .version := by
  unfold assess assessWith
  simp [hs, word, hv, rejectAssess]

theorem assess_valid {xs : Array UInt64} (h1 : (assess xs).status ≠ .length)
    (h2 : (assess xs).status ≠ .version) : xs.size.toUInt64 = 77 ∧ xs[0]! = 1 := by
  have hs : xs.size.toUInt64 = 77 := by
    by_contra hs
    exact h1 (assess_bad_length hs)
  exact ⟨hs, by
    by_contra hv
    exact h2 (assess_bad_version hs hv)⟩

theorem fw_one (xs : Array UInt64) {l : ℕ} (hl : l < 6) (h : fw xs l = 1) :
    (rate (snapshot xs l)).status ≠ .accepted := by
  rw [fw_spec xs hl] at h
  intro ha
  simp only [ha, ↓reduceIte] at h
  split_ifs at h <;> simp at h

theorem fw_two (xs : Array UInt64) {l : ℕ} (hl : l < 6) (h : fw xs l = 2) :
    (rate (snapshot xs l)).status = .accepted ∧ LineRating.Words.lineOf (snapshot xs l) ≠ l := by
  rw [fw_spec xs hl] at h
  split_ifs at h with ha hi <;> simp_all

theorem fw_three (xs : Array UInt64) {l : ℕ} (hl : l < 6) (h0 : fw xs l ≠ 0) (h1 : fw xs l ≠ 1)
    (h2 : fw xs l ≠ 2) :
    (rate (snapshot xs l)).status = .accepted ∧ LineRating.Words.lineOf (snapshot xs l) = l ∧
      power (rate (snapshot xs l)).rating.toNat < 68 := by
  rw [fw_spec xs hl] at h0 h1 h2
  split_ifs at h0 h1 h2 with ha hi hp <;> simp_all

theorem ofNat_toNat_lt {l : ℕ} (hl : l < 6) : (UInt64.ofNat l).toNat = l :=
  UInt64.toNat_ofNat_of_lt' (by
    show l < 2 ^ 64
    omega)

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- The assessment accepts exactly when the input has 77 words and version 1, no line has a
fault, and the network check accepts the check's input. -/
theorem assess_iff {xs : Array UInt64} : (assess xs).status = .accepted ↔
    xs.size.toUInt64 = 77 ∧ xs[0]! = 1 ∧ (∀ l < 6, ¬ Fault xs l) ∧
      (checkWscc (checkInput xs)).status = .accepted := by
  constructor
  · intro h
    obtain ⟨hs, hv⟩ := assess_valid (by rw [h]; decide) (by rw [h]; decide)
    refine ⟨hs, hv, ?_⟩
    rcases status_cases hs hv with ⟨l, hl, -, hf, hst, -⟩ | ⟨hall, hc⟩
    · rw [hst] at h
      exact absurd h (faultStatus_ne _).1
    · refine ⟨fun l hl => (fw_zero xs hl).mp (hall l hl), ?_⟩
      rcases hc with ⟨hc, -⟩ | ⟨-, hst, -⟩
      · rw [← (assess_parts hs hv).2]
        exact hc
      · rw [hst] at h
        cases h
  · rintro ⟨hs, hv, hall, hc⟩
    rcases status_cases hs hv with ⟨l, hl, -, hf, -, -⟩ | ⟨-, hc'⟩
    · exact absurd ((fw_zero xs hl).mpr (hall l hl)) hf
    · rcases hc' with ⟨-, hst⟩ | ⟨hne, -, -⟩
      · exact hst
      · rw [(assess_parts hs hv).2] at hne
        exact absurd hc hne

/-- The assessment rejects for the length exactly when the input does not have 77 words. -/
theorem assess_length {xs : Array UInt64} :
    (assess xs).status = .length ↔ xs.size.toUInt64 ≠ 77 := by
  refine ⟨fun h => ?_, assess_bad_length⟩
  intro hs
  by_cases hv : xs[0]! = 1
  · rcases status_cases hs hv with ⟨l, -, -, -, hst, -⟩ | ⟨-, ⟨-, hst⟩ | ⟨-, hst, -⟩⟩
    · rw [hst] at h
      exact (faultStatus_ne _).2.1 h
    · rw [hst] at h
      cases h
    · rw [hst] at h
      cases h
  · rw [assess_bad_version hs hv] at h
    cases h

/-- The assessment rejects for the version exactly when the input has 77 words and a version
other than 1. -/
theorem assess_version {xs : Array UInt64} :
    (assess xs).status = .version ↔ xs.size.toUInt64 = 77 ∧ xs[0]! ≠ 1 := by
  refine ⟨fun h => ?_, fun ⟨hs, hv⟩ => assess_bad_version hs hv⟩
  have hs : xs.size.toUInt64 = 77 := by
    by_contra hs
    rw [assess_bad_length hs] at h
    cases h
  refine ⟨hs, fun hv => ?_⟩
  rcases status_cases hs hv with ⟨l, -, -, -, hst, -⟩ | ⟨-, ⟨-, hst⟩ | ⟨-, hst, -⟩⟩
  · rw [hst] at h
    exact (faultStatus_ne _).2.2.1 h
  · rw [hst] at h
    cases h
  · rw [hst] at h
    cases h

/-- An assessment that reports a rejected rating names a line below 6 whose rating is rejected,
and no lower line has a fault. -/
theorem assess_rating {xs : Array UInt64} (h : (assess xs).status = .rating) :
    (assess xs).line.toNat < 6 ∧ (∀ m < (assess xs).line.toNat, ¬ Fault xs m) ∧
      (rate (snapshot xs (assess xs).line.toNat)).status ≠ .accepted := by
  obtain ⟨hs, hv⟩ := assess_valid (by rw [h]; decide) (by rw [h]; decide)
  rcases status_cases hs hv with ⟨l, hl, hlow, hf, hst, hline⟩ | ⟨-, ⟨-, hst⟩ | ⟨-, hst, -⟩⟩
  · rw [hline, ofNat_toNat_lt hl]
    rw [hst] at h
    exact ⟨hl, fun m hm => (fw_zero xs (by omega)).mp (hlow m hm),
      fw_one xs hl (faultStatus_rating.mp h)⟩
  · rw [hst] at h
    cases h
  · rw [hst] at h
    cases h

/-- An assessment that reports an index fault names a line below 6 whose rating is accepted and
whose input names another line, and no lower line has a fault. -/
theorem assess_index {xs : Array UInt64} (h : (assess xs).status = .index) :
    (assess xs).line.toNat < 6 ∧ (∀ m < (assess xs).line.toNat, ¬ Fault xs m) ∧
      (rate (snapshot xs (assess xs).line.toNat)).status = .accepted ∧
      LineRating.Words.lineOf (snapshot xs (assess xs).line.toNat) ≠ (assess xs).line.toNat := by
  obtain ⟨hs, hv⟩ := assess_valid (by rw [h]; decide) (by rw [h]; decide)
  rcases status_cases hs hv with ⟨l, hl, hlow, hf, hst, hline⟩ | ⟨-, ⟨-, hst⟩ | ⟨-, hst, -⟩⟩
  · rw [hline, ofNat_toNat_lt hl]
    rw [hst] at h
    exact ⟨hl, fun m hm => (fw_zero xs (by omega)).mp (hlow m hm),
      fw_two xs hl (faultStatus_index.mp h).2⟩
  · rw [hst] at h
    cases h
  · rw [hst] at h
    cases h

/-- An assessment that reports a saturated line names a line below 6 whose rating is accepted and
is 0 A and whose input names it, and no lower line has a fault.  It reports that line's limit as
0. -/
theorem assess_saturated {xs : Array UInt64} (h : (assess xs).status = .saturated) :
    (assess xs).line.toNat < 6 ∧ (∀ m < (assess xs).line.toNat, ¬ Fault xs m) ∧
      (rate (snapshot xs (assess xs).line.toNat)).status = .accepted ∧
      LineRating.Words.lineOf (snapshot xs (assess xs).line.toNat) = (assess xs).line.toNat ∧
      (rate (snapshot xs (assess xs).line.toNat)).rating = 0 ∧
      (lineAt (assess xs) (assess xs).line.toNat).limit = 0 := by
  obtain ⟨hs, hv⟩ := assess_valid (by rw [h]; decide) (by rw [h]; decide)
  rcases status_cases hs hv with ⟨l, hl, hlow, hf, hst, hline⟩ | ⟨-, ⟨-, hst⟩ | ⟨-, hst, -⟩⟩
  · rw [hline, ofNat_toNat_lt hl]
    rw [hst] at h
    obtain ⟨h1, h2⟩ := faultStatus_saturated.mp h
    obtain ⟨ha, hi, hp⟩ := fw_three xs hl hf h1 h2
    have hr : (rate (snapshot xs l)).rating = 0 := by
      apply UInt64.toNat_inj.mp
      rw [power_lt_iff.mp hp]
      rfl
    refine ⟨hl, fun m hm => (fw_zero xs (by omega)).mp (hlow m hm), ha, hi, hr, ?_⟩
    apply UInt64.toNat_inj.mp
    rw [(assess_parts hs hv).1 l hl, lineResult_limit xs hl, ite_eq_left hi, hr]
    rfl
  · rw [hst] at h
    cases h
  · rw [hst] at h
    cases h

/-- An assessment that reports the check's rejection has no line with a fault, and its check,
which is `checkWscc` on the check's input, did not accept.  It names the check's line. -/
theorem assess_check_rejected {xs : Array UInt64} (h : (assess xs).status = .check) :
    (∀ l < 6, ¬ Fault xs l) ∧ (assess xs).check = checkWscc (checkInput xs) ∧
      (assess xs).check.status ≠ .accepted ∧ (assess xs).line = (assess xs).check.line := by
  obtain ⟨hs, hv⟩ := assess_valid (by rw [h]; decide) (by rw [h]; decide)
  rcases status_cases hs hv with ⟨l, hl, -, -, hst, -⟩ | ⟨hall, ⟨-, hst⟩ | ⟨hne, -, hline⟩⟩
  · rw [hst] at h
    exact absurd h (faultStatus_ne _).2.2.2
  · rw [hst] at h
    cases h
  · exact ⟨fun l hl => (fw_zero xs hl).mp (hall l hl), (assess_parts hs hv).2, hne, hline⟩

/-- A line with a fault has limit 0 in the check's input. -/
theorem fault_limit (xs : Array UInt64) :
    ∀ l < 6, Fault xs l → (boxOf wscc (checkInput xs)).limit l = 0 := by
  intro l hl hf
  rw [(checkInput_box xs).2.1 l hl]
  split_ifs with hi
  · rcases hf with ha | hi' | hp
    · rw [rate_rejected ha]
      rfl
    · exact absurd hi hi'
    · omega
  · rfl

/-- For an input of 77 words with version 1, when the check accepted the check's input, every
line whose returned limit is 0 carries no flow in the table's model for any injection vector in
the box, so the check rejects every box in which a line with a fault can carry flow. -/
theorem assess_zero_limit {xs : Array UInt64} (hs : xs.size.toUInt64 = 77) (hv : xs[0]! = 1)
    (hc : (assess xs).check.status = .accepted) :
    ∀ l < 6, (lineAt (assess xs) l).limit = 0 →
      ∀ p, InBox (gridOf wscc) (boxOf wscc (checkInput xs)) p → flow (gridOf wscc) p l = 0 := by
  intro l hl h0 p hp
  have hc' : (checkWscc (checkInput xs)).status = .accepted := by
    rw [← (assess_parts hs hv).2]
    exact hc
  have hf := checkWscc_sound hc' hp l (by omega)
  rw [← ((assess_lines hs hv).1 l hl).2.2.2, h0] at hf
  exact abs_nonpos_iff.mp (by simpa using hf)

/-- When the assessment accepts, each line's limit in the check's input plus the margin of that
input's box, times `kappa`, is at most the line's rating. -/
theorem assess_limit_premise {xs : Array UInt64} (h : (assess xs).status = .accepted) :
    ∀ l < 6, kappa * ((boxOf wscc (checkInput xs)).limit l +
      margin (gridOf wscc) (boxOf wscc (checkInput xs))) ≤
        (rate (snapshot xs l)).rating.toNat := by
  intro l hl
  obtain ⟨-, -, hall, hc⟩ := assess_iff.mp h
  have hnf := hall l hl
  unfold Fault at hnf
  push Not at hnf
  obtain ⟨-, hi, hp⟩ := hnf
  have hm := wscc_margin_le (checkWscc_iff.mp hc).2.1
  rw [(checkInput_box xs).2.1 l hl, ite_eq_left hi]
  set r := (rate (snapshot xs l)).rating.toNat
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hD : 0 < Real.sqrt 3 * (0.95 * 138) * 0.95 := by positivity
  have hF : (215718267 / 124545000 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (215718267 / 124545000 : ℝ) = Real.sqrt ((215718267 / 124545000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpow : ((power r : ℕ) : ℝ) ≤ (r : ℝ) * 215718267 / 1000000 := by
    unfold power
    have := Nat.cast_div_le (α := ℝ) (m := r * 215718267) (n := 1000000)
    push_cast at this
    exact this
  have hsub : (((power r - 68 : ℕ)) : ℝ) = (power r : ℝ) - 68 := by
    rw [Nat.cast_sub hp]
    norm_num
  rw [hsub]
  unfold kappa
  rw [one_div_mul_eq_div, div_le_iff₀ hD]
  have hr0 : (0 : ℝ) ≤ r := by positivity
  nlinarith

/-- Every line 0 to 5 of the WSCC grid, 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, stays at or below its
`T_max` at every time up to `t`, when the assessment accepted `xs`, at each time of the line's
window the injections lie in the box of input words 61 to 76 and have angles that solve the model
under which the line's current is at most `kappa` times its flow in magnitude, and the line's
trajectory meets `ModelUntil` under line `l`'s profile and the snapshot of its input. -/
theorem assess_safe {xs : Array UInt64} (h : (assess xs).status = .accepted)
    {X : ℕ → Trajectory} {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < 6,
      (X l).ModelUntil (LineRating.Theorems.lineProfile l)
        (LineRating.Words.snapshotOf (snapshot xs l)) t)
    (hcur : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs l)).time : ℝ) t,
      ∃ θ, model.Solves (inj u) θ ∧ |(X l).current u| ≤ kappa * |model.flow θ l|)
    (hinj : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs l)).time : ℝ) t,
      InBox (gridOf wscc) (boxOf wscc (checkInput xs)) (inj u)) :
    ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs l)).time : ℝ) t,
      (X l).temp u ≤ (LineRating.Theorems.lineProfile l).tMax := by
  obtain ⟨-, -, hall, hc⟩ := assess_iff.mp h
  have hnf : ∀ l < 6, (rate (snapshot xs l)).status = .accepted ∧
      LineRating.Words.lineOf (snapshot xs l) = l := fun l hl => by
    have := hall l hl
    unfold Fault at this
    push Not at this
    exact ⟨this.1, this.2.1⟩
  exact network_wscc_safe hc (ys := snapshot xs) (fun l hl => (hnf l hl).1)
    (fun l hl => (hnf l hl).2) (κ := kappa) kappa_pos.le (assess_limit_premise h) hx hcur hinj

/-- Every line 0 to 5 of the WSCC grid stays at or below its `T_max` at every time up to `t`, when
the assessment accepted `xs₁` and `xs₂`, whose lines' inputs agree, at each time of a line's
window the injections lie on the ramp between the boxes of the two inputs and have angles that
solve the model under which the line's current is at most `kappa` times its flow in magnitude, and
the line's trajectory meets `ModelUntil` under line `l`'s profile and the snapshot of its
input. -/
theorem assess_ramp_safe {xs₁ xs₂ : Array UInt64} (h₁ : (assess xs₁).status = .accepted)
    (h₂ : (assess xs₂).status = .accepted) (hsame : ∀ l < 6, snapshot xs₁ l = snapshot xs₂ l)
    {X : ℕ → Trajectory} {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < 6,
      (X l).ModelUntil (LineRating.Theorems.lineProfile l)
        (LineRating.Words.snapshotOf (snapshot xs₁ l)) t)
    (hcur : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs₁ l)).time : ℝ) t,
      ∃ θ, model.Solves (inj u) θ ∧ |(X l).current u| ≤ kappa * |model.flow θ l|)
    (hramp : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs₁ l)).time : ℝ) t,
      InRamp (gridOf wscc) (boxOf wscc (checkInput xs₁)) (boxOf wscc (checkInput xs₂)) (inj u)) :
    ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (snapshot xs₁ l)).time : ℝ) t,
      (X l).temp u ≤ (LineRating.Theorems.lineProfile l).tMax := by
  obtain ⟨-, -, hall, hc₁⟩ := assess_iff.mp h₁
  obtain ⟨-, -, -, hc₂⟩ := assess_iff.mp h₂
  have hnf : ∀ l < 6, (rate (snapshot xs₁ l)).status = .accepted ∧
      LineRating.Words.lineOf (snapshot xs₁ l) = l := fun l hl => by
    have := hall l hl
    unfold Fault at this
    push Not at this
    exact ⟨this.1, this.2.1⟩
  exact network_wscc_ramp_safe hc₁ hc₂ (ys := snapshot xs₁) (fun l hl => (hnf l hl).1)
    (fun l hl => (hnf l hl).2) (κ := kappa) kappa_pos.le (assess_limit_premise h₁)
    (fun l hl => by
      rw [hsame l hl]
      exact assess_limit_premise h₂ l hl) hx hcur hramp

end Demos.LineRating.Assess
