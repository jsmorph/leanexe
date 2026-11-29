module

public import Demos.LineRating.NetworkDC
public import Demos.LineRating.NetworkTheorems

@[expose] public section

/-! The network check under the WSCC 9-bus grid, the DC model of that grid's reactances, and the
proof that the grid table holds that model's PTDFs rounded to the nearest ppm.

`checkWscc_iff`, `checkWscc_overload`, and `checkWscc_sound` restate the test grid's theorems for
the table `wscc`.  `wscc_ptdf` states that each entry of the table is the PTDF of the model
`model` rounded to the nearest ppm, `wscc_solvable` and `wscc_flow_unique` that every injection
vector has angles that solve the model and that all such angles give the same flows, and
`wscc_approximates` that the table gives the model's flows within half a ppm of the injections'
magnitudes.  `checkWscc_sound_dc` and `network_wscc_safe` restate `checkWscc_sound` and the test
grid's `network_safe` with flows in the model, at the cost of the margin, which
`wscc_margin_le` bounds by `8 · 2 ^ 24 / (2 · 10⁶)` kW, about 67.11 kW, for every valid box. -/

namespace Demos.LineRating.Network.Wscc

open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open _root_.Demos.LineRating.Network.DC Finset
open Set (Icc)
open Demos.LineRating.Spec (Trajectory)

/-- The branches of the WSCC 9-bus system with the bus numbers of Anderson and Fouad and the
reactances per unit on 100 MVA: the lines 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, then the transformers
1–4, 2–7, and 3–9. -/
def branches : List Branch :=
  [⟨4, 5, 0.085⟩, ⟨4, 6, 0.092⟩, ⟨5, 7, 0.161⟩, ⟨6, 9, 0.170⟩, ⟨7, 8, 0.072⟩, ⟨8, 9, 0.1008⟩,
    ⟨1, 4, 0.0576⟩, ⟨2, 7, 0.0625⟩, ⟨3, 9, 0.0586⟩]

/-- The DC model of the WSCC 9-bus system with the slack bus 1, whose other buses 2 to 9 are the
grid table's buses 0 to 7. -/
def model : Model where
  slack := 1
  buses := 8
  lines := 9
  branch l := branches[l]!

/-- The inverse of the model's reduced susceptance matrix, as `ieee738.py network` prints it.
`wscc_left` and `wscc_right` check that it is the inverse. -/
def inverseRows : List (List ℚ) :=
  [[2359061/8510000, 647913/4255000, 36/625, 952151/8510000, 8403/92500, 913593/4255000,
    802893/4255000, 647913/4255000],
   [647913/4255000, 147527/531875, 36/625, 768551/8510000, 10563/92500, 647913/4255000,
    765813/4255000, 930873/4255000],
   [36/625, 36/625, 36/625, 36/625, 36/625, 36/625, 36/625, 36/625],
   [952151/8510000, 768551/8510000, 36/625, 2246427/17020000, 12781/185000, 952151/8510000,
    875651/8510000, 768551/8510000],
   [8403/92500, 10563/92500, 36/625, 12781/185000, 3172/23125, 8403/92500, 9303/92500, 10563/92500],
   [913593/4255000, 647913/4255000, 36/625, 952151/8510000, 8403/92500, 913593/4255000,
    802893/4255000, 647913/4255000],
   [802893/4255000, 765813/4255000, 36/625, 875651/8510000, 9303/92500, 802893/4255000,
    966153/4255000, 765813/4255000],
   [647913/4255000, 930873/4255000, 36/625, 768551/8510000, 10563/92500, 647913/4255000,
    765813/4255000, 930873/4255000]]

/-- The entry of row `i` and column `k` of `inverseRows`. -/
def inverse (i k : ℕ) : ℚ := (inverseRows.getD i []).getD k 0

theorem model_valid : model.Valid := by
  unfold Model.Valid
  decide +kernel

theorem wscc_left : LeftInverse model inverse := by
  unfold LeftInverse
  decide +kernel

theorem wscc_right : RightInverse model inverse := by
  unfold RightInverse
  decide +kernel

/-- Each PTDF that `inverse` gives, rounded to the nearest ppm, is the table's. -/
theorem wscc_rounded : ∀ l < 9, ∀ k < 8,
    round (ptdfOf model inverse l k * 1000000) = (gridOf wscc).ptdf l k := by
  decide +kernel

theorem wscc_valid : GridValid wscc := by
  constructor <;> decide +kernel

theorem wscc_lines : (gridOf wscc).lines = 9 := rfl

theorem wscc_buses : (gridOf wscc).buses = 8 := rfl

/-- The check accepts exactly when the input has 26 words, is valid, and keeps every line
secure. -/
theorem checkWscc_iff {xs : Array UInt64} : (checkWscc xs).status = .accepted ↔
    xs.size.toUInt64 = 26 ∧ BoxValid wscc xs ∧ Secure (gridOf wscc) (boxOf wscc xs) :=
  checkWith_iff wscc_valid

/-- A rejection for overload names the least line that is not secure. -/
theorem checkWscc_overload {xs : Array UInt64} (h : (checkWscc xs).status = .overload) :
    (checkWscc xs).line.toNat < 9 ∧
      ¬ LineSecure (gridOf wscc) (boxOf wscc xs) (checkWscc xs).line.toNat ∧
      ∀ l < (checkWscc xs).line.toNat, LineSecure (gridOf wscc) (boxOf wscc xs) l :=
  checkWith_overload wscc_valid h

/-- An accepted box keeps every line's flow in the table's model within its limit for every
injection in the box. -/
theorem checkWscc_sound {xs : Array UInt64} (h : (checkWscc xs).status = .accepted)
    {p : ℕ → ℝ} (hp : InBox (gridOf wscc) (boxOf wscc xs) p) :
    ∀ l < 9, |flow (gridOf wscc) p l| ≤ (boxOf wscc xs).limit l :=
  checkWith_sound wscc_valid h hp

/-- For every bus `k` of the table and every line `l`, the flow of `l` in the model for a unit
injection at `k`, which the slack bus withdraws, rounded to the nearest ppm, is the table's
PTDF. -/
theorem wscc_ptdf : ∀ l < 9, ∀ k < 8, ∀ θ : ℕ → ℝ,
    model.Solves (fun j => if j = k then 1 else 0) θ →
      round (model.flow θ l * 1000000) = (gridOf wscc).ptdf l k := by
  intro l hl k hk θ hθ
  have hk' : k ∈ range model.buses := mem_range.mpr hk
  rw [flow_eq model_valid wscc_left hθ hl,
    sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd hk' h)]
  have e : (ptdfOf model inverse l k : ℝ) * (if k = k then 1 else 0) * 1000000 =
      ((ptdfOf model inverse l k * 1000000 : ℚ) : ℝ) := by
    simp
  rw [e, Rat.round_cast]
  exact wscc_rounded l hl k hk

/-- Every injection vector has angles that solve the model. -/
theorem wscc_solvable (p : ℕ → ℝ) : ∃ θ, model.Solves p θ :=
  ⟨_, solves_of model_valid wscc_right p⟩

/-- All angles that solve the model for one injection vector give every line the same flow. -/
theorem wscc_flow_unique {p θ θ' : ℕ → ℝ} (hθ : model.Solves p θ) (hθ' : model.Solves p θ') :
    ∀ l < 9, model.flow θ l = model.flow θ' l := fun l hl => by
  rw [flow_eq model_valid wscc_left hθ hl, flow_eq model_valid wscc_left hθ' hl]

/-- The table approximates the model within half a ppm of the injections' magnitudes. -/
theorem wscc_approximates : Approximates model (gridOf wscc) :=
  approximates_of model_valid wscc_left rfl (le_of_eq rfl) wscc_rounded

/-- The margin of every box that the check's tests before the flows accept is at most
`8 · 2 ^ 24 / (2 · 10⁶)` kW, about 67.11 kW. -/
theorem wscc_margin_le {xs : Array UInt64} (hv : BoxValid wscc xs) :
    margin (gridOf wscc) (boxOf wscc xs) ≤ 134217728 / 2000000 := by
  have hk : ∀ k ∈ range (gridOf wscc).buses,
      max |((boxOf wscc xs).low k : ℝ)| |((boxOf wscc xs).high k : ℝ)| ≤ 2 ^ 24 := by
    intro k hk
    have hk8 : k < wscc[2]!.toNat := mem_range.mp hk
    obtain ⟨h1, h2⟩ := hv.box k hk8
    have h3 := hv.order k hk8
    have a1 : -2 ^ 24 ≤ (boxOf wscc xs).low k ∧ (boxOf wscc xs).low k ≤ 2 ^ 24 :=
      ⟨h1, h3.trans h2⟩
    have a2 : -2 ^ 24 ≤ (boxOf wscc xs).high k ∧ (boxOf wscc xs).high k ≤ 2 ^ 24 :=
      ⟨h1.trans h3, h2⟩
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · exact_mod_cast a1.1
    · exact_mod_cast a1.2
    · exact_mod_cast a2.1
    · exact_mod_cast a2.2
  unfold margin
  refine div_le_div_of_nonneg_right ((sum_le_sum hk).trans ?_) (by norm_num)
  rw [sum_const, card_range, wscc_buses]
  norm_num

/-- An accepted box keeps every line's flow in the model within its limit plus the margin, for
every injection vector in the box and angles that solve the model. -/
theorem checkWscc_sound_dc {xs : Array UInt64} (h : (checkWscc xs).status = .accepted)
    {p θ : ℕ → ℝ} (hp : InBox (gridOf wscc) (boxOf wscc xs) p) (hθ : model.Solves p θ) :
    ∀ l < 9, |model.flow θ l| ≤
      (boxOf wscc xs).limit l + margin (gridOf wscc) (boxOf wscc xs) := fun l hl =>
  flow_within_dc wscc_approximates hl ((checkWscc_iff.mp h).2.2 l hl) hp hθ

/-- Every line 0 to 5 of the WSCC grid, 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, stays at or below its
`T_max` at every time up to `t`, when the check accepted the box `xs`, each such line `l` has a
rating that `rate` accepted for its snapshot `ys l`, which names line `l`, its limit plus the
margin, times `κ`, is at most that rating, at each time of its window the injections lie in the
box and have angles that solve the model under which its current is at most `κ` times its flow in
magnitude, and its trajectory meets `ModelUntil` under line `l`'s profile, whose cooling premise
uses the azimuth of line `l`'s critical span. -/
theorem network_wscc_safe {xs : Array UInt64} (h : (checkWscc xs).status = .accepted)
    {ys : ℕ → Array UInt64} (hr : ∀ l < 6, (rate (ys l)).status = .accepted)
    (hidx : ∀ l < 6, LineRating.Words.lineOf (ys l) = l)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hlim : ∀ l < 6, κ * ((boxOf wscc xs).limit l + margin (gridOf wscc) (boxOf wscc xs)) ≤
      (rate (ys l)).rating.toNat)
    {X : ℕ → Trajectory} {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < 6,
      (X l).ModelUntil (LineRating.Theorems.lineProfile l) (LineRating.Words.snapshotOf (ys l)) t)
    (hcur : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      ∃ θ, model.Solves (inj u) θ ∧ |(X l).current u| ≤ κ * |model.flow θ l|)
    (hinj : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      InBox (gridOf wscc) (boxOf wscc xs) (inj u)) :
    ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      (X l).temp u ≤ (LineRating.Theorems.lineProfile l).tMax := by
  have hsec := (checkWscc_iff.mp h).2.2
  have h6 : 6 ≤ (gridOf wscc).lines := by rw [wscc_lines]; omega
  exact secure_lines_safe_dc (g := gridOf wscc) wscc_approximates h6
    (fun l hl => hsec l (lt_of_lt_of_le hl h6)) (P := fun l => LineRating.Theorems.lineProfile l)
    (Q := fun l => LineRating.Words.snapshotOf (ys l)) (r := fun l => (rate (ys l)).rating.toNat)
    (κ := fun _ => κ) (X := X) (inj := inj)
    (fun l hl => by
      have := (LineRating.Theorems.rate_rating (hr l hl)).1
      rwa [hidx l hl] at this)
    (fun l hl => by
      have := (LineRating.Theorems.rate_iff.mp (hr l hl)).2.2.1
      rwa [hidx l hl] at this)
    (fun l hl => by
      have := (LineRating.Theorems.rate_iff.mp (hr l hl)).2.1.ambRange
      rwa [hidx l hl] at this)
    hx (fun l hl => ⟨hκ, hlim l hl⟩) hcur hinj

end Demos.LineRating.Network.Wscc
