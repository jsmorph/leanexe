module

public import Demos.LineRating.NetworkWscc

@[expose] public section

/-! Generator ramps between two boxes.  A dispatcher that moves the generators from one schedule
to another passes through injections that lie in neither schedule's box, and a box that covers
both schedules holds corners that the ramp never visits.  `InRamp g b₁ b₂ p` states that the
injections `p` are `μ a + (1 - μ) c` for one `μ` in `[0, 1]`, the same at every bus, with `a` in
the box `b₁` and `c` in the box `b₂`.  `inRamp_left` and `inRamp_right` place the injections of
either box on the ramp, and `inRamp_iff` states the ramp, for boxes whose lower end is at most the
upper end at every bus, as one interval per bus that interpolates the two boxes' intervals with
the same `μ` at every bus.

The table's flows are linear in the injections, and the bound of `Approximates` is convex in
them, so `ramp_flow_within_dc` bounds each line's flow in a DC model along the ramp by the larger
of the two bounds of `flow_within_dc`, the limit plus the margin of each box, when the line is
secure in the table's model in both boxes.  `checkWscc_ramp_dc` and `network_wscc_ramp_safe`
restate `checkWscc_sound_dc` and `network_wscc_safe` for two boxes that the check accepted, with
the injections on the ramp between them. -/

namespace Demos.LineRating.Network.Ramp

open Finset
open Set (Icc)
open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words
open _root_.Demos.LineRating.Network.DC _root_.Demos.LineRating.Network.Wscc
open Demos.LineRating.Spec (Trajectory)

/-- The injections `p` are `μ a + (1 - μ) c` at every bus, for one `μ` in `[0, 1]`, injections
`a` in the box `b₁`, and injections `c` in the box `b₂`. -/
def InRamp (g : Grid) (b₁ b₂ : Box) (p : ℕ → ℝ) : Prop :=
  ∃ μ ∈ Icc (0 : ℝ) 1, ∃ a c : ℕ → ℝ, InBox g b₁ a ∧ InBox g b₂ c ∧
    ∀ k < g.buses, p k = μ * a k + (1 - μ) * c k

/-- Injections in the box `b₁` lie on the ramp from `b₁` to every box whose lower end is at most
the upper end at every bus. -/
theorem inRamp_left {g : Grid} {b₁ b₂ : Box} {p : ℕ → ℝ} (hp : InBox g b₁ p)
    (h₂ : ∀ k < g.buses, b₂.low k ≤ b₂.high k) : InRamp g b₁ b₂ p :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, p, fun k => b₂.low k, hp,
    fun k hk => ⟨le_rfl, (Int.cast_le.mpr (h₂ k hk) : (b₂.low k : ℝ) ≤ b₂.high k)⟩,
    fun k _ => by ring⟩

/-- Injections in the box `b₂` lie on the ramp to `b₂` from every box whose lower end is at most
the upper end at every bus. -/
theorem inRamp_right {g : Grid} {b₁ b₂ : Box} {p : ℕ → ℝ}
    (h₁ : ∀ k < g.buses, b₁.low k ≤ b₁.high k) (hp : InBox g b₂ p) : InRamp g b₁ b₂ p :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, fun k => b₁.low k, p,
    fun k hk => ⟨le_rfl, (Int.cast_le.mpr (h₁ k hk) : (b₁.low k : ℝ) ≤ b₁.high k)⟩, hp,
    fun k _ => by ring⟩

/-- For boxes whose lower end is at most the upper end at every bus, the injections lie on the
ramp exactly when, for one `μ` in `[0, 1]`, each bus's injection lies between `μ` times the first
box's lower end plus `1 - μ` times the second box's lower end and the same combination of the
upper ends. -/
theorem inRamp_iff {g : Grid} {b₁ b₂ : Box} {p : ℕ → ℝ}
    (h₁ : ∀ k < g.buses, b₁.low k ≤ b₁.high k) (h₂ : ∀ k < g.buses, b₂.low k ≤ b₂.high k) :
    InRamp g b₁ b₂ p ↔ ∃ μ ∈ Icc (0 : ℝ) 1, ∀ k < g.buses,
      μ * b₁.low k + (1 - μ) * b₂.low k ≤ p k ∧ p k ≤ μ * b₁.high k + (1 - μ) * b₂.high k := by
  constructor
  · rintro ⟨μ, hμ, a, c, ha, hc, hp⟩
    refine ⟨μ, hμ, fun k hk => ?_⟩
    obtain ⟨ha1, ha2⟩ := ha k hk
    obtain ⟨hc1, hc2⟩ := hc k hk
    have m0 : 0 ≤ μ := hμ.1
    have m1 : 0 ≤ 1 - μ := by linarith [hμ.2]
    rw [hp k hk]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left ha1 m0) (mul_le_mul_of_nonneg_left hc1 m1),
      add_le_add (mul_le_mul_of_nonneg_left ha2 m0) (mul_le_mul_of_nonneg_left hc2 m1)⟩
  · rintro ⟨μ, hμ, hb⟩
    let L : ℕ → ℝ := fun k => μ * b₁.low k + (1 - μ) * b₂.low k
    let H : ℕ → ℝ := fun k => μ * b₁.high k + (1 - μ) * b₂.high k
    let t : ℕ → ℝ := fun k => if H k = L k then 0 else (p k - L k) / (H k - L k)
    have ht : ∀ k < g.buses, 0 ≤ t k ∧ t k ≤ 1 ∧ p k = (1 - t k) * L k + t k * H k := by
      intro k hk
      obtain ⟨hl, hh⟩ := hb k hk
      by_cases e : H k = L k
      · have t0 : t k = 0 := ite_eq_left e
        refine ⟨t0.symm ▸ le_rfl, t0.symm ▸ zero_le_one, ?_⟩
        rw [t0]
        have : p k = L k := le_antisymm (e ▸ hh) hl
        rw [this]
        ring
      · have t1 : t k = (p k - L k) / (H k - L k) := ite_eq_right e
        have hpos : 0 < H k - L k :=
          sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) (Ne.symm e))
        rw [t1]
        refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
        field_simp
        ring
    refine ⟨μ, hμ, fun k => (1 - t k) * b₁.low k + t k * b₁.high k,
      fun k => (1 - t k) * b₂.low k + t k * b₂.high k, fun k hk => ?_, fun k hk => ?_,
      fun k hk => ?_⟩
    · obtain ⟨t0, t1, -⟩ := ht k hk
      have o : (b₁.low k : ℝ) ≤ b₁.high k := by exact_mod_cast h₁ k hk
      constructor <;> nlinarith
    · obtain ⟨t0, t1, -⟩ := ht k hk
      have o : (b₂.low k : ℝ) ≤ b₂.high k := by exact_mod_cast h₂ k hk
      constructor <;> nlinarith
    · obtain ⟨-, -, e⟩ := ht k hk
      rw [e]
      ring

/-- When the table approximates the model and a line is secure in the table's model in both
boxes, the line carries in the model at most the larger, over the two boxes, of the line's limit
in that box plus that box's margin, for every injection vector on the ramp between the boxes and
angles that solve the model. -/
theorem ramp_flow_within_dc {m : Model} {g : Grid} {b₁ b₂ : Box} {l : ℕ}
    (ha : Approximates m g) (hl : l < g.lines) (h₁ : LineSecure g b₁ l) (h₂ : LineSecure g b₂ l)
    {p θ : ℕ → ℝ} (hp : InRamp g b₁ b₂ p) (hθ : m.Solves p θ) :
    |m.flow θ l| ≤ max ((b₁.limit l : ℝ) + margin g b₁) ((b₂.limit l : ℝ) + margin g b₂) := by
  obtain ⟨μ, ⟨m0, m1'⟩, a, c, ha', hc', hpk⟩ := hp
  have m1 : 0 ≤ 1 - μ := by linarith
  have hsum : ∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * p k =
      μ * ∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * a k +
        (1 - μ) * ∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * c k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => by rw [hpk k (mem_range.mp hk)]; ring
  have hlin : flow g p l = μ * flow g a l + (1 - μ) * flow g c l := by
    unfold flow
    rw [hsum]
    ring
  have hflow : |flow g p l| ≤ μ * b₁.limit l + (1 - μ) * b₂.limit l := by
    rw [hlin]
    calc |μ * flow g a l + (1 - μ) * flow g c l|
        ≤ |μ * flow g a l| + |(1 - μ) * flow g c l| := abs_add_le _ _
      _ = μ * |flow g a l| + (1 - μ) * |flow g c l| := by
        rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_nonneg m1]
      _ ≤ μ * b₁.limit l + (1 - μ) * b₂.limit l :=
        add_le_add (mul_le_mul_of_nonneg_left (flow_within h₁ ha') m0)
          (mul_le_mul_of_nonneg_left (flow_within h₂ hc') m1)
  have habs : ∑ k ∈ range g.buses, |p k| ≤
      μ * ∑ k ∈ range g.buses, max |(b₁.low k : ℝ)| |(b₁.high k : ℝ)| +
        (1 - μ) * ∑ k ∈ range g.buses, max |(b₂.low k : ℝ)| |(b₂.high k : ℝ)| := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [hpk k hk']
    calc |μ * a k + (1 - μ) * c k| ≤ |μ * a k| + |(1 - μ) * c k| := abs_add_le _ _
      _ = μ * |a k| + (1 - μ) * |c k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_nonneg m1]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (ha' k hk').1 (ha' k hk').2) m0)
        (mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (hc' k hk').1 (hc' k hk').2) m1)
  have hmarg : (∑ k ∈ range g.buses, |p k|) / 2000000 ≤
      μ * margin g b₁ + (1 - μ) * margin g b₂ := by
    unfold margin
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have he := ha p θ hθ l hl
  have htri := abs_sub_abs_le_abs_sub (m.flow θ l) (flow g p l)
  calc |m.flow θ l|
      ≤ μ * ((b₁.limit l : ℝ) + margin g b₁) + (1 - μ) * ((b₂.limit l : ℝ) + margin g b₂) := by
        linarith
    _ ≤ μ * max ((b₁.limit l : ℝ) + margin g b₁) ((b₂.limit l : ℝ) + margin g b₂) +
        (1 - μ) * max ((b₁.limit l : ℝ) + margin g b₁) ((b₂.limit l : ℝ) + margin g b₂) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) m0)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) m1)
    _ = max ((b₁.limit l : ℝ) + margin g b₁) ((b₂.limit l : ℝ) + margin g b₂) := by ring

/-- When the check accepted the boxes `xs₁` and `xs₂`, every line's flow in the WSCC grid's DC
model is at most the larger, over the two boxes, of the line's limit in that box plus that box's
margin, for every injection vector on the ramp between the boxes and angles that solve the
model. -/
theorem checkWscc_ramp_dc {xs₁ xs₂ : Array UInt64} (h₁ : (checkWscc xs₁).status = .accepted)
    (h₂ : (checkWscc xs₂).status = .accepted) {p θ : ℕ → ℝ}
    (hp : InRamp (gridOf wscc) (boxOf wscc xs₁) (boxOf wscc xs₂) p) (hθ : model.Solves p θ) :
    ∀ l < 9, |model.flow θ l| ≤
      max ((boxOf wscc xs₁).limit l + margin (gridOf wscc) (boxOf wscc xs₁))
        ((boxOf wscc xs₂).limit l + margin (gridOf wscc) (boxOf wscc xs₂)) := fun l hl =>
  ramp_flow_within_dc wscc_approximates hl ((checkWscc_iff.mp h₁).2.2 l hl)
    ((checkWscc_iff.mp h₂).2.2 l hl) hp hθ

/-- Every line 0 to 5 of the WSCC grid, 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, stays at or below its
`T_max` at every time up to `t`, when the check accepted the boxes `xs₁` and `xs₂`, each such line
`l` has a rating that `rate` accepted for its snapshot `ys l`, which names line `l`, its limit in
each box plus that box's margin, times `κ`, is at most that rating, at each time of its window
the injections lie on the ramp between the boxes and have angles that solve the model under
which its current is at most `κ` times its flow in magnitude, and its trajectory meets
`ModelUntil` under line `l`'s profile, whose cooling premise uses the azimuth of line `l`'s
critical span. -/
theorem network_wscc_ramp_safe {xs₁ xs₂ : Array UInt64}
    (h₁ : (checkWscc xs₁).status = .accepted) (h₂ : (checkWscc xs₂).status = .accepted)
    {ys : ℕ → Array UInt64} (hr : ∀ l < 6, (rate (ys l)).status = .accepted)
    (hidx : ∀ l < 6, LineRating.Words.lineOf (ys l) = l)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hlim₁ : ∀ l < 6, κ * ((boxOf wscc xs₁).limit l + margin (gridOf wscc) (boxOf wscc xs₁)) ≤
      (rate (ys l)).rating.toNat)
    (hlim₂ : ∀ l < 6, κ * ((boxOf wscc xs₂).limit l + margin (gridOf wscc) (boxOf wscc xs₂)) ≤
      (rate (ys l)).rating.toNat)
    {X : ℕ → Trajectory} {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < 6,
      (X l).ModelUntil (LineRating.Theorems.lineProfile l) (LineRating.Words.snapshotOf (ys l)) t)
    (hcur : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      ∃ θ, model.Solves (inj u) θ ∧ |(X l).current u| ≤ κ * |model.flow θ l|)
    (hramp : ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      InRamp (gridOf wscc) (boxOf wscc xs₁) (boxOf wscc xs₂) (inj u)) :
    ∀ l < 6, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      (X l).temp u ≤ (LineRating.Theorems.lineProfile l).tMax := by
  intro l hl
  have hpass := (LineRating.Theorems.rate_rating (hr l hl)).1
  have hhot := (LineRating.Theorems.rate_iff.mp (hr l hl)).2.2.1
  have hamb := (LineRating.Theorems.rate_iff.mp (hr l hl)).2.1.ambRange
  rw [hidx l hl] at hpass hhot hamb
  refine Demos.LineRating.Spec.steady_safe hpass hhot hamb (hx l hl) ?_
  intro u hu
  obtain ⟨θ, hθ, hc⟩ := hcur l hl u hu
  have hf := checkWscc_ramp_dc h₁ h₂ (hramp l hl u hu) hθ l (by omega)
  calc |(X l).current u| ≤ κ * |model.flow θ l| := hc
    _ ≤ κ * max ((boxOf wscc xs₁).limit l + margin (gridOf wscc) (boxOf wscc xs₁))
        ((boxOf wscc xs₂).limit l + margin (gridOf wscc) (boxOf wscc xs₂)) :=
      mul_le_mul_of_nonneg_left hf hκ
    _ = max (κ * ((boxOf wscc xs₁).limit l + margin (gridOf wscc) (boxOf wscc xs₁)))
        (κ * ((boxOf wscc xs₂).limit l + margin (gridOf wscc) (boxOf wscc xs₂))) :=
      mul_max_of_nonneg _ _ hκ
    _ ≤ (rate (ys l)).rating.toNat := max_le (hlim₁ l hl) (hlim₂ l hl)

end Demos.LineRating.Network.Ramp
