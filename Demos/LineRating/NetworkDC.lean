module

public import Demos.LineRating.NetworkSpec
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! The DC power flow model of a network from its branches' reactances, and the bound of the
error of a PTDF table rounded to ppm.

A model has a slack bus, `buses` other buses, numbered `slack + 1` to `slack + buses`, and
`lines` branches, each with two buses and a reactance per unit.  The network table's bus `k` is
the model's bus `slack + 1 + k`, and its line `l` is branch `l`.  Angles `θ` solve the model for
injections `p` when the slack bus's angle is 0 and the net flow out of each other bus is its
injection, a branch's flow being its angle difference over its reactance.  The slack bus balances
the injections, and the flows have the injections' unit.

`Approximates m g` states that the table `g` gives each line's flow in the model `m` within half a
ppm of the sum of the injections' magnitudes, which holds when each PTDF of the table is the
model's exact PTDF rounded to the nearest ppm.  `approx_within` bounds that error by `margin g b`
over a box.  `flow_within_dc` and `secure_lines_safe_dc` restate `flow_within` and
`secure_lines_safe` with flows in the model instead of the table, at the cost of the margin, and
`secure_lines_safe_dc` covers the first `n` lines, so that lines without a thermal model, such as
transformers, can follow them. -/

namespace Demos.LineRating.Network.DC

open Finset
open Set (Icc)
open Demos.LineRating.Network.Spec

/-- A branch from bus `src` to bus `dst` with its reactance per unit.  A positive flow runs from
`src` to `dst`. -/
structure Branch where
  src : ℕ
  dst : ℕ
  reactance : ℚ
  deriving Inhabited

/-- A DC model: the slack bus, the number of other buses, which are `slack + 1` to
`slack + buses`, and `lines` branches.  The equations hold at these buses only, so a branch to
any other bus leaves that bus's angle free, and a model's branches should join only these buses,
as `Model.Valid` states. -/
structure Model where
  slack : ℕ
  buses : ℕ
  lines : ℕ
  branch : ℕ → Branch

/-- The flow of branch `l` under the angles `θ`: the angle difference over the reactance. -/
noncomputable def Model.flow (m : Model) (θ : ℕ → ℝ) (l : ℕ) : ℝ :=
  (θ (m.branch l).src - θ (m.branch l).dst) / ((m.branch l).reactance : ℝ)

/-- The net flow out of bus `i`: the flows of the branches from `i` less the flows of the
branches to `i`. -/
noncomputable def Model.outflow (m : Model) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ range m.lines,
    ((if (m.branch l).src = i then m.flow θ l else 0) -
      (if (m.branch l).dst = i then m.flow θ l else 0))

/-- The DC power flow equations for the injections `p` of the table's buses: the slack bus's
angle is 0, and the net flow out of the bus `slack + 1 + k` is `p k`. -/
def Model.Solves (m : Model) (p θ : ℕ → ℝ) : Prop :=
  θ m.slack = 0 ∧ ∀ k < m.buses, m.outflow θ (m.slack + 1 + k) = p k

/-- For every injection vector and angles that solve the model, each line's flow in the model
differs from its flow in the table's PTDF model by at most `Σ_k |p k| / (2 · 10⁶)`. -/
def Approximates (m : Model) (g : Grid) : Prop :=
  ∀ p θ : ℕ → ℝ, m.Solves p θ → ∀ l < g.lines,
    |m.flow θ l - flow g p l| ≤ (∑ k ∈ range g.buses, |p k|) / 2000000

/-- The bound of the error of `Approximates` over the box `b`, kW: the sum over the buses of the
larger magnitude of the ends of the bus's interval, divided by `2 · 10⁶`. -/
noncomputable def margin (g : Grid) (b : Box) : ℝ :=
  (∑ k ∈ range g.buses, max |(b.low k : ℝ)| |(b.high k : ℝ)|) / 2000000

/-- When the table approximates the model, each line's flow in the model differs from its flow in
the table's model by at most the margin, for every injection vector in the box and angles that
solve the model. -/
theorem approx_within {m : Model} {g : Grid} {b : Box} {l : ℕ} (ha : Approximates m g)
    (hl : l < g.lines) {p θ : ℕ → ℝ} (hp : InBox g b p) (hθ : m.Solves p θ) :
    |m.flow θ l - flow g p l| ≤ margin g b := by
  refine (ha p θ hθ l hl).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact sum_le_sum fun k hk => abs_le_max_abs_abs (hp k (mem_range.mp hk)).1
    (hp k (mem_range.mp hk)).2

/-- When the table approximates the model, a line that is secure in the table's model carries in
the model at most its limit plus the margin, for every injection vector in the box and angles
that solve the model. -/
theorem flow_within_dc {m : Model} {g : Grid} {b : Box} {l : ℕ} (ha : Approximates m g)
    (hl : l < g.lines) (h : LineSecure g b l) {p θ : ℕ → ℝ} (hp : InBox g b p)
    (hθ : m.Solves p θ) : |m.flow θ l| ≤ b.limit l + margin g b := by
  have h1 := abs_le.mp (approx_within ha hl hp hθ)
  have h2 := abs_le.mp (flow_within h hp)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

open Demos.LineRating.Spec in
/-- For a table that approximates the model and a box in which each of the first `n` lines is
secure in the table's model, and for each of those lines a conductor whose rating `r l` passes
its steady-state test, whose snapshot's conductor bound is at most its `T_max` and whose ambient
interval lies in its profile's ambient range, and whose limit plus the margin, times `κ l`, is at
most `r l`, each of those lines stays at or below its `T_max` at every time up to `t`, when at
each time of the line's window the injections lie in the box and have angles that solve the model
under which the line's current is at most `κ l` times its flow in magnitude, and the line's
trajectory meets `ModelUntil`. -/
theorem secure_lines_safe_dc {m : Model} {g : Grid} {b : Box} (ha : Approximates m g)
    {n : ℕ} (hn : n ≤ g.lines) (hsec : ∀ l < n, LineSecure g b l)
    {P : ℕ → Profile} {Q : ℕ → Snapshot} {X : ℕ → Trajectory} {r : ℕ → ℕ} {κ : ℕ → ℝ}
    {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hpass : ∀ l < n, Passes (P l) (Q l) (r l))
    (hhot : ∀ l < n, (Q l).tempHigh ≤ (P l).tMax)
    (hamb : ∀ l < n, (P l).ambMin ≤ (Q l).ambLow ∧ (Q l).ambHigh ≤ (P l).ambMax)
    (hx : ∀ l < n, (X l).ModelUntil (P l) (Q l) t)
    (hκ : ∀ l < n, 0 ≤ κ l ∧ κ l * (b.limit l + margin g b) ≤ r l)
    (hcur : ∀ l < n, ∀ u ∈ Icc ((Q l).time : ℝ) t,
      ∃ θ, m.Solves (inj u) θ ∧ |(X l).current u| ≤ κ l * |m.flow θ l|)
    (hinj : ∀ l < n, ∀ u ∈ Icc ((Q l).time : ℝ) t, InBox g b (inj u)) :
    ∀ l < n, ∀ u ∈ Icc ((Q l).time : ℝ) t, (X l).temp u ≤ (P l).tMax := by
  intro l hl
  refine steady_safe (hpass l hl) (hhot l hl) (hamb l hl) (hx l hl) ?_
  intro u hu
  obtain ⟨θ, hθ, hc⟩ := hcur l hl u hu
  have hf := flow_within_dc ha (lt_of_lt_of_le hl hn) (hsec l hl) (hinj l hl u hu) hθ
  calc |(X l).current u| ≤ κ l * |m.flow θ l| := hc
    _ ≤ κ l * (b.limit l + margin g b) := mul_le_mul_of_nonneg_left hf (hκ l hl).1
    _ ≤ r l := (hκ l hl).2

/-! ### Certificates

A model's flows follow from a matrix `X` whose products with the reduced susceptance matrix in
both orders are the identity, so that `X` is that matrix's inverse.  `angles_eq` and `solves_of`
state that the solutions of the model are the angles `X p`, `flow_eq` that each line's flow is
`Σ_k ptdfOf m X l k · p k`, and `approximates_of` that a table whose every entry is
`ptdfOf m X l k` rounded to the nearest ppm approximates the model.  Each premise is a finite
statement over rationals, which the kernel decides for a given model and `X`. -/

/-- `1` when `a = i`, else `0`. -/
def ind (a i : ℕ) : ℚ := if a = i then 1 else 0

/-- The entry of buses `i` and `j` of the model's susceptance matrix. -/
def Model.lap (m : Model) (i j : ℕ) : ℚ :=
  ∑ l ∈ range m.lines, (ind (m.branch l).src i - ind (m.branch l).dst i) *
    (ind (m.branch l).src j - ind (m.branch l).dst j) / (m.branch l).reactance

/-- The reduced susceptance matrix, the susceptance matrix on the buses other than the slack. -/
def Model.susc (m : Model) (k j : ℕ) : ℚ := m.lap (m.slack + 1 + k) (m.slack + 1 + j)

/-- Every branch joins buses from `slack` to `slack + buses`. -/
def Model.Valid (m : Model) : Prop :=
  ∀ l < m.lines, m.slack ≤ (m.branch l).src ∧ (m.branch l).src ≤ m.slack + m.buses ∧
    m.slack ≤ (m.branch l).dst ∧ (m.branch l).dst ≤ m.slack + m.buses

/-- `X` times the reduced susceptance matrix is the identity. -/
def LeftInverse (m : Model) (X : ℕ → ℕ → ℚ) : Prop :=
  ∀ i < m.buses, ∀ k < m.buses,
    ∑ j ∈ range m.buses, X i j * m.susc j k = if i = k then 1 else 0

/-- The reduced susceptance matrix times `X` is the identity. -/
def RightInverse (m : Model) (X : ℕ → ℕ → ℚ) : Prop :=
  ∀ i < m.buses, ∀ k < m.buses,
    ∑ j ∈ range m.buses, m.susc i j * X j k = if i = k then 1 else 0

/-- The angle of bus `a` for a unit injection at the table's bus `k`. -/
def angleOf (m : Model) (X : ℕ → ℕ → ℚ) (a k : ℕ) : ℚ :=
  if m.slack < a then X (a - (m.slack + 1)) k else 0

/-- The PTDF of line `l` for the table's bus `k`. -/
def ptdfOf (m : Model) (X : ℕ → ℕ → ℚ) (l k : ℕ) : ℚ :=
  (angleOf m X (m.branch l).src k - angleOf m X (m.branch l).dst k) / (m.branch l).reactance

theorem angle_sum {s n a : ℕ} {θ : ℕ → ℝ} (h0 : θ s = 0) (ha1 : s ≤ a) (ha2 : a ≤ s + n) :
    θ a = ∑ j ∈ range n, (ind a (s + 1 + j) : ℝ) * θ (s + 1 + j) := by
  rcases Nat.eq_or_lt_of_le ha1 with h | h
  · subst h
    rw [h0]
    refine (sum_eq_zero fun j _ => ?_).symm
    simp [ind, show s ≠ s + 1 + j by omega]
  · obtain ⟨j0, rfl⟩ : ∃ j0, a = s + 1 + j0 := ⟨a - (s + 1), by omega⟩
    rw [sum_eq_single j0 (fun j _ hj => by simp [ind]; omega)
      (fun hj => absurd (mem_range.mpr (by omega)) hj)]
    simp [ind]

theorem outflow_eq {m : Model} (hm : m.Valid) {θ : ℕ → ℝ} (h0 : θ m.slack = 0) (i : ℕ) :
    m.outflow θ i =
      ∑ j ∈ range m.buses, (m.lap i (m.slack + 1 + j) : ℝ) * θ (m.slack + 1 + j) := by
  have hf : ∀ l ∈ range m.lines, m.flow θ l = ∑ j ∈ range m.buses,
      (((ind (m.branch l).src (m.slack + 1 + j) - ind (m.branch l).dst (m.slack + 1 + j)) /
        (m.branch l).reactance : ℚ) : ℝ) * θ (m.slack + 1 + j) := by
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := hm l (mem_range.mp hl)
    rw [Model.flow, angle_sum h0 h1 h2, angle_sum h0 h3 h4, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have ht : ∀ l ∈ range m.lines,
      ((if (m.branch l).src = i then m.flow θ l else 0) -
        (if (m.branch l).dst = i then m.flow θ l else 0)) =
      ((ind (m.branch l).src i - ind (m.branch l).dst i : ℚ) : ℝ) * m.flow θ l := by
    intro l _
    unfold ind
    split_ifs <;> push_cast <;> ring
  unfold Model.outflow Model.lap
  rw [sum_congr rfl ht, sum_congr rfl fun l hl => by rw [hf l hl, mul_sum], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem angles_eq {m : Model} (hm : m.Valid) {X : ℕ → ℕ → ℚ} (hX : LeftInverse m X)
    {p θ : ℕ → ℝ} (hθ : m.Solves p θ) {i : ℕ} (hi : i < m.buses) :
    θ (m.slack + 1 + i) = ∑ k ∈ range m.buses, (X i k : ℝ) * p k := by
  have hp : ∀ k ∈ range m.buses,
      p k = ∑ j ∈ range m.buses, (m.susc k j : ℝ) * θ (m.slack + 1 + j) := fun k hk => by
    rw [← hθ.2 k (mem_range.mp hk), outflow_eq hm hθ.1]
    rfl
  rw [sum_congr rfl fun k hk => by rw [hp k hk, mul_sum], sum_comm]
  have he : ∀ j ∈ range m.buses, ∑ k ∈ range m.buses,
      (X i k : ℝ) * ((m.susc k j : ℝ) * θ (m.slack + 1 + j)) =
      ((if i = j then 1 else 0 : ℚ) : ℝ) * θ (m.slack + 1 + j) := by
    intro j hj
    rw [← hX i hi j (mem_range.mp hj)]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl he, sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (mem_range.mpr hi) h)]
  simp

theorem solves_of {m : Model} (hm : m.Valid) {X : ℕ → ℕ → ℚ} (hX : RightInverse m X)
    (p : ℕ → ℝ) : m.Solves p fun a =>
      if m.slack < a then ∑ k ∈ range m.buses, (X (a - (m.slack + 1)) k : ℝ) * p k else 0 := by
  have h0 : (fun a => if m.slack < a then ∑ k ∈ range m.buses,
      (X (a - (m.slack + 1)) k : ℝ) * p k else 0) m.slack = 0 := by simp
  refine ⟨h0, fun k hk => ?_⟩
  rw [outflow_eq hm h0]
  have hj : ∀ j ∈ range m.buses, (m.lap (m.slack + 1 + k) (m.slack + 1 + j) : ℝ) *
      (if m.slack < m.slack + 1 + j then ∑ q ∈ range m.buses,
        (X (m.slack + 1 + j - (m.slack + 1)) q : ℝ) * p q else 0) =
      ∑ q ∈ range m.buses, (m.susc k j : ℝ) * (X j q : ℝ) * p q := by
    intro j _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, mul_sum]
    exact sum_congr rfl fun q _ => by rw [Model.susc]; ring
  rw [sum_congr rfl hj, sum_comm]
  have hq : ∀ q ∈ range m.buses, ∑ j ∈ range m.buses, (m.susc k j : ℝ) * (X j q : ℝ) * p q =
      ((if k = q then 1 else 0 : ℚ) : ℝ) * p q := by
    intro q hq
    rw [← hX k hk q (mem_range.mp hq), ← sum_mul]
    push_cast
    rfl
  rw [sum_congr rfl hq, sum_eq_single k (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (mem_range.mpr hk) h)]
  simp

theorem angle_eq {m : Model} (hm : m.Valid) {X : ℕ → ℕ → ℚ} (hX : LeftInverse m X)
    {p θ : ℕ → ℝ} (hθ : m.Solves p θ) {a : ℕ} (ha1 : m.slack ≤ a) (ha2 : a ≤ m.slack + m.buses) :
    θ a = ∑ k ∈ range m.buses, (angleOf m X a k : ℝ) * p k := by
  rcases Nat.eq_or_lt_of_le ha1 with h | h
  · subst h
    rw [hθ.1]
    refine (sum_eq_zero fun k _ => ?_).symm
    simp [angleOf]
  · obtain ⟨i, rfl⟩ : ∃ i, a = m.slack + 1 + i := ⟨a - (m.slack + 1), by omega⟩
    rw [angles_eq hm hX hθ (by omega)]
    refine sum_congr rfl fun k _ => ?_
    simp only [angleOf, ite_eq_left h, Nat.add_sub_cancel_left]

theorem flow_eq {m : Model} (hm : m.Valid) {X : ℕ → ℕ → ℚ} (hX : LeftInverse m X)
    {p θ : ℕ → ℝ} (hθ : m.Solves p θ) {l : ℕ} (hl : l < m.lines) :
    m.flow θ l = ∑ k ∈ range m.buses, (ptdfOf m X l k : ℝ) * p k := by
  obtain ⟨h1, h2, h3, h4⟩ := hm l hl
  rw [Model.flow, angle_eq hm hX hθ h1 h2, angle_eq hm hX hθ h3 h4, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [ptdfOf]
  push_cast
  ring

theorem approximates_of {m : Model} {g : Grid} (hm : m.Valid) {X : ℕ → ℕ → ℚ}
    (hX : LeftInverse m X) (hb : g.buses = m.buses) (hl : g.lines ≤ m.lines)
    (hr : ∀ l < g.lines, ∀ k < g.buses, round (ptdfOf m X l k * 1000000) = g.ptdf l k) :
    Approximates m g := by
  intro p θ hθ l hlg
  have hf := flow_eq hm hX hθ (lt_of_lt_of_le hlg hl)
  rw [← hb] at hf
  have hd : m.flow θ l - flow g p l = ∑ k ∈ range g.buses,
      ((ptdfOf m X l k : ℝ) * 1000000 - (g.ptdf l k : ℝ)) * p k / 1000000 := by
    rw [hf, flow, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hd, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have he := abs_sub_round (ptdfOf m X l k * 1000000)
  rw [hr l hlg k (mem_range.mp hk)] at he
  have he' : |(ptdfOf m X l k : ℝ) * 1000000 - (g.ptdf l k : ℝ)| ≤ 1 / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at hc
    exact hc
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000000),
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right he' (abs_nonneg (p k))]

end Demos.LineRating.Network.DC
