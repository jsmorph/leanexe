module

public import Demos.LineRating.Window

@[expose] public section

/-! The DC power flow model of the network flow check, its test in integers, and its safety
theorems.

A grid has `lines` lines, `buses` buses besides the slack bus, and the PTDF of each line and bus
in parts per million.  Under the DC power flow model, injections `p` in kW at the buses, which the
slack bus balances, give each line the flow `Σ_k PTDF[l][k] p_k / 10⁶` kW.  A box gives an
interval of injections at each bus and a limit for each line.  `Secure` states the check's test:
for each line, the sums over the buses of the smaller and of the larger product at the ends of
the bus's interval lie within the limit, scaled to ppm·kW.  `flow_within` states that the test
bounds the flow of every injection in the box, and `secure_lines_safe` joins it with the
steady-state rule of `Window.lean`: when each line's limit, converted to amperes by a factor that
bounds the line's current by its flow, is at most a rating that passes that line's steady-state
test, every line stays at or below its `T_max` for every injection in the box. -/

namespace Demos.LineRating.Network.Spec

open Finset

/-- A network of `lines` lines and `buses` buses besides the slack bus, with its PTDFs in ppm. -/
structure Grid where
  lines : ℕ
  buses : ℕ
  ptdf : ℕ → ℕ → ℤ

/-- Injection intervals in kW for the buses, and limits in kW for the lines. -/
structure Box where
  low : ℕ → ℤ
  high : ℕ → ℤ
  limit : ℕ → ℕ

/-- The least flow of line `l` over the box, ppm·kW. -/
def flowLow (g : Grid) (b : Box) (l : ℕ) : ℤ :=
  ∑ k ∈ range g.buses, min (g.ptdf l k * b.low k) (g.ptdf l k * b.high k)

/-- The largest flow of line `l` over the box, ppm·kW. -/
def flowHigh (g : Grid) (b : Box) (l : ℕ) : ℤ :=
  ∑ k ∈ range g.buses, max (g.ptdf l k * b.low k) (g.ptdf l k * b.high k)

/-- Both worst flows of line `l` lie within its limit. -/
def LineSecure (g : Grid) (b : Box) (l : ℕ) : Prop :=
  -((b.limit l : ℤ) * 1000000) ≤ flowLow g b l ∧ flowHigh g b l ≤ (b.limit l : ℤ) * 1000000

/-- Every line is secure. -/
def Secure (g : Grid) (b : Box) : Prop := ∀ l < g.lines, LineSecure g b l

/-- The DC flow of line `l` for injections `p`, kW. -/
noncomputable def flow (g : Grid) (p : ℕ → ℝ) (l : ℕ) : ℝ :=
  (∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * p k) / 1000000

/-- The injections lie in the box. -/
def InBox (g : Grid) (b : Box) (p : ℕ → ℝ) : Prop :=
  ∀ k < g.buses, (b.low k : ℝ) ≤ p k ∧ p k ≤ b.high k

theorem term_bounds {a lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (a * lo) (a * hi) ≤ a * x ∧ a * x ≤ max (a * lo) (a * hi) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 ha),
      (mul_le_mul_of_nonneg_left h2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 ha),
      (mul_le_mul_of_nonpos_left h1 ha).trans (le_max_left _ _)⟩

/-- A secure line carries at most its limit for every injection in the box. -/
theorem flow_within {g : Grid} {b : Box} {l : ℕ} {p : ℕ → ℝ} (h : LineSecure g b l)
    (hp : InBox g b p) : |flow g p l| ≤ b.limit l := by
  have hlo : ((flowLow g b l : ℤ) : ℝ) ≤ ∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * p k := by
    unfold flowLow
    push_cast
    exact sum_le_sum fun k hk => (term_bounds (a := (g.ptdf l k : ℝ))
      (hp k (mem_range.mp hk)).1 (hp k (mem_range.mp hk)).2).1
  have hhi : ∑ k ∈ range g.buses, (g.ptdf l k : ℝ) * p k ≤ ((flowHigh g b l : ℤ) : ℝ) := by
    unfold flowHigh
    push_cast
    exact sum_le_sum fun k hk => (term_bounds (a := (g.ptdf l k : ℝ))
      (hp k (mem_range.mp hk)).1 (hp k (mem_range.mp hk)).2).2
  have h1 : -((b.limit l : ℝ) * 1000000) ≤ ((flowLow g b l : ℤ) : ℝ) := by exact_mod_cast h.1
  have h2 : ((flowHigh g b l : ℤ) : ℝ) ≤ (b.limit l : ℝ) * 1000000 := by exact_mod_cast h.2
  unfold flow
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

/-- A secure grid carries at most each line's limit for every injection in the box. -/
theorem secure_flows {g : Grid} {b : Box} (h : Secure g b) {p : ℕ → ℝ} (hp : InBox g b p) :
    ∀ l < g.lines, |flow g p l| ≤ b.limit l :=
  fun l hl => flow_within (h l hl) hp

open Demos.LineRating.Spec in
/-- For a secure grid and box, and for each line a conductor whose rating `r l` passes its
steady-state test, whose current is at most `κ l` times the line's flow in magnitude, and whose
limit times `κ l` is at most `r l`, every line stays at or below its `T_max` at every time up to
`t`, for every injections in the box over each line's window and every trajectories that meet the
model's premises. -/
theorem secure_lines_safe {g : Grid} {b : Box} (hsec : Secure g b)
    {P : ℕ → Profile} {Q : ℕ → Snapshot} {X : ℕ → Trajectory} {r : ℕ → ℕ} {κ : ℕ → ℝ}
    {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hpass : ∀ l < g.lines, Passes (P l) (Q l) (r l))
    (hhot : ∀ l < g.lines, (Q l).tempHigh ≤ (P l).tMax)
    (hamb : ∀ l < g.lines, (P l).ambMin ≤ (Q l).ambLow ∧ (Q l).ambHigh ≤ (P l).ambMax)
    (hx : ∀ l < g.lines, (X l).ModelUntil (P l) (Q l) t)
    (hκ : ∀ l < g.lines, 0 ≤ κ l ∧ κ l * b.limit l ≤ r l)
    (hcur : ∀ l < g.lines, ∀ u ∈ Set.Icc ((Q l).time : ℝ) t,
      |(X l).current u| ≤ κ l * |flow g (inj u) l|)
    (hinj : ∀ l < g.lines, ∀ u ∈ Set.Icc ((Q l).time : ℝ) t, InBox g b (inj u)) :
    ∀ l < g.lines, ∀ u ∈ Set.Icc ((Q l).time : ℝ) t, (X l).temp u ≤ (P l).tMax := by
  intro l hl
  refine steady_safe (hpass l hl) (hhot l hl) (hamb l hl) (hx l hl) ?_
  intro u hu
  have hf := flow_within (hsec l hl) (hinj l hl u hu)
  calc |(X l).current u| ≤ κ l * |flow g (inj u) l| := hcur l hl u hu
    _ ≤ κ l * b.limit l := mul_le_mul_of_nonneg_left hf (hκ l hl).1
    _ ≤ r l := (hκ l hl).2

end Demos.LineRating.Network.Spec
