module

public import Library.Numerics.ErrorFree.Sum2
public import Library.Numerics.ErrorFree.RoundingMul
public import Library.Numerics.Reductions.Binary64
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
The error bound of Dot2, Proposition 5.5 of Ogita, Rump, and Oishi, for any TwoProduct whose high
part `h` is the nearest-even rounding of `a b` and whose sum `h + r` lies within `η` of `a b`
(`TPGood η a b`).  With `n` pairs, `S = Σ |x_i y_i|`, `ν = 2 ^ -1075`, and `n u < 1`:
`|res - xᵀy| ≤ u |xᵀy| + γ_n² S + (1 + u) n (η + γ_n ((γ_n + 1) ν + η))`.

`dot2` folds `stepP` over the pairs: `(h, r) = TwoProduct (x, y)`, `(p', q) = TwoSum (p, h)`, and
`s' = s + (q + r)` rounded; it returns `p + s` rounded.  A rounded product of finite factors lies
within `u |x y| + ν` of the exact product (`pair_bounds`), so `|h| ≤ (1 + u) |x y| + ν` and
`|r| ≤ u |x y| + ν + η`.  The invariant `Inv` of a prefix of `k` pairs holds real numbers `Qs`, the
exact sum of the TwoSum errors, and `Qa ≥ |Qs|` with `p + Qs = Σ h` exactly,
`Qa ≤ ((1 + u) ^ (k - 1) - 1) Σ |h|`, and
`|s - (Qs + Σ r)| ≤ ((1 + u) ^ k - 1) (Qa + Σ |r|)`.  A step adds at most
`(1 + u) E + u W + ((1 + u) ^ 2 - 1) |w|` to the error `E` of `s` against the exact sum `W` of the
`q + r` (`inv_step`); the first step is exact, since `p = s = 0`.  At the end
`p + s = Σ (h + r) + E`, and `(1 + u) ((1 + u) ^ n - 1) ≤ γ_n` (`one_add_gamma'`) and
`(1 + u) ^ n - 1 ≤ γ_n` (`SumError.gamma_le`) give the bound.

No operation overflows when `(1 + u) ^ (2 n) (S + n (η + 1))` lies below the largest finite value:
every running sum, sum of errors, and their sums stay below `(1 + u) ^ (2 k) (S_k + k (η + 1))`
for the prefix of `k` pairs.
-/

namespace Library.Numerics.ErrorFree.Dot2Proof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Spec Library.Numerics.Reductions Sum2Proof

set_option exponentiation.threshold 4096

/-- What Dot2 needs of TwoProduct at a pair: finite parts, `h` the nearest-even rounding of `a b`,
and `h + r` within `η` of `a b`. -/
def TPGood (η : ℝ) (a b : Float) : Prop :=
  Finite (twoProduct a b).1.toBits ∧ val (twoProduct a b).1 = rn (val a * val b) ∧
    Finite (twoProduct a b).2.toBits ∧
    |val (twoProduct a b).1 + val (twoProduct a b).2 - val a * val b| ≤ η

/-- The exact product of a pair. -/
noncomputable def xy (ab : Float × Float) : ℝ := val ab.1 * val ab.2

/-- The value of the high part of a pair's TwoProduct. -/
noncomputable def hv (ab : Float × Float) : ℝ := val (twoProduct ab.1 ab.2).1

/-- The value of the low part of a pair's TwoProduct. -/
noncomputable def rv (ab : Float × Float) : ℝ := val (twoProduct ab.1 ab.2).2

theorem posInf_value : value (0x7FF0000000000000 : UInt64) = 2 ^ 1024 := by
  have h : Wasm.IEEE64.scaledValue (0x7FF0000000000000 : UInt64) = 2 ^ 2098 := by decide +kernel
  rw [value, h]; push_cast; norm_num

theorem negInf_value :
    value (Wasm.IEEE64.negate (0x7FF0000000000000 : UInt64)) = -2 ^ 1024 := by
  have h : Wasm.IEEE64.scaledValue (Wasm.IEEE64.negate (0x7FF0000000000000 : UInt64)) =
      -2 ^ 2098 := by decide +kernel
  rw [value, h]; push_cast; norm_num

/-- A finite word whose value is the value of the reference of `y` has `|y|` below the overflow
threshold: at or beyond it the reference is an infinity of value `± 2 ^ 1024`. -/
theorem lt_T_of_rn (w : UInt64) (hw : Finite w) (y : ℝ)
    (h : value w = value (F64SignedRounding.roundNearestEven y)) : |y| < Grid.T := by
  by_contra hc
  push Not at hc
  have hmax := Grid.abs_le_max w hw
  unfold F64SignedRounding.roundNearestEven at h
  split_ifs at h with h0
  · rw [abs_of_nonneg h0] at hc
    rw [F64PositiveRounding.reference_overflow y hc] at h
    rw [show F64PositiveRounding.positiveInfinity = 0x7FF0000000000000 from rfl, posInf_value]
      at h
    rw [h, abs_of_pos (by positivity)] at hmax
    linarith [show (2 : ℝ) ^ 971 > 0 by positivity]
  · rw [abs_of_neg (lt_of_not_ge h0)] at hc
    rw [F64PositiveRounding.reference_overflow _ hc] at h
    rw [show F64PositiveRounding.positiveInfinity = 0x7FF0000000000000 from rfl, negInf_value]
      at h
    rw [h, abs_neg, abs_of_pos (by positivity)] at hmax
    linarith [show (2 : ℝ) ^ 971 > 0 by positivity]

/-- A finite word with the value of the nearest-even rounding of `y` lies within `u |y| + ν` of
`y`, `ν = 2 ^ -1075`. -/
theorem rn_mixed (w : UInt64) (hw : Finite w) (y : ℝ)
    (h : value w = value (F64SignedRounding.roundNearestEven y)) :
    |value w - y| ≤ u * |y| + 1 / 2 ^ 1075 := by
  have hT := lt_T_of_rn w hw y h
  have hn : Grid.Nearest w y := fun v hv => by
    rw [h]; exact (Rounding.reference_nearest y hT v hv).2
  have hu : 0 ≤ u := u_pos.le
  by_cases hbig : 2 ^ 52 / 2 ^ 1074 ≤ |y|
  · have := RoundingMul.nearest_rel w y hn hT hbig
    unfold u
    linarith
  · push Not at hbig
    obtain ⟨p, ⟨v, hv, hvv⟩, hp⟩ := Grid.near_grid y 0 (by norm_num)
      (lt_of_lt_of_le hbig (by norm_num)) hT
    have h1 := hn v hv
    rw [hvv] at h1
    have h2 : (2 : ℝ) ^ 0 / 2 / 2 ^ 1074 = 1 / 2 ^ 1075 := by norm_num
    have h3 : 0 ≤ u * |y| := mul_nonneg hu (abs_nonneg _)
    linarith

/-- The bounds of a good pair: `h` within `u |x y| + ν` of `x y`, and the magnitudes of `h` and
`r`. -/
theorem pair_bounds (η : ℝ) (ab : Float × Float) (hg : TPGood η ab.1 ab.2) :
    |hv ab - xy ab| ≤ u * |xy ab| + 1 / 2 ^ 1075 ∧
      |hv ab| ≤ (1 + u) * |xy ab| + 1 / 2 ^ 1075 ∧
      |rv ab| ≤ u * |xy ab| + 1 / 2 ^ 1075 + η ∧
      |hv ab + rv ab - xy ab| ≤ η := by
  obtain ⟨hf, hrn, -, he⟩ := hg
  have h1 : |hv ab - xy ab| ≤ u * |xy ab| + 1 / 2 ^ 1075 := rn_mixed _ hf _ hrn
  refine ⟨h1, ?_, ?_, he⟩
  · have := abs_sub_abs_le_abs_sub (hv ab) (xy ab)
    linarith
  · have e : rv ab = (hv ab + rv ab - xy ab) - (hv ab - xy ab) := by ring
    rw [e]
    have := abs_sub (hv ab + rv ab - xy ab) (hv ab - xy ab)
    unfold hv rv xy at *
    linarith

/-- A sum over a list of terms bounded by `c g + d` is at most `c Σ g + k d`. -/
theorem list_sum_le {α : Type} (l : List α) (f g : α → ℝ) (c d : ℝ)
    (h : ∀ a ∈ l, f a ≤ c * g a + d) :
    (l.map f).sum ≤ c * (l.map g).sum + l.length * d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    push_cast
    linarith

/-- `(1 + u) ^ (n + 1) (1 - n u) ≤ 1 + u - n u ^ 2`. -/
theorem pow_bound (n : ℕ) : (1 + u) ^ (n + 1) * (1 - n * u) ≤ 1 + u - n * u ^ 2 := by
  have hu : 0 ≤ u := u_pos.le
  induction n with
  | zero => simp
  | succ n ih =>
    have hP : 0 ≤ (1 + u) ^ (n + 1) := by positivity
    have hB : 1 + ((n + 1 : ℕ) : ℝ) * u ≤ (1 + u) ^ (n + 1) :=
      one_add_mul_le_pow (by linarith) (n + 1)
    push_cast at hB ih ⊢
    have e : (1 + u) ^ (n + 1 + 1) = (1 + u) * (1 + u) ^ (n + 1) := by rw [pow_succ']
    rw [e]
    have h1 : (1 + u) * ((1 + u) ^ (n + 1) * (1 - n * u)) ≤ (1 + u) * (1 + u - n * u ^ 2) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : (1 + u) * (u * (1 + (n + 1) * u)) ≤ (1 + u) * (u * (1 + u) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hu) (by linarith)
    have h3 : 0 ≤ (n : ℝ) * u ^ 2 + (2 * n + 1) * u ^ 3 := by positivity
    nlinarith [h1, h2, h3]

/-- `(1 + u) ((1 + u) ^ n - 1) ≤ γ_n` for `n u < 1`. -/
theorem one_add_gamma' (n : ℕ) (hn : n * u < 1) : (1 + u) * ((1 + u) ^ n - 1) ≤ gamma n := by
  have hpos : 0 < 1 - n * u := by linarith
  unfold gamma
  rw [le_div_iff₀ hpos]
  have h := pow_bound n
  have e : (1 + u) ^ (n + 1) = (1 + u) * (1 + u) ^ n := by rw [pow_succ']
  rw [e] at h
  nlinarith [h]

/-- `(1 + u) ^ n - 1 ≤ γ_n` for `n u < 1`. -/
theorem gamma'_le (n : ℕ) (hn : n * u < 1) : (1 + u) ^ n - 1 ≤ gamma n :=
  SumError.gamma_le u u_pos.le n hn

/-- One step of Dot2 on a pair `(x, y)`. -/
def stepP (st : Float × Float) (ab : Float × Float) : Float × Float :=
  ((twoSum st.1 (twoProduct ab.1 ab.2).1).1,
    st.2 + ((twoSum st.1 (twoProduct ab.1 ab.2).1).2 + (twoProduct ab.1 ab.2).2))

/-- Dot2's state after a list of pairs. -/
def runD (l : List (Float × Float)) : Float × Float := l.foldl stepP (0.0, 0.0)

theorem runD_append (l : List (Float × Float)) (ab : Float × Float) :
    runD (l ++ [ab]) = stepP (runD l) ab := by
  simp [runD, List.foldl_append]

/-- The sum of the magnitudes of the high parts. -/
noncomputable def Hs (l : List (Float × Float)) : ℝ := (l.map fun ab => |hv ab|).sum

/-- The sum of the magnitudes of the low parts. -/
noncomputable def Ra (l : List (Float × Float)) : ℝ := (l.map fun ab => |rv ab|).sum

/-- The sum of the magnitudes of the exact products. -/
noncomputable def Sx (l : List (Float × Float)) : ℝ := (l.map fun ab => |xy ab|).sum

/-- The invariant of Dot2's state after a list of `k` pairs: `p + Qs = Σ h` exactly, `Qa` bounds
`|Qs|` with `Qa ≤ ((1 + u) ^ (k - 1) - 1) Σ |h|`, and `s` lies within
`((1 + u) ^ k - 1) (Qa + Σ |r|)` of `Qs + Σ r`. -/
def Inv (l : List (Float × Float)) (st : Float × Float) : Prop :=
  ∃ Qs Qa : ℝ, Finite st.1.toBits ∧ Finite st.2.toBits ∧ val st.1 + Qs = (l.map hv).sum ∧
    |Qs| ≤ Qa ∧ Qa ≤ ((1 + u) ^ (l.length - 1) - 1) * Hs l ∧
    |val st.2 - (Qs + (l.map rv).sum)| ≤ ((1 + u) ^ l.length - 1) * (Qa + Ra l)

theorem inv_nil : Inv [] (runD []) :=
  ⟨0, 0, finite_zero, finite_zero, by simp [runD, val_zero], by simp, by simp [Hs],
    by simp [runD, val_zero, Ra]⟩

theorem hs_le (η : ℝ) (l : List (Float × Float)) (hg : ∀ c ∈ l, TPGood η c.1 c.2) :
    Hs l ≤ (1 + u) * Sx l + l.length * (1 / 2 ^ 1075) :=
  list_sum_le l _ _ _ _ fun c hc => (pair_bounds η c (hg c hc)).2.1

theorem ra_le (η : ℝ) (l : List (Float × Float)) (hg : ∀ c ∈ l, TPGood η c.1 c.2) :
    Ra l ≤ u * Sx l + l.length * (1 / 2 ^ 1075 + η) :=
  list_sum_le l _ _ _ _ fun c hc => by
    have := (pair_bounds η c (hg c hc)).2.2.1
    linarith

/-! ### Real inequalities of a step -/

theorem z_bounds (u η ν k Sl X Hl Hx Rl Rx : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hη : 0 ≤ η)
    (hν1 : ν ≤ 1) (hk : 0 ≤ k) (hS : 0 ≤ Sl) (hX : 0 ≤ X)
    (hHs : Hl ≤ (1 + u) * Sl + k * ν) (hHx : Hx ≤ (1 + u) * X + ν)
    (hRa : Rl ≤ u * Sl + k * (ν + η)) (hRx : Rx ≤ u * X + ν + η) :
    Hl + Hx ≤ (1 + u) * (Sl + X + (k + 1) * (η + 1)) ∧ Rl + Rx ≤ Sl + X + (k + 1) * (η + 1) := by
  have h1 : ν ≤ (1 + u) * (η + 1) := by nlinarith
  have h2 : (k + 1) * ν ≤ (k + 1) * ((1 + u) * (η + 1)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : u * Sl ≤ Sl := by nlinarith
  have h4 : u * X ≤ X := by nlinarith
  have h5 : (k + 1) * (ν + η) ≤ (k + 1) * (η + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor <;> nlinarith

theorem ts_bound (u ρ c1 Hl Hx Qa Z : ℝ) (hc1ρ : c1 ≤ ρ) (hc1 : 1 ≤ c1)
    (hQa : Qa ≤ (c1 - 1) * Hl) (hHl : 0 ≤ Hl) (hHx : 0 ≤ Hx) (hHZ : Hl + Hx ≤ (1 + u) * Z) :
    Hl + Hx + Qa ≤ (1 + u) * ρ * Z := by
  have h1 : (c1 - 1) * Hl ≤ (c1 - 1) * (Hl + Hx) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : c1 * (Hl + Hx) ≤ ρ * (Hl + Hx) := mul_le_mul_of_nonneg_right hc1ρ (by linarith)
  have h3 : ρ * (Hl + Hx) ≤ ρ * ((1 + u) * Z) := mul_le_mul_of_nonneg_left hHZ (by linarith)
  linarith

theorem qa_bound (u ρ c1 Hl Hx Qa q : ℝ) (hu : 0 ≤ u) (hsucc : (1 + u) * c1 = ρ) (hc1 : 1 ≤ c1)
    (hQa : Qa ≤ (c1 - 1) * Hl) (hq : q ≤ u * (Hl + Hx + Qa)) (hHx : 0 ≤ Hx) :
    Qa + q ≤ (ρ - 1) * (Hl + Hx) := by
  have h5 : (1 + u) * Qa ≤ (1 + u) * ((c1 - 1) * Hl) := mul_le_mul_of_nonneg_left hQa (by linarith)
  have h6 : (1 + u) * ((c1 - 1) * Hl) = (ρ - 1 - u) * Hl := by rw [← hsucc]; ring
  have hge : 1 + u ≤ ρ := by rw [← hsucc]; nlinarith
  have h7 : (ρ - 1 - u) * Hl ≤ (ρ - 1 - u) * (Hl + Hx) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : u * (Hl + Hx + Qa) = u * (Hl + Hx) + u * Qa := by ring
  nlinarith

theorem w_bound (u ρ Hl Hx Qa' Rl Rx Z : ℝ) (hu : 0 ≤ u) (hρ : 1 ≤ ρ) (hZ : 0 ≤ Z)
    (hQa' : Qa' ≤ (ρ - 1) * (Hl + Hx)) (hHZ : Hl + Hx ≤ (1 + u) * Z) (hRZ : Rl + Rx ≤ Z) :
    Qa' + (Rl + Rx) ≤ (1 + u) * ρ * Z := by
  have h1 : (ρ - 1) * (Hl + Hx) ≤ (ρ - 1) * ((1 + u) * Z) := mul_le_mul_of_nonneg_left hHZ (by linarith)
  have h2 : 0 ≤ u * Z := mul_nonneg hu hZ
  nlinarith

/-- The sum of `s` and the rounded `q + r`, against the bounds of the invariant. -/
theorem sw_bound (u ρ Qa Rl q Rx W E A D1 : ℝ) (hu : 0 ≤ u)
    (hW : |W| ≤ Qa + Rl) (hE : |E| ≤ (ρ - 1) * (Qa + Rl)) (hA : |A| ≤ q + Rx)
    (hD1 : |D1| ≤ u * |A|) :
    |W + E + A + D1| ≤ ρ * (Qa + Rl) + (1 + u) * (q + Rx) := by
  have h1 := abs_add_le (W + E + A) D1
  have h2 := abs_add_le (W + E) A
  have h3 := abs_add_le W E
  have h4 : u * |A| ≤ u * (q + Rx) := mul_le_mul_of_nonneg_left hA hu
  linarith

/-- The error of `s'` against the new exact sum, for a step after the first. -/
theorem err_bound (u ρ Qa Rl q Rx W E A D1 D2 : ℝ) (hu : 0 ≤ u)
    (hk : (1 + u) ^ 2 ≤ (1 + u) * ρ) (hW : |W| ≤ Qa + Rl) (hE : |E| ≤ (ρ - 1) * (Qa + Rl))
    (hA : |A| ≤ q + Rx) (hD1 : |D1| ≤ u * |A|)
    (hD2 : |D2| ≤ u * |W + E + A + D1|) :
    |D2 + E + D1| ≤ ((1 + u) * ρ - 1) * (Qa + q + (Rl + Rx)) := by
  have hsw := sw_bound u ρ Qa Rl q Rx W E A D1 hu hW hE hA hD1
  have h1 := abs_add_le (D2 + E) D1
  have h2 := abs_add_le D2 E
  have h3 : u * |W + E + A + D1| ≤ u * (ρ * (Qa + Rl) + (1 + u) * (q + Rx)) :=
    mul_le_mul_of_nonneg_left hsw hu
  have h4 : u * |A| ≤ u * (q + Rx) := mul_le_mul_of_nonneg_left hA hu
  have hqR : 0 ≤ q + Rx := le_trans (abs_nonneg _) hA
  have h5 : ((1 + u) ^ 2 - 1) * (q + Rx) ≤ ((1 + u) * ρ - 1) * (q + Rx) :=
    mul_le_mul_of_nonneg_right (by linarith) hqR
  nlinarith

/-! ### The steps -/

theorem stepP_eq (p s : Float) (ab : Float × Float) :
    stepP (p, s) ab = ((twoSum p (twoProduct ab.1 ab.2).1).1,
      s + ((twoSum p (twoProduct ab.1 ab.2).1).2 + (twoProduct ab.1 ab.2).2)) := rfl

/-- The first step of Dot2 keeps the invariant: `p = s = 0`, so the TwoSum error is 0 and both
additions are exact. -/
theorem inv_first (η : ℝ) (ab : Float × Float) (st : Float × Float) (hI : Inv [] st)
    (hg : TPGood η ab.1 ab.2) : Inv [ab] (stepP st ab) := by
  obtain ⟨p, s⟩ := st
  obtain ⟨Qs, Qa, hpf, hsf, hP, hQs, hQa, he⟩ := hI
  dsimp only at hpf hsf hP he
  simp only [List.length_nil, Nat.zero_sub, pow_zero, sub_self, zero_mul, List.map_nil,
    List.sum_nil] at hP hQa he
  have hQs0 : Qs = 0 := abs_nonpos_iff.mp (le_trans hQs hQa)
  have hp0 : val p = 0 := by linarith
  have hs0 : val s = 0 := by
    rw [hQs0, add_zero] at he
    exact abs_nonpos_iff.mp he |> sub_eq_zero.mp
  obtain ⟨hhf, hrn, hrf, heps⟩ := hg
  have hT1 : |val p + val (twoProduct ab.1 ab.2).1| < overflow := by
    rw [hp0, zero_add]; exact Grid.abs_lt_T _ hhf
  obtain ⟨hsf1, -, -⟩ := add_facts p _ hpf hhf hT1
  obtain ⟨hp'f, -, hqf, hsum⟩ := TwoSumProof.twoSum_eft_of_lt p _ hpf hhf hsf1
    (by rw [hp0, abs_zero]; exact maxFinite_pos)
  obtain ⟨-, -, hnear1⟩ := add_facts p _ hpf hhf hT1
  rw [stepP_eq]
  have hs1 : (twoSum p (twoProduct ab.1 ab.2).1).1 = p + (twoProduct ab.1 ab.2).1 := rfl
  rw [hs1] at hp'f hsum ⊢
  generalize (twoSum p (twoProduct ab.1 ab.2).1).2 = q at hqf hsum ⊢
  have hq0 : val q = 0 := by
    have h0 := abs_nonpos_iff.mp (hnear1.trans (by rw [hp0, abs_zero]))
    linarith
  have hT2 : |val q + val (twoProduct ab.1 ab.2).2| < overflow := by
    rw [hq0, zero_add]; exact Grid.abs_lt_T _ hrf
  obtain ⟨hwf, -, hnear2⟩ := add_facts q _ hqf hrf hT2
  have hw : val (q + (twoProduct ab.1 ab.2).2) = val (twoProduct ab.1 ab.2).2 := by
    have h0 := abs_nonpos_iff.mp (hnear2.trans (by rw [hq0, abs_zero]))
    linarith
  have hT3 : |val s + val (q + (twoProduct ab.1 ab.2).2)| < overflow := by
    rw [hs0, zero_add]; exact Grid.abs_lt_T _ hwf
  obtain ⟨hs'f, -, hnear3⟩ := add_facts s _ hsf hwf hT3
  have hs' : val (s + (q + (twoProduct ab.1 ab.2).2)) = val (twoProduct ab.1 ab.2).2 := by
    have h0 := abs_nonpos_iff.mp (hnear3.trans (by rw [hs0, abs_zero]))
    linarith
  refine ⟨val q, 0, hp'f, hs'f, ?_, by rw [hq0, abs_zero], by simp, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hv]
    linarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hs', hq0,
      List.length_cons, List.length_nil, zero_add, pow_one, rv, Ra]
    rw [sub_self, abs_zero]
    exact mul_nonneg (by linarith [u_pos]) (by positivity)

/-- A step of Dot2 after the first keeps the invariant for a good pair, when
`(1 + u) ^ (2 (k + 1)) (S' + (k + 1) (η + 1)) < maxFinite` for the new prefix of `k + 1` pairs. -/
theorem inv_succ (η : ℝ) (hη : 0 ≤ η) (l : List (Float × Float)) (hl : l ≠ [])
    (ab : Float × Float) (st : Float × Float) (hI : Inv l st)
    (hgl : ∀ c ∈ l, TPGood η c.1 c.2) (hg : TPGood η ab.1 ab.2)
    (hov : (1 + u) ^ (2 * (l.length + 1)) * (Sx l + |xy ab| + (l.length + 1) * (η + 1)) <
      maxFinite) :
    Inv (l ++ [ab]) (stepP st ab) := by
  obtain ⟨p, s⟩ := st
  obtain ⟨Qs, Qa, hpf, hsf, hP, hQs, hQa, he⟩ := hI
  dsimp only at hpf hsf hP he
  obtain ⟨hhf, hrn, hrf, heps⟩ := hg
  obtain ⟨-, b2, b3, -⟩ := pair_bounds η ab ⟨hhf, hrn, hrf, heps⟩
  have hHs := hs_le η l hgl
  have hRa := ra_le η l hgl
  have hu := u_pos
  have hu1 : u ≤ 1 := by unfold u; norm_num
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have hmaxT := maxFinite_lt
  have hHs0 : 0 ≤ Hs l := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hRa0 : 0 ≤ Ra l := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hSx0 : 0 ≤ Sx l := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hHsum : |(l.map hv).sum| ≤ Hs l := SumError.abs_sum_le l hv
  have hRsum : |(l.map rv).sum| ≤ Ra l := SumError.abs_sum_le l rv
  have hQa0 : 0 ≤ Qa := le_trans (abs_nonneg _) hQs
  have hk1 : 1 ≤ l.length := List.length_pos_iff.mpr hl
  have hHs' : Hs (l ++ [ab]) = Hs l + |hv ab| := by simp [Hs]
  have hRa' : Ra (l ++ [ab]) = Ra l + |rv ab| := by simp [Ra]
  have hsh : ((l ++ [ab]).map hv).sum = (l.map hv).sum + hv ab := by simp
  have hsr : ((l ++ [ab]).map rv).sum = (l.map rv).sum + rv ab := by simp
  have hlen : (l ++ [ab]).length = l.length + 1 := by simp
  unfold Inv
  rw [hHs', hRa', hsh, hsr, hlen]
  generalize l.length = k at hQa he hHs hRa hov hk1 ⊢
  generalize Hs l = Hl at hHs0 hQa hHs hHsum ⊢
  generalize Ra l = Rl at hRa0 he hRa hRsum ⊢
  generalize Sx l = Sl at hSx0 hHs hRa hov
  generalize (l.map hv).sum = Hsum at hP hHsum ⊢
  generalize (l.map rv).sum = Rsum at he hRsum ⊢
  -- powers of `1 + u`
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = (1 + u) ^ k := ⟨_, rfl⟩
  obtain ⟨c1, hc1d⟩ : ∃ c1 : ℝ, c1 = (1 + u) ^ (k - 1) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c1 := by rw [hc1d]; exact one_le_pow₀ h1u
  have hsucc : (1 + u) * c1 = ρ := by
    rw [hc1d, hρd, ← pow_succ', Nat.sub_add_cancel hk1]
  have hρ1 : 1 ≤ ρ := by rw [← hsucc]; exact one_le_mul_of_one_le_of_one_le h1u hc1
  have hc1ρ : c1 ≤ ρ := by rw [← hsucc]; exact le_mul_of_one_le_left (by linarith only [hc1]) h1u
  have hρu : 1 + u ≤ ρ := by rw [← hsucc]; exact le_mul_of_one_le_right (by linarith only [hu]) hc1
  have hρ2 : (1 + u) ^ (2 * (k + 1)) = ((1 + u) * ρ) * ((1 + u) * ρ) := by
    rw [pow_mul', sq, pow_succ', hρd]
  rw [hρ2] at hov
  rw [← hc1d] at hQa
  rw [← hρd] at he
  rw [show k + 1 - 1 = k from rfl, ← hρd, pow_succ', ← hρd]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = Sl + |xy ab| + (k + 1) * (η + 1) := ⟨_, rfl⟩
  rw [← hZd] at hov
  have hZ0 : 0 ≤ Z := by rw [hZd]; positivity
  obtain ⟨hHZ, hRZ⟩ := z_bounds u η (1 / 2 ^ 1075) k Sl |xy ab| Hl |hv ab| Rl |rv ab| hu.le hu1
    hη (by norm_num) hk0 hSx0 (abs_nonneg _) hHs b2 hRa b3
  rw [← hZd] at hHZ hRZ
  have hR1 : 1 ≤ (1 + u) * ρ := one_le_mul_of_one_le_of_one_le h1u hρ1
  have hbig : (1 + u) * ρ * Z ≤ (1 + u) * ρ * ((1 + u) * ρ) * Z := by
    have h0 : 0 ≤ (1 + u) * ρ * Z := mul_nonneg (by linarith only [hR1]) hZ0
    calc (1 + u) * ρ * Z = 1 * ((1 + u) * ρ * Z) := by ring
      _ ≤ ((1 + u) * ρ) * ((1 + u) * ρ * Z) := mul_le_mul_of_nonneg_right hR1 h0
      _ = (1 + u) * ρ * ((1 + u) * ρ) * Z := by ring
  have hfin : (1 + u) * ρ * Z < maxFinite := lt_of_le_of_lt hbig hov
  -- (1) the TwoSum of `p` and `h`
  have hpb : |val p| ≤ Hl + Qa := by
    rw [show val p = Hsum - Qs by linarith]
    calc |Hsum - Qs| ≤ |Hsum| + |Qs| := abs_sub _ _
      _ ≤ Hl + Qa := by linarith only [hHsum, hQs]
  have hts := ts_bound u ρ c1 Hl |hv ab| Qa Z hc1ρ hc1 hQa hHs0 (abs_nonneg _) hHZ
  have hhv : val (twoProduct ab.1 ab.2).1 = hv ab := rfl
  have hrv : val (twoProduct ab.1 ab.2).2 = rv ab := rfl
  have hph : |val p + hv ab| ≤ Hl + |hv ab| + Qa := by
    have := abs_add_le (val p) (hv ab); linarith only [this, hpb]
  have hplt : |val p| < maxFinite := by linarith only [abs_nonneg (hv ab), hpb, hts, hfin]
  have hphT : |val p + val (twoProduct ab.1 ab.2).1| < overflow := by
    rw [hhv]; linarith only [hph, hts, hfin, hmaxT]
  obtain ⟨hsf1, hrel1, hnear1⟩ := add_facts p _ hpf hhf hphT
  obtain ⟨hp'f, -, hqf, hsum⟩ := TwoSumProof.twoSum_eft_of_lt p _ hpf hhf hsf1 hplt
  rw [stepP_eq]
  have hs1 : (twoSum p (twoProduct ab.1 ab.2).1).1 = p + (twoProduct ab.1 ab.2).1 := rfl
  rw [hs1] at hp'f hsum ⊢
  generalize (twoSum p (twoProduct ab.1 ab.2).1).2 = q at hqf hsum ⊢
  rw [hhv] at hsum hrel1 hnear1
  have hq1 : |val q| ≤ u * (Hl + |hv ab| + Qa) := by
    have e : val q = -(val (p + (twoProduct ab.1 ab.2).1) - (val p + hv ab)) := by linarith only [hsum]
    rw [e, abs_neg]
    exact hrel1.trans (mul_le_mul_of_nonneg_left hph hu.le)
  -- (2) the errors' magnitudes
  have hQa' := qa_bound u ρ c1 Hl |hv ab| Qa |val q| hu.le hsucc hc1 hQa hq1 (abs_nonneg _)
  have hwb := w_bound u ρ Hl |hv ab| (Qa + |val q|) Rl |rv ab| Z hu.le hρ1 hZ0 hQa' hHZ hRZ
  -- (3) `w = q + r`
  have hA : |val q + rv ab| ≤ |val q| + |rv ab| := abs_add_le _ _
  have hqrT : |val q + val (twoProduct ab.1 ab.2).2| < overflow := by
    have : |val q| + |rv ab| ≤ Qa + |val q| + (Rl + |rv ab|) := by linarith only [hQa0, hRa0]
    rw [hrv]; linarith only [this, hA, hwb, hfin, hmaxT]
  obtain ⟨hwf, hrel2, -⟩ := add_facts q _ hqf hrf hqrT
  rw [hrv] at hrel2
  -- (4) `s' = s + w`
  have hW : |Qs + Rsum| ≤ Qa + Rl := by
    have := abs_add_le Qs Rsum; linarith only [this, hQs, hRsum]
  have hsw := sw_bound u ρ Qa Rl |val q| |rv ab| (Qs + Rsum) (val s - (Qs + Rsum)) (val q + rv ab)
    (val (q + (twoProduct ab.1 ab.2).2) - (val q + rv ab)) hu.le hW he hA hrel2
  have e4 : Qs + Rsum + (val s - (Qs + Rsum)) + (val q + rv ab) +
      (val (q + (twoProduct ab.1 ab.2).2) - (val q + rv ab)) =
      val s + val (q + (twoProduct ab.1 ab.2).2) := by ring
  rw [e4] at hsw
  have hswT : |val s + val (q + (twoProduct ab.1 ab.2).2)| < overflow := by
    have h1 : ρ * (Qa + Rl) ≤ ((1 + u) * ρ) * (Qa + Rl) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith only [hρ1]) h1u)
        (by linarith only [hQa0, hRa0])
    have h2 : (1 + u) * (|val q| + |rv ab|) ≤ ((1 + u) * ρ) * (|val q| + |rv ab|) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hu]) hρ1)
        (by positivity)
    have h3 : (1 + u) * ρ * (Qa + |val q| + (Rl + |rv ab|)) ≤ (1 + u) * ρ * ((1 + u) * ρ * Z) :=
      mul_le_mul_of_nonneg_left hwb (by linarith only [hR1])
    have h4 : (1 + u) * ρ * ((1 + u) * ρ * Z) = (1 + u) * ρ * ((1 + u) * ρ) * Z := by ring
    linarith only [hsw, h1, h2, h3, h4, hov, hmaxT]
  obtain ⟨hs'f, hrel3, -⟩ := add_facts s _ hsf hwf hswT
  -- (5) the invariant
  refine ⟨Qs + val q, Qa + |val q|, hp'f, hs'f, by linarith only [hsum, hP], ?_, hQa', ?_⟩
  · have := abs_add_le Qs (val q); linarith only [this, hQs]
  · have hk2 : (1 + u) ^ 2 ≤ (1 + u) * ρ := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hρu (by linarith only [hu])
    have herr := err_bound u ρ Qa Rl |val q| |rv ab| (Qs + Rsum) (val s - (Qs + Rsum)) (val q + rv ab)
      (val (q + (twoProduct ab.1 ab.2).2) - (val q + rv ab))
      (val (s + (q + (twoProduct ab.1 ab.2).2)) - (val s + val (q + (twoProduct ab.1 ab.2).2)))
      hu.le hk2 hW he hA hrel2 (by rw [e4]; exact hrel3)
    have e5 : val (s + (q + (twoProduct ab.1 ab.2).2)) - (Qs + val q + (Rsum + rv ab)) =
        val (s + (q + (twoProduct ab.1 ab.2).2)) - (val s + val (q + (twoProduct ab.1 ab.2).2)) +
          (val s - (Qs + Rsum)) + (val (q + (twoProduct ab.1 ab.2).2) - (val q + rv ab)) := by ring
    rw [e5]
    exact herr

#print axioms inv_succ
/-- The invariant holds after every list of good pairs with
`(1 + u) ^ (2 k) (S + k (η + 1)) < maxFinite`. -/
theorem run_inv (η : ℝ) (hη : 0 ≤ η) (l : List (Float × Float))
    (hg : ∀ c ∈ l, TPGood η c.1 c.2)
    (hov : (1 + u) ^ (2 * l.length) * (Sx l + l.length * (η + 1)) < maxFinite) :
    Inv l (runD l) := by
  induction l using List.reverseRecOn with
  | nil => exact inv_nil
  | append_singleton l ab ih =>
    rw [runD_append]
    have hgl : ∀ c ∈ l, TPGood η c.1 c.2 := fun c hc => hg c (by simp [hc])
    have hgab : TPGood η ab.1 ab.2 := hg ab (by simp)
    by_cases hl : l = []
    · subst hl
      exact inv_first η ab _ inv_nil hgab
    · have hlen : (l ++ [ab]).length = l.length + 1 := by simp
      have hSx : Sx (l ++ [ab]) = Sx l + |xy ab| := by simp [Sx]
      rw [hlen, hSx] at hov
      push_cast at hov
      refine inv_succ η hη l hl ab _ (ih hgl ?_) hgl hgab hov
      have hu := u_pos
      have h1u : (1 : ℝ) ≤ 1 + u := by linarith
      have hS0 : 0 ≤ Sx l := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
      have hp : (1 + u) ^ (2 * l.length) ≤ (1 + u) ^ (2 * (l.length + 1)) :=
        pow_le_pow_right₀ h1u (by omega)
      have hk : Sx l + l.length * (η + 1) ≤ Sx l + |xy ab| + (l.length + 1) * (η + 1) := by
        have := abs_nonneg (xy ab); nlinarith
      calc (1 + u) ^ (2 * l.length) * (Sx l + l.length * (η + 1))
          ≤ (1 + u) ^ (2 * (l.length + 1)) * (Sx l + l.length * (η + 1)) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ ≤ (1 + u) ^ (2 * (l.length + 1)) * (Sx l + |xy ab| + (l.length + 1) * (η + 1)) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ < maxFinite := hov

/-- The final real inequalities: the size of `p + s`, and the error of the result. -/
theorem final_real (u g γ n S D η ν Eps E Qa Ra Hs c1 δ : ℝ) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hgγ : g ≤ γ) (hgγ' : (1 + u) * g ≤ γ) (hc : (1 + u) * c1 = g + 1) (hc1 : 1 ≤ c1)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hn : 0 ≤ n) (hS : 0 ≤ S) (hD : |D| ≤ S)
    (hEps : |Eps| ≤ n * η) (hQa : Qa ≤ (c1 - 1) * Hs) (hHs : Hs ≤ (1 + u) * S + n * ν)
    (hRa : Ra ≤ u * S + n * (ν + η)) (hE : |E| ≤ g * (Qa + Ra)) :
    |D + Eps + E| ≤ (g + 1) ^ 2 * (S + n * (η + 1)) ∧
      (|δ| ≤ u * |D + Eps + E| →
        |δ + Eps + E| ≤ u * |D| + γ ^ 2 * S + (1 + u) * n * (η + γ * ((γ + 1) * ν + η))) := by
  -- `Qa + Ra ≤ g S + n ((g + 1) ν + η)`
  have h1 : (c1 - 1) * Hs ≤ (c1 - 1) * ((1 + u) * S + n * ν) :=
    mul_le_mul_of_nonneg_left hHs (by linarith only [hc1])
  have hcg : c1 - 1 ≤ g := by
    have : c1 ≤ (1 + u) * c1 := le_mul_of_one_le_left (by linarith only [hc1]) (by linarith only [hu])
    linarith only [this, hc]
  have h2 : (c1 - 1) * (n * ν) ≤ g * (n * ν) :=
    mul_le_mul_of_nonneg_right hcg (mul_nonneg hn hν)
  have h3 : (c1 - 1) * ((1 + u) * S) = (g - u) * S := by
    have : (c1 - 1) * (1 + u) = g - u := by linarith only [hc]
    rw [← mul_assoc, this]
  have hW : Qa + Ra ≤ g * S + n * ((g + 1) * ν + η) := by
    linarith only [hQa, h1, h2, h3, hRa]
  have hEb : |E| ≤ g * (g * S + n * ((g + 1) * ν + η)) :=
    hE.trans (mul_le_mul_of_nonneg_left hW hg)
  have hsum := abs_add_le (D + Eps) E
  have hsum2 := abs_add_le D Eps
  have hγ0 : 0 ≤ γ := le_trans hg hgγ
  constructor
  · have a : (g + 1) * ν ≤ (g + 1) * 1 := mul_le_mul_of_nonneg_left hν1 (by linarith only [hg])
    have b : (g + 1) * 1 ≤ (g + 1) * (η + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hη]) (by linarith only [hg])
    have c : 0 ≤ g * η := mul_nonneg hg hη
    have h4a : (g + 1) * ν + η ≤ (g + 1) * (η + 1) := by linarith only [a, b, c]
    have h4b : n * ((g + 1) * ν + η) ≤ n * ((g + 1) * (η + 1)) := mul_le_mul_of_nonneg_left h4a hn
    have h4c : 0 ≤ g * S := mul_nonneg hg hS
    have h4 : g * S + n * ((g + 1) * ν + η) ≤ (g + 1) * (S + n * (η + 1)) := by
      linarith only [h4b, h4c, hS]
    have h5 : g * (g * S + n * ((g + 1) * ν + η)) ≤ g * ((g + 1) * (S + n * (η + 1))) :=
      mul_le_mul_of_nonneg_left h4 hg
    have hZ0 : 0 ≤ S + n * (η + 1) := by positivity
    have hZ1 : S + n * (η + 1) ≤ (g + 1) * (S + n * (η + 1)) :=
      le_mul_of_one_le_left hZ0 (by linarith only [hg])
    have hZ2 : n * η ≤ n * (η + 1) := mul_le_mul_of_nonneg_left (by linarith only) hn
    linarith only [hsum, hsum2, hD, hEps, hEb, h5, hZ1, hZ2]
  · intro hδ
    have h8 : |δ + Eps + E| ≤ |δ| + |Eps + E| := by
      rw [add_assoc]; exact abs_add_le _ _
    have h9 : |D + Eps + E| ≤ |D| + |Eps + E| := by
      rw [add_assoc]; exact abs_add_le _ _
    have h10 : |Eps + E| ≤ n * η + g * (g * S + n * ((g + 1) * ν + η)) := by
      have := abs_add_le Eps E
      linarith only [this, hEps, hEb]
    have h11 : u * |D + Eps + E| ≤ u * (|D| + |Eps + E|) := mul_le_mul_of_nonneg_left h9 hu
    have h16 : (1 + u) * |Eps + E| ≤ (1 + u) * (n * η + g * (g * S + n * ((g + 1) * ν + η))) :=
      mul_le_mul_of_nonneg_left h10 (by linarith only [hu])
    have h12 : (1 + u) * g * g ≤ γ * γ := by
      have a := mul_le_mul_of_nonneg_right hgγ' hg
      have b := mul_le_mul_of_nonneg_left hgγ hγ0
      linarith only [a, b]
    have h13 : g * ((g + 1) * ν + η) ≤ γ * ((γ + 1) * ν + η) := by
      have a := mul_le_mul_of_nonneg_right (by linarith only [hgγ] : g + 1 ≤ γ + 1) hν
      have : (g + 1) * ν + η ≤ (γ + 1) * ν + η := by linarith only [a]
      exact mul_le_mul hgγ this (by positivity) hγ0
    have h14 : (1 + u) * n * (g * ((g + 1) * ν + η)) ≤ (1 + u) * n * (γ * ((γ + 1) * ν + η)) :=
      mul_le_mul_of_nonneg_left h13 (mul_nonneg (by linarith only [hu]) hn)
    have h15 : (1 + u) * g * g * S ≤ γ * γ * S := mul_le_mul_of_nonneg_right h12 hS
    have hsq : γ ^ 2 = γ * γ := sq γ
    linarith only [h8, hδ, h11, h16, h14, h15, hsq]

theorem sum_sub3 (l : List (Float × Float)) (f g h : Float × Float → ℝ) :
    (l.map f).sum + (l.map g).sum - (l.map h).sum = (l.map fun c => f c + g c - h c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem dot2_run (xs ys : Array Float) (hn : xs.size < 2 ^ 64) :
    dot2 xs ys = (runD ((List.range xs.size).map fun i => (xs[i]!, ys[i]!))).1 +
      (runD ((List.range xs.size).map fun i => (xs[i]!, ys[i]!))).2 := by
  unfold dot2 runD
  rw [Binary64.loop_eq_foldl, LeanExe.Dialect.size_toUInt64 xs hn, List.foldl_map]
  have h : (List.range xs.size).foldl (fun acc i => dot2Step xs ys (UInt64.ofNat i) acc)
      (0.0, 0.0) = (List.range xs.size).foldl (fun acc i => stepP acc (xs[i]!, ys[i]!))
      (0.0, 0.0) := by
    refine List.foldl_ext _ _ _ fun acc i hi => ?_
    have hi' : (UInt64.ofNat i).toNat = i :=
      UInt64.toNat_ofNat_of_lt' (lt_trans (List.mem_range.mp hi) hn)
    obtain ⟨p, s⟩ := acc
    simp only [dot2Step, hi']
    rfl
  rw [h]

#print axioms run_inv
/-- The pairs of `dot2`: the elements of `xs` with the elements of `ys` at the same indices, a
missing element of `ys` reading as 0. -/
def pairs (xs ys : Array Float) : List (Float × Float) :=
  (List.range xs.size).map fun i => (xs[i]!, ys[i]!)

theorem dot2_pairs (xs ys : Array Float) (hn : xs.size < 2 ^ 64) :
    dot2 xs ys = (runD (pairs xs ys)).1 + (runD (pairs xs ys)).2 := dot2_run xs ys hn

theorem pairs_length (xs ys : Array Float) : (pairs xs ys).length = xs.size := by simp [pairs]

theorem pairs_sum (xs ys : Array Float) (f : Float → Float → ℝ) :
    ∑ i : Fin xs.size, f xs[i] ys[i.1]! = ((pairs xs ys).map fun c => f c.1 c.2).sum := by
  have h : ∀ i : Fin xs.size, f xs[i] ys[i.1]! = (fun j : ℕ => f xs[j]! ys[j]!) i := fun i => by
    simp
  rw [Finset.sum_congr rfl (fun i _ => h i), Fin.sum_univ_eq_sum_range (fun j => f xs[j]! ys[j]!),
    ← Binary64.range_sum, pairs, List.map_map]
  rfl

theorem pairs_good (η : ℝ) (xs ys : Array Float)
    (htp : ∀ i : Fin xs.size, TPGood η xs[i] ys[i.1]!) :
    ∀ c ∈ pairs xs ys, TPGood η c.1 c.2 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  have hi' := List.mem_range.mp hi
  have h := htp ⟨i, hi'⟩
  simp only [Fin.getElem_fin] at h
  rw [← getElem!_pos xs i hi'] at h
  exact h

/-- **Dot2 of Ogita, Rump, and Oishi, Proposition 5.5, for any TwoProduct within `η`.**  For
arrays `xs` and `ys` whose pairs `(x_i, y_i)`, `y_i = ys[i]!`, are good for TwoProduct with error
`η` (`TPGood`), with `n u < 1` for `n = xs.size` and `(1 + u) ^ (2 n) (S + n (η + 1))` below the
largest finite value, `S = Σ |x_i y_i|`, `dot2` returns a finite float within
`u |xᵀy| + γ_n² S + (1 + u) n (η + γ_n ((γ_n + 1) ν + η))` of the exact `xᵀy`, `ν = 2 ^ -1075`. -/
theorem dot2_bound_of (xs ys : Array Float) (η : ℝ) (hη : 0 ≤ η)
    (htp : ∀ i : Fin xs.size, TPGood η xs[i] ys[i.1]!) (hn : xs.size * u < 1)
    (hov : (1 + u) ^ (2 * xs.size) * (absDot xs ys + xs.size * (η + 1)) < maxFinite) :
    Finite (dot2 xs ys).toBits ∧
      |val (dot2 xs ys) - dot xs ys| ≤ u * |dot xs ys| + gamma xs.size ^ 2 * absDot xs ys +
        (1 + u) * xs.size * (η + gamma xs.size * ((gamma xs.size + 1) * (1 / 2 ^ 1075) + η)) := by
  have hu := u_pos
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have hn53 : xs.size < 2 ^ 53 := by
    have h : (xs.size : ℝ) < 2 ^ 53 := by
      unfold u at hn
      rw [mul_one_div, div_lt_one (by positivity)] at hn
      exact hn
    exact_mod_cast h
  have hdot : dot xs ys = ((pairs xs ys).map xy).sum := by
    unfold dot; exact pairs_sum xs ys (fun a b => val a * val b)
  have habs : absDot xs ys = Sx (pairs xs ys) := by
    unfold absDot Sx; exact pairs_sum xs ys (fun a b => |val a * val b|)
  have hgood := pairs_good η xs ys htp
  have hlen := pairs_length xs ys
  rw [dot2_pairs xs ys (by omega), hdot, habs]
  rw [habs] at hov
  change (1 + u) ^ (2 * xs.size) * (Sx (pairs xs ys) + xs.size * (η + 1)) < maxFinite at hov
  obtain ⟨Qs, Qa, hpf, hsf, hP, hQs, hQa, he⟩ :=
    run_inv η hη (pairs xs ys) hgood (by rw [hlen]; exact hov)
  rw [hlen] at hQa he
  generalize runD (pairs xs ys) = st at hpf hsf hP he ⊢
  obtain ⟨p, s⟩ := st
  dsimp only at hpf hsf hP he ⊢
  have hmaxT := maxFinite_lt
  rcases Nat.eq_zero_or_pos xs.size with h0 | hpos
  · -- no pairs: the result is 0
    have hpl : pairs xs ys = [] := by simp [pairs, h0]
    rw [hpl] at hP hQa he ⊢
    rw [h0] at hQa he ⊢
    simp only [List.map_nil, List.sum_nil, Nat.zero_sub, pow_zero, sub_self, zero_mul,
      add_zero] at hP hQa he
    have hQs0 : Qs = 0 := abs_nonpos_iff.mp (le_trans hQs hQa)
    have hp0 : val p = 0 := by linarith only [hP, hQs0]
    have hs0 : val s = 0 := by
      rw [hQs0, sub_zero] at he; exact abs_nonpos_iff.mp he
    obtain ⟨hrf, hrel, -⟩ := add_facts p s hpf hsf (by
      rw [hp0, hs0, add_zero, abs_zero]; exact lt_trans maxFinite_pos hmaxT)
    rw [hp0, hs0, add_zero, abs_zero, mul_zero] at hrel
    refine ⟨hrf, ?_⟩
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero, abs_zero, mul_zero, zero_mul,
      Sx, add_zero]
    have hr0 : val (p + s) = 0 := by have := abs_nonpos_iff.mp hrel; linarith only [this]
    rw [hr0, abs_zero]
  have hν : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by positivity
  have hn0 : (0 : ℝ) ≤ xs.size := Nat.cast_nonneg _
  have hγ0 : 0 ≤ gamma xs.size := by
    unfold gamma; exact div_nonneg (mul_nonneg hn0 hu.le) (by linarith only [hn])
  have hQa0 : 0 ≤ Qa := le_trans (abs_nonneg _) hQs
  have hS0 : 0 ≤ Sx (pairs xs ys) := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hHs0 : 0 ≤ Hs (pairs xs ys) := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hRa0 : 0 ≤ Ra (pairs xs ys) := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hD : |((pairs xs ys).map xy).sum| ≤ Sx (pairs xs ys) := SumError.abs_sum_le _ xy
  have hEps : |((pairs xs ys).map fun c => hv c + rv c - xy c).sum| ≤ xs.size * η := by
    have h1 := SumError.abs_sum_le (pairs xs ys) (fun c => hv c + rv c - xy c)
    have h2 := list_sum_le (pairs xs ys) (fun c => |hv c + rv c - xy c|) (fun _ => (0 : ℝ)) 0 η
      (fun c hc => by have := (pair_bounds η c (hgood c hc)).2.2.2; linarith only [this])
    rw [hlen] at h2
    linarith only [h1, h2]
  have hsum3 := sum_sub3 (pairs xs ys) hv rv xy
  have hHs := hs_le η (pairs xs ys) hgood
  have hRa := ra_le η (pairs xs ys) hgood
  rw [hlen] at hHs hRa
  generalize ((pairs xs ys).map xy).sum = D at hD hsum3 ⊢
  generalize ((pairs xs ys).map fun c => hv c + rv c - xy c).sum = Eps at hEps hsum3
  generalize Sx (pairs xs ys) = S at hS0 hD hHs hRa hov ⊢
  generalize Hs (pairs xs ys) = H at hHs0 hHs hQa
  generalize Ra (pairs xs ys) = R at hRa0 hRa he
  have hpsum : val p + val s = D + Eps + (val s - (Qs + ((pairs xs ys).map rv).sum)) := by
    linarith only [hP, hsum3]
  generalize val s - (Qs + ((pairs xs ys).map rv).sum) = E at he hpsum
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = (1 + u) ^ xs.size - 1 := ⟨_, rfl⟩
  obtain ⟨c1, hc1d⟩ : ∃ c1 : ℝ, c1 = (1 + u) ^ (xs.size - 1) := ⟨_, rfl⟩
  have hc : (1 + u) * c1 = g + 1 := by
    rw [hc1d, hgd, ← pow_succ', Nat.sub_add_cancel hpos]; ring
  have hc1 : 1 ≤ c1 := by rw [hc1d]; exact one_le_pow₀ h1u
  have hg0 : 0 ≤ g := by rw [hgd]; linarith only [one_le_pow₀ (n := xs.size) h1u]
  have hgγ : g ≤ gamma xs.size := by rw [hgd]; exact gamma'_le _ hn
  have hgγ' : (1 + u) * g ≤ gamma xs.size := by rw [hgd]; exact one_add_gamma' _ hn
  rw [← hc1d] at hQa
  rw [← hgd] at he
  obtain ⟨f1, f2⟩ := final_real u g (gamma xs.size) xs.size S D η (1 / 2 ^ 1075) Eps E Qa R H c1
    (val (p + s) - (val p + val s)) hu.le hg0 hgγ hgγ' hc hc1 hη hν (by norm_num) hn0 hS0 hD
    hEps hQa hHs hRa he
  have hpow : (g + 1) ^ 2 = (1 + u) ^ (2 * xs.size) := by
    rw [hgd, sub_add_cancel, ← pow_mul, mul_comm]
  have hT : |val p + val s| < overflow := by
    rw [hpsum]
    rw [hpow] at f1
    linarith only [f1, hov, hmaxT]
  obtain ⟨hrf, hrel, -⟩ := add_facts p s hpf hsf hT
  refine ⟨hrf, ?_⟩
  have hδ : |val (p + s) - (val p + val s)| ≤ u * |D + Eps + E| := by rw [← hpsum]; exact hrel
  have e : val (p + s) - D = (val (p + s) - (val p + val s)) + Eps + E := by
    linarith only [hpsum]
  rw [e]
  exact f2 hδ

#print axioms rn_mixed
#print axioms dot2_bound_of
#print axioms pair_bounds

end Library.Numerics.ErrorFree.Dot2Proof
