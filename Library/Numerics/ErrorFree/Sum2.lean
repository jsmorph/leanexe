module

public import Library.Numerics.ErrorFree.TwoSum
public import Library.Numerics.Reductions.SumError

@[expose] public section

/-!
The error bound of Sum2, Proposition 4.5 of Ogita, Rump, and Oishi: for `n` finite floats `p_i`
with `n u < 1`, `|res - s| ≤ u |s| + γ_(n-1)² S`, where `s = Σ p_i` and `S = Σ |p_i|`.

`sum2` folds `sum2Step` from `(0.0, 0.0)`: the running sum `π` by TwoSum and the sum `σ` of the
TwoSum errors `q_i` by rounded addition, and returns `π + σ` rounded.  The invariant `Inv` of a
prefix of `k` elements holds real numbers `Qs = Σ q_i` and `Qa ≥ |Qs|` with `π + Qs = Σ p_i`
exactly, `Qa ≤ ((1 + u) ^ (k - 1) - 1) A` for the prefix's `A = Σ |p_i|`, and
`|σ - Qs| ≤ ((1 + u) ^ (k - 2) - 1) Qa` (`inv_step`).  Each error satisfies `|q| ≤ u |π + p|` and
`|q| ≤ |π|`, so the first one, of `0 + p_1`, is zero, and the first two additions of the errors
are exact.  The final rounding adds `u |s|` and `(1 + u)` times the error of `σ`, and
`(1 + u) ((1 + u) ^ (n - 2) - 1) ≤ (1 + u) ^ (n - 1) - 1 ≤ γ_(n-1)`
(`Library.Numerics.Reductions.SumError.gamma_le`).  Additions of floats round without underflow
error (`Grid.add_rel`), so the bound holds in the presence of underflow, as ORO state it.

No operation overflows when `(1 + u) ^ (2 (n - 1)) S` lies below the largest finite value: the
running sums and their sums with the next element stay below `(1 + u) ^ (n - 1) S`, so every TwoSum
meets `TwoSumProof.twoSum_eft_of_lt`, and the sums of the errors and the result stay below
`(1 + u) ^ (2 (n - 1)) S`.
-/

namespace Library.Numerics.ErrorFree.Sum2Proof

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Spec Library.Numerics.Reductions

set_option exponentiation.threshold 4096

theorem u_pos : 0 < u := by unfold u; positivity

theorem maxFinite_lt : maxFinite < overflow := by unfold maxFinite overflow; norm_num

theorem maxFinite_pos : 0 < maxFinite := by unfold maxFinite; norm_num

theorem val_zero : val 0.0 = 0 := by
  unfold val
  rw [show (0.0 : Float).toBits = 0 from rfl]
  exact F64Magnitude.value_zero

theorem finite_zero : Finite (0.0 : Float).toBits := by
  rw [show (0.0 : Float).toBits = 0 from rfl]
  unfold CodeLib.IEEE64.Finite
  decide

/-- A rounded sum of finite floats below the overflow threshold is finite, within `u` of the exact
sum relative to it, and no farther from it than the first operand's magnitude. -/
theorem add_facts (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hT : |val a + val b| < overflow) :
    Finite (a + b).toBits ∧ |val (a + b) - (val a + val b)| ≤ u * |val a + val b| ∧
      |val (a + b) - (val a + val b)| ≤ |val a| := by
  have hs : Finite (Wasm.IEEE64.add a.toBits b.toBits) :=
    (Rounding.finite_add_iff _ _ ha hb).mpr hT
  refine ⟨by rw [F64Bits.toBits_add]; exact hs, ?_, ?_⟩
  · unfold val u
    rw [F64Bits.toBits_add]
    exact Grid.add_rel _ _ ha hb hs
  · obtain ⟨-, hn⟩ := Grid.add_nearest _ _ ha hb hs
    have h := hn b.toBits hb
    unfold val
    rw [F64Bits.toBits_add]
    rwa [show value b.toBits - (value a.toBits + value b.toBits) = -value a.toBits by ring,
      abs_neg] at h

theorem sum2Step_eq (π σ x : Float) :
    sum2Step (π, σ) x = ((twoSum π x).1, σ + (twoSum π x).2) := by
  simp only [sum2Step]

/-- Sum2's state after the elements of a list. -/
def run (l : List Float) : Float × Float := l.foldl sum2Step (0.0, 0.0)

theorem run_append (l : List Float) (x : Float) : run (l ++ [x]) = sum2Step (run l) x := by
  simp [run, List.foldl_append]

/-- The invariant of Sum2's state after a list: the running sum plus the exact sum `Qs` of the
TwoSum errors is the exact sum of the list, `Qa` bounds `|Qs|` and the sum of the errors'
magnitudes, and the rounded sum of the errors lies within `((1 + u) ^ (k - 2) - 1) Qa` of
`Qs`. -/
def Inv (l : List Float) (st : Float × Float) : Prop :=
  ∃ Qs Qa : ℝ, Finite st.1.toBits ∧ Finite st.2.toBits ∧ val st.1 + Qs = (l.map val).sum ∧
    |Qs| ≤ Qa ∧ Qa ≤ ((1 + u) ^ (l.length - 1) - 1) * (l.map fun x => |val x|).sum ∧
    |val st.2 - Qs| ≤ ((1 + u) ^ (l.length - 2) - 1) * Qa

theorem inv_nil : Inv [] (run []) :=
  ⟨0, 0, finite_zero, finite_zero, by simp [run, val_zero], by simp, by simp,
    by simp [run, val_zero]⟩

/-- One step of Sum2 keeps the invariant when the next element is finite and
`(1 + u) ^ (2 k) A' < maxFinite` for the new prefix's `A'`. -/
theorem inv_step (l : List Float) (x : Float) (st : Float × Float) (hI : Inv l st)
    (hx : Finite x.toBits)
    (hov : (1 + u) ^ (2 * l.length) * ((l ++ [x]).map fun x => |val x|).sum < maxFinite) :
    Inv (l ++ [x]) (sum2Step st x) := by
  obtain ⟨π, σ⟩ := st
  obtain ⟨Qs, Qa, hπf, hσf, hP, hQs, hQa, he⟩ := hI
  dsimp only at hπf hσf hP he
  rw [sum2Step_eq]
  set k := l.length with hk
  set A := (l.map fun x => |val x|).sum with hA
  set P := (l.map val).sum with hPdef
  have hA' : ((l ++ [x]).map fun x => |val x|).sum = A + |val x| := by simp [hA]
  have hP' : ((l ++ [x]).map val).sum = P + val x := by simp [hPdef]
  have hlen : (l ++ [x]).length = k + 1 := by simp [hk]
  rw [hA'] at hov
  have hu := u_pos
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have hA0 : 0 ≤ A := SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hPA : |P| ≤ A := SumError.abs_sum_le l val
  have hQa0 : 0 ≤ Qa := le_trans (abs_nonneg _) hQs
  have hx0 := abs_nonneg (val x)
  set A' := A + |val x| with hA'd
  have hAA' : A ≤ A' := by linarith
  have hA'0 : 0 ≤ A' := by linarith
  set ρ := (1 + u) ^ k with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ h1u
  have hρ2 : (1 + u) ^ (2 * k) = ρ * ρ := by rw [pow_mul', sq]
  rw [hρ2] at hov
  have hk1 : (1 + u) ^ (k - 1) ≤ ρ := pow_le_pow_right₀ h1u (Nat.sub_le _ _)
  have hk2 : (1 + u) ^ (k - 2) ≤ ρ := pow_le_pow_right₀ h1u (Nat.sub_le _ _)
  have hρ0 : 0 ≤ ρ := by linarith
  have hρA'0 : 0 ≤ ρ * A' := mul_nonneg hρ0 hA'0
  have hρA : ρ * A' ≤ ρ * ρ * A' := by
    calc ρ * A' = 1 * (ρ * A') := by ring
      _ ≤ ρ * (ρ * A') := mul_le_mul_of_nonneg_right hρ1 hρA'0
      _ = ρ * ρ * A' := by ring
  have hmaxT := maxFinite_lt
  -- the running sum
  have hπb : |val π| ≤ A + Qa := by
    have e : val π = P - Qs := by linarith
    rw [e]
    calc |P - Qs| ≤ |P| + |Qs| := abs_sub _ _
      _ ≤ A + Qa := by linarith
  have hAQ : A + Qa ≤ (1 + u) ^ (k - 1) * A := by linarith
  have hk1A : (1 + u) ^ (k - 1) * A ≤ ρ * A := mul_le_mul_of_nonneg_right hk1 hA0
  have hρAA : ρ * A ≤ ρ * A' := mul_le_mul_of_nonneg_left hAA' (by linarith)
  have hsb : |val π + val x| ≤ A' + Qa := by
    calc |val π + val x| ≤ |val π| + |val x| := abs_add_le _ _
      _ ≤ A' + Qa := by linarith
  have hA'Q : A' + Qa ≤ ρ * A' := by
    have : |val x| ≤ ρ * |val x| := le_mul_of_one_le_left hx0 hρ1
    linarith
  have hπlt : |val π| < maxFinite := by linarith
  have hsT : |val π + val x| < overflow := by linarith
  obtain ⟨hsf, hrel, hnear⟩ := add_facts π x hπf hx hsT
  obtain ⟨hπ'f, -, hqf, hsum⟩ := TwoSumProof.twoSum_eft_of_lt π x hπf hx hsf hπlt
  set q := (twoSum π x).2 with hqd
  have hs1 : (twoSum π x).1 = π + x := rfl
  rw [hs1] at hπ'f hsum ⊢
  have hqv : val q = val π + val x - val (π + x) := by linarith
  have hq1 : |val q| ≤ u * |val π + val x| := by
    rw [hqv, abs_sub_comm]
    rw [show val (π + x) - (val π + val x) = val (π + x) - (val π + val x) from rfl]
    exact hrel
  have hq2 : |val q| ≤ |val π| := by rw [hqv, abs_sub_comm]; exact hnear
  set Qa' := Qa + |val q| with hQa'd
  have hQaQa' : Qa ≤ Qa' := by linarith [abs_nonneg (val q)]
  -- the sum of the errors' magnitudes
  have hQa' : Qa' ≤ (ρ - 1) * A' := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
      have hA00 : A = 0 := by simp [hA, hl]
      have hQa00 : Qa = 0 := by
        rw [h0] at hQa
        simp at hQa
        linarith
      have hq0 : |val q| = 0 := by
        have : |val π| ≤ 0 := by linarith
        linarith [abs_nonneg (val q)]
      have : ρ = 1 := by rw [hρ, h0, pow_zero]
      rw [hQa'd, hQa00, hq0, this]
      simp
    · have hsucc : (1 + u) * (1 + u) ^ (k - 1) = ρ := by
        rw [hρ, ← pow_succ', Nat.sub_add_cancel hpos]
      have hge : 1 + u ≤ ρ := by
        rw [← hsucc]
        exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ h1u)
      have hq3 : |val q| ≤ u * (A' + Qa) := le_trans hq1 (mul_le_mul_of_nonneg_left hsb hu.le)
      have hc : 0 ≤ (1 + u) ^ (k - 1) - 1 := by linarith [one_le_pow₀ (n := k - 1) h1u]
      have h5 : (1 + u) * Qa ≤ (1 + u) * (((1 + u) ^ (k - 1) - 1) * A) :=
        mul_le_mul_of_nonneg_left hQa (by linarith)
      have h6 : (1 + u) * (((1 + u) ^ (k - 1) - 1) * A) = (ρ - 1 - u) * A := by
        rw [← hsucc]; ring
      have h7 : (ρ - 1 - u) * A ≤ (ρ - 1 - u) * A' :=
        mul_le_mul_of_nonneg_left hAA' (by linarith)
      linarith
  have hρQ : (ρ - 1) * A' ≤ ρ * A' := by linarith
  -- the rounded sum of the errors
  set c := (1 + u) ^ (k - 2) - 1 with hc
  have hc0 : 0 ≤ c := by linarith [one_le_pow₀ (n := k - 2) h1u]
  have hcQ : c * Qa ≤ c * Qa' := mul_le_mul_of_nonneg_left hQaQa' hc0
  have hσqb : |val σ + val q| ≤ Qa' + c * Qa := by
    have e : val σ + val q = (Qs + val q) + (val σ - Qs) := by ring
    rw [e]
    calc |(Qs + val q) + (val σ - Qs)| ≤ |Qs + val q| + |val σ - Qs| := abs_add_le _ _
      _ ≤ (|Qs| + |val q|) + c * Qa := by linarith [abs_add_le Qs (val q)]
      _ ≤ Qa' + c * Qa := by linarith
  have hσqT : |val σ + val q| < overflow := by
    have h1 : Qa' + c * Qa ≤ (1 + c) * Qa' := by linarith
    have h2 : (1 + c) * Qa' ≤ ρ * Qa' := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have h3 : ρ * Qa' ≤ ρ * ((ρ - 1) * A') := mul_le_mul_of_nonneg_left hQa' (by linarith)
    have h4 : ρ * ((ρ - 1) * A') ≤ ρ * ρ * A' := by linarith
    linarith
  obtain ⟨hσ'f, hrel2, hnear2⟩ := add_facts σ q hσf hqf hσqT
  refine ⟨Qs + val q, Qa', hπ'f, hσ'f, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hP']
    linarith
  · calc |Qs + val q| ≤ |Qs| + |val q| := abs_add_le _ _
      _ ≤ Qa' := by linarith
  · rw [hlen, show k + 1 - 1 = k from rfl, ← hρ, hA']
    exact hQa'
  · dsimp only
    rw [hlen]
    have htri : |val (σ + q) - (Qs + val q)| ≤
        |val (σ + q) - (val σ + val q)| + |val σ - Qs| := by
      have := abs_add_le (val (σ + q) - (val σ + val q)) (val σ - Qs)
      rwa [show val (σ + q) - (val σ + val q) + (val σ - Qs) = val (σ + q) - (Qs + val q) by
        ring] at this
    by_cases hk2' : k < 2
    · -- the first two additions of the errors are exact
      have hc00 : c = 0 := by rw [hc, show k - 2 = 0 by omega]; simp
      have hcoef : (1 + u) ^ (k + 1 - 2) - 1 = 0 := by rw [show k + 1 - 2 = 0 by omega]; simp
      rw [hcoef, zero_mul]
      have he0 : |val σ - Qs| = 0 := by
        have : |val σ - Qs| ≤ 0 := by rw [hc00] at he; simpa using he
        linarith [abs_nonneg (val σ - Qs)]
      have hQa00 : Qa = 0 := by
        have : ((1 + u) ^ (k - 1) - 1) = 0 := by rw [show k - 1 = 0 by omega]; simp
        rw [this, zero_mul] at hQa
        linarith
      have hσ0 : val σ = 0 := by
        have h1 : val σ = Qs := by
          have := abs_eq_zero.mp he0
          linarith
        have h2 : |Qs| = 0 := by linarith [abs_nonneg Qs]
        rw [h1]
        exact abs_eq_zero.mp h2
      have hr0 : |val (σ + q) - (val σ + val q)| ≤ 0 := by
        have := hnear2
        rw [hσ0, abs_zero] at this
        rwa [hσ0]
      linarith
    · push Not at hk2'
      have hsucc : (1 + u) * (1 + u) ^ (k - 2) = (1 + u) ^ (k + 1 - 2) := by
        rw [← pow_succ', show k - 2 + 1 = k + 1 - 2 by omega]
      have hr : |val (σ + q) - (val σ + val q)| ≤ u * (Qa' + c * Qa) :=
        le_trans hrel2 (mul_le_mul_of_nonneg_left hσqb hu.le)
      have h1 : |val (σ + q) - (Qs + val q)| ≤ (1 + u) * (c * Qa) + u * Qa' := by
        linarith
      have h2 : (1 + u) * (c * Qa) ≤ (1 + u) * (c * Qa') :=
        mul_le_mul_of_nonneg_left hcQ (by linarith)
      have h3 : (1 + u) * (c * Qa') + u * Qa' = ((1 + u) ^ (k + 1 - 2) - 1) * Qa' := by
        rw [← hsucc, hc]; ring
      linarith

/-- The invariant holds after every list of finite floats with
`(1 + u) ^ (2 (k - 1)) A < maxFinite`. -/
theorem run_inv (l : List Float) (hf : ∀ x ∈ l, Finite x.toBits)
    (hov : (1 + u) ^ (2 * (l.length - 1)) * (l.map fun x => |val x|).sum < maxFinite) :
    Inv l (run l) := by
  induction l using List.reverseRecOn with
  | nil => exact inv_nil
  | append_singleton l x ih =>
    rw [run_append]
    have hlen : (l ++ [x]).length - 1 = l.length := by simp
    rw [hlen] at hov
    have hu := u_pos
    have h1u : (1 : ℝ) ≤ 1 + u := by linarith
    refine inv_step l x _ (ih (fun y hy => hf y (by simp [hy])) ?_) (hf x (by simp)) hov
    have hA0 : 0 ≤ (l.map fun x => |val x|).sum :=
      SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
    have hAA : (l.map fun x => |val x|).sum ≤ ((l ++ [x]).map fun x => |val x|).sum := by
      simp [abs_nonneg]
    have hp : (1 + u) ^ (2 * (l.length - 1)) ≤ (1 + u) ^ (2 * l.length) :=
      pow_le_pow_right₀ h1u (by omega)
    calc (1 + u) ^ (2 * (l.length - 1)) * (l.map fun x => |val x|).sum
        ≤ (1 + u) ^ (2 * l.length) * (l.map fun x => |val x|).sum :=
          mul_le_mul_of_nonneg_right hp hA0
      _ ≤ (1 + u) ^ (2 * l.length) * ((l ++ [x]).map fun x => |val x|).sum :=
          mul_le_mul_of_nonneg_left hAA (by positivity)
      _ < maxFinite := hov

theorem fin_sum (xs : Array Float) (f : Float → ℝ) :
    ∑ i : Fin xs.size, f xs[i] = (xs.toList.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem sum2_run (xs : Array Float) :
    sum2 xs = (run xs.toList).1 + (run xs.toList).2 := by
  unfold sum2 run
  rw [Array.foldl_toList]

/-- **Sum2 of Ogita, Rump, and Oishi, Proposition 4.5.**  For an array of `n` finite floats with
`n u < 1` and `(1 + u) ^ (2 (n - 1)) Σ |p_i|` below the largest finite value, `sum2` returns a
finite float within `u |s| + γ_(n-1)² S` of the exact sum `s = Σ p_i`, where `S = Σ |p_i|`,
`u = 2 ^ -53`, and `γ_k = k u / (1 - k u)`.  The condition on the magnitudes excludes overflow in
every operation, and the bound covers subnormal values. -/
theorem sum2_bound (xs : Array Float) (hf : ∀ x ∈ xs, Finite x.toBits) (hn : xs.size * u < 1)
    (hov : (1 + u) ^ (2 * (xs.size - 1)) * absTotal xs < maxFinite) :
    Finite (sum2 xs).toBits ∧
      |val (sum2 xs) - total xs| ≤ u * |total xs| + gamma (xs.size - 1) ^ 2 * absTotal xs := by
  have hsz : xs.toList.length = xs.size := Array.length_toList
  have hS : absTotal xs = (xs.toList.map fun x => |val x|).sum := by
    unfold absTotal; exact fin_sum xs (fun x => |val x|)
  have hs : total xs = (xs.toList.map val).sum := by unfold total; exact fin_sum xs val
  have hfl : ∀ x ∈ xs.toList, Finite x.toBits := fun x hx => hf x (Array.mem_toList_iff.mp hx)
  obtain ⟨Qs, Qa, hπf, hσf, hP, hQs, hQa, he⟩ :=
    run_inv xs.toList hfl (by rw [hsz, ← hS]; exact hov)
  rw [hsz, ← hS] at hQa
  rw [hsz] at he
  rw [← hs] at hP
  rw [sum2_run]
  set n := xs.size with hnd
  set π := (run xs.toList).1
  set σ := (run xs.toList).2
  set S := absTotal xs
  set s := total xs
  have hu := u_pos
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; exact SumError.sum_nonneg_of _ _ (fun _ _ => abs_nonneg _)
  have hsS : |s| ≤ S := by rw [hs, hS]; exact SumError.abs_sum_le _ _
  have hQa0 : 0 ≤ Qa := le_trans (abs_nonneg _) hQs
  set ρ := (1 + u) ^ (n - 1) with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ h1u
  have hρ2 : (1 + u) ^ (2 * (n - 1)) = ρ * ρ := by rw [pow_mul', sq]
  rw [hρ2] at hov
  set c := (1 + u) ^ (n - 2) - 1 with hc
  have hcρ : c ≤ ρ - 1 := by
    have := pow_le_pow_right₀ h1u (show n - 2 ≤ n - 1 by omega)
    linarith
  have hc0 : 0 ≤ c := by linarith [one_le_pow₀ (n := n - 2) h1u]
  -- the error of the rounded sum of the errors
  have hE : |val σ - Qs| ≤ (ρ - 1) * ((ρ - 1) * S) := by
    calc |val σ - Qs| ≤ c * Qa := he
      _ ≤ (ρ - 1) * Qa := mul_le_mul_of_nonneg_right hcρ hQa0
      _ ≤ (ρ - 1) * ((ρ - 1) * S) := mul_le_mul_of_nonneg_left hQa (by linarith)
  have hsum : val π + val σ = s + (val σ - Qs) := by linarith
  have hb : |val π + val σ| ≤ S + (ρ - 1) * ((ρ - 1) * S) := by
    rw [hsum]
    calc |s + (val σ - Qs)| ≤ |s| + |val σ - Qs| := abs_add_le _ _
      _ ≤ S + (ρ - 1) * ((ρ - 1) * S) := by linarith
  have hT : |val π + val σ| < overflow := by
    have h1 : S + (ρ - 1) * ((ρ - 1) * S) ≤ ρ * ρ * S := by
      have : 0 ≤ (ρ - 1) * S := mul_nonneg (by linarith) hS0
      linarith
    linarith [maxFinite_lt]
  obtain ⟨hrf, hrel, -⟩ := add_facts π σ hπf hσf hT
  refine ⟨hrf, ?_⟩
  -- `(1 + u)` times the error of the errors' sum is at most `γ_(n-1)²` times `S`
  have hcu : (1 + u) * c ≤ ρ - 1 := by
    by_cases h2 : 2 ≤ n
    · have : (1 + u) * (1 + u) ^ (n - 2) = ρ := by
        rw [hρ, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have e : (1 + u) * ((1 + u) ^ (n - 2) - 1) = ρ - 1 - u := by rw [mul_sub, this]; ring
      rw [hc, e]; linarith
    · have : c = 0 := by rw [hc, show n - 2 = 0 by omega]; simp
      rw [this, mul_zero]; linarith
  have hγ : ρ - 1 ≤ gamma (n - 1) := by
    unfold gamma
    apply SumError.gamma_le u hu.le (n - 1)
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have := mul_le_mul_of_nonneg_right this hu.le
    linarith
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  have hγ2 : (ρ - 1) * (ρ - 1) ≤ gamma (n - 1) ^ 2 := by
    rw [sq]; exact mul_le_mul hγ hγ hρ0 (le_trans hρ0 hγ)
  have hE2 : (1 + u) * |val σ - Qs| ≤ gamma (n - 1) ^ 2 * S := by
    calc (1 + u) * |val σ - Qs| ≤ (1 + u) * (c * Qa) := mul_le_mul_of_nonneg_left he (by linarith)
      _ = ((1 + u) * c) * Qa := by ring
      _ ≤ (ρ - 1) * Qa := mul_le_mul_of_nonneg_right hcu hQa0
      _ ≤ (ρ - 1) * ((ρ - 1) * S) := mul_le_mul_of_nonneg_left hQa hρ0
      _ = ((ρ - 1) * (ρ - 1)) * S := by ring
      _ ≤ gamma (n - 1) ^ 2 * S := mul_le_mul_of_nonneg_right hγ2 hS0
  have htri : |val (π + σ) - s| ≤ |val (π + σ) - (val π + val σ)| + |val σ - Qs| := by
    have := abs_add_le (val (π + σ) - (val π + val σ)) (val σ - Qs)
    rwa [show val (π + σ) - (val π + val σ) + (val σ - Qs) = val (π + σ) - s by linarith] at this
  have hr : |val (π + σ) - (val π + val σ)| ≤ u * (|s| + |val σ - Qs|) := by
    refine le_trans hrel (mul_le_mul_of_nonneg_left ?_ hu.le)
    rw [hsum]; exact abs_add_le _ _
  linarith

#print axioms inv_step
#print axioms run_inv
#print axioms sum2_bound

end Library.Numerics.ErrorFree.Sum2Proof
