module

public import Library.Numerics.Float64.Hypot.Program
public import Library.Numerics.Arithmetic.Fma.FmaSpecTheorem
public import LeanExe.ProofKit.F64Approx
public import LeanExe.ProofKit.F64NearReal
public import LeanExe.ProofKit.F64RoundedStep
public import LeanExe.ProofKit.PolyBound

@[expose] public section

/-!
The error of Borges's corrected square root on the core range `2 ^ -500 ≤ b ≤ a ≤ 2 ^ 499`.  With
`S = a² + b²`, `s = √S`, and `u = 2 ^ -53`, the rounded `h = √(fma(a, a, b b))` lies within
`4 u s` of `s`, so the residual `R = h² - S` is below `9 u S`.  The computed residual `r` differs
from `R` by the rounding of `h h - a a`, at most `u |h h - a a| ≤ 0.51 u S`, and by terms of order
`u² S`, since the other roundings of `h h` and `a a` cancel against the fused multiply-adds that
compute their errors.  Then `h - r / (2 h)` lies within `0.27 u s` of `s`: the Newton step leaves
`(h - s)² / (2 h)`, and the error of `r` contributes `0.52 u S / (2 h)`.  The subtraction of the
correction rounds a sum within `63/64` units of roundoff of `s`, which `F64RoundedStep` turns into
one step.  Each rounding of a product, a quotient, or a fused multiply-add adds an absolute
`2 ^ -1075`, which `S ≥ 2 ^ -1000` makes smaller than `2 ^ -20 u S`.
-/

namespace Library.Numerics.Float64.Hypot.HypotCore

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx Library.Numerics.Arithmetic

set_option exponentiation.threshold 4096

theorem rmul (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (B : ℝ)
    (hB : |value a.toBits * value b.toBits| ≤ B) (hBm : B < 2 ^ 1022) :
    Finite (a * b).toBits ∧
      |value (a * b).toBits - value a.toBits * value b.toBits| ≤ B / 2 ^ 53 + 1 / 2 ^ 1075 := by
  have h := fapprox_mul (approx_self _ ha) (approx_self _ hb) |value a.toBits| |value b.toBits|
    le_rfl le_rfl B (by simpa [abs_mul] using hB) hBm
  exact ⟨h.1, by simpa using h.2⟩

theorem radd (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (B : ℝ)
    (hB : |value a.toBits + value b.toBits| ≤ B) (hBm : B < 2 ^ 1023) :
    Finite (a + b).toBits ∧
      |value (a + b).toBits - (value a.toBits + value b.toBits)| ≤ B / 2 ^ 53 := by
  have h := fapprox_add (approx_self _ ha) (approx_self _ hb) B (by simpa using hB) hBm
  exact ⟨h.1, by simpa using h.2⟩

theorem rsub (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (B : ℝ)
    (hB : |value a.toBits - value b.toBits| ≤ B) (hBm : B < 2 ^ 1023) :
    Finite (a - b).toBits ∧
      |value (a - b).toBits - (value a.toBits - value b.toBits)| ≤ B / 2 ^ 53 := by
  have h := fapprox_sub (approx_self _ ha) (approx_self _ hb) B (by simpa using hB) hBm
  exact ⟨h.1, by simpa using h.2⟩

theorem rdiv (a b : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (mb : ℝ) (hmb0 : 0 < mb)
    (hmb : mb ≤ |value b.toBits|) (B : ℝ) (hB : |value a.toBits| / mb ≤ B) (hBm : B < 2 ^ 1022) :
    Finite (a / b).toBits ∧
      |value (a / b).toBits - value a.toBits / value b.toBits| ≤ B / 2 ^ 53 + 1 / 2 ^ 1075 := by
  have h := fapprox_div (approx_self _ ha) (approx_self _ hb) |value a.toBits| mb le_rfl hmb hmb0
    B (by simpa using hB) hBm
  exact ⟨h.1, by simpa using h.2⟩

theorem rneg (a : Float) (ha : Finite a.toBits) :
    Finite (-a).toBits ∧ value (-a).toBits = -value a.toBits := by
  have h := fapprox_neg (approx_self _ ha)
  exact ⟨h.1, by have := h.2; simp only [sub_neg_eq_add, add_zero] at this; linarith [abs_nonneg (value (-a).toBits + value a.toBits), abs_le.mp this]⟩

theorem rfma (a b c : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (hc : Finite c.toBits)
    (hS : |value a.toBits * value b.toBits + value c.toBits| ≤ 2 ^ 1000) :
    Finite (Fma.fma a b c).toBits ∧
      |value (Fma.fma a b c).toBits - (value a.toBits * value b.toBits + value c.toBits)| ≤
        |value a.toBits * value b.toBits + value c.toBits| / 2 ^ 53 + 1 / 2 ^ 1075 := by
  obtain ⟨hf, hn⟩ := Fma.FmaSpecTheorem.fma_nearest a b c ha hb hc
    (hS.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  exact ⟨hf, F64NearReal.nearest_bound _ _ hS hn⟩

theorem rfmaB (a b c : Float) (ha : Finite a.toBits) (hb : Finite b.toBits) (hc : Finite c.toBits)
    (M : ℝ) (hM : |value a.toBits * value b.toBits + value c.toBits| ≤ M) (hM2 : M ≤ 2 ^ 1000) :
    Finite (Fma.fma a b c).toBits ∧
      |value (Fma.fma a b c).toBits - (value a.toBits * value b.toBits + value c.toBits)| ≤
        M / 2 ^ 53 + 1 / 2 ^ 1075 := by
  obtain ⟨hf, h⟩ := rfma a b c ha hb hc (hM.trans hM2)
  exact ⟨hf, h.trans (by gcongr)⟩

theorem two_value : value (2.0 : Float).toBits = 2 := by
  rw [show (2.0 : Float).toBits = 0x4000000000000000 by decide, ← PolyBound.ratOfWord_cast,
    show PolyBound.ratOfWord 0x4000000000000000 = 2 by decide +kernel]
  norm_num

set_option maxHeartbeats 4000000 in
/-- The core of `hypotCore`: `h` and the correction `c = r / (2 h)` are finite, and `h - c` lies
within `0.27 u s` of `s = √(a² + b²)`, for `2 ^ -500 ≤ b ≤ a ≤ 2 ^ 499`. -/
theorem core_bound (a1 b1 : Float) (ha : Finite a1.toBits) (hb : Finite b1.toBits)
    (hb0 : 1 / 2 ^ 500 ≤ value b1.toBits) (hba : value b1.toBits ≤ value a1.toBits)
    (ha1 : value a1.toBits ≤ 2 ^ 499) :
    Finite (Fma.fma a1 a1 (b1 * b1)).sqrt.toBits ∧
      Finite (((Fma.fma (-b1) b1 ((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt -
          a1 * a1) + Fma.fma (Fma.fma a1 a1 (b1 * b1)).sqrt (Fma.fma a1 a1 (b1 * b1)).sqrt
          (-((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt))) -
          Fma.fma a1 a1 (-(a1 * a1))) / (2.0 * (Fma.fma a1 a1 (b1 * b1)).sqrt)).toBits ∧
      |value (Fma.fma a1 a1 (b1 * b1)).sqrt.toBits -
          value (((Fma.fma (-b1) b1 ((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt -
          a1 * a1) + Fma.fma (Fma.fma a1 a1 (b1 * b1)).sqrt (Fma.fma a1 a1 (b1 * b1)).sqrt
          (-((Fma.fma a1 a1 (b1 * b1)).sqrt * (Fma.fma a1 a1 (b1 * b1)).sqrt))) -
          Fma.fma a1 a1 (-(a1 * a1))) / (2.0 * (Fma.fma a1 a1 (b1 * b1)).sqrt)).toBits -
          Real.sqrt (value a1.toBits ^ 2 + value b1.toBits ^ 2)| ≤
        27 / 100 / 2 ^ 53 * Real.sqrt (value a1.toBits ^ 2 + value b1.toBits ^ 2) := by
  generalize hhdef : (Fma.fma a1 a1 (b1 * b1)).sqrt = h
  have hsqS : value a1.toBits ^ 2 + value b1.toBits ^ 2 =
      value a1.toBits * value a1.toBits + value b1.toBits * value b1.toBits := by ring
  rw [hsqS]
  set A := value a1.toBits with hAdef
  set Bv := value b1.toBits with hBdef
  have hB0 : 0 < Bv := lt_of_lt_of_le (by positivity) hb0
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hba
  have hBB : Bv * Bv ≤ A * A := mul_le_mul hba hba hB0.le hA0.le
  have hAA0 : 0 ≤ A * A := mul_self_nonneg A
  have hBB0 : 0 ≤ Bv * Bv := mul_self_nonneg Bv
  set S := A * A + Bv * Bv with hSdef
  have hSlo : 1 / 2 ^ 1000 ≤ S := by
    have : (1 / 2 ^ 500 : ℝ) * (1 / 2 ^ 500) ≤ Bv * Bv := mul_le_mul hb0 hb0 (by positivity) hB0.le
    have h2 : (1 / 2 ^ 500 : ℝ) * (1 / 2 ^ 500) = 1 / 2 ^ 1000 := by norm_num
    linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSlo
  have hShi : S ≤ 2 ^ 999 := by
    have h1 : A * A ≤ 2 ^ 499 * 2 ^ 499 := mul_le_mul ha1 ha1 hA0.le (by positivity)
    have h2 : (2 : ℝ) ^ 499 * 2 ^ 499 = 2 ^ 998 := by norm_num
    have h3 : (2 : ℝ) ^ 998 + 2 ^ 998 = 2 ^ 999 := by norm_num
    linarith
  have hBS : 2 * (Bv * Bv) ≤ S := by linarith
  have hAS : A * A ≤ S := by linarith
  set s := Real.sqrt S with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hS0
  have hss : s * s = S := Real.mul_self_sqrt hS0.le
  have hslo : 1 / 2 ^ 500 ≤ s := by
    rw [hsdef, show (1 / 2 ^ 500 : ℝ) = Real.sqrt (1 / 2 ^ 1000) by
      rw [show (1 / 2 ^ 1000 : ℝ) = (1 / 2 ^ 500) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hSlo
  have hshi : s ≤ 2 ^ 500 := by
    rw [hsdef, show (2 ^ 500 : ℝ) = Real.sqrt (2 ^ 1000) by
      rw [show (2 ^ 1000 : ℝ) = (2 ^ 500) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith [show (2 : ℝ) ^ 999 ≤ 2 ^ 1000 by norm_num])
  -- the absolute term of a rounding
  have heS : (1 : ℝ) / 2 ^ 1075 ≤ S / 2 ^ 75 := by
    have : (1 : ℝ) / 2 ^ 1075 = (1 / 2 ^ 1000) / 2 ^ 75 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right hSlo (by positivity)
  have hes : (1 : ℝ) / 2 ^ 1075 ≤ s / 2 ^ 575 := by
    have : (1 : ℝ) / 2 ^ 1075 = (1 / 2 ^ 500) / 2 ^ 575 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right hslo (by positivity)
  have hu : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  -- p = b b
  obtain ⟨hpf, hp⟩ := rmul b1 b1 hb hb (Bv * Bv) (by rw [abs_mul_self])
    (by linarith [show (2 : ℝ) ^ 999 < 2 ^ 1022 by norm_num])
  set P1 := value (b1 * b1).toBits with hP1
  have hp' := abs_le.mp hp
  -- t = fma a a p
  have hApos : |A * A + P1| ≤ S + S / 2 ^ 53 + 1 / 2 ^ 1075 := by
    rw [abs_le]; constructor <;> linarith [hp'.1, hp'.2]
  obtain ⟨htf, ht⟩ := rfma a1 a1 (b1 * b1) ha ha hpf (hApos.trans (by
    linarith [show (2 : ℝ) ^ 999 + 2 ^ 999 / 2 ^ 53 + 1 / 2 ^ 1075 ≤ 2 ^ 1000 by norm_num]))
  set T := value (Fma.fma a1 a1 (b1 * b1)).toBits with hT
  have ht' := abs_le.mp ht
  have hTS : |T - S| ≤ 151 / 100 / 2 ^ 53 * S := by
    have hAP : |A * A + P1| / 2 ^ 53 ≤ (S + S / 2 ^ 53 + 1 / 2 ^ 1075) / 2 ^ 53 :=
      div_le_div_of_nonneg_right hApos (by positivity)
    rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2, hp'.1, hp'.2]
  -- h = √t
  have hsq2 : Real.sqrt (S + 151 / 100 / 2 ^ 53 * S) ≤ 2 * s := by
    rw [show 2 * s = Real.sqrt (4 * S) by
      rw [show (4 : ℝ) * S = 2 ^ 2 * S by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hhA := fapprox_sqrt (a := Fma.fma a1 a1 (b1 * b1)) ⟨htf, hTS⟩ S S hS0 le_rfl
    (by linarith) le_rfl (2 * s) hsq2
  rw [hhdef] at hhA
  set H := value h.toBits with hHdef
  have hhf : Finite h.toBits := hhA.1
  have hHs : |H - s| ≤ 4 / 2 ^ 53 * s := by
    have h1 := hhA.2
    have h2 : 151 / 100 / 2 ^ 53 * S / Real.sqrt S = 151 / 100 / 2 ^ 53 * s := by
      rw [← hsdef, ← hss]; field_simp
    rw [h2] at h1
    linarith
  have hH' := abs_le.mp hHs
  have k4 : 4 / 2 ^ 53 * s ≤ 1 / 2 * s :=
    mul_le_mul_of_nonneg_right (show (4 : ℝ) / 2 ^ 53 ≤ 1 / 2 by norm_num) hs0.le
  have hHlo : s / 2 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hHhi : H ≤ 2 * s := by linarith
  -- the residual of h
  have hR : |H * H - S| ≤ 9 / 2 ^ 53 * S := by
    rw [show H * H - S = (H - s) * (H + s) by rw [← hss]; ring, abs_mul]
    have h1 : |H + s| ≤ 2 * s + 4 / 2 ^ 53 * s := by
      rw [abs_of_pos (by linarith)]; linarith
    calc |H - s| * |H + s| ≤ (4 / 2 ^ 53 * s) * (2 * s + 4 / 2 ^ 53 * s) :=
          mul_le_mul hHs h1 (abs_nonneg _) (by positivity)
      _ = (8 / 2 ^ 53 + 16 / 2 ^ 106) * S := by rw [← hss]; ring
      _ ≤ 9 / 2 ^ 53 * S := by
          have : (8 : ℝ) / 2 ^ 53 + 16 / 2 ^ 106 ≤ 9 / 2 ^ 53 := by norm_num
          exact mul_le_mul_of_nonneg_right this hS0.le
  have hR' := abs_le.mp hR
  -- hsq = h h and asq = a a
  obtain ⟨h4f, h4⟩ := rmul h h hhf hhf (2 * S) (by rw [abs_mul_self]; linarith)
    (by linarith [show (2 : ℝ) * 2 ^ 999 < 2 ^ 1022 by norm_num])
  set P4 := value (h * h).toBits with hP4
  have h4' := abs_le.mp h4
  obtain ⟨h5f, h5⟩ := rmul a1 a1 ha ha S (by rw [abs_mul_self]; linarith)
    (by linarith [show (2 : ℝ) ^ 999 < 2 ^ 1022 by norm_num])
  set P5 := value (a1 * a1).toBits with hP5
  have h5' := abs_le.mp h5
  -- d = hsq - asq
  have hd45 : |P4 - P5| ≤ 51 / 100 * S := by
    rw [abs_le]; constructor <;> linarith [h4'.1, h4'.2, h5'.1, h5'.2, hR'.1, hR'.2]
  obtain ⟨h6f, h6⟩ := rsub (h * h) (a1 * a1) h4f h5f (51 / 100 * S) hd45
    (by linarith [show (51 : ℝ) / 100 * 2 ^ 999 < 2 ^ 1023 by norm_num])
  set D := value (h * h - a1 * a1).toBits with hD
  have h6' := abs_le.mp h6
  -- f1 = fma (-b) b d
  obtain ⟨hnbf, hnb⟩ := rneg b1 hb
  have hDB : |-Bv * Bv + D| ≤ 13 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [h4'.1, h4'.2, h5'.1, h5'.2, hR'.1, hR'.2, h6'.1, h6'.2, heS, hSdef, hS0]
  have hSb : ∀ k : ℝ, 0 ≤ k → k ≤ 100 → k / 2 ^ 53 * S ≤ 2 ^ 1000 := fun k hk0 hk => by
    have : k / 2 ^ 53 * S ≤ 100 / 2 ^ 53 * 2 ^ 999 :=
      mul_le_mul (by gcongr) hShi hS0.le (by positivity)
    linarith [show (100 : ℝ) / 2 ^ 53 * 2 ^ 999 ≤ 2 ^ 1000 by norm_num]
  obtain ⟨h7f, h7⟩ := rfmaB (-b1) b1 (h * h - a1 * a1) hnbf hb h6f (13 / 2 ^ 53 * S)
    (by rw [hnb]; exact hDB) (hSb 13 (by norm_num) (by norm_num))
  rw [hnb] at h7
  set F1 := value (Fma.fma (-b1) b1 (h * h - a1 * a1)).toBits with hF1
  have h7' := abs_le.mp h7
  -- f2 = fma h h (-hsq)
  obtain ⟨hn4f, hn4⟩ := rneg (h * h) h4f
  have hHP : |H * H + -P4| ≤ 3 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [h4'.1, h4'.2, heS, hS0]
  obtain ⟨h8f, h8⟩ := rfmaB h h (-(h * h)) hhf hhf hn4f (3 / 2 ^ 53 * S)
    (by rw [hn4]; exact hHP) (hSb 3 (by norm_num) (by norm_num))
  rw [hn4] at h8
  set F2 := value (Fma.fma h h (-(h * h))).toBits with hF2
  have h8' := abs_le.mp h8
  -- f3 = fma a a (-asq)
  obtain ⟨hn5f, hn5⟩ := rneg (a1 * a1) h5f
  have hAP : |A * A + -P5| ≤ 2 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [h5'.1, h5'.2, heS, hS0]
  obtain ⟨h9f, h9⟩ := rfmaB a1 a1 (-(a1 * a1)) ha ha hn5f (2 / 2 ^ 53 * S)
    (by rw [hn5]; exact hAP) (hSb 2 (by norm_num) (by norm_num))
  rw [hn5] at h9
  set F3 := value (Fma.fma a1 a1 (-(a1 * a1))).toBits with hF3
  have h9' := abs_le.mp h9
  -- g = f1 + f2
  have hDB' := abs_le.mp hDB
  have hHP' := abs_le.mp hHP
  have hAP' := abs_le.mp hAP
  have hF12 : |F1 + F2| ≤ 17 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [h7'.1, h7'.2, h8'.1, h8'.2, hDB'.1, hDB'.2, hHP'.1, hHP'.2, heS, hS0]
  obtain ⟨h10f, h10⟩ := radd _ _ h7f h8f (17 / 2 ^ 53 * S) hF12
    (by linarith only [hSb 17 (by norm_num) (by norm_num),
      show (2 : ℝ) ^ 1000 < 2 ^ 1023 by norm_num])
  set G := value (Fma.fma (-b1) b1 (h * h - a1 * a1) + Fma.fma h h (-(h * h))).toBits with hG
  have h10' := abs_le.mp h10
  -- r = g - f3
  have hF12' := abs_le.mp hF12
  have hGF : |G - F3| ≤ 20 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [h10'.1, h10'.2, h9'.1, h9'.2, hF12'.1, hF12'.2, hAP'.1, hAP'.2, heS, hS0]
  obtain ⟨h11f, h11⟩ := rsub _ _ h10f h9f (20 / 2 ^ 53 * S) hGF
    (by linarith only [hSb 20 (by norm_num) (by norm_num),
      show (2 : ℝ) ^ 1000 < 2 ^ 1023 by norm_num])
  set Rr := value ((Fma.fma (-b1) b1 (h * h - a1 * a1) + Fma.fma h h (-(h * h))) -
    Fma.fma a1 a1 (-(a1 * a1))).toBits with hRr
  have h11' := abs_le.mp h11
  -- the computed residual against `h h - S`
  have hRR : |Rr - (H * H - S)| ≤ 52 / 100 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [h4'.1, h4'.2, h5'.1, h5'.2, h6'.1, h6'.2, h7'.1, h7'.2, h8'.1, h8'.2,
        h9'.1, h9'.2, h10'.1, h10'.2, h11'.1, h11'.2, heS, hS0, hSdef]
  have hRr10 : |Rr| ≤ 10 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [abs_le.mp hRR, hR'.1, hR'.2, hS0]
  -- hh = 2 h
  have h2f : Finite (2.0 : Float).toBits := by
    show Wasm.IEEE64.isFinite (2.0 : Float).toBits = true
    rw [show (2.0 : Float).toBits = 0x4000000000000000 by decide]; decide
  have h2v : value (2.0 : Float).toBits = 2 := two_value
  obtain ⟨h12f, h12⟩ := rmul 2.0 h h2f hhf (4 * s) (by
    rw [h2v, abs_mul, abs_of_pos hH0]; norm_num; linarith) (by
    linarith [show (4 : ℝ) * 2 ^ 500 < 2 ^ 1022 by norm_num])
  rw [h2v] at h12
  set HH := value (2.0 * h).toBits with hHHdef
  have h12' := abs_le.mp h12
  have k5 : 4 * s / 2 ^ 53 ≤ 1 / 4 * s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hHHlo : s ≤ HH := by linarith
  have hHH0 : 0 < HH := by linarith
  -- c = r / hh
  obtain ⟨h13f, h13⟩ := rdiv _ (2.0 * h) h11f h12f s hs0 (by rw [abs_of_pos hHH0]; exact hHHlo)
    (10 / 2 ^ 53 * s) (by
      rw [div_le_iff₀ hs0]
      calc |Rr| ≤ 10 / 2 ^ 53 * S := hRr10
        _ = 10 / 2 ^ 53 * s * s := by rw [← hss]; ring) (by
      linarith [show (10 : ℝ) / 2 ^ 53 * 2 ^ 500 < 2 ^ 1022 by norm_num,
        mul_le_mul_of_nonneg_left hshi (show (0 : ℝ) ≤ 10 / 2 ^ 53 by norm_num)])
  set C := value (((Fma.fma (-b1) b1 (h * h - a1 * a1) + Fma.fma h h (-(h * h))) -
    Fma.fma a1 a1 (-(a1 * a1))) / (2.0 * h)).toBits with hCdef
  refine ⟨hhf, h13f, ?_⟩
  -- assemble: the Newton term, the residual's error, the rounding of `2 h`, and the rounding of
  -- the quotient
  have hid : H - C - s = (H - s) ^ 2 / (2 * H) + ((H * H - S) - Rr) / (2 * H) +
      Rr * (HH - 2 * H) / (2 * H * HH) + (Rr / HH - C) := by
    rw [← hss]; field_simp; ring
  rw [hid]
  have t1 : (H - s) ^ 2 / (2 * H) ≤ 16 / 2 ^ 53 / 2 ^ 53 * s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (H - s) ^ 2 ≤ (4 / 2 ^ 53 * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hHs 2
    have h2 : (4 / 2 ^ 53 * s) ^ 2 = 16 / 2 ^ 53 / 2 ^ 53 * s * s := by ring
    have h3 : 16 / 2 ^ 53 / 2 ^ 53 * s * s ≤ 16 / 2 ^ 53 / 2 ^ 53 * s * (2 * H) :=
      mul_le_mul_of_nonneg_left (by linarith only [hHlo]) (by positivity)
    linarith only [h1, h2, h3]
  have t1' : 0 ≤ (H - s) ^ 2 / (2 * H) := by positivity
  have t2 : |((H * H - S) - Rr) / (2 * H)| ≤ 261 / 1000 / 2 ^ 53 * s := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * H), div_le_iff₀ (by positivity),
      abs_sub_comm]
    have hH2 : (2 - 8 / 2 ^ 53) * s ≤ 2 * H := by linarith only [hH'.1]
    have k1 : 52 / 100 / 2 ^ 53 * S ≤ 261 / 1000 / 2 ^ 53 * s * ((2 - 8 / 2 ^ 53) * s) := by
      rw [← hss]
      have k : (52 : ℝ) / 100 / 2 ^ 53 ≤ 261 / 1000 / 2 ^ 53 * (2 - 8 / 2 ^ 53) := by norm_num
      have e : 261 / 1000 / 2 ^ 53 * s * ((2 - 8 / 2 ^ 53) * s) =
          261 / 1000 / 2 ^ 53 * (2 - 8 / 2 ^ 53) * (s * s) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right k (by positivity)
    have k2 : 261 / 1000 / 2 ^ 53 * s * ((2 - 8 / 2 ^ 53) * s) ≤ 261 / 1000 / 2 ^ 53 * s * (2 * H) :=
      mul_le_mul_of_nonneg_left hH2 (by positivity)
    linarith only [k1, k2, hRR]
  have t3 : |Rr * (HH - 2 * H) / (2 * H * HH)| ≤ 41 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 570 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * H * HH),
      div_le_iff₀ (by positivity)]
    have e1 : |HH - 2 * H| ≤ 4 * s / 2 ^ 53 + s / 2 ^ 575 := by
      rw [abs_le]; constructor <;> linarith only [h12'.1, h12'.2, hes]
    have e2 : |Rr| * |HH - 2 * H| ≤ (10 / 2 ^ 53 * S) * (4 * s / 2 ^ 53 + s / 2 ^ 575) :=
      mul_le_mul hRr10 e1 (abs_nonneg _) (by positivity)
    have e3 : s * s ≤ 2 * H * HH :=
      mul_le_mul (by linarith only [hHlo]) hHHlo hs0.le (by linarith only [hH0])
    have e4 : (10 / 2 ^ 53 * S) * (4 * s / 2 ^ 53 + s / 2 ^ 575) ≤
        (41 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 570) * (s * s) := by
      rw [← hss]
      have k1 : (10 : ℝ) / 2 ^ 53 * (4 / 2 ^ 53) ≤ 41 / 2 ^ 53 / 2 ^ 53 := by norm_num
      have k2 : (10 : ℝ) / 2 ^ 53 * (1 / 2 ^ 575) ≤ 1 / 2 ^ 570 := by norm_num
      have hs3 : 0 ≤ s * s * s := by positivity
      have : (10 / 2 ^ 53 * (s * s)) * (4 * s / 2 ^ 53 + s / 2 ^ 575) =
          (10 / 2 ^ 53 * (4 / 2 ^ 53) + 10 / 2 ^ 53 * (1 / 2 ^ 575)) * (s * s * s) := by ring
      rw [this]
      have : (41 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 570) * (s * s) =
          (41 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 570) * (s * s * s) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hs3
    have e5 : (41 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 570) * (s * s) ≤
        (41 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 570) * (2 * H * HH) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    linarith only [e2, e4, e5]
  have t4 : |Rr / HH - C| ≤ 10 / 2 ^ 53 / 2 ^ 53 * s + s / 2 ^ 575 := by
    rw [abs_sub_comm]
    have : 10 / 2 ^ 53 * s / 2 ^ 53 = 10 / 2 ^ 53 / 2 ^ 53 * s := by ring
    linarith only [h13, this, hes]
  calc |(H - s) ^ 2 / (2 * H) + ((H * H - S) - Rr) / (2 * H) + Rr * (HH - 2 * H) / (2 * H * HH) +
        (Rr / HH - C)|
      ≤ |(H - s) ^ 2 / (2 * H)| + |((H * H - S) - Rr) / (2 * H)| +
          |Rr * (HH - 2 * H) / (2 * H * HH)| + |Rr / HH - C| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
    _ ≤ 27 / 100 / 2 ^ 53 * s := by
        rw [abs_of_nonneg t1']
        have k : (16 : ℝ) / 2 ^ 53 / 2 ^ 53 + 41 / 2 ^ 53 / 2 ^ 53 + 10 / 2 ^ 53 / 2 ^ 53 +
          1 / 2 ^ 570 + 1 / 2 ^ 575 + 261 / 1000 / 2 ^ 53 ≤ 27 / 100 / 2 ^ 53 := by norm_num
        have : (16 / 2 ^ 53 / 2 ^ 53 + 41 / 2 ^ 53 / 2 ^ 53 + 10 / 2 ^ 53 / 2 ^ 53 +
          1 / 2 ^ 570 + 1 / 2 ^ 575 + 261 / 1000 / 2 ^ 53) * s ≤ 27 / 100 / 2 ^ 53 * s :=
          mul_le_mul_of_nonneg_right k hs0.le
        linarith only [t1, t2, t3, t4, this]

#print axioms core_bound

end Library.Numerics.Float64.Hypot.HypotCore
