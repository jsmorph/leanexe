module

public import Demos.Pump.Window
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The window's posterior functions of `Window.lean` compute the patch's `digits` of the histogram of
the last 32 patterns.

`W8.val x` is the number that the limbs of `x` stand for, limb `i` weighted by `2 ^ (32 i)`, and
`W8.Limbs x` states that every limb lies below `2 ^ 32`.  For numbers with limbs,
`mulSmall8_spec` states that `mulSmall8 x c` has limbs and stands for `x c` when `c < 2 ^ 32` and
`x c < 2 ^ 256`, `add8_spec` that `add8 x y` has limbs and stands for `x + y` when that lies below
`2 ^ 256`, and `le8_eq` that `le8 x y` is `decide (x ≤ y)`.  `quot14_eq` states that `quot14 n d`
is `n / d` when `0 < d`, `n < 2 ^ 14 d`, and `d · 2 ^ 14 < 2 ^ 256`.

`RingOf r0 r1 len ps` states that the ring of the words `r0` and `r1` holds the patterns `ps`,
oldest first: `len` is the number of patterns up to 32, and for each `j` below it `nib r0 r1 j`
is the pattern `j` places before the newest, the one at `j` in `ps.reverse`.  `ringOf_nil`
states it for the empty ring and the empty list, and `ringOf_push` states that `pushRing`, with
the count `if len < 32 then len + 1 else 32`, keeps it for `ps ++ [p]`.  `nib_eq` reads a pattern
as the nibble `j` of the ring's 128-bit number `ringVal r0 r1`, and `ringVal_push` states that a
push turns that number `R` into `(16 R + p) % 2 ^ 128`.

`window ps` is the list of the last 32 patterns of `ps`, and `h` below is its histogram
`(window ps).foldl observe empty`.  For a ring of `ps`, `windowPQ_eq` states that `windowPQ`
gives `P = leakProduct h` and `Q = 9 · healthyProduct h` as numbers with limbs.  `window_products`
bounds `P` by `36 ^ 32` and `healthyProduct h` by `60 ^ 32`, and `window_bounds` derives
`P < 2 ^ 166`, `Q < 2 ^ 193`, `20001 P + Q < 2 ^ 195`, and `2 (P + Q) · 2 ^ 14 < 2 ^ 209`, the
bound of the products that `quot14` forms.  `windowDigits_eq` states that `windowDigits` is
`digits h`, which `digits_correct` states is `round4 (exactPosterior h)`, and
`windowDigits_conditional` states that it is `⌊10000 · μ[fault | seen] + 1/2⌋` under the
hypotheses of `digits_conditional` for the list `window ps`.
-/

namespace Demos.Pump

/-! ## Numbers of eight limbs -/

/-- The number that the limbs of `x` stand for: limb `i` weighted by `2 ^ (32 i)`. -/
def W8.val (x : W8) : Nat :=
  x.a0.toNat + 2 ^ 32 * x.a1.toNat + 2 ^ 64 * x.a2.toNat + 2 ^ 96 * x.a3.toNat +
    2 ^ 128 * x.a4.toNat + 2 ^ 160 * x.a5.toNat + 2 ^ 192 * x.a6.toNat + 2 ^ 224 * x.a7.toNat

/-- Every limb of `x` lies below `2 ^ 32`. -/
def W8.Limbs (x : W8) : Prop :=
  x.a0.toNat < 2 ^ 32 ∧ x.a1.toNat < 2 ^ 32 ∧ x.a2.toNat < 2 ^ 32 ∧ x.a3.toNat < 2 ^ 32 ∧
    x.a4.toNat < 2 ^ 32 ∧ x.a5.toNat < 2 ^ 32 ∧ x.a6.toNat < 2 ^ 32 ∧ x.a7.toNat < 2 ^ 32

/-- The low 32 bits of a word. -/
theorem toNat_low32 (t : UInt64) : (t &&& 0xFFFFFFFF).toNat = t.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The high 32 bits of a word. -/
theorem toNat_high32 (t : UInt64) : (t >>> 32).toNat = t.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftRight_eq_div_pow]

/-- A step of `mulSmall8` on limbs: the limb and the carry out stand for `x c + k`. -/
theorem mulStep_spec {x c k : UInt64} (hx : x.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32)
    (hk : k.toNat < 2 ^ 32) :
    (mulStep x c k).1.toNat < 2 ^ 32 ∧ (mulStep x c k).2.toNat < 2 ^ 32 ∧
      (mulStep x c k).1.toNat + 2 ^ 32 * (mulStep x c k).2.toNat =
        x.toNat * c.toNat + k.toNat := by
  have hp : x.toNat * c.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have ht : (x * c + k).toNat = x.toNat * c.toNat + k.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := x.toNat * c.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [mulStep, toNat_low32, toNat_high32, ht]
  omega

/-- A step of `add8` on limbs: the limb and the carry out stand for `x + y + k`. -/
theorem addStep_spec {x y k : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hk : k.toNat < 2 ^ 32) :
    (addStep x y k).1.toNat < 2 ^ 32 ∧ (addStep x y k).2.toNat < 2 ^ 32 ∧
      (addStep x y k).1.toNat + 2 ^ 32 * (addStep x y k).2.toNat =
        x.toNat + y.toNat + k.toNat := by
  have ht : (x + y + k).toNat = x.toNat + y.toNat + k.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (a := x.toNat + y.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [addStep, toNat_low32, toNat_high32, ht]
  omega

/-- The product of `x` and `c` limb by limb. -/
theorem val_mul (x : W8) (c : Nat) : x.val * c =
    x.a0.toNat * c + 2 ^ 32 * (x.a1.toNat * c) + 2 ^ 64 * (x.a2.toNat * c) +
      2 ^ 96 * (x.a3.toNat * c) + 2 ^ 128 * (x.a4.toNat * c) + 2 ^ 160 * (x.a5.toNat * c) +
      2 ^ 192 * (x.a6.toNat * c) + 2 ^ 224 * (x.a7.toNat * c) := by
  unfold W8.val
  ring

/-- `mulSmall8 x c` has limbs and stands for `x c` when that lies below `2 ^ 256`. -/
theorem mulSmall8_spec {x : W8} {c : UInt64} (hx : x.Limbs) (hc : c.toNat < 2 ^ 32)
    (hv : x.val * c.toNat < 2 ^ 256) :
    (mulSmall8 x c).Limbs ∧ (mulSmall8 x c).val = x.val * c.toNat := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have e0 := mulStep_spec (k := 0) h0 hc (by decide)
  have e1 := mulStep_spec h1 hc e0.2.1
  have e2 := mulStep_spec h2 hc e1.2.1
  have e3 := mulStep_spec h3 hc e2.2.1
  have e4 := mulStep_spec h4 hc e3.2.1
  have e5 := mulStep_spec h5 hc e4.2.1
  have e6 := mulStep_spec h6 hc e5.2.1
  have e7 := mulStep_spec h7 hc e6.2.1
  simp only [UInt64.reduceToNat, Nat.add_zero] at e0
  refine ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1⟩, ?_⟩
  rw [val_mul] at hv ⊢
  simp only [mulSmall8, W8.val]
  omega

/-- `add8 x y` has limbs and stands for `x + y` when that lies below `2 ^ 256`. -/
theorem add8_spec {x y : W8} (hx : x.Limbs) (hy : y.Limbs) (hv : x.val + y.val < 2 ^ 256) :
    (add8 x y).Limbs ∧ (add8 x y).val = x.val + y.val := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hy
  have e0 := addStep_spec (k := 0) h0 g0 (by decide)
  have e1 := addStep_spec h1 g1 e0.2.1
  have e2 := addStep_spec h2 g2 e1.2.1
  have e3 := addStep_spec h3 g3 e2.2.1
  have e4 := addStep_spec h4 g4 e3.2.1
  have e5 := addStep_spec h5 g5 e4.2.1
  have e6 := addStep_spec h6 g6 e5.2.1
  have e7 := addStep_spec h7 g7 e6.2.1
  simp only [UInt64.reduceToNat, Nat.add_zero] at e0
  refine ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1⟩, ?_⟩
  simp only [W8.val] at hv
  simp only [add8, W8.val]
  omega

/-- `le8` compares the numbers that two sets of limbs stand for. -/
theorem le8_eq {x y : W8} (hx : x.Limbs) (hy : y.Limbs) : le8 x y = decide (x.val ≤ y.val) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hy
  unfold le8 W8.val
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le]
  split_ifs <;> simp only [decide_eq_decide] <;> omega

/-! ## Quotient -/

/-- The shift amount of `quot14`'s step `k`, `13 - k`. -/
theorem toNat_sub_ofNat13 {k : Nat} (hk : k < 14) : (13 - UInt64.ofNat k).toNat = 13 - k := by
  have h1 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h2 : UInt64.ofNat k ≤ 13 := by
    rw [UInt64.le_iff_toNat_le, h1]
    show k ≤ 13
    omega
  rw [UInt64.toNat_sub_of_le _ _ h2, h1]
  rfl

/-- The bit that `quot14`'s step `k` tries, `2 ^ (13 - k)`. -/
theorem toNat_bit13 {k : Nat} (hk : k < 14) :
    ((1 : UInt64) <<< (13 - UInt64.ofNat k)).toNat = 2 ^ (13 - k) := by
  rw [UInt64.toNat_shiftLeft, toNat_sub_ofNat13 hk, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (a := 13 - k) (by omega), Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]

/-- `quot14 n d` is `n / d` when the quotient lies below `2 ^ 14` and `d · 2 ^ 14` below
`2 ^ 256`. -/
theorem quot14_eq {n d : W8} (hn : n.Limbs) (hd : d.Limbs) (hd0 : 0 < d.val)
    (hq : n.val < 2 ^ 14 * d.val) (hb : d.val * 2 ^ 14 < 2 ^ 256) :
    (quot14 n d).toNat = n.val / d.val := by
  obtain ⟨Q, hQ⟩ : ∃ Q, n.val / d.val = Q := ⟨_, rfl⟩
  have hQ14 : Q < 2 ^ 14 := hQ ▸ (Nat.div_lt_iff_lt_mul hd0).2 hq
  have key := LeanExe.Dialect.loop_induction (n := 14) (init := (0 : UInt64))
    (f := fun k q =>
      let t := q + ((1 : UInt64) <<< (13 - k))
      if le8 (mulSmall8 d t) n then t else q)
    (fun k q => q.toNat ≤ Q ∧ Q < q.toNat + 2 ^ (14 - k) ∧ q.toNat + 2 ^ (14 - k) ≤ 2 ^ 14)
    (by simp only [UInt64.reduceToNat, Nat.sub_zero]; omega)
    (fun k q hk ih => by
      have hk' : k < 14 := by simpa using hk
      obtain ⟨i1, i2, i3⟩ := ih
      have hm : 2 ^ (14 - k) = 2 * 2 ^ (13 - k) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [show 14 - (k + 1) = 13 - k by omega]
      have ht : (q + (1 : UInt64) <<< (13 - UInt64.ofNat k)).toNat = q.toNat + 2 ^ (13 - k) := by
        rw [UInt64.toNat_add, toNat_bit13 hk']
        exact Nat.mod_eq_of_lt (by omega)
      have hv := mulSmall8_spec hd (c := q + (1 : UInt64) <<< (13 - UInt64.ofNat k)) (by omega)
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hb)
      have hle : le8 (mulSmall8 d (q + (1 : UInt64) <<< (13 - UInt64.ofNat k))) n =
          decide (q.toNat + 2 ^ (13 - k) ≤ Q) := by
        rw [le8_eq hv.1 hn, hv.2, ht, decide_eq_decide, ← hQ, Nat.le_div_iff_mul_le hd0,
          Nat.mul_comm]
      simp only [hle, decide_eq_true_eq]
      split_ifs with hc
      · rw [ht]
        omega
      · omega)
  rw [show (14 : UInt64).toNat = 14 from rfl, Nat.sub_self, pow_zero] at key
  unfold quot14
  omega

/-! ## Ring -/

/-- The 128-bit number of the ring's two words. -/
def ringVal (r0 r1 : UInt64) : Nat := r1.toNat * 2 ^ 64 + r0.toNat

/-- The patterns `ps`, oldest first, fill the ring of `len` patterns: `len` counts the newest
patterns up to 32, and the pattern `j` places before the newest is the one at `j` in the reversed
list. -/
def RingOf (r0 r1 len : UInt64) (ps : List Pattern) : Prop :=
  len.toNat = min ps.length 32 ∧
    ∀ j (hj : j < min ps.length 32),
      (nib r0 r1 (UInt64.ofNat j)).toNat = (ps.reverse[j]'(by simp; omega)).val

/-- Nibble `j` of `X` depends only on `X % M` when `16 ^ (j + 1)` divides `M`. -/
theorem nibble_mod {X M j : Nat} (h : 16 ^ (j + 1) ∣ M) :
    X % M / 16 ^ j % 16 = X / 16 ^ j % 16 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by rwa [← pow_succ])]

/-- `16 ^ j` divides `2 ^ (4 m)` for `j ≤ m`. -/
theorem sixteen_pow_dvd {j m : Nat} (h : j ≤ m) : 16 ^ j ∣ 2 ^ (4 * m) := by
  rw [pow_mul]
  exact Nat.pow_dvd_pow 16 h

/-- `nib` reads the nibble `j` of the ring's number. -/
theorem nib_eq (r0 r1 : UInt64) {j : Nat} (hj : j < 32) :
    (nib r0 r1 (UInt64.ofNat j)).toNat = ringVal r0 r1 / 16 ^ j % 16 := by
  have hj' : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h0 := r0.toNat_lt_size
  have m15 : (15 : UInt64).toNat = 2 ^ 4 - 1 := rfl
  unfold nib ringVal
  by_cases h : j < 16
  · rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hj']; exact h), UInt64.toNat_and,
      UInt64.toNat_shiftRight, UInt64.toNat_mul, hj', m15, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, show (4 : UInt64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (a := 4 * j) (by omega), Nat.mod_eq_of_lt (a := 4 * j) (by omega),
      pow_mul, ← nibble_mod (M := 2 ^ 64) (sixteen_pow_dvd (m := 16) (by omega))]
    congr 2
    unfold UInt64.size at h0
    omega
  · have hle : (16 : UInt64) ≤ UInt64.ofNat j := by
      rw [UInt64.le_iff_toNat_le, hj']
      show 16 ≤ j
      omega
    have hs : (UInt64.ofNat j - 16).toNat = j - 16 := by
      rw [UInt64.toNat_sub_of_le _ _ hle, hj']
      rfl
    rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hj']; exact h), UInt64.toNat_and,
      UInt64.toNat_shiftRight, UInt64.toNat_mul, hs, m15, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, show (4 : UInt64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (a := 4 * (j - 16)) (by omega),
      Nat.mod_eq_of_lt (a := 4 * (j - 16)) (by omega), pow_mul,
      show 16 ^ j = 2 ^ 64 * 16 ^ (j - 16) by
        rw [show (2 : Nat) ^ 64 = 16 ^ 16 by norm_num, ← pow_add]
        congr 1
        omega,
      ← Nat.div_div_eq_div_mul]
    congr 2
    unfold UInt64.size at h0
    omega

/-- A push of `p` turns the ring's number `R` into `(16 R + p) % 2 ^ 128`. -/
theorem ringVal_push (r0 r1 : UInt64) {p : UInt64} (hp : p.toNat < 16) :
    ringVal (pushRing r0 r1 p).1 (pushRing r0 r1 p).2 =
      (16 * ringVal r0 r1 + p.toNat) % 2 ^ 128 := by
  have h0 := r0.toNat_lt_size
  have h1 := r1.toNat_lt_size
  unfold UInt64.size at h0 h1
  unfold pushRing ringVal
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  omega

/-- The empty ring holds the empty list. -/
theorem ringOf_nil : RingOf 0 0 0 [] := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp at hj

/-- A push of `p` that counts up to 32 keeps the ring of `ps` a ring of `ps ++ [p]`. -/
theorem ringOf_push {r0 r1 len : UInt64} {ps : List Pattern} (h : RingOf r0 r1 len ps)
    (p : Pattern) :
    RingOf (pushRing r0 r1 (UInt64.ofNat p.val)).1 (pushRing r0 r1 (UInt64.ofNat p.val)).2
      (if len < 32 then len + 1 else 32) (ps ++ [p]) := by
  obtain ⟨hl, hn⟩ := h
  have hp : (UInt64.ofNat p.val).toNat = p.val :=
    UInt64.toNat_ofNat_of_lt' (by have := p.isLt; unfold UInt64.size; omega)
  have hp8 := p.isLt
  have hR := ringVal_push r0 r1 (p := UInt64.ofNat p.val) (by rw [hp]; omega)
  rw [hp] at hR
  have hrev : (ps ++ [p]).reverse = p :: ps.reverse := by simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [List.length_append, List.length_singleton]
    split_ifs with h32
    · rw [UInt64.lt_iff_toNat_lt, show (32 : UInt64).toNat = 32 from rfl] at h32
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [UInt64.lt_iff_toNat_lt, show (32 : UInt64).toNat = 32 from rfl] at h32
      show 32 = _
      omega
  · rw [List.length_append, List.length_singleton] at hj
    rw [nib_eq _ _ (by omega), hR, List.getElem_of_eq hrev]
    rcases j with _ | i
    · rw [List.getElem_cons_zero, pow_zero, Nat.div_one,
        Nat.mod_mod_of_dvd _ (by norm_num : 16 ∣ 2 ^ 128)]
      omega
    · have hd : 16 ^ (i + 1 + 1) ∣ 2 ^ 128 := sixteen_pow_dvd (m := 32) (by omega)
      rw [List.getElem_cons_succ, ← hn i (by omega), nib_eq _ _ (by omega), nibble_mod hd,
        pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      omega

/-! ## Window -/

/-- The window of `ps`: its last 32 patterns, oldest first. -/
def window (ps : List Pattern) : List Pattern := ps.drop (ps.length - 32)

/-- The window holds at most 32 patterns. -/
theorem window_length (ps : List Pattern) : (window ps).length ≤ 32 := by
  unfold window
  rw [List.length_drop]
  omega

/-- `leakW` gives the leaking column's entries. -/
theorem leakW_eq (q : Pattern) : (leakW (UInt64.ofNat q.val)).toNat = leakEntry q.val := by
  fin_cases q <;> decide

/-- `healthyW` gives the healthy column's entries. -/
theorem healthyW_eq (q : Pattern) : (healthyW (UInt64.ofNat q.val)).toNat = healthyEntry q.val := by
  fin_cases q <;> decide

/-- The empty histogram counts no pattern. -/
theorem frequency_empty {i : Nat} (hi : i < 8) : frequency empty i = 0 :=
  (frequency_eq empty ⟨i, hi⟩).trans (by simp [empty])

/-- `A = 1` for the empty histogram. -/
theorem leakProduct_empty : leakProduct empty = 1 :=
  Finset.prod_eq_one fun i hi => by rw [frequency_empty (Finset.mem_range.mp hi), pow_zero]

/-- `B = 1` for the empty histogram. -/
theorem healthyProduct_empty : healthyProduct empty = 1 :=
  Finset.prod_eq_one fun i hi => by rw [frequency_empty (Finset.mem_range.mp hi), pow_zero]

/-- Observing the patterns of `xs` multiplies `A` by their leaking entries. -/
theorem leakProduct_foldl (xs : List Pattern) (h : Histogram) :
    leakProduct (xs.foldl observe h) = leakProduct h * (xs.map fun p => leakEntry p.val).prod := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, leakProduct_observe, List.map_cons, List.prod_cons, Nat.mul_assoc]

/-- Observing the patterns of `xs` multiplies `B` by their healthy entries. -/
theorem healthyProduct_foldl (xs : List Pattern) (h : Histogram) :
    healthyProduct (xs.foldl observe h) =
      healthyProduct h * (xs.map fun p => healthyEntry p.val).prod := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, healthyProduct_observe, List.map_cons, List.prod_cons, Nat.mul_assoc]

/-- The product of the leaking entries of `xs` is at most `36 ^ xs.length`. -/
theorem leakList_le (xs : List Pattern) :
    (xs.map fun p => leakEntry p.val).prod ≤ 36 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (entries a.val a.isLt).2.2.2.1 ih

/-- The product of the healthy entries of `xs` is at most `60 ^ xs.length`. -/
theorem healthyList_le (xs : List Pattern) :
    (xs.map fun p => healthyEntry p.val).prod ≤ 60 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (entries a.val a.isLt).2.2.2.2 ih

/-- `windowPQ` gives, as numbers with limbs, `P = leakProduct h` and `Q = 9 · healthyProduct h`
for the histogram `h` of the window. -/
theorem windowPQ_eq {r0 r1 len : UInt64} {ps : List Pattern} (hr : RingOf r0 r1 len ps) :
    (windowPQ r0 r1 len).1.Limbs ∧ (windowPQ r0 r1 len).2.Limbs ∧
      (windowPQ r0 r1 len).1.val = leakProduct ((window ps).foldl observe empty) ∧
      (windowPQ r0 r1 len).2.val = 9 * healthyProduct ((window ps).foldl observe empty) := by
  obtain ⟨hl, hn⟩ := hr
  have key := LeanExe.Dialect.loop_induction (n := 32)
    (init := ((⟨1, 0, 0, 0, 0, 0, 0, 0⟩ : W8), (⟨9, 0, 0, 0, 0, 0, 0, 0⟩ : W8)))
    (f := fun j acc =>
      if j < len then
        let p := nib r0 r1 j
        (mulSmall8 acc.1 (leakW p), mulSmall8 acc.2 (healthyW p))
      else acc)
    (fun k acc => acc.1.Limbs ∧ acc.2.Limbs ∧
      acc.1.val = ((ps.reverse.take (min k len.toNat)).map fun p => leakEntry p.val).prod ∧
      acc.2.val = 9 * ((ps.reverse.take (min k len.toNat)).map fun p => healthyEntry p.val).prod)
    (by simp [W8.Limbs, W8.val])
    (fun k acc hk ih => by
      have hk' : k < 32 := by simpa using hk
      obtain ⟨l1, l2, v1, v2⟩ := ih
      have hkn : (UInt64.ofNat k).toNat = k :=
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
      dsimp only
      by_cases hkl : k < len.toNat
      · have hc : UInt64.ofNat k < len := by
          rw [UInt64.lt_iff_toNat_lt, hkn]
          exact hkl
        have hkr : k < ps.reverse.length := by
          rw [List.length_reverse]
          omega
        have hnib : nib r0 r1 (UInt64.ofNat k) = UInt64.ofNat (ps.reverse[k]'hkr).val := by
          apply UInt64.toNat_inj.mp
          rw [hn k (by omega), UInt64.toNat_ofNat_of_lt'
            (by have := (ps.reverse[k]'hkr).isLt; unfold UInt64.size; omega)]
        have ht : ps.reverse.take (min (k + 1) len.toNat) =
            ps.reverse.take (min k len.toNat) ++ [ps.reverse[k]'hkr] := by
          rw [show min (k + 1) len.toNat = k + 1 by omega, show min k len.toNat = k by omega,
            List.take_succ_eq_append_getElem hkr]
        have hlen : (ps.reverse.take (min (k + 1) len.toNat)).length ≤ 32 := by
          rw [List.length_take]
          omega
        have bL := (leakList_le _).trans (Nat.pow_le_pow_right (by norm_num) hlen)
        have bH := (healthyList_le _).trans (Nat.pow_le_pow_right (by norm_num) hlen)
        rw [ht, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          at bL bH
        have eL := (entries _ (ps.reverse[k]'hkr).isLt).2.2.2.1
        have eH := (entries _ (ps.reverse[k]'hkr).isLt).2.2.2.2
        rw [ite_eq_left hc]
        dsimp only
        rw [hnib]
        have m1 := mulSmall8_spec l1 (c := leakW (UInt64.ofNat (ps.reverse[k]'hkr).val))
          (by rw [leakW_eq]; omega) (by rw [leakW_eq, v1]; omega)
        have m2 := mulSmall8_spec l2 (c := healthyW (UInt64.ofNat (ps.reverse[k]'hkr).val))
          (by rw [healthyW_eq]; omega) (by rw [healthyW_eq, v2, Nat.mul_assoc]; omega)
        refine ⟨m1.1, m2.1, ?_, ?_⟩
        · rw [m1.2, v1, leakW_eq, ht, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
        · rw [m2.2, v2, healthyW_eq, ht, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, Nat.mul_assoc]
      · have hc : ¬ UInt64.ofNat k < len := by
          rw [UInt64.lt_iff_toNat_lt, hkn]
          exact hkl
        rw [ite_eq_right hc, show min (k + 1) len.toNat = min k len.toNat by omega]
        exact ⟨l1, l2, v1, v2⟩)
  rw [show (32 : UInt64).toNat = 32 from rfl, show min 32 len.toNat = len.toNat by omega, hl,
    List.take_reverse, show ps.length - min ps.length 32 = ps.length - 32 by omega] at key
  simp only [List.map_reverse, List.prod_reverse] at key
  rw [leakProduct_foldl, healthyProduct_foldl, leakProduct_empty, healthyProduct_empty, one_mul,
    one_mul]
  exact key

/-- The window's products: `leakProduct h ≤ 36 ^ 32` and `healthyProduct h ≤ 60 ^ 32`. -/
theorem window_products (ps : List Pattern) :
    leakProduct ((window ps).foldl observe empty) ≤ 36 ^ 32 ∧
      healthyProduct ((window ps).foldl observe empty) ≤ 60 ^ 32 := by
  rw [leakProduct_foldl, healthyProduct_foldl, leakProduct_empty, healthyProduct_empty, one_mul,
    one_mul]
  exact ⟨(leakList_le _).trans (Nat.pow_le_pow_right (by norm_num) (window_length ps)),
    (healthyList_le _).trans (Nat.pow_le_pow_right (by norm_num) (window_length ps))⟩

/-- The bounds of the window's numbers: for `P ≤ 36 ^ 32` and `Q ≤ 9 · 60 ^ 32`, `P < 2 ^ 166`,
`Q < 2 ^ 193`, `20001 P + Q < 2 ^ 195`, and `2 (P + Q) · 2 ^ 14 < 2 ^ 209`, which bounds the
products that `quot14` forms. -/
theorem window_bounds {P Q : Nat} (hP : P ≤ 36 ^ 32) (hQ : Q ≤ 9 * 60 ^ 32) :
    P < 2 ^ 166 ∧ Q < 2 ^ 193 ∧ 20001 * P + Q < 2 ^ 195 ∧ 2 * (P + Q) * 2 ^ 14 < 2 ^ 209 := by
  omega

/-- `windowDigits`'s quotient `(20001 A + 9 B) / (2 (A + 9 B))` is `roundedNat A B`. -/
theorem quotient_eq (A B : Nat) : (A * 20001 + 9 * B) / ((A + 9 * B) * 2) = roundedNat A B := by
  unfold roundedNat
  congr 1 <;> ring

/-- `windowDigits` gives the patch's `digits` of the window's histogram. -/
theorem windowDigits_eq {r0 r1 len : UInt64} {ps : List Pattern} (hr : RingOf r0 r1 len ps) :
    (windowDigits r0 r1 len).toNat = digits ((window ps).foldl observe empty) := by
  obtain ⟨l1, l2, v1, v2⟩ := windowPQ_eq hr
  obtain ⟨hA, hB⟩ := window_products ps
  obtain ⟨hP, hQ, hN, -⟩ := window_bounds hA (Nat.mul_le_mul_left 9 hB)
  have hB0 := healthyProduct_pos ((window ps).foldl observe empty)
  have c20001 : (20001 : UInt64).toNat = 20001 := rfl
  have c2 : (2 : UInt64).toNat = 2 := rfl
  have m1 := mulSmall8_spec l1 (c := 20001) (by rw [c20001]; omega)
    (by rw [v1, c20001]; omega)
  rw [c20001, v1] at m1
  have a1 := add8_spec m1.1 l2 (by rw [m1.2, v2]; omega)
  rw [m1.2, v2] at a1
  have a2 := add8_spec l1 l2 (by rw [v1, v2]; omega)
  rw [v1, v2] at a2
  have m2 := mulSmall8_spec a2.1 (c := 2) (by rw [c2]; omega)
    (by rw [a2.2, c2]; omega)
  rw [a2.2, c2] at m2
  have hq := quot14_eq a1.1 m2.1 (by rw [m2.2]; omega) (by rw [a1.2, m2.2]; omega)
    (by rw [m2.2]; omega)
  unfold windowDigits
  dsimp only
  rw [hq, a1.2, m2.2, quotient_eq, roundedNat_eq, digits_correct]

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- The digits of the window are the rounding of the conditional probability of a fault given
the observations of the window, under the hypotheses of `digits_conditional`. -/
theorem windowDigits_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fault seen : Set Ω)
    (hf : MeasurableSet fault) (hs : MeasurableSet seen) {r0 r1 len : UInt64}
    {ps : List Pattern} (hr : RingOf r0 r1 len ps) (prior : μ.real fault = 1 / 10)
    (leakLaw : μ[seen | fault].toReal = (likelihood leaking (window ps) : ℝ))
    (healthyLaw : μ[seen | faultᶜ].toReal = (likelihood healthy (window ps) : ℝ)) :
    (windowDigits r0 r1 len).toNat = ⌊10000 * μ[fault | seen].toReal + 1/2⌋.toNat := by
  rw [windowDigits_eq hr]
  exact digits_conditional μ fault seen hf hs (window ps) prior leakLaw healthyLaw

#print axioms mulSmall8_spec
#print axioms add8_spec
#print axioms le8_eq
#print axioms quot14_eq
#print axioms ringOf_nil
#print axioms ringOf_push
#print axioms nib_eq
#print axioms ringVal_push
#print axioms windowPQ_eq
#print axioms window_products
#print axioms window_bounds
#print axioms windowDigits_eq
#print axioms windowDigits_conditional

end Demos.Pump
