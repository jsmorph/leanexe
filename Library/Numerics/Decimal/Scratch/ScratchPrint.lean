module

public import Library.Numerics.Decimal.Scratch.ScratchParse

@[expose] public section

/-! `print64EcmaWith` against `PrintFloat.print64Ecma`: for every word and every scratch of at
least `SIZE` words, the scratch that `print64EcmaWith x w` returns holds the text of
`print64Ecma w` from `RX` on, the length it returns is the text's, and the scratch keeps its
size.  The search of `shortest` starts between the biased exponents `2 ^ 62 - 322` and
`2 ^ 62 + 321` and tries at most 2,000 of them, so every power of ten that a quotient builds lies
between `10 ^ -2323` and `10 ^ 321`, and the regions hold the quotients of every exponent that
the search can reach.  The text has at most 42 bytes, since a layout writes at most 19 digits of
the significand and of the exponent. -/

namespace Library.Numerics.Decimal.Scratch.ScratchPrint
open Library.Numerics.Arithmetic.Uscale LeanExe.Dialect Scratch ScratchArith
open Library.Numerics.Decimal.PrintFloat

theorem holds_two (x : Array UInt64) (a b : UInt64) (hx : 2 ≤ x.size) :
    Holds ((x.set! 0 a).set! 1 b) 0 (LeanExe.build 2 fun i => if i == 0 then a else b) := by
  refine ⟨by simp [build_size]; omega, fun i hi => ?_⟩
  rw [build_size] at hi
  have h2 : (2 : UInt64).toNat = 2 := rfl
  rw [h2] at hi
  rw [build_get (by rw [h2]; exact hi)]
  rw [get_set _ 1 b _ (by simp; omega)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [ite_eq_right (by omega), get_set _ 0 a _ (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_left (by omega)]; rfl

theorem quotAtW_eq (x : Array UInt64) (N sn sd jb : UInt64) (hx : 1208 ≤ x.size)
    (hsn : sn.toNat ≤ 2047) (hsd : sd.toNat ≤ 1100) (hj1 : 2 ^ 62 - 2330 ≤ jb.toNat)
    (hj2 : jb.toNat ≤ 2 ^ 62 + 330) :
    (quotAtW x N sn sd jb).1 = quotAt N sn sd jb ∧ (quotAtW x N sn sd jb).2.size = x.size := by
  have hl := holds_two x (N &&& 0xFFFFFFFF) (N >>> 32) (by omega)
  have hls : (LeanExe.build 2 fun i => if i == 0 then N &&& 0xFFFFFFFF else N >>> 32).size = 2 :=
    by simp [build_size]
  have hs1 : ((x.set! 0 (N &&& 0xFFFFFFFF)).set! 1 (N >>> 32)).size = x.size := by simp
  unfold quotAtW quotAt limbsOf
  rw [show RA.toNat = 0 from rfl, show (RA + 1).toNat = 1 from rfl, show RB.toNat = 264 from rfl]
  dsimp only
  generalize (x.set! 0 (N &&& 0xFFFFFFFF)).set! 1 (N >>> 32) = x1 at hl hs1 ⊢
  generalize (LeanExe.build 2 fun i => if i == 0 then N &&& 0xFFFFFFFF else N >>> 32) = n at hl hls ⊢
  have hb1 : (LeanExe.build 1 fun _ => (1 : UInt64)).size = 1 := by simp [build_size]
  by_cases hup : jb ≥ 0x4000000000000000
  · simp only [hup, ↓reduceIte]
    have hk : (jb - 0x4000000000000000).toNat = jb.toNat - 2 ^ 62 :=
      UInt64.toNat_sub_of_le _ _ hup
    have hq : 2 ^ 62 ≤ jb.toNat := UInt64.le_iff_toNat_le.mp hup
    have h1 := holds_one x1 264 1 (by omega)
    have h2 := holds_set x1 n 0 264 1 hl (by omega)
    obtain ⟨m1, m2, m3⟩ := mulPow10At_spec (x1.set! 264 1) _ RB 1 (jb - 0x4000000000000000)
      (by rw [RB_toNat]; exact h1) (by rw [hb1]; rfl) (by rw [RB_toNat, hb1, hk]; simp; omega)
      (by rw [RB_toNat, hb1, hk]; omega)
    rw [RB_toNat, hb1] at m3
    rw [RB_toNat] at m1
    rw [hb1] at m2
    have h3 := holds_frame h2 m3 (by omega)
    have hnb : (1 + (jb - 0x4000000000000000) / 9 + 1).toNat =
        (mulPow10 (LeanExe.build 1 fun _ => (1 : UInt64)) (jb - 0x4000000000000000)).size := by
      have h9 : ((jb - 0x4000000000000000) / 9).toNat = (jb.toNat - 2 ^ 62) / 9 := by
        rw [UInt64.toNat_div, hk]; rfl
      have h3 := toNat_add3 1 ((jb - 0x4000000000000000) / 9) 1 (by rw [h9]; simp; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    obtain ⟨q1, q2⟩ := scaledQuotAt_spec _ n _ 2 _ sn sd 63 h3 m1 (by rw [hls]; rfl) hnb
      (by omega) (by rw [m2, hk]; omega) (by omega) (by rw [m2, hk]; omega) (by decide)
      (by rw [m3.1]; simp; omega)
    exact ⟨q1, by rw [q2, m3.1]; simp [hs1]⟩
  · simp only [hup, ↓reduceIte]
    have hq : jb.toNat < 2 ^ 62 := by
      have := hup; rw [ge_iff_le, UInt64.le_iff_toNat_le] at this; simpa using this
    have hk : (0x4000000000000000 - jb).toNat = 2 ^ 62 - jb.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
    obtain ⟨m1, m2, m3⟩ := mulPow10At_spec x1 n RA 2 (0x4000000000000000 - jb)
      (by rw [RA_toNat]; exact hl) (by rw [hls]; rfl) (by rw [RA_toNat, hls, hk, hs1]; omega)
      (by rw [RA_toNat, hls, hk]; omega)
    rw [RA_toNat, hls] at m3
    rw [RA_toNat] at m1
    rw [hls] at m2
    have h1 := holds_one (mulPow10At x1 RA 2 (0x4000000000000000 - jb)) 264 1
      (by rw [m3.1]; omega)
    have h2 := holds_set _ _ 0 264 1 m1 (by rw [m2, hk]; omega)
    have hna : (2 + (0x4000000000000000 - jb) / 9 + 1).toNat =
        (mulPow10 n (0x4000000000000000 - jb)).size := by
      have h9 : ((0x4000000000000000 - jb) / 9).toNat = (2 ^ 62 - jb.toNat) / 9 := by
        rw [UInt64.toNat_div, hk]; rfl
      have h3 := toNat_add3 2 ((0x4000000000000000 - jb) / 9) 1 (by rw [h9]; simp; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h2 : (2 : UInt64).toNat = 2 := rfl
      omega
    obtain ⟨q1, q2⟩ := scaledQuotAt_spec _ _ _ _ 1 sn sd 63 h2 h1 hna (by rw [hb1]; rfl)
      (by rw [m2, hk]; omega) (by rw [hb1]; omega) (by rw [m2, hk]; omega) (by rw [hb1]; omega)
      (by decide) (by simp [m3.1]; omega)
    exact ⟨q1, by rw [q2]; simp [m3.1, hs1]⟩

theorem rangeW_eq (x : Array UInt64) (Nl Nh sn sd jb : UInt64) (closed : Bool)
    (hx : 1208 ≤ x.size) (hsn : sn.toNat ≤ 2047) (hsd : sd.toNat ≤ 1100)
    (hj1 : 2 ^ 62 - 2330 ≤ jb.toNat) (hj2 : jb.toNat ≤ 2 ^ 62 + 330) :
    (rangeW x Nl Nh sn sd jb closed).1 = range Nl Nh sn sd jb closed ∧
      (rangeW x Nl Nh sn sd jb closed).2.size = x.size := by
  obtain ⟨l1, l2⟩ := quotAtW_eq x Nl sn sd jb hx hsn hsd hj1 hj2
  obtain ⟨h1, h2⟩ := quotAtW_eq (quotAtW x Nl sn sd jb).2 Nh sn sd jb (by omega) hsn hsd hj1 hj2
  unfold rangeW range
  dsimp only
  rw [l1, h1]
  exact ⟨rfl, by rw [h2, l2]⟩

theorem foundW_eq (x : Array UInt64) (Nl Nh sn sd jb : UInt64) (closed : Bool)
    (hx : 1208 ≤ x.size) (hsn : sn.toNat ≤ 2047) (hsd : sd.toNat ≤ 1100)
    (hj1 : 2 ^ 62 - 2330 ≤ jb.toNat) (hj2 : jb.toNat ≤ 2 ^ 62 + 330) :
    (foundW x Nl Nh sn sd jb closed).1 = found Nl Nh sn sd jb closed ∧
      (foundW x Nl Nh sn sd jb closed).2.size = x.size := by
  obtain ⟨r1, r2⟩ := rangeW_eq x Nl Nh sn sd jb closed hx hsn hsd hj1 hj2
  unfold foundW found
  dsimp only
  rw [r1]
  exact ⟨rfl, r2⟩

theorem go_stop {α : Type} (cond : α → Bool) (step : α → α) (k : Nat) (s : α)
    (h : cond s = false) : LeanExe.repeatWhile.go cond step k s = s := by
  cases k with
  | zero => rfl
  | succ k => rw [LeanExe.repeatWhile.go, h]; rfl

/-- The state of the search of `searchW` with fuel `k` left from the count `i`. -/
theorem search_go (Nl Nh sn sd j0 : UInt64) (closed : Bool)
    (hsn : sn.toNat ≤ 2047) (hsd : sd.toNat ≤ 1100) (hj1 : 2 ^ 62 - 322 ≤ j0.toNat)
    (hj2 : j0.toNat ≤ 2 ^ 62 + 321) :
    ∀ k (i : UInt64) (y : Array UInt64), i.toNat + k = 2000 → 1208 ≤ y.size →
      (LeanExe.repeatWhile.go (fun st : UInt64 × Bool × Array UInt64 => !st.2.1)
          (fun st =>
            let f := foundW st.2.2 Nl Nh sn sd (j0 - st.1) closed
            if f.1 then (st.1, true, f.2) else (st.1 + 1, false, f.2)) k (i, false, y)).1 =
        LeanExe.repeatWhile.go (fun i => i < 2000 && !found Nl Nh sn sd (j0 - i) closed)
          (fun i => i + 1) k i ∧
      (LeanExe.repeatWhile.go (fun st : UInt64 × Bool × Array UInt64 => !st.2.1)
          (fun st =>
            let f := foundW st.2.2 Nl Nh sn sd (j0 - st.1) closed
            if f.1 then (st.1, true, f.2) else (st.1 + 1, false, f.2)) k (i, false, y)).2.2.size =
        y.size := by
  intro k
  induction k with
  | zero => intro i y _ hy; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro i y hi hy
    have hj : (j0 - i).toNat = j0.toNat - i.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
    obtain ⟨f1, f2⟩ := foundW_eq y Nl Nh sn sd (j0 - i) closed hy hsn hsd (by rw [hj]; omega)
      (by rw [hj]; omega)
    have hlt : i < 2000 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    rw [LeanExe.repeatWhile.go, LeanExe.repeatWhile.go]
    dsimp only
    rw [f1]
    generalize (foundW y Nl Nh sn sd (j0 - i) closed).2 = y' at f2 ⊢
    cases hf : found Nl Nh sn sd (j0 - i) closed
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hlt, decide_true,
        Bool.and_self]
      have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_add _ _ (by simp; omega)
      obtain ⟨g1, g2⟩ := ih (i + 1) y' (by rw [hi1]; omega) (by omega)
      exact ⟨g1, by rw [g2, f2]⟩
    · simp only [Bool.not_false, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
      rw [go_stop _ _ k _ rfl]
      exact ⟨rfl, f2⟩

theorem searchW_eq (x : Array UInt64) (Nl Nh sn sd j0 : UInt64) (closed : Bool)
    (hx : 1208 ≤ x.size) (hsn : sn.toNat ≤ 2047) (hsd : sd.toNat ≤ 1100)
    (hj1 : 2 ^ 62 - 322 ≤ j0.toNat) (hj2 : j0.toNat ≤ 2 ^ 62 + 321) :
    (searchW x Nl Nh sn sd j0 closed).1 = LeanExe.repeatWhile 2000 0
        (fun i => i < 2000 && !found Nl Nh sn sd (j0 - i) closed) (fun i => i + 1) ∧
      (searchW x Nl Nh sn sd j0 closed).2.size = x.size := by
  unfold searchW LeanExe.repeatWhile
  exact search_go Nl Nh sn sd j0 closed hsn hsd hj1 hj2 _ 0 x (by simp) hx

theorem search_le (Nl Nh sn sd j0 : UInt64) (closed : Bool) :
    (LeanExe.repeatWhile 2000 0 (fun i => i < 2000 && !found Nl Nh sn sd (j0 - i) closed)
      (fun i => i + 1)).toNat ≤ 2000 :=
  repeatWhile_induction (fun i : UInt64 => i.toNat ≤ 2000) (by simp) (fun i _ hc => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := UInt64.lt_iff_toNat_lt.mp hc.1
    rw [show (2000 : UInt64).toNat = 2000 from rfl] at this
    rw [toNat_add _ _ (by simp; omega)]; simp; omega)

theorem wordBits_toNat_le (x : UInt64) : (wordBits x).toNat ≤ 64 := wordBits_le x

theorem startExp_range (Nh sn : UInt64) (hsn : sn.toNat ≤ 2045) :
    2 ^ 62 - 322 ≤ (startExp Nh sn 1076).toNat ∧ (startExp Nh sn 1076).toNat ≤ 2 ^ 62 + 321 := by
  have hw := wordBits_le Nh
  have hb : (wordBits Nh + sn).toNat = (wordBits Nh).toNat + sn.toNat := toNat_add _ _ (by omega)
  unfold startExp
  dsimp only
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [hb] at h'
    simp at h'
    have e1 : (wordBits Nh + sn - 1076).toNat = (wordBits Nh).toNat + sn.toNat - 1076 := by
      rw [UInt64.toNat_sub_of_le _ _ h, hb]; simp
    have e3 : ((wordBits Nh + sn - 1076) * 31).toNat =
        ((wordBits Nh).toNat + sn.toNat - 1076) * 31 := by
      rw [toNat_mul_lt _ _ (by rw [e1, show (31 : UInt64).toNat = 31 from rfl]; omega), e1]; rfl
    have e2 : ((wordBits Nh + sn - 1076) * 31 + 99).toNat =
        ((wordBits Nh).toNat + sn.toNat - 1076) * 31 + 99 := by
      rw [toNat_add _ _ (by rw [e3, show (99 : UInt64).toNat = 99 from rfl]; omega), e3]; rfl
    rw [toNat_add _ _ (by rw [UInt64.toNat_div, e2]; simp; omega), UInt64.toNat_div, e2]
    simp; omega
  · rename_i h
    rw [UInt64.not_le, UInt64.lt_iff_toNat_lt, hb] at h
    simp at h
    have e1 : (1076 - (wordBits Nh + sn)).toNat = 1076 - ((wordBits Nh).toNat + sn.toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hb]; simp; omega), hb]; simp
    have e2 : ((1076 - (wordBits Nh + sn)) * 3).toNat =
        (1076 - ((wordBits Nh).toNat + sn.toNat)) * 3 := by
      rw [toNat_mul_lt _ _ (by rw [e1, show (3 : UInt64).toNat = 3 from rfl]; omega), e1]; rfl
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, e2]; simp; omega), UInt64.toNat_div, e2]
    simp; omega

theorem shortestW_eq (x : Array UInt64) (Q E : UInt64) (low : Bool) (hx : 1208 ≤ x.size)
    (hE1 : 1 ≤ E.toNat) (hE2 : E.toNat ≤ 2046) :
    (shortestW x Q E 1074 low).1 = shortest Q E 1074 low ∧
      (shortestW x Q E 1074 low).2.size = x.size := by
  have hsn : (E - 1).toNat = E.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hE1)
  have hsn1 : (E - 1 + 1).toNat = E.toNat := by rw [toNat_add _ _ (by simp; omega), hsn]; simp; omega
  have h76 : (1074 + 2 : UInt64) = 1076 := rfl
  have hj0 := startExp_range (4 * Q + 2) (E - 1) (by omega)
  unfold shortestW shortest
  rw [h76]
  dsimp only
  generalize hNl : (if low = true then 4 * Q - 1 else 4 * Q - 2) = Nl
  generalize startExp (4 * Q + 2) (E - 1) 1076 = j0 at hj0 ⊢
  obtain ⟨s1, s2⟩ := searchW_eq x Nl (4 * Q + 2) (E - 1) 1076 j0 (Q &&& 1 == 0) hx (by omega)
    (by decide) hj0.1 hj0.2
  have hi := search_le Nl (4 * Q + 2) (E - 1) 1076 j0 (Q &&& 1 == 0)
  generalize searchW x Nl (4 * Q + 2) (E - 1) 1076 j0 (Q &&& 1 == 0) = st at s1 s2 ⊢
  generalize LeanExe.repeatWhile 2000 (0 : UInt64)
    (fun i => i < 2000 && !found Nl (4 * Q + 2) (E - 1) 1076 (j0 - i) (Q &&& 1 == 0))
    (fun i => i + 1) = i at s1 hi ⊢
  obtain ⟨i', y⟩ := st
  dsimp only at s1 s2 ⊢
  subst i
  have hJ : (j0 - i').toNat = j0.toNat - i'.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have hJ1 : (j0 - i' - 1).toNat = j0.toNat - i'.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hJ]; simp; omega), hJ]; simp
  obtain ⟨r1, r2⟩ := rangeW_eq y Nl (4 * Q + 2) (E - 1) 1076 (j0 - i') (Q &&& 1 == 0)
    (by omega) (by omega) (by decide) (by omega) (by omega)
  generalize rangeW y Nl (4 * Q + 2) (E - 1) 1076 (j0 - i') (Q &&& 1 == 0) = R at r1 r2 ⊢
  obtain ⟨v1, v2⟩ := quotAtW_eq R.2 (4 * Q) (E - 1 + 1) 1076 (j0 - i') (by omega) (by omega)
    (by decide) (by omega) (by omega)
  generalize quotAtW R.2 (4 * Q) (E - 1 + 1) 1076 (j0 - i') = V at v1 v2 ⊢
  obtain ⟨u1, u2⟩ := rangeW_eq V.2 Nl (4 * Q + 2) (E - 1) 1076 (j0 - i' - 1) (Q &&& 1 == 0)
    (by omega) (by omega) (by decide) (by omega) (by omega)
  generalize rangeW V.2 Nl (4 * Q + 2) (E - 1) 1076 (j0 - i' - 1) (Q &&& 1 == 0) = R' at u1 u2 ⊢
  obtain ⟨w1, w2⟩ := quotAtW_eq R'.2 (4 * Q) (E - 1 + 1) 1076 (j0 - i' - 1) (by omega) (by omega)
    (by decide) (by omega) (by omega)
  generalize quotAtW R'.2 (4 * Q) (E - 1 + 1) 1076 (j0 - i' - 1) = V' at w1 w2 ⊢
  obtain ⟨Ra, Rx⟩ := R
  obtain ⟨Va, Vx⟩ := V
  obtain ⟨Ua, Ux⟩ := R'
  obtain ⟨Wa, Wx⟩ := V'
  dsimp only at r1 r2 v1 v2 u1 u2 w1 w2 ⊢
  subst r1 v1 u1 w1
  split_ifs <;> exact ⟨rfl, by simp only [w2, u2, v2, r2, s2]⟩

/-! ## The text -/

/-- `y` is `x` with the elements of `a` written from position `o` on. -/
def Writes (x y : Array UInt64) (o : Nat) (a : Array UInt64) : Prop :=
  Holds y o a ∧ Frame x y o (o + a.size)

theorem holds_append {x a b : Array UInt64} {o : Nat} (ha : Holds x o a)
    (hb : Holds x (o + a.size) b) : Holds x o (a ++ b) := by
  refine ⟨by simp; have := hb.1; omega, fun i hi => ?_⟩
  simp only [Array.size_append] at hi
  by_cases h : i < a.size
  · rw [ha.2 i h, getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos a i h,
      Array.getElem_append_left h]
  · have := hb.2 (i - a.size) (by omega)
    rw [show o + a.size + (i - a.size) = o + i by omega] at this
    rw [this, getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos b (i - a.size) (by omega),
      Array.getElem_append_right (by omega)]

theorem writes_trans {x y z a b : Array UInt64} {o : Nat} (h1 : Writes x y o a)
    (h2 : Writes y z (o + a.size) b) : Writes x z o (a ++ b) :=
  ⟨holds_append (holds_frame h1.1 h2.2 (by omega)) h2.1,
    frame_trans (frame_mono h1.2 le_rfl (by simp only [Array.size_append]; omega))
      (frame_mono h2.2 (by omega) (by simp only [Array.size_append]; omega))⟩

theorem writes_at {x y a : Array UInt64} {o o' : Nat} (h : Writes x y o a) (e : o = o') :
    Writes x y o' a := e ▸ h

theorem writes_empty (x : Array UInt64) (o : Nat) (ho : o ≤ x.size) :
    Writes x x o noBytes :=
  ⟨⟨by simpa [noBytes, build_size] using ho, fun i hi => by simp [noBytes, build_size] at hi⟩,
    frame_refl _ _ _⟩

theorem writes_loop (x : Array UInt64) (pos n : UInt64) (f : UInt64 → UInt64)
    (hcap : pos.toNat + n.toNat ≤ x.size) (hw : pos.toNat + n.toNat < 2 ^ 64) :
    Writes x (LeanExe.loop n x fun i x => x.set! (pos + i).toNat (f i)) pos.toNat
      (LeanExe.build n f) := by
  obtain ⟨h1, h2⟩ := loop_set_spec x pos n f hcap hw
  exact ⟨h1, by rw [build_size]; exact h2⟩

theorem byte1_size (b : UInt64) : (byte1 b).size = 1 := by simp [byte1, build_size]

theorem writes_byte (x : Array UInt64) (pos : Nat) (b : UInt64) (h : pos < x.size) :
    Writes x (x.set! pos b) pos (byte1 b) :=
  ⟨holds_one x pos b h, by rw [byte1_size]; exact frame_set x pos b le_rfl (by omega)⟩

theorem digitsFrom_size (t nd s cnt : UInt64) : (digitsFrom t nd s cnt).size = cnt.toNat := by
  simp [digitsFrom, build_size]

theorem zeros_size (n : UInt64) : (zeros n).size = n.toNat := by simp [zeros, build_size]

theorem noBytes_size : noBytes.size = 0 := by simp [noBytes, build_size]

theorem fixed_size (w len : UInt64) : (fixed w len).size = len.toNat := by
  simp [fixed, build_size]

theorem writes_digits (x : Array UInt64) (pos t nd s cnt : UInt64)
    (hcap : pos.toNat + cnt.toNat ≤ x.size) (hw : pos.toNat + cnt.toNat < 2 ^ 64) :
    Writes x (putDigits x pos t nd s cnt) pos.toNat (digitsFrom t nd s cnt) :=
  writes_loop x pos cnt (fun i => digitAt t nd (s + i)) hcap hw

theorem writes_zeros (x : Array UInt64) (pos n : UInt64)
    (hcap : pos.toNat + n.toNat ≤ x.size) (hw : pos.toNat + n.toNat < 2 ^ 64) :
    Writes x (putZeros x pos n) pos.toNat (zeros n) :=
  writes_loop x pos n (fun _ => 0x30) hcap hw

theorem writes_fixed (x : Array UInt64) (pos w len : UInt64)
    (hcap : pos.toNat + len.toNat ≤ x.size) (hw : pos.toNat + len.toNat < 2 ^ 64) :
    Writes x (putFixed x pos w len) pos.toNat (fixed w len) :=
  writes_loop x pos len (fun i => (w >>> (8 * i)) &&& 0xFF) hcap hw

theorem numDigits_range (t : UInt64) : 1 ≤ (numDigits t).toNat ∧ (numDigits t).toNat ≤ 19 := by
  unfold numDigits
  exact repeatWhile_induction (fun k : UInt64 => 1 ≤ k.toNat ∧ k.toNat ≤ 19)
    (by decide) (fun k ⟨h1, h2⟩ hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := UInt64.lt_iff_toNat_lt.mp hc.1
      rw [show (19 : UInt64).toNat = 19 from rfl] at this
      rw [toNat_add _ _ (by simp; omega)]; simp; omega)

theorem toNat_lit_add (c n : UInt64) (h : c.toNat + n.toNat < 2 ^ 64) :
    (c + n).toNat = c.toNat + n.toNat := toNat_add c n h

theorem finish_text {x X y pre body : Array UInt64} {e : UInt64} (hW : Writes x X 1160 pre)
    (hB : Writes X y (1160 + pre.size) body) (he : e.toNat = 1160 + pre.size + body.size) :
    (e - RX).toNat = (pre ++ body).size ∧ Holds y 1160 (pre ++ body) ∧ y.size = x.size := by
  have w := writes_trans hW hB
  refine ⟨?_, w.1, w.2.1⟩
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, he, RX_toNat]; omega), he,
    RX_toNat, Array.size_append]
  omega

theorem ecmaLayoutAt_eq (x : Array UInt64) (neg : Bool) (t kb : UInt64) (hx : 1208 ≤ x.size) :
    (ecmaLayoutAt x neg t kb).1.toNat = (ecmaLayoutW neg t kb).size ∧
      Holds (ecmaLayoutAt x neg t kb).2 1160 (ecmaLayoutW neg t kb) ∧
      (ecmaLayoutAt x neg t kb).2.size = x.size := by
  have hnd := numDigits_range t
  unfold ecmaLayoutAt ecmaLayoutW
  dsimp only
  generalize numDigits t = nd at hnd ⊢
  generalize kb + nd = nb
  generalize (if decide (nb ≥ 0x4000000000000001) = true then nb - 0x4000000000000001
    else 0x4000000000000001 - nb) = xa
  have hnx := numDigits_range xa
  generalize numDigits xa = nx at hnx ⊢
  generalize (if decide (nb ≥ 0x4000000000000001) = true then (0x2B : UInt64) else 0x2D) = sg
  have hpre : Writes x (if neg then x.set! RX.toNat 0x2D else x) 1160
        (if neg then byte1 0x2D else noBytes) ∧
      (if neg then RX + 1 else RX).toNat = 1160 + (if neg then byte1 0x2D else noBytes).size ∧
      (if neg then byte1 0x2D else noBytes).size ≤ 1 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨writes_empty x 1160 (by omega), by simp [noBytes, build_size]; rfl,
        by simp [noBytes, build_size]⟩
    · simp only [↓reduceIte]
      exact ⟨writes_byte x 1160 0x2D (by omega), by rw [byte1_size]; rfl, by rw [byte1_size]⟩
  generalize (if neg then x.set! RX.toNat 0x2D else x) = X at hpre ⊢
  generalize (if neg then RX + 1 else RX) = p at hpre ⊢
  generalize (if neg then byte1 0x2D else noBytes) = pre at hpre ⊢
  obtain ⟨hW, hp, hps⟩ := hpre
  have hX : X.size = x.size := hW.2.1
  have h62 : (0x4000000000000000 + nd).toNat = 2 ^ 62 + nd.toNat :=
    toNat_add _ _ (by simp; omega)
  have c21 : (4611686018427387925 : UInt64).toNat = 2 ^ 62 + 21 := rfl
  have c62 : (4611686018427387904 : UInt64).toNat = 2 ^ 62 := rfl
  have hpnd : (p + nd).toNat = p.toNat + nd.toNat := toNat_add _ _ (by omega)
  have hp1 : (p + 1).toNat = p.toNat + 1 := toNat_add _ _ (by simp; omega)
  have hp2 : (p + 2).toNat = p.toNat + 2 := toNat_add _ _ (by simp; omega)
  split_ifs with hA hB hC h1
  · -- `t` with zeros after it
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, h62, c21]
      at hA
    have hz : (nb - 0x4000000000000000 - nd).toNat = nb.toNat - 2 ^ 62 - nd.toNat := by
      have e1 : (nb - 0x4000000000000000).toNat = nb.toNat - 2 ^ 62 :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; omega), e1]
    have w1 := writes_digits X p t nd 0 nd (by omega) (by omega)
    have w2 := writes_zeros (putDigits X p t nd 0 nd) (p + nd) (nb - 0x4000000000000000 - nd)
      (by rw [w1.2.1, hX, hpnd, hz]; omega) (by rw [hpnd, hz]; omega)
    have w := writes_trans (writes_at w1 hp)
      (writes_at w2 (by rw [hpnd]; simp only [digitsFrom_size]; omega))
    exact finish_text hW w (by
      rw [toNat_add _ _ (by rw [hpnd, hz]; omega), hpnd, hz, hp]
      simp only [Array.size_append, digitsFrom_size, zeros_size, hz]; omega)
  · -- a point inside the digits
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, h62, c21, c62] at hA hB
    have ha : (nb - 0x4000000000000000).toNat = nb.toNat - 2 ^ 62 :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
    have hpa : (p + (nb - 0x4000000000000000)).toNat = p.toNat + (nb.toNat - 2 ^ 62) := by
      rw [toNat_add _ _ (by rw [ha]; omega), ha]
    have hpa1 : (p + (nb - 0x4000000000000000) + 1).toNat = p.toNat + (nb.toNat - 2 ^ 62) + 1 := by
      rw [toNat_add _ _ (by rw [hpa]; simp; omega), hpa]; rfl
    have hrest : (nd - (nb - 0x4000000000000000)).toNat = nd.toNat - (nb.toNat - 2 ^ 62) :=
      by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha]; omega), ha]
    have w1 := writes_digits X p t nd 0 (nb - 0x4000000000000000) (by rw [ha]; omega)
      (by rw [ha]; omega)
    have w2 := writes_byte (putDigits X p t nd 0 (nb - 0x4000000000000000))
      (p + (nb - 0x4000000000000000)).toNat 0x2E (by rw [w1.2.1, hX, hpa]; omega)
    have w3 := writes_digits _ (p + (nb - 0x4000000000000000) + 1) t nd (nb - 0x4000000000000000)
      (nd - (nb - 0x4000000000000000)) (by rw [w2.2.1, w1.2.1, hX, hpa1, hrest]; omega)
      (by rw [hpa1, hrest]; omega)
    have e2 : (p + (nb - 0x4000000000000000)).toNat =
        1160 + pre.size + (digitsFrom t nd 0 (nb - 0x4000000000000000)).size := by
      rw [hpa, digitsFrom_size, ha]; omega
    have e3 : (p + (nb - 0x4000000000000000) + 1).toNat = 1160 + pre.size +
        (digitsFrom t nd 0 (nb - 0x4000000000000000) ++ byte1 0x2E).size := by
      rw [hpa1, Array.size_append, digitsFrom_size, byte1_size, ha]; omega
    have w := writes_trans (writes_trans (writes_at w1 hp) (writes_at w2 e2)) (writes_at w3 e3)
    exact finish_text hW w (by
      rw [toNat_add _ _ (by rw [hpnd]; simp; omega), hpnd, hp]
      simp only [Array.size_append, digitsFrom_size, byte1_size, ha, hrest]; simp; omega)
  · -- `0.`, zeros, and the digits
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, h62, c21, c62] at hA hB hC
    have h6 : (nb + 6).toNat = nb.toNat + 6 := toNat_add _ _ (by simp; omega)
    rw [h6] at hC
    have hz : (0x4000000000000000 - nb).toNat = 2 ^ 62 - nb.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
    have hp2z : (p + 2 + (0x4000000000000000 - nb)).toNat = p.toNat + 2 + (2 ^ 62 - nb.toNat) := by
      rw [toNat_add _ _ (by rw [hp2, hz]; omega), hp2, hz]
    have w1 := writes_byte X p.toNat 0x30 (by omega)
    have w2 := writes_byte (X.set! p.toNat 0x30) (p + 1).toNat 0x2E (by rw [w1.2.1, hp1]; omega)
    have w3 := writes_zeros ((X.set! p.toNat 0x30).set! (p + 1).toNat 0x2E) (p + 2)
      (0x4000000000000000 - nb) (by rw [w2.2.1, w1.2.1, hp2, hz]; omega) (by rw [hp2, hz]; omega)
    have w4 := writes_digits _ (p + 2 + (0x4000000000000000 - nb)) t nd 0 nd
      (by rw [w3.2.1, w2.2.1, w1.2.1, hp2z]; omega) (by rw [hp2z]; omega)
    have e2 : (p + 1).toNat = 1160 + pre.size + (byte1 (0x30 : UInt64)).size := by
      rw [hp1, byte1_size]; omega
    have e3 : (p + 2).toNat = 1160 + pre.size + (byte1 (0x30 : UInt64) ++ byte1 0x2E).size := by
      rw [hp2, Array.size_append, byte1_size, byte1_size]; omega
    have e4 : (p + 2 + (0x4000000000000000 - nb)).toNat = 1160 + pre.size +
        (byte1 (0x30 : UInt64) ++ byte1 0x2E ++ zeros (0x4000000000000000 - nb)).size := by
      rw [hp2z, Array.size_append, Array.size_append, byte1_size, byte1_size, zeros_size, hz]
      omega
    have w := writes_trans (writes_trans (writes_trans (writes_at w1 hp) (writes_at w2 e2))
      (writes_at w3 e3)) (writes_at w4 e4)
    exact finish_text hW w (by
      rw [toNat_add _ _ (by rw [hp2z]; omega), hp2z, hp]
      simp only [Array.size_append, byte1_size, zeros_size, digitsFrom_size, hz]; omega)
  · -- one digit and an exponent
    have hq1 : (p + 1 + 2).toNat = p.toNat + 3 := by
      rw [toNat_add _ _ (by rw [hp1]; simp; omega), hp1]; rfl
    have hq2 : (p + 1 + 1).toNat = p.toNat + 2 := by
      rw [toNat_add _ _ (by rw [hp1]; simp; omega), hp1]; rfl
    have hnd1 : nd = 1 := by simpa using h1
    subst hnd1
    have w1 := writes_digits X p t 1 0 1 (by simp; omega) (by simp; omega)
    have w2 := writes_empty (putDigits X p t 1 0 1) (p + 1).toNat (by rw [w1.2.1, hp1]; omega)
    have w3 := writes_byte (putDigits X p t 1 0 1) (p + 1).toNat 0x65 (by rw [w1.2.1, hp1]; omega)
    have w4 := writes_byte ((putDigits X p t 1 0 1).set! (p + 1).toNat 0x65) (p + 1 + 1).toNat sg
      (by rw [w3.2.1, w1.2.1, hq2]; omega)
    have w5 := writes_digits _ (p + 1 + 2) xa nx 0 nx
      (by rw [w4.2.1, w3.2.1, w1.2.1, hq1]; omega) (by rw [hq1]; omega)
    have e2 : (p + 1).toNat = 1160 + pre.size + (digitsFrom t 1 0 1).size := by
      rw [hp1, digitsFrom_size]; simp; omega
    have e3 : (p + 1).toNat = 1160 + pre.size + (digitsFrom t 1 0 1 ++ noBytes).size := by
      rw [hp1, Array.size_append, digitsFrom_size]; simp [noBytes, build_size]; omega
    have e4 : (p + 1 + 1).toNat = 1160 + pre.size +
        (digitsFrom t 1 0 1 ++ noBytes ++ byte1 0x65).size := by
      rw [hq2, Array.size_append, Array.size_append, digitsFrom_size, byte1_size]
      simp [noBytes, build_size]; omega
    have e5 : (p + 1 + 2).toNat = 1160 + pre.size +
        (digitsFrom t 1 0 1 ++ noBytes ++ byte1 0x65 ++ byte1 sg).size := by
      rw [hq1, Array.size_append, Array.size_append, Array.size_append, digitsFrom_size,
        byte1_size, byte1_size]
      simp [noBytes, build_size]; omega
    have w := writes_trans (writes_trans (writes_trans (writes_trans (writes_at w1 hp)
      (writes_at w2 e2)) (writes_at w3 e3)) (writes_at w4 e4)) (writes_at w5 e5)
    exact finish_text hW w (by
      rw [toNat_add _ _ (by rw [hq1]; omega), hq1, hp]
      simp only [Array.size_append, byte1_size, digitsFrom_size]
      simp [noBytes, build_size]; omega)
  · -- digits with a point and an exponent
    have hn1 : nd ≠ 1 := by simpa using h1
    have hn1' : 2 ≤ nd.toNat := by
      have : nd.toNat ≠ 1 := fun h => hn1 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      omega
    have hm : (nd - 1).toNat = nd.toNat - 1 :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
    have hq : (p + 1 + nd).toNat = p.toNat + 1 + nd.toNat := by
      rw [toNat_add _ _ (by rw [hp1]; omega), hp1]
    have hq2 : (p + 1 + nd + 2).toNat = p.toNat + 3 + nd.toNat := by
      rw [toNat_add _ _ (by rw [hq]; simp; omega), hq]; simp; omega
    have hq1 : (p + 1 + nd + 1).toNat = p.toNat + 2 + nd.toNat := by
      rw [toNat_add _ _ (by rw [hq]; simp; omega), hq]; simp; omega
    have w1 := writes_digits X p t nd 0 1 (by simp; omega) (by simp; omega)
    have w2 := writes_byte (putDigits X p t nd 0 1) (p + 1).toNat 0x2E (by rw [w1.2.1, hp1]; omega)
    have w3 := writes_digits ((putDigits X p t nd 0 1).set! (p + 1).toNat 0x2E) (p + 2) t nd 1
      (nd - 1) (by rw [w2.2.1, w1.2.1, hp2, hm]; omega) (by rw [hp2, hm]; omega)
    have w4 := writes_byte (putDigits ((putDigits X p t nd 0 1).set! (p + 1).toNat 0x2E) (p + 2) t
      nd 1 (nd - 1)) (p + 1 + nd).toNat 0x65 (by rw [w3.2.1, w2.2.1, w1.2.1, hq]; omega)
    have w5 := writes_byte (putDigits ((putDigits X p t nd 0 1).set! (p + 1).toNat 0x2E) (p + 2) t
      nd 1 (nd - 1) |>.set! (p + 1 + nd).toNat 0x65) (p + 1 + nd + 1).toNat sg
      (by rw [w4.2.1, w3.2.1, w2.2.1, w1.2.1, hq1]; omega)
    have w6 := writes_digits _ (p + 1 + nd + 2) xa nx 0 nx
      (by rw [w5.2.1, w4.2.1, w3.2.1, w2.2.1, w1.2.1, hq2]; omega) (by rw [hq2]; omega)
    have e2 : (p + 1).toNat = 1160 + pre.size + (digitsFrom t nd 0 1).size := by
      rw [hp1, digitsFrom_size]; simp; omega
    have e3 : (p + 2).toNat = 1160 + pre.size + (digitsFrom t nd 0 1 ++ byte1 0x2E).size := by
      rw [hp2, Array.size_append, digitsFrom_size, byte1_size]; simp; omega
    have e4 : (p + 1 + nd).toNat = 1160 + pre.size +
        (digitsFrom t nd 0 1 ++ (byte1 0x2E ++ digitsFrom t nd 1 (nd - 1))).size := by
      rw [hq, Array.size_append, Array.size_append, digitsFrom_size, digitsFrom_size, byte1_size,
        hm]
      simp; omega
    have e5 : (p + 1 + nd + 1).toNat = 1160 + pre.size +
        (digitsFrom t nd 0 1 ++ (byte1 0x2E ++ digitsFrom t nd 1 (nd - 1)) ++ byte1 0x65).size := by
      rw [hq1, Array.size_append, Array.size_append, Array.size_append, digitsFrom_size,
        digitsFrom_size, byte1_size, byte1_size, hm]
      simp; omega
    have e6 : (p + 1 + nd + 2).toNat = 1160 + pre.size +
        (digitsFrom t nd 0 1 ++ (byte1 0x2E ++ digitsFrom t nd 1 (nd - 1)) ++ byte1 0x65 ++
          byte1 sg).size := by
      rw [hq2, Array.size_append, Array.size_append, Array.size_append, Array.size_append,
        digitsFrom_size, digitsFrom_size, byte1_size, byte1_size, byte1_size, hm]
      simp; omega
    have wmid := writes_trans (writes_at w2 e2)
      (writes_at w3 (by rw [e3, Array.size_append]; omega))
    have w := writes_trans (writes_trans (writes_trans (writes_trans (writes_at w1 hp) wmid)
      (writes_at w4 e4)) (writes_at w5 e5)) (writes_at w6 e6)
    exact finish_text hW w (by
      rw [toNat_add _ _ (by rw [hq2]; omega), hq2, hp]
      simp only [Array.size_append, byte1_size, digitsFrom_size, hm]; simp; omega)

theorem minus_infinity :
    byte1 0x2D ++ fixed 0x7974696E69666E49 8 = LeanExe.build 9 fun (i : UInt64) =>
      if i == 0 then (0x2D : UInt64) else ((0x7974696E69666E49 : UInt64) >>> (8 * (i - 1))) &&& 0xFF := by
  decide

theorem specialAt_eq (x : Array UInt64) (neg inf nan : Bool) (hx : 1208 ≤ x.size) :
    (specialAt x neg inf nan).1.toNat = (special neg inf nan true).size ∧
      Holds (specialAt x neg inf nan).2 1160 (special neg inf nan true) ∧
      (specialAt x neg inf nan).2.size = x.size := by
  have hRX : RX.toNat = 1160 := rfl
  have hRX1 : (RX + 1).toNat = 1161 := rfl
  unfold specialAt special
  split
  · have w := writes_fixed x RX 0x4E614E 3 (by rw [hRX]; simp; omega) (by rw [hRX]; simp)
    rw [hRX] at w
    exact ⟨by rw [fixed_size], w.1, w.2.1⟩
  split
  · split
    · have w1 := writes_byte x 1160 0x2D (by omega)
      have w2 := writes_fixed (x.set! 1160 0x2D) (RX + 1) 0x7974696E69666E49 8
        (by rw [hRX1, w1.2.1]; simp; omega) (by rw [hRX1]; simp)
      rw [hRX1] at w2
      have w := writes_trans w1 (writes_at w2 (by rw [byte1_size]))
      rw [minus_infinity] at w
      exact ⟨by rw [build_size], w.1, w.2.1⟩
    · have w := writes_fixed x RX 0x7974696E69666E49 8 (by rw [hRX]; simp; omega)
        (by rw [hRX]; simp)
      rw [hRX] at w
      exact ⟨by rw [fixed_size], w.1, w.2.1⟩
  · simp only [↓reduceIte]
    split
    · have w := writes_fixed x RX 0x302D 2 (by rw [hRX]; simp; omega) (by rw [hRX]; simp)
      rw [hRX] at w
      exact ⟨by rw [fixed_size], w.1, w.2.1⟩
    · have w := writes_fixed x RX 0x30 1 (by rw [hRX]; simp; omega) (by rw [hRX]; simp)
      rw [hRX] at w
      exact ⟨by rw [fixed_size], w.1, w.2.1⟩

theorem extract_of_holds {y a : Array UInt64} {o : Nat} (h : Holds y o a) :
    y.extract o (o + a.size) = a := by
  apply Array.ext
  · simp only [Array.size_extract]; have := h.1; omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    have := h.2 i h2
    rw [getElem!_pos y (o + i) (by have := h.1; omega), getElem!_pos a i h2] at this
    exact this

/-- `print64EcmaWith_eq` with the text as a region of the scratch. -/
theorem print64EcmaWith_holds (x : Array UInt64) (w : UInt64) (hx : SIZE.toNat ≤ x.size) :
    (print64EcmaWith x w).1.toNat = (print64Ecma w).size ∧
      Holds (print64EcmaWith x w).2 1160 (print64Ecma w) ∧
      (print64EcmaWith x w).2.size = x.size := by
  rw [SIZE_toNat] at hx
  unfold print64EcmaWith print64Ecma print64With
  dsimp only
  split
  · exact specialAt_eq x _ true _ hx
  split
  · exact specialAt_eq x _ false false hx
  rename_i h1 h2
  have hef : ((w >>> 52) &&& 0x7FF).toNat ≤ 2047 := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  have hef' : ((w >>> 52) &&& 0x7FF).toNat ≠ 2047 := fun h =>
    h1 (by simp only [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
  have hE : 1 ≤ (if ((w >>> 52) &&& 0x7FF) == 0 then (1 : UInt64) else (w >>> 52) &&& 0x7FF).toNat ∧
      (if ((w >>> 52) &&& 0x7FF) == 0 then (1 : UInt64) else (w >>> 52) &&& 0x7FF).toNat ≤ 2046 := by
    split
    · simp
    · rename_i h0
      have : ((w >>> 52) &&& 0x7FF).toNat ≠ 0 := fun h =>
        h0 (by simp only [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [h]; rfl))
      omega
  obtain ⟨s1, s2⟩ := shortestW_eq x _ _ _ hx hE.1 hE.2
  generalize shortestW x _ _ 1074 _ = S at s1 s2 ⊢
  obtain ⟨⟨t, k⟩, y⟩ := S
  dsimp only at s1 s2 ⊢
  rw [← s1]
  simp only [↓reduceIte]
  obtain ⟨l1, l2, l3⟩ := ecmaLayoutAt_eq y _ t k (by omega)
  exact ⟨l1, l2, by rw [l3, s2]⟩

/-- The length that `print64EcmaWith` returns is that of the text of `print64Ecma w`, the
scratch it returns holds the text from `RX` on, and the scratch keeps its size, whatever it
held. -/
theorem print64EcmaWith_eq (x : Array UInt64) (w : UInt64) (hx : SIZE.toNat ≤ x.size) :
    (print64EcmaWith x w).1.toNat = (print64Ecma w).size ∧
      (print64EcmaWith x w).2.extract RX.toNat (RX.toNat + (print64EcmaWith x w).1.toNat) =
        print64Ecma w ∧
      (print64EcmaWith x w).2.size = x.size := by
  obtain ⟨h1, h2, h3⟩ := print64EcmaWith_holds x w hx
  rw [RX_toNat, h1]
  exact ⟨rfl, extract_of_holds h2, h3⟩

/-- A layout of ECMA-262 has at most 42 bytes. -/
theorem ecmaLayoutW_size_le (neg : Bool) (t kb : UInt64) : (ecmaLayoutW neg t kb).size ≤ 42 := by
  have hnd := numDigits_range t
  unfold ecmaLayoutW
  dsimp only
  generalize numDigits t = nd at hnd ⊢
  generalize kb + nd = nb
  generalize (if decide (nb ≥ 0x4000000000000001) = true then nb - 0x4000000000000001
    else 0x4000000000000001 - nb) = xa
  have hnx := numDigits_range xa
  generalize numDigits xa = nx at hnx ⊢
  generalize (if decide (nb ≥ 0x4000000000000001) = true then (0x2B : UInt64) else 0x2D) = sg
  have hpre : (if neg then byte1 0x2D else noBytes).size ≤ 1 := by
    cases neg <;> simp [byte1_size, noBytes, build_size]
  generalize (if neg then byte1 0x2D else noBytes) = pre at hpre ⊢
  have h62 : (0x4000000000000000 + nd).toNat = 2 ^ 62 + nd.toNat :=
    toNat_add _ _ (by simp; omega)
  have c21 : (4611686018427387925 : UInt64).toNat = 2 ^ 62 + 21 := rfl
  have c62 : (4611686018427387904 : UInt64).toNat = 2 ^ 62 := rfl
  split_ifs with hA hB hC h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, h62, c21]
      at hA
    have e1 : (nb - 0x4000000000000000).toNat = nb.toNat - 2 ^ 62 :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
    have hz : (nb - 0x4000000000000000 - nd).toNat = nb.toNat - 2 ^ 62 - nd.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; omega), e1]
    simp only [Array.size_append, digitsFrom_size, zeros_size, hz]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, h62, c21, c62] at hA hB
    have ha : (nb - 0x4000000000000000).toNat = nb.toNat - 2 ^ 62 :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
    have hrest : (nd - (nb - 0x4000000000000000)).toNat = nd.toNat - (nb.toNat - 2 ^ 62) :=
      by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha]; omega), ha]
    simp only [Array.size_append, digitsFrom_size, byte1_size, ha, hrest]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, h62, c21, c62] at hA hB hC
    have h6 : (nb + 6).toNat = nb.toNat + 6 := toNat_add _ _ (by simp; omega)
    rw [h6] at hC
    have hz : (0x4000000000000000 - nb).toNat = 2 ^ 62 - nb.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c62]; omega)
    simp only [Array.size_append, digitsFrom_size, byte1_size, zeros_size, hz]; omega
  · simp only [Array.size_append, digitsFrom_size, byte1_size, noBytes_size]; simp; omega
  · have hm : (nd - 1).toNat ≤ 18 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    simp only [Array.size_append, digitsFrom_size, byte1_size]; simp; omega

/-- The text of `print64Ecma` has at most 42 bytes. -/
theorem print64Ecma_size_le (w : UInt64) : (print64Ecma w).size ≤ 42 := by
  unfold print64Ecma print64With
  dsimp only
  split
  · unfold special; split_ifs <;> simp [fixed_size, build_size]
  split
  · unfold special; split_ifs <;> simp [fixed_size]
  · simp only [↓reduceIte]; exact ecmaLayoutW_size_le _ _ _

#print axioms print64EcmaWith_eq
#print axioms print64Ecma_size_le

end Library.Numerics.Decimal.Scratch.ScratchPrint
