module

public import Library.Numerics.Decimal.Scratch.ScratchArith

@[expose] public section

/-! `parse64With` against `ParseFloat.parse64`: for every flag, every string, and every scratch of
at least `SIZE` words, the first component of `parse64With general x s` is `parse64 general s`,
and the second is a scratch of the same size.  The significand of at most 768 digits takes at most
86 limbs at `RA`, and the tests of `decRound` before its division bound the power of ten: from
`10 ^ 0` to `10 ^ 309` in the dividend or to `10 ^ 1092` in the divisor. -/

namespace Library.Numerics.Decimal.Scratch.ScratchParse
open Library.Numerics.Arithmetic.Uscale LeanExe.Dialect Scratch ScratchArith
open Library.Numerics.Decimal.ParseFloat

theorem digitsValAt_spec (s : Array UInt64) (i0 ni z kept : UInt64) (x : Array UInt64)
    (hk : kept.toNat ≤ 768) (hx : 1208 ≤ x.size) :
    Holds (digitsValAt s i0 ni z kept x) 0 (digitsVal s i0 ni z kept) ∧
      (digitsVal s i0 ni z kept).size = ((kept + 8) / 9).toNat ∧
      (digitsValAt s i0 ni z kept x).size = x.size := by
  have hc : ((kept + 8) / 9).toNat = (kept.toNat + 8) / 9 := by
    rw [UInt64.toNat_div, toNat_add _ _ (by simp; omega)]; simp
  unfold digitsValAt digitsVal
  have h := loop_rel (n := (kept + 8) / 9) (a := LeanExe.build 0 fun _ => (0 : UInt64)) (b := x)
    (f := fun c acc => mulSmall acc (pow10Word (min 9 (kept - 9 * c)))
      (chunkVal s i0 ni (z + 9 * c) (min 9 (kept - 9 * c))))
    (g := fun c x => mulSmallTo x RA c RA (pow10Word (min 9 (kept - 9 * c)))
      (chunkVal s i0 ni (z + 9 * c) (min 9 (kept - 9 * c))))
    (fun k (acc y : Array UInt64) => Holds y 0 acc ∧ acc.size = k ∧ y.size = x.size)
    ⟨⟨by simp [build_size], fun i h => by simp [build_size] at h⟩, by simp [build_size], rfl⟩
    (fun k acc y hk' ⟨h1, h2, h3⟩ => by
      rw [hc] at hk'
      obtain ⟨g1, g2, g3⟩ := mulSmallTo_spec y acc RA (UInt64.ofNat k) RA _ _
        (by rw [RA_toNat]; exact h1) (by rw [toNat_ofNat k (by omega), h2]) (Or.inl le_rfl)
        (by rw [RA_toNat, h3]; omega) (by rw [RA_toNat]; omega) (by rw [RA_toNat]; omega)
      rw [RA_toNat] at g1
      exact ⟨g1, by omega, by rw [g3.1, h3]⟩)
  exact h

theorem digitsVal_size (s : Array UInt64) (i0 ni z kept : UInt64) (hk : kept.toNat ≤ 768) :
    (digitsVal s i0 ni z kept).size = ((kept + 8) / 9).toNat :=
  (digitsValAt_spec s i0 ni z kept (Array.replicate 1208 0) hk (by simp)).2.1

/-- The first three tests of `decRound` bound the biased exponent once they fail. -/
theorem guards (qb kept emax emin : UInt64) (hk : kept.toNat ≤ 768) (hemax : emax.toNat ≤ 309)
    (hemin : emin.toNat ≤ 325) (h1 : ¬ (qb + kept ≥ 0x4000000000000001 + emax))
    (h2 : ¬ (qb + kept + emin ≤ 0x4000000000000000)) :
    2 ^ 62 < qb.toNat + kept.toNat + emin.toNat ∧ qb.toNat + kept.toNat < 2 ^ 62 + 1 + emax.toNat := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add,
    show (4611686018427387905 : UInt64).toNat = 2 ^ 62 + 1 from rfl] at h1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add,
    show (4611686018427387904 : UInt64).toNat = 2 ^ 62 from rfl] at h2
  have := qb.toNat_lt
  omega

theorem sn_le (bn bd p : UInt64) (h : bd.toNat + p.toNat + 2 < 2 ^ 63) :
    (if bn ≤ bd + p + 2 then bd + p + 2 - bn else 0).toNat ≤ bd.toNat + p.toNat + 2 := by
  have hs : (bd + p + 2).toNat = bd.toNat + p.toNat + 2 := by
    rw [toNat_add _ _ (by rw [toNat_add _ _ (by omega)]; simp; omega), toNat_add _ _ (by omega)]
    simp
  split
  · rename_i hle
    rw [UInt64.toNat_sub_of_le _ _ hle, hs]; omega
  · simp

theorem sd_le (bn bd p : UInt64) (h : bd.toNat + p.toNat + 2 < 2 ^ 63) :
    (if bn ≤ bd + p + 2 then 0 else bn - bd - p - 2).toNat ≤ bn.toNat := by
  have hs : (bd + p + 2).toNat = bd.toNat + p.toNat + 2 := by
    rw [toNat_add _ _ (by rw [toNat_add _ _ (by omega)]; simp; omega), toNat_add _ _ (by omega)]
    simp
  split
  · simp
  · rename_i hle
    rw [UInt64.not_le, UInt64.lt_iff_toNat_lt, hs] at hle
    have a1 : bd ≤ bn := by rw [UInt64.le_iff_toNat_le]; omega
    have a2 : p ≤ bn - bd := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ a1]; omega
    have a3 : 2 ≤ bn - bd - p := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ a2, UInt64.toNat_sub_of_le _ _ a1]
      simp; omega
    rw [UInt64.toNat_sub_of_le _ _ a3, UInt64.toNat_sub_of_le _ _ a2,
      UInt64.toNat_sub_of_le _ _ a1]
    simp; omega

theorem decRoundAt_spec (p F nu emax emin : UInt64) (x D : Array UInt64) (kept qb : UInt64)
    (sticky : Bool) (hD : Holds x 0 D) (hDs : D.size = ((kept + 8) / 9).toNat)
    (hk : kept.toNat ≤ 768) (hp : p.toNat ≤ 53) (hemax : emax.toNat ≤ 309)
    (hemin : emin.toNat ≤ 325) (hx : 1208 ≤ x.size) :
    (decRoundAt p F nu emax emin x kept qb sticky).1 =
        decRound p F nu emax emin D kept qb sticky ∧
      (decRoundAt p F nu emax emin x kept qb sticky).2.size = x.size := by
  have hc : ((kept + 8) / 9).toNat = (kept.toNat + 8) / 9 := by
    rw [UInt64.toNat_div, toNat_add _ _ (by simp; omega)]; simp
  have hp3 : (p + 3).toNat ≤ 64 := by rw [toNat_add _ _ (by simp; omega)]; simp; omega
  unfold decRoundAt decRound
  by_cases g0 : (kept == 0) = true
  · simp only [g0, ↓reduceIte]; exact ⟨trivial, trivial⟩
  simp only [g0, Bool.false_eq_true, ↓reduceIte]
  by_cases g1 : qb + kept ≥ 0x4000000000000001 + emax
  · simp only [g1, ↓reduceIte]; exact ⟨trivial, trivial⟩
  simp only [g1, ↓reduceIte]
  by_cases g2 : qb + kept + emin ≤ 0x4000000000000000
  · simp only [g2, ↓reduceIte]; exact ⟨trivial, trivial⟩
  simp only [g2, ↓reduceIte]
  have hq := guards qb kept emax emin hk hemax hemin g1 g2
  have e1 : Holds (if sticky then mulSmallTo x RA ((kept + 8) / 9) RA 2 1 else x) 0
        (if sticky then mulSmall D 2 1 else D) ∧
      (if sticky then mulSmall D 2 1 else D).size =
        (if sticky then (kept + 8) / 9 + 1 else (kept + 8) / 9).toNat ∧
      (if sticky then (kept + 8) / 9 + 1 else (kept + 8) / 9).toNat ≤ 87 ∧
      (if sticky then mulSmallTo x RA ((kept + 8) / 9) RA 2 1 else x).size = x.size := by
    cases sticky
    · exact ⟨hD, hDs, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, rfl⟩
    · obtain ⟨g1, g2, g3⟩ := mulSmallTo_spec x D RA ((kept + 8) / 9) RA 2 1
        (by rw [RA_toNat]; exact hD) hDs.symm (Or.inl le_rfl) (by rw [RA_toNat]; omega)
        (by rw [RA_toNat]; omega) (by rw [RA_toNat]; omega)
      rw [RA_toNat] at g1
      have h9 : ((kept + 8) / 9 + 1).toNat = (kept.toNat + 8) / 9 + 1 := by
        rw [toNat_add _ _ (by rw [hc]; simp; omega), hc]; simp
      simp only [↓reduceIte]
      exact ⟨g1, by rw [g2, hDs, h9, hc], by omega, g3.1⟩
  generalize (if sticky then mulSmallTo x RA ((kept + 8) / 9) RA 2 1 else x) = x1 at e1 ⊢
  generalize (if sticky then mulSmall D 2 1 else D) = n0 at e1 ⊢
  generalize (if sticky then (kept + 8) / 9 + 1 else (kept + 8) / 9) = n1 at e1 ⊢
  obtain ⟨e1, e2, e4, e3⟩ := e1
  generalize hv : (if sticky = true then (2 : UInt64) else 1) = v
  have hv1 : (LeanExe.build 1 fun _ => v).size = 1 := by simp [build_size]
  by_cases hup : qb ≥ 0x4000000000000000
  · simp only [hup, ↓reduceIte]
    have hqb : 2 ^ 62 ≤ qb.toNat := UInt64.le_iff_toNat_le.mp hup
    have hk' : (qb - 0x4000000000000000).toNat = qb.toNat - 2 ^ 62 :=
      UInt64.toNat_sub_of_le _ _ hup
    obtain ⟨m1, m2, m3⟩ := mulPow10At_spec x1 n0 RA n1 (qb - 0x4000000000000000)
      (by rw [RA_toNat]; exact e1) e2.symm (by rw [RA_toNat, e3, hk']; omega)
      (by rw [RA_toNat, hk']; omega)
    rw [RA_toNat] at m1 m3
    have hna : (n1 + (qb - 0x4000000000000000) / 9 + 1).toNat =
        (mulPow10 n0 (qb - 0x4000000000000000)).size := by
      have h9 : ((qb - 0x4000000000000000) / 9).toNat = (qb.toNat - 2 ^ 62) / 9 := by
        rw [UInt64.toNat_div, hk']; rfl
      have h3 := toNat_add3 n1 ((qb - 0x4000000000000000) / 9) 1 (by rw [h9]; simp; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    generalize mulPow10At x1 RA n1 (qb - 0x4000000000000000) = x2 at m1 m3 ⊢
    generalize mulPow10 n0 (qb - 0x4000000000000000) = n at m1 m2 hna ⊢
    have hns : n.size ≤ 122 := by rw [m2, hk']; omega
    have hb1 := holds_one x2 264 v (by rw [m3.1, e3]; omega)
    have ha1 := holds_set x2 n 0 264 v m1 (by omega)
    have hs3 : (x2.set! 264 v).size = x.size := by simp [m3.1, e3]
    rw [show RB.toNat = 264 from rfl]
    generalize x2.set! 264 v = x3 at hb1 ha1 hs3 ⊢
    rw [bitLenAt_eq (by rw [RA_toNat]; exact ha1) hna (by rw [RA_toNat]; omega),
      bitLenAt_eq (by rw [RB_toNat]; exact hb1) (by rw [hv1]; rfl) (by rw [RB_toNat, hv1]; omega)]
    have hbn := bitLen_le n (by omega)
    have hbd := bitLen_le (LeanExe.build 1 fun _ => v) (by rw [hv1]; omega)
    rw [hv1] at hbd
    have h55 : (bitLen (LeanExe.build 1 fun _ => v)).toNat + p.toNat + 2 < 2 ^ 63 := by omega
    have hsn := sn_le (bitLen n) (bitLen (LeanExe.build 1 fun _ => v)) p h55
    have hsd := sd_le (bitLen n) (bitLen (LeanExe.build 1 fun _ => v)) p h55
    obtain ⟨q1, q2⟩ := scaledQuotAt_spec x3 n (LeanExe.build 1 fun _ => v) _ 1
      (if bitLen n ≤ bitLen (LeanExe.build 1 fun _ => v) + p + 2 then
        bitLen (LeanExe.build 1 fun _ => v) + p + 2 - bitLen n else 0)
      (if bitLen n ≤ bitLen (LeanExe.build 1 fun _ => v) + p + 2 then 0
        else bitLen n - bitLen (LeanExe.build 1 fun _ => v) - p - 2) (p + 3) ha1 hb1
      hna (by rw [hv1]; rfl) (by omega) (by rw [hv1]; omega) (by omega) (by rw [hv1]; omega) hp3
      (by omega)
    rw [q1]
    exact ⟨rfl, by rw [q2, hs3]⟩
  · simp only [hup, ↓reduceIte]
    have hqb : qb.toNat < 2 ^ 62 := by
      have := hup; rw [ge_iff_le, UInt64.le_iff_toNat_le] at this; simpa using this
    have hk' : (0x4000000000000000 - qb).toNat = 2 ^ 62 - qb.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
    have hb1 := holds_one x1 264 v (by rw [e3]; omega)
    have ha1 := holds_set x1 n0 0 264 v e1 (by omega)
    have hs3 : (x1.set! 264 v).size = x.size := by simp [e3]
    rw [show RB.toNat = 264 from rfl]
    generalize x1.set! 264 v = x3 at hb1 ha1 hs3 ⊢
    obtain ⟨m1, m2, m3⟩ := mulPow10At_spec x3 (LeanExe.build 1 fun _ => v) RB 1
      (0x4000000000000000 - qb) (by rw [RB_toNat]; exact hb1) (by rw [hv1]; rfl)
      (by rw [RB_toNat, hs3, hv1, hk']; omega) (by rw [RB_toNat, hv1, hk']; omega)
    rw [RB_toNat] at m1 m3
    rw [hv1] at m2 m3
    have ha2 := holds_frame ha1 m3 (by omega)
    have hnb : (1 + (0x4000000000000000 - qb) / 9 + 1).toNat =
        (mulPow10 (LeanExe.build 1 fun _ => v) (0x4000000000000000 - qb)).size := by
      have h9 : ((0x4000000000000000 - qb) / 9).toNat = (2 ^ 62 - qb.toNat) / 9 := by
        rw [UInt64.toNat_div, hk']; rfl
      have h3 := toNat_add3 1 ((0x4000000000000000 - qb) / 9) 1 (by rw [h9]; simp; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    have hs4 := m3.1
    generalize mulPow10At x3 RB 1 (0x4000000000000000 - qb) = x4 at m1 m3 ha2 hs4 ⊢
    generalize mulPow10 (LeanExe.build 1 fun _ => v) (0x4000000000000000 - qb) = d at m1 m2 hnb ⊢
    have hds : d.size ≤ 123 := by rw [m2, hk']; omega
    rw [bitLenAt_eq (by rw [RA_toNat]; exact ha2) e2.symm (by rw [RA_toNat]; omega),
      bitLenAt_eq (by rw [RB_toNat]; exact m1) hnb (by rw [RB_toNat]; omega)]
    have hbn := bitLen_le n0 (by omega)
    have hbd := bitLen_le d (by omega)
    have h55 : (bitLen d).toNat + p.toNat + 2 < 2 ^ 63 := by omega
    have hsn := sn_le (bitLen n0) (bitLen d) p h55
    have hsd := sd_le (bitLen n0) (bitLen d) p h55
    obtain ⟨q1, q2⟩ := scaledQuotAt_spec x4 n0 d n1 _
      (if bitLen n0 ≤ bitLen d + p + 2 then bitLen d + p + 2 - bitLen n0 else 0)
      (if bitLen n0 ≤ bitLen d + p + 2 then 0 else bitLen n0 - bitLen d - p - 2) (p + 3) ha2 m1
      e2.symm hnb (by omega)
      (by omega) (by omega) (by omega) hp3 (by omega)
    rw [q1]
    exact ⟨rfl, by rw [q2, hs4, hs3]⟩

theorem min_toNat_le (a K : UInt64) : (min a K).toNat ≤ K.toNat := by
  rw [UInt64.min_def]
  split
  · rename_i h; exact UInt64.le_iff_toNat_le.mp h
  · exact le_rfl

theorem kept9 (b : UInt64) (h : b.toNat ≤ 768) : ((b + 8) / 9).toNat = (b.toNat + 8) / 9 := by
  rw [UInt64.toNat_div, toNat_add _ _ (by simp; omega)]; simp

theorem decParseAt_spec (general : Bool) (K : UInt64) (s : Array UInt64) (i0 : UInt64)
    (x : Array UInt64) (hK : K.toNat ≤ 768) (hx : 1208 ≤ x.size) :
    (decParseAt general K s i0 x).1 = ((decParse general K s i0).1, (decParse general K s i0).2.2.1,
        (decParse general K s i0).2.2.2.1, (decParse general K s i0).2.2.2.2) ∧
      Holds (decParseAt general K s i0 x).2 0 (decParse general K s i0).2.1 ∧
      (decParse general K s i0).2.1.size = (((decParse general K s i0).2.2.1 + 8) / 9).toNat ∧
      (decParse general K s i0).2.2.1.toNat ≤ 768 ∧ (decParseAt general K s i0 x).2.size = x.size := by
  unfold decParseAt decParse
  dsimp only
  generalize hz : leadingZeros s i0 _ _ = z
  generalize hk : min _ K = kept
  have hkept : kept.toNat ≤ 768 := by
    rw [← hk]; exact le_trans (min_toNat_le _ K) hK
  obtain ⟨d1, d2, d3⟩ := digitsValAt_spec s i0 (span s false i0 - i0) z kept x hkept hx
  exact ⟨rfl, d1, d2, hkept, d3⟩

theorem fastPathAt_eq (x D : Array UInt64) (n qb : UInt64) (hD : Holds x 0 D)
    (hn : n.toNat = D.size) (hs : D.size ≤ 264) :
    fastPathAt x n qb = fastPath D qb := by
  have h := limbAt_eq (o := RA) (by rw [RA_toNat]; exact hD) hn (by rw [RA_toNat]; omega)
  simp only [fastPathAt, fastPath, h]

/-- `parse64With` returns `parse64`'s word and a scratch of the same size, whatever the
scratch holds. -/
theorem parse64With_eq (general : Bool) (x s : Array UInt64) (hx : SIZE.toNat ≤ x.size) :
    (parse64With general x s).1 = parse64 general s ∧
      (parse64With general x s).2.size = x.size := by
  rw [SIZE_toNat] at hx
  unfold parse64With parse64
  dsimp only
  generalize (if (limb s 0 == 0x2D || (general && limb s 0 == 0x2B)) = true then (1 : UInt64)
    else 0) = i0
  generalize (if (limb s 0 == 0x2D) = true then (0x8000000000000000 : UInt64) else 0) = sg
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · split <;> exact ⟨rfl, rfl⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := decParseAt_spec general 768 s i0 x (by decide) hx
  generalize decParseAt general 768 s i0 x = d at d1 d2 d5 ⊢
  generalize decParse general 768 s i0 = D at d1 d2 d3 d4 ⊢
  obtain ⟨⟨a, b, c, e⟩, y⟩ := d
  obtain ⟨A, B, C, E, G⟩ := D
  simp only [Prod.mk.injEq] at d1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := d1
  dsimp only at d2 d3 d4 d5 ⊢
  have h9 := kept9 b d4
  rw [bitLenAt_eq (o := RA) (by rw [RA_toNat]; exact d2) d3.symm (by rw [RA_toNat]; omega),
    fastPathAt_eq y B _ _ d2 d3.symm (by omega)]
  obtain ⟨r1, r2⟩ := decRoundAt_spec 53 2047 1074 309 325 y B b c e d2 d3 d4 (by decide)
    (by decide) (by decide) (by omega)
  split
  · exact ⟨rfl, d5⟩
  split
  · exact ⟨rfl, d5⟩
  · rw [r1]; exact ⟨rfl, by rw [r2, d5]⟩

#print axioms parse64With_eq

end Library.Numerics.Decimal.Scratch.ScratchParse
