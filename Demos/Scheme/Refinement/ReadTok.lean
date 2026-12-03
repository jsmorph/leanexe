module

public import Demos.Scheme.Refinement.ReadSym

@[expose] public section

/-! The tokens of the reader that are no parenthesis, no prefix, and no string, for part R4:
characters after `#\` (`step_char`), the tokens after `#` (`step_hash`), and the atoms
(`step_atom`): peculiar identifiers and identifiers, interned as symbols of their folded bytes,
and numerals. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## Tokens -/

/-- An atom delivered at the end `e` of its token. -/
theorem atom_next {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {w : UInt64} {d : Datum} (hd : DatumRep M.heap M.top.toNat w d) (hfd : footList M.heap w d = [])
    {e : Nat} (he1 : q < e) (he2 : e ≤ src.data.size) :
    NextOk src m0 (deliver { M with pos := UInt64.ofNat e } w) (deliverR K prog d).1
      (deliverR K prog d).2 e := by
  have hle := hc.le
  have hs := hc.hs
  exact deliver_next (extra := 0) hc.start hc.holds.inv hc.holds.free hc.cap hc.regs hc.cost
    (holds_pos hc.holds _) ⟨hd, hfd, by simpa using hc.holds.nodup⟩ rfl hc.mode hc.flags
    (toNat_ofNat' (by omega)) he2 (by omega) hc.wf (delOk_of hc.wf ht) rfl (by omega)

/-- The token from `q`, which starts with a byte that is no delimiter. -/
theorem tok_spec {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32) {q : Nat} {c : UInt8}
    {rest : List UInt8} (hb : (srcBytes src).drop q = c :: rest)
    (hc : Demos.Scheme.Semantics.isDelimiter c = false) :
    q < (tokenEnd src (UInt64.ofNat q)).toNat ∧ (tokenEnd src (UInt64.ofNat q)).toNat ≤ src.data.size ∧
      (Demos.Scheme.Semantics.takeToken (c :: rest)).1 =
        tokenBytes src q (tokenEnd src (UInt64.ofNat q)).toNat ∧
      (Demos.Scheme.Semantics.takeToken (c :: rest)).2 =
        (srcBytes src).drop (tokenEnd src (UInt64.ofNat q)).toNat ∧
      tokenEnd src (UInt64.ofNat q) = UInt64.ofNat (tokenEnd src (UInt64.ofNat q)).toNat := by
  have hq : q < src.data.size := by
    rw [← srcBytes_length]; by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hb; cases hb
  obtain ⟨h1, h2, h3⟩ := takeToken_eq src q hs (by omega)
  rw [hb] at h3
  have hlen : (Demos.Scheme.Semantics.takeToken (c :: rest)).1.length ≥ 1 := by
    rw [ReadM.takeToken_cons hc]; simp
  have hl2 : (tokenBytes src q (tokenEnd src (UInt64.ofNat q)).toNat).length =
      (tokenEnd src (UInt64.ofNat q)).toNat - q := by
    simp only [tokenBytes, List.length_take, List.length_drop, srcBytes_length]; omega
  refine ⟨?_, h2, by rw [h3], by rw [h3], UInt64.ofNat_toNat.symm⟩
  rw [h3] at hlen; simp only at hlen; omega

theorem ofNat_beq' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a == UInt64.ofNat b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg UInt64.toNat e
    rw [toNat_ofNat' (by omega), toNat_ofNat' (by omega)] at this
    exact h this

/-- A name of at most 8 bytes is its word. -/
theorem name_word {name : List UInt8} {s : String} {n : Nat} {W : UInt64}
    (hlen : (Demos.Scheme.Semantics.bytes s).length = n) (hn : n ≤ 8)
    (hW : packWord (Demos.Scheme.Semantics.bytes s) 0 = W) :
    (name.length = n ∧ packWord name 0 = W) ↔ name = Demos.Scheme.Semantics.bytes s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact bytes_of_packWord (W := 1) (by rw [h1, hlen]) (by omega) fun j hj => by
      have : j = 0 := by omega
      subst this; rw [h2, hW]
  · rintro rfl; exact ⟨hlen, hW⟩

theorem tokenBytes_cons' {src : LeanExe.Bytes} {p e : Nat} {c : UInt8} {cs : List UInt8}
    (hb : (srcBytes src).drop p = c :: cs) (hpe : p < e) :
    tokenBytes src p e = c :: tokenBytes src (p + 1) e := by
  unfold tokenBytes
  rw [hb, show e - p = (e - (p + 1)) + 1 by omega, List.take_succ_cons, ← List.drop_drop, hb]
  rfl

/-- A character after `#\` at `q`: its byte, the name `space` or `newline`, or the reference's
error. -/
theorem step_char {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {r : List UInt8} (hb : (srcBytes src).drop q = 35 :: 92 :: r) :
    StepOk src m0 (readChar src M (UInt64.ofNat (q + 2)))
      (ofRes K prog (Demos.Scheme.Semantics.readChar (q + 2) r)) := by
  have hs := hc.hs
  have hH := hc.holds
  have hdr : (srcBytes src).drop (q + 2) = r := by rw [← List.drop_drop, hb]; rfl
  have hq2le : q + 2 ≤ src.data.size := by
    have := congrArg List.length hb
    rw [List.length_drop, srcBytes_length] at this
    simp at this; omega
  cases r with
  | nil =>
    have hge : UInt64.ofNat (q + 2) ≥ src.size := (ofNat_ge_size hs (by omega)).mpr
      (by rw [← srcBytes_length]; exact List.drop_eq_nil_iff.mp hdr)
    have e : readChar src M (UInt64.ofNat (q + 2)) =
        fail M (S_READ + readEntry .incomplete) (UInt64.ofNat (q + 2)) := by
      unfold readChar; rw [ite_eq_left hge]; rfl
    rw [e]; exact end_error hH.inv hH.live hc.regs _ _
  | cons c cs =>
    have hq2 : q + 2 < src.data.size := by
      rw [← srcBytes_length]; by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hdr; cases hdr
    have hlt : ¬ (UInt64.ofNat (q + 2) ≥ src.size) := fun h => by
      have := (ofNat_ge_size hs (by omega)).mp h; omega
    have hget := srcGet (q := q + 2) (by omega) hdr
    have h128 : (c.toUInt64 ≥ 128) ↔ c ≥ 128 := by
      rw [GE.ge, GE.ge, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le]; simp
    unfold Demos.Scheme.Semantics.readChar
    dsimp only
    by_cases hc128 : c ≥ 128
    · have e : readChar src M (UInt64.ofNat (q + 2)) =
          fail M (S_READ + readEntry .badByte) (UInt64.ofNat (q + 2)) := by
        unfold readChar; rw [ite_eq_right hlt, hget, ite_eq_left (h128.mpr hc128)]; rfl
      rw [e, ite_eq_left hc128]; exact end_error hH.inv hH.live hc.regs _ _
    rw [ite_eq_right hc128]
    have hdr3 : (srcBytes src).drop (q + 3) = cs := by
      show (srcBytes src).drop (q + 2 + 1) = cs; rw [← List.drop_drop, hdr]; rfl
    obtain ⟨he1, he2, htk⟩ := takeToken_eq src (q + 3) hs (by omega)
    rw [hdr3] at htk
    generalize hE : tokenEnd src (UInt64.ofNat (q + 3)) = E at he1 he2 htk
    set e := E.toNat with hev
    have hE' : E = UInt64.ofNat e := by rw [hev, UInt64.ofNat_toNat]
    have hp1 : UInt64.ofNat (q + 2) + 1 = UInt64.ofNat (q + 3) := (UInt64.ofNat_add _ 1).symm
    rw [htk]
    dsimp only
    have hmlen : (tokenBytes src (q + 3) e).length = e - (q + 3) := by
      simp only [tokenBytes, List.length_take, List.length_drop, srcBytes_length]; omega
    have hmach : readChar src M (UInt64.ofNat (q + 2)) =
        if E == UInt64.ofNat (q + 2) + 1 then deliver { M with pos := E } (mkChar c.toUInt64)
        else if firstBadByte src (UInt64.ofNat (q + 2) + 1) E < E then
          fail M (S_READ + M_BYTE) (firstBadByte src (UInt64.ofNat (q + 2) + 1) E)
        else if E == UInt64.ofNat (q + 2) + 5 && sourceWord src (UInt64.ofNat (q + 2)) E 0 ==
            435459027059 then deliver { M with pos := E } (mkChar 32)
        else if E == UInt64.ofNat (q + 2) + 7 && sourceWord src (UInt64.ofNat (q + 2)) E 0 ==
            28550371718161774 then deliver { M with pos := E } (mkChar 10)
        else fail M (S_READ + M_CHARNAME) (UInt64.ofNat (q + 2) - 2) := by
      unfold readChar
      rw [ite_eq_right hlt, hget, ite_eq_right (fun h => hc128 (h128.mp h)), hp1, hE]
    rw [hmach, hp1, hE']
    by_cases hemp : e = q + 3
    · rw [ite_eq_left (by rw [ofNat_beq' (by omega) (by omega)]; simp [hemp]),
        ite_eq_left (show (tokenBytes src (q + 3) e).isEmpty = true by
          rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hmlen]; omega)]
      have hlt128 : c < 128 := by
        rw [UInt8.lt_iff_toNat_lt]; rw [GE.ge, UInt8.le_iff_toNat_le] at hc128; simp at hc128 ⊢; omega
      have := atom_next hc ht (w := mkChar c.toUInt64) (d := .char c) (.char hlt128) rfl
        (e := e) (by omega) he2
      rw [hemp] at this ⊢
      exact this
    rw [ite_eq_right (by rw [ofNat_beq' (by omega) (by omega)]; simp [hemp]),
      ite_eq_right (show ¬ (tokenBytes src (q + 3) e).isEmpty = true by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hmlen]; omega)]
    obtain ⟨hb1, hb2, hfb⟩ := firstBad_eq src (q + 3) e hs he1 he2
    generalize hB : firstBadByte src (UInt64.ofNat (q + 3)) (UInt64.ofNat e) = B at hb1 hb2 hfb
    rw [hfb]
    have hBe : UInt64.ofNat B.toNat = B := UInt64.ofNat_toNat
    by_cases hbe : B.toNat < e
    · rw [ite_eq_left hbe, ite_eq_left (show B < UInt64.ofNat e by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
      have hpos : q + 2 + 1 + (B.toNat - (q + 3)) = B.toNat := by omega
      have h := end_error (src := src) hH.inv hH.live hc.regs .badByte B.toNat
      rw [hBe] at h
      show StepOk src m0 _ (.stop (.error (.error .badByte (q + 2 + 1 + (B.toNat - (q + 3))))))
      rw [hpos]
      exact h
    rw [ite_eq_right hbe, ite_eq_right (show ¬ B < UInt64.ofNat e by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
    dsimp only
    have hsw : sourceWord src (UInt64.ofNat (q + 2)) (UInt64.ofNat e) 0 =
        packWord ((tokenBytes src (q + 2) e).map Demos.Scheme.Semantics.fold) 0 :=
      sourceWord_eq src (q + 2) e 0 hs (by omega) he2 (by omega)
    have htc : tokenBytes src (q + 2) e = c :: tokenBytes src (q + 3) e :=
      tokenBytes_cons' hdr (by omega)
    rw [htc] at hsw
    generalize hN : (c :: tokenBytes src (q + 3) e).map Demos.Scheme.Semantics.fold = N at hsw
    have hNl : N.length = e - (q + 2) := by
      rw [← hN, List.length_map, List.length_cons, hmlen]; omega
    have h5 : UInt64.ofNat (q + 2) + 5 = UInt64.ofNat (q + 7) := (UInt64.ofNat_add _ 5).symm
    have h7 : UInt64.ofNat (q + 2) + 7 = UInt64.ofNat (q + 9) := (UInt64.ofNat_add _ 7).symm
    have h2 : UInt64.ofNat (q + 2) - 2 = UInt64.ofNat q := by
      rw [UInt64.ofNat_add]; exact UInt64.add_sub_cancel _ _
    rw [h5, h7, h2, hsw, ofNat_beq' (by omega) (by omega), ofNat_beq' (by omega) (by omega)]
    have hml : q + 2 + 1 + (tokenBytes src (q + 3) e).length = e := by rw [hmlen]; omega
    rw [hml]
    have hsp := name_word (name := N) (s := "space") (n := 5) (W := 435459027059) (by decide +kernel)
      (by omega) (by decide +kernel)
    have hnl := name_word (name := N) (s := "newline") (n := 7) (W := 28550371718161774)
      (by decide +kernel) (by omega) (by decide +kernel)
    have hc5 : ∀ W : UInt64, (decide (e = q + 7) && packWord N 0 == W) = true ↔
        e = q + 7 ∧ packWord N 0 = W := fun W => by
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hc7 : ∀ W : UInt64, (decide (e = q + 9) && packWord N 0 == W) = true ↔
        e = q + 9 ∧ packWord N 0 = W := fun W => by
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases h1 : N = Demos.Scheme.Semantics.bytes "space"
    · have := hsp.mpr h1
      rw [ite_eq_left ((hc5 _).mpr ⟨by omega, this.2⟩), ite_eq_left (show (N == Demos.Scheme.Semantics.bytes "space") = true by rw [h1]; simp)]
      exact atom_next hc ht (w := mkChar 32) (d := .char 32) (.char (c := 32) (by decide)) rfl
        (by omega) he2
    rw [ite_eq_right (fun h => h1 (hsp.mp ⟨by have := ((hc5 _).mp h).1; omega, ((hc5 _).mp h).2⟩)),
      ite_eq_right (show ¬ (N == Demos.Scheme.Semantics.bytes "space") = true by simpa using h1)]
    by_cases h2 : N = Demos.Scheme.Semantics.bytes "newline"
    · have := hnl.mpr h2
      rw [ite_eq_left ((hc7 _).mpr ⟨by omega, this.2⟩), ite_eq_left (show (N == Demos.Scheme.Semantics.bytes "newline") = true by rw [h2]; simp)]
      exact atom_next hc ht (w := mkChar 10) (d := .char 10) (.char (c := 10) (by decide)) rfl
        (by omega) he2
    rw [ite_eq_right (fun h => h2 (hnl.mp ⟨by have := ((hc7 _).mp h).1; omega, ((hc7 _).mp h).2⟩)),
      ite_eq_right (show ¬ (N == Demos.Scheme.Semantics.bytes "newline") = true by simpa using h2)]
    rw [show q + 2 - 2 = q by omega]
    exact end_error hH.inv hH.live hc.regs .badChar q

/-! ## Numerals and `#` -/

/-- The end of a reading at a restriction of the reference. -/
theorem end_restr {src : LeanExe.Bytes} {m0 M : Machine} (hm : Inv M) (hl : M.status = 0)
    (hr : ReadRegs m0 M) (rr : Demos.Scheme.Semantics.Numeric.Restriction) (d : UInt64) :
    ReadEnd src m0 (fail M (S_RESTRICTION + restrEntry rr) d) (.error (.restriction rr)) := by
  rw [fail_of_zero hl]
  exact ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl, Or.inr (Or.inr (Or.inl ⟨rr, rfl, rfl⟩))⟩

theorem takeToken_nodelim : ∀ (l : List UInt8), ∀ c ∈ (Demos.Scheme.Semantics.takeToken l).1,
    Demos.Scheme.Semantics.isDelimiter c = false
  | [] => fun _ h => absurd h List.not_mem_nil
  | c :: cs => by
    by_cases h : Demos.Scheme.Semantics.isDelimiter c = true
    · unfold Demos.Scheme.Semantics.takeToken; rw [ite_eq_left h]
      exact fun _ h => absurd h List.not_mem_nil
    · rw [takeToken_cons (by simpa using h)]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using h
      · exact takeToken_nodelim cs x hx

/-- A numeral token from `q` before `e`: its integer at `e`, or the reference's error. -/
theorem numeral_step {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {e : Nat} (hqe : q < e) (he : e ≤ src.data.size)
    (hdel : ∀ c ∈ tokenBytes src q e, Demos.Scheme.Semantics.isDelimiter c = false)
    (hbad : Demos.Scheme.Semantics.firstBad (tokenBytes src q e) = none) (rest : List UInt8) :
    StepOk src m0
      (if (Numeric.readNumeral src (UInt64.ofNat q) (UInt64.ofNat e)).1 == 0 then
        deliver { M with pos := UInt64.ofNat e }
          (Numeric.readNumeral src (UInt64.ofNat q) (UInt64.ofNat e)).2
      else fail M (Numeric.readNumeral src (UInt64.ofNat q) (UInt64.ofNat e)).1
        (Numeric.readNumeral src (UInt64.ofNat q) (UInt64.ofNat e)).2)
      (ofRes K prog ((Demos.Scheme.Semantics.readNumeral Demos.Scheme.Semantics.Numeric.fixnum q
        (tokenBytes src q e)).map fun d => (d, e, rest))) := by
  have hH := hc.holds
  have hn := readNumeral_eq src q e hc.hs hqe he hdel hbad
  generalize Numeric.readNumeral src (UInt64.ofNat q) (UInt64.ofNat e) = r at hn ⊢
  generalize Demos.Scheme.Semantics.readNumeral _ q (tokenBytes src q e) = R at hn ⊢
  rcases R with (⟨err, q'⟩ | rr) | d
  · obtain ⟨rfl, rfl⟩ := hn
    rw [ite_eq_right (show ¬ ((S_READ + M_TOKEN, UInt64.ofNat q').1 == 0) = true by
      show ¬ (S_READ + M_TOKEN == 0) = true; decide)]
    exact end_error hH.inv hH.live hc.regs .badToken q'
  · have h0 : ¬ (r.1 == 0) = true := by rw [hn]; cases rr <;> decide
    rw [ite_eq_right h0, ← Prod.mk.eta (p := r), hn]
    exact end_restr hH.inv hH.live hc.regs rr _
  · obtain ⟨n, rfl, h1, h2, rfl⟩ := hn
    rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact atom_next hc ht (.int h1 h2) rfl hqe he

/-- The cases of the reference's `#` token without an excluded byte. -/
theorem readHash_cases (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) {t : List UInt8} {k : UInt8}
    {l : List UInt8} (hbad : Demos.Scheme.Semantics.firstBad t = none)
    (ht : t.map Demos.Scheme.Semantics.fold = 35 :: k :: l) :
    Demos.Scheme.Semantics.readHash P p t =
      if l = [] ∧ k = 116 then .ok (.bool true)
      else if l = [] ∧ k = 102 then .ok (.bool false)
      else if (k == 98 || k == 111 || k == 100 || k == 120 || k == 101 || k == 105) = true then
        Demos.Scheme.Semantics.readNumeral P p t
      else .error (.error .badHash p) := by
  unfold Demos.Scheme.Semantics.readHash
  rw [hbad]
  dsimp only
  rw [ht]
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (List.cons.inj h).2
    rw [ite_eq_left ⟨rfl, rfl⟩]
  · next h =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (List.cons.inj h).2
    rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩]
  · next k' l' h1 h2 h =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (List.cons.inj h).2
    rw [ite_eq_right (show ¬ (l = [] ∧ k = 116) from fun h => h1 h.2 h.1),
      ite_eq_right (show ¬ (l = [] ∧ k = 102) from fun h => h2 h.2 h.1)]
  · next h1 h2 h3 => exact absurd rfl (h3 k l)

theorem readHash_one (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) {t : List UInt8}
    (hbad : Demos.Scheme.Semantics.firstBad t = none)
    (ht : t.map Demos.Scheme.Semantics.fold = [35]) :
    Demos.Scheme.Semantics.readHash P p t = .error (.error .badHash p) := by
  unfold Demos.Scheme.Semantics.readHash
  rw [hbad]
  dsimp only
  rw [ht]
  rfl

theorem hash_letters : ∀ c : UInt8,
    (c.toUInt64 == 98 || c.toUInt64 == 111 || c.toUInt64 == 100 || c.toUInt64 == 120 ||
      c.toUInt64 == 101 || c.toUInt64 == 105) =
      (c == 98 || c == 111 || c == 100 || c == 120 || c == 101 || c == 105) := by
  decide +kernel

theorem toUInt64_beq (c d : UInt8) : (c.toUInt64 == d.toUInt64) = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    simp only [UInt8.toNat_toUInt64] at this
    exact UInt8.toNat_inj.mp this
  · rintro rfl; rfl

/-- A token after `#` at `q` that neither `(` nor `\` follows: a boolean, a prefixed numeral, or
the reference's error. -/
theorem step_hash {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {e : UInt8} {r : List UInt8} (hb : (srcBytes src).drop q = 35 :: e :: r) (he1 : e ≠ 40)
    (he2 : e ≠ 92) :
    StepOk src m0 (readHash src M (UInt64.ofNat q))
      (ofRes K prog (tokenRes Demos.Scheme.Semantics.Numeric.fixnum q (35 :: e :: r) 35)) := by
  have hs := hc.hs
  have hH := hc.holds
  obtain ⟨hqE, hEs, htk1, htk2, htE⟩ := tok_spec hs hb (by decide)
  generalize (tokenEnd src (UInt64.ofNat q)).toNat = en at hqE hEs htk1 htk2 htE
  have hdel : ∀ x ∈ tokenBytes src q en, Demos.Scheme.Semantics.isDelimiter x = false :=
    htk1 ▸ takeToken_nodelim _
  have hlen : (tokenBytes src q en).length = en - q := by
    simp only [tokenBytes, List.length_take, List.length_drop, srcBytes_length]; omega
  unfold tokenRes
  rw [ite_eq_left (show ((35 : UInt8) == 35) = true from rfl), htk1, htk2, hlen,
    show q + (en - q) = en by omega]
  unfold readHash
  rw [htE]
  dsimp only
  obtain ⟨hb1, hb2, hfb⟩ := firstBad_eq src q en hs (by omega) hEs
  generalize hB : firstBadByte src (UInt64.ofNat q) (UInt64.ofNat en) = B at hb1 hb2 hfb
  have hBe : UInt64.ofNat B.toNat = B := UInt64.ofNat_toNat
  by_cases hbe : B.toNat < en
  · rw [ite_eq_left (show B < UInt64.ofNat en by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
    unfold Demos.Scheme.Semantics.readHash
    rw [hfb, ite_eq_left hbe]
    have h := end_error (src := src) hH.inv hH.live hc.regs .badByte B.toNat
    rw [hBe] at h
    show StepOk src m0 _ (.stop (.error (.error .badByte (q + (B.toNat - q)))))
    rw [show q + (B.toNat - q) = B.toNat by omega]
    exact h
  rw [ite_eq_right (show ¬ B < UInt64.ofNat en by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
  have hnone : Demos.Scheme.Semantics.firstBad (tokenBytes src q en) = none := by
    rw [hfb, ite_eq_right hbe]
  have htc : tokenBytes src q en = 35 :: tokenBytes src (q + 1) en := tokenBytes_cons' hb hqE
  have hdr1 : (srcBytes src).drop (q + 1) = e :: r := by rw [← List.drop_drop, hb]; rfl
  have hp1 : UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) := (UInt64.ofNat_add _ 1).symm
  have hp2 : UInt64.ofNat q + 2 = UInt64.ofNat (q + 2) := (UInt64.ofNat_add _ 2).symm
  rw [hp1, hp2, ofNat_beq' (by omega) (by omega)]
  by_cases hone : en = q + 1
  · subst hone
    have hT : (tokenBytes src q (q + 1)).map Demos.Scheme.Semantics.fold = [35] := by
      rw [htc, show tokenBytes src (q + 1) (q + 1) = [] by simp [tokenBytes]]; rfl
    rw [readHash_one _ _ hnone hT, ite_eq_right (by simp), ite_eq_right (by simp),
      ite_eq_right (show ¬ (UInt64.ofNat (q + 1) ≥ UInt64.ofNat (q + 2) && _) = true by
        rw [Bool.and_eq_true, decide_eq_true_eq, GE.ge, UInt64.le_iff_toNat_le,
          toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
        omega)]
    exact end_error hH.inv hH.live hc.regs .badHash q
  have htc2 : tokenBytes src (q + 1) en = e :: tokenBytes src (q + 2) en :=
    tokenBytes_cons' hdr1 (by omega)
  have hlen2 : (tokenBytes src (q + 2) en).length = en - (q + 2) := by
    simp only [tokenBytes, List.length_take, List.length_drop, srcBytes_length]; omega
  generalize hL : (tokenBytes src (q + 2) en).map Demos.Scheme.Semantics.fold = L
  have hLl : L.length = en - (q + 2) := by rw [← hL, List.length_map, hlen2]
  have hT : (tokenBytes src q en).map Demos.Scheme.Semantics.fold =
      35 :: Demos.Scheme.Semantics.fold e :: L := by
    rw [htc, htc2, ← hL]; rfl
  rw [readHash_cases _ _ hnone hT, srcGet (q := q + 1) (by omega) hdr1, StrNumeral.foldByte_byte]
  have hk : ∀ k : UInt8, ((Demos.Scheme.Semantics.fold e).toUInt64 == k.toUInt64) =
      (Demos.Scheme.Semantics.fold e == k) := fun k => toUInt64_beq _ k
  have hk116 := hk 116
  have hk102 := hk 102
  have hge : (UInt64.ofNat en ≥ UInt64.ofNat (q + 2)) := by
    rw [GE.ge, UInt64.le_iff_toNat_le, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]; omega
  have hLe : L = [] ↔ en = q + 2 := by rw [← List.length_eq_zero_iff, hLl]; omega
  simp only [show (116 : UInt64) = (116 : UInt8).toUInt64 from rfl,
    show (102 : UInt64) = (102 : UInt8).toUInt64 from rfl, hk116, hk102, hge, decide_true,
    Bool.true_and, hash_letters]
  have hc1 : (decide (en = q + 2) && Demos.Scheme.Semantics.fold e == 116) = true ↔
      L = [] ∧ Demos.Scheme.Semantics.fold e = 116 := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hLe]
  have hc2 : (decide (en = q + 2) && Demos.Scheme.Semantics.fold e == 102) = true ↔
      L = [] ∧ Demos.Scheme.Semantics.fold e = 102 := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hLe]
  by_cases c1 : L = [] ∧ Demos.Scheme.Semantics.fold e = 116
  · rw [ite_eq_left c1, ite_eq_left (hc1.mpr c1)]
    exact atom_next hc ht (w := TRUE) (d := .bool true) (.bool true) rfl hqE hEs
  rw [ite_eq_right c1, ite_eq_right (fun h => c1 (hc1.mp h))]
  by_cases c2 : L = [] ∧ Demos.Scheme.Semantics.fold e = 102
  · rw [ite_eq_left c2, ite_eq_left (hc2.mpr c2)]
    exact atom_next hc ht (w := FALSE) (d := .bool false) (.bool false) rfl hqE hEs
  rw [ite_eq_right c2, ite_eq_right (fun h => c2 (hc2.mp h))]
  by_cases c3 : (Demos.Scheme.Semantics.fold e == 98 || Demos.Scheme.Semantics.fold e == 111 ||
      Demos.Scheme.Semantics.fold e == 100 || Demos.Scheme.Semantics.fold e == 120 ||
      Demos.Scheme.Semantics.fold e == 101 || Demos.Scheme.Semantics.fold e == 105) = true
  · rw [ite_eq_left c3, ite_eq_left c3]
    exact numeral_step hc ht hqE hEs hdel hnone _
  rw [ite_eq_right c3, ite_eq_right c3]
  exact end_error hH.inv hH.live hc.regs .badHash q

/-! ## Symbols and atoms -/

theorem FrRep.noBase_keep {h h' : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) (hk : ∀ x, x < t → (h'[x]!).kind = (h[x]!).kind) : NoBase h' w := by
  cases hr with
  | nil => exact Or.inl rfl
  | lst ho hk' _ _ _ =>
    exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk _ ho.2.2.1, hk', subOf_frame _ _ (by decide)]; decide⟩
  | dot ho hk' _ _ _ =>
    exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk _ ho.2.2.1, hk', subOf_frame _ _ (by decide)]; decide⟩
  | tl ho hk' _ _ _ =>
    exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk _ ho.2.2.1, hk', subOf_frame _ _ (by decide)]; decide⟩
  | vec ho hk' _ _ =>
    exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk _ ho.2.2.1, hk', subOf_frame _ _ (by decide)]; decide⟩
  | abb ho hk' _ _ =>
    exact Or.inr ⟨_, ho.1, ho.lt, by rw [hk _ ho.2.2.1, hk', subOf_frame _ _ (by decide)]; decide⟩

/-- `deliver` out of space, when the frames are those of a machine of the reader. -/
theorem Spent.deliver_keep {m0 m M : Machine} {K : List RF} {F : List Nat} (hs : Spent m0 M)
    (hk : KeepK m M) (hr : FrRep m.heap m.top.toNat m.k K F) (d : UInt64) :
    Spent m0 (deliver M d) := by
  rw [deliver_eq]
  have hc : abbCond (M, d) = false := by
    unfold abbCond; dsimp only; rw [hs.status]; rfl
  have e : LeanExe.repeatWhile M.cap (M, d) abbCond (abbBody (M.flags &&& MUTABLE)) = (M, d) := by
    unfold LeanExe.repeatWhile
    cases M.cap.toNat with
    | zero => rfl
    | succ n => rw [LeanExe.repeatWhile.go, hc]; rfl
  rw [e]
  exact deliverEnd_spent hs (by rw [hk.1]; exact hr.noBase_keep hk.2)

/-- A symbol of the spelling `y` that `intern` gives from `M`, delivered at the end `en` of its
token. -/
theorem sym_next {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    {nm : Array UInt64} {entry p e : UInt64} {y : Sym} (hy : y.length < 2 ^ 32)
    (hw : CandWords nm src entry p e y)
    (hcode : internCode nm src entry p e (UInt64.ofNat y.length) = (codeOfName y).getD 0)
    (hasc : ∀ b ∈ y, b < 128) {en : Nat} (hqe : q < en) (he : en ≤ src.data.size)
    (hyl : (y.length + 23) / 24 + 4 ≤ 8 * (en - q)) :
    NextOk src m0
      (deliver { intern nm src M entry p e (UInt64.ofNat y.length) with pos := UInt64.ofNat en }
        (intern nm src M entry p e (UInt64.ofNat y.length)).val)
      (deliverR K prog (.sym y)).1 (deliverR K prog (.sym y)).2 en := by
  have hH := hc.holds
  have hm := hH.inv
  have hle := hc.le
  have hs := hc.hs
  rcases intern_spec (m0 := m0) hm hH.free hH.live hc.regs hH.glob hy hw hcode hasc with
    ⟨i, hI, hsi⟩ | ⟨hle', hinv', hst', hfr', htop', hreg', hval', hev', hsym', hglob'⟩ |
    ⟨hlt', hsp', hkk'⟩
  · rw [hI]
    have hH1 : Holds { M with val := ref i } K prog F G :=
      ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hH.free, hH.frames, hH.prog, hH.nodup, hH.glob⟩
    exact deliver_next (extra := 0) (Fd := []) hc.start hm hH.free hc.cap hc.regs hc.cost
      (holds_pos hH1 _) ⟨.sym ⟨i, hsi⟩, rfl, by simpa using hH.nodup⟩ rfl hc.mode hc.flags
      (toNat_ofNat' (by omega)) he (by omega) hc.wf (delOk_of hc.wf ht) rfl (by omega)
  · generalize intern nm src M entry p e (UInt64.ofNat y.length) = I at *
    have hI := holds_alloc hH hinv' hst' hfr' (by rw [hreg']) (by rw [hreg']) (by rw [hreg'])
      (by rw [htop']; exact hev') (by rw [htop']; exact hglob')
    have hrep : DatumRep I.heap I.top.toNat I.val (.sym y) := by
      rw [hval', htop']; exact .sym ⟨_, hsym'⟩
    have hmo : I.mode = READ := by rw [hreg']; exact hc.mode
    have hfl : I.flags = F_CIN_EOF := by rw [hreg']; exact hc.flags
    exact deliver_next (extra := (y.length + 23) / 24 + 2) (Fd := []) hc.start hm hH.free hc.cap
      hc.regs hc.cost
      (holds_pos hI _) ⟨hrep, rfl, by simpa using hH.nodup⟩ (regs_trans hreg'.dregsLike rfl) hmo hfl
      (toNat_ofNat' (by omega)) he (by omega) hc.wf (delOk_of hc.wf ht)
      (by show I.top.toNat = _; rw [htop']; omega) (by omega)
  · have hroom := room_eq hm hH.free
    refine space_of (c := (y.length + 23) / 24 + 2) hc.start hm hH.free hc.cap
      ((hsp'.upd _ _ _ _ _ (UInt64.ofNat en)).deliver_keep (hkk'.of_eq rfl rfl) hH.frames _)
      (by omega) hc.cost (by omega) he ?_
    have := dcost_pot K prog (.sym y)
    omega

theorem firstBad_none : ∀ {t : List UInt8}, Demos.Scheme.Semantics.firstBad t = none →
    ∀ b ∈ t, Demos.Scheme.Semantics.isBadByte b = false
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | c :: cs, h => by
    unfold Demos.Scheme.Semantics.firstBad at h
    by_cases hc : Demos.Scheme.Semantics.isBadByte c = true
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc, Option.map_eq_none_iff] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa using hc
      · exact firstBad_none h b hb

theorem fold_ascii : ∀ c : UInt8, Demos.Scheme.Semantics.isBadByte c = false →
    Demos.Scheme.Semantics.fold c < 128 := by
  decide +kernel

theorem initial_byte : ∀ c : UInt8, isInitialB c.toUInt64 = Demos.Scheme.Semantics.isInitial c := by
  decide +kernel

theorem numStart_byte : ∀ c : UInt8,
    (isDigitB c.toUInt64 || c.toUInt64 == 43 || c.toUInt64 == 45 || c.toUInt64 == 46) =
      (Demos.Scheme.Semantics.isDigit c || c == 43 || c == 45 || c == 46) := by
  decide +kernel

theorem initial_numStart : ∀ c : UInt8, Demos.Scheme.Semantics.isInitial c = true →
    (Demos.Scheme.Semantics.isDigit c || c == 43 || c == 45 || c == 46) = false := by
  decide +kernel

theorem delim_class : ∀ c : UInt8, Demos.Scheme.Semantics.isDelimiter c = true →
    Demos.Scheme.Semantics.isInitial c = false ∧
      (Demos.Scheme.Semantics.isDigit c || c == 43 || c == 45 || c == 46) = false := by
  decide +kernel

theorem peculiar_list (t : List UInt8) :
    (t == [43] || t == [45] || t == [46, 46, 46]) =
      ((t.length == 1 && (t.getD 0 0 == 43 || t.getD 0 0 == 45)) ||
        (t.length == 3 && t.getD 0 0 == 46 && t.getD 1 0 == 46 && t.getD 2 0 == 46)) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [Bool.and_assoc]

theorem peculiar_fold {t : List UInt8} (h : (t == [43] || t == [45] || t == [46, 46, 46]) = true) :
    t.map Demos.Scheme.Semantics.fold = t := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> rfl

/-- The cases of the reference's atom without an excluded byte and other than `.`. -/
theorem readAtom_cases (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Nat) {t : List UInt8}
    {c : UInt8} {l : List UInt8} (ht : t = c :: l) (hbad : Demos.Scheme.Semantics.firstBad t = none)
    (h46 : t ≠ [46]) :
    Demos.Scheme.Semantics.readAtom P p t =
      if (t == [43] || t == [45] || t == [46, 46, 46]) = true then .ok (.sym t)
      else if (Demos.Scheme.Semantics.isDigit c || c == 43 || c == 45 || c == 46) = true then
        Demos.Scheme.Semantics.readNumeral P p t
      else if (Demos.Scheme.Semantics.isInitial c &&
          t.all Demos.Scheme.Semantics.isSubsequent) = true then
        .ok (.sym (t.map Demos.Scheme.Semantics.fold))
      else .error (.error .badToken p) := by
  subst ht
  unfold Demos.Scheme.Semantics.readAtom
  rw [hbad]
  dsimp only
  rw [ite_eq_right (show ¬ (c :: l == [46]) = true by simpa using h46)]

/-- An atom at `q` that begins with no parenthesis, no prefix, no double quote, and no `#`, and
that is no dot token: a symbol, a numeral, or the reference's error. -/
theorem step_atom {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF}
    {prog : List Datum} {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q)
    (ht : topTl K = false) {c : UInt8} {rest : List UInt8} (hb : (srcBytes src).drop q = c :: rest)
    (h40 : c ≠ 40) (h41 : c ≠ 41) (h39 : c ≠ 39) (h96 : c ≠ 96) (h44 : c ≠ 44) (h34 : c ≠ 34)
    (h35 : c ≠ 35) (hd : ¬ Demos.Scheme.Semantics.atDot (c :: rest) = true) :
    StepOk src m0 (readAtom names src M (UInt64.ofNat q))
      (ofRes K prog (tokenRes Demos.Scheme.Semantics.Numeric.fixnum q (c :: rest) c)) := by
  have hs := hc.hs
  have hH := hc.holds
  have hq := hc.lt
  have hget0 := srcGet (q := q) (by omega) hb
  unfold tokenRes
  rw [ite_eq_right (show ¬ (c == 35) = true by simpa using h35)]
  unfold readAtom
  dsimp only
  by_cases hdc : Demos.Scheme.Semantics.isDelimiter c = true
  · obtain ⟨hcI, hcN⟩ := delim_class c hdc
    have htk : Demos.Scheme.Semantics.takeToken (c :: rest) = ([], c :: rest) := by
      unfold Demos.Scheme.Semantics.takeToken; rw [ite_eq_left hdc]
    obtain ⟨he1, he2, htk'⟩ := takeToken_eq src q hs (by omega)
    rw [hb, htk] at htk'
    have hl0 := congrArg List.length (Prod.mk.inj htk').1
    rw [List.length_nil, ReadL.length_tokenBytes src he2] at hl0
    have hEq : (tokenEnd src (UInt64.ofNat q)).toNat = q := by omega
    have hE : tokenEnd src (UInt64.ofNat q) = UInt64.ofNat q := by
      have e := (UInt64.ofNat_toNat (x := tokenEnd src (UInt64.ofNat q))).symm
      rw [hEq] at e; exact e
    obtain ⟨hb1, hb2, -⟩ := firstBad_eq src q q hs le_rfl (by omega)
    rw [hE, ite_eq_right (show ¬ firstBadByte src (UInt64.ofNat q) (UInt64.ofNat q) < UInt64.ofNat q
      by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; omega), hget0, UInt64.sub_self,
      initial_byte, hcI, numStart_byte, hcN, htk]
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    have hr : Demos.Scheme.Semantics.readAtom Demos.Scheme.Semantics.Numeric.fixnum q [] =
        .error (.error .badToken q) := rfl
    dsimp only
    rw [hr]
    exact end_error hH.inv hH.live hc.regs .badToken q
  have hnd : Demos.Scheme.Semantics.isDelimiter c = false := by simpa using hdc
  obtain ⟨hqE, hEs, htk1, htk2, htE⟩ := tok_spec hs hb hnd
  generalize (tokenEnd src (UInt64.ofNat q)).toNat = en at hqE hEs htk1 htk2 htE
  have hdel : ∀ x ∈ tokenBytes src q en, Demos.Scheme.Semantics.isDelimiter x = false :=
    htk1 ▸ takeToken_nodelim _
  have hlen : (tokenBytes src q en).length = en - q := ReadL.length_tokenBytes src hEs
  rw [htk1, htk2, hlen, show q + (en - q) = en by omega, htE]
  obtain ⟨hb1, hb2, hfb⟩ := firstBad_eq src q en hs (by omega) hEs
  generalize hB : firstBadByte src (UInt64.ofNat q) (UInt64.ofNat en) = B at hb1 hb2 hfb
  have hBe : UInt64.ofNat B.toNat = B := UInt64.ofNat_toNat
  by_cases hbe : B.toNat < en
  · rw [ite_eq_left (show B < UInt64.ofNat en by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
    unfold Demos.Scheme.Semantics.readAtom
    rw [hfb, ite_eq_left hbe]
    have h := end_error (src := src) hH.inv hH.live hc.regs .badByte B.toNat
    rw [hBe] at h
    show StepOk src m0 _ (.stop (.error (.error .badByte (q + (B.toNat - q)))))
    rw [show q + (B.toNat - q) = B.toNat by omega]
    exact h
  rw [ite_eq_right (show ¬ B < UInt64.ofNat en by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega)]; exact hbe)]
  have hnone : Demos.Scheme.Semantics.firstBad (tokenBytes src q en) = none := by
    rw [hfb, ite_eq_right hbe]
  have htc : tokenBytes src q en = c :: tokenBytes src (q + 1) en := tokenBytes_cons' hb hqE
  have h46 : tokenBytes src q en ≠ [46] := by
    intro h
    apply hd
    rw [htc] at h
    obtain ⟨rfl, h2⟩ := List.cons.inj h
    have h3 : (Demos.Scheme.Semantics.takeToken rest).1 = [] := by
      have e := htk1
      rw [takeToken_cons hnd, htc] at e
      exact (List.cons.inj e).2.trans h2
    cases rest with
    | nil => rfl
    | cons d ds =>
      by_cases hd' : Demos.Scheme.Semantics.isDelimiter d = true
      · simp [Demos.Scheme.Semantics.atDot, hd']
      · rw [takeToken_cons (by simpa using hd')] at h3; cases h3
  have hsub : UInt64.ofNat en - UInt64.ofNat q = UInt64.ofNat (en - q) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]; omega),
      toNat_ofNat' (by omega), toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
  rw [hget0, hsub, initial_byte, numStart_byte, allSubsequent_eq src q en hs (by omega) hEs]
  have hg0 : (tokenBytes src q en).getD 0 0 = c := by rw [htc]; rfl
  have hgk : ∀ k, k < en - q → src.get (UInt64.ofNat q + UInt64.ofNat k) =
      ((tokenBytes src q en).getD k 0).toUInt64 := fun k hk => by
    rw [← UInt64.ofNat_add, ReadL.get_ofNat src (by omega), ReadL.getD_tokenBytes src (by omega)]
  have u43 : (c.toUInt64 == 43) = (c == 43) := toUInt64_beq c 43
  have u45 : (c.toUInt64 == 45) = (c == 45) := toUInt64_beq c 45
  have u46 : ∀ x : UInt8, (x.toUInt64 == 46) = (x == 46) := fun x => toUInt64_beq x 46
  have e1 : (UInt64.ofNat (en - q) == 1) = decide (en - q = 1) :=
    ofNat_beq' (b := 1) (by omega) (by norm_num)
  have e3 : (UInt64.ofNat (en - q) == 3) = decide (en - q = 3) :=
    ofNat_beq' (b := 3) (by omega) (by norm_num)
  have hpec : (UInt64.ofNat (en - q) == 1 && (c.toUInt64 == 43 || c.toUInt64 == 45) ||
      UInt64.ofNat (en - q) == 3 && c.toUInt64 == 46 && src.get (UInt64.ofNat q + 1) == 46 &&
        src.get (UInt64.ofNat q + 2) == 46) =
      (tokenBytes src q en == [43] || tokenBytes src q en == [45] ||
        tokenBytes src q en == [46, 46, 46]) := by
    have nb : ∀ a b : Nat, (a == b) = decide (a = b) := fun a b => by
      by_cases h : a = b <;> simp [h]
    rw [peculiar_list, hlen, hg0, e1, e3, u43, u45, u46, nb, nb]
    by_cases h3 : en - q = 3
    · have hg1 : src.get (UInt64.ofNat q + 1) = ((tokenBytes src q en).getD 1 0).toUInt64 :=
        hgk 1 (by omega)
      have hg2 : src.get (UInt64.ofNat q + 2) = ((tokenBytes src q en).getD 2 0).toUInt64 :=
        hgk 2 (by omega)
      rw [hg1, hg2, u46, u46]
    · simp [h3]
  rw [hpec]
  have hy : ((tokenBytes src q en).map Demos.Scheme.Semantics.fold).length < 2 ^ 32 := by
    rw [List.length_map, hlen]; omega
  have hcw : ∀ j, j < 2 ^ 32 → candidateWord names src 0 (UInt64.ofNat q) (UInt64.ofNat en)
      (UInt64.ofNat j) = packWord ((tokenBytes src q en).map Demos.Scheme.Semantics.fold) j :=
    fun j hj => by
      unfold candidateWord
      rw [ite_eq_right (by decide)]
      exact sourceWord_eq src q en j hs (by omega) hEs hj
  have hsym := sym_next hc ht (nm := names) (entry := 0) (p := UInt64.ofNat q)
    (e := UInt64.ofNat en) hy (fun j hj => hcw j (by omega))
    (tableCode_eq hy fun j hj => hcw j (by omega))
    (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact fold_ascii a (firstBad_none hnone a ha)) hqE hEs (by rw [List.length_map, hlen]; omega)
  rw [List.length_map, hlen] at hsym
  rw [readAtom_cases _ _ htc hnone h46]
  generalize hPc : (tokenBytes src q en == [43] || tokenBytes src q en == [45] ||
    tokenBytes src q en == [46, 46, 46]) = Pc
  generalize hIc : (Demos.Scheme.Semantics.isInitial c &&
    (tokenBytes src q en).all Demos.Scheme.Semantics.isSubsequent) = Ic
  generalize hNc : (Demos.Scheme.Semantics.isDigit c || c == 43 || c == 45 || c == 46) = Nc
  cases Pc
  · cases Nc
    · cases Ic
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact end_error hH.inv hH.live hc.regs .badToken q
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact hsym
    · cases Ic
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact numeral_step hc ht hqE hEs hdel hnone _
      · exfalso
        have hi : Demos.Scheme.Semantics.isInitial c = true := by
          rw [Bool.and_eq_true] at hIc; exact hIc.1
        rw [initial_numStart c hi] at hNc
        cases hNc
  · simp only [Bool.true_or, ↓reduceIte]
    rw [peculiar_fold hPc] at hsym
    exact hsym

end ReadM

end Demos.Scheme.Refinement
