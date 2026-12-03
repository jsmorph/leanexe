module

public import Demos.Scheme.Refinement.ReadSpec
public import Demos.Scheme.Refinement.StrNumeral

@[expose] public section

/-! The lexical functions of the machine's reader against those of the reference reader, for part
R4.  The machine scans the program's bytes `src` by offsets; the reference reads the list of the
bytes after an offset.  `srcBytes src` is the list of the program's bytes and `tokenBytes src p e`
the bytes from offset `p` before `e`.

`skipAtmosphere_eq` relates the atmosphere, `takeToken_eq` a token's end, `firstBad_eq` the first
excluded byte, `allSubsequent_eq` the test of an identifier's bytes, `sourceWord_eq` the words of
a folded spelling, and `readNumeral_eq` the value of a numeral.

The helpers in `ReadL` restate the machine's loops: `span P l`, the length of the longest prefix of
`l` whose bytes meet `P`, is where a loop that advances an offset while its byte meets a test stops
(`scan`); `wsum l n`, the bytes of `l` before `n` weighted by powers of 256, is the value of a word
of a folded spelling; and `prefixLoop`, `digitsEnd`, `magnitude`, `numeralWord`, and `numeralTail`
are the parts of `Numeric.readNumeral`, which `readNumeral_def` restates through them. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum ReadFault)

/-- The bytes of the program. -/
def srcBytes (src : LeanExe.Bytes) : List UInt8 := src.data.data.toList

/-- The bytes of the program from offset `p` before `e`. -/
def tokenBytes (src : LeanExe.Bytes) (p e : Nat) : List UInt8 := ((srcBytes src).drop p).take (e - p)

namespace ReadL

open Demos.Scheme.Semantics (fold isSubsequent isNumeralByte numeralPrefix signedValue digitsValue)
open Demos.Scheme.Semantics.Strings (isDigitR)
open Demos.Scheme.Refinement.StrNumeral (RS ES encR encE rstep HashStart magStep Sat)

/-! ## Offsets and bytes -/

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)

theorem ofNat_lt_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toNat_ofNat ha, toNat_ofNat hb]

theorem ofNat_le_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a ≤ UInt64.ofNat b ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, toNat_ofNat ha, toNat_ofNat hb]

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a == UInt64.ofNat b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rwa [toNat_ofNat ha, toNat_ofNat hb] at this
  · rintro rfl; rfl

theorem ofNat_add_one (a : Nat) : UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) :=
  (UInt64.ofNat_add a 1).symm

theorem ofNat_add_two (a : Nat) : UInt64.ofNat a + 2 = UInt64.ofNat (a + 2) :=
  (UInt64.ofNat_add a 2).symm

theorem size_toNat (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) :
    src.size.toNat = src.data.size := toNat_ofNat (by omega)

theorem length_srcBytes (src : LeanExe.Bytes) : (srcBytes src).length = src.data.size := by
  simp [srcBytes]

theorem getD_of_lt {l : List UInt8} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_of_le {l : List UInt8} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_of_drop {l : List UInt8} {k : Nat} {c : UInt8} {cs : List UInt8}
    (h : l.drop k = c :: cs) : l.getD k 0 = c := by
  have e := congrArg (fun l : List UInt8 => l[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at e
  rw [List.getD_eq_getElem?_getD, e]; rfl

/-- The machine's byte at offset `i` is the program's byte `i`, and 0 past its end. -/
theorem get_ofNat (src : LeanExe.Bytes) {i : Nat} (hi : i < 2 ^ 64) :
    src.get (UInt64.ofNat i) = ((srcBytes src).getD i 0).toUInt64 := by
  unfold LeanExe.Bytes.get
  simp only [toNat_ofNat hi]
  split
  · rename_i h
    rw [getD_of_lt (by rw [length_srcBytes]; exact h)]
    simp [srcBytes, ByteArray.getElem_eq_getElem_data]
  · rename_i h
    rw [getD_of_le (by rw [length_srcBytes]; omega)]
    rfl

theorem length_tokenBytes (src : LeanExe.Bytes) {p e : Nat} (he : e ≤ src.data.size) :
    (tokenBytes src p e).length = e - p := by
  simp only [tokenBytes, List.length_take, List.length_drop, length_srcBytes]
  omega

theorem drop_tokenBytes (src : LeanExe.Bytes) (p e k : Nat) :
    (tokenBytes src p e).drop k = tokenBytes src (p + k) e := by
  unfold tokenBytes
  rw [List.drop_take, List.drop_drop, Nat.sub_sub]

theorem getD_tokenBytes (src : LeanExe.Bytes) {p e i : Nat} (hi : p + i < e) :
    (tokenBytes src p e).getD i 0 = (srcBytes src).getD (p + i) 0 := by
  unfold tokenBytes
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega), List.getElem?_drop]

theorem tokenBytes_cons (src : LeanExe.Bytes) {p e : Nat} (hp : p < e)
    (he : e ≤ src.data.size) :
    tokenBytes src p e = (srcBytes src).getD p 0 :: tokenBytes src (p + 1) e := by
  unfold tokenBytes
  rw [List.drop_eq_getElem_cons (by rw [length_srcBytes]; omega),
    show e - p = e - (p + 1) + 1 by omega, List.take_succ_cons,
    getD_of_lt (by rw [length_srcBytes]; omega)]

theorem tokenBytes_self (src : LeanExe.Bytes) (p : Nat) : tokenBytes src p p = [] := by
  simp [tokenBytes]

/-! ## Classes of bytes -/

theorem isWhite_byte : ∀ c : UInt8, isWhite c.toUInt64 = Demos.Scheme.Semantics.isWhite c := by
  decide +kernel
theorem isDelimiter_byte : ∀ c : UInt8,
    isDelimiter c.toUInt64 = Demos.Scheme.Semantics.isDelimiter c := by
  decide +kernel
theorem isBadByte_byte : ∀ c : UInt8,
    isBadByte c.toUInt64 = Demos.Scheme.Semantics.isBadByte c := by
  decide +kernel
theorem isSubsequent_byte : ∀ c : UInt8, isSubsequentB c.toUInt64 = isSubsequent c := by
  decide +kernel
theorem beq59 : ∀ c : UInt8, (c.toUInt64 == 59) = (c == 59) := by decide +kernel
theorem bne10 : ∀ c : UInt8, (c.toUInt64 != 10) = (c != 10) := by decide +kernel
theorem white_ne59 : ∀ c : UInt8,
    Demos.Scheme.Semantics.isWhite c = true → (c == 59) = false := by
  decide +kernel
theorem numeral_byte : ∀ R ∈ [2, 8, 10, 16], ∀ c : UInt8,
    isNumeralByteB (UInt64.ofNat R) c.toUInt64 = isNumeralByte R c := by
  decide +kernel

/-! ## Scans -/

/-- The length of the longest prefix of `l` whose bytes meet `P`. -/
def span (P : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | c :: cs => if P c then span P cs + 1 else 0

theorem span_le (P : UInt8 → Bool) : ∀ l : List UInt8, span P l ≤ l.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    have := span_le P cs
    unfold span
    split <;> simp only [List.length_cons] <;> omega

theorem span_eq_length (P : UInt8 → Bool) :
    ∀ l : List UInt8, span P l = l.length ↔ l.all P = true
  | [] => by simp [span]
  | c :: cs => by
    have ih := span_eq_length P cs
    unfold span
    by_cases h : P c = true
    · rw [ite_eq_left h, List.all_cons, h, Bool.true_and, ← ih, List.length_cons]
      omega
    · rw [ite_eq_right h, List.all_cons, Bool.eq_false_iff.mpr h, Bool.false_and, List.length_cons]
      simp only [Bool.false_eq_true, iff_false]
      omega

theorem end_beq {P : UInt8 → Bool} {t : List UInt8} {p e : Nat} (he : e < 2 ^ 32) (hpe : p ≤ e)
    (ht : t.length = e - p) : (UInt64.ofNat (p + span P t) == UInt64.ofNat e) = t.all P := by
  have := span_le P t
  rw [ofNat_beq (by omega) (by omega), Bool.eq_iff_iff, beq_iff_eq, ← span_eq_length]
  omega

theorem scan_go (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) (Pm : UInt64 → Bool)
    (P : UInt8 → Bool) (hP : ∀ c : UInt8, Pm c.toUInt64 = P c) {E : Nat}
    (hE : E ≤ src.data.size) : ∀ (k p : Nat), p ≤ E → E - p ≤ k →
      LeanExe.repeatWhile.go (fun q => decide (q < UInt64.ofNat E) && Pm (src.get q))
        (fun q => q + 1) k (UInt64.ofNat p) = UInt64.ofNat (p + span P (tokenBytes src p E))
  | 0, p, hp, hk => by
    obtain rfl : p = E := by omega
    rw [tokenBytes_self]; rfl
  | k + 1, p, hp, hk => by
    rw [LeanExe.repeatWhile.go]
    by_cases hpE : p < E
    · rw [tokenBytes_cons src hpE hE, get_ofNat src (by omega), hP, span,
        decide_eq_true ((ofNat_lt_ofNat (by omega) (by omega)).mpr hpE), Bool.true_and]
      by_cases hb : P ((srcBytes src).getD p 0) = true
      · rw [ite_eq_left hb, ite_eq_left hb, ofNat_add_one,
          scan_go src hs Pm P hP hE k (p + 1) hpE (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero]
    · obtain rfl : p = E := by omega
      rw [tokenBytes_self, ite_eq_right (by simp)]
      rfl

/-- A loop that advances an offset from `p` while it is below `E` and its byte meets `Pm` stops
at `p` plus the span of the bytes before `E` that meet `P`, when `Pm` reads bytes as `P` does. -/
theorem scan (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) (Pm : UInt64 → Bool)
    (P : UInt8 → Bool) (hP : ∀ c : UInt8, Pm c.toUInt64 = P c) {p E : Nat} (hpE : p ≤ E)
    (hE : E ≤ src.data.size) :
    LeanExe.repeatWhile src.size (UInt64.ofNat p)
      (fun q => decide (q < UInt64.ofNat E) && Pm (src.get q)) (fun q => q + 1) =
      UInt64.ofNat (p + span P (tokenBytes src p E)) := by
  unfold LeanExe.repeatWhile
  rw [size_toNat src hs]
  exact scan_go src hs Pm P hP hE _ p hpE (by omega)

/-! ## Tokens -/

theorem takeToken_span : ∀ l : List UInt8,
    Demos.Scheme.Semantics.takeToken l =
      (l.take (span (fun c => !Demos.Scheme.Semantics.isDelimiter c) l),
        l.drop (span (fun c => !Demos.Scheme.Semantics.isDelimiter c) l))
  | [] => rfl
  | c :: cs => by
    rw [Demos.Scheme.Semantics.takeToken, span]
    by_cases h : Demos.Scheme.Semantics.isDelimiter c = true
    · simp [h]
    · simp [h, takeToken_span cs]

theorem tokenEnd_eq (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {p : Nat}
    (hp : p ≤ src.data.size) :
    tokenEnd src (UInt64.ofNat p) = UInt64.ofNat (p + span
      (fun c => !Demos.Scheme.Semantics.isDelimiter c) (tokenBytes src p src.data.size)) :=
  scan src hs (fun c => !isDelimiter c) _ (fun c => by simp only [isDelimiter_byte]) hp
    (Nat.le_refl _)

theorem firstBad_span : ∀ l : List UInt8,
    Demos.Scheme.Semantics.firstBad l =
      if span (fun c => !Demos.Scheme.Semantics.isBadByte c) l < l.length then
        some (span (fun c => !Demos.Scheme.Semantics.isBadByte c) l) else none
  | [] => rfl
  | c :: cs => by
    rw [Demos.Scheme.Semantics.firstBad, span]
    by_cases h : Demos.Scheme.Semantics.isBadByte c = true
    · simp [h]
    · rw [ite_eq_right h, firstBad_span cs]
      by_cases h2 : span (fun c => !Demos.Scheme.Semantics.isBadByte c) cs < cs.length
      · simp [h, h2]
      · simp [h, h2]

theorem firstBadByte_eq (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {p e : Nat}
    (hpe : p ≤ e) (he : e ≤ src.data.size) :
    firstBadByte src (UInt64.ofNat p) (UInt64.ofNat e) = UInt64.ofNat (p + span
      (fun c => !Demos.Scheme.Semantics.isBadByte c) (tokenBytes src p e)) :=
  scan src hs (fun c => !isBadByte c) _ (fun c => by simp only [isBadByte_byte]) hpe he

/-! ## The atmosphere -/

theorem skip_go (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) :
    ∀ (k p : Nat) (cm : Bool), p ≤ src.data.size → src.data.size - p ≤ k →
      let r := Demos.Scheme.Semantics.skipAtmosphere cm p ((srcBytes src).drop p)
      (LeanExe.repeatWhile.go
        (fun s : UInt64 × Bool =>
          decide (s.1 < src.size) && (s.2 || isWhite (src.get s.1) || src.get s.1 == 59))
        (fun s => if s.2 then (s.1 + 1, src.get s.1 != 10) else (s.1 + 1, src.get s.1 == 59))
        k (UInt64.ofNat p, cm)).1 = UInt64.ofNat r.1 ∧
      p ≤ r.1 ∧ r.1 ≤ src.data.size ∧ r.2 = (srcBytes src).drop r.1
  | 0, p, cm, hp, hk => by
    obtain rfl : p = src.data.size := by omega
    have hd : (srcBytes src).drop src.data.size = [] :=
      List.drop_eq_nil_of_le (by rw [length_srcBytes])
    dsimp only
    rw [hd, Demos.Scheme.Semantics.skipAtmosphere]
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, hd.symm⟩
  | k + 1, p, cm, hp, hk => by
    dsimp only
    by_cases hpN : p < src.data.size
    · obtain ⟨c, hc⟩ : ∃ c, (srcBytes src).getD p 0 = c := ⟨_, rfl⟩
      have hd : (srcBytes src).drop p = c :: (srcBytes src).drop (p + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [length_srcBytes]; exact hpN), ← hc,
          getD_of_lt (by rw [length_srcBytes]; exact hpN)]
      have hg : src.get (UInt64.ofNat p) = c.toUInt64 := by
        rw [get_ofNat src (by omega), hc]
      have hlt : decide (UInt64.ofNat p < src.size) = true :=
        decide_eq_true ((ofNat_lt_ofNat (by omega) (by omega)).mpr hpN)
      have ih := skip_go src hs k (p + 1)
      rw [LeanExe.repeatWhile.go]
      dsimp only
      rw [hg, hlt, Bool.true_and, hd, ofNat_add_one, bne10, beq59, isWhite_byte]
      cases cm with
      | true =>
        rw [ite_eq_left (by simp), ite_eq_left rfl, Demos.Scheme.Semantics.skipAtmosphere]
        obtain ⟨h1, h2, h3, h4⟩ := ih (c != 10) hpN (by omega)
        exact ⟨h1, by omega, h3, h4⟩
      | false =>
        rw [Demos.Scheme.Semantics.skipAtmosphere]
        by_cases hw : Demos.Scheme.Semantics.isWhite c = true
        · rw [ite_eq_left (by simp [hw]), ite_eq_right (by simp), ite_eq_left hw, white_ne59 c hw]
          obtain ⟨h1, h2, h3, h4⟩ := ih false hpN (by omega)
          exact ⟨h1, by omega, h3, h4⟩
        · by_cases h59 : (c == 59) = true
          · rw [ite_eq_left (by simp [h59]), ite_eq_right (by simp), ite_eq_right hw,
              ite_eq_left h59, h59]
            obtain ⟨h1, h2, h3, h4⟩ := ih true hpN (by omega)
            exact ⟨h1, by omega, h3, h4⟩
          · rw [ite_eq_right (by simp [hw, h59]), ite_eq_right hw, ite_eq_right h59]
            exact ⟨rfl, Nat.le_refl _, by omega, hd.symm⟩
    · obtain rfl : p = src.data.size := by omega
      have hd : (srcBytes src).drop src.data.size = [] :=
        List.drop_eq_nil_of_le (by rw [length_srcBytes])
      have hlt : decide (UInt64.ofNat src.data.size < src.size) = false := by
        show decide (UInt64.ofNat src.data.size < UInt64.ofNat src.data.size) = false
        simp
      rw [LeanExe.repeatWhile.go]
      dsimp only
      rw [hlt, Bool.false_and, ite_eq_right (by simp), hd, Demos.Scheme.Semantics.skipAtmosphere]
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, hd.symm⟩

/-! ## Words of a spelling -/

/-- The sum of the bytes of `l` before `n`, byte `i` weighted by `256 ^ i`. -/
def wsum (l : List UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => wsum l n + (l.getD n 0).toNat * 256 ^ n

theorem wsum_lt (l : List UInt8) : ∀ n, wsum l n < 256 ^ n
  | 0 => by simp [wsum]
  | n + 1 => by
    have ih := wsum_lt l n
    have hb : (l.getD n 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by have := (l.getD n 0).toNat_lt; omega)
    rw [wsum, Nat.pow_succ]
    omega

theorem wsum_nil : ∀ n, wsum [] n = 0
  | 0 => rfl
  | n + 1 => by rw [wsum, wsum_nil n]; simp

theorem wsum_cons (b : UInt8) (l : List UInt8) :
    ∀ n, wsum (b :: l) (n + 1) = b.toNat + 256 * wsum l n
  | 0 => by simp [wsum]
  | n + 1 => by
    rw [wsum, wsum_cons b l n, wsum, List.getD_cons_succ, Nat.pow_succ]
    have : (l.getD n 0).toNat * (256 ^ n * 256) = 256 * ((l.getD n 0).toNat * 256 ^ n) := by
      rw [Nat.mul_comm (256 ^ n), ← Nat.mul_assoc, Nat.mul_comm _ 256, Nat.mul_assoc]
    rw [this, Nat.mul_add]
    omega

theorem foldr_wsum : ∀ (l : List UInt8) (n : Nat), l.length ≤ n →
    l.foldr (fun b n => n * 256 + b.toNat) 0 = wsum l n
  | [], n, _ => (wsum_nil n).symm
  | b :: l, n + 1, h => by
    rw [List.foldr_cons, foldr_wsum l n (by simp at h; omega), wsum_cons]
    omega
  | _ :: _, 0, h => by simp at h

theorem loop_wsum (bs : List UInt8) (g : Nat → UInt64 → UInt64)
    (hg : ∀ i w, i < 8 → g i w = w ||| ((bs.getD i 0).toUInt64 <<< (8 * UInt64.ofNat i))) :
    ∀ n, n ≤ 8 → (Nat.fold n (fun i _ w => g i w) (0 : UInt64)).toNat = wsum bs n
  | 0, _ => by simp [wsum]
  | n + 1, hn => by
    rw [Nat.fold_succ]
    show (g n (Nat.fold n (fun i _ w => g i w) 0)).toNat = _
    rw [hg n _ (by omega)]
    have ih := loop_wsum bs g hg n (by omega)
    have hlt := wsum_lt bs n
    have hd := (bs.getD n 0).toNat_lt
    have h8 : (8 * UInt64.ofNat n).toNat % 64 = 8 * n := by
      rw [UInt64.toNat_mul, toNat_ofNat (by omega)]
      show 8 * n % 2 ^ 64 % 64 = 8 * n
      omega
    have hp : 2 ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]
    have hmul : (bs.getD n 0).toNat * 2 ^ (8 * n) < 2 ^ 64 := by
      have h1 : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (bs.getD n 0).toNat * 2 ^ (8 * n) ≤ 255 * 2 ^ 56 :=
        Nat.mul_le_mul (by omega) h1
      have h3 : 255 * 2 ^ 56 < 2 ^ 64 := by decide
      omega
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, h8, UInt8.toNat_toUInt64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hmul, ih, Nat.or_comm, lor_mul_add (by rw [hp]; exact hlt), wsum, hp]
    omega

theorem source_getD (src : LeanExe.Bytes) {p e j i : Nat} (he : e ≤ src.data.size)
    (hi : i < 8) :
    ((((tokenBytes src p e).map fold).drop (8 * j)).take 8).getD i 0 =
      if p + 8 * j + i < e then fold ((srcBytes src).getD (p + 8 * j + i) 0) else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, List.getElem?_drop,
    List.getElem?_map]
  by_cases h : p + 8 * j + i < e
  · rw [ite_eq_left h, List.getElem?_eq_getElem (by rw [length_tokenBytes src he]; omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [← getD_of_lt (by rw [length_tokenBytes src he]; omega), getD_tokenBytes src (by omega),
      Nat.add_assoc]
  · rw [ite_eq_right h, List.getElem?_eq_none (by rw [length_tokenBytes src he]; omega)]
    rfl

/-! ## Numerals -/

/-- The step of the machine's loop over the prefixes of a numeral, after `#` and the byte whose
folded value is `k`. -/
def preStepM (k : UInt64) (s : UInt64 × UInt64 × UInt64 × Bool) :
    UInt64 × UInt64 × UInt64 × Bool :=
  if k == 98 || k == 111 || k == 100 || k == 120 then
    if s.2.1 != 0 then (s.1, s.2.1, s.2.2.1, true)
    else (s.1 + 2, (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10
      else 16), s.2.2.1, false)
  else if k == 101 || k == 105 then
    if s.2.2.1 != 0 then (s.1, s.2.1, s.2.2.1, true)
    else (s.1 + 2, s.2.1, (if k == 101 then 1 else 2), false)
  else (s.1, s.2.1, s.2.2.1, true)

/-- The test of the machine's loop over the prefixes of a numeral that ends before `e`. -/
def preCond (src : LeanExe.Bytes) (e : UInt64) (s : UInt64 × UInt64 × UInt64 × Bool) : Bool :=
  !s.2.2.2 && s.1 + 1 < e && src.get s.1 == 35

/-- The step of the machine's loop over the prefixes of a numeral. -/
def preStepR (src : LeanExe.Bytes) (s : UInt64 × UInt64 × UInt64 × Bool) :
    UInt64 × UInt64 × UInt64 × Bool :=
  preStepM (foldByte (src.get (s.1 + 1))) s

/-- The machine's loop over the prefixes of the numeral from `p` before `e`: the offset after
them, the radix or 0, the exactness (0 for none, 1 for `#e`, 2 for `#i`), and whether they are
invalid. -/
def prefixLoop (src : LeanExe.Bytes) (p e : UInt64) : UInt64 × UInt64 × UInt64 × Bool :=
  LeanExe.repeatWhile.go (preCond src e) (preStepR src) 4 (p, 0, 0, false)

/-- The machine's loop over the digits of radix `r` from `s` before `e`. -/
def digitsEnd (src : LeanExe.Bytes) (r s e : UInt64) : UInt64 :=
  LeanExe.repeatWhile src.size s (fun i => i < e && digitValueB (src.get i) < r) fun i => i + 1

/-- The machine's magnitude of the digits of radix `r` from `s` before `e`. -/
def magnitude (src : LeanExe.Bytes) (r s e : UInt64) : UInt64 :=
  (LeanExe.repeatWhile src.size (s, (0 : UInt64)) (fun st => st.1 < e)
    fun st => (st.1 + 1, if st.2 > Numeric.LIMIT / r then Numeric.LIMIT + Numeric.LIMIT
      else st.2 * r + digitValueB (src.get st.1))).2

/-- The machine's outcome of an integer of magnitude `mag`, negative when `neg` holds. -/
def numeralWord (neg : Bool) (mag : UInt64) : UInt64 × UInt64 :=
  if neg then
    if mag ≤ Numeric.LIMIT then (0, mkFix (0 - mag.toInt64)) else (S_RESTRICTION + M_RANGE, 0)
  else if mag < Numeric.LIMIT then (0, mkFix mag.toInt64) else (S_RESTRICTION + M_RANGE, 0)

/-- The machine's outcome of the numeral from `p` before `e` after its prefixes, which end at `q`:
`s` is the offset after the sign, `r` the radix, `ex` the exactness, and `neg` whether the sign is
`-`. -/
def numeralTail (src : LeanExe.Bytes) (p e q s r ex : UInt64) (neg : Bool) : UInt64 × UInt64 :=
  if s < e && digitsEnd src r s e == e then
    if ex == 2 then (S_RESTRICTION + M_NUMBER, 0) else numeralWord neg (magnitude src r s e)
  else if allNumeral src r q e then (S_RESTRICTION + M_NUMBER, 0)
  else (S_READ + M_TOKEN, p)

theorem readNumeral_def (src : LeanExe.Bytes) (p e : UInt64) :
    Numeric.readNumeral src p e =
      if (prefixLoop src p e).2.2.2 || (prefixLoop src p e).1 ≥ e then (S_READ + M_TOKEN, p)
      else numeralTail src p e (prefixLoop src p e).1
        (if src.get (prefixLoop src p e).1 == 43 || src.get (prefixLoop src p e).1 == 45
          then (prefixLoop src p e).1 + 1 else (prefixLoop src p e).1)
        (if (prefixLoop src p e).2.1 == 0 then 10 else (prefixLoop src p e).2.1)
        (prefixLoop src p e).2.2.1 (src.get (prefixLoop src p e).1 == 45) := rfl

theorem preStepM_shift (k q r x : UInt64) (f : Bool) :
    preStepM k (q, r, x, f) = (q + (preStepM k (0, r, x, f)).1, (preStepM k (0, r, x, f)).2) := by
  unfold preStepM
  dsimp only
  generalize (k == 98 || k == 111 || k == 100 || k == 120) = A
  generalize (r != 0) = B
  generalize (k == 101 || k == 105) = C
  generalize (x != 0) = D
  cases A <;> cases B <;> cases C <;> cases D <;> simp

theorem preStepM_rstep0 : ∀ r ∈ RS, ∀ x ∈ ES, ∀ c : UInt8,
    preStepM (fold c).toUInt64 (0, encR r, encE x, false) =
      match rstep r x c with
      | some (r', x') => (2, encR r', encE x', false)
      | none => (0, encR r, encE x, true) := by
  decide +kernel

theorem preStepM_rstep {r : Option Nat} (hr : r ∈ RS) {x : Option Bool} (hx : x ∈ ES)
    (c : UInt8) (q : UInt64) :
    preStepM (fold c).toUInt64 (q, encR r, encE x, false) =
      match rstep r x c with
      | some (r', x') => (q + 2, encR r', encE x', false)
      | none => (q, encR r, encE x, true) := by
  rw [preStepM_shift, preStepM_rstep0 r hr x hx c]
  cases rstep r x c with
  | none => simp
  | some p => obtain ⟨r', x'⟩ := p; simp

/-- The number of prefixes that a radix and an exactness record. -/
def nsetOf (r : Option Nat) (x : Option Bool) : Nat :=
  (if r.isSome then 1 else 0) + (if x.isSome then 1 else 0)

theorem nsetOf_le (r : Option Nat) (x : Option Bool) : nsetOf r x ≤ 2 := by
  unfold nsetOf; split <;> split <;> omega

theorem nsetOf_step {r : Option Nat} (hr : r ∈ RS) {x : Option Bool} (hx : x ∈ ES) {c : UInt8}
    {r' : Option Nat} {x' : Option Bool} (h : rstep r x c = some (r', x')) :
    nsetOf r' x' = nsetOf r x + 1 := by
  obtain ⟨-, -, hc⟩ := StrNumeral.rstep_sets hr hx h
  rcases hc with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
  · obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp h3
    simp [nsetOf]
  · obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp h3
    simp [nsetOf]
    omega

theorem hash_iff (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {p e m : Nat} (hpe : p ≤ e)
    (he : e ≤ src.data.size) (hm : m ≤ 4) :
    (decide (UInt64.ofNat (p + m) + 1 < UInt64.ofNat e) &&
        src.get (UInt64.ofNat (p + m)) == 35) = true ↔
      HashStart ((tokenBytes src p e).drop m) := by
  rw [StrNumeral.hashStart_iff, length_tokenBytes src he, Bool.and_eq_true, decide_eq_true_eq,
    ofNat_add_one, ofNat_lt_ofNat (by omega) (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [get_ofNat src (by omega), ← getD_tokenBytes src (by omega : p + m < e),
      StrNumeral.beq35] at h2
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [get_ofNat src (by omega), ← getD_tokenBytes src (by omega : p + m < e),
      StrNumeral.beq35, h2]
    rfl

theorem go_flag (src : LeanExe.Bytes) (e : UInt64) : ∀ (k : Nat) (a b c : UInt64),
    LeanExe.repeatWhile.go (preCond src e) (preStepR src) k (a, b, c, true) = (a, b, c, true)
  | 0, _, _, _ => rfl
  | k + 1, a, b, c => by
    rw [LeanExe.repeatWhile.go, ite_eq_right (by simp [preCond])]

theorem prefix_inv (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {p e : Nat} (hpe : p ≤ e)
    (he : e ≤ src.data.size) :
    ∀ (k m : Nat) (r : Option Nat) (x : Option Bool), r ∈ RS → x ∈ ES →
      m = 2 * nsetOf r x → 3 ≤ nsetOf r x + k →
      (∃ r' x' body j, numeralPrefix r x ((tokenBytes src p e).drop m) =
          some (r'.getD 10, x', body) ∧ r' ∈ RS ∧ x' ∈ ES ∧
        LeanExe.repeatWhile.go (preCond src (UInt64.ofNat e)) (preStepR src) k
          (UInt64.ofNat (p + m), encR r, encE x, false) =
          (UInt64.ofNat (p + j), encR r', encE x', false) ∧
        j ≤ 4 ∧ (tokenBytes src p e).drop j = body) ∨
      (numeralPrefix r x ((tokenBytes src p e).drop m) = none ∧
        (LeanExe.repeatWhile.go (preCond src (UInt64.ofNat e)) (preStepR src) k
          (UInt64.ofNat (p + m), encR r, encE x, false)).2.2.2 = true)
  | 0, m, r, x, _, _, _, hk => by
    have := nsetOf_le r x
    omega
  | k + 1, m, r, x, hr, hx, hm, hk => by
    have hn2 := nsetOf_le r x
    rw [LeanExe.repeatWhile.go]
    have hcond :
        preCond src (UInt64.ofNat e) (UInt64.ofNat (p + m), encR r, encE x, false) = true ↔
          HashStart ((tokenBytes src p e).drop m) := by
      unfold preCond
      dsimp only
      rw [Bool.not_false, Bool.true_and]
      exact hash_iff src hs hpe he (by omega)
    by_cases hh : HashStart ((tokenBytes src p e).drop m)
    · rw [ite_eq_left (hcond.mpr hh)]
      obtain ⟨c, rest, hcr⟩ := hh
      have hlen := length_tokenBytes src (p := p) he
      have hm2 : m + 2 ≤ e - p := by
        have := congrArg List.length hcr
        simp at this
        omega
      have hget : src.get (UInt64.ofNat (p + m) + 1) = c.toUInt64 := by
        rw [ofNat_add_one, get_ofNat src (by omega), Nat.add_assoc,
          ← getD_tokenBytes src (by omega : p + (m + 1) < e),
          getD_of_drop (cs := rest) (by rw [← List.drop_drop, hcr]; rfl)]
      have hstep : preStepR src (UInt64.ofNat (p + m), encR r, encE x, false) =
          match rstep r x c with
          | some (r', x') => (UInt64.ofNat (p + (m + 2)), encR r', encE x', false)
          | none => (UInt64.ofNat (p + m), encR r, encE x, true) := by
        unfold preStepR
        dsimp only
        rw [hget, StrNumeral.foldByte_byte, preStepM_rstep hr hx c, ofNat_add_two, Nat.add_assoc]
      have hrest : rest = (tokenBytes src p e).drop (m + 2) := by
        rw [← List.drop_drop, hcr]; rfl
      rw [hcr, StrNumeral.numeralPrefix_hash]
      cases hrs : rstep r x c with
      | none =>
        have hs' : preStepR src (UInt64.ofNat (p + m), encR r, encE x, false) =
            (UInt64.ofNat (p + m), encR r, encE x, true) := by rw [hstep, hrs]
        rw [hs', go_flag]
        right
        exact ⟨rfl, rfl⟩
      | some q =>
        obtain ⟨r', x'⟩ := q
        have hs' : preStepR src (UInt64.ofNat (p + m), encR r, encE x, false) =
            (UInt64.ofNat (p + (m + 2)), encR r', encE x', false) := by rw [hstep, hrs]
        have hn := nsetOf_step hr hx hrs
        obtain ⟨hr', hx', -⟩ := StrNumeral.rstep_sets hr hx hrs
        rw [hs']
        simp only [Option.bind_some]
        rw [hrest]
        exact prefix_inv src hs hpe he k (m + 2) r' x' hr' hx' (by omega) (by omega)
    · rw [ite_eq_right (fun h => hh (hcond.mp h)), StrNumeral.numeralPrefix_other hh]
      left
      exact ⟨r, x, _, m, rfl, hr, hx, rfl, by omega, rfl⟩

theorem prefix_spec (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {p e : Nat} (hpe : p ≤ e)
    (he : e ≤ src.data.size) :
    (∃ r x body j, numeralPrefix none none (tokenBytes src p e) = some (r.getD 10, x, body) ∧
        r ∈ RS ∧ x ∈ ES ∧
        prefixLoop src (UInt64.ofNat p) (UInt64.ofNat e) =
          (UInt64.ofNat (p + j), encR r, encE x, false) ∧
        j ≤ 4 ∧ (tokenBytes src p e).drop j = body) ∨
      (numeralPrefix none none (tokenBytes src p e) = none ∧
        (prefixLoop src (UInt64.ofNat p) (UInt64.ofNat e)).2.2.2 = true) := by
  have h := prefix_inv src hs hpe he 4 0 none none (by simp [RS]) (by simp [ES])
    (by simp [nsetOf]) (by simp [nsetOf])
  simp only [Nat.add_zero, List.drop_zero] at h
  exact h

theorem digitsEnd_eq (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {R a e : Nat}
    (hR : R ≤ 16) (hae : a ≤ e) (he : e ≤ src.data.size) :
    digitsEnd src (UInt64.ofNat R) (UInt64.ofNat a) (UInt64.ofNat e) =
      UInt64.ofNat (a + span (isDigitR R) (tokenBytes src a e)) :=
  scan src hs (fun c => decide (digitValueB c < UInt64.ofNat R)) (isDigitR R)
    (fun c => StrNumeral.digit_byte hR c) hae he

theorem mag_go (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) (r : UInt64) {E : Nat}
    (hE : E ≤ src.data.size) : ∀ (k a : Nat) (m : UInt64), a ≤ E → E - a ≤ k →
      (LeanExe.repeatWhile.go (fun st : UInt64 × UInt64 => decide (st.1 < UInt64.ofNat E))
        (fun st => (st.1 + 1, if st.2 > Numeric.LIMIT / r then Numeric.LIMIT + Numeric.LIMIT
          else st.2 * r + digitValueB (src.get st.1))) k (UInt64.ofNat a, m)).2 =
        (tokenBytes src a E).foldl (fun m c => magStep r m c.toUInt64) m
  | 0, a, m, ha, hk => by
    obtain rfl : a = E := by omega
    rw [tokenBytes_self]; rfl
  | k + 1, a, m, ha, hk => by
    rw [LeanExe.repeatWhile.go]
    dsimp only
    by_cases haE : a < E
    · rw [ite_eq_left (decide_eq_true ((ofNat_lt_ofNat (by omega) (by omega)).mpr haE)),
        ofNat_add_one, get_ofNat src (by omega), mag_go src hs r hE k (a + 1) _ haE (by omega),
        tokenBytes_cons src haE hE, List.foldl_cons]
      rfl
    · obtain rfl : a = E := by omega
      rw [ite_eq_right (by simp), tokenBytes_self]
      rfl

theorem magnitude_eq (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) (r : UInt64)
    {a e : Nat} (hae : a ≤ e) (he : e ≤ src.data.size) :
    magnitude src r (UInt64.ofNat a) (UInt64.ofNat e) =
      (tokenBytes src a e).foldl (fun m c => magStep r m c.toUInt64) 0 := by
  unfold magnitude LeanExe.repeatWhile
  rw [size_toNat src hs]
  exact mag_go src hs r he _ a 0 hae (by omega)

theorem allNumeral_eq (src : LeanExe.Bytes) (hs : src.data.size < 2 ^ 32) {R q e : Nat}
    (hR : R ∈ [2, 8, 10, 16]) (hqe : q ≤ e) (he : e ≤ src.data.size) :
    allNumeral src (UInt64.ofNat R) (UInt64.ofNat q) (UInt64.ofNat e) =
      (tokenBytes src q e).all (isNumeralByte R) := by
  unfold allNumeral
  rw [scan src hs (isNumeralByteB (UInt64.ofNat R)) (isNumeralByte R) (numeral_byte R hR) hqe he]
  exact end_beq (by omega) hqe (length_tokenBytes src he)

theorem numeralWord_spec {mag : UInt64} {V : Nat} (hs : Sat mag V) (neg : Bool) :
    numeralWord neg mag = if neg then
        (if V ≤ 1152921504606846976 then (0, fixWord (-(V : Int)))
          else (S_RESTRICTION + M_RANGE, 0))
      else
        (if V < 1152921504606846976 then (0, fixWord (V : Int))
          else (S_RESTRICTION + M_RANGE, 0)) := by
  obtain ⟨hm, hv⟩ := hs
  have hL : Numeric.LIMIT.toNat = 1152921504606846976 := rfl
  have hle : mag ≤ Numeric.LIMIT ↔ V ≤ 1152921504606846976 := by
    rw [UInt64.le_iff_toNat_le, hL]; omega
  have hlt : mag < Numeric.LIMIT ↔ V < 1152921504606846976 := by
    rw [UInt64.lt_iff_toNat_lt, hL]; omega
  have hword : V ≤ 1152921504606846976 → mag = UInt64.ofNat V := by
    intro h
    apply UInt64.toNat_inj.mp
    rw [toNat_ofNat (by omega)]
    omega
  unfold numeralWord fixWord
  cases neg
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : V < 1152921504606846976
    · rw [ite_eq_left (hlt.mpr h), ite_eq_left h, hword (by omega), UInt64.toInt64_ofNat',
        Int64.ofInt_eq_ofNat]
    · rw [ite_eq_right (fun h' => h (hlt.mp h')), ite_eq_right h]
  · simp only [ite_true]
    by_cases h : V ≤ 1152921504606846976
    · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hword h, UInt64.toInt64_ofNat', Int64.zero_sub,
        Int64.ofInt_neg, Int64.ofInt_eq_ofNat]
    · rw [ite_eq_right (fun h' => h (hle.mp h')), ite_eq_right h]

theorem signedValue_cons (R : Nat) (ch : UInt8) (cs : List UInt8) :
    signedValue R (ch :: cs) =
      (digitsValue R (if (ch == 43 || ch == 45) = true then cs else ch :: cs)).map
        (fun (v : Nat) => if (ch == 45) = true then -(v : Int) else (v : Int)) := by
  by_cases h43 : ch = 43
  · subst h43
    show (digitsValue R cs).map Int.ofNat = _
    rw [ite_eq_left (show ((43 : UInt8) == 43 || (43 : UInt8) == 45) = true from rfl)]
    congr 1
  · by_cases h45 : ch = 45
    · subst h45
      show (digitsValue R cs).map (fun n => -Int.ofNat n) = _
      rw [ite_eq_left (show ((45 : UInt8) == 43 || (45 : UInt8) == 45) = true from rfl)]
      congr 1
    · have hs : signedValue R (ch :: cs) = (digitsValue R (ch :: cs)).map Int.ofNat := by
        unfold signedValue
        split
        · rename_i h; cases h; exact absurd rfl h43
        · rename_i h; cases h; exact absurd rfl h45
        · rfl
      have h1 : ¬ ((ch == 43 || ch == 45) = true) := by simp [h43, h45]
      have h2 : ¬ ((ch == 45) = true) := by simp [h45]
      rw [hs, ite_eq_right h1]
      congr 1
      funext v
      rw [ite_eq_right h2]
      rfl

theorem representable_iff (n : Int) :
    Demos.Scheme.Semantics.Numeric.fixnum.representable n = true ↔
      -1152921504606846976 ≤ n ∧ n ≤ 1152921504606846975 := by
  show decide (_ ∧ _) = true ↔ _
  rw [decide_eq_true_eq]
  rfl

end ReadL

/-- The machine's atmosphere from `p` ends where the reference's does, with the same rest. -/
theorem skipAtmosphere_eq (src : LeanExe.Bytes) (p : Nat) (hs : src.data.size < 2 ^ 32)
    (hp : p ≤ src.data.size) :
    let q := (skipAtmosphere src (UInt64.ofNat p)).toNat
    p ≤ q ∧ q ≤ src.data.size ∧
      Demos.Scheme.Semantics.skipAtmosphere false p ((srcBytes src).drop p) =
        (q, (srcBytes src).drop q) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := ReadL.skip_go src hs src.data.size p false hp (by omega)
  have e1 : skipAtmosphere src (UInt64.ofNat p) = UInt64.ofNat
      (Demos.Scheme.Semantics.skipAtmosphere false p ((srcBytes src).drop p)).1 := by
    rw [← h1]
    unfold skipAtmosphere LeanExe.repeatWhile
    rw [ReadL.size_toNat src hs]
  rw [e1, ReadL.toNat_ofNat (by omega)]
  refine ⟨h2, h3, ?_⟩
  rw [← h4]

/-- The machine's token from `p` ends where the reference's `takeToken` ends it. -/
theorem takeToken_eq (src : LeanExe.Bytes) (p : Nat) (hs : src.data.size < 2 ^ 32)
    (hp : p ≤ src.data.size) :
    let e := (tokenEnd src (UInt64.ofNat p)).toNat
    p ≤ e ∧ e ≤ src.data.size ∧
      Demos.Scheme.Semantics.takeToken ((srcBytes src).drop p) =
        (tokenBytes src p e, (srcBytes src).drop e) := by
  dsimp only
  have ht : tokenBytes src p src.data.size = (srcBytes src).drop p :=
    List.take_of_length_le (by rw [List.length_drop, ReadL.length_srcBytes])
  have hn := ReadL.span_le (fun c => !Demos.Scheme.Semantics.isDelimiter c) ((srcBytes src).drop p)
  rw [List.length_drop, ReadL.length_srcBytes] at hn
  rw [ReadL.tokenEnd_eq src hs hp, ht, ReadL.toNat_ofNat (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [ReadL.takeToken_span, tokenBytes, Nat.add_sub_cancel_left, List.drop_drop]

/-- The machine's first excluded byte from `p` before `e` is the reference's `firstBad` of the
token's bytes. -/
theorem firstBad_eq (src : LeanExe.Bytes) (p e : Nat) (hs : src.data.size < 2 ^ 32)
    (hpe : p ≤ e) (he : e ≤ src.data.size) :
    let b := (firstBadByte src (UInt64.ofNat p) (UInt64.ofNat e)).toNat
    p ≤ b ∧ b ≤ e ∧
      Demos.Scheme.Semantics.firstBad (tokenBytes src p e) = if b < e then some (b - p) else none := by
  dsimp only
  have hn := ReadL.span_le (fun c => !Demos.Scheme.Semantics.isBadByte c) (tokenBytes src p e)
  rw [ReadL.length_tokenBytes src he] at hn
  rw [ReadL.firstBadByte_eq src hs hpe he, ReadL.toNat_ofNat (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [ReadL.firstBad_span, ReadL.length_tokenBytes src he]
  by_cases h :
      ReadL.span (fun c => !Demos.Scheme.Semantics.isBadByte c) (tokenBytes src p e) < e - p
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The machine's test of an identifier's bytes is the reference's. -/
theorem allSubsequent_eq (src : LeanExe.Bytes) (p e : Nat) (hs : src.data.size < 2 ^ 32)
    (hpe : p ≤ e) (he : e ≤ src.data.size) :
    allSubsequent src (UInt64.ofNat p) (UInt64.ofNat e) =
      (tokenBytes src p e).all Demos.Scheme.Semantics.isSubsequent := by
  unfold allSubsequent
  rw [ReadL.scan src hs isSubsequentB Demos.Scheme.Semantics.isSubsequent ReadL.isSubsequent_byte
    hpe he]
  exact ReadL.end_beq (by omega) hpe (ReadL.length_tokenBytes src he)

/-- Word `j` of the folded bytes from `p` before `e` is word `j` of the folded token. -/
theorem sourceWord_eq (src : LeanExe.Bytes) (p e j : Nat) (hs : src.data.size < 2 ^ 32)
    (hpe : p ≤ e) (he : e ≤ src.data.size) (hj : j < 2 ^ 32) :
    sourceWord src (UInt64.ofNat p) (UInt64.ofNat e) (UInt64.ofNat j) =
      packWord ((tokenBytes src p e).map Demos.Scheme.Semantics.fold) j := by
  apply UInt64.toNat_inj.mp
  have hlen : ((((tokenBytes src p e).map Demos.Scheme.Semantics.fold).drop (8 * j)).take
      8).length ≤ 8 := by simp
  rw [packWord_eq, (pk_toNat _ hlen).1, ReadL.foldr_wsum _ 8 hlen]
  unfold sourceWord LeanExe.loop
  refine ReadL.loop_wsum _ _ ?_ 8 (Nat.le_refl _)
  intro i w hi
  dsimp only
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hq :
      UInt64.ofNat p + 8 * UInt64.ofNat j + UInt64.ofNat i = UInt64.ofNat (p + 8 * j + i) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h8, ReadL.toNat_ofNat (by omega),
      ReadL.toNat_ofNat (by omega), ReadL.toNat_ofNat (by omega), ReadL.toNat_ofNat (by omega)]
    omega
  rw [hq, ReadL.source_getD src he hi]
  by_cases h : p + 8 * j + i < e
  · rw [ite_eq_left ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mpr h), ite_eq_left h,
      ReadL.get_ofNat src (by omega), StrNumeral.foldByte_byte]
  · rw [ite_eq_right (fun h' => h ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mp h')),
      ite_eq_right h]
    simp

/-- The machine's numeral from `p` before `e`, a token without delimiters and excluded bytes,
gives the reference's `readNumeral`: the status 0 and the word of the integer, the read error of
an invalid token at its offset, or the status of the restriction. -/
theorem readNumeral_eq (src : LeanExe.Bytes) (p e : Nat) (hs : src.data.size < 2 ^ 32)
    (hpe : p < e) (he : e ≤ src.data.size)
    (hdel : ∀ c ∈ tokenBytes src p e, Demos.Scheme.Semantics.isDelimiter c = false)
    (hbad : Demos.Scheme.Semantics.firstBad (tokenBytes src p e) = none) :
    let r := Numeric.readNumeral src (UInt64.ofNat p) (UInt64.ofNat e)
    match Demos.Scheme.Semantics.readNumeral Demos.Scheme.Semantics.Numeric.fixnum p
        (tokenBytes src p e) with
    | .ok d => ∃ n, d = .int n ∧ Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n ∧
        n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax ∧ r = (0, fixWord n)
    | .error (.error err q) => err = .badToken ∧ r = (S_READ + M_TOKEN, UInt64.ofNat q)
    | .error (.restriction rr) => r.1 = S_RESTRICTION + restrEntry rr := by
  dsimp only
  rw [ReadL.readNumeral_def]
  have hlen := ReadL.length_tokenBytes src (p := p) he
  rcases ReadL.prefix_spec src hs (Nat.le_of_lt hpe) he with
    ⟨r, x, body, j, hnp, hr, hx, hpre, hj, hbody⟩ | ⟨hnp, hbad'⟩
  · rw [hpre]
    dsimp only
    obtain ⟨R, hRdef, hR, hRw⟩ : ∃ R, r.getD 10 = R ∧ R ∈ [2, 8, 10, 16] ∧
        (if StrNumeral.encR r == 0 then 10 else StrNumeral.encR r) = UInt64.ofNat R := by
      simp only [StrNumeral.RS, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide, rfl⟩
    have hR4 : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16 := by simpa using hR
    rw [hRw, Demos.Scheme.Semantics.readNumeral, hnp, hRdef]
    dsimp only
    by_cases hb : body = []
    · subst hb
      have hje : e ≤ p + j := by
        have := List.drop_eq_nil_iff.mp hbody
        omega
      rw [ite_eq_left (show ([] : List UInt8).isEmpty = true from rfl)]
      dsimp only
      refine ⟨rfl, ?_⟩
      rw [ite_eq_left (show (false || decide (UInt64.ofNat (p + j) ≥ UInt64.ofNat e)) = true by
        rw [Bool.false_or, decide_eq_true_eq]
        exact (ReadL.ofNat_le_ofNat (by omega) (by omega)).mpr hje)]
    · obtain ⟨ch, cs, rfl⟩ := List.exists_cons_of_ne_nil hb
      have hjl : j < e - p := by
        rcases Nat.lt_or_ge j (e - p) with h | h
        · exact h
        · rw [List.drop_eq_nil_of_le (by omega)] at hbody
          exact absurd hbody.symm (List.cons_ne_nil _ _)
      have hpj : p + j < e := by omega
      rw [ite_eq_right (show ¬ ((ch :: cs).isEmpty = true) by simp),
        ite_eq_right
          (show ¬ ((false || decide (UInt64.ofNat (p + j) ≥ UInt64.ofNat e)) = true) by
            rw [Bool.false_or, decide_eq_true_eq]
            exact fun h => absurd ((ReadL.ofNat_le_ofNat (by omega) (by omega)).mp h) (by omega))]
      unfold ReadL.numeralTail
      have hget : src.get (UInt64.ofNat (p + j)) = ch.toUInt64 := by
        rw [ReadL.get_ofNat src (by omega), ← ReadL.getD_tokenBytes src hpj,
          ReadL.getD_of_drop hbody]
      rw [hget, StrNumeral.beq43, StrNumeral.beq45]
      rw [ReadL.drop_tokenBytes] at hbody
      obtain ⟨a, ds, ha1, ha2, hds, hS, hsv⟩ : ∃ a ds, p + j ≤ a ∧ a ≤ e ∧
          ds = tokenBytes src a e ∧
          (if (ch == 43 || ch == 45) = true then UInt64.ofNat (p + j) + 1
            else UInt64.ofNat (p + j)) = UInt64.ofNat a ∧
          Demos.Scheme.Semantics.signedValue R (ch :: cs) =
            (Demos.Scheme.Semantics.digitsValue R ds).map
              (fun (v : Nat) => if (ch == 45) = true then -(v : Int) else (v : Int)) := by
        rw [ReadL.signedValue_cons]
        by_cases hsg : (ch == 43 || ch == 45) = true
        · rw [ite_eq_left hsg, ite_eq_left hsg, ReadL.ofNat_add_one]
          rw [ReadL.tokenBytes_cons src hpj he] at hbody
          exact ⟨p + j + 1, cs, by omega, by omega, (List.cons.inj hbody).2.symm, rfl, rfl⟩
        · rw [ite_eq_right hsg, ite_eq_right hsg]
          exact ⟨p + j, ch :: cs, Nat.le_refl _, by omega, hbody.symm, rfl, rfl⟩
      rw [hS, hsv]
      have hdlen : ds.length = e - a := by rw [hds, ReadL.length_tokenBytes src he]
      have hR16 : R ≤ 16 := by omega
      rw [ReadL.digitsEnd_eq src hs hR16 ha2 he, ← hds, ReadL.end_beq (by omega) ha2 hdlen]
      by_cases hD : (decide (UInt64.ofNat a < UInt64.ofNat e) &&
          ds.all (Demos.Scheme.Semantics.Strings.isDigitR R)) = true
      · have hD' := hD
        rw [Bool.and_eq_true, decide_eq_true_eq, ReadL.ofNat_lt_ofNat (by omega) (by omega)] at hD'
        have hne : ds ≠ [] := by
          intro h
          rw [h] at hdlen
          simp at hdlen
          omega
        have hall : ∀ c ∈ ds, Demos.Scheme.Semantics.Strings.isDigitR R c = true :=
          List.all_eq_true.mp hD'.2
        rw [StrNumeral.digitsValue_eq ds hne hall, Option.map_some, ite_eq_left hD]
        dsimp only
        have hx2 : (StrNumeral.encE x == 2) = (x == some false) := by
          simp only [StrNumeral.ES, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> rfl
        rw [hx2]
        by_cases hxf : (x == some false) = true
        · rw [ite_eq_left hxf, ite_eq_left hxf]
          rfl
        · rw [ite_eq_right hxf, ite_eq_right hxf, ReadL.magnitude_eq src hs _ ha2 he, ← hds]
          have hsat :=
            StrNumeral.magFold_sat hR4 ds hall (m := 0) (V := 0) ⟨by decide, Or.inl rfl⟩
          rw [ReadL.numeralWord_spec hsat]
          generalize ds.foldl (fun a c => a * R + Demos.Scheme.Semantics.digitValue c) 0 = V
          by_cases hneg : (ch == 45) = true
          · rw [ite_eq_left hneg, ite_eq_left hneg]
            by_cases hV : V ≤ 1152921504606846976
            · have hrep : Semantics.Numeric.fixnum.representable (-(V : Int)) = true :=
                (ReadL.representable_iff _).mpr ⟨by omega, by omega⟩
              rw [ite_eq_left hrep, ite_eq_left hV]
              exact ⟨-(V : Int), rfl, by unfold Semantics.Numeric.fixnumMin; omega,
                by unfold Semantics.Numeric.fixnumMax; omega, rfl⟩
            · have hrep : ¬ Semantics.Numeric.fixnum.representable (-(V : Int)) = true :=
                fun h => by have := (ReadL.representable_iff _).mp h; omega
              rw [ite_eq_right hrep, ite_eq_right hV]
              rfl
          · rw [ite_eq_right hneg, ite_eq_right hneg]
            by_cases hV : V < 1152921504606846976
            · have hrep : Semantics.Numeric.fixnum.representable (V : Int) = true :=
                (ReadL.representable_iff _).mpr ⟨by omega, by omega⟩
              rw [ite_eq_left hrep, ite_eq_left hV]
              exact ⟨(V : Int), rfl, by unfold Semantics.Numeric.fixnumMin; omega,
                by unfold Semantics.Numeric.fixnumMax; omega, rfl⟩
            · have hrep : ¬ Semantics.Numeric.fixnum.representable (V : Int) = true :=
                fun h => by have := (ReadL.representable_iff _).mp h; omega
              rw [ite_eq_right hrep, ite_eq_right hV]
              rfl
      · have hdv : Demos.Scheme.Semantics.digitsValue R ds = none := by
          cases h : Demos.Scheme.Semantics.digitsValue R ds with
          | none => rfl
          | some v =>
            obtain ⟨hne, hall⟩ := StrNumeral.digitsValue_digits h
            refine absurd ?_ hD
            rw [Bool.and_eq_true, decide_eq_true_eq, ReadL.ofNat_lt_ofNat (by omega) (by omega)]
            refine ⟨?_, List.all_eq_true.mpr hall⟩
            have : ds.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
            omega
        rw [hdv, Option.map_none, ite_eq_right hD]
        dsimp only
        rw [ReadL.allNumeral_eq src hs hR (by omega) he, hbody]
        by_cases hN : (ch :: cs).all (Demos.Scheme.Semantics.isNumeralByte R) = true
        · rw [ite_eq_left hN, ite_eq_left hN]
          rfl
        · rw [ite_eq_right hN, ite_eq_right hN]
          exact ⟨rfl, rfl⟩
  · rw [ite_eq_left (by rw [hbad']; rfl), Demos.Scheme.Semantics.readNumeral, hnp]
    exact ⟨rfl, rfl⟩

end Demos.Scheme.Refinement
