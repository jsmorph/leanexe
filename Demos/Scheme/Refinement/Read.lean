module

public import Demos.Scheme.Refinement.Keep

@[expose] public section

/-! Reading the relations: the tags of the words, the kind that `kindAt` reads from a datum's or a
value's word, the uniqueness of a spelling and of a datum, the keyword code that `keywordOf` reads,
and the correspondence of word equality with the reference's `eqv`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Words -/

theorem fixWord_toNat (n : Int) :
    (fixWord n).toNat = ((n % 18446744073709551616).toNat * 8) % 18446744073709551616 := by
  unfold fixWord mkFix
  show (Int64.ofInt n <<< 3).toBitVec.toNat = _
  rw [Int64.toBitVec_shiftLeft]
  have : (3 : Int64).toBitVec.smod 64 = 3#64 := by decide
  rw [this, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp only [Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
  simp [Nat.shiftLeft_eq]

theorem fixWord_inj {n n' : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax)
    (h1' : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n')
    (h2' : n' ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) :
    fixWord n = fixWord n' ↔ n = n' := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [fixWord_toNat, fixWord_toNat] at this
    unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1 h1'
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2 h2'
    omega
  · rintro rfl; rfl

theorem tag_fixWord (n : Int) : fixWord n &&& 7 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, fixWord_toNat, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show _ = 0
  omega

theorem charWord_toNat (c : UInt8) : (charWord c).toNat = 8 * c.toNat + 3 := by
  unfold charWord mkChar
  have hc : c.toNat < 256 := c.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    show (3 : UInt64).toNat % 64 = 3 from rfl, show (3 : UInt64).toNat = 3 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 3) (b := 3) (by omega) c.toNat
  rw [Nat.shiftLeft_eq] at this
  omega

theorem charWord_inj {c c' : UInt8} : charWord c = charWord c' ↔ c = c' := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [charWord_toNat, charWord_toNat] at this
    exact UInt8.toNat_inj.mp (by omega)
  · rintro rfl; rfl

theorem tag_charWord (c : UInt8) : charWord c &&& 7 = 3 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, charWord_toNat, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show _ = 3
  omega

theorem mkPrim_toNat {c : UInt64} (hc : c.toNat < 2 ^ 61) : (mkPrim c).toNat = 8 * c.toNat + 4 := by
  unfold mkPrim
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl,
    show (4 : UInt64).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 3) (b := 4) (by omega) c.toNat
  rw [Nat.shiftLeft_eq] at this
  omega

theorem mkPrim_inj {c c' : UInt64} (hc : c < 1000) (hc' : c' < 1000) :
    mkPrim c = mkPrim c' ↔ c = c' := by
  have h1 : c.toNat < 1000 := hc
  have h2 : c'.toNat < 1000 := hc'
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [mkPrim_toNat (by omega), mkPrim_toNat (by omega)] at this
    exact UInt64.toNat_inj.mp (by omega)
  · rintro rfl; rfl

theorem tag_mkPrim {c : UInt64} (hc : c < 1000) : mkPrim c &&& 7 = 4 := by
  have h1 : c.toNat < 1000 := hc
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, mkPrim_toNat (by omega), show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show _ = 4
  omega

theorem tag_boolV (b : Bool) : boolV b &&& 7 = 2 := by cases b <;> decide

theorem PrimRep.lt {p : Prim} {c : UInt64} (hp : PrimRep p c) : c < 1000 := by
  obtain ⟨_, _, _, _, h⟩ := hp; exact h

theorem Obj.lt {t : Nat} {w : UInt64} {i : Nat} (h : Obj t w i) : i < 2 ^ 61 := by
  have := h.2.2.2; omega

/-! ## Kinds -/

theorem kindAt_obj (h : Array Slot) {t : Nat} {w : UInt64} {i : Nat} (ho : Obj t w i) :
    kindAt h w = kindByte (h[i]!).kind := by
  unfold kindAt; rw [ho.1, isRef_ref ho.lt, if_pos rfl, slotAt_ref h ho.lt]

theorem kindAt_of_tag (h : Array Slot) {w : UInt64} (hw : w &&& 7 ≠ 1) : kindAt h w = 0 := by
  unfold kindAt isRef
  simp [hw]

theorem kindByte_flagged (kind : UInt64) (m : Bool) (hk : kind < 256) :
    kindByte (flagged kind m) = kind := by
  have hk' : kind.toNat < 256 := hk
  unfold flagged kindByte
  cases m
  · simp only [Bool.false_eq_true, if_false]
    exact kindByte_mkKind hk (by decide) (by decide)
  · simp only [if_true]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_or, mkKind_toNat _ _ _ (by
      show kind.toNat < 65536; omega) (by decide) (by decide),
      show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show MUTABLE.toNat = 1 * 2 ^ 8 from rfl]
    simp only [show (0 : UInt64).toNat = 0 from rfl]
    rw [Nat.or_comm, lor_mul_add (by omega)]
    omega

theorem DatumRep.kindAt {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : kindAt h w = datumKind d := by
  cases hd with
  | bool b => exact kindAt_of_tag h (by rw [tag_boolV]; decide)
  | int _ _ => exact kindAt_of_tag h (by rw [tag_fixWord]; decide)
  | char _ => exact kindAt_of_tag h (by rw [tag_charWord]; decide)
  | nil => exact kindAt_of_tag h (by decide)
  | sym hs =>
    obtain ⟨i, ho, hk, _⟩ := hs
    rw [kindAt_obj h ho, hk]; exact kindByte_symbol _ (kwCode_lt _)
  | str hs _ =>
    rw [kindAt_obj h hs.1, hs.2.1]; exact kindByte_flagged _ _ (by decide)
  | pair ho hk _ _ =>
    rw [kindAt_obj h ho, hk]; exact (by decide : kindByte (mkKind K_PAIR 0 0) = K_PAIR)
  | vec hs _ => rw [kindAt_obj h hs.1, hs.2.1]; exact kindByte_flagged _ _ (by decide)

theorem ref_ne_of_tag {w : UInt64} {t i : Nat} (ho : Obj t w i) {w' : UInt64} (hw : w' &&& 7 ≠ 1) :
    w ≠ w' := by
  rintro rfl; rw [ho.1, tag_ref ho.lt] at hw; exact hw rfl

theorem DatumRep.eq_nil {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : w = NILV ↔ d = .nil := by
  cases hd with
  | bool b => cases b <;> decide
  | int _ _ =>
    refine ⟨fun e => ?_, fun e => nomatch e⟩
    have := tag_fixWord ‹Int›; rw [e] at this; exact absurd this (by decide)
  | char _ =>
    refine ⟨fun e => ?_, fun e => nomatch e⟩
    have := tag_charWord ‹UInt8›; rw [e] at this; exact absurd this (by decide)
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | sym hs =>
    obtain ⟨i, ho, _⟩ := hs
    exact ⟨fun e => absurd e (ref_ne_of_tag ho (by decide)), fun e => nomatch e⟩
  | str hs _ => exact ⟨fun e => absurd e (ref_ne_of_tag hs.1 (by decide)), fun e => nomatch e⟩
  | pair ho _ _ _ => exact ⟨fun e => absurd e (ref_ne_of_tag ho (by decide)), fun e => nomatch e⟩
  | vec hs _ => exact ⟨fun e => absurd e (ref_ne_of_tag hs.1 (by decide)), fun e => nomatch e⟩

/-! ## Spellings -/

/-- The word of up to eight bytes, the lowest first. -/
def pk (l : List UInt8) : UInt64 := l.foldr (fun b w => (w <<< 8) ||| b.toUInt64) 0

theorem pk_toNat : ∀ (l : List UInt8), l.length ≤ 8 →
    (pk l).toNat = l.foldr (fun b n => n * 256 + b.toNat) 0 ∧
      l.foldr (fun b n => n * 256 + b.toNat) 0 < 256 ^ l.length
  | [], _ => ⟨rfl, by decide⟩
  | b :: l, hl => by
    obtain ⟨e, hlt⟩ := pk_toNat l (by simp at hl; omega)
    have hb : b.toNat < 256 := b.toNat_lt
    have hlen : l.length ≤ 7 := by simp at hl; omega
    have h56 : 256 ^ l.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) hlen
    have hv : (pk l).toNat < 2 ^ 56 := by
      rw [e]; exact Nat.lt_of_lt_of_le hlt (by simpa using h56)
    refine ⟨?_, ?_⟩
    · show ((pk l <<< 8) ||| b.toUInt64).toNat = _
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl,
        UInt8.toNat_toUInt64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        lor_mul_add (by omega), e]
      rfl
    · show l.foldr _ 0 * 256 + b.toNat < 256 ^ (l.length + 1)
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hlt)
      omega

theorem pk_inj : ∀ (l l' : List UInt8), l.length = l'.length → l.length ≤ 8 → pk l = pk l' →
    l = l'
  | [], [], _, _, _ => rfl
  | b :: l, b' :: l', hlen, hl, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h1 := pk_toNat (b :: l) hl
    have h2 := pk_toNat (b' :: l') (by simp at hl ⊢; omega)
    have e := congrArg UInt64.toNat he
    rw [h1.1, h2.1] at e
    simp only [List.foldr_cons] at e
    have hb : b.toNat < 256 := b.toNat_lt
    have hb' : b'.toNat < 256 := b'.toNat_lt
    have eb : b.toNat = b'.toNat := by omega
    have el : l.foldr (fun b n => n * 256 + b.toNat) 0 = l'.foldr (fun b n => n * 256 + b.toNat) 0 :=
      by omega
    have hl7 : l.length ≤ 8 := by simp at hl; omega
    have ep : pk l = pk l' := by
      apply UInt64.toNat_inj.mp
      rw [(pk_toNat l hl7).1, (pk_toNat l' (by omega)).1, el]
    rw [UInt8.toNat_inj.mp eb, pk_inj l l' hlen hl7 ep]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem packWord_eq (bs : List UInt8) (j : Nat) : packWord bs j = pk ((bs.drop (8 * j)).take 8) :=
  rfl

/-- Two byte lists of one length whose packed words agree over enough words are equal. -/
theorem bytes_of_packWord {bs bs' : List UInt8} (hlen : bs.length = bs'.length) {W : Nat}
    (hW : bs.length ≤ 8 * W) (hp : ∀ j < W, packWord bs j = packWord bs' j) : bs = bs' := by
  apply List.ext_getElem hlen
  intro k hk hk'
  have hj : k / 8 < W := by omega
  have e := pk_inj _ _ (by simp [hlen]) (by simp) ((packWord_eq _ _).symm.trans
    ((hp _ hj).trans (packWord_eq _ _)))
  have hk8 : k % 8 < ((bs.drop (8 * (k / 8))).take 8).length := by
    simp; omega
  have := congrArg (fun l => l[k % 8]?) e
  simp only [List.getElem?_take, List.getElem?_drop] at this
  rw [if_pos (by omega), if_pos (by omega)] at this
  have hkk : 8 * (k / 8) + k % 8 = k := by omega
  rw [hkk] at this
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this
  exact Option.some.inj this

theorem ChunkList.unique {h : Array Slot} {t : Nat} {ok ok' : UInt64 → Prop} :
    ∀ {c : UInt64} {cs cs' : List Nat}, ChunkList h t ok c cs → ChunkList h t ok' c cs' →
      cs.length = cs'.length → cs = cs'
  | _, [], [], _, _, _ => rfl
  | _, i :: cs, i' :: cs', ⟨ho, _, _, hr⟩, ⟨ho', _, _, hr'⟩, hlen => by
    have e : i = i' := (ref_inj ho.lt ho'.lt).mp (ho.1.symm.trans ho'.1)
    subst e
    rw [ChunkList.unique hr hr' (by simpa using hlen)]
  | _, [], _ :: _, _, _, hlen => by simp at hlen
  | _, _ :: _, [], _, _, hlen => by simp at hlen

theorem obj_unique {t t' : Nat} {w : UInt64} {i i' : Nat} (ho : Obj t w i) (ho' : Obj t' w i') :
    i = i' := (ref_inj ho.lt ho'.lt).mp (ho.1.symm.trans ho'.1)

theorem ofNat_len_inj {n n' : Nat} (hn : n < 2 ^ 32) (hn' : n' < 2 ^ 32)
    (e : UInt64.ofNat n = UInt64.ofNat n') : n = n' := by
  have := congrArg UInt64.toNat e
  rwa [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this

/-- An immutable string's bytes are determined by its word. -/
theorem StrShape.bytes_unique {h : Array Slot} {t : Nat} {m m' : Bool} {w : UInt64} {i i' : Nat}
    {cs cs' : List Nat} {bs bs' : List UInt8} (hs : StrShape h t m w i bs.length cs)
    (hs' : StrShape h t m' w i' bs'.length cs') (hb : StrBytes h cs bs) (hb' : StrBytes h cs' bs') :
    bs = bs' := by
  obtain ⟨ho, _, ha, hn, hlen, hcl⟩ := hs
  obtain ⟨ho', _, ha', hn', hlen', hcl'⟩ := hs'
  have e := obj_unique ho ho'
  subst e
  have hl : bs.length = bs'.length := ofNat_len_inj hn hn' (ha.symm.trans ha')
  have ecs : cs = cs' := hcl.unique hcl' (by rw [hlen, hlen', hl])
  subst ecs
  refine bytes_of_packWord hl (W := 3 * cs.length) (by omega) fun j hj => ?_
  rw [← hb j hj, ← hb' j hj]

theorem SymObj.unique {h : Array Slot} {t : Nat} {w : UInt64} {s s' : Sym}
    (hs : SymObj h t w s) (hs' : SymObj h t w s') : s = s' := by
  obtain ⟨i, ho, _, j, cs, hstr, hb⟩ := hs
  obtain ⟨i', ho', _, j', cs', hstr', hb'⟩ := hs'
  have e := obj_unique ho ho'
  subst e
  exact StrShape.bytes_unique hstr hstr' hb hb'

theorem kwCode_le (s : Sym) : (kwCode s).toNat ≤ 20 := by
  unfold kwCode
  have : ((Demos.Scheme.Semantics.keywords.findIdx? (· == s)).map (· + 1)).getD 0 ≤ 20 := by
    cases h : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
    | none => simp
    | some i =>
      have := List.findIdx?_eq_some_iff_findIdx_eq.mp h
      have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
      simp only [Option.map_some, Option.getD_some]
      omega
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  exact this

theorem SymObj.keywordOf {h : Array Slot} {t : Nat} {w : UInt64} {s : Sym}
    (hs : SymObj h t w s) : keywordOf h w = kwCode s := by
  obtain ⟨i, ho, hk, _⟩ := hs
  have hkb : kindAt h w = K_SYMBOL := by
    rw [kindAt_obj h ho, hk]; exact kindByte_symbol _ (kwCode_lt _)
  have hsl : slotAt h w = h[i]! := by rw [ho.1]; exact slotAt_ref h ho.lt
  have := kwCode_le s
  unfold Demos.Scheme.Machine.keywordOf isKind subAt
  simp only [hkb, hsl, hk, beq_self_eq_true, if_true]
  exact subOf_mkKind (by decide) (by show (kwCode s).toNat < 256; omega) (by decide)

theorem kwCode_eq_zero (s : Sym) : kwCode s = 0 ↔ Demos.Scheme.Semantics.isKeyword s = false := by
  unfold kwCode Demos.Scheme.Semantics.isKeyword
  have hsome := List.findIdx?_isSome (p := (· == s)) (xs := Demos.Scheme.Semantics.keywords)
  cases h : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
  | none =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rw [h] at hsome
    rw [Bool.eq_false_iff]
    intro hc
    rw [List.contains_iff_mem] at hc
    have : Demos.Scheme.Semantics.keywords.any (· == s) = true :=
      List.any_eq_true.mpr ⟨s, hc, beq_self_eq_true s⟩
    rw [this] at hsome; exact absurd hsome (by decide)
  | some i =>
    have hi := List.findIdx?_eq_some_iff_findIdx_eq.mp h
    have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro e
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] at this
      simp at this
    · intro e
      exfalso
      rw [h] at hsome
      obtain ⟨x, hx, hxs⟩ := List.any_eq_true.mp hsome.symm
      rw [Bool.eq_false_iff] at e
      apply e
      rw [List.contains_iff_mem]
      simp only [beq_iff_eq] at hxs
      rw [← hxs]; exact hx

/-- Two symbols are one word exactly when they have one spelling. -/
theorem SymObj.eq_iff {h : Array Slot} {t : Nat} (hu : SymsUnique h t) {w w' : UInt64}
    {s s' : Sym} (hs : SymObj h t w s) (hs' : SymObj h t w' s') : w = w' ↔ s = s' := by
  constructor
  · rintro rfl; exact hs.unique hs'
  · rintro rfl
    obtain ⟨i, hi⟩ := hs
    obtain ⟨i', hi'⟩ := hs'
    have e1 := hi.1.1
    have e2 := hi'.1.1
    have hi0 : SymAt h t (ref i) i s := by rw [← e1]; exact hi
    have hi0' : SymAt h t (ref i') i' s := by rw [← e2]; exact hi'
    rw [e1, e2, hu i i' s hi0 hi0']

end Demos.Scheme.Refinement

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Values -/

/-- The tag of the word of a value. -/
def valTag : Val → UInt64
  | .bool _ | .nil | .unspecified | .undefined => 2
  | .int _ => 0
  | .char _ => 3
  | .proc _ (.prim _) => 4
  | _ => 1

theorem ValRep.class {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : w &&& 7 = valTag v ∧ kindAt h w = valKind v := by
  cases hv with
  | bool b => exact ⟨tag_boolV b, kindAt_of_tag h (by rw [tag_boolV]; decide)⟩
  | int _ _ => exact ⟨tag_fixWord _, kindAt_of_tag h (by rw [tag_fixWord]; decide)⟩
  | char _ => exact ⟨tag_charWord _, kindAt_of_tag h (by rw [tag_charWord]; decide)⟩
  | sym hs =>
    obtain ⟨i, ho, hk, _⟩ := hs
    refine ⟨by rw [ho.1]; exact tag_ref ho.lt, ?_⟩
    rw [kindAt_obj h ho, hk]; exact kindByte_symbol _ (kwCode_lt _)
  | nil => exact ⟨rfl, kindAt_of_tag h (by decide)⟩
  | unspecified => exact ⟨rfl, kindAt_of_tag h (by decide)⟩
  | undefined => exact ⟨rfl, kindAt_of_tag h (by decide)⟩
  | pair ho hk _ _ =>
    refine ⟨by rw [ho.1]; exact tag_ref ho.lt, ?_⟩
    rw [kindAt_obj h ho, hk]; show _ = K_PAIR; unfold pairKind; split <;> decide
  | vec hs _ _ =>
    refine ⟨by rw [hs.1.1]; exact tag_ref hs.1.lt, ?_⟩
    rw [kindAt_obj h hs.1, hs.2.1]; exact kindByte_flagged _ _ (by decide)
  | str hs _ _ =>
    refine ⟨by rw [hs.1.1]; exact tag_ref hs.1.lt, ?_⟩
    rw [kindAt_obj h hs.1, hs.2.1]; exact kindByte_flagged _ _ (by decide)
  | prim hp _ =>
    exact ⟨tag_mkPrim hp.lt, kindAt_of_tag h (by rw [tag_mkPrim hp.lt]; decide)⟩
  | closure ho hk _ _ _ =>
    refine ⟨by rw [ho.1]; exact tag_ref ho.lt, ?_⟩
    rw [kindAt_obj h ho, hk]; show _ = K_CLOSURE; decide
  | escape ho hk _ _ =>
    refine ⟨by rw [ho.1]; exact tag_ref ho.lt, ?_⟩
    rw [kindAt_obj h ho, hk]; show _ = K_ESCAPE; decide

theorem ValRep.kindAt {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : kindAt h w = valKind v := hv.class.2

theorem LocMap.Inj.eq {φ : LocMap} (hφ : φ.Inj) {l l' : Loc} {p : Place} (h1 : φ l = some p)
    (h2 : φ l' = some p) : l = l' := hφ l l' p h1 h2

/-- Two locations with places are equal exactly when their places are. -/
theorem LocMap.Inj.iff {φ : LocMap} (hφ : φ.Inj) {l l' : Loc} {p p' : Place} (h1 : φ l = some p)
    (h2 : φ l' = some p') : l = l' ↔ p = p' := by
  constructor
  · rintro rfl; rw [h1] at h2; exact Option.some.inj h2
  · rintro rfl; exact hφ.eq h1 h2

theorem beq_iff_of {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {a a' : α} {b b' : β}
    (h : a = a' ↔ b = b') : (a == a') = (b == b') := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h

/-- Words of different classes differ. -/
theorem ValRep.ne_of_class {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w w' : UInt64}
    {v v' : Val} (hv : ValRep φ h t T w v) (hv' : ValRep φ h t T w' v')
    (hc : valTag v ≠ valTag v' ∨ valKind v ≠ valKind v') : (w == w') = false := by
  simp only [beq_eq_false_iff_ne]
  rintro rfl
  rcases hc with hc | hc
  · exact hc (hv.class.1.symm.trans hv'.class.1)
  · exact hc (hv.class.2.symm.trans hv'.class.2)

section Same

variable {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w w' : UInt64}

theorem eqv_pair (hinj : φ.Inj) {la ld la' ld' : Loc} {m m' : Bool}
    (hv : ValRep φ h t T w (.pair la ld m)) (hv' : ValRep φ h t T w' (.pair la' ld' m')) :
    (w == w') = Demos.Scheme.Semantics.eqv (.pair la ld m) (.pair la' ld' m') := by
  cases hv with | pair ho _ ha hd => cases hv' with | pair ho' _ ha' hd' =>
  simp only [Demos.Scheme.Semantics.eqv]
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ho.1, ho'.1,
    ref_inj ho.lt ho'.lt, hinj.iff ha ha', hinj.iff hd hd']
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, _⟩; cases h1; rfl

theorem eqv_obj {i i' : Nat} {tag tag' : Loc} (hinj : φ.Inj) (ho : w = ref i) (ho' : w' = ref i')
    (hi : i < 2 ^ 61) (hi' : i' < 2 ^ 61) (htag : φ tag = some (.obj i))
    (htag' : φ tag' = some (.obj i')) : (w == w') = (tag == tag') := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ho, ho', ref_inj hi hi', hinj.iff htag htag']
  exact ⟨fun e => by rw [e], fun e => by cases e; rfl⟩

end Same

set_option linter.unusedSimpArgs false in
/-- `eq?` and `eqv?`: two words are equal exactly when the values they represent are `eqv`
(§6.2, the reference's `eqv`). -/
theorem ValRep.eqv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} (hφ : MapOk φ t)
    (hu : SymsUnique h t) {w w' : UInt64} {v v' : Val} (hv : ValRep φ h t T w v)
    (hv' : ValRep φ h t T w' v') : (w == w') = Demos.Scheme.Semantics.eqv v v' := by
  have hinj := hφ.inj
  have hv2 := hv'
  cases hv with
  | bool b =>
    cases hv' with
    | bool b' => cases b <;> cases b' <;> rfl
    | nil => cases b <;> rfl
    | unspecified => cases b <;> rfl
    | undefined => cases b <;> rfl
    | _ => exact (ValRep.ne_of_class (.bool b) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | int h1 h2 =>
    cases hv' with
    | int h1' h2' => exact beq_iff_of (fixWord_inj h1 h2 h1' h2')
    | _ => exact (ValRep.ne_of_class (.int h1 h2) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | char hc =>
    cases hv' with
    | char _ => exact beq_iff_of charWord_inj
    | _ => exact (ValRep.ne_of_class (.char hc) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | sym hs =>
    cases hv' with
    | sym hs' => exact beq_iff_of (hs.eq_iff hu hs')
    | _ => exact (ValRep.ne_of_class (.sym hs) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | nil =>
    cases hv' with
    | nil => rfl
    | bool b => cases b <;> rfl
    | unspecified => rfl
    | undefined => rfl
    | _ => exact (ValRep.ne_of_class .nil hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | unspecified =>
    cases hv' with
    | unspecified => rfl
    | bool b => cases b <;> rfl
    | nil => rfl
    | undefined => rfl
    | _ => exact (ValRep.ne_of_class .unspecified hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | undefined =>
    cases hv' with
    | undefined => rfl
    | bool b => cases b <;> rfl
    | nil => rfl
    | unspecified => rfl
    | _ => exact (ValRep.ne_of_class .undefined hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | pair ho hk ha hd =>
    cases hv' with
    | pair ho' hk' ha' hd' => exact eqv_pair (T := T) hinj (.pair ho hk ha hd) hv2
    | _ => exact (ValRep.ne_of_class (.pair ho hk ha hd) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | vec hs htag hls =>
    cases hv' with
    | vec hs' htag' _ => exact eqv_obj hinj hs.1.1 hs'.1.1 hs.1.lt hs'.1.lt htag htag'
    | _ => exact (ValRep.ne_of_class (.vec hs htag hls) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | str hs htag hls =>
    cases hv' with
    | str hs' htag' _ => exact eqv_obj hinj hs.1.1 hs'.1.1 hs.1.lt hs'.1.lt htag htag'
    | _ => exact (ValRep.ne_of_class (.str hs htag hls) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | prim hp htag =>
    cases hv' with
    | prim hp' htag' =>
      simp only [Demos.Scheme.Semantics.eqv]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, mkPrim_inj hp.lt hp'.lt, hinj.iff htag htag']
      exact ⟨fun e => by rw [e], fun e => by cases e; rfl⟩
    | closure ho' _ htag' _ _ =>
      rw [ValRep.ne_of_class (.prim hp htag) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'; cases htag'
    | escape ho' _ htag' _ =>
      rw [ValRep.ne_of_class (.prim hp htag) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'; cases htag'
    | _ => exact (ValRep.ne_of_class (.prim hp htag) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | closure ho hk htag hc he =>
    cases hv' with
    | closure ho' _ htag' _ _ =>
      simp only [Demos.Scheme.Semantics.eqv]
      exact eqv_obj hinj ho.1 ho'.1 ho.lt ho'.lt htag htag'
    | prim hp' htag' =>
      rw [ValRep.ne_of_class (.closure ho hk htag hc he) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'; cases htag'
    | escape ho' hk' htag' _ =>
      rw [ValRep.ne_of_class (.closure ho hk htag hc he) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'
      cases htag'; rw [hk] at hk'; exact absurd hk' (by decide)
    | _ => exact (ValRep.ne_of_class (.closure ho hk htag hc he) hv2
        (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl
  | escape ho hk htag hkr =>
    cases hv' with
    | escape ho' _ htag' _ =>
      simp only [Demos.Scheme.Semantics.eqv]
      exact eqv_obj hinj ho.1 ho'.1 ho.lt ho'.lt htag htag'
    | prim hp' htag' =>
      rw [ValRep.ne_of_class (.escape ho hk htag hkr) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'; cases htag'
    | closure ho' hk' htag' _ _ =>
      rw [ValRep.ne_of_class (.escape ho hk htag hkr) hv2 (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])]
      simp only [Demos.Scheme.Semantics.eqv]
      symm; rw [beq_eq_false_iff_ne]; intro e; subst e; rw [htag] at htag'
      cases htag'; rw [hk] at hk'; exact absurd hk' (by decide)
    | _ => exact (ValRep.ne_of_class (.escape ho hk htag hkr) hv2
        (by simp [valTag, valKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR, K_CLOSURE, K_ESCAPE])).trans rfl

end Demos.Scheme.Refinement
