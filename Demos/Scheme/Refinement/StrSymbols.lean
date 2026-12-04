module

public import Demos.Scheme.Refinement.StrText
public import Demos.Scheme.Refinement.StrNumeral

@[expose] public section

/-! The conversions of symbols (§6.4) and of numbers (§6.5.6): `StrSim` for `symbol->string`,
`string->symbol`, `number->string`, and `string->number`.

`symbol->string` returns a fresh immutable copy of the symbol's spelling: `newString` with flag 0
and `copyBytes` from the spelling, which `EvalOk.freshString` relates to the reference's
`Strings.newString`.  `string->symbol` walks the chain of interned symbols and returns the symbol
whose spelling `compareStrings` finds equal to the string's bytes (`symWalk`).  For a new spelling
it allocates an immutable copy of the bytes and a symbol slot whose keyword code and top-level
value come from the table of names, as the reader's `intern` takes them.  The reference's state
does not change: a spelling without a symbol keeps its initial top-level location
(`FreshGlobals`), and the new symbol's field `b` becomes the place of that location when the table
names a procedure (`EvalOk.newSymbol`).  Kernel checks of the table state that the entry that
`stringEntry` finds is the one of `codeOfName` (`symCode_eq`), that a code from 1 to 20 is the
keyword code of its name, and that a code from 64 below 1000 is the code of a procedure of
`primNames` whose initial top-level location holds that procedure.

`number->string` and `string->number` take a radix of 2, 8, 10, or 16, which the machine's
`isRadix` and the reference's `radixArg` accept alike (`radix_spec`).  `number->string` writes the
bytes of `StrNumeral.numberBytes`, the reference's `writeIntRadix` by `StrNumeral.numberBytes_eq`,
into a fresh mutable string (`digits_loop`).  The text has at most 62 bytes, so the string's four
slots fall within the base of the cost.  `string->number` reads the string's bytes with the
lemmas of `StrText`, which `StrNumeral.stringToNumber_join` and `StrNumeral.stringToNumber_bytes`
turn into the reference's `Strings.stringToNumber` (`strNum_sim`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

namespace StrSym

/-! ## The table of names -/

/-- The predicate of `codeOfName`: an entry of a keyword or a procedure whose name is `bs`. -/
def nameMatch (bs : Sym) (e : UInt64 × String) : Bool :=
  e.1 != 0 && e.1 < 1000 && Demos.Scheme.Semantics.bytes e.2 == bs

theorem codeOfName_eq (bs : Sym) : codeOfName bs = (entries.find? (nameMatch bs)).map (·.1) :=
  rfl

/-- The entries of keywords and procedures have names of at most 32 bytes, the codes from 1 to 20
are the keyword codes of their names, and a code from 64 below 1000 names a procedure of
`primNames` whose initial top-level location holds it. -/
theorem sym_table :
    entries.all (fun e => (!(e.1 != 0 && e.1 < 1000) ||
        decide ((Demos.Scheme.Semantics.bytes e.2).length ≤ 32)) &&
      (!(1 ≤ e.1 && e.1 ≤ 20) || kwCode (Demos.Scheme.Semantics.bytes e.2) == e.1) &&
      (!(64 ≤ e.1 && e.1 < 1000) ||
        match Demos.Scheme.Semantics.initState.global (Demos.Scheme.Semantics.bytes e.2) with
        | some l => match Demos.Scheme.Semantics.initState.read l with
          | .proc tag (.prim p) => tag == Demos.Scheme.Semantics.primTag p &&
              Demos.Scheme.Semantics.primNames.contains (Demos.Scheme.Semantics.bytes e.2, p)
          | _ => false
        | none => false)) = true := by
  decide +kernel

/-- Each keyword's entry is the first of its name, with its keyword code. -/
theorem sym_keywords : Demos.Scheme.Semantics.keywords.all (fun k =>
    codeOfName k == some (kwCode k)) = true := by
  decide +kernel

/-- Each name of the initial top-level environment has a code from 64 below 1000. -/
theorem sym_globals : Demos.Scheme.Semantics.initState.globals.all (fun e =>
    match codeOfName e.1 with
    | some c => 64 ≤ c && c < 1000
    | none => false) = true := by
  decide +kernel

/-- The initial top-level locations of distinct names are distinct. -/
theorem sym_globals_nodup :
    (Demos.Scheme.Semantics.initState.globals.map Prod.snd).Nodup := by
  decide +kernel

theorem names_size : names.size = 6 * entries.length := by decide +kernel

theorem entries_length : entries.length < 1000 := by decide +kernel

theorem flatMap_get {α : Type} (f : α → List UInt64) (hf : ∀ a, (f a).length = 6) :
    ∀ (E : List α) (i k : Nat) (hi : i < E.length), k < 6 →
      (E.flatMap f)[6 * i + k]! = (f E[i])[k]!
  | [], _, _, hi, _ => absurd hi (by simp)
  | a :: E, i, k, hi, hk => by
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [show 6 * 0 + k = k by omega, List.getElem!_eq_getElem?_getD,
        List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hf]; omega)]
      rfl
    | succ i =>
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [hf]; omega), hf,
        show 6 * (i + 1) + k - 6 = 6 * i + k by omega, ← List.getElem!_eq_getElem?_getD]
      exact flatMap_get f hf E i k (by simp at hi; omega) hk

/-- Word `k` of entry `i` of the table. -/
theorem names_get {i k : Nat} (hi : i < entries.length) (hk : k < 6) :
    names[6 * i + k]! = (entryWords entries[i].1 entries[i].2)[k]! := by
  rw [← Array.getElem!_toList, names_eq]
  exact flatMap_get (fun e => entryWords e.1 e.2) (fun _ => rfl) entries i k hi hk

theorem find?_at {α : Type} {p : α → Bool} : ∀ {E : List α} {j : Nat} (hj : j < E.length),
    p E[j] = true → (∀ k (hk : k < E.length), k < j → p E[k] = false) → E.find? p = some E[j]
  | a :: E, 0, _, hp, _ => by
    simp only [List.find?_cons]
    rw [show p a = true from hp]
    rfl
  | a :: E, j + 1, hj, hp, hprev => by
    have ha : p a = false := hprev 0 (by simp) (by omega)
    simp only [List.find?_cons, ha]
    exact find?_at (by simp at hj; omega) hp
      (fun k hk hkj => hprev (k + 1) (by simp; omega) (by omega))

/-! ## Words of a string -/

/-- Byte `r` of a word under a mask of its `K` lowest bytes. -/
theorem byte_and_mask (w : UInt64) {K r : Nat} (hK : K < 8) (hr : r < 8) :
    ((w &&& (((1 : UInt64) <<< (8 * UInt64.ofNat K)) - 1)) >>> UInt64.ofNat (8 * r)) &&& 255 =
      if r < K then (w >>> UInt64.ofNat (8 * r)) &&& 255 else 0 := by
  have hK' : (UInt64.ofNat K).toNat = K := toNat_ofNat32 (by omega)
  have hs : (8 * UInt64.ofNat K).toNat = 8 * K := by
    rw [UInt64.toNat_mul, hK']; show 8 * K % 2 ^ 64 = 8 * K; omega
  have hp : ((1 : UInt64) <<< (8 * UInt64.ofNat K)).toNat = 2 ^ (8 * K) := by
    rw [UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (by omega : 8 * K < 64),
      show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hm : (((1 : UInt64) <<< (8 * UInt64.ofNat K)) - 1).toNat = 2 ^ (8 * K) - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hp]; exact Nat.one_le_two_pow),
      hp]
    rfl
  apply UInt64.toNat_inj.mp
  rw [byte_toNat _ hr, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  by_cases hrK : r < K
  · rw [ite_eq_left hrK, byte_toNat _ hr, show 2 ^ (8 * K) = 2 ^ (8 * r) * 2 ^ (8 * (K - r)) by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ (8 * (K - r)) from
        Nat.pow_dvd_pow 2 (show 8 ≤ 8 * (K - r) by omega))]
  · rw [ite_eq_right hrK, Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

/-- `stringWord` reads word `j` of the payload of a string's chunks. -/
theorem stringWord_eq {h : Array Slot} {s : UInt64} {cs : List Nat} {bs : List UInt8}
    (hr : StrRead h s cs bs) {j : Nat} (hj : j / 3 < cs.length) (hj32 : j < 2 ^ 32) :
    stringWord h s (UInt64.ofNat j) = payload h cs j := by
  have e3 : (UInt64.ofNat j / 3).toNat = j / 3 := by
    rw [UInt64.toNat_div, toNat_ofNat32 hj32]; rfl
  have hw : LeanExe.repeatWhile (UInt64.ofNat j / 3) (fb h s) (fun _ => true)
      (fun ch => fa h ch) = ref cs[j / 3]! := by
    unfold LeanExe.repeatWhile
    rw [e3, hr.first (by omega)]
    simpa using walk_chunks hr.chain (j / 3) 0 (by omega)
  have hlt : cs[j / 3]! < 2 ^ 61 := by have := hr.chain.get_lt hj; omega
  have hmod : UInt64.ofNat j % 3 = UInt64.ofNat (j % 3) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, toNat_ofNat32 hj32, toNat_ofNat32 (by omega)]; rfl
  unfold stringWord payload
  simp only [hw, hmod]
  unfold fb fc fd
  rw [slotAt_ref h hlt]
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by show j % 3 + 1 = 1; omega), e]
    rfl
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by show j % 3 + 1 = 2; omega), e]
    rfl
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by show j % 3 + 1 = 3; omega), e]
    rfl

/-- `wordOf` reads word `j` of a string's bytes with zeros after them, whatever the chunk holds
past the string's length. -/
theorem wordOf_eq {h : Array Slot} {s : UInt64} {cs : List Nat} {bs : List UInt8}
    (hr : StrRead h s cs bs) (hb : bs.length ≤ 32) {j : Nat} (hj : j < 4) :
    Strings.wordOf h s (UInt64.ofNat bs.length) (UInt64.ofNat j) = packWord bs j := by
  have hfit := hr.fits
  have hL : (UInt64.ofNat bs.length).toNat = bs.length := toNat_ofNat32 (by omega)
  have h8j : (8 * UInt64.ofNat j).toNat = 8 * j := by
    rw [UInt64.toNat_mul, toNat_ofNat32 (by omega)]; show 8 * j % 2 ^ 64 = 8 * j; omega
  have hR : ∀ r < 8, (packWord bs j >>> UInt64.ofNat (8 * r)) &&& 255 =
      (bs.getD (8 * j + r) 0).toUInt64 := fun r hr => packWord_byte bs j hr
  have hzero : ∀ r < 8, bs.length ≤ 8 * j + r →
      (packWord bs j >>> UInt64.ofNat (8 * r)) &&& 255 = 0 := by
    intro r hr hle
    rw [hR r hr, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl
  unfold Strings.wordOf
  by_cases h1 : 8 * UInt64.ofNat j ≥ UInt64.ofNat bs.length
  · rw [ite_eq_left h1]
    have hle : bs.length ≤ 8 * j := by
      rw [GE.ge, UInt64.le_iff_toNat_le, h8j, hL] at h1; exact h1
    apply word_ext
    intro r hr
    rw [hzero r hr (by omega)]
    apply UInt64.toNat_inj.mp
    rw [byte_toNat _ hr]
    simp
  · rw [ite_eq_right h1]
    have hlt : 8 * j < bs.length := by
      rw [GE.ge, UInt64.le_iff_toNat_le, h8j, hL] at h1; omega
    have hsub : UInt64.ofNat bs.length - 8 * UInt64.ofNat j = UInt64.ofNat (bs.length - 8 * j) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h8j, hL]; omega), h8j, hL,
        toNat_ofNat32 (by omega)]
    have hsw : stringWord h s (UInt64.ofNat j) = payload h cs j :=
      stringWord_eq hr (by omega) (by omega)
    have hbyte : ∀ r < 8, 8 * j + r < bs.length →
        (payload h cs j >>> UInt64.ofNat (8 * r)) &&& 255 = (bs.getD (8 * j + r) 0).toUInt64 := by
      intro r hr8 hp
      have e := chunkByte_payload h cs (8 * j + r)
      rw [show (8 * j + r) / 8 = j by omega, show (8 * j + r) % 8 = r by omega,
        hr.bytes (8 * j + r) hp] at e
      rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, getElem!_pos bs _ hp]
      rfl
    rw [hsub, hsw]
    by_cases h2 : UInt64.ofNat (bs.length - 8 * j) ≥ 8
    · rw [ite_eq_left h2]
      have h8 : 8 ≤ bs.length - 8 * j := by
        rw [GE.ge, UInt64.le_iff_toNat_le, toNat_ofNat32 (by omega)] at h2; exact h2
      apply word_ext
      intro r hr
      rw [hR r hr, hbyte r hr (by omega)]
    · rw [ite_eq_right h2]
      have hK : bs.length - 8 * j < 8 := by
        rw [GE.ge, UInt64.le_iff_toNat_le, toNat_ofNat32 (by omega)] at h2
        exact Nat.lt_of_not_le h2
      apply word_ext
      intro r hr
      rw [byte_and_mask _ hK hr]
      by_cases hrK : r < bs.length - 8 * j
      · rw [ite_eq_left hrK, hR r hr, hbyte r hr (by omega)]
      · rw [ite_eq_right hrK, hzero r hr (by omega)]

/-! ## The entry of a spelling -/

/-- The test of `stringEntry` at entry `i` against a spelling of `len` bytes whose words are `w0`
to `w3`. -/
def entryHit (len w0 w1 w2 w3 i : UInt64) : Bool :=
  names[(i * 6).toNat]! != 0 && names[(i * 6).toNat]! < 1000 && names[(i * 6 + 1).toNat]! == len &&
    names[(i * 6 + 2).toNat]! == w0 && names[(i * 6 + 3).toNat]! == w1 &&
    names[(i * 6 + 4).toNat]! == w2 && names[(i * 6 + 5).toNat]! == w3

theorem stringEntry_eq (h : Array Slot) (s len : UInt64) :
    Strings.stringEntry names h s len =
      if len > 32 then names.size.toUInt64 / 6 else
      LeanExe.repeatWhile (names.size.toUInt64 / 6) (0 : UInt64)
        (fun i => i < names.size.toUInt64 / 6 && !entryHit len (Strings.wordOf h s len 0)
          (Strings.wordOf h s len 1) (Strings.wordOf h s len 2) (Strings.wordOf h s len 3) i)
        (fun i => i + 1) := rfl

/-- The code that `stringToSymbol` takes from the table for the bytes of the string `s`. -/
def symCodeM (h : Array Slot) (s : UInt64) : UInt64 :=
  if Strings.stringEntry names h s (fa h s) < names.size.toUInt64 / 6 then
    names[(Strings.stringEntry names h s (fa h s) * 6).toNat]! else 0

/-- The keyword code of a new symbol with the code `c`. -/
def kwOf (c : UInt64) : UInt64 := if 1 ≤ c && c ≤ 20 then c else 0

/-- The initial top-level value of a new symbol with the code `c`. -/
def valueOf (c : UInt64) : UInt64 := if 64 ≤ c && c < 1000 then mkPrim c else UNBOUND

theorem entry_word0 (e : UInt64 × String) : (entryWords e.1 e.2)[0]! = e.1 := rfl
theorem entry_word1 (e : UInt64 × String) :
    (entryWords e.1 e.2)[1]! = (Demos.Scheme.Semantics.bytes e.2).length.toUInt64 := rfl
theorem entry_word2 (e : UInt64 × String) :
    (entryWords e.1 e.2)[2]! = packWord (Demos.Scheme.Semantics.bytes e.2) 0 := rfl
theorem entry_word3 (e : UInt64 × String) :
    (entryWords e.1 e.2)[3]! = packWord (Demos.Scheme.Semantics.bytes e.2) 1 := rfl
theorem entry_word4 (e : UInt64 × String) :
    (entryWords e.1 e.2)[4]! = packWord (Demos.Scheme.Semantics.bytes e.2) 2 := rfl
theorem entry_word5 (e : UInt64 × String) :
    (entryWords e.1 e.2)[5]! = packWord (Demos.Scheme.Semantics.bytes e.2) 3 := rfl

theorem entry_short {e : UInt64 × String} (he : e ∈ entries) (hc : e.1 ≠ 0) (hc' : e.1 < 1000) :
    (Demos.Scheme.Semantics.bytes e.2).length ≤ 32 := by
  have h := List.all_eq_true.mp sym_table e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rcases h.1.1 with h1 | h1
  · rcases h1 with h1 | h1
    · exact absurd (by simpa using h1) hc
    · exact absurd hc' h1
  · exact h1

/-- The machine's test of entry `j` against the bytes `bs` of at most 32 bytes is `nameMatch`. -/
theorem entry_test {bs : List UInt8} (hb : bs.length ≤ 32) {j : Nat} (hj : j < entries.length) :
    entryHit (UInt64.ofNat bs.length) (packWord bs 0) (packWord bs 1) (packWord bs 2)
      (packWord bs 3) (UInt64.ofNat j) = nameMatch bs entries[j] := by
  unfold entryHit
  have hN := entries_length
  have hix : ∀ k < 6, (UInt64.ofNat j * 6 + UInt64.ofNat k).toNat = 6 * j + k := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]
    show (j * 6 % 2 ^ 64 + k) % 2 ^ 64 = 6 * j + k
    omega
  have h0 : (UInt64.ofNat j * 6).toNat = 6 * j + 0 := by
    rw [UInt64.toNat_mul, toNat_ofNat32 (by omega)]; show j * 6 % 2 ^ 64 = 6 * j + 0; omega
  rw [h0, show UInt64.ofNat j * 6 + 1 = UInt64.ofNat j * 6 + UInt64.ofNat 1 from rfl,
    show UInt64.ofNat j * 6 + 2 = UInt64.ofNat j * 6 + UInt64.ofNat 2 from rfl,
    show UInt64.ofNat j * 6 + 3 = UInt64.ofNat j * 6 + UInt64.ofNat 3 from rfl,
    show UInt64.ofNat j * 6 + 4 = UInt64.ofNat j * 6 + UInt64.ofNat 4 from rfl,
    show UInt64.ofNat j * 6 + 5 = UInt64.ofNat j * 6 + UInt64.ofNat 5 from rfl,
    hix 1 (by omega), hix 2 (by omega), hix 3 (by omega), hix 4 (by omega), hix 5 (by omega),
    names_get hj (by omega), names_get hj (by omega), names_get hj (by omega),
    names_get hj (by omega), names_get hj (by omega), names_get hj (by omega),
    entry_word0, entry_word1, entry_word2, entry_word3, entry_word4, entry_word5]
  unfold nameMatch
  by_cases hc : (entries[j].1 != 0 && entries[j].1 < 1000) = true
  · have hshort : (Demos.Scheme.Semantics.bytes entries[j].2).length ≤ 32 := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      exact entry_short (List.getElem_mem hj) hc.1 hc.2
    rw [hc]
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨hl, h0'⟩, h1'⟩, h2'⟩, h3'⟩
      have hlen : (Demos.Scheme.Semantics.bytes entries[j].2).length = bs.length := by
        have := congrArg UInt64.toNat hl
        rwa [Nat.toUInt64_eq, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)] at this
      refine bytes_of_packWord hlen (W := 4) (by omega) fun i hi => ?_
      interval_cases i
      · exact h0'
      · exact h1'
      · exact h2'
      · exact h3'
    · intro e
      rw [e]
      exact ⟨⟨⟨⟨by rw [Nat.toUInt64_eq], rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rw [Bool.eq_false_iff.mpr hc]
    simp only [Bool.false_and]

/-- The code of the table's entry that `stringEntry` finds for the bytes of a string is that of
`codeOfName`, or 0 when no entry has that name. -/
theorem symCode_eq {h : Array Slot} {s : UInt64} {cs : List Nat} {bs : List UInt8}
    (hr : StrRead h s cs bs) : symCodeM h s = (codeOfName bs).getD 0 := by
  obtain ⟨N, hNe⟩ : ∃ N, entries.length = N := ⟨_, rfl⟩
  have hN : N < 1000 := hNe ▸ entries_length
  have hn : names.size.toUInt64 / 6 = UInt64.ofNat N := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, Nat.toUInt64_eq, names_size, hNe, toNat_ofNat32 (by omega),
      toNat_ofNat32 (by omega)]
    exact Nat.mul_div_cancel_left N (by omega)
  have hnN : (UInt64.ofNat N).toNat = N := toNat_ofNat32 (by omega)
  have hlt_iff : ∀ j, j < 2 ^ 32 → (UInt64.ofNat j < UInt64.ofNat N ↔ j < N) := fun j hj => by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat32 hj, hnN]
  unfold symCodeM
  rw [hr.len, codeOfName_eq, stringEntry_eq, hn]
  by_cases hb : bs.length ≤ 32
  · have hg : ¬ (UInt64.ofNat bs.length > 32) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat32 (by have := hr.lt; omega)]
      show ¬ (32 < bs.length); omega
    have w0 : Strings.wordOf h s (UInt64.ofNat bs.length) 0 = packWord bs 0 :=
      wordOf_eq hr hb (j := 0) (by omega)
    have w1 : Strings.wordOf h s (UInt64.ofNat bs.length) 1 = packWord bs 1 :=
      wordOf_eq hr hb (j := 1) (by omega)
    have w2 : Strings.wordOf h s (UInt64.ofNat bs.length) 2 = packWord bs 2 :=
      wordOf_eq hr hb (j := 2) (by omega)
    have w3 : Strings.wordOf h s (UInt64.ofNat bs.length) 3 = packWord bs 3 :=
      wordOf_eq hr hb (j := 3) (by omega)
    rw [ite_eq_right hg, w0, w1, w2, w3]
    let I : Nat → UInt64 → Prop := fun j i => i = UInt64.ofNat j ∧ j ≤ N ∧
      ∀ k (hk : k < entries.length), k < j → nameMatch bs entries[k] = false
    have h0 : I 0 0 := ⟨rfl, by omega, fun _ _ h => absurd h (by omega)⟩
    obtain ⟨j, hjN, ⟨hi, hjle, hprev⟩, hstop⟩ := LeanExe.Dialect.repeatWhile_steps
      (fuel := UInt64.ofNat N) (init := (0 : UInt64))
      (cond := fun i => i < UInt64.ofNat N && !entryHit (UInt64.ofNat bs.length) (packWord bs 0)
        (packWord bs 1) (packWord bs 2) (packWord bs 3) i)
      (step := fun i => i + 1) I h0
      (fun j i hj hI hc => by
        obtain ⟨hi, _, hprev⟩ := hI
        rw [hnN] at hj
        subst hi
        have hjN : j < entries.length := by omega
        rw [Bool.and_eq_true, Bool.not_eq_true', entry_test hb hjN] at hc
        refine ⟨?_, by omega, fun k hk hkj => ?_⟩
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]
          show (j + 1) % 2 ^ 64 = j + 1
          omega
        · by_cases e : k = j
          · subst e; exact hc.2
          · exact hprev k hk (by omega))
    rw [hnN] at hjN hstop
    rw [hi]
    by_cases hjl : j < N
    · have hc := hstop hjl
      have hjE : j < entries.length := by omega
      have hlt : UInt64.ofNat j < UInt64.ofNat N := (hlt_iff j (by omega)).mpr hjl
      rw [hi] at hc
      rw [Bool.and_eq_false_iff, Bool.not_eq_false', entry_test hb hjE] at hc
      have hc' : nameMatch bs entries[j] = true := by
        rcases hc with hc | hc
        · exact absurd hlt (by simpa using hc)
        · exact hc
      rw [ite_eq_left hlt, find?_at hjE hc' hprev]
      have h0 : (UInt64.ofNat j * 6).toNat = 6 * j + 0 := by
        rw [UInt64.toNat_mul, toNat_ofNat32 (by omega)]; show j * 6 % 2 ^ 64 = 6 * j + 0; omega
      rw [h0, names_get hjE (by omega), entry_word0]
      rfl
    · have hj : j = N := by omega
      rw [hj, ite_eq_right (UInt64.lt_irrefl _), List.find?_eq_none.mpr]
      · rfl
      · intro e he
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        rw [hprev k hk (by omega)]
        decide
  · have hg : UInt64.ofNat bs.length > 32 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat32 (by have := hr.lt; omega)]
      show 32 < bs.length; omega
    rw [ite_eq_left hg, ite_eq_right (UInt64.lt_irrefl _), List.find?_eq_none.mpr]
    · rfl
    · intro e he hm
      unfold nameMatch at hm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hm
      have := entry_short he hm.1.1 hm.1.2
      rw [hm.2] at this
      omega

/-- The keyword code of a new symbol is `kwCode` of its spelling. -/
theorem kwOf_eq (bs : Sym) : kwOf ((codeOfName bs).getD 0) = kwCode bs := by
  unfold kwOf
  cases hc : codeOfName bs with
  | none =>
    simp only [Option.getD_none]
    show (0 : UInt64) = kwCode bs
    by_contra hne
    have hkw : Demos.Scheme.Semantics.isKeyword bs = true := by
      cases e : Demos.Scheme.Semantics.isKeyword bs
      · exact absurd ((kwCode_eq_zero bs).mpr e) (Ne.symm hne)
      · rfl
    have hmem : bs ∈ Demos.Scheme.Semantics.keywords := by
      unfold Demos.Scheme.Semantics.isKeyword at hkw; simpa using hkw
    have := List.all_eq_true.mp sym_keywords bs hmem
    rw [hc] at this; simp at this
  | some c =>
    simp only [Option.getD_some]
    rw [codeOfName_eq] at hc
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hp := List.find?_some he
    have hmem := List.mem_of_find?_eq_some he
    unfold nameMatch at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have ht := (List.all_eq_true.mp sym_table e hmem)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    by_cases h1 : (1 ≤ e.1 && e.1 ≤ 20) = true
    · rw [ite_eq_left h1]
      rcases ht.1.2 with h | h
      · rw [h] at h1; exact absurd h1 (by decide)
      · rw [← hp.2]; exact (beq_iff_eq.mp h).symm
    · rw [ite_eq_right h1]
      by_contra hne
      have hkw : Demos.Scheme.Semantics.isKeyword bs = true := by
        cases e' : Demos.Scheme.Semantics.isKeyword bs
        · exact absurd ((kwCode_eq_zero bs).mpr e') (Ne.symm hne)
        · rfl
      have hm : bs ∈ Demos.Scheme.Semantics.keywords := by
        unfold Demos.Scheme.Semantics.isKeyword at hkw; simpa using hkw
      have := List.all_eq_true.mp sym_keywords bs hm
      rw [codeOfName_eq, he] at this
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at this
      have hle := kwCode_le bs
      have h0 : (kwCode bs).toNat ≠ 0 := fun h0 => hne (UInt64.toNat_inj.mp (by rw [h0]; rfl))
      apply h1
      rw [this]
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact ⟨by show 1 ≤ _; omega, by show _ ≤ 20; omega⟩

theorem init_global_inj {x y : Sym} {l : Loc}
    (hx : Demos.Scheme.Semantics.initState.global x = some l)
    (hy : Demos.Scheme.Semantics.initState.global y = some l) : x = y := by
  have mem : ∀ {z : Sym}, Demos.Scheme.Semantics.initState.global z = some l →
      (z, l) ∈ Demos.Scheme.Semantics.initState.globals := fun {z} hz => by
    obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp hz
    rw [e]; simp
  exact (Prod.mk.inj (List.inj_on_of_nodup_map sym_globals_nodup (mem hx) (mem hy) rfl)).1

/-- The initial top-level location of a spelling, by the code that the table gives it: a code from
64 below 1000 names a procedure that the location holds, and any other spelling has no
location. -/
theorem valueOf_spec (bs : Sym) :
    (64 ≤ (codeOfName bs).getD 0 ∧ (codeOfName bs).getD 0 < 1000 →
      ∃ l p, Demos.Scheme.Semantics.initState.global bs = some l ∧
        Demos.Scheme.Semantics.initState.read l =
          .proc (Demos.Scheme.Semantics.primTag p) (.prim p) ∧
        PrimRep p ((codeOfName bs).getD 0)) ∧
    (¬ (64 ≤ (codeOfName bs).getD 0 ∧ (codeOfName bs).getD 0 < 1000) →
      Demos.Scheme.Semantics.initState.global bs = none) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · cases hco : codeOfName bs with
    | none => rw [hco] at hc; exact absurd hc.1 (by decide)
    | some c =>
      rw [hco] at hc
      simp only [Option.getD_some] at hc ⊢
      have hco' := hco
      rw [codeOfName_eq] at hco'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hco'
      have hp := List.find?_some he
      have hmem := List.mem_of_find?_eq_some he
      unfold nameMatch at hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have ht := List.all_eq_true.mp sym_table e hmem
      simp only [Bool.and_eq_true] at ht
      replace ht := ht.2
      have h64 : (64 ≤ e.1 && e.1 < 1000) = true := by simp [hc.1, hc.2]
      rw [h64, hp.2] at ht
      simp only [Bool.not_true, Bool.false_or] at ht
      split at ht
      · rename_i l hg
        split at ht
        · rename_i tag p hrd
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ht
          exact ⟨l, p, hg, by rw [hrd, ht.1], Or.inl ⟨bs, ht.2, hco, hc.1, hc.2⟩⟩
        · simp at ht
      · simp at ht
  · cases hg : Demos.Scheme.Semantics.initState.global bs with
    | none => rfl
    | some l =>
      exfalso
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp hg
      have hmem : (bs, l) ∈ Demos.Scheme.Semantics.initState.globals := by rw [e]; simp
      have := List.all_eq_true.mp sym_globals _ hmem
      revert this
      simp only
      cases hco : codeOfName bs with
      | none => intro h; exact absurd h (by decide)
      | some c =>
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [hco] at hc
        exact hc h

/-! ## The chain of symbols -/

theorem SymList.mem {h : Array Slot} {t : Nat} : ∀ {w : UInt64} {is : List Nat},
    SymList h t w is → ∀ i ∈ is, Obj t (ref i) i ∧ kindByte (h[i]!).kind = K_SYMBOL
  | _, [], _, _, hi => absurd hi List.not_mem_nil
  | _, j :: is, ⟨ho, hk, hl⟩, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨⟨rfl, ho.2⟩, hk⟩
    · exact SymList.mem hl i hi

/-- The walk of `stringToSymbol` along the chain of interned symbols. -/
def symFind (m : Machine) (w : UInt64) : UInt64 :=
  LeanExe.repeatWhile m.cap m.syms
    (fun y => y != NONE && Strings.compareStrings m.heap (fa m.heap y) w false != 1)
    (fun y => fc m.heap y)

/-- The walk stops at the symbol whose spelling is the bytes `bs` of the string `w`, or at `NONE`
when no symbol has that spelling. -/
theorem symWalk {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {w : UInt64} {cs : List Nat} {bs : List UInt8} (hr : StrRead m.heap w cs bs) :
    (symFind m w ≠ NONE ∧ SymObj m.heap m.top.toNat (symFind m w) bs) ∨
      (symFind m w = NONE ∧ ∀ i, ¬ SymAt m.heap m.top.toNat (ref i) i bs) := by
  obtain ⟨is, hl, hnd, hall⟩ := he.chain
  have hmem := SymList.mem hl
  have hinv := he.inv
  have hlen : is.length ≤ m.top.toNat - 1 := by
    have hsub : is ⊆ List.range' 1 (m.top.toNat - 1) := by
      intro i hi
      obtain ⟨ho, _⟩ := hmem i hi
      have h1 := ho.2.1; have h2 := ho.2.2.1
      rw [List.mem_range']
      exact ⟨i - 1, by omega, by omega⟩
    have := (hnd.subperm hsub).length_le
    rwa [List.length_range'] at this
  have htc := hinv.top_le
  have hcmp : ∀ i x, SymAt m.heap m.top.toNat (ref i) i x →
      (Strings.compareStrings m.heap (fa m.heap (ref i)) w false = 1 ↔ x = bs) := by
    intro i x hx
    obtain ⟨_, _, _, hrx, _⟩ := hx.strRead
    have ho := hx.1
    rw [show fa m.heap (ref i) = (m.heap[i]!).a by
      unfold fa; rw [slotAt_ref _ (by have := ho.2.2.2; omega)]]
    exact compareStrings_one_iff hrx hr
  let I : Nat → UInt64 → Prop := fun j y => j ≤ is.length ∧
    SymList m.heap m.top.toNat y (is.drop j) ∧
    ∀ k (hk : k < is.length), k < j → ¬ SymAt m.heap m.top.toNat (ref is[k]) is[k] bs
  have h0 : I 0 m.syms := ⟨by omega, by simpa using hl, fun _ _ h => absurd h (by omega)⟩
  have hstep : ∀ j y, j < m.cap.toNat → I j y →
      (y != NONE && Strings.compareStrings m.heap (fa m.heap y) w false != 1) = true →
      I (j + 1) (fc m.heap y) := by
    intro j y _ hI hc
    obtain ⟨hj, hsl, hprev⟩ := hI
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have hjl : j < is.length := by
      by_contra hn
      rw [List.drop_eq_nil_of_le (by omega)] at hsl
      exact hc.1 hsl
    rw [List.drop_eq_getElem_cons hjl] at hsl
    obtain ⟨ho, _, hrest⟩ := hsl
    have hfc : fc m.heap y = (m.heap[is[j]]!).c := by
      unfold fc; rw [ho.1, slotAt_ref _ (by have := ho.2.2.2; omega)]
    refine ⟨by omega, by rw [hfc]; exact hrest, fun k hk hkj hs => ?_⟩
    by_cases e : k = j
    · subst e
      exact hc.2 (by rw [ho.1]; exact (hcmp _ _ hs).mpr rfl)
    · exact hprev k hk (by omega) hs
  have hstop : ∀ y, I m.cap.toNat y →
      (y != NONE && Strings.compareStrings m.heap (fa m.heap y) w false != 1) = false := by
    intro y hI
    obtain ⟨hj, hsl, _⟩ := hI
    rw [List.drop_eq_nil_of_le (by omega)] at hsl
    have hy : y = NONE := hsl
    rw [hy]; rfl
  obtain ⟨j, _, ⟨_, hsl, hprev⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop
    (fuel := m.cap) (init := m.syms)
    (cond := fun y => y != NONE && Strings.compareStrings m.heap (fa m.heap y) w false != 1)
    (step := fun y => fc m.heap y) I h0 hstep hstop
  unfold symFind
  cases hd : is.drop j with
  | nil =>
    rw [hd] at hsl
    have hjl : is.length ≤ j := List.drop_eq_nil_iff.mp hd
    refine Or.inr ⟨hsl, fun i hi => ?_⟩
    have hkb : kindByte (m.heap[i]!).kind = K_SYMBOL := hi.2.1.kindByte
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (hall i hi.1.2.1 hi.1.2.2.1 hkb)
    exact hprev k hk (by omega) (by rw [e]; exact hi)
  | cons i rest =>
    rw [hd] at hsl
    obtain ⟨ho, hkb, _⟩ := hsl
    have hne : LeanExe.repeatWhile m.cap m.syms
        (fun y => y != NONE && Strings.compareStrings m.heap (fa m.heap y) w false != 1)
        (fun y => fc m.heap y) ≠ NONE := by
      rw [ho.1]; intro e
      have := ref_eq_none (by have := ho.2.2.2; omega) e.symm
      have := ho.2.1; omega
    have hc1 : Strings.compareStrings m.heap (fa m.heap (ref i)) w false = 1 := by
      rw [← ho.1]
      simpa [bne_iff_ne.mpr hne] using hcond
    obtain ⟨x, hx, -⟩ := he.symsWf i ho.2.1 ho.2.2.1 hkb
    have hxb := (hcmp i x hx).mp hc1
    subst hxb
    exact Or.inl ⟨hne, ⟨i, by rw [ho.1]; exact hx⟩⟩

/-! ## A new symbol -/

/-- The machine after `stringToSymbol` allocates in `M` a new symbol whose spelling is the string
`sp` and whose code in the table is `c`, and returns it. -/
def newSym (M : Machine) (sp c : UInt64) : Machine :=
  let M3 := allocSlot M (mkKind K_SYMBOL (kwOf c) 0) sp (valueOf c) M.syms 0
  { M3 with syms := M3.val, val := M3.val, mode := RETURN }

theorem newSym_eq {M : Machine} (hM : Inv M) (h : 0 < room M) (sp c : UInt64) :
    newSym M sp c = { M with
      heap := M.heap.set! (Fresh M 0) (Slot.mk (mkKind K_SYMBOL (kwOf c) 0) sp (valueOf c) M.syms 0)
      top := allocTop M, free := allocFree M, nfree := allocNfree M, val := ref (Fresh M 0),
      syms := ref (Fresh M 0), mode := RETURN } := by
  unfold newSym; rw [allocSlot_ok hM h]

/-- A machine that keeps the outcome out of space through the allocation of a symbol. -/
theorem newSym_space {M : Machine} (hs : M.status = S_SPACE) (sp c : UInt64) :
    (newSym M sp c).status = S_SPACE ∧ EvalRegs M (newSym M sp c) := by
  unfold newSym allocSlot
  split
  · exact ⟨hs, rfl, rfl, rfl, rfl⟩
  · rw [fail_of_status (by rw [hs]; decide)]; split <;> exact ⟨hs, rfl, rfl, rfl, rfl⟩

/-- The symbols of an extension of the arena are those before it. -/
theorem Ext.symAt_back {φ : LocMap} {T : TopRel} {m M : Machine} {s : State}
    (he : EvalOk φ T m s) (hx : Ext m M) {i : Nat} {x : Sym}
    (hs : SymAt M.heap M.top.toNat (ref i) i x) : SymAt m.heap m.top.toNat (ref i) i x := by
  have hkb : kindByte (M.heap[i]!).kind = K_SYMBOL := hs.2.1.kindByte
  have hu : Used m.heap m.top.toNat i := by
    by_contra hn; exact hx.noSym i ⟨hn, hs.used⟩ hkb
  rw [hx.agree i hu] at hkb
  obtain ⟨x', hx', -⟩ := he.symsWf i hu.1 hu.2.1 hkb
  have : x' = x := SymObj.unique ⟨i, hx'.keep (hx.keep φ) hx.top⟩ ⟨i, hs⟩
  rw [← this]; exact hx'

/-- A kind word whose kind is below 256 lacks the flag `ASSIGNED`. -/
theorem mkKind_and_assigned {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    mkKind k s n &&& ASSIGNED = 0 := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs]
  show (k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296) &&& 2 ^ 10 = 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : 10 = j
  · subst hj
    simp only [decide_true, Bool.and_true, Nat.zero_testBit]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega
  · simp [hj]

/-- The invariants of evaluation after a new symbol at the slot of the next allocation from `M`,
whose spelling is new and whose kind word lacks the flag `ASSIGNED`, given the map `φ'` of the new
symbol's top-level location, if it has one. -/
theorem EvalOk.newSymbol_of {φ φ' : LocMap} {T : TopRel} {M N : Machine} {s : State}
    (he : EvalOk φ T M s) {bs : List UInt8} (hasc : ∀ b ∈ bs, b < 128)
    (hno : ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i bs)
    (hinv : Inv N) (hlive : N.status = 0) (hal : Allocs M N 1)
    (hkind : (N.heap[Fresh M 0]!).kind = mkKind K_SYMBOL (kwCode bs) 0)
    (hc : (N.heap[Fresh M 0]!).c = M.syms) (hsyms : N.syms = ref (Fresh M 0))
    (hnew : SymAt N.heap N.top.toNat (ref (Fresh M 0)) (Fresh M 0) bs)
    (hmap : MapOk φ' N.heap N.top.toNat) (hsub : φ.Sub φ')
    (hstore : StoreRep φ' N.heap N.top.toNat T s)
    (hgl : ((N.heap[Fresh M 0]!).b = UNBOUND ∧ s.global bs = none ∧
        ∀ l, φ' l ≠ some (.field (Fresh M 0) 1)) ∨
      ∃ l, s.global bs = some l ∧ φ' l = some (.field (Fresh M 0) 1))
    (hφ' : ∀ l p, φ' l = some p → φ l = none →
      p = .field (Fresh M 0) 1 ∧ s.global bs = some l) :
    EvalOk φ' T N s := by
  have hm := he.inv
  have hk : ∀ ψ, Keep ψ M.heap M.top.toNat N.heap := fun ψ =>
    keep_of_agree ψ fun i hi => hal.used hm hi
  have hcases : ∀ i, i < N.top.toNat → i ≠ Fresh M 0 →
      i < M.top.toNat ∧ N.heap[i]! = M.heap[i]! := by
    intro i hi hiu
    have hne : ∀ q < 1, i ≠ Fresh M q := fun q hq => by rw [show q = 0 by omega]; exact hiu
    refine ⟨?_, hal.same i hne⟩
    by_contra hge
    obtain ⟨q, hq, e⟩ := hal.above i (by omega) hi
    exact hne q hq e
  have hold : ∀ i x, SymAt N.heap N.top.toNat (ref i) i x → i ≠ Fresh M 0 →
      SymAt M.heap M.top.toNat (ref i) i x := by
    intro i x hx hiu
    obtain ⟨hit, hag⟩ := hcases i hx.1.2.2.1 hiu
    have hkb' : kindByte (M.heap[i]!).kind = K_SYMBOL := by rw [← hag]; exact hx.2.1.kindByte
    obtain ⟨x', hx', -⟩ := he.symsWf i hx.1.2.1 hit hkb'
    have : x' = x := SymObj.unique ⟨i, hx'.keep (hk (fun _ => none)) hal.top⟩ ⟨i, hx⟩
    rw [← this]; exact hx'
  have hspell : ∀ x, SymAt N.heap N.top.toNat (ref (Fresh M 0)) (Fresh M 0) x → x = bs :=
    fun x hx => SymObj.unique ⟨_, hx⟩ ⟨_, hnew⟩
  have hkbu : kindByte (N.heap[Fresh M 0]!).kind = K_SYMBOL := hnew.2.1.kindByte
  have hfbs := he.fresh bs hno
  have huM : ¬ Used M.heap M.top.toNat (Fresh M 0) := fresh_not_used hm 0
  refine ⟨hinv, hlive, hmap, hstore, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    by_cases hiu : i = Fresh M 0
    · rw [hiu] at hx ⊢
      rw [hspell x hx]
      exact hgl
    · have hx' := hold i x hx hiu
      obtain ⟨-, hag⟩ := hcases i hx.1.2.2.1 hiu
      rcases he.globals i x hx' with ⟨hb, hn, hno'⟩ | ⟨l, hl, hp⟩
      · refine Or.inl ⟨by rw [hag]; exact hb, hn, fun l e => ?_⟩
        cases e' : φ l with
        | none =>
          have := (hφ' l _ e e').1
          simp only [Place.field.injEq] at this
          exact hiu this.1
        | some q =>
          rw [hsub l q e'] at e
          cases e
          exact hno' l e'
      · exact Or.inr ⟨l, hl, hsub l _ hp⟩
  · intro a b x ha hb
    by_cases hau : a = Fresh M 0 <;> by_cases hbu : b = Fresh M 0
    · rw [hau, hbu]
    · rw [hau] at ha
      rw [hspell x ha] at hb
      exact absurd (hold b bs hb hbu) (hno b)
    · rw [hbu] at hb
      rw [hspell x hb] at ha
      exact absurd (hold a bs ha hau) (hno a)
    · exact he.syms a b x (hold a x ha hau) (hold b x hb hbu)
  · intro i h1 hi hkb
    by_cases hiu : i = Fresh M 0
    · rw [hiu]; exact ⟨bs, hnew, hasc⟩
    · obtain ⟨hit, hag⟩ := hcases i hi hiu
      rw [hag] at hkb
      obtain ⟨x, hx, hb⟩ := he.symsWf i h1 hit hkb
      exact ⟨x, hx.keep (hk (fun _ => none)) hal.top, hb⟩
  · rw [hsyms]
    obtain ⟨is, hl, hnd, hall⟩ := he.chain
    have hmem := SymList.mem hl
    refine ⟨Fresh M 0 :: is,
      ⟨hnew.1, hkbu, by rw [hc]; exact hl.keep (hk (fun _ => none)) hal.top is⟩,
      List.nodup_cons.mpr ⟨fun hm' => huM (by
        obtain ⟨ho, hkb⟩ := hmem _ hm'
        exact ho.used (by rw [hkb]; decide)), hnd⟩, fun i h1 h2 hkb => ?_⟩
    by_cases hiu : i = Fresh M 0
    · rw [hiu]; exact List.mem_cons_self
    · obtain ⟨hit, hag⟩ := hcases i h2 hiu
      rw [hag] at hkb
      exact List.mem_cons_of_mem _ (hall i h1 hit hkb)
  · intro x hx
    have hx0 : ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i x := fun i hi =>
      hx i (hi.keep (hk (fun _ => none)) hal.top)
    have hxb : x ≠ bs := by rintro rfl; exact hx _ hnew
    obtain ⟨hg0, hr0⟩ := he.fresh x hx0
    refine ⟨hg0, fun l hl => ⟨?_, (hr0 l hl).2⟩⟩
    cases e : φ' l with
    | none => rfl
    | some p =>
      obtain ⟨_, hgb⟩ := hφ' l p e (hr0 l hl).1
      exact absurd (init_global_inj (hg0 ▸ hl) (hfbs.1 ▸ hgb)) hxb
  · refine he.links.back (fun c hc => (hk (fun _ => none)).used hc hal.top) fun i c _ hi hli => ?_
    by_cases hiu : i = Fresh M 0
    · rw [hiu] at hli
      rcases hli with ⟨hk1 | hk1, _⟩ | ⟨hk1, _⟩ <;> rw [hkbu] at hk1 <;>
        exact absurd hk1 (by decide)
    · obtain ⟨hit, hag⟩ := hcases i hi hiu
      exact ⟨hit, (LinksTo.congr hag).mp hli⟩
  · intro i x hx ha
    by_cases hiu : i = Fresh M 0
    · rw [hiu] at hx
      rw [hspell x hx]
      exact ⟨hfbs.1, fun l hl => (hfbs.2 l hl).2⟩
    · obtain ⟨-, hag⟩ := hcases i hx.1.2.2.1 hiu
      rw [hag] at ha
      exact he.unassigned i x (hold i x hx hiu) ha

/-- A new symbol whose spelling `bs` no symbol has, with the keyword code and the top-level value
that the table gives the spelling: the invariants of evaluation hold with the spelling's initial
top-level location, if it has one, at the new symbol's field `b`. -/
theorem EvalOk.newSymbol {φ : LocMap} {T : TopRel} {M : Machine} {s : State}
    (he : EvalOk φ T M s) (h : 0 < room M) {j : Nat} {cs : List Nat} {bs : List UInt8}
    (hsp : StrShape M.heap M.top.toNat false (ref j) j bs.length cs) (hsb : StrBytes M.heap cs bs)
    (hasc : ∀ b ∈ bs, b < 128) (hno : ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i bs)
    (hT : T.Stable) :
    ∃ φ', Grows φ φ' M.heap M.top.toNat ∧
      EvalOk φ' T (newSym M (ref j) ((codeOfName bs).getD 0)) s ∧
      Allocs M (newSym M (ref j) ((codeOfName bs).getD 0)) 1 ∧
      SymAt (newSym M (ref j) ((codeOfName bs).getD 0)).heap
        (newSym M (ref j) ((codeOfName bs).getD 0)).top.toNat (ref (Fresh M 0)) (Fresh M 0) bs := by
  have hm := he.inv
  have hkw : kwOf ((codeOfName bs).getD 0) = kwCode bs := kwOf_eq bs
  have hmk : mkKind K_SYMBOL (kwOf ((codeOfName bs).getD 0)) 0 &&& MARKED = 0 :=
    mkKind_and_marked (by decide) (by rw [hkw]; exact kwCode_lt bs)
  have hal : Allocs M (newSym M (ref j) ((codeOfName bs).getD 0)) 1 :=
    ((Allocs.refl M).step hm h (mkKind K_SYMBOL (kwOf ((codeOfName bs).getD 0)) 0) (ref j)
      (valueOf ((codeOfName bs).getD 0)) M.syms 0).congr rfl rfl rfl
  have hinv : Inv (newSym M (ref j) ((codeOfName bs).getD 0)) :=
    (allocSlot_inv hm hmk (ref j) (valueOf ((codeOfName bs).getD 0)) M.syms 0).of_eq
      rfl rfl rfl rfl rfl rfl
  generalize hN : newSym M (ref j) ((codeOfName bs).getD 0) = N at hal hinv ⊢
  have hNeq := newSym_eq hm h (ref j) ((codeOfName bs).getD 0)
  rw [hN] at hNeq
  set c := (codeOfName bs).getD 0 with hcd
  set u := Fresh M 0 with hu
  have hsz : u < M.heap.size := by rw [hm.size]; exact fresh_lt_cap hm h
  have hget : ∀ i, N.heap[i]! = if i = u then
      ⟨mkKind K_SYMBOL (kwCode bs) 0, ref j, valueOf c, M.syms, 0⟩ else M.heap[i]! := by
    intro i; rw [hNeq, ← hkw]; exact set_get hsz _ i
  have hNu : N.heap[u]! = ⟨mkKind K_SYMBOL (kwCode bs) 0, ref j, valueOf c, M.syms, 0⟩ := by
    rw [hget, ite_eq_left rfl]
  have hlive : N.status = 0 := by rw [hNeq]; exact he.live
  have hsyms : N.syms = ref u := by rw [hNeq]
  have hk : Keep (fun _ => none) M.heap M.top.toNat N.heap :=
    keep_of_agree _ fun i hi => hal.used hm hi
  have hNu' : Used N.heap N.top.toNat u :=
    ⟨fresh_pos hm 0, hal.lt 0 (by omega), by
      rw [hNu]; show kindByte (mkKind K_SYMBOL (kwCode bs) 0) ≠ 0
      rw [kindByte_symbol _ (kwCode_lt bs)]; decide⟩
  have hnew : SymAt N.heap N.top.toNat (ref u) u bs := by
    refine ⟨⟨rfl, fresh_pos hm 0, hal.lt 0 (by omega), fresh_lt24 hm h⟩, by rw [hNu]; exact Or.inl rfl,
      j, cs, ?_, ?_⟩
    · rw [hNu]; exact hsp.keep hk hal.top
    · intro q hq
      rw [payload_keep (by decide) hsp.2.2.2.2.2 hk hq]
      exact hsb q hq
  have hkind : (N.heap[u]!).kind = mkKind K_SYMBOL (kwCode bs) 0 := by rw [hNu]
  have hcN : (N.heap[u]!).c = M.syms := by rw [hNu]
  have huM : ¬ Used M.heap M.top.toNat u := fresh_not_used hm 0
  have hag : ∀ i, Used M.heap M.top.toNat i → N.heap[i]! = M.heap[i]! := fun i hi => hal.used hm hi
  have hU : ∀ i, Used M.heap M.top.toNat i → Used N.heap N.top.toNat i := fun i hi =>
    hk.used hi hal.top
  obtain ⟨hfg, hfr⟩ := he.fresh bs hno
  obtain ⟨hpos, hneg⟩ := valueOf_spec bs
  by_cases hcode : 64 ≤ c ∧ c < 1000
  · obtain ⟨l, p, hgl, hrd, hpr⟩ := hpos hcode
    have hgs : s.global bs = some l := hfg.trans hgl
    obtain ⟨hφl, hrl⟩ := hfr l hgs
    have hvalue : valueOf c = mkPrim c := by
      unfold valueOf; rw [ite_eq_left (by simp [hcode.1, hcode.2])]
    have hg : Grows φ (φ.set l (.field u 1)) M.heap M.top.toNat := Grows.set_fresh hφl rfl huM
    have hset : ∀ l' q, φ.set l (.field u 1) l' = some q → φ l' = none → l' = l ∧ q = .field u 1 :=
      fun l' q e e' => by
        unfold LocMap.set at e
        by_cases h1 : l' = l
        · rw [ite_eq_left h1] at e; exact ⟨h1, (Option.some.inj e).symm⟩
        · rw [ite_eq_right h1, e'] at e; cases e
    have hstore : StoreRep (φ.set l (.field u 1)) N.heap N.top.toNat T s := by
      refine StoreRep.grow hT he.store hag hg hal.top he.map (List.prefix_refl _)
        fun l' q e e' => ?_
      obtain ⟨rfl, rfl⟩ := hset l' q e e'
      refine ⟨FreshGlobals.lt he.fresh hno hgs, ?_⟩
      show ValRep _ N.heap N.top.toNat T ((N.heap[u]!).field 1) (s.read l')
      rw [hNu, hrl, hrd]
      show ValRep _ N.heap N.top.toNat T (valueOf c) _
      rw [hvalue]
      exact .prim hpr (LocMap.set_sub hφl _ _ _ (he.map.prims p c hpr))
    refine ⟨φ.set l (.field u 1), hg, ?_, hal, hnew⟩
    exact EvalOk.newSymbol_of he hasc hno hinv hlive hal hkind hcN hsyms hnew
      (he.map.set_fresh hU hφl rfl huM hNu') (LocMap.set_sub hφl _) hstore
      (Or.inr ⟨l, hgs, by unfold LocMap.set; rw [ite_eq_left rfl]⟩)
      fun l' q e e' => by
        obtain ⟨rfl, rfl⟩ := hset l' q e e'
        exact ⟨rfl, hgs⟩
  · have hgs : s.global bs = none := hfg.trans (hneg hcode)
    have hvalue : valueOf c = UNBOUND := by
      unfold valueOf
      rw [ite_eq_right (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hcode)]
    refine ⟨φ, Grows.refl φ M.heap _, ?_, hal, hnew⟩
    exact EvalOk.newSymbol_of he hasc hno hinv hlive hal hkind hcN hsyms hnew
      (he.map.mono hk hal.top) (fun _ _ e => e)
      (StoreRep.grow hT he.store hag (Grows.refl φ M.heap _) hal.top he.map
        (List.prefix_refl _) fun l q e e' => by rw [e] at e'; cases e')
      (Or.inl ⟨by rw [hNu]; exact hvalue, hgs, fun l e => huM (he.map.below l _ u e rfl)⟩)
      fun l q e e' => by rw [e] at e'; cases e'

/-! ## The ends of a call -/

/-- `copyBytes` changes the arena alone. -/
theorem copyBytes_heap (m : Machine) (src p0 dst q0 count : UInt64) :
    ∃ H, Strings.copyBytes m src p0 dst q0 count = { m with heap := H } := by
  rw [copyBytes_eq]
  exact LeanExe.Dialect.loop_induction (n := count) (f := fun _ st => copyStep st)
    (fun _ st => ∃ H, st.1 = { m with heap := H }) ⟨m.heap, rfl⟩
    (fun _ st _ hH => by
      obtain ⟨H, hH⟩ := hH
      refine ⟨(copyStep st).1.heap, ?_⟩
      show Strings.setChunkByte st.1 _ _ _ =
        { m with heap := (Strings.setChunkByte st.1 _ _ _).heap }
      rw [hH]; rfl)

/-- A call that ends out of space when fewer slots than the rule's cost are free, with the
registers of `EvalRegs` unchanged. -/
theorem space {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (hst : m'.status = S_SPACE)
    (hr : EvalRegs m m') (hcap : room m < stepCost pc c) :
    StepEndIO pc T src φ m m' c w r := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have h5 := h4
  simp only [consoleRegs, Prod.mk.injEq] at h5
  obtain ⟨h6, hout, -, hmark, -⟩ := h5
  exact ⟨⟨h1, h2, h3, h6⟩, Or.inl ⟨hst, hmark, fun i _ => by rw [hout], Or.inl hcap⟩⟩

theorem EvalRegs.trans {m m' m'' : Machine} (h1 : EvalRegs m m') (h2 : EvalRegs m' m'') :
    EvalRegs m m'' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The end of a call that returns a fresh string of the bytes `bs`, with the flag `mu`, whose
chunks and header `newString` from `m` and the writes of its bytes left in `M`. -/
theorem freshStr_end {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m M : Machine}
    {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State} {k : List Frame}
    (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hw : WorldRep src m w) {n : Nat} {mu : Bool} {bs : List UInt8} (hlen : bs.length = n)
    (hn : n < 2 ^ 32) (hx : Ext m M) (hkM : M.k = m.k) (hroom : (n + 23) / 24 < room m)
    (hlt : ∀ q ≤ (n + 23) / 24, Fresh m q < M.top.toNat)
    (hf : FreshStr M.heap m ((n + 23) / 24) n mu)
    (hb : ChunkChars M.heap (freshSlots m ((n + 23) / 24)) bs)
    (hascii : ∀ c ∈ bs, c < 128) (hcost : room m ≤ room M + stepCost strCost c) :
    StepEndIO strCost T src φ m
      { M with val := ref (Fresh m ((n + 23) / 24)), mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s bs mu).1 k
        (Demos.Scheme.Semantics.Strings.newString s bs mu).2, w) := by
  obtain ⟨hg, hev, hvr⟩ := EvalOk.freshString hT he hx hlen hn hroom hlt hf hb hascii
  refine StepEnd.io hw (stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg he.links
    ⟨rfl, hvr, ?_, hev.of_regs _ RETURN⟩ hcost)
  show KontRep _ M.heap M.top.toNat T M.k k
  rw [hkM]; exact Ext.kontG hT hx hg hk

theorem stepCost_str (tag : Loc) (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val)
    (k : List Frame) (s : State) :
    stepCost strCost (.apply (.proc tag (.prim (.strings op))) args k s) =
      8 * (args.length + 1) + 0 + strShare op args s := rfl

/-- A fresh immutable copy of the bytes `bs` of the string `X`: out of space before any
allocation, or the arena extended by the string with its bytes. -/
theorem copyFresh {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {X : UInt64} {i : Nat} {cs : List Nat} {mu : Bool} {bs : List UInt8}
    (hsh : StrShape m.heap m.top.toNat mu X i bs.length cs) (hrd : StrRead m.heap X cs bs) :
    (room m < (bs.length + 23) / 24 + 1 ∧
      Strings.newString m (UInt64.ofNat bs.length) 0 0 = fail m S_SPACE 0) ∨
    ((bs.length + 23) / 24 + 1 ≤ room m ∧ ∃ M H2,
      Strings.newString m (UInt64.ofNat bs.length) 0 0 = M ∧
      M.val = ref (Fresh m ((bs.length + 23) / 24)) ∧
      Strings.copyBytes M X 0 (ref (Fresh m ((bs.length + 23) / 24))) 0 (UInt64.ofNat bs.length) =
        { M with heap := H2 } ∧
      SameRegs m M ∧ Allocs m M ((bs.length + 23) / 24 + 1) ∧ Ext m { M with heap := H2 } ∧
      FreshStr H2 m ((bs.length + 23) / 24) bs.length false ∧
      ChunkFn H2 (freshSlots m ((bs.length + 23) / 24)) (padded bs)) := by
  have hm := he.inv
  have hn : bs.length < 2 ^ 32 := hsh.2.2.2.1
  have hns := newString_fresh hm he.live hn (b := 0) (by decide) false
  rw [strFlag_false] at hns
  rcases hns with hF | ⟨hcap, M, hM, hreg, hal, hval, hext, hfr, hzero⟩
  · exact Or.inl hF
  right
  refine ⟨hcap, M, ?_⟩
  set C := (bs.length + 23) / 24 with hC
  have hroom : C < room m := by omega
  have hlt : ∀ q ≤ C, Fresh m q < M.top.toNat := fun q hq => hal.lt q (by omega)
  have hXi : X = ref i := hsh.1.1
  have hi61 : i < 2 ^ 61 := by have := hsh.1.2.2.2; omega
  have hsrc : StrRead M.heap X cs bs := hrd.congr
    (by rw [hXi, slotAt_ref _ hi61, slotAt_ref _ hi61]; exact hext.agree i hsh.used)
    (fun y hy => hext.agree y (hsh.chunk hy).1)
  have hshape := hfr.shape hm hC hn hroom hlt
  obtain ⟨hdl, hd0⟩ := hshape.chain
  have hfc := hfr.chunks hm hext hroom
  obtain ⟨H2, hcp, hsz2, hout2, hka2, hfn2⟩ := copyBytes_spec (m := M) hsrc hdl hd0
    (Str.freshSlots_nodup hm C) (fun y hy hy' => (hfc y hy').1.1 (hsh.chunk hy).1)
    (fun y hy => (hfc y hy).2) hzero (P := 0) (Q := 0) (N := bs.length) (by omega)
    (by rw [freshSlots_length]; omega) (by omega)
  have hx2 := Ext.write hext hsz2 hka2 hout2 (fun y hy => (hfc y hy).1) (hfr.noVec hal)
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hcp
  refine ⟨H2, hM, hval, hcp, hreg, hal, hx2,
    hfr.congr hka2 (by rw [hout2 _ (Str.fresh_not_mem hm C)]), ?_⟩
  refine hfn2.congr fun p _ => ?_
  unfold padded
  by_cases hp : p < bs.length
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, show 0 + (p - 0) = p by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, getElem!_pos bs p hp]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right hp, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

end StrSym

/-! ## `symbol->string` and `string->symbol` -/

open StrSym in
/-- `symbol->string` (§6.4) returns a fresh immutable string of the symbol's spelling. -/
theorem str_symbolToString : StrSim .symbolToString := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm0 : Strings.stringsApply names m (strCode .symbolToString) =
      if !isKind m.heap (fa m.heap m.args) K_SYMBOL then fail m (S_ERROR + M_TYPE) 0
      else
        { Strings.copyBytes
            (Strings.newString m (fa m.heap (if isKind m.heap (fa m.heap m.args) K_SYMBOL then
              fa m.heap (fa m.heap m.args) else 0)) 0 0)
            (if isKind m.heap (fa m.heap m.args) K_SYMBOL then fa m.heap (fa m.heap m.args) else 0)
            0 (Strings.newString m (fa m.heap (if isKind m.heap (fa m.heap m.args) K_SYMBOL then
              fa m.heap (fa m.heap m.args) else 0)) 0 0).val 0
            (fa m.heap (if isKind m.heap (fa m.heap m.args) K_SYMBOL then
              fa m.heap (fa m.heap m.args) else 0)) with
          val := (Strings.newString m (fa m.heap (if isKind m.heap (fa m.heap m.args) K_SYMBOL
            then fa m.heap (fa m.heap m.args) else 0)) 0 0).val
          mode := RETURN } := rfl
  rw [hm0, Str.isSymbol_eq hx]
  cases hv : Str.isSymVal v with
  | false =>
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .symbolToString [v] k s = .fault (.error .wrongType) := by
      cases v <;> first | rfl | simp [Str.isSymVal] at hv
    rw [href]
    simp only [Bool.not_false, ↓reduceIte]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨x, rfl⟩ : ∃ x, v = .sym x := by
      cases v <;> first | exact ⟨_, rfl⟩ | simp [Str.isSymVal] at hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .symbolToString [.sym x] k s =
        .ret (Demos.Scheme.Semantics.Strings.newString s x false).1 k
          (Demos.Scheme.Semantics.Strings.newString s x false).2 := rfl
    rw [href]
    generalize fa m.heap m.args = X at hx ⊢
    obtain ⟨i, hi⟩ : SymObj m.heap m.top.toNat X x := by cases hx with | sym hs => exact hs
    obtain ⟨j, cs, hsh, hrd, _⟩ := hi.strRead
    have hsp : fa m.heap X = (m.heap[i]!).a := by
      unfold fa; rw [hi.1.1, slotAt_ref _ (by have := hi.1.2.2.2; omega)]
    rw [hsp, hrd.len]
    have hcost : (x.length + 23) / 24 + 1 ≤
        stepCost strCost (.apply (.proc tag (.prim (.strings .symbolToString))) [.sym x] k s) := by
      rw [stepCost_str]; show _ ≤ _ + _ + strSlots x.length; unfold strSlots; omega
    have hshx : StrShape m.heap m.top.toNat false (m.heap[i]!).a j x.length cs := hsh
    rcases copyFresh he (X := (m.heap[i]!).a) hshx hrd with ⟨hcap, hF⟩ |
      ⟨hcap, M, H2, hM, hval, hcp, hreg, hal, hx2, hfr2, hfn2⟩
    · rw [hF]
      obtain ⟨H, hH⟩ := copyBytes_heap (fail m S_SPACE 0) (m.heap[i]!).a 0 (fail m S_SPACE 0).val 0
        (UInt64.ofNat x.length)
      rw [hH, fail_of_zero he.live]
      exact space rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
    · rw [hM, hval, hcp]
      exact freshStr_end hT he hk hw rfl hsh.2.2.2.1 hx2 hreg.k (by omega)
        (fun q hq => hal.lt q (by omega)) hfr2
        (hfn2.chars (by rw [freshSlots_length]; omega)) (he.sym_ascii ⟨i, hi⟩)
        (by show room m ≤ room M + _; have := hal.spent; omega)

open StrSym in
/-- `string->symbol` (§6.4) returns the interned symbol of the string's bytes, which it interns
when no symbol has that spelling, with the reference's state unchanged. -/
theorem str_stringToSymbol : StrSim .stringToSymbol := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm := he.inv
  have hn1 : (m.nargs == 2) = false := by rw [hn]; rfl
  have hm0 : Strings.stringsApply names m (strCode .stringToSymbol) =
      if !isKind m.heap (if m.nargs == 2 then (if m.nargs == 2 then fa m.heap (fb m.heap m.args)
          else 0) else fa m.heap m.args) K_STRING then fail m (S_ERROR + M_TYPE) 0
      else if symFind m (fa m.heap m.args) != NONE then
        { m with val := symFind m (fa m.heap m.args), mode := RETURN }
      else
        newSym (Strings.copyBytes (Strings.newString m (fa m.heap (fa m.heap m.args)) 0 0)
            (fa m.heap m.args) 0 (Strings.newString m (fa m.heap (fa m.heap m.args)) 0 0).val 0
            (fa m.heap (fa m.heap m.args)))
          (Strings.newString m (fa m.heap (fa m.heap m.args)) 0 0).val
          (symCodeM m.heap (fa m.heap m.args)) := rfl
  rw [hm0, hn1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Str.isString_eq hx]
  cases hv : Str.isStrVal v with
  | false =>
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringToSymbol [v] k s = .fault (.error .wrongType) := by
      cases v <;> first | rfl | simp [Str.isStrVal] at hv
    rw [href]
    simp only [Bool.not_false, ↓reduceIte]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tg, ls, mu, rfl⟩ : ∃ tg ls mu, v = .str tg ls mu := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringToSymbol [.str tg ls mu] k s =
        .ret (.sym (Demos.Scheme.Semantics.Strings.chars s ls)) k s := rfl
    rw [href]
    generalize fa m.heap m.args = X at hx ⊢
    obtain ⟨i, cs, hsh, _, _, hrd, hasc, _⟩ := hx.strRead he.store
    set bs := Demos.Scheme.Semantics.Strings.chars s ls with hbs
    have hlen : ls.length = bs.length := (chars_length s ls).symm
    rw [hlen] at hsh
    rcases symWalk he hrd with ⟨hne, hso⟩ | ⟨hnone, hno⟩
    · rw [ite_eq_left (bne_iff_ne.mpr hne)]
      exact Str.ret hk he (.sym hso) hw
    rw [hnone, ite_eq_right (by decide), symCode_eq hrd, hrd.len]
    have hcost : (bs.length + 23) / 24 + 2 ≤ stepCost strCost
        (.apply (.proc tag (.prim (.strings .stringToSymbol))) [.str tg ls mu] k s) := by
      rw [stepCost_str]; show _ ≤ _ + _ + strSlots ls.length; unfold strSlots; omega
    rcases copyFresh he hsh hrd with ⟨hcap, hF⟩ |
      ⟨hcap, M, H2, hM, hval, hcp, hreg, hal, hx2, hfr2, hfn2⟩
    · rw [hF]
      obtain ⟨H, hH⟩ := copyBytes_heap (fail m S_SPACE 0) X 0 (fail m S_SPACE 0).val 0
        (UInt64.ofNat bs.length)
      rw [hH]
      have hs0 : ({ fail m S_SPACE 0 with heap := H } : Machine).status = S_SPACE := by
        rw [fail_of_zero he.live]
      obtain ⟨hst, hreg⟩ := newSym_space hs0 (fail m S_SPACE 0).val ((codeOfName bs).getD 0)
      refine space hst (EvalRegs.trans ?_ hreg) (by omega)
      rw [fail_of_zero he.live]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hM, hval, hcp]
      set C := (bs.length + 23) / 24 with hC
      have hroom : C < room m := by omega
      set M2 : Machine := { M with heap := H2 } with hM2
      have hm2 : Inv M2 := hx2.inv
      by_cases h2 : 0 < room M2
      · have he2 := hx2.evalOk hT he
        have hlt : ∀ q ≤ C, Fresh m q < M2.top.toNat := fun q hq => hal.lt q (by omega)
        have hsp : StrShape M2.heap M2.top.toNat false (ref (Fresh m C)) (Fresh m C) bs.length
            (freshSlots m C) := hfr2.shape hm hC hsh.2.2.2.1 hroom hlt
        have hno2 : ∀ i, ¬ SymAt M2.heap M2.top.toNat (ref i) i bs := fun i hi =>
          hno i (Ext.symAt_back he hx2 hi)
        obtain ⟨φ', hg, hev, hal2, hsym⟩ :=
          EvalOk.newSymbol he2 h2 hsp hfn2.strBytes hasc hno2 hT
        have hNeq := newSym_eq hm2 h2 (ref (Fresh m C)) ((codeOfName bs).getD 0)
        set N := newSym M2 (ref (Fresh m C)) ((codeOfName bs).getD 0) with hN
        have hagN : ∀ i, Used m.heap m.top.toNat i → N.heap[i]! = m.heap[i]! := fun i hi => by
          rw [hal2.used hm2 (hx2.used hi)]; exact hx2.agree i hi
        have hgm : Grows φ φ' m.heap m.top.toNat := Grows.of_ext hx2 hg
        have hkeep : Keep φ' m.heap m.top.toNat N.heap := keep_of_agree φ' hagN
        have hregs : EvalRegs m N := by
          have := hx2.regs
          rw [hNeq]; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
        have hval : N.val = ref (Fresh M2 0) := by rw [hNeq]
        have hkN : N.k = m.k := by rw [hNeq]; exact hreg.k
        have htN : m.top.toNat ≤ N.top.toNat := le_trans hx2.top hal2.top
        have hsk : (N.heap[Fresh M2 0]!).kind =
            mkKind K_SYMBOL (kwOf ((codeOfName bs).getD 0)) 0 := by
          rw [hNeq]
          show ((M2.heap.set! (Fresh M2 0) _)[Fresh M2 0]!).kind = _
          rw [set_get (by rw [hm2.size]; exact fresh_lt_cap hm2 h2), if_pos rfl]
        have hnewO : ∀ i, NewIn m N i → NewSlot.Ok N.heap N.top.toNat i :=
          NewSlot.ext_allocs hx2 hal2 (fun q hq => by
            obtain rfl : q = 0 := by omega
            exact NewSlot.Ok.of_sym hsym.2.1.kindByte
              (by
                rw [hsk]
                exact mkKind_and_assigned (by decide) (by rw [kwOf_eq]; exact kwCode_lt bs)))
        have hnewN : StepNew m N := ⟨fun i hi => (hnewO i hi).1, fun i hi => (hnewO i hi).2.1,
          SymsAssigned.of_kind fun i hu _ => by rw [hagN i hu],
          VecPadAll.of_ext hagN (fun i hi => (hnewO i hi).1) he.links, htN⟩
        refine StepEnd.io hw
          ⟨φ', hgm, hkeep, hregs, Or.inr ⟨⟨by rw [hNeq], ?_, ?_, hev⟩, ?_, hnewN⟩⟩
        · rw [hval]; exact .sym ⟨_, hsym⟩
        · rw [hkN]
          exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkeep hgm htN hr) hkeep hgm htN
        · have := hal2.spent; have := hal.spent
          show room m ≤ room N + _
          have hr2 : room M2 = room M := rfl
          omega
      · have hr0 : room M2 = 0 := by omega
        have hst : (newSym M2 (ref (Fresh m C)) ((codeOfName bs).getD 0)).status = S_SPACE := by
          unfold newSym; rw [allocSlot_full hm2 hr0, fail_of_zero hx2.live]
        have hreg' : EvalRegs m (newSym M2 (ref (Fresh m C)) ((codeOfName bs).getD 0)) := by
          unfold newSym; rw [allocSlot_full hm2 hr0, fail_of_zero hx2.live]
          have := hx2.regs
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
        refine space hst hreg' ?_
        have := hal.spent
        have hr2 : room M2 = room M := rfl
        omega

/-! ## Numbers and their texts -/

namespace StrSym

theorem one_or_two {op : Demos.Scheme.Semantics.Strings.Op} {args : List Val}
    (hp : op.arity = .between 1 2) (hacc : op.arity.accepts args.length = true) :
    (∃ v, args = [v]) ∨ ∃ v r, args = [v, r] := by
  rw [hp] at hacc
  match args, hacc with
  | [v], _ => exact Or.inl ⟨v, rfl⟩
  | [v, r], _ => exact Or.inr ⟨v, r, rfl⟩

theorem fixWord_inj {a b : Int} (ha1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ a)
    (ha2 : a ≤ Demos.Scheme.Semantics.Numeric.fixnumMax)
    (hb1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ b)
    (hb2 : b ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) (e : fixWord a = fixWord b) : a = b := by
  have := congrArg fixVal e
  rw [fixVal_fixWord ha1 ha2, fixVal_fixWord hb1 hb2] at this
  rw [← toInt_ofInt_fix ha1 ha2, ← toInt_ofInt_fix hb1 hb2, this]

theorem fix_range (k : Int) (h1 : 0 ≤ k) (h2 : k ≤ 16) :
    Demos.Scheme.Semantics.Numeric.fixnumMin ≤ k ∧
      k ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin Demos.Scheme.Semantics.Numeric.fixnumMax
  omega

theorem fixWord_beq {r k : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ r)
    (h2 : r ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) (hk1 : 0 ≤ k) (hk2 : k ≤ 16) :
    (fixWord r == fixWord k) = (r == k) := by
  obtain ⟨k1, k2⟩ := fix_range k hk1 hk2
  by_cases e : r = k
  · subst e; simp
  · rw [beq_eq_false_iff_ne.mpr e]
    exact beq_eq_false_iff_ne.mpr fun e' => e (fixWord_inj h1 h2 k1 k2 e')

/-- The radix argument of `number->string` and `string->number`: the machine's `isRadix` of its
word holds exactly when the reference's `radixArg` gives a radix, and the fixnum's value is that
radix. -/
theorem radix_spec {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {xw : UInt64} {rv : Val}
    (hv : ValRep φ h t T xw rv) :
    (∃ R, (R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) ∧ Strings.isRadix xw = true ∧
      Demos.Scheme.Semantics.Strings.radixArg [rv] = some R ∧
      (fixVal xw).toUInt64 = UInt64.ofNat R) ∨
    (Strings.isRadix xw = false ∧ Demos.Scheme.Semantics.Strings.radixArg [rv] = none) := by
  cases hiv : Str.isIntVal rv with
  | true =>
    obtain ⟨r, rfl⟩ : ∃ r, rv = .int r := by
      cases rv <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hiv
    obtain ⟨rfl, h1, h2⟩ := Str.int_inv hv
    have hrad : Strings.isRadix (fixWord r) = (r == 2 || r == 8 || r == 10 || r == 16) := by
      unfold Strings.isRadix
      rw [show mkFix 2 = fixWord 2 by decide, show mkFix 8 = fixWord 8 by decide,
        show mkFix 10 = fixWord 10 by decide, show mkFix 16 = fixWord 16 by decide,
        fixWord_beq h1 h2 (by decide) (by decide), fixWord_beq h1 h2 (by decide) (by decide),
        fixWord_beq h1 h2 (by decide) (by decide), fixWord_beq h1 h2 (by decide) (by decide)]
    have harg : Demos.Scheme.Semantics.Strings.radixArg [.int r] =
        if (r == 2 || r == 8 || r == 10 || r == 16) = true then some r.toNat else none := rfl
    rw [hrad, harg]
    by_cases hr : (r == 2 || r == 8 || r == 10 || r == 16) = true
    · left
      rw [ite_eq_left hr]
      simp only [Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with ((rfl | rfl) | rfl) | rfl
      · exact ⟨2, by omega, by decide, rfl, by decide⟩
      · exact ⟨8, by omega, by decide, rfl, by decide⟩
      · exact ⟨10, by omega, by decide, rfl, by decide⟩
      · exact ⟨16, by omega, by decide, rfl, by decide⟩
    · right
      rw [ite_eq_right hr]
      exact ⟨Bool.eq_false_iff.mpr hr, rfl⟩
  | false =>
    right
    have hfix : isFix xw = false := by rw [Str.isFix_eq hv, hiv]
    have hne : ∀ k : Int64, isFix (mkFix k) = true → (xw == mkFix k) = false := fun k hk =>
      beq_eq_false_iff_ne.mpr fun e => by rw [e, hk] at hfix; cases hfix
    refine ⟨?_, by cases rv <;> first | rfl | simp [Str.isIntVal] at hiv⟩
    unfold Strings.isRadix
    rw [hne 2 (by decide), hne 8 (by decide), hne 10 (by decide), hne 16 (by decide)]
    rfl

theorem digitByte_ascii : ∀ d, d < 16 → Demos.Scheme.Semantics.Strings.digitByte d < 128 := by
  decide

theorem radixDigits_ascii {r : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 16) :
    ∀ (fuel n : Nat) (acc : List UInt8), (∀ c ∈ acc, c < 128) →
      ∀ c ∈ Demos.Scheme.Semantics.Strings.radixDigits r fuel n acc, c < 128
  | 0, _, _, h => h
  | fuel + 1, n, acc, h => by
    unfold Demos.Scheme.Semantics.Strings.radixDigits
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact digitByte_ascii _ (by omega)
      · exact h c hc
    · refine radixDigits_ascii hr1 hr fuel (n / r) _ fun c hc => ?_
      rcases List.mem_cons.mp hc with rfl | hc
      · exact digitByte_ascii _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hr)
      · exact h c hc

/-- The text of an integer is ASCII. -/
theorem writeIntRadix_ascii {r : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 16) (n : Int) :
    ∀ c ∈ Demos.Scheme.Semantics.Strings.writeIntRadix r n, c < 128 := by
  intro c hc
  unfold Demos.Scheme.Semantics.Strings.writeIntRadix at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · simp at hc; rw [hc]; decide
    · simp at hc
  · exact radixDigits_ascii hr1 hr _ _ [] (fun _ h => absurd h List.not_mem_nil) c hc

theorem digitChar_ascii : ∀ k : Fin 16, StrNumeral.digitChar (UInt64.ofNat k.val) < 128 := by
  decide

theorem digitChar_lt {x r : UInt64} (hr1 : 1 ≤ r.toNat) (hr : r.toNat ≤ 16) :
    StrNumeral.digitChar (x % r) < 256 := by
  have hlt : (x % r).toNat < 16 := by
    rw [UInt64.toNat_mod]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hr
  have e : x % r = UInt64.ofNat (x % r).toNat := UInt64.ofNat_toNat.symm
  have := digitChar_ascii ⟨_, hlt⟩
  rw [e]
  exact UInt64.lt_of_lt_of_le this (by decide)

theorem setChunkByte_with (M : Machine) (ch j b : UInt64) :
    Strings.setChunkByte M ch j b = { M with heap := (Strings.setChunkByte M ch j b).heap } := rfl

/-- The loop of `numberToString` writes the digit `B[o + i]` at position `o + i` of the chunks,
with the cursor and the power of the radix that it carries. -/
theorem digits_loop {M1 M0 : Machine} {cs : List Nat} {H0 : Array Slot} {B : List UInt64}
    {o : Nat} {D mag r pow ch0 off : UInt64} (hM0 : M0 = { M1 with heap := H0 })
    (hcl : ChunkChain M1.heap cs) (hnd : cs.Nodup) (hsz : ∀ x ∈ cs, x < M1.heap.size)
    (hsz0 : H0.size = M1.heap.size) (hout0 : ∀ x, x ∉ cs → H0[x]! = M1.heap[x]!)
    (hka0 : ∀ x : Nat, (H0[x]!).kind = (M1.heap[x]!).kind ∧ (H0[x]!).a = (M1.heap[x]!).a)
    (hf0 : ChunkFn H0 cs (fun p => if p < o then B[p]! else 0))
    (hch : 0 < cs.length → ch0 = ref cs[0]!) (hoff : off = UInt64.ofNat o) (ho : o < 24)
    (hfit : o + D.toNat ≤ 24 * cs.length)
    (hB : ∀ i < D.toNat, B[o + i]! = StrNumeral.digitChar ((mag / StrNumeral.divPow r pow i) % r))
    (hdig : ∀ x, StrNumeral.digitChar (x % r) < 256) :
    ∃ HH : Array Slot, (LeanExe.loop D (M0, ch0, off, pow) fun _ st =>
        (Strings.setChunkByte st.1 st.2.1 st.2.2.1 (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
          Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1,
          st.2.2.2 / r)).1 = { M1 with heap := HH } ∧
      HH.size = M1.heap.size ∧ (∀ x, x ∉ cs → HH[x]! = M1.heap[x]!) ∧
      (∀ x : Nat, (HH[x]!).kind = (M1.heap[x]!).kind ∧ (HH[x]!).a = (M1.heap[x]!).a) ∧
      ChunkFn HH cs (fun p => if p < o + D.toNat then B[p]! else 0) := by
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 → Prop := fun i st =>
    ∃ HH : Array Slot, st.1 = { M1 with heap := HH } ∧ HH.size = M1.heap.size ∧
      (∀ x, x ∉ cs → HH[x]! = M1.heap[x]!) ∧
      (∀ x : Nat, (HH[x]!).kind = (M1.heap[x]!).kind ∧ (HH[x]!).a = (M1.heap[x]!).a) ∧
      ChunkFn HH cs (fun p => if p < o + i then B[p]! else 0) ∧
      (o + i < 24 * cs.length → (st.2.1, st.2.2.1) = cursorAt cs (o + i)) ∧
      st.2.2.2 = StrNumeral.divPow r pow i
  have h0 : I 0 (M0, ch0, off, pow) := by
    refine ⟨H0, hM0, hsz0, hout0, hka0, by simpa using hf0, fun hp => ?_, rfl⟩
    show (ch0, off) = (ref cs[(o + 0) / 24]!, UInt64.ofNat ((o + 0) % 24))
    rw [Nat.add_zero, Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, hch (by omega), hoff]
  have hstep : ∀ i st, i < D.toNat → I i st → I (i + 1)
      ((fun (_ : UInt64) (st : Machine × UInt64 × UInt64 × UInt64) =>
        (Strings.setChunkByte st.1 st.2.1 st.2.2.1 (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
          Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1,
          st.2.2.2 / r)) (UInt64.ofNat i) st) := by
    rintro i ⟨M, ch, of, q⟩ hi ⟨HH, hM, hHs, hout, hka, hfn, hcur, hq⟩
    simp only at hM hcur hq
    subst hM hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hcur (by omega))
    subst e1 e2
    have hcD : ChunkChain HH cs := hcl.congr (fun x _ => (hka x).2)
    have hql : (o + i) / 24 < cs.length := by omega
    have hmD : cs[(o + i) / 24]! ∈ cs := by
      rw [getElem!_pos cs _ hql]; exact List.getElem_mem _
    have hHsz : ∀ x ∈ cs, x < HH.size := fun x hx => by rw [hHs]; exact hsz x hx
    have hw := ChunkFn.write (m := { M1 with heap := HH }) hfn hnd hcD hHsz (q := o + i)
      (by omega) (hdig (mag / StrNumeral.divPow r pow i))
    obtain ⟨hsz', hslots⟩ := setChunkByte_heap { M1 with heap := HH } (c := cs[(o + i) / 24]!)
      (k := (o + i) % 24) (by have := hcD.get_lt hql; omega) (hHsz _ hmD) (by omega)
      (StrNumeral.digitChar ((mag / StrNumeral.divPow r pow i) % r))
    refine ⟨(Strings.setChunkByte { M1 with heap := HH } (ref cs[(o + i) / 24]!)
      (UInt64.ofNat ((o + i) % 24))
      (StrNumeral.digitChar ((mag / StrNumeral.divPow r pow i) % r))).heap, rfl, ?_, ?_, ?_, ?_,
      ?_, rfl⟩
    · rw [hsz']; exact hHs
    · intro x hx
      rw [(hslots x).2.2 (fun e => hx (e ▸ hmD))]; exact hout x hx
    · intro x
      rw [(hslots x).1, (hslots x).2.1]; exact hka x
    · intro p hp
      refine (hw p hp).trans ?_
      show (if p = o + i then StrNumeral.digitChar ((mag / StrNumeral.divPow r pow i) % r) else
          if p < o + i then B[p]! else 0) = if p < o + (i + 1) then B[p]! else 0
      by_cases e : p = o + i
      · rw [ite_eq_left e, ite_eq_left (by omega), e, hB i hi]
      · rw [ite_eq_right e]
        by_cases hr : p < o + i
        · rw [ite_eq_left hr, ite_eq_left (by omega)]
        · rw [ite_eq_right hr, ite_eq_right (by omega)]
    · intro hp
      obtain ⟨n1, n2⟩ := cursor_next hcD (p := o + i) (by omega)
      show (Strings.nextChunk HH _ _, Strings.nextOffset _) = _
      rw [n1, n2]; rfl
  obtain ⟨HH, hM, hHs, hout, hka, hfn, _, _⟩ := LeanExe.Dialect.loop_induction (n := D)
    (init := (M0, ch0, off, pow))
    (f := fun (_ : UInt64) (st : Machine × UInt64 × UInt64 × UInt64) =>
      (Strings.setChunkByte st.1 st.2.1 st.2.2.1 (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
        Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1, st.2.2.2 / r))
    I h0 hstep
  exact ⟨HH, hM, hHs, hout, hka, hfn⟩

/-- `number->string` of a fixnum in a radix of 2, 8, 10, or 16: a fresh mutable string of the
reference's text of the integer. -/
theorem numStr_sim {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {s : State} {k : List Frame} (hT : T.Stable)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k) (hw : WorldRep src m w)
    {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) {n : Int}
    (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) (hcost : 16 ≤ stepCost strCost c) :
    StepEndIO strCost T src φ m (Strings.numberToString m (fixWord n) (UInt64.ofNat R)) c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s
          (Demos.Scheme.Semantics.Strings.writeIntRadix R n) true).1 k
        (Demos.Scheme.Semantics.Strings.newString s
          (Demos.Scheme.Semantics.Strings.writeIntRadix R n) true).2, w) := by
  have hm := he.inv
  rw [StrNumeral.numberToString_eq, fixVal_fixWord h1 h2]
  dsimp only
  have hB := StrNumeral.numberBytes_eq hR h1 h2
  have hL := StrNumeral.numberLength_eq hR h1 h2
  have hN : n.natAbs ≤ 1152921504606846976 := by
    unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
    omega
  have hR2 : 2 ≤ R := by omega
  have hD61 : StrNumeral.ndigits R n.natAbs ≤ 61 := StrNumeral.ndigits_le hR2 61 _ (by
    calc n.natAbs < 2 ^ 61 := by omega
      _ ≤ R ^ 61 := Nat.pow_le_pow_left hR2 _) (by omega)
  have hD1 := StrNumeral.ndigits_pos R n.natAbs
  have hDe : StrNumeral.digitCount (StrNumeral.numMag (Int64.ofInt n)) (UInt64.ofNat R) =
      UInt64.ofNat (StrNumeral.ndigits R n.natAbs) := by
    rw [StrNumeral.mag_eq h1 h2]; exact StrNumeral.digitCount_eq hR hN
  set ni := Int64.ofInt n with hni
  set r := UInt64.ofNat R with hr
  set mag := StrNumeral.numMag ni with hmag
  set D := StrNumeral.digitCount mag r with hD
  set pow := StrNumeral.topPower D r with hpow
  set W := Demos.Scheme.Semantics.Strings.writeIntRadix R n with hW
  set o : Nat := if decide (ni < 0) = true then 1 else 0 with ho
  have hDn : D.toNat = StrNumeral.ndigits R n.natAbs := by rw [hDe]; exact toNat_ofNat32 (by omega)
  have hBl : (StrNumeral.numberBytes ni r).length = o + D.toNat := by
    unfold StrNumeral.numberBytes
    simp only [List.length_append, List.length_map, List.length_range]
    rw [← hmag, ← hD]
    by_cases hn : decide (ni < 0) = true
    · rw [ho, ite_eq_left hn, ite_eq_left hn]; rfl
    · rw [ho, ite_eq_right hn, ite_eq_right hn]; rfl
  have hWl : W.length = o + D.toNat := by
    rw [← hBl, hB, List.length_map]
  have ho1 : o ≤ 1 := by rw [ho]; split <;> omega
  have hWlen : W.length ≤ 62 := by omega
  have hNL : StrNumeral.numberLength ni r = UInt64.ofNat W.length := by
    rw [← hL]; exact UInt64.ofNat_toNat.symm
  rw [hNL]
  have hBget : ∀ i < D.toNat, (StrNumeral.numberBytes ni r)[o + i]! =
      StrNumeral.digitChar ((mag / StrNumeral.divPow r pow i) % r) := by
    intro i hi
    unfold StrNumeral.numberBytes
    dsimp only
    rw [← hmag, ← hD, ← hpow, List.getElem!_eq_getElem?_getD]
    by_cases hn : decide (ni < 0) = true
    · rw [ite_eq_left hn, ho, ite_eq_left hn, List.getElem?_append_right (by simp),
        List.length_singleton, show 1 + i - 1 = i by omega, List.getElem?_map,
        List.getElem?_range hi]
      rfl
    · rw [ite_eq_right hn, ho, ite_eq_right hn, List.nil_append, Nat.zero_add, List.getElem?_map,
        List.getElem?_range hi]
      rfl
  have hBW : ∀ p < W.length, (StrNumeral.numberBytes ni r)[p]! = (W[p]!).toUInt64 := by
    intro p hp
    rw [hB, getElem!_pos _ p (by simpa using hp), List.getElem_map, getElem!_pos W p hp]
  have hdig : ∀ x, StrNumeral.digitChar (x % r) < 256 := fun x =>
    digitChar_lt (by rw [hr, toNat_ofNat32 (by omega)]; omega)
      (by rw [hr, toNat_ofNat32 (by omega)]; omega)
  have hns := newString_fresh hm he.live (n := W.length) (by omega) (b := 0) (by decide) true
  rw [strFlag_true] at hns
  have hC3 : (W.length + 23) / 24 ≤ 3 := by omega
  rcases hns with ⟨hcap, hF⟩ | ⟨hcap, M1, hM, hreg, hal, hval, hext, hfr, hzero⟩
  · rw [hF]
    obtain ⟨HH, hHH⟩ : ∃ HH, (LeanExe.loop D
        ((if decide (ni < 0) = true then Strings.setChunkByte (fail m S_SPACE 0)
            (fb (fail m S_SPACE 0).heap (fail m S_SPACE 0).val) 0 45 else fail m S_SPACE 0),
          fb (fail m S_SPACE 0).heap (fail m S_SPACE 0).val,
          (if decide (ni < 0) = true then 1 else 0), pow) fun _ st =>
        (Strings.setChunkByte st.1 st.2.1 st.2.2.1 (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
          Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1,
          st.2.2.2 / r)).1 = { fail m S_SPACE 0 with heap := HH } := by
      refine LeanExe.Dialect.loop_induction (n := D)
        (fun _ (st : Machine × UInt64 × UInt64 × UInt64) =>
          ∃ HH, st.1 = { fail m S_SPACE 0 with heap := HH }) ?_ ?_
      · by_cases hn : decide (ni < 0) = true
        · rw [ite_eq_left hn]; exact ⟨_, setChunkByte_with _ _ _ _⟩
        · rw [ite_eq_right hn]; exact ⟨(fail m S_SPACE 0).heap, rfl⟩
      · rintro _ st _ ⟨HH, hst⟩
        refine ⟨(Strings.setChunkByte st.1 st.2.1 st.2.2.1
          (StrNumeral.digitChar ((mag / st.2.2.2) % r))).heap, ?_⟩
        show Strings.setChunkByte st.1 st.2.1 st.2.2.1
          (StrNumeral.digitChar ((mag / st.2.2.2) % r)) = _
        rw [hst]
        exact setChunkByte_with _ _ _ _
    rw [hHH, fail_of_zero he.live]
    exact space rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
  · rw [hM, hval]
    set C := (W.length + 23) / 24 with hC
    have hroom : C < room m := by omega
    have hlt : ∀ q ≤ C, Fresh m q < M1.top.toNat := fun q hq => hal.lt q (by omega)
    have hshape := hfr.shape hm hC (by omega) hroom hlt
    obtain ⟨hdl, hd0⟩ := hshape.chain
    have hCpos : 0 < (freshSlots m C).length := by rw [freshSlots_length]; omega
    have hfc := hfr.chunks hm hext hroom
    have hsz : ∀ y ∈ freshSlots m C, y < M1.heap.size := fun y hy => (hfc y hy).2
    have hcs : ∀ y ∈ freshSlots m C, ¬ Used m.heap m.top.toNat y ∧ 1 ≤ y ∧
        kindByte (M1.heap[y]!).kind = K_CHUNK := fun y hy => (hfc y hy).1
    have hnot : Fresh m C ∉ freshSlots m C := Str.fresh_not_mem hm C
    have hfin : ∀ {H0 : Array Slot} {M0 : Machine} {ch0 off : UInt64}, M0 = { M1 with heap := H0 } →
        H0.size = M1.heap.size → (∀ x, x ∉ freshSlots m C → H0[x]! = M1.heap[x]!) →
        (∀ x : Nat, (H0[x]!).kind = (M1.heap[x]!).kind ∧ (H0[x]!).a = (M1.heap[x]!).a) →
        ChunkFn H0 (freshSlots m C)
          (fun p => if p < o then (StrNumeral.numberBytes ni r)[p]! else 0) →
        (0 < (freshSlots m C).length → ch0 = ref (freshSlots m C)[0]!) → off = UInt64.ofNat o →
        StepEndIO strCost T src φ m
          { (LeanExe.loop D (M0, ch0, off, pow) fun _ st =>
            (Strings.setChunkByte st.1 st.2.1 st.2.2.1
              (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
              Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1,
              st.2.2.2 / r)).1 with val := ref (Fresh m C), mode := RETURN } c w
          (.ret (Demos.Scheme.Semantics.Strings.newString s W true).1 k
            (Demos.Scheme.Semantics.Strings.newString s W true).2, w) := by
      intro H0 M0 ch0 off hM0 hsz0 hout0 hka0 hf0 hch hoff
      obtain ⟨HH, hloop, hHs, hout, hka, hfn⟩ := digits_loop (M1 := M1) hM0 hdl
        (Str.freshSlots_nodup hm C) hsz hsz0 hout0 hka0 hf0 hch hoff (by omega)
        (by rw [freshSlots_length]; omega) hBget hdig
      rw [hloop]
      have hx2 := Ext.write hext hHs hka hout hcs (hfr.noVec hal)
      have hfr2 : FreshStr HH m C W.length true := hfr.congr hka (by rw [hout _ hnot])
      have hch : ChunkChars HH (freshSlots m C) W := hfn.toChars
        (by rw [freshSlots_length]; omega) fun p hp => by
          rw [ite_eq_left (by omega)]; exact hBW p hp
      exact freshStr_end hT he hk hw rfl (by omega) hx2 hreg.k hroom hlt hfr2 hch
        (writeIntRadix_ascii (by omega) (by omega) n)
        (by show room m ≤ room M1 + _; have := hal.spent; omega)
    by_cases hn : decide (ni < 0) = true
    · simp only [hn, ↓reduceIte]
      have hd0' := hd0 hCpos
      have hw0 := ChunkFn.write (m := M1) hzero (Str.freshSlots_nodup hm C) hdl hsz (q := 0)
        (by rw [freshSlots_length]; omega) (b := 45) (by decide)
      obtain ⟨hsz', hslots⟩ := setChunkByte_heap M1 (c := (freshSlots m C)[0]!) (k := 0)
        (by have := hdl.get_lt (q := 0) hCpos; omega) (hsz _ (by
          rw [getElem!_pos _ 0 hCpos]; exact List.getElem_mem _)) (by omega) 45
      have hmem0 : (freshSlots m C)[0]! ∈ freshSlots m C := by
        rw [getElem!_pos _ 0 hCpos]; exact List.getElem_mem _
      have ho1' : o = 1 := by rw [ho, ite_eq_left hn]
      have e0 : Strings.setChunkByte M1 (fb M1.heap (ref (Fresh m C))) 0 45 =
          Strings.setChunkByte M1 (ref (freshSlots m C)[0]!) (UInt64.ofNat 0) 45 := by
        rw [hd0']; rfl
      rw [e0]
      refine hfin (ch0 := fb M1.heap (ref (Fresh m C))) (off := 1) (setChunkByte_with _ _ _ _) hsz'
        (fun x hx => (hslots x).2.2 (fun e => hx (e ▸ hmem0)))
        (fun x => ⟨(hslots x).1, (hslots x).2.1⟩) ?_ hd0 (by rw [ho1']; rfl)
      · refine (show ChunkFn (Strings.setChunkByte M1 (cursorAt (freshSlots m C) 0).1
          (cursorAt (freshSlots m C) 0).2 45).heap _ _ from hw0).congr fun p _ => ?_
        rw [ho1']
        by_cases hp : p = 0
        · rw [ite_eq_left hp, ite_eq_left (by omega), hp]
          rw [hB, getElem!_pos _ 0 (by rw [List.length_map]; omega), List.getElem_map]
          have hW0 : W[0]'(by omega) = 45 := by
            simp only [hW, Demos.Scheme.Semantics.Strings.writeIntRadix]
            have hneg : n < 0 := by
              have := StrNumeral.neg_eq h1 h2; rw [← hni] at this; rw [this] at hn
              simpa using hn
            simp [hneg]
          rw [hW0]; rfl
        · rw [ite_eq_right hp, ite_eq_right (show ¬ (p < 1) by omega)]
          split <;> rfl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have ho0 : o = 0 := by rw [ho, ite_eq_right hn]
      refine hfin (ch0 := fb M1.heap (ref (Fresh m C))) (off := 0) rfl rfl (fun _ _ => rfl)
        (fun _ => ⟨rfl, rfl⟩) (hzero.congr fun p _ => ?_) hd0 (by rw [ho0]; rfl)
      rw [ho0]
      simp

end StrSym

namespace StrSym

theorem apply_numberToString (v : Val) (rs : List Val) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .numberToString
      (v :: rs) k s =
      match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .numberToString (v :: rs) s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := rfl

theorem simple_numberToString (v : Val) (rs : List Val) (s : State) :
    Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum .numberToString
      (v :: rs) s =
      match (Demos.Scheme.Semantics.Strings.radixArg rs).bind
        (Demos.Scheme.Semantics.Strings.numberText v) with
      | some t => .ok (Demos.Scheme.Semantics.Strings.newString s t true)
      | none => .error (.error .wrongType) := rfl

theorem apply_stringToNumber (v : Val) (rs : List Val) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .stringToNumber
      (v :: rs) k s =
      match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .stringToNumber (v :: rs) s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := rfl

/-- `StrNumeral.cursorAt` steps the cursor of `StrText`. -/
theorem numeral_cursor (h : Array Slot) (c : UInt64 × UInt64) :
    ∀ k, StrNumeral.cursorAt h c k = (cursorStep h)^[k] c
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← numeral_cursor h c k]
    rfl

/-- `string->number` of a string of the bytes `bs` in a radix of 2, 8, 10, or 16: `#f`, an exact
integer, or a violation of the restriction, as the reference's `Strings.stringToNumber` gives. -/
theorem strNum_sim {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {s : State} {k : List Frame}
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k) (hw : WorldRep src m w)
    {X : UInt64} {cs : List Nat} {tg : Loc} {ls : List Loc} {mu : Bool} {rs : List Val}
    (hrd : StrRead m.heap X cs (Demos.Scheme.Semantics.Strings.chars s ls))
    {R : Nat} (hR : R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16)
    (hra : Demos.Scheme.Semantics.Strings.radixArg rs = some R) :
    StepEndIO strCost T src φ m (Strings.stringToNumber m X (UInt64.ofNat R)) c w
      (Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .stringToNumber
        (.str tg ls mu :: rs) k s, w) := by
  set bs := Demos.Scheme.Semantics.Strings.chars s ls with hbs
  have hl := hrd.lt
  have hfit := hrd.fits
  have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .stringToNumber (.str tg ls mu :: rs) k s =
      match Demos.Scheme.Semantics.Strings.stringToNumber Demos.Scheme.Semantics.Numeric.fixnum
        R bs s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := by
    rw [apply_stringToNumber]
    show (match (match Demos.Scheme.Semantics.Strings.radixArg rs with
      | some r => Demos.Scheme.Semantics.Strings.stringToNumber
          Demos.Scheme.Semantics.Numeric.fixnum r bs s
      | none => .error (.error .wrongType)) with
      | .ok (v, s) => Config.ret v k s
      | .error f => .fault f) = _
    rw [hra]
  rw [href]
  have hjoin := StrNumeral.stringToNumber_join m X (UInt64.ofNat R) (bs.map UInt8.toUInt64)
    (by rw [hrd.len, List.length_map]) (by simp; omega)
    (fun j hj => by
      rw [List.length_map] at hj
      rw [hrd.stringByte hj, List.getElem_map, getElem!_pos bs j hj])
    (fun p _ hpl j hj => by
      rw [List.length_map] at hj hpl
      have hp24 : p < 24 * cs.length := by omega
      rw [chunkAt_eq hrd.chain hrd.first hp24 (by omega), ofNat_mod24 (by omega),
        numeral_cursor]
      rw [show ((ref cs[p / 24]!, UInt64.ofNat (p % 24)) : UInt64 × UInt64) = cursorAt cs p from
          rfl,
        cursor_iter hrd.chain j (by omega), chunkByte_cursor m.heap hrd.chain (by omega),
        hrd.bytes (p + j) hj, List.getElem_map, getElem!_pos bs (p + j) hj])
  rw [hjoin]
  have hrel := StrNumeral.stringToNumber_bytes hR bs (by omega) s
  generalize StrNumeral.stringToNumberBytes (bs.map UInt8.toUInt64) (UInt64.ofNat R) = o at hrel
  generalize Demos.Scheme.Semantics.Strings.stringToNumber Demos.Scheme.Semantics.Numeric.fixnum
    R bs s = e at hrel
  cases hrel with
  | false => exact Str.retBool hk he hw false
  | int h1 h2 => exact Str.ret hk he (.int h1 h2) hw
  | range => exact Str.restriction he hw .range
  | number => exact Str.restriction he hw .number

end StrSym

open StrSym in
/-- `number->string` (§6.5.6) returns a fresh mutable string of the text of an exact integer in a
radix of 2, 8, 10, or 16. -/
theorem str_numberToString : StrSim .numberToString := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  have hm0 : Strings.stringsApply names m (strCode .numberToString) =
      if !isFix (if m.nargs == 2 then (if m.nargs == 2 then fa m.heap (fb m.heap m.args) else 0)
            else fa m.heap m.args) ||
          !Strings.isRadix (if m.nargs == 2 then fa m.heap m.args else mkFix 10) then
        fail m (S_ERROR + M_TYPE) 0
      else Strings.numberToString m (if m.nargs == 2 then (if m.nargs == 2 then
          fa m.heap (fb m.heap m.args) else 0) else fa m.heap m.args)
        (fixVal (if m.nargs == 2 then fa m.heap m.args else mkFix 10)).toUInt64 := rfl
  rw [hm0]
  have hcore : ∀ (fw rw : UInt64) (v : Val) (rs : List Val), args = v :: rs →
      ValRep φ m.heap m.top.toNat T fw v →
      ((∃ R, (R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) ∧ Strings.isRadix rw = true ∧
        Demos.Scheme.Semantics.Strings.radixArg rs = some R ∧
        (fixVal rw).toUInt64 = UInt64.ofNat R) ∨
      (Strings.isRadix rw = false ∧ Demos.Scheme.Semantics.Strings.radixArg rs = none)) →
      StepEndIO strCost T src φ m
        (if !isFix fw || !Strings.isRadix rw then fail m (S_ERROR + M_TYPE) 0
          else Strings.numberToString m fw (fixVal rw).toUInt64)
        (.apply (.proc tag (.prim (.strings .numberToString))) args k s) w
        (Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
          .numberToString args k s, w) := by
    intro fw rw v rs hargs hv hrad
    subst hargs
    have hcost : 16 ≤ stepCost strCost
        (.apply (.proc tag (.prim (.strings .numberToString))) (v :: rs) k s) := by
      rw [stepCost_str]; simp only [List.length_cons]; omega
    rw [apply_numberToString, simple_numberToString]
    rcases hrad with ⟨R, hR, hrw, hra, hfv⟩ | ⟨hrw, hra⟩
    · rw [hra, hrw, hfv, Str.isFix_eq hv]
      cases hiv : Str.isIntVal v with
      | true =>
        obtain ⟨n, rfl⟩ : ∃ n, v = .int n := by
          cases v <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hiv
        obtain ⟨rfl, h1, h2⟩ := Str.int_inv hv
        simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact numStr_sim hT he hk hw hR h1 h2 hcost
      | false =>
        have hnt : Demos.Scheme.Semantics.Strings.numberText v R = none := by
          cases v <;> first | rfl | simp [Str.isIntVal] at hiv
        simp only [Option.bind_some, hnt, Bool.not_false, Bool.not_true, Bool.or_false,
          ↓reduceIte]
        exact Str.wrongType he hw
    · rw [hra, hrw]
      simp only [Option.bind_none, Bool.not_false, Bool.or_true, ↓reduceIte]
      exact Str.wrongType he hw
  rcases one_or_two rfl hacc with ⟨v, rfl⟩ | ⟨v, rv, rfl⟩
  · have hn1 : (m.nargs == 2) = false := by rw [hn]; rfl
    rw [hn1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hcore _ _ v [] rfl (Str.arg1 ha)
      (Or.inl ⟨10, by omega, by decide, rfl, by decide⟩)
  · have hn2 : (m.nargs == 2) = true := by rw [hn]; rfl
    rw [hn2]
    simp only [↓reduceIte]
    obtain ⟨hy, hx⟩ := Str.args2 ha
    exact hcore _ _ v [rv] rfl hy (radix_spec hx)

open StrSym in
/-- `string->number` (§6.5.6) returns `#f`, an exact integer, or violates the restriction, as the
reader does for the string's bytes in a radix of 2, 8, 10, or 16. -/
theorem str_stringToNumber : StrSim .stringToNumber := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  have hm0 : Strings.stringsApply names m (strCode .stringToNumber) =
      if !isKind m.heap (if m.nargs == 2 then (if m.nargs == 2 then fa m.heap (fb m.heap m.args)
            else 0) else fa m.heap m.args) K_STRING ||
          !Strings.isRadix (if m.nargs == 2 then fa m.heap m.args else mkFix 10) then
        fail m (S_ERROR + M_TYPE) 0
      else Strings.stringToNumber m (if m.nargs == 2 then (if m.nargs == 2 then
          fa m.heap (fb m.heap m.args) else 0) else fa m.heap m.args)
        (fixVal (if m.nargs == 2 then fa m.heap m.args else mkFix 10)).toUInt64 := rfl
  rw [hm0]
  have hcore : ∀ (fw rw : UInt64) (v : Val) (rs : List Val), args = v :: rs →
      ValRep φ m.heap m.top.toNat T fw v →
      ((∃ R, (R = 2 ∨ R = 8 ∨ R = 10 ∨ R = 16) ∧ Strings.isRadix rw = true ∧
        Demos.Scheme.Semantics.Strings.radixArg rs = some R ∧
        (fixVal rw).toUInt64 = UInt64.ofNat R) ∨
      (Strings.isRadix rw = false ∧ Demos.Scheme.Semantics.Strings.radixArg rs = none)) →
      StepEndIO strCost T src φ m
        (if !isKind m.heap fw K_STRING || !Strings.isRadix rw then fail m (S_ERROR + M_TYPE) 0
          else Strings.stringToNumber m fw (fixVal rw).toUInt64)
        (.apply (.proc tag (.prim (.strings .stringToNumber))) args k s) w
        (Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
          .stringToNumber args k s, w) := by
    intro fw rw v rs hargs hv hrad
    subst hargs
    rw [Str.isString_eq hv]
    cases hsv : Str.isStrVal v with
    | false =>
      have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
          .stringToNumber (v :: rs) k s = .fault (.error .wrongType) := by
        cases v <;> first | rfl | simp [Str.isStrVal] at hsv
      rw [href]
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      exact Str.wrongType he hw
    | true =>
      obtain ⟨tg, ls, mu, rfl⟩ : ∃ tg ls mu, v = .str tg ls mu := by
        cases v <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hsv
      rcases hrad with ⟨R, hR, hrw, hra, hfv⟩ | ⟨hrw, hra⟩
      · rw [hrw, hfv]
        simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, cs, _, _, _, hrd, _, _⟩ := hv.strRead he.store
        exact strNum_sim he hk hw hrd hR hra
      · have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
            .stringToNumber (.str tg ls mu :: rs) k s = .fault (.error .wrongType) := by
          rw [apply_stringToNumber]
          show (match (match Demos.Scheme.Semantics.Strings.radixArg rs with
            | some r => Demos.Scheme.Semantics.Strings.stringToNumber
                Demos.Scheme.Semantics.Numeric.fixnum r
                (Demos.Scheme.Semantics.Strings.chars s ls) s
            | none => .error (.error .wrongType)) with
            | .ok (v, s) => Config.ret v k s
            | .error f => .fault f) = _
          rw [hra]
        rw [href, hrw]
        simp only [Bool.not_true, Bool.not_false, Bool.or_true, ↓reduceIte]
        exact Str.wrongType he hw
  rcases one_or_two rfl hacc with ⟨v, rfl⟩ | ⟨v, rv, rfl⟩
  · have hn1 : (m.nargs == 2) = false := by rw [hn]; rfl
    rw [hn1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hcore _ _ v [] rfl (Str.arg1 ha)
      (Or.inl ⟨10, by omega, by decide, rfl, by decide⟩)
  · have hn2 : (m.nargs == 2) = true := by rw [hn]; rfl
    rw [hn2]
    simp only [↓reduceIte]
    obtain ⟨hy, hx⟩ := Str.args2 ha
    exact hcore _ _ v [rv] rfl hy (radix_spec hx)

end Demos.Scheme.Refinement
