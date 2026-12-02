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
    have hkb : kindByte (m.heap[i]!).kind = K_SYMBOL := by
      rw [hi.2.1]; exact kindByte_symbol _ (kwCode_lt bs)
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
    obtain ⟨x, hx, -⟩ := he.symsWf i ho.2.2.1 hkb
    have hxb := (hcmp i x hx).mp hc1
    subst hxb
    exact Or.inl ⟨hne, ⟨i, by rw [ho.1]; exact hx⟩⟩

/-! ## A new symbol -/

/-- The machine after `stringToSymbol` allocates in `M` a new symbol whose spelling is the string
`sp` and whose code in the table is `c`, and returns it. -/
def newSym (M : Machine) (sp c : UInt64) : Machine :=
  let M3 := allocSlot M (mkKind K_SYMBOL (kwOf c) 0) sp (valueOf c) M.syms 0
  { M3 with syms := M3.val, val := M3.val, mode := RETURN }

theorem newSym_eq {M : Machine} (hf : M.free = NONE) (hlt : M.top < M.cap) (sp c : UInt64) :
    newSym M sp c = { M with
      heap := M.heap.set! M.top.toNat (Slot.mk (mkKind K_SYMBOL (kwOf c) 0) sp (valueOf c) M.syms 0)
      top := M.top + 1, val := mkRef M.top, syms := mkRef M.top, mode := RETURN } := by
  unfold newSym; rw [allocSlot_ok hf hlt]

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
  have hit : i < M.top.toNat := hs.1.2.2.1
  have hkb : kindByte (M.heap[i]!).kind = K_SYMBOL := by
    rw [hs.2.1]; exact kindByte_symbol _ (kwCode_lt x)
  have hlt : i < m.top.toNat := by
    by_contra hn; exact hx.noSym i (by omega) hit hkb
  rw [hx.agree i hlt] at hkb
  obtain ⟨x', hx', -⟩ := he.symsWf i hlt hkb
  have : x' = x := SymObj.unique ⟨i, hx'.keep (hx.keep φ) hx.top⟩ ⟨i, hs⟩
  rw [← this]; exact hx'

/-- The invariants of evaluation after a new symbol at slot `M.top` whose spelling is new, given
the map `φ'` of the new symbol's top-level location, if it has one. -/
theorem EvalOk.newSymbol_of {φ φ' : LocMap} {T : TopRel} {M N : Machine} {s : State}
    (he : EvalOk φ T M s) {bs : List UInt8} (hasc : ∀ b ∈ bs, b < 128)
    (hno : ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i bs)
    (hinv : Inv N) (hlive : N.status = 0) (htop : N.top.toNat = M.top.toNat + 1)
    (hag : ∀ i < M.top.toNat, N.heap[i]! = M.heap[i]!)
    (hkind : (N.heap[M.top.toNat]!).kind = mkKind K_SYMBOL (kwCode bs) 0)
    (hc : (N.heap[M.top.toNat]!).c = M.syms) (hsyms : N.syms = ref M.top.toNat)
    (hnew : SymAt N.heap (M.top.toNat + 1) (ref M.top.toNat) M.top.toNat bs)
    (hmap : MapOk φ' (M.top.toNat + 1)) (hsub : φ.Sub φ')
    (hstore : StoreRep φ' N.heap (M.top.toNat + 1) T s)
    (hgl : ((N.heap[M.top.toNat]!).b = UNBOUND ∧ s.global bs = none ∧
        ∀ l, φ' l ≠ some (.field M.top.toNat 1)) ∨
      ∃ l, s.global bs = some l ∧ φ' l = some (.field M.top.toNat 1))
    (hφ' : ∀ l p, φ' l = some p → φ l = none →
      p = .field M.top.toNat 1 ∧ s.global bs = some l) :
    EvalOk φ' T N s := by
  set u := M.top.toNat with hu
  have hk : ∀ ψ, Keep ψ M.heap u N.heap := fun ψ => keep_of_agree ψ hag
  have hold : ∀ i x, SymAt N.heap (u + 1) (ref i) i x → i ≠ u → SymAt M.heap u (ref i) i x := by
    intro i x hx hiu
    have hit : i < u := by have := hx.1.2.2.1; omega
    have hkb' : kindByte (M.heap[i]!).kind = K_SYMBOL := by
      rw [← hag i hit, hx.2.1]; exact kindByte_symbol _ (kwCode_lt x)
    obtain ⟨x', hx', -⟩ := he.symsWf i hit hkb'
    have : x' = x := SymObj.unique ⟨i, hx'.keep (hk (fun _ => none)) (by omega)⟩ ⟨i, hx⟩
    rw [← this]; exact hx'
  have hspell : ∀ x, SymAt N.heap (u + 1) (ref u) u x → x = bs := fun x hx =>
    SymObj.unique ⟨u, hx⟩ ⟨u, hnew⟩
  have hkbu : kindByte (N.heap[u]!).kind = K_SYMBOL := by
    rw [hkind]; exact kindByte_symbol _ (kwCode_lt bs)
  have hfbs := he.fresh bs hno
  refine ⟨hinv, hlive, by rw [htop]; exact hmap, by rw [htop]; exact hstore, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [htop]
    intro i x hx
    by_cases hiu : i = u
    · subst hiu
      rw [hspell x hx]
      exact hgl
    · have hx' := hold i x hx hiu
      have hit : i < u := hx'.1.2.2.1
      rcases he.globals i x hx' with ⟨hb, hn, hno'⟩ | ⟨l, hl, hp⟩
      · refine Or.inl ⟨by rw [hag i hit]; exact hb, hn, fun l e => ?_⟩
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
  · rw [htop]
    intro a b x ha hb
    by_cases hau : a = u <;> by_cases hbu : b = u
    · rw [hau, hbu]
    · subst hau
      rw [hspell x ha] at hb
      exact absurd (hold b bs hb hbu) (hno b)
    · subst hbu
      rw [hspell x hb] at ha
      exact absurd (hold a bs ha hau) (hno a)
    · exact he.syms a b x (hold a x ha hau) (hold b x hb hbu)
  · rw [htop]
    intro i hi hkb
    by_cases hiu : i = u
    · subst hiu; exact ⟨bs, hnew, hasc⟩
    · have hit : i < u := by omega
      rw [hag i hit] at hkb
      obtain ⟨x, hx, hb⟩ := he.symsWf i hit hkb
      exact ⟨x, hx.keep (hk (fun _ => none)) (by omega), hb⟩
  · rw [htop, hsyms]
    obtain ⟨is, hl, hnd, hall⟩ := he.chain
    have hmem := SymList.mem hl
    refine ⟨u :: is, ⟨hnew.1, hkbu, by rw [hc]; exact hl.keep (hk (fun _ => none)) (by omega) is⟩,
      List.nodup_cons.mpr ⟨fun hm => by have := (hmem u hm).1.2.2.1; omega, hnd⟩,
      fun i h1 h2 hkb => ?_⟩
    by_cases hiu : i = u
    · rw [hiu]; exact List.mem_cons_self
    · have hit : i < u := by omega
      rw [hag i hit] at hkb
      exact List.mem_cons_of_mem _ (hall i h1 hit hkb)
  · rw [htop]
    intro x hx
    have hx0 : ∀ i, ¬ SymAt M.heap u (ref i) i x := fun i hi =>
      hx i (hi.keep (hk (fun _ => none)) (by omega))
    have hxb : x ≠ bs := by rintro rfl; exact hx u hnew
    obtain ⟨hg0, hr0⟩ := he.fresh x hx0
    refine ⟨hg0, fun l hl => ⟨?_, (hr0 l hl).2⟩⟩
    cases e : φ' l with
    | none => rfl
    | some p =>
      obtain ⟨_, hgb⟩ := hφ' l p e (hr0 l hl).1
      exact absurd (init_global_inj (hg0 ▸ hl) (hfbs.1 ▸ hgb)) hxb
  · rw [htop]
    exact he.links.keep (hk (fun _ => none)) (by omega) fun i c h1 h2 hli => by
      have hiu : i = u := by omega
      subst hiu
      rcases hli with ⟨hk1 | hk1, _⟩ | ⟨hk1, _⟩ <;> rw [hkbu] at hk1 <;>
        exact absurd hk1 (by decide)

/-- A new symbol whose spelling `bs` no symbol has, with the keyword code and the top-level value
that the table gives the spelling: the invariants of evaluation hold with the spelling's initial
top-level location, if it has one, at the new symbol's field `b`. -/
theorem EvalOk.newSymbol {φ : LocMap} {T : TopRel} {M : Machine} {s : State}
    (he : EvalOk φ T M s) (hlt : M.top < M.cap) {j : Nat} {cs : List Nat} {bs : List UInt8}
    (hsp : StrShape M.heap M.top.toNat false (ref j) j bs.length cs) (hsb : StrBytes M.heap cs bs)
    (hasc : ∀ b ∈ bs, b < 128) (hno : ∀ i, ¬ SymAt M.heap M.top.toNat (ref i) i bs)
    (hT : T.Stable) :
    ∃ φ', Grows φ φ' M.heap M.top.toNat ∧
      EvalOk φ' T (newSym M (ref j) ((codeOfName bs).getD 0)) s ∧
      SymAt (newSym M (ref j) ((codeOfName bs).getD 0)).heap (M.top.toNat + 1)
        (ref M.top.toNat) M.top.toNat bs := by
  have hm := he.inv
  set u := M.top.toNat with hu
  set c := (codeOfName bs).getD 0 with hcd
  set N := newSym M (ref j) c with hN
  have hkw : kwOf c = kwCode bs := kwOf_eq bs
  have hNeq := newSym_eq hm.free hlt (ref j) c
  have hlt' : u < M.cap.toNat := hlt
  have hcap := hm.cap_le
  have hu1 : 1 ≤ u := hm.top_pos
  have hsz : u < M.heap.size := by rw [hm.size]; exact hlt'
  have hget : ∀ i, N.heap[i]! = if i = u then
      ⟨mkKind K_SYMBOL (kwCode bs) 0, ref j, valueOf c, M.syms, 0⟩ else M.heap[i]! := by
    intro i; rw [hN, hNeq, ← hkw]; exact set_get hsz _ i
  have hag : ∀ i < u, N.heap[i]! = M.heap[i]! := fun i hi => by
    rw [hget, ite_eq_right (by omega)]
  have hNu : N.heap[u]! = ⟨mkKind K_SYMBOL (kwCode bs) 0, ref j, valueOf c, M.syms, 0⟩ := by
    rw [hget, ite_eq_left rfl]
  have htop : N.top.toNat = u + 1 := by rw [hN, hNeq]; exact top_succ_toNat hm hlt
  have hinv : Inv N := by
    have := allocSlot_inv hm (mkKind K_SYMBOL (kwOf c) 0) (ref j) (valueOf c) M.syms 0
    rw [allocSlot_ok hm.free hlt] at this
    rw [hN, hNeq]
    exact this.of_eq rfl rfl rfl rfl rfl rfl
  have hlive : N.status = 0 := by rw [hN, hNeq]; exact he.live
  have hsyms : N.syms = ref u := by
    rw [hN, hNeq]; exact mkRef_eq_ref (by have := hm.top_lt; omega)
  have hk : Keep (fun _ => none) M.heap u N.heap := keep_of_agree _ hag
  have hnew : SymAt N.heap (u + 1) (ref u) u bs := by
    refine ⟨⟨rfl, hu1, by omega, by omega⟩, by rw [hNu], j, cs, ?_, ?_⟩
    · rw [hNu]; exact hsp.keep hk (by omega)
    · intro q hq
      rw [payload_keep (by decide) hsp.2.2.2.2.2 hk hq]
      exact hsb q hq
  have hkind : (N.heap[u]!).kind = mkKind K_SYMBOL (kwCode bs) 0 := by rw [hNu]
  have hcN : (N.heap[u]!).c = M.syms := by rw [hNu]
  obtain ⟨hfg, hfr⟩ := he.fresh bs hno
  obtain ⟨hpos, hneg⟩ := valueOf_spec bs
  by_cases hcode : 64 ≤ c ∧ c < 1000
  · obtain ⟨l, p, hgl, hrd, hpr⟩ := hpos hcode
    have hgs : s.global bs = some l := hfg.trans hgl
    obtain ⟨hφl, hrl⟩ := hfr l hgs
    have hvalue : valueOf c = mkPrim c := by
      unfold valueOf; rw [ite_eq_left (by simp [hcode.1, hcode.2])]
    have hg : Grows φ (φ.set l (.field u 1)) M.heap u := Grows.set_fresh hφl rfl le_rfl
    have hset : ∀ l' q, φ.set l (.field u 1) l' = some q → φ l' = none → l' = l ∧ q = .field u 1 :=
      fun l' q e e' => by
        unfold LocMap.set at e
        by_cases h1 : l' = l
        · rw [ite_eq_left h1] at e; exact ⟨h1, (Option.some.inj e).symm⟩
        · rw [ite_eq_right h1, e'] at e; cases e
    have hstore : StoreRep (φ.set l (.field u 1)) N.heap (u + 1) T s := by
      refine StoreRep.grow hT he.store hag hg (by omega) he.map (List.prefix_refl _)
        fun l' q e e' => ?_
      obtain ⟨rfl, rfl⟩ := hset l' q e e'
      refine ⟨FreshGlobals.lt he.fresh hno hgs, ?_⟩
      show ValRep _ N.heap (u + 1) T ((N.heap[u]!).field 1) (s.read l')
      rw [hNu, hrl, hrd]
      show ValRep _ N.heap (u + 1) T (valueOf c) _
      rw [hvalue]
      exact .prim hpr (LocMap.set_sub hφl _ _ _ (he.map.prims p c hpr))
    refine ⟨φ.set l (.field u 1), hg, ?_, hnew⟩
    exact EvalOk.newSymbol_of he hasc hno hinv hlive htop hag hkind hcN hsyms hnew
      (he.map.set_fresh (by omega) hφl rfl le_rfl (by omega)) (LocMap.set_sub hφl _) hstore
      (Or.inr ⟨l, hgs, by unfold LocMap.set; rw [ite_eq_left rfl]⟩)
      fun l' q e e' => by
        obtain ⟨rfl, rfl⟩ := hset l' q e e'
        exact ⟨rfl, hgs⟩
  · have hgs : s.global bs = none := hfg.trans (hneg hcode)
    have hvalue : valueOf c = UNBOUND := by
      unfold valueOf
      rw [ite_eq_right (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hcode)]
    refine ⟨φ, Grows.refl φ M.heap u, ?_, hnew⟩
    exact EvalOk.newSymbol_of he hasc hno hinv hlive htop hag hkind hcN hsyms hnew
      (he.map.mono (by omega)) (fun _ _ e => e)
      (StoreRep.grow hT he.store hag (Grows.refl φ M.heap u) (by omega) he.map
        (List.prefix_refl _) fun l q e e' => by rw [e] at e'; cases e')
      (Or.inl ⟨by rw [hNu]; exact hvalue, hgs, fun l e => by
        have := he.map.below l _ u e rfl; omega⟩)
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

/-- A call that ends out of space when the arena lacks the rule's cost in free slots, with the
registers of `EvalRegs` unchanged. -/
theorem space {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (hst : m'.status = S_SPACE)
    (hr : EvalRegs m m') (hcap : m.cap.toNat < m.top.toNat + stepCost pc c) :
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
chunks and header `newString` and the writes of its bytes left in `M`. -/
theorem freshStr_end {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m M : Machine}
    {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State} {k : List Frame}
    (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hw : WorldRep src m w) {n : Nat} {mu : Bool} {bs : List UInt8} (hlen : bs.length = n)
    (hn : n < 2 ^ 32) (hx : Ext m M) (hkM : M.k = m.k)
    (htop : M.top.toNat = m.top.toNat + (n + 23) / 24 + 1)
    (hf : FreshStr M.heap m.top.toNat ((n + 23) / 24) n mu)
    (hb : ChunkChars M.heap (freshSlots m.top.toNat ((n + 23) / 24)) bs)
    (hascii : ∀ c ∈ bs, c < 128) (hcost : (n + 23) / 24 + 1 ≤ stepCost strCost c) :
    StepEndIO strCost T src φ m
      { M with val := ref (m.top.toNat + (n + 23) / 24), mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s bs mu).1 k
        (Demos.Scheme.Semantics.Strings.newString s bs mu).2, w) := by
  obtain ⟨hg, hev, hvr⟩ := EvalOk.freshString hT he hx hlen hn htop hf hb hascii
  refine StepEnd.io hw (stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
    ⟨rfl, hvr, ?_, hev.of_regs _ RETURN⟩ (by show M.top.toNat ≤ _; omega))
  show KontRep _ M.heap M.top.toNat T M.k k
  rw [hkM]; exact Ext.kontG hT hx hg hk

theorem stepCost_str (tag : Loc) (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val)
    (k : List Frame) (s : State) :
    stepCost strCost (.apply (.proc tag (.prim (.strings op))) args k s) =
      8 * (args.length + 1) + 4 * copyLen s args + strShare op args s := rfl

/-- A fresh immutable copy of the bytes `bs` of the string `X`: out of space before any
allocation, or the arena extended by the string with its bytes. -/
theorem copyFresh {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {X : UInt64} {i : Nat} {cs : List Nat} {mu : Bool} {bs : List UInt8}
    (hsh : StrShape m.heap m.top.toNat mu X i bs.length cs) (hrd : StrRead m.heap X cs bs) :
    (m.cap.toNat < m.top.toNat + (bs.length + 23) / 24 + 1 ∧
      Strings.newString m (UInt64.ofNat bs.length) 0 0 = fail m S_SPACE 0) ∨
    (∃ H Tp H2, Strings.newString m (UInt64.ofNat bs.length) 0 0 =
        { m with heap := H, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } ∧
      Strings.copyBytes
          { m with heap := H, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } X 0
          (ref (m.top.toNat + (bs.length + 23) / 24)) 0 (UInt64.ofNat bs.length) =
        { m with heap := H2, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } ∧
      Tp.toNat = m.top.toNat + (bs.length + 23) / 24 + 1 ∧
      Ext m { m with heap := H2, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } ∧
      FreshStr H2 m.top.toNat ((bs.length + 23) / 24) bs.length false ∧
      ChunkFn H2 (freshSlots m.top.toNat ((bs.length + 23) / 24)) (padded bs)) := by
  have hm := he.inv
  have hn : bs.length < 2 ^ 32 := hsh.2.2.2.1
  have hns := newString_fresh hm he.live hn (b := 0) (by decide) false
  rw [strFlag_false] at hns
  rcases hns with hF | ⟨hcap, H, Tp, hM, hTp, hext, hfr, hzero⟩
  · exact Or.inl hF
  right
  set t := m.top.toNat with ht
  set C := (bs.length + 23) / 24 with hC
  set M1 : Machine := { m with heap := H, top := Tp, val := ref (t + C) } with hM1
  have htp : 1 ≤ t := hm.top_pos
  have hcl := hm.cap_le
  have hXi : X = ref i := hsh.1.1
  have hit : i < t := hsh.1.2.2.1
  have hsrc : StrRead M1.heap X cs bs := hrd.congr
    (by rw [hXi, slotAt_ref _ (by omega), slotAt_ref _ (by omega)]; exact hext.agree i hit)
    (fun y hy => hext.agree y (hsh.chunk hy).1)
  have hshape := hfr.shape htp hC hn (T := Tp.toNat) (by omega) (by omega)
  obtain ⟨hdl, hd0⟩ := hshape.chain
  have hsz : ∀ y ∈ freshSlots t C, y < H.size := fun y hy => by
    rw [hext.inv.size]
    have := (mem_freshSlots.mp hy).2
    show y < m.cap.toNat
    omega
  obtain ⟨H2, hcp, hsz2, hout2, hka2, hfn2⟩ := copyBytes_spec (m := M1) hsrc hdl hd0
    (freshSlots_nodup t C) (fun y hy hy' => by
      have := (hsh.chunk hy).1; have := (mem_freshSlots.mp hy').1; omega)
    hsz hzero (P := 0) (Q := 0) (N := bs.length) (by omega)
    (by rw [freshSlots_length]; omega) (by omega)
  have hcs : ∀ y ∈ freshSlots t C, t ≤ y ∧ kindByte (M1.heap[y]!).kind = K_CHUNK := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_freshSlots.mp hy
    refine ⟨h1, ?_⟩
    show kindByte (H[y]!).kind = K_CHUNK
    rw [show y = t + (y - t) by omega, (hfr.2.2.2 (y - t) (by omega)).1]
    exact kindByte_strChunk false
  have hx2 := Ext.write hext hsz2 hka2 hout2 hcs
  have hnot : t + C ∉ freshSlots t C := fun hm' => by
    have := (mem_freshSlots.mp hm').2; omega
  refine ⟨H, Tp, H2, hM, hcp, hTp, hx2, hfr.congr hka2 (by rw [hout2 _ hnot]), ?_⟩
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
      ⟨H, Tp, H2, hM, hcp, hTp, hx2, hfr2, hfn2⟩
    · rw [hF]
      obtain ⟨H, hH⟩ := copyBytes_heap (fail m S_SPACE 0) (m.heap[i]!).a 0 (fail m S_SPACE 0).val 0
        (UInt64.ofNat x.length)
      rw [hH, fail_of_zero he.live]
      exact space rfl ⟨rfl, rfl, rfl, rfl⟩ (by omega)
    · rw [hM]
      have hcp' : Strings.copyBytes
          { m with heap := H, top := Tp, val := ref (m.top.toNat + (x.length + 23) / 24) }
          (m.heap[i]!).a 0
          ({ m with heap := H, top := Tp, val := ref (m.top.toNat + (x.length + 23) / 24) } :
            Machine).val 0
          (UInt64.ofNat x.length) = _ := hcp
      rw [hcp']
      exact freshStr_end hT he hk hw rfl hsh.2.2.2.1 hx2 rfl hTp hfr2
        (hfn2.chars (by rw [freshSlots_length]; omega)) (he.sym_ascii ⟨i, hi⟩) hcost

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
    rcases copyFresh he hsh hrd with ⟨hcap, hF⟩ | ⟨H, Tp, H2, hM, hcp, hTp, hx2, hfr2, hfn2⟩
    · rw [hF]
      obtain ⟨H, hH⟩ := copyBytes_heap (fail m S_SPACE 0) X 0 (fail m S_SPACE 0).val 0
        (UInt64.ofNat bs.length)
      rw [hH]
      have hs0 : ({ fail m S_SPACE 0 with heap := H } : Machine).status = S_SPACE := by
        rw [fail_of_zero he.live]
      obtain ⟨hst, hreg⟩ := newSym_space hs0 (fail m S_SPACE 0).val ((codeOfName bs).getD 0)
      refine space hst (EvalRegs.trans ?_ hreg) (by omega)
      rw [fail_of_zero he.live]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hM]
      have hcp' : Strings.copyBytes
          { m with heap := H, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } X 0
          ({ m with heap := H, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } :
            Machine).val 0
          (UInt64.ofNat bs.length) = _ := hcp
      rw [hcp']
      set M2 : Machine :=
        { m with heap := H2, top := Tp, val := ref (m.top.toNat + (bs.length + 23) / 24) } with hM2
      show StepEndIO strCost T src φ m
        (newSym M2 (ref (m.top.toNat + (bs.length + 23) / 24)) ((codeOfName bs).getD 0)) _ w _
      set t := m.top.toNat with ht
      set C := (bs.length + 23) / 24 with hC
      by_cases hlt2 : M2.top < M2.cap
      · have he2 := hx2.evalOk hT he
        have hu : M2.top.toNat = t + C + 1 := hTp
        have hsp : StrShape M2.heap M2.top.toNat false (ref (t + C)) (t + C) bs.length
            (freshSlots t C) := by
          rw [hu]; exact hfr2.shape hm.top_pos hC hsh.2.2.2.1 (by omega) (by
            have := hx2.inv.cap_le; have : M2.top.toNat < M2.cap.toNat := hlt2; omega)
        have hno2 : ∀ i, ¬ SymAt M2.heap M2.top.toNat (ref i) i bs := fun i hi =>
          hno i (Ext.symAt_back he hx2 hi)
        obtain ⟨φ', hg, hev, hsym⟩ := EvalOk.newSymbol he2 hlt2 hsp hfn2.strBytes hasc hno2 hT
        have hNeq := newSym_eq hx2.inv.free hlt2 (ref (t + C)) ((codeOfName bs).getD 0)
        set N := newSym M2 (ref (t + C)) ((codeOfName bs).getD 0) with hN
        have hNtop : N.top.toNat = M2.top.toNat + 1 := by
          rw [hNeq]; exact top_succ_toNat hx2.inv hlt2
        have hagN : ∀ i < t, N.heap[i]! = m.heap[i]! := fun i hi => by
          rw [hNeq, set_get (by rw [hx2.inv.size]; exact hlt2), ite_eq_right (by omega)]
          exact hx2.agree i hi
        have hgm : Grows φ φ' m.heap t := Grows.of_ext hx2 hg
        have hkeep : Keep φ' m.heap t N.heap := keep_of_agree φ' hagN
        have hregs : EvalRegs m N := by rw [hNeq]; exact ⟨rfl, rfl, rfl, rfl⟩
        have hval : N.val = ref M2.top.toNat := by
          rw [hNeq]; exact mkRef_eq_ref (by have := hx2.inv.top_lt; omega)
        have hkN : N.k = m.k := by rw [hNeq]
        refine StepEnd.io hw ⟨φ', hgm, hkeep, hregs, Or.inr ⟨⟨by rw [hNeq], ?_, ?_, hev⟩, ?_⟩⟩
        · rw [hval, hNtop]; exact .sym ⟨_, hsym⟩
        · rw [hkN]
          exact hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkeep hgm (by omega) hr) hkeep hgm
            (by omega)
        · rw [hNtop, hu]; omega
      · have hst : (newSym M2 (ref (t + C)) ((codeOfName bs).getD 0)).status = S_SPACE := by
          unfold newSym; rw [allocSlot_full hx2.inv.free hlt2, fail_of_zero hx2.live]
        have hreg : EvalRegs m (newSym M2 (ref (t + C)) ((codeOfName bs).getD 0)) := by
          unfold newSym; rw [allocSlot_full hx2.inv.free hlt2, fail_of_zero hx2.live]
          exact ⟨rfl, rfl, rfl, rfl⟩
        refine space hst hreg ?_
        have : ¬ (Tp.toNat < m.cap.toNat) := hlt2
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
  rcases hns with ⟨hcap, hF⟩ | ⟨hcap, H, Tp, hM, hTp, hext, hfr, hzero⟩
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
  · rw [hM]
    dsimp only
    set t := m.top.toNat with ht
    set C := (W.length + 23) / 24 with hC
    set M1 : Machine := { m with heap := H, top := Tp, val := ref (t + C) } with hM1
    have htp : 1 ≤ t := hm.top_pos
    have hcl := hm.cap_le
    have hshape := hfr.shape htp hC (by omega) (T := Tp.toNat) (by omega) (by omega)
    obtain ⟨hdl, hd0⟩ := hshape.chain
    have hCpos : 0 < (freshSlots t C).length := by rw [freshSlots_length]; omega
    have hsz : ∀ y ∈ freshSlots t C, y < H.size := fun y hy => by
      rw [hext.inv.size]
      have := (mem_freshSlots.mp hy).2
      show y < m.cap.toNat
      omega
    have hcs : ∀ y ∈ freshSlots t C, t ≤ y ∧ kindByte (M1.heap[y]!).kind = K_CHUNK := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_freshSlots.mp hy
      refine ⟨hy1, ?_⟩
      show kindByte (H[y]!).kind = K_CHUNK
      rw [show y = t + (y - t) by omega, (hfr.2.2.2 (y - t) (by omega)).1]
      exact kindByte_strChunk true
    have hnot : t + C ∉ freshSlots t C := fun hm' => by
      have := (mem_freshSlots.mp hm').2; omega
    have hfin : ∀ {H0 : Array Slot} {M0 : Machine} {ch0 off : UInt64}, M0 = { M1 with heap := H0 } →
        H0.size = H.size → (∀ x, x ∉ freshSlots t C → H0[x]! = H[x]!) →
        (∀ x : Nat, (H0[x]!).kind = (H[x]!).kind ∧ (H0[x]!).a = (H[x]!).a) →
        ChunkFn H0 (freshSlots t C)
          (fun p => if p < o then (StrNumeral.numberBytes ni r)[p]! else 0) →
        (0 < (freshSlots t C).length → ch0 = ref (freshSlots t C)[0]!) → off = UInt64.ofNat o →
        StepEndIO strCost T src φ m
          { (LeanExe.loop D (M0, ch0, off, pow) fun _ st =>
            (Strings.setChunkByte st.1 st.2.1 st.2.2.1
              (StrNumeral.digitChar ((mag / st.2.2.2) % r)),
              Strings.nextChunk st.1.heap st.2.1 st.2.2.1, Strings.nextOffset st.2.2.1,
              st.2.2.2 / r)).1 with val := ref (t + C), mode := RETURN } c w
          (.ret (Demos.Scheme.Semantics.Strings.newString s W true).1 k
            (Demos.Scheme.Semantics.Strings.newString s W true).2, w) := by
      intro H0 M0 ch0 off hM0 hsz0 hout0 hka0 hf0 hch hoff
      obtain ⟨HH, hloop, hHs, hout, hka, hfn⟩ := digits_loop (M1 := M1) hM0 hdl
        (freshSlots_nodup t C) hsz hsz0 hout0 hka0 hf0 hch hoff (by omega)
        (by rw [freshSlots_length]; omega) hBget hdig
      rw [hloop]
      have hx2 := Ext.write hext hHs hka hout hcs
      have hfr2 : FreshStr HH t C W.length true := hfr.congr hka (by rw [hout _ hnot])
      have hch : ChunkChars HH (freshSlots t C) W := hfn.toChars
        (by rw [freshSlots_length]; omega) fun p hp => by
          rw [ite_eq_left (by omega)]; exact hBW p hp
      exact freshStr_end hT he hk hw rfl (by omega) hx2 rfl hTp hfr2 hch
        (writeIntRadix_ascii (by omega) (by omega) n) (by omega)
    by_cases hn : decide (ni < 0) = true
    · simp only [hn, ↓reduceIte]
      have hd0' := hd0 hCpos
      have hw0 := ChunkFn.write (m := M1) hzero (freshSlots_nodup t C) hdl hsz (q := 0)
        (by rw [freshSlots_length]; omega) (b := 45) (by decide)
      obtain ⟨hsz', hslots⟩ := setChunkByte_heap M1 (c := (freshSlots t C)[0]!) (k := 0)
        (by have := hdl.get_lt (q := 0) hCpos; omega) (hsz _ (by
          rw [getElem!_pos _ 0 hCpos]; exact List.getElem_mem _)) (by omega) 45
      have hmem0 : (freshSlots t C)[0]! ∈ freshSlots t C := by
        rw [getElem!_pos _ 0 hCpos]; exact List.getElem_mem _
      have ho1' : o = 1 := by rw [ho, ite_eq_left hn]
      have e0 : Strings.setChunkByte M1 (fb H (ref (t + C))) 0 45 =
          Strings.setChunkByte M1 (ref (freshSlots t C)[0]!) (UInt64.ofNat 0) 45 := by
        rw [hd0']; rfl
      rw [e0]
      refine hfin (ch0 := fb H (ref (t + C))) (off := 1) (setChunkByte_with _ _ _ _) hsz'
        (fun x hx => (hslots x).2.2 (fun e => hx (e ▸ hmem0)))
        (fun x => ⟨(hslots x).1, (hslots x).2.1⟩) ?_ hd0 (by rw [ho1']; rfl)
      · refine (show ChunkFn (Strings.setChunkByte M1 (cursorAt (freshSlots t C) 0).1
          (cursorAt (freshSlots t C) 0).2 45).heap _ _ from hw0).congr fun p _ => ?_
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
      refine hfin (ch0 := fb H (ref (t + C))) (off := 0) rfl rfl (fun _ _ => rfl)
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
