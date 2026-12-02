module

public import Demos.Scheme.Refinement.StrChars

@[expose] public section

/-! Strings in chunks: the lemmas that the procedures of strings share.

A string of the reference is `.str tag ls m`, and `ValRep` places character `j` on byte `j % 24`
of chunk `cs[j / 24]`.  `StrRead h w cs bs` states what the functions of `Machine/Strings.lean`
read of a string at the word `w`: its length, its chunks `cs` linked by field `a`, and its bytes
`bs` at their places.  A string value of the reference (`ValRep.strRead`) and the spelling of a
symbol (`SymAt.strRead`) meet it.  From it, `stringByte`, `chunkAt`, and a cursor of
`chunkByte`, `nextChunk`, and `nextOffset` read the bytes (`StrRead.stringByte`,
`cursor_iter`), and `compareStrings` is the order `Strings.compareBytes` of the bytes
(`compareStrings_eq`).

`newString` allocates the chunks of a string and its header, or runs out of space before any
allocation (`newString_spec`, `newString_fresh`).  `setChunkByte`, `copyBytes`, and
`fillFromList` write the byte places of the fresh chunks, stated as a function of the position
(`ChunkFn.write`, `copyBytes_spec`, `fillFromList_spec`), and keep the extension of the arena
(`Ext.write`).  The fresh string with its bytes represents the reference's `Strings.newString`
under the map `strMap`, which places the string's identity on the header and its characters'
locations on the chunks' bytes (`EvalOk.freshString`).  A write of a character into a mutable
string is the reference's store write (`EvalOk.writeByte`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Bytes of words -/

/-- Byte `r` of a word as a number. -/
theorem byte_toNat (w : UInt64) {r : Nat} (hr : r < 8) :
    ((w >>> UInt64.ofNat (8 * r)) &&& 255).toNat = w.toNat / 2 ^ (8 * r) % 256 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight,
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    Nat.mod_eq_of_lt (by omega : 8 * r < 64), Nat.shiftRight_eq_div_pow,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The word `w` with byte `r` replaced by `b`, as `setChunkByte` writes it. -/
def setByte (w b : UInt64) (r : Nat) : UInt64 :=
  (w &&& ((18446744073709551615 : UInt64) ^^^ ((255 : UInt64) <<< UInt64.ofNat (8 * r)))) |||
    (b <<< UInt64.ofNat (8 * r))

theorem testBit_setByte (w b : UInt64) {r : Nat} (hr : r < 8) (hb : b < 256) (i : Nat) :
    (setByte w b r).toNat.testBit i =
      if 8 * r ≤ i ∧ i < 8 * r + 8 then b.toNat.testBit (i - 8 * r) else w.toNat.testBit i := by
  have hs : (UInt64.ofNat (8 * r)).toNat % 64 = 8 * r := by
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega
  have hb' : b.toNat < 2 ^ 8 := hb
  unfold setByte
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftLeft, hs, show (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 from rfl,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl]
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have hw : ∀ j, 64 ≤ j → w.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by omega) hj))
  have hbb : ∀ j, 8 ≤ j → b.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by omega) hj))
  by_cases h1 : 8 * r ≤ i ∧ i < 8 * r + 8
  · rw [ite_eq_left h1]
    simp [show i < 64 by omega, h1.1, show i - 8 * r < 8 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : i < 64
    · by_cases h3 : i ≥ 8 * r
      · simp [h2, h3, show ¬ (i - 8 * r < 8) by omega, hbb (i - 8 * r) (by omega)]
      · simp [h2, h3]
    · simp [h2, hw i (by omega)]

/-- Byte `r'` of a word whose byte `r` is replaced. -/
theorem byte_setByte (w b : UInt64) {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hb : b < 256) :
    (setByte w b r >>> UInt64.ofNat (8 * r')) &&& 255 =
      if r' = r then b else (w >>> UInt64.ofNat (8 * r')) &&& 255 := by
  have hb' : b.toNat < 2 ^ 8 := hb
  by_cases e : r' = r
  · subst e
    rw [ite_eq_left rfl]
    apply UInt64.toNat_inj.mp
    rw [byte_toNat _ hr']
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      testBit_setByte w b hr hb]
    by_cases hi : i < 8
    · rw [ite_eq_left ⟨by omega, by omega⟩, show i + 8 * r' - 8 * r' = i by omega]
      simp [hi]
    · have hbb : b.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, hbb]
  · rw [ite_eq_right e]
    apply UInt64.toNat_inj.mp
    rw [byte_toNat _ hr', byte_toNat _ hr']
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_setByte w b hr hb]
    by_cases hi : i < 8
    · rw [ite_eq_right (by omega)]
    · simp [hi]

/-- Two words with the same eight bytes are equal. -/
theorem word_ext {x y : UInt64}
    (h : ∀ r < 8, (x >>> UInt64.ofNat (8 * r)) &&& 255 = (y >>> UInt64.ofNat (8 * r)) &&& 255) :
    x = y := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have e := congrArg UInt64.toNat (h (i / 8) (by omega))
    rw [byte_toNat _ (by omega), byte_toNat _ (by omega), show (256 : Nat) = 2 ^ 8 from rfl] at e
    have e2 := congrArg (Nat.testBit · (i % 8)) e
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at e2
    rw [show i % 8 + 8 * (i / 8) = i by omega] at e2
    simpa [show i % 8 < 8 by omega] using e2
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega)
        (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by omega)
        (by omega)))]

/-- The byte that the machine's `chunkByte` reads at a chunk and an offset is the byte place's
byte. -/
theorem chunkByte_ref (h : Array Slot) {i k : Nat} (hi : i < 2 ^ 61) (hk : k < 24) :
    Strings.chunkByte h (ref i) (UInt64.ofNat k) = chunkByte h i k := by
  simp only [Strings.chunkByte, slotAt_ref h hi]
  interval_cases k <;> rfl

/-! ## Chunks and cursors -/

/-- The chunks `cs` form a chain: each lies below `2^24` and links to the next by field `a`. -/
def ChunkChain (h : Array Slot) (cs : List Nat) : Prop :=
  (∀ x ∈ cs, x < 2 ^ 24) ∧ ∀ q, q + 1 < cs.length → (h[cs[q]!]!).a = ref cs[q + 1]!

theorem ChunkChain.get_lt {h : Array Slot} {cs : List Nat} (hl : ChunkChain h cs) {q : Nat}
    (hq : q < cs.length) : cs[q]! < 2 ^ 24 := by
  rw [getElem!_pos cs q hq]; exact hl.1 _ (List.getElem_mem hq)

/-- The chain survives a change of the arena that keeps field `a` of the chunks. -/
theorem ChunkChain.congr {h h' : Array Slot} {cs : List Nat} (hl : ChunkChain h cs)
    (ha : ∀ x ∈ cs, (h'[x]!).a = (h[x]!).a) : ChunkChain h' cs :=
  ⟨hl.1, fun q hq => by
    rw [ha _ (by rw [getElem!_pos cs q (by omega)]; exact List.getElem_mem _)]
    exact hl.2 q hq⟩

theorem ChunkList.chain {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs →
      ChunkChain h cs ∧ (0 < cs.length → c = ref cs[0]!)
  | _, [], _ => ⟨⟨fun _ hx => absurd hx List.not_mem_nil, fun _ hq => absurd hq (by simp)⟩,
      fun h0 => absurd h0 (by simp)⟩
  | _, i :: cs, ⟨ho, _, _, hr⟩ => by
    obtain ⟨⟨hb, hl⟩, h0⟩ := ChunkList.chain hr
    refine ⟨⟨fun x hx => ?_, fun q hq => ?_⟩, fun _ => by simpa using ho.1⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ho.2.2.2
      · exact hb x hx
    · cases q with
      | zero => simpa using h0 (by simp at hq; omega)
      | succ q => simpa using hl q (by simp at hq; omega)

/-- A walk of `q` links from chunk `r`. -/
theorem walk_chunks {h : Array Slot} {cs : List Nat} (hl : ChunkChain h cs) :
    ∀ (q r : Nat), r + q < cs.length →
      LeanExe.repeatWhile.go (fun _ => true) (fun ch => fa h ch) q (ref cs[r]!) = ref cs[r + q]!
  | 0, r, _ => rfl
  | q + 1, r, hq => by
    rw [LeanExe.repeatWhile.go, ite_eq_left rfl]
    have e : fa h (ref cs[r]!) = ref cs[r + 1]! := by
      unfold fa
      rw [slotAt_ref h (by have := hl.get_lt (q := r) (by omega); omega)]
      exact hl.2 r (by omega)
    rw [e, walk_chunks hl q (r + 1) (by omega), show r + 1 + q = r + (q + 1) by omega]

/-- `chunkAt` reaches the chunk of a position. -/
theorem chunkAt_eq {h : Array Slot} {w : UInt64} {cs : List Nat} (hl : ChunkChain h cs)
    (h0 : 0 < cs.length → fb h w = ref cs[0]!) {p : Nat} (hp : p < 24 * cs.length)
    (hp32 : p < 2 ^ 32) : Strings.chunkAt h w (UInt64.ofNat p) = ref cs[p / 24]! := by
  have e : (UInt64.ofNat p / 24).toNat = p / 24 := by
    rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; rfl
  unfold Strings.chunkAt LeanExe.repeatWhile
  rw [e, h0 (by omega)]
  simpa using walk_chunks hl (p / 24) 0 (by omega)

/-- The cursor at position `p` of the chunks `cs`: the chunk `cs[p / 24]` and the offset
`p % 24`. -/
def cursorAt (cs : List Nat) (p : Nat) : UInt64 × UInt64 := (ref cs[p / 24]!, UInt64.ofNat (p % 24))

/-- One step of a cursor, as the loops of `Machine/Strings.lean` take it. -/
def cursorStep (h : Array Slot) (c : UInt64 × UInt64) : UInt64 × UInt64 :=
  (Strings.nextChunk h c.1 c.2, Strings.nextOffset c.2)

theorem cursor_next {h : Array Slot} {cs : List Nat} (hl : ChunkChain h cs) {p : Nat}
    (hp : p + 1 < 24 * cs.length) :
    Strings.nextChunk h (ref cs[p / 24]!) (UInt64.ofNat (p % 24)) = ref cs[(p + 1) / 24]! ∧
      Strings.nextOffset (UInt64.ofNat (p % 24)) = UInt64.ofNat ((p + 1) % 24) := by
  have hj : (UInt64.ofNat (p % 24)).toNat = p % 24 :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  unfold Strings.nextChunk Strings.nextOffset
  by_cases h23 : p % 24 = 23
  · have e : (UInt64.ofNat (p % 24) == 23) = true := by rw [h23]; rfl
    rw [ite_eq_left e, ite_eq_left e, show (p + 1) / 24 = p / 24 + 1 by omega,
      show (p + 1) % 24 = 0 by omega]
    refine ⟨?_, rfl⟩
    unfold fa
    rw [slotAt_ref h (by have := hl.get_lt (q := p / 24) (by omega); omega)]
    exact hl.2 _ (by omega)
  · have e : ¬ ((UInt64.ofNat (p % 24) == 23) = true) := by
      rw [beq_iff_eq]; intro e'
      exact h23 (by have := congrArg UInt64.toNat e'; rw [hj] at this; exact this)
    rw [ite_eq_right e, ite_eq_right e, show (p + 1) / 24 = p / 24 by omega]
    refine ⟨rfl, ?_⟩
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hj, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
    show (p % 24 + 1) % 2 ^ 64 = (p + 1) % 24
    omega

theorem cursorStep_at {h : Array Slot} {cs : List Nat} (hl : ChunkChain h cs) {p : Nat}
    (hp : p + 1 < 24 * cs.length) : cursorStep h (cursorAt cs p) = cursorAt cs (p + 1) := by
  obtain ⟨e1, e2⟩ := cursor_next hl hp
  unfold cursorStep cursorAt; rw [e1, e2]

/-- The cursor invariant: `k` steps from position `p` reach the chunk `cs[(p + k) / 24]` and the
offset `(p + k) % 24`. -/
theorem cursor_iter {h : Array Slot} {cs : List Nat} (hl : ChunkChain h cs) {p : Nat} :
    ∀ k, p + k < 24 * cs.length → (cursorStep h)^[k] (cursorAt cs p) = cursorAt cs (p + k)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', cursor_iter hl k (by omega), cursorStep_at hl (by omega)]
    rfl

/-- The byte under a cursor. -/
theorem chunkByte_cursor (h : Array Slot) {cs : List Nat} (hl : ChunkChain h cs) {p : Nat}
    (hp : p < 24 * cs.length) :
    Strings.chunkByte h (cursorAt cs p).1 (cursorAt cs p).2 = chunkByte h cs[p / 24]! (p % 24) :=
  chunkByte_ref h (by have := hl.get_lt (q := p / 24) (by omega); omega) (by omega)

theorem stringByte_eq_chunkByte (heap : Array Slot) (s i : UInt64) :
    stringByte heap s i = Strings.chunkByte heap (Strings.chunkAt heap s i) (i % 24) := rfl

theorem ofNat_mod24 {p : Nat} (hp : p < 2 ^ 32) : UInt64.ofNat p % 24 = UInt64.ofNat (p % 24) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  rfl

/-- `stringByte` reads the byte place of a position. -/
theorem stringByte_at {h : Array Slot} {w : UInt64} {cs : List Nat} (hl : ChunkChain h cs)
    (h0 : 0 < cs.length → fb h w = ref cs[0]!) {p : Nat} (hp : p < 24 * cs.length)
    (hp32 : p < 2 ^ 32) : stringByte h w (UInt64.ofNat p) = chunkByte h cs[p / 24]! (p % 24) := by
  rw [stringByte_eq_chunkByte, chunkAt_eq hl h0 hp hp32, ofNat_mod24 hp32]
  exact chunkByte_ref h (by have := hl.get_lt (q := p / 24) (by omega); omega) (by omega)

/-! ## The bytes of a string -/

/-- The chunks `cs` hold the bytes `bs`: byte `p` lies at byte `p % 24` of chunk `cs[p / 24]`. -/
def ChunkChars (h : Array Slot) (cs : List Nat) (bs : List UInt8) : Prop :=
  ∀ p < bs.length, chunkByte h cs[p / 24]! (p % 24) = (bs[p]!).toUInt64

/-- The byte places of the chunks `cs` hold `f`: byte `p % 24` of chunk `cs[p / 24]` is `f p`. -/
def ChunkFn (h : Array Slot) (cs : List Nat) (f : Nat → UInt64) : Prop :=
  ∀ p < 24 * cs.length, chunkByte h cs[p / 24]! (p % 24) = f p

/-- The bytes `bs` followed by zeros. -/
def padded (bs : List UInt8) (p : Nat) : UInt64 := (bs.getD p 0).toUInt64

/-- A string at the word `w` as the functions of `Machine/Strings.lean` read it: its length in
field `a`, its chunks `cs` from field `b`, linked by field `a`, and its bytes `bs` at their
places. -/
structure StrRead (h : Array Slot) (w : UInt64) (cs : List Nat) (bs : List UInt8) : Prop where
  len : fa h w = UInt64.ofNat bs.length
  lt : bs.length < 2 ^ 32
  fits : bs.length ≤ 24 * cs.length
  chain : ChunkChain h cs
  first : 0 < cs.length → fb h w = ref cs[0]!
  bytes : ChunkChars h cs bs

theorem StrShape.chain {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : StrShape h t mu w i n cs) :
    ChunkChain h cs ∧ (0 < cs.length → fb h w = ref cs[0]!) := by
  obtain ⟨ho, _, _, _, _, hcl⟩ := hs
  obtain ⟨hl, h0⟩ := hcl.chain
  refine ⟨hl, fun hc => ?_⟩
  unfold fb; rw [ho.1, slotAt_ref h ho.lt]; exact h0 hc

theorem StrShape.strRead {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : StrShape h t mu w i n cs) {bs : List UInt8} (hn : bs.length = n)
    (hb : ChunkChars h cs bs) : StrRead h w cs bs := by
  obtain ⟨hl, h0⟩ := hs.chain
  obtain ⟨ho, _, ha, hn32, hlen, _⟩ := hs
  refine ⟨?_, by omega, by omega, hl, h0, hb⟩
  unfold fa; rw [ho.1, slotAt_ref h ho.lt, ha, hn]

/-- `stringByte` reads byte `p` of a string. -/
theorem StrRead.stringByte {h : Array Slot} {w : UInt64} {cs : List Nat} {bs : List UInt8}
    (hr : StrRead h w cs bs) {p : Nat} (hp : p < bs.length) :
    stringByte h w (UInt64.ofNat p) = (bs[p]!).toUInt64 := by
  rw [stringByte_at hr.chain hr.first (by have := hr.fits; omega) (by have := hr.lt; omega)]
  exact hr.bytes p hp

theorem chars_get {s : State} {ls : List Loc} {j : Nat} (hj : j < ls.length) {c : UInt8}
    (hc : s.read ls[j]! = .char c) : (Demos.Scheme.Semantics.Strings.chars s ls)[j]! = c := by
  unfold Demos.Scheme.Semantics.Strings.chars
  rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, ← getElem!_pos ls j hj, hc]

theorem chars_length (s : State) (ls : List Loc) :
    (Demos.Scheme.Semantics.Strings.chars s ls).length = ls.length := by
  simp [Demos.Scheme.Semantics.Strings.chars]

/-- A string value of the reference: its shape and places, the bytes that the machine reads, which
are its characters, all ASCII, and its locations' contents, those characters. -/
theorem ValRep.strRead {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    {w : UInt64} {tag : Loc} {ls : List Loc} {mu : Bool} (hv : ValRep φ h t T w (.str tag ls mu))
    (hs : StoreRep φ h t T s) :
    ∃ i cs, StrShape h t mu w i ls.length cs ∧ φ tag = some (.obj i) ∧
      (∀ j < ls.length, φ ls[j]! = some (.byte cs[j / 24]! (j % 24))) ∧
      StrRead h w cs (Demos.Scheme.Semantics.Strings.chars s ls) ∧
      (∀ c ∈ Demos.Scheme.Semantics.Strings.chars s ls, c < 128) ∧
      ls.map s.read = (Demos.Scheme.Semantics.Strings.chars s ls).map Val.char := by
  match hv with
  | .str (i := i) (cs := cs) hsh htag hls =>
    have hpv : ∀ j < ls.length, s.read ls[j]! =
        .char (Demos.Scheme.Semantics.Strings.chars s ls)[j]! ∧
        (Demos.Scheme.Semantics.Strings.chars s ls)[j]! < 128 ∧
        chunkByte h cs[j / 24]! (j % 24) =
          ((Demos.Scheme.Semantics.Strings.chars s ls)[j]!).toUInt64 := by
      intro j hj
      obtain ⟨c, hc, hc128, _, _, hb⟩ := (hs _ _ (hls j hj)).2
      rw [chars_get hj hc]
      exact ⟨hc, hc128, hb⟩
    refine ⟨i, cs, hsh, htag, hls, hsh.strRead (chars_length s ls)
      (fun p hp => (hpv p (by rw [chars_length] at hp; exact hp)).2.2), fun c hc => ?_, ?_⟩
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
      rw [chars_length] at hj
      have := (hpv j hj).2.1
      rw [getElem!_pos _ j (by rw [chars_length]; exact hj), e] at this
      exact this
    · apply List.ext_getElem (by simp [chars_length])
      intro j h1 _
      rw [List.getElem_map, List.getElem_map]
      have := (hpv j (by simpa using h1)).1
      rw [getElem!_pos ls j (by simpa using h1),
        getElem!_pos _ j (by rw [chars_length]; simpa using h1)] at this
      exact this

/-- Byte `r` of the word of up to eight bytes. -/
theorem pk_byte : ∀ (l : List UInt8), l.length ≤ 8 → ∀ r < 8,
    (pk l).toNat / 2 ^ (8 * r) % 256 = (l.getD r 0).toNat
  | [], _, r, _ => by simp [pk]
  | b :: l, hl, r, hr => by
    have h1 := (pk_toNat (b :: l) hl).1
    have h2 := (pk_toNat l (by simp at hl; omega)).1
    simp only [List.foldr_cons] at h1
    rw [h1, ← h2]
    have hb : b.toNat < 256 := b.toNat_lt
    cases r with
    | zero => simp
    | succ r =>
      rw [show 8 * (r + 1) = 8 + 8 * r by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        show (pk l).toNat * 256 + b.toNat = b.toNat + 256 * (pk l).toNat by omega,
        show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hb, Nat.zero_add]
      simpa using pk_byte l (by simp at hl; omega) r (by omega)

theorem packWord_byte (bs : List UInt8) (j : Nat) {r : Nat} (hr : r < 8) :
    (packWord bs j >>> UInt64.ofNat (8 * r)) &&& 255 = (bs.getD (8 * j + r) 0).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [byte_toNat _ hr, packWord_eq, pk_byte _ (by simp) r hr, UInt8.toNat_toUInt64]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left hr]

theorem chunkByte_payload (h : Array Slot) (cs : List Nat) (p : Nat) :
    chunkByte h cs[p / 24]! (p % 24) =
      (payload h cs (p / 8) >>> UInt64.ofNat (8 * (p % 8))) &&& 255 := by
  unfold chunkByte payload
  have e1 : p / 8 / 3 = p / 24 := by omega
  have e2 : (⟨p % 24 / 8 % 3 + 1, by omega⟩ : Fin 4) = ⟨p / 8 % 3 + 1, by omega⟩ :=
    Fin.ext (by show p % 24 / 8 % 3 + 1 = p / 8 % 3 + 1; omega)
  rw [e1, e2, show p % 24 % 8 = p % 8 by omega]

/-- The packed words of a spelling give its bytes and zeros after them. -/
theorem StrBytes.chunkFn {h : Array Slot} {cs : List Nat} {bs : List UInt8}
    (hb : StrBytes h cs bs) : ChunkFn h cs (padded bs) := by
  intro p hp
  rw [chunkByte_payload, hb (p / 8) (by omega), packWord_byte bs _ (by omega)]
  unfold padded; rw [show 8 * (p / 8) + p % 8 = p by omega]

/-- Bytes and zeros after them give the packed words of a spelling. -/
theorem ChunkFn.strBytes {h : Array Slot} {cs : List Nat} {bs : List UInt8}
    (hf : ChunkFn h cs (padded bs)) : StrBytes h cs bs := by
  intro j hj
  apply word_ext
  intro r hr
  have e := hf (8 * j + r) (by omega)
  rw [chunkByte_payload, show (8 * j + r) / 8 = j by omega, show (8 * j + r) % 8 = r by omega] at e
  rw [e, packWord_byte bs j hr]
  rfl

theorem ChunkFn.chars {h : Array Slot} {cs : List Nat} {bs : List UInt8}
    (hf : ChunkFn h cs (padded bs)) (hlen : bs.length ≤ 24 * cs.length) : ChunkChars h cs bs := by
  intro p hp
  rw [hf p (by omega)]
  unfold padded
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, getElem!_pos bs p hp]
  rfl

/-- The spelling of a symbol, an immutable string. -/
theorem SymAt.strRead {h : Array Slot} {t : Nat} {w : UInt64} {i : Nat} {x : Sym}
    (hx : SymAt h t w i x) : ∃ j cs, StrShape h t false (h[i]!).a j x.length cs ∧
      StrRead h (h[i]!).a cs x ∧ StrBytes h cs x := by
  obtain ⟨_, _, j, cs, hs, hb⟩ := hx
  have hlen := hs.2.2.2.2.1
  exact ⟨j, cs, hs, hs.strRead rfl (hb.chunkFn.chars (by omega)), hb⟩

/-! ## Writes of bytes -/

/-- `setChunkByte` at a chunk and an offset writes byte `k % 8` of word `k / 8` of the chunk's
payload. -/
theorem setChunkByte_eq (m : Machine) {c k : Nat} (hc : c < 2 ^ 61) (hk : k < 24) (b : UInt64) :
    Strings.setChunkByte m (ref c) (UInt64.ofNat k) b =
      { m with heap := m.heap.set! c ((m.heap[c]!).set ⟨k / 8 + 1, by omega⟩
          (setByte ((m.heap[c]!).field ⟨k / 8 + 1, by omega⟩) b (k % 8))) } := by
  simp only [Strings.setChunkByte, slotAt_ref _ hc, refIdx_ref hc]
  interval_cases k <;> rfl

/-- `setChunkByte` keeps the size of the arena, the kind word and field `a` of every slot, and
every other slot. -/
theorem setChunkByte_heap (m : Machine) {c k : Nat} (hc : c < 2 ^ 61) (hcs : c < m.heap.size)
    (hk : k < 24) (b : UInt64) :
    (Strings.setChunkByte m (ref c) (UInt64.ofNat k) b).heap.size = m.heap.size ∧
    ∀ i, ((Strings.setChunkByte m (ref c) (UInt64.ofNat k) b).heap[i]!).kind = (m.heap[i]!).kind ∧
      ((Strings.setChunkByte m (ref c) (UInt64.ofNat k) b).heap[i]!).a = (m.heap[i]!).a ∧
      (i ≠ c → (Strings.setChunkByte m (ref c) (UInt64.ofNat k) b).heap[i]! = m.heap[i]!) := by
  rw [setChunkByte_eq m hc hk]
  refine ⟨by simp, fun i => ?_⟩
  show ((m.heap.set! c _)[i]!).kind = _ ∧ ((m.heap.set! c _)[i]!).a = _ ∧
    (i ≠ c → (m.heap.set! c _)[i]! = _)
  rw [set_get hcs]
  by_cases e : i = c
  · subst e
    rw [ite_eq_left rfl]
    refine ⟨Slot.set_kind _ _ _, ?_, fun h => absurd rfl h⟩
    have := Slot.set_field (m.heap[i]!) ⟨k / 8 + 1, by omega⟩ 0
      (setByte ((m.heap[i]!).field ⟨k / 8 + 1, by omega⟩) b (k % 8))
    rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by
      show ¬ (0 = k / 8 + 1); omega))] at this
    exact this
  · rw [ite_eq_right e]; exact ⟨rfl, rfl, fun _ => rfl⟩

/-- The byte places after `setChunkByte`: the written place holds the byte, and every other place
keeps its byte. -/
theorem chunkByte_setChunkByte (m : Machine) {c k : Nat} (hc : c < 2 ^ 61) (hcs : c < m.heap.size)
    (hk : k < 24) {b : UInt64} (hb : b < 256) (i : Nat) {j : Nat} (hj : j < 24) :
    chunkByte (Strings.setChunkByte m (ref c) (UInt64.ofNat k) b).heap i j =
      if i = c ∧ j = k then b else chunkByte m.heap i j := by
  rw [setChunkByte_eq m hc hk]
  unfold chunkByte
  show (((m.heap.set! c _)[i]!).field _ >>> _) &&& 255 = _
  rw [set_get hcs]
  by_cases hi : i = c
  · subst hi
    rw [ite_eq_left rfl, Slot.set_field]
    by_cases hjk : j / 8 = k / 8
    · have hfg : (⟨j / 8 % 3 + 1, by omega⟩ : Fin 4) = ⟨k / 8 + 1, by omega⟩ :=
        Fin.ext (by show j / 8 % 3 + 1 = k / 8 + 1; omega)
      rw [ite_eq_left hfg, byte_setByte _ _ (by omega) (by omega) hb, hfg]
      by_cases e : j % 8 = k % 8
      · rw [ite_eq_left e, ite_eq_left ⟨rfl, by omega⟩]
      · rw [ite_eq_right e, ite_eq_right (fun h => e (by rw [h.2]))]
    · have hfg : ¬ (⟨j / 8 % 3 + 1, by omega⟩ : Fin 4) = ⟨k / 8 + 1, by omega⟩ :=
        fun h => hjk (by have := Fin.mk.inj_iff.mp h; omega)
      rw [ite_eq_right hfg, ite_eq_right (fun h => hjk (by rw [h.2]))]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]

/-- A write at the cursor of position `q` of distinct chunks changes the byte of `q` alone. -/
theorem ChunkFn.write {m : Machine} {cs : List Nat} {f : Nat → UInt64} (hf : ChunkFn m.heap cs f)
    (hnd : cs.Nodup) (hcl : ChunkChain m.heap cs) (hsz : ∀ x ∈ cs, x < m.heap.size) {q : Nat}
    (hq : q < 24 * cs.length) {b : UInt64} (hb : b < 256) :
    ChunkFn (Strings.setChunkByte m (cursorAt cs q).1 (cursorAt cs q).2 b).heap cs
      (fun p => if p = q then b else f p) := by
  intro p hp
  have hq' : q / 24 < cs.length := by omega
  have hmq : cs[q / 24]! ∈ cs := by rw [getElem!_pos cs _ hq']; exact List.getElem_mem _
  show chunkByte (Strings.setChunkByte m (ref cs[q / 24]!) (UInt64.ofNat (q % 24)) b).heap _ _ =
    if p = q then b else f p
  rw [chunkByte_setChunkByte m (by have := hcl.get_lt hq'; omega) (hsz _ hmq) (by omega) hb _
    (by omega)]
  have key : (cs[p / 24]! = cs[q / 24]! ∧ p % 24 = q % 24) ↔ p = q := by
    constructor
    · rintro ⟨e1, e2⟩
      have := (List.Nodup.getElem!_inj (by omega) hq' hnd).mp e1
      omega
    · rintro rfl; exact ⟨rfl, rfl⟩
  by_cases e : p = q
  · rw [ite_eq_left (key.mpr e), ite_eq_left e]
  · rw [ite_eq_right (fun h => e (key.mp h)), ite_eq_right e, hf p hp]

/-! ## Fresh strings -/

theorem toNat_ofNat32 {a : Nat} (ha : a < 2 ^ 32) : (UInt64.ofNat a).toNat = a :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem ofNat_sub_ofNat {n a : Nat} (hn : n < 2 ^ 32) (ha : a ≤ n) :
    UInt64.ofNat n - UInt64.ofNat a = UInt64.ofNat (n - a) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat32 (by omega), toNat_ofNat32 hn]; exact ha),
    toNat_ofNat32 hn, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]

/-- The count of the bytes of a word of a chunk that `newString` fills. -/
theorem word_sub_if {n a : Nat} (d : UInt64) (hn : n < 2 ^ 32) (ha : a ≤ n) (hd : d.toNat ≤ 16) :
    (if UInt64.ofNat n > UInt64.ofNat a + d then UInt64.ofNat n - UInt64.ofNat a - d else 0) =
      UInt64.ofNat (n - a - d.toNat) := by
  have e3 : (UInt64.ofNat a + d).toNat = a + d.toNat := by
    rw [UInt64.toNat_add, toNat_ofNat32 (by omega)]; omega
  by_cases h : UInt64.ofNat n > UInt64.ofNat a + d
  · rw [ite_eq_left h]
    have h' : a + d.toNat < n := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, e3, toNat_ofNat32 hn] at h; exact h
    rw [ofNat_sub_ofNat hn ha]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_ofNat32 (by omega)]; omega),
      toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]
  · rw [ite_eq_right h]
    have h' : ¬ (a + d.toNat < n) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, e3, toNat_ofNat32 hn] at h; exact h
    rw [show n - a - d.toNat = 0 by omega]; rfl

/-- Byte `r` of the word of `fillWord b K`: `b` in the `K` lowest bytes and 0 above them. -/
theorem fillWord_byte {b : UInt64} (hb : b < 256) {K : Nat} (hK : K < 2 ^ 32) {r : Nat}
    (hr : r < 8) :
    (Strings.fillWord b (UInt64.ofNat K) >>> UInt64.ofNat (8 * r)) &&& 255 =
      if r < K then b else 0 := by
  have hb' : b.toNat < 256 := hb
  have hw : (b * 72340172838076673).toNat = b.toNat * 72340172838076673 := by
    rw [UInt64.toNat_mul]; show b.toNat * 72340172838076673 % 2 ^ 64 = _; omega
  have hK' : (UInt64.ofNat K).toNat = K := toNat_ofNat32 hK
  have hall : ∀ c < 256, ∀ r < 8, c * 72340172838076673 / 2 ^ (8 * r) % 256 = c := by
    decide +kernel
  have hbyte : ∀ r < 8, b.toNat * 72340172838076673 / 2 ^ (8 * r) % 256 = b.toNat :=
    hall b.toNat hb'
  have h8n : (8 : UInt64).toNat = 8 := rfl
  unfold Strings.fillWord
  by_cases h8 : UInt64.ofNat K ≥ 8
  · have hK8 : 8 ≤ K := by rw [GE.ge, UInt64.le_iff_toNat_le, hK'] at h8; omega
    rw [ite_eq_left h8, ite_eq_left (by omega : r < K)]
    apply UInt64.toNat_inj.mp
    rw [byte_toNat _ hr, hw]; exact hbyte r hr
  · have hK8 : K < 8 := by rw [GE.ge, UInt64.le_iff_toNat_le, hK'] at h8; omega
    rw [ite_eq_right h8]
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
    rw [byte_toNat _ hr, UInt64.toNat_and, hw, hm, Nat.and_two_pow_sub_one_eq_mod]
    by_cases hrK : r < K
    · rw [ite_eq_left hrK, show 2 ^ (8 * K) = 2 ^ (8 * r) * 2 ^ (8 * (K - r)) by
        rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ (8 * (K - r)) from
          Nat.pow_dvd_pow 2 (show 8 ≤ 8 * (K - r) by omega))]
      exact hbyte r hr
    · rw [ite_eq_right hrK, Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by omega) (by omega)))]
      rfl

/-- The slot that step `q` of `newString` allocates at slot `t + q`: chunk `C - 1 - q` of a
string of `n` bytes `b` in `C` chunks, linked to the chunk allocated before it. -/
def strChunkSlot (t n C q : Nat) (b flag : UInt64) : Slot :=
  ⟨mkKind K_CHUNK CH_BYTES 0 ||| flag, if q = 0 then NONE else ref (t + q - 1),
    Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q))),
    Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q) - 8)),
    Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q) - 16))⟩

/-- One step of the loop of `newString`. -/
def strStep (n b flag chunks : UInt64) (i : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let base := 24 * (chunks - 1 - i)
  let m := allocSlot st.1 (mkKind K_CHUNK CH_BYTES 0 ||| flag) st.2 (Strings.fillWord b (n - base))
    (Strings.fillWord b (if n > base + 8 then n - base - 8 else 0))
    (Strings.fillWord b (if n > base + 16 then n - base - 16 else 0))
  (m, m.val)

theorem newString_eq (m : Machine) (n b flag : UInt64) :
    Strings.newString m n b flag =
      if (n + 23) / 24 ≥ freeCount m then fail m S_SPACE 0
      else
        let st := LeanExe.loop ((n + 23) / 24) (m, NONE) (strStep n b flag ((n + 23) / 24))
        allocSlot st.1 (mkKind K_STRING 0 0 ||| flag) n st.2 0 0 := rfl

/-- `newString m n b flag` allocates the `C = (n + 23) / 24` chunks of the string from the last to
the first and then its header, or fails with out of space, before any allocation, when the arena
lacks `C + 1` free slots. -/
theorem newString_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {n : Nat} (hn : n < 2 ^ 32)
    (b flag : UInt64) :
    (m.cap.toNat < m.top.toNat + (n + 23) / 24 + 1 ∧
      Strings.newString m (UInt64.ofNat n) b flag = fail m S_SPACE 0) ∨
    (m.top.toNat + (n + 23) / 24 + 1 ≤ m.cap.toNat ∧
      ∃ H T, Strings.newString m (UInt64.ofNat n) b flag =
          { m with heap := H, top := T, val := ref (m.top.toNat + (n + 23) / 24) } ∧
        T.toNat = m.top.toNat + (n + 23) / 24 + 1 ∧ H.size = m.heap.size ∧
        (∀ x < m.top.toNat, H[x]! = m.heap[x]!) ∧
        (∀ q < (n + 23) / 24, H[m.top.toNat + q]! =
          strChunkSlot m.top.toNat n ((n + 23) / 24) q b flag) ∧
        H[m.top.toNat + (n + 23) / 24]! = ⟨mkKind K_STRING 0 0 ||| flag, UInt64.ofNat n,
          if (n + 23) / 24 = 0 then NONE else ref (m.top.toNat + (n + 23) / 24 - 1), 0, 0⟩) := by
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (n + 23) / 24 := ⟨_, rfl⟩
  rw [← ht, ← hC]
  have hcap := hm.cap_le
  have hsize := hm.size
  have htl := hm.top_le
  have htp := hm.top_pos
  have hn' : (UInt64.ofNat n).toNat = n := toNat_ofNat32 hn
  have hK : ((UInt64.ofNat n + 23) / 24).toNat = C := by
    rw [UInt64.toNat_div, UInt64.toNat_add, hn']
    show (n + 23) % 2 ^ 64 / 24 = C
    omega
  rw [newString_eq, hm.freeCount_eq]
  by_cases htc : t ≤ m.cap.toNat
  · have hsub : (m.cap - m.top).toNat = m.cap.toNat - t := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    by_cases hge : (UInt64.ofNat n + 23) / 24 ≥ m.cap - m.top
    · left
      rw [ite_eq_left hge]
      have : m.cap.toNat - t ≤ C := by
        rw [GE.ge, UInt64.le_iff_toNat_le, hsub, hK] at hge; exact hge
      exact ⟨by omega, rfl⟩
    · right
      rw [ite_eq_right hge]
      have hlt : C < m.cap.toNat - t := by
        rw [GE.ge, UInt64.le_iff_toNat_le, hsub, hK] at hge; omega
      refine ⟨by omega, ?_⟩
      let P : Nat → Machine × UInt64 → Prop := fun j st =>
        st.2 = (if j = 0 then NONE else ref (t + j - 1)) ∧ ∃ H T V,
          st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
          H.size = m.heap.size ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
          (∀ q < j, H[t + q]! = strChunkSlot t n C q b flag)
      have h0 : P 0 (m, NONE) := ⟨rfl, m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
        fun q hq => absurd hq (by omega)⟩
      have hs : ∀ j s, j < ((UInt64.ofNat n + 23) / 24).toNat → P j s →
          P (j + 1) (strStep (UInt64.ofNat n) b flag ((UInt64.ofNat n + 23) / 24)
            (UInt64.ofNat j) s) := by
        rintro j ⟨M, a⟩ hj ⟨ha, H, T, V, hM, hT, hHs, hag, hq⟩
        simp only at ha hM
        subst ha hM
        rw [hK] at hj
        have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := by
          show T < m.cap; rw [UInt64.lt_iff_toNat_lt]; omega
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        have h1 : (1 : UInt64) ≤ (UInt64.ofNat n + 23) / 24 := by
          rw [UInt64.le_iff_toNat_le, hK]; show 1 ≤ C; omega
        have h2 : ((UInt64.ofNat n + 23) / 24 - 1).toNat = C - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ h1, hK]; rfl
        have h3 : UInt64.ofNat j ≤ (UInt64.ofNat n + 23) / 24 - 1 := by
          rw [UInt64.le_iff_toNat_le, h2, toNat_ofNat32 (by omega)]; omega
        have hbase : 24 * ((UInt64.ofNat n + 23) / 24 - 1 - UInt64.ofNat j) =
            UInt64.ofNat (24 * (C - 1 - j)) := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ h3, h2, toNat_ofNat32 (by omega),
            toNat_ofNat32 (by omega)]
          show 24 * (C - 1 - j) % 2 ^ 64 = 24 * (C - 1 - j)
          omega
        have hb24 : 24 * (C - 1 - j) ≤ n := by omega
        refine ⟨?_, H.set! (t + j) (strChunkSlot t n C j b flag), T + 1, mkRef T, ?_, ?_,
          by simp [hHs], ?_, ?_⟩
        · show (allocSlot _ _ _ _ _ _).val = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt']
          show mkRef T = _
          rw [mkRef_eq_ref (by omega), hT, ite_eq_right (show ¬ (j + 1 = 0) by omega)]
          rfl
        · show allocSlot _ _ _ _ _ _ = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt', hbase,
            word_sub_if 8 hn hb24 (by decide),
            word_sub_if 16 hn hb24 (by decide), ofNat_sub_ofNat hn hb24, hT]
          rfl
        · show (T + 1).toNat = _
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          omega
        · intro x hx; rw [set_get hsz, ite_eq_right (by omega), hag x hx]
        · intro q hq'
          rw [set_get hsz]
          by_cases e : q = j
          · subst e; rw [ite_eq_left rfl]
          · rw [ite_eq_right (show t + q ≠ t + j by omega), hq q (by omega)]
      have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat n + 23) / 24)
        (f := strStep (UInt64.ofNat n) b flag ((UInt64.ofNat n + 23) / 24)) P h0
        (fun j s hj hP => hs j s hj hP)
      rw [hK] at hfin
      obtain ⟨hw, H, T, V, hst, hT, hHs, hag, hq⟩ := hfin
      have hltT : ({ m with heap := H, top := T, val := V } : Machine).top <
          ({ m with heap := H, top := T, val := V } : Machine).cap := by
        show T < m.cap; rw [UInt64.lt_iff_toNat_lt]; omega
      have hszT : t + C < H.size := by rw [hHs, hsize]; omega
      refine ⟨H.set! (t + C) ⟨mkKind K_STRING 0 0 ||| flag, UInt64.ofNat n,
        if C = 0 then NONE else ref (t + C - 1), 0, 0⟩, T + 1, ?_, ?_, by simp [hHs], ?_, ?_, ?_⟩
      · dsimp only
        rw [hst, hw, allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hltT]
        dsimp only
        rw [mkRef_eq_ref (show T.toNat < 2 ^ 61 by omega), hT]
      · rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro x hx; rw [set_get hszT, ite_eq_right (by omega), hag x hx]
      · intro q hq'; rw [set_get hszT, ite_eq_right (by omega), hq q hq']
      · rw [set_get hszT, ite_eq_left rfl]
  · left
    have hc0 : m.cap = 0 := UInt64.toNat_inj.mp (by show m.cap.toNat = 0; omega)
    have ht1 : m.top = 1 := UInt64.toNat_inj.mp (by show m.top.toNat = 1; omega)
    refine ⟨by omega, ?_⟩
    have hnge : ¬ ((UInt64.ofNat n + 23) / 24 ≥ m.cap - m.top) := by
      rw [hc0, ht1, GE.ge, UInt64.le_iff_toNat_le, hK]
      show ¬ (18446744073709551615 ≤ C)
      omega
    rw [ite_eq_right hnge]
    have hfull : ∀ M : Machine, M.top = m.top → M.cap = m.cap → ¬ M.top < M.cap := by
      intro M h1 h2; rw [h1, h2, hc0, UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_zero _
    have hf1 : (fail m S_SPACE 0).top = m.top ∧ (fail m S_SPACE 0).cap = m.cap := by
      rw [fail_of_zero hl]; exact ⟨rfl, rfl⟩
    have hfs : (fail m S_SPACE 0).status ≠ 0 := by
      rw [fail_of_zero hl]; show S_SPACE ≠ 0; decide
    have hstep : ∀ M : Machine, (M = m ∨ M = fail m S_SPACE 0) → ∀ kind a b c d : UInt64,
        allocSlot M kind a b c d = fail m S_SPACE 0 := by
      rintro M (rfl | rfl) kind a b c d
      · rw [allocSlot_full hm.free (hfull M rfl rfl)]
      · rw [allocSlot_full (m := fail m S_SPACE 0) (by rw [fail_of_zero hl]; exact hm.free)
          (hfull _ hf1.1 hf1.2), fail_of_status hfs]
    have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat n + 23) / 24)
      (init := (m, NONE)) (f := strStep (UInt64.ofNat n) b flag ((UInt64.ofNat n + 23) / 24))
      (fun _ st => st.1 = m ∨ st.1 = fail m S_SPACE 0) (Or.inl rfl)
      (fun j st _ hP => Or.inr (hstep st.1 hP _ _ _ _ _))
    dsimp only
    exact hstep _ hfin _ _ _ _ _

/-- The bytes of a chunk that `newString` fills: byte `k` of chunk `C - 1 - q` of a string of `n`
bytes `b` is `b` below the string's end and 0 after it. -/
theorem chunkByte_strChunk {h : Array Slot} {i : Nat} {t n C q : Nat} {b flag : UInt64}
    (hi : h[i]! = strChunkSlot t n C q b flag) (hn : n < 2 ^ 32) (hb : b < 256) {k : Nat}
    (hk : k < 24) : chunkByte h i k = if 24 * (C - 1 - q) + k < n then b else 0 := by
  unfold chunkByte
  rw [hi]
  have h8 : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 := by omega
  rcases h8 with e8 | e8 | e8
  · rw [show (⟨k / 8 % 3 + 1, by omega⟩ : Fin 4) = 1 from
      Fin.ext (by show k / 8 % 3 + 1 = 1; omega)]
    show (Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q))) >>> _) &&& 255 = _
    rw [fillWord_byte hb (by omega) (by omega)]
    by_cases hlt : k % 8 < n - 24 * (C - 1 - q)
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  · rw [show (⟨k / 8 % 3 + 1, by omega⟩ : Fin 4) = 2 from
      Fin.ext (by show k / 8 % 3 + 1 = 2; omega)]
    show (Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q) - 8)) >>> _) &&& 255 = _
    rw [fillWord_byte hb (by omega) (by omega)]
    by_cases hlt : k % 8 < n - 24 * (C - 1 - q) - 8
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  · rw [show (⟨k / 8 % 3 + 1, by omega⟩ : Fin 4) = 3 from
      Fin.ext (by show k / 8 % 3 + 1 = 3; omega)]
    show (Strings.fillWord b (UInt64.ofNat (n - 24 * (C - 1 - q) - 16)) >>> _) &&& 255 = _
    rw [fillWord_byte hb (by omega) (by omega)]
    by_cases hlt : k % 8 < n - 24 * (C - 1 - q) - 16
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]

theorem toUInt64_lt256 (c : UInt8) : c.toUInt64 < 256 := by
  rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; exact c.toNat_lt

/-! ## Copies of bytes -/

/-- One step of the loop of `copyBytes`. -/
def copyStep (st : Machine × UInt64 × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 × UInt64 :=
  let h := st.1.heap
  let b := Strings.chunkByte h st.2.1 st.2.2.1
  let sch := Strings.nextChunk h st.2.1 st.2.2.1
  let dch := st.2.2.2.1
  let dj := st.2.2.2.2
  let dnext := Strings.nextChunk h dch dj
  let m := Strings.setChunkByte st.1 dch dj b
  (m, sch, Strings.nextOffset st.2.2.1, dnext, Strings.nextOffset dj)

theorem copyBytes_eq (m : Machine) (src p0 dst q0 count : UInt64) :
    Strings.copyBytes m src p0 dst q0 count =
      (LeanExe.loop count (m, Strings.chunkAt m.heap src p0, p0 % 24, Strings.chunkAt m.heap dst q0,
        q0 % 24) fun _ st => copyStep st).1 := rfl

/-- `copyBytes` of `N` bytes of a string from its position `P` into the distinct chunks `csD` of
another string from position `Q`: the destination's byte places from `Q` hold the bytes, and the
arena keeps the slots of no destination chunk, and the kind word and field `a` of every slot. -/
theorem copyBytes_spec {m : Machine} {src dst : UInt64} {csS csD : List Nat} {bs : List UInt8}
    (hs : StrRead m.heap src csS bs) (hdl : ChunkChain m.heap csD)
    (hd0 : 0 < csD.length → fb m.heap dst = ref csD[0]!) (hnd : csD.Nodup)
    (hdisj : ∀ x ∈ csS, x ∉ csD) (hsz : ∀ x ∈ csD, x < m.heap.size)
    {f : Nat → UInt64} (hf : ChunkFn m.heap csD f) {P Q N : Nat} (hP : P + N ≤ bs.length)
    (hQ : Q + N ≤ 24 * csD.length) (hQ32 : Q + N < 2 ^ 32) :
    ∃ H : Array Slot, Strings.copyBytes m src (UInt64.ofNat P) dst (UInt64.ofNat Q) (UInt64.ofNat N) =
        { m with heap := H } ∧ H.size = m.heap.size ∧ (∀ x, x ∉ csD → H[x]! = m.heap[x]!) ∧
      (∀ x : Nat, (H[x]!).kind = (m.heap[x]!).kind ∧ (H[x]!).a = (m.heap[x]!).a) ∧
      ChunkFn H csD (fun q => if Q ≤ q ∧ q < Q + N then (bs[P + (q - Q)]!).toUInt64 else f q) := by
  have hbl := hs.lt
  have hfit := hs.fits
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 × UInt64 → Prop := fun k st =>
    ∃ H : Array Slot, st.1 = { m with heap := H } ∧ H.size = m.heap.size ∧
      (∀ x, x ∉ csD → H[x]! = m.heap[x]!) ∧
      (∀ x : Nat, (H[x]!).kind = (m.heap[x]!).kind ∧ (H[x]!).a = (m.heap[x]!).a) ∧
      ChunkFn H csD (fun q => if Q ≤ q ∧ q < Q + k then (bs[P + (q - Q)]!).toUInt64 else f q) ∧
      (P + k < 24 * csS.length → (st.2.1, st.2.2.1) = cursorAt csS (P + k)) ∧
      (Q + k < 24 * csD.length → (st.2.2.2.1, st.2.2.2.2) = cursorAt csD (Q + k))
  have h0 : I 0 (m, Strings.chunkAt m.heap src (UInt64.ofNat P), UInt64.ofNat P % 24,
      Strings.chunkAt m.heap dst (UInt64.ofNat Q), UInt64.ofNat Q % 24) := by
    refine ⟨m.heap, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun q hq => ?_, fun hp => ?_,
      fun hq => ?_⟩
    · show chunkByte m.heap csD[q / 24]! (q % 24) = if Q ≤ q ∧ q < Q + 0 then _ else f q
      rw [ite_eq_right (by omega)]; exact hf q hq
    · rw [chunkAt_eq hs.chain hs.first (by omega) (by omega), ofNat_mod24 (p := P) (by omega)]; rfl
    · rw [chunkAt_eq hdl hd0 (by omega) (by omega), ofNat_mod24 (p := Q) (by omega)]; rfl
  have hstep : ∀ k st, k < (UInt64.ofNat N).toNat → I k st → I (k + 1) (copyStep st) := by
    rintro k ⟨M, sc, so, dc, dO⟩ hk ⟨H, hM, hHs, hout, hka, hfn, hsc, hdc⟩
    rw [toNat_ofNat32 (by omega)] at hk
    simp only at hM hsc hdc
    subst hM
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hsc (by omega))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (hdc (by omega))
    subst e1 e2 e3 e4
    have hcS : ChunkChain H csS := hs.chain.congr (fun x _ => (hka x).2)
    have hcD : ChunkChain H csD := hdl.congr (fun x _ => (hka x).2)
    have hsl : (P + k) / 24 < csS.length := by omega
    have hdlq : (Q + k) / 24 < csD.length := by omega
    have hmS : csS[(P + k) / 24]! ∈ csS := by
      rw [getElem!_pos csS _ hsl]; exact List.getElem_mem _
    have hmD : csD[(Q + k) / 24]! ∈ csD := by
      rw [getElem!_pos csD _ hdlq]; exact List.getElem_mem _
    have hbyte : Strings.chunkByte H (ref csS[(P + k) / 24]!) (UInt64.ofNat ((P + k) % 24)) =
        (bs[P + k]!).toUInt64 := by
      rw [chunkByte_ref H (by have := hcS.get_lt hsl; omega) (by omega)]
      have := hs.bytes (P + k) (by omega)
      unfold chunkByte at this ⊢
      rw [hout _ (hdisj _ hmS)]; exact this
    have hHsz : ∀ x ∈ csD, x < H.size := fun x hx => by rw [hHs]; exact hsz x hx
    have hw := ChunkFn.write (m := { m with heap := H }) hfn hnd hcD hHsz (q := Q + k) (by omega)
      (toUInt64_lt256 bs[P + k]!)
    obtain ⟨hsz', hslots⟩ := setChunkByte_heap { m with heap := H } (c := csD[(Q + k) / 24]!)
      (k := (Q + k) % 24) (by have := hcD.get_lt hdlq; omega) (hHsz _ hmD) (by omega)
      (bs[P + k]!).toUInt64
    refine ⟨(Strings.setChunkByte { m with heap := H } (ref csD[(Q + k) / 24]!)
      (UInt64.ofNat ((Q + k) % 24)) (bs[P + k]!).toUInt64).heap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Strings.setChunkByte { m with heap := H } (ref csD[(Q + k) / 24]!)
        (UInt64.ofNat ((Q + k) % 24)) (Strings.chunkByte H (ref csS[(P + k) / 24]!)
          (UInt64.ofNat ((P + k) % 24))) = _
      rw [hbyte]; rfl
    · rw [hsz']; exact hHs
    · intro x hx
      rw [(hslots x).2.2 (fun e => hx (e ▸ hmD))]; exact hout x hx
    · intro x
      rw [(hslots x).1, (hslots x).2.1]; exact hka x
    · intro p hp
      refine (hw p hp).trans ?_
      show (if p = Q + k then (bs[P + k]!).toUInt64 else
          if Q ≤ p ∧ p < Q + k then (bs[P + (p - Q)]!).toUInt64 else f p) =
        if Q ≤ p ∧ p < Q + (k + 1) then (bs[P + (p - Q)]!).toUInt64 else f p
      by_cases e : p = Q + k
      · rw [ite_eq_left e, ite_eq_left ⟨by omega, by omega⟩, show P + (p - Q) = P + k by omega]
      · rw [ite_eq_right e]
        by_cases hr : Q ≤ p ∧ p < Q + k
        · rw [ite_eq_left hr, ite_eq_left ⟨hr.1, by omega⟩]
        · rw [ite_eq_right hr, ite_eq_right (by omega)]
    · intro hp
      obtain ⟨n1, n2⟩ := cursor_next hcS (p := P + k) (by omega)
      show (Strings.nextChunk H _ _, Strings.nextOffset _) = _
      rw [n1, n2]; rfl
    · intro hq
      obtain ⟨n1, n2⟩ := cursor_next hcD (p := Q + k) (by omega)
      show (Strings.nextChunk H _ _, Strings.nextOffset _) = _
      rw [n1, n2]; rfl
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat N) (f := fun _ st => copyStep st)
    I h0 (fun k st hk hI => hstep k st hk hI)
  rw [toNat_ofNat32 (by omega)] at hfin
  obtain ⟨H, hM, hHs, hout, hka, hfn, _, _⟩ := hfin
  exact ⟨H, by rw [copyBytes_eq]; exact hM, hHs, hout, hka, hfn⟩

/-! ## The order of two strings -/

theorem toUInt64_lt_iff (a b : UInt8) : a.toUInt64 < b.toUInt64 ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]

theorem compareByte_eq_iff (a b : UInt8) :
    Demos.Scheme.Semantics.Strings.compareByte a b = .eq ↔ a = b := by
  unfold Demos.Scheme.Semantics.Strings.compareByte
  by_cases h1 : a < b
  · rw [ite_eq_left h1]
    exact ⟨(fun h => nomatch h), fun e => absurd h1 (by rw [e]; exact UInt8.lt_irrefl b)⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (a == b) = true
    · rw [ite_eq_left h2]; exact ⟨fun _ => beq_iff_eq.mp h2, fun _ => rfl⟩
    · rw [ite_eq_right h2]; exact ⟨(fun h => nomatch h), fun e => absurd (beq_iff_eq.mpr e) h2⟩

/-- The order that `compareStrings` computes from two bytes. -/
theorem ordCode_compareByte (a b : UInt8) :
    (if a.toUInt64 < b.toUInt64 then (0 : UInt64) else if a.toUInt64 > b.toUInt64 then 2 else 1) =
      ordCode (Demos.Scheme.Semantics.Strings.compareByte a b) := by
  unfold Demos.Scheme.Semantics.Strings.compareByte
  by_cases h1 : a < b
  · rw [ite_eq_left ((toUInt64_lt_iff a b).mpr h1), ite_eq_left h1]; rfl
  · rw [ite_eq_right (fun h => h1 ((toUInt64_lt_iff a b).mp h)), ite_eq_right h1]
    by_cases h2 : b < a
    · have hne : ¬ (a == b) = true := by
        rw [beq_iff_eq]; rintro rfl; exact UInt8.lt_irrefl a h2
      rw [ite_eq_left (show a.toUInt64 > b.toUInt64 from (toUInt64_lt_iff b a).mpr h2),
        ite_eq_right hne]
      rfl
    · have he : (a == b) = true := by
        rw [beq_iff_eq]
        apply UInt8.toNat_inj.mp
        rw [UInt8.lt_iff_toNat_lt] at h1 h2; omega
      rw [ite_eq_right (fun h => h2 ((toUInt64_lt_iff b a).mp h)), ite_eq_left he]
      rfl

/-- The order that `applyChars` computes from two bytes. -/
theorem ordCode_compareByte' (a b : UInt8) :
    (if a.toUInt64 < b.toUInt64 then (0 : UInt64) else if a.toUInt64 == b.toUInt64 then 1 else 2) =
      ordCode (Demos.Scheme.Semantics.Strings.compareByte a b) := by
  rw [← ordCode_compareByte]
  by_cases h1 : a.toUInt64 < b.toUInt64
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : a.toUInt64 = b.toUInt64
    · rw [ite_eq_left (beq_iff_eq.mpr h2), ite_eq_right (by rw [h2]; exact UInt64.lt_irrefl _)]
    · rw [ite_eq_right (fun h => h2 (beq_iff_eq.mp h)), ite_eq_left (by
        rw [GT.gt, UInt64.lt_iff_toNat_lt]; rw [UInt64.lt_iff_toNat_lt] at h1
        have : a.toUInt64.toNat ≠ b.toUInt64.toNat := fun e => h2 (UInt64.toNat_inj.mp e)
        omega)]

theorem foldByte_toUInt64 (c : UInt8) :
    foldByte c.toUInt64 = (Demos.Scheme.Semantics.fold c).toUInt64 := by
  have hc : c.toNat < 256 := c.toNat_lt
  have e1 : (65 : UInt64) ≤ c.toUInt64 ↔ (65 : UInt8) ≤ c := by
    rw [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64]; rfl
  have e2 : c.toUInt64 ≤ (90 : UInt64) ↔ c ≤ (90 : UInt8) := by
    rw [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64]; rfl
  unfold foldByte Demos.Scheme.Semantics.fold
  by_cases h : (65 : UInt8) ≤ c ∧ c ≤ 90
  · have hb : ((65 : UInt64) ≤ c.toUInt64 && c.toUInt64 ≤ 90) = true := by
      simp [e1, e2, h.1, h.2]
    have hb' : ((65 : UInt8) ≤ c && c ≤ 90) = true := by simp [h.1, h.2]
    rw [ite_eq_left hb, ite_eq_left hb']
    have h90 : c.toNat ≤ 90 := by have := h.2; rw [UInt8.le_iff_toNat_le] at this; exact this
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_add]
    simp only [show (32 : UInt64).toNat = 32 from rfl, show (32 : UInt8).toNat = 32 from rfl]
    omega
  · have hb : ¬ (((65 : UInt64) ≤ c.toUInt64 && c.toUInt64 ≤ 90) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e2]; exact h
    have hb' : ¬ (((65 : UInt8) ≤ c && c ≤ 90) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
    rw [ite_eq_right hb, ite_eq_right hb']

theorem key_toUInt64 (ci : Bool) (c : UInt8) :
    (if ci then foldByte c.toUInt64 else c.toUInt64) =
      (Demos.Scheme.Semantics.Strings.key ci c).toUInt64 := by
  cases ci
  · rfl
  · exact foldByte_toUInt64 c

theorem compareBytes_append : ∀ (P A B : List UInt8),
    Demos.Scheme.Semantics.Strings.compareBytes (P ++ A) (P ++ B) =
      Demos.Scheme.Semantics.Strings.compareBytes A B
  | [], _, _ => rfl
  | p :: P, A, B => by
    have e : Demos.Scheme.Semantics.Strings.compareByte p p = .eq := (compareByte_eq_iff p p).mpr rfl
    simp only [List.cons_append, Demos.Scheme.Semantics.Strings.compareBytes, e]
    exact compareBytes_append P A B

theorem compareBytes_cons_ne {a b : UInt8} (h : a ≠ b) (A B : List UInt8) :
    Demos.Scheme.Semantics.Strings.compareBytes (a :: A) (b :: B) =
      Demos.Scheme.Semantics.Strings.compareByte a b := by
  have h' : Demos.Scheme.Semantics.Strings.compareByte a b ≠ .eq :=
    fun e => h ((compareByte_eq_iff a b).mp e)
  cases e : Demos.Scheme.Semantics.Strings.compareByte a b with
  | eq => exact absurd e h'
  | lt => simp only [Demos.Scheme.Semantics.Strings.compareBytes, e]
  | gt => simp only [Demos.Scheme.Semantics.Strings.compareBytes, e]

/-- The order of two strings of bytes at their first difference. -/
theorem compareBytes_at {A B : List UInt8} {j : Nat} (hjA : j < A.length) (hjB : j < B.length)
    (htake : A.take j = B.take j) (hne : A[j] ≠ B[j]) :
    Demos.Scheme.Semantics.Strings.compareBytes A B =
      Demos.Scheme.Semantics.Strings.compareByte A[j] B[j] := by
  calc Demos.Scheme.Semantics.Strings.compareBytes A B
      = Demos.Scheme.Semantics.Strings.compareBytes (A.take j ++ A[j] :: A.drop (j + 1))
          (B.take j ++ B[j] :: B.drop (j + 1)) := by
        rw [← List.drop_eq_getElem_cons hjA, ← List.drop_eq_getElem_cons hjB,
          List.take_append_drop, List.take_append_drop]
    _ = _ := by rw [htake, compareBytes_append, compareBytes_cons_ne hne]

/-- The order of two strings of bytes of which one is a prefix of the other: by their lengths. -/
theorem compareBytes_of_take {A B : List UInt8}
    (htake : A.take (min A.length B.length) = B.take (min A.length B.length)) :
    Demos.Scheme.Semantics.Strings.compareBytes A B =
      if A.length < B.length then .lt else if B.length < A.length then .gt else .eq := by
  obtain ⟨n, hn⟩ : ∃ n, n = min A.length B.length := ⟨_, rfl⟩
  rw [← hn] at htake
  calc Demos.Scheme.Semantics.Strings.compareBytes A B
      = Demos.Scheme.Semantics.Strings.compareBytes (A.take n ++ A.drop n) (B.take n ++ B.drop n) := by
        rw [List.take_append_drop, List.take_append_drop]
    _ = Demos.Scheme.Semantics.Strings.compareBytes (A.drop n) (B.drop n) := by
        rw [htake, compareBytes_append]
    _ = _ := by
        rcases Nat.lt_trichotomy A.length B.length with h | h | h
        · rw [List.drop_eq_nil_of_le (show A.length ≤ n by omega),
            List.drop_eq_getElem_cons (show n < B.length by omega), ite_eq_left h]
          rfl
        · rw [List.drop_eq_nil_of_le (show A.length ≤ n by omega),
            List.drop_eq_nil_of_le (show B.length ≤ n by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          rfl
        · rw [List.drop_eq_nil_of_le (show B.length ≤ n by omega),
            List.drop_eq_getElem_cons (show n < A.length by omega), ite_eq_right (by omega),
            ite_eq_left h]
          rfl

theorem compareBytes_eq_iff : ∀ (A B : List UInt8),
    Demos.Scheme.Semantics.Strings.compareBytes A B = .eq ↔ A = B
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | a :: A, b :: B => by
    by_cases e : a = b
    · subst e
      rw [show (a :: A) = [a] ++ A from rfl, show (a :: B) = [a] ++ B from rfl,
        compareBytes_append, compareBytes_eq_iff A B]
      exact ⟨fun h => by rw [h], fun h => List.append_cancel_left h⟩
    · rw [compareBytes_cons_ne e]
      exact ⟨fun h => absurd ((compareByte_eq_iff a b).mp h) e,
        fun h => absurd (List.cons.inj h).1 e⟩

/-- One step of the loop of `compareStrings`. -/
def cmpStep (heap : Array Slot) (ci : Bool) (st : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let j := st.1 % 24
  let x := Strings.chunkByte heap st.2.1 j
  let y := Strings.chunkByte heap st.2.2.1 j
  let x := if ci then foldByte x else x
  let y := if ci then foldByte y else y
  (st.1 + 1, Strings.nextChunk heap st.2.1 j, Strings.nextChunk heap st.2.2.1 j,
    if x < y then 0 else if x > y then 2 else 1)

theorem compareStrings_eq' (heap : Array Slot) (a b : UInt64) (ci : Bool) :
    Strings.compareStrings heap a b ci =
      let st := LeanExe.repeatWhile (min (fa heap a) (fa heap b))
        ((0 : UInt64), fb heap a, fb heap b, (1 : UInt64))
        (fun st => st.1 < min (fa heap a) (fa heap b) && st.2.2.2 == 1) (cmpStep heap ci)
      if st.2.2.2 != 1 then st.2.2.2
      else if fa heap a < fa heap b then 0 else if fa heap a > fa heap b then 2 else 1 := rfl

/-- `compareStrings` is the order `compareBytes` of the bytes of two strings, folded to lower case
when `ci` holds. -/
theorem compareStrings_eq {h : Array Slot} {a b : UInt64} {csa csb : List Nat}
    {as bs : List UInt8} (ha : StrRead h a csa as) (hb : StrRead h b csb bs) (ci : Bool) :
    Strings.compareStrings h a b ci = ordCode (Demos.Scheme.Semantics.Strings.compareBytes
      (as.map (Demos.Scheme.Semantics.Strings.key ci))
      (bs.map (Demos.Scheme.Semantics.Strings.key ci))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = as.map (Demos.Scheme.Semantics.Strings.key ci) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = bs.map (Demos.Scheme.Semantics.Strings.key ci) := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hla := ha.lt
  have hlb := hb.lt
  have hfa := ha.fits
  have hfb := hb.fits
  have hAl : A.length = as.length := by rw [hA, List.length_map]
  have hBl : B.length = bs.length := by rw [hB, List.length_map]
  have hAj : ∀ j (hj : j < as.length), A[j]'(by omega) = Demos.Scheme.Semantics.Strings.key ci as[j] :=
    fun j hj => by subst hA; rw [List.getElem_map]
  have hBj : ∀ j (hj : j < bs.length), B[j]'(by omega) = Demos.Scheme.Semantics.Strings.key ci bs[j] :=
    fun j hj => by subst hB; rw [List.getElem_map]
  obtain ⟨n, hn⟩ : ∃ n, n = min as.length bs.length := ⟨_, rfl⟩
  have hmin : min (fa h a) (fa h b) = UInt64.ofNat n := by
    rw [ha.len, hb.len, UInt64.min_def]
    by_cases hle : as.length ≤ bs.length
    · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, toNat_ofNat32 hla, toNat_ofNat32 hlb]; exact hle),
        hn, Nat.min_eq_left hle]
    · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, toNat_ofNat32 hla, toNat_ofNat32 hlb]; exact hle),
        hn, Nat.min_eq_right (by omega)]
  have hread : ∀ {w : UInt64} {cs : List Nat} {xs : List UInt8}, StrRead h w cs xs →
      ∀ j < xs.length, Strings.chunkByte h (ref cs[j / 24]!) (UInt64.ofNat j % 24) =
        (xs[j]!).toUInt64 := by
    intro w cs xs hr j hj
    have := hr.lt; have := hr.fits
    rw [ofNat_mod24 (by omega), chunkByte_ref h (by have := hr.chain.get_lt (q := j / 24) (by omega); omega)
      (by omega)]
    exact hr.bytes j hj
  have hnext : ∀ {cs : List Nat}, ChunkChain h cs → ∀ j, j + 1 < 24 * cs.length → j < 2 ^ 32 →
      Strings.nextChunk h (ref cs[j / 24]!) (UInt64.ofNat j % 24) = ref cs[(j + 1) / 24]! := by
    intro cs hc j hj hj32
    rw [ofNat_mod24 hj32]; exact (cursor_next hc hj).1
  let I : Nat → UInt64 × UInt64 × UInt64 × UInt64 → Prop := fun j st =>
    j ≤ n ∧ st.1 = UInt64.ofNat j ∧ (j < 24 * csa.length → st.2.1 = ref csa[j / 24]!) ∧
      (j < 24 * csb.length → st.2.2.1 = ref csb[j / 24]!) ∧
      ((st.2.2.2 = 1 ∧ A.take j = B.take j) ∨
        (st.2.2.2 ≠ 1 ∧ st.2.2.2 = ordCode (Demos.Scheme.Semantics.Strings.compareBytes A B)))
  have h0 : I 0 ((0 : UInt64), fb h a, fb h b, (1 : UInt64)) :=
    ⟨Nat.zero_le _, rfl, fun hp => by simpa using ha.first (by omega),
      fun hp => by simpa using hb.first (by omega), Or.inl ⟨rfl, by simp⟩⟩
  have hs : ∀ j st, j < (UInt64.ofNat n).toNat → I j st →
      (st.1 < UInt64.ofNat n && st.2.2.2 == 1) = true → I (j + 1) (cmpStep h ci st) := by
    rintro j ⟨i, ca, cb, o⟩ hj ⟨hjn, hi, hca, hcb, ho⟩ hcond
    rw [toNat_ofNat32 (by omega)] at hj
    simp only at hi hca hcb ho hcond
    subst hi
    have hoe : o = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
    have htk : A.take j = B.take j := by
      rcases ho with ⟨_, ht⟩ | ⟨hne, _⟩
      · exact ht
      · exact absurd hoe hne
    have hja : j < as.length := by omega
    have hjb : j < bs.length := by omega
    rw [hca (by omega), hcb (by omega)]
    have hx : (if ci then foldByte (Strings.chunkByte h (ref csa[j / 24]!) (UInt64.ofNat j % 24))
        else Strings.chunkByte h (ref csa[j / 24]!) (UInt64.ofNat j % 24)) =
        (Demos.Scheme.Semantics.Strings.key ci as[j]).toUInt64 := by
      rw [hread ha j hja, getElem!_pos as j hja, key_toUInt64]
    have hy : (if ci then foldByte (Strings.chunkByte h (ref csb[j / 24]!) (UInt64.ofNat j % 24))
        else Strings.chunkByte h (ref csb[j / 24]!) (UInt64.ofNat j % 24)) =
        (Demos.Scheme.Semantics.Strings.key ci bs[j]).toUInt64 := by
      rw [hread hb j hjb, getElem!_pos bs j hjb, key_toUInt64]
    have ho' : (cmpStep h ci (UInt64.ofNat j, ref csa[j / 24]!, ref csb[j / 24]!, o)).2.2.2 =
        ordCode (Demos.Scheme.Semantics.Strings.compareByte (A[j]'(by omega)) (B[j]'(by omega))) := by
      show (if _ < _ then (0 : UInt64) else if _ > _ then 2 else 1) = _
      rw [hx, hy, ordCode_compareByte, ← hAj j hja, ← hBj j hjb]
    refine ⟨by omega, ?_, fun hp => ?_, fun hp => ?_, ?_⟩
    · show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1)
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]
      show (j + 1) % 2 ^ 64 = j + 1
      omega
    · exact hnext ha.chain j hp (by omega)
    · exact hnext hb.chain j hp (by omega)
    · rw [ho']
      by_cases e : A[j]'(by omega) = B[j]'(by omega)
      · left
        rw [(compareByte_eq_iff _ _).mpr e]
        refine ⟨rfl, ?_⟩
        rw [List.take_add_one, List.take_add_one, htk, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), e]
      · right
        rw [compareBytes_at (by omega) (by omega) htk e]
        refine ⟨fun h1 => e ((compareByte_eq_iff _ _).mp ?_), rfl⟩
        revert h1
        cases Demos.Scheme.Semantics.Strings.compareByte (A[j]'(by omega)) (B[j]'(by omega)) <;>
          intro h1 <;> first | rfl | exact absurd h1 (by decide)
  rw [compareStrings_eq']
  dsimp only
  rw [hmin]
  obtain ⟨j, hjf, ⟨hjn, hi, _, _, ho⟩, hc⟩ := LeanExe.Dialect.repeatWhile_steps I h0 hs
  rw [toNat_ofNat32 (by omega)] at hjf hc
  rcases ho with ⟨ho1, htk⟩ | ⟨hne, heq⟩
  · have hjn' : j = n := by
      by_contra hne
      have := hc (by omega)
      have hlt : UInt64.ofNat j < UInt64.ofNat n := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega)]; omega
      rw [hi, ho1] at this
      simp [hlt] at this
    subst hjn'
    rw [ho1, ite_eq_right (by decide), ha.len, hb.len,
      compareBytes_of_take (by rw [hAl, hBl, ← hn]; exact htk), hAl, hBl]
    have lt_iff : UInt64.ofNat as.length < UInt64.ofNat bs.length ↔ as.length < bs.length := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat32 hla, toNat_ofNat32 hlb]
    have gt_iff : UInt64.ofNat as.length > UInt64.ofNat bs.length ↔ bs.length < as.length := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat32 hla, toNat_ofNat32 hlb]
    by_cases h1 : as.length < bs.length
    · rw [ite_eq_left (lt_iff.mpr h1), ite_eq_left h1]; rfl
    · rw [ite_eq_right (fun h => h1 (lt_iff.mp h)), ite_eq_right h1]
      by_cases h2 : bs.length < as.length
      · rw [ite_eq_left (gt_iff.mpr h2), ite_eq_left h2]; rfl
      · rw [ite_eq_right (fun h => h2 (gt_iff.mp h)), ite_eq_right h2]; rfl
  · rw [ite_eq_left (by simpa using hne), heq]

/-! ## Fresh strings in the invariants -/

/-- The flag of the kind words of a string with the mutability flag `mu` and of its chunks, as
`newString` takes it. -/
def strFlag : Bool → UInt64
  | true => MUTABLE
  | false => 0

theorem strFlag_true : strFlag true = MUTABLE := rfl

theorem strFlag_false : strFlag false = 0 := rfl

theorem strFlag_header (mu : Bool) : mkKind K_STRING 0 0 ||| strFlag mu = flagged K_STRING mu := by
  cases mu <;> decide

theorem strFlag_chunk (mu : Bool) :
    chunkOk CH_BYTES mu (mkKind K_CHUNK CH_BYTES 0 ||| strFlag mu) := by
  cases mu <;> unfold chunkOk <;> decide

theorem kindByte_strHeader (mu : Bool) : kindByte (mkKind K_STRING 0 0 ||| strFlag mu) = K_STRING := by
  cases mu <;> decide

theorem kindByte_strChunk (mu : Bool) :
    kindByte (mkKind K_CHUNK CH_BYTES 0 ||| strFlag mu) = K_CHUNK := by
  cases mu <;> decide

/-- A fresh string of `n` bytes with the mutability flag `mu`, as `newString` leaves it: its `C`
chunks at the slots from `t`, the last chunk first, each linked to the one before it, and its
header at slot `t + C`. -/
def FreshStr (h : Array Slot) (t C n : Nat) (mu : Bool) : Prop :=
  (h[t + C]!).kind = mkKind K_STRING 0 0 ||| strFlag mu ∧ (h[t + C]!).a = UInt64.ofNat n ∧
    (h[t + C]!).b = (if C = 0 then NONE else ref (t + C - 1)) ∧
    ∀ q < C, (h[t + q]!).kind = mkKind K_CHUNK CH_BYTES 0 ||| strFlag mu ∧
      (h[t + q]!).a = (if q = 0 then NONE else ref (t + q - 1))

/-- Writes that keep the kind words and the field `a` of every slot and the header's field `b`
keep a fresh string. -/
theorem FreshStr.congr {h h' : Array Slot} {t C n : Nat} {mu : Bool} (hf : FreshStr h t C n mu)
    (hka : ∀ x : Nat, (h'[x]!).kind = (h[x]!).kind ∧ (h'[x]!).a = (h[x]!).a)
    (hb : (h'[t + C]!).b = (h[t + C]!).b) : FreshStr h' t C n mu := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨by rw [(hka _).1, h1], by rw [(hka _).2, h2], by rw [hb, h3], fun q hq => ?_⟩
  rw [(hka _).1, (hka _).2]; exact h4 q hq

theorem freshSlots_succ (t n : Nat) : freshSlots t (n + 1) = (t + n) :: freshSlots t n := by
  simp [freshSlots, List.range_succ]

theorem mem_freshSlots {t n x : Nat} : x ∈ freshSlots t n ↔ t ≤ x ∧ x < t + n := by
  unfold freshSlots
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - t, by omega, by omega⟩

theorem freshSlots_nodup (t n : Nat) : (freshSlots t n).Nodup := by
  unfold freshSlots
  exact (List.nodup_reverse.mpr List.nodup_range).map (fun a b e => by simpa using e)

theorem FreshStr.chunkList {h : Array Slot} {t C n : Nat} {mu : Bool} (hf : FreshStr h t C n mu)
    (hpos : 1 ≤ t) {T : Nat} (hT : t + C ≤ T) (h24 : t + C ≤ 2 ^ 24) : ∀ C', C' ≤ C →
    ChunkList h T (chunkOk CH_BYTES mu) (if C' = 0 then NONE else ref (t + C' - 1))
      (freshSlots t C')
  | 0, _ => trivial
  | C' + 1, hC => by
    rw [freshSlots_succ, ite_eq_right (by omega)]
    obtain ⟨hk, ha⟩ := hf.2.2.2 C' (by omega)
    refine ⟨⟨by rw [show t + (C' + 1) - 1 = t + C' by omega], by omega, by omega, by omega⟩,
      by rw [hk]; exact kindByte_strChunk mu, by rw [hk]; exact strFlag_chunk mu, ?_⟩
    rw [ha]; exact FreshStr.chunkList hf hpos hT h24 C' (by omega)

/-- The shape of a fresh string. -/
theorem FreshStr.shape {h : Array Slot} {t C n : Nat} {mu : Bool} (hf : FreshStr h t C n mu)
    (hpos : 1 ≤ t) (hC : C = (n + 23) / 24) (hn : n < 2 ^ 32) {T : Nat} (hT : t + C < T)
    (h24 : t + C < 2 ^ 24) : StrShape h T mu (ref (t + C)) (t + C) n (freshSlots t C) := by
  refine ⟨⟨rfl, by omega, hT, h24⟩, by rw [hf.1, strFlag_header], hf.2.1, hn,
    by rw [freshSlots_length, hC], ?_⟩
  rw [hf.2.2.1]; exact hf.chunkList hpos (by omega) (by omega) C le_rfl

theorem ChunkFn.congr {h : Array Slot} {cs : List Nat} {f g : Nat → UInt64} (hf : ChunkFn h cs f)
    (he : ∀ p < 24 * cs.length, f p = g p) : ChunkFn h cs g :=
  fun p hp => (hf p hp).trans (he p hp)

/-- Bytes at the byte places of the chunks give the characters of a string. -/
theorem ChunkFn.toChars {h : Array Slot} {cs : List Nat} {f : Nat → UInt64} {bs : List UInt8}
    (hf : ChunkFn h cs f) (hlen : bs.length ≤ 24 * cs.length)
    (he : ∀ p < bs.length, f p = (bs[p]!).toUInt64) : ChunkChars h cs bs :=
  fun p hp => (hf p (by omega)).trans (he p hp)

theorem ref_eq_none {c : Nat} (hc : c < 2 ^ 61) (e : NONE = ref c) : c = 0 :=
  ((ref_inj (by omega : 0 < 2 ^ 61) hc).mp e).symm

/-- `newString` with the flag of `mu` runs out of space before any allocation, or makes a fresh
string whose bytes are `b` below `n` and 0 after, extending the arena. -/
theorem newString_fresh {m : Machine} (hm : Inv m) (hl : m.status = 0) {n : Nat} (hn : n < 2 ^ 32)
    {b : UInt64} (hb : b < 256) (mu : Bool) :
    (m.cap.toNat < m.top.toNat + (n + 23) / 24 + 1 ∧
      Strings.newString m (UInt64.ofNat n) b (strFlag mu) = fail m S_SPACE 0) ∨
    (m.top.toNat + (n + 23) / 24 + 1 ≤ m.cap.toNat ∧ ∃ H T,
      Strings.newString m (UInt64.ofNat n) b (strFlag mu) =
        { m with heap := H, top := T, val := ref (m.top.toNat + (n + 23) / 24) } ∧
      T.toNat = m.top.toNat + (n + 23) / 24 + 1 ∧
      Ext m { m with heap := H, top := T, val := ref (m.top.toNat + (n + 23) / 24) } ∧
      FreshStr H m.top.toNat ((n + 23) / 24) n mu ∧
      ChunkFn H (freshSlots m.top.toNat ((n + 23) / 24)) (fun p => if p < n then b else 0)) := by
  rcases newString_spec hm hl hn b (strFlag mu) with hF | ⟨hcap, H, T, hM, hT, hHs, hag, hq, hhd⟩
  · exact Or.inl hF
  right
  refine ⟨hcap, H, T, hM, hT, ?_⟩
  set t := m.top.toNat with ht
  set C := (n + 23) / 24 with hC
  have htp := hm.top_pos
  have hcl := hm.cap_le
  have hf : FreshStr H t C n mu := by
    refine ⟨by rw [hhd], by rw [hhd], by rw [hhd], fun q hq' => ?_⟩
    rw [hq q hq']; exact ⟨rfl, rfl⟩
  have hkind : ∀ i, t ≤ i → i < T.toNat → kindByte (H[i]!).kind = K_CHUNK ∨
      kindByte (H[i]!).kind = K_STRING := by
    intro i h1 h2
    by_cases e : i = t + C
    · subst e; rw [hf.1]; exact Or.inr (kindByte_strHeader mu)
    · rw [show i = t + (i - t) by omega, (hf.2.2.2 (i - t) (by omega)).1]
      exact Or.inl (kindByte_strChunk mu)
  have hlinks : ChunkLinks m.heap t → ChunkLinks H T.toNat := by
    rintro ⟨hclo, huni⟩
    have hk : Keep (fun _ => none) m.heap t H := keep_of_agree _ hag
    have hnew : ∀ i c, t ≤ i → i < T.toNat → c < 2 ^ 61 → LinksTo H i c →
        c = 0 ∨ (t ≤ c ∧ c + 1 = i) := by
      intro i c h1 h2 hc hli
      by_cases e : i = t + C
      · subst e
        rcases hli with ⟨_, hb'⟩ | ⟨hkb, _⟩
        · rw [hf.2.2.1] at hb'
          by_cases hC0 : C = 0
          · rw [ite_eq_left hC0] at hb'; exact Or.inl (ref_eq_none hc hb')
          · rw [ite_eq_right hC0] at hb'
            have := (ref_inj (by omega) hc).mp hb'; exact Or.inr ⟨by omega, by omega⟩
        · rw [hf.1, kindByte_strHeader] at hkb; exact absurd hkb (by decide)
      · have hq' : i - t < C := by omega
        obtain ⟨hk', ha'⟩ := hf.2.2.2 (i - t) hq'
        rw [show t + (i - t) = i by omega] at hk' ha'
        rcases hli with ⟨hkb | hkb, _⟩ | ⟨_, ha''⟩
        · rw [hk', kindByte_strChunk] at hkb; exact absurd hkb (by decide)
        · rw [hk', kindByte_strChunk] at hkb; exact absurd hkb (by decide)
        · rw [ha'] at ha''
          by_cases hq0 : i - t = 0
          · rw [ite_eq_left hq0] at ha''; exact Or.inl (ref_eq_none hc ha'')
          · rw [ite_eq_right hq0] at ha''
            have := (ref_inj (by omega) hc).mp ha''; exact Or.inr ⟨by omega, by omega⟩
    refine ⟨fun i c hi hc hli => ?_, fun i j c hi hj hc1 hc hli hlj => ?_⟩
    · by_cases hit : i < t
      · have := hclo i c hit hc ((LinksTo.keep hk hit).mp hli); omega
      · rcases hnew i c (by omega) hi hc hli with h0 | ⟨_, h1⟩ <;> omega
    · by_cases hit : i < t
      · have hct := hclo i c hit hc ((LinksTo.keep hk hit).mp hli)
        by_cases hjt : j < t
        · exact huni i j c hit hjt hc1 hc ((LinksTo.keep hk hit).mp hli)
            ((LinksTo.keep hk hjt).mp hlj)
        · rcases hnew j c (by omega) hj hc hlj with h0 | ⟨h1, _⟩ <;> omega
      · rcases hnew i c (by omega) hi hc hli with h0 | ⟨h1, h2⟩
        · omega
        · by_cases hjt : j < t
          · have := hclo j c hjt hc ((LinksTo.keep hk hjt).mp hlj); omega
          · rcases hnew j c (by omega) hj hc hlj with h0' | ⟨_, h2'⟩ <;> omega
  refine ⟨⟨⟨by rw [hHs]; exact hm.size, hcl, by show 1 ≤ T.toNat; omega,
      by show T.toNat ≤ max m.cap.toNat 1; omega, hm.out_size, hm.len_le,
      hm.outCap_le, hm.free, hm.nfree⟩, hl, by show t ≤ T.toNat; omega, hag, fun i h1 h2 => ?_,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, hlinks⟩, hf, ?_⟩
  · rcases hkind i h1 h2 with e | e <;> rw [e] <;> decide
  · intro p hp
    rw [freshSlots_length] at hp
    rw [freshSlots_get (by omega), chunkByte_strChunk (hq _ (by omega)) hn hb (by omega),
      show 24 * (C - 1 - (C - 1 - p / 24)) + p % 24 = p by omega]

/-- Writes into chunks above the start's allocation index that keep the kind words and the field
`a` of every slot extend the arena as before. -/
theorem Ext.write {m M : Machine} (hx : Ext m M) {cs : List Nat} {H : Array Slot}
    (hsz : H.size = M.heap.size)
    (hka : ∀ x : Nat, (H[x]!).kind = (M.heap[x]!).kind ∧ (H[x]!).a = (M.heap[x]!).a)
    (hout : ∀ x, x ∉ cs → H[x]! = M.heap[x]!)
    (hcs : ∀ x ∈ cs, m.top.toNat ≤ x ∧ kindByte (M.heap[x]!).kind = K_CHUNK) :
    Ext m { M with heap := H } where
  inv := ⟨by rw [hsz]; exact hx.inv.size, hx.inv.cap_le, hx.inv.top_pos, hx.inv.top_le,
    hx.inv.out_size, hx.inv.len_le, hx.inv.outCap_le, hx.inv.free, hx.inv.nfree⟩
  live := hx.live
  top := hx.top
  agree i hi := by
    rw [show H[i]! = M.heap[i]! from hout i (fun hm => by have := (hcs i hm).1; omega)]
    exact hx.agree i hi
  noSym i h1 h2 := by
    show kindByte (H[i]!).kind ≠ K_SYMBOL
    rw [(hka i).1]; exact hx.noSym i h1 h2
  regs := hx.regs
  syms := hx.syms
  links hl := by
    have hlM := hx.links hl
    have hiff : ∀ i c, LinksTo H i c ↔ LinksTo M.heap i c := by
      intro i c
      by_cases hi : i ∈ cs
      · have hkb := (hcs i hi).2
        unfold LinksTo
        rw [(hka i).1, (hka i).2, hkb]
        constructor
        · rintro (⟨hk | hk, _⟩ | h); · exact absurd hk (by decide)
          · exact absurd hk (by decide)
          · exact Or.inr h
        · rintro (⟨hk | hk, _⟩ | h); · exact absurd hk (by decide)
          · exact absurd hk (by decide)
          · exact Or.inr h
      · unfold LinksTo; rw [hout i hi]
    exact ⟨fun i c hi hc hli => hlM.1 i c hi hc ((hiff i c).mp hli),
      fun i j c hi hj hc1 hc hli hlj => hlM.2 i j c hi hj hc1 hc ((hiff i c).mp hli)
        ((hiff j c).mp hlj)⟩

/-- The map after a fresh string whose identity is the location `L` and whose characters are the
`n` locations from `L + 1`: the identity on the header at slot `t + C`, and character `j` on byte
`j % 24` of chunk `j / 24`, at slot `t + (C - 1 - j / 24)`. -/
def strMap (φ : LocMap) (L t C n : Nat) : LocMap := fun (l : Nat) =>
  if l = L then some (.obj (t + C))
  else if L + 1 ≤ l ∧ l < L + 1 + n then
    some (.byte (t + (C - 1 - (l - L - 1) / 24)) ((l - L - 1) % 24))
  else φ l

theorem newString_ref (s : State) (bs : List UInt8) (mu : Bool) :
    Demos.Scheme.Semantics.Strings.newString s bs mu =
      (.str s.store.length (List.range' (s.store.length + 1) bs.length) mu,
        ⟨s.store ++ [.unspecified] ++ bs.map Val.char, s.globals⟩) := by
  simp [Demos.Scheme.Semantics.Strings.newString, State.alloc, allocAll_eq]

/-- A fresh string with its bytes represents the reference's `Strings.newString`: the map
`strMap` places the string's identity on its header and its characters' locations on its bytes,
and the invariants of evaluation hold. -/
theorem EvalOk.freshString {φ : LocMap} {T : TopRel} {m M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m M) {n : Nat} {mu : Bool} {bs : List UInt8}
    (hlen : bs.length = n) (hn : n < 2 ^ 32)
    (htop : M.top.toNat = m.top.toNat + (n + 23) / 24 + 1)
    (hf : FreshStr M.heap m.top.toNat ((n + 23) / 24) n mu)
    (hb : ChunkChars M.heap (freshSlots m.top.toNat ((n + 23) / 24)) bs)
    (hascii : ∀ c ∈ bs, c < 128) :
    Grows φ (strMap φ s.store.length m.top.toNat ((n + 23) / 24) n) m.heap m.top.toNat ∧
    EvalOk (strMap φ s.store.length m.top.toNat ((n + 23) / 24) n) T M
      (Demos.Scheme.Semantics.Strings.newString s bs mu).2 ∧
    ValRep (strMap φ s.store.length m.top.toNat ((n + 23) / 24) n) M.heap M.top.toNat T
      (ref (m.top.toNat + (n + 23) / 24)) (Demos.Scheme.Semantics.Strings.newString s bs mu).1 := by
  rw [newString_ref]
  subst hlen
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (bs.length + 23) / 24 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = s.store.length := ⟨_, rfl⟩
  rw [← ht, ← hC] at htop hf hb ⊢
  rw [← hL]
  have hMi := hx.inv
  have htp : 1 ≤ t := by have := he.inv.top_pos; omega
  have h24 : t + C + 1 ≤ 2 ^ 24 := by have := hMi.top_le; have := hMi.cap_le; omega
  have hnone : ∀ l : Nat, L ≤ l → φ l = none := fun l hl =>
    he.store.none_of_ge (show s.store.length ≤ l by omega)
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = strMap φ L t C bs.length := ⟨_, rfl⟩
  rw [← hφ']
  have hold : ∀ l : Nat, l < L → φ' l = φ l := fun l hl => by
    rw [hφ']; unfold strMap; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hL' : φ' L = some (.obj (t + C)) := by rw [hφ']; unfold strMap; rw [ite_eq_left rfl]
  have hj' : ∀ j < bs.length, φ' (L + 1 + j) =
      some (.byte (t + (C - 1 - j / 24)) (j % 24)) := fun j hj => by
    rw [hφ']; unfold strMap
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show L + 1 + j - L - 1 = j by omega]
  have hcases : ∀ (l : Nat) p, φ' l = some p → φ l = none →
      (l = L ∧ p = .obj (t + C)) ∨ (∃ j < bs.length, l = L + 1 + j ∧
        p = .byte (t + (C - 1 - j / 24)) (j % 24)) := by
    intro l p e e'
    by_cases h1 : l = L
    · subst h1; rw [hL'] at e; cases e; exact Or.inl ⟨rfl, rfl⟩
    · by_cases h2 : L + 1 ≤ l ∧ l < L + 1 + bs.length
      · right
        refine ⟨l - L - 1, by omega, by omega, ?_⟩
        rw [show l = L + 1 + (l - L - 1) by omega, hj' _ (by omega)] at e
        exact (Option.some.inj e).symm
      · rw [hφ'] at e; unfold strMap at e
        rw [ite_eq_right h1, ite_eq_right h2, e'] at e; cases e
  have hsub : φ.Sub φ' := fun l p e => by
    have hl : l < L := by
      by_contra hn; rw [hnone l (Nat.not_lt.mp hn)] at e; cases e
    rw [hold l hl]; exact e
  have hslot : ∀ (l : Nat) p, φ' l = some p → φ l = none → ∀ i, p.slot = some i →
      t ≤ i ∧ i < t + C + 1 := by
    intro l p e e' i hi
    rcases hcases l p e e' with ⟨_, rfl⟩ | ⟨j, hj, _, rfl⟩ <;> cases hi <;> omega
  have hg : Grows φ φ' m.heap t :=
    ⟨hsub, fun l p e e' i hi => Or.inl (hslot l p e e' i hi).1⟩
  have hmap : MapOk φ' M.top.toNat := by
    have hφ := he.map
    rw [← ht] at hφ
    have hold' : ∀ (l : Nat) p, φ' l = some p → φ l = some p ∨ φ l = none := fun l p e => by
      cases e' : φ l with
      | none => exact Or.inr rfl
      | some q => rw [hsub l q e'] at e; exact Or.inl (by rw [e])
    refine ⟨fun a b p ha hb => ?_, fun l p i e hp => ?_, fun a b i f k ha hb => ?_,
      fun q c hq => hsub _ _ (hφ.prims q c hq)⟩
    · rcases hold' a p ha with ha' | ha' <;> rcases hold' b p hb with hb' | hb'
      · exact hφ.inj a b p ha' hb'
      · obtain ⟨i, hi⟩ : ∃ i, p.slot = some i := by
          rcases hcases b p hb hb' with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
        have := hφ.below a p i ha' hi; have := (hslot b p hb hb' i hi).1; omega
      · obtain ⟨i, hi⟩ : ∃ i, p.slot = some i := by
          rcases hcases a p ha ha' with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
        have := hφ.below b p i hb' hi; have := (hslot a p ha ha' i hi).1; omega
      · rcases hcases a p ha ha' with ⟨ea, rfl⟩ | ⟨j, hj, ea, rfl⟩ <;>
          rcases hcases b _ hb hb' with ⟨eb, e⟩ | ⟨j', hj', eb, e⟩
        · rw [ea, eb]
        · cases e
        · cases e
        · simp only [Place.byte.injEq] at e
          have hjj : j = j' := by omega
          rw [ea, eb, hjj]
    · rcases hold' l p e with e' | e'
      · have := hφ.below l p i e' hp; omega
      · have := (hslot l p e e' i hp).2; omega
    · rcases hold' a _ ha with ha' | ha'
      · rcases hold' b _ hb with hb' | hb'
        · exact hφ.sep a b i f k ha' hb'
        · have := hφ.below a _ i ha' rfl
          have := (hslot b _ hb hb' i rfl).1; omega
      · rcases hcases a _ ha ha' with ⟨_, e⟩ | ⟨j, _, _, e⟩ <;> cases e
  have hs' : (⟨s.store ++ [.unspecified] ++ bs.map Val.char, s.globals⟩ : State).store.length =
      L + 1 + bs.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, hL]
  refine ⟨hg, ?_, ?_⟩
  · refine he.grow hT hx (by rw [← ht]; exact hg) (by rw [htop]; rw [htop] at hmap; exact hmap)
      ⟨[.unspecified] ++ bs.map Val.char, by simp⟩ rfl ?_ (fun l hl hn' => by
        rw [hold l (by omega)]; exact hn')
    intro l p e e'
    refine ⟨?_, ?_, fun i hi => by rw [← ht]; exact (hslot l p e e' i hi).1⟩
    · rw [hs']
      rcases hcases l p e e' with ⟨h1, _⟩ | ⟨j, hj, h1, _⟩
      · rw [h1]; show L < L + 1 + bs.length; omega
      · rw [h1]; show L + 1 + j < L + 1 + bs.length; omega
    · rcases hcases l p e e' with ⟨_, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · trivial
      · have hrd : (⟨s.store ++ [.unspecified] ++ bs.map Val.char, s.globals⟩ : State).read
            (L + 1 + j) = .char bs[j]! := by
          show (s.store ++ [Val.unspecified] ++ bs.map Val.char).getD (L + 1 + j) .undefined = _
          have := getD_append_right (l := s.store ++ [Val.unspecified]) (l' := bs.map Val.char)
            (k := j) (by simpa using hj)
          rw [show (s.store ++ [Val.unspecified]).length + j = L + 1 + j by simp [hL]] at this
          rw [this, getElem!_pos _ j (by simpa using hj), List.getElem_map,
            getElem!_pos bs j hj]
        rw [hrd]
        have hq : C - 1 - j / 24 < C := by omega
        refine ⟨bs[j]!, rfl, hascii _ (by rw [getElem!_pos bs j hj]; exact List.getElem_mem _),
          by omega, by rw [(hf.2.2.2 _ hq).1]; exact kindByte_strChunk mu, ?_⟩
        have := hb j hj
        rw [freshSlots_get (by omega)] at this
        exact this
  · have hsh := hf.shape htp hC (by omega) (show t + C < M.top.toNat by omega) (by omega)
    refine .str (cs := freshSlots t C) (by rw [List.length_range']; exact hsh) hL' fun j hj => ?_
    rw [List.length_range'] at hj
    rw [getElem!_pos _ j (by rw [List.length_range']; exact hj), List.getElem_range', Nat.one_mul,
      hj' j hj, freshSlots_get (by omega)]

/-! ## Lists of characters -/

theorem charCode_charWord (c : UInt8) : charCode (charWord c) = c.toUInt64 := by
  apply UInt64.toNat_inj.mp
  unfold charCode
  rw [UInt64.toNat_shiftRight, charWord_toNat, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  omega

/-- One step of the loop of `fillFromList`. -/
def fillStep (st : Machine × UInt64 × UInt64 × UInt64) : Machine × UInt64 × UInt64 × UInt64 :=
  let h := st.1.heap
  let b := charCode (fa h st.2.1)
  let next := fb h st.2.1
  let dch := st.2.2.1
  let dj := st.2.2.2
  let dnext := Strings.nextChunk h dch dj
  let m := Strings.setChunkByte st.1 dch dj b
  (m, next, dnext, Strings.nextOffset dj)

theorem fillFromList_eq (m : Machine) (s l : UInt64) :
    Strings.fillFromList m s l =
      (LeanExe.loop (fa m.heap s) (m, l, fb m.heap s, (0 : UInt64)) fun _ st => fillStep st).1 :=
  rfl

/-- `fillFromList` of a chain of pairs whose cars are the characters `bs` into a string of
`bs.length` bytes whose distinct chunks `cs` hold no pair of the chain: the chunks' byte places
hold the characters, and the arena keeps the slots of no chunk, and the kind word and field `a`
of every slot. -/
theorem fillFromList_spec {m : Machine} {s l : UInt64} {cs ps : List Nat} {bs : List UInt8}
    {t : Nat} (hlen : fa m.heap s = UInt64.ofNat bs.length) (hbl : bs.length < 2 ^ 32)
    (hfit : bs.length ≤ 24 * cs.length) (hcl : ChunkChain m.heap cs)
    (h0 : 0 < cs.length → fb m.heap s = ref cs[0]!) (hnd : cs.Nodup)
    (hsz : ∀ x ∈ cs, x < m.heap.size) (hch : Chain m.heap t l ps) (hps : ps.length = bs.length)
    (hcar : ∀ k < ps.length, (m.heap[ps[k]!]!).a = charWord bs[k]!)
    (hdisj : ∀ x ∈ ps, x ∉ cs) {f : Nat → UInt64} (hf : ChunkFn m.heap cs f) :
    ∃ H : Array Slot, Strings.fillFromList m s l = { m with heap := H } ∧
      H.size = m.heap.size ∧ (∀ x, x ∉ cs → H[x]! = m.heap[x]!) ∧
      (∀ x : Nat, (H[x]!).kind = (m.heap[x]!).kind ∧ (H[x]!).a = (m.heap[x]!).a) ∧
      ChunkFn H cs (fun q => if q < bs.length then (bs[q]!).toUInt64 else f q) := by
  obtain ⟨hl0, hget⟩ := hch.get
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 → Prop := fun k st =>
    ∃ H : Array Slot, st.1 = { m with heap := H } ∧ H.size = m.heap.size ∧
      (∀ x, x ∉ cs → H[x]! = m.heap[x]!) ∧
      (∀ x : Nat, (H[x]!).kind = (m.heap[x]!).kind ∧ (H[x]!).a = (m.heap[x]!).a) ∧
      ChunkFn H cs (fun q => if q < k then (bs[q]!).toUInt64 else f q) ∧
      st.2.1 = chainWord ps k ∧
      (k < 24 * cs.length → (st.2.2.1, st.2.2.2) = cursorAt cs k)
  have h0' : I 0 (m, l, fb m.heap s, (0 : UInt64)) := by
    refine ⟨m.heap, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun q hq => ?_, hl0,
      fun hk => ?_⟩
    · show chunkByte m.heap cs[q / 24]! (q % 24) = if q < 0 then _ else f q
      rw [ite_eq_right (by omega)]; exact hf q hq
    · show (fb m.heap s, (0 : UInt64)) = (ref cs[0 / 24]!, UInt64.ofNat (0 % 24))
      rw [h0 (by omega)]; rfl
  have hstep : ∀ k st, k < (UInt64.ofNat bs.length).toNat → I k st → I (k + 1) (fillStep st) := by
    rintro k ⟨M, w, dc, dO⟩ hk ⟨H, hM, hHs, hout, hka, hfn, hw, hdc⟩
    rw [toNat_ofNat32 hbl] at hk
    simp only at hM hw hdc
    subst hM hw
    obtain ⟨e3, e4⟩ := Prod.mk.inj (hdc (by omega))
    subst e3 e4
    have hkp : k < ps.length := by omega
    obtain ⟨ho, _, hnext⟩ := hget k hkp
    have hmp : ps[k]! ∈ ps := by rw [getElem!_pos ps k hkp]; exact List.getElem_mem _
    have hcD : ChunkChain H cs := hcl.congr (fun x _ => (hka x).2)
    have hdl : k / 24 < cs.length := by omega
    have hmD : cs[k / 24]! ∈ cs := by rw [getElem!_pos cs _ hdl]; exact List.getElem_mem _
    have hpk : H[ps[k]!]! = m.heap[ps[k]!]! := hout _ (hdisj _ hmp)
    have hbyte : charCode (fa H (chainWord ps k)) = (bs[k]!).toUInt64 := by
      unfold chainWord fa
      rw [ite_eq_left hkp, slotAt_ref H ho.lt, hpk, hcar k hkp, charCode_charWord]
    have hnx : fb H (chainWord ps k) = chainWord ps (k + 1) := by
      unfold chainWord fb
      rw [ite_eq_left hkp, slotAt_ref H ho.lt, hpk, hnext]
      rfl
    have hHsz : ∀ x ∈ cs, x < H.size := fun x hx => by rw [hHs]; exact hsz x hx
    have hwr := ChunkFn.write (m := { m with heap := H }) hfn hnd hcD hHsz (q := k) (by omega)
      (toUInt64_lt256 bs[k]!)
    obtain ⟨hsz', hslots⟩ := setChunkByte_heap { m with heap := H } (c := cs[k / 24]!)
      (k := k % 24) (by have := hcD.get_lt hdl; omega) (hHsz _ hmD) (by omega) (bs[k]!).toUInt64
    refine ⟨(Strings.setChunkByte { m with heap := H } (ref cs[k / 24]!)
      (UInt64.ofNat (k % 24)) (bs[k]!).toUInt64).heap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Strings.setChunkByte { m with heap := H } (ref cs[k / 24]!) (UInt64.ofNat (k % 24))
        (charCode (fa H (chainWord ps k))) = _
      rw [hbyte]; rfl
    · rw [hsz']; exact hHs
    · intro x hx
      rw [(hslots x).2.2 (fun e => hx (e ▸ hmD))]; exact hout x hx
    · intro x
      rw [(hslots x).1, (hslots x).2.1]; exact hka x
    · intro p hp
      refine (hwr p hp).trans ?_
      show (if p = k then (bs[k]!).toUInt64 else if p < k then (bs[p]!).toUInt64 else f p) =
        if p < k + 1 then (bs[p]!).toUInt64 else f p
      by_cases e : p = k
      · rw [ite_eq_left e, ite_eq_left (by omega), e]
      · rw [ite_eq_right e]
        by_cases hr : p < k
        · rw [ite_eq_left hr, ite_eq_left (by omega)]
        · rw [ite_eq_right hr, ite_eq_right (by omega)]
    · exact hnx
    · intro hq
      obtain ⟨n1, n2⟩ := cursor_next hcD (p := k) (by omega)
      show (Strings.nextChunk H _ _, Strings.nextOffset _) = _
      rw [n1, n2]; rfl
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat bs.length)
    (f := fun _ st => fillStep st) I h0' (fun k st hk hI => hstep k st hk hI)
  rw [toNat_ofNat32 hbl] at hfin
  obtain ⟨H, hM, hHs, hout, hka, hfn, _, _⟩ := hfin
  exact ⟨H, by rw [fillFromList_eq, hlen]; exact hM, hHs, hout, hka, hfn⟩

/-! ## Writes of characters -/

theorem storeField_mutChunk {f : Fin 4} (hf : 0 < f.val) :
    storeField (mkKind K_CHUNK CH_BYTES 0 ||| MUTABLE) f = true := by
  revert f; decide

/-- A write of a byte place of a mutable chunk is a store write. -/
theorem keep_setChunkByte {φ : LocMap} {m : Machine} {t i k : Nat} {l : Loc}
    (hl : φ l = some (.byte i k)) (hk : k < 24) (hi : i < 2 ^ 61)
    (hmut : (m.heap[i]!).kind = mkKind K_CHUNK CH_BYTES 0 ||| MUTABLE) (b : UInt64) :
    Keep φ m.heap t (Strings.setChunkByte m (ref i) (UInt64.ofNat k) b).heap := by
  rw [setChunkByte_eq m hi hk]
  exact keep_set_place (by rw [hmut]; exact storeField_mutChunk (by show 0 < k / 8 + 1; omega))
    ⟨l, Or.inr ⟨k, hl, rfl⟩⟩

/-- A write of a character at the byte place of a location is the reference's write of the
character at the location. -/
theorem StoreRep.writeByte {φ : LocMap} {m : Machine} {t : Nat} {T : TopRel} {s : State}
    (hT : T.Stable) (hs : StoreRep φ m.heap t T s) (hφ : MapOk φ t) (ht : t ≤ 2 ^ 24)
    {l : Loc} {i k : Nat} (hl : φ l = some (.byte i k))
    (hmut : (m.heap[i]!).kind = mkKind K_CHUNK CH_BYTES 0 ||| MUTABLE) {c : UInt8}
    (hc : c < 128) :
    StoreRep φ (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap t T
      (s.write l (.char c)) := by
  obtain ⟨hlt, c0, _, _, hk24, hkb, _⟩ := hs l _ hl
  have hit : i < t := hφ.below l _ i hl rfl
  have hsz : i < m.heap.size := lt_size_of_kind (by rw [hkb]; decide)
  have hk : Keep φ m.heap t (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap :=
    keep_setChunkByte hl hk24 (by omega) hmut _
  obtain ⟨_, hslots⟩ := setChunkByte_heap m (by omega : i < 2 ^ 61) hsz hk24 c.toUInt64
  have hval : ∀ {u : UInt64} {v : Val}, ValRep φ m.heap t T u v →
      ValRep φ (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap t T u v :=
    fun hx => ValRep.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hk (Grows.refl φ _ t) le_rfl hr)
      hk (Grows.refl φ _ t) le_rfl hx
  intro l' p hl'
  refine ⟨by rw [State.write_length]; exact (hs l' p hl').1, ?_⟩
  rw [State.read_write s hlt]
  by_cases e : l' = l
  · subst e
    rw [ite_eq_left rfl]
    rw [hl] at hl'; cases hl'
    refine ⟨c, rfl, hc, hk24, by rw [(hslots i).1]; exact hkb, ?_⟩
    rw [chunkByte_setChunkByte m (by omega) hsz hk24 (toUInt64_lt256 c) i hk24,
      ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right e]
    have hpv := (hs l' p hl').2
    cases p with
    | field j g =>
      have hj : j ≠ i := by rintro rfl; exact hφ.sep l' l j g k hl' hl
      show ValRep φ _ t T (((Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap[j]!).field g) _
      rw [(hslots j).2.2 hj]; exact hval hpv
    | byte j k' =>
      obtain ⟨c', hv, hc', hk', hkb', hb'⟩ := hpv
      have hne : ¬ (j = i ∧ k' = k) := by
        rintro ⟨rfl, rfl⟩; exact e (hφ.inj l' l _ hl' hl)
      refine ⟨c', hv, hc', hk', by rw [(hslots j).1]; exact hkb', ?_⟩
      rw [chunkByte_setChunkByte m (by omega) hsz hk24 (toUInt64_lt256 c) j hk', ite_eq_right hne]
      exact hb'
    | obj _ => trivial
    | prim _ => trivial

/-- `string-set!`: a write of a character at the byte place of a location of a mutable string keeps
the invariants of evaluation, with the reference's write at the location. -/
theorem EvalOk.writeByte {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {l : Loc} {i k : Nat} (hl : φ l = some (.byte i k))
    (hmut : (m.heap[i]!).kind = mkKind K_CHUNK CH_BYTES 0 ||| MUTABLE) {c : UInt8}
    (hc : c < 128) :
    EvalOk φ T (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64)
      (s.write l (.char c)) := by
  have hm := he.inv
  have h24 : m.top.toNat ≤ 2 ^ 24 := by have := hm.top_le; have := hm.cap_le; omega
  obtain ⟨hlt, c0, _, _, hk24, hkb, _⟩ := he.store l _ hl
  have hit : i < m.top.toNat := he.map.below l _ i hl rfl
  have hsz : i < m.heap.size := lt_size_of_kind (by rw [hkb]; decide)
  have hk : Keep φ m.heap m.top.toNat
      (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap :=
    keep_setChunkByte hl hk24 (by omega) hmut _
  obtain ⟨hsz', hslots⟩ := setChunkByte_heap m (by omega : i < 2 ^ 61) hsz hk24 c.toUInt64
  have hsame : ∀ j : Nat, kindByte (m.heap[j]!).kind ≠ K_CHUNK →
      (Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap[j]! = m.heap[j]! :=
    fun j hj => (hslots j).2.2 (by rintro rfl; exact hj hkb)
  refine ⟨⟨by rw [hsz']; exact hm.size, hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.len_le,
    hm.outCap_le, hm.free, hm.nfree⟩, he.live, he.map,
    he.store.writeByte hT he.map h24 hl hmut hc, ?_, ?_, ?_, ?_,
    ?_, ⟨fun a b ha hb hli => he.links.1 a b ha hb ((LinksTo.keep hk ha).mp hli),
      fun a b x ha hb h1 h2 hla hlb => he.links.2 a b x ha hb h1 h2 ((LinksTo.keep hk ha).mp hla)
        ((LinksTo.keep hk hb).mp hlb)⟩⟩
  · intro j x hx
    have hx' : SymAt m.heap m.top.toNat (ref j) j x := hx.keep hk.symm le_rfl
    have hkj : kindByte (m.heap[j]!).kind = K_SYMBOL := by
      rw [hx'.2.1]; exact kindByte_symbol _ (kwCode_lt x)
    have hj := hsame j (by rw [hkj]; decide)
    show ((Strings.setChunkByte m (ref i) (UInt64.ofNat k) c.toUInt64).heap[j]!).b = UNBOUND ∧ _ ∨ _
    rw [hj]
    exact he.globals j x hx'
  · intro a b x ha hb
    exact he.syms a b x (ha.keep hk.symm le_rfl) (hb.keep hk.symm le_rfl)
  · intro j hj hkj
    rw [hk.kind hj] at hkj
    obtain ⟨x, hx, hasc⟩ := he.symsWf j hj hkj
    exact ⟨x, hx.keep hk le_rfl, hasc⟩
  · exact he.chain.keep hk le_rfl fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  · refine he.fresh.step hk le_rfl (fun _ _ => rfl) fun l' _ hn => ⟨hn, ?_⟩
    have hne : l' ≠ l := by rintro rfl; rw [hl] at hn; cases hn
    rw [State.read_write s hlt, ite_eq_right hne]

/-- The reading of a string survives a change of the arena that keeps its slot and its chunks. -/
theorem StrRead.congr {h h' : Array Slot} {w : UInt64} {cs : List Nat} {bs : List UInt8}
    (hr : StrRead h w cs bs) (hw : slotAt h' w = slotAt h w)
    (hcs : ∀ x ∈ cs, h'[x]! = h[x]!) : StrRead h' w cs bs := by
  have hfit := hr.fits
  refine ⟨by unfold fa; rw [hw]; exact hr.len, hr.lt, hr.fits,
    hr.chain.congr fun x hx => by rw [hcs x hx], fun h0 => by unfold fb; rw [hw]; exact hr.first h0,
    fun p hp => ?_⟩
  have hm : cs[p / 24]! ∈ cs := by
    rw [getElem!_pos cs _ (by omega)]; exact List.getElem_mem _
  unfold chunkByte; rw [hcs _ hm]; exact hr.bytes p hp

/-- The spelling of a symbol is ASCII. -/
theorem EvalOk.sym_ascii {φ : LocMap} {T : TopRel} {m : Machine} {s : State}
    (he : EvalOk φ T m s) {w : UInt64} {x : Sym} (hx : SymObj m.heap m.top.toNat w x) :
    ∀ b ∈ x, b < 128 := by
  obtain ⟨i, hi⟩ := hx
  have hkb : kindByte (m.heap[i]!).kind = K_SYMBOL := by
    rw [hi.2.1]; exact kindByte_symbol _ (kwCode_lt x)
  obtain ⟨x', hx', hasc⟩ := he.symsWf i hi.1.2.2.1 hkb
  have hw : w = ref i := hi.1.1
  subst hw
  rw [SymObj.unique ⟨i, hi⟩ ⟨i, hx'⟩]
  exact hasc

/-! ## Shapes of strings -/

/-- The chunks of a string lie below the bound, with the string's flag. -/
theorem StrShape.chunk {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : StrShape h t mu w i n cs) {x : Nat} (hx : x ∈ cs) :
    x < t ∧ (h[x]!).kind = mkKind K_CHUNK CH_BYTES 0 ||| strFlag mu := by
  obtain ⟨hxt, hok⟩ := hs.2.2.2.2.2.below x hx
  refine ⟨hxt, ?_⟩
  rw [hok]
  cases mu <;> decide

/-- `isMutable` reads a string's flag. -/
theorem StrShape.isMutable {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : StrShape h t mu w i n cs) : isMutable h w = mu := by
  obtain ⟨ho, hk, _⟩ := hs
  unfold Demos.Scheme.Machine.isMutable
  rw [ho.1, slotAt_ref h ho.lt, hk]
  cases mu <;> decide

theorem map_key_false (bs : List UInt8) :
    bs.map (Demos.Scheme.Semantics.Strings.key false) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, ih]; rfl

/-- `compareStrings` without folding is 1 exactly when two strings have the same bytes. -/
theorem compareStrings_one_iff {h : Array Slot} {a b : UInt64} {csa csb : List Nat}
    {as bs : List UInt8} (ha : StrRead h a csa as) (hb : StrRead h b csb bs) :
    Strings.compareStrings h a b false = 1 ↔ as = bs := by
  rw [compareStrings_eq ha hb, map_key_false, map_key_false]
  constructor
  · intro e
    apply (compareBytes_eq_iff as bs).mp
    revert e
    cases Demos.Scheme.Semantics.Strings.compareBytes as bs <;> intro e
    · exact absurd e (by decide)
    · rfl
    · exact absurd e (by decide)
  · intro e; rw [(compareBytes_eq_iff as bs).mpr e]; rfl

end Demos.Scheme.Refinement
