module

public import Demos.Scheme.Machine.Run
public import LeanExe.Dialect.ArrayLemmas
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-! The arena of the executable interpreter as the refinement proof reads it: the words of
references and of kinds, the shape invariant of the machine record, the effect of each helper that
allocates or writes a slot, and the runs of the machine.

A slot is named by its index, a natural number, and `ref i` is the word that refers to it.  Every
lemma about a helper states the record after the helper as an update of the record before it, or
the read of a slot after it, so that the proofs of the parts unfold one helper at a time.  `Reach`
counts the steps of `step` from a machine whose outcome is not decided and whose phase is not
`DONE`.  `runWith` iterates `runStep`, which collects before a step from the modes `EVAL`,
`RETURN`, and `APPLY` when the arena runs low and is `step` otherwise: `ReachOff` counts steps
from machines in other modes, which are steps of `runStep` too, `RuleReach` the steps of one rule
of the evaluator, a step from such a mode followed by steps of `ReachOff`, and `RunReach` the steps
of `runStep`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine

/-! ## Words -/

/-- The word that refers to slot `i`. -/
def ref (i : Nat) : UInt64 := mkRef (UInt64.ofNat i)

theorem ref_toNat {i : Nat} (hi : i < 2 ^ 61) : (ref i).toNat = 8 * i + 1 := by
  unfold ref mkRef
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    show (3 : UInt64).toNat % 64 = 3 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 3) (b := 1) (by omega) i
  rw [Nat.shiftLeft_eq] at this
  omega

theorem refIdx_ref {i : Nat} (hi : i < 2 ^ 61) : ((ref i) >>> 3).toNat = i := by
  rw [UInt64.toNat_shiftRight, ref_toNat hi, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftRight_eq_div_pow]
  omega

theorem ref_inj {i j : Nat} (hi : i < 2 ^ 61) (hj : j < 2 ^ 61) : ref i = ref j ↔ i = j := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [ref_toNat hi, ref_toNat hj] at this
    omega
  · rintro rfl; rfl

theorem tag_ref {i : Nat} (hi : i < 2 ^ 61) : (ref i) &&& 7 = 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, ref_toNat hi, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show (8 * i + 1) % 8 = 1
  omega

theorem isRef_ref {i : Nat} (hi : i < 2 ^ 61) : isRef (ref i) = true := by
  unfold isRef; rw [tag_ref hi]; rfl

theorem slotAt_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : slotAt h (ref i) = h[i]! := by
  unfold slotAt; rw [refIdx_ref hi]

theorem mkRef_eq_ref {t : UInt64} (_ht : t.toNat < 2 ^ 61) : mkRef t = ref t.toNat := by
  unfold ref; rw [UInt64.ofNat_toNat]

/-- A word whose tag is not 1 refers to no slot. -/
theorem ne_ref_of_tag {w : UInt64} (hw : w &&& 7 ≠ 1) {i : Nat} (hi : i < 2 ^ 61) : w ≠ ref i := by
  rintro rfl; exact hw (tag_ref hi)

/-! ## Kind words -/

theorem lor_mul_add {a b i : Nat} (hb : b < 2 ^ i) : a * 2 ^ i ||| b = a * 2 ^ i + b := by
  have := Nat.shiftLeft_add_eq_or_of_lt (a := a) hb
  rw [Nat.shiftLeft_eq] at this
  exact this.symm

/-- The number of a kind word: a count of `2^32` or more loses its high bits. -/
theorem mkKind_toNat_mod (k s n : UInt64) (hk : k < 65536) (hs : s < 65536) :
    (mkKind k s n).toNat = k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296 := by
  unfold mkKind
  have hk' : k.toNat < 65536 := hk
  have hs' : s.toNat < 65536 := hs
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (16 : UInt64).toNat = 16 from rfl,
    show (32 : UInt64).toNat = 32 from rfl, Nat.shiftLeft_eq]
  have hn : n.toNat * 2 ^ 32 % 2 ^ 64 = n.toNat % 2 ^ 32 * 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (by omega : 16 < 64), Nat.mod_eq_of_lt (by omega : 32 < 64),
    Nat.mod_eq_of_lt (by omega : s.toNat * 2 ^ 16 < 2 ^ 64), hn, Nat.or_comm k.toNat,
    lor_mul_add (by omega : k.toNat < 2 ^ 16), Nat.or_comm,
    lor_mul_add (by omega : s.toNat * 2 ^ 16 + k.toNat < 2 ^ 32)]
  omega

theorem mkKind_toNat (k s n : UInt64) (hk : k < 65536) (hs : s < 65536) (hn : n < 4294967296) :
    (mkKind k s n).toNat = k.toNat + s.toNat * 65536 + n.toNat * 4294967296 := by
  have hn' : n.toNat < 4294967296 := hn
  rw [mkKind_toNat_mod k s n hk hs, Nat.mod_eq_of_lt hn']

theorem countOf_mkKind {k s n : UInt64} (hk : k < 65536) (hs : s < 65536) (hn : n < 4294967296) :
    countOf (mkKind k s n) = n := by
  apply UInt64.toNat_inj.mp
  unfold countOf
  rw [UInt64.toNat_shiftRight, mkKind_toNat k s n hk hs hn,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have : k.toNat < 65536 := hk
  have : s.toNat < 65536 := hs
  omega

theorem subOf_mkKind {k s n : UInt64} (hk : k < 65536) (hs : s < 256) :
    subOf (mkKind k s n) = s := by
  apply UInt64.toNat_inj.mp
  have hs' : s.toNat < 256 := hs
  unfold subOf
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, mkKind_toNat_mod k s n hk (by
    show s.toNat < 65536; omega), show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : k.toNat < 65536 := hk
  omega

theorem kindByte_mkKind {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    kindByte (mkKind k s n) = k := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  unfold kindByte
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The mutability flag leaves the kind byte. -/
theorem kindByte_or_mutable (x : UInt64) : kindByte (x ||| MUTABLE) = kindByte x := by
  apply UInt64.toNat_inj.mp
  unfold kindByte
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 8) &&& 255 = x.toNat &&& 255
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · subst hj
    have : Nat.testBit 255 8 = false := by decide
    simp [this]
  · simp [hj]

theorem or_mutable_and (x : UInt64) : (x ||| MUTABLE) &&& MUTABLE = MUTABLE := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 8) &&& 2 ^ 8 = 2 ^ 8
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · simp [hj]
  · simp [hj]

/-- A kind word whose kind is below 256 carries no mutability flag. -/
theorem mkKind_and_mutable {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    mkKind k s n &&& MUTABLE = 0 := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs]
  show (k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296) &&& 2 ^ 8 = 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · subst hj
    simp only [decide_true, Bool.and_true, Nat.zero_testBit]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega
  · simp [hj]

/-- A bit of a mask that is clear stays clear under a flag in another bit. -/
theorem or_two_pow_and {x a y : Nat} (hy : y.testBit a = false) : (x ||| 2 ^ a) &&& y = x &&& y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : a = j
  · subst hj; simp [hy]
  · simp [hj]

/-- A kind word whose kind is below 256 carries no mark. -/
theorem mkKind_and_marked {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    mkKind k s n &&& MARKED = 0 := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs]
  show (k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296) &&& 2 ^ 9 = 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : 9 = j
  · subst hj
    simp only [decide_true, Bool.and_true, Nat.zero_testBit]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega
  · simp [hj]

/-- The mutability flag adds no mark. -/
theorem or_mutable_and_marked (x : UInt64) : (x ||| MUTABLE) &&& MARKED = x &&& MARKED := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  exact or_two_pow_and (a := 8) (y := 512) (by decide)

/-! ## The shape of the machine record -/

/-- The chain of slots from the word `w` through the link `link` of each slot: the slots `is`, each
from 1 below `t`, ending with `NONE`. -/
def Linked (h : Array Slot) (t : Nat) (link : Slot → UInt64) : UInt64 → List Nat → Prop
  | w, [] => w = NONE
  | w, i :: is => w = ref i ∧ 1 ≤ i ∧ i < t ∧ Linked h t link (link h[i]!) is

theorem ref_ne_none {i : Nat} (h1 : 1 ≤ i) (hi : i < 2 ^ 61) : ref i ≠ NONE := by
  intro e
  have := congrArg UInt64.toNat e
  rw [ref_toNat hi, show NONE.toNat = 1 from rfl] at this
  omega

section Chains

variable {h h' : Array Slot} {t : Nat} {link : Slot → UInt64}

theorem Linked.bound {w : UInt64} {is : List Nat} (hl : Linked h t link w is) :
    ∀ i ∈ is, 1 ≤ i ∧ i < t := by
  induction is generalizing w with
  | nil => intro i hi; simp at hi
  | cons j is ih =>
    obtain ⟨_, h1, h2, hl⟩ := hl
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨h1, h2⟩
    · exact ih hl i hi

theorem Linked.congr {w : UInt64} {is : List Nat} (hl : Linked h t link w is)
    (he : ∀ i ∈ is, link h'[i]! = link h[i]!) : Linked h' t link w is := by
  induction is generalizing w with
  | nil => exact hl
  | cons j is ih =>
    obtain ⟨e, h1, h2, hl⟩ := hl
    refine ⟨e, h1, h2, ?_⟩
    rw [he j (by simp)]
    exact ih hl fun i hi => he i (by simp [hi])

/-- Below `2^61` slots, distinct slots have distinct words, so a word starts one chain. -/
theorem Linked.unique (ht : t ≤ 2 ^ 61) {w : UInt64} {is is' : List Nat}
    (h1 : Linked h t link w is) (h2 : Linked h t link w is') : is = is' := by
  induction is generalizing w is' with
  | nil =>
    cases is' with
    | nil => rfl
    | cons j is' =>
      have h1' : w = NONE := h1
      obtain ⟨e, hj, hjt, -⟩ := h2
      exact absurd (e.symm.trans h1') (ref_ne_none hj (by omega))
  | cons i is ih =>
    obtain ⟨e1, hi, hit, h1⟩ := h1
    cases is' with
    | nil =>
      have h2' : w = NONE := h2
      exact absurd (e1.symm.trans h2') (ref_ne_none hi (by omega))
    | cons j is' =>
      obtain ⟨e2, hj, hjt, h2⟩ := h2
      have hij : i = j := (ref_inj (by omega) (by omega)).mp (e1.symm.trans e2)
      subst hij
      rw [ih h1 h2]

theorem Linked.append_right {w : UInt64} {as bs : List Nat}
    (hl : Linked h t link w (as ++ bs)) : ∃ u, Linked h t link u bs := by
  induction as generalizing w with
  | nil => exact ⟨w, hl⟩
  | cons i as ih =>
    obtain ⟨-, -, -, hl⟩ := hl
    exact ih hl

/-- A chain below slot `2^61` visits each slot once: there distinct slots have distinct words, so a
slot visited twice would make the chain from its first visit equal to the shorter chain from its
second.  Above `2^61` the words wrap, `ref (2 ^ 61)` being `NONE`, and a chain may repeat. -/
theorem Linked.nodup (ht : t ≤ 2 ^ 61) {w : UInt64} {is : List Nat}
    (hl : Linked h t link w is) : is.Nodup := by
  induction is generalizing w with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨-, hi, hit, hrest⟩ := hl
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hrest⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    obtain ⟨u, hu⟩ := Linked.append_right hrest
    obtain ⟨-, hu1, hu2, hu3⟩ := hu
    have hw : Linked h t link (ref i) (i :: (pre ++ i :: post)) := ⟨rfl, hi, hit, hrest⟩
    have := congrArg List.length
      (Linked.unique ht hw (show Linked h t link (ref i) (i :: post) from ⟨rfl, hu1, hu2, hu3⟩))
    simp only [List.length_cons, List.length_append] at this
    omega

end Chains

/-- The first `n` slots of the chain from `w` through `link`, fewer when the chain ends at
`NONE`. -/
def chainSlots (h : Array Slot) (link : Slot → UInt64) : Nat → UInt64 → List Nat
  | 0, _ => []
  | n + 1, w => if w = NONE then [] else
      (w >>> 3).toNat :: chainSlots h link n (link h[(w >>> 3).toNat]!)

/-- The slots of the free list: the chain from `free` through field `a`, `nfree` of them. -/
def freeSlots (m : Machine) : List Nat := chainSlots m.heap Slot.a m.nfree.toNat m.free

/-- A chain below slot `2^61` is the first slots of the chain, as many as it has. -/
theorem Linked.chainSlots_eq {h : Array Slot} {t : Nat} {link : Slot → UInt64} (ht : t ≤ 2 ^ 61) :
    ∀ {w : UInt64} {is : List Nat}, Linked h t link w is → chainSlots h link is.length w = is
  | _, [], _ => rfl
  | w, i :: is, hl => by
    obtain ⟨hw, h1, h2, hr⟩ := hl
    subst hw
    rw [List.length_cons, chainSlots, ite_eq_right (ref_ne_none h1 (by omega)), refIdx_ref (by omega),
      Linked.chainSlots_eq ht hr]

/-- Slot `i` is in use below `t`: it lies from 1 below `t` and its kind byte is not 0. -/
def Used (h : Array Slot) (t : Nat) (i : Nat) : Prop := 1 ≤ i ∧ i < t ∧ kindByte (h[i]!).kind ≠ 0

/-- Slot `i` is in use in `m'` and was not in use in `m`: a slot that the steps from `m` to `m'`
allocated. -/
def NewIn (m m' : Machine) (i : Nat) : Prop :=
  ¬ Used m.heap m.top.toNat i ∧ Used m'.heap m'.top.toNat i

/-- The shape that every machine of a run keeps: the arena holds `cap` slots, at most `2^24`, the
allocation index `top` lies from 1 to `cap` (or is 1 when `cap` is 0), the output buffer holds
`outCap` bytes, at least `outLen`, before the mark stack's `cap` words, the free list from `free`
is a chain through field `a` of `nfree` slots below `top`, each with the kind word 0, and no kind
word below `top` carries the collector's mark. -/
structure Inv (m : Machine) : Prop where
  size : m.heap.size = m.cap.toNat
  cap_le : m.cap.toNat ≤ 2 ^ 24
  top_pos : 1 ≤ m.top.toNat
  top_le : m.top.toNat ≤ max m.cap.toNat 1
  out_size : m.out.size = m.outCap.toNat + m.cap.toNat
  len_le : m.outLen.toNat ≤ m.outCap.toNat
  outCap_le : m.outCap.toNat ≤ 2 ^ 24
  freeList : Linked m.heap m.top.toNat Slot.a m.free (freeSlots m)
  freeLen : (freeSlots m).length = m.nfree.toNat
  freeKind : ∀ i ∈ freeSlots m, (m.heap[i]!).kind = 0
  unmarked : ∀ i < m.top.toNat, (m.heap[i]!).kind &&& MARKED = 0

theorem Inv.top_lt {m : Machine} (hm : Inv m) : m.top.toNat < 2 ^ 24 + 1 := by
  have := hm.top_le; have := hm.cap_le; omega

theorem Inv.top_le61 {m : Machine} (hm : Inv m) : m.top.toNat ≤ 2 ^ 61 := by
  have := hm.top_lt; omega

/-- The shape invariant depends only on the arena, the allocation index, the output buffer, and
the free list. -/
theorem Inv.of_eq {m m' : Machine} (hm : Inv m) (h1 : m'.heap = m.heap) (h2 : m'.cap = m.cap)
    (h3 : m'.top = m.top) (h4 : m'.out = m.out) (h5 : m'.outLen = m.outLen)
    (h6 : m'.outCap = m.outCap) (h7 : m'.free = m.free := by rfl)
    (h8 : m'.nfree = m.nfree := by rfl) : Inv m' := by
  have hf : freeSlots m' = freeSlots m := by unfold freeSlots; rw [h1, h7, h8]
  exact ⟨by rw [h1, h2]; exact hm.size, by rw [h2]; exact hm.cap_le, by rw [h3]; exact hm.top_pos,
    by rw [h3, h2]; exact hm.top_le, by rw [h4, h6, h2]; exact hm.out_size,
    by rw [h5, h6]; exact hm.len_le, by rw [h6]; exact hm.outCap_le,
    by rw [hf, h1, h3, h7]; exact hm.freeList, by rw [hf, h8]; exact hm.freeLen,
    by rw [hf, h1]; exact hm.freeKind, by rw [h1, h3]; exact hm.unmarked⟩

theorem Inv.nodup {m : Machine} (hm : Inv m) : (freeSlots m).Nodup :=
  hm.freeList.nodup hm.top_le61

theorem Inv.free_mem {m : Machine} (hm : Inv m) {i : Nat} (hi : i ∈ freeSlots m) :
    1 ≤ i ∧ i < m.top.toNat :=
  hm.freeList.bound i hi

/-- The free list holds at most the slots below `top`. -/
theorem Inv.nfree_le {m : Machine} (hm : Inv m) : m.nfree.toNat ≤ m.top.toNat := by
  rw [← hm.freeLen]
  have := hm.nodup.length_le_of_subset (l₂ := List.range m.top.toNat)
    (fun i hi => List.mem_range.mpr (hm.free_mem hi).2)
  rwa [List.length_range] at this

theorem Inv.freeSlots_nil {m : Machine} (hm : Inv m) (hf : m.free = NONE) : freeSlots m = [] := by
  have hl := hm.freeList
  generalize freeSlots m = fs at hl ⊢
  cases fs with
  | nil => rfl
  | cons i rest =>
    obtain ⟨e, h1, h2, -⟩ := hl
    exact absurd (e.symm.trans hf) (ref_ne_none h1 (by have := hm.top_lt; omega))

theorem Inv.nfree_zero {m : Machine} (hm : Inv m) (hf : m.free = NONE) : m.nfree.toNat = 0 := by
  rw [← hm.freeLen, hm.freeSlots_nil hf]; rfl

/-- The head of a free list that is not empty. -/
theorem Inv.free_head {m : Machine} (hm : Inv m) (hf : m.free ≠ NONE) :
    ∃ i rest, freeSlots m = i :: rest ∧ m.free = ref i ∧ 1 ≤ i ∧ i < m.top.toNat ∧
      Linked m.heap m.top.toNat Slot.a (m.heap[i]!).a rest := by
  have hl := hm.freeList
  generalize freeSlots m = fs at hl ⊢
  cases fs with
  | nil => exact absurd (show m.free = NONE from hl) hf
  | cons i rest => exact ⟨i, rest, rfl, hl⟩

/-- Every field of the record other than the arena, the allocation index, the free list, and the
value register. -/
def SameRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val, free := m'.free, nfree := m'.nfree }

/-! ## Allocation and writes -/

/-- The number of slots that the machine can still allocate: the free list's and those from
`top`. -/
def room (m : Machine) : Nat := m.nfree.toNat + (m.cap.toNat - m.top.toNat)

/-- The slot of the `q`-th next allocation, counted from 0: the free list's slots in order, then
the slots from `top`. -/
def Fresh (m : Machine) (q : Nat) : Nat :=
  if q < m.nfree.toNat then (freeSlots m)[q]! else m.top.toNat + (q - m.nfree.toNat)

/-- The allocation index after one allocation: `top` when the free list serves it, `top + 1`
otherwise. -/
def allocTop (m : Machine) : UInt64 := if m.free = NONE then m.top + 1 else m.top

/-- The free list after one allocation. -/
def allocFree (m : Machine) : UInt64 := if m.free = NONE then m.free else fa m.heap m.free

/-- The length of the free list after one allocation. -/
def allocNfree (m : Machine) : UInt64 := if m.free = NONE then m.nfree else m.nfree - 1

theorem top_succ_toNat {m : Machine} (hm : Inv m) (h : m.top < m.cap) :
    (m.top + 1).toNat = m.top.toNat + 1 := by
  have : m.top.toNat < m.cap.toNat := h
  have := hm.cap_le
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem freeCount_toNat {m : Machine} (hm : Inv m) (hc : 1 ≤ m.cap.toNat) :
    (freeCount m).toNat = room m := by
  have h1 := hm.top_le; have h2 := hm.cap_le; have h3 := hm.nfree_le
  have hle : m.top ≤ m.cap := by rw [UInt64.le_iff_toNat_le]; omega
  unfold freeCount room
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hle]
  omega

theorem fresh_of_lt {m : Machine} {q : Nat} (hq : q < m.nfree.toNat) :
    Fresh m q = (freeSlots m)[q]! := by
  unfold Fresh; rw [ite_eq_left hq]

theorem fresh_of_le {m : Machine} {q : Nat} (hq : m.nfree.toNat ≤ q) :
    Fresh m q = m.top.toNat + (q - m.nfree.toNat) := by
  unfold Fresh; rw [ite_eq_right (by omega)]

theorem Inv.fresh_mem {m : Machine} (hm : Inv m) {q : Nat} (hq : q < m.nfree.toNat) :
    (freeSlots m)[q]! ∈ freeSlots m := by
  rw [getElem!_pos (freeSlots m) q (by rw [hm.freeLen]; exact hq)]; exact List.getElem_mem _

theorem fresh_pos {m : Machine} (hm : Inv m) (q : Nat) : 1 ≤ Fresh m q := by
  by_cases hq : q < m.nfree.toNat
  · rw [fresh_of_lt hq]; exact (hm.free_mem (hm.fresh_mem hq)).1
  · rw [fresh_of_le (by omega)]; have := hm.top_pos; omega

theorem fresh_lt_cap {m : Machine} (hm : Inv m) {q : Nat} (hq : q < room m) :
    Fresh m q < m.cap.toNat := by
  by_cases hq' : q < m.nfree.toNat
  · rw [fresh_of_lt hq']
    have := hm.free_mem (hm.fresh_mem hq'); have := hm.top_le; omega
  · rw [fresh_of_le (by omega)]; unfold room at hq; omega

theorem fresh_inj {m : Machine} (hm : Inv m) {q q' : Nat} (h : Fresh m q = Fresh m q') : q = q' := by
  by_cases hq : q < m.nfree.toNat <;> by_cases hq' : q' < m.nfree.toNat
  · rw [fresh_of_lt hq, fresh_of_lt hq',
      getElem!_pos (freeSlots m) q (by rw [hm.freeLen]; exact hq),
      getElem!_pos (freeSlots m) q' (by rw [hm.freeLen]; exact hq')] at h
    exact hm.nodup.getElem_inj.mp h
  · rw [fresh_of_lt hq, fresh_of_le (by omega)] at h
    have := (hm.free_mem (hm.fresh_mem hq)).2; omega
  · rw [fresh_of_le (by omega), fresh_of_lt hq'] at h
    have := (hm.free_mem (hm.fresh_mem hq')).2; omega
  · rw [fresh_of_le (by omega), fresh_of_le (by omega)] at h; omega

/-- A slot of a later allocation is not in use. -/
theorem fresh_not_used {m : Machine} (hm : Inv m) (q : Nat) :
    ¬ Used m.heap m.top.toNat (Fresh m q) := by
  rintro ⟨_, h2, h3⟩
  by_cases hq : q < m.nfree.toNat
  · rw [fresh_of_lt hq, hm.freeKind _ (hm.fresh_mem hq)] at h3; exact h3 rfl
  · rw [fresh_of_le (by omega)] at h2; omega

/-- A slot of a later allocation that lies below `top` is on the free list. -/
theorem fresh_free {m : Machine} (hm : Inv m) {q : Nat} (h : Fresh m q < m.top.toNat) :
    Fresh m q ∈ freeSlots m := by
  by_cases hq : q < m.nfree.toNat
  · rw [fresh_of_lt hq]; exact hm.fresh_mem hq
  · rw [fresh_of_le (by omega)] at h; omega

/-- The next allocation from a free list that is not empty takes a slot below `top`. -/
theorem fresh_lt_top {m : Machine} (hm : Inv m) (hf : m.free ≠ NONE) : Fresh m 0 < m.top.toNat := by
  obtain ⟨i, rest, hfs, -, -, h2, -⟩ := hm.free_head hf
  have hn : m.nfree.toNat = rest.length + 1 := by rw [← hm.freeLen, hfs]; rfl
  rw [fresh_of_lt (by omega), hfs, List.getElem!_cons_zero]; exact h2

/-- The free list after an allocation that writes the slot `s`: the rest of the list, unchanged
by the write. -/
theorem alloc_freeList {m : Machine} (hm : Inv m) (h : 0 < room m) (s : Slot) :
    Linked (m.heap.set! (Fresh m 0) s) (allocTop m).toNat Slot.a (allocFree m) (freeSlots m).tail ∧
      chainSlots (m.heap.set! (Fresh m 0) s) Slot.a (allocNfree m).toNat (allocFree m) =
        (freeSlots m).tail ∧
      (allocNfree m).toNat = m.nfree.toNat - 1 ∧
      (allocTop m).toNat = (if m.free = NONE then m.top.toNat + 1 else m.top.toNat) ∧
      (∀ j ∈ (freeSlots m).tail, (m.heap.set! (Fresh m 0) s)[j]! = m.heap[j]!) := by
  by_cases hf : m.free = NONE
  · have hn := hm.nfree_zero hf
    have hlt : m.top < m.cap := by
      unfold room at h; show m.top.toNat < m.cap.toNat; omega
    have hT : allocTop m = m.top + 1 := by unfold allocTop; rw [ite_eq_left hf]
    have hA : allocFree m = m.free := by unfold allocFree; rw [ite_eq_left hf]
    have hN : allocNfree m = m.nfree := by unfold allocNfree; rw [ite_eq_left hf]
    rw [hm.freeSlots_nil hf, hT, hA, hN, hn, ite_eq_left hf, top_succ_toNat hm hlt]
    exact ⟨hf, rfl, rfl, rfl, fun _ hj => absurd hj List.not_mem_nil⟩
  · obtain ⟨i, rest, hfs, hfi, h1, h2, hr⟩ := hm.free_head hf
    have hn : m.nfree.toNat = rest.length + 1 := by rw [← hm.freeLen, hfs]; rfl
    have hF : Fresh m 0 = i := by rw [fresh_of_lt (by omega), hfs, List.getElem!_cons_zero]
    have hT : allocTop m = m.top := by unfold allocTop; rw [ite_eq_right hf]
    have hA : allocFree m = (m.heap[i]!).a := by
      unfold allocFree; rw [ite_eq_right hf, hfi]; unfold fa
      rw [slotAt_ref _ (show i < 2 ^ 61 by have := hm.top_lt; omega)]
    have hN : (allocNfree m).toNat = rest.length := by
      unfold allocNfree; rw [ite_eq_right hf, UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, show (1 : UInt64).toNat = 1 from rfl]; omega)]
      rw [hn]; rfl
    have hnd : (i :: rest).Nodup := hfs ▸ hm.nodup
    have hir : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hag : ∀ j ∈ rest, (m.heap.set! i s)[j]! = m.heap[j]! := fun j hj => by
      by_cases hsz : i < m.heap.size
      · rw [LeanExe.Dialect.get_set _ _ _ _ hsz, ite_eq_right (fun (e : j = i) => hir (e ▸ hj))]
      · simp only [Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_eq_of_size_le (by omega)]
    have hr' : Linked (m.heap.set! i s) m.top.toNat Slot.a (m.heap[i]!).a rest :=
      hr.congr fun j hj => by rw [hag j hj]
    rw [hfs, hF, hT, hA, hN, ite_eq_right hf]
    refine ⟨hr', ?_, by rw [hn]; rfl, rfl, hag⟩
    exact hr'.chainSlots_eq hm.top_le61

/-- The fields of a successful allocation. -/
theorem allocSlot_ok {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    allocSlot m kind a b c d =
      { m with heap := m.heap.set! (Fresh m 0) ⟨kind, a, b, c, d⟩, val := ref (Fresh m 0),
               top := allocTop m, free := allocFree m, nfree := allocNfree m } := by
  by_cases hf : m.free = NONE
  · have hn := hm.nfree_zero hf
    have hlt : m.top < m.cap := by
      unfold room at h; show m.top.toNat < m.cap.toNat; omega
    have hF : Fresh m 0 = m.top.toNat := by rw [fresh_of_le (by omega)]; omega
    have hc : ¬ ((m.free != NONE) = true) := by rw [hf]; decide
    unfold allocSlot allocTop allocFree allocNfree
    rw [ite_eq_right hc, ite_eq_left hlt, ite_eq_left hf, ite_eq_left hf, ite_eq_left hf, hF,
      mkRef_eq_ref (by have := hm.top_lt; omega)]
  · obtain ⟨i, rest, hfs, hfi, h1, h2, -⟩ := hm.free_head hf
    have hn : m.nfree.toNat = rest.length + 1 := by rw [← hm.freeLen, hfs]; rfl
    have hF : Fresh m 0 = i := by rw [fresh_of_lt (by omega), hfs, List.getElem!_cons_zero]
    have hc : (m.free != NONE) = true := by simp [hf]
    unfold allocSlot allocTop allocFree allocNfree
    rw [ite_eq_left hc, ite_eq_right hf, ite_eq_right hf, ite_eq_right hf, hF, hfi]
    dsimp only
    rw [refIdx_ref (by have := hm.top_lt; omega)]

theorem allocSlot_full {m : Machine} (hm : Inv m) (h : room m = 0) (kind a b c d : UInt64) :
    allocSlot m kind a b c d = fail m S_SPACE 0 := by
  have hn : m.nfree.toNat = 0 := by unfold room at h; omega
  have hf : m.free = NONE := by
    by_cases hf : m.free = NONE
    · exact hf
    · obtain ⟨i, rest, hfs, -⟩ := hm.free_head hf
      have := hm.freeLen; rw [hfs, List.length_cons] at this; omega
  have hlt : ¬ m.top < m.cap := by
    unfold room at h; intro hc; have : m.top.toNat < m.cap.toNat := hc; omega
  have hc : ¬ ((m.free != NONE) = true) := by rw [hf]; decide
  unfold allocSlot; rw [ite_eq_right hc, ite_eq_right hlt]

theorem fail_of_status {m : Machine} (h : m.status ≠ 0) (st d : UInt64) : fail m st d = m := by
  unfold fail; simp [h]

theorem fail_of_zero {m : Machine} (h : m.status = 0) (st d : UInt64) :
    fail m st d = { m with status := st, detail := d, mode := DONE } := by
  unfold fail; simp [h]

/-- A failed allocation leaves the shape's fields. -/
theorem allocSlot_full_inv {m : Machine} (hm : Inv m) (h : room m = 0) (kind a b c d : UInt64) :
    Inv (allocSlot m kind a b c d) := by
  rw [allocSlot_full hm h]
  unfold fail; split
  · exact hm.of_eq rfl rfl rfl rfl rfl rfl
  · exact hm

/-- The slots of the arena after a successful allocation. -/
theorem allocSlot_get {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64)
    (j : Nat) : (allocSlot m kind a b c d).heap[j]! =
      if j = Fresh m 0 then ⟨kind, a, b, c, d⟩ else m.heap[j]! := by
  rw [allocSlot_ok hm h]
  exact LeanExe.Dialect.get_set _ _ _ _ (by rw [hm.size]; exact fresh_lt_cap hm h)

/-- An allocation keeps every slot in use. -/
theorem allocSlot_get_used {m : Machine} (hm : Inv m) (kind a b c d : UInt64) {j : Nat}
    (hj : Used m.heap m.top.toNat j) : (allocSlot m kind a b c d).heap[j]! = m.heap[j]! := by
  by_cases h : 0 < room m
  · rw [allocSlot_get hm h, ite_eq_right (fun (e : j = Fresh m 0) => fresh_not_used hm 0 (e ▸ hj))]
  · rw [allocSlot_full hm (by omega)]; unfold fail; split <;> rfl

theorem allocSlot_val {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).val = ref (Fresh m 0) := by
  rw [allocSlot_ok hm h]

/-- The allocation index after a successful allocation. -/
theorem allocSlot_top {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).top.toNat =
      (if m.free = NONE then m.top.toNat + 1 else m.top.toNat) := by
  rw [allocSlot_ok hm h]; exact (alloc_freeList hm h ⟨kind, a, b, c, d⟩).2.2.2.1

theorem allocSlot_top_le {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    m.top.toNat ≤ (allocSlot m kind a b c d).top.toNat := by
  by_cases h : 0 < room m
  · rw [allocSlot_top hm h]; split <;> omega
  · rw [allocSlot_full hm (by omega)]; unfold fail; split <;> exact le_rfl

theorem allocSlot_nfree {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).nfree.toNat = m.nfree.toNat - 1 := by
  rw [allocSlot_ok hm h]; exact (alloc_freeList hm h ⟨kind, a, b, c, d⟩).2.2.1

theorem allocSlot_freeSlots {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    freeSlots (allocSlot m kind a b c d) = (freeSlots m).tail := by
  rw [allocSlot_ok hm h]; exact (alloc_freeList hm h ⟨kind, a, b, c, d⟩).2.1

theorem allocSlot_cap {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).cap = m.cap := by
  by_cases h : 0 < room m
  · rw [allocSlot_ok hm h]
  · rw [allocSlot_full hm (by omega)]; unfold fail; split <;> rfl

/-- An allocation of a kind word without the mark keeps the shape. -/
theorem allocSlot_inv {m : Machine} (hm : Inv m) {kind : UInt64} (hk : kind &&& MARKED = 0)
    (a b c d : UInt64) : Inv (allocSlot m kind a b c d) := by
  by_cases h : 0 < room m
  · obtain ⟨hl, hcs, hN, hT, hag⟩ := alloc_freeList hm h ⟨kind, a, b, c, d⟩
    have hsz : Fresh m 0 < m.heap.size := by rw [hm.size]; exact fresh_lt_cap hm h
    have hcap := hm.cap_le
    have hF0 : Fresh m 0 < m.cap.toNat := fresh_lt_cap hm h
    have hfs := allocSlot_freeSlots hm h kind a b c d
    rw [allocSlot_ok hm h] at hfs ⊢
    refine ⟨by simp [hm.size], hm.cap_le, ?_, ?_, hm.out_size, hm.len_le, hm.outCap_le, ?_, ?_, ?_,
      ?_⟩
    · show 1 ≤ (allocTop m).toNat
      rw [hT]; have := hm.top_pos; split <;> omega
    · show (allocTop m).toNat ≤ max m.cap.toNat 1
      rw [hT]; have := hm.top_le
      split
      · next hf =>
        have hn := hm.nfree_zero hf
        unfold room at h; omega
      · omega
    · rw [hfs]; exact hl
    · rw [hfs, List.length_tail, hm.freeLen]; exact hN.symm
    · rw [hfs]; intro j hj
      show ((m.heap.set! (Fresh m 0) ⟨kind, a, b, c, d⟩)[j]!).kind = 0
      rw [hag j hj]; exact hm.freeKind j (List.mem_of_mem_tail hj)
    · intro j hj
      show ((m.heap.set! (Fresh m 0) ⟨kind, a, b, c, d⟩)[j]!).kind &&& MARKED = 0
      rw [LeanExe.Dialect.get_set _ _ _ _ hsz]
      by_cases e : j = Fresh m 0
      · rw [ite_eq_left e]; exact hk
      · rw [ite_eq_right e]
        change j < (allocTop m).toNat at hj
        rw [hT] at hj
        by_cases hjt : j < m.top.toNat
        · exact hm.unmarked j hjt
        · split at hj
          · next hf =>
            have hn := hm.nfree_zero hf
            exact absurd (show j = Fresh m 0 by rw [fresh_of_le (by omega)]; omega) e
          · omega
  · exact allocSlot_full_inv hm (by omega) _ _ _ _ _

/-- After a successful allocation, the later allocations take the slots that followed. -/
theorem allocSlot_fresh {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64)
    (q : Nat) : Fresh (allocSlot m kind a b c d) q = Fresh m (q + 1) := by
  have hN := allocSlot_nfree hm h kind a b c d
  have hT := allocSlot_top hm h kind a b c d
  have hfs := allocSlot_freeSlots hm h kind a b c d
  unfold Fresh
  rw [hN, hT, hfs]
  by_cases hf : m.free = NONE
  · have hn := hm.nfree_zero hf
    rw [ite_eq_left hf, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rw [ite_eq_right hf]
    obtain ⟨i, rest, hfs', -⟩ := hm.free_head hf
    have hn : m.nfree.toNat = rest.length + 1 := by rw [← hm.freeLen, hfs']; rfl
    rw [hfs', List.tail_cons]
    by_cases hq : q < rest.length
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), List.getElem!_cons_succ]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- The slots from `top` below the allocation index after a successful allocation: the allocated
slot. -/
theorem allocSlot_above {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64)
    {i : Nat} (h1 : m.top.toNat ≤ i) (h2 : i < (allocSlot m kind a b c d).top.toNat) :
    i = Fresh m 0 := by
  rw [allocSlot_top hm h] at h2
  by_cases hf : m.free = NONE
  · rw [ite_eq_left hf] at h2
    have hn := hm.nfree_zero hf
    rw [fresh_of_le (by omega)]; omega
  · rw [ite_eq_right hf] at h2; omega

theorem allocSlot_room {m : Machine} (hm : Inv m) (h : 0 < room m) (kind a b c d : UInt64) :
    room (allocSlot m kind a b c d) = room m - 1 := by
  have hN := allocSlot_nfree hm h kind a b c d
  have hT := allocSlot_top hm h kind a b c d
  have hC := allocSlot_cap hm kind a b c d
  unfold room at h ⊢
  rw [hN, hT, hC]
  by_cases hf : m.free = NONE
  · have hn := hm.nfree_zero hf
    rw [ite_eq_left hf]; omega
  · rw [ite_eq_right hf]
    obtain ⟨i, rest, hfs', -⟩ := hm.free_head hf
    have hn : m.nfree.toNat = rest.length + 1 := by rw [← hm.freeLen, hfs']; rfl
    omega

/-- The slots in use after a successful allocation of a kind word whose kind byte is not 0: those
before it and the allocated slot. -/
theorem allocSlot_used {m : Machine} (hm : Inv m) (h : 0 < room m) {kind : UInt64}
    (hk : kindByte kind ≠ 0) (a b c d : UInt64) (j : Nat) :
    Used (allocSlot m kind a b c d).heap (allocSlot m kind a b c d).top.toNat j ↔
      Used m.heap m.top.toNat j ∨ j = Fresh m 0 := by
  have hget := allocSlot_get hm h kind a b c d j
  have hle := allocSlot_top_le hm kind a b c d
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases e : j = Fresh m 0
    · exact Or.inr e
    · rw [hget, ite_eq_right e] at h3
      refine Or.inl ⟨h1, ?_, h3⟩
      by_cases hj : j < m.top.toNat
      · exact hj
      · exact absurd (allocSlot_above hm h kind a b c d (by omega) h2) e
  · rintro (hu | rfl)
    · have e : j ≠ Fresh m 0 := fun e => fresh_not_used hm 0 (e ▸ hu)
      exact ⟨hu.1, by have := hu.2.1; omega, by rw [hget, ite_eq_right e]; exact hu.2.2⟩
    · refine ⟨fresh_pos hm 0, ?_, by rw [hget, ite_eq_left rfl]; exact hk⟩
      rw [allocSlot_top hm h]
      by_cases hf : m.free = NONE
      · have hn := hm.nfree_zero hf
        rw [ite_eq_left hf, fresh_of_le (by omega)]; omega
      · rw [ite_eq_right hf]
        exact fresh_lt_top hm hf

/-- A write of one slot. -/
theorem set_get {h : Array Slot} {i : Nat} (hi : i < h.size) (s' : Slot) (j : Nat) :
    (h.set! i s')[j]! = if j = i then s' else h[j]! := LeanExe.Dialect.get_set _ _ _ _ hi

theorem set_get_out {h : Array Slot} {i : Nat} (hi : ¬ i < h.size) (s' : Slot) :
    h.set! i s' = h := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_eq_of_size_le (by omega)

theorem setA_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setA m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, w, (m.heap[i]!).b, (m.heap[i]!).c,
                                     (m.heap[i]!).d⟩ } := by
  unfold setA; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setB_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setB m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, w, (m.heap[i]!).c,
                                     (m.heap[i]!).d⟩ } := by
  unfold setB; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setC_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setC m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b, w,
                                     (m.heap[i]!).d⟩ } := by
  unfold setC; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setD_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setD m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b,
                                     (m.heap[i]!).c, w⟩ } := by
  unfold setD; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setCount_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (sub n : UInt64) :
    setCount m (ref i) sub n =
      { m with heap := m.heap.set! i ⟨mkKind K_FRAME sub n, (m.heap[i]!).a, (m.heap[i]!).b,
                                     (m.heap[i]!).c, (m.heap[i]!).d⟩ } := by
  unfold setCount; rw [slotAt_ref _ hi, refIdx_ref hi]

/-- A write of a slot off the free list keeps the free list. -/
theorem freeSlots_set {m : Machine} (hm : Inv m) {i : Nat} (hf : i ∉ freeSlots m) (s' : Slot) :
    freeSlots { m with heap := m.heap.set! i s' } = freeSlots m ∧
      Linked (m.heap.set! i s') m.top.toNat Slot.a m.free (freeSlots m) ∧
      ∀ j ∈ freeSlots m, (m.heap.set! i s')[j]! = m.heap[j]! := by
  have hag : ∀ j ∈ freeSlots m, (m.heap.set! i s')[j]! = m.heap[j]! := fun j hj => by
    by_cases hsz : i < m.heap.size
    · rw [set_get hsz, ite_eq_right (fun (e : j = i) => hf (e ▸ hj))]
    · rw [set_get_out hsz]
  have hl : Linked (m.heap.set! i s') m.top.toNat Slot.a m.free (freeSlots m) :=
    hm.freeList.congr fun j hj => by rw [hag j hj]
  refine ⟨?_, hl, hag⟩
  show chainSlots (m.heap.set! i s') Slot.a m.nfree.toNat m.free = _
  rw [← hm.freeLen]; exact hl.chainSlots_eq hm.top_le61

/-- A write of a slot off the free list keeps the slots of the later allocations. -/
theorem fresh_set {m : Machine} (hm : Inv m) {i : Nat} (hf : i ∉ freeSlots m) (s' : Slot)
    (q : Nat) : Fresh { m with heap := m.heap.set! i s' } q = Fresh m q := by
  unfold Fresh; rw [(freeSlots_set hm hf s').1]

/-- A write of a slot off the free list, whose kind word carries no mark when the slot lies below
`top`, keeps the shape. -/
theorem inv_set {m : Machine} (hm : Inv m) {i : Nat} {s' : Slot} (hf : i ∉ freeSlots m)
    (hk : i < m.top.toNat → s'.kind &&& MARKED = 0) : Inv { m with heap := m.heap.set! i s' } := by
  obtain ⟨hfs, hl, hag⟩ := freeSlots_set hm hf s'
  refine ⟨by simp [hm.size], hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.len_le,
    hm.outCap_le, by rw [hfs]; exact hl, by rw [hfs]; exact hm.freeLen, ?_, ?_⟩
  · rw [hfs]; intro j hj
    show ((m.heap.set! i s')[j]!).kind = 0
    rw [hag j hj]; exact hm.freeKind j hj
  · intro j hj
    show ((m.heap.set! i s')[j]!).kind &&& MARKED = 0
    by_cases hsz : i < m.heap.size
    · rw [set_get hsz]
      by_cases e : j = i
      · rw [ite_eq_left e]; exact hk (e ▸ hj)
      · rw [ite_eq_right e]; exact hm.unmarked j hj
    · rw [set_get_out hsz]; exact hm.unmarked j hj

/-- A slot whose kind byte is not 0 is off the free list. -/
theorem not_free_of_kind {m : Machine} (hm : Inv m) {i : Nat} (hk : kindByte (m.heap[i]!).kind ≠ 0) :
    i ∉ freeSlots m := fun hi => hk (by rw [hm.freeKind i hi]; rfl)

theorem pushFrame_eq (m : Machine) (sub b c d : UInt64) :
    pushFrame m sub b c d =
      let m' := allocSlot m (mkKind K_FRAME sub 0) m.k b c d
      { m' with k := m'.val } := rfl

theorem pushFrame_ok {m : Machine} (hm : Inv m) (h : 0 < room m) (sub b c d : UInt64) :
    pushFrame m sub b c d =
      { m with heap := m.heap.set! (Fresh m 0) ⟨mkKind K_FRAME sub 0, m.k, b, c, d⟩,
               val := ref (Fresh m 0), top := allocTop m, free := allocFree m,
               nfree := allocNfree m, k := ref (Fresh m 0) } := by
  unfold pushFrame; rw [allocSlot_ok hm h]

theorem pushFrameN_ok {m : Machine} (hm : Inv m) (h : 0 < room m) (sub n b c d : UInt64) :
    pushFrameN m sub n b c d =
      { m with heap := m.heap.set! (Fresh m 0) ⟨mkKind K_FRAME sub n, m.k, b, c, d⟩,
               val := ref (Fresh m 0), top := allocTop m, free := allocFree m,
               nfree := allocNfree m, k := ref (Fresh m 0) } := by
  unfold pushFrameN; rw [allocSlot_ok hm h]

theorem pushFrame_full {m : Machine} (hm : Inv m) (h : room m = 0) (sub b c d : UInt64) :
    (pushFrame m sub b c d).status = (fail m S_SPACE 0).status := by
  unfold pushFrame; rw [allocSlot_full hm h]

theorem pushFrameN_full {m : Machine} (hm : Inv m) (h : room m = 0) (sub n b c d : UInt64) :
    (pushFrameN m sub n b c d).status = (fail m S_SPACE 0).status := by
  unfold pushFrameN; rw [allocSlot_full hm h]

/-! ## Runs -/

/-- `Reach names src n m m'`: `n` steps of the run lead from `m` to `m'`, each taken from a
machine whose outcome is not decided and whose phase is not `DONE`. -/
inductive Reach (names : Array UInt64) (src : LeanExe.Bytes) : Nat → Machine → Machine → Prop
  | refl (m : Machine) : Reach names src 0 m m
  | next {n : Nat} {m m' : Machine} : m.status = 0 → m.mode ≠ DONE →
      Reach names src n (Demos.Scheme.Machine.step names src m) m' → Reach names src (n + 1) m m'

namespace Reach

variable {names : Array UInt64} {src : LeanExe.Bytes}

theorem trans {a b : Nat} {m₁ m₂ m₃ : Machine} (h₁ : Reach names src a m₁ m₂)
    (h₂ : Reach names src b m₂ m₃) : Reach names src (a + b) m₁ m₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | next hs hd _ ih =>
    rw [Nat.add_right_comm]
    exact .next hs hd (ih h₂)

theorem one {m : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE) :
    Reach names src 1 m (step names src m) := .next hs hd (.refl _)

end Reach

/-- The run of `step` from `m` for `fuel` steps: the loop of `runWith` with `step` in place of
`runStep`, which is the loop of `runWith` while no collection runs. -/
def runFrom (names : Array UInt64) (src : LeanExe.Bytes) (fuel : Nat) (m : Machine) : Machine :=
  LeanExe.repeatWhile.go (fun m => m.status == 0 && m.mode != DONE)
    (fun m => step names src m) fuel m

/-- `n` steps that end at a stopped machine are the run's steps for any fuel of at least `n`. -/
theorem runFrom_of_reach {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (hr : Reach names src n m m') (hstop : ¬ (m'.status = 0 ∧ m'.mode ≠ DONE)) {fuel : Nat}
    (hf : n ≤ fuel) : runFrom names src fuel m = m' := by
  induction hr generalizing fuel with
  | refl m =>
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold runFrom; rw [LeanExe.repeatWhile.go]
      have : (m.status == 0 && m.mode != DONE) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases h : m.status = 0
        · exact Or.inr (Classical.byContradiction fun hd => hstop ⟨h, hd⟩)
        · exact Or.inl h
      rw [this]; rfl
  | @next k m₁ m₂ hs hd _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold runFrom; rw [LeanExe.repeatWhile.go]
      have : (m₁.status == 0 && m₁.mode != DONE) = true := by simp [hs, hd]
      rw [this]; exact ih hstop (by omega)


/-! ## Runs of `runStep` -/

/-- A machine before whose step `runStep` never collects: its mode is none of the evaluator's. -/
def NoGc (m : Machine) : Prop := m.mode ≠ EVAL ∧ m.mode ≠ RETURN ∧ m.mode ≠ APPLY

/-- `ReachOff names src n m m'`: `n` steps of the run lead from `m` to `m'`, each taken from a
machine whose outcome is not decided, whose phase is not `DONE`, and whose mode is none of the
evaluator's, so that `runStep` takes the same steps without a collection. -/
inductive ReachOff (names : Array UInt64) (src : LeanExe.Bytes) : Nat → Machine → Machine → Prop
  | refl (m : Machine) : ReachOff names src 0 m m
  | next {n : Nat} {m m' : Machine} : m.status = 0 → m.mode ≠ DONE → NoGc m →
      ReachOff names src n (Demos.Scheme.Machine.step names src m) m' →
      ReachOff names src (n + 1) m m'

/-- `RuleReach names src n m m'`: the `n` steps of one rule of the evaluator from `m` to `m'`, a
step from `m` and then `n - 1` steps of `ReachOff`, so that `runStep` collects at most before the
first of them. -/
def RuleReach (names : Array UInt64) (src : LeanExe.Bytes) (n : Nat) (m m' : Machine) : Prop :=
  0 < n ∧ m.status = 0 ∧ m.mode ≠ DONE ∧
    ReachOff names src (n - 1) (Demos.Scheme.Machine.step names src m) m'

/-- `RunReach names src n m m'`: `n` steps of `runStep`, the step of the loop of `runWith`, lead from
`m` to `m'`, each taken from a machine whose outcome is not decided and whose phase is not
`DONE`. -/
inductive RunReach (names : Array UInt64) (src : LeanExe.Bytes) : Nat → Machine → Machine → Prop
  | refl (m : Machine) : RunReach names src 0 m m
  | next {n : Nat} {m m' : Machine} : m.status = 0 → m.mode ≠ DONE →
      RunReach names src n (runStep names src m) m' → RunReach names src (n + 1) m m'

/-- The machine from which `runStep` takes its step: `m` collected when its mode is one of the
evaluator's and fewer than half of the arena's slots are free, and `m` otherwise. -/
def gcStart (m : Machine) : Machine :=
  if (m.mode == EVAL || m.mode == RETURN || m.mode == APPLY) && collectDue m then collect m else m

/-- The loop of `runWith` from `m` for `fuel` steps. -/
def runStepFrom (names : Array UInt64) (src : LeanExe.Bytes) (fuel : Nat) (m : Machine) : Machine :=
  LeanExe.repeatWhile.go (fun m => m.status == 0 && m.mode != DONE)
    (fun m => runStep names src m) fuel m

namespace ReachOff

variable {names : Array UInt64} {src : LeanExe.Bytes}

theorem trans {a b : Nat} {m₁ m₂ m₃ : Machine} (h₁ : ReachOff names src a m₁ m₂)
    (h₂ : ReachOff names src b m₂ m₃) : ReachOff names src (a + b) m₁ m₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | next hs hd hn _ ih =>
    rw [Nat.add_right_comm]
    exact .next hs hd hn (ih h₂)

theorem one {m : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE) (hn : NoGc m) :
    ReachOff names src 1 m (step names src m) := .next hs hd hn (.refl _)

theorem reach {n : Nat} {m m' : Machine} (h : ReachOff names src n m m') : Reach names src n m m' := by
  induction h with
  | refl => exact .refl _
  | next hs hd _ _ ih => exact .next hs hd ih

end ReachOff

namespace RuleReach

variable {names : Array UInt64} {src : LeanExe.Bytes}

theorem one {m : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE) :
    RuleReach names src 1 m (step names src m) := ⟨Nat.one_pos, hs, hd, .refl _⟩

theorem of_off {k : Nat} {m m₁ m' : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE)
    (he : step names src m = m₁) (h : ReachOff names src k m₁ m') :
    RuleReach names src (k + 1) m m' := by
  subst he; exact ⟨Nat.succ_pos k, hs, hd, h⟩

theorem reach {n : Nat} {m m' : Machine} (h : RuleReach names src n m m') : Reach names src n m m' := by
  obtain ⟨hn, hs, hd, hr⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact .next hs hd hr.reach

end RuleReach

theorem runStep_eq (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) :
    runStep names src m = step names src (gcStart m) := by
  unfold runStep gcStart
  dsimp only
  rw [apply_ite (step names src)]

theorem gcStart_of_noGc {m : Machine} (h : NoGc m) : gcStart m = m := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold gcStart
  have : (m.mode == EVAL || m.mode == RETURN || m.mode == APPLY) = false := by
    simp [h1, h2, h3]
  rw [this]; rfl

namespace RunReach

variable {names : Array UInt64} {src : LeanExe.Bytes}

theorem trans {a b : Nat} {m₁ m₂ m₃ : Machine} (h₁ : RunReach names src a m₁ m₂)
    (h₂ : RunReach names src b m₂ m₃) : RunReach names src (a + b) m₁ m₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | next hs hd _ ih =>
    rw [Nat.add_right_comm]
    exact .next hs hd (ih h₂)

end RunReach

/-- Steps from machines in modes other than the evaluator's are steps of `runStep`. -/
theorem ReachOff.runReach {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (h : ReachOff names src n m m') : RunReach names src n m m' := by
  induction h with
  | refl => exact .refl _
  | next hs hd hn _ ih =>
    refine .next hs hd ?_
    rw [runStep_eq, gcStart_of_noGc hn]
    exact ih

/-- The loop of `runWith` is the loop of `runStep` from the initial machine. -/
theorem runWith_eq (names : Array UInt64) (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) :
    runWith names mode cap outCap fuel src =
      finish names (outSize outCap) (runStepFrom names src fuel.toNat (initMachine H_RUN cap outCap mode)) :=
  rfl

/-- `n` steps of `runStep` that end at a stopped machine are the loop's steps for any fuel of at
least `n`. -/
theorem runStepFrom_of_runReach {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat}
    {m m' : Machine} (hr : RunReach names src n m m') (hstop : ¬ (m'.status = 0 ∧ m'.mode ≠ DONE))
    {fuel : Nat} (hf : n ≤ fuel) : runStepFrom names src fuel m = m' := by
  induction hr generalizing fuel with
  | refl m =>
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold runStepFrom; rw [LeanExe.repeatWhile.go]
      have : (m.status == 0 && m.mode != DONE) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases h : m.status = 0
        · exact Or.inr (Classical.byContradiction fun hd => hstop ⟨h, hd⟩)
        · exact Or.inl h
      rw [this]; rfl
  | @next k m₁ m₂ hs hd _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold runStepFrom; rw [LeanExe.repeatWhile.go]
      have : (m₁.status == 0 && m₁.mode != DONE) = true := by simp [hs, hd]
      rw [this]; exact ih hstop (by omega)

end Demos.Scheme.Refinement
