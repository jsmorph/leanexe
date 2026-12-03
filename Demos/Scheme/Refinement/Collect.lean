module

public import Demos.Scheme.Refinement.Rep

@[expose] public section

/-! The collector of `Demos/Scheme/Machine/Collect.lean` at the level of the machine (part G4 of the
plan): after `collect`, the slots in use below `top` are exactly those that the roots reach through
traced fields, those slots keep their kind words and fields, but for the links of the table of
interned symbols, every other slot from 1 below `top` is free and on the free list in ascending
order, and the table keeps exactly the interned symbols that the roots reach, among them every
symbol with the flag `ASSIGNED`.

A slot is in use when its kind byte is not 0.  The roots of a collection are the registers of the
mode (`rootWords`) and the interned symbols with the flag `ASSIGNED`; a root that refers to slot 0,
to a slot at or above `top`, or to a free slot is no root.  `Edge h t i j` states that a traced
field of slot `i`, in the sense of `tracedFields`, refers to slot `j` in use, and `Live m ys j`
that slot `j` is reachable from a root.  `GcPre m ys` is the machine on which the collection runs:
the shape of `Inv` without the free list, no kind word with the mark, and the chain `ys` of
interned symbols from `syms`.  `collect_spec` states the result as `Collected m ys (collect m)`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine

/-- The chain of slots from the word `w` through the link `link` of each slot: the slots `is`, each
from 1 below `t`, ending with `NONE`. -/
def Linked (h : Array Slot) (t : Nat) (link : Slot → UInt64) : UInt64 → List Nat → Prop
  | w, [] => w = NONE
  | w, i :: is => w = ref i ∧ 1 ≤ i ∧ i < t ∧ Linked h t link (link h[i]!) is

/-- The word `w` refers to slot `j`, a slot in use from 1 below `t`: its kind byte is not 0. -/
def PointsTo (h : Array Slot) (t : Nat) (w : UInt64) (j : Nat) : Prop :=
  w = ref j ∧ 1 ≤ j ∧ j < t ∧ kindByte (h[j]!).kind ≠ 0

/-- The bit of field `f` in the mask of `tracedFields`: 1 for `a`, 2 for `b`, 4 for `c`, and 8
for `d`. -/
def tracedBit : Fin 4 → UInt64
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8

/-- Field `f` of a slot with the kind word `kind` is traced. -/
def Traced (kind : UInt64) (f : Fin 4) : Prop := tracedFields kind &&& tracedBit f ≠ 0

/-- Slot `i`, in use from 1 below `t`, has a traced field that refers to slot `j`, in use. -/
def Edge (h : Array Slot) (t : Nat) (i j : Nat) : Prop :=
  1 ≤ i ∧ i < t ∧ kindByte (h[i]!).kind ≠ 0 ∧
    ∃ f, Traced (h[i]!).kind f ∧ PointsTo h t ((h[i]!).field f) j

/-- The slots that slot `i` reaches through traced fields, `i` among them. -/
inductive Reaches (h : Array Slot) (t : Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Reaches h t i i
  | tail {i j k : Nat} : Reaches h t i j → Edge h t j k → Reaches h t i k

/-- The registers that a collection takes as roots in the machine's mode: `k`; `x` and `env` in
`EVAL`; `val` in `RETURN` and `APPLY`; and `args` in `APPLY`. -/
def rootWords (m : Machine) : List UInt64 :=
  m.k :: ((if m.mode = EVAL then [m.x, m.env] else []) ++
    (if m.mode = RETURN ∨ m.mode = APPLY then [m.val] else []) ++
    (if m.mode = APPLY then [m.args] else []))

/-- A root of a collection: a slot in use that a register of `rootWords` refers to, or a slot of
the chain `ys` of interned symbols that is in use and whose kind word carries the flag
`ASSIGNED`. -/
def Root (m : Machine) (ys : List Nat) (j : Nat) : Prop :=
  (∃ w ∈ rootWords m, PointsTo m.heap m.top.toNat w j) ∨
    (j ∈ ys ∧ kindByte (m.heap[j]!).kind ≠ 0 ∧ (m.heap[j]!).kind &&& ASSIGNED ≠ 0)

/-- Slot `j` is reachable from a root through traced fields. -/
def Live (m : Machine) (ys : List Nat) (j : Nat) : Prop :=
  ∃ r, Root m ys r ∧ Reaches m.heap m.top.toNat r j

/-- The machine on which a collection runs: the arena of `cap` slots, at most `2^24`; `top` from 1
to `cap`, or 1 when `cap` is 0; the array `out` of the output buffer's `outCap` words, at most
`2^24`, and the mark stack's `cap` words; no kind word below `top` with the mark; and the chain
`ys` of interned symbols from `syms` through field `c`, which has no repeats (`Linked.nodup_of_le`). -/
structure GcPre (m : Machine) (ys : List Nat) : Prop where
  size : m.heap.size = m.cap.toNat
  cap_le : m.cap.toNat ≤ 2 ^ 24
  top_pos : 1 ≤ m.top.toNat
  top_le : m.top.toNat ≤ max m.cap.toNat 1
  out_size : m.out.size = m.outCap.toNat + m.cap.toNat
  outCap_le : m.outCap.toNat ≤ 2 ^ 24
  unmarked : ∀ i < m.top.toNat, (m.heap[i]!).kind &&& MARKED = 0
  syms : Linked m.heap m.top.toNat Slot.c m.syms ys

/-- The machine `m'` after a collection of `m` whose chain of interned symbols is `ys`:

* every register but the arena, the array `out`, the chain of interned symbols, and the free list
  is as it was, and the arena and `out` keep their sizes;
* the output buffer, the words of `out` below `outCap`, is as it was;
* slot 0 and the slots from `top` are as they were;
* a slot from 1 below `top` is in use exactly when it is live;
* a live slot keeps its kind word and its fields `a`, `b`, and `d`, and its field `c` unless it is
  on the chain of interned symbols;
* every other slot from 1 below `top` is `⟨0, _, 0, 0, 0⟩`, and the free list from `free` through
  field `a` holds exactly those slots, in ascending order, with `nfree` their number;
* the chain from `syms` through field `c` holds the live slots of `ys` in their order;
* no kind word below `top` carries the mark. -/
structure Collected (m : Machine) (ys : List Nat) (m' : Machine) : Prop where
  regs : m' = { m with heap := m'.heap, out := m'.out, syms := m'.syms, free := m'.free,
                       nfree := m'.nfree }
  size : m'.heap.size = m.heap.size
  out_size : m'.out.size = m.out.size
  output : ∀ i < m.outCap.toNat, m'.out[i]! = m.out[i]!
  outside : ∀ i, (i = 0 ∨ m.top.toNat ≤ i) → m'.heap[i]! = m.heap[i]!
  inUse : ∀ i, 1 ≤ i → i < m.top.toNat → (kindByte (m'.heap[i]!).kind ≠ 0 ↔ Live m ys i)
  kept : ∀ i, Live m ys i →
    (m'.heap[i]!).kind = (m.heap[i]!).kind ∧ (m'.heap[i]!).a = (m.heap[i]!).a ∧
      (m'.heap[i]!).b = (m.heap[i]!).b ∧ (m'.heap[i]!).d = (m.heap[i]!).d ∧
      (i ∉ ys → (m'.heap[i]!).c = (m.heap[i]!).c)
  freed : ∀ i, 1 ≤ i → i < m.top.toNat → ¬ Live m ys i →
    (m'.heap[i]!).kind = 0 ∧ (m'.heap[i]!).b = 0 ∧ (m'.heap[i]!).c = 0 ∧ (m'.heap[i]!).d = 0
  freeList : ∃ fs, Linked m'.heap m.top.toNat Slot.a m'.free fs ∧ fs.Pairwise (· < ·) ∧
    (∀ i, i ∈ fs ↔ 1 ≤ i ∧ i < m.top.toNat ∧ ¬ Live m ys i) ∧ m'.nfree.toNat = fs.length
  table : ∃ ks, Linked m'.heap m.top.toNat Slot.c m'.syms ks ∧ ks.Sublist ys ∧
    ∀ i ∈ ys, (i ∈ ks ↔ Live m ys i)
  unmarked : ∀ i < m.top.toNat, (m'.heap[i]!).kind &&& MARKED = 0

/-! ## Words and kind words -/

theorem ref_ne_none {i : Nat} (h1 : 1 ≤ i) (hi : i < 2 ^ 61) : ref i ≠ NONE := by
  intro e
  have := congrArg UInt64.toNat e
  rw [ref_toNat hi, show NONE.toNat = 1 from rfl] at this
  omega

theorem ref_ne_zero {i : Nat} (hi : i < 2 ^ 61) : ref i ≠ 0 := by
  intro e
  have := congrArg UInt64.toNat e
  rw [ref_toNat hi, UInt64.toNat_zero] at this
  omega

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem refIdx_ofNat {i : Nat} (hi : i < 2 ^ 61) : ref i >>> 3 = UInt64.ofNat i :=
  UInt64.toNat_inj.mp (by rw [refIdx_ref hi, toNat_ofNat_lt (by omega)])

theorem ofNat_add_one {n : Nat} (h : n + 1 < 2 ^ 64) :
    UInt64.ofNat n + 1 = UInt64.ofNat (n + 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt h,
    show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem ofNat_succ_sub_one {n : Nat} (h : n + 1 < 2 ^ 64) :
    UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
  have h1 := toNat_ofNat_lt h
  have h2 := toNat_ofNat_lt (show n < 2 ^ 64 by omega)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; show 1 ≤ n + 1; omega)),
    h1, h2]
  show n + 1 - 1 = n
  omega

theorem sub_one_toNat {a : UInt64} (h : 1 ≤ a.toNat) : (a - 1).toNat = a.toNat - 1 :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

/-- The index `top - 1 - k` of iteration `k` of the sweep. -/
theorem sweep_idx {a : UInt64} {k : Nat} (hk : k < a.toNat - 1) :
    (a - 1 - UInt64.ofNat k).toNat = a.toNat - 1 - k := by
  have ha := UInt64.toNat_lt a
  have h1 : (a - 1).toNat = a.toNat - 1 := sub_one_toNat (by omega)
  have h2 : (UInt64.ofNat k).toNat = k := toNat_ofNat_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1, h2]; omega)), h1, h2]

/-- A word with the tag of a reference refers to the slot of its index. -/
theorem eq_ref_of_isRef {v : UInt64} (h : isRef v = true) :
    (v >>> 3).toNat < 2 ^ 61 ∧ v = ref (v >>> 3).toNat := by
  have h7 : v &&& 7 = 1 := by simpa [isRef] using h
  have hm : v.toNat % 2 ^ 3 = 1 := by
    have := congrArg UInt64.toNat h7
    rw [UInt64.toNat_and] at this
    change v.toNat &&& (2 ^ 3 - 1) = 1 at this
    rwa [Nat.and_two_pow_sub_one_eq_mod] at this
  have hv := UInt64.toNat_lt v
  have hs : (v >>> 3).toNat = v.toNat / 2 ^ 3 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hlt : (v >>> 3).toNat < 2 ^ 61 := by rw [hs]; omega
  refine ⟨hlt, UInt64.toNat_inj.mp ?_⟩
  rw [ref_toNat hlt, hs]
  omega

theorem kindByte_or_marked (x : UInt64) : kindByte (x ||| MARKED) = kindByte x := by
  apply UInt64.toNat_inj.mp
  unfold kindByte
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 9) &&& 255 = x.toNat &&& 255
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 9 = j
  · subst hj
    have : Nat.testBit 255 9 = false := by decide
    simp [this]
  · simp [hj]

theorem subOf_or_marked (x : UInt64) : subOf (x ||| MARKED) = subOf x := by
  apply UInt64.toNat_inj.mp
  unfold subOf
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
    UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 9) >>> 16 &&& 255 = x.toNat >>> 16 &&& 255
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_two_pow]
  simp [show 9 ≠ 16 + j by omega]

theorem tracedFields_or_marked (x : UInt64) : tracedFields (x ||| MARKED) = tracedFields x := by
  simp only [tracedFields, kindByte_or_marked, subOf_or_marked]

theorem or_marked_and (x : UInt64) : (x ||| MARKED) &&& MARKED = MARKED := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 9) &&& 2 ^ 9 = 2 ^ 9
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 9 = j
  · simp [hj]
  · simp [hj]

theorem or_marked_ne (x : UInt64) : (x ||| MARKED) &&& MARKED ≠ 0 := by
  rw [or_marked_and]; decide

theorem or_marked_assigned (x : UInt64) : (x ||| MARKED) &&& ASSIGNED = x &&& ASSIGNED := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 9) &&& 2 ^ 10 = x.toNat &&& 2 ^ 10
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 9 = j
  · subst hj; simp
  · simp [hj]

theorem or_marked_xor {x : UInt64} (h : x &&& MARKED = 0) : (x ||| MARKED) ^^^ MARKED = x := by
  apply UInt64.toNat_inj.mp
  have h' := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, UInt64.toNat_zero] at h'
  change x.toNat &&& 2 ^ 9 = 0 at h'
  rw [UInt64.toNat_xor, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 9) ^^^ 2 ^ 9 = x.toNat
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 9 = j
  · subst hj
    have := congrArg (Nat.testBit · 9) h'
    simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.and_true,
      Nat.zero_testBit] at this
    simp [this]
  · simp [hj]

/-! ## Arrays and lists -/

theorem set_get_ne {α : Type} [Inhabited α] (a : Array α) {i j : Nat} (v : α) (h : j ≠ i) :
    (a.set! i v)[j]! = a[j]! := by
  by_cases hi : i < a.size
  · rw [LeanExe.Dialect.get_set a i v j hi, ite_eq_right h]
  · simp only [Array.set!_eq_setIfInBounds]
    rw [Array.setIfInBounds_eq_of_size_le (by omega)]

theorem set_get_self {α : Type} [Inhabited α] (a : Array α) {i : Nat} (v : α) (hi : i < a.size) :
    (a.set! i v)[i]! = v := by
  rw [LeanExe.Dialect.get_set a i v i hi, ite_eq_left rfl]

theorem slot_ext {s t : Slot} (h1 : s.kind = t.kind) (h2 : s.a = t.a) (h3 : s.b = t.b)
    (h4 : s.c = t.c) (h5 : s.d = t.d) : s = t := by
  cases s; cases t
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem nodup_append_single {l : List Nat} {k : Nat} (hl : l.Nodup) (hk : k ∉ l) :
    (l ++ [k]).Nodup :=
  (List.perm_append_singleton k l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hk, hl⟩)

/-- A list of distinct slots from 1 below `t` has at most `t - 1` members. -/
theorem length_le_of_nodup {l : List Nat} {t : Nat} (hn : l.Nodup)
    (hb : ∀ i ∈ l, 1 ≤ i ∧ i < t) : l.length ≤ t - 1 := by
  have hs : l.toFinset ⊆ Finset.Ico 1 t := fun i hi => by
    rw [List.mem_toFinset] at hi
    rw [Finset.mem_Ico]
    exact hb i hi
  have := Finset.card_le_card hs
  rwa [List.toFinset_card_of_nodup hn, Nat.card_Ico] at this

/-! ## Loops -/

/-- `repeatWhile_steps_stop` with the property of the result as the conclusion, so that `refine`
finds the loop in the goal. -/
theorem repeatWhile_spec {α : Type} {fuel : UInt64} {init : α} {cond : α → Bool} {step : α → α}
    (Q : α → Prop) (I : Nat → α → Prop) (h0 : I 0 init)
    (hs : ∀ j s, j < fuel.toNat → I j s → cond s = true → I (j + 1) (step s))
    (hstop : ∀ s, I fuel.toNat s → cond s = false)
    (hQ : ∀ j s, I j s → cond s = false → Q s) :
    Q (LeanExe.repeatWhile fuel init cond step) := by
  obtain ⟨j, -, hI, hc⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  exact hQ j _ hI hc

/-- `loop_induction` with the property of the result as the conclusion. -/
theorem loop_spec {α : Type} {n : UInt64} {init : α} {f : UInt64 → α → α} (Q : α → Prop)
    (P : Nat → α → Prop) (h0 : P 0 init)
    (hs : ∀ k s, k < n.toNat → P k s → P (k + 1) (f (UInt64.ofNat k) s))
    (hQ : ∀ s, P n.toNat s → Q s) : Q (LeanExe.loop n init f) :=
  hQ _ (LeanExe.Dialect.loop_induction P h0 hs)

/-! ## Chains -/

/-- The chain from the word `w` through the link `link` of each slot: the slots `is`, each from 1
below `t`, ending with the word `v`. -/
def Seg (h : Array Slot) (t : Nat) (link : Slot → UInt64) : UInt64 → List Nat → UInt64 → Prop
  | w, [], v => w = v
  | w, i :: is, v => w = ref i ∧ 1 ≤ i ∧ i < t ∧ Seg h t link (link h[i]!) is v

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

theorem Seg.congr {w v : UInt64} {is : List Nat} (hs : Seg h t link w is v)
    (he : ∀ i ∈ is, link h'[i]! = link h[i]!) : Seg h' t link w is v := by
  induction is generalizing w with
  | nil => exact hs
  | cons j is ih =>
    obtain ⟨e, h1, h2, hs⟩ := hs
    refine ⟨e, h1, h2, ?_⟩
    rw [he j (by simp)]
    exact ih hs fun i hi => he i (by simp [hi])

theorem Seg.append {w u v : UInt64} {as bs : List Nat} (h1 : Seg h t link w as u)
    (h2 : Seg h t link u bs v) : Seg h t link w (as ++ bs) v := by
  induction as generalizing w with
  | nil =>
    have e : w = u := h1
    subst e
    exact h2
  | cons i as ih =>
    obtain ⟨e, hi1, hi2, hs⟩ := h1
    exact ⟨e, hi1, hi2, ih hs⟩

theorem Seg.linked {w : UInt64} {is : List Nat} (hs : Seg h t link w is NONE) :
    Linked h t link w is := by
  induction is generalizing w with
  | nil => exact hs
  | cons i is ih =>
    obtain ⟨e, hi1, hi2, hs⟩ := hs
    exact ⟨e, hi1, hi2, ih hs⟩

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
theorem Linked.nodup_of_le (ht : t ≤ 2 ^ 61) {w : UInt64} {is : List Nat}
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

/-! ## The machine before the collection -/

namespace GcPre

variable {m : Machine} {ys : List Nat}

theorem top_le' (hp : GcPre m ys) : m.top.toNat ≤ 2 ^ 24 := by
  have := hp.top_le; have := hp.cap_le; omega

theorem lt_size (hp : GcPre m ys) {j : Nat} (h1 : 1 ≤ j) (hj : j < m.top.toNat) :
    j < m.heap.size := by
  have := hp.top_le; rw [hp.size]; omega

theorem ys_bound (hp : GcPre m ys) : ∀ j ∈ ys, 1 ≤ j ∧ j < m.top.toNat := hp.syms.bound

theorem ys_nodup (hp : GcPre m ys) : ys.Nodup :=
  hp.syms.nodup_of_le (by have := hp.top_le'; omega)

theorem ys_length (hp : GcPre m ys) : ys.length ≤ m.top.toNat - 1 :=
  length_le_of_nodup hp.ys_nodup hp.ys_bound

end GcPre

theorem PointsTo.ne_zero {h : Array Slot} {t : Nat} {w : UInt64} {j : Nat} (ht : t ≤ 2 ^ 61)
    (hp : PointsTo h t w j) : w ≠ 0 := by
  rw [hp.1]; exact ref_ne_zero (by have := hp.2.2.1; omega)

/-- A live slot is in use from 1 below `top`. -/
theorem Live.use {m : Machine} {ys : List Nat} (hp : GcPre m ys) {j : Nat} (hl : Live m ys j) :
    1 ≤ j ∧ j < m.top.toNat ∧ kindByte (m.heap[j]!).kind ≠ 0 := by
  obtain ⟨r, hr, hreach⟩ := hl
  have hr' : 1 ≤ r ∧ r < m.top.toNat ∧ kindByte (m.heap[r]!).kind ≠ 0 := by
    rcases hr with ⟨w, -, hpt⟩ | ⟨hry, hru, -⟩
    · exact hpt.2
    · exact ⟨(hp.ys_bound r hry).1, (hp.ys_bound r hry).2, hru⟩
  cases hreach with
  | refl => exact hr'
  | tail _ he =>
    obtain ⟨-, -, -, f, -, hpt⟩ := he
    exact hpt.2

theorem live_edge {m : Machine} {ys : List Nat} {i k : Nat} (hl : Live m ys i)
    (he : Edge m.heap m.top.toNat i k) : Live m ys k := by
  obtain ⟨r, hr, hreach⟩ := hl
  exact ⟨r, hr, .tail hreach he⟩

/-! ## The marking -/

/-- The slot `s` with the mark on its kind word. -/
def markSlot (s : Slot) : Slot := ⟨s.kind ||| MARKED, s.a, s.b, s.c, s.d⟩

/-- The slot `s` with the mark of its kind word flipped, as the sweep clears it. -/
def unmarkSlot (s : Slot) : Slot := ⟨s.kind ^^^ MARKED, s.a, s.b, s.c, s.d⟩

theorem markSlot_field (s : Slot) (f : Fin 4) : (markSlot s).field f = s.field f := by
  match f with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- The arena `H` and the array `X` of `out` of the machine `{ m with heap := H, out := X }`
during the marking of `m`: the slots `ms`, distinct and in use from 1 below `top`, carry the mark
and are otherwise as in `m`; the output buffer is as in `m`; and the mark stack holds the slots
`st`, distinct and among `ms`, from the bottom. -/
structure Marking (m : Machine) (ms st : List Nat) (H : Array Slot) (X : Array UInt64) :
    Prop where
  heap_size : H.size = m.heap.size
  out_size : X.size = m.out.size
  heap : ∀ j, H[j]! = if j ∈ ms then markSlot m.heap[j]! else m.heap[j]!
  output : ∀ i < m.outCap.toNat, X[i]! = m.out[i]!
  depth : X[m.outCap.toNat]! = UInt64.ofNat st.length
  stack : ∀ k (hk : k < st.length), X[m.outCap.toNat + 1 + k]! = UInt64.ofNat st[k]
  ms_nodup : ms.Nodup
  st_nodup : st.Nodup
  st_sub : ∀ j ∈ st, j ∈ ms
  ms_use : ∀ j ∈ ms, 1 ≤ j ∧ j < m.top.toNat ∧ kindByte (m.heap[j]!).kind ≠ 0

namespace Marking

variable {m : Machine} {ys ms st : List Nat} {H : Array Slot} {X : Array UInt64}

theorem ms_length (hm : Marking m ms st H X) : ms.length ≤ m.top.toNat - 1 :=
  length_le_of_nodup hm.ms_nodup fun j hj => ⟨(hm.ms_use j hj).1, (hm.ms_use j hj).2.1⟩

theorem st_length (hm : Marking m ms st H X) : st.length ≤ ms.length :=
  (hm.st_nodup.subperm fun j hj => hm.st_sub j hj).length_le

theorem kind_byte (hm : Marking m ms st H X) (j : Nat) :
    kindByte (H[j]!).kind = kindByte (m.heap[j]!).kind := by
  rw [hm.heap j]
  split
  · exact kindByte_or_marked _
  · rfl

theorem c_eq (hm : Marking m ms st H X) (j : Nat) : (H[j]!).c = (m.heap[j]!).c := by
  rw [hm.heap j]; split <;> rfl

theorem marked_iff (hp : GcPre m ys) (hm : Marking m ms st H X) {j : Nat}
    (hj : j < m.top.toNat) : (H[j]!).kind &&& MARKED = 0 ↔ j ∉ ms := by
  rw [hm.heap j]
  by_cases h : j ∈ ms
  · rw [ite_eq_left h]
    exact ⟨fun e => absurd e (or_marked_ne _), fun h' => absurd h h'⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => hp.unmarked j hj⟩

end Marking

/-- A push of a word that refers to no unmarked slot in use from 1 below `top` changes nothing. -/
theorem markPush_none {M : Machine} {v : UInt64}
    (h : ∀ k, k < 2 ^ 61 → v = ref k → 1 ≤ k → k < M.top.toNat →
      kindByte (M.heap[k]!).kind ≠ 0 → (M.heap[k]!).kind &&& MARKED ≠ 0) :
    markPush M v = M := by
  unfold markPush
  dsimp only
  split_ifs with h1 h2
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hr, h0⟩, ht⟩ := h1
    obtain ⟨hlt, hv⟩ := eq_ref_of_isRef hr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h2
    have h0' := UInt64.lt_iff_toNat_lt.mp h0
    rw [UInt64.toNat_zero] at h0'
    exact h (v >>> 3).toNat hlt hv (by omega) (UInt64.lt_iff_toNat_lt.mp ht) h2.1 h2.2
  · rfl
  · rfl

/-- A push of a reference to slot `k`, unmarked and in use from 1 below `top`. -/
theorem markPush_ref {M : Machine} {k : Nat} (hk : k < 2 ^ 61) (h1 : 1 ≤ k)
    (ht : k < M.top.toNat) (hu : kindByte (M.heap[k]!).kind ≠ 0)
    (hum : (M.heap[k]!).kind &&& MARKED = 0) :
    markPush M (ref k) =
      { M with
        heap := M.heap.set! k (markSlot M.heap[k]!)
        out := (M.out.set! (M.outCap + (M.out[M.outCap.toNat]! + 1)).toNat (UInt64.ofNat k)).set!
          M.outCap.toNat (M.out[M.outCap.toNat]! + 1) } := by
  have hk' : (UInt64.ofNat k).toNat = k := toNat_ofNat_lt (by omega)
  have c1 : (isRef (ref k) && decide (0 < UInt64.ofNat k) && decide (UInt64.ofNat k < M.top)) =
      true := by
    simp only [isRef_ref hk, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, hk', UInt64.toNat_zero]
    omega
  have c2 : (kindByte (M.heap[k]!).kind != 0 && (M.heap[k]!).kind &&& MARKED == 0) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hu, hum⟩
  unfold markPush
  dsimp only
  rw [refIdx_ofNat hk, hk', ite_eq_left c1, ite_eq_left c2]
  rfl

/-- The marking after a push of slot `k`, unmarked and in use from 1 below `top`. -/
theorem push_marking {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms st : List Nat}
    {H : Array Slot} {X : Array UInt64} (hm : Marking m ms st H X) {k : Nat} (hk1 : 1 ≤ k)
    (hkt : k < m.top.toNat) (hku : kindByte (m.heap[k]!).kind ≠ 0) (hkm : k ∉ ms) :
    Marking m (ms ++ [k]) (st ++ [k]) (H.set! k (markSlot H[k]!))
      ((X.set! (m.outCap + (X[m.outCap.toNat]! + 1)).toNat (UInt64.ofNat k)).set!
        m.outCap.toNat (X[m.outCap.toNat]! + 1)) := by
  have hT := hp.top_le'
  have hO := hp.outCap_le
  have hks : k < m.heap.size := hp.lt_size hk1 hkt
  have hC : m.top.toNat ≤ m.cap.toNat := by have := hp.top_le; omega
  have hhk : H[k]! = m.heap[k]! := by rw [hm.heap k, ite_eq_right hkm]
  have hnd : (ms ++ [k]).Nodup := nodup_append_single hm.ms_nodup hkm
  have hlen : (ms ++ [k]).length ≤ m.top.toNat - 1 :=
    length_le_of_nodup hnd fun j hj => by
      rcases List.mem_append.mp hj with hj | hj
      · exact ⟨(hm.ms_use j hj).1, (hm.ms_use j hj).2.1⟩
      · rw [List.mem_singleton.mp hj]; exact ⟨hk1, hkt⟩
  have hst := hm.st_length
  simp only [List.length_append, List.length_singleton] at hlen
  have hd : X[m.outCap.toNat]! + 1 = UInt64.ofNat (st.length + 1) := by
    rw [hm.depth]; exact ofNat_add_one (by omega)
  have hdn : (m.outCap + UInt64.ofNat (st.length + 1)).toNat =
      m.outCap.toNat + 1 + st.length := by
    rw [UInt64.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hX : X.size = m.outCap.toNat + m.cap.toNat := by rw [hm.out_size, hp.out_size]
  rw [hd, hdn]
  refine ⟨by simp [hm.heap_size], by simp [hm.out_size], fun j => ?_, fun i hi => ?_, ?_,
    fun i hi => ?_, hnd, nodup_append_single hm.st_nodup (fun h => hkm (hm.st_sub k h)),
    fun j hj => ?_, fun j hj => ?_⟩
  · rw [set_get (by rw [hm.heap_size]; exact hks), hhk]
    by_cases hj : j = k
    · subst hj; simp
    · rw [ite_eq_right hj, hm.heap j]; simp [hj]
  · rw [set_get_ne _ _ (by omega), set_get_ne _ _ (by omega), hm.output i hi]
  · rw [set_get_self _ _ (by simp; omega), List.length_append, List.length_singleton]
  · rw [set_get_ne _ _ (by omega)]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hik : i < st.length
    · rw [set_get_ne _ _ (by omega), hm.stack i hik, List.getElem_append_left hik]
    · have hie : i = st.length := by omega
      subst hie
      rw [set_get_self _ _ (by omega)]
      simp
  · rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ (hm.st_sub j hj)
    · exact List.mem_append_right _ hj
  · rcases List.mem_append.mp hj with hj | hj
    · exact hm.ms_use j hj
    · rw [List.mem_singleton.mp hj]; exact ⟨hk1, hkt, hku⟩

/-- A push of the word `v` during the marking: it marks and stacks the slot that `v` refers to
when that slot is in use and unmarked, and otherwise changes nothing. -/
theorem markPush_spec {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms st : List Nat}
    {H : Array Slot} {X : Array UInt64} (hm : Marking m ms st H X) (v : UInt64) :
    ∃ ns H' X', markPush { m with heap := H, out := X } v = { m with heap := H', out := X' } ∧
      Marking m (ms ++ ns) (st ++ ns) H' X' ∧
      (∀ k, PointsTo m.heap m.top.toNat v k → k ∈ ms ++ ns) ∧
      ∀ k ∈ ns, PointsTo m.heap m.top.toNat v k := by
  have hT := hp.top_le'
  by_cases hex : ∃ k, PointsTo m.heap m.top.toNat v k ∧ k ∉ ms
  · obtain ⟨k, hpt, hkm⟩ := hex
    obtain ⟨rfl, hk1, hkt, hku⟩ := hpt
    have hk : k < 2 ^ 61 := by omega
    have hhk : H[k]! = m.heap[k]! := by rw [hm.heap k, ite_eq_right hkm]
    refine ⟨[k], _, _, markPush_ref (M := { m with heap := H, out := X }) hk hk1 hkt
      (by show kindByte (H[k]!).kind ≠ 0; rw [hhk]; exact hku)
      (by show (H[k]!).kind &&& MARKED = 0; rw [hhk]; exact hp.unmarked k hkt),
      push_marking hp hm hk1 hkt hku hkm, fun k' hk' => ?_, fun k' hk' => ?_⟩
    · obtain ⟨e, -, hk't, -⟩ := hk'
      rw [ref_inj hk (by omega)] at e
      subst e; simp
    · rw [List.mem_singleton] at hk'
      subst hk'
      exact ⟨rfl, hk1, hkt, hku⟩
  · simp only [not_exists, not_and, not_not] at hex
    refine ⟨[], H, X, markPush_none fun k _ hv hk1 hkt hku => ?_, by simpa using hm,
      fun k hk => by simpa using hex k hk, fun k hk => absurd hk List.not_mem_nil⟩
    have hkt' : k < m.top.toNat := hkt
    have hku' : kindByte (m.heap[k]!).kind ≠ 0 := by
      have : kindByte (H[k]!).kind ≠ 0 := hku
      rwa [hm.kind_byte] at this
    have hkm := hex k ⟨hv, hk1, hkt', hku'⟩
    show (H[k]!).kind &&& MARKED ≠ 0
    rw [hm.heap k, ite_eq_left hkm]
    exact or_marked_ne _

/-- The marking after a pop of slot `i`. -/
theorem pop_marking {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms st : List Nat} {i : Nat}
    {H : Array Slot} {X : Array UInt64} (hm : Marking m ms (st ++ [i]) H X) :
    Marking m ms st H (X.set! m.outCap.toNat (UInt64.ofNat st.length)) := by
  have hi : i ∈ ms := hm.st_sub i (by simp)
  obtain ⟨hi1, hiT, -⟩ := hm.ms_use i hi
  have hX : X.size = m.outCap.toNat + m.cap.toNat := by rw [hm.out_size, hp.out_size]
  have hC : m.top.toNat ≤ m.cap.toNat := by have := hp.top_le; omega
  refine ⟨hm.heap_size, by simp [hm.out_size], hm.heap, fun j hj => ?_, ?_, fun k hk => ?_,
    hm.ms_nodup, List.Nodup.sublist (List.sublist_append_left _ _) hm.st_nodup,
    fun j hj => hm.st_sub j (List.mem_append_left _ hj), hm.ms_use⟩
  · rw [set_get_ne _ _ (by omega), hm.output j hj]
  · rw [set_get_self _ _ (by omega)]
  · rw [set_get_ne _ _ (by omega), hm.stack k (by simp; omega), List.getElem_append_left hk]

/-- The words that a pop of slot `i` reads: the slot, with its mark, and the depth less 1. -/
theorem pop_reads {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms st : List Nat} {i : Nat}
    {H : Array Slot} {X : Array UInt64} (hm : Marking m ms (st ++ [i]) H X) :
    H[(X[(m.outCap + X[m.outCap.toNat]!).toNat]!).toNat]! = markSlot m.heap[i]! ∧
      X[m.outCap.toNat]! - 1 = UInt64.ofNat st.length := by
  have hT := hp.top_le'
  have hO := hp.outCap_le
  have hi : i ∈ ms := hm.st_sub i (by simp)
  have hlen := hm.ms_length
  have hst := hm.st_length
  simp only [List.length_append, List.length_singleton] at hst
  have hiT := (hm.ms_use i hi).2.1
  have hd : X[m.outCap.toNat]! = UInt64.ofNat (st.length + 1) := by
    rw [hm.depth, List.length_append, List.length_singleton]
  have hdn : (m.outCap + UInt64.ofNat (st.length + 1)).toNat =
      m.outCap.toNat + 1 + st.length := by
    rw [UInt64.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hx : X[m.outCap.toNat + 1 + st.length]! = UInt64.ofNat i := by
    rw [hm.stack st.length (by simp)]; simp
  rw [hd, hdn, hx, toNat_ofNat_lt (by omega), hm.heap i, ite_eq_left hi]
  exact ⟨rfl, ofNat_succ_sub_one (by omega)⟩

/-- The word that the marking pushes for field `f` of a popped slot `s`: the field when it is
traced, and 0 otherwise. -/
def pushWord (s : Slot) (f : Fin 4) : UInt64 :=
  if tracedFields s.kind &&& tracedBit f != 0 then s.field f else 0

theorem pushWord_of_traced {s : Slot} {f : Fin 4} (ht : Traced s.kind f) :
    pushWord (markSlot s) f = s.field f := by
  unfold pushWord
  rw [show (markSlot s).kind = s.kind ||| MARKED from rfl, tracedFields_or_marked, markSlot_field]
  exact ite_eq_left (bne_iff_ne.mpr ht)

/-- A slot that a pop of slot `i` marks is the target of an edge from `i`. -/
theorem pushWord_edge {m : Machine} {ys : List Nat} (hp : GcPre m ys) {i k : Nat}
    (hi : 1 ≤ i ∧ i < m.top.toNat ∧ kindByte (m.heap[i]!).kind ≠ 0) {f : Fin 4}
    (h : PointsTo m.heap m.top.toNat (pushWord (markSlot m.heap[i]!) f) k) :
    Edge m.heap m.top.toNat i k := by
  unfold pushWord at h
  split at h
  · rename_i hc
    rw [show (markSlot m.heap[i]!).kind = (m.heap[i]!).kind ||| MARKED from rfl,
      tracedFields_or_marked] at hc
    exact ⟨hi.1, hi.2.1, hi.2.2, f, bne_iff_ne.mp hc, by rwa [markSlot_field] at h⟩
  · exact absurd rfl (h.ne_zero (by have := hp.top_le'; omega))

/-- The worklist invariant of the marking: every marked slot is live, every root is marked, and
every marked slot off the stack has its edges' targets marked. -/
structure MarkInv (m : Machine) (ys ms st : List Nat) (H : Array Slot) (X : Array UInt64) :
    Prop where
  marking : Marking m ms st H X
  live : ∀ j ∈ ms, Live m ys j
  roots : ∀ j, Root m ys j → j ∈ ms
  closed : ∀ j ∈ ms, j ∉ st → ∀ k, Edge m.heap m.top.toNat j k → k ∈ ms

/-- An iteration of `markLoop`: the pop of slot `i` and the pushes of its traced fields, which
lower the measure by 1. -/
theorem markLoop_step {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms st : List Nat} {i : Nat}
    {H : Array Slot} {X : Array UInt64} (hinv : MarkInv m ys ms (st ++ [i]) H X) :
    ∃ ms' st' H' X', markPush (markPush (markPush (markPush
        { m with heap := H, out := X.set! m.outCap.toNat (UInt64.ofNat st.length) }
        (pushWord (markSlot m.heap[i]!) 0)) (pushWord (markSlot m.heap[i]!) 1))
        (pushWord (markSlot m.heap[i]!) 2)) (pushWord (markSlot m.heap[i]!) 3) =
        { m with heap := H', out := X' } ∧ MarkInv m ys ms' st' H' X' ∧
      m.top.toNat - 1 - ms'.length + st'.length + 1 =
        m.top.toNat - 1 - ms.length + (st ++ [i]).length := by
  have hm := hinv.marking
  have hi : i ∈ ms := hm.st_sub i (by simp)
  have hiu := hm.ms_use i hi
  have hil : Live m ys i := hinv.live i hi
  obtain ⟨n0, H0, X0, e0, hm0, c0, p0⟩ :=
    markPush_spec hp (pop_marking hp hm) (pushWord (markSlot m.heap[i]!) 0)
  rw [e0]
  obtain ⟨n1, H1, X1, e1, hm1, c1, p1⟩ := markPush_spec hp hm0 (pushWord (markSlot m.heap[i]!) 1)
  rw [e1]
  obtain ⟨n2, H2, X2, e2, hm2, c2, p2⟩ := markPush_spec hp hm1 (pushWord (markSlot m.heap[i]!) 2)
  rw [e2]
  obtain ⟨n3, H3, X3, e3, hm3, c3, p3⟩ := markPush_spec hp hm2 (pushWord (markSlot m.heap[i]!) 3)
  rw [e3]
  have hall : ∀ f : Fin 4, ∀ k,
      PointsTo m.heap m.top.toNat (pushWord (markSlot m.heap[i]!) f) k →
        k ∈ ms ++ n0 ++ n1 ++ n2 ++ n3 := by
    intro f k h
    match f, h with
    | 0, h => have := c0 k h; simp only [List.mem_append] at this ⊢; tauto
    | 1, h => have := c1 k h; simp only [List.mem_append] at this ⊢; tauto
    | 2, h => have := c2 k h; simp only [List.mem_append] at this ⊢; tauto
    | 3, h => have := c3 k h; simp only [List.mem_append] at this ⊢; tauto
  refine ⟨_, _, H3, X3, rfl, ⟨hm3, fun j hj => ?_, fun j hj => ?_, fun j hj hjs k hk => ?_⟩, ?_⟩
  · simp only [List.mem_append] at hj
    rcases hj with (((hj | hj) | hj) | hj) | hj
    · exact hinv.live j hj
    · exact live_edge hil (pushWord_edge hp hiu (p0 j hj))
    · exact live_edge hil (pushWord_edge hp hiu (p1 j hj))
    · exact live_edge hil (pushWord_edge hp hiu (p2 j hj))
    · exact live_edge hil (pushWord_edge hp hiu (p3 j hj))
  · have := hinv.roots j hj
    simp only [List.mem_append]; tauto
  · have hjms : j ∈ ms := by
      simp only [List.mem_append] at hj hjs
      tauto
    by_cases hji : j = i
    · rw [hji] at hk
      obtain ⟨-, -, -, f, htr, hpt⟩ := hk
      rw [← pushWord_of_traced htr] at hpt
      exact hall f k hpt
    · have hjst : j ∉ st ++ [i] := by
        simp only [List.mem_append, List.mem_singleton] at hjs ⊢
        tauto
      have := hinv.closed j hjms hjst k hk
      simp only [List.mem_append]; tauto
  · have hlen := hm3.ms_length
    simp only [List.length_append, List.length_singleton] at hlen ⊢
    omega

/-! ## The roots -/

theorem mem_rootWords {m : Machine} {w : UInt64} (hw : w ∈ rootWords m) :
    w = m.k ∨ w = (if m.mode == EVAL then m.x else 0) ∨
      w = (if m.mode == EVAL then m.env else 0) ∨
      w = (if (m.mode == RETURN || m.mode == APPLY) then m.val else 0) ∨
      w = (if m.mode == APPLY then m.args else 0) := by
  unfold rootWords at hw
  rcases List.mem_cons.mp hw with h | hw
  · exact Or.inl h
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_append.mp hw with hw | hw
    · by_cases h : m.mode = EVAL
      · rw [ite_eq_left h] at hw
        have hc : (m.mode == EVAL) = true := by simpa using h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inl (by rw [ite_eq_left hc]))
        · exact Or.inr (Or.inr (Or.inl (by rw [ite_eq_left hc])))
      · rw [ite_eq_right h] at hw; simp at hw
    · by_cases h : m.mode = RETURN ∨ m.mode = APPLY
      · rw [ite_eq_left h, List.mem_singleton] at hw
        have hc : (m.mode == RETURN || m.mode == APPLY) = true := by simpa using h
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw, ite_eq_left hc]))))
      · rw [ite_eq_right h] at hw; simp at hw
  · by_cases h : m.mode = APPLY
    · rw [ite_eq_left h, List.mem_singleton] at hw
      have hc : (m.mode == APPLY) = true := by simpa using h
      exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw, ite_eq_left hc]))))
    · rw [ite_eq_right h] at hw; simp at hw

/-- A word of `rootWords`, or 0, refers only to roots. -/
theorem root_of_word {m : Machine} {ys : List Nat} (hp : GcPre m ys) {w : UInt64}
    (hw : w = 0 ∨ w ∈ rootWords m) : ∀ k, PointsTo m.heap m.top.toNat w k → Root m ys k := by
  intro k hk
  rcases hw with rfl | hw
  · exact absurd rfl (hk.ne_zero (by have := hp.top_le'; omega))
  · exact Or.inl ⟨w, hw, hk⟩

theorem root_cond {m : Machine} {c : Bool} {w : UInt64} (hw : c = true → w ∈ rootWords m) :
    (if c then w else 0) = 0 ∨ (if c then w else 0) ∈ rootWords m := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr (hw rfl)

theorem root_x (m : Machine) :
    (if m.mode == EVAL then m.x else 0) = 0 ∨ (if m.mode == EVAL then m.x else 0) ∈ rootWords m :=
  root_cond fun h => by
    have h' : m.mode = EVAL := by simpa using h
    simp [rootWords, h']

theorem root_env (m : Machine) :
    (if m.mode == EVAL then m.env else 0) = 0 ∨
      (if m.mode == EVAL then m.env else 0) ∈ rootWords m :=
  root_cond fun h => by
    have h' : m.mode = EVAL := by simpa using h
    simp [rootWords, h']

theorem root_val (m : Machine) :
    (if (m.mode == RETURN || m.mode == APPLY) then m.val else 0) = 0 ∨
      (if (m.mode == RETURN || m.mode == APPLY) then m.val else 0) ∈ rootWords m :=
  root_cond fun h => by
    have h' : m.mode = RETURN ∨ m.mode = APPLY := by simpa using h
    simp only [rootWords, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (Or.inr (by rw [ite_eq_left h']; simp)))

theorem root_args (m : Machine) :
    (if m.mode == APPLY then m.args else 0) = 0 ∨
      (if m.mode == APPLY then m.args else 0) ∈ rootWords m :=
  root_cond fun h => by
    have h' : m.mode = APPLY := by simpa using h
    simp [rootWords, h']

/-- A push during `markRoots`, while every marked slot is on the stack, of a word that refers only
to roots. -/
theorem rootPush {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms : List Nat}
    {H : Array Slot} {X : Array UInt64} (hm : Marking m ms ms H X) (hr : ∀ j ∈ ms, Root m ys j)
    {u : UInt64} (hu : ∀ k, PointsTo m.heap m.top.toNat u k → Root m ys k) :
    ∃ ms' H' X', markPush { m with heap := H, out := X } u = { m with heap := H', out := X' } ∧
      Marking m ms' ms' H' X' ∧ (∀ j ∈ ms', Root m ys j) ∧ (∀ j ∈ ms, j ∈ ms') ∧
      ∀ k, PointsTo m.heap m.top.toNat u k → k ∈ ms' := by
  obtain ⟨ns, H', X', e, hm', hc, hpn⟩ := markPush_spec hp hm u
  refine ⟨ms ++ ns, H', X', e, hm', fun j hj => ?_, fun j hj => List.mem_append_left _ hj, hc⟩
  rcases List.mem_append.mp hj with hj | hj
  · exact hr j hj
  · exact hu j (hpn j hj)

/-- The initial marking: `markRoots` writes the depth 0. -/
theorem init_marking (m : Machine) :
    Marking m [] [] m.heap (m.out.set! m.outCap.toNat 0) := by
  refine ⟨rfl, by simp, fun j => by simp, fun i hi => set_get_ne _ _ (by omega), ?_,
    fun k hk => absurd hk (by simp), List.nodup_nil, List.nodup_nil, fun j hj => hj,
    fun j hj => absurd hj List.not_mem_nil⟩
  by_cases h : m.outCap.toNat < m.out.size
  · rw [set_get_self _ _ h]; rfl
  · simp only [Array.set!_eq_setIfInBounds]
    rw [Array.setIfInBounds_eq_of_size_le (by omega), getElem!_neg m.out m.outCap.toNat h]
    rfl

/-- `markRoots` marks exactly the roots, and every marked slot is on the stack. -/
theorem markRoots_spec {m : Machine} {ys : List Nat} (hp : GcPre m ys) :
    ∃ ms H X, markRoots m = { m with heap := H, out := X } ∧ Marking m ms ms H X ∧
      (∀ j ∈ ms, Root m ys j) ∧ ∀ j, Root m ys j → j ∈ ms := by
  have hT := hp.top_le'
  have hT1 := hp.top_pos
  have hys := hp.ys_length
  unfold markRoots
  refine repeatWhile_spec (fun (st : Machine × UInt64) => ∃ ms H X,
      st.1 = { m with heap := H, out := X } ∧
      Marking m ms ms H X ∧ (∀ j ∈ ms, Root m ys j) ∧ ∀ j, Root m ys j → j ∈ ms)
    (fun (j : Nat) (st : Machine × UInt64) => ∃ pre suf ms H X, ys = pre ++ suf ∧ pre.length = j ∧
      Linked m.heap m.top.toNat Slot.c st.2 suf ∧ st.1 = { m with heap := H, out := X } ∧
      Marking m ms ms H X ∧ (∀ x ∈ ms, Root m ys x) ∧
      (∀ w ∈ rootWords m, ∀ r, PointsTo m.heap m.top.toNat w r → r ∈ ms) ∧
      ∀ r ∈ pre, kindByte (m.heap[r]!).kind ≠ 0 → (m.heap[r]!).kind &&& ASSIGNED ≠ 0 → r ∈ ms)
    ?_ ?_ ?_ ?_
  · dsimp only
    obtain ⟨ms1, H1, X1, e1, hm1, hr1, -, c1⟩ := rootPush hp (init_marking m)
      (fun j hj => absurd hj List.not_mem_nil) (u := m.k)
      (root_of_word hp (Or.inr (by simp [rootWords])))
    rw [e1]
    obtain ⟨ms2, H2, X2, e2, hm2, hr2, s2, c2⟩ := rootPush hp hm1 hr1 (root_of_word hp (root_x m))
    rw [e2]
    obtain ⟨ms3, H3, X3, e3, hm3, hr3, s3, c3⟩ :=
      rootPush hp hm2 hr2 (root_of_word hp (root_env m))
    rw [e3]
    obtain ⟨ms4, H4, X4, e4, hm4, hr4, s4, c4⟩ :=
      rootPush hp hm3 hr3 (root_of_word hp (root_val m))
    rw [e4]
    obtain ⟨ms5, H5, X5, e5, hm5, hr5, s5, c5⟩ :=
      rootPush hp hm4 hr4 (root_of_word hp (root_args m))
    rw [e5]
    refine ⟨[], ys, ms5, H5, X5, rfl, rfl, hp.syms, rfl, hm5, hr5, fun w hw r hr => ?_,
      fun r hr => absurd hr List.not_mem_nil⟩
    rcases mem_rootWords hw with rfl | rfl | rfl | rfl | rfl
    · exact s5 _ (s4 _ (s3 _ (s2 _ (c1 r hr))))
    · exact s5 _ (s4 _ (s3 _ (c2 r hr)))
    · exact s5 _ (s4 _ (c3 r hr))
    · exact s5 _ (c4 r hr)
    · exact c5 r hr
  · rintro j ⟨M', y⟩ - ⟨pre, suf, ms, H, X, hys', hlen, hl, e, hm, hr, hcov, hpre⟩ hc
    dsimp only at hl e hc ⊢
    subst e
    cases suf with
    | nil => exact absurd (show y = NONE from hl) (bne_iff_ne.mp hc)
    | cons r suf =>
    obtain ⟨rfl, hr1, hrT, hl'⟩ := hl
    have hr61 : r < 2 ^ 61 := by omega
    have hrys : r ∈ ys := by rw [hys']; simp
    have hka : (H[r]!).kind &&& ASSIGNED = (m.heap[r]!).kind &&& ASSIGNED := by
      rw [hm.heap r]
      split
      · exact or_marked_assigned _
      · rfl
    rw [slotAt_ref _ hr61, hka, hm.c_eq r]
    have hu : ∀ k, PointsTo m.heap m.top.toNat
        (if (m.heap[r]!).kind &&& ASSIGNED != 0 then ref r else 0) k → Root m ys k := by
      intro k hk
      split at hk
      · rename_i ha
        have hkr : r = k := (ref_inj hr61 (by have := hk.2.2.1; omega)).mp hk.1
        subst hkr
        exact Or.inr ⟨hrys, hk.2.2.2, bne_iff_ne.mp ha⟩
      · exact absurd rfl (hk.ne_zero (by omega))
    obtain ⟨ms', H', X', e', hm', hr', hsub, hc'⟩ := rootPush hp hm hr hu
    rw [e']
    refine ⟨pre ++ [r], suf, ms', H', X', by rw [hys']; simp, by simp [hlen], hl', rfl, hm', hr',
      fun w hw r' h' => hsub _ (hcov w hw r' h'), fun r' hr' hru hra => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact hsub _ (hpre r' hr' hru hra)
    · rw [List.mem_singleton.mp hr'] at hru hra ⊢
      apply hc'
      rw [ite_eq_left (bne_iff_ne.mpr hra)]
      exact ⟨rfl, hr1, hrT, hru⟩
  · rintro ⟨M', y⟩ ⟨pre, suf, ms, H, X, hys', hlen, -⟩
    exfalso
    have := congrArg List.length hys'
    simp only [List.length_append] at this
    omega
  · rintro j ⟨M', y⟩ ⟨pre, suf, ms, H, X, hys', -, hl, e, hm, hr, hcov, hpre⟩ hc
    dsimp only at hl e hc ⊢
    have hy : y = NONE := by simpa using hc
    cases suf with
    | cons r suf =>
      obtain ⟨e', hr1, hrT, -⟩ := hl
      exact absurd (e'.symm.trans hy) (ref_ne_none hr1 (by omega))
    | nil =>
    rw [List.append_nil] at hys'
    refine ⟨ms, H, X, e, hm, hr, fun r hroot => ?_⟩
    rcases hroot with ⟨w, hw, hpt⟩ | ⟨hry, hru, hra⟩
    · exact hcov w hw r hpt
    · exact hpre r (hys' ▸ hry) hru hra

/-- `markLoop` from the marking after `markRoots`: it ends with the marked slots exactly the live
ones. -/
theorem markLoop_spec {m : Machine} {ys : List Nat} (hp : GcPre m ys) {ms : List Nat}
    {H : Array Slot} {X : Array UInt64} (hinv : MarkInv m ys ms ms H X) :
    ∃ ms' st' H' X', markLoop { m with heap := H, out := X } = { m with heap := H', out := X' } ∧
      Marking m ms' st' H' X' ∧ ∀ j, j ∈ ms' ↔ Live m ys j := by
  have hT := hp.top_le'
  have hT1 := hp.top_pos
  have hlen := hinv.marking.ms_length
  unfold markLoop
  refine repeatWhile_spec (fun r => ∃ ms' st' H' X', r = { m with heap := H', out := X' } ∧
      Marking m ms' st' H' X' ∧ ∀ j, j ∈ ms' ↔ Live m ys j)
    (fun j r => ∃ ms' st' H' X', r = { m with heap := H', out := X' } ∧
      MarkInv m ys ms' st' H' X' ∧
      m.top.toNat - 1 - ms'.length + st'.length + j ≤ m.top.toNat - 1) ?_ ?_ ?_ ?_
  · exact ⟨ms, ms, H, X, rfl, hinv, by omega⟩
  · rintro j r - ⟨ms', st', H', X', rfl, hinv', hμ⟩ hc
    dsimp only at hc ⊢
    have hne : st' ≠ [] := by
      rintro rfl
      rw [hinv'.marking.depth] at hc
      simp at hc
    obtain ⟨st0, i, rfl⟩ : ∃ st0 i, st' = st0 ++ [i] :=
      ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨hs, hd⟩ := pop_reads hp hinv'.marking
    rw [hs, hd]
    obtain ⟨ms'', st'', H'', X'', e, hinv'', hμ'⟩ := markLoop_step hp hinv'
    exact ⟨ms'', st'', H'', X'', e, hinv'', by omega⟩
  · rintro r ⟨ms', st', H', X', -, hinv', hμ⟩
    exfalso
    have := hinv'.marking.ms_length
    dsimp only at hμ
    omega
  · rintro j r ⟨ms', st', H', X', rfl, hinv', -⟩ hc
    dsimp only at hc
    have hst : st' = [] := by
      have h0 : X'[m.outCap.toNat]! = 0 := by simpa using hc
      rw [hinv'.marking.depth] at h0
      have hb : st'.length < 2 ^ 64 := by
        have := hinv'.marking.st_length; have := hinv'.marking.ms_length; omega
      have := congrArg UInt64.toNat h0
      rw [toNat_ofNat_lt hb, UInt64.toNat_zero] at this
      exact List.eq_nil_of_length_eq_zero this
    subst hst
    refine ⟨ms', [], H', X', rfl, hinv'.marking, fun j => ⟨hinv'.live j, fun hl => ?_⟩⟩
    obtain ⟨r, hr, hreach⟩ := hl
    induction hreach with
    | refl => exact hinv'.roots _ hr
    | tail _ he ih => exact hinv'.closed _ ih List.not_mem_nil _ he

/-- The marking: `markRoots` and `markLoop` mark exactly the live slots. -/
theorem mark_spec {m : Machine} {ys : List Nat} (hp : GcPre m ys) :
    ∃ ms st H X, markLoop (markRoots m) = { m with heap := H, out := X } ∧
      Marking m ms st H X ∧ ∀ j, j ∈ ms ↔ Live m ys j := by
  obtain ⟨ms, H, X, e, hm, hr, hroots⟩ := markRoots_spec hp
  rw [e]
  exact markLoop_spec hp ⟨hm, fun j hj => ⟨j, hr j hj, .refl j⟩, hroots,
    fun j hj hn => absurd hj hn⟩

/-! ## The table of interned symbols -/

/-- The machine `M'` after `unlinkSymbols M`, where `ys` is the chain of interned symbols of `M`:
only the arena and `syms` change, only in fields `c` of slots of `ys`, and the chain from `syms`
holds the marked slots of `ys` in their order. -/
structure Unlinked (M : Machine) (ys : List Nat) (M' : Machine) : Prop where
  regs : M' = { M with heap := M'.heap, syms := M'.syms }
  size : M'.heap.size = M.heap.size
  same : ∀ j : Nat, (M'.heap[j]!).kind = (M.heap[j]!).kind ∧ (M'.heap[j]!).a = (M.heap[j]!).a ∧
    (M'.heap[j]!).b = (M.heap[j]!).b ∧ (M'.heap[j]!).d = (M.heap[j]!).d
  c_same : ∀ j, j ∉ ys → (M'.heap[j]!).c = (M.heap[j]!).c
  chain : Linked M'.heap M.top.toNat Slot.c M'.syms
    (ys.filter fun j => (M.heap[j]!).kind &&& MARKED != 0)

/-- `unlinkSymbols` reads field `c` of each slot of the chain before it writes that slot, since the
chain has no repeats, and links the marked slots in their order. -/
theorem unlink_spec {M : Machine} {ys : List Nat}
    (hl : Linked M.heap M.top.toNat Slot.c M.syms ys) (h1 : 1 ≤ M.top.toNat)
    (hT : M.top.toNat ≤ 2 ^ 24) (hsz : ∀ j ∈ ys, j < M.heap.size) :
    Unlinked M ys (unlinkSymbols M) := by
  have hnd : ys.Nodup := hl.nodup_of_le (by omega)
  have hb := hl.bound
  have hlen : ys.length ≤ M.top.toNat - 1 := length_le_of_nodup hnd hb
  unfold unlinkSymbols
  refine repeatWhile_spec (fun (st : Machine × UInt64 × UInt64) => Unlinked M ys
      (if st.2.1 == NONE then { st.1 with syms := NONE } else setC st.1 st.2.1 NONE))
    (fun (j : Nat) (st : Machine × UInt64 × UInt64) => ∃ pre suf H S, ys = pre ++ suf ∧
      pre.length = j ∧ Linked M.heap M.top.toNat Slot.c st.2.2 suf ∧
      st.1 = { M with heap := H, syms := S } ∧ H.size = M.heap.size ∧
      (∀ x : Nat, (H[x]!).kind = (M.heap[x]!).kind ∧ (H[x]!).a = (M.heap[x]!).a ∧
        (H[x]!).b = (M.heap[x]!).b ∧ (H[x]!).d = (M.heap[x]!).d) ∧
      (∀ x, x ∉ pre → (H[x]!).c = (M.heap[x]!).c) ∧
      ((pre.filter (fun j => (M.heap[j]!).kind &&& MARKED != 0) = [] ∧ st.2.1 = NONE) ∨
        ∃ ks p, pre.filter (fun j => (M.heap[j]!).kind &&& MARKED != 0) = ks ++ [p] ∧
          st.2.1 = ref p ∧ Seg H M.top.toNat Slot.c S ks (ref p))) ?_ ?_ ?_ ?_
  · exact ⟨[], ys, M.heap, M.syms, rfl, rfl, hl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro j ⟨M', prev, y⟩ - ⟨pre, suf, H, S, hys, hlen', hl', e, hsize, hsame, hcs, hprev⟩ hc
    dsimp only at hl' e hprev hc ⊢
    subst e
    cases suf with
    | nil => exact absurd (show y = NONE from hl') (bne_iff_ne.mp hc)
    | cons r suf =>
    obtain ⟨rfl, hr1, hrT, hl''⟩ := hl'
    have hr61 : r < 2 ^ 61 := by omega
    have hnd' : (pre ++ r :: suf).Nodup := hys ▸ hnd
    have hrpre : r ∉ pre := fun h => (List.nodup_append.mp hnd').2.2 r h r (by simp) rfl
    have hpn : (pre.filter fun j => (M.heap[j]!).kind &&& MARKED != 0).Nodup :=
      List.Nodup.sublist (List.filter_sublist.trans (List.sublist_append_left _ _)) hnd'
    have hfilt : (pre ++ [r]).filter (fun j => (M.heap[j]!).kind &&& MARKED != 0) =
        pre.filter (fun j => (M.heap[j]!).kind &&& MARKED != 0) ++
          (if (M.heap[r]!).kind &&& MARKED != 0 then [r] else []) := by
      rw [List.filter_append, List.filter_singleton]
      cases (M.heap[r]!).kind &&& MARKED != 0 <;> rfl
    have hys' : ys = (pre ++ [r]) ++ suf := by rw [hys]; simp
    have hcs' : ∀ x, x ∉ pre ++ [r] → (H[x]!).c = (M.heap[x]!).c :=
      fun x hx => hcs x fun h => hx (List.mem_append_left _ h)
    rw [slotAt_ref _ hr61, (hsame r).1, hcs r hrpre]
    cases hk : ((M.heap[r]!).kind &&& MARKED != 0)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hk] at hfilt
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hfilt
      exact ⟨pre ++ [r], suf, H, S, hys', by simp [hlen'], hl'', rfl, hsize, hsame, hcs',
        by rw [hfilt]; exact hprev⟩
    · rw [hk] at hfilt
      simp only [↓reduceIte] at hfilt
      rcases hprev with ⟨hf, rfl⟩ | ⟨ks, p, hf, rfl, hseg⟩
      · simp only [Bool.true_and, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨pre ++ [r], suf, H, ref r, hys', by simp [hlen'], hl'', rfl, hsize, hsame, hcs',
          Or.inr ⟨[], r, by rw [hfilt, hf], rfl, rfl⟩⟩
      · have hp_pre : p ∈ pre := (List.mem_filter.mp (hf ▸ (by simp : p ∈ ks ++ [p]))).1
        have hpys : p ∈ ys := by rw [hys]; exact List.mem_append_left _ hp_pre
        obtain ⟨hp1, hpT⟩ := hb p hpys
        have hp61 : p < 2 ^ 61 := by omega
        have hpS : p < H.size := by rw [hsize]; exact hsz p hpys
        have hne : ref p ≠ NONE := ref_ne_none hp1 hp61
        have hpk : p ∉ ks := by
          rw [hf] at hpn
          exact fun h => (List.nodup_append.mp hpn).2.2 p h p (by simp) rfl
        have hpr : p ≠ r := fun h => hrpre (h ▸ hp_pre)
        simp only [Bool.true_and, beq_eq_false_iff_ne.mpr hne, bne_iff_ne.mpr hne,
          Bool.false_eq_true, ↓reduceIte]
        rw [setC_eq _ hp61]
        obtain ⟨H', hH'⟩ : ∃ H', H' = H.set! p ⟨(H[p]!).kind, (H[p]!).a, (H[p]!).b, ref r,
            (H[p]!).d⟩ := ⟨_, rfl⟩
        have hget : ∀ x, H'[x]! = if x = p then
            ⟨(H[p]!).kind, (H[p]!).a, (H[p]!).b, ref r, (H[p]!).d⟩ else H[x]! := by
          intro x; rw [hH', set_get hpS]
        refine ⟨pre ++ [r], suf, H', S, hys', by simp [hlen'], hl'', by rw [hH'], ?_,
          fun x => ?_, fun x hx => ?_, Or.inr ⟨ks ++ [p], r, by rw [hfilt, hf], rfl, ?_⟩⟩
        · rw [hH']; simp [hsize]
        · rw [hget x]
          split
          · rename_i hx; rw [hx]; exact hsame p
          · exact hsame x
        · rw [hget x,
            ite_eq_right (show ¬ x = p from fun h => hx (h ▸ List.mem_append_left _ hp_pre))]
          exact hcs' x hx
        · refine Seg.append (hseg.congr fun x hx => ?_) ⟨rfl, hp1, hpT, ?_⟩
          · rw [hget x, ite_eq_right (show ¬ x = p from fun h => hpk (h ▸ hx))]
          · show (H'[p]!).c = ref r
            rw [hget p, ite_eq_left rfl]
  · rintro ⟨M', prev, y⟩ ⟨pre, suf, H, S, hys, hlen', -⟩
    exfalso
    have := congrArg List.length hys
    simp only [List.length_append] at this
    omega
  · rintro j ⟨M', prev, y⟩ ⟨pre, suf, H, S, hys, -, hl', e, hsize, hsame, hcs, hprev⟩ hc
    dsimp only at hl' e hprev hc ⊢
    subst e
    have hy : y = NONE := by simpa using hc
    cases suf with
    | cons r suf =>
      obtain ⟨e', hr1, hrT, -⟩ := hl'
      exact absurd (e'.symm.trans hy) (ref_ne_none hr1 (by omega))
    | nil =>
    rw [List.append_nil] at hys
    subst hys
    rcases hprev with ⟨hf, rfl⟩ | ⟨ks, p, hf, rfl, hseg⟩
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨rfl, hsize, hsame, fun x hx => hcs x hx, by rw [hf]; rfl⟩
    · have hp_pre : p ∈ ys := (List.mem_filter.mp (hf ▸ (by simp : p ∈ ks ++ [p]))).1
      obtain ⟨hp1, hpT⟩ := hb p hp_pre
      have hp61 : p < 2 ^ 61 := by omega
      have hpS : p < H.size := by rw [hsize]; exact hsz p hp_pre
      have hne : ref p ≠ NONE := ref_ne_none hp1 hp61
      have hpn : (ks ++ [p]).Nodup := hf ▸ List.Nodup.sublist List.filter_sublist hnd
      have hpk : p ∉ ks := fun h => (List.nodup_append.mp hpn).2.2 p h p (by simp) rfl
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      rw [setC_eq _ hp61]
      obtain ⟨H', hH'⟩ : ∃ H', H' = H.set! p ⟨(H[p]!).kind, (H[p]!).a, (H[p]!).b, NONE,
          (H[p]!).d⟩ := ⟨_, rfl⟩
      have hget : ∀ x, H'[x]! = if x = p then
          ⟨(H[p]!).kind, (H[p]!).a, (H[p]!).b, NONE, (H[p]!).d⟩ else H[x]! := by
        intro x; rw [hH', set_get hpS]
      rw [← hH']
      refine ⟨rfl, by rw [hH']; simp [hsize], fun x => ?_, fun x hx => ?_, ?_⟩
      · show (H'[x]!).kind = _ ∧ _
        rw [hget x]
        split
        · rename_i hx; rw [hx]; exact hsame p
        · exact hsame x
      · show (H'[x]!).c = _
        rw [hget x, ite_eq_right (show ¬ x = p from fun h => hx (h ▸ hp_pre))]
        exact hcs x hx
      · show Linked H' M.top.toNat Slot.c S _
        rw [hf]
        refine Seg.linked (Seg.append (hseg.congr fun x hx => ?_) ⟨rfl, hp1, hpT, ?_⟩)
        · rw [hget x, ite_eq_right (show ¬ x = p from fun h => hpk (h ▸ hx))]
        · show (H'[p]!).c = NONE
          rw [hget p, ite_eq_left rfl]

/-! ## The sweep -/

/-- The machine `M'` after `sweep M`: only the arena, `free`, and `nfree` change; a marked slot
from 1 below `top` loses its mark, every other one there becomes `⟨0, _, 0, 0, 0⟩`, and the free
list holds those in ascending order. -/
structure Swept (M M' : Machine) : Prop where
  regs : M' = { M with heap := M'.heap, free := M'.free, nfree := M'.nfree }
  size : M'.heap.size = M.heap.size
  outside : ∀ j, (j = 0 ∨ M.top.toNat ≤ j) → M'.heap[j]! = M.heap[j]!
  marked : ∀ j, 1 ≤ j → j < M.top.toNat → (M.heap[j]!).kind &&& MARKED ≠ 0 →
    M'.heap[j]! = unmarkSlot M.heap[j]!
  free : ∀ j, 1 ≤ j → j < M.top.toNat → (M.heap[j]!).kind &&& MARKED = 0 →
    (M'.heap[j]!).kind = 0 ∧ (M'.heap[j]!).b = 0 ∧ (M'.heap[j]!).c = 0 ∧ (M'.heap[j]!).d = 0
  freeList : ∃ fs, Linked M'.heap M.top.toNat Slot.a M'.free fs ∧ fs.Pairwise (· < ·) ∧
    (∀ j, j ∈ fs ↔ 1 ≤ j ∧ j < M.top.toNat ∧ (M.heap[j]!).kind &&& MARKED = 0) ∧
    M'.nfree.toNat = fs.length

/-- The sweep: after `k` iterations the slots from `top - k` below `top` are swept, and the free
list holds the unmarked ones among them. -/
theorem sweep_spec {M : Machine} (h1 : 1 ≤ M.top.toNat) (ht : M.top.toNat ≤ 2 ^ 24)
    (hsz : ∀ j, 1 ≤ j → j < M.top.toNat → j < M.heap.size) : Swept M (sweep M) := by
  have hT1 : (M.top - 1).toNat = M.top.toNat - 1 := sub_one_toNat h1
  unfold sweep
  refine loop_spec (fun (st : Machine × UInt64 × UInt64) =>
      Swept M { st.1 with free := st.2.1, nfree := st.2.2 })
    (fun (k : Nat) (st : Machine × UInt64 × UInt64) => ∃ H, st.1 = { M with heap := H } ∧
      H.size = M.heap.size ∧
      (∀ j, (j < M.top.toNat - k ∨ M.top.toNat ≤ j) → H[j]! = M.heap[j]!) ∧
      (∀ j, M.top.toNat - k ≤ j → j < M.top.toNat → (M.heap[j]!).kind &&& MARKED ≠ 0 →
        H[j]! = unmarkSlot M.heap[j]!) ∧
      (∀ j, M.top.toNat - k ≤ j → j < M.top.toNat → (M.heap[j]!).kind &&& MARKED = 0 →
        (H[j]!).kind = 0 ∧ (H[j]!).b = 0 ∧ (H[j]!).c = 0 ∧ (H[j]!).d = 0) ∧
      ∃ fs, Linked H M.top.toNat Slot.a st.2.1 fs ∧ fs.Pairwise (· < ·) ∧
        (∀ j, j ∈ fs ↔ M.top.toNat - k ≤ j ∧ j < M.top.toNat ∧
          (M.heap[j]!).kind &&& MARKED = 0) ∧ st.2.2.toNat = fs.length) ?_ ?_ ?_
  · exact ⟨M.heap, rfl, rfl, fun _ _ => rfl, fun j hj hj' => absurd hj' (by omega),
      fun j hj hj' => absurd hj' (by omega), [], rfl, List.Pairwise.nil,
      fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.2.1 (by omega)⟩, rfl⟩
  · rintro k ⟨M', F, N⟩ hk ⟨H, e, hsize, hout, hmk, hfr, fs, hfs, hpw, hmem, hn⟩
    dsimp only at e hfs hn ⊢
    subst e
    rw [hT1] at hk
    have hidx := sweep_idx hk
    rw [hidx, mkRef_eq_ref (by rw [hidx]; omega), hidx, hout _ (Or.inl (by omega))]
    obtain ⟨i, hi⟩ : ∃ i, i = M.top.toNat - 1 - k := ⟨_, rfl⟩
    rw [← hi]
    have hi1 : 1 ≤ i := by omega
    have hiT : i < M.top.toNat := by omega
    have hiS : i < H.size := by rw [hsize]; exact hsz i hi1 hiT
    have hfs_lt : ∀ j ∈ fs, i < j := fun j hj => by have := (hmem j).mp hj; omega
    have hflen : fs.length ≤ M.top.toNat - 1 :=
      length_le_of_nodup (hpw.imp Nat.ne_of_lt) fun j hj => by have := (hmem j).mp hj; omega
    by_cases hm0 : (M.heap[i]!).kind &&& MARKED = 0
    · have hb : ((M.heap[i]!).kind &&& MARKED != 0) = false := by simp [hm0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨H.set! i ⟨0, F, 0, 0, 0⟩, rfl, by simp [hsize], fun j hj => ?_,
        fun j hj1 hj2 hj3 => ?_, fun j hj1 hj2 hj3 => ?_, i :: fs, ⟨rfl, hi1, hiT, ?_⟩,
        List.pairwise_cons.mpr ⟨hfs_lt, hpw⟩, fun j => ?_, ?_⟩
      · rw [set_get_ne _ _ (by omega)]; exact hout j (by omega)
      · by_cases hji : j = i
        · subst hji; exact absurd hm0 hj3
        · rw [set_get_ne _ _ hji]; exact hmk j (by omega) hj2 hj3
      · by_cases hji : j = i
        · subst hji; rw [set_get_self _ _ hiS]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [set_get_ne _ _ hji]; exact hfr j (by omega) hj2 hj3
      · rw [set_get_self _ _ hiS]
        exact hfs.congr fun j hj => by rw [set_get_ne _ _ (Nat.ne_of_gt (hfs_lt j hj))]
      · rw [List.mem_cons, hmem j]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨by omega, hiT, hm0⟩
          · exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨by omega, h2, h3⟩
      · rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), hn]
        rfl
    · have hb : ((M.heap[i]!).kind &&& MARKED != 0) = true := bne_iff_ne.mpr hm0
      simp only [hb, ↓reduceIte]
      refine ⟨H.set! i (unmarkSlot M.heap[i]!), rfl, by simp [hsize], fun j hj => ?_,
        fun j hj1 hj2 hj3 => ?_, fun j hj1 hj2 hj3 => ?_, fs,
        hfs.congr fun j hj => by rw [set_get_ne _ _ (Nat.ne_of_gt (hfs_lt j hj))], hpw,
        fun j => ?_, hn⟩
      · rw [set_get_ne _ _ (by omega)]; exact hout j (by omega)
      · by_cases hji : j = i
        · subst hji; rw [set_get_self _ _ hiS]
        · rw [set_get_ne _ _ hji]; exact hmk j (by omega) hj2 hj3
      · by_cases hji : j = i
        · subst hji; exact absurd hj3 hm0
        · rw [set_get_ne _ _ hji]; exact hfr j (by omega) hj2 hj3
      · rw [hmem j]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hji : j = i
          · subst hji; exact absurd h3 hm0
          · exact ⟨by omega, h2, h3⟩
  · rintro ⟨M', F, N⟩ ⟨H, e, hsize, hout, hmk, hfr, fs, hfs, hpw, hmem, hn⟩
    dsimp only at e hfs hn ⊢
    subst e
    rw [hT1, show M.top.toNat - (M.top.toNat - 1) = 1 by omega] at hout hmk hfr hmem
    exact ⟨rfl, hsize, fun j hj => hout j (by omega), hmk, hfr, fs, hfs, hpw, hmem, hn⟩

/-- A collection keeps exactly the live slots and frees the others. -/
theorem collect_spec {m : Machine} {ys : List Nat} (hp : GcPre m ys) :
    Collected m ys (collect m) := by
  have hT := hp.top_le'
  have hT1 := hp.top_pos
  obtain ⟨ms, st, H2, X2, e2, hm, hlive⟩ := mark_spec hp
  have hU := unlink_spec (M := { m with heap := H2, out := X2 }) (ys := ys)
    (hp.syms.congr fun j _ => hm.c_eq j) hT1 hT (fun j hj => by
      show j < H2.size
      rw [hm.heap_size]
      exact hp.lt_size (hp.ys_bound j hj).1 (hp.ys_bound j hj).2)
  obtain ⟨M3, hM3⟩ : ∃ M3, M3 = unlinkSymbols { m with heap := H2, out := X2 } := ⟨_, rfl⟩
  rw [← hM3] at hU
  have t3 : M3.top = m.top := by rw [hU.regs]
  have s3 : M3.heap.size = m.heap.size := by rw [hU.size]; exact hm.heap_size
  have hS := sweep_spec (M := M3) (by rw [t3]; exact hT1) (by rw [t3]; exact hT)
    (fun j h1 hj => by rw [s3]; rw [t3] at hj; exact hp.lt_size h1 hj)
  obtain ⟨M4, hM4⟩ : ∃ M4, M4 = sweep M3 := ⟨_, rfl⟩
  rw [← hM4] at hS
  have hc : collect m = M4 := by unfold collect; rw [e2, ← hM3, ← hM4]
  rw [hc]
  have hSo : ∀ j, (j = 0 ∨ m.top.toNat ≤ j) → M4.heap[j]! = M3.heap[j]! := fun j hj =>
    hS.outside j (by rw [t3]; exact hj)
  have hSm : ∀ j, 1 ≤ j → j < m.top.toNat → (M3.heap[j]!).kind &&& MARKED ≠ 0 →
      M4.heap[j]! = unmarkSlot M3.heap[j]! := fun j h1 hj => hS.marked j h1 (by rw [t3]; exact hj)
  have hSf : ∀ j, 1 ≤ j → j < m.top.toNat → (M3.heap[j]!).kind &&& MARKED = 0 →
      (M4.heap[j]!).kind = 0 ∧ (M4.heap[j]!).b = 0 ∧ (M4.heap[j]!).c = 0 ∧ (M4.heap[j]!).d = 0 :=
    fun j h1 hj => hS.free j h1 (by rw [t3]; exact hj)
  have o4 : M4.out = X2 := by rw [hS.regs, hU.regs]
  have y4 : M4.syms = M3.syms := by rw [hS.regs]
  have hsame : ∀ j : Nat, (M3.heap[j]!).kind = (H2[j]!).kind ∧ (M3.heap[j]!).a = (H2[j]!).a ∧
      (M3.heap[j]!).b = (H2[j]!).b ∧ (M3.heap[j]!).d = (H2[j]!).d := hU.same
  have hcs : ∀ j, j ∉ ys → (M3.heap[j]!).c = (H2[j]!).c := hU.c_same
  have hlv : ∀ j, Live m ys j → H2[j]! = markSlot m.heap[j]! := fun j h => by
    rw [hm.heap j, ite_eq_left ((hlive j).mpr h)]
  have hnl : ∀ j, ¬ Live m ys j → H2[j]! = m.heap[j]! := fun j h => by
    rw [hm.heap j, ite_eq_right (fun h' => h ((hlive j).mp h'))]
  have hmk3 : ∀ j, j < m.top.toNat → ((M3.heap[j]!).kind &&& MARKED = 0 ↔ ¬ Live m ys j) := by
    intro j hj
    rw [(hsame j).1]
    by_cases h : Live m ys j
    · rw [hlv j h]
      exact ⟨fun e => absurd e (or_marked_ne _), fun h' => absurd h h'⟩
    · rw [hnl j h]
      exact ⟨fun _ => h, fun _ => hp.unmarked j hj⟩
  have hkeep : ∀ j, Live m ys j → M4.heap[j]! = ⟨(m.heap[j]!).kind, (m.heap[j]!).a,
      (m.heap[j]!).b, (M3.heap[j]!).c, (m.heap[j]!).d⟩ := by
    intro j hl
    obtain ⟨h1, hj, -⟩ := hl.use hp
    rw [hSm j h1 hj (fun e => (hmk3 j hj).mp e hl)]
    obtain ⟨hk, ha, hb, hd⟩ := hsame j
    rw [hlv j hl] at hk ha hb hd
    show Slot.mk ((M3.heap[j]!).kind ^^^ MARKED) (M3.heap[j]!).a (M3.heap[j]!).b
      (M3.heap[j]!).c (M3.heap[j]!).d = _
    rw [hk, ha, hb, hd]
    show Slot.mk (((m.heap[j]!).kind ||| MARKED) ^^^ MARKED) _ _ _ _ = _
    rw [or_marked_xor (hp.unmarked j hj)]
    rfl
  have hout : ∀ j, (j = 0 ∨ m.top.toNat ≤ j) → M4.heap[j]! = m.heap[j]! := by
    intro j hj
    have hnl' : ¬ Live m ys j := fun hl => by have := hl.use hp; omega
    have hny : j ∉ ys := fun hy => by have := hp.ys_bound j hy; omega
    rw [hSo j hj, ← hnl j hnl']
    obtain ⟨hk, ha, hb, hd⟩ := hsame j
    exact slot_ext hk ha hb (hcs j hny) hd
  refine ⟨?_, ?_, ?_, fun i hi => ?_, hout, fun i h1 hi => ?_, fun i hl => ?_,
    fun i h1 hi hl => ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [hS.regs, hU.regs]
  · rw [hS.size, s3]
  · rw [o4, hm.out_size]
  · rw [o4, hm.output i hi]
  · by_cases hl : Live m ys i
    · rw [hkeep i hl]
      exact ⟨fun _ => hl, fun _ => (hl.use hp).2.2⟩
    · rw [(hSf i h1 hi ((hmk3 i hi).mpr hl)).1]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hl⟩
  · rw [hkeep i hl]
    exact ⟨rfl, rfl, rfl, rfl, fun hy => by
      show (M3.heap[i]!).c = _
      rw [hcs i hy, hlv i hl]
      rfl⟩
  · exact hSf i h1 hi ((hmk3 i hi).mpr hl)
  · obtain ⟨fs, hfs, hpw, hmem, hn⟩ := hS.freeList
    rw [t3] at hfs hmem
    refine ⟨fs, hfs, hpw, fun j => ?_, hn⟩
    rw [hmem j]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hmk3 j h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hmk3 j h2).mpr h3⟩
  · have hch : Linked M3.heap m.top.toNat Slot.c M3.syms
        (ys.filter fun j => (H2[j]!).kind &&& MARKED != 0) := hU.chain
    have hmem : ∀ i ∈ ys, (i ∈ ys.filter fun j => (H2[j]!).kind &&& MARKED != 0) ↔
        Live m ys i := by
      intro i hi
      rw [List.mem_filter, bne_iff_ne, ← hlive i]
      have := hm.marked_iff hp (hp.ys_bound i hi).2
      constructor
      · rintro ⟨-, h⟩; by_contra hn; exact h (this.mpr hn)
      · intro h; exact ⟨hi, fun e => this.mp e h⟩
    refine ⟨_, ?_, List.filter_sublist, hmem⟩
    rw [y4]
    refine hch.congr fun i hi => ?_
    have hl := (hmem i (List.mem_filter.mp hi).1).mp hi
    rw [hkeep i hl]
  · by_cases h0 : i = 0
    · rw [hout i (Or.inl h0)]; exact hp.unmarked i hi
    · by_cases hl : Live m ys i
      · rw [hkeep i hl]; exact hp.unmarked i hi
      · rw [(hSf i (by omega) hi ((hmk3 i hi).mpr hl)).1]; rfl

/-- The table of interned symbols after a collection keeps every symbol of the chain that is in use
and carries the flag `ASSIGNED`. -/
theorem collect_keeps_assigned {m : Machine} {ys : List Nat} (hp : GcPre m ys) {i : Nat}
    (hi : i ∈ ys) (hu : kindByte (m.heap[i]!).kind ≠ 0) (ha : (m.heap[i]!).kind &&& ASSIGNED ≠ 0) :
    ∃ ks, Linked (collect m).heap m.top.toNat Slot.c (collect m).syms ks ∧ i ∈ ks := by
  obtain ⟨ks, hl, -, hmem⟩ := (collect_spec hp).table
  exact ⟨ks, hl, (hmem i hi).mpr ⟨i, Or.inr ⟨hi, hu, ha⟩, .refl i⟩⟩

end Demos.Scheme.Refinement
