module

public import Library.Sorting.FloatKeys.SortProof
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! The proof that `argsortF64` returns `argsorted xs`, and the theorems of the gather.  The passes
follow the radix sort's proof (`Library.Sorting.RadixSort.pass_spec`, `passes_spec`) with the byte
of the key of the indexed element, `keyDigit xs s i`, in place of the byte of the word.  A pass puts
the index at `j` at `pos xs s src j`, the number of indices whose element's key has a smaller byte
plus the number of indices before `j` with the same byte, so the pass permutes the indices and
keeps the order of indices with the same byte.  The passes start from the indices in increasing
order, so after the passes on the low `k` bytes, the indices are in increasing order of the keys
modulo `2^(8k)` and, for equal values, of the indices themselves, which after eight passes is the
order `ArgLe`.  The permutation that `IsArgsort` describes is unique, since `ArgLe` is a total
order on distinct indices, so the result is `argsorted xs`. -/

namespace Library.Sorting.FloatKeys

open LeanExe.Dialect
open Library.Sorting.RadixSort (digit digit_lt digit_eq countP_take_succ zero_loop low_succ)

theorem keyDigit_lt (xs : Array UInt64) (s i : UInt64) : (keyDigit xs s i).toNat < 256 :=
  digit_lt s _

/-! ### Steps D1 to D4 on indices -/

theorem countP_le_eq (xs : Array UInt64) (s : UInt64) (v : Nat) : ∀ L : List UInt64,
    L.countP (fun x => decide ((keyDigit xs s x).toNat ≤ v)) =
      L.countP (fun x => decide ((keyDigit xs s x).toNat < v)) +
        L.countP (fun x => decide ((keyDigit xs s x).toNat = v))
  | [] => rfl
  | x :: L => by
    simp only [List.countP_cons, decide_eq_true_eq, countP_le_eq xs s v L]
    split_ifs <;> omega

theorem count_loop (xs : Array UInt64) (s : UInt64) (src c0 : Array UInt64) (hs : c0.size = 256)
    (hz : ∀ v, v < 256 → c0[v]! = 0) (hn : src.size < 2 ^ 64) :
    (LeanExe.loop src.size.toUInt64 c0 fun j c =>
        let d := keyDigit xs s src[j.toNat]!
        c.set! d.toNat (c[d.toNat]! + 1)).size = 256 ∧
      ∀ v, v < 256 → (LeanExe.loop src.size.toUInt64 c0 fun j c =>
        let d := keyDigit xs s src[j.toNat]!
        c.set! d.toNat (c[d.toNat]! + 1))[v]!.toNat =
          src.toList.countP (fun x => decide ((keyDigit xs s x).toNat = v)) := by
  have hN : src.size.toUInt64.toNat = src.size := size_toUInt64 src hn
  obtain ⟨h1, h2⟩ := loop_induction (n := src.size.toUInt64) (init := c0)
    (f := fun j c =>
      let d := keyDigit xs s src[j.toNat]!
      c.set! d.toNat (c[d.toNat]! + 1))
    (fun k (c : Array UInt64) => c.size = 256 ∧ ∀ v, v < 256 →
      c[v]!.toNat = (src.toList.take k).countP (fun x => decide ((keyDigit xs s x).toNat = v)))
    ⟨hs, fun v hv => by rw [hz v hv]; simp⟩ (by
      intro j c hj ⟨c1, c2⟩
      rw [hN] at hj
      have hj' : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
      simp only [hj']
      have hd := keyDigit_lt xs s src[j]!
      have hle : (src.toList.take j).countP
          (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat)) ≤ j :=
        le_trans List.countP_le_length (by simp)
      refine ⟨by rw [Array.size_set!]; exact c1, fun v hv => ?_⟩
      rw [get_set c _ _ v (by rw [c1]; exact hd), countP_take_succ _ src j hj]
      by_cases e : v = (keyDigit xs s src[j]!).toNat
      · subst e
        rw [ite_eq_left rfl, UInt64.toNat_add, c2 _ hd]
        simp only [decide_true, ite_true, UInt64.reduceToNat]
        omega
      · rw [ite_eq_right e, c2 v hv]
        simp only [decide_eq_true_eq]
        rw [ite_eq_right (fun h => e h.symm), Nat.add_zero])
  rw [hN, List.take_of_length_le (by simp)] at h2
  exact ⟨h1, h2⟩

theorem prefix_loop (xs : Array UInt64) (s : UInt64) (L : List UInt64) (hL : L.length < 2 ^ 64)
    (c0 : Array UInt64) (hs : c0.size = 256)
    (h0 : ∀ v, v < 256 →
      c0[v]!.toNat = L.countP (fun x => decide ((keyDigit xs s x).toNat = v))) :
    (LeanExe.loop 255 c0 fun v c =>
        c.set! (v + 1).toNat (c[(v + 1).toNat]! + c[v.toNat]!)).size = 256 ∧
      ∀ v, v < 256 → (LeanExe.loop 255 c0 fun v c =>
        c.set! (v + 1).toNat (c[(v + 1).toNat]! + c[v.toNat]!))[v]!.toNat =
          L.countP (fun x => decide ((keyDigit xs s x).toNat ≤ v)) := by
  obtain ⟨h1, h2⟩ := loop_induction (n := 255) (init := c0)
    (f := fun v c => c.set! (v + 1).toNat (c[(v + 1).toNat]! + c[v.toNat]!))
    (fun i (c : Array UInt64) => c.size = 256 ∧ ∀ v, v < 256 →
      c[v]!.toNat = if v ≤ i then L.countP (fun x => decide ((keyDigit xs s x).toNat ≤ v))
        else L.countP (fun x => decide ((keyDigit xs s x).toNat = v)))
    ⟨hs, fun v hv => by
      rw [h0 v hv]
      split_ifs with h
      · congr 1; funext x; exact decide_eq_decide.mpr (by omega)
      · rfl⟩
    (by
      intro i c hi ⟨c1, c2⟩
      have hi2 : i < 255 := by simpa using hi
      have e1 : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)
      have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by
        rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
      rw [e1, e2]
      refine ⟨by rw [Array.size_set!]; exact c1, fun v hv => ?_⟩
      rw [get_set c _ _ v (by omega)]
      by_cases e : v = i + 1
      · subst e
        rw [ite_eq_left (show i + 1 = i + 1 from rfl), UInt64.toNat_add, c2 (i + 1) hv,
          c2 i (by omega), ite_eq_right (show ¬i + 1 ≤ i by omega),
          ite_eq_left (show i ≤ i from le_refl i), ite_eq_left (show i + 1 ≤ i + 1 from le_refl _)]
        have h3 := countP_le_eq xs s (i + 1) L
        have h4 : L.countP (fun x => decide ((keyDigit xs s x).toNat < i + 1)) =
            L.countP (fun x => decide ((keyDigit xs s x).toNat ≤ i)) := by
          congr 1
        have hlen := List.countP_le_length
          (p := fun x => decide ((keyDigit xs s x).toNat ≤ i + 1)) (l := L)
        omega
      · rw [ite_eq_right e, c2 v hv]
        by_cases h : v ≤ i
        · rw [ite_eq_left h, ite_eq_left (show v ≤ i + 1 by omega)]
        · rw [ite_eq_right h, ite_eq_right (show ¬v ≤ i + 1 by omega)])
  refine ⟨h1, fun v hv => ?_⟩
  rw [h2 v hv]
  exact ite_eq_left (by simp only [UInt64.reduceToNat]; omega)

/-- Steps D1 to D4: `count[v]` is the number of indices whose element's key has the byte `v` or
less. -/
theorem countIdx_spec (xs : Array UInt64) (s : UInt64) (src count : Array UInt64)
    (hc : count.size = 256) (hn : src.size < 2 ^ 64) :
    (countIdx xs s src count).size = 256 ∧ ∀ v, v < 256 →
      (countIdx xs s src count)[v]!.toNat =
        src.toList.countP (fun x => decide ((keyDigit xs s x).toNat ≤ v)) := by
  obtain ⟨z1, z2⟩ := zero_loop count hc
  obtain ⟨q1, q2⟩ := count_loop xs s src _ z1 z2 hn
  exact prefix_loop xs s src.toList (by simpa using hn) _ q1 q2

/-! ### Steps D5 and D6 on indices -/

/-- The position of the index at `j` after the pass on the byte at bit `s`. -/
def pos (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j : Nat) : Nat :=
  src.toList.countP (fun x => decide ((keyDigit xs s x).toNat < (keyDigit xs s src[j]!).toNat)) +
    (src.toList.take j).countP
      (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat))

theorem countP_take_lt (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j : Nat)
    (hj : j < src.size) :
    (src.toList.take j).countP
        (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat)) <
      src.toList.countP
        (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat)) := by
  have h1 := countP_take_succ
    (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat)) src j hj
  have h2 := (List.take_sublist (j + 1) src.toList).countP_le
    (p := fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j]!).toNat))
  simp only [decide_true, ite_true] at h1
  omega

theorem pos_lt_le (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j : Nat)
    (hj : j < src.size) :
    pos xs s src j <
      src.toList.countP (fun x => decide ((keyDigit xs s x).toNat ≤ (keyDigit xs s src[j]!).toNat))
    := by
  unfold pos
  rw [countP_le_eq]
  have := countP_take_lt xs s src j hj
  omega

theorem pos_lt (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j : Nat)
    (hj : j < src.size) : pos xs s src j < src.size := by
  have h := pos_lt_le xs s src j hj
  have := List.countP_le_length
    (p := fun x => decide ((keyDigit xs s x).toNat ≤ (keyDigit xs s src[j]!).toNat))
    (l := src.toList)
  simp only [Array.length_toList] at this
  omega

theorem pos_lt_of_digit_lt (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j j' : Nat)
    (hj : j < src.size) (h : (keyDigit xs s src[j]!).toNat < (keyDigit xs s src[j']!).toNat) :
    pos xs s src j < pos xs s src j' := by
  have h1 := pos_lt_le xs s src j hj
  have h2 : src.toList.countP
        (fun x => decide ((keyDigit xs s x).toNat ≤ (keyDigit xs s src[j]!).toNat)) ≤
      src.toList.countP
        (fun x => decide ((keyDigit xs s x).toNat < (keyDigit xs s src[j']!).toNat)) :=
    List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega
  unfold pos at h1 ⊢
  omega

theorem pos_lt_of_lt (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j j' : Nat)
    (hj' : j' < src.size) (hjj : j < j')
    (h : (keyDigit xs s src[j]!).toNat = (keyDigit xs s src[j']!).toNat) :
    pos xs s src j < pos xs s src j' := by
  unfold pos
  rw [h]
  have h1 := countP_take_succ
    (fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j']!).toNat)) src j (by omega)
  have h2 : (src.toList.take (j + 1)).Sublist (src.toList.take j') := by
    rw [show src.toList.take (j + 1) = (src.toList.take j').take (j + 1) by
      rw [List.take_take]; congr 1; omega]
    exact List.take_sublist _ _
  have h3 := h2.countP_le
    (p := fun x => decide ((keyDigit xs s x).toNat = (keyDigit xs s src[j']!).toNat))
  simp only [h, decide_true, ite_true] at h1
  omega

theorem pos_injective (xs : Array UInt64) (s : UInt64) (src : Array UInt64) (j j' : Nat)
    (hj : j < src.size) (hj' : j' < src.size) (h : pos xs s src j = pos xs s src j') : j = j' := by
  rcases Nat.lt_trichotomy (keyDigit xs s src[j]!).toNat (keyDigit xs s src[j']!).toNat with
    d | d | d
  · exact absurd h (Nat.ne_of_lt (pos_lt_of_digit_lt xs s src j j' hj d))
  · rcases Nat.lt_trichotomy j j' with c | c | c
    · exact absurd h (Nat.ne_of_lt (pos_lt_of_lt xs s src j j' hj' c d))
    · exact c
    · exact absurd h.symm (Nat.ne_of_lt (pos_lt_of_lt xs s src j' j hj c d.symm))
  · exact absurd h.symm (Nat.ne_of_lt (pos_lt_of_digit_lt xs s src j' j hj' d))

/-- Steps D5 and D6 put the index at `j` at `pos xs s src j`. -/
theorem distributeIdx_spec (xs : Array UInt64) (s : UInt64) (src dst count : Array UInt64)
    (hn : src.size < 2 ^ 64) (hd : dst.size = src.size) (hc : count.size = 256)
    (hcount : ∀ v, v < 256 →
      count[v]!.toNat = src.toList.countP (fun x => decide ((keyDigit xs s x).toNat ≤ v))) :
    (distributeIdx xs s src dst count).1.size = src.size ∧
      (distributeIdx xs s src dst count).2.size = 256 ∧
      ∀ j, j < src.size → (distributeIdx xs s src dst count).1[pos xs s src j]! = src[j]! := by
  have hN : src.size.toUInt64.toNat = src.size := size_toUInt64 src hn
  obtain ⟨h1, h2, _, h4⟩ := loop_induction (n := src.size.toUInt64) (init := (dst, count))
    (f := fun k st =>
      let x := src[(src.size.toUInt64 - 1 - k).toNat]!
      let d := keyDigit xs s x
      let i := st.2[d.toNat]! - 1
      (st.1.set! i.toNat x, st.2.set! d.toNat i))
    (fun k (st : Array UInt64 × Array UInt64) => st.1.size = src.size ∧ st.2.size = 256 ∧
      (∀ v, v < 256 → st.2[v]!.toNat =
        src.toList.countP (fun x => decide ((keyDigit xs s x).toNat < v)) +
          (src.toList.take (src.size - k)).countP
            (fun x => decide ((keyDigit xs s x).toNat = v))) ∧
      ∀ j, src.size - k ≤ j → j < src.size → st.1[pos xs s src j]! = src[j]!)
    ⟨hd, hc, fun v hv => by
      rw [hcount v hv, Nat.sub_zero, List.take_of_length_le (by simp), countP_le_eq],
      fun j hj hj' => by omega⟩
    (by
      intro k st hk ⟨c1, c2, c3, c4⟩
      rw [hN] at hk
      have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)
      have hj : (src.size.toUInt64 - 1 - UInt64.ofNat k).toNat = src.size - 1 - k := by
        simp only [UInt64.toNat_sub, hN, hk', UInt64.reduceToNat]
        omega
      simp only [hj]
      generalize hjdef : src.size - 1 - k = j
      have hjlt : j < src.size := by omega
      have hsk : src.size - k = j + 1 := by omega
      have hsk1 : src.size - (k + 1) = j := by omega
      have hd := keyDigit_lt xs s src[j]!
      have hval := c3 _ hd
      rw [hsk, countP_take_succ _ src j hjlt] at hval
      simp only [decide_true, ite_true] at hval
      have hpos : (st.2[(keyDigit xs s src[j]!).toNat]! - 1).toNat = pos xs s src j := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          simp only [UInt64.reduceToNat]; omega)), hval]
        simp only [UInt64.reduceToNat]
        unfold pos
        omega
      rw [hpos]
      have hplt := pos_lt xs s src j hjlt
      refine ⟨by rw [Array.size_set!]; exact c1, by rw [Array.size_set!]; exact c2,
        fun v hv => ?_, fun j' hj1 hj2 => ?_⟩
      · rw [get_set _ _ _ v (by rw [c2]; exact hd), hsk1]
        by_cases e : v = (keyDigit xs s src[j]!).toNat
        · subst e
          rw [ite_eq_left rfl, hpos]
          rfl
        · rw [ite_eq_right e, c3 v hv, hsk, countP_take_succ _ src j hjlt]
          simp only [decide_eq_true_eq]
          rw [ite_eq_right (fun h => e h.symm), Nat.add_zero]
      · rw [get_set _ _ _ _ (by rw [c1]; exact hplt)]
        rw [hsk1] at hj1
        by_cases e : j' = j
        · subst e
          rw [ite_eq_left rfl]
        · rw [ite_eq_right (fun h => e (pos_injective xs s src j' j hj2 hjlt h))]
          exact c4 j' (by omega) hj2)
  rw [hN] at h4
  exact ⟨h1, h2, fun j hj => h4 j (by omega) hj⟩

/-! ### One pass -/

/-- A pass permutes the indices, and when a relation `R` holds between the indices of the input in
order, the output is in nondecreasing order of the byte of the keys, with `R` between indices whose
keys have the same byte. -/
theorem idxPass_spec (xs : Array UInt64) (s : UInt64) (src dst count : Array UInt64)
    (hn : src.size < 2 ^ 64) (hd : dst.size = src.size) (hc : count.size = 256) :
    (distributeIdx xs s src dst (countIdx xs s src count)).1.size = src.size ∧
      (distributeIdx xs s src dst (countIdx xs s src count)).2.size = 256 ∧
      (distributeIdx xs s src dst (countIdx xs s src count)).1.toList.Perm src.toList ∧
      ∀ R : UInt64 → UInt64 → Prop, src.toList.Pairwise R →
        (distributeIdx xs s src dst (countIdx xs s src count)).1.toList.Pairwise fun a b =>
          (keyDigit xs s a).toNat < (keyDigit xs s b).toNat ∨
            ((keyDigit xs s a).toNat = (keyDigit xs s b).toNat ∧ R a b) := by
  obtain ⟨k1, k2⟩ := countIdx_spec xs s src count hc hn
  obtain ⟨d1, d2, d3⟩ := distributeIdx_spec xs s src dst _ hn hd k1 k2
  generalize distributeIdx xs s src dst (countIdx xs s src count) = r at d1 d2 d3 ⊢
  set out := r.1
  let σ : Fin src.size → Fin src.size := fun j => ⟨pos xs s src j, pos_lt xs s src j j.isLt⟩
  have hinj : Function.Injective σ := fun a b h =>
    Fin.ext (pos_injective xs s src a b a.isLt b.isLt (congrArg Fin.val h))
  have hbij := Finite.injective_iff_bijective.mp hinj
  let e : Equiv.Perm (Fin src.size) := Equiv.ofBijective σ hbij
  have hsrc : src.toList = List.ofFn (fun j : Fin src.size => src[j.val]!) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_ofFn, Array.getElem_toList]
    rw [getElem!_pos src i (by simpa using h1)]
  have hout : out.toList = List.ofFn (fun p : Fin src.size => out[p.val]!) := by
    apply List.ext_getElem (by simp [d1, out])
    intro i h1 h2
    simp only [List.getElem_ofFn, Array.getElem_toList]
    rw [getElem!_pos out i (by simpa using h1)]
  have hcomp : (fun j : Fin src.size => src[j.val]!) =
      (fun p : Fin src.size => out[p.val]!) ∘ e := by
    funext j
    exact (d3 j j.isLt).symm
  refine ⟨d1, d2, ?_, fun R hR => ?_⟩
  · rw [hout, hsrc, hcomp]
    exact (Equiv.Perm.ofFn_comp_perm e _).symm
  · have hsurj : ∀ p, p < src.size → ∃ j, j < src.size ∧ pos xs s src j = p := by
      intro p hp
      obtain ⟨j, hj⟩ := hbij.2 ⟨p, hp⟩
      exact ⟨j.val, j.isLt, congrArg Fin.val hj⟩
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    simp only [Array.length_toList] at hp hq
    rw [d1] at hp hq
    obtain ⟨j, hj, ep⟩ := hsurj p hp
    obtain ⟨j', hj', eq'⟩ := hsurj q hq
    simp only [Array.getElem_toList]
    rw [← getElem!_pos out p (by rw [d1]; exact hp), ← getElem!_pos out q (by rw [d1]; exact hq),
      ← ep, ← eq', d3 j hj, d3 j' hj']
    rcases Nat.lt_trichotomy (keyDigit xs s src[j]!).toNat (keyDigit xs s src[j']!).toNat with
      d | d | d
    · exact .inl d
    · refine .inr ⟨d, ?_⟩
      have hjj : j < j' := by
        rcases Nat.lt_trichotomy j j' with c | c | c
        · exact c
        · subst c
          omega
        · have := pos_lt_of_lt xs s src j' j hj c d.symm
          omega
      have := List.pairwise_iff_getElem.mp hR j j' (by simpa using hj) (by simpa using hj') hjj
      simpa [getElem!_pos src j hj, getElem!_pos src j' hj'] using this
    · have := pos_lt_of_digit_lt xs s src j' j hj' d
      omega

/-! ### The passes -/

/-- The key of the element at index `i` as a natural number. -/
def keyAt (xs : Array UInt64) (i : UInt64) : Nat := (key xs[i.toNat]!).toNat

/-- The order of indices by their keys modulo `2^(8k)` and then by the indices. -/
def LowLe (xs : Array UInt64) (k : Nat) (a b : UInt64) : Prop :=
  keyAt xs a % 2 ^ (8 * k) < keyAt xs b % 2 ^ (8 * k) ∨
    (keyAt xs a % 2 ^ (8 * k) = keyAt xs b % 2 ^ (8 * k) ∧ a < b)

/-- Two indices in order by byte `k` of their keys, or with equal bytes and in the order `LowLe`
for `k`, are in the order `LowLe` for `k + 1`. -/
theorem lowLe_step (xs : Array UInt64) (k : Nat) (a b : UInt64)
    (h : keyAt xs a / 2 ^ (8 * k) % 256 < keyAt xs b / 2 ^ (8 * k) % 256 ∨
      (keyAt xs a / 2 ^ (8 * k) % 256 = keyAt xs b / 2 ^ (8 * k) % 256 ∧ LowLe xs k a b)) :
    LowLe xs (k + 1) a b := by
  unfold LowLe keyAt at h ⊢
  rw [low_succ, low_succ]
  have hP : 0 < 2 ^ (8 * k) := by positivity
  have ha := Nat.mod_lt (key xs[a.toNat]!).toNat hP
  have hb := Nat.mod_lt (key xs[b.toNat]!).toNat hP
  generalize (key xs[a.toNat]!).toNat / 2 ^ (8 * k) % 256 = da at h ⊢
  generalize (key xs[b.toNat]!).toNat / 2 ^ (8 * k) % 256 = db at h ⊢
  generalize (key xs[a.toNat]!).toNat % 2 ^ (8 * k) = la at h ha ⊢
  generalize (key xs[b.toNat]!).toNat % 2 ^ (8 * k) = lb at h hb ⊢
  generalize 2 ^ (8 * k) = P at h hP ha hb ⊢
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_le_mul_left P (show da + 1 ≤ db by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    left
    omega
  · rcases h with h | ⟨h, h'⟩
    · left; omega
    · right; exact ⟨by omega, h'⟩

/-- The passes from byte `k`, on indices in the order `LowLe` for `k`, return a permutation of the
indices in the order `LowLe` for 8. -/
theorem idxPasses_spec (xs : Array UInt64) (m : Nat) : ∀ (k : Nat) (s : UInt64)
    (src dst count : Array UInt64),
    8 - k = m → k ≤ 8 → s.toNat = 8 * k → src.size < 2 ^ 64 → dst.size = src.size →
    count.size = 256 → src.toList.Pairwise (LowLe xs k) →
    (idxPasses xs s src dst count).toList.Perm src.toList ∧
      (idxPasses xs s src dst count).toList.Pairwise (LowLe xs 8) := by
  induction m with
  | zero =>
    intro k s src dst count hm hk hs hn hd hc hp
    have hk8 : k = 8 := by omega
    subst hk8
    rw [idxPasses, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hs]; simp)]
    exact ⟨List.Perm.refl _, hp⟩
  | succ m ih =>
    intro k s src dst count hm hk hs hn hd hc hp
    have hk8 : k < 8 := by omega
    rw [idxPasses, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hs]; simp; omega)]
    obtain ⟨p1, p2, p3, p4⟩ := idxPass_spec xs s src dst count hn hd hc
    have hsort := p4 _ hp
    generalize distributeIdx xs s src dst (countIdx xs s src count) = r at p1 p2 p3 hsort ⊢
    obtain ⟨out, c'⟩ := r
    simp only at p1 p2 p3 hsort ⊢
    have hs8 : (s + 8).toNat = 8 * (k + 1) := by
      simp only [UInt64.toNat_add, hs, UInt64.reduceToNat]
      omega
    have hsorted : out.toList.Pairwise (LowLe xs (k + 1)) :=
      hsort.imp fun {a b} h => lowLe_step xs k a b (by
        unfold keyDigit at h
        rwa [digit_eq s _ k hk8 hs, digit_eq s _ k hk8 hs] at h)
    obtain ⟨q1, q2⟩ := ih (k + 1) (s + 8) out src c' (by omega) (by omega) hs8
      (by rw [p1]; exact hn) p1.symm p2 hsorted
    exact ⟨q1.trans p3, q2⟩

/-! ### The argsort -/

theorem indices_toList (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    (LeanExe.build xs.size.toUInt64 fun i => i).toList = indices xs := by
  apply List.ext_getElem
  · simp [indices, build_size, size_toUInt64 xs hn]
  · intro i h1 h2
    simp only [indices, List.getElem_map, List.getElem_range, Array.getElem_toList]
    simp [LeanExe.build]

theorem lowLe_zero (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    (indices xs).Pairwise (LowLe xs 0) := by
  unfold indices LowLe
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb h => ?_
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  right
  refine ⟨by simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one], ?_⟩
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show a < 2 ^ 64 by omega),
    UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 by omega)]
  exact h

theorem keyAt_lt (xs : Array UInt64) (a : UInt64) : keyAt xs a < 2 ^ 64 := UInt64.toNat_lt _

theorem lowLe_eight_iff (xs : Array UInt64) (a b : UInt64) :
    LowLe xs 8 a b ↔ keyAt xs a < keyAt xs b ∨ (keyAt xs a = keyAt xs b ∧ a < b) := by
  unfold LowLe
  rw [Nat.mod_eq_of_lt (keyAt_lt xs a), Nat.mod_eq_of_lt (keyAt_lt xs b)]

/-- `ArgLe` is the order of the keys and then of the indices. -/
theorem argLe_iff (xs : Array UInt64) (i j : UInt64) :
    ArgLe xs i j ↔ keyAt xs i < keyAt xs j ∨ (keyAt xs i = keyAt xs j ∧ i ≤ j) := by
  unfold ArgLe keyAt
  rw [← key_lt_iff_before, ← UInt64.lt_iff_toNat_lt]
  refine or_congr Iff.rfl (and_congr ⟨fun h => by rw [h], fun h => ?_⟩ Iff.rfl)
  exact key_injective (UInt64.toNat_inj.mp h)

theorem argLe_trans (xs : Array UInt64) (a b c : UInt64) :
    decide (ArgLe xs a b) = true → decide (ArgLe xs b c) = true → decide (ArgLe xs a c) = true := by
  simp only [decide_eq_true_eq, argLe_iff, UInt64.le_iff_toNat_le]
  omega

theorem argLe_total (xs : Array UInt64) (a b : UInt64) :
    (decide (ArgLe xs a b) || decide (ArgLe xs b a)) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, argLe_iff, UInt64.le_iff_toNat_le]
  omega

theorem argLe_antisymm (xs : Array UInt64) (a b : UInt64) (h1 : ArgLe xs a b)
    (h2 : ArgLe xs b a) : a = b := by
  rw [argLe_iff, UInt64.le_iff_toNat_le] at h1 h2
  exact UInt64.toNat_inj.mp (by omega)

/-- Of the permutations of the indices, exactly one is in the order `ArgLe`: `argsorted xs`. -/
theorem eq_argsorted (xs : Array UInt64) {p : List UInt64} (hp : p.Perm (indices xs))
    (hs : p.Pairwise (ArgLe xs)) : p = (argsorted xs).toList := by
  unfold argsorted
  rw [List.toList_toArray]
  refine List.Perm.eq_of_pairwise (le := ArgLe xs)
    (fun a b _ _ h1 h2 => argLe_antisymm xs a b h1 h2) hs ?_
    (hp.trans (List.mergeSort_perm _ _).symm)
  have hms := List.pairwise_mergeSort (argLe_trans xs) (argLe_total xs) (indices xs)
  exact hms.imp fun h => by simpa using h

/-- The argsort returns `argsorted xs`. -/
theorem argsortF64_eq (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    argsortF64 xs = argsorted xs := by
  have hN := size_toUInt64 xs hn
  obtain ⟨hp, hs⟩ := idxPasses_spec xs 8 0 0 (LeanExe.build xs.size.toUInt64 fun i => i)
    (LeanExe.build xs.size.toUInt64 fun _ => 0) (LeanExe.build 256 fun _ => 0) rfl (by omega)
    (by simp) (by rw [build_size, hN]; exact hn) (by rw [build_size, build_size])
    (by rw [build_size]; simp) (by rw [indices_toList xs hn]; exact lowLe_zero xs hn)
  rw [indices_toList xs hn] at hp
  show idxPasses xs 0 (LeanExe.build xs.size.toUInt64 fun i => i)
    (LeanExe.build xs.size.toUInt64 fun _ => 0) (LeanExe.build 256 fun _ => 0) = argsorted xs
  refine Array.toList_inj.mp (eq_argsorted xs hp (hs.imp fun {a b} h => ?_))
  rw [lowLe_eight_iff] at h
  rw [argLe_iff]
  rcases h with h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr ⟨h, UInt64.le_of_lt h'⟩

theorem indices_nodup (xs : Array UInt64) (hn : xs.size < 2 ^ 64) : (indices xs).Nodup := by
  unfold indices
  refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  have := congrArg UInt64.toNat h
  rwa [UInt64.toNat_ofNat_of_lt' (show a < 2 ^ 64 by omega),
    UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 by omega)] at this

/-- `argsorted xs` is a stable argsort of `xs`: a permutation of the indices, with the elements in
nondecreasing `totalOrder` and, for elements with the same bits, the indices in increasing order. -/
theorem argsorted_isArgsort (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    IsArgsort xs (argsorted xs).toList := by
  have hperm : (argsorted xs).toList.Perm (indices xs) := by
    unfold argsorted
    rw [List.toList_toArray]
    exact List.mergeSort_perm _ _
  refine ⟨hperm, ?_⟩
  have hnd := hperm.nodup_iff.mpr (indices_nodup xs hn)
  have hle : (argsorted xs).toList.Pairwise (ArgLe xs) := by
    unfold argsorted
    rw [List.toList_toArray]
    exact (List.pairwise_mergeSort (argLe_trans xs) (argLe_total xs) (indices xs)).imp
      fun h => by simpa using h
  refine (hle.and hnd).imp fun {a b} ⟨h, hne⟩ => ?_
  rcases h with h | ⟨e, hab⟩
  · exact ⟨h.1, fun e => absurd e h.2⟩
  · exact ⟨e ▸ totalOrder_refl _, fun _ => UInt64.lt_of_le_of_ne hab hne⟩

/-- The indices of `argsorted xs` are in the order `ArgLe`. -/
theorem argsorted_pairwise (xs : Array UInt64) : (argsorted xs).toList.Pairwise (ArgLe xs) := by
  unfold argsorted
  rw [List.toList_toArray]
  exact (List.pairwise_mergeSort (argLe_trans xs) (argLe_total xs) (indices xs)).imp
    fun h => by simpa using h

/-- The stable argsort's permutation is unique: a list that `IsArgsort` describes is
`argsorted xs`. -/
theorem isArgsort_unique (xs : Array UInt64) {p : List UInt64} (h : IsArgsort xs p) :
    p = (argsorted xs).toList := by
  refine eq_argsorted xs h.1 (h.2.imp fun {a b} hab => ?_)
  obtain ⟨h1, h2⟩ := hab
  by_cases e : xs[a.toNat]! = xs[b.toNat]!
  · exact .inr ⟨e, UInt64.le_of_lt (h2 e)⟩
  · exact .inl ⟨h1, e⟩

/-! ### The gather -/

/-- The gather returns `gathered p ys`. -/
theorem gather_eq (p ys : Array UInt64) (hn : p.size < 2 ^ 64) : gather p ys = gathered p ys := by
  unfold gather gathered
  apply Array.ext
  · rw [build_size, size_toUInt64 p hn, Array.size_map]
  · intro i h1 h2
    rw [Array.getElem_map]
    simp only [LeanExe.build, Array.getElem_ofFn]
    rw [UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by rw [Array.size_map] at h2; omega),
      getElem!_pos p i (by simpa using h2)]

theorem totalOrder_trans_decide (a b c : UInt64) :
    decide (totalOrder a b) = true → decide (totalOrder b c) = true →
      decide (totalOrder a c) = true := by
  simp only [decide_eq_true_eq]
  exact totalOrder_trans

theorem totalOrder_total_decide (a b : UInt64) :
    (decide (totalOrder a b) || decide (totalOrder b a)) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact totalOrder_total a b

/-- A list in nondecreasing `totalOrder` that is a permutation of `m` is `m` sorted by
`List.mergeSort` with the comparison by `totalOrder`. -/
theorem eq_mergeSort_of_sorted_perm {l m : List UInt64} (hs : l.Pairwise totalOrder)
    (hp : l.Perm m) : l = m.mergeSort fun a b => decide (totalOrder a b) :=
  List.Perm.eq_of_pairwise (le := totalOrder)
    (fun _ _ _ _ h1 h2 => totalOrder_antisymm h1 h2) hs
    ((List.pairwise_mergeSort totalOrder_trans_decide totalOrder_total_decide m).imp
      fun h => by simpa using h)
    (hp.trans (List.mergeSort_perm _ _).symm)

/-- The elements of `xs` at its indices, in order, are the elements of `xs`. -/
theorem indices_map (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    (indices xs).map (fun i => xs[i.toNat]!) = xs.toList := by
  apply List.ext_getElem (by simp [indices])
  intro i h1 h2
  simp only [indices, List.getElem_map, List.getElem_range, Array.getElem_toList]
  rw [UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by simp at h2; omega),
    getElem!_pos xs i (by simpa using h2)]

/-- A gather by a permutation of the indices of `ys` permutes the elements of `ys`, so the arrays
of records held in parallel, gathered by the same permutation, keep each record's fields
together. -/
theorem gather_perm {p ys : Array UInt64} (hn : p.size < 2 ^ 64) (hys : ys.size < 2 ^ 64)
    (hp : p.toList.Perm (indices ys)) : (gather p ys).toList.Perm ys.toList := by
  rw [gather_eq p ys hn]
  unfold gathered
  rw [Array.toList_map, ← indices_map ys hys]
  exact hp.map _

/-- The gather of the encodings by the stable argsort is the sort of the encodings. -/
theorem gather_argsort (xs : Array UInt64) (hn : xs.size < 2 ^ 64) :
    gather (argsortF64 xs) xs = sortF64 xs := by
  have hsize : (argsorted xs).size = xs.size := by
    unfold argsorted
    rw [List.size_toArray, List.length_mergeSort]
    simp [indices]
  rw [argsortF64_eq xs hn, gather_eq _ _ (by rw [hsize]; exact hn), sortF64_eq xs hn]
  obtain ⟨hp, hs⟩ := argsorted_isArgsort xs hn
  unfold gathered sorted
  rw [← Array.toList_inj, Array.toList_map, List.toList_toArray]
  refine eq_mergeSort_of_sorted_perm ?_ ?_
  · rw [List.pairwise_map]
    exact hs.imp fun h => h.1
  · rw [← indices_map xs hn]
    exact hp.map _

/-- `sorted xs` is in nondecreasing `totalOrder` and a permutation of `xs`. -/
theorem sorted_pairwise_perm (xs : Array UInt64) :
    (sorted xs).toList.Pairwise totalOrder ∧ (sorted xs).toList.Perm xs.toList := by
  unfold sorted
  rw [List.toList_toArray]
  exact ⟨(List.pairwise_mergeSort totalOrder_trans_decide totalOrder_total_decide _).imp
    fun h => by simpa using h, List.mergeSort_perm _ _⟩

/-- `mergedTotal xs bounds` is in nondecreasing `totalOrder` and a permutation of the
concatenation of the runs. -/
theorem mergedTotal_pairwise_perm (xs bounds : Array UInt64) :
    (mergedTotal xs bounds).toList.Pairwise totalOrder ∧
      (mergedTotal xs bounds).toList.Perm (runs xs bounds) := by
  unfold mergedTotal
  rw [List.toList_toArray]
  exact ⟨(List.pairwise_mergeSort totalOrder_trans_decide totalOrder_total_decide _).imp
    fun h => by simpa using h, List.mergeSort_perm _ _⟩

/-- Records held in two parallel arrays, gathered by the stable argsort of the first, are the
records sorted by their first fields in `totalOrder`, records with equal first fields in their
input order, as Lean's stable `List.mergeSort` arranges them. -/
theorem gathered_argsorted_zip (xs ys : Array UInt64) (h : ys.size = xs.size)
    (hn : xs.size < 2 ^ 64) :
    (gathered (argsorted xs) xs).toList.zip (gathered (argsorted xs) ys).toList =
      (xs.toList.zip ys.toList).mergeSort fun a b => decide (totalOrder a.1 b.1) := by
  let le : UInt64 × UInt64 → UInt64 × UInt64 → Bool := fun a b => decide (totalOrder a.1 b.1)
  let l := xs.toList.zip ys.toList
  let q := (argsorted xs).toList
  let g : UInt64 → (UInt64 × UInt64) × Nat := fun i => ((xs[i.toNat]!, ys[i.toNat]!), i.toNat)
  have hlhs : (gathered (argsorted xs) xs).toList.zip (gathered (argsorted xs) ys).toList =
      (q.map g).map Prod.fst := by
    unfold gathered
    rw [Array.toList_map, Array.toList_map, List.zip_map', List.map_map]
    rfl
  have hl : l.length = xs.size := by simp [l, h]
  have hidx : (indices xs).map g = l.zipIdx := by
    apply List.ext_getElem (by simp [indices, hl])
    intro i h1 h2
    simp only [indices, List.length_map, List.length_range] at h1
    simp only [indices, List.getElem_map, List.getElem_range, List.getElem_zipIdx,
      Nat.zero_add, g, l, List.getElem_zip, Array.getElem_toList]
    rw [UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega), getElem!_pos xs i h1,
      getElem!_pos ys i (by omega)]
  have hperm : (q.map g).Perm l.zipIdx := by
    rw [← hidx]
    exact (argsorted_isArgsort xs hn).1.map g
  have htrans : ∀ a b c : UInt64 × UInt64, le a b = true → le b c = true → le a c = true :=
    fun a b c => totalOrder_trans_decide a.1 b.1 c.1
  have htotal : ∀ a b : UInt64 × UInt64, (le a b || le b a) = true :=
    fun a b => totalOrder_total_decide a.1 b.1
  have hsorted : (q.map g).Pairwise fun a b => List.zipIdxLE le a b = true := by
    rw [List.pairwise_map]
    refine (argsorted_pairwise xs).imp fun {i j} hij => ?_
    simp only [List.zipIdxLE, g, le]
    rcases hij with ⟨hb, hne⟩ | ⟨e, hle⟩
    · have hn' : ¬ totalOrder xs[j.toNat]! xs[i.toNat]! := fun h' => hne (totalOrder_antisymm hb h')
      simp [hb, hn']
    · rw [e]
      simp [totalOrder_refl, UInt64.le_iff_toNat_le.mp hle]
  have heq : q.map g = l.zipIdx.mergeSort (List.zipIdxLE le) := by
    refine List.Perm.eq_of_pairwise (le := fun a b => List.zipIdxLE le a b = true)
      (fun a b ha hb h1 h2 => ?_) hsorted
      ((List.pairwise_mergeSort (List.zipIdxLE_trans htrans) (List.zipIdxLE_total htotal) _).imp
        fun h => h)
      (hperm.trans (List.mergeSort_perm _ _).symm)
    have ha' := hperm.subset ha
    have hb' := (List.mergeSort_perm _ _).subset hb
    obtain ⟨ra, ia⟩ := a
    obtain ⟨rb, ib⟩ := b
    obtain ⟨hia, hra⟩ := List.mem_zipIdx' ha'
    obtain ⟨hib, hrb⟩ := List.mem_zipIdx' hb'
    simp only [List.zipIdxLE] at h1 h2
    have hab : ia = ib := by
      by_cases e1 : le ra rb = true <;> by_cases e2 : le rb ra = true <;>
        simp only [e1, e2, ite_true, ite_false, Bool.false_eq_true, decide_eq_true_eq] at h1 h2
      omega
    subst hab
    rw [hra, hrb]
  rw [hlhs, heq, List.mergeSort_zipIdx]

/-- The program's form of `gathered_argsorted_zip`: the arrays that `gather` returns for the
argsort of the keys sort the records stably by key. -/
theorem gather_argsort_zip (xs ys : Array UInt64) (h : ys.size = xs.size) (hn : xs.size < 2 ^ 64) :
    (gather (argsortF64 xs) xs).toList.zip (gather (argsortF64 xs) ys).toList =
      (xs.toList.zip ys.toList).mergeSort fun a b => decide (totalOrder a.1 b.1) := by
  have hsize : (argsorted xs).size = xs.size := by
    unfold argsorted
    rw [List.size_toArray, List.length_mergeSort]
    simp [indices]
  rw [argsortF64_eq xs hn, gather_eq _ _ (by rw [hsize]; exact hn),
    gather_eq _ _ (by rw [hsize]; exact hn)]
  exact gathered_argsorted_zip xs ys h hn

end Library.Sorting.FloatKeys
