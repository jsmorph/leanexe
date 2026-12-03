module

public import Library.Sorting.FloatKeys.ArgsortProof
public import Library.Sorting.FloatKeys.Tree
public import Library.Sorting.Sorted

@[expose] public section

/-! The proof that `mergeRuns` returns the sorted permutation of the concatenation of its runs.
`beats` at the positions `pos` compares runs by `rank`: the next word of a run with a word left, or
`2^64` for a run with none, and then the run's number, so it is a strict total order on the runs
(`beats_strictTotal`).  `TreeOK` states that a tree array holds, at each internal node, the loser
of the match of the winners below its children, and at entry 0 the winner of the whole tree, in
the sense of `Library.Sorting.FloatKeys.Tree.win`.  `initTree_spec` states that `initTree` builds such a tree,
and `replay_spec` that the replay from the winner's leaf restores it after the winner's position
advances, since only the comparisons that involve the winner change and the stored loser at each
node of the path is the winner below the sibling of the path.  The merge loop keeps the words output
so far in nondecreasing order, at most every word left in the runs, and together with the words
left a permutation of the input (`MergeInv`), so after `n` steps the output is the sorted
permutation of the input, which equals `merged xs bounds` by `eq_mergeSort_of_sorted_perm` of the
library's sorted lists. -/

namespace Library.Sorting.FloatKeys

open LeanExe.Dialect Library.Sorting.FloatKeys.Tree

/-! ### The comparison of runs -/

/-- `beats` on runs given as natural numbers. -/
def beatsN (xs bounds pos : Array UInt64) (a b : Nat) : Bool :=
  beats xs bounds pos (UInt64.ofNat a) (UInt64.ofNat b)

/-- Run `r` has a word left at the positions `pos`. -/
def Has (bounds pos : Array UInt64) (r : Nat) : Prop := pos[r]! < bounds[r + 1]!

instance (bounds pos : Array UInt64) (r : Nat) : Decidable (Has bounds pos r) := by
  unfold Has; infer_instance

/-- The rank of run `r` at the positions `pos`: its next word, or `2^64` when it has none, and then
its number. -/
def rank (xs bounds pos : Array UInt64) (r : Nat) : Nat :=
  (if Has bounds pos r then (xs[pos[r]!.toNat]!).toNat else 2 ^ 64) * 2 ^ 64 + r

theorem beatsN_eq (xs bounds pos : Array UInt64) {a b : Nat} (ha : a + 1 < 2 ^ 64)
    (hb : b + 1 < 2 ^ 64) :
    beatsN xs bounds pos a b = decide (rank xs bounds pos a < rank xs bounds pos b) := by
  have ea : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (show a < 2 ^ 64 by omega)
  have eb : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 by omega)
  have ea1 : (UInt64.ofNat a + 1).toNat = a + 1 := by
    rw [UInt64.toNat_add, ea]; simp only [UInt64.reduceToNat]; omega
  have eb1 : (UInt64.ofNat b + 1).toNat = b + 1 := by
    rw [UInt64.toNat_add, eb]; simp only [UInt64.reduceToNat]; omega
  unfold beatsN beats rank Has
  simp only [ea, eb, ea1, eb1]
  have hxa := UInt64.toNat_lt xs[pos[a]!.toNat]!
  have hxb := UInt64.toNat_lt xs[pos[b]!.toNat]!
  have hab : UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
    rw [UInt64.lt_iff_toNat_lt, ea, eb]
  by_cases h1 : pos[a]! < bounds[a + 1]! <;> by_cases h2 : pos[b]! < bounds[b + 1]! <;>
    simp only [h1, h2, ite_true, ite_false] <;> rw [Bool.eq_iff_iff] <;>
    simp [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, ea, eb] <;> omega

theorem rank_inj (xs bounds pos : Array UInt64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : rank xs bounds pos a = rank xs bounds pos b) : a = b := by
  unfold rank at h
  omega

/-- `beats` is a strict total order on the runs. -/
theorem beats_strictTotal (xs bounds pos : Array UInt64) (k : Nat) (hk : k < 2 ^ 63) :
    StrictTotal k (beatsN xs bounds pos) where
  irrefl a ha := by
    rw [beatsN_eq xs bounds pos (by omega) (by omega)]
    exact decide_eq_false (Nat.lt_irrefl _)
  connex a b ha hb hne := by
    rw [beatsN_eq xs bounds pos (by omega) (by omega), beatsN_eq xs bounds pos (by omega) (by omega)]
    have := mt (rank_inj xs bounds pos (show a < 2 ^ 64 by omega) (show b < 2 ^ 64 by omega)) hne
    rcases Nat.lt_trichotomy (rank xs bounds pos a) (rank xs bounds pos b) with h | h | h
    · simp [h, Nat.lt_asymm h]
    · exact absurd h this
    · simp [h, Nat.lt_asymm h]
  trans a b c ha hb hc h1 h2 := by
    rw [beatsN_eq xs bounds pos (by omega) (by omega)] at h1 h2 ⊢
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega

/-- `beats` reads the positions only at its two runs. -/
theorem beatsN_congr {xs bounds pos pos' : Array UInt64} {a b : Nat}
    (ha : pos[a]! = pos'[a]!) (hb : pos[b]! = pos'[b]!) (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64) :
    beatsN xs bounds pos a b = beatsN xs bounds pos' a b := by
  unfold beatsN beats
  rw [UInt64.toNat_ofNat_of_lt' (show a < 2 ^ 64 from ha'),
    UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 from hb'), ha, hb]

/-! ### The tree of losers -/

/-- The tree array of a tree of `k` leaves under the comparison `B`: entry 0 holds the winner of
the tree and entry `v` of an internal node the loser of the match between the winners below its
children. -/
def TreeOK (k : Nat) (B : Nat → Nat → Bool) (tree : Array UInt64) : Prop :=
  tree.size = k ∧ tree[0]!.toNat = win k B 1 ∧
    ∀ v, 1 ≤ v → v < k → tree[v]!.toNat = loser B (win k B (2 * v)) (win k B (2 * v + 1))

theorem below_of_ne {v u : Nat} (hv : Below v u) (hne : v ≠ u)
    (hv' : v ≠ u / 2) : Below v (u / 2) := by
  obtain ⟨j, hj⟩ := hv
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    refine ⟨j, ?_⟩
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hj

open Classical in
/-- The replay from node `u / 2`, with `c` the new winner below `u` on the path from the winner's
leaf `k + w`, and the entries of the proper ancestors of `u` those of the old tree and the others
those of the new one, gives the new tree. -/
theorem replay_spec (xs bounds pos : Array UInt64) (k : Nat) (hk : k < 2 ^ 63)
    (Bo : Nat → Nat → Bool) (hBo : StrictTotal k Bo) (w : Nat) (hw : w = win k Bo 1)
    (hwk : w < k)
    (hagree : ∀ a b, a < k → b < k → a ≠ w → b ≠ w → Bo a b = beatsN xs bounds pos a b) :
    ∀ (u : Nat) (T : Array UInt64) (c : UInt64), 1 ≤ u → u < 2 * k → Below u (k + w) →
      c.toNat = win k (beatsN xs bounds pos) u → T.size = k →
      (∀ v, 1 ≤ v → v < k → T[v]!.toNat =
        if Below v u ∧ v ≠ u then loser Bo (win k Bo (2 * v)) (win k Bo (2 * v + 1))
        else loser (beatsN xs bounds pos) (win k (beatsN xs bounds pos) (2 * v))
          (win k (beatsN xs bounds pos) (2 * v + 1))) →
      TreeOK k (beatsN xs bounds pos) (replay xs bounds pos (UInt64.ofNat (u / 2)) c T) := by
  have hBn := beats_strictTotal xs bounds pos k hk
  set Bn := beatsN xs bounds pos with hBn_def
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro T c hu1 hu2 hbu hc hT hent
  have hv2 : (u / 2) < 2 ^ 64 := by omega
  have hvt : (UInt64.ofNat (u / 2)).toNat = u / 2 := UInt64.toNat_ofNat_of_lt' hv2
  by_cases hv0 : u / 2 = 0
  · have hu : u = 1 := by omega
    subst hu
    rw [replay, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hvt, hv0]; simp),
      UInt64.toNat_zero]
    refine ⟨by rw [Array.size_set!]; exact hT, ?_, fun v hv1 hvk => ?_⟩
    · rw [get_set T 0 c 0 (by omega), ite_eq_left rfl]
      exact hc
    · rw [get_set T 0 c v (by omega), ite_eq_right (by omega), hent v hv1 hvk,
        ite_eq_right (fun h => h.2 (Nat.le_antisymm (below_le h.1) hv1))]
  · set v := u / 2 with hv
    have hvk : v < k := by omega
    have hv1 : 1 ≤ v := by omega
    have hbv : Below v u := ⟨1, by simp [hv]⟩
    rw [replay, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hvt]; simp; omega)]
    simp only [hvt]
    -- the sibling of `u`
    set s := if u = 2 * v then 2 * v + 1 else 2 * v with hs
    have hus : (u = 2 * v ∧ s = 2 * v + 1) ∨ (u = 2 * v + 1 ∧ s = 2 * v) := by
      by_cases h : u = 2 * v
      · exact .inl ⟨h, by rw [hs, ite_eq_left h]⟩
      · exact .inr ⟨by omega, by rw [hs, ite_eq_right h]⟩
    have hs1 : 1 ≤ s := by omega
    have hs2 : s < 2 * k := by omega
    have hsv : s / 2 = v := by omega
    -- the old winner below `u` is `w`, and the old winner below `s` loses to it
    have hwu : win k Bo u = w := by
      have l1 := win_lt (k := k) (B := Bo) u hu1 hu2
      have m1 := win_min hBo u hu1 w hwk hbu
      have m2 : Bo (win k Bo u) w = false := by rw [hw]; exact win_one_min hBo (by omega) _ l1
      by_contra hne
      have := hBo.connex _ _ hwk l1 (Ne.symm hne)
      rw [m1, m2] at this
      exact absurd this (by decide)
    have hls := win_lt (k := k) (B := Bo) s hs1 hs2
    have hbs := win_below (k := k) (B := Bo) s hs1
    have hsep : ∀ a, Below s (k + a) → a ≠ w := by
      intro a ha e
      subst e
      rcases hus with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2] at ha; rw [e1] at hbu; exact below_sibling hv1 hbu ha
      · rw [e2] at ha; rw [e1] at hbu; exact below_sibling hv1 ha hbu
    have hws : win k Bo s ≠ w := hsep _ hbs
    have hbeat : Bo w (win k Bo s) = true := by
      have m2 : Bo (win k Bo s) w = false := by rw [hw]; exact win_one_min hBo (by omega) _ hls
      rw [hBo.connex _ _ hwk hls (Ne.symm hws), m2]; rfl
    have hsame : win k Bo s = win k Bn s :=
      win_congr s hs1 fun a b ha hb h1 h2 => hagree a b ha hb (hsep a h1) (hsep b h2)
    -- the stored loser at `v` is the new winner below `s`
    have hTv : T[v]!.toNat = win k Bn s := by
      rw [hent v hv1 hvk, ite_eq_left ⟨hbv, by omega⟩, ← hsame]
      unfold loser
      rcases hus with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e2, ← e1, hwu, hbeat]; rfl
      · rw [← e1, hwu, ← e2, hBo.connex _ _ hls hwk hws, hbeat]; rfl
    have hlu := win_lt (k := k) (B := Bn) u hu1 hu2
    have hls' := win_lt (k := k) (B := Bn) s hs1 hs2
    have hne : win k Bn s ≠ win k Bn u := by
      intro e
      have b1 := win_below (k := k) (B := Bn) s hs1
      have b2 := win_below (k := k) (B := Bn) u hu1
      rw [e] at b1
      rcases hus with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have c1 : Below (2 * v + 1) (k + win k Bn u) := by rw [← e2]; exact b1
        have c2 : Below (2 * v) (k + win k Bn u) := by rw [← e1]; exact b2
        exact below_sibling hv1 c2 c1
      · have c1 : Below (2 * v) (k + win k Bn u) := by rw [← e2]; exact b1
        have c2 : Below (2 * v + 1) (k + win k Bn u) := by rw [← e1]; exact b2
        exact below_sibling hv1 c1 c2
    have hTv64 : T[v]! = UInt64.ofNat (win k Bn s) := by
      rw [← hTv, UInt64.ofNat_toNat]
    have hc64 : c = UInt64.ofNat (win k Bn u) := by rw [← hc, UInt64.ofNat_toNat]
    have hbeats : beats xs bounds pos T[v]! c = Bn (win k Bn s) (win k Bn u) := by
      rw [hTv64, hc64]; rfl
    have hwinv := win_internal (k := k) (B := Bn) hv1 hvk
    -- the entries of the next call
    have hnext : ∀ (T' : Array UInt64) (c' : UInt64), T'.size = k → c'.toNat = win k Bn v →
        T'[v]!.toNat = loser Bn (win k Bn (2 * v)) (win k Bn (2 * v + 1)) →
        (∀ v', 1 ≤ v' → v' < k → v' ≠ v → T'[v']! = T[v']!) →
        TreeOK k Bn (replay xs bounds pos (UInt64.ofNat v / 2) c' T') := by
      intro T' c' hT' hc' hT'v hT'o
      have hdiv : UInt64.ofNat v / 2 = UInt64.ofNat (v / 2) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_div, hvt, UInt64.toNat_ofNat_of_lt' (show v / 2 < 2 ^ 64 by omega)]
        rfl
      rw [hdiv]
      refine ih v (by omega) T' c' hv1 (by omega) (below_trans hbv hbu) hc' hT' fun v' h1 h2 => ?_
      by_cases e : v' = v
      · subst e
        rw [hT'v, ite_eq_right (fun h => h.2 rfl)]
      · rw [hT'o v' h1 h2 e, hent v' h1 h2]
        congr 1
        apply propext
        constructor
        · rintro ⟨h, h'⟩
          exact ⟨below_of_ne h h' e, e⟩
        · rintro ⟨h, h'⟩
          exact ⟨below_trans h hbv, fun e' => by have := below_le h; omega⟩
    rcases hus with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · -- `u` is the left child
      by_cases hb : Bn (win k Bn s) (win k Bn u) = true
      · rw [hbeats, ite_eq_left hb]
        have hb' : Bn (win k Bn u) (win k Bn s) = false := by
          rw [hBn.connex _ _ hlu hls' (Ne.symm hne), hb]; rfl
        refine hnext (T.set! v c) T[v]! (by rw [Array.size_set!]; exact hT) ?_ ?_ ?_
        · rw [hTv, hwinv, ← e2, ← e1, hb']; rfl
        · rw [get_set T v c v (by omega), ite_eq_left rfl, hc]
          unfold loser
          rw [← e2, ← e1, hb']; rfl
        · intro v' _ _ e
          rw [get_set T v c v' (by omega), ite_eq_right e]
      · rw [hbeats, ite_eq_right hb]
        have hb' : Bn (win k Bn u) (win k Bn s) = true := by
          rw [hBn.connex _ _ hlu hls' (Ne.symm hne)]; simpa using hb
        refine hnext T c hT ?_ ?_ (fun _ _ _ _ => rfl)
        · rw [hc, hwinv, ← e2, ← e1, hb']; rfl
        · rw [hTv]
          unfold loser
          rw [← e2, ← e1, hb']; rfl
    · -- `u` is the right child
      by_cases hb : Bn (win k Bn s) (win k Bn u) = true
      · rw [hbeats, ite_eq_left hb]
        refine hnext (T.set! v c) T[v]! (by rw [Array.size_set!]; exact hT) ?_ ?_ ?_
        · rw [hTv, hwinv, ← e1, ← e2, hb]; rfl
        · rw [get_set T v c v (by omega), ite_eq_left rfl, hc]
          unfold loser
          rw [← e1, ← e2, hb]; rfl
        · intro v' _ _ e
          rw [get_set T v c v' (by omega), ite_eq_right e]
      · rw [hbeats, ite_eq_right hb]
        have hb' : Bn (win k Bn s) (win k Bn u) = false := by simpa using hb
        refine hnext T c hT ?_ ?_ (fun _ _ _ _ => rfl)
        · rw [hc, hwinv, ← e1, ← e2, hb']; rfl
        · rw [hTv]
          unfold loser
          rw [← e1, ← e2, hb']; rfl

/-! ### The initial tree -/

/-- `initTree` builds the tree of losers of the runs at the positions `pos`. -/
theorem initTree_spec (xs bounds pos : Array UInt64) (k : UInt64) (hk1 : 1 ≤ k.toNat)
    (hk : k.toNat < 2 ^ 63) :
    TreeOK k.toNat (beatsN xs bounds pos) (initTree xs bounds pos k) := by
  set K := k.toNat with hK
  set Bn := beatsN xs bounds pos with hBn_def
  have hN : (k - 1).toNat = K - 1 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]
    omega
  have hwinAt : ∀ (u : UInt64) (wins : Array UInt64), 1 ≤ u.toNat → u.toNat < 2 * K →
      (u.toNat < K → wins[u.toNat]!.toNat = win K Bn u.toNat) →
      (winAt k u wins).toNat = win K Bn u.toNat := by
    intro u wins h1 h2 hw
    unfold winAt
    by_cases hu : u < k
    · rw [ite_eq_left hu]
      exact hw (UInt64.lt_iff_toNat_lt.mp hu)
    · rw [ite_eq_right hu]
      have := mt UInt64.lt_iff_toNat_lt.mpr hu
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), win_leaf (by omega)]
  have fin : ∀ st : Array UInt64 × Array UInt64, st.1.size = K → st.2.size = K →
      (∀ v, K - (k - 1).toNat ≤ v → v < K → st.1[v]!.toNat = win K Bn v ∧
        st.2[v]!.toNat = loser Bn (win K Bn (2 * v)) (win K Bn (2 * v + 1))) →
      TreeOK K Bn (st.2.set! 0 (winAt k 1 st.1)) := by
    intro st c1 c2 c3
    rw [hN] at c3
    refine ⟨by rw [Array.size_set!]; exact c2, ?_, fun v hv1 hvk => ?_⟩
    · rw [get_set _ 0 _ 0 (by omega), ite_eq_left rfl]
      exact hwinAt 1 st.1 (by simp) (by simp; omega) fun h => (c3 1 (by omega) (by simpa using h)).1
    · rw [get_set _ 0 _ v (by omega), ite_eq_right (by omega)]
      exact (c3 v (by omega) hvk).2
  unfold initTree
  refine (fun h => fin _ h.1 h.2.1 h.2.2) (loop_induction
    (P := fun i (st : Array UInt64 × Array UInt64) => st.1.size = K ∧ st.2.size = K ∧
      ∀ v, K - i ≤ v → v < K → st.1[v]!.toNat = win K Bn v ∧
        st.2[v]!.toNat = loser Bn (win K Bn (2 * v)) (win K Bn (2 * v + 1)))
    ⟨by rw [build_size], by rw [build_size], fun v h1 h2 => by omega⟩ ?_)
  intro i st hi ⟨c1, c2, c3⟩
  rw [hN] at hi
  have hi' : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)
  have hv : (k - 1 - UInt64.ofNat i).toNat = K - 1 - i := by
    simp only [UInt64.toNat_sub, hi', UInt64.reduceToNat]
    omega
  have h2v : (2 * (k - 1 - UInt64.ofNat i)).toNat = 2 * (K - 1 - i) := by
    rw [UInt64.toNat_mul, hv]
    simp only [UInt64.reduceToNat]
    omega
  have h2v1 : (2 * (k - 1 - UInt64.ofNat i) + 1).toNat = 2 * (K - 1 - i) + 1 := by
    rw [UInt64.toNat_add, h2v]
    simp only [UInt64.reduceToNat]
    omega
  set vv := K - 1 - i with hvv
  have ha := hwinAt (2 * (k - 1 - UInt64.ofNat i)) st.1 (by omega) (by omega) fun h => by
    rw [h2v] at h ⊢; exact (c3 _ (by omega) h).1
  have hb := hwinAt (2 * (k - 1 - UInt64.ofNat i) + 1) st.1 (by omega) (by omega) fun h => by
    rw [h2v1] at h ⊢; exact (c3 _ (by omega) h).1
  rw [h2v] at ha
  rw [h2v1] at hb
  simp only [hv]
  generalize winAt k (2 * (k - 1 - UInt64.ofNat i)) st.1 = a at ha
  generalize winAt k (2 * (k - 1 - UInt64.ofNat i) + 1) st.1 = b at hb
  have hbeats : beats xs bounds pos a b = Bn (win K Bn (2 * vv)) (win K Bn (2 * vv + 1)) := by
    rw [← ha, ← hb]
    show beats xs bounds pos a b = beats xs bounds pos (UInt64.ofNat a.toNat) (UInt64.ofNat b.toNat)
    rw [UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  have hwin := win_internal (k := K) (B := Bn) (v := vv) (by omega) (by omega)
  split
  · rename_i hc
    rw [hbeats] at hc
    refine ⟨by rw [Array.size_set!]; exact c1, by rw [Array.size_set!]; exact c2,
      fun v h1 h2 => ?_⟩
    rw [get_set _ _ _ v (by omega), get_set _ _ _ v (by omega)]
    by_cases e : v = vv
    · rw [ite_eq_left e, ite_eq_left e, ha, hb, e, hwin, hc]
      exact ⟨rfl, by unfold loser; rw [hc]; rfl⟩
    · rw [ite_eq_right e, ite_eq_right e]
      exact c3 v (by omega) h2
  · rename_i hc
    rw [hbeats] at hc
    refine ⟨by rw [Array.size_set!]; exact c1, by rw [Array.size_set!]; exact c2,
      fun v h1 h2 => ?_⟩
    rw [get_set _ _ _ v (by omega), get_set _ _ _ v (by omega)]
    by_cases e : v = vv
    · rw [ite_eq_left e, ite_eq_left e, ha, hb, e, hwin]
      have hc' : Bn (win K Bn (2 * vv)) (win K Bn (2 * vv + 1)) = false := by simpa using hc
      rw [hc']
      exact ⟨rfl, by unfold loser; rw [hc']; rfl⟩
    · rw [ite_eq_right e, ite_eq_right e]
      exact c3 v (by omega) h2

/-! ### Runs and the words left in them -/

theorem bounds_mono {bounds : Array UInt64}
    (h : ∀ r, r + 1 < bounds.size → bounds[r]! ≤ bounds[r + 1]!) :
    ∀ d r, r + d < bounds.size → bounds[r]!.toNat ≤ bounds[r + d]!.toNat := by
  intro d
  induction d with
  | zero => intro r _; exact le_rfl
  | succ d ih =>
    intro r hr
    have := UInt64.le_iff_toNat_le.mp (h (r + d) (by omega))
    exact le_trans (ih r (by omega)) (by rw [show r + (d + 1) = r + d + 1 by omega]; exact this)

theorem sum_widths {bounds : Array UInt64}
    (h : ∀ r, r + 1 < bounds.size → bounds[r]! ≤ bounds[r + 1]!) :
    ∀ m, m < bounds.size →
      ∑ r ∈ Finset.range m, (bounds[r + 1]!.toNat - bounds[r]!.toNat) =
        bounds[m]!.toNat - bounds[0]!.toNat := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 := bounds_mono h m 0 (by omega)
    have h2 := UInt64.le_iff_toNat_le.mp (h m (by omega))
    simp only [Nat.zero_add] at h1
    omega

/-- The words left in run `r` at the positions `pos`. -/
def seg (xs bounds pos : Array UInt64) (r : Nat) : List UInt64 :=
  (xs.toList.drop pos[r]!.toNat).take (bounds[r + 1]!.toNat - pos[r]!.toNat)

/-- The words left in the runs `0, …, k - 1`. -/
def rest (xs bounds pos : Array UInt64) (k : Nat) : Multiset UInt64 :=
  ∑ r ∈ Finset.range k, ((seg xs bounds pos r : List UInt64) : Multiset UInt64)

theorem seg_cons {xs bounds pos : Array UInt64} {r : Nat}
    (h1 : pos[r]!.toNat < bounds[r + 1]!.toNat) (h2 : bounds[r + 1]!.toNat ≤ xs.size) :
    seg xs bounds pos r = xs[pos[r]!.toNat]! ::
      (xs.toList.drop (pos[r]!.toNat + 1)).take (bounds[r + 1]!.toNat - (pos[r]!.toNat + 1)) := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by simp; omega),
    show bounds[r + 1]!.toNat - pos[r]!.toNat = (bounds[r + 1]!.toNat - (pos[r]!.toNat + 1)) + 1
      by omega, List.take_succ_cons, getElem!_pos xs _ (by omega), Array.getElem_toList]

theorem mem_seg {xs bounds pos : Array UInt64} {r : Nat} {y : UInt64}
    (h : y ∈ seg xs bounds pos r) :
    ∃ q, pos[r]!.toNat ≤ q ∧ q < bounds[r + 1]!.toNat ∧ q < xs.size ∧ xs[q]! = y := by
  unfold seg at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_take, List.length_drop, Array.length_toList] at hi
  refine ⟨pos[r]!.toNat + i, by omega, by omega, by omega, ?_⟩
  rw [getElem!_pos xs _ (by omega), List.getElem_take, List.getElem_drop, Array.getElem_toList]

theorem seg_eq_nil {xs bounds pos : Array UInt64} {r : Nat}
    (h : bounds[r + 1]!.toNat ≤ pos[r]!.toNat) : seg xs bounds pos r = [] := by
  unfold seg
  rw [show bounds[r + 1]!.toNat - pos[r]!.toNat = 0 by omega, List.take_zero]

/-- The words of a run are in nondecreasing order by position. -/
theorem run_le {xs bounds : Array UInt64} (hs : RunsSorted xs bounds) {r : Nat}
    (hr : r + 1 < bounds.size) (hb : bounds[r + 1]!.toNat ≤ xs.size) {i j : Nat}
    (hi : bounds[r]!.toNat ≤ i) (hij : i ≤ j) (hj : j < bounds[r + 1]!.toNat) : xs[i]! ≤ xs[j]! := by
  rcases Nat.lt_or_eq_of_le hij with hij | rfl
  · have h := List.pairwise_iff_getElem.mp (hs r hr) (i - bounds[r]!.toNat) (j - bounds[r]!.toNat)
      (by unfold run; simp; omega) (by unfold run; simp; omega) (by omega)
    unfold run at h
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      Array.getElem_toList, Array.getElem_toList] at h
    rw [getElem!_pos xs i (by omega), getElem!_pos xs j (by omega)]
    simpa [show bounds[r]!.toNat + (i - bounds[r]!.toNat) = i by omega,
      show bounds[r]!.toNat + (j - bounds[r]!.toNat) = j by omega] using h
  · exact UInt64.le_refl _

theorem flatMap_range_coe (f : Nat → List UInt64) (m : Nat) :
    (((List.range m).flatMap f : List UInt64) : Multiset UInt64) =
      ∑ r ∈ Finset.range m, ((f r : List UInt64) : Multiset UInt64) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ← Multiset.coe_add, ih, Finset.sum_range_succ]
    simp

theorem runs_take {xs bounds : Array UInt64} (h0 : bounds[0]! = 0)
    (h : ∀ r, r + 1 < bounds.size → bounds[r]! ≤ bounds[r + 1]!) :
    ∀ m, m < bounds.size → (List.range m).flatMap (run xs bounds) = xs.toList.take bounds[m]!.toNat := by
  intro m
  induction m with
  | zero => intro _; simp [h0]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.flatMap_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold run
    have := UInt64.le_iff_toNat_le.mp (h m (by omega))
    rw [← List.take_add, Nat.add_sub_cancel' this]

/-- Valid boundaries cover the array: the concatenation of the runs is the array. -/
theorem runs_eq {xs bounds : Array UInt64} (hv : ValidRuns xs bounds) : runs xs bounds = xs.toList := by
  obtain ⟨hs, h0, hl, hm⟩ := hv
  unfold runs
  rw [runs_take h0 hm _ (by omega), hl, List.take_of_length_le (by simp)]

/-! ### The merge loop -/

/-- The state of the merge loop after `t` outputs: the output's first `t` words are in
nondecreasing order and at most every word left in the runs, they and the words left are a
permutation of the input, each run's position lies between its boundaries, `t` positions have
advanced, and the tree holds the losers at the positions. -/
structure MergeInv (xs bounds : Array UInt64) (K t : Nat)
    (st : Array UInt64 × Array UInt64 × Array UInt64) : Prop where
  out_size : st.1.size = xs.size
  pos_size : st.2.1.size = K
  lo : ∀ r, r < K → bounds[r]!.toNat ≤ st.2.1[r]!.toNat
  hi : ∀ r, r < K → st.2.1[r]!.toNat ≤ bounds[r + 1]!.toNat
  count : ∑ r ∈ Finset.range K, (st.2.1[r]!.toNat - bounds[r]!.toNat) = t
  perm : ((st.1.toList.take t : List UInt64) : Multiset UInt64) + rest xs bounds st.2.1 K =
    (xs.toList : Multiset UInt64)
  sorted : (st.1.toList.take t).Pairwise (· ≤ ·)
  below : ∀ x ∈ st.1.toList.take t, ∀ y ∈ rest xs bounds st.2.1 K, x ≤ y
  tree : TreeOK K (beatsN xs bounds st.2.1) st.2.2

theorem take_set_succ (l : List UInt64) (t : Nat) (h : UInt64) (ht : t < l.length) :
    (l.set t h).take (t + 1) = l.take t ++ [h] := by
  rw [List.take_add_one, List.getElem?_set_self ht, List.take_set,
    List.set_eq_of_length_le (by simp)]
  rfl

theorem end_le {xs bounds : Array UInt64} (hv : ValidRuns xs bounds) {r : Nat}
    (hr : r + 1 < bounds.size) : bounds[r + 1]!.toNat ≤ xs.size := by
  obtain ⟨_, _, hlast, hmono⟩ := hv
  have := bounds_mono hmono (bounds.size - 1 - (r + 1)) (r + 1) (by omega)
  rw [show r + 1 + (bounds.size - 1 - (r + 1)) = bounds.size - 1 by omega, hlast] at this
  exact this

/-- One step of the merge loop keeps `MergeInv`. -/
theorem mergeInv_step (xs bounds : Array UInt64) (hv : ValidRuns xs bounds)
    (hs : RunsSorted xs bounds) (hn : xs.size < 2 ^ 64) (hb : bounds.size < 2 ^ 63) (K : Nat)
    (hK : K + 1 = bounds.size) (hK1 : 1 ≤ K) (k : UInt64) (hk : k.toNat = K) (t : Nat)
    (ht : t < xs.size) (out pos tree : Array UInt64) (h : MergeInv xs bounds K t (out, pos, tree)) :
    MergeInv xs bounds K (t + 1)
      (out.set! (UInt64.ofNat t).toNat xs[pos[tree[0]!.toNat]!.toNat]!,
        pos.set! tree[0]!.toNat (pos[tree[0]!.toNat]! + 1),
        replay xs bounds (pos.set! tree[0]!.toNat (pos[tree[0]!.toNat]! + 1)) ((k + tree[0]!) / 2)
          tree[0]! tree) := by
  have hv' := hv
  obtain ⟨_, hb0, hlast, hmono⟩ := hv
  obtain ⟨o1, p1, lo, hi, cnt, perm, sorted, below, tr⟩ := h
  simp only at o1 p1 lo hi cnt perm sorted below tr
  set Bo := beatsN xs bounds pos with hBo_def
  have hBo := beats_strictTotal xs bounds pos K (by omega)
  set w := tree[0]! with hw_def
  set wN := w.toNat with hwN
  have hwwin : wN = win K Bo 1 := tr.2.1
  have hwK : wN < K := by rw [hwwin]; exact win_lt 1 le_rfl (by omega)
  have hend : ∀ r, r < K → bounds[r + 1]!.toNat ≤ xs.size := fun r hr => end_le hv' (by omega)
  -- some run has a word left
  have hsome : ∃ r, r < K ∧ pos[r]!.toNat < bounds[r + 1]!.toNat := by
    by_contra hno
    push Not at hno
    have heq : ∀ r ∈ Finset.range K, pos[r]!.toNat - bounds[r]!.toNat =
        bounds[r + 1]!.toNat - bounds[r]!.toNat := by
      intro r hr
      have := hno r (Finset.mem_range.mp hr)
      have := hi r (Finset.mem_range.mp hr)
      omega
    rw [Finset.sum_congr rfl heq, sum_widths hmono K (by omega),
      show K = bounds.size - 1 by omega, hlast, hb0] at cnt
    simp at cnt
    omega
  -- the winner has a word left
  have hhas : pos[wN]!.toNat < bounds[wN + 1]!.toNat := by
    obtain ⟨r, hr, hrh⟩ := hsome
    by_contra hno
    have hlt : rank xs bounds pos r < rank xs bounds pos wN := by
      unfold rank Has
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hrh),
        ite_eq_right (fun h => hno (UInt64.lt_iff_toNat_lt.mp h))]
      have := UInt64.toNat_lt xs[pos[r]!.toNat]!
      omega
    have hm := win_one_min hBo hK1 r hr
    rw [← hwwin, beatsN_eq xs bounds pos (by omega) (by omega)] at hm
    simp only [decide_eq_false_iff_not] at hm
    exact hm hlt
  set p := pos[wN]! with hp_def
  have hpn : p.toNat < xs.size := lt_of_lt_of_le hhas (hend wN hwK)
  have hp1 : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  set head := xs[p.toNat]! with hhead
  set pos' := pos.set! wN (p + 1) with hpos'
  have hpos'_get : ∀ r, pos'[r]! = if r = wN then p + 1 else pos[r]! :=
    fun r => get_set pos wN (p + 1) r (by omega)
  have hpos'_size : pos'.size = K := by rw [hpos', Array.size_set!]; exact p1
  -- the words left
  have hseg_ne : ∀ r, r ≠ wN → seg xs bounds pos' r = seg xs bounds pos r := by
    intro r hr
    unfold seg
    rw [hpos'_get r, ite_eq_right hr]
  have hseg_w : seg xs bounds pos wN = head :: seg xs bounds pos' wN := by
    rw [seg_cons hhas (hend wN hwK)]
    unfold seg
    rw [hpos'_get wN, ite_eq_left rfl, hp1]
  have hrest : rest xs bounds pos K = head ::ₘ rest xs bounds pos' K := by
    have e1 := Finset.add_sum_erase (Finset.range K)
      (fun r => ((seg xs bounds pos r : List UInt64) : Multiset UInt64)) (Finset.mem_range.mpr hwK)
    have e2 := Finset.add_sum_erase (Finset.range K)
      (fun r => ((seg xs bounds pos' r : List UInt64) : Multiset UInt64))
      (Finset.mem_range.mpr hwK)
    have e3 : ∑ r ∈ (Finset.range K).erase wN, ((seg xs bounds pos' r : List UInt64) : Multiset UInt64)
        = ∑ r ∈ (Finset.range K).erase wN, ((seg xs bounds pos r : List UInt64) : Multiset UInt64) :=
      Finset.sum_congr rfl fun r hr => by rw [hseg_ne r (Finset.ne_of_mem_erase hr)]
    unfold rest
    rw [← e1, ← e2, e3, hseg_w, ← Multiset.cons_coe, Multiset.cons_add]
  have hheadmem : head ∈ rest xs bounds pos K := by rw [hrest]; exact Multiset.mem_cons_self _ _
  -- the output
  have ht' : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (show t < 2 ^ 64 by omega)
  have htake : (out.set! (UInt64.ofNat t).toNat head).toList.take (t + 1) =
      out.toList.take t ++ [head] := by
    rw [Array.toList_set!, ht', take_set_succ _ _ _ (by simp; omega)]
  -- the head is at most every word left
  have hhead_le : ∀ y ∈ rest xs bounds pos' K, head ≤ y := by
    intro y hy
    unfold rest at hy
    obtain ⟨r, hr, hyr⟩ := Multiset.mem_sum.mp hy
    have hr' := Finset.mem_range.mp hr
    obtain ⟨q, hq1, hq2, hq3, rfl⟩ := mem_seg (Multiset.mem_coe.mp hyr)
    by_cases e : r = wN
    · subst e
      rw [hpos'_get, ite_eq_left rfl, hp1] at hq1
      exact run_le hs (by omega) (hend _ hr') (lo _ hr') (by omega) hq2
    · rw [hpos'_get, ite_eq_right e] at hq1
      have hm := win_one_min hBo hK1 r hr'
      rw [← hwwin, beatsN_eq xs bounds pos (by omega) (by omega)] at hm
      simp only [decide_eq_false_iff_not] at hm
      unfold rank Has at hm
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega)),
        ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hhas)] at hm
      rw [← hp_def] at hm
      have hxr : head ≤ xs[pos[r]!.toNat]! := by
        rw [UInt64.le_iff_toNat_le]
        have := UInt64.toNat_lt xs[pos[r]!.toNat]!
        have := UInt64.toNat_lt head
        rw [hhead] at this ⊢
        omega
      exact UInt64.le_trans hxr (run_le hs (by omega) (hend _ hr') (lo _ hr') hq1 hq2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Array.size_set!]; exact o1
  · exact hpos'_size
  · intro r hr
    simp only
    rw [hpos'_get]
    split
    · rename_i e; subst e; rw [hp1]; have := lo wN hr; rw [← hp_def] at this; omega
    · exact lo r hr
  · intro r hr
    simp only
    rw [hpos'_get]
    split
    · rename_i e; subst e; rw [hp1]; omega
    · exact hi r hr
  · simp only
    have hterm : ∀ r ∈ Finset.range K, pos'[r]!.toNat - bounds[r]!.toNat =
        (pos[r]!.toNat - bounds[r]!.toNat) + if wN = r then 1 else 0 := by
      intro r hr
      rw [hpos'_get]
      split
      · rename_i e; subst e; rw [hp1, ite_eq_left rfl]
        have := lo wN (Finset.mem_range.mp hr); rw [← hp_def] at this ⊢; omega
      · rename_i e; rw [ite_eq_right (Ne.symm e)]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, cnt, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr hwK)]
  · simp only
    rw [htake, ← Multiset.coe_add, ← perm, hrest, add_assoc, Multiset.coe_singleton,
      Multiset.singleton_add]
  · simp only
    rw [htake, List.pairwise_append]
    refine ⟨sorted, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact below x hx _ hheadmem
  · simp only
    intro x hx y hy
    rw [htake, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact below x hx y (by rw [hrest]; exact Multiset.mem_cons_of_mem hy)
    · exact hhead_le y hy
  · simp only
    have hkw : (k + w) / 2 = UInt64.ofNat ((K + wN) / 2) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_add, hk,
        UInt64.toNat_ofNat_of_lt' (show (K + wN) / 2 < 2 ^ 64 by omega)]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (show K + wN < 18446744073709551616 by omega)]
    rw [hkw]
    have hagree : ∀ a b, a < K → b < K → a ≠ wN → b ≠ wN → Bo a b = beatsN xs bounds pos' a b :=
      fun a b ha hb hae hbe => beatsN_congr (by rw [hpos'_get, ite_eq_right hae])
        (by rw [hpos'_get, ite_eq_right hbe]) (by omega) (by omega)
    set Bn := beatsN xs bounds pos' with hBn_def
    refine replay_spec xs bounds pos' K (by omega) Bo hBo wN hwwin hwK hagree (K + wN) tree w
      (by omega) (by omega) (below_refl _) (by rw [win_leaf (by omega)]; omega) tr.1 ?_
    intro v hv1 hvk
    rw [tr.2.2 v hv1 hvk]
    split
    · rfl
    · rename_i hnb
      have hnot : ¬ Below v (K + wN) := fun h => hnb ⟨h, by omega⟩
      have hsep : ∀ c, c / 2 = v → ∀ a, Below c (K + a) → a ≠ wN := by
        intro c hc a ha e
        subst e
        exact hnot (hc ▸ below_parent ha)
      have c1 : win K Bo (2 * v) = win K Bn (2 * v) :=
        win_congr (2 * v) (by omega) fun a b ha hb h1 h2 =>
          hagree a b ha hb (hsep _ (by omega) a h1) (hsep _ (by omega) b h2)
      have c2 : win K Bo (2 * v + 1) = win K Bn (2 * v + 1) :=
        win_congr (2 * v + 1) (by omega) fun a b ha hb h1 h2 =>
          hagree a b ha hb (hsep _ (by omega) a h1) (hsep _ (by omega) b h2)
      rw [c1, c2]
      unfold loser
      rw [hagree _ _ (win_lt (2 * v) (by omega) (by omega))
        (win_lt (2 * v + 1) (by omega) (by omega))
        (hsep _ (by omega) _ (win_below (2 * v) (by omega)))
        (hsep _ (by omega) _ (win_below (2 * v + 1) (by omega)))]

/-- On valid boundaries of runs in nondecreasing order, the merge returns `merged xs bounds`, the
sorted permutation of the concatenation of the runs. -/
theorem mergeRuns_eq (xs bounds : Array UInt64) (hv : ValidRuns xs bounds)
    (hs : RunsSorted xs bounds) (hn : xs.size < 2 ^ 64) (hb : bounds.size < 2 ^ 63) :
    mergeRuns xs bounds = merged xs bounds := by
  have hv' := hv
  obtain ⟨hpos, hb0, hlast, hmono⟩ := hv
  unfold merged
  rw [runs_eq hv']
  have hbs := size_toUInt64 bounds (by omega)
  have hns := size_toUInt64 xs hn
  unfold mergeRuns
  by_cases h1 : 1 < bounds.size.toUInt64
  · rw [ite_eq_left h1]
    have h1' : 1 < bounds.size := by
      have := UInt64.lt_iff_toNat_lt.mp h1; rw [hbs] at this; simpa using this
    set K := bounds.size - 1 with hK
    have hk : (bounds.size.toUInt64 - 1).toNat = K := by
      simp only [UInt64.toNat_sub, hbs, UInt64.reduceToNat]; omega
    set pos0 := LeanExe.build (bounds.size.toUInt64 - 1) fun r => bounds[r.toNat]! with hpos0
    have hpos0_get : ∀ r, r < K → pos0[r]! = bounds[r]! := by
      intro r hr
      rw [hpos0, build_get (by rw [hk]; exact hr),
        UInt64.toNat_ofNat_of_lt' (show r < 2 ^ 64 by omega)]
    have hinit : MergeInv xs bounds K 0 (LeanExe.build xs.size.toUInt64 fun _ => (0 : UInt64), pos0,
        initTree xs bounds pos0 (bounds.size.toUInt64 - 1)) := by
      refine ⟨by simp only; rw [build_size, hns], by simp only; rw [hpos0, build_size, hk],
        fun r hr => by simp only; rw [hpos0_get r hr],
        fun r hr => by
          simp only; rw [hpos0_get r hr]
          exact UInt64.le_iff_toNat_le.mp (hmono r (by omega)), ?_, ?_, by simp, by simp, ?_⟩
      · simp only
        exact Finset.sum_eq_zero fun r hr => by rw [hpos0_get r (Finset.mem_range.mp hr)]; simp
      · simp only [List.take_zero, Multiset.coe_nil, zero_add]
        unfold rest
        rw [Finset.sum_congr rfl fun r hr => by
          unfold seg; rw [hpos0_get r (Finset.mem_range.mp hr)]]
        rw [← flatMap_range_coe]
        change (((List.range K).flatMap (run xs bounds) : List UInt64) : Multiset UInt64) = _
        rw [show (List.range K).flatMap (run xs bounds) = runs xs bounds from rfl, runs_eq hv']
      · simp only
        have := initTree_spec xs bounds pos0 (bounds.size.toUInt64 - 1) (by rw [hk]; omega)
          (by rw [hk]; omega)
        rw [hk] at this
        exact this
    have hfin : ∀ st, MergeInv xs bounds K xs.size.toUInt64.toNat st →
        st.1 = (xs.toList.mergeSort fun a b => a ≤ b).toArray := by
      rintro ⟨out, pos, tree⟩ ⟨o1, p1, lo, hi, cnt, perm, sorted, below, tr⟩
      simp only at o1 p1 lo hi cnt perm sorted below tr ⊢
      rw [hns] at cnt perm sorted
      have hall : ∀ r ∈ Finset.range K, pos[r]!.toNat - bounds[r]!.toNat =
          bounds[r + 1]!.toNat - bounds[r]!.toNat := by
        have hsum : ∑ r ∈ Finset.range K, (pos[r]!.toNat - bounds[r]!.toNat) =
            ∑ r ∈ Finset.range K, (bounds[r + 1]!.toNat - bounds[r]!.toNat) := by
          rw [cnt, sum_widths hmono K (by omega), hK, hlast, hb0]
          simp
        exact (Finset.sum_eq_sum_iff_of_le fun r hr => by
          have := hi r (Finset.mem_range.mp hr); omega).mp hsum
      have hrest0 : rest xs bounds pos K = 0 := by
        unfold rest
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [seg_eq_nil (by
          have := hall r hr; have := lo r (Finset.mem_range.mp hr)
          have := hi r (Finset.mem_range.mp hr); omega)]
        rfl
      rw [hrest0, add_zero, List.take_of_length_le (by simp [o1])] at perm
      have hp : out.toList.Perm xs.toList := Multiset.coe_eq_coe.mp perm
      rw [List.take_of_length_le (by simp [o1])] at sorted
      apply Array.toList_inj.mp
      rw [List.toList_toArray]
      exact Library.Sorting.eq_mergeSort_of_sorted_perm sorted hp
    refine hfin _ (loop_induction (P := fun t st => MergeInv xs bounds K t st) hinit ?_)
    rintro t ⟨out, pos, tree⟩ ht hst
    rw [hns] at ht
    exact mergeInv_step xs bounds hv' hs hn hb K (by omega) (by omega) _ hk t ht out pos tree hst
  · rw [ite_eq_right h1]
    have h1n : ¬ 1 < bounds.size := fun h =>
      h1 (UInt64.lt_iff_toNat_lt.mpr (by rw [hbs]; simpa using h))
    have h1' : bounds.size = 1 := by omega
    rw [h1'] at hlast
    simp only [Nat.sub_self, hb0, UInt64.toNat_zero] at hlast
    have hx : xs.toList = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Array.length_toList]; omega
    rw [hx, List.mergeSort_nil]

/-- The runs of the keys are the keys of the runs. -/
theorem run_map_key (xs bounds : Array UInt64) (r : Nat) :
    run (xs.map key) bounds r = (run xs bounds r).map key := by
  unfold run
  rw [Array.toList_map, List.map_take, List.map_drop]

/-- On valid boundaries of runs in nondecreasing `totalOrder`, the merge of encodings returns
`mergedTotal xs bounds`. -/
theorem mergeF64_eq (xs bounds : Array UInt64) (hv : ValidRuns xs bounds)
    (hs : RunsSortedTotal xs bounds) (hn : xs.size < 2 ^ 64) (hb : bounds.size < 2 ^ 63) :
    mergeF64 xs bounds = mergedTotal xs bounds := by
  have hv' : ValidRuns (xs.map key) bounds := by
    obtain ⟨a, b, c, d⟩ := hv
    exact ⟨a, b, by rw [Array.size_map]; exact c, d⟩
  have hs' : RunsSorted (xs.map key) bounds := fun r hr => by
    rw [run_map_key, List.pairwise_map]
    exact (hs r hr).imp fun h => (key_le_iff _ _).mpr h
  unfold mergeF64 mergedTotal
  rw [keyAll_eq xs hn, mergeRuns_eq _ _ hv' hs' (by simpa using hn) hb]
  unfold merged
  rw [runs_eq hv', runs_eq hv, unkeyAll_eq _ (by simpa using hn), Array.toList_map,
    mergeSort_eq_unkey, List.map_toArray]

end Library.Sorting.FloatKeys
