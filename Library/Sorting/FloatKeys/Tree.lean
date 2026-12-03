module

public import Mathlib.Tactic

@[expose] public section

/-! The tree of losers of TAOCP §5.4.1 as a function of a comparison.  A tree of `k` leaves has
the leaves `k, …, 2k - 1`, leaf `k + r` for run `r`, and the internal nodes `1, …, k - 1`, node
`v` with the children `2v` and `2v + 1`, as in Knuth's Fig. 62.  For a comparison `B` that is a
strict total order on the runs, `win k B v` is the winner of the matches below node `v`, and the
loser at an internal node is the run that its match sends no further.  Node `v` lies above node
`l` when `l / 2^j = v` for some `j` (`Below`).  The lemmas state that the winner below a node is a
run whose leaf lies below the node (`win_below`), that no run whose leaf lies below the node beats
it (`win_min`), and that the winner depends only on the comparisons of the runs whose leaves lie
below the node (`win_congr`). -/

namespace Library.Sorting.FloatKeys.Tree

/-! ### Nodes below a node -/

/-- Node `v` lies on the path from node `l` to the root. -/
def Below (v l : Nat) : Prop := ∃ j, l / 2 ^ j = v

theorem below_refl (v : Nat) : Below v v := ⟨0, by simp⟩

theorem below_parent {v l : Nat} (h : Below v l) : Below (v / 2) l := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hj]⟩

theorem below_trans {a b c : Nat} (h1 : Below a b) (h2 : Below b c) : Below a c := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [pow_add, ← Nat.div_div_eq_div_mul, hj, hi]⟩

theorem below_le {v l : Nat} (h : Below v l) : v ≤ l := by
  obtain ⟨j, rfl⟩ := h
  exact Nat.div_le_self _ _

theorem below_child {v l : Nat} (h : Below v l) (hvl : v < l) :
    Below (2 * v) l ∨ Below (2 * v + 1) l := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    have h2 : (l / 2 ^ j) / 2 = v := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hj
    rcases (show l / 2 ^ j = 2 * v ∨ l / 2 ^ j = 2 * v + 1 by omega) with hm | hm
    · exact .inl ⟨j, hm⟩
    · exact .inr ⟨j, hm⟩

theorem below_one {l : Nat} (hl : 1 ≤ l) : Below 1 l := by
  refine ⟨Nat.log 2 l, ?_⟩
  have h1 := Nat.pow_log_le_self 2 (show l ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) l
  rw [pow_succ] at h2
  have hp : 0 < 2 ^ Nat.log 2 l := by positivity
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hp).mpr (show l < 2 * 2 ^ Nat.log 2 l by omega)
    omega
  · exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

/-- The nodes on the path from a node to the root form a chain. -/
theorem below_chain {a b l : Nat} (ha : Below a l) (hb : Below b l) (hab : a ≤ b) :
    Below a b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  by_cases hij : j ≤ i
  · refine ⟨i - j, ?_⟩
    rw [← hj, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hij]
    exact hi
  · have h : l / 2 ^ j ≤ l / 2 ^ i :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    have e : a = b := by omega
    subst e
    exact below_refl a

/-- No node lies below both children of a node. -/
theorem below_sibling {v l : Nat} (hv : 1 ≤ v) (h1 : Below (2 * v) l) (h2 : Below (2 * v + 1) l) :
    False := by
  obtain ⟨j, hj⟩ := below_chain h1 h2 (by omega)
  cases j with
  | zero => simp at hj
  | succ j =>
    have h : (2 * v + 1) / 2 ^ (j + 1) ≤ (2 * v + 1) / 2 :=
      Nat.div_le_div_left (by rw [pow_succ]; have := Nat.two_pow_pos j; omega) (by norm_num)
    omega

/-! ### Winners and losers -/

/-- A strict total order on the runs below `k`. -/
structure StrictTotal (k : Nat) (B : Nat → Nat → Bool) : Prop where
  irrefl : ∀ a, a < k → B a a = false
  connex : ∀ a b, a < k → b < k → a ≠ b → B a b = !B b a
  trans : ∀ a b c, a < k → b < k → c < k → B a b = true → B b c = true → B a c = true

/-- The winner of the matches below node `v`: the run `v - k` of a leaf, and the winner of the
match between the winners below the children of an internal node. -/
def win (k : Nat) (B : Nat → Nat → Bool) (v : Nat) : Nat :=
  if 1 ≤ v ∧ v < k then
    if B (win k B (2 * v)) (win k B (2 * v + 1)) then win k B (2 * v) else win k B (2 * v + 1)
  else v - k
termination_by k - v

/-- The loser of the match between `a` and `b`. -/
def loser (B : Nat → Nat → Bool) (a b : Nat) : Nat := if B a b then b else a

variable {k : Nat} {B : Nat → Nat → Bool}

theorem win_internal {v : Nat} (h1 : 1 ≤ v) (h2 : v < k) :
    win k B v = if B (win k B (2 * v)) (win k B (2 * v + 1)) then win k B (2 * v)
      else win k B (2 * v + 1) := by
  rw [win, ite_eq_left ⟨h1, h2⟩]

theorem win_leaf {v : Nat} (h : k ≤ v) : win k B v = v - k := by
  rw [win, ite_eq_right (by omega)]

theorem win_lt (v : Nat) (h1 : 1 ≤ v) (h2 : v < 2 * k) : win k B v < k := by
  by_cases hv : v < k
  · rw [win_internal h1 hv]
    have := win_lt (2 * v) (by omega) (by omega)
    have := win_lt (2 * v + 1) (by omega) (by omega)
    split <;> assumption
  · rw [win_leaf (by omega)]
    omega
termination_by k - v

/-- The leaf of the winner below a node lies below the node. -/
theorem win_below (v : Nat) (h1 : 1 ≤ v) : Below v (k + win k B v) := by
  by_cases hv : v < k
  · rw [win_internal h1 hv]
    have i1 := win_below (2 * v) (by omega)
    have i2 := win_below (2 * v + 1) (by omega)
    have e1 := below_parent i1
    have e2 := below_parent i2
    rw [show 2 * v / 2 = v by omega] at e1
    rw [show (2 * v + 1) / 2 = v by omega] at e2
    split <;> assumption
  · rw [win_leaf (by omega), show k + (v - k) = v by omega]
    exact below_refl v
termination_by k - v

/-- No run whose leaf lies below a node beats the winner below the node. -/
theorem win_min (hB : StrictTotal k B) (v : Nat) (h1 : 1 ≤ v) :
    ∀ r, r < k → Below v (k + r) → B r (win k B v) = false := by
  intro r hr hb
  by_cases hv : v < k
  · have hlt : v < k + r := by omega
    have w1 := win_lt (k := k) (B := B) (2 * v) (by omega) (by omega)
    have w2 := win_lt (k := k) (B := B) (2 * v + 1) (by omega) (by omega)
    rw [win_internal h1 hv]
    rcases below_child hb hlt with hc | hc
    · have m1 := win_min hB (2 * v) (by omega) r hr hc
      split
      · exact m1
      · rename_i hab
        by_contra hne
        have hne' : B r (win k B (2 * v + 1)) = true := by simpa using hne
        by_cases e : win k B (2 * v) = win k B (2 * v + 1)
        · rw [e] at m1
          rw [m1] at hne'
          exact Bool.false_ne_true hne'
        · have h' : B (win k B (2 * v + 1)) (win k B (2 * v)) = true := by
            rw [hB.connex _ _ w2 w1 (Ne.symm e)]
            simpa using hab
          have := hB.trans _ _ _ hr w2 w1 hne' h'
          rw [m1] at this
          exact Bool.false_ne_true this
    · have m2 := win_min hB (2 * v + 1) (by omega) r hr hc
      split
      · rename_i hab
        by_contra hne
        have hne' : B r (win k B (2 * v)) = true := by simpa using hne
        exact Bool.false_ne_true (m2 ▸ hB.trans _ _ _ hr w1 w2 hne' hab)
      · exact m2
  · rw [win_leaf (by omega)]
    obtain ⟨j, hj⟩ := hb
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hj
      rw [← hj, Nat.add_sub_cancel_left]
      exact hB.irrefl r hr
    | succ j =>
      have : (k + r) / 2 ^ (j + 1) ≤ (k + r) / 2 :=
        Nat.div_le_div_left (by rw [pow_succ]; have := Nat.two_pow_pos j; omega) (by norm_num)
      omega
termination_by k - v

/-- The winner below a node depends only on the comparisons of the runs whose leaves lie below
the node. -/
theorem win_congr {B' : Nat → Nat → Bool} (v : Nat) (h1 : 1 ≤ v)
    (hagree : ∀ a b, a < k → b < k → Below v (k + a) → Below v (k + b) → B a b = B' a b) :
    win k B v = win k B' v := by
  by_cases hv : v < k
  · rw [win_internal h1 hv, win_internal h1 hv]
    have sub : ∀ c, c / 2 = v → ∀ a b, a < k → b < k → Below c (k + a) → Below c (k + b) →
        B a b = B' a b := fun c hc a b ha hb h1' h2' => by
      have e1 := below_parent h1'
      have e2 := below_parent h2'
      rw [hc] at e1 e2
      exact hagree a b ha hb e1 e2
    have c1 := win_congr (2 * v) (by omega)
      (sub _ (by omega))
    have c2 := win_congr (2 * v + 1) (by omega)
      (sub _ (by omega))
    have b1 := win_below (k := k) (B := B) (2 * v) (by omega)
    have b2 := win_below (k := k) (B := B) (2 * v + 1) (by omega)
    have l1 := win_lt (k := k) (B := B) (2 * v) (by omega) (by omega)
    have l2 := win_lt (k := k) (B := B) (2 * v + 1) (by omega) (by omega)
    have hcmp := hagree _ _ l1 l2
      (by have := below_parent b1; rwa [show 2 * v / 2 = v by omega] at this)
      (by have := below_parent b2; rwa [show (2 * v + 1) / 2 = v by omega] at this)
    rw [hcmp, c1, c2]
  · rw [win_leaf (by omega), win_leaf (by omega)]
termination_by k - v

/-- The overall winner: no run beats it. -/
theorem win_one_min (hB : StrictTotal k B) (hk : 1 ≤ k) (r : Nat) (hr : r < k) :
    B r (win k B 1) = false :=
  win_min hB 1 le_rfl r hr (below_one (by omega))

end Library.Sorting.FloatKeys.Tree
