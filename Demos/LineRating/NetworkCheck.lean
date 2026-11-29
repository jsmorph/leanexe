module

public import Demos.LineRating.NetworkProgram
public import Demos.LineRating.NetworkSpec

@[expose] public section

/-! The theorems about `checkWith` under a valid grid table.  `gridOf` and `boxOf` read the grid
table and the input words into the records of `Network.Spec`, a signed quantity being the integer
of an `Int64` word.  `checkWith_iff` states that the check accepts exactly when the input is valid
and every line is secure, `checkWith_overload` that a rejection for overload names the least line
that is not secure, and `checkWith_sound` that an accepted box keeps every line's DC flow within
its limit for every injection in the box. -/

namespace Demos.LineRating.Network.Words

open _root_.Demos.LineRating.Network.Spec Finset

/-- The integer of an `Int64` word. -/
def signed (w : UInt64) : ℤ := w.toInt64.toInt

/-- The grid that a table holds. -/
def gridOf (grid : Array UInt64) : Grid where
  lines := grid[1]!.toNat
  buses := grid[2]!.toNat
  ptdf l k := signed grid[3 + l * grid[2]!.toNat + k]!

/-- The box that input words hold. -/
def boxOf (grid xs : Array UInt64) : Box where
  low k := signed xs[1 + 2 * k]!
  high k := signed xs[2 + 2 * k]!
  limit l := xs[1 + 2 * grid[2]!.toNat + l]!.toNat

/-- The validity condition of a grid table: at most 16 lines and 16 buses, and PTDFs within
`2 ^ 20` ppm of zero. -/
structure GridValid (grid : Array UInt64) : Prop where
  size : grid.size = 3 + grid[1]!.toNat * grid[2]!.toNat
  version : grid[0]! = 1
  lines : grid[1]!.toNat ≤ 16
  buses : grid[2]!.toNat ≤ 16
  ptdf : ∀ i < 256, -2 ^ 20 ≤ signed grid[3 + i]! ∧ signed grid[3 + i]! ≤ 2 ^ 20

/-- The input words that the check's tests before the flows accept. -/
structure BoxValid (grid xs : Array UInt64) : Prop where
  version : xs[0]! = 1
  box : ∀ k < grid[2]!.toNat, -2 ^ 24 ≤ signed xs[1 + 2 * k]! ∧ signed xs[2 + 2 * k]! ≤ 2 ^ 24
  limits : ∀ l < grid[1]!.toNat, xs[1 + 2 * grid[2]!.toNat + l]!.toNat ≤ 2 ^ 24
  order : ∀ k < grid[2]!.toNat, signed xs[1 + 2 * k]! ≤ signed xs[2 + 2 * k]!

/-! ### Words and loops -/

theorem word_eq (xs : Array UInt64) (i : UInt64) : word xs i = xs[i.toNat]! := rfl

theorem toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega

theorem toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega

theorem bmod_small {n : ℤ} (h1 : -2 ^ 62 ≤ n) (h2 : n ≤ 2 ^ 62) : n.bmod (2 ^ 64) = n :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem toInt_add_small {a b : Int64} (h1 : -2 ^ 62 ≤ a.toInt + b.toInt)
    (h2 : a.toInt + b.toInt ≤ 2 ^ 62) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add, bmod_small h1 h2]

theorem toInt_mul_small {a b : Int64} (h1 : -2 ^ 62 ≤ a.toInt * b.toInt)
    (h2 : a.toInt * b.toInt ≤ 2 ^ 62) : (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul, bmod_small h1 h2]

/-- A word at most `2 ^ 62` is the `Int64` of its natural number. -/
theorem toInt64_small {w : UInt64} (h : w.toNat ≤ 2 ^ 62) : w.toInt64.toInt = w.toNat := by
  have : w.toInt64.toInt = w.toBitVec.toInt := rfl
  rw [this, BitVec.toInt_eq_toNat_of_lt (by simp only [UInt64.toNat_toBitVec]; omega)]
  rfl

theorem toNat_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem toNat_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem ofNat_toNat {n : ℕ} (h : n < 2 ^ 32) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h (by decide))

theorem index_toNat {a n : ℕ} (hn : n < 16) (ha : a < 16) :
    (UInt64.ofNat a + 2 * UInt64.ofNat n).toNat = a + 2 * n := by
  have c2 : (2 : UInt64).toNat = 2 := rfl
  have e : (2 * UInt64.ofNat n).toNat = 2 * n := by
    rw [toNat_mul (by rw [c2, ofNat_toNat (by omega)]; omega), c2, ofNat_toNat (by omega)]
  rw [toNat_add (by rw [e, ofNat_toNat (by omega)]; omega), e, ofNat_toNat (by omega)]

theorem loop_inv {α : Type} {n : UInt64} {init : α} {f : UInt64 → α → α}
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hs : ∀ k s, k < n.toNat → P k s → P (k + 1) (f (UInt64.ofNat k) s)) :
    P n.toNat (LeanExe.loop n init f) := by
  unfold LeanExe.loop
  suffices h : ∀ m, m ≤ n.toNat →
      P m (Nat.fold m (fun i _ s => f (UInt64.ofNat i) s) init) from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    rw [Nat.fold_succ]
    exact hs m _ (by omega) (ih (by omega))

/-- A loop from `true` whose step conjoins its state with a test returns `true` exactly when the
test holds at every index. -/
theorem loop_all {n : UInt64} (P : UInt64 → Bool) :
    LeanExe.loop n true (fun i ok => ok && P i) = true ↔
      ∀ k < n.toNat, P (UInt64.ofNat k) = true := by
  refine loop_inv (P := fun j s => (s = true ↔ ∀ k < j, P (UInt64.ofNat k) = true))
    (by simp) ?_
  intro j s _ ih
  rw [Bool.and_eq_true, ih]
  constructor
  · rintro ⟨h, hj⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact h k hk
    · exact hk ▸ hj
  · intro h
    exact ⟨fun k hk => h k (by omega), h j (by omega)⟩

/-! ### The tests -/

variable {grid xs : Array UInt64}

theorem low_eq {k : ℕ} (hk : k < 16) :
    (injLow xs (UInt64.ofNat k)).toInt = signed xs[1 + 2 * k]! := by
  have i : (1 + 2 * UInt64.ofNat k).toNat = 1 + 2 * k := index_toNat (a := 1) hk (by omega)
  show xs[(1 + 2 * UInt64.ofNat k).toNat]!.toInt64.toInt = _
  rw [i]
  rfl

theorem high_eq {k : ℕ} (hk : k < 16) :
    (injHigh xs (UInt64.ofNat k)).toInt = signed xs[2 + 2 * k]! := by
  have i : (2 + 2 * UInt64.ofNat k).toNat = 2 + 2 * k := index_toNat (a := 2) hk (by omega)
  show xs[(2 + 2 * UInt64.ofNat k).toNat]!.toInt64.toInt = _
  rw [i]
  rfl

theorem limit_eq (hg : GridValid grid) {l : ℕ} (hl : l < 16) :
    (limitOf grid xs (UInt64.ofNat l)).toNat = xs[1 + 2 * grid[2]!.toNat + l]!.toNat := by
  have hb := hg.buses
  have w2 : (word grid 2).toNat = grid[2]!.toNat := rfl
  have c1 : (1 : UInt64).toNat = 1 := rfl
  have c2 : (2 : UInt64).toNat = 2 := rfl
  have m : (2 * word grid 2).toNat = 2 * grid[2]!.toNat := by
    rw [toNat_mul (by rw [c2, w2]; omega), c2, w2]
  have s1 : (1 + 2 * word grid 2).toNat = 1 + 2 * grid[2]!.toNat := by
    rw [toNat_add (by rw [c1, m]; omega), c1, m]
  have s2 : (1 + 2 * word grid 2 + UInt64.ofNat l).toNat = 1 + 2 * grid[2]!.toNat + l := by
    rw [toNat_add (by rw [s1, ofNat_toNat (by omega)]; omega), s1, ofNat_toNat (by omega)]
  show xs[(1 + 2 * word grid 2 + UInt64.ofNat l).toNat]!.toNat = _
  rw [s2]

theorem ptdf_eq (hg : GridValid grid) {l k : ℕ} (hl : l < 16) (hk : k < 16) :
    (ptdf grid (UInt64.ofNat l) (UInt64.ofNat k)).toInt = (gridOf grid).ptdf l k := by
  have hb := hg.buses
  have hlk : l * grid[2]!.toNat ≤ 15 * 16 := Nat.mul_le_mul (by omega) hb
  have w2 : (word grid 2).toNat = grid[2]!.toNat := rfl
  have c3 : (3 : UInt64).toNat = 3 := rfl
  have m : (UInt64.ofNat l * word grid 2).toNat = l * grid[2]!.toNat := by
    rw [toNat_mul (by rw [ofNat_toNat (by omega), w2]; omega), ofNat_toNat (by omega), w2]
  have s1 : (3 + UInt64.ofNat l * word grid 2).toNat = 3 + l * grid[2]!.toNat := by
    rw [toNat_add (by rw [c3, m]; omega), c3, m]
  have s2 : (3 + UInt64.ofNat l * word grid 2 + UInt64.ofNat k).toNat =
      3 + l * grid[2]!.toNat + k := by
    rw [toNat_add (by rw [s1, ofNat_toNat (by omega)]; omega), s1, ofNat_toNat (by omega)]
  show grid[(3 + UInt64.ofNat l * word grid 2 + UInt64.ofNat k).toNat]!.toInt64.toInt = _
  rw [s2]
  rfl

theorem boxOk_iff (hg : GridValid grid) : boxOk grid xs = true ↔
    ∀ k < grid[2]!.toNat, -2 ^ 24 ≤ signed xs[1 + 2 * k]! ∧ signed xs[2 + 2 * k]! ≤ 2 ^ 24 := by
  have hb := hg.buses
  unfold boxOk
  rw [loop_all]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hk16 : k < 16 := by have : (word grid 2).toNat ≤ 16 := hb; omega
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Int64.le_iff_toInt_le,
    Int64.le_iff_toInt_le, low_eq hk16, high_eq hk16]
  simp only [show (-16777216 : Int64).toInt = -2 ^ 24 by decide,
    show (16777216 : Int64).toInt = 2 ^ 24 by decide]

theorem limitsOk_iff (hg : GridValid grid) : limitsOk grid xs = true ↔
    ∀ l < grid[1]!.toNat, xs[1 + 2 * grid[2]!.toNat + l]!.toNat ≤ 2 ^ 24 := by
  have hl := hg.lines
  unfold limitsOk
  rw [loop_all]
  refine forall_congr' fun l => imp_congr_right fun hl' => ?_
  have hl16 : l < 16 := by have : (word grid 1).toNat ≤ 16 := hl; omega
  rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, limit_eq hg hl16]
  rfl

theorem orderOk_iff (hg : GridValid grid) : orderOk grid xs = true ↔
    ∀ k < grid[2]!.toNat, signed xs[1 + 2 * k]! ≤ signed xs[2 + 2 * k]! := by
  have hb := hg.buses
  unfold orderOk
  rw [loop_all]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hk16 : k < 16 := by have : (word grid 2).toNat ≤ 16 := hb; omega
  rw [decide_eq_true_eq, Int64.le_iff_toInt_le, low_eq hk16, high_eq hk16]

/-! ### Flows -/

/-- The flows' invariant after `j` buses. -/
abbrev FlowInv (g : Grid) (b : Box) (l j : ℕ) (s : Int64 × Int64) : Prop :=
  s.1.toInt = ∑ k ∈ range j, min (g.ptdf l k * b.low k) (g.ptdf l k * b.high k) ∧
    s.2.toInt = ∑ k ∈ range j, max (g.ptdf l k * b.low k) (g.ptdf l k * b.high k) ∧
    -(j * 2 ^ 44 : ℤ) ≤ s.1.toInt ∧ s.1.toInt ≤ j * 2 ^ 44 ∧
    -(j * 2 ^ 44 : ℤ) ≤ s.2.toInt ∧ s.2.toInt ≤ j * 2 ^ 44

theorem product_bounds {a b : ℤ} (ha : -2 ^ 20 ≤ a ∧ a ≤ 2 ^ 20) (hb : -2 ^ 24 ≤ b ∧ b ≤ 2 ^ 24) :
    -2 ^ 44 ≤ a * b ∧ a * b ≤ 2 ^ 44 := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem flowRange_eq (hg : GridValid grid) (hv : BoxValid grid xs) {l : ℕ} (hl : l < 16) :
    (flowRange grid xs (UInt64.ofNat l)).1.toInt = flowLow (gridOf grid) (boxOf grid xs) l ∧
      (flowRange grid xs (UInt64.ofNat l)).2.toInt = flowHigh (gridOf grid) (boxOf grid xs) l ∧
      -2 ^ 48 ≤ (flowRange grid xs (UInt64.ofNat l)).1.toInt ∧
      (flowRange grid xs (UInt64.ofNat l)).2.toInt ≤ 2 ^ 48 := by
  have hb := hg.buses
  have key : FlowInv (gridOf grid) (boxOf grid xs) l (word grid 2).toNat
      (flowRange grid xs (UInt64.ofNat l)) := by
    unfold flowRange
    refine loop_inv (P := FlowInv (gridOf grid) (boxOf grid xs) l)
      ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ ?_
    intro j s hj ⟨h1, h2, h3, h4, h5, h6⟩
    have hj16 : j < 16 := by have : (word grid 2).toNat ≤ 16 := hb; omega
    have hjK : j < grid[2]!.toNat := hj
    have hlj : l * grid[2]!.toNat + j < 256 := by
      have : l * grid[2]!.toNat ≤ 15 * 16 := Nat.mul_le_mul (by omega) hb
      omega
    have hP := hg.ptdf (l * grid[2]!.toNat + j) hlj
    have hpe := ptdf_eq hg (l := l) (k := j) hl hj16
    have hP' : -2 ^ 20 ≤ (gridOf grid).ptdf l j ∧ (gridOf grid).ptdf l j ≤ 2 ^ 20 := by
      have e : 3 + (l * grid[2]!.toNat + j) = 3 + l * grid[2]!.toNat + j := by omega
      rw [e] at hP
      exact hP
    have hlo := hv.box j hjK
    have hor := hv.order j hjK
    have hL : -2 ^ 24 ≤ (boxOf grid xs).low j ∧ (boxOf grid xs).low j ≤ 2 ^ 24 :=
      ⟨hlo.1, le_trans hor hlo.2⟩
    have hH : -2 ^ 24 ≤ (boxOf grid xs).high j ∧ (boxOf grid xs).high j ≤ 2 ^ 24 :=
      ⟨le_trans hlo.1 hor, hlo.2⟩
    have pa := product_bounds hP' hL
    have pb := product_bounds hP' hH
    have ea : (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injLow xs (UInt64.ofNat j)).toInt =
        (gridOf grid).ptdf l j * (boxOf grid xs).low j := by
      have el : (injLow xs (UInt64.ofNat j)).toInt = (boxOf grid xs).low j := low_eq hj16
      rw [toInt_mul_small] <;> rw [hpe, el] <;> linarith [pa.1, pa.2]
    have eb : (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injHigh xs (UInt64.ofNat j)).toInt =
        (gridOf grid).ptdf l j * (boxOf grid xs).high j := by
      have eh : (injHigh xs (UInt64.ofNat j)).toInt = (boxOf grid xs).high j := high_eq hj16
      rw [toInt_mul_small] <;> rw [hpe, eh] <;> linarith [pb.1, pb.2]
    set A := (gridOf grid).ptdf l j * (boxOf grid xs).low j with hA
    set B := (gridOf grid).ptdf l j * (boxOf grid xs).high j with hB
    have hmin := toInt_min
      (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injLow xs (UInt64.ofNat j))
      (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injHigh xs (UInt64.ofNat j))
    have hmax := toInt_max
      (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injLow xs (UInt64.ofNat j))
      (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injHigh xs (UInt64.ofNat j))
    rw [ea, eb] at hmin hmax
    have mlo : -2 ^ 44 ≤ min A B := le_min pa.1 pb.1
    have mhi : min A B ≤ 2 ^ 44 := (min_le_left _ _).trans pa.2
    have Mlo : -2 ^ 44 ≤ max A B := pa.1.trans (le_max_left _ _)
    have Mhi : max A B ≤ 2 ^ 44 := max_le pa.2 pb.2
    have hjR : (j : ℤ) ≤ 15 := by exact_mod_cast (by omega : j ≤ 15)
    have s1 : (s.1 + min (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injLow xs (UInt64.ofNat j))
        (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injHigh xs (UInt64.ofNat j))).toInt =
        s.1.toInt + min A B := by
      rw [toInt_add_small] <;> rw [hmin] <;> nlinarith
    have s2 : (s.2 + max (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injLow xs (UInt64.ofNat j))
        (ptdf grid (UInt64.ofNat l) (UInt64.ofNat j) * injHigh xs (UInt64.ofNat j))).toInt =
        s.2.toInt + max A B := by
      rw [toInt_add_small] <;> rw [hmax] <;> nlinarith
    unfold FlowInv
    dsimp only
    rw [s1, s2, sum_range_succ, sum_range_succ, ← h1, ← h2]
    push_cast
    exact ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨h1, h2, h3, _, _, h6⟩ := key
  have hK : ((word grid 2).toNat : ℤ) ≤ 16 := by exact_mod_cast hb
  have hK' : ((word grid 2).toNat * 2 ^ 44 : ℤ) ≤ 2 ^ 48 := by nlinarith
  exact ⟨h1, h2, by linarith, by linarith⟩

theorem lineOk_iff (hg : GridValid grid) (hv : BoxValid grid xs) {l : ℕ}
    (hl : l < grid[1]!.toNat) :
    lineOk grid xs (UInt64.ofNat l) = true ↔ LineSecure (gridOf grid) (boxOf grid xs) l := by
  have hl16 : l < 16 := by have := hg.lines; omega
  obtain ⟨h1, h2, _, _⟩ := flowRange_eq hg hv hl16
  have hlim := hv.limits l hl
  have he := limit_eq (xs := xs) hg hl16
  have hL0 : (0 : ℤ) ≤ (xs[1 + 2 * grid[2]!.toNat + l]!.toNat : ℤ) := by positivity
  have hL1 : (xs[1 + 2 * grid[2]!.toNat + l]!.toNat : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hlim
  have c : (1000000 : Int64).toInt = 1000000 := by decide
  have hw : (limitOf grid xs (UInt64.ofNat l)).toInt64.toInt =
      xs[1 + 2 * grid[2]!.toNat + l]!.toNat := by
    rw [toInt64_small (by rw [he]; omega), he]
  have hm : ((limitOf grid xs (UInt64.ofNat l)).toInt64 * 1000000).toInt =
      xs[1 + 2 * grid[2]!.toNat + l]!.toNat * 1000000 := by
    rw [toInt_mul_small (by rw [hw, c]; nlinarith) (by rw [hw, c]; nlinarith), hw, c]
  have hn : (-((limitOf grid xs (UInt64.ofNat l)).toInt64 * 1000000)).toInt =
      -(xs[1 + 2 * grid[2]!.toNat + l]!.toNat * 1000000) := by
    rw [Int64.toInt_neg, hm, bmod_small (by nlinarith) (by nlinarith)]
  unfold lineOk LineSecure
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Int64.le_iff_toInt_le,
    Int64.le_iff_toInt_le, hn, hm, h1, h2]
  rfl

/-- The invariant of the search for the least overloaded line after `j` lines. -/
abbrev FirstInv (grid xs : Array UInt64) (j : ℕ) (f : UInt64) : Prop :=
  (f = word grid 1 ∧ ∀ l < j, lineOk grid xs (UInt64.ofNat l) = true) ∨
    (f.toNat < j ∧ lineOk grid xs f = false ∧ ∀ l < f.toNat, lineOk grid xs (UInt64.ofNat l) = true)

theorem firstOverload_spec (hg : GridValid grid) :
    (firstOverload grid xs = word grid 1 ∧
      ∀ l < grid[1]!.toNat, lineOk grid xs (UInt64.ofNat l) = true) ∨
    ((firstOverload grid xs).toNat < grid[1]!.toNat ∧
      lineOk grid xs (firstOverload grid xs) = false ∧
      ∀ l < (firstOverload grid xs).toNat, lineOk grid xs (UInt64.ofNat l) = true) := by
  have hL : (word grid 1).toNat ≤ 16 := hg.lines
  have hstep : ∀ j f, j < (word grid 1).toNat → FirstInv grid xs j f →
      FirstInv grid xs (j + 1)
        ((fun l f => if f == word grid 1 && !lineOk grid xs l then l else f)
          (UInt64.ofNat j) f) := by
    intro j f hj ih
    have hjn : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      simp only [UInt64.size]; omega)
    dsimp only
    rcases ih with ⟨hf, hall⟩ | ⟨hfj, hbad, hall⟩
    · by_cases hok : lineOk grid xs (UInt64.ofNat j) = true
      · have hc : ¬ (f == word grid 1 && !lineOk grid xs (UInt64.ofNat j)) = true := by
          simp [hok]
        rw [ite_eq_right hc]
        refine Or.inl ⟨hf, fun l hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact hall l hl
        · exact hl ▸ hok
      · have hc : (f == word grid 1 && !lineOk grid xs (UInt64.ofNat j)) = true := by
          simp [hf, hok]
        rw [ite_eq_left hc]
        exact Or.inr ⟨by omega, by simpa using hok, fun l hl => hall l (by omega)⟩
    · have hne : f ≠ word grid 1 := by
        intro h
        rw [h] at hfj
        omega
      have hc : ¬ (f == word grid 1 && !lineOk grid xs (UInt64.ofNat j)) = true := by
        simp [hne]
      rw [ite_eq_right hc]
      exact Or.inr ⟨by omega, hbad, hall⟩
  exact loop_inv (P := FirstInv grid xs) (n := word grid 1) (init := word grid 1)
    (Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) hstep

/-! ### The decision -/

theorem checkWith_valid (hg : GridValid grid)
    (h0 : ¬ (word xs 0 != 1) = true) (hr : ¬ (!(boxOk grid xs && limitsOk grid xs)) = true)
    (ho : ¬ (!orderOk grid xs) = true) : BoxValid grid xs := by
  simp at h0 hr ho
  exact ⟨by simpa [word_eq] using h0, (boxOk_iff hg).mp hr.1, (limitsOk_iff hg).mp hr.2,
    (orderOk_iff hg).mp ho⟩

/-- The check accepts exactly when the input has `1 + 2K + L` words, is valid, and keeps every
line secure. -/
theorem checkWith_iff (hg : GridValid grid) : (checkWith grid xs).status = .accepted ↔
    xs.size.toUInt64 = 1 + 2 * word grid 2 + word grid 1 ∧ BoxValid grid xs ∧
      Secure (gridOf grid) (boxOf grid xs) := by
  constructor
  · intro h
    unfold checkWith at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5
    have hv := checkWith_valid hg h2 h3 h4
    refine ⟨by simpa using h1, hv, fun l hl => ?_⟩
    have hf : firstOverload grid xs = word grid 1 := by simpa using h5
    rcases firstOverload_spec (xs := xs) hg with ⟨_, hall⟩ | ⟨hlt, _, _⟩
    · exact (lineOk_iff hg hv hl).mp (hall l hl)
    · rw [hf] at hlt
      exact absurd hlt (lt_irrefl _)
  · rintro ⟨h1, hv, hsec⟩
    have hall : ∀ l < grid[1]!.toNat, lineOk grid xs (UInt64.ofNat l) = true :=
      fun l hl => (lineOk_iff hg hv hl).mpr (hsec l hl)
    have hf : firstOverload grid xs = word grid 1 := by
      rcases firstOverload_spec (xs := xs) hg with ⟨hf, _⟩ | ⟨hlt, hbad, _⟩
      · exact hf
      · have := hall _ hlt
        rw [show UInt64.ofNat (firstOverload grid xs).toNat = firstOverload grid xs by simp] at this
        rw [this] at hbad
        exact absurd hbad (by decide)
    have h0 : word xs 0 = 1 := hv.version
    have hb : boxOk grid xs = true := (boxOk_iff hg).mpr hv.box
    have hl : limitsOk grid xs = true := (limitsOk_iff hg).mpr hv.limits
    have ho : orderOk grid xs = true := (orderOk_iff hg).mpr hv.order
    unfold checkWith
    simp [h1, h0, hb, hl, ho, hf]

/-- A rejection for overload names the least line that is not secure. -/
theorem checkWith_overload (hg : GridValid grid) (h : (checkWith grid xs).status = .overload) :
    (checkWith grid xs).line.toNat < grid[1]!.toNat ∧
      ¬ LineSecure (gridOf grid) (boxOf grid xs) (checkWith grid xs).line.toNat ∧
      ∀ l < (checkWith grid xs).line.toNat, LineSecure (gridOf grid) (boxOf grid xs) l := by
  unfold checkWith at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5
  dsimp only
  have hv := checkWith_valid hg h2 h3 h4
  rcases firstOverload_spec (xs := xs) hg with ⟨hf, _⟩ | ⟨hlt, hbad, hall⟩
  · exact absurd (by simp [hf]) h5
  · refine ⟨hlt, fun hs => ?_, fun l hl => (lineOk_iff hg hv (by omega)).mp (hall l hl)⟩
    have := (lineOk_iff hg hv hlt).mpr hs
    rw [show UInt64.ofNat (firstOverload grid xs).toNat = firstOverload grid xs by simp] at this
    rw [this] at hbad
    exact absurd hbad (by decide)

/-- An accepted box keeps every line's DC flow within its limit for every injection in the
box. -/
theorem checkWith_sound (hg : GridValid grid) (h : (checkWith grid xs).status = .accepted)
    {p : ℕ → ℝ} (hp : InBox (gridOf grid) (boxOf grid xs) p) :
    ∀ l < (gridOf grid).lines, |flow (gridOf grid) p l| ≤ (boxOf grid xs).limit l :=
  secure_flows ((checkWith_iff hg).mp h).2.2 hp

end Demos.LineRating.Network.Words
