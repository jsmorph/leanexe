module

public import Library.Numerics.Decimal.Scratch.Program
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-! The limb arithmetic on regions against `Uscale`'s.  `Holds x o a` states that the scratch `x`
holds the elements of the array `a` from position `o` on, and `Frame x y lo hi` that `y` has the
size of `x` and agrees with it outside `[lo, hi)`.  Each writing function holds the array of the
corresponding `Uscale` function, element for element, in its destination region and leaves the
rest of the scratch unchanged, and each reading function returns what the corresponding function
returns for the arrays that the regions hold.  The proofs pair the two loops step by step
(`loop_rel`), so they need no hypothesis on the values of the limbs. -/

namespace Library.Numerics.Decimal.Scratch.ScratchArith
open Library.Numerics.Arithmetic.Uscale LeanExe.Dialect Scratch

/-! ## Regions and frames -/

/-- The scratch `x` holds the elements of `a` from position `o` on. -/
def Holds (x : Array UInt64) (o : Nat) (a : Array UInt64) : Prop :=
  o + a.size ≤ x.size ∧ ∀ i, i < a.size → x[o + i]! = a[i]!

/-- `y` has the size of `x` and agrees with it outside `[lo, hi)`. -/
def Frame (x y : Array UInt64) (lo hi : Nat) : Prop :=
  y.size = x.size ∧ ∀ j, (j < lo ∨ hi ≤ j) → y[j]! = x[j]!

theorem frame_refl (x : Array UInt64) (lo hi : Nat) : Frame x x lo hi := ⟨rfl, fun _ _ => rfl⟩

theorem frame_trans {x y z : Array UInt64} {lo hi : Nat} (h1 : Frame x y lo hi)
    (h2 : Frame y z lo hi) : Frame x z lo hi :=
  ⟨h2.1.trans h1.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩

theorem frame_mono {x y : Array UInt64} {lo hi lo' hi' : Nat} (h : Frame x y lo hi)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : Frame x y lo' hi' :=
  ⟨h.1, fun j hj => h.2 j (by omega)⟩

theorem holds_frame {x y a : Array UInt64} {o lo hi : Nat} (ha : Holds x o a)
    (hf : Frame x y lo hi) (hd : o + a.size ≤ lo ∨ hi ≤ o) : Holds y o a :=
  ⟨hf.1 ▸ ha.1, fun i hi' => (hf.2 (o + i) (by omega)).trans (ha.2 i hi')⟩

theorem frame_set (x : Array UInt64) (i : Nat) (v : UInt64) {lo hi : Nat} (hl : lo ≤ i)
    (hh : i < hi) : Frame x (x.set! i v) lo hi := by
  refine ⟨by simp, fun j hj => ?_⟩
  by_cases hi' : i < x.size
  · rw [get_set x i v j hi', ite_eq_right (by omega)]
  · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi', dite_false]

theorem holds_set (x a : Array UInt64) (o i : Nat) (v : UInt64) (ha : Holds x o a)
    (hd : i < o ∨ o + a.size ≤ i) : Holds (x.set! i v) o a :=
  holds_frame ha (frame_set x i v (lo := i) (hi := i + 1) le_rfl (by omega)) (by omega)

/-- One element written at position `o`. -/
theorem holds_one (x : Array UInt64) (o : Nat) (v : UInt64) (ho : o < x.size) :
    Holds (x.set! o v) o (LeanExe.build 1 fun _ => v) := by
  refine ⟨by simp [build_size]; omega, fun i hi => ?_⟩
  rw [build_size] at hi
  obtain rfl : i = 0 := by simpa using hi
  rw [get_set x o v _ ho, ite_eq_left (by omega), build_get (by decide)]

/-! ## Words -/

theorem toNat_add_ofNat (o : UInt64) (k : Nat) (h : o.toNat + k < 2 ^ 64) :
    (o + UInt64.ofNat k).toNat = o.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  exact Nat.mod_eq_of_lt h

theorem toNat_ofNat (k : Nat) (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem toNat_add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_mul_lt (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_add3 (a b c : UInt64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  rw [toNat_add _ _ (by rw [toNat_add _ _ (by omega)]; omega), toNat_add _ _ (by omega)]

theorem size_word {a : Array UInt64} {n : UInt64} (hn : n.toNat = a.size) :
    a.size.toUInt64 = n := by
  apply UInt64.toNat_inj.mp
  rw [size_toUInt64 a (by have := n.toNat_lt; omega), hn]

/-! ## Two loops in step -/

/-- A relation between the states of two loops of the same count that each pair of steps keeps
holds at the end. -/
theorem loop_rel {α β : Type} {n : UInt64} {a : α} {b : β} {f : UInt64 → α → α}
    {g : UInt64 → β → β} (R : Nat → α → β → Prop) (h0 : R 0 a b)
    (hs : ∀ k s t, k < n.toNat → R k s t →
      R (k + 1) (f (UInt64.ofNat k) s) (g (UInt64.ofNat k) t)) :
    R n.toNat (LeanExe.loop n a f) (LeanExe.loop n b g) := by
  unfold LeanExe.loop
  suffices h : ∀ m, m ≤ n.toNat → R m (Nat.fold m (fun i _ s => f (UInt64.ofNat i) s) a)
      (Nat.fold m (fun i _ s => g (UInt64.ofNat i) s) b) from h _ le_rfl
  intro m
  induction m with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    rw [Nat.fold_succ, Nat.fold_succ]
    exact hs m _ _ (by omega) (ih (by omega))

/-! ## Reads -/

theorem limbAt_eq {x a : Array UInt64} {o n : UInt64} (ha : Holds x o.toNat a)
    (hn : n.toNat = a.size) (hw : o.toNat + a.size < 2 ^ 64) (j : UInt64) :
    limbAt x o n j = limb a j := by
  unfold limbAt limb
  rw [size_word hn]
  split
  · rename_i hj
    have hj' : j.toNat < a.size := by rw [← hn]; exact UInt64.lt_iff_toNat_lt.mp hj
    rw [toNat_add o j (by omega)]
    exact ha.2 _ hj'
  · rfl

theorem leAt_eq {x a b : Array UInt64} {oa na ob nb : UInt64} (ha : Holds x oa.toNat a)
    (hb : Holds x ob.toNat b) (hna : na.toNat = a.size) (hnb : nb.toNat = b.size)
    (hwa : oa.toNat + a.size < 2 ^ 64) (hwb : ob.toNat + b.size < 2 ^ 64) :
    leAt x oa na ob nb = le a b := by
  have hA := limbAt_eq ha hna hwa
  have hB := limbAt_eq hb hnb hwb
  simp only [leAt, le, cmpStepAt, cmpStep, hA, hB, size_word hna, size_word hnb]

theorem bitLenAt_eq {x a : Array UInt64} {o n : UInt64} (ha : Holds x o.toNat a)
    (hn : n.toNat = a.size) (hw : o.toNat + a.size < 2 ^ 64) :
    bitLenAt x o n = bitLen a := by
  unfold bitLenAt bitLen
  rw [size_word hn]
  apply loop_congr
  intro k hk s
  rw [toNat_add_ofNat o k (by omega), toNat_ofNat k (by omega),
    ha.2 k (by rw [← hn]; exact hk)]

/-! ## Writes -/

/-- A loop that writes `f i` at `pos + i` for each `i` below `n` holds the build of `f`. -/
theorem loop_set_spec (x : Array UInt64) (pos n : UInt64) (f : UInt64 → UInt64)
    (hcap : pos.toNat + n.toNat ≤ x.size) (hw : pos.toNat + n.toNat < 2 ^ 64) :
    Holds (LeanExe.loop n x fun i x => x.set! (pos + i).toNat (f i)) pos.toNat
        (LeanExe.build n f) ∧
      Frame x (LeanExe.loop n x fun i x => x.set! (pos + i).toNat (f i)) pos.toNat
        (pos.toNat + n.toNat) := by
  have h := loop_induction (n := n) (init := x)
    (f := fun i x => x.set! (pos + i).toNat (f i))
    (fun k y => Frame x y pos.toNat (pos.toNat + k) ∧
      ∀ i, i < k → y[pos.toNat + i]! = f (UInt64.ofNat i))
    ⟨frame_refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k y hk ⟨hf, hv⟩ => by
      have hsz : pos.toNat + k < y.size := by rw [hf.1]; omega
      rw [toNat_add_ofNat pos k (by omega)]
      refine ⟨frame_trans (frame_mono hf le_rfl (by omega))
        (frame_set y _ _ (by omega) (by omega)), fun i hi => ?_⟩
      rw [get_set y _ _ _ hsz]
      by_cases hik : i = k
      · rw [ite_eq_left (by omega), hik]
      · rw [ite_eq_right (by omega)]; exact hv i (by omega))
  refine ⟨⟨by rw [build_size, h.1.1]; exact hcap, fun i hi => ?_⟩, h.1⟩
  rw [build_size] at hi
  rw [h.2 i hi, build_get hi]

theorem mulSmallTo_spec (x a : Array UInt64) (so n dst m c : UInt64)
    (ha : Holds x so.toNat a) (hn : n.toNat = a.size)
    (hal : dst.toNat ≤ so.toNat ∨ so.toNat + a.size ≤ dst.toNat)
    (hcap : dst.toNat + a.size + 1 ≤ x.size) (hw : dst.toNat + a.size + 1 < 2 ^ 63)
    (hw' : so.toNat + a.size < 2 ^ 63) :
    Holds (mulSmallTo x so n dst m c) dst.toNat (mulSmall a m c) ∧
      (mulSmall a m c).size = a.size + 1 ∧
      Frame x (mulSmallTo x so n dst m c) dst.toNat (dst.toNat + a.size + 1) := by
  unfold mulSmallTo mulSmall
  rw [size_word hn]
  have h := loop_rel (n := n) (a := (LeanExe.build 0 fun _ => (0 : UInt64), c)) (b := (x, c))
    (f := fun i (s : Array UInt64 × UInt64) =>
      ((s.1.push ((a[i.toNat]! * m + s.2) &&& 0xFFFFFFFF)), (a[i.toNat]! * m + s.2) >>> 32))
    (g := fun i (s : Array UInt64 × UInt64) =>
      (s.1.set! (dst + i).toNat ((s.1[(so + i).toNat]! * m + s.2) &&& 0xFFFFFFFF),
        (s.1[(so + i).toNat]! * m + s.2) >>> 32))
    (fun k (s t : Array UInt64 × UInt64) => s.1.size = k ∧ t.2 = s.2 ∧
      Frame x t.1 dst.toNat (dst.toNat + k) ∧ ∀ i, i < k → t.1[dst.toNat + i]! = s.1[i]!)
    ⟨by simp [build_size], rfl, frame_refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k s t hk ⟨h1, h2, hf, hv⟩ => by
      rw [hn] at hk
      have hsz : dst.toNat + k < t.1.size := by rw [hf.1]; omega
      have hread : t.1[(so + UInt64.ofNat k).toNat]! = a[(UInt64.ofNat k).toNat]! := by
        rw [toNat_add_ofNat so k (by omega), toNat_ofNat k (by omega),
          hf.2 _ (by omega), ha.2 k hk]
      dsimp only
      rw [hread, h2, toNat_add_ofNat dst k (by omega)]
      refine ⟨by simp [h1], rfl, frame_trans (frame_mono hf le_rfl (by omega))
        (frame_set _ _ _ (by omega) (by omega)), fun i hi => ?_⟩
      rw [get_set _ _ _ _ hsz]
      by_cases hik : i = k
      · rw [ite_eq_left (by omega), hik, ← h1, push_get_size]
      · rw [ite_eq_right (by omega), hv i (by omega), push_get_lt _ _ (by omega)])
  generalize LeanExe.loop _ _ _ = s at h
  generalize LeanExe.loop _ _ _ = t at h
  obtain ⟨h1, h2, hf, hv⟩ := h
  rw [hn] at h1 hf hv
  have hsz : dst.toNat + a.size < t.1.size := by rw [hf.1]; omega
  dsimp only
  rw [toNat_add dst n (by omega), hn, h2]
  refine ⟨⟨by simp [h1, hf.1]; omega, fun i hi => ?_⟩, by simp [h1],
    frame_trans (frame_mono hf le_rfl (by omega)) (frame_set _ _ _ (by omega) (by omega))⟩
  simp only [Array.size_push, h1] at hi
  rw [get_set _ _ _ _ hsz]
  by_cases hik : i = a.size
  · rw [ite_eq_left (by omega), hik, ← h1, push_get_size]
  · rw [ite_eq_right (by omega), hv i (by omega), push_get_lt _ _ (by omega)]

theorem shr5 (k : UInt64) : (k >>> 5).toNat = k.toNat / 32 := by
  rw [UInt64.toNat_shiftRight, show (5 : UInt64).toNat % 64 = 5 from rfl, Nat.shiftRight_eq_div_pow]

theorem shlTo_spec (x a : Array UInt64) (so n dst k : UInt64)
    (ha : Holds x so.toNat a) (hn : n.toNat = a.size)
    (hap : so.toNat + a.size ≤ dst.toNat ∨ dst.toNat + a.size + 1 + k.toNat / 32 ≤ so.toNat)
    (hcap : dst.toNat + a.size + 1 + k.toNat / 32 ≤ x.size)
    (hw : dst.toNat + a.size + 1 + k.toNat / 32 < 2 ^ 62) (hw' : so.toNat + a.size < 2 ^ 62) :
    Holds (shlTo x so n dst k) dst.toNat (shl a k) ∧
      (shl a k).size = a.size + 1 + k.toNat / 32 ∧
      Frame x (shlTo x so n dst k) dst.toNat (dst.toNat + a.size + 1 + k.toNat / 32) := by
  have hq := shr5 k
  have hd' : (dst + (k >>> 5)).toNat = dst.toNat + k.toNat / 32 := by
    rw [toNat_add _ _ (by omega), hq]
  obtain ⟨h1, h2, h3⟩ := mulSmallTo_spec x a so n (dst + (k >>> 5))
    ((1 : UInt64) <<< (k &&& 31)) 0 ha hn (by rw [hd']; omega) (by rw [hd']; omega)
    (by rw [hd']; omega) (by omega)
  rw [hd'] at h1 h3
  unfold shlTo shl
  dsimp only
  generalize mulSmallTo x so n (dst + (k >>> 5)) ((1 : UInt64) <<< (k &&& 31)) 0 = y at h1 h3
  generalize mulSmall a ((1 : UInt64) <<< (k &&& 31)) 0 = b at h1 h2
  obtain ⟨h4, h5⟩ := loop_set_spec y dst (k >>> 5) (fun _ => 0) (by rw [hq, h3.1]; omega)
    (by rw [hq]; omega)
  generalize LeanExe.loop (k >>> 5) y (fun i x => x.set! (dst + i).toNat 0) = z at h4 h5
  rw [hq] at h5
  have hN : (b.size.toUInt64 + (k >>> 5)).toNat = b.size + k.toNat / 32 := by
    rw [toNat_add _ _ (by rw [size_toUInt64 b (by omega), hq]; omega), size_toUInt64 b (by omega),
      hq]
  refine ⟨⟨by rw [build_size, hN, h5.1, h3.1]; omega, fun i hi => ?_⟩, by rw [build_size, hN, h2],
    frame_trans (frame_mono h3 (by omega) (by omega)) (frame_mono h5 le_rfl (by omega))⟩
  rw [build_size, hN] at hi
  rw [build_get (by rw [hN]; exact hi)]
  by_cases hik : i < k.toNat / 32
  · rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat i (by omega), hq]; exact hik)]
    have := h4.2 i (by rw [build_size, hq]; exact hik)
    rw [this, build_get (by rw [hq]; exact hik)]
  · rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, toNat_ofNat i (by omega), hq]; exact hik)]
    rw [h5.2 _ (by omega)]
    have := h1.2 (i - k.toNat / 32) (by omega)
    rw [show dst.toNat + k.toNat / 32 + (i - k.toNat / 32) = dst.toNat + i by omega] at this
    rw [this, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, toNat_ofNat i (by omega), hq]; omega),
      toNat_ofNat i (by omega), hq]

theorem subAt_spec (x a b : Array UInt64) (oa na ob nb : UInt64)
    (ha : Holds x oa.toNat a) (hb : Holds x ob.toNat b) (hna : na.toNat = a.size)
    (hnb : nb.toNat = b.size) (hd : oa.toNat + a.size ≤ ob.toNat ∨ ob.toNat + b.size ≤ oa.toNat)
    (hw : oa.toNat + a.size < 2 ^ 62) (hw' : ob.toNat + b.size < 2 ^ 62) :
    Holds (subAt x oa na ob nb) oa.toNat (sub a b) ∧ (sub a b).size = a.size ∧
      Frame x (subAt x oa na ob nb) oa.toNat (oa.toNat + a.size) := by
  have hax := ha.1
  unfold subAt sub
  rw [size_word hna]
  have h := loop_rel (n := na) (a := (LeanExe.build 0 fun _ => (0 : UInt64), (0 : UInt64)))
    (b := (x, (0 : UInt64)))
    (f := fun i (s : Array UInt64 × UInt64) =>
      (s.1.push ((a[i.toNat]! + 0x100000000 - limb b i - s.2) &&& 0xFFFFFFFF),
        (1 : UInt64) - ((a[i.toNat]! + 0x100000000 - limb b i - s.2) >>> 32)))
    (g := fun i (s : Array UInt64 × UInt64) =>
      (s.1.set! (oa + i).toNat
        ((s.1[(oa + i).toNat]! + 0x100000000 - limbAt s.1 ob nb i - s.2) &&& 0xFFFFFFFF),
        (1 : UInt64) - ((s.1[(oa + i).toNat]! + 0x100000000 - limbAt s.1 ob nb i - s.2) >>> 32)))
    (fun k (s t : Array UInt64 × UInt64) => s.1.size = k ∧ t.2 = s.2 ∧
      Frame x t.1 oa.toNat (oa.toNat + k) ∧ ∀ i, i < k → t.1[oa.toNat + i]! = s.1[i]!)
    ⟨by simp [build_size], rfl, frame_refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k s t hk ⟨h1, h2, hf, hv⟩ => by
      rw [hna] at hk
      have hsz : oa.toNat + k < t.1.size := by rw [hf.1]; omega
      have hread : t.1[(oa + UInt64.ofNat k).toNat]! = a[(UInt64.ofNat k).toNat]! := by
        rw [toNat_add_ofNat oa k (by omega), toNat_ofNat k (by omega),
          hf.2 _ (by omega), ha.2 k hk]
      have hlimb : limbAt t.1 ob nb (UInt64.ofNat k) = limb b (UInt64.ofNat k) :=
        limbAt_eq (holds_frame hb hf (by omega)) hnb (by omega) _
      dsimp only
      rw [hread, hlimb, h2, toNat_add_ofNat oa k (by omega)]
      refine ⟨by simp [h1], rfl, frame_trans (frame_mono hf le_rfl (by omega))
        (frame_set _ _ _ (by omega) (by omega)), fun i hi => ?_⟩
      rw [get_set _ _ _ _ hsz]
      by_cases hik : i = k
      · rw [ite_eq_left (by omega), hik, ← h1, push_get_size]
      · rw [ite_eq_right (by omega), hv i (by omega), push_get_lt _ _ (by omega)])
  generalize LeanExe.loop _ _ _ = s at h
  generalize LeanExe.loop _ _ _ = t at h
  obtain ⟨h1, _, hf, hv⟩ := h
  rw [hna] at h1 hf hv
  exact ⟨⟨by rw [h1, hf.1]; exact ha.1, fun i hi => by rw [h1] at hi; exact hv i hi⟩, h1, hf⟩

theorem mulPow10At_spec (x a : Array UInt64) (o n k : UInt64) (ha : Holds x o.toNat a)
    (hn : n.toNat = a.size) (hcap : o.toNat + a.size + k.toNat / 9 + 1 ≤ x.size)
    (hw : o.toNat + a.size + k.toNat / 9 + 1 < 2 ^ 62) :
    Holds (mulPow10At x o n k) o.toNat (mulPow10 a k) ∧
      (mulPow10 a k).size = a.size + k.toNat / 9 + 1 ∧
      Frame x (mulPow10At x o n k) o.toNat (o.toNat + a.size + k.toNat / 9 + 1) := by
  have hk9 : (k / 9).toNat = k.toNat / 9 := UInt64.toNat_div k 9
  unfold mulPow10At mulPow10
  have h := loop_rel (n := k / 9) (a := a) (b := x) (f := fun _ a => mulSmall a 1000000000 0)
    (g := fun i x => mulSmallTo x o (n + i) o 1000000000 0)
    (fun i (acc y : Array UInt64) => Holds y o.toNat acc ∧ acc.size = a.size + i ∧
      Frame x y o.toNat (o.toNat + a.size + i))
    ⟨ha, rfl, frame_refl _ _ _⟩
    (fun i acc y hi ⟨h1, h2, h3⟩ => by
      rw [hk9] at hi
      obtain ⟨g1, g2, g3⟩ := mulSmallTo_spec y acc o (n + UInt64.ofNat i) o 1000000000 0 h1
        (by rw [toNat_add_ofNat n i (by omega), hn, h2]) (Or.inl le_rfl)
        (by rw [h3.1, h2]; omega) (by omega) (by omega)
      exact ⟨g1, by omega, frame_trans (frame_mono h3 le_rfl (by omega))
        (frame_mono g3 le_rfl (by omega))⟩)
  generalize LeanExe.loop (k / 9) a _ = acc at h
  generalize LeanExe.loop (k / 9) x _ = y at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [hk9] at h2 h3
  obtain ⟨g1, g2, g3⟩ := mulSmallTo_spec y acc o (n + k / 9) o (pow10Word (k % 9)) 0 h1
    (by rw [toNat_add n (k / 9) (by omega), hn, hk9, h2]) (Or.inl le_rfl)
    (by rw [h3.1, h2]; omega) (by omega) (by omega)
  exact ⟨g1, by omega, frame_trans (frame_mono h3 le_rfl (by omega))
    (frame_mono g3 le_rfl (by omega))⟩

/-! ## Division and scaled quotients in the regions -/

theorem RA_toNat : RA.toNat = 0 := rfl
theorem RB_toNat : RB.toNat = 264 := rfl
theorem RN_toNat : RN.toNat = 392 := rfl
theorem RD_toNat : RD.toNat = 720 := rfl
theorem RT_toNat : RT.toNat = 936 := rfl
theorem RX_toNat : RX.toNat = 1160 := rfl
theorem SIZE_toNat : SIZE.toNat = 1208 := rfl

theorem divStepAt_spec (x d r : Array UInt64) (q nd nr j : UInt64)
    (hd : Holds x 720 d) (hr : Holds x 392 r) (hnd : nd.toNat = d.size)
    (hnr : nr.toNat = r.size) (hj : j.toNat < 64) (hdd : d.size ≤ 216) (hrc : r.size ≤ 328)
    (hx : 1208 ≤ x.size) :
    (divStepAt nd nr j (q, x)).1 = (divStep d j (q, r)).1 ∧
      Holds (divStepAt nd nr j (q, x)).2 392 (divStep d j (q, r)).2 ∧
      (divStep d j (q, r)).2.size = r.size ∧ Holds (divStepAt nd nr j (q, x)).2 720 d ∧
      (divStepAt nd nr j (q, x)).2.size = x.size := by
  obtain ⟨t1, t2, t3⟩ := shlTo_spec x d RD nd RT j (by rw [RD_toNat]; exact hd) hnd
    (by rw [RD_toNat, RT_toNat]; omega) (by rw [RT_toNat]; omega) (by rw [RT_toNat]; omega)
    (by rw [RD_toNat]; omega)
  rw [RT_toNat] at t1 t3
  unfold divStepAt divStep
  dsimp only
  generalize shlTo x RD nd RT j = y at t1 t3
  generalize shl d j = t at t1 t2
  have hr1 : Holds y 392 r := holds_frame hr t3 (by omega)
  have hd1 : Holds y 720 d := holds_frame hd t3 (by omega)
  have hnt : (nd + (1 : UInt64) + (j >>> 5)).toNat = t.size := by
    rw [toNat_add _ _ (by rw [toNat_add _ _ (by simp; omega), shr5]; simp; omega),
      toNat_add _ _ (by simp; omega), hnd, shr5, t2]; simp
  rw [leAt_eq (by rw [RT_toNat]; exact t1) (by rw [RN_toNat]; exact hr1) hnt hnr
    (by rw [RT_toNat]; omega) (by rw [RN_toNat]; omega)]
  by_cases hc : le t r = true
  · simp only [hc, ↓reduceIte]
    obtain ⟨u1, u2, u3⟩ := subAt_spec y r t RN nr RT (nd + (1 : UInt64) + (j >>> 5))
      (by rw [RN_toNat]; exact hr1) (by rw [RT_toNat]; exact t1) hnr hnt
      (by rw [RN_toNat, RT_toNat]; omega) (by rw [RN_toNat]; omega) (by rw [RT_toNat]; omega)
    rw [RN_toNat] at u1 u3
    exact ⟨trivial, u1, u2, holds_frame hd1 u3 (by omega), by rw [u3.1, t3.1]⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hr1, trivial, hd1, t3.1⟩

theorem divBitsAt_spec (x d r : Array UInt64) (nd nr bits : UInt64)
    (hd : Holds x 720 d) (hr : Holds x 392 r) (hnd : nd.toNat = d.size)
    (hnr : nr.toNat = r.size) (hb : bits.toNat ≤ 64) (hdd : d.size ≤ 216) (hrc : r.size ≤ 328)
    (hx : 1208 ≤ x.size) :
    (divBitsAt nd nr bits x).1 = (divBits r d bits).1 ∧
      Holds (divBitsAt nd nr bits x).2 392 (divBits r d bits).2 ∧
      (divBits r d bits).2.size = r.size ∧ (divBitsAt nd nr bits x).2.size = x.size := by
  unfold divBitsAt divBits
  have h := loop_rel (n := bits) (a := ((0 : UInt64), r)) (b := ((0 : UInt64), x))
    (f := fun i s => divStep d (bits - 1 - i) s) (g := fun i s => divStepAt nd nr (bits - 1 - i) s)
    (fun _ (s t : UInt64 × Array UInt64) => t.1 = s.1 ∧ Holds t.2 392 s.2 ∧ s.2.size = r.size ∧
      Holds t.2 720 d ∧ t.2.size = x.size)
    ⟨rfl, hr, rfl, hd, rfl⟩
    (fun k s t hk ⟨h1, h2, h3, h4, h5⟩ => by
      obtain ⟨q, y⟩ := t
      obtain ⟨q', r'⟩ := s
      dsimp only at h1 h2 h3 h4 h5 ⊢
      subst h1
      have hj : (bits - 1 - UInt64.ofNat k).toNat < 64 := by
        have h1b : (1 : UInt64) ≤ bits := by rw [UInt64.le_iff_toNat_le]; simp; omega
        rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, toNat_ofNat k (by omega), UInt64.toNat_sub_of_le _ _ h1b]
          simp; omega), UInt64.toNat_sub_of_le _ _ h1b]
        simp; omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := divStepAt_spec y d r' q nd nr (bits - 1 - UInt64.ofNat k) h4 h2
        hnd (by rw [hnr, h3]) hj hdd (by omega) (by omega)
      exact ⟨g1, g2, by rw [g3, h3], g4, by rw [g5, h5]⟩)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem scaledQuotAt_spec (x n d : Array UInt64) (na nb sn sd bits : UInt64)
    (hn : Holds x 0 n) (hd : Holds x 264 d) (hna : na.toNat = n.size) (hnb : nb.toNat = d.size)
    (hcn : n.size + 1 + sn.toNat / 32 ≤ 328) (hcd : d.size + 1 + sd.toNat / 32 ≤ 216)
    (hsa : n.size ≤ 264) (hsb : d.size ≤ 128) (hbits : bits.toNat ≤ 64) (hx : 1208 ≤ x.size) :
    (scaledQuotAt x na nb sn sd bits).1 = scaledQuot n d sn sd bits ∧
      (scaledQuotAt x na nb sn sd bits).2.size = x.size := by
  obtain ⟨s1, s2, s3⟩ := shlTo_spec x n RA na RN sn (by rw [RA_toNat]; exact hn) hna
    (by rw [RA_toNat, RN_toNat]; omega) (by rw [RN_toNat]; omega) (by rw [RN_toNat]; omega)
    (by rw [RA_toNat]; omega)
  rw [RN_toNat] at s1 s3
  unfold scaledQuotAt scaledQuot
  dsimp only
  generalize shlTo x RA na RN sn = y at s1 s3
  generalize shl n sn = n' at s1 s2
  have hd1 : Holds y 264 d := holds_frame hd s3 (by omega)
  obtain ⟨t1, t2, t3⟩ := shlTo_spec y d RB nb RD sd (by rw [RB_toNat]; exact hd1) hnb
    (by rw [RB_toNat, RD_toNat]; omega) (by rw [RD_toNat, s3.1]; omega) (by rw [RD_toNat]; omega)
    (by rw [RB_toNat]; omega)
  rw [RD_toNat] at t1 t3
  generalize shlTo y RB nb RD sd = z at t1 t3
  generalize shl d sd = d' at t1 t2
  have hn1 : Holds z 392 n' := holds_frame s1 t3 (by omega)
  have hnr : (na + (1 : UInt64) + (sn >>> 5)).toNat = n'.size := by
    rw [toNat_add _ _ (by rw [toNat_add _ _ (by simp; omega), shr5]; simp; omega),
      toNat_add _ _ (by simp; omega), hna, shr5, s2]; simp
  have hnd : (nb + (1 : UInt64) + (sd >>> 5)).toNat = d'.size := by
    rw [toNat_add _ _ (by rw [toNat_add _ _ (by simp; omega), shr5]; simp; omega),
      toNat_add _ _ (by simp; omega), hnb, shr5, t2]; simp
  obtain ⟨u1, u2, u3, u4⟩ := divBitsAt_spec z d' n' _ _ bits t1 hn1 hnd hnr hbits (by omega)
    (by omega) (by rw [t3.1, s3.1]; exact hx)
  generalize divBitsAt _ _ bits z = w at u1 u2 u4
  generalize divBits n' d' bits = r at u1 u2 u3
  rw [bitLenAt_eq (by rw [RN_toNat]; exact u2) (by rw [hnr, u3]) (by rw [RN_toNat]; omega), u1]
  exact ⟨rfl, by rw [u4, t3.1, s3.1]⟩

/-! ## Bounds on bit lengths -/

theorem wordBits_le (x : UInt64) : (wordBits x).toNat ≤ 64 := by
  unfold wordBits
  have h := loop_induction (n := 64) (init := (0 : UInt64))
    (f := fun i n => if x >>> i != 0 then i + 1 else n) (fun k (s : UInt64) => s.toNat ≤ k)
    (by simp) (fun k s hk hs => by
      rw [show (64 : UInt64).toNat = 64 from rfl] at hk
      split
      · rw [toNat_add _ _ (by rw [toNat_ofNat k (by omega)]; simp; omega), toNat_ofNat k (by omega)]
        simp
      · omega)
  simpa using h

theorem bitLen_le (a : Array UInt64) (hs : a.size < 2 ^ 32) :
    (bitLen a).toNat ≤ 32 * a.size + 32 := by
  unfold bitLen
  have h := loop_induction (n := a.size.toUInt64) (init := (0 : UInt64))
    (f := fun i s => if a[i.toNat]! != 0 then 32 * i + wordBits a[i.toNat]! else s)
    (fun k (s : UInt64) => s.toNat ≤ 32 * k + 32)
    (by simp) (fun k s hk hs' => by
      rw [size_toUInt64 a (by omega)] at hk
      split
      · rw [toNat_ofNat k (by omega)]
        have hw := wordBits_le (a[k]!)
        have hm : (32 * UInt64.ofNat k).toNat = 32 * k := by
          rw [UInt64.toNat_mul, toNat_ofNat k (by omega), show (32 : UInt64).toNat = 32 from rfl]
          omega
        rw [toNat_add _ _ (by omega), hm]
        omega
      · omega)
  rw [size_toUInt64 a (by omega)] at h
  exact h

end Library.Numerics.Decimal.Scratch.ScratchArith
