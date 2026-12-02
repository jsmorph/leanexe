module

public import TestSupport.RV32.IntSumSpec

@[expose] public section

/-!
The parser of the ESP32-C3 board's integer-sum program against its specification: `feed_correct`
states that `feed` over the bytes of any list of lines without line feeds, fewer than 2^64 of
them, each line followed by a line feed, gives the verdict, count, and sum of `specRun` at each
line's end and ends at the start of a line with the count and sum of `specFinal`.

The proof takes one line at a time.  `Inv` relates the bytes at a line's start to the parser
after them, `inv_snoc` shows that a byte other than a line feed preserves `Inv`, and `inv_lf`
derives the verdict, count, and sum at the line feed from `Inv`.  `feed_lines` inducts on the
lines from a count `c` and a sum below 64, for fewer than 2^64 - `c` lines.
-/

namespace TestSupport.RV32.IntSum

/-- The count and sum after the lines `ls` from `cs`. -/
def specFinal (cs : Nat × Nat) : List (List UInt8) → Nat × Nat
  | [] => cs
  | l :: ls => specFinal (specLine cs l).1 ls

/-! ## Bytes -/

/-- The parser after the byte `b`, without `feed`'s output. -/
private def step (a : Acc) (b : UInt8) : Acc := (feed a b.toUInt64).1

private theorem toUInt64_eq_iff (b : UInt8) (n : UInt64) :
    b.toUInt64 = n ↔ b.toNat = n.toNat := by
  rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64]

private theorem digit_toUInt64 (b : UInt8) :
    (48 ≤ b.toUInt64 && b.toUInt64 ≤ 57) = isDigit b := by
  simp [isDigit, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le]

private theorem isDigit_iff (b : UInt8) : isDigit b = true ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simp [isDigit, UInt8.le_iff_toNat_le]

private theorem toNat_ne {b n : UInt8} (h : b ≠ n) : b.toNat ≠ n.toNat :=
  fun e => h (UInt8.toNat_inj.mp e)

private theorem feed_snd (a : Acc) (b : UInt8) (hb : b ≠ 10) : (feed a b.toUInt64).2 = 0 := by
  have h10 : b.toNat ≠ 10 := toNat_ne hb
  unfold feed
  simp [toUInt64_eq_iff, h10]
  repeat' split
  all_goals rfl

private theorem step_pending (a : Acc) (b : UInt8) (hb : b ≠ 10) (hcr : a.cr = 1) :
    step a b = { a with ph := 3, cr := 0 } := by
  have h10 : b.toNat ≠ 10 := toNat_ne hb
  simp [step, feed, toUInt64_eq_iff, h10, hcr]

private theorem step_cr (a : Acc) (hcr : a.cr = 0) : step a 13 = { a with cr := 1 } := by
  simp [step, feed, hcr]

private theorem step_dead (a : Acc) (b : UInt8) (hb : b ≠ 10) (h13 : b ≠ 13) (hcr : a.cr = 0)
    (hph : a.ph = 3) : step a b = a := by
  have h10 : b.toNat ≠ 10 := toNat_ne hb
  have h13 : b.toNat ≠ 13 := toNat_ne h13
  simp [step, feed, toUInt64_eq_iff, h10, h13, hcr, hph]

private theorem step_minus_start (a : Acc) (hcr : a.cr = 0) (hph : a.ph = 0) :
    step a 45 = { a with ph := 1, neg := 1 } := by
  simp [step, feed, hcr, hph]

private theorem step_minus_late (a : Acc) (hcr : a.cr = 0) (h0 : a.ph ≠ 0) (h3 : a.ph ≠ 3) :
    step a 45 = { a with ph := 3 } := by
  simp [step, feed, hcr, h0, h3]

private theorem step_digit (a : Acc) (b : UInt8) (hd : isDigit b = true) (hcr : a.cr = 0)
    (h3 : a.ph ≠ 3) :
    step a b = { a with ph := 2, val := if a.val * 10 + (b.toUInt64 - 48) < 64 then
      a.val * 10 + (b.toUInt64 - 48) else 64 } := by
  have hb := (isDigit_iff b).mp hd
  have h10 : b.toNat ≠ 10 := by omega
  have h13 : b.toNat ≠ 13 := by omega
  have h45 : b.toNat ≠ 45 := by omega
  simp [step, feed, toUInt64_eq_iff, digit_toUInt64, hd, hcr, h3, h10, h13, h45]

private theorem step_other (a : Acc) (b : UInt8) (hd : isDigit b = false) (hb : b ≠ 10)
    (h13 : b ≠ 13) (h45 : b ≠ 45) (hcr : a.cr = 0) (h3 : a.ph ≠ 3) :
    step a b = { a with ph := 3 } := by
  have h10 : b.toNat ≠ 10 := toNat_ne hb
  have h13 : b.toNat ≠ 13 := toNat_ne h13
  have h45 : b.toNat ≠ 45 := toNat_ne h45
  simp [step, feed, toUInt64_eq_iff, digit_toUInt64, hd, hcr, h3, h10, h13, h45]

/-! ## Lines -/

private theorem stripCR_append (p r : List UInt8) (hr : r ≠ []) :
    stripCR (p ++ r) = p ++ stripCR r := by
  unfold stripCR
  rw [List.getLast?_append, List.dropLast_append_of_ne_nil hr]
  cases h : r.getLast? with
  | none => simp at h; exact absurd h hr
  | some x => by_cases hx : x = 13 <;> simp [hx]

private theorem stripCR_cons (p : List UInt8) (x : UInt8) (r : List UInt8)
    (h : x ≠ 13 ∨ r ≠ []) : ∃ r', stripCR (p ++ x :: r) = p ++ x :: r' := by
  cases r with
  | nil =>
    have hx : x ≠ 13 := by simpa using h
    exact ⟨[], by simp [stripCR, hx]⟩
  | cons y r =>
    refine ⟨stripCR (y :: r), ?_⟩
    rw [show p ++ x :: y :: r = (p ++ [x]) ++ (y :: r) by simp, stripCR_append _ _ (by simp)]
    simp

private theorem stripCR_of_not_mem {q : List UInt8} (h : (13 : UInt8) ∉ q) : stripCR q = q := by
  unfold stripCR
  split
  · rename_i hl
    exact absurd (List.mem_of_getLast? hl) h
  · rfl

private theorem stripCR_concat (q : List UInt8) : stripCR (q ++ [13]) = q := by
  simp [stripCR]

/-- A line holds no integer if its bytes without the final carriage return include a byte that
is neither a digit nor a minus sign at the start. -/
private theorem parseLine_none {l u v : List UInt8} {x : UInt8} (h : stripCR l = u ++ x :: v)
    (hx : isDigit x = false) (hu : x ≠ 45 ∨ u ≠ []) : parseLine l = none := by
  unfold parseLine
  rw [h]
  split
  · rename_i ds heq
    cases u with
    | nil =>
      simp at heq
      simp [heq.1] at hu
    | cons y u =>
      simp at heq
      obtain ⟨-, rfl⟩ := heq
      simp [hx]
  · simp [hx]

private theorem parseLine_nil {l : List UInt8} (h : stripCR l = []) : parseLine l = none := by
  simp [parseLine, h]

private theorem parseLine_minus {l : List UInt8} (h : stripCR l = [45]) :
    parseLine l = none := by
  simp [parseLine, h]

private theorem parseLine_digits {l ds : List UInt8} (h : stripCR l = ds) (hne : ds ≠ [])
    (hd : ds.all isDigit = true) : parseLine l = some (digitsVal ds : Int) := by
  unfold parseLine
  rw [h]
  split
  · simp [isDigit] at hd
  · simp [hne, hd]

private theorem parseLine_neg {l ds : List UInt8} (h : stripCR l = 45 :: ds) (hne : ds ≠ [])
    (hd : ds.all isDigit = true) : parseLine l = some (-(digitsVal ds : Int)) := by
  simp [parseLine, h, hne, hd]

private theorem clip_natCast (n : Nat) : clip n = min 63 n := by
  unfold clip
  split
  · omega
  · split <;> omega

private theorem clip_neg (n : Nat) : clip (-(n : Int)) = 0 := by
  unfold clip
  split
  · rfl
  · split <;> omega

private theorem clip_le (n : Int) : clip n ≤ 63 := by
  unfold clip
  split
  · omega
  · split <;> omega

/-- No bytes after `u ++ [x]` make a line that holds an integer, if `x` is neither a digit, a
carriage return, nor a minus sign at the line's start. -/
private theorem dead_snoc {u : List UInt8} {x : UInt8} (hx : isDigit x = false)
    (hu : x ≠ 45 ∨ u ≠ []) (h13 : x ≠ 13) (r : List UInt8) :
    parseLine (u ++ [x] ++ r) = none := by
  obtain ⟨r', h'⟩ := stripCR_cons u x r (Or.inl h13)
  rw [List.append_assoc, List.singleton_append]
  exact parseLine_none h' hx hu

/-! ## Invariant -/

/-- `feed`'s update of `val` at the digit `b` keeps `val` equal to the digits' value up to 64. -/
private theorem val_digit (v : UInt64) (ds : List UInt8) (b : UInt8)
    (hv : v.toNat = min 64 (digitsVal ds)) (hd : isDigit b = true) :
    (if v * 10 + (b.toUInt64 - 48) < 64 then v * 10 + (b.toUInt64 - 48) else 64).toNat =
      min 64 (digitsVal (ds ++ [b])) := by
  have hb := (isDigit_iff b).mp hd
  have hdv : digitsVal (ds ++ [b]) = 10 * digitsVal ds + (b.toNat - 48) := by
    simp [digitsVal, List.foldl_append]
  have h48 : (48 : UInt64) ≤ b.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
    simpa using hb.1
  have hw : (v * 10 + (b.toUInt64 - 48)).toNat = v.toNat * 10 + (b.toNat - 48) := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ h48, UInt8.toNat_toUInt64]
    simp
    omega
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rw [hdv]
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, hw, h64] at h
    rw [hw]
    omega
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, hw, h64] at h
    rw [h64]
    omega

/-- The parser's fields `ph`, `neg`, and `val` after the bytes `q` of a line that more bytes can
make an integer: no bytes, a minus sign, or an optional minus sign and one or more digits. -/
private def Live (q : List UInt8) (ph neg val : UInt64) : Prop :=
  ph = 0 ∧ neg = 0 ∧ val = 0 ∧ q = [] ∨
  ph = 1 ∧ neg = 1 ∧ val = 0 ∧ q = [45] ∨
  ph = 2 ∧ ∃ ds, ds ≠ [] ∧ ds.all isDigit = true ∧ val.toNat = min 64 (digitsVal ds) ∧
    (neg = 0 ∧ q = ds ∨ neg = 1 ∧ q = 45 :: ds)

private theorem live_ph {q : List UInt8} {ph neg val : UInt64} (h : Live q ph neg val) :
    ph ≠ 3 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

private theorem live_not_mem {q : List UInt8} {ph neg val : UInt64} (h : Live q ph neg val) :
    (13 : UInt8) ∉ q := by
  have hds : ∀ ds : List UInt8, ds.all isDigit = true → (13 : UInt8) ∉ ds := fun ds hd h13 => by
    have := List.all_eq_true.mp hd 13 h13
    simp [isDigit] at this
  rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, ds, -, hd, -, ⟨-, hq⟩ | ⟨-, hq⟩⟩
  · simp
  · simp
  · exact hq ▸ hds ds hd
  · rw [hq]
    simpa using hds ds hd

/-- The bytes `p` at a line's start and the parser `a` after them, from the count and sum `c`,
`s`: more bytes can make `p` an integer, or `p` is such bytes and a carriage return, or no bytes
after `p` make an integer. -/
private def Inv (c s : UInt64) (p : List UInt8) (a : Acc) : Prop :=
  a.count = c ∧ a.sum = s ∧
    (a.cr = 0 ∧ Live p a.ph a.neg a.val ∨
     a.cr = 1 ∧ (∃ q, p = q ++ [13] ∧ Live q a.ph a.neg a.val) ∨
     a.ph = 3 ∧ (a.cr = 0 ∨ a.cr = 1) ∧ ∀ r, parseLine (p ++ r) = none)

private theorem inv_snoc {c s : UInt64} {p : List UInt8} {a : Acc} (h : Inv c s p a)
    {b : UInt8} (hb : b ≠ 10) : Inv c s (p ++ [b]) (step a b) := by
  obtain ⟨hc, hs, ⟨hcr, hl⟩ | ⟨hcr, q, rfl, hl⟩ | ⟨hph, hcr, hd⟩⟩ := h
  · by_cases h13 : b = 13
    · subst h13
      rw [step_cr a hcr]
      exact ⟨hc, hs, Or.inr (Or.inl ⟨rfl, p, rfl, hl⟩)⟩
    by_cases h45 : b = 45
    · subst h45
      rcases hl with ⟨h0, hn, hv, rfl⟩ | ⟨h1, hn, hv, rfl⟩ | ⟨h2, ds, hne, hall, hv, hq⟩
      · rw [step_minus_start a hcr h0]
        exact ⟨hc, hs, Or.inl ⟨hcr, Or.inr (Or.inl ⟨rfl, rfl, hv, rfl⟩)⟩⟩
      · rw [step_minus_late a hcr (by simp [h1]) (by simp [h1])]
        exact ⟨hc, hs, Or.inr (Or.inr ⟨rfl, Or.inl hcr,
          dead_snoc (by decide) (Or.inr (by simp)) (by decide)⟩)⟩
      · rw [step_minus_late a hcr (by simp [h2]) (by simp [h2])]
        have hp : p ≠ [] := by rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hne]
        exact ⟨hc, hs, Or.inr (Or.inr ⟨rfl, Or.inl hcr,
          dead_snoc (by decide) (Or.inr hp) (by decide)⟩)⟩
    by_cases hd : isDigit b = true
    · rw [step_digit a b hd hcr (live_ph hl)]
      refine ⟨hc, hs, Or.inl ⟨hcr, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩⟩
      rcases hl with ⟨h0, hn, hv, rfl⟩ | ⟨h1, hn, hv, rfl⟩ | ⟨h2, ds, hne, hall, hv, hq⟩
      · refine ⟨[b], by simp, by simp [hd], ?_, Or.inl ⟨hn, rfl⟩⟩
        exact val_digit a.val [] b (by simp [hv, digitsVal]) hd
      · refine ⟨[b], by simp, by simp [hd], ?_, Or.inr ⟨hn, rfl⟩⟩
        exact val_digit a.val [] b (by simp [hv, digitsVal]) hd
      · refine ⟨ds ++ [b], by simp, by simp [hall, hd], val_digit a.val ds b hv hd, ?_⟩
        rcases hq with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
        · exact Or.inl ⟨hn, rfl⟩
        · exact Or.inr ⟨hn, rfl⟩
    · have hd : isDigit b = false := by simpa using hd
      rw [step_other a b hd hb h13 h45 hcr (live_ph hl)]
      exact ⟨hc, hs, Or.inr (Or.inr ⟨rfl, Or.inl hcr, dead_snoc hd (Or.inl h45) h13⟩)⟩
  · rw [step_pending a b hb hcr]
    refine ⟨hc, hs, Or.inr (Or.inr ⟨rfl, Or.inl rfl, fun r => ?_⟩)⟩
    obtain ⟨r', h'⟩ := stripCR_cons q 13 (b :: r) (Or.inr (by simp))
    rw [show q ++ [13] ++ [b] ++ r = q ++ 13 :: b :: r by simp]
    exact parseLine_none h' (by decide) (Or.inl (by decide))
  · have hd' : ∀ r, parseLine ((p ++ [b]) ++ r) = none := fun r => by simpa using hd (b :: r)
    rcases hcr with hcr | hcr
    · by_cases h13 : b = 13
      · subst h13
        rw [step_cr a hcr]
        exact ⟨hc, hs, Or.inr (Or.inr ⟨hph, Or.inr rfl, hd'⟩)⟩
      · rw [step_dead a b hb h13 hcr hph]
        exact ⟨hc, hs, Or.inr (Or.inr ⟨hph, Or.inl hcr, hd'⟩)⟩
    · rw [step_pending a b hb hcr]
      exact ⟨hc, hs, Or.inr (Or.inr ⟨rfl, Or.inl rfl, hd'⟩)⟩

private theorem inv_foldl {c s : UInt64} :
    ∀ (q p : List UInt8) (a : Acc), (10 : UInt8) ∉ q → Inv c s p a →
      Inv c s (p ++ q) (q.foldl step a)
  | [], p, a, _, h => by simpa using h
  | b :: q, p, a, hq, h => by
    have := inv_foldl q (p ++ [b]) (step a b) (fun e => hq (List.mem_cons_of_mem _ e))
      (inv_snoc h (fun e => hq (e ▸ List.mem_cons_self)))
    simpa using this

/-! ## Line feeds -/

/-- The parser and `feed`'s output at the line feed of a line whose integer is `n?`, from the
count and sum `c`, `s`. -/
private def endLine (c s : UInt64) : Option Int → Acc × UInt64
  | some n => (Acc.start (c + 1) ((s + UInt64.ofNat (clip n)) % 64), 1)
  | none => (Acc.start c s, 2)

private theorem sat_clip (v : UInt64) (n : Nat) (hv : v.toNat = min 64 n) :
    (if v < 64 then v else 63) = UInt64.ofNat (clip n) := by
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rw [clip_natCast]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat']
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, h64] at h
    omega
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, h64] at h
    show 63 = _
    omega

private theorem live_lf {q l : List UInt8} {a : Acc} (h : Live q a.ph a.neg a.val)
    (hl : stripCR l = q) : feed a 10 = endLine a.count a.sum (parseLine l) := by
  rcases h with ⟨h0, hn, hv, rfl⟩ | ⟨h1, hn, hv, rfl⟩ |
    ⟨h2, ds, hne, hall, hv, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
  · rw [parseLine_nil hl]
    simp [feed, endLine, h0]
  · rw [parseLine_minus hl]
    simp [feed, endLine, h1]
  · rw [parseLine_digits hl hne hall]
    simp [feed, endLine, h2, hn, sat_clip a.val _ hv]
  · rw [parseLine_neg hl hne hall]
    simp [feed, endLine, h2, hn, clip_neg]

private theorem inv_lf {c s : UInt64} {l : List UInt8} {a : Acc} (h : Inv c s l a) :
    feed a 10 = endLine c s (parseLine l) := by
  obtain ⟨rfl, rfl, ⟨-, hl⟩ | ⟨-, q, rfl, hl⟩ | ⟨hph, -, hd⟩⟩ := h
  · exact live_lf hl (stripCR_of_not_mem (live_not_mem hl))
  · exact live_lf hl (stripCR_concat q)
  · have := hd []
    simp at this
    rw [this]
    simp [feed, endLine, hph]

/-! ## Lists of lines -/

private theorem feedAll_cons (a : Acc) (b : UInt8) (bs : List UInt8) :
    feedAll a (b :: bs) =
      ((feedAll (feed a b.toUInt64).1 bs).1,
        if (feed a b.toUInt64).2 == 0 then (feedAll (feed a b.toUInt64).1 bs).2
        else ((feed a b.toUInt64).2 == 1, (feed a b.toUInt64).1.count.toNat,
          (feed a b.toUInt64).1.sum.toNat) :: (feedAll (feed a b.toUInt64).1 bs).2) := rfl

private theorem feedAll_append (a : Acc) (x y : List UInt8) :
    feedAll a (x ++ y) =
      ((feedAll (feedAll a x).1 y).1, (feedAll a x).2 ++ (feedAll (feedAll a x).1 y).2) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append, feedAll_cons, ih]
    split <;> simp

private theorem feedAll_no_lf (a : Acc) (l r : List UInt8) (hl : (10 : UInt8) ∉ l) :
    feedAll a (l ++ r) = feedAll (l.foldl step a) r := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hb : b ≠ 10 := fun e => hl (e ▸ List.mem_cons_self)
    rw [List.cons_append, feedAll_cons, feed_snd a b hb, List.foldl_cons,
      ih _ (fun e => hl (List.mem_cons_of_mem _ e))]
    rfl

private theorem feedAll_line (c s : UInt64) (l : List UInt8) (hl : (10 : UInt8) ∉ l) :
    feedAll (Acc.start c s) (l ++ [10]) =
      ((endLine c s (parseLine l)).1,
        [((endLine c s (parseLine l)).2 == 1, (endLine c s (parseLine l)).1.count.toNat,
          (endLine c s (parseLine l)).1.sum.toNat)]) := by
  have h0 : Inv c s [] (Acc.start c s) := ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  have hi : Inv c s l (l.foldl step (Acc.start c s)) := by
    simpa using inv_foldl l [] (Acc.start c s) hl h0
  rw [feedAll_no_lf _ _ _ hl, feedAll_cons, show (10 : UInt8).toUInt64 = 10 from rfl, inv_lf hi]
  cases parseLine l <;> rfl

private theorem specLine_le (c s : Nat) (l : List UInt8) (hs : s < 64) :
    (specLine (c, s) l).1.1 ≤ c + 1 ∧ (specLine (c, s) l).1.2 < 64 := by
  unfold specLine
  split
  · simp
    omega
  · simp
    omega

private theorem feedAll_line_nat (c s : Nat) (l : List UInt8) (hl : (10 : UInt8) ∉ l)
    (hc : c + 1 < 2 ^ 64) (hs : s < 64) :
    feedAll (Acc.start (UInt64.ofNat c) (UInt64.ofNat s)) (l ++ [10]) =
      (Acc.start (UInt64.ofNat (specLine (c, s) l).1.1) (UInt64.ofNat (specLine (c, s) l).1.2),
        [((specLine (c, s) l).2, (specLine (c, s) l).1.1, (specLine (c, s) l).1.2)]) := by
  have hc' : (UInt64.ofNat c).toNat = c := by rw [UInt64.toNat_ofNat']; omega
  have hs' : (UInt64.ofNat s).toNat = s := by rw [UInt64.toNat_ofNat']; omega
  rw [feedAll_line _ _ _ hl]
  unfold specLine
  split
  · rename_i n hn
    rw [hn]
    have := clip_le n
    have h1 : UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, hc', UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
    have h2 : (UInt64.ofNat s + UInt64.ofNat (clip n)) % 64 =
        UInt64.ofNat ((s + clip n) % 64) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_add, hs', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (64 : UInt64).toNat = 64 from rfl]
      omega
    have e1 : (UInt64.ofNat (c + 1)).toNat = c + 1 := by rw [UInt64.toNat_ofNat']; omega
    have e2 : (UInt64.ofNat ((s + clip n) % 64)).toNat = (s + clip n) % 64 := by
      rw [UInt64.toNat_ofNat']
      omega
    simp only [endLine, h1, h2, Acc.start, e1, e2]
    rfl
  · rename_i hn
    rw [hn]
    simp only [endLine, Acc.start, hc', hs']
    rfl

/-- `feed_correct` from the count `c` and sum `s`, for fewer than 2^64 - `c` lines and `s` below
64. -/
private theorem feed_lines (ls : List (List UInt8)) (hl : ∀ l ∈ ls, (10 : UInt8) ∉ l)
    (c s : Nat) (hc : c + ls.length < 2 ^ 64) (hs : s < 64) :
    feedAll (Acc.start (UInt64.ofNat c) (UInt64.ofNat s)) (ls.flatMap (· ++ [10])) =
      (Acc.start (UInt64.ofNat (specFinal (c, s) ls).1) (UInt64.ofNat (specFinal (c, s) ls).2),
        specRun (c, s) ls) := by
  induction ls generalizing c s with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.length_cons] at hc
    obtain ⟨hc', hs'⟩ := specLine_le c s l hs
    rw [List.flatMap_cons, feedAll_append,
      feedAll_line_nat c s l (hl l List.mem_cons_self) (by omega) hs,
      ih (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) _ _ (by omega) hs']
    rfl

theorem feed_correct (ls : List (List UInt8)) (hl : ∀ l ∈ ls, (10 : UInt8) ∉ l)
    (hn : ls.length < 2 ^ 64) :
    feedAll (Acc.start 0 0) (ls.flatMap (· ++ [10])) =
      (Acc.start (UInt64.ofNat (specFinal (0, 0) ls).1) (UInt64.ofNat (specFinal (0, 0) ls).2),
        specRun (0, 0) ls) :=
  feed_lines ls hl 0 0 (by omega) (by decide)

#print axioms feed_correct

end TestSupport.RV32.IntSum
