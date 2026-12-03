module

public import Demos.Scheme.Refinement.EvalSimple

@[expose] public section

/-! The foundations of part R5, the numeric layer, which `NumProof` completes: the agreement of
the machine's outcome with the reference's (`Agrees`), the words of `Int64` that hold fixnums, and
the machine's argument list as a list of words (`Cells`, `Ints`).

The machine's list holds the last argument first, and each loop of `Numeric` over it is a fold
over the list's words: `fold_loop` for the folds, `all_loop` for the tests of every element, and
`chain_loop` for the chained comparisons.  The reference folds over the arguments in their order
and the machine in the reverse order, which gives one result for a right-commutative fold
(`foldl_reverse_rcomm`) and for the greatest and the least element (`foldl_max_eq`,
`foldl_min_eq`).  `gcdWord_toNat` shows that Euclid's algorithm in `Numeric.gcdWord` ends within
its fuel. -/

namespace Demos.Scheme.Refinement.NumProof

open Demos.Scheme.Machine
open Demos.Scheme.Refinement
open Demos.Scheme.Semantics (Val Fault applyNumeric numResult)
open Demos.Scheme.Semantics.Numeric (Op Result fixnum fixnumMin fixnumMax)

variable {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w n : UInt64}

/-! ## Outcomes -/

/-- The machine's status and word `r` agree with the reference's outcome, as `NumSim` states: the
status 0 and the word of the value, or the status of the fault. -/
def Agrees (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) (r : UInt64 × UInt64) :
    Except Fault Val → Prop
  | .ok v => r.1 = 0 ∧ ValRep φ h t T r.2 v
  | .error f => r.1 ≠ 0 ∧ r.1 = faultStatus f

/-- The outcome of `applyNumeric` for a result of `Semantics.Numeric.eval`. -/
def refOf : Result → Except Fault Val
  | .int n => numResult fixnum n
  | .bool b => .ok (.bool b)
  | .divideByZero => .error (.error .divideByZero)
  | .notInteger => .error (.restriction .notInteger)
  | .arity => .error (.error .arity)

/-- An integer of the fixnum range. -/
abbrev InR (z : Int) : Prop := fixnumMin ≤ z ∧ z ≤ fixnumMax

theorem agrees_bool (b : Bool) : Agrees φ h t T (0, boolV b) (.ok (.bool b)) :=
  ⟨rfl, .bool b⟩

theorem agrees_int {z : Int} (hz : InR z) : Agrees φ h t T (0, fixWord z) (refOf (.int z)) := by
  have : fixnum.representable z = true := by
    simp only [fixnum, decide_eq_true_eq]; exact hz
  simp only [refOf, numResult, this, ite_true]
  exact ⟨rfl, .int hz.1 hz.2⟩

theorem agrees_range {z : Int}
    (hz : ¬ InR z) : Agrees φ h t T (S_RESTRICTION + M_RANGE, 0) (refOf (.int z)) := by
  have : fixnum.representable z = false := by
    simp only [fixnum, decide_eq_false_iff_not]; exact hz
  simp only [refOf, numResult, this, Bool.false_eq_true, ite_false]
  exact ⟨by decide, rfl⟩

theorem agrees_divZero : Agrees φ h t T (S_ERROR + M_DIVZERO, 0) (refOf .divideByZero) :=
  ⟨by decide, rfl⟩

theorem agrees_notInt : Agrees φ h t T (S_RESTRICTION + M_NOTINT, 0) (refOf .notInteger) :=
  ⟨by decide, rfl⟩

/-! ## Words of `Int64` -/

theorem bmod64 {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : x.bmod (2 ^ 64) = x := by
  simp only [Int.bmod]; split <;> omega

theorem toInt_ofInt_of {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]; exact bmod64 h1 h2

theorem InR.toInt {z : Int} (hz : InR z) : (Int64.ofInt z).toInt = z := by
  have := hz.1; have := hz.2
  unfold fixnumMin at *; unfold fixnumMax at *
  exact toInt_ofInt_of (by omega) (by omega)

theorem InR.fixVal {z : Int} (hz : InR z) : fixVal (fixWord z) = Int64.ofInt z :=
  fixVal_fixWord hz.1 hz.2

theorem mkFix_eq (x : Int64) : mkFix x = fixWord x.toInt := by
  unfold fixWord; rw [Int64.ofInt_toInt]

theorem toInt_add {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt + b.toInt)
    (h2 : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact bmod64 h1 h2

theorem toInt_sub {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt - b.toInt)
    (h2 : a.toInt - b.toInt < 2 ^ 63) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact bmod64 h1 h2

theorem toInt_mul {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt * b.toInt)
    (h2 : a.toInt * b.toInt < 2 ^ 63) : (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]; exact bmod64 h1 h2

theorem inRange_eq (x : Int64) : Numeric.inRange x = decide (InR x.toInt) := by
  unfold Numeric.inRange
  have e1 : (-1152921504606846976 : Int64).toInt = -1152921504606846976 := by decide
  have e2 : (1152921504606846975 : Int64).toInt = 1152921504606846975 := by decide
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, e1, e2]
  exact Iff.rfl

theorem agrees_ofInt (x : Int64) : Agrees φ h t T (Numeric.ofInt x) (refOf (.int x.toInt)) := by
  unfold Numeric.ofInt
  rw [inRange_eq]
  by_cases hx : InR x.toInt
  · rw [ite_eq_left (decide_eq_true hx), mkFix_eq]; exact agrees_int hx
  · rw [ite_eq_right (by simpa using hx)]; exact agrees_range hx

/-! ## Argument lists -/

/-- The machine's list from `w`: a chain of pairs whose cars are the words `ws`, ending at
`NILV`. -/
def Cells (h : Array Slot) : UInt64 → List UInt64 → Prop
  | w, [] => w = NILV
  | w, x :: xs => isPair h w = true ∧ fa h w = x ∧ Cells h (fb h w) xs

/-- The words of an argument list of the machine, which represent its values. -/
theorem argList_cells : ∀ {w : UInt64} {vs : List Val}, ArgList φ h t T w vs →
      ∃ ws, Cells h w ws ∧ List.Forall₂ (ValRep φ h t T) ws vs
  | _, [], ha => by cases ha; exact ⟨[], rfl, .nil⟩
  | _, _ :: _, ha => by
    cases ha with
    | @cons _ i _ _ ho hk _ hv hrest =>
      obtain ⟨ws, hc, hf⟩ := argList_cells hrest
      have hi := ho.2.2.2
      have hw := ho.1
      subst hw
      refine ⟨(h[i]!).a :: ws, ⟨isPair_ref ho hk, fa_ref h (by omega), ?_⟩, .cons hv hf⟩
      rw [fb_ref h (by omega)]; exact hc

/-! ## Loops -/

/-- The fold of `f` over the words `xs` while `P` holds of the accumulator. -/
def foldWhile {β : Type} (P : β → Bool) (f : UInt64 → β → β) : β → List UInt64 → β
  | a, [] => a
  | a, x :: xs => if P a then foldWhile P f (f x a) xs else a

theorem fold_go {β : Type} {cond : UInt64 × β → Bool}
    {step : UInt64 × β → UInt64 × β} (P : β → Bool) (f : UInt64 → β → β)
    (hc : ∀ s, cond s = (P s.2 && isPair h s.1))
    (hs : ∀ s, step s = (fb h s.1, f (fa h s.1) s.2)) :
    ∀ (xs : List UInt64) (l : UInt64) (a : β) (k : Nat), Cells h l xs → xs.length ≤ k →
      (LeanExe.repeatWhile.go cond step k (l, a)).2 = foldWhile P f a xs
  | [], _, _, 0, _, _ => rfl
  | [], l, a, k + 1, hl, _ => by
    have hl : l = NILV := hl
    rw [LeanExe.repeatWhile.go, hc, hl, isPair_nil, Bool.and_false]
    rfl
  | _ :: _, _, _, 0, _, hk => by simp at hk
  | x :: xs, l, a, k + 1, ⟨hp, hx, hl⟩, hk => by
    rw [LeanExe.repeatWhile.go, hc]
    simp only [hp, Bool.and_true]
    by_cases hP : P a = true
    · rw [ite_eq_left hP, hs]
      simp only [hx, foldWhile, hP, ite_true]
      exact fold_go P f hc hs xs _ _ k hl (by simp at hk; omega)
    · simp only [hP, Bool.false_eq_true, ite_false, foldWhile]

/-- A loop of `Numeric` that walks the machine's list while `P` holds of its accumulator is the
fold `foldWhile` over the list's words. -/
theorem fold_loop {β : Type} {fuel : UInt64} {cond : UInt64 × β → Bool}
    {step : UInt64 × β → UInt64 × β} (P : β → Bool) (f : UInt64 → β → β)
    (hc : ∀ s, cond s = (P s.2 && isPair h s.1))
    (hs : ∀ s, step s = (fb h s.1, f (fa h s.1) s.2)) {xs : List UInt64} {l : UInt64}
    (hl : Cells h l xs) (hk : xs.length ≤ fuel.toNat) (a : β) :
    (LeanExe.repeatWhile fuel (l, a) cond step).2 = foldWhile P f a xs :=
  fold_go P f hc hs xs l a _ hl hk

theorem fold_loop_all {β : Type} {fuel : UInt64} {cond : UInt64 × β → Bool}
    {step : UInt64 × β → UInt64 × β} (f : UInt64 → β → β) (hc : ∀ s, cond s = isPair h s.1)
    (hs : ∀ s, step s = (fb h s.1, f (fa h s.1) s.2)) {xs : List UInt64} {l : UInt64}
    (hl : Cells h l xs) (hk : xs.length ≤ fuel.toNat) (a : β) :
    (LeanExe.repeatWhile fuel (l, a) cond step).2 = foldWhile (fun _ => true) f a xs :=
  fold_loop (fun _ => true) f (fun s => by rw [hc]; rfl) hs hl hk a

theorem foldWhile_true {β : Type} (f : UInt64 → β → β) (a : β) (x : UInt64) (xs : List UInt64) :
    foldWhile (fun _ => true) f a (x :: xs) = foldWhile (fun _ => true) f (f x a) xs := rfl

theorem foldWhile_stop {β : Type} {P : β → Bool} (f : UInt64 → β → β) {a : β} (ha : P a = false) :
    ∀ xs, foldWhile P f a xs = a
  | [] => rfl
  | _ :: _ => by simp only [foldWhile, ha, Bool.false_eq_true, ite_false]

theorem all_go {cond : UInt64 → Bool} {step : UInt64 → UInt64}
    (Q : UInt64 → Bool) (hc : ∀ l, cond l = (isPair h l && Q (fa h l)))
    (hs : ∀ l, step l = fb h l) :
    ∀ (xs : List UInt64) (l : UInt64) (k : Nat), Cells h l xs → xs.length ≤ k →
      (LeanExe.repeatWhile.go cond step k l = NILV ↔ xs.all Q = true)
  | [], _, 0, hl, _ => by simp only [LeanExe.repeatWhile.go, List.all_nil, iff_true]; exact hl
  | [], l, k + 1, hl, _ => by
    have hl : l = NILV := hl
    rw [LeanExe.repeatWhile.go, hc, hl, isPair_nil, Bool.false_and]
    simp
  | _ :: _, _, 0, _, hk => by simp at hk
  | x :: xs, l, k + 1, ⟨hp, hx, hl⟩, hk => by
    rw [LeanExe.repeatWhile.go, hc]
    simp only [hp, hx, Bool.true_and, List.all_cons, Bool.and_eq_true]
    by_cases hQ : Q x = true
    · rw [ite_eq_left hQ, hs]
      simp only [hQ, true_and]
      exact all_go Q hc hs xs _ k hl (by simp at hk; omega)
    · simp only [hQ, Bool.false_eq_true, ite_false, false_and, iff_false]
      intro he
      rw [he, isPair_nil] at hp
      exact Bool.false_ne_true hp

/-- A walk of the machine's list that stops at the first word failing `Q` reaches `NILV` exactly
when every word meets `Q`. -/
theorem all_loop {fuel : UInt64} {cond : UInt64 → Bool} {step : UInt64 → UInt64}
    (Q : UInt64 → Bool) (hc : ∀ l, cond l = (isPair h l && Q (fa h l)))
    (hs : ∀ l, step l = fb h l) {xs : List UInt64} {l : UInt64} (hl : Cells h l xs)
    (hk : xs.length ≤ fuel.toNat) :
    (LeanExe.repeatWhile fuel l cond step = NILV ↔ xs.all Q = true) :=
  all_go Q hc hs xs l _ hl hk

/-- The machine's chained comparison over the words `xs`, last argument first: `R y x` for each
word `x` and the word `y` after it. -/
def mchain (R : UInt64 → UInt64 → Bool) : List UInt64 → Bool
  | x :: y :: rest => R y x && mchain R (y :: rest)
  | _ => true

theorem chain_go {cond : UInt64 × Bool → Bool}
    {step : UInt64 × Bool → UInt64 × Bool} (R : UInt64 → UInt64 → Bool)
    (hc : ∀ s, cond s = (s.2 && isPair h s.1 && isPair h (fb h s.1)))
    (hs : ∀ s, step s = (fb h s.1, R (fa h (fb h s.1)) (fa h s.1))) :
    ∀ (xs : List UInt64) (l : UInt64) (ok : Bool) (k : Nat), Cells h l xs → xs.length ≤ k →
      (LeanExe.repeatWhile.go cond step k (l, ok)).2 = (ok && mchain R xs)
  | [], _, ok, 0, _, _ => by simp [mchain, LeanExe.repeatWhile.go]
  | _ :: _, _, _, 0, _, hk => by simp at hk
  | [], l, ok, k + 1, hl, _ => by
    have hl : l = NILV := hl
    rw [LeanExe.repeatWhile.go, hc]
    simp [hl, isPair_nil, mchain]
  | [_], l, ok, k + 1, ⟨hp, _, hl⟩, _ => by
    have hl : fb h l = NILV := hl
    rw [LeanExe.repeatWhile.go, hc]
    simp [hl, isPair_nil, mchain]
  | x :: y :: rest, l, ok, k + 1, ⟨hp, hx, hp', hy, hl⟩, hk => by
    rw [LeanExe.repeatWhile.go, hc]
    simp only [hp, hp', Bool.and_true]
    cases ok
    · simp [mchain]
    · simp only [ite_true, hs, hx, hy]
      rw [chain_go R hc hs (y :: rest) _ _ k ⟨hp', hy, hl⟩ (by simp at hk ⊢; omega)]
      simp [mchain]

/-- The loop of `Numeric.chainHolds` is `mchain` over the words of the machine's list. -/
theorem chain_loop {fuel : UInt64} {cond : UInt64 × Bool → Bool}
    {step : UInt64 × Bool → UInt64 × Bool} (R : UInt64 → UInt64 → Bool)
    (hc : ∀ s, cond s = (s.2 && isPair h s.1 && isPair h (fb h s.1)))
    (hs : ∀ s, step s = (fb h s.1, R (fa h (fb h s.1)) (fa h s.1))) {xs : List UInt64}
    {l : UInt64} (hl : Cells h l xs) (hk : xs.length ≤ fuel.toNat) :
    (LeanExe.repeatWhile fuel (l, true) cond step).2 = mchain R xs := by
  unfold LeanExe.repeatWhile
  rw [chain_go R hc hs xs l true _ hl hk, Bool.true_and]

/-! ## Conversions between words -/

theorem toUInt64_toNat {x : Int64} (hx : 0 ≤ x.toInt) : (x.toUInt64.toNat : Int) = x.toInt := by
  have h1 := BitVec.toInt_eq_toNat_cond x.toBitVec
  have h2 := x.toBitVec.isLt
  rw [Int64.toInt_toBitVec, Int64.toNat_toBitVec] at h1
  rw [Int64.toNat_toBitVec] at h2
  split at h1 <;> omega

theorem toInt64_toInt {g : UInt64} (hg : g.toNat < 2 ^ 63) : g.toInt64.toInt = g.toNat := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64,
    BitVec.toInt_eq_toNat_of_lt (by rw [UInt64.toNat_toBitVec]; omega), UInt64.toNat_toBitVec]

theorem mag_toNat {a : Int64} (h1 : -2 ^ 63 < a.toInt) :
    (Numeric.mag a).toNat = a.toInt.natAbs := by
  unfold Numeric.mag
  split
  · rename_i hn
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at hn
    have e : (0 - a).toInt = -a.toInt := by
      rw [toInt_sub] <;> simp only [Int64.toInt_zero] <;> omega
    have := toUInt64_toNat (x := 0 - a) (by omega)
    omega
  · rename_i hn
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at hn
    have := toUInt64_toNat (x := a) (by omega)
    omega

theorem beq_eq {a b : Int64} : (a == b) = decide (a.toInt = b.toInt) := by
  rw [Bool.eq_iff_iff]; simp [Int64.toInt_inj]

/-! ## Reference side -/

/-- Whether a value is an exact integer. -/
def isInt : Val → Bool
  | .int _ => true
  | _ => false

theorem ValRep.isFix_eq {x : UInt64} {v : Val} (hv : ValRep φ h t T x v) : isFix x = isInt v := by
  unfold isFix; rw [hv.class.1]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

theorem ValRep.int_inv {x : UInt64}
    {z : Int} (hv : ValRep φ h t T x (.int z)) : x = fixWord z ∧ InR z := by
  cases hv with
  | int h1 h2 => exact ⟨rfl, h1, h2⟩

theorem isFix_word (z : Int) : isFix (fixWord z) = true := by
  unfold isFix; rw [tag_fixWord]; rfl

theorem filterMap_len {f : Val → Option Int} (hf : ∀ v, (f v).isSome = isInt v) :
    ∀ args : List Val, ((args.filterMap f).length != args.length) = !args.all isInt
  | [] => rfl
  | v :: vs => by
    have ih := filterMap_len hf vs
    have hle := List.length_filterMap_le f vs
    rw [List.filterMap_cons, List.all_cons]
    cases hv : f v with
    | none =>
      have : isInt v = false := by rw [← hf v, hv]; rfl
      simp only [this, Bool.false_and, Bool.not_false, List.length_cons, bne_iff_ne, ne_eq]
      omega
    | some z =>
      have : isInt v = true := by rw [← hf v, hv]; rfl
      simp only [this, Bool.true_and, List.length_cons]
      rw [← ih]
      simp

theorem filterMap_ints {f : Val → Option Int} (hf : ∀ z, f (.int z) = some z) :
    ∀ zs : List Int, (zs.map Val.int).filterMap f = zs
  | [] => rfl
  | z :: zs => by rw [List.map_cons, List.filterMap_cons, hf, filterMap_ints hf zs]

theorem applyNumeric_pred {op : Op} (hp : op.isPredicate = true) (v : Val) :
    applyNumeric fixnum op [v] = .ok (.bool (isInt v)) := by
  unfold applyNumeric
  rw [hp]
  cases v <;> rfl

theorem applyNumeric_type {op : Op} (hp : op.isPredicate = false) {args : List Val}
    (hn : args.all isInt = false) : applyNumeric fixnum op args = .error (.error .wrongType) := by
  unfold applyNumeric
  rw [hp]
  simp only [Bool.false_eq_true, ite_false]
  rw [ite_eq_left]
  rw [filterMap_len, hn]
  · rfl
  · intro v; cases v <;> rfl

theorem applyNumeric_ints {op : Op} (hp : op.isPredicate = false) (zs : List Int) :
    applyNumeric fixnum op (zs.map Val.int) = refOf (Semantics.Numeric.eval op zs) := by
  unfold applyNumeric
  rw [hp]
  simp only [Bool.false_eq_true, ite_false]
  rw [filterMap_ints, List.length_map]
  · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases Semantics.Numeric.eval op zs <;> rfl
  · intro z; rfl

/-! ## Folds -/

theorem foldl_rcomm {α β : Type} (f : β → α → β) (hf : ∀ b x y, f (f b x) y = f (f b y) x) :
    ∀ (l : List α) (b : β) (x : α), l.foldl f (f b x) = f (l.foldl f b) x
  | [], _, _ => rfl
  | y :: l, b, x => by
    simp only [List.foldl_cons]
    rw [hf, foldl_rcomm f hf l (f b y) x]

theorem foldl_reverse_rcomm {α β : Type} (f : β → α → β)
    (hf : ∀ b x y, f (f b x) y = f (f b y) x) : ∀ (l : List α) (b : β),
    l.reverse.foldl f b = l.foldl f b
  | [], _ => rfl
  | x :: l, b => by
    rw [List.reverse_cons, List.foldl_append, foldl_reverse_rcomm f hf l b, List.foldl_cons,
      List.foldl_cons, List.foldl_nil, foldl_rcomm f hf]

theorem foldl_max_spec : ∀ (l : List Int) (a : Int),
    a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧ l.foldl max a ∈ a :: l
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec l (max a y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp] at h3 ⊢
    refine ⟨le_trans (le_max_left a y) h1, ⟨le_trans (le_max_right a y) h1, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rw [h3]; rcases max_choice a y with e | e <;> simp [e]
    · exact Or.inr (Or.inr h3)

theorem foldl_min_spec : ∀ (l : List Int) (a : Int),
    l.foldl min a ≤ a ∧ (∀ x ∈ l, l.foldl min a ≤ x) ∧ l.foldl min a ∈ a :: l
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec l (min a y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp] at h3 ⊢
    refine ⟨le_trans h1 (min_le_left a y), ⟨le_trans h1 (min_le_right a y), h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rw [h3]; rcases min_choice a y with e | e <;> simp [e]
    · exact Or.inr (Or.inr h3)

/-- Two lists with the same elements have the same greatest element. -/
theorem foldl_max_eq {a a' : Int} {l l' : List Int} (h : ∀ y, y ∈ a :: l ↔ y ∈ a' :: l') :
    l.foldl max a = l'.foldl max a' := by
  obtain ⟨h1, h2, h3⟩ := foldl_max_spec l a
  obtain ⟨h1', h2', h3'⟩ := foldl_max_spec l' a'
  have up : ∀ y ∈ a :: l, y ≤ l.foldl max a := by
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · exact h2 y hy
  have up' : ∀ y ∈ a' :: l', y ≤ l'.foldl max a' := by
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy
    · exact h1'
    · exact h2' y hy
  exact le_antisymm (up' _ ((h _).mp h3)) (up _ ((h _).mpr h3'))

/-- Two lists with the same elements have the same least element. -/
theorem foldl_min_eq {a a' : Int} {l l' : List Int} (h : ∀ y, y ∈ a :: l ↔ y ∈ a' :: l') :
    l.foldl min a = l'.foldl min a' := by
  obtain ⟨h1, h2, h3⟩ := foldl_min_spec l a
  obtain ⟨h1', h2', h3'⟩ := foldl_min_spec l' a'
  have lo : ∀ y ∈ a :: l, l.foldl min a ≤ y := by
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · exact h2 y hy
  have lo' : ∀ y ∈ a' :: l', l'.foldl min a' ≤ y := by
    intro y hy; rcases List.mem_cons.mp hy with rfl | hy
    · exact h1'
    · exact h2' y hy
  exact le_antisymm (lo _ ((h _).mpr h3')) (lo' _ ((h _).mp h3))

theorem chain_append_pair (r : Int → Int → Bool) (y x : Int) : ∀ l : List Int,
    Semantics.Numeric.chain r (l ++ [y, x]) = (Semantics.Numeric.chain r (l ++ [y]) && r y x)
  | [] => by simp [Semantics.Numeric.chain]
  | [a] => by simp [Semantics.Numeric.chain]
  | a :: b :: l => by
    have ih := chain_append_pair r y x (b :: l)
    simp only [List.cons_append] at ih ⊢
    simp only [Semantics.Numeric.chain, ih, Bool.and_assoc]

theorem mchain_map (R : UInt64 → UInt64 → Bool) (r : Int → Int → Bool)
    (hR : ∀ y x, InR y → InR x → R (fixWord y) (fixWord x) = r y x) :
    ∀ zs : List Int, (∀ z ∈ zs, InR z) →
      mchain R (zs.map fixWord) = Semantics.Numeric.chain r zs.reverse
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hz => by
    have ih := mchain_map R r hR (y :: rest) (fun z hz' => hz z (List.mem_cons_of_mem _ hz'))
    simp only [List.map_cons, mchain] at ih ⊢
    rw [ih, hR y x (hz y (by simp)) (hz x (by simp))]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [chain_append_pair, Bool.and_comm]

/-! ## Euclid's algorithm -/

theorem two_mod_lt {b c : Nat} (hc : 0 < c) (hcb : c < b) : 2 * (b % c) < b := by
  have hm := Nat.mod_lt b hc
  rcases Nat.lt_or_ge b (2 * c) with h | h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

theorem gcdWord_go : ∀ (k f : Nat) (a b : UInt64), b.toNat < 2 ^ k → 2 * k + 1 ≤ f →
    (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => s.2 != 0)
      (fun s => (s.2, s.1 % s.2)) f (a, b)).1.toNat = Nat.gcd a.toNat b.toNat
  | k, f + 1, a, b, hb, hf => by
    rw [LeanExe.repeatWhile.go]
    by_cases b0 : b = 0
    · subst b0; simp
    · have hb0 : b.toNat ≠ 0 := fun e => b0 (UInt64.toNat_inj.mp (by rw [e]; rfl))
      have hc : (b != 0) = true := by simpa using b0
      rw [ite_eq_left hc]
      dsimp only
      have hgab : Nat.gcd a.toNat b.toNat = Nat.gcd b.toNat (a % b).toNat := by
        rw [UInt64.toNat_mod, Nat.gcd_comm a.toNat, Nat.gcd_rec b.toNat, Nat.gcd_comm]
      rw [hgab]
      cases f with
      | zero =>
        have k0 : k = 0 := by omega
        subst k0
        simp only [Nat.pow_zero] at hb
        omega
      | succ f =>
        rw [LeanExe.repeatWhile.go]
        by_cases c0 : a % b = 0
        · rw [c0]; simp
        · have hc0 : (a % b).toNat ≠ 0 := fun e => c0 (UInt64.toNat_inj.mp (by rw [e]; rfl))
          have hc' : (a % b != 0) = true := by simpa using c0
          rw [ite_eq_left hc']
          dsimp only
          have hgbc : Nat.gcd b.toNat (a % b).toNat =
              Nat.gcd (a % b).toNat (b % (a % b)).toNat := by
            rw [UInt64.toNat_mod b, Nat.gcd_comm b.toNat, Nat.gcd_rec (a % b).toNat,
              Nat.gcd_comm]
          rw [hgbc]
          cases k with
          | zero => simp only [Nat.pow_zero] at hb; omega
          | succ k =>
            have hlt : (a % b).toNat < b.toNat := by
              rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by omega)
            have h2 := two_mod_lt (b := b.toNat) (c := (a % b).toNat) (by omega) hlt
            rw [← UInt64.toNat_mod] at h2
            exact gcdWord_go k f _ _ (by rw [Nat.pow_succ] at hb; omega) (by omega)
  | k, 0, _, _, _, hf => by omega

/-- Euclid's algorithm in `Numeric.gcdWord` ends within its 128 steps when the second word is below
`2^61`, since that word halves at least every two steps. -/
theorem gcdWord_toNat {a b : UInt64} (hb : b.toNat < 2 ^ 61) :
    (Numeric.gcdWord a b).toNat = Nat.gcd a.toNat b.toNat :=
  gcdWord_go 61 _ a b hb (by decide)

/-! ## Fixnums of the machine's list -/

/-- The machine's list from `w` holds the fixnums `zs`, the last argument first. -/
structure Ints (h : Array Slot) (w : UInt64) (zs : List Int) : Prop where
  cells : Cells h w (zs.map fixWord)
  range : ∀ z ∈ zs, InR z
  len : zs.length < 2 ^ 24

theorem fuel_le {α : Type} {l : List α} (hl : l.length < 2 ^ 24) :
    l.length ≤ (16777216 : UInt64).toNat := by
  rw [show (16777216 : UInt64).toNat = 2 ^ 24 from rfl]; omega

theorem Ints.fuel {zs : List Int} (hz : Ints h w zs) :
    (zs.map fixWord).length ≤ (16777216 : UInt64).toNat := by
  rw [List.length_map]; exact fuel_le hz.len

theorem allNumbers_eq {ws : List UInt64} (hc : Cells h w ws)
    (hn : ws.length < 2 ^ 24) : Numeric.allNumbers h w = ws.all isFix := by
  unfold Numeric.allNumbers
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact all_loop isFix (fun _ => rfl) (fun _ => rfl) hc (fuel_le hn)

theorem Ints.all {zs : List Int} (hz : Ints h w zs) : Numeric.allNumbers h w = true := by
  rw [allNumbers_eq hz.cells (by rw [List.length_map]; exact hz.len)]
  simp [isFix_word]

theorem Ints.one {z : Int} (hz : Ints h w [z]) : isPair h w = true ∧ fa h w = fixWord z ∧ InR z :=
  ⟨hz.cells.1, hz.cells.2.1, hz.range z (List.mem_singleton_self z)⟩

theorem Ints.two {a b : Int} (hz : Ints h w [a, b]) :
    isPair h w = true ∧ fa h w = fixWord a ∧ isPair h (fb h w) = true ∧
      fa h (fb h w) = fixWord b ∧ InR a ∧ InR b :=
  ⟨hz.cells.1, hz.cells.2.1, hz.cells.2.2.1, hz.cells.2.2.2.1, hz.range a (by simp),
    hz.range b (by simp)⟩

theorem InR.bounds {z : Int} (hz : InR z) : -1152921504606846976 ≤ z ∧ z ≤ 1152921504606846975 :=
  hz

theorem lt_ofInt {y x : Int} (hy : InR y) (hx : InR x) :
    decide (Int64.ofInt y < Int64.ofInt x) = decide (y < x) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, hy.toInt, hx.toInt]

theorem le_ofInt {y x : Int} (hy : InR y) (hx : InR x) :
    decide (Int64.ofInt y ≤ Int64.ofInt x) = decide (y ≤ x) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Int64.le_iff_toInt_le, hy.toInt, hx.toInt]

theorem beq_ofInt {y x : Int} (hy : InR y) (hx : InR x) :
    (Int64.ofInt y == Int64.ofInt x) = (y == x) := by
  rw [beq_eq, hy.toInt, hx.toInt]; rfl

theorem InR.zero : InR 0 := by decide

/-! ## Chained comparison -/

theorem chainHolds_eq {zs : List Int} (hz : Ints h w zs) (code : UInt64) (r : Int → Int → Bool)
    (hR : ∀ y x, InR y → InR x →
      (let b := Int64.ofInt x
       let a := Int64.ofInt y
       if code == N_EQ then a == b else if code == N_LT then decide (a < b)
       else if code == N_GT then decide (a > b) else if code == N_LE then decide (a ≤ b)
       else decide (a ≥ b)) = r y x) :
    Numeric.chainHolds h w code = Semantics.Numeric.chain r zs.reverse := by
  unfold Numeric.chainHolds
  rw [chain_loop (fun y x =>
      let b := fixVal x
      let a := fixVal y
      if code == N_EQ then a == b else if code == N_LT then decide (a < b)
      else if code == N_GT then decide (a > b) else if code == N_LE then decide (a ≤ b)
      else decide (a ≥ b)) (fun _ => rfl) (fun _ => rfl) hz.cells hz.fuel]
  refine mchain_map _ r (fun y x hy hx => ?_) zs hz.range
  simp only [InR.fixVal hy, InR.fixVal hx]
  exact hR y x hy hx

end Demos.Scheme.Refinement.NumProof
