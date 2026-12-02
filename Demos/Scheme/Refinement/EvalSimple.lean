module

public import Demos.Scheme.Refinement.EvalApply

@[expose] public section

/-! The standard procedures of `applySimple` that read their arguments and allocate nothing
(§6.1 to §6.3, §6.4, §6.8): the predicates, `eq?` and `eqv?`, `car`, `cdr`, and their
compositions, `list?`, `length`, `list-ref`, `memq`, `memv`, `assq`, and `assv`.  `apply_simple`
reduces the call of such a procedure to its rule, after the check of its arity. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## The call -/

/-- The words of the last argument and of the one before it, as `applySimple` reads them. -/
def argRest (m : Machine) : UInt64 := if isPair m.heap m.args then fb m.heap m.args else NILV
def argX (m : Machine) : UInt64 := if isPair m.heap m.args then fa m.heap m.args else NILV
def argY (m : Machine) : UInt64 :=
  if isPair m.heap (argRest m) then fa m.heap (argRest m) else NILV

theorem argX_one {φ : LocMap} {t : Nat} {T : TopRel} {m : Machine} {v : Val}
    (ha : ArgList φ m.heap t T m.args [v]) : ValRep φ m.heap t T (argX m) v := by
  obtain ⟨p, hp, hp61, hv, hpair, _⟩ := ha.one_inv
  unfold argX; rw [hpair, if_pos rfl, hp, fa_ref _ hp61]; exact hv

theorem args_two {φ : LocMap} {t : Nat} {T : TopRel} {m : Machine} {a b : Val}
    (ha : ArgList φ m.heap t T m.args [b, a]) :
    ValRep φ m.heap t T (argX m) b ∧ ValRep φ m.heap t T (argY m) a := by
  obtain ⟨p, q, hp, hp61, hb, hq, hq61, ha', hpair, hpair', _⟩ := ha.two_inv
  have hr : argRest m = ref q := by unfold argRest; rw [hpair, if_pos rfl, hp, fb_ref _ hp61, hq]
  refine ⟨?_, ?_⟩
  · unfold argX; rw [hpair, if_pos rfl, hp, fa_ref _ hp61]; exact hb
  · unfold argY; rw [hr, hpair', if_pos rfl, fa_ref _ hq61]; exact ha'

/-- The configuration after the rule of a standard procedure of `applySimple`. -/
def simpleRes (p : Prim) (args : List Val) (k : List Frame) (s : State) : Config :=
  match Demos.Scheme.Semantics.applySimple Demos.Scheme.Semantics.Numeric.fixnum p args s with
  | .ok (v, s') => .ret v k s'
  | .error f => .fault f

theorem applyPrim_ref {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hf : isFamily p = false) (h1 : p ≠ .apply) (h2 : p ≠ .callcc) (h3 : p ≠ .map)
    (h4 : p ≠ .forEach) :
    Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum p args k s =
      simpleRes p args k s := by
  cases p <;> first | rfl | exact absurd rfl ‹_› | simp [isFamily] at hf

/-- A call of a standard procedure of `applySimple`: the check of its arity, then its rule. -/
theorem apply_simple (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {p : Prim} {args : List Val} {k : List Frame} {s : State} (hf : isFamily p = false)
    (h1 : p ≠ .apply) (h2 : p ≠ .callcc) (h3 : p ≠ .map) (h4 : p ≠ .forEach)
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim p)) args k s))
    (hsim : p.arity.accepts args.length = true →
      StepEnd pc T φ m (applySimple m (primCodeOf p)) (.apply (.proc tag (.prim p)) args k s)
        (simpleRes p args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.prim p)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.prim p)) args k s)) := by
  obtain ⟨hmode, hfv, _, hn, hlen, _, he⟩ := hc
  obtain ⟨c, hv, hpr, _⟩ := hfv.prim_inv
  have hcode := (hpr.code hf).1
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode, applyStep_prim hpr.lt hv]
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply (.proc tag (.prim p)) args k s) =
      if p.arity.accepts args.length then
        Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum p args k s
      else .fault (.error .arity) := rfl
  rw [href]
  by_cases hacc : p.arity.accepts args.length = true
  · rw [if_pos hacc, applyPrim_simple hpr hf hn hlen hacc h1 h2 h3 h4, applyPrim_ref hf h1 h2 h3 h4,
      hcode]
    exact hsim hacc
  · rw [if_neg hacc, applyPrim_arity hpr hf hn hlen (by simpa using hacc)]
    exact stepEnd_error he .arity 0 (fun _ h => nomatch h)

/-! ## Values of the arguments -/

theorem beq_comm' {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem eqv_comm : ∀ a b : Val, Demos.Scheme.Semantics.eqv a b = Demos.Scheme.Semantics.eqv b a := by
  intro a b
  cases a <;> cases b <;> simp only [Demos.Scheme.Semantics.eqv, beq_comm']

theorem bool_test_of_tag {x g : UInt64} (hx : x &&& 7 = g) (hg : g ≠ 2) :
    (x == FALSE || x == TRUE) = false := by
  have e1 : x ≠ FALSE := fun e => hg (by rw [← hx, e]; decide)
  have e2 : x ≠ TRUE := fun e => hg (by rw [← hx, e]; decide)
  simp [e1, e2]

def isBoolVal (v : Val) : Bool := match v with | .bool _ => true | _ => false
def isVecVal (v : Val) : Bool := match v with | .vec .. => true | _ => false

/-- `#f` and `#t` are the words of the booleans alone. -/
theorem ValRep.isBool {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    (w == FALSE || w == TRUE) = isBoolVal v := by
  have hc := hv.class
  cases hv with
  | bool b => cases b <;> rfl
  | nil => rfl
  | unspecified => rfl
  | undefined => rfl
  | eof => rfl
  | _ => exact bool_test_of_tag hc.1 (by simp only [valTag]; decide)

theorem ValRep.isVector {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    isKind h w K_VECTOR = isVecVal v := by
  unfold isKind; rw [hv.kindAt]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

/-! ## Predicates -/

theorem simple_one {args : List Val} {p : Prim} (hp : p.arity = .exact 1)
    (hacc : p.arity.accepts args.length = true) : ∃ v, args = [v] := by
  rw [hp] at hacc
  match args, hacc with
  | [v], _ => exact ⟨v, rfl⟩

theorem simple_two {args : List Val} {p : Prim} (hp : p.arity = .exact 2)
    (hacc : p.arity.accepts args.length = true) : ∃ a b, args = [a, b] := by
  rw [hp] at hacc
  match args, hacc with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- The predicates and `eq?` and `eqv?` (§6.1 to §6.3, §6.4, §6.8) return a boolean without
touching the arena. -/
theorem simple_pred {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .not ∨ p = .isBoolean ∨ p = .eq ∨ p = .eqv ∨ p = .isPair ∨ p = .isNull ∨
      p = .isProcedure ∨ p = .isVector)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (argX m == FALSE))) c
      (.ret (.bool (Demos.Scheme.Semantics.isFalse v)) k s)
    rw [hx.eq_false]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (argX m == FALSE || argX m == TRUE))) c
      (.ret (.bool (isBoolVal v)) k s)
    rw [hx.isBool]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨a, b, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    show StepEnd pc T φ m (returnVal m (boolV (argX m == argY m))) c
      (.ret (.bool (Demos.Scheme.Semantics.eqv a b)) k s)
    rw [hx.eqv he.map he.syms hy, eqv_comm]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨a, b, rfl⟩ := simple_two rfl hacc
    obtain ⟨hx, hy⟩ := args_two ha
    show StepEnd pc T φ m (returnVal m (boolV (argX m == argY m))) c
      (.ret (.bool (Demos.Scheme.Semantics.eqv a b)) k s)
    rw [hx.eqv he.map he.syms hy, eqv_comm]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (isPair m.heap (argX m)))) c
      (.ret (.bool (Demos.Scheme.Semantics.isPairVal v)) k s)
    rw [hx.isPair]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (argX m == NILV))) c
      (.ret (.bool (Demos.Scheme.Semantics.isNilVal v)) k s)
    rw [hx.eq_nil]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (Demos.Scheme.Machine.isProcedure m.heap (argX m))))
      c (.ret (.bool (Demos.Scheme.Semantics.isProc v)) k s)
    rw [hx.isProcedure]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    show StepEnd pc T φ m (returnVal m (boolV (isKind m.heap (argX m) K_VECTOR))) c
      (.ret (.bool (isVecVal v)) k s)
    rw [hx.isVector]; exact stepEnd_ret hk he (.bool _)

/-! ## Pairs and lists -/

/-- `car` and `cdr` (§6.3) return a field of a pair, and signal an error of type on any other
value. -/
theorem simple_carCdr {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .car ∨ p = .cdr) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  have hcar : ∀ (v : Val) (b : Bool), ValRep φ m.heap m.top.toNat T (argX m) v →
      StepEnd pc T φ m (if isPair m.heap (argX m) then
          returnVal m (if b then fa m.heap (argX m) else fb m.heap (argX m))
        else runError m M_TYPE 0) c
        (simpleRes (if b then .car else .cdr) [v] k s) := by
    intro v b hx
    rw [hx.isPair]
    cases v with
    | pair a d mu =>
      obtain ⟨q, hq, _, hq61, hva, hvd⟩ := hx.pair_parts he.store rfl
      simp only [Demos.Scheme.Semantics.isPairVal, ite_true]
      cases b
      · rw [hq, fb_ref _ hq61]; exact stepEnd_ret hk he hvd
      · rw [hq, fa_ref _ hq61]; exact stepEnd_ret hk he hva
    | proc _ q => cases b <;> exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | _ => cases b <;> exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  rcases hp with rfl | rfl
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    exact hcar v true (argX_one ha)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    exact hcar v false (argX_one ha)

theorem fixVal_fixWord {k : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ k)
    (h2 : k ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) : fixVal (fixWord k) = Int64.ofInt k := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_ofInt]
  unfold fixVal fixWord mkFix
  show ((Int64.ofInt k <<< 3).toUInt64.toInt64 >>> 3).toBitVec.toInt = _
  rw [Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64, Int64.toBitVec_toUInt64,
    Int64.toBitVec_shiftLeft]
  have h3 : (3 : Int64).toBitVec.smod 64 = 3#64 := by decide
  rw [h3, BitVec.shiftLeft_eq']
  unfold BitVec.sshiftRight'
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_shiftLeft, Int.shiftRight_eq_div_pow]
  simp only [Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin at h1
  unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2
  simp only [Int.bmod, Int64.size, Nat.shiftLeft_eq, show (3#64).toNat = 3 from rfl]
  have hm : 0 ≤ k % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have e : (((k % ((2 ^ 64 : Nat) : Int)).toNat * 2 ^ 3 : Nat) : Int) =
      (k % ((2 ^ 64 : Nat) : Int)) * 8 := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hm]; rfl
  rw [e]
  split_ifs <;> omega

/-- The word that the machine makes of a count is the fixnum of the count. -/
theorem mkFix_count (n : Nat) :
    mkFix (UInt64.ofNat n).toInt64 = fixWord (n : Int) := by
  unfold fixWord
  congr 1

theorem count_int {n : Nat} (hn : n < 2 ^ 24) :
    Demos.Scheme.Semantics.Numeric.fixnumMin ≤ (n : Int) ∧
      (n : Int) ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin Demos.Scheme.Semantics.Numeric.fixnumMax
  omega

/-- `list?` and `length` (§6.3) on a proper list and on any other value. -/
theorem simple_lengths {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {p : Prim} {args : List Val} {k : List Frame} {s : State}
    (hp : p = .isList ∨ p = .length) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (ha : ArgList φ m.heap m.top.toNat T m.args args.reverse)
    (hacc : p.arity.accepts args.length = true) :
    StepEnd pc T φ m (applySimple m (primCodeOf p)) c (simpleRes p args k s) := by
  have hm := he.inv
  have hP : ∀ v, ValRep φ m.heap m.top.toNat T (argX m) v → _ := fun v hx =>
    hx.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
  rcases hp with rfl | rfl
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    have hP := hP v hx
    show StepEnd pc T φ m (returnVal m (boolV (properLength m.heap m.cap (argX m)).2)) c
      (.ret (.bool (s.elems? v).isSome) k s)
    rw [elems_eq]
    cases hq : s.pairs? v with
    | none =>
      rw [hq] at hP; rw [hP]; exact stepEnd_ret hk he (.bool _)
    | some ps =>
      rw [hq] at hP; obtain ⟨_, _, _, hpl⟩ := hP; rw [hpl]; exact stepEnd_ret hk he (.bool _)
  · obtain ⟨v, rfl⟩ := simple_one rfl hacc
    have hx := argX_one ha
    have hP := hP v hx
    show StepEnd pc T φ m (if (properLength m.heap m.cap (argX m)).2 then
        returnVal m (mkFix (properLength m.heap m.cap (argX m)).1.toInt64)
      else runError m M_TYPE 0) c (simpleRes .length [v] k s)
    cases hq : s.pairs? v with
    | none =>
      rw [hq] at hP; rw [hP]
      have href : simpleRes .length [v] k s = .fault (.error .wrongType) := by
        simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hq, Option.map_none]
      rw [href]
      exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | some ps =>
      rw [hq] at hP
      obtain ⟨is, hch, hpa, hpl⟩ := hP
      have hn : ps.length < 2 ^ 24 := by rw [← hpa.length_eq]; exact hch.length_lt
      rw [hpl]
      have hr : Demos.Scheme.Semantics.numResult Demos.Scheme.Semantics.Numeric.fixnum
          (ps.length : Int) = .ok (.int ps.length) := by
        unfold Demos.Scheme.Semantics.numResult Demos.Scheme.Semantics.Numeric.fixnum
        simp only [count_int hn, and_self, decide_true, ite_true]
      have href : simpleRes .length [v] k s = .ret (.int ps.length) k s := by
        simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hq, Option.map_some,
          List.length_map, hr]
        rfl
      rw [href, if_pos rfl, mkFix_count]
      exact stepEnd_ret hk he (.int (count_int hn).1 (count_int hn).2)

end Demos.Scheme.Refinement
