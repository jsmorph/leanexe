module

public import Demos.Scheme.Refinement.EvalProper

@[expose] public section

/-! The dispatch of the standard procedures outside the families, and `apply` (§6.9): the machine's
code of each procedure of the reference's `primNames`, the agreement of `primArity` with the
reference's arities, and the call of `apply`'s procedure on a fresh copy of its list. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Codes and arities -/

/-- The code offset of a composition of `car`s and `cdr`s: the operations from the lowest bit,
`1` for `car`, above a leading `1`. -/
def cxrCode (path : List Bool) : UInt64 := path.foldr (fun b q => 2 * q + if b then 1 else 0) 1

/-- The machine's code of a numeric procedure. -/
def numCode : Demos.Scheme.Semantics.Numeric.Op → UInt64
  | .isNumber => N_ISNUMBER | .isComplex => N_ISCOMPLEX | .isReal => N_ISREAL
  | .isRational => N_ISRATIONAL | .isInteger => N_ISINTEGER | .isExact => N_ISEXACT
  | .isInexact => N_ISINEXACT | .eq => N_EQ | .lt => N_LT | .gt => N_GT | .le => N_LE
  | .ge => N_GE | .isZero => N_ISZERO | .isPositive => N_ISPOSITIVE
  | .isNegative => N_ISNEGATIVE | .isOdd => N_ISODD | .isEven => N_ISEVEN | .max => N_MAX
  | .min => N_MIN | .add => N_ADD | .mul => N_MUL | .sub => N_SUB | .div => N_DIV
  | .abs => N_ABS | .quotient => N_QUOTIENT | .remainder => N_REMAINDER | .modulo => N_MODULO
  | .gcd => N_GCD | .lcm => N_LCM | .floor => N_FLOOR | .ceiling => N_CEILING
  | .truncate => N_TRUNCATE | .round => N_ROUND

/-- The machine's code of a standard procedure outside the families. -/
def primCodeOf : Prim → UInt64
  | .not => P_NOT | .isBoolean => P_ISBOOLEAN | .eq => P_EQ | .eqv => P_EQV
  | .isPair => P_ISPAIR | .cons => P_CONS | .car => P_CAR | .cdr => P_CDR
  | .setCar => P_SETCAR | .setCdr => P_SETCDR | .cxr path => P_CXR + cxrCode path
  | .isNull => P_ISNULL | .isList => P_ISLIST | .list => P_LIST | .length => P_LENGTH
  | .append => P_APPEND | .reverse => P_REVERSE | .listRef => P_LISTREF | .memq => P_MEMQ
  | .memv => P_MEMV | .assq => P_ASSQ | .assv => P_ASSV | .num op => numCode op
  | .isProcedure => P_ISPROCEDURE | .apply => P_APPLY | .map => P_MAP
  | .forEach => P_FOREACH | .callcc => P_CALLCC | .isVector => P_ISVECTOR
  | .listToVector => P_LISTTOVECTOR
  | .strings _ | .flonum _ | .ports _ => 0

/-- The procedures of the families, which their own hypotheses cover. -/
def isFamily : Prim → Bool
  | .strings _ | .flonum _ | .ports _ => true
  | _ => false

/-- The least and the greatest number of arguments of an arity, as `primArity` gives them. -/
def arityBounds : Demos.Scheme.Semantics.Numeric.Arity → UInt64 × UInt64
  | .exact k => (k.toUInt64, k.toUInt64)
  | .atLeast k => (k.toUInt64, 16777216)
  | .between a b => (a.toUInt64, b.toUInt64)

/-- The numbers of an arity are below 16. -/
def arityBelow : Demos.Scheme.Semantics.Numeric.Arity → Bool
  | .exact k => k < 16
  | .atLeast k => k < 16
  | .between a b => a < 16 && b < 16

/-- A composition of `car`s and `cdr`s has at most four operations. -/
def cxrShort : Prim → Bool
  | .cxr path => path.length ≤ 4
  | _ => true

/-- The procedures that `applyPrim` treats apart have their own codes. -/
def codeApart (p : Prim) : Bool :=
  (primCodeOf p == P_APPLY) == (p == .apply) && (primCodeOf p == P_CALLCC) == (p == .callcc) &&
    (primCodeOf p == P_MAP) == (p == .map) && (primCodeOf p == P_FOREACH) == (p == .forEach)

/-- Every name of a procedure outside the families has its code in the machine's table, below the
families' ranges, with the arity of the reference. -/
theorem prim_table : Demos.Scheme.Semantics.primNames.all (fun e => isFamily e.2 ||
    (codeOfName e.1 == some (primCodeOf e.2) && primCodeOf e.2 < P_STRINGS &&
      primArity (primCodeOf e.2) == arityBounds e.2.arity && arityBelow e.2.arity &&
      cxrShort e.2 && codeApart e.2)) = true := by
  decide +kernel

theorem PrimRep.code {p : Prim} {c : UInt64} (hp : PrimRep p c) (hf : isFamily p = false) :
    c = primCodeOf p ∧ c < P_STRINGS ∧ primArity c = arityBounds p.arity ∧
      arityBelow p.arity = true ∧ cxrShort p = true ∧ codeApart p = true := by
  rcases hp with ⟨n, hn, hc, _⟩ | hu
  swap
  · exfalso
    simp only [unnamedCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hf (by decide)
  have := List.all_eq_true.mp prim_table _ hn
  simp only [hf, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  rw [hc] at h1
  cases h1
  exact ⟨rfl, h2, h3, h4, h5, h6⟩

theorem toUInt64_toNat_lt {k : Nat} (hk : k < 16) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

/-- The machine's test of the number of arguments of a standard procedure is the reference's. -/
theorem arityBounds_test {a : Demos.Scheme.Semantics.Numeric.Arity} (ha : arityBelow a = true)
    {n : Nat} (hn : n < 2 ^ 24) :
    (decide (UInt64.ofNat n < (arityBounds a).1) || decide (UInt64.ofNat n > (arityBounds a).2)) =
      !a.accepts n := by
  have hn' : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have lt_iff : ∀ x y : UInt64, (x < y) = (x.toNat < y.toNat) := fun _ _ => rfl
  cases a with
  | exact k =>
    simp only [arityBelow, decide_eq_true_eq] at ha
    simp only [arityBounds, Demos.Scheme.Semantics.Numeric.Arity.accepts, gt_iff_lt, lt_iff, hn',
      toUInt64_toNat_lt ha]
    by_cases e1 : n < k <;> by_cases e2 : k < n <;> simp [e1, e2] <;> omega
  | atLeast k =>
    simp only [arityBelow, decide_eq_true_eq] at ha
    simp only [arityBounds, Demos.Scheme.Semantics.Numeric.Arity.accepts, gt_iff_lt, lt_iff, hn',
      toUInt64_toNat_lt ha, show (16777216 : UInt64).toNat = 2 ^ 24 from rfl]
    by_cases e : k ≤ n
    · simp [e, show ¬ n < k by omega, show n ≤ 16777216 by omega]
    · simp [e, show n < k by omega]
  | between a b =>
    simp only [arityBelow, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [arityBounds, Demos.Scheme.Semantics.Numeric.Arity.accepts, gt_iff_lt, lt_iff, hn',
      toUInt64_toNat_lt ha.1, toUInt64_toNat_lt ha.2]
    by_cases e1 : a ≤ n <;> by_cases e2 : n ≤ b <;> simp [e1, e2] <;> omega

/-- A call of a standard procedure outside the families with a number of arguments that its
arity rejects is an error of arity. -/
theorem applyPrim_arity {names : Array UInt64} {m : Machine} {p : Prim} {c : UInt64}
    (hp : PrimRep p c) (hf : isFamily p = false) {n : Nat} (hn : m.nargs = UInt64.ofNat n)
    (h24 : n < 2 ^ 24) (ha : p.arity.accepts n = false) :
    applyPrim names m c = runError m M_ARITY 0 := by
  obtain ⟨_, _, har, hb, _⟩ := hp.code hf
  unfold applyPrim
  simp only [har, hn, arityBounds_test hb h24, ha, Bool.not_false, ite_true]

/-- A call of a standard procedure outside the families, other than `apply`, `map`, `for-each`,
and `call-with-current-continuation`, with a number of arguments that its arity accepts. -/
theorem applyPrim_simple {names : Array UInt64} {m : Machine} {p : Prim} {c : UInt64}
    (hp : PrimRep p c) (hf : isFamily p = false) {n : Nat} (hn : m.nargs = UInt64.ofNat n)
    (h24 : n < 2 ^ 24) (ha : p.arity.accepts n = true) (h1 : p ≠ .apply) (h2 : p ≠ .callcc)
    (h3 : p ≠ .map) (h4 : p ≠ .forEach) : applyPrim names m c = applySimple m c := by
  obtain ⟨hc, hlt, har, hb, _, hap⟩ := hp.code hf
  simp only [codeApart, Bool.and_eq_true, beq_iff_eq, ← hc] at hap
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hap
  have f1 : (c == P_APPLY) = false := by rw [e1]; simpa using h1
  have f2 : (c == P_CALLCC) = false := by rw [e2]; simpa using h2
  have f3 : (c == P_MAP) = false := by rw [e3]; simpa using h3
  have f4 : (c == P_FOREACH) = false := by rw [e4]; simpa using h4
  have f5 : (decide (P_STRINGS ≤ c) && decide (c < P_FLONUM)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; intro h; exact absurd (UInt64.lt_of_lt_of_le hlt h) (UInt64.lt_irrefl _)
  have f6 : (decide (P_FLONUM ≤ c) && decide (c < P_PORTS)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; intro h
    have : P_STRINGS < P_FLONUM := by decide
    exact absurd (UInt64.lt_of_lt_of_le (UInt64.lt_trans hlt this) h) (UInt64.lt_irrefl _)
  have f7 : (decide (P_PORTS ≤ c) && decide (c < P_FAMILIES_END)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; intro h
    have : P_STRINGS < P_PORTS := by decide
    exact absurd (UInt64.lt_of_lt_of_le (UInt64.lt_trans hlt this) h) (UInt64.lt_irrefl _)
  unfold applyPrim
  simp only [har, hn, arityBounds_test hb h24, ha, Bool.not_true, Bool.false_eq_true, ite_false, f1, f2, f3, f4, Bool.or_false, f5, f6,
    f7]

/-! ## Arguments -/

theorem ArgList.nil_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    (ha : ArgList φ h t T w []) : w = NILV := by
  cases ha; rfl

theorem ArgList.two_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {a b : Val} (ha : ArgList φ h t T w [b, a]) :
    ∃ p q, w = ref p ∧ p < 2 ^ 61 ∧ ValRep φ h t T (h[p]!).a b ∧ (h[p]!).b = ref q ∧
      q < 2 ^ 61 ∧ ValRep φ h t T (h[q]!).a a ∧ isPair h w = true ∧ isPair h (ref q) = true ∧
      (h[q]!).b = NILV := by
  cases ha with
  | @cons _ i _ _ ho hk _ hv hr =>
    generalize hb : (h[i]!).b = wb at hr
    cases hr with
    | cons ho' hk' _ hv' hr' =>
      exact ⟨_, _, ho.1, ho.lt, hv, hb.trans ho'.1, ho'.lt, hv', by rw [ho.1]; exact isPair_ref ⟨rfl, ho.2⟩ hk,
        isPair_ref ⟨rfl, ho'.2⟩ hk', hr'.nil_inv⟩

theorem ArgList.one_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (ha : ArgList φ h t T w [v]) :
    ∃ p, w = ref p ∧ p < 2 ^ 61 ∧ ValRep φ h t T (h[p]!).a v ∧ isPair h w = true ∧
      (h[p]!).b = NILV := by
  cases ha with
  | cons ho hk _ hv hr =>
    exact ⟨_, ho.1, ho.lt, hv, by rw [ho.1]; exact isPair_ref ⟨rfl, ho.2⟩ hk, hr.nil_inv⟩

theorem copyLen_two (s : State) (a b : Val) :
    copyLen s [a, b] = ((s.elems? a).map List.length).getD 0 +
      ((s.elems? b).map List.length).getD 0 := by
  simp [copyLen]

/-! ## `apply` -/

/-- `apply` calls its procedure with the elements of its list (§6.9), on a fresh copy of the list
in the machine; a value that is no procedure, or a list that is not proper, is an error of type,
and another number of arguments than two an error of arity. -/
theorem apply_apply (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim .apply)) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.prim .apply)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.prim .apply)) args k s)) := by
  obtain ⟨hmode, hf, hargs, hn, hlen, hk, he⟩ := hc
  obtain ⟨c, hv, hpr, _⟩ := hf.prim_inv
  have hcc : c = P_APPLY := (hpr.code rfl).1
  subst hcc
  have hm := he.inv
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode, applyStep_prim (by decide) hv]
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply (.proc tag (.prim .apply)) args k s) =
      if Prim.apply.arity.accepts args.length then
        Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum .apply args k s
      else .fault (.error .arity) := rfl
  rw [href]
  by_cases hacc : Prim.apply.arity.accepts args.length = true
  swap
  · rw [if_neg hacc, applyPrim_arity hpr rfl hn hlen (by simpa using hacc)]
    exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
  rw [if_pos hacc]
  obtain ⟨f0, lst, rfl⟩ : ∃ f0 lst, args = [f0, lst] := by
    have h2 : args.length = 2 := by
      simpa [Prim.arity, Demos.Scheme.Semantics.Numeric.Arity.accepts] using hacc
    match args, h2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨p, q, hp, hp61, hlst, hq, hq61, hf0, _, _, _⟩ := hargs.two_inv
  have hfa : fa m.heap m.args = (m.heap[p]!).a := by rw [hp, fa_ref _ hp61]
  have hfb : fb m.heap m.args = ref q := by rw [hp, fb_ref _ hp61, hq]
  have hff : fa m.heap (ref q) = (m.heap[q]!).a := fa_ref _ hq61
  unfold applyPrim
  simp only [show primArity P_APPLY = (2, 2) from rfl, hn, beq_self_eq_true, ite_true,
    show (decide (UInt64.ofNat [f0, lst].length < 2) ||
      decide (UInt64.ofNat [f0, lst].length > 2)) = false from rfl, Bool.false_eq_true,
    ite_false, hfa, hfb, hff, hf0.isProcedure]
  unfold Demos.Scheme.Semantics.applyPrim
  cases hpx : Demos.Scheme.Semantics.isProc f0 with
  | false =>
    simp only [hpx, Bool.not_false, Bool.true_or, ite_true]
    exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  | true =>
    simp only [hpx, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
    have hP := hlst.properLength he.store (cap := m.cap)
      (by have := hm.top_le; omega) hm.cap_le
    rw [elems_eq]
    cases hq' : s.pairs? lst with
    | none =>
      rw [hq'] at hP
      simp only [hP, Bool.not_false, ite_true, Option.map_none]
      exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
    | some ps =>
      rw [hq'] at hP
      obtain ⟨is, hch, hpa, hpl⟩ := hP
      simp only [hpl, Bool.not_true, Bool.false_eq_true, ite_false, Option.map_some]
      have hcars := PairAt.cars he.store hpa
      have hlen' : is.length = (ps.map (Demos.Scheme.Semantics.carOf s)).length := hcars.length_eq
      have hps : ps.length = is.length := by simpa using hlen'.symm
      have hn24 := hch.length_lt
      have hcost : stepCost pc (.apply (.proc tag (.prim .apply)) [f0, lst] k s) =
          8 * ([f0, lst].length + 1) + 4 * copyLen s [f0, lst] + pc .apply [f0, lst] s := rfl
      have hcl : (ps.map (Demos.Scheme.Semantics.carOf s)).length ≤ copyLen s [f0, lst] := by
        rw [copyLen_two, elems_eq s lst, hq']; simp
      rcases reverseOnto_spec hm he.live hch (acc := NILV) with
        ⟨h1, hx, hsr, htop, hfp, hhead⟩ | ⟨hcap, hst, hag, hr, _⟩
      · generalize reverseOnto m (m.heap[p]!).a NILV = M at h1 hx hsr htop hfp hhead
        let M' : Machine := { M with
                              val := (m.heap[q]!).a
                              args := M.val
                              nargs := UInt64.ofNat ps.length
                              mode := APPLY }
        have hxm : Ext m M' := hx.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hpl1 : (UInt64.ofNat ps.length, true).1 = UInt64.ofNat ps.length := rfl
        refine stepEnd_ext hxm ⟨rfl, hx.val hT hf0, ?_, by simp, by simp; omega,
          by show KontRep _ _ _ T M.k k; rw [hsr]; exact hx.kont hT hk,
          (hx.evalOk hT he).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
          (by show M.top.toNat ≤ _; rw [htop, hcost]; omega)
        show ArgList φ M.heap M.top.toNat T M.val _
        rw [hhead, hlen']
        have := ArgList.ofFresh he.map (htl := ArgList.nil (φ := φ) (h := M.heap)
          (t := M.top.toNat) (T := T)) hm.top_pos (ps.map (Demos.Scheme.Semantics.carOf s))
          (w := fun j => (m.heap[is[j]!]!).a) (by rw [← hlen']; exact hfp) (by omega)
          (by have := hm.top_le; have := hm.cap_le; rcases h1 with h | h <;> omega)
          (fun j hj => hx.val hT (Forall₂.get hcars j (by omega)))
        simpa using this
      · exact stepEnd_space hag hst hr (by rw [hcost]; omega)

/-! ## The start of `map` and `for-each` -/

/-- The first step of `map` and `for-each` (§6.9): the arguments in order in a fresh list, then the
first call of the procedure, or the result when every list is empty. -/
theorem mapStart_spec {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Config} {s : State} {f : Val} {lists : List Val} {k : List Frame}
    (isMap : Bool) (hT : T.Stable) (he : EvalOk φ T m s)
    (hargs : ArgList φ m.heap m.top.toNat T m.args (f :: lists).reverse)
    (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hcost : 4 * lists.length + 2 ≤ stepCost pc c) :
    StepEnd pc T φ m
      (let m := reverseOnto m m.args NILV
       let f := fa m.heap m.val
       let lists := fb m.heap m.val
       if !isProcedure m.heap f then runError m M_TYPE 0
       else mapNext m f lists NILV isMap) c
      (if !Demos.Scheme.Semantics.isProc f then .fault (.error .wrongType)
       else if isMap then Demos.Scheme.Semantics.mapNext f lists [] k s
       else Demos.Scheme.Semantics.forEachNext f lists k s) := by
  have hm := he.inv
  obtain ⟨is, hch, hcars⟩ := hargs.chain
  have hlen : is.length = lists.length + 1 := by rw [hcars.length_eq]; simp
  rcases reverseOnto_spec hm he.live hch (acc := NILV) with
    ⟨h1, hx, hsr, htop, hfp, hhead⟩ | ⟨hcap, hst, hag, hr, hfull⟩
  · generalize reverseOnto m m.args NILV = M at h1 hx hsr htop hfp hhead
    have hal : ArgList φ M.heap M.top.toNat T M.val (f :: lists) := by
      rw [hhead]
      have := ArgList.ofFresh he.map (htl := ArgList.nil (φ := φ) (h := M.heap)
        (t := M.top.toNat) (T := T)) hm.top_pos (f :: lists).reverse
        (w := fun j => (m.heap[is[j]!]!).a) (by rw [← hcars.length_eq]; exact hfp)
        (by rw [← hcars.length_eq]; omega)
        (by rw [← hcars.length_eq]; have := hm.top_le; have := hm.cap_le
            rcases h1 with h | h <;> omega)
        (fun j hj => hx.val hT (Forall₂.get hcars j (by rw [hcars.length_eq]; exact hj)))
      rw [← hcars.length_eq] at this
      simpa using this
    obtain ⟨pf, hpf, hpf61, hfv, hrest⟩ : ∃ pf, M.val = ref pf ∧ pf < 2 ^ 61 ∧
        ValRep φ M.heap M.top.toNat T (M.heap[pf]!).a f ∧
        ArgList φ M.heap M.top.toNat T (M.heap[pf]!).b lists := by
      generalize hwv : M.val = wv at hal
      cases hal with
      | cons ho _ _ hv hr => exact ⟨_, ho.1, ho.lt, hv, hr⟩
    have hfa : fa M.heap M.val = (M.heap[pf]!).a := by rw [hpf, fa_ref _ hpf61]
    have hfb : fb M.heap M.val = (M.heap[pf]!).b := by rw [hpf, fb_ref _ hpf61]
    simp only [hfa, hfb, hfv.isProcedure]
    cases hpx : Demos.Scheme.Semantics.isProc f with
    | false =>
      simp only [Bool.not_false, ite_true]
      have hf' : runError M M_TYPE 0 =
          { M with status := S_ERROR + M_TYPE, detail := 0, mode := DONE } := fail_eq hx.live _ _
      rw [hf']
      exact ⟨φ, Grows.refl φ m.heap _, keep_of_agree φ hx.agree, hx.regs,
        Or.inr ⟨⟨rfl, fun _ h => nomatch h⟩, by show M.top.toNat ≤ _; omega⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have := mapNext_spec (pc := pc) (c := c) (done := []) isMap hT hx (hx.evalOk hT he) hfv hrest
        .nil (fun _ => rfl) (by rw [hsr]; exact hx.kont hT hk) (by simp; omega)
      exact this
  · have hst' : M_TYPE = M_TYPE := rfl
    have hfM := reverseOnto_free hm.free m.args NILV
    generalize reverseOnto m m.args NILV = M at hcap hst hag hr hfull hfM
    have hs0 : M.status ≠ 0 := by rw [hst]; decide
    by_cases hp : (!isProcedure M.heap (fa M.heap M.val)) = true
    · simp only [hp, ite_true]
      unfold runError; rw [fail_of_status hs0]
      exact stepEnd_space hag hst hr (by omega)
    · simp only [hp, Bool.false_eq_true, ite_false]
      obtain ⟨hh, hs, hr'⟩ := mapNext_failed hfM hs0 hfull (fa M.heap M.val) (fb M.heap M.val) NILV
        isMap
      exact stepEnd_space (fun x hx => by rw [hh]; exact hag x hx) (by rw [hs, hst])
        ⟨hr'.1.trans hr.1, hr'.2.1.trans hr.2.1, hr'.2.2.1.trans hr.2.2.1, hr'.2.2.2.trans hr.2.2.2⟩
        (by omega)

/-- `map` and `for-each` call their procedure on the first elements of the lists, or return when
every list is empty (§6.9); a value that is no procedure is an error of type, and fewer than two
arguments an error of arity. -/
theorem apply_mapStart (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {p : Prim} {args : List Val} {k : List Frame} {s : State} (hp : p = .map ∨ p = .forEach)
    (hT : T.Stable) (hc : ConfigRep φ T m (.apply (.proc tag (.prim p)) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.prim p)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.prim p)) args k s)) := by
  obtain ⟨hmode, hf, hargs, hn, hlen, hk, he⟩ := hc
  obtain ⟨c, hv, hpr, _⟩ := hf.prim_inv
  have hfam : isFamily p = false := by rcases hp with rfl | rfl <;> rfl
  obtain ⟨hcode, _, har, hb, _⟩ := hpr.code hfam
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode, applyStep_prim hpr.lt hv]
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply (.proc tag (.prim p)) args k s) =
      if p.arity.accepts args.length then
        Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum p args k s
      else .fault (.error .arity) := rfl
  rw [href]
  by_cases hacc : p.arity.accepts args.length = true
  swap
  · rw [if_neg hacc, applyPrim_arity hpr hfam hn hlen (by simpa using hacc)]
    exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
  rw [if_pos hacc]
  obtain ⟨f, lists, rfl, hl1⟩ : ∃ f lists, args = f :: lists ∧ 1 ≤ lists.length := by
    have h2 : 2 ≤ args.length := by
      rcases hp with rfl | rfl <;>
        simpa [Prim.arity, Demos.Scheme.Semantics.Numeric.Arity.accepts] using hacc
    match args, h2 with
    | a :: l, h2 => exact ⟨a, l, rfl, by simp at h2; omega⟩
  have hcost : 4 * lists.length + 2 ≤
      stepCost pc (.apply (.proc tag (.prim p)) (f :: lists) k s) := by
    show _ ≤ 8 * ((f :: lists).length + 1) + 4 * copyLen s (f :: lists) + pc p (f :: lists) s
    simp only [List.length_cons]; omega
  unfold applyPrim
  simp only [har, hn, arityBounds_test hb hlen, hacc, Bool.not_true, Bool.false_eq_true,
    ite_false]
  rcases hp with rfl | rfl
  · subst hcode
    simp only [show (primCodeOf .map == P_APPLY) = false from rfl,
      show (primCodeOf .map == P_CALLCC) = false from rfl,
      show (primCodeOf .map == P_MAP || primCodeOf .map == P_FOREACH) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true]
    exact mapStart_spec true hT he hargs hk hcost
  · subst hcode
    simp only [show (primCodeOf .forEach == P_APPLY) = false from rfl,
      show (primCodeOf .forEach == P_CALLCC) = false from rfl,
      show (primCodeOf .forEach == P_MAP || primCodeOf .forEach == P_FOREACH) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true]
    exact mapStart_spec false hT he hargs hk hcost

end Demos.Scheme.Refinement
