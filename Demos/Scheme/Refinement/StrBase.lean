module

public import Demos.Scheme.Refinement.EvalVector

@[expose] public section

/-! The base of the strings family's hypothesis `PrimSim strCost isStrings`: the family's share
`strCost` of the cost of a rule, the machine's code `strCode` of each procedure with a kernel check
of the table of names and of the arities, the dispatch of a call to `stringsApply` after the check
of the arity, and the interface `StrSim` of one procedure, from which `strings_sim_of` gives the
family's hypothesis.  The lemmas of the namespace `Str` serve the proofs of the procedures: the end
of a call that returns a value without touching the arena, the end of an error, the words of the
arguments, and the machine's tests of the kinds of the arguments. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## The family's share of the cost -/

/-- The slots of a fresh string of `n` bytes: its chunks of 24 bytes and its header. -/
def strSlots (n : Nat) : Nat := (n + 23) / 24 + 1

/-- The slots of a fresh vector of `n` elements: its chunks of three elements and its header. -/
def vecSlots (n : Nat) : Nat := (n + 2) / 3 + 1

/-- The length of a string, and 0 for any other value. -/
def strLength : Val → Nat
  | .str _ ls _ => ls.length
  | _ => 0

/-- The length of a vector, and 0 for any other value. -/
def vecLength : Val → Nat
  | .vec _ ls _ => ls.length
  | _ => 0

/-- The share of the procedure `op` on the arguments `args`: a bound on the slots that the
machine's step of the call allocates beyond `8 * (args.length + 1) + 4 * copyLen s args`, the part
of `stepCost` that every call of a standard procedure has.  `symbol->string`, `string->symbol`,
`make-string`, `substring`, and `string-append` allocate a fresh string, and the share is its
`strSlots` for the spelling's length, the argument's length, the given length, the argument's
length, which bounds the substring's, and the total length.  The symbol that `string->symbol`
allocates falls in the base.  `make-vector` allocates a fresh vector, and the share is its
`vecSlots`.  `string->list` and `vector->list` allocate a pair for each element.  `equalNext`,
`memberNext`, and `assocNext` allocate two pairs for each element of the vector that is the first
value of the pending comparisons when the second value is a vector of the same length, and the
base covers their other pairs: four for two pairs, one for the argument of the next call, and five
for the move of `member` and `assoc` to the next pair.  The other procedures need no share.
`equal?`, `member`, and `assoc` allocate at most five pairs, and `number->string` a string of at
most 66 bytes in four slots.  `list->string` allocates a string of the list's length, which
`copyLen` covers, and `string` and `vector` allocate a string and a list, or a vector, of their
arguments, which the base's eight slots for each argument cover.  The others allocate nothing. -/
def strShare : Demos.Scheme.Semantics.Strings.Op → List Val → State → Nat
  | .symbolToString, [.sym x], _ => strSlots x.length
  | .stringToSymbol, [v], _ => strSlots (strLength v)
  | .stringToList, [v], _ => strLength v
  | .makeString, .int n :: _, _ => strSlots n.toNat
  | .substring, v :: _, _ => strSlots (strLength v)
  | .stringAppend, vs, _ => strSlots (vs.map strLength).sum
  | .makeVector, [.int n], _ => vecSlots n.toNat
  | .vectorToList, [v], _ => vecLength v
  | .equalNext, [wl], s => 2 * vecLength (Demos.Scheme.Semantics.Strings.carVal s wl)
  | .memberNext, [_, _, wl], s => 2 * vecLength (Demos.Scheme.Semantics.Strings.carVal s wl)
  | .assocNext, [_, _, wl], s => 2 * vecLength (Demos.Scheme.Semantics.Strings.carVal s wl)
  | _, _, _ => 0

/-- The strings family's share of the cost of a rule: `strShare` for a procedure of the family,
and 0 for any other procedure. -/
def strCost : Prim → List Val → State → Nat
  | .strings op, args, s => strShare op args s
  | _, _, _ => 0

/-! ## Codes and arities -/

/-- The offset of a comparison's relation in the machine's codes: 0 to 4 for `=`, `<`, `>`,
`<=`, and `>=`. -/
def orderCode : Demos.Scheme.Semantics.Strings.Order → UInt64
  | .eq => 0 | .lt => 1 | .gt => 2 | .le => 3 | .ge => 4

/-- The machine's code of a procedure of the strings family. -/
def strCode : Demos.Scheme.Semantics.Strings.Op → UInt64
  | .equal => S_EQUAL | .member => S_MEMBER | .assoc => S_ASSOC
  | .isSymbol => S_ISSYMBOL | .symbolToString => S_SYMBOLTOSTRING
  | .stringToSymbol => S_STRINGTOSYMBOL | .numberToString => S_NUMBERTOSTRING
  | .stringToNumber => S_STRINGTONUMBER | .isChar => S_ISCHAR | .isAlphabetic => S_ISALPHABETIC
  | .isNumeric => S_ISNUMERIC | .isWhitespace => S_ISWHITESPACE | .isUpperCase => S_ISUPPERCASE
  | .isLowerCase => S_ISLOWERCASE | .charToInteger => S_CHARTOINTEGER
  | .integerToChar => S_INTEGERTOCHAR | .charUpcase => S_CHARUPCASE
  | .charDowncase => S_CHARDOWNCASE
  | .charCompare ci r => S_CHARCMP + (if ci then 5 else 0) + orderCode r
  | .isString => S_ISSTRING | .stringLength => S_STRINGLENGTH | .stringToList => S_STRINGTOLIST
  | .listToString => S_LISTTOSTRING | .makeString => S_MAKESTRING | .string => S_STRING
  | .stringRef => S_STRINGREF | .stringSet => S_STRINGSET | .substring => S_SUBSTRING
  | .stringCompare ci r => S_STRINGCMP + (if ci then 5 else 0) + orderCode r
  | .stringAppend => S_STRINGAPPEND | .makeVector => S_MAKEVECTOR
  | .vectorLength => S_VECTORLENGTH | .vectorToList => S_VECTORTOLIST | .vector => S_VECTOR
  | .vectorRef => S_VECTORREF | .vectorSet => S_VECTORSET
  | .equalNext => S_EQUALNEXT | .memberNext => S_MEMBERNEXT | .assocNext => S_ASSOCNEXT

/-- The code of `op` lies in the family's range from `P_STRINGS` below `P_FLONUM`, and the
machine's arity of the code, which `primArity` reads from `Strings.arity`, is the reference's
arity, with numbers below 16. -/
def strCodeOk (op : Demos.Scheme.Semantics.Strings.Op) : Bool :=
  decide (P_STRINGS ≤ strCode op) && decide (strCode op < P_FLONUM) &&
    primArity (strCode op) == arityBounds op.arity &&
    Strings.arity (strCode op) == arityBounds op.arity && arityBelow op.arity

/-- Every name of a procedure of the family, the names of `Strings.names` in the reference's
`primNames`, has its procedure's code in the machine's table, and the code meets `strCodeOk`. -/
theorem str_table : Demos.Scheme.Semantics.primNames.all (fun e => match e.2 with
    | .strings op => codeOfName e.1 == some (strCode op) && strCodeOk op
    | _ => true) = true := by
  decide +kernel

/-- The procedures without names have the codes of `unnamedCodes`, and the codes meet
`strCodeOk`. -/
theorem str_unnamed : unnamedCodes.all (fun e => match e.1 with
    | .strings op => e.2 == strCode op && strCodeOk op
    | _ => false) = true := by
  decide +kernel

/-- The code of a procedure of the family is `strCode`, in the family's range, with the
reference's arity. -/
theorem PrimRep.str_code {op : Demos.Scheme.Semantics.Strings.Op} {c : UInt64}
    (hp : PrimRep (.strings op) c) :
    c = strCode op ∧ P_STRINGS ≤ c ∧ c < P_FLONUM ∧ primArity c = arityBounds op.arity ∧
      Strings.arity c = arityBounds op.arity ∧ arityBelow op.arity = true := by
  have hok : c = strCode op ∧ strCodeOk op = true := by
    rcases hp with ⟨n, hn, hc, _⟩ | hu
    · have h := List.all_eq_true.mp str_table _ hn
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [hc] at h
      exact ⟨Option.some.inj h.1, h.2⟩
    · have h := List.all_eq_true.mp str_unnamed _ hu
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h
  obtain ⟨rfl, h⟩ := hok
  simp only [strCodeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨rfl, h1, h2, h3, h4, h5⟩

/-! ## The dispatch -/

/-- `applyPrim` on the code of a procedure of the family: the check of the arity, then
`stringsApply`. -/
theorem applyPrim_str {m : Machine} {op : Demos.Scheme.Semantics.Strings.Op} {c : UInt64}
    (hp : PrimRep (.strings op) c) {n : Nat} (hn : m.nargs = UInt64.ofNat n) (h24 : n < 2 ^ 24) :
    applyPrim names m c =
      if op.arity.accepts n then Strings.stringsApply names m (strCode op)
      else runError m M_ARITY 0 := by
  obtain ⟨rfl, hlo, hhi, har, _, hb⟩ := hp.str_code
  have ne : ∀ k : UInt64, k < P_STRINGS → (strCode op == k) = false := fun k hk =>
    beq_eq_false_iff_ne.mpr fun e =>
      absurd (UInt64.lt_of_lt_of_le hk (e ▸ hlo)) (UInt64.lt_irrefl _)
  unfold applyPrim
  simp only [har, hn, arityBounds_test hb h24, ne P_APPLY (by decide), ne P_CALLCC (by decide),
    ne P_MAP (by decide), ne P_FOREACH (by decide), Bool.or_false, decide_eq_true hlo,
    decide_eq_true hhi, Bool.and_self, Bool.false_eq_true, ite_false, ite_true]
  cases op.arity.accepts n <;> rfl

/-- The machine's step from a call of a procedure of the family: the check of the arity, then
`stringsApply` on the procedure's code. -/
theorem str_step (src : LeanExe.Bytes) {φ : LocMap} {T : TopRel} {m : Machine} {tag : Loc}
    {op : Demos.Scheme.Semantics.Strings.Op} {args : List Val} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim (.strings op))) args k s)) :
    step names src m =
      if op.arity.accepts args.length then Strings.stringsApply names m (strCode op)
      else runError m M_ARITY 0 := by
  obtain ⟨hmode, hf, _, hn, hlen, _, _⟩ := hc
  obtain ⟨c, hv, hpr, _⟩ := hf.prim_inv
  rw [step_APPLY names src hmode, applyStep_prim hpr.lt hv, applyPrim_str hpr hn hlen]

/-- The reference's rule of a call of a procedure of the family: the check of the arity, then
`Strings.apply`, in the unchanged world. -/
theorem str_stepIO (tag : Loc) (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val)
    (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World) :
    stepIO (.apply (.proc tag (.prim (.strings op))) args k s) w =
      (if op.arity.accepts args.length then
        Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op args k s
       else .fault (.error .arity), w) := rfl

/-! ## The ends of a call -/

namespace Str

/-- A call that returns the value `v`, whose word is `x`, without touching the arena. -/
theorem ret {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {x : UInt64}
    {v : Val} {k : List Frame} {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (he : EvalOk φ T m s) (hv : ValRep φ m.heap m.top.toNat T x v) (hw : WorldRep src m w) :
    StepEndIO pc T src φ m { m with val := x, mode := RETURN } c w (.ret v k s, w) :=
  StepEnd.io hw (stepEnd_ret hk he hv)

/-- A call that returns a boolean without touching the arena. -/
theorem retBool {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {k : List Frame} {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (he : EvalOk φ T m s) (hw : WorldRep src m w) (b : Bool) :
    StepEndIO pc T src φ m { m with val := boolV b, mode := RETURN } c w (.ret (.bool b) k s, w) :=
  ret hk he (.bool b) hw

/-- A call that signals the run-time error `e`, which names no variable, without touching the
arena. -/
theorem error {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State}
    (he : EvalOk φ T m s) (hw : WorldRep src m w) (e : RunError) (hu : ∀ y, e ≠ .unbound y) :
    StepEndIO pc T src φ m (fail m (S_ERROR + errEntry e) 0) c w (.fault (.error e), w) :=
  StepEnd.io hw (stepEnd_error he e 0 fun y h => absurd h (hu y))

theorem wrongType {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State}
    (he : EvalOk φ T m s) (hw : WorldRep src m w) :
    StepEndIO pc T src φ m (fail m (S_ERROR + M_TYPE) 0) c w (.fault (.error .wrongType), w) :=
  error he hw .wrongType fun _ h => nomatch h

theorem index {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State}
    (he : EvalOk φ T m s) (hw : WorldRep src m w) :
    StepEndIO pc T src φ m (fail m (S_ERROR + M_INDEX) 0) c w (.fault (.error .index), w) :=
  error he hw .index fun _ h => nomatch h

theorem immutable {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State}
    (he : EvalOk φ T m s) (hw : WorldRep src m w) :
    StepEndIO pc T src φ m (fail m (S_ERROR + M_IMMUTABLE) 0) c w
      (.fault (.error .immutable), w) :=
  error he hw .immutable fun _ h => nomatch h

/-- A call that violates the restriction `r` without touching the arena. -/
theorem restriction {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State}
    (he : EvalOk φ T m s) (hw : WorldRep src m w)
    (r : Demos.Scheme.Semantics.Numeric.Restriction) :
    StepEndIO pc T src φ m (fail m (S_RESTRICTION + restrEntry r) 0) c w
      (.fault (.restriction r), w) := by
  rw [fail_eq he.live]
  exact StepEnd.io hw ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _,
    ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, by show m.top.toNat ≤ _; omega⟩⟩

/-! ## Arguments -/

theorem one {op : Demos.Scheme.Semantics.Strings.Op} {args : List Val} (hp : op.arity = .exact 1)
    (hacc : op.arity.accepts args.length = true) : ∃ v, args = [v] :=
  simple_one (p := .strings op) hp hacc

theorem two {op : Demos.Scheme.Semantics.Strings.Op} {args : List Val} (hp : op.arity = .exact 2)
    (hacc : op.arity.accepts args.length = true) : ∃ a b, args = [a, b] :=
  simple_two (p := .strings op) hp hacc

theorem three {op : Demos.Scheme.Semantics.Strings.Op} {args : List Val}
    (hp : op.arity = .exact 3) (hacc : op.arity.accepts args.length = true) :
    ∃ a b c, args = [a, b, c] := by
  rw [hp] at hacc
  match args, hacc with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- The word of the argument of a call of one argument. -/
theorem arg1 {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {v : Val}
    (ha : ArgList φ h t T w [v]) : ValRep φ h t T (fa h w) v := by
  obtain ⟨p, hp, hp61, hv, _, _⟩ := ha.one_inv
  rw [hp, fa_ref _ hp61]; exact hv

/-- The words of the first and the second argument of a call of two arguments, whose list holds
the last argument first. -/
theorem args2 {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {a b : Val}
    (ha : ArgList φ h t T w [b, a]) :
    ValRep φ h t T (fa h (fb h w)) a ∧ ValRep φ h t T (fa h w) b := by
  obtain ⟨p, q, hp, hp61, hb, hq, hq61, ha', _, _, _⟩ := ha.two_inv
  rw [hp, fb_ref _ hp61, hq, fa_ref _ hq61, fa_ref _ hp61]
  exact ⟨ha', hb⟩

/-- The words of the first, the second, and the third argument of a call of three arguments, whose
list holds the last argument first. -/
theorem args3 {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {a b c : Val}
    (ha : ArgList φ h t T w [c, b, a]) :
    ValRep φ h t T (fa h (fb h (fb h w))) a ∧ ValRep φ h t T (fa h (fb h w)) b ∧
      ValRep φ h t T (fa h w) c := by
  cases ha with
  | @cons _ i _ _ ho _ _ hc hr =>
    rw [ho.1, fb_ref _ ho.lt, fa_ref _ ho.lt]
    obtain ⟨ha', hb⟩ := args2 hr
    exact ⟨ha', hb, hc⟩

/-! ## Kinds of the arguments -/

def isCharVal : Val → Bool
  | .char _ => true
  | _ => false

def isIntVal : Val → Bool
  | .int _ => true
  | _ => false

def isStrVal : Val → Bool
  | .str .. => true
  | _ => false

def isSymVal : Val → Bool
  | .sym _ => true
  | _ => false

theorem isChar_eq {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {v : Val}
    (hv : ValRep φ h t T w v) : isChar w = isCharVal v := by
  unfold isChar; rw [hv.class.1]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

theorem isFix_eq {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {v : Val}
    (hv : ValRep φ h t T w v) : isFix w = isIntVal v := by
  unfold isFix; rw [hv.class.1]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

theorem isString_eq {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {v : Val}
    (hv : ValRep φ h t T w v) : isKind h w K_STRING = isStrVal v := by
  unfold isKind; rw [hv.kindAt]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

theorem isSymbol_eq {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {v : Val}
    (hv : ValRep φ h t T w v) : isKind h w K_SYMBOL = isSymVal v := by
  unfold isKind; rw [hv.kindAt]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

/-- The word of a character. -/
theorem char_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {c : UInt8}
    (hv : ValRep φ h t T w (.char c)) : w = charWord c ∧ c < 128 := by
  cases hv with
  | char hc => exact ⟨rfl, hc⟩

/-- The word of an exact integer. -/
theorem int_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64} {n : Int}
    (hv : ValRep φ h t T w (.int n)) :
    w = fixWord n ∧ Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n ∧
      n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
  cases hv with
  | int h1 h2 => exact ⟨rfl, h1, h2⟩

theorem charCode_charWord (c : UInt8) : charCode (charWord c) = c.toUInt64 := by
  apply UInt64.toNat_inj.mp
  unfold charCode
  rw [UInt64.toNat_shiftRight, charWord_toNat]
  simp only [UInt8.toNat_toUInt64, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftRight_eq_div_pow]
  omega

theorem isChar_charWord (c : UInt8) : isChar (charWord c) = true := by
  unfold isChar; rw [tag_charWord]; rfl

end Str

/-- The slots that a machine before its first collection can allocate: those from `top`, which
`newString` and `newVector` test. -/
theorem Inv.freeCount_eq {m : Machine} (hm : Inv m) : freeCount m = m.cap - m.top := by
  unfold freeCount; rw [hm.nfree, UInt64.zero_add]

/-! ## The interface of the procedures -/

/-- The simulation of a call of the family's procedure `op` whose arity the call meets: from a
machine of the export `run` that represents the call and the console's world, `stringsApply` on
the procedure's code ends as `StepEndIO` with the family's share of the cost, at the reference's
rule `Strings.apply` in the unchanged world. -/
def StrSim (op : Demos.Scheme.Semantics.Strings.Op) : Prop :=
  ∀ (T : TopRel) (src : LeanExe.Bytes) (φ : LocMap) (m : Machine) (tag : Loc) (args : List Val)
    (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World), T.Stable →
    ConfigRep φ T m (.apply (.proc tag (.prim (.strings op))) args k s) → WorldRep src m w →
    op.arity.accepts args.length = true →
    StepEndIO strCost T src φ m (Strings.stringsApply names m (strCode op))
      (.apply (.proc tag (.prim (.strings op))) args k s) w
      (Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op args k s, w)

/-- The strings family's hypothesis from the simulations of its procedures: one step of the
machine checks the arity, which ends in an error of arity when the call does not meet it, and
otherwise runs `stringsApply`. -/
theorem strings_sim_of (h : ∀ op, StrSim op) : PrimSim strCost isStrings := by
  intro T src φ m tag p args k s w hT _ hp hc hw
  obtain ⟨op, rfl⟩ := hp
  have hc' := hc
  obtain ⟨hmode, _, _, _, _, _, he⟩ := hc'
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [str_step src hc, str_stepIO]
  cases hacc : op.arity.accepts args.length with
  | true =>
    simp only [ite_true]
    exact h op T src φ m tag args k s w hT hc hw hacc
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Str.error he hw .arity fun _ h => nomatch h

end Demos.Scheme.Refinement
