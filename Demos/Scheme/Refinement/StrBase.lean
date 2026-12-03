module

public import Demos.Scheme.Refinement.EvalVector

@[expose] public section

/-! The base of the strings family's hypothesis `PrimSim strCost isStrings`: the family's share
`strCost` of the cost of a rule, the machine's code `strCode` of each procedure with a kernel check
of the table of names and of the arities, the dispatch of a call to `stringsApply` after the check
of the arity, and the interface `StrSim` of one procedure, from which `strings_sim_of` gives the
family's hypothesis.  The lemmas of the namespace `Str` serve the proofs of the procedures: the end
of a call that returns a value without touching the arena, the end of an error, the words of the
arguments, and the machine's tests of the kinds of the arguments.  The section on allocations
serves the procedures that allocate: runs of allocations with `Allocs` of `EvalList.lean` and the
registers they keep (`SameRegs`), the test of free slots in `newString` and `newVector`
(`Inv.freeCount_test`), writes into fresh chunks (`Ext.write`), and the links of fresh chunks, each
of which names the chunk allocated before it (`Allocs.chunkLinks`). -/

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
machine's step of the call allocates beyond `8 * (args.length + 1)`, the part of `stepCost` that
every call of a standard procedure has, which charges no procedure of the family for the lists
among its arguments.  `symbol->string`, `string->symbol`, `list->string`, `make-string`,
`substring`, and `string-append` allocate a fresh string, and the share is its `strSlots` for the
spelling's length, the argument's length, the list's length, the given length, the argument's
length, which bounds the substring's, and the total length.  `make-string` and `string-append`
have the share only on arguments of the types that the call accepts, every argument of
`string-append` a string, since the machine checks the types before it allocates and the length
of the string they would build is not bounded by the arguments.  The symbol that `string->symbol`
allocates falls in the base.  `make-vector` allocates a fresh vector, and the share is its
`vecSlots`.  `string->list` and `vector->list` allocate a pair for each element.  `equalNext`,
`memberNext`, and `assocNext` allocate two pairs for each element of the vector that is the first
value of the pending comparisons when the second value is a vector of the same length, and the
base covers their other pairs: four for two pairs, one for the argument of the next call, and five
for the move of `member` and `assoc` to the next pair.  The other procedures need no share.
`equal?`, `member`, and `assoc` allocate at most five pairs, and `number->string` a string of at
most 66 bytes in four slots.  `string` and `vector` allocate a string and a list, or a vector, of
their arguments, which the base's eight slots for each argument cover.  The others allocate
nothing. -/
def strShare : Demos.Scheme.Semantics.Strings.Op → List Val → State → Nat
  | .symbolToString, [.sym x], _ => strSlots x.length
  | .stringToSymbol, [v], _ => strSlots (strLength v)
  | .listToString, [v], s => strSlots (elemCount s v)
  | .stringToList, [v], _ => strLength v
  | .makeString, [.int n], _ => strSlots n.toNat
  | .makeString, [.int n, .char _], _ => strSlots n.toNat
  | .substring, v :: _, _ => strSlots (strLength v)
  | .stringAppend, vs, s => ((vs.mapM (Demos.Scheme.Semantics.Strings.strOf s)).map fun css =>
      strSlots css.flatten.length).getD 0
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
    ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, by show room m ≤ room m + _; omega,
      fun i hi => absurd hi (NewSlot.not_of_eq rfl rfl i)⟩⟩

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

/-! ## Allocations -/

/-- An allocation keeps every register but the arena, the allocation index, the value register,
and the free list. -/
theorem SameRegs.alloc {m M : Machine} (hs : SameRegs m M) (hM : Inv M) (h : 0 < room M)
    (kind a b c d : UInt64) : SameRegs m (allocSlot M kind a b c d) := by
  unfold SameRegs at hs ⊢
  rw [allocSlot_ok hM h]
  rw [hs]

/-- The registers of `EvalRegs`, the status, the chain of symbols, and the frame chain stay over
allocations. -/
theorem SameRegs.evalRegs {m M : Machine} (hs : SameRegs m M) : EvalRegs m M := by
  rw [hs]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem SameRegs.status {m M : Machine} (hs : SameRegs m M) : M.status = m.status := by
  rw [hs]

theorem SameRegs.syms {m M : Machine} (hs : SameRegs m M) : M.syms = m.syms := by
  rw [hs]

theorem SameRegs.k {m M : Machine} (hs : SameRegs m M) : M.k = m.k := by
  rw [hs]

theorem SameRegs.heap {m M : Machine} (hs : SameRegs m M) (H : Array Slot) :
    SameRegs m { M with heap := H } := by
  unfold SameRegs at hs ⊢
  rw [hs]

theorem SameRegs.val {m M : Machine} (hs : SameRegs m M) (V : UInt64) :
    SameRegs m { M with val := V } := by
  unfold SameRegs at hs ⊢
  rw [hs]

/-- A machine with no free slot has an empty free list and its index at the capacity. -/
theorem Inv.stuck {m : Machine} (hm : Inv m) (h : room m = 0) : m.free = NONE ∧ ¬ m.top < m.cap := by
  have hn : m.nfree.toNat = 0 := by unfold room at h; omega
  refine ⟨?_, fun hc => by have : m.top.toNat < m.cap.toNat := hc; unfold room at h; omega⟩
  by_contra hf
  obtain ⟨i, rest, hfs, -⟩ := hm.free_head hf
  have := hm.freeLen; rw [hfs, List.length_cons] at this; omega

/-- An allocation with an empty free list and the index at the capacity fails. -/
theorem allocSlot_stuck {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (kind a b c d : UInt64) : allocSlot m kind a b c d = fail m S_SPACE 0 := by
  unfold allocSlot; rw [ite_eq_right (by rw [hf]; decide), ite_eq_right h]

/-- A write of a slot of a run of allocations keeps the run. -/
theorem Allocs.set {m M : Machine} {n : Nat} (ha : Allocs m M n) (hM : Inv M) {i : Nat}
    (hi : ∃ q < n, i = Fresh m q) (hk : kindByte (M.heap[i]!).kind ≠ 0) (s' : Slot) :
    Allocs m { M with heap := M.heap.set! i s' } n where
  spent := ha.spent
  fresh q := by rw [fresh_set hM (not_free_of_kind hM hk) s' q]; exact ha.fresh q
  top := ha.top
  lt := ha.lt
  above := ha.above
  same j hj := by
    obtain ⟨q, hq, rfl⟩ := hi
    show (M.heap.set! (Fresh m q) s')[j]! = _
    by_cases hsz : Fresh m q < M.heap.size
    · rw [set_get hsz, ite_eq_right (hj q hq)]; exact ha.same j hj
    · rw [set_get_out hsz]; exact ha.same j hj

/-- An arena of no slots has no free slot: the index is 1 and the free list is empty. -/
theorem Inv.room_of_cap {m : Machine} (hm : Inv m) (hc : m.cap.toNat = 0) :
    room m = 0 ∧ m.top.toNat = 1 ∧ m.nfree.toNat = 0 := by
  have h1 := hm.top_le; have h2 := hm.top_pos
  have ht : m.top.toNat = 1 := by omega
  have hn : m.nfree.toNat = 0 := by
    rw [← hm.freeLen]
    cases e : freeSlots m with
    | nil => rfl
    | cons i rest =>
      have := hm.free_mem (show i ∈ freeSlots m by rw [e]; simp)
      omega
  unfold room; omega

/-- The test of `newString` and `newVector` before `K` chunks and a header: it holds, and the call
fails before any allocation, exactly when fewer than `K + 1` slots are free, but on an arena of no
slots, where the test fails and the first allocation fails. -/
theorem Inv.freeCount_test {m : Machine} (hm : Inv m) {K : UInt64}
    (hK : K.toNat < 18446744073709551615) :
    K ≥ freeCount m ↔ 1 ≤ m.cap.toNat ∧ room m ≤ K.toNat := by
  by_cases hc : 1 ≤ m.cap.toNat
  · rw [GE.ge, UInt64.le_iff_toNat_le, freeCount_toNat hm hc]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · obtain ⟨-, ht, hn⟩ := hm.room_of_cap (by omega)
    have hc0 : m.cap = 0 := UInt64.toNat_inj.mp (by show m.cap.toNat = 0; omega)
    have ht1 : m.top = 1 := UInt64.toNat_inj.mp (by show m.top.toNat = 1; omega)
    have hn0 : m.nfree = 0 := UInt64.toNat_inj.mp (by show m.nfree.toNat = 0; omega)
    have hf : (freeCount m).toNat = 18446744073709551615 := by
      unfold freeCount; rw [hc0, ht1, hn0]; rfl
    rw [GE.ge, UInt64.le_iff_toNat_le, hf]
    omega

/-- With no free slot, every allocation fails and the failure stays. -/
theorem allocSlot_none {m : Machine} (hm : Inv m) (hl : m.status = 0) (h : room m = 0) :
    ∀ M : Machine, (M = m ∨ M = fail m S_SPACE 0) → ∀ kind a b c d : UInt64,
      allocSlot M kind a b c d = fail m S_SPACE 0 := by
  have hfi : Inv (fail m S_SPACE 0) := by
    rw [fail_of_zero hl]; exact hm.of_eq rfl rfl rfl rfl rfl rfl
  have hfr : room (fail m S_SPACE 0) = 0 := by rw [fail_of_zero hl]; exact h
  have hfs : (fail m S_SPACE 0).status ≠ 0 := by
    rw [fail_of_zero hl]; show S_SPACE ≠ 0; decide
  rintro M (rfl | rfl) kind a b c d
  · exact allocSlot_full hm h _ _ _ _ _
  · rw [allocSlot_full hfi hfr, fail_of_status hfs]

namespace Str

/-! The slots of the first `C` allocations from `m`, the last first, are `freshSlots m C` of
`EvalMap.lean`: the chunks of a string or a vector that `newString` or `newVector` allocates, from
its first chunk. -/

theorem freshSlots_succ (m : Machine) (C : Nat) :
    freshSlots m (C + 1) = Fresh m C :: freshSlots m C := by
  simp [freshSlots, List.range_succ]

theorem mem_freshSlots_iff {m : Machine} {C x : Nat} :
    x ∈ freshSlots m C ↔ ∃ q < C, x = Fresh m q := by
  unfold freshSlots
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem freshSlots_nodup {m : Machine} (hm : Inv m) (C : Nat) : (freshSlots m C).Nodup := by
  unfold freshSlots
  exact (List.nodup_reverse.mpr List.nodup_range).map fun a b e => fresh_inj hm e

/-- The slot of allocation `C` is none of the slots of the allocations before it. -/
theorem fresh_not_mem {m : Machine} (hm : Inv m) (C : Nat) : Fresh m C ∉ freshSlots m C :=
  fun h => by
    obtain ⟨q, hq, e⟩ := mem_freshSlots_iff.mp h
    have := fresh_inj hm e; omega

end Str

/-! ## Writes into fresh chunks -/

/-- `chainSlots` through field `a` reads field `a` alone. -/
theorem chainSlots_congr_a {h h' : Array Slot} (ha : ∀ x : Nat, (h'[x]!).a = (h[x]!).a) :
    ∀ n w, chainSlots h' Slot.a n w = chainSlots h Slot.a n w
  | 0, _ => rfl
  | n + 1, w => by
    unfold chainSlots; rw [ha, chainSlots_congr_a ha n]

/-- Writes that keep the kind word and field `a` of every slot keep the shape. -/
theorem Inv.of_kind_a {m : Machine} (hm : Inv m) {H : Array Slot} (hsz : H.size = m.heap.size)
    (hka : ∀ x : Nat, (H[x]!).kind = (m.heap[x]!).kind ∧ (H[x]!).a = (m.heap[x]!).a) :
    Inv { m with heap := H } := by
  have hfs : freeSlots { m with heap := H } = freeSlots m :=
    chainSlots_congr_a (fun x => (hka x).2) _ _
  refine ⟨hsz.trans hm.size, hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.len_le,
    hm.outCap_le, ?_, by rw [hfs]; exact hm.freeLen, ?_, ?_⟩
  · rw [hfs]; exact hm.freeList.congr fun i _ => (hka i).2
  · rw [hfs]; intro i hi; show (H[i]!).kind = 0; rw [(hka i).1]; exact hm.freeKind i hi
  · intro i hi; show (H[i]!).kind &&& MARKED = 0; rw [(hka i).1]; exact hm.unmarked i hi

/-- Writes into chunks that keep the kind word and field `a` of every slot keep every link. -/
theorem linksTo_write {h H : Array Slot} {cs : List Nat}
    (hka : ∀ x : Nat, (H[x]!).kind = (h[x]!).kind ∧ (H[x]!).a = (h[x]!).a)
    (hout : ∀ x, x ∉ cs → H[x]! = h[x]!) (hcs : ∀ x ∈ cs, kindByte (h[x]!).kind = K_CHUNK)
    (i c : Nat) : LinksTo H i c ↔ LinksTo h i c := by
  by_cases hi : i ∈ cs
  · have hkb := hcs i hi
    unfold LinksTo
    rw [(hka i).1, (hka i).2, hkb]
    constructor
    · rintro (⟨hk | hk, _⟩ | h)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact Or.inr h
    · rintro (⟨hk | hk, _⟩ | h)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact Or.inr h
  · unfold LinksTo; rw [hout i hi]

/-- Writes into chunks that were not in use at the start, keeping the kind word and field `a` of
every slot, extend the arena as before when the extension put no vector in use. -/
theorem Ext.write {m M : Machine} (hx : Ext m M) {cs : List Nat} {H : Array Slot}
    (hsz : H.size = M.heap.size)
    (hka : ∀ x : Nat, (H[x]!).kind = (M.heap[x]!).kind ∧ (H[x]!).a = (M.heap[x]!).a)
    (hout : ∀ x, x ∉ cs → H[x]! = M.heap[x]!)
    (hcs : ∀ x ∈ cs, ¬ Used m.heap m.top.toNat x ∧ 1 ≤ x ∧ kindByte (M.heap[x]!).kind = K_CHUNK)
    (hnv : ∀ i, NewIn m M i → kindByte (M.heap[i]!).kind ≠ K_VECTOR) :
    Ext m { M with heap := H } where
  inv := hx.inv.of_kind_a hsz hka
  live := hx.live
  top := hx.top
  agree i hi := by
    rw [show H[i]! = M.heap[i]! from hout i (fun hm => (hcs i hm).1 hi)]
    exact hx.agree i hi
  zero := by
    rw [show H[0]! = M.heap[0]! from hout 0 (fun hm => by have := (hcs 0 hm).2.1; omega)]
    exact hx.zero
  noSym i hi := by
    have hu : NewIn m M i := ⟨hi.1, hi.2.1, hi.2.2.1, by rw [← (hka i).1]; exact hi.2.2.2⟩
    show kindByte (H[i]!).kind ≠ K_SYMBOL
    rw [(hka i).1]; exact hx.noSym i hu
  regs := hx.regs
  syms := hx.syms
  links hl := by
    have hlM := hx.links hl
    have hiff := linksTo_write hka hout fun x hx' => (hcs x hx').2.2
    refine ⟨fun i c hi1 hi hc hli => ?_, fun i j c hi1 hj1 hi hj hc1 hc hli hlj =>
      hlM.2 i j c hi1 hj1 hi hj hc1 hc ((hiff i c).mp hli) ((hiff j c).mp hlj)⟩
    rcases hlM.1 i c hi1 hi hc ((hiff i c).mp hli) with h0 | hu
    · exact Or.inl h0
    · exact Or.inr ⟨hu.1, hu.2.1, by show kindByte (H[c]!).kind ≠ 0; rw [(hka c).1]; exact hu.2.2⟩
  newOk i hi := by
    have hu : NewIn m M i := ⟨hi.1, hi.2.1, hi.2.2.1, by rw [← (hka i).1]; exact hi.2.2.2⟩
    by_cases hs : kindByte (M.heap[i]!).kind = K_STRING
    · have hni : i ∉ cs := fun hm => by
        have := (hcs i hm).2.2; rw [hs] at this; exact absurd this (by decide)
      exact (hx.newOk i hu).congr_ka hka (hout i hni) (hnv i hu)
    · have hk : kindByte (H[i]!).kind = kindByte (M.heap[i]!).kind := by rw [(hka i).1]
      exact NewSlot.Ok.of_kind (by rw [hk]; exact (hx.newOk i hu).1.1) (by rw [hk]; exact hs)
        (by rw [hk]; exact hnv i hu)

/-! ## Links of fresh chunks -/

/-- Allocations each of which links to no slot but that of the allocation before it keep the links
of chunks. -/
theorem Allocs.chunkLinks {m M : Machine} {n : Nat} (hm : Inv m) (ha : Allocs m M n)
    (hlk : ChunkLinks m.heap m.top.toNat)
    (hnew : ∀ q < n, ∀ c, c < 2 ^ 61 → LinksTo M.heap (Fresh m q) c →
      c = 0 ∨ (1 ≤ q ∧ c = Fresh m (q - 1)))
    (hkind : ∀ q < n, kindByte (M.heap[Fresh m q]!).kind ≠ 0) :
    ChunkLinks M.heap M.top.toNat := by
  have hcases : ∀ i, i < M.top.toNat → (∃ q < n, i = Fresh m q) ∨
      (i < m.top.toNat ∧ M.heap[i]! = m.heap[i]!) := by
    intro i hi
    by_cases hf : ∃ q < n, i = Fresh m q
    · exact Or.inl hf
    · have hne : ∀ q < n, i ≠ Fresh m q := fun q hq e => hf ⟨q, hq, e⟩
      refine Or.inr ⟨?_, ha.same i hne⟩
      by_contra hge
      obtain ⟨q, hq, e⟩ := ha.above i (by omega) hi
      exact hne q hq e
  have hold : ∀ i c, 1 ≤ i → i < m.top.toNat → 1 ≤ c → c < 2 ^ 61 → LinksTo m.heap i c →
      Used m.heap m.top.toNat c := fun i c hi1 hi h1 hc hli => by
    rcases hlk.1 i c hi1 hi hc hli with h0 | hu
    · omega
    · exact hu
  have hfu : ∀ q < n, Used M.heap M.top.toNat (Fresh m q) := fun q hq =>
    ⟨fresh_pos hm q, ha.lt q hq, hkind q hq⟩
  refine ⟨fun i c hi1 hi hc hli => ?_, fun i j c hi1 hj1 hi hj h1 hc hli hlj => ?_⟩
  · rcases hcases i hi with ⟨q, hq, rfl⟩ | ⟨hit, he⟩
    · rcases hnew q hq c hc hli with h0 | ⟨hq1, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (hfu (q - 1) (by omega))
    · rcases hlk.1 i c hi1 hit hc ((LinksTo.congr he).mp hli) with h0 | hu
      · exact Or.inl h0
      · exact Or.inr ⟨hu.1, by have := hu.2.1; have := ha.top; omega,
          by rw [ha.used hm hu]; exact hu.2.2⟩
  · rcases hcases i hi with ⟨q, hq, rfl⟩ | ⟨hit, he⟩ <;>
      rcases hcases j hj with ⟨q', hq', rfl⟩ | ⟨hjt, he'⟩
    · rcases hnew q hq c hc hli with h0 | ⟨hq1, rfl⟩
      · omega
      · rcases hnew q' hq' _ hc hlj with h0' | ⟨hq1', e⟩
        · have := fresh_pos hm (q - 1); omega
        · have := fresh_inj hm e; rw [show q = q' by omega]
    · rcases hnew q hq c hc hli with h0 | ⟨hq1, rfl⟩
      · omega
      · exact absurd (hold j _ hj1 hjt h1 hc ((LinksTo.congr he').mp hlj)) (fresh_not_used hm _)
    · rcases hnew q' hq' c hc hlj with h0 | ⟨hq1, rfl⟩
      · omega
      · exact absurd (hold i _ hi1 hit h1 hc ((LinksTo.congr he).mp hli)) (fresh_not_used hm _)
    · exact hlk.2 i j c hi1 hj1 hit hjt h1 hc ((LinksTo.congr he).mp hli)
        ((LinksTo.congr he').mp hlj)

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
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [str_step src hc, str_stepIO]
  cases hacc : op.arity.accepts args.length with
  | true =>
    simp only [ite_true]
    exact h op T src φ m tag args k s w hT hc hw hacc
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Str.error he hw .arity fun _ h => nomatch h

end Demos.Scheme.Refinement
