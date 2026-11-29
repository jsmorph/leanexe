module

public import Demos.Scheme.Semantics.Expand
public import Demos.Scheme.Semantics.Read

@[expose] public section

/-! The values, stores, continuation frames, and configurations of the reference semantics, and
the operations on them that the rules of `Demos/Scheme/Semantics/Machine.lean` and the families of
standard procedures share.

Values follow the domains of §7.2.2.  A pair denotes two locations and a mutability flag
(Ep = L × L × T), and a vector or a string denotes the locations of its elements with the flag
(Ev, Es).  A vector and a string also carry an identity location, since §6.2 leaves `eqv?` of two
empty vectors or strings unspecified and the profile makes every vector and string a distinct
object.  A procedure carries the identity location of §7.2's F = L × (E* → K → C) and its
behavior: a closure, a standard procedure, or an escape procedure that holds a continuation.

A store is a list of values, and a location is in use exactly when it is below the list's length,
so the allocator `alloc` meets §7.2's axiom for `new`.  An environment maps variables to
locations, and the top-level environment maps symbols to locations (§5.2.1).  A continuation is a
list of frames, each of which records the pending work of one rule with the values it holds, and
no rule changes a frame, so an escape procedure that holds a continuation resumes the work as it
was when `call-with-current-continuation` captured it. -/

namespace Demos.Scheme.Semantics

open Numeric

/-- Locations (§7.2.2's L). -/
abbrev Loc := Nat

mutual

/-- Values (§7.2.2's expressed values E). -/
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  | flo (x : Float)
  | char (c : UInt8)
  | sym (s : Sym)
  | nil
  | unspecified
  | undefined
  | pair (car cdr : Loc) (mutable : Bool)
  | vec (tag : Loc) (elems : List Loc) (mutable : Bool)
  | str (tag : Loc) (chars : List Loc) (mutable : Bool)
  | proc (tag : Loc) (p : Proc)

/-- The behavior of a procedure. -/
inductive Proc where
  | closure (fixed : List Var) (rest : Option Var) (body : List Expr) (last : Expr)
      (env : List (Var × Loc))
  | prim (p : Prim)
  | escape (k : List Frame)

/-- The frames of a continuation. -/
inductive Frame where
  /-- The operator of a call is under evaluation. -/
  | fn (args : List Expr) (env : List (Var × Loc))
  /-- An operand is under evaluation, after the operator `f` and the operands `done`. -/
  | arg (f : Val) (done : List Val) (rest : List Expr) (env : List (Var × Loc))
  /-- The test of an `if` is under evaluation. -/
  | branch (t e : Expr) (env : List (Var × Loc))
  /-- A command of a body is under evaluation. -/
  | seq (cmds : List Expr) (last : Expr) (env : List (Var × Loc))
  /-- The expression of a `set!` is under evaluation. -/
  | assign (x : Var) (env : List (Var × Loc))
  /-- The expression of a top-level definition is under evaluation. -/
  | define (x : Sym)
  /-- The rest of the program: the forms of the current datum and the expanded later data. -/
  | top (pending : List TopForm) (rest : List (Except SyntaxError (List TopForm)))
  /-- A call of `map`'s procedure is under evaluation, with the remaining lists and the earlier
  results. -/
  | map (f : Val) (lists : List Val) (done : List Val)
  /-- A call of `for-each`'s procedure is under evaluation, with the remaining lists. -/
  | forEach (f : Val) (lists : List Val)

end

instance : Inhabited Val := ⟨.unspecified⟩

/-- Environments (§7.2.2's U). -/
abbrev Env := List (Var × Loc)

/-- A store and the top-level environment. -/
structure State where
  store : List Val
  globals : List (Sym × Loc)

/-- The errors that the rules signal. -/
inductive RunError where
  | unbound (s : Sym)
  | undefinedVariable
  | notProcedure
  | arity
  | wrongType
  | immutable
  | divideByZero
  | index
  deriving DecidableEq, Repr

/-- The faults that end a run. -/
inductive Fault where
  | read (e : ReadError) (pos : Nat)
  | syntax (e : SyntaxError)
  | error (e : RunError)
  | restriction (r : Restriction)
  deriving DecidableEq, Repr

/-- The configurations of the machine. -/
inductive Config where
  | eval (e : Expr) (env : Env) (k : List Frame) (s : State)
  | apply (f : Val) (args : List Val) (k : List Frame) (s : State)
  | ret (v : Val) (k : List Frame) (s : State)
  | halt (v : Val) (s : State)
  | fault (f : Fault)

namespace State

/-- The value at a location. -/
def read (s : State) (l : Loc) : Val := s.store.getD l .undefined

def write (s : State) (l : Loc) (v : Val) : State := { s with store := s.store.set l v }

/-- A fresh location holding `v` (§7.2's `new` and `update`). -/
def alloc (s : State) (v : Val) : Loc × State := (s.store.length, { s with store := s.store ++ [v] })

/-- Fresh locations holding the values, in order. -/
def allocAll (s : State) : List Val → List Loc × State
  | [] => ([], s)
  | v :: vs =>
    let (l, s) := s.alloc v
    let (ls, s) := s.allocAll vs
    (l :: ls, s)

/-- The location of a top-level variable. -/
def global (s : State) (x : Sym) : Option Loc := s.globals.lookup x

/-- A fresh pair (§7.2's `cons`). -/
def cons (s : State) (a d : Val) (m : Bool) : Val × State :=
  let (la, s) := s.alloc a
  let (ld, s) := s.alloc d
  (.pair la ld m, s)

/-- A list of fresh mutable pairs with the values and the tail `t`. -/
def listTail (s : State) : List Val → Val → Val × State
  | [], t => (t, s)
  | v :: vs, t =>
    let (r, s) := s.listTail vs t
    s.cons v r true

/-- A proper list of fresh mutable pairs with the values. -/
def list (s : State) (vs : List Val) : Val × State := s.listTail vs .nil

/-- The elements of a proper list, with at most `fuel` pairs. -/
def elemsAux (s : State) : Nat → Val → Option (List Val)
  | _, .nil => some []
  | fuel + 1, .pair a d _ => (s.elemsAux fuel (s.read d)).map (s.read a :: ·)
  | _, _ => none

/-- The elements of a proper list, or `none` for any other value, a circular list included. -/
def elems? (s : State) (v : Val) : Option (List Val) := s.elemsAux (s.store.length + 1) v

/-- The pairs of a proper list, first first. -/
def pairsAux (s : State) : Nat → Val → Option (List Val)
  | _, .nil => some []
  | fuel + 1, p@(.pair _ d _) => (s.pairsAux fuel (s.read d)).map (p :: ·)
  | _, _ => none

def pairs? (s : State) (v : Val) : Option (List Val) := s.pairsAux (s.store.length + 1) v

mutual

/-- The object of a datum in fresh locations, with the mutability flag `m`. -/
def ofDatum (s : State) (m : Bool) : Datum → Val × State
  | .bool b => (.bool b, s)
  | .int n => (.int n, s)
  | .flo x => (.flo x, s)
  | .char c => (.char c, s)
  | .sym x => (.sym x, s)
  | .nil => (.nil, s)
  | .str cs =>
    let (tag, s) := s.alloc .unspecified
    let (ls, s) := s.allocAll (cs.map Val.char)
    (.str tag ls m, s)
  | .pair a d =>
    let (va, s) := s.ofDatum m a
    let (vd, s) := s.ofDatum m d
    s.cons va vd m
  | .vec elems =>
    let (tag, s) := s.alloc .unspecified
    let (ls, s) := s.ofElems m elems
    (.vec tag ls m, s)

/-- The locations of the objects of a vector's elements. -/
def ofElems (s : State) (m : Bool) : Datum → List Loc × State
  | .pair a d =>
    let (v, s) := s.ofDatum m a
    let (l, s) := s.alloc v
    let (ls, s) := s.ofElems m d
    (l :: ls, s)
  | _ => ([], s)

end

end State

mutual

/-- The expression with each compound literal replaced by the location of its object, which the
store holds immutable (§3.5, §4.1.2).  The literal then denotes one object at every evaluation. -/
def allocExpr (s : State) : Expr → Expr × State
  | .const (.datum d) =>
    if d.compound then
      let (v, s) := s.ofDatum false d
      let (l, s) := s.alloc v
      (.const (.lit l), s)
    else (.const (.datum d), s)
  | .const k => (.const k, s)
  | .var x => (.var x, s)
  | .app f args =>
    let (f, s) := allocExpr s f
    let (args, s) := allocExprs s args
    (.app f args, s)
  | .lam fs r body last =>
    let (body, s) := allocExprs s body
    let (last, s) := allocExpr s last
    (.lam fs r body last, s)
  | .ite c t e =>
    let (c, s) := allocExpr s c
    let (t, s) := allocExpr s t
    let (e, s) := allocExpr s e
    (.ite c t e, s)
  | .set x e =>
    let (e, s) := allocExpr s e
    (.set x e, s)

def allocExprs (s : State) : List Expr → List Expr × State
  | [] => ([], s)
  | e :: es =>
    let (e, s) := allocExpr s e
    let (es, s) := allocExprs s es
    (e :: es, s)

end

def allocTops (s : State) : List TopForm → List TopForm × State
  | [] => ([], s)
  | .expr e :: fs =>
    let (e, s) := allocExpr s e
    let (fs, s) := allocTops s fs
    (.expr e :: fs, s)
  | .define x e :: fs =>
    let (e, s) := allocExpr s e
    let (fs, s) := allocTops s fs
    (.define x e :: fs, s)

/-- The identity location of a standard procedure: the position of its first name in
`primNames`. -/
def primTag (p : Prim) : Loc := (primNames.findIdx? (·.2 == p)).getD 0

/-- The value of a standard procedure. -/
def primVal (p : Prim) : Val := .proc (primTag p) (.prim p)

/-- The initial state: the identity locations of the standard procedures, then the location of
each name of `primNames`, which holds its procedure. -/
def initState : State :=
  let n := primNames.length
  { store := List.replicate n .unspecified ++ primNames.map (fun (_, p) => primVal p)
    globals := (List.range n).zip primNames |>.map fun (i, (name, _)) => (name, n + i) }

def isFalse : Val → Bool
  | .bool false => true
  | _ => false

def isProc : Val → Bool
  | .proc .. => true
  | _ => false

def isPairVal : Val → Bool
  | .pair .. => true
  | _ => false

def isNilVal : Val → Bool
  | .nil => true
  | _ => false

/-- `eqv?` (§6.2, §7.2's `eqv`): atoms by value, binary64 values by their bits, so that `-0.0`
and `0.0` differ and the one NaN of Lean's model equals itself, pairs by their two locations, and
vectors, strings, and procedures by their identity locations. -/
def eqv : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .flo a, .flo b => a.toBits == b.toBits
  | .char a, .char b => a == b
  | .sym a, .sym b => a == b
  | .nil, .nil | .unspecified, .unspecified | .undefined, .undefined => true
  | .pair a d _, .pair a' d' _ => a == a' && d == d'
  | .vec t _ _, .vec t' _ _ | .str t _ _, .str t' _ _ | .proc t _, .proc t' _ => t == t'
  | _, _ => false

/-- An exact integer result under the profile's restriction (§6.5.3). -/
def numResult (P : Profile) (n : Int) : Except Fault Val :=
  if P.representable n then .ok (.int n) else .error (.restriction .range)

/-- The number of a value, if it is one. -/
def Val.num? : Val → Option Binary64.Num
  | .int n => some (.int n)
  | .flo x => some (.flo x)
  | _ => none

def Val.isFlo : Val → Bool
  | .flo _ => true
  | _ => false

/-- The numeric layer applied to values: a type predicate accepts any object, and every other
procedure requires numbers.  A procedure with an inexact argument follows
`Demos.Scheme.Semantics.Binary64.eval`. -/
def applyNumeric (P : Profile) (op : Op) (args : List Val) : Except Fault Val :=
  if op.isPredicate then
    match args with
    | [.int _] => .ok (.bool true)
    | [.flo x] => .ok (.bool (Binary64.predicate op x))
    | _ => .ok (.bool false)
  else if args.any Val.isFlo then
    match args.mapM Val.num? with
    | none => .error (.error .wrongType)
    | some xs =>
      match Binary64.eval P op xs with
      | .num (.int n) => numResult P n
      | .num (.flo x) => .ok (.flo x)
      | .bool b => .ok (.bool b)
      | .divideByZero => .error (.error .divideByZero)
      | .wrongType => .error (.error .wrongType)
      | .restriction r => .error (.restriction r)
      | .arity => .error (.error .arity)
  else
    let ints := args.filterMap fun | .int n => some n | _ => none
    if ints.length != args.length then .error (.error .wrongType)
    else match eval op ints with
      | .int n => numResult P n
      | .bool b => .ok (.bool b)
      | .divideByZero => .error (.error .divideByZero)
      | .notInteger => .error (.restriction .notInteger)
      | .arity => .error (.error .arity)

/-- The value after the operations of a `c…r` path. -/
def cxrWalk (s : State) : List Bool → Val → Except Fault Val
  | [], v => .ok v
  | b :: bs, .pair a d _ => cxrWalk s bs (s.read (if b then a else d))
  | _ :: _, _ => .error (.error .wrongType)

/-- The first pair of `ps` whose car meets `test`, or `#f`. -/
def memFind (s : State) (test : Val → Bool) : List Val → Val
  | [] => .bool false
  | p@(.pair a _ _) :: ps => if test (s.read a) then p else memFind s test ps
  | _ :: ps => memFind s test ps

/-- The first element of an association list whose car meets `test`, or `#f`. -/
def assFind (s : State) (test : Val → Bool) : List Val → Val
  | [] => .bool false
  | p@(.pair a _ _) :: ps => if test (s.read a) then p else assFind s test ps
  | _ :: ps => assFind s test ps

end Demos.Scheme.Semantics
