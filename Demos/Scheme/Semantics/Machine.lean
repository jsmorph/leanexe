module

public import Demos.Scheme.Semantics.Strings
public import Demos.Scheme.Semantics.Float
public import Demos.Scheme.Semantics.Ports

@[expose] public section

/-! The source machine of the reference semantics: one deterministic step function over the
configurations of `Demos/Scheme/Semantics/Value.lean`, whose clauses are the rules.  `applyPrim`
passes a call of a procedure of the families `Strings.Op`, `Flonum.Op`, and `Ports.Op` to the rules
of `Demos/Scheme/Semantics/Strings.lean`, `Float.lean`, and `Ports.lean`.

The rules evaluate an operator before its operands and the operands from left to right (§4.1.3),
bind fresh locations for a call's arguments and fresh pairs for a rest list (§4.1.4), and pass a
call in tail position, the last expression of a body, and an arm of `if` the continuation of their
context. -/

namespace Demos.Scheme.Semantics

open Numeric

/-- A standard procedure other than `apply`, `map`, `for-each`, and
`call-with-current-continuation`, applied to arguments that meet its arity (§6). -/
def applySimple (P : Profile) (p : Prim) (args : List Val) (s : State) :
    Except Fault (Val × State) :=
  let pure (v : Val) : Except Fault (Val × State) := .ok (v, s)
  let wrong : Except Fault (Val × State) := .error (.error .wrongType)
  match p, args with
  | .not, [v] => pure (.bool (isFalse v))
  | .isBoolean, [v] => pure (.bool (match v with | .bool _ => true | _ => false))
  | .eq, [a, b] | .eqv, [a, b] => pure (.bool (eqv a b))
  | .isPair, [v] => pure (.bool (isPairVal v))
  | .cons, [a, b] => .ok (s.cons a b true)
  | .car, [.pair a _ _] => pure (s.read a)
  | .cdr, [.pair _ d _] => pure (s.read d)
  | .setCar, [.pair a _ m, v] => if m then .ok (.unspecified, s.write a v) else
      .error (.error .immutable)
  | .setCdr, [.pair _ d m, v] => if m then .ok (.unspecified, s.write d v) else
      .error (.error .immutable)
  | .cxr path, [v] => (cxrWalk s path v).map (·, s)
  | .isNull, [v] => pure (.bool (isNilVal v))
  | .isList, [v] => pure (.bool (s.elems? v).isSome)
  | .list, vs => .ok (s.list vs)
  | .length, [v] =>
    match s.elems? v with
    | some xs => (numResult P xs.length).map (·, s)
    | none => wrong
  | .append, vs =>
    match vs.reverse with
    | [] => pure .nil
    | last :: firstsRev =>
      match firstsRev.reverse.mapM s.elems? with
      | some xss => .ok (s.listTail xss.flatten last)
      | none => wrong
  | .reverse, [v] =>
    match s.elems? v with
    | some xs => .ok (s.list xs.reverse)
    | none => wrong
  | .listRef, [v, .int k] =>
    match s.elems? v with
    | some xs => if 0 ≤ k ∧ k < xs.length then pure (xs.getD k.toNat .undefined)
        else .error (.error .index)
    | none => wrong
  | .memq, [x, v] | .memv, [x, v] =>
    match s.pairs? v with
    | some ps => pure (memFind s (eqv x) ps)
    | none => wrong
  | .assq, [x, v] | .assv, [x, v] =>
    match s.elems? v with
    | some ps => if ps.all isPairVal then pure (assFind s (eqv x) ps) else wrong
    | none => wrong
  | .num op, vs => (applyNumeric P op vs).map (·, s)
  | .isProcedure, [v] => pure (.bool (isProc v))
  | .isVector, [v] => pure (.bool (match v with | .vec .. => true | _ => false))
  | .listToVector, [v] =>
    match s.elems? v with
    | some xs =>
      let (tag, s) := s.alloc .unspecified
      let (ls, s) := s.allocAll xs
      .ok (.vec tag ls true, s)
    | none => wrong
  | _, _ => wrong

/-- The location of a variable: its binding in the environment, or else its top-level
binding (§3.1). -/
def varLoc (ρ : Env) (s : State) (x : Var) : Option Loc :=
  match ρ.lookup x with
  | some l => some l
  | none =>
    match x with
    | .id y => s.global y
    | .temp _ => none

def unboundError (x : Var) : Fault :=
  .error (.unbound (match x with | .id y => y | .temp _ => []))

/-- The environment of a call: the formals bound to fresh locations that hold the arguments, and
the rest variable to a fresh list of the surplus arguments (§4.1.4), or `none` when the number of
arguments does not fit the formals. -/
def bindArgs : List Var → Option Var → List Val → Env → State → Option (Env × State)
  | [], none, [], ρ, s => some (ρ, s)
  | [], some r, vs, ρ, s =>
    let (lst, s) := s.list vs
    let (l, s) := s.alloc lst
    some ((r, l) :: ρ, s)
  | x :: xs, r, v :: vs, ρ, s =>
    let (l, s) := s.alloc v
    (bindArgs xs r vs ρ s).map fun (ρ', s') => ((x, l) :: ρ', s')
  | _, _, _, _, _ => none

/-- The evaluation of a body: its commands in order, then its last expression with the body's
continuation. -/
def enterBody (body : List Expr) (last : Expr) (ρ : Env) (k : List Frame) (s : State) : Config :=
  match body with
  | [] => .eval last ρ k s
  | c :: cs => .eval c ρ (.seq cs last ρ :: k) s

def carOf (s : State) : Val → Val
  | .pair a _ _ => s.read a
  | _ => .undefined

def cdrOf (s : State) : Val → Val
  | .pair _ d _ => s.read d
  | _ => .undefined

/-- The next call of `map`'s procedure on the cars of the lists, or the list of the results when
every list has ended (§6.9).  Lists that end at different elements, or a list that ends in another
object, signal an error. -/
def mapNext (f : Val) (lists : List Val) (done : List Val) (k : List Frame) (s : State) :
    Config :=
  if lists.all isPairVal then
    .apply f (lists.map (carOf s)) (.map f (lists.map (cdrOf s)) done :: k) s
  else if lists.all isNilVal then
    let (v, s) := s.list done
    .ret v k s
  else .fault (.error .wrongType)

/-- The next call of `for-each`'s procedure, from the first elements to the last (§6.9). -/
def forEachNext (f : Val) (lists : List Val) (k : List Frame) (s : State) : Config :=
  if lists.all isPairVal then
    .apply f (lists.map (carOf s)) (.forEach f (lists.map (cdrOf s)) :: k) s
  else if lists.all isNilVal then .ret .unspecified k s
  else .fault (.error .wrongType)

/-- A call of a standard procedure whose arguments meet its arity.  `apply` calls its procedure
with the elements of its list (§6.9, §7.2's `apply`), `call-with-current-continuation` calls its
procedure with a fresh escape procedure that holds the current continuation (§6.9, §7.2's
`cwcc`), `map` and `for-each` call their procedure on the elements in order, and a procedure of a
family follows its family's rules. -/
def applyPrim (P : Profile) (p : Prim) (args : List Val) (k : List Frame) (s : State) : Config :=
  match p, args with
  | .apply, [f, lst] =>
    if !isProc f then .fault (.error .wrongType) else
    match s.elems? lst with
    | some xs => .apply f xs k s
    | none => .fault (.error .wrongType)
  | .callcc, [f] =>
    if !isProc f then .fault (.error .wrongType) else
    let (tag, s) := s.alloc .unspecified
    .apply f [.proc tag (.escape k)] k s
  | .map, f :: lists => if !isProc f then .fault (.error .wrongType) else mapNext f lists [] k s
  | .forEach, f :: lists =>
    if !isProc f then .fault (.error .wrongType) else forEachNext f lists k s
  | .strings op, _ => Strings.apply P op args k s
  | .flonum op, _ => Flonum.apply P op args k s
  | .ports op, _ => Ports.apply P op args k s
  | _, _ =>
    match applySimple P p args s with
    | .ok (v, s) => .ret v k s
    | .error f => .fault f

/-- One rule of the machine.  `halt` and `fault` are final. -/
def step (P : Profile) : Config → Config
  | .eval e ρ k s =>
    match e with
    | .const c =>
      match c with
      | .datum d =>
        let (v, s) := s.ofDatum false d
        .ret v k s
      | .lit l => .ret (s.read l) k s
      | .undefined => .ret .undefined k s
      | .unspecified => .ret .unspecified k s
      | .prim p => .ret (primVal p) k s
    | .var x =>
      match varLoc ρ s x with
      | some l =>
        match s.read l with
        | .undefined => .fault (.error .undefinedVariable)
        | v => .ret v k s
      | none => .fault (unboundError x)
    | .app f args => .eval f ρ (.fn args ρ :: k) s
    | .lam fs r body last =>
      let (tag, s) := s.alloc .unspecified
      .ret (.proc tag (.closure fs r body last ρ)) k s
    | .ite c t e => .eval c ρ (.branch t e ρ :: k) s
    | .set x e => .eval e ρ (.assign x ρ :: k) s
  | .ret v k s =>
    match k with
    | [] => .halt v s
    | .fn args ρ :: k =>
      match args with
      | [] => .apply v [] k s
      | a :: as => .eval a ρ (.arg v [] as ρ :: k) s
    | .arg f done rest ρ :: k =>
      match rest with
      | [] => .apply f (done ++ [v]) k s
      | a :: as => .eval a ρ (.arg f (done ++ [v]) as ρ :: k) s
    | .branch t e ρ :: k => if isFalse v then .eval e ρ k s else .eval t ρ k s
    | .seq cmds last ρ :: k => enterBody cmds last ρ k s
    | .assign x ρ :: k =>
      match varLoc ρ s x with
      | some l => .ret .unspecified k (s.write l v)
      | none => .fault (unboundError x)
    | .define x :: k =>
      match s.global x with
      | some l => .ret .unspecified k (s.write l v)
      | none =>
        let (l, s) := s.alloc v
        .ret .unspecified k { s with globals := (x, l) :: s.globals }
    | .top pending rest :: k =>
      match pending with
      | .expr e :: tfs => .eval e [] (.top tfs rest :: k) s
      | .define x e :: tfs => .eval e [] (.define x :: .top tfs rest :: k) s
      | [] =>
        match rest with
        | [] => .halt v s
        | .error e :: _ => .fault (.syntax e)
        | .ok tfs :: rest => .ret v (.top tfs rest :: k) s
    | .map f lists done :: k => mapNext f lists (done ++ [v]) k s
    | .forEach f lists :: k => forEachNext f lists k s
  | .apply f args k s =>
    match f with
    | .proc _ (.closure fs r body last ρ) =>
      match bindArgs fs r args ρ s with
      | some (ρ', s') => enterBody body last ρ' k s'
      | none => .fault (.error .arity)
    | .proc _ (.prim p) =>
      if p.arity.accepts args.length then applyPrim P p args k s else .fault (.error .arity)
    | .proc _ (.escape k') =>
      match args with
      | [v] => .ret v k' s
      | _ => .fault (.error .arity)
    | _ => .fault (.error .notProcedure)
  | c => c

/-- The configuration after `n` rules, or the final configuration that an earlier rule
reached. -/
def run (P : Profile) : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
    match c with
    | .halt .. | .fault .. => c
    | _ => run P n (step P c)

/-- The rules lead from `c` to `c'`. -/
def Steps (P : Profile) (c c' : Config) : Prop := ∃ n, run P n c = c'

/-- The data of a program, each expanded with its literals allocated, or its syntax error. -/
def prepare : List Datum → State → List (Except SyntaxError (List TopForm)) × State
  | [], s => ([], s)
  | d :: ds, s =>
    match expandTop d with
    | .ok tfs =>
      let (tfs, s) := allocTops s tfs
      let (rest, s) := prepare ds s
      (.ok tfs :: rest, s)
    | .error e =>
      let (rest, s) := prepare ds s
      (.error e :: rest, s)

/-- The initial configuration of the program whose bytes are `src`: the program is read whole,
and each datum's forms run in order. -/
def start (P : Profile) (src : List UInt8) : Config :=
  match readProgram P src with
  | .error (.error e pos) => .fault (.read e pos)
  | .error (.restriction r) => .fault (.restriction r)
  | .ok ds =>
    let (forms, s) := prepare ds initState
    .ret .unspecified [.top [] forms] s

end Demos.Scheme.Semantics
