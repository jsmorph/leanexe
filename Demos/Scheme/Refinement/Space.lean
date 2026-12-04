module

public import Demos.Scheme.Semantics.Console

@[expose] public section

/-! The space of a configuration of the reference semantics, after Clinger's "Proper tail recursion
and space efficiency" (PLDI 1998): the storage that a configuration reaches, with linked
environments (his Figure 8), so that bindings that closures share count once.

`RLoc c l` states that the configuration `c` reaches the location `l`: from the literals of its
expression, its environment, its value, its arguments, its continuation (with the literals of the
pending forms of the frame of the top level, and without the later data, whose literals the
reference allocates before the run and whose objects the program's text accounts for), the
environments, literals, and continuations of the closures and escapes among them, the top-level
variables, and the identities of the standard procedures, and from the content of every location
it reaches.

`space c` counts the configuration's registers and frames (`cfgSize`: each frame 1 and the lengths
of its lists of expressions and values, and the arguments of a call), 1 for each location in the
store that `c` reaches, the length plus 1 of each distinct spelling of a symbol that `c` holds,
and the continuation of each distinct escape that `c` holds, an escape being its identity with its
continuation.  A string or a vector counts through the locations of its elements, so an object
counts once however many values refer to it; the frames of an escape's continuation count once for
each escape that holds them.  The environment is the reference's list of bindings, which keeps a
binding that an inner binding of the same variable shadows, as the machine's chain of cells does.
Clinger's Figure 8 counts the graph of the environment, which drops it (question 39). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

mutual

/-- The literal locations of an expression's constants, in the order of `allocExpr`. -/
def exprLits : Expr → List Loc
  | .const (.lit l) => [l]
  | .const _ => []
  | .var _ => []
  | .app f args => exprLits f ++ exprsLits args
  | .lam _ _ body last => exprsLits body ++ exprLits last
  | .ite c t e => exprLits c ++ exprLits t ++ exprLits e
  | .set _ e => exprLits e

def exprsLits : List Expr → List Loc
  | [] => []
  | e :: es => exprLits e ++ exprsLits es

end

/-- The literal locations of a top-level form. -/
def topLits : TopForm → List Loc
  | .expr e => exprLits e
  | .define _ e => exprLits e

/-- The literal locations of a list of top-level forms. -/
def topsLits : List TopForm → List Loc
  | [] => []
  | f :: fs => topLits f ++ topsLits fs

/-- The locations of an environment's bindings. -/
def envLocs (ρ : Env) : List Loc := ρ.map Prod.snd

mutual

/-- The locations that a value holds directly: the car and the cdr of a pair, the identity and the
elements of a string or a vector, the identity of a procedure, the bindings and the literals of a
closure, and the locations of an escape's continuation. -/
def valLocs : Val → List Loc
  | .pair a d _ => [a, d]
  | .str tag ls _ => tag :: ls
  | .vec tag ls _ => tag :: ls
  | .proc tag p => tag :: procLocs p
  | _ => []

def procLocs : Proc → List Loc
  | .closure _ _ body last ρ => envLocs ρ ++ exprsLits body ++ exprLits last
  | .prim _ => []
  | .escape k => kontLocs k

/-- The locations that a frame holds: its expressions' literals, its environment's bindings, the
locations of its values, and for the frame of the top level the literals of the pending forms. -/
def frameLocs : Frame → List Loc
  | .fn args ρ => exprsLits args ++ envLocs ρ
  | .arg f done rest ρ => valLocs f ++ valsLocs done ++ exprsLits rest ++ envLocs ρ
  | .branch t e ρ => exprLits t ++ exprLits e ++ envLocs ρ
  | .seq cmds last ρ => exprsLits cmds ++ exprLits last ++ envLocs ρ
  | .assign _ ρ => envLocs ρ
  | .define _ => []
  | .top pending _ => topsLits pending
  | .map f lists done => valLocs f ++ valsLocs lists ++ valsLocs done
  | .forEach f lists => valLocs f ++ valsLocs lists

def kontLocs : List Frame → List Loc
  | [] => []
  | f :: k => frameLocs f ++ kontLocs k

def valsLocs : List Val → List Loc
  | [] => []
  | v :: vs => valLocs v ++ valsLocs vs

end

/-- The state of a configuration that has one. -/
def cfgState : Config → Option State
  | .eval _ _ _ s => some s
  | .apply _ _ _ s => some s
  | .ret _ _ s => some s
  | .halt _ s => some s
  | .fault _ => none

/-- The identity locations of the standard procedures, which a rule may name without reading them
from the store (`primVal`, the constants that the expander writes, and the continuations of
`equal?`, `member`, and `assoc`). -/
def primLocs : List Loc :=
  List.range Demos.Scheme.Semantics.primNames.length ++
    Demos.Scheme.Semantics.unnamedPrims.map Demos.Scheme.Semantics.primTag

/-- The locations that a configuration holds outside the store, the top-level variables' and the
standard procedures' identities among them. -/
def cfgRoots : Config → List Loc
  | .eval e ρ k s => exprLits e ++ envLocs ρ ++ kontLocs k ++ s.globals.map Prod.snd ++ primLocs
  | .apply f args k s =>
    valLocs f ++ valsLocs args ++ kontLocs k ++ s.globals.map Prod.snd ++ primLocs
  | .ret v k s => valLocs v ++ kontLocs k ++ s.globals.map Prod.snd ++ primLocs
  | .halt v s => valLocs v ++ s.globals.map Prod.snd ++ primLocs
  | .fault _ => []

/-- The configuration `c` reaches the location `l`: a root, or a location that the content of a
reached location holds. -/
inductive RLoc (c : Config) : Loc → Prop
  | root {l : Loc} : l ∈ cfgRoots c → RLoc c l
  | step {l l' : Loc} {s : State} : RLoc c l → cfgState c = some s → l' ∈ valLocs (s.read l) →
      RLoc c l'

/-- The size of a frame: 1, and the number of its expressions and of its values. -/
def frameSize : Frame → Nat
  | .fn args _ => args.length + 1
  | .arg _ done rest _ => done.length + rest.length + 2
  | .branch _ _ _ => 3
  | .seq cmds _ _ => cmds.length + 2
  | .assign _ _ => 1
  | .define _ => 1
  | .top pending _ => pending.length + 1
  | .map _ lists done => lists.length + done.length + 2
  | .forEach _ lists => lists.length + 2

/-- The size of a continuation: the sum of its frames' sizes. -/
def kontSize : List Frame → Nat
  | [] => 0
  | f :: k => frameSize f + kontSize k

/-- The size of a configuration's registers and continuation. -/
def cfgSize : Config → Nat
  | .eval _ _ k _ => kontSize k + 1
  | .apply _ args k _ => args.length + 1 + kontSize k
  | .ret _ k _ => kontSize k + 1
  | .halt _ _ => 1
  | .fault _ => 0

mutual

/-- A value with the values inside an escape's continuation, recursively. -/
def valVals : Val → List Val
  | v@(.proc _ (.escape k)) => v :: kontVals k
  | v => [v]

/-- The values that a frame holds, with those inside escapes' continuations. -/
def frameVals : Frame → List Val
  | .arg f done _ _ => valVals f ++ valsVals done
  | .map f lists done => valVals f ++ valsVals lists ++ valsVals done
  | .forEach f lists => valVals f ++ valsVals lists
  | _ => []

def kontVals : List Frame → List Val
  | [] => []
  | f :: k => frameVals f ++ kontVals k

def valsVals : List Val → List Val
  | [] => []
  | v :: vs => valVals v ++ valsVals vs

end

/-- The values that a configuration holds outside the store, with those inside escapes'
continuations. -/
def cfgVals : Config → List Val
  | .eval _ _ k _ => kontVals k
  | .apply f args k _ => valVals f ++ valsVals args ++ kontVals k
  | .ret v k _ => valVals v ++ kontVals k
  | .halt v _ => valVals v
  | .fault _ => []

open Classical in
/-- The locations in the store that `c` reaches. -/
noncomputable def rlocs (c : Config) : List Loc :=
  match cfgState c with
  | some s => (List.range s.store.length).filter fun l => decide (RLoc c l)
  | none => []

/-- The values that `c` holds or that the locations it reaches hold, with those inside escapes'
continuations. -/
noncomputable def allVals (c : Config) : List Val :=
  cfgVals c ++
    match cfgState c with
    | some s => (rlocs c).flatMap fun l => valVals (s.read l)
    | none => []

/-- The spelling of a symbol. -/
def symOf : Val → Option Sym
  | .sym x => some x
  | _ => none

/-- The identity and the continuation of an escape. -/
def escOf : Val → Option (Loc × List Frame)
  | .proc tag (.escape k) => some (tag, k)
  | _ => none

/-- The space of a configuration: the size of its registers and continuation, 1 for each location
in the store that it reaches, the length plus 1 of each distinct spelling of a symbol that it
holds, and the size of the continuation of each distinct escape that it holds, an escape being its
identity with its continuation.  A string's or a vector's length counts through its elements'
locations, and an object's identity location counts once however many values refer to it. -/
noncomputable def space (c : Config) : Nat :=
  open Classical in
  cfgSize c + (rlocs c).length +
    (((allVals c).filterMap symOf).eraseDups.map fun x => x.length + 1).sum +
    (((allVals c).filterMap escOf).eraseDups.map fun e => kontSize e.2).sum

/-- The configuration of the reference's run of the program `src` with an empty console input
after `k` rules. -/
def refConfig (src : List UInt8) (k : Nat) : Config :=
  (Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum k
    (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum src,
     Demos.Scheme.Semantics.Ports.World.start [])).1

end Demos.Scheme.Refinement
