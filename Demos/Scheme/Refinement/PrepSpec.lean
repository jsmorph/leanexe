module

public import Demos.Scheme.Refinement.TopR
public import Demos.Scheme.Refinement.CodeFoot
public import Demos.Scheme.Refinement.RefReach
public import Demos.Scheme.Refinement.Fixed

@[expose] public section

/-! The preparation of the program in mode 2 and the start of the evaluation (part R7).

After the reading, the machine expands every datum of the program before the evaluation, as the
reference's `prepare` does (question 31).  `PrepSpec` states the run of the preparation: from the
end of the reading (`ReadOk`), the steps of the modes `PREP`, `PREPERR`, `TOPCODE`, and the
expander's reach the end of the program's pairs with the prepared program from `args`
(`PrepX`), or the outcome *out of space*.  `PrepX` relates the prepared program to the data and to
`expandTop`: each pair holds the chain of its datum's forms under the expander's constants, with
the literals on disjoint slots of the datum's representation, or the record of its syntax error.
The representations of the data and the pairs take disjoint slots (`F`).

`StartSpec` states the start of the evaluation: a map `φ` under which the prepared program
represents the entries of `prepare ds initState`, with the literals that `allocTops` allocates
placed in the constant nodes and in the slots of the data's representations, and under which the
machine meets `EvalOk` for the state that `prepare` returns. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-- An entry of the prepared program before the evaluation's map, for the datum `d` whose
representation lies at `wd`: the chain at `w` of the forms of `expandTop d` under the expander's
constants, every node a code node below `t`, with the literals of the forms on disjoint slots of
`d`'s representation, or the record of the syntax error of `expandTop d`. -/
def PrepXEntry (h : Array Slot) (t : Nat) (w wd : UInt64) (d : Datum) : Prop :=
  match Demos.Scheme.Semantics.expandTop d with
  | .ok fs =>
    (∃ N : Nat → Prop, (∀ i, N i → i < t ∧ kindByte (h[i]!).kind = K_CODE) ∧
      TopChainRep h t N (ExpConst h t) w fs) ∧ TopLitsIn h w fs (FootIn h wd d)
  | .error e => SynNode h t w e

/-- The prepared program from the pair `w` before the evaluation's map: for each datum `d` of `ds`
in order, a pair, immutable as the reader built it, whose field `a` holds the entry of `d`, with
`d`'s representation at some word.  `F` lists the pairs and the slots of the data's
representations. -/
inductive PrepX (h : Array Slot) (t : Nat) : UInt64 → List Datum → List Nat → Prop
  | nil : PrepX h t NILV [] []
  | cons {w wd : UInt64} {i : Nat} {n : UInt64} {d : Datum} {ds : List Datum} {F : List Nat} :
      Obj t w i → (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h t wd d →
      PrepXEntry h t (h[i]!).a wd d → PrepX h t (h[i]!).b ds F →
      PrepX h t w (d :: ds) (i :: (footList h wd d ++ F))

/-- The slots that the preparation of the data `ds` may allocate: each datum's expansion
(`topCost`) and the record of a syntax error. -/
def prepCost (ds : List Datum) : Nat := (ds.map fun d => topCost d + 1).sum

/-- The registers that the preparation uses: those of the expander, the walk `forms`, the first
pair `args`, and the free list; all others keep their values. -/
def PrepRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, x := m'.x, env := m'.env, val := m'.val,
                args := m'.args, nargs := m'.nargs, mode := m'.mode, k := m'.k,
                forms := m'.forms, status := m'.status, detail := m'.detail, loc := m'.loc,
                free := m'.free, nfree := m'.nfree }

/-- The machine at the end of the preparation of the data `ds`: the prepared program from `args`
with its slots `F` disjoint, and the facts of the reading that the evaluation needs (`EvalOk`):
interned symbols, the reader's symbols with their initial top-level words and ASCII spellings, the
chain of interned symbols, the links of chunks, the padding of vectors, and the ends of the chains
of chunks.  Every slot in use is fixed (`SlotsFixed`), as lemma B needs. -/
structure PrepOk (m : Machine) (ds : List Datum) (F : List Nat) : Prop where
  inv : Inv m
  live : m.status = 0
  prep : PrepX m.heap m.top.toNat m.args ds F
  nodup : F.Nodup
  syms : SymsUnique m.heap m.top.toNat
  symsOk : ReadSyms m.heap m.top.toNat
  chain : SymChain m.heap m.top.toNat m.syms
  links : ChunkLinks m.heap m.top.toNat
  pad : VecPad m.heap m.top.toNat
  ends : ChunkEnds m.heap m.top.toNat
  fixed : SlotsFixed m

/-- The statement of the preparation (part R7): from the end of the reading of `src` in mode 2,
with the data `ds`, each smaller than `2^24` constructors, the run reaches through steps of
`ReachOff` the outcome *out of space*, only when fewer than `prepCost ds` slots are free at the
start, or the mode `PREP` after the last pair (`forms = NILV`) above no frame, with the prepared
program and at most `prepCost ds` slots allocated. -/
def PrepSpec : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) (ds : List Datum),
    m.runMode = 2 → Inv m → ReadOk src m ds → (∀ d ∈ ds, datumSize d < 2 ^ 24) →
    ∃ n m', ReachOff names src n m m' ∧ PrepRegs m m' ∧
      ((m'.status = S_SPACE ∧ room m < prepCost ds) ∨
        (m'.mode = PREP ∧ m'.forms = NILV ∧ m'.k = NONE ∧ room m ≤ room m' + prepCost ds ∧
          ∃ F, PrepOk m' ds F))

/-- The statement of the start of the evaluation (part R7): at the end of the preparation of the
data `ds`, whose strings are ASCII, some map represents the entries and the state of
`prepare ds initState`: the prepared program from `args` (`PrepRep`) and the invariants of
evaluation (`EvalOk`) with the frame relation `TopR`. -/
def StartSpec : Prop :=
  ∀ (m : Machine) (ds : List Datum) (F : List Nat), PrepOk m ds F →
    (∀ d ∈ ds, AsciiStrings d) →
    ∃ φ, PrepRep φ m.heap m.top.toNat m.args
        (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1 ∧
      EvalOk φ TopR m (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2

end Demos.Scheme.Refinement
