module

public import Demos.Scheme.Refinement.Arena
public import Demos.Scheme.Semantics.Machine

@[expose] public section

/-! The representation of the reference semantics in the arena: the relations by which words and
slots of the executable interpreter represent the data that the reader produces, the code that the
expander produces, and the values, environments, continuations, and stores of the reference
machine, with the lemmas that keep them as the arena evolves.

Every relation takes the arena `h` and a bound `t`, the allocation index, and reads only slots in
use below `t`, each of a fixed kind other than 0, so an allocation, which takes a slot that is not
in use, keeps it.  A store location of the reference machine corresponds to a
place in the arena (`Place`): a field of a slot, such as the car of a pair or the value of a cell,
a byte of a string's chunk, the identity of an object, or the identity of a standard procedure.  A
map `φ` from locations to places, injective where defined, connects the two stores.  The value
relation `ValRep` states the shape of an object and the places of its locations, and `StoreRep`
states the contents of the places, so the relation of a cyclic structure is finite.

`Keep φ h t h'` is the evolution that the relations survive: every slot in use below `t` keeps its
kind, but that a symbol may gain the flag `ASSIGNED`, and a field changes only where a store write
may change it, at a place of `φ` in a field that holds a location's content.  The relations name
only slots in use, so a collection's free slots, which allocations reuse, are outside them.  An allocation, a write of a fresh slot of the expander, and a store write
of the evaluator each give `Keep`.  The kinds 12 to 14 of the tracks (flonum, port, engine) hold no
place today: a new kind that holds locations adds its fields to `storeField` and its constructors
to the relations, and the existing clauses do not change.

A standard procedure corresponds to a code of the machine by its name (`PrimRep`): the reference's
`primNames` and the machine's `entries` give the same name to the procedure and the code, so a
family's procedures join the relation when the family adds its names.  The three procedures without
names, which continue `equal?`, `member`, and `assoc`, correspond to their codes by `unnamedCodes`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Objects and chunks -/

/-- Field `f` of a slot: 0 is `a`, 1 is `b`, 2 is `c`, and 3 is `d`. -/
def _root_.Demos.Scheme.Machine.Slot.field (s : Slot) : Fin 4 → UInt64
  | 0 => s.a
  | 1 => s.b
  | 2 => s.c
  | 3 => s.d

/-- The slot with field `f` replaced by `w`. -/
def _root_.Demos.Scheme.Machine.Slot.set (s : Slot) : Fin 4 → UInt64 → Slot
  | 0, w => ⟨s.kind, w, s.b, s.c, s.d⟩
  | 1, w => ⟨s.kind, s.a, w, s.c, s.d⟩
  | 2, w => ⟨s.kind, s.a, s.b, w, s.d⟩
  | 3, w => ⟨s.kind, s.a, s.b, s.c, w⟩

/-- `w` refers to slot `i`, an object below `t`.  Slot 0 is no object. -/
def Obj (t : Nat) (w : UInt64) (i : Nat) : Prop := w = ref i ∧ 1 ≤ i ∧ i < t ∧ i < 2 ^ 24

/-- The chain of chunks from `c` passes through the slots `cs`, each a chunk below `t` whose kind
word meets `ok`, linked by field `a`. -/
def ChunkList (h : Array Slot) (t : Nat) (ok : UInt64 → Prop) : UInt64 → List Nat → Prop
  | _, [] => True
  | c, i :: cs => Obj t c i ∧ kindByte (h[i]!).kind = K_CHUNK ∧ ok (h[i]!).kind ∧
      ChunkList h t ok (h[i]!).a cs

/-- The kind word of a chunk of a string or a vector with the mutability flag `m`: the flag of
the object, so that `Keep` admits a store write into a mutable object's chunk and none into an
immutable object's. -/
def chunkOk (sub : UInt64) (m : Bool) (kind : UInt64) : Prop :=
  kind = if m then mkKind K_CHUNK sub 0 ||| MUTABLE else mkKind K_CHUNK sub 0

/-- Word `j` of the payload of the chunks `cs`, three to a chunk in fields `b`, `c`, and `d`. -/
def payload (h : Array Slot) (cs : List Nat) (j : Nat) : UInt64 :=
  (h[cs[j / 3]!]!).field ⟨j % 3 + 1, by omega⟩

/-- The kind word of a vector or a string with the mutability flag `m`. -/
def flagged (kind : UInt64) (m : Bool) : UInt64 := if m then mkKind kind 0 0 ||| MUTABLE else
  mkKind kind 0 0

/-- A string of `n` bytes at slot `i`: its kind, its length in field `a`, and its chunks from
field `b`, 24 bytes to a chunk. -/
def StrShape (h : Array Slot) (t : Nat) (m : Bool) (w : UInt64) (i n : Nat) (cs : List Nat) :
    Prop :=
  Obj t w i ∧ (h[i]!).kind = flagged K_STRING m ∧ (h[i]!).a = UInt64.ofNat n ∧ n < 2 ^ 32 ∧
    cs.length = (n + 23) / 24 ∧ ChunkList h t (chunkOk CH_BYTES m) (h[i]!).b cs

/-- The chunks `cs` hold the bytes `bs`, eight to a word with the lowest byte first, and zeros
after them. -/
def StrBytes (h : Array Slot) (cs : List Nat) (bs : List UInt8) : Prop :=
  ∀ j < 3 * cs.length, payload h cs j = packWord bs j

/-- A vector of `n` elements at slot `i`: its kind, its length in field `a`, and its chunks from
field `b`, three elements to a chunk. -/
def VecShape (h : Array Slot) (t : Nat) (m : Bool) (w : UInt64) (i n : Nat) (cs : List Nat) :
    Prop :=
  Obj t w i ∧ (h[i]!).kind = flagged K_VECTOR m ∧ (h[i]!).a = UInt64.ofNat n ∧ n < 2 ^ 32 ∧
    cs.length = (n + 2) / 3 ∧ ChunkList h t (chunkOk CH_VALUES m) (h[i]!).b cs

/-! ## Symbols -/

/-- The keyword code of a spelling: its position in §2.1's list from 1, or 0 for an identifier
that is no keyword. -/
def kwCode (s : Sym) : UInt64 :=
  (((Demos.Scheme.Semantics.keywords.findIdx? (· == s)).map (· + 1)).getD 0).toUInt64

/-- The kind word of the symbol of the spelling `s`: the keyword code of `s`, with or without the
flag `ASSIGNED`, which a definition or an assignment of the symbol's top-level value sets. -/
def SymKind (s : Sym) (kind : UInt64) : Prop :=
  kind = mkKind K_SYMBOL (kwCode s) 0 ∨ kind = mkKind K_SYMBOL (kwCode s) 0 ||| ASSIGNED

/-- Slot `i` is the symbol of the spelling `s`: its kind word holds the keyword code of `s`, and its
field `a` refers to an immutable string of the bytes of `s`. -/
def SymAt (h : Array Slot) (t : Nat) (w : UInt64) (i : Nat) (s : Sym) : Prop :=
  Obj t w i ∧ SymKind s (h[i]!).kind ∧
    ∃ j cs, StrShape h t false (h[i]!).a j s.length cs ∧ StrBytes h cs s

def SymObj (h : Array Slot) (t : Nat) (w : UInt64) (s : Sym) : Prop := ∃ i, SymAt h t w i s

/-- Interning: two symbols below `t` with one spelling are one slot. -/
def SymsUnique (h : Array Slot) (t : Nat) : Prop :=
  ∀ i j s, SymAt h t (ref i) i s → SymAt h t (ref j) j s → i = j

/-! ## Data -/

/-- The word of an exact integer of the profile. -/
def fixWord (n : Int) : UInt64 := mkFix (Int64.ofInt n)

/-- The word of an ASCII character. -/
def charWord (c : UInt8) : UInt64 := mkChar c.toUInt64

/-- The data of the reader (§7.1.2): `w` represents the datum `d` in the arena `h` below `t`.  The
pairs, strings, and vectors of the program's text are immutable (§3.5).  The count of a pair's kind
word holds the source location that the reader records, and the relation leaves it free. -/
inductive DatumRep (h : Array Slot) (t : Nat) : UInt64 → Datum → Prop
  | bool (b : Bool) : DatumRep h t (boolV b) (.bool b)
  | int {n : Int} : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n →
      n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax → DatumRep h t (fixWord n) (.int n)
  | char {c : UInt8} : c < 128 → DatumRep h t (charWord c) (.char c)
  | nil : DatumRep h t NILV .nil
  | sym {w : UInt64} {s : Sym} : SymObj h t w s → DatumRep h t w (.sym s)
  | str {w : UInt64} {i : Nat} {cs : List Nat} {bs : List UInt8} :
      StrShape h t false w i bs.length cs → StrBytes h cs bs → DatumRep h t w (.str bs)
  | pair {w : UInt64} {i : Nat} {n : UInt64} {a d : Datum} : Obj t w i →
      (h[i]!).kind = mkKind K_PAIR 0 n →
      DatumRep h t (h[i]!).a a → DatumRep h t (h[i]!).b d → DatumRep h t w (.pair a d)
  | vec {w : UInt64} {i : Nat} {cs : List Nat} {es : List Datum} :
      VecShape h t false w i es.length cs →
      (∀ j < es.length, DatumRep h t (payload h cs j) es[j]!) →
      DatumRep h t w (.vec (Datum.list es))

/-! ## Standard procedures -/

/-- The code of the first entry of the machine's table whose name is `n` among the keywords and
procedures, as `tableEntry` finds it. -/
def codeOfName (n : Sym) : Option UInt64 :=
  (entries.find? fun e => e.1 != 0 && e.1 < 1000 && Demos.Scheme.Semantics.bytes e.2 == n).map
    (·.1)

/-- The codes of the standard procedures without names, which continue `equal?`, `member`, and
`assoc`. -/
def unnamedCodes : List (Prim × UInt64) :=
  [(.strings .equalNext, S_EQUALNEXT), (.strings .memberNext, S_MEMBERNEXT),
    (.strings .assocNext, S_ASSOCNEXT)]

/-- The standard procedure `p` has the machine code `c`: a name of `p` in the reference's
`primNames` is the name of `c` in the machine's table, or `p` is a procedure without a name whose
code is `c`. -/
def PrimRep (p : Prim) (c : UInt64) : Prop :=
  (∃ n, (n, p) ∈ Demos.Scheme.Semantics.primNames ∧ codeOfName n = some c ∧ 64 ≤ c ∧ c < 1000) ∨
    (p, c) ∈ unnamedCodes

/-! ## Code -/

/-- The position of a variable in a scope: the first occurrence. -/
def scopeIndex : List Var → Var → Option Nat
  | [], _ => none
  | y :: σ, x => if y = x then some 0 else (scopeIndex σ x).map (· + 1)

/-- `w` refers to a code node of subkind `sub` at slot `i`, one of the slots `N`.  The count of
its kind word, which holds the source location of a call, an `if`, a `set!`, a `lambda`, a `begin`,
or a definition, is free. -/
def CodeAt (h : Array Slot) (N : Nat → Prop) (w : UInt64) (i : Nat) (sub : UInt64) : Prop :=
  w = ref i ∧ 1 ≤ i ∧ N i ∧ i < 2 ^ 24 ∧ ∃ n, (h[i]!).kind = mkKind K_CODE sub n

mutual

/-- The code of `Demos.Scheme.Machine.Code`: `w` represents the expression `e` of §7.2.1 in the
scope `σ`, the variables of the enclosing lambdas from the innermost, with every node of the code
at a slot of `N`.  `K i w k` states that the word `w` of the constant node at slot `i` represents
the constant `k`; the expander's and the evaluator's relations differ there only.  Symbols lie
below `t`. -/
inductive CodeRep (h : Array Slot) (t : Nat) (N : Nat → Prop) (K : Nat → UInt64 → Const → Prop) :
    List Var → UInt64 → Expr → Prop
  | const {σ w i k} : CodeAt h N w i C_CONST → K i (h[i]!).a k →
      CodeRep h t N K σ w (.const k)
  | lref {σ w i x n} : CodeAt h N w i C_LREF → (h[i]!).a = UInt64.ofNat n → n < 2 ^ 24 →
      scopeIndex σ x = some n → CodeRep h t N K σ w (.var x)
  | gref {σ w i s} : CodeAt h N w i C_GREF → SymObj h t (h[i]!).a s →
      scopeIndex σ (.id s) = none → CodeRep h t N K σ w (.var (.id s))
  | lset {σ w i x n e} : CodeAt h N w i C_LSET → (h[i]!).a = UInt64.ofNat n → n < 2 ^ 24 →
      scopeIndex σ x = some n → CodeRep h t N K σ (h[i]!).b e → CodeRep h t N K σ w (.set x e)
  | gset {σ w i s e} : CodeAt h N w i C_GSET → SymObj h t (h[i]!).a s →
      scopeIndex σ (.id s) = none → CodeRep h t N K σ (h[i]!).b e →
      CodeRep h t N K σ w (.set (.id s) e)
  | ite {σ w i c a b} : CodeAt h N w i C_IF → ChainRep h t N K σ (h[i]!).a [c, a, b] →
      CodeRep h t N K σ w (.ite c a b)
  | lam {σ w i fs r body last} : CodeAt h N w i C_LAMBDA →
      (h[i]!).a = UInt64.ofNat fs.length → fs.length < 2 ^ 24 →
      (h[i]!).b = (if r.isSome then 1 else 0) →
      ChainRep h t N K (fs ++ r.toList ++ σ) (h[i]!).c (body ++ [last]) →
      CodeRep h t N K σ w (.lam fs r body last)
  | app {σ w i f args} : CodeAt h N w i C_APP → CodeRep h t N K σ (h[i]!).a f →
      ChainRep h t N K σ (h[i]!).b args → args.length < 2 ^ 24 →
      CodeRep h t N K σ w (.app f args)

/-- A chain of code cells: `NONE` for no expression, and otherwise a cell whose field `a` holds the
first expression and field `b` the rest. -/
inductive ChainRep (h : Array Slot) (t : Nat) (N : Nat → Prop) (K : Nat → UInt64 → Const → Prop) :
    List Var → UInt64 → List Expr → Prop
  | nil {σ} : ChainRep h t N K σ NONE []
  | cons {σ w i e es} : CodeAt h N w i C_CHAIN → CodeRep h t N K σ (h[i]!).a e →
      ChainRep h t N K σ (h[i]!).b es → ChainRep h t N K σ w (e :: es)

end

/-- A top-level form: an expression in the empty scope, or a definition, whose node `C_GDEF` holds
the symbol and the expression. -/
inductive TopRep (h : Array Slot) (t : Nat) (N : Nat → Prop) (K : Nat → UInt64 → Const → Prop) :
    UInt64 → TopForm → Prop
  | expr {w e} : CodeRep h t N K [] w e → TopRep h t N K w (.expr e)
  | define {w i x e} : CodeAt h N w i C_GDEF → SymObj h t (h[i]!).a x →
      CodeRep h t N K [] (h[i]!).b e → TopRep h t N K w (.define x e)

/-- The chain of a datum's top-level forms. -/
inductive TopChainRep (h : Array Slot) (t : Nat) (N : Nat → Prop) (K : Nat → UInt64 → Const → Prop) :
    UInt64 → List TopForm → Prop
  | nil : TopChainRep h t N K NONE []
  | cons {w i f fs} : CodeAt h N w i C_CHAIN → TopRep h t N K (h[i]!).a f →
      TopChainRep h t N K (h[i]!).b fs → TopChainRep h t N K w (f :: fs)

/-- The constants of the expander's code: a datum of the program's text, `<undefined>`, the
unspecified value, or a standard procedure that a rule names. -/
def ExpConst (h : Array Slot) (t : Nat) (_i : Nat) (w : UInt64) : Const → Prop
  | .datum d => DatumRep h t w d
  | .lit _ => False
  | .undefined => w = UNDEF
  | .unspecified => w = UNSPEC
  | .prim p => ∃ c, PrimRep p c ∧ w = mkPrim c

/-! ## Scopes of the expander -/

/-- The expander's scope: a chain of frames `X_SCOPE` whose field `b` holds a variable's symbol,
from the innermost binding. -/
inductive ScopeRep (h : Array Slot) (t : Nat) : UInt64 → List Var → Prop
  | nil : ScopeRep h t NONE []
  | cons {w i s σ} : Obj t w i → (h[i]!).kind = mkKind K_FRAME X_SCOPE 0 →
      SymObj h t (h[i]!).b s → ScopeRep h t (h[i]!).a σ → ScopeRep h t w (.id s :: σ)

/-! ## Places and the location map -/

/-- A place of the arena that corresponds to a store location. -/
inductive Place where
  /-- Field `f` of slot `i`. -/
  | field (i : Nat) (f : Fin 4)
  /-- Byte `k`, from 0 to 23, of the payload of the chunk at slot `i`. -/
  | byte (i : Nat) (k : Nat)
  /-- The identity of the object at slot `i`: a vector, a string, a closure, or an escape. -/
  | obj (i : Nat)
  /-- The identity of the standard procedure with code `c`. -/
  | prim (c : UInt64)
  deriving DecidableEq

/-- The slot of a place, if it has one. -/
def Place.slot : Place → Option Nat
  | .field i _ => some i
  | .byte i _ => some i
  | .obj i => some i
  | .prim _ => none

/-- A map of the reference's locations to places. -/
abbrev LocMap := Loc → Option Place

/-- The map is injective where defined. -/
def LocMap.Inj (φ : LocMap) : Prop := ∀ l l' p, φ l = some p → φ l' = some p → l = l'

/-- `φ'` extends `φ`. -/
def LocMap.Sub (φ φ' : LocMap) : Prop := ∀ l p, φ l = some p → φ' l = some p

/-- Field `f` of slot `i` holds the content of a location: a field place, or a byte place of a
chunk within that word. -/
def Touch (φ : LocMap) (i : Nat) (f : Fin 4) : Prop :=
  ∃ l, φ l = some (.field i f) ∨ ∃ k, φ l = some (.byte i k) ∧ k / 8 + 1 = f.val

/-- The fields of a slot of kind word `kind` that a store write may change: the car and the cdr of
a mutable pair, the value of a cell, the top-level value of a symbol, and the payload of a chunk
whose kind word carries the mutability flag. -/
def storeField (kind : UInt64) (f : Fin 4) : Bool :=
  (kindByte kind == K_PAIR && kind &&& MUTABLE != 0 && f.val < 2) ||
  (kindByte kind == K_CELL && f.val == 0) ||
  (kindByte kind == K_SYMBOL && f.val == 1) ||
  (kindByte kind == K_CHUNK && kind &&& MUTABLE != 0 && 0 < f.val)

/-- The evolution of the arena that the relations survive: every slot in use below `t` keeps its
kind word, but that a symbol may gain the flag `ASSIGNED`, and a field changes only where it holds
a location's content under `φ` in a field that a store write may change.  A slot that is not in use
may change in any way. -/
def Keep (φ : LocMap) (h : Array Slot) (t : Nat) (h' : Array Slot) : Prop :=
  ∀ i, Used h t i →
    ((h'[i]!).kind = (h[i]!).kind ∨
      (kindByte (h[i]!).kind = K_SYMBOL ∧ (h'[i]!).kind = (h[i]!).kind ||| ASSIGNED)) ∧
    ∀ f, (h'[i]!).field f = (h[i]!).field f ∨ (storeField (h[i]!).kind f ∧ Touch φ i f)

/-- `φ'` extends `φ` by places of slots that are not in use in `h` below `t`, which fresh
allocations take, and by top-level values of symbols. -/
def Grows (φ φ' : LocMap) (h : Array Slot) (t : Nat) : Prop :=
  φ.Sub φ' ∧ ∀ l p, φ' l = some p → φ l = none → ∀ i, p.slot = some i →
    ¬ Used h t i ∨ (kindByte (h[i]!).kind = K_SYMBOL ∧ p = .field i 1)

/-! ## Values, environments, and continuations -/

/-- The kind word of a pair with the mutability flag `m` and the count `n`, which holds the source
location of a pair that the reader builds and is 0 for the evaluator's pairs. -/
def pairKind (m : Bool) (n : UInt64) : UInt64 :=
  if m then mkKind K_PAIR 0 n ||| MUTABLE else mkKind K_PAIR 0 n

theorem kindByte_pairKind (m : Bool) (n : UInt64) : kindByte (pairKind m n) = K_PAIR := by
  unfold pairKind
  cases m
  · exact kindByte_mkKind (by decide) (by decide)
  · simp only [if_true]; rw [kindByte_or_mutable]; exact kindByte_mkKind (by decide) (by decide)

theorem pairKind_mutable (m : Bool) (n : UInt64) : (pairKind m n &&& MUTABLE != 0) = m := by
  unfold pairKind
  cases m
  · simp only [Bool.false_eq_true, if_false]
    rw [mkKind_and_mutable (by decide) (by decide)]; rfl
  · simp only [if_true]; rw [or_mutable_and]; rfl


/-- An environment: a chain of cells from the innermost variable, each cell the place of its
variable's location, ending in `NONE`. -/
inductive EnvRep (φ : LocMap) (h : Array Slot) (t : Nat) : UInt64 → Env → Prop
  | nil : EnvRep φ h t NONE []
  | cons {w i x l ρ} : Obj t w i → (h[i]!).kind = mkKind K_CELL 0 0 → φ l = some (.field i 0) →
      EnvRep φ h t (h[i]!).b ρ → EnvRep φ h t w ((x, l) :: ρ)

/-- The constants of the evaluator's code: an atom, the location of a literal, whose place is the
constant node's field `a`, `<undefined>`, the unspecified value, or a standard procedure. -/
def RunConst (φ : LocMap) (h : Array Slot) (t : Nat) (i : Nat) (w : UInt64) : Const → Prop
  | .datum d => d.compound = false ∧ DatumRep h t w d
  | .lit l => φ l = some (.field i 0)
  | .undefined => w = UNDEF
  | .unspecified => w = UNSPEC
  | .prim p => ∃ c, PrimRep p c ∧ w = mkPrim c

/-- The evaluator's code: the code of an expression with every node below `t`. -/
def RunCode (φ : LocMap) (h : Array Slot) (t : Nat) (σ : List Var) (w : UInt64) (e : Expr) :
    Prop :=
  ∃ N : Nat → Prop, (∀ i, N i → i < t) ∧ CodeRep h t N (RunConst φ h t) σ w e

def RunChain (φ : LocMap) (h : Array Slot) (t : Nat) (σ : List Var) (w : UInt64)
    (es : List Expr) : Prop :=
  ∃ N : Nat → Prop, (∀ i, N i → i < t) ∧ ChainRep h t N (RunConst φ h t) σ w es

/-- A frame of subkind `sub` with the count `n` at slot `i`. -/
def FrameAt (h : Array Slot) (t : Nat) (w : UInt64) (i : Nat) (sub n : UInt64) : Prop :=
  Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME sub n

/-- The relation of the frames of the top level, which the composition of the parts states: the
machine's frame at the bottom of a continuation against the pending forms of the current datum and
the expanded later data. -/
abbrev TopRel := LocMap → Array Slot → Nat → UInt64 →
  List TopForm → List (Except SyntaxError (List TopForm)) → Prop

mutual

/-- The values of §7.2.2: `w` represents `v`.  An object's relation states its slot, its kind,
and the places of its locations; `StoreRep` states their contents. -/
inductive ValRep (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) : UInt64 → Val → Prop
  | bool (b : Bool) : ValRep φ h t T (boolV b) (.bool b)
  | int {n : Int} : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n →
      n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax → ValRep φ h t T (fixWord n) (.int n)
  | char {c : UInt8} : c < 128 → ValRep φ h t T (charWord c) (.char c)
  | sym {w s} : SymObj h t w s → ValRep φ h t T w (.sym s)
  | nil : ValRep φ h t T NILV .nil
  | unspecified : ValRep φ h t T UNSPEC .unspecified
  | undefined : ValRep φ h t T UNDEF .undefined
  | eof : ValRep φ h t T EOFV .eof
  | pair {w i la ld m n} : Obj t w i → (h[i]!).kind = pairKind m n → φ la = some (.field i 0) →
      φ ld = some (.field i 1) → ValRep φ h t T w (.pair la ld m)
  | vec {w i cs tag ls m} : VecShape h t m w i ls.length cs → φ tag = some (.obj i) →
      (∀ j < ls.length, φ ls[j]! = some (.field cs[j / 3]! ⟨j % 3 + 1, by omega⟩)) →
      ValRep φ h t T w (.vec tag ls m)
  | str {w i cs tag ls m} : StrShape h t m w i ls.length cs → φ tag = some (.obj i) →
      (∀ j < ls.length, φ ls[j]! = some (.byte cs[j / 24]! (j % 24))) →
      ValRep φ h t T w (.str tag ls m)
  | prim {tag p c} : PrimRep p c → φ tag = some (.prim c) →
      ValRep φ h t T (mkPrim c) (.proc tag (.prim p))
  | closure {w i tag fs r body last ρ} : Obj t w i → (h[i]!).kind = mkKind K_CLOSURE 0 0 →
      φ tag = some (.obj i) → RunCode φ h t (ρ.map Prod.fst) (h[i]!).a (.lam fs r body last) →
      EnvRep φ h t (h[i]!).b ρ → ValRep φ h t T w (.proc tag (.closure fs r body last ρ))
  | escape {w i tag k} : Obj t w i → (h[i]!).kind = mkKind K_ESCAPE 0 0 → φ tag = some (.obj i) →
      KontRep φ h t T (h[i]!).a k → ValRep φ h t T w (.proc tag (.escape k))

/-- A list of values that the machine keeps for its own work, in pairs that no location's place
names: the arguments of a call, the values of a call's operands so far, and the lists of `map` and
`for-each`. -/
inductive ArgList (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) : UInt64 → List Val → Prop
  | nil : ArgList φ h t T NILV []
  | cons {w i v vs} : Obj t w i → kindByte (h[i]!).kind = K_PAIR → (∀ f, ¬ Touch φ i f) →
      ValRep φ h t T (h[i]!).a v → ArgList φ h t T (h[i]!).b vs → ArgList φ h t T w (v :: vs)

/-- A continuation: the machine's chain of frames from `w` against the reference's frames.  An
operand frame of the reference is the machine's `E_ARG` above `E_FNV`, which holds the operator's
value; the frames of the top level are `T`'s.  The count of `E_ARG` is the number of values so
far, and the count `l` of every other frame holds the source location that the frame restores,
which the relation leaves free. -/
inductive KontRep (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) : UInt64 → List Frame → Prop
  | nil : KontRep φ h t T NONE []
  | fn {w i args ρ k l} : FrameAt h t w i E_FN l →
      RunChain φ h t (ρ.map Prod.fst) (h[i]!).b args → args.length < 2 ^ 24 →
      EnvRep φ h t (h[i]!).c ρ →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.fn args ρ :: k)
  | arg {w i j l f done rest ρ k} : FrameAt h t w i E_ARG (UInt64.ofNat done.length) →
      done.length + rest.length + 1 < 2 ^ 24 → RunChain φ h t (ρ.map Prod.fst) (h[i]!).b rest →
      EnvRep φ h t (h[i]!).c ρ → ArgList φ h t T (h[i]!).d done.reverse →
      FrameAt h t (h[i]!).a j E_FNV l → ValRep φ h t T (h[j]!).b f →
      KontRep φ h t T (h[j]!).a k → KontRep φ h t T w (.arg f done rest ρ :: k)
  | branch {w i c a b ρ k l} : FrameAt h t w i E_IF l →
      RunChain φ h t (ρ.map Prod.fst) (h[i]!).b [c, a, b] → EnvRep φ h t (h[i]!).c ρ →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.branch a b ρ :: k)
  | seq {w i cmds last ρ k l} : FrameAt h t w i E_SEQ l →
      RunChain φ h t (ρ.map Prod.fst) (h[i]!).b (cmds ++ [last]) → EnvRep φ h t (h[i]!).c ρ →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.seq cmds last ρ :: k)
  | assignL {w i x n ρ k l} : FrameAt h t w i E_LSET l → (h[i]!).b = UInt64.ofNat n → n < 2 ^ 24 →
      scopeIndex (ρ.map Prod.fst) x = some n → EnvRep φ h t (h[i]!).c ρ →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.assign x ρ :: k)
  | assignG {w i s ρ k l} : FrameAt h t w i E_GSET l → SymObj h t (h[i]!).b s →
      scopeIndex (ρ.map Prod.fst) (.id s) = none → KontRep φ h t T (h[i]!).a k →
      KontRep φ h t T w (.assign (.id s) ρ :: k)
  | define {w i x k l} : FrameAt h t w i E_GDEF l → SymObj h t (h[i]!).b x →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.define x :: k)
  | map {w i f lists done k l} : FrameAt h t w i E_MAP l → ValRep φ h t T (h[i]!).b f →
      ArgList φ h t T (h[i]!).c lists → ArgList φ h t T (h[i]!).d done.reverse →
      KontRep φ h t T (h[i]!).a k → KontRep φ h t T w (.map f lists done :: k)
  | forEach {w i f lists k l} : FrameAt h t w i E_FOREACH l → ValRep φ h t T (h[i]!).b f →
      ArgList φ h t T (h[i]!).c lists → KontRep φ h t T (h[i]!).a k →
      KontRep φ h t T w (.forEach f lists :: k)
  | top {w pending rest} : T φ h t w pending rest → KontRep φ h t T w [.top pending rest]

end

/-! ## Stores -/

/-- The byte `k` of the payload of the chunk at slot `i`. -/
def chunkByte (h : Array Slot) (i k : Nat) : UInt64 :=
  ((h[i]!).field ⟨k / 8 % 3 + 1, by omega⟩ >>> UInt64.ofNat (8 * (k % 8))) &&& 255

/-- The content of a place: the value that a field holds, a character for a byte of a string, and
nothing for an identity. -/
def PlaceVal (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) : Place → Val → Prop
  | .field i f, v => ValRep φ h t T ((h[i]!).field f) v
  | .byte i k, v => ∃ c : UInt8, v = .char c ∧ c < 128 ∧ k < 24 ∧ kindByte (h[i]!).kind = K_CHUNK ∧
      chunkByte h i k = c.toUInt64
  | .obj _, _ => True
  | .prim _, _ => True

/-- The store: every mapped location is in use and its place holds its value. -/
def StoreRep (φ : LocMap) (h : Array Slot) (t : Nat) (T : TopRel) (s : State) : Prop :=
  ∀ l p, φ l = some p → l < s.store.length ∧ PlaceVal φ h t T p (s.read l)

/-- The top-level environment: an interned symbol whose field `b` is `UNBOUND` has no top-level
location and no place, and any other interned symbol's field `b` is the place of its location. -/
def GlobalsRep (φ : LocMap) (h : Array Slot) (t : Nat) (s : State) : Prop :=
  ∀ i x, SymAt h t (ref i) i x →
    ((h[i]!).b = UNBOUND ∧ s.global x = none ∧ ∀ l, φ l ≠ some (.field i 1)) ∨
    (∃ l, s.global x = some l ∧ φ l = some (.field i 1))

/-- The map is injective, every place lies on a slot in use below `t`, no slot holds both a field
place and a byte place, and the identity of each standard procedure that has a code is the place of
its code. -/
structure MapOk (φ : LocMap) (h : Array Slot) (t : Nat) : Prop where
  inj : φ.Inj
  below : ∀ l p i, φ l = some p → p.slot = some i → Used h t i
  sep : ∀ l l' i f k, φ l = some (.field i f) → φ l' ≠ some (.byte i k)
  prims : ∀ p c, PrimRep p c → φ (Demos.Scheme.Semantics.primTag p) = some (.prim c)

/-! ## Kinds of words -/

/-- The kind that `kindAt` reads from the word of a datum: 0 for an atom. -/
def datumKind : Datum → UInt64
  | .pair .. => K_PAIR
  | .sym _ => K_SYMBOL
  | .str _ => K_STRING
  | .vec _ => K_VECTOR
  | _ => 0

/-- The kind that `kindAt` reads from the word of a value: 0 for an atom and a standard
procedure. -/
def valKind : Val → UInt64
  | .pair .. => K_PAIR
  | .sym _ => K_SYMBOL
  | .str .. => K_STRING
  | .vec .. => K_VECTOR
  | .proc _ (.closure ..) => K_CLOSURE
  | .proc _ (.escape _) => K_ESCAPE
  | _ => 0

end Demos.Scheme.Refinement
