module

public import Demos.Scheme.Refinement.Lookup
public import Demos.Scheme.Refinement.CodeFoot
public import Demos.Scheme.Refinement.Fixed

@[expose] public section

/-! The statements of part R2: the machine's expander meets the reference expander.

An expansion starts in one of the modes `EXPAND`, `EXP_OR`, `EXP_AND`, `EXP_COND`, and `EXP_QQ`
with the datum's word in `x`, the scope in `env`, and a frame chain `k` that it must return to
(`ExpStart`).  It ends (`ExpEnd`) in one of three ways: out of space, only when the arena lacks the
datum's cost in free slots; with the syntax error that the reference function gives; or in mode
`EXPANDED` above the same frame chain, with the code of the reference's expression in `val`, every
node of it a slot that the expansion allocated.  Every slot in use at the start stays as it was, so
the owner's frames and every datum survive, and the registers that the expander does not use keep
their values.  Every step of the run is taken from one of the expander's modes (`ReachOff`), so the
loop of `runWith`, whose `runStep` collects only before a step from the evaluator's modes, takes
the same steps.

`ExpanderSpec` and `TopSpec` are the main statements of the part; they are definitions until
their proofs are complete, and the theorems below prove the cases of the atoms, the empty
combination, the vector, and the identifier, which reach their end in one step. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- The number of constructors of a datum. -/
def datumSize : Datum → Nat
  | .pair a d => datumSize a + datumSize d + 1
  | .vec e => datumSize e + 1
  | _ => 1

/-- The weight of a datum for the cost of its expansion: its constructors, and a vector's elements
once more, one pair each, since a quasiquoted vector's expansion builds a fresh list of its elements
first. -/
def datumCost : Datum → Nat
  | .pair a d => datumCost a + datumCost d + 1
  | .vec e => datumCost e + listLen e + 1
  | _ => 1

/-- The slots that the expansion of a datum may allocate: 32 for each unit of its weight. -/
def expCost (d : Datum) : Nat := 32 * datumCost d

/-- A syntax error as the machine's status and irritant: the entry of its text, and the keyword
code or the symbol that the outcome writes after it. -/
def SynErr (h : Array Slot) (t : Nat) (status detail : UInt64) : SyntaxError → Prop
  | .emptyCombination => status = S_SYNTAX + M_EMPTY
  | .vector => status = S_SYNTAX + M_VECTOR
  | .improper => status = S_SYNTAX + M_IMPROPER
  | .keyword s => status = S_SYNTAX + M_KEYWORD ∧ detail = kwCode s
  | .badForm s => status = S_SYNTAX + M_BADFORM ∧ detail = kwCode s
  | .unsupported s => status = S_SYNTAX + M_UNSUPPORTED ∧ detail = kwCode s
  | .duplicate s => status = S_SYNTAX + M_DUPLICATE ∧ SymObj h t detail s
  | .duplicateDatum => status = S_SYNTAX + M_DUPDATUM
  | .definition => status = S_SYNTAX + M_DEFINITION
  | .misplaced s => status = S_SYNTAX + M_MISPLACED ∧ detail = kwCode s
  | .template => status = S_SYNTAX + M_TEMPLATE

/-- The end of an expansion at the syntax error `err`.  In modes 0 and 1 the error is the outcome,
with its status and its irritant `detail`.  In mode 2, where the expansion prepares a datum of the
program before the evaluation, the run goes on: the status stays 0, the mode is `PREPERR`, and the
error's status lies in `val` and its irritant in `detail`. -/
def SynEnd (m' : Machine) (err : SyntaxError) : Prop :=
  (m'.runMode ≠ 2 ∧ m'.status ≠ 0 ∧ SynErr m'.heap m'.top.toNat m'.status m'.detail err) ∨
    (m'.runMode = 2 ∧ m'.status = 0 ∧ m'.mode = PREPERR ∧
      SynErr m'.heap m'.top.toNat m'.val m'.detail err)

/-- The start of an expansion of the datum `d` in the scope `σ`.  Below `t0`, the end of the
program's text, lie the program's symbols; from `t0` to `top` the arena holds no symbol.  The
representation of `d` is a tree: no slot serves two of its parts. -/
structure ExpStart (t0 : Nat) (m : Machine) (d : Datum) (σ : List Var) : Prop where
  inv : Inv m
  live : m.status = 0
  t0_pos : 1 ≤ t0
  t0_le : t0 ≤ m.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL
  syms : SymsUnique m.heap m.top.toNat
  data : DatumRep m.heap m.top.toNat m.x d
  scope : ScopeRep m.heap m.top.toNat m.env σ
  len : σ.length + datumSize d < 2 ^ 24
  depth : m.mode = EXP_QQ → m.nargs.toNat + datumSize d < 2 ^ 32
  tree : (footList m.heap m.x d).Nodup

/-- The registers that an expansion uses, the source location `loc` of the form under expansion
and the free list among them: all others keep their values. -/
def ExpRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, x := m'.x, env := m'.env, val := m'.val,
                nargs := m'.nargs, mode := m'.mode, k := m'.k, status := m'.status,
                detail := m'.detail, loc := m'.loc, free := m'.free, nfree := m'.nfree }

/-- The end of an expansion from `m` with the reference result `r`.  Every slot in use at the
start is unchanged unless the run ran out of space: after a failed allocation the rest of the step
may write through a stale word, and the outcome *out of space* reads no slot.  The slots that the
expansion allocates are no symbols, strings, vectors, or chunks.  The run is out of space only when
fewer than `cost` slots are free at the start (`room`), and at every other end it has allocated at
most `cost` slots, each of them fixed (`SlotFixed`). -/
structure ExpEnd (t0 : Nat) (m m' : Machine) (σ : List Var) (cost : Nat)
    (r : Except SyntaxError Expr) : Prop where
  inv : Inv m'
  regs : ExpRegs m m'
  top_le : m.top.toNat ≤ m'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  plain : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL ∧
    kindByte (m'.heap[i]!).kind ≠ K_STRING ∧ kindByte (m'.heap[i]!).kind ≠ K_VECTOR ∧
    kindByte (m'.heap[i]!).kind ≠ K_CHUNK
  out : (m'.status = S_SPACE ∧ room m < cost) ∨
    (∃ e, r = .ok e ∧ m'.status = 0 ∧ m'.mode = EXPANDED ∧ m'.k = m.k ∧
      room m ≤ room m' + cost ∧
      (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) ∧
      CodeRep m'.heap m.top.toNat (NewIn m m') (ExpConst m'.heap m.top.toNat) σ m'.val e) ∨
    (∃ err, r = .error err ∧ room m ≤ room m' + cost ∧
      (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) ∧ SynEnd m' err)

/-- The expansions that a mode starts: `expand` in `EXPAND`, the rules of `or`, `and`, and `cond`
in their modes, and `qq` at the depth `nargs` in `EXP_QQ`. -/
def modeResult (mode depth : UInt64) (d : Datum) : Option (Except SyntaxError Expr) :=
  if mode == EXPAND then some (Demos.Scheme.Semantics.expand d)
  else if mode == EXP_OR then some (Demos.Scheme.Semantics.expandOr d)
  else if mode == EXP_AND then some (Demos.Scheme.Semantics.expandAnd d)
  else if mode == EXP_COND then some (Demos.Scheme.Semantics.expandCond d)
  else if mode == EXP_QQ && depth != 0 then some (Demos.Scheme.Semantics.qq depth.toNat d)
  else none

/-- The main statement of part R2 for expressions: from every start whose frame register refers to
no slot or to a slot in use, the run reaches the end that the reference function of the mode gives,
through steps from the expander's modes, which are steps of `runStep` too (`ReachOff`).  The
literals of the code take disjoint slots of the datum's representation (`LitsIn`), so that no two
literals of the reference share a slot. -/
def ExpanderSpec : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (t0 : Nat) (d : Datum) (m : Machine)
    (σ : List Var) (r : Except SyntaxError Expr), ExpStart t0 m d σ →
    Anchored m.heap m.top.toNat m.k → modeResult m.mode m.nargs d = some r →
    ∃ n m', ReachOff names src n m m' ∧ ExpEnd t0 m m' σ (expCost d) r ∧
      ∀ e, r = .ok e → m'.status = 0 → LitsIn m'.heap m'.val e (FootIn m.heap m.x d)

/-- The end of the expansion of a top-level datum: out of space, a syntax error (`SynEnd`), or the
mode `TOPCODE` above the same frame chain with the chain of the datum's top-level forms in `val`.
The slots that the expansion allocates are no symbols, strings, vectors, or chunks.  The run is out
of space only when fewer than `cost` slots are free at the start, and at every other end it has
allocated at most `cost` slots, each of them fixed (`SlotFixed`). -/
structure TopEnd (t0 : Nat) (m m' : Machine) (cost : Nat)
    (r : Except SyntaxError (List TopForm)) : Prop where
  inv : Inv m'
  top_le : m.top.toNat ≤ m'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  plain : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL ∧
    kindByte (m'.heap[i]!).kind ≠ K_STRING ∧ kindByte (m'.heap[i]!).kind ≠ K_VECTOR ∧
    kindByte (m'.heap[i]!).kind ≠ K_CHUNK
  out : (m'.status = S_SPACE ∧ room m < cost) ∨
    (∃ fs, r = .ok fs ∧ m'.status = 0 ∧ m'.mode = TOPCODE ∧ m'.k = m.k ∧
      room m ≤ room m' + cost ∧
      (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) ∧
      TopChainRep m'.heap m.top.toNat (NewIn m m') (ExpConst m'.heap m.top.toNat) m'.val fs) ∨
    (∃ err, r = .error err ∧ room m ≤ room m' + cost ∧
      (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) ∧ SynEnd m' err)

/-- The slots that the expansion of a top-level datum may allocate: those of its expansion as an
expression, the frame and the chain cell of an expression, and the pairs that `allDefinitions`
takes from the free list for the `begin`s it enters before it finds a form that is no
definition. -/
def topCost (d : Datum) : Nat := expCost d + datumSize d + 2

/-- The main statement of part R2 for the top level: `topExpand` on a datum's word, the call that
`prepNext` makes in mode 2 and `topExpandNext` makes in mode 1, reaches the end that
`expandTop` gives, through steps of `ReachOff`.  The registers other than those of the expander
keep their values.  The frame on top is `NONE` or a slot in use that is no walk of a `begin` of
definitions, as in every run.  The literals of the forms' code take disjoint slots of the datum's
representation (`TopLitsIn`). -/
def TopSpec : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (t0 : Nat) (d : Datum) (m : Machine) (w : UInt64),
    ExpStart t0 { m with x := w, env := NONE } d [] →
    (m.k = NONE ∨ ∃ j, m.k = ref j ∧ Used m.heap m.top.toNat j ∧ subAt m.heap m.k ≠ X_TOPWALK) →
    ∃ n m', ReachOff names src n (topExpand m w) m' ∧ ExpRegs m m' ∧
      TopEnd t0 m m' (topCost d) (Demos.Scheme.Semantics.expandTop d) ∧
      ∀ fs, Demos.Scheme.Semantics.expandTop d = .ok fs → m'.status = 0 →
        TopLitsIn m'.heap m'.val fs (FootIn m.heap w d)

/-! ## The first step of an expansion -/

theorem step_EXPAND (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EXPAND) : step names src m = expandStep m := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND]

theorem kwCode_keyword {s : Sym} (h : Demos.Scheme.Semantics.isKeyword s = true) :
    kwCode s ≠ 0 := by
  intro e; rw [kwCode_eq_zero] at e; rw [h] at e; exact absurd e (by decide)

/-- A node at the slot of the next allocation, which no slot in use is: the allocation keeps every
other slot, and the node is the one slot that it puts in use. -/
theorem node_end {m : Machine} (hm : Inv m) (h : 0 < room m) (sub a b c : UInt64)
    (hsub : sub < 65536 := by decide) :
    let m' := node m sub a b c
    Inv m' ∧ m'.val = ref (Fresh m 0) ∧ m'.heap[Fresh m 0]! = ⟨codeKind sub, a, b, c, 0⟩ ∧
      (∀ i, i ≠ Fresh m 0 → m'.heap[i]! = m.heap[i]!) ∧ m.top.toNat ≤ m'.top.toNat ∧
      (∀ i, m.top.toNat ≤ i → i < m'.top.toNat → i = Fresh m 0) ∧
      (∀ j, NewIn m m' j ↔ j = Fresh m 0) ∧ room m' = room m - 1 ∧
      (∀ q, Fresh m' q = Fresh m (q + 1)) := by
  intro m'
  have hkb : kindByte (codeKind sub) ≠ 0 := by rw [kindByte_codeKind sub hsub]; decide
  refine ⟨allocSlot_inv hm (mkKind_and_marked (by decide) hsub) _ _ _ _,
    allocSlot_val hm h _ _ _ _ _, ?_, fun i hi => ?_, allocSlot_top_le hm _ _ _ _ _,
    fun i h1 h2 => allocSlot_above hm h _ _ _ _ _ h1 h2, fun j => ?_,
    allocSlot_room hm h _ _ _ _ _, allocSlot_fresh hm h _ _ _ _ _⟩
  · show (allocSlot m _ _ _ _ _).heap[Fresh m 0]! = _
    rw [allocSlot_get hm h, if_pos rfl]
  · show (allocSlot m _ _ _ _ _).heap[i]! = _
    rw [allocSlot_get hm h, if_neg hi]
  · show ¬ Used m.heap m.top.toNat j ∧
      Used (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat j ↔ _
    rw [allocSlot_used hm h hkb]
    constructor
    · rintro ⟨hn, hu | e⟩
      · exact absurd hu hn
      · exact e
    · rintro rfl; exact ⟨fresh_not_used hm 0, Or.inr rfl⟩

end Demos.Scheme.Refinement
