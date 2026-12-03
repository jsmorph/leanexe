module

public import Demos.Scheme.Machine.Eval

@[expose] public section

/-! The collector of the executable interpreter: mark and sweep over the arena, with a mark stack
of one word for each slot and a weak table of interned symbols.

A collection keeps every slot that the roots reach through the traced fields and makes every other
slot below `top` free.  `runStep` collects only at the boundaries of the evaluator's modes, and
there the roots are the registers that a step of the mode reads before it writes them: `x`, `env`,
and `k` in `EVAL`, `val` and `k` in `RETURN`, and `val`, `args`, and `k` in `APPLY`, with each
interned symbol whose kind word carries the flag `ASSIGNED`, which a definition or an assignment of
its top-level value sets.  The table of interned symbols is weak: field `c` of a symbol, the next
symbol of the chain from `syms`, is no traced field, and the collection unlinks each unmarked symbol
from the chain, since a later `intern` of its spelling builds an equal symbol, with the initial
top-level value that the table of names gives the spelling.  `tracedFields` gives the traced fields
by kind and subkind.  A field that it leaves out holds a number, a symbol's link `c`, or, in a code
node and in a frame of the evaluator, a field that the evaluator never reads, which the machine sets
to 0 or `NONE`, except the scope that `case` keeps in field `c` of a chain cell of its own, which no
code reaches.  Tracing only the fields that the evaluator reads lets the slots in use after a
collection be bounded by the objects that the configuration of the reference reaches.

| Kind | Traced fields | Other fields |
|---|---|---|
| pair, cell, closure | a, b | c and d are 0 |
| symbol | a (spelling), b (top-level value) | c, the weak link, and d, which is 0 |
| string, vector | b (first chunk) | a, the length |
| chunk | a (next chunk), and b, c, and d of a vector's chunk | b, c, and d of a string's chunk, the bytes |
| escape | a (frame chain) | b, c, and d are 0 |
| code | a of `C_CONST`, `C_GREF`, and `C_IF`; b of `C_LSET`; c of `C_LAMBDA`; a and b of `C_GSET`, `C_GDEF`, `C_APP`, `C_CHAIN`, and `C_SYNERR`; none of `C_LREF` | the others: a of `C_LREF` and `C_LSET` (lexical addresses), a and b of `C_LAMBDA` (the number of fixed variables and the rest flag), c and d of `C_SYNERR` (a status and an irritant, which a's symbol keeps), and fields that the evaluator does not read |
| frame of the evaluator | a and b of `E_FNV`, `E_GSET`, and `E_GDEF`; a and c of `E_LSET`; a, b, and c of `E_FN`, `E_IF`, `E_SEQ`, `E_FOREACH`, and `E_TOP`; all of `E_ARG` and `E_MAP` | the others: b of `E_LSET` (a lexical address), and fields that the evaluator does not read |
| other frame | a, b, c, d but the next column's | d of `R_LIST` (the state of a dot), b of `R_BASE` (the session's flag), c of `P_VEC` (an index), c of `X_BEGIN` (a keyword code) |
| bignum, flonum, port, engine | none | every field |

The kind word is never traced: its count holds a source location or a count.  The mark stack
lies in the array `out` after the output buffer's `outCap` words, which `initMachine` allocates
with room for `cap` more: word `outCap` holds the stack's depth, and the next words up to the depth
hold the indices of slots.  A push of a word marks the slot that it refers to and puts the slot's
index on the stack when the slot lies below `top`, is not slot 0, and is neither free nor marked, so
each slot joins the stack once, and the stack holds at most `top - 1` indices, which fit in the
stack's `cap` words after the depth.  Marking pushes the roots and then, until the
stack is empty, pops a slot and pushes the words of its traced fields.  The sweep visits the slots
from `top - 1` down to 1: a marked slot loses its mark, and every other slot becomes
`⟨0, free, 0, 0, 0⟩` at the head of the free list, which comes out in ascending order, with its
length in `nfree`. -/

namespace Demos.Scheme.Machine

/-- The traced fields of a slot with the kind word `w`: bit 0 for `a`, bit 1 for `b`, bit 2 for
`c`, and bit 3 for `d`. -/
def tracedFields (w : UInt64) : UInt64 :=
  let kind := kindByte w
  let sub := subOf w
  if kind == K_PAIR || kind == K_SYMBOL || kind == K_CELL || kind == K_CLOSURE then 3
  else if kind == K_STRING || kind == K_VECTOR then 2
  else if kind == K_CHUNK then if sub == CH_BYTES then 1 else 15
  else if kind == K_ESCAPE then 1
  else if kind == K_CODE then
    if sub == C_CONST || sub == C_GREF || sub == C_IF then 1
    else if sub == C_LSET then 2
    else if sub == C_LAMBDA then 4
    else if sub == C_LREF then 0
    else 3
  else if kind == K_FRAME then
    if sub == R_LIST then 7
    else if sub == R_BASE then 13
    else if sub == E_LSET then 5
    else if sub == E_FNV || sub == E_GSET || sub == E_GDEF then 3
    else if sub == E_FN || sub == E_IF || sub == E_SEQ || sub == E_FOREACH || sub == E_TOP then 7
    else if sub == P_VEC || sub == X_BEGIN then 11
    else 15
  else 0

/-- The machine after a push of the word `v` on the mark stack: a reference to a slot below `top`,
other than slot 0, that is neither free nor marked, marks the slot and puts its index on the stack,
and any other word changes nothing. -/
def markPush (m : Machine) (v : UInt64) : Machine :=
  let i := v >>> 3
  if isRef v && 0 < i && i < m.top then
    let s := m.heap[i.toNat]!
    if kindByte s.kind != 0 && s.kind &&& MARKED == 0 then
      let base := m.outCap
      let d := m.out[base.toNat]! + 1
      let s' : Slot := ⟨s.kind ||| MARKED, s.a, s.b, s.c, s.d⟩
      let m := { m with heap := m.heap.set! i.toNat s' }
      let m := { m with out := m.out.set! (base + d).toNat i }
      { m with out := m.out.set! base.toNat d }
    else m
  else m

/-- The machine after the pushes of the roots of the mode on an empty mark stack: `k`, `x` and `env`
in `EVAL`, `val` in `RETURN` and `APPLY`, `args` in `APPLY`, and each interned symbol with the flag
`ASSIGNED`.  A root that the mode leaves out is pushed as the word 0, which changes nothing. -/
def markRoots (m : Machine) : Machine :=
  let mode := m.mode
  let x := m.x
  let env := m.env
  let val := m.val
  let args := m.args
  let k := m.k
  let syms := m.syms
  let top := m.top
  let base := m.outCap
  let m := { m with out := m.out.set! base.toNat 0 }
  let m := markPush m k
  let m := markPush m (if mode == EVAL then x else 0)
  let m := markPush m (if mode == EVAL then env else 0)
  let m := markPush m (if mode == RETURN || mode == APPLY then val else 0)
  let m := markPush m (if mode == APPLY then args else 0)
  let st := LeanExe.repeatWhile top (m, syms) (fun st => st.2 != NONE) fun st =>
    let y := st.2
    let s := slotAt st.1.heap y
    (markPush st.1 (if s.kind &&& ASSIGNED != 0 then y else 0), s.c)
  st.1

/-- The marking of every slot that the slots on the mark stack reach through traced fields: each
iteration pops a slot and pushes the words of its traced fields, an untraced field as the word 0.
Each slot joins the stack once, so `top` pops empty it. -/
def markLoop (m : Machine) : Machine :=
  let top := m.top
  let base := m.outCap
  LeanExe.repeatWhile top m (fun m => m.out[base.toNat]! != 0) fun m =>
    let d := m.out[base.toNat]!
    let i := m.out[(base + d).toNat]!
    let s := m.heap[i.toNat]!
    let t := tracedFields s.kind
    let m := { m with out := m.out.set! base.toNat (d - 1) }
    let m := markPush m (if t &&& 1 != 0 then s.a else 0)
    let m := markPush m (if t &&& 2 != 0 then s.b else 0)
    let m := markPush m (if t &&& 4 != 0 then s.c else 0)
    markPush m (if t &&& 8 != 0 then s.d else 0)

/-- The chain of interned symbols from `syms` without its unmarked symbols. -/
def unlinkSymbols (m : Machine) : Machine :=
  let top := m.top
  let syms := m.syms
  let st := LeanExe.repeatWhile top (m, NONE, syms) (fun st => st.2.2 != NONE) fun st =>
    let m := st.1
    let prev := st.2.1
    let y := st.2.2
    let s := slotAt m.heap y
    let keep := s.kind &&& MARKED != 0
    let m := if keep && prev == NONE then { m with syms := y } else m
    let m := if keep && prev != NONE then setC m prev y else m
    (m, if keep then y else prev, s.c)
  let m := st.1
  let prev := st.2.1
  if prev == NONE then { m with syms := NONE } else setC m prev NONE

/-- The sweep: from `top - 1` down to 1, a marked slot loses its mark, and every other slot becomes
free, at the head of the free list. -/
def sweep (m : Machine) : Machine :=
  let top := m.top
  let st := LeanExe.loop (top - 1) (m, NONE, (0 : UInt64)) fun j st =>
    let i := top - 1 - j
    let m := st.1
    let s := m.heap[i.toNat]!
    let marked := s.kind &&& MARKED != 0
    let s' : Slot :=
      if marked then ⟨s.kind ^^^ MARKED, s.a, s.b, s.c, s.d⟩ else ⟨0, st.2.1, 0, 0, 0⟩
    let free := if marked then st.2.1 else mkRef i
    let n := if marked then st.2.2 else st.2.2 + 1
    ({ m with heap := m.heap.set! i.toNat s' }, free, n)
  let m := st.1
  { m with free := st.2.1, nfree := st.2.2 }

/-- A collection: the marking from the roots of the mode, the unlinking of the unmarked interned
symbols, and the sweep. -/
def collect (m : Machine) : Machine :=
  sweep (unlinkSymbols (markLoop (markRoots m)))

/-- Whether a step of the evaluator collects first: fewer than half the arena's slots are free. -/
@[inline] def collectDue (m : Machine) : Bool := freeCount m < m.cap / 2

end Demos.Scheme.Machine
