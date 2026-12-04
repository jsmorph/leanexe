module

public import Demos.Scheme.Refinement.EvalSpec
public import Demos.Scheme.Refinement.Foot

@[expose] public section

/-! The statement of part R4: the machine's reader meets the reference reader `readProgram`.

The run of the export `run` starts in the mode `READ` from `initMachine H_RUN`, with an arena whose
free list is empty.  Each step reads one token (`readStep`), and every step is taken from the
reader's mode, so `runStep` takes the same steps without a collection (`ReachOff`).  The reading
ends (`ReadEnd`) in one of four ways: out of space, only when fewer than `readCost src` slots are
free at the start; the read error of the reference reader, at its offset; the restriction of the
reference reader; or the mode `TOP` with the program's data (`ReadOk`).

`ReadOk` states what part R7 needs to start the evaluation: the chain of the program's cells in
`forms`, each holding a datum that the reference reader gives (`ProgRep`), whose representations
are trees that share no slot (`progFoot`); the symbols that the reader interned, each without the
flag `ASSIGNED`, with an ASCII spelling and the initial top-level value of its spelling, linked
from `syms`; the links of strings, vectors, and chunks; the kinds of the slots in use, none of them
a code node; the padding of the vectors' chunks; the end at `NONE` of the chain of chunks of every
string and vector; the number of slots in use, at most `readCost src`; and that every slot in use
is fixed (`SlotFixed`): its kind is no cell, no mutable pair, and no mutable chunk, and its traced
fields but a symbol's value refer to slots in use.  The registers that the reader does not write
keep their values (`ReadRegs`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault)

/-- The entry of the text of a read error. -/
def readEntry : ReadError → UInt64
  | .incomplete => M_INCOMPLETE
  | .unexpectedClose => M_CLOSE
  | .badDot => M_DOT
  | .badHash => M_HASH
  | .badChar => M_CHARNAME
  | .badToken => M_TOKEN
  | .badByte => M_BYTE
  | .badString => M_STRING

/-- The registers that the reader writes, with the status and the irritant of its outcome: all
others keep their values. -/
def ReadRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val, k := m'.k, forms := m'.forms,
                aux := m'.aux, syms := m'.syms, pos := m'.pos, lcol := m'.lcol, lpos := m'.lpos,
                tloc := m'.tloc, loc := m'.loc, mode := m'.mode, status := m'.status,
                detail := m'.detail }

/-- The program's data: a chain of cells from `w` through field `b`, each an immutable pair whose
field `a` holds a datum, ending at `NILV`.  The count of a cell's kind word holds the datum's
source location, which the relation leaves free. -/
inductive ProgRep (h : Array Slot) (t : Nat) : UInt64 → List Datum → Prop
  | nil : ProgRep h t NILV []
  | cons {w : UInt64} {i : Nat} {n : UInt64} {d : Datum} {ds : List Datum} : Obj t w i →
      (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h t (h[i]!).a d →
      ProgRep h t (h[i]!).b ds → ProgRep h t w (d :: ds)

/-- The slots of the program's cells and of the representations of its data, in order. -/
def progFoot (h : Array Slot) : UInt64 → List Datum → List Nat
  | _, [] => []
  | w, d :: ds => refIdx w :: (footList h (h[refIdx w]!).a d ++ progFoot h (h[refIdx w]!).b ds)

/-- The initial top-level value word of a spelling: the word of the standard procedure that the
table of names gives it, or `UNBOUND`. -/
def initWord (x : Sym) : UInt64 :=
  match codeOfName x with
  | some c => if 64 ≤ c ∧ c < 1000 then mkPrim c else UNBOUND
  | none => UNBOUND

/-- Every symbol slot from 1 below `t` is the symbol of an ASCII spelling, without the flag
`ASSIGNED`, whose top-level value is the initial one of its spelling. -/
def ReadSyms (h : Array Slot) (t : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < t → kindByte (h[i]!).kind = K_SYMBOL →
    ∃ x, SymAt h t (ref i) i x ∧ (h[i]!).kind = mkKind K_SYMBOL (kwCode x) 0 ∧
      (h[i]!).b = initWord x ∧ ∀ b ∈ x, b < 128

/-- The kinds of the slots that the reader allocates: pairs, symbols, strings, vectors, chunks,
and the reader's frames, so no code node. -/
def ReadKind (kb : UInt64) : Prop :=
  kb = K_PAIR ∨ kb = K_SYMBOL ∨ kb = K_STRING ∨ kb = K_VECTOR ∨ kb = K_CHUNK ∨ kb = K_FRAME

/-- The padding of a vector's chunks: for every vector from 1 below `t` whose chunks `cs` follow
its field `b`, the payload words past its length are 0. -/
def VecPad (h : Array Slot) (t : Nat) : Prop :=
  ∀ i cs, 1 ≤ i → i < t → kindByte (h[i]!).kind = K_VECTOR →
    cs.length = ((h[i]!).a.toNat + 2) / 3 → ChunkList h t (fun _ => True) (h[i]!).b cs →
    ∀ j, (h[i]!).a.toNat ≤ j → j < 3 * cs.length → payload h cs j = 0

/-- The ends of the chains of chunks: the chain of chunks of every string and every vector from 1
below `t` ends at `NONE`. -/
def ChunkEnds (h : Array Slot) (t : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < t → (kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) →
    ChunkEndAt h t i

/-- The slots that reading the program `src` may allocate: eight for each byte and sixteen more. -/
def readCost (src : LeanExe.Bytes) : Nat := 8 * src.data.size + 16

/-- The end of a reading that gives the data `ds`: the mode `TOP` with no frame, the reader's
offset at the end of the text, the program's cells in `forms`, the trees of the data, the
symbols, the links of chunks, the kinds of the slots in use, the padding of the vectors, the ends
of the chains of chunks, at most `readCost src` slots in use, all of them allocated from `top`, and
every slot in use fixed. -/
structure ReadOk (src : LeanExe.Bytes) (m' : Machine) (ds : List Datum) : Prop where
  live : m'.status = 0
  mode : m'.mode = TOP
  k : m'.k = NONE
  pos : src.size ≤ m'.pos
  forms : ProgRep m'.heap m'.top.toNat m'.forms ds
  tree : (progFoot m'.heap m'.forms ds).Nodup
  syms : SymsUnique m'.heap m'.top.toNat
  symsOk : ReadSyms m'.heap m'.top.toNat
  chain : SymChain m'.heap m'.top.toNat m'.syms
  links : ChunkLinks m'.heap m'.top.toNat
  kinds : ∀ i, 1 ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ 0 ∧
    ReadKind (kindByte (m'.heap[i]!).kind)
  pad : VecPad m'.heap m'.top.toNat
  ends : ChunkEnds m'.heap m'.top.toNat
  free : m'.free = NONE
  used : m'.top.toNat ≤ readCost src + 1
  fixed : ∀ i, Used m'.heap m'.top.toNat i → SlotFixed m'.heap m'.top.toNat i

/-- The end of the reading of `src` from `m` with the reference result `r`: out of space, only
when fewer than `readCost src` slots are free at the start; the reference's read error at its
offset, in the status and the irritant; the reference's restriction; or the data of `ReadOk`. -/
structure ReadEnd (src : LeanExe.Bytes) (m m' : Machine)
    (r : Except ReadFault (List Datum)) : Prop where
  inv : Inv m'
  regs : ReadRegs m m'
  out : (m'.status = S_SPACE ∧ room m < readCost src) ∨
    (∃ e pos, r = .error (.error e pos) ∧ m'.status = S_READ + readEntry e ∧
      m'.detail = UInt64.ofNat pos) ∨
    (∃ rr, r = .error (.restriction rr) ∧ m'.status = S_RESTRICTION + restrEntry rr) ∨
    (∃ ds, r = .ok ds ∧ ReadOk src m' ds)

/-- The main statement of part R4: from the initial machine of the export `run`, the run reads the
program's text `src` to the end that the reference reader gives, through steps from the reader's
mode (`ReachOff`), which are steps of `runStep` too.  The text is shorter than `2^32` bytes. -/
def ReadSpec : Prop :=
  ∀ (src : LeanExe.Bytes) (cap outCap runMode : UInt64), src.data.size < 2 ^ 32 →
    ∃ n m', ReachOff names src n (initMachine H_RUN cap outCap runMode) m' ∧
      ReadEnd src (initMachine H_RUN cap outCap runMode) m'
        (Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
          src.data.data.toList)

end Demos.Scheme.Refinement
