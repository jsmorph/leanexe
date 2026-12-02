module

public import LeanExe.Area
public import LeanExe.CallGraph
public import LeanExe.RV32.Encode

@[expose] public section

/-!
The code generator of the RV32IM back end: from the module that the verified compiler emits, the
index of a step function, and the words of the step's initial state, a program of the model's
instruction forms whose `main` calls the step forever and performs, after each call, the one
register access that the step requests.  Before each call `main` calls `resetRoutine`, which in a
program with an area restores the allocator's globals to their initial values, so that the
step's allocations do not accumulate across calls.  It follows the generator of the Cortex-M7
back end, `LeanExe/M7/Gen.lean`, definition by definition.  It covers the integer forms of the C
path's subset, calls, the constructs, the 64-bit loads and stores of linear memory, the accesses
of globals, `memory.size`, and `memory.grow`, and it rejects floating point and every other form
with a message.

The model names x0 to x7.  x0 reads as 0, x1 holds the return address, x2 is SP, and x3 to x7
serve as working registers: an operation loads its operands into x3:x4 and x5:x6, computes in x3
to x7, and stores its result into the slot of its height.  The value at operand-stack height `h`
lies in a frame slot of 8 bytes, its low word first.  An `i32` lies in a slot whose high word is
0, so `extendUI32` emits nothing, `wrapI64` stores x0 into the high word, an `i32` operation
computes on the low words and stores the low word alone, and a comparison stores x0 as its
result's high word.  A constant's word of 0 is stored from x0.  A function's frame holds, from SP
upward, an outgoing area of one slot for each parameter or result of the largest call in its
body, the slots of the declared locals that the body names, one slot for each operand-stack height
that the body reaches, and the slot of the return address.  A declared local that the body never
names has no slot.  The parameters stay in the caller's outgoing area, parameter `i` at
`SP + F + 8i` for a frame of `F` bytes, and the epilogue copies result `k` from the slot of height
`k` to `SP + F + 8k`.  A call copies its arguments into the outgoing area, branches with
`JAL x1`, and copies the results back.

The signed 12-bit immediates of `LW`, `SW`, and `ADDI` reach from -2,048 to 2,047 bytes, so x2
holds the frame's base, SP, plus a bias `b` of the whole program, and an access of the slot at the
offset `o` from SP takes the immediate `o - b`.  The bias is 0 when every frame with its
parameters and results, `F + 8 * max p r` bytes, and `main`'s outgoing area take at most 2,048
bytes, and 2,048 otherwise, so that the offsets reach 4,095 bytes.  `main` adds the bias when it
lowers SP, and a change of SP by more than 2,047 bytes takes two `ADDI` (`addConst`).

RISC-V has no flags.  An addition takes its carry from `SLTU` of the low sum and an addend, and a
subtraction its borrow from `SLTU` of the low words.  A comparison computes `SLTU` or `SLT` of
the high words, the equality of the high words as the difference's `SLTU` below the low words'
`SLTU`, and the disjunction, so that no branch enters an operation's code.  A shift by a register
shifts by its low 5 bits, so a 64-bit shift first selects with a mask of bit 5 of the amount the
words that a shift by 32 moves, and then shifts by the low 5 bits, with the cross term computed as
a shift by 1 and by `31 - n`, which is exact for `n = 0`.

A conditional branch reaches ±4 KiB and `JAL` ±1 MiB.  The generator computes a construct's size
before its body is emitted, and the distance to a construct's target or to a trap stub depends on
the code around it, so every conditional branch whose target lies outside its own sequence is the
branch of the opposite condition over `JAL x0`, two instructions that reach ±1 MiB, and the
generator checks each `JAL`'s offset.  Only the skips within a fixed sequence, of a known short
distance, are single conditional branches.

The prologue computes x2 less the frame's size and `divFrame` into x3, loads the stack's limit plus
the bias into x4, and branches to a trap stub when x3 lies below x4.  It then lowers SP and stores
x1.  The 16 bytes of `divFrame` are the room that `udivmod64`, which a function's divisions call,
takes below the function's SP.  `divUI64` and `remUI64` test the divisor with `OR` and branch to a
trap stub when it is 0, and otherwise call `udivmod64` at the address `Shared.udivmod`, which takes
the dividend in x3:x4 and the divisor in x5:x6 and returns the quotient in x3:x4 and the remainder
in x5:x6 (`LeanExe/RV32/Div.lean`).  Each trap stub is a `JAL x0` to itself.

A program whose functions load, store, access a global, or read or grow the memory has an area at
the address `header`, in the layout of `areaByte` of `LeanExe/Area.lean`: the size word, which
holds the memory's size in bytes less 8, global `i` in the slot at `header + 8 * (i + 1)`, and
from `header + 4096` the memory's bytes.  The area holds a memory of at most `pages` pages, a
parameter of the program and the memory's cap, the module's memory satisfies `areaOk` for `pages`
pages, its globals are at most 254 `i32`s and `i64`s, whose slots the 12-bit offsets from `header`
reach, and the stack's limit lies at or above the area's end.  A load or a store of 8 bytes at an
offset `off` of at most 2,040 loads the address's words into x3:x4 and the size word into x6,
subtracts `off` from x6, and branches to the trap stub `trapBounds` when x4 is nonzero or x3
exceeds x6, the test of `a + off + 8 ≤ pages * 65536` on registers before any addition.  It then
accesses the two words at `header + 4096 + a + off`.  An access of a global copies the two words of
its slot.  Only a program with an area has the stub `trapBounds`, after the other three.

`memory.size` loads the size word, adds 8, and shifts right by 16, which gives the memory's pages.
`memory.grow` computes the pages into x4 the same way, subtracts them from the cap, a constant of
the generator, and compares the difference with the delta as unsigned words: `SLTU` gives 1 in x7
when the growth would pass the cap.  The mask `x7 - 1` selects the delta or 0, the code stores the
size word of the pages plus the selection, which is the old size word after a failure, and the
result is the pages ORed with `0 - x7`, the old pages or `0xFFFFFFFF`, without a branch.

Every form of the model is 32 bits wide, so the generator places code in units of one
instruction, 4 bytes: `after a n` is the address `n` instructions after `a`, a function's list of
instructions has exactly its size, and every function starts at the program's base plus a
multiple of 4.  `instrSize` and `listSize` give a construct's size before its body is emitted.
-/

namespace LeanExe.RV32

open Wasm
open LeanExe.CallGraph

abbrev GenM := Except String

/-- `n` instructions of 4 bytes after `a`. -/
def after (a : UInt32) (n : Nat) : UInt32 := a + 4 * UInt32.ofNat n

/-- The return address register x1. -/
def ra : Fin 8 := 1

/-- The stack pointer x2. -/
def sp : Fin 8 := 2

/-- The type of a value that a slot holds: an `i32` or an `i64`. -/
def intType : ValueType → Bool
  | .i32 | .i64 => true
  | _ => false

/-- An offset from SP or from a base register, below 2048, as the 12-bit immediate of `LW`, `SW`,
or `ADDI`. -/
def imm (n : Nat) : GenM (Fin 4096) :=
  if h : n < 2048 then pure ⟨n, by omega⟩ else throw s!"an offset of {n} bytes beyond 2047"

/-- The offset `o` from the frame's base as the 12-bit immediate of an access at x2, which holds
the base plus the bias `b`: `o - b`, from -2048 to 2047. -/
def spOff (b o : Nat) : GenM (Fin 4096) :=
  if b ≤ o + 2048 ∧ o < b + 2048 then pure (imm12 ((o : Int) - b))
  else throw s!"an offset of {o} bytes from the frame's base beyond the reach of the bias {b}"

/-- `SW rs2, imm(rs1)` with the 12-bit immediate `imm` split into the encoding's fields. -/
def swImm (rs2 rs1 : Fin 8) (imm : Fin 4096) : Instr :=
  .sw rs2 rs1 (field 128 (imm.val / 32)) (field 32 imm.val)

/-- Loads the two words of the slot at offset `o` from SP into `lo` and `hi`, with the bias `b`. -/
def ldPair (b : Nat) (lo hi : Fin 8) (o : Nat) : GenM (List Instr) := do
  return [.lw lo sp (← spOff b o), .lw hi sp (← spOff b (o + 4))]

/-- Stores `lo` and `hi` into the two words of the slot at offset `o` from SP, with the bias
`b`. -/
def stPair (b : Nat) (lo hi : Fin 8) (o : Nat) : GenM (List Instr) := do
  return [swImm lo sp (← spOff b o), swImm hi sp (← spOff b (o + 4))]

/-- Copies the slot at offset `s` from SP to the slot at offset `d` through x3 and x4, with the
bias `b`. -/
def copySlot (b s d : Nat) : GenM (List Instr) := do
  return (← ldPair b 3 4 s) ++ (← stPair b 3 4 d)

/-- The upper 20 bits `hi` and the lower 12 bits `lo`, from -2048 to 2047, of the word `w`, below
2^32: `w = hi * 4096 + lo` modulo 2^32, as `LUI` and `ADDI` build it. -/
def splitWord (w : Nat) : Nat × Int :=
  let lo : Int := if w % 4096 < 2048 then w % 4096 else (w % 4096 : Int) - 4096
  (((w : Int) - lo).toNat / 4096 % 1048576, lo)

/-- Sets register `d` to the word `w` with `LUI` and `ADDI`, two instructions for every word. -/
def liWord (d : Fin 8) (w : Nat) : List Instr :=
  [.lui d (field 1048576 (splitWord w).1), .addi d d (imm12 (splitWord w).2)]

/-- The number of instructions that set a register to the word `w`: none for 0, which x0
holds, one for a word that `ADDI` from x0 or `LUI` alone gives, and two otherwise. -/
def wordSize (w : Nat) : Nat :=
  if w = 0 then 0 else if (splitWord w).1 = 0 ∨ (splitWord w).2 = 0 then 1 else 2

/-- Sets register `d` to the word `w`, below 2^32, in `wordSize w` instructions. -/
def movConst (d : Fin 8) (w : Nat) : List Instr :=
  if w = 0 then []
  else if (splitWord w).1 = 0 then [.addi d 0 (imm12 (splitWord w).2)]
  else if (splitWord w).2 = 0 then [.lui d (field 1048576 (splitWord w).1)]
  else liWord d w

/-- The register that holds the word `w` after `movConst d w`: x0 for 0 and `d` otherwise. -/
def constReg (d : Fin 8) (w : Nat) : Fin 8 := if w = 0 then 0 else d

/-- The number of instructions that set the two words of `v`. -/
def constSize (v : UInt64) : Nat :=
  wordSize (v.toNat % 4294967296) + wordSize (v.toNat / 4294967296)

/-- Stores `v` into the slot at offset `o` from SP, its words built in x3 and x4, with the bias
`b`. -/
def constCode (b : Nat) (v : UInt64) (o : Nat) : GenM (List Instr) := do
  let lo := v.toNat % 4294967296
  let hi := v.toNat / 4294967296
  return movConst 3 lo ++ movConst 4 hi ++ (← stPair b (constReg 3 lo) (constReg 4 hi) o)

/-- The memory's pages in `d` from the size word in `d`, the pages times 65,536 less 8: `ADDI` of
8 and `SRLI` by 16. -/
def pagesOps (d : Fin 8) : List Instr := [.addi d d (imm12 8), .srli d d 16]

/-- The growth by the delta in x3 of a memory of the pages in x4 under the cap of `cap` pages,
without a branch: x7 is 1 when the pages plus the delta pass the cap and 0 otherwise, x6 the mask
`x7 - 1`, x3 the delta under the mask, the delta or 0, and x6 then the size word of the pages plus
x3, `((x4 + x3) << 16) - 8`. -/
def growOps (cap : Nat) : List Instr :=
  liWord 6 cap ++ [.sub 6 6 4, .sltu 7 6 3, .addi 6 7 (imm12 (-1)), .and 3 3 6, .add 6 4 3,
    .slli 6 6 16, .addi 6 6 (imm12 (-8))]

/-- Sets `rd` to `rs` plus `d`, for `d` from -4096 to 4094: one `ADDI` when `d` lies from -2048 to
2047, and otherwise `ADDI` of -2048 or 2047 and `ADDI` of the rest. -/
def addConst (rd rs : Fin 8) (d : Int) : List Instr :=
  if -2048 ≤ d ∧ d ≤ 2047 then [.addi rd rs (imm12 d)]
  else if d < 0 then [.addi rd rs (imm12 (-2048)), .addi rd rd (imm12 (d + 2048))]
  else [.addi rd rs (imm12 2047), .addi rd rd (imm12 (d - 2047))]

/-- The number of instructions of `addConst` for `d`. -/
def addSize (d : Int) : Nat := if -2048 ≤ d ∧ d ≤ 2047 then 1 else 2

/-- The byte offset from `here` to `target` when it is even and lies in `[-2^bits, 2^bits)`. -/
def offsetTo (bits : Nat) (here target : UInt32) : GenM Int := do
  let d : Int := (target.toNat : Int) - (here.toNat : Int)
  if d % 2 ≠ 0 ∨ d < -((2 ^ bits : Nat) : Int) ∨ ((2 ^ bits : Nat) : Int) ≤ d then
    throw s!"a branch from {here} to {target} beyond {bits + 1} bits"
  return d

/-- `JAL rd` at `here` to `target`. -/
def jalAt (rd : Fin 8) (here target : UInt32) : GenM Instr := do
  return Instr.jalTo rd (← offsetTo 20 here target)

/-- A branch at `here` to `target`, taken when the opposite of the condition of `inv` holds:
`inv` with the offset 8, which skips the next instruction, and `JAL x0, target`. -/
def bLong (inv : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr) (here target : UInt32) :
    GenM (List Instr) := do
  return [Instr.bTo inv 8, ← jalAt 0 (after here 1) target]

/-- The bytes of stack below a function's SP that `udivmod64` takes. -/
def divFrame : Nat := 16

/-- A function's frame: the numbers of its parameters, of the slots of its outgoing area, and of
its operand-stack slots, and the indices of the declared locals that its body names, in order.
Slots are 8 bytes each, from SP upward: the outgoing area, the named declared locals, the operand
stack, and the return address. -/
structure Frame where
  params : Nat
  out : Nat
  named : List Nat
  height : Nat

/-- The frame's size in bytes, a multiple of 8. -/
def Frame.size (fr : Frame) : Nat := 8 * (fr.out + fr.named.length + fr.height + 1)

/-- The offset from SP of the slot of the return address. -/
def Frame.lrOff (fr : Frame) : Nat := 8 * (fr.out + fr.named.length + fr.height)

/-- The offset from SP of the slot of local `i`: a parameter in the caller's outgoing area, or a
named declared local in the frame. -/
def Frame.localOff (fr : Frame) (i : Nat) : Option Nat :=
  if i < fr.params then some (fr.size + 8 * i)
  else (fr.named.idxOf? i).map fun j => 8 * (fr.out + j)

/-- The offset from SP of the slot of operand-stack height `h`. -/
def Frame.opOff (fr : Frame) (h : Nat) : Option Nat :=
  if h < fr.height then some (8 * (fr.out + fr.named.length + h)) else none

/-- A construct that a branch can target: the target's address, the types of the values that a
branch to it carries, the top first, and the height under those values at the target. -/
structure Ctl where
  target : UInt32
  types : List ValueType
  base : Nat

/-- The number of values that a branch to `t` carries. -/
def Ctl.arity (t : Ctl) : Nat := t.types.length

/-- A table of the functions that calls may name: for each, its entry and the types of its
parameters and of its results. -/
abbrev Table := Nat → Option (UInt32 × List ValueType × List ValueType)

/-- What the functions of a program with an area share besides what every program shares: the
address of the trap stub for an access outside memory, the area's address, the number of pages of
the memory that it holds, and the types of the module's globals. -/
structure AreaShared where
  trapBounds : UInt32
  header : UInt32
  pages : Nat
  globals : List ValueType

/-- The address of the memory's byte 0 in the area at `header`, 4,096 bytes above it. -/
def AreaShared.memory (A : AreaShared) : UInt32 := A.header + 4096

/-- What the functions of a program share: the addresses of the trap stubs for `unreachable`, for
a division by zero, and for a frame that would pass the stack's limit, the entry of `udivmod64`,
the stack's limit, the bias of x2 over the frame's base, and, for a program with an area, what the
accesses of the area share. -/
structure Shared where
  trapUnreachable : UInt32
  trapDiv : UInt32
  trapStack : UInt32
  udivmod : UInt32
  limit : UInt32
  bias : Nat
  area : Option AreaShared

/-- What the instructions of one function need: what the program's functions share, the
function's frame, the types of its locals, parameters included, and the table of the functions
that its calls may name. -/
structure Env extends Shared where
  frame : Frame
  localTypes : List ValueType
  callee : Table

/-- The offset from SP of the slot of height `h`. -/
def Env.op (E : Env) (h : Nat) : GenM Nat :=
  match E.frame.opOff h with
  | some o => pure o
  | none => throw s!"height {h} beyond the frame's {E.frame.height} operand slots"

/-- The offset from SP of the slot of local `i`. -/
def Env.loc (E : Env) (i : Nat) : GenM Nat :=
  match E.frame.localOff i with
  | some o => pure o
  | none => throw s!"local {i} without a slot"

/-- The numbers of parameters and results of the functions of the table `callee`. -/
def sigOf (callee : Table) (k : Nat) : Option (Nat × Nat) :=
  (callee k).map fun c => (c.2.1.length, c.2.2.length)

/-- The height of the innermost construct's base, under which its code must not pop. -/
def curBase : List Ctl → Nat
  | [] => 0
  | t :: _ => t.base

/-- The copy of a branch from the operand stack of types `σ`, top first, to `t`, placed at `a`,
when the branch carries a value, and the `JAL x0`.  A construct carries at most one value, and the
values that the branch carries must have the types of `t`. -/
def branchTo (E : Env) (t : Ctl) (σ : List ValueType) (a : UInt32) : GenM (List Instr) := do
  if σ.length < t.base + t.arity ∨ t.arity > 1 ∨ σ.take t.arity ≠ t.types then
    throw "a branch with fewer values than its target takes, with more than one, or of other types"
  let moves ← if t.arity = 1 then copySlot E.bias (← E.op (σ.length - 1)) (← E.op t.base)
    else pure []
  return moves ++ [← jalAt 0 (after a moves.length) t.target]

/-- The constant `v`, a value of type `t`, pushed onto the operand stack of types `σ`: its words
stored into the slot of the new top. -/
def genConst (E : Env) (σ : List ValueType) (v : UInt64) (t : ValueType) :
    GenM (List Instr × Option (List ValueType)) := do
  return (← constCode E.bias v (← E.op σ.length), some (t :: σ))

/-- An operation on the two values on top: the loads of the lower into x3:x4 and of the top into
x5:x6, the instructions `ops`, and the store of the pair `res` into the lower's slot, a value of
type `t`. -/
def genBin (E : Env) (ctl : List Ctl) (σ : List ValueType) (ops : List Instr)
    (res : Fin 8 × Fin 8) (t : ValueType) : GenM (List Instr × Option (List ValueType)) := do
  if σ.length < curBase ctl + 2 then throw s!"an operation at height {σ.length}"
  let x ← E.op (σ.length - 2)
  let y ← E.op (σ.length - 1)
  return ((← ldPair E.bias 3 4 x) ++ (← ldPair E.bias 5 6 y) ++ ops ++
    (← stPair E.bias res.1 res.2 x), some (t :: σ.drop 2))

/-- An operation on the low words of the two `i32`s on top: the loads into x3 and x5, the
instructions `ops`, and the store of x3 into the lower's low word, whose high word stays 0. -/
def genBin32 (E : Env) (ctl : List Ctl) (σ : List ValueType) (ops : List Instr) :
    GenM (List Instr × Option (List ValueType)) := do
  if σ.length < curBase ctl + 2 ∨ σ.take 2 ≠ [.i32, .i32] then
    throw s!"an i32 operation at height {σ.length}"
  let x ← E.op (σ.length - 2)
  let y ← E.op (σ.length - 1)
  return ([.lw 3 sp (← spOff E.bias x), .lw 5 sp (← spOff E.bias y)] ++ ops ++
    [swImm 3 sp (← spOff E.bias x)], some (.i32 :: σ.drop 2))

/-- A shift of the `i64` below the top by the low word of the top: the loads into x3:x4 and x5,
the instructions `ops`, and the store of x3:x4. -/
def genShift (E : Env) (ctl : List Ctl) (σ : List ValueType) (ops : List Instr) :
    GenM (List Instr × Option (List ValueType)) := do
  if σ.length < curBase ctl + 2 then throw s!"a shift at height {σ.length}"
  let x ← E.op (σ.length - 2)
  let y ← E.op (σ.length - 1)
  return ((← ldPair E.bias 3 4 x) ++ [.lw 5 sp (← spOff E.bias y)] ++ ops ++
    (← stPair E.bias 3 4 x), some (.i64 :: σ.drop 2))

/-- The sum of x3:x4 and x5:x6 in x3:x4, with the carry of the low words in x7. -/
def addOps : List Instr := [.add 3 3 5, .sltu 7 3 5, .add 4 4 6, .add 4 4 7]

/-- x3:x4 less x5:x6 in x3:x4, with the borrow of the low words in x7. -/
def subOps : List Instr := [.sltu 7 3 5, .sub 3 3 5, .sub 4 4 6, .sub 4 4 7]

/-- The low 64 bits of the product of x3:x4 and x5:x6 in x3:x4: the high word of the low words'
product, `MULHU`, plus the low words of the two cross products. -/
def mulOps : List Instr :=
  [.mulhu 7 3 5, .mul 6 3 6, .mul 4 4 5, .mul 3 3 5, .add 4 4 6, .add 4 4 7]

/-- The equality of x3:x4 and x5:x6 as 1 or 0 in x3. -/
def eqOps : List Instr := [.xor 3 3 5, .xor 4 4 6, .or 3 3 4, .sltiu 3 3 1]

/-- The inequality of x3:x4 and x5:x6 as 1 or 0 in x3. -/
def neOps : List Instr := [.xor 3 3 5, .xor 4 4 6, .or 3 3 4, .sltu 3 0 3]

/-- Whether x3:x4 lies below x5:x6, as 1 or 0 in x3: the high words compared by `hi`, `SLTU` or
`SLT`, or equal high words and low words below.  x7 holds the low words' comparison, and the
difference of the high words lies below it exactly when it is 1 and the difference is 0. -/
def ltOps (hi : Fin 8 → Fin 8 → Fin 8 → Instr) : List Instr :=
  [.sltu 7 3 5, hi 3 4 6, .sub 4 4 6, .sltu 4 4 7, .or 3 3 4]

/-- Whether x5:x6 lies below x3:x4, as 1 or 0 in x3, with the high words compared by `hi`. -/
def gtOps (hi : Fin 8 → Fin 8 → Fin 8 → Instr) : List Instr :=
  [.sltu 7 5 3, hi 3 6 4, .sub 4 6 4, .sltu 4 4 7, .or 3 3 4]

/-- The negation of the 1 or 0 in x3. -/
def notOps : List Instr := [.xori 3 3 1]

/-- The mask of bit 5 of the amount in x5, all ones when it is set and 0 otherwise, in x6. -/
def maskOps : List Instr := [.slli 6 5 26, .srai 6 6 31]

/-- x3:x4 shifted left by x5 mod 64.  With the mask of bit 5 in x6, x4 takes x3 and x3 takes 0 when
the bit is set, which shifts by 32, and then the pair shifts by the low 5 bits `n`: the high word
takes the high word shifted by `n` and the low word shifted right by 1 and then by `31 - n`, which
`XORI` with 31 gives in the low 5 bits. -/
def shlOps : List Instr :=
  maskOps ++ [.xor 7 4 3, .and 7 7 6, .xor 4 4 7, .xori 6 6 (imm12 (-1)), .and 3 3 6,
    .sll 4 4 5, .srli 6 3 1, .xori 7 5 (imm12 31), .srl 6 6 7, .or 4 4 6, .sll 3 3 5]

/-- x3:x4 shifted right by x5 mod 64, the mirror image of `shlOps`. -/
def shrOps : List Instr :=
  maskOps ++ [.xor 7 3 4, .and 7 7 6, .xor 3 3 7, .xori 6 6 (imm12 (-1)), .and 4 4 6,
    .srl 3 3 5, .slli 6 4 1, .xori 7 5 (imm12 31), .sll 6 6 7, .or 3 3 6, .srl 4 4 5]

/-- x3:x4 shifted right arithmetically by x5 mod 64: as `shrOps`, with the high word's sign, the
high word shifted arithmetically by 31, in place of 0 when bit 5 is set, and `SRA` of the high
word. -/
def sarOps : List Instr :=
  maskOps ++ [.xor 7 3 4, .and 7 7 6, .xor 3 3 7, .srai 7 4 31, .xor 7 7 4, .and 7 7 6,
    .xor 4 4 7, .srl 3 3 5, .slli 6 4 1, .xori 7 5 (imm12 31), .sll 6 6 7, .or 3 3 6, .sra 4 4 5]

/-- A division of the `i64` below the top by the top, placed at `a`: the loads of the dividend into
x3:x4 and of the divisor into x5:x6, the test of the divisor and the branch to `trapDiv` when it is
0, the call of `udivmod64`, and the store of the pair `res`, x3:x4 for the quotient or x5:x6 for
the remainder. -/
def genDiv (E : Env) (ctl : List Ctl) (σ : List ValueType) (a : UInt32) (res : Fin 8 × Fin 8) :
    GenM (List Instr × Option (List ValueType)) := do
  if σ.length < curBase ctl + 2 then throw s!"a division at height {σ.length}"
  let x ← E.op (σ.length - 2)
  let y ← E.op (σ.length - 1)
  return ((← ldPair E.bias 3 4 x) ++ (← ldPair E.bias 5 6 y) ++ [.or 7 5 6] ++
    (← bLong (.bne 7 0) (after a 5) E.trapDiv) ++ [← jalAt ra (after a 7) E.udivmod] ++
    (← stPair E.bias res.1 res.2 x), some (.i64 :: σ.drop 2))

/-- The test of an access of 8 bytes at the offset `off`, at most 2,040, from the address in the
slot at offset `x` from SP, placed at `a`, in the area `A`, with the bias `b`: the loads of the
address into x3:x4 and of the size word into x6, the subtraction of `off` from x6, the branches to
`trapBounds` when x4 is nonzero or x3 exceeds x6, and x5 set to the memory's base plus x3. -/
def boundsCode (b : Nat) (A : AreaShared) (x off : Nat) (a : UInt32) : GenM (List Instr) := do
  return (← ldPair b 3 4 x) ++ liWord 5 A.header.toNat ++
    [.lw 6 5 0, .addi 6 6 (imm12 (-(off : Int)))] ++
    (← bLong (.beq 4 0) (after a 6) A.trapBounds) ++
    (← bLong (.bgeu 6 3) (after a 8) A.trapBounds) ++ liWord 5 A.memory.toNat ++ [.add 5 5 3]

mutual
/-- The number of instructions of `ins` at height `h`, under constructs whose branches carry `ar`
values, the innermost first, for calls of functions whose numbers of parameters and results `sig`
gives, and the height after it, or `none` when the code after it is unreachable. -/
def instrSize (sig : Nat → Option (Nat × Nat)) (ar : List Nat) (h : Nat) :
    Instruction → Nat × Option Nat
  | .localGet _ => (4, some (h + 1))
  | .localSet _ => (4, some (h - 1))
  | .localTee _ => (4, some h)
  | .constI64 v => (constSize v + 2, some (h + 1))
  | .const v => (constSize v.toUInt64 + 2, some (h + 1))
  | .eqI64 | .neI64 => (10, some (h - 1))
  | .eq => (5, some (h - 1))
  | .ltUI64 | .ltSI64 => (11, some (h - 1))
  | .leUI64 | .geUI64 | .leSI64 => (12, some (h - 1))
  | .eqzI64 => (6, some h)
  | .eqz => (3, some h)
  | .addI64 | .subI64 => (10, some (h - 1))
  | .andI64 | .orI64 | .xorI64 => (8, some (h - 1))
  | .mulI64 => (12, some (h - 1))
  | .and => (4, some (h - 1))
  | .shlI64 | .shrUI64 => (18, some (h - 1))
  | .shrSI64 => (20, some (h - 1))
  | .wrapI64 => (1, some h)
  | .extendUI32 => (0, some h)
  | .divUI64 | .remUI64 => (10, some (h - 1))
  | .load64 _ => (17, some h)
  | .store64 _ => (17, some (h - 2))
  | .globalGet _ => (6, some (h + 1))
  | .globalSet _ => (6, some (h - 1))
  | .memorySize => (7, some (h + 1))
  | .memoryGrow => (20, some h)
  | .unreachable => (1, none)
  | .br n => (4 * ar[n]?.getD 0 + 1, none)
  | .br_if n => (if ar[n]?.getD 0 = 0 then 3 else 4 * ar[n]?.getD 0 + 3, some (h - 1))
  | .ret => (4 * ar.getLast?.getD 0 + 1, none)
  | .block _ ra body _ _ => ((listSize sig (ra :: ar) h body).1, some (h + ra))
  | .loop _ ra body _ _ => ((listSize sig (0 :: ar) h body).1, some (h + ra))
  | .iff _ ra thn els _ _ =>
      ((listSize sig (ra :: ar) (h - 1) thn).1 + (listSize sig (ra :: ar) (h - 1) els).1 + 4,
        some (h - 1 + ra))
  | .call k =>
      match sig k with
      | some (p, r) => (4 * p + 1 + 4 * r, some (h - p + r))
      | none => (0, none)
  | _ => (0, none)

/-- The number of instructions of `is` at height `h` and the height after them, or `none` when
their end is unreachable. -/
def listSize (sig : Nat → Option (Nat × Nat)) (ar : List Nat) (h : Nat) :
    List Instruction → Nat × Option Nat
  | [] => (0, some h)
  | i :: rest =>
      match (instrSize sig ar h i).2 with
      | none => ((instrSize sig ar h i).1, none)
      | some h' => ((instrSize sig ar h i).1 + (listSize sig ar h' rest).1,
          (listSize sig ar h' rest).2)
end

mutual
/-- The instructions of `ins` placed at `a`, on the operand stack of types `σ`, top first, under
the constructs `ctl`, and the types after it, or `none` when the code after it is unreachable. -/
def genInstr (E : Env) (ctl : List Ctl) (σ : List ValueType) (a : UInt32) :
    Instruction → GenM (List Instr × Option (List ValueType))
  | .localGet i => do
      match E.localTypes[i]? with
      | some t => return (← copySlot E.bias (← E.loc i) (← E.op σ.length), some (t :: σ))
      | none => throw s!"local {i} of {E.localTypes.length}"
  | .localSet i => do
      if σ.length < curBase ctl + 1 ∨ σ.head? ≠ E.localTypes[i]? then
        throw s!"local.set {i} at height {σ.length}"
      return (← copySlot E.bias (← E.op (σ.length - 1)) (← E.loc i), some σ.tail)
  | .localTee i => do
      if σ.length < curBase ctl + 1 ∨ σ.head? ≠ E.localTypes[i]? then
        throw s!"local.tee {i} at height {σ.length}"
      return (← copySlot E.bias (← E.op (σ.length - 1)) (← E.loc i), some σ)
  | .constI64 v => genConst E σ v .i64
  | .const v => genConst E σ v.toUInt64 .i32
  | .eqI64 => genBin E ctl σ eqOps (3, 0) .i32
  | .neI64 => genBin E ctl σ neOps (3, 0) .i32
  | .eq => genBin32 E ctl σ [.xor 3 3 5, .sltiu 3 3 1]
  | .ltUI64 => genBin E ctl σ (ltOps .sltu) (3, 0) .i32
  | .leUI64 => genBin E ctl σ (gtOps .sltu ++ notOps) (3, 0) .i32
  | .geUI64 => genBin E ctl σ (ltOps .sltu ++ notOps) (3, 0) .i32
  | .ltSI64 => genBin E ctl σ (ltOps .slt) (3, 0) .i32
  | .leSI64 => genBin E ctl σ (gtOps .slt ++ notOps) (3, 0) .i32
  | .eqzI64 => do
      if σ.length < curBase ctl + 1 then throw s!"eqz at height {σ.length}"
      let x ← E.op (σ.length - 1)
      return ((← ldPair E.bias 3 4 x) ++ [.or 3 3 4, .sltiu 3 3 1] ++ (← stPair E.bias 3 0 x),
        some (.i32 :: σ.tail))
  | .eqz => do
      if σ.length < curBase ctl + 1 ∨ σ.head? ≠ some .i32 then
        throw s!"eqz at height {σ.length}"
      let x ← spOff E.bias (← E.op (σ.length - 1))
      return ([.lw 3 sp x, .sltiu 3 3 1, swImm 3 sp x], some (.i32 :: σ.tail))
  | .addI64 => genBin E ctl σ addOps (3, 4) .i64
  | .subI64 => genBin E ctl σ subOps (3, 4) .i64
  | .mulI64 => genBin E ctl σ mulOps (3, 4) .i64
  | .andI64 => genBin E ctl σ [.and 3 3 5, .and 4 4 6] (3, 4) .i64
  | .and => genBin32 E ctl σ [.and 3 3 5]
  | .orI64 => genBin E ctl σ [.or 3 3 5, .or 4 4 6] (3, 4) .i64
  | .xorI64 => genBin E ctl σ [.xor 3 3 5, .xor 4 4 6] (3, 4) .i64
  | .shlI64 => genShift E ctl σ shlOps
  | .shrUI64 => genShift E ctl σ shrOps
  | .shrSI64 => genShift E ctl σ sarOps
  | .wrapI64 => do
      if σ.length < curBase ctl + 1 then throw s!"wrap at height {σ.length}"
      return ([swImm 0 sp (← spOff E.bias ((← E.op (σ.length - 1)) + 4))],
        some (.i32 :: σ.tail))
  | .extendUI32 => do
      if σ.length < curBase ctl + 1 ∨ σ.head? ≠ some .i32 then
        throw s!"extend at height {σ.length}"
      return ([], some (.i64 :: σ.tail))
  | .divUI64 => genDiv E ctl σ a (3, 4)
  | .remUI64 => genDiv E ctl σ a (5, 6)
  | .load64 off => do
      match E.area with
      | none => throw "a load in a program without an area"
      | some A =>
          if σ.length < curBase ctl + 1 ∨ ¬ (σ.head? = some .i32 ∨ σ.head? = some .i64) then
            throw s!"a load at height {σ.length}"
          if 2040 < off.toNat then throw s!"a load at offset {off}"
          let x ← E.op (σ.length - 1)
          return ((← boundsCode E.bias A x off.toNat a) ++
            [.lw 3 5 (← imm off.toNat), .lw 4 5 (← imm (off.toNat + 4))] ++
            (← stPair E.bias 3 4 x), some (.i64 :: σ.tail))
  | .store64 off => do
      match E.area with
      | none => throw "a store in a program without an area"
      | some A =>
          if σ.length < curBase ctl + 2 ∨ σ.head? ≠ some .i64 ∨
              ¬ (σ[1]? = some .i32 ∨ σ[1]? = some .i64) then
            throw s!"a store at height {σ.length}"
          if 2040 < off.toNat then throw s!"a store at offset {off}"
          let x ← E.op (σ.length - 2)
          let y ← E.op (σ.length - 1)
          return ((← boundsCode E.bias A x off.toNat a) ++ (← ldPair E.bias 3 4 y) ++
            [swImm 3 5 (← imm off.toNat), swImm 4 5 (← imm (off.toNat + 4))], some (σ.drop 2))
  | .globalGet i => do
      match E.area with
      | none => throw s!"global {i} in a program without an area"
      | some A =>
          match A.globals[i]? with
          | some t =>
              return (liWord 5 A.header.toNat ++ [.lw 3 5 (← imm (8 * (i + 1))),
                .lw 4 5 (← imm (8 * (i + 1) + 4))] ++ (← stPair E.bias 3 4 (← E.op σ.length)),
                some (t :: σ))
          | none => throw s!"global {i} of {A.globals.length}"
  | .globalSet i => do
      match E.area with
      | none => throw s!"global {i} in a program without an area"
      | some A =>
          if σ.length < curBase ctl + 1 ∨ σ.head? ≠ A.globals[i]? then
            throw s!"global.set {i} at height {σ.length}"
          return ((← ldPair E.bias 3 4 (← E.op (σ.length - 1))) ++ liWord 5 A.header.toNat ++
            [swImm 3 5 (← imm (8 * (i + 1))), swImm 4 5 (← imm (8 * (i + 1) + 4))],
            some σ.tail)
  | .memorySize => do
      match E.area with
      | none => throw "memory.size in a program without an area"
      | some A =>
          return (liWord 5 A.header.toNat ++ [.lw 3 5 0] ++ pagesOps 3 ++
            (← stPair E.bias 3 0 (← E.op σ.length)), some (.i32 :: σ))
  | .memoryGrow => do
      match E.area with
      | none => throw "memory.grow in a program without an area"
      | some A =>
          if σ.length < curBase ctl + 1 ∨ σ.head? ≠ some .i32 then
            throw s!"memory.grow at height {σ.length}"
          let x ← E.op (σ.length - 1)
          return ([.lw 3 sp (← spOff E.bias x)] ++ liWord 5 A.header.toNat ++ [.lw 4 5 0] ++
            pagesOps 4 ++ growOps A.pages ++ [swImm 6 5 0, .sub 7 0 7, .or 3 4 7] ++
            (← stPair E.bias 3 0 x), some (.i32 :: σ.tail))
  | .unreachable => do return ([← jalAt 0 a E.trapUnreachable], none)
  | .br n => do
      match ctl[n]? with
      | some t => return (← branchTo E t σ a, none)
      | none => throw s!"br {n} under {ctl.length} constructs"
  | .br_if n => do
      if σ.length < curBase ctl + 1 ∨ σ.head? ≠ some .i32 then
        throw s!"br_if at height {σ.length}"
      match ctl[n]? with
      | some t =>
          let c ← spOff E.bias (← E.op (σ.length - 1))
          if t.arity = 0 then
            return (.lw 3 sp c :: (← bLong (.beq 3 0) (after a 1) t.target), some σ.tail)
          return ([.lw 3 sp c, Instr.bTo (.beq 3 0) (4 * (4 * t.arity + 2))] ++
            (← branchTo E t σ.tail (after a 2)), some σ.tail)
      | none => throw s!"br_if {n} under {ctl.length} constructs"
  | .ret => do
      match ctl.getLast? with
      | some t => return (← branchTo E t σ a, none)
      | none => throw "ret outside a function"
  | .block pa ra body _ rts => do
      if pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra then
        throw "a block with parameters, more than one result, or results without their types"
      let n := (listSize (sigOf E.callee) (ra :: ctl.map (·.arity)) σ.length body).1
      let inner := { target := after a n, types := rts.reverse, base := σ.length } :: ctl
      let (code, fin) ← genList E inner σ a body
      if fin.any (· ≠ rts.reverse ++ σ) then throw "a block that ends with other types"
      return (code, some (rts.reverse ++ σ))
  | .loop pa ra body _ rts => do
      if pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra then
        throw "a loop with parameters, more than one result, or results without their types"
      let inner := { target := a, types := [], base := σ.length } :: ctl
      let (code, fin) ← genList E inner σ a body
      if fin.any (· ≠ rts.reverse ++ σ) then throw "a loop that ends with other types"
      return (code, some (rts.reverse ++ σ))
  | .iff pa ra thn els _ rts => do
      if pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra ∨ σ.length < curBase ctl + 1 ∨
          σ.head? ≠ some .i32 then
        throw "an if with parameters, more than one result, results without types, or no condition"
      let c ← spOff E.bias (← E.op (σ.length - 1))
      let ar := ra :: ctl.map (·.arity)
      let aB := after a (3 + (listSize (sigOf E.callee) ar (σ.length - 1) thn).1)
      let aElse := after aB 1
      let aEnd := after aElse (listSize (sigOf E.callee) ar (σ.length - 1) els).1
      let inner := { target := aEnd, types := rts.reverse, base := σ.length - 1 } :: ctl
      let (ti, ta) ← genList E inner σ.tail (after a 3) thn
      let (ei, ea) ← genList E inner σ.tail aElse els
      if ta.any (· ≠ rts.reverse ++ σ.tail) ∨ ea.any (· ≠ rts.reverse ++ σ.tail) then
        throw "an if whose branches end with other types"
      return (.lw 3 sp c :: (← bLong (.bne 3 0) (after a 1) aElse) ++ ti ++
        [← jalAt 0 aB aEnd] ++ ei, some (rts.reverse ++ σ.tail))
  | .call k => do
      match E.callee k with
      | none => throw s!"a call of function {k}, which the program lacks"
      | some (target, ps, rs) =>
          let h := σ.length
          let p := ps.length
          if h < curBase ctl + p ∨ E.frame.out < max p rs.length ∨ σ.take p ≠ ps.reverse then
            throw s!"a call of function {k} at height {h}"
          let args ← (List.range p).mapM fun i => do
            copySlot E.bias (← E.op (h - p + i)) (8 * i)
          let res ← (List.range rs.length).mapM fun j => do
            copySlot E.bias (8 * j) (← E.op (h - p + j))
          return (args.flatten ++ [← jalAt ra (after a (4 * p)) target] ++ res.flatten,
            some (rs.reverse ++ σ.drop p))
  | i => throw s!"the form {repr i} lies outside the generator's forms"

/-- The instructions of `is` placed at `a`, on the operand stack of types `σ` under the
constructs `ctl`, and the types after them, or `none` when their end is unreachable. -/
def genList (E : Env) (ctl : List Ctl) (σ : List ValueType) (a : UInt32) :
    List Instruction → GenM (List Instr × Option (List ValueType))
  | [] => return ([], some σ)
  | i :: rest => do
      let (c1, fin) ← genInstr E ctl σ a i
      match fin with
      | none => return (c1, none)
      | some σ' =>
          let (c2, fin') ← genList E ctl σ' (after a c1.length) rest
          return (c1 ++ c2, fin')
end

/-- The height after `ins` at height `h`, or `none` when the code after it is unreachable, as
`instrSize` gives it. -/
def heightAfter (sig : Nat → Option (Nat × Nat)) (h : Nat) : Instruction → Option Nat
  | .block _ ra _ _ _ | .loop _ ra _ _ _ => some (h + ra)
  | .iff _ ra _ _ _ _ => some (h - 1 + ra)
  | i => (instrSize sig [] h i).2

mutual
/-- The largest operand-stack height that `ins` reaches from height `h`. -/
def instrPeak (sig : Nat → Option (Nat × Nat)) (h : Nat) : Instruction → Nat
  | .block _ _ body _ _ | .loop _ _ body _ _ => listPeak sig h body
  | .iff _ _ thn els _ _ => max h (max (listPeak sig (h - 1) thn) (listPeak sig (h - 1) els))
  | i => max h ((heightAfter sig h i).getD h)

/-- The largest operand-stack height that `is` reaches from height `h`. -/
def listPeak (sig : Nat → Option (Nat × Nat)) (h : Nat) : List Instruction → Nat
  | [] => h
  | i :: rest =>
      match heightAfter sig h i with
      | none => instrPeak sig h i
      | some h' => max (instrPeak sig h i) (listPeak sig h' rest)
end

mutual
/-- The locals that `ins` names. -/
def instrLocals : Instruction → List Nat
  | .localGet i | .localSet i | .localTee i => [i]
  | .block _ _ body _ _ | .loop _ _ body _ _ => listLocals body
  | .iff _ _ thn els _ _ => listLocals thn ++ listLocals els
  | _ => []

/-- The locals that the instructions `is` name. -/
def listLocals : List Instruction → List Nat
  | [] => []
  | i :: rest => instrLocals i ++ listLocals rest
end

mutual
/-- Whether `ins` accesses the area: a load, a store, an access of a global, `memory.size`, or
`memory.grow`, also in the body of a construct. -/
def instrArea : Instruction → Bool
  | .load64 _ | .store64 _ | .globalGet _ | .globalSet _ | .memorySize | .memoryGrow => true
  | .block _ _ body _ _ | .loop _ _ body _ _ => listArea body
  | .iff _ _ thn els _ _ => listArea thn || listArea els
  | _ => false

/-- Whether one of the instructions `is` accesses the area. -/
def listArea : List Instruction → Bool
  | [] => false
  | i :: rest => instrArea i || listArea rest
end

/-- The number whose bit `i` is set for each `i` of `is`. -/
def bitsOf (is : List Nat) : Nat := is.foldl (fun acc i => acc ||| 1 <<< i) 0

/-- The frame of the function `f`, whose calls name functions whose numbers of parameters and
results `sig` gives.  The locals that the body names are the set bits of one number, so the
kernel's evaluation of the generator tests each declared local with a shift and a mask. -/
def frameOf (sig : Nat → Option (Nat × Nat)) (f : Function) : Frame :=
  let p := f.params.length
  let names := bitsOf (listLocals f.body)
  { params := p
    out := (callsIn f.body).foldl (fun acc k => max acc ((sig k).elim 0 fun (q, r) => max q r)) 0
    named := (List.range f.locals.length).filterMap fun j =>
      if names.testBit (p + j) then some (p + j) else none
    height := max f.results.length (listPeak sig 0 f.body) }

/-- The number of instructions that clear the slots of the named declared locals of `fr`, two
stores of x0 for each. -/
def clearSize (fr : Frame) : Nat := 2 * fr.named.length

/-- The number of instructions of the prologue of a frame of `F` bytes. -/
def prologueSize (F : Nat) : Nat :=
  addSize (-((F + divFrame : Nat) : Int)) + 4 + addSize (-(F : Int)) + 1

/-- The number of instructions of the epilogue of a function with `r` results and a frame of `F`
bytes. -/
def epilogueSize (r F : Nat) : Nat := 4 * r + 2 + addSize F

/-- The most instructions of a prologue, for a frame of more than 2,032 bytes. -/
def prologueMax : Nat := 9

/-- The most instructions of the epilogue of a function with `r` results. -/
def epilogueMax (r : Nat) : Nat := 4 * r + 4

/-- The number of instructions of the function `f`, whose calls name functions whose numbers of
parameters and results `sig` gives. -/
def functionSize (sig : Nat → Option (Nat × Nat)) (f : Function) : Nat :=
  prologueSize (frameOf sig f).size + clearSize (frameOf sig f) +
    (listSize sig [f.results.length] 0 f.body).1 +
    epilogueSize f.results.length (frameOf sig f).size

/-- The instructions of the function `f` placed at `entry`.  The prologue sets x3 to x2 less the
frame's size and `divFrame`, compares it with the stack's limit plus the bias in x4, and branches to
`trapStack` when it lies below, and it then lowers x2 and stores x1.  The clearing of the named
declared locals and the body follow, then the epilogue, which copies the results to the caller's
outgoing area, reloads x1, raises SP, and returns with `JALR x0, 0(x1)`.  Its calls name the
functions of `callee`. -/
def genFunction (callee : Table) (S : Shared) (entry : UInt32) (f : Function) :
    GenM (List Instr) := do
  let p := f.params.length
  let r := f.results.length
  let fr := frameOf (sigOf callee) f
  let types := f.params ++ f.locals
  if !(f.params ++ f.results).all intType then
    throw "a parameter or result that is neither an i32 nor an i64"
  if !fr.named.all fun i => (types[i]?.map intType).getD false then
    throw "a named local that is neither an i32 nor an i64"
  let F := fr.size
  let b := S.bias
  if 4096 < F + divFrame ∨ b + 2048 < F + 8 * max p r then
    throw s!"a frame of {F} bytes whose offsets reach {F + 8 * max p r - 4} with the bias {b}"
  let E : Env := { toShared := S, frame := fr, localTypes := types, callee := callee }
  let k := addSize (-((F + divFrame : Nat) : Int))
  let prologue := addConst 3 sp (-((F + divFrame : Nat) : Int)) ++
    liWord 4 (S.limit.toNat + b) ++ (← bLong (.bgeu 3 4) (after entry (k + 2)) S.trapStack) ++
    addConst sp sp (-(F : Int)) ++ [swImm ra sp (← spOff b fr.lrOff)]
  let clear ← fr.named.mapM fun i => do stPair b 0 0 (← E.loc i)
  let bodyA := after entry (prologueSize F + clearSize fr)
  let epilogueA := after bodyA (listSize (sigOf callee) [r] 0 f.body).1
  let (body, fin) ←
    genList E [{ target := epilogueA, types := f.results.reverse, base := 0 }] [] bodyA f.body
  if fin.any (· ≠ f.results.reverse) then throw "a function body that ends with other types"
  let results ← (List.range r).mapM fun k => do copySlot b (← E.op k) (F + 8 * k)
  return prologue ++ clear.flatten ++ body ++ results.flatten ++
    [.lw ra sp (← spOff b fr.lrOff)] ++ addConst sp sp F ++ [.jalr 0 ra 0]

/-- The number of instructions of `main`'s start for the initial state `s0` and the bias `b`: the
frame, the state's words, and the last value. -/
def mainStart (s0 : List UInt64) (b : Nat) : Nat :=
  addSize ((b : Int) - (8 * (s0.length + 1) : Nat)) + (s0.map fun w => constSize w + 2).sum + 2

/-- The number of instructions of `main` for the initial state `s0` and the bias `b`. -/
def mainSize (s0 : List UInt64) (b : Nat) : Nat := mainStart s0 b + 18

/-- `main` placed at `a` for the step at `step` and the reset routine at `rst`, from the state of
the words `s0`, with the device window from `dev`.  It lowers SP by the outgoing area of the
step's `n + 1` parameters and results, for the `n` words of `s0`, and stores the state's words into
slots 0 to `n - 1` and 0 into slot `n`.  Each window calls the reset routine and then the step with
`JAL x1`; the step leaves the new state in slots 0 to `n - 1` and the request `q` in slot `n`, and
the window performs the request: the address `dev + 4 * ((q >> 32) & 65535)`, which `SLLI` by 16
and `SRLI` by 14 of the high word give, and bit 63 set, the high word below 0 as a signed number,
for a write of the low word, after which slot `n` holds 0, or clear for a read, whose value slot
`n` then holds, zero-extended.  `main` lowers x2 from the stack's top by the outgoing area and
raises it by the bias `b`.  The loop's head lies at `mainStart s0 b` instructions. -/
def genMain (a step rst dev : UInt32) (b : Nat) (s0 : List UInt64) : GenM (List Instr) := do
  let n := s0.length
  if 2048 < 8 * (n + 1) then throw s!"an outgoing area of {n + 1} slots beyond 2,048 bytes"
  let q ← spOff b (8 * n)
  let qh ← spOff b (8 * n + 4)
  let words ← s0.zipIdx.mapM fun (w, i) => constCode b w (8 * i)
  let start := addConst sp sp ((b : Int) - (8 * (n + 1) : Nat)) ++ words.flatten ++
    [swImm 0 sp q, swImm 0 sp qh]
  let head := after a start.length
  let rd := after head 9
  let wr := after rd 4
  let window := [← jalAt ra head rst, ← jalAt ra (after head 1) step, .lw 4 sp qh,
    .slli 5 4 16, .srli 5 5 14] ++ liWord 6 dev.toNat ++ [.add 6 6 5, Instr.bTo (.blt 4 0) 20]
  let read := [.lw 3 6 0, swImm 3 sp q, swImm 0 sp qh, ← jalAt 0 (after rd 3) head]
  let write := [.lw 3 sp q, swImm 3 6 0, swImm 0 sp q, swImm 0 sp qh,
    ← jalAt 0 (after wr 4) head]
  return start ++ window ++ read ++ write

/-- The store of the word `w` at the offset `o`, below 2048, from x5: `SW x0` for 0, and
`movConst` into x6 and `SW x6` otherwise. -/
def storeWordAt (o w : Nat) : List Instr :=
  if w = 0 then [swImm 0 5 (field 4096 o)] else movConst 6 w ++ [swImm 6 5 (field 4096 o)]

/-- The stores of the values `vs` into the slots of globals `k`, `k + 1`, ... of the area whose
header x5 holds, each value's low word at `8 (i + 1)` and high word at `8 (i + 1) + 4`. -/
def resetStores : Nat → List Value → List Instr
  | _, [] => []
  | i, v :: vs => storeWordAt (8 * (i + 1)) (wordOf v).toUInt32.toNat ++
      storeWordAt (8 * (i + 1) + 4) (wordOf v >>> 32).toUInt32.toNat ++ resetStores (i + 1) vs

/-- The routine that `main` calls before each call of the step: in a program with an area at
`header`, the stores of the module's initial globals, which the allocator's state occupies, and
then the return with `JALR x0, 0(x1)`.  It restores the heap that the area's setup leaves, so each
call of the step allocates from the same heap. -/
def resetRoutine (m : Module) (header : UInt32) (area : Option (List ValueType)) : List Instr :=
  (if area.isSome then liWord 5 header.toNat ++ resetStores 0 (m.globals.map (·.init)) else []) ++
    [.jalr 0 ra 0]

/-- The entries of the functions of `fs`, laid out one after another from `a`, with the types of
their parameters and results, by index. -/
def entriesFrom (sig : Nat → Option (Nat × Nat)) :
    UInt32 → List (Nat × Function) → List (Nat × UInt32 × List ValueType × List ValueType)
  | _, [] => []
  | a, (j, f) :: rest =>
      (j, a, f.params, f.results) :: entriesFrom sig (after a (functionSize sig f)) rest

/-- The address after the functions of `fs`, laid out one after another from `a`. -/
def endOf (sig : Nat → Option (Nat × Nat)) : UInt32 → List (Nat × Function) → UInt32
  | a, [] => a
  | a, (_, f) :: rest => endOf sig (after a (functionSize sig f)) rest

/-- The table of the functions of `entries` that `targets` names. -/
def tableOf (targets : List Nat)
    (entries : List (Nat × UInt32 × List ValueType × List ValueType)) : Table :=
  fun j => if j ∈ targets then (entries.find? (·.1 = j)).map (·.2) else none

/-- The instructions of the functions of `fs`, one after another from `a`, each checked against
its size. -/
def genFunctions (callee : Table) (S : Shared) :
    UInt32 → List (Nat × Function) → GenM (List Instr)
  | _, [] => pure []
  | a, (j, f) :: rest => do
      let is ← genFunction callee S a f
      let n := functionSize (sigOf callee) f
      if is.length ≠ n then
        throw s!"function {j}: {is.length} instructions against a size of {n}"
      return is ++ (← genFunctions callee S (after a n) rest)

/-- Whether one of the functions `fs` accesses the area. -/
def fnsArea (fs : List (Nat × Function)) : Bool := fs.any fun x => listArea x.2.body

/-- The types of the globals of `m` when one of the functions `fs` accesses the area of `pages`
pages at `header`, or `none` when none does.  With an area, the memory of `m` has 32-bit addresses
and from 1 to `pages` pages, the globals are at most 254 `i32`s and `i64`s, and the stack's limit
`limit` lies at or above the area's end. -/
def areaOf (m : Module) (fs : List (Nat × Function)) (header : UInt32) (pages : Nat)
    (limit : UInt32) : GenM (Option (List ValueType)) := do
  if !fnsArea fs then return none
  if !areaOk m pages then throw s!"a memory that an area of {pages} pages does not hold"
  let gts ← match globalTypesOf m with
    | some gts =>
        if 254 < gts.length then throw "more than 254 globals"
        else if gts.all intType then pure gts
        else throw "a global that is neither an i32 nor an i64"
    | none => throw "a global that is not a number"
  if header.toNat % 4 ≠ 0 ∨ limit.toNat < header.toNat + areaSize pages then
    throw s!"an area at {header} that is not aligned or that passes the stack's limit {limit}"
  return some gts

/-- The number of trap stubs of a program with an area, when `area` holds its globals' types, or
without one. -/
def stubCount (area : Option (List ValueType)) : Nat := if area.isSome then 4 else 3

/-- The trap stubs, each a `JAL x0` to itself. -/
def trapStubs (area : Option (List ValueType)) : List Instr :=
  List.replicate (stubCount area) (Instr.jalTo 0 0)

/-- The addresses that the functions of a program share, from the end `traps` of the functions,
with the area of `pages` pages at `header`, the stack's limit `limit`, and the bias `b`, for a
program with an area, when `area` holds its globals' types, or without one: the trap stubs and
`udivmod64` after them. -/
def progShared (traps header : UInt32) (pages : Nat) (limit : UInt32) (b : Nat)
    (area : Option (List ValueType)) : Shared :=
  { trapUnreachable := traps, trapDiv := after traps 1, trapStack := after traps 2,
    udivmod := after traps (stubCount area), limit, bias := b,
    area := area.map fun gts => { trapBounds := after traps 3, header, pages, globals := gts } }

/-- The bias of x2 over the frame's base for the functions `fs`, whose calls name functions whose
numbers of parameters and results `sig` gives, and `main`'s outgoing area of `n` slots: 0 when
every frame with its parameters and results and the outgoing area take at most 2,048 bytes, so
that the offsets reach them from 0, and 2,048 otherwise. -/
def progBias (sig : Nat → Option (Nat × Nat)) (fs : List (Nat × Function)) (n : Nat) : Nat :=
  if 8 * n ≤ 2048 ∧ fs.all fun (_, f) =>
      (frameOf sig f).size + 8 * max f.params.length f.results.length ≤ 2048
  then 0 else 2048

/-- The bias of the program of step `k` of `m` from the state `s0`, as `genProgram` computes it. -/
def biasOf (m : Module) (k : Nat) (s0 : List UInt64) : Nat :=
  match (reachFrom m k).mapM (funcOf m) with
  | .ok fs => progBias (sigIn (callTargets m k) fs) fs (s0.length + 1)
  | .error _ => 0

/-- The program that runs function `k` of `m` as a step from the state of the words `s0`, placed at
`base`, with the stack's limit `limit`, the device window from `dev`, the area of `pages` pages at
`header` for a program with one, and the code `div b` of `udivmod64` for the program's bias `b`:
`main`, the
functions that calls reach from function `k`, `k` first, the trap stubs of `unreachable`, of a
division by zero, of the stack, and, with an area, of an access outside memory, each a `JAL x0` to
itself, `div b`, and the reset routine.  Function `k` takes and returns `s0.length + 1` values of type `i64`. -/
def genProgram (m : Module) (k : Nat) (s0 : List UInt64) (base limit dev header : UInt32)
    (pages : Nat) (div : Nat → List Instr) : GenM (List Instr) := do
  let fs ← (reachFrom m k).mapM (funcOf m)
  let targets := callTargets m k
  let sig := sigIn targets fs
  let b := progBias sig fs (s0.length + 1)
  let first := after base (mainSize s0 b)
  let entries := entriesFrom sig first fs
  let callee := tableOf targets entries
  let traps := endOf sig first fs
  let entry ← match (entries.find? (·.1 = k)).map (·.2) with
    | some (e, ps, rs) =>
        let w := List.replicate (s0.length + 1) ValueType.i64
        if ps = w ∧ rs = w then pure e
        else throw s!"function {k} does not take and return {s0.length + 1} i64s"
    | none => throw s!"no function {k}"
  let area ← areaOf m fs header pages limit
  let main ← genMain base entry (after traps (stubCount area + (div b).length)) dev b s0
  if main.length ≠ mainSize s0 b then
    throw s!"main: {main.length} instructions against {mainSize s0 b}"
  let fns ← genFunctions callee (progShared traps header pages limit b area) first fs
  return main ++ fns ++ trapStubs area ++ div b ++ resetRoutine m header area

end LeanExe.RV32
