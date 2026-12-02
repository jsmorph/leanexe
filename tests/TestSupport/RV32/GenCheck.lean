module

public import Std.Data.HashMap
public import Interpreter.Wasm.Semantics
public import LeanExe.RV32.Div
public import TestSupport.RV32.Cosim

@[expose] public section

/-!
A test of the code that `LeanExe/RV32/Gen.lean` generates for the WebAssembly forms on operand slots
and of `udivmod64` of `LeanExe/RV32/Div.lean`, on QEMU's `virt` machine and in the model.  `harness`
writes an assembly file of three sections.  The section `.genops`, which the linker places at
`opsBase`, holds `udivmod64` for the biases 0 and 2,048, four trap stubs from `trapsAt`, and the
code that `genInstr` gives each form of `allForms` in a frame of two operand slots and one
parameter, for each bias, each piece at its own slot of 256 bytes and followed by `jr s1`.  The
section `.genarea`, at `header`, holds an area of `capPages` pages in the layout of
`LeanExe/Area.lean`: the size word of a memory of one page, four globals, and the memory, whose
first 512 bytes come from SplitMix64.  The harness, in `.text` at `0x80000000`, runs the cases of a
table: it stores the case's four operand words into the two slots of a frame with room below it,
sets x2 to the frame plus the piece's bias, sets x1, x3, x4, and x7 to other values, jumps to the
form's code with the return address in s1, and saves the two words at the case's result address,
the frame's slot 0, the parameter's slot for `local.tee`, or the area's words for a store, x2's
distance from the frame plus the bias, and the size word.  A trap stub jumps to the harness's
handler, which stores a marker in both words of slot 0 and returns to s1.  The harness keeps its
own state in registers above x7, which no form of the model names, and prints the results on the
NS16550A with byte loads and stores, as the co-simulation does.

`check` regenerates the cases from the seed and compares each printed line with the result that
Lean's `UInt64` operations give, or for `unreachable`, `local.tee`, `i32.const`, `i32.eq`,
`memory.size`, and `memory.grow` Talos's `execOne`, with the marker for a trap, and with the result
of running the form's code in the model from the same state.  Every case must also leave x2 as it
found it and the size word of the memory's pages after Talos's run.  The cases of `memory.size` and
`memory.grow` run last and in order, since a growth changes the size word that the later cases
read.
-/

namespace TestSupport.RV32.GenCheck

open LeanExe.RV32 Wasm TestSupport.RV32

/-- The address of the generated pieces: `udivmod64` for the bias 0 at the start. -/
def opsBase : UInt32 := 0x80800000

/-- The address of `udivmod64` for the bias `b`, 0 or 2,048. -/
def udivAt (b : Nat) : UInt32 := opsBase + if b = 0 then 0 else 0x100

/-- The addresses of the trap stubs of `unreachable`, a division by zero, the stack, and an
access outside the memory, one word apart. -/
def trapsAt : UInt32 := opsBase + 0x200

/-- The address of the code of form `j`. -/
def slotAt (j : Nat) : UInt32 := opsBase + 0x300 + 0x100 * UInt32.ofNat j

/-- The address of the area. -/
def header : UInt32 := 0x80900000

/-- The pages of the area's memory, the cap of `memory.grow`. -/
def capPages : Nat := 4

/-- The types of the area's globals. -/
def globalTypes : List ValueType := [.i64, .i32, .i64, .i64]

/-- The frame of every form's code: two operand slots, at 0 and 8 from SP, and one parameter, local
0, at 24. -/
def frame : Frame := { params := 1, out := 0, named := [], height := 2 }

/-- What the forms' code shares. -/
def shared (b : Nat) : Shared :=
  { trapUnreachable := trapsAt, trapDiv := trapsAt + 4, trapStack := trapsAt + 8,
    udivmod := udivAt b, limit := 0x80000000, bias := b,
    area := some
      { trapBounds := trapsAt + 12, header, pages := capPages, globals := globalTypes } }

/-- What the code of a form needs, with the bias `b`. -/
def env (b : Nat) : Env :=
  { toShared := shared b, frame, localTypes := [.i64], callee := fun _ => none }

/-- The word that a trap stub stores in both words of slot 0. -/
def marker : UInt32 := 0x7A7A7A7A

/-- The first bytes of the area's memory and the initial values of its globals, from the seed, and
the memory's pages. -/
structure AreaData where
  bytes : Array UInt8
  globals : Array UInt64
  pages : Nat := 1

/-- The bytes of the memory that the area holds at its start. -/
def dataBytes : Nat := 512

def genArea : Gen AreaData := do
  let mut bytes := #[]
  for _ in [0:dataBytes] do
    bytes := bytes.push (← word).toUInt8
  let mut globals := #[]
  for t in globalTypes do
    let w ← word64
    globals := globals.push (if t = .i32 then w &&& 0xFFFFFFFF else w)
  return { bytes, globals }

/-- The 8 bytes of the memory from `a`, the lowest first, as a `UInt64`. -/
def AreaData.load (A : AreaData) (a : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| (A.bytes.getD (a + i) 0).toUInt64 <<< (8 * i).toUInt64) 0

/-- `a` read as a two's complement number below 2^63 in magnitude, shifted arithmetically. -/
def sar (a : UInt64) (n : UInt64) : UInt64 :=
  if a < 0x8000000000000000 then a >>> n else ~~~((~~~a) >>> n)

def flag64 (b : Bool) : UInt64 := if b then 1 else 0

/-- The order of `Int64` values as the unsigned order of the values plus 2^63. -/
def slt (a b : UInt64) : Bool := (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

/-- The module of Talos's runs: a memory of 32-bit addresses. -/
def talosModule : Module := { funcs := [], memory := some { pagesMin := 1 } }

/-- The operand stack of the words `a` in slot 0 and `b` in slot 1 as values of the types `ts`,
top first. -/
def stackOf (ts : List ValueType) (a b : UInt64) : List Value :=
  let v (t : ValueType) (w : UInt64) : Value := if t = .i32 then .i32 w.toUInt32 else .i64 w
  match ts with
  | [t] => [v t a]
  | [t, u] => [v t b, v u a]
  | _ => []

/-- Talos's `execOne` of `inst` on the operand stack of `a` and `b`, of the types `ts`, with local
0, an `i64` of 0, and a memory of `pages` pages under the cap of `capPages`. -/
def talosRun (inst : Instruction) (ts : List ValueType) (pages : Nat) (a b : UInt64) :
    Continuation Unit :=
  execOne 1 talosModule
    { globals := {}, mem := Mem.empty pages, memoryCaps := [capPages], host := () }
    { params := [.i64 0], values := stackOf ts a b } inst

/-- The word of the value on top after Talos's run, or `none` for a trap. -/
def talosTop (inst : Instruction) (ts : List ValueType) (A : AreaData) (a b : UInt64) :
    Option UInt64 :=
  match talosRun inst ts A.pages a b with
  | .Fallthrough _ s => s.values.head?.map LeanExe.wordOf
  | _ => none

/-- The word of local 0 after Talos's run, or `none` for a trap. -/
def talosLocal (inst : Instruction) (ts : List ValueType) (A : AreaData) (a b : UInt64) :
    Option UInt64 :=
  match talosRun inst ts A.pages a b with
  | .Fallthrough _ s => s.params.head?.map LeanExe.wordOf
  | _ => none

/-- The memory's pages after Talos's run from `pages` pages. -/
def talosPages (inst : Instruction) (ts : List ValueType) (pages : Nat) (a b : UInt64) : Nat :=
  match talosRun inst ts pages a b with
  | .Fallthrough st _ => st.mem.pages
  | _ => pages

/-- The size word of a memory of `pages` pages. -/
def sizeWord (pages : Nat) : UInt32 := UInt32.ofNat (pages * 65536 - 8)

/-- The kinds of operands that a form's cases draw. -/
inductive Draw where
  /-- Two `i64` operands. -/
  | two
  /-- An `i64` and a shift amount. -/
  | shift
  /-- A dividend and a nonzero divisor, or 0 one time in eight. -/
  | div
  /-- One `i64` operand. -/
  | one
  /-- Two `i32` operands, each with a high word of 0. -/
  | two32
  /-- One `i32` operand. -/
  | one32
  /-- No operand: a constant or a global's value. -/
  | noArgs
  /-- An address in slot 0, below the area's data one time in two. -/
  | addr
  /-- An address in slot 0 and a value in slot 1, for a store. -/
  | store
  /-- A value in slot 0, for a global's store. -/
  | gset
  /-- The fixed sequence of `memSteps`, after every other case. -/
  | mem

/-- A form of the test: its name, its instruction, the types of the operand stack before it, top
first, the operands that its cases draw, its result from the operands in slots 0 and 1 and the
area's data and the memory's pages, `none` for a trap, and the offset from the frame of the slot
that holds the result when it does not trap. -/
structure Form where
  name : String
  inst : Instruction
  types : List ValueType
  draw : Draw
  eval : AreaData → UInt64 → UInt64 → Option UInt64
  slot : Nat := 0

instance : Inhabited Form :=
  ⟨{ name := "", inst := .unreachable, types := [], draw := .noArgs, eval := fun _ _ _ => none }⟩

def bin (name : String) (inst : Instruction) (f : UInt64 → UInt64 → UInt64) : Form :=
  { name, inst, types := [.i64, .i64], draw := .two, eval := fun _ a b => some (f a b) }

def cmp (name : String) (inst : Instruction) (f : UInt64 → UInt64 → Bool) : Form :=
  { name, inst, types := [.i64, .i64], draw := .two, eval := fun _ a b => some (flag64 (f a b)) }

/-- The address `a` plus the offset `off` of an access of 8 bytes inside one page, or `none`. -/
def inPage (a off : UInt64) : Option Nat :=
  if a.toNat + off.toNat + 8 ≤ 65536 then some (a.toNat + off.toNat) else none

/-- The forms of the test.  `extendUI32` emits no code. -/
def forms : List Form :=
  [bin "add" .addI64 (· + ·), bin "sub" .subI64 (· - ·), bin "mul" .mulI64 (· * ·),
    bin "and" .andI64 (· &&& ·), bin "or" .orI64 (· ||| ·), bin "xor" .xorI64 (· ^^^ ·),
    { name := "shl", inst := .shlI64, types := [.i64, .i64], draw := .shift,
      eval := fun _ a b => some (a <<< b) },
    { name := "shr_u", inst := .shrUI64, types := [.i64, .i64], draw := .shift,
      eval := fun _ a b => some (a >>> b) },
    { name := "shr_s", inst := .shrSI64, types := [.i64, .i64], draw := .shift,
      eval := fun _ a b => some (sar a (b % 64)) },
    cmp "eq" .eqI64 (· == ·), cmp "ne" .neI64 (· != ·), cmp "lt_u" .ltUI64 (· < ·),
    cmp "le_u" .leUI64 (· ≤ ·), cmp "ge_u" .geUI64 (· ≥ ·), cmp "lt_s" .ltSI64 slt,
    cmp "le_s" .leSI64 fun a b => !slt b a,
    { name := "div_u", inst := .divUI64, types := [.i64, .i64], draw := .div,
      eval := fun _ a b => if b = 0 then none else some (a / b) },
    { name := "rem_u", inst := .remUI64, types := [.i64, .i64], draw := .div,
      eval := fun _ a b => if b = 0 then none else some (a % b) },
    { name := "eqz", inst := .eqzI64, types := [.i64], draw := .one,
      eval := fun _ a _ => some (flag64 (a == 0)) },
    { name := "wrap", inst := .wrapI64, types := [.i64], draw := .one,
      eval := fun _ a _ => some (a &&& 0xFFFFFFFF) },
    { name := "i32.eq", inst := .eq, types := [.i32, .i32], draw := .two32,
      eval := talosTop .eq [.i32, .i32] },
    { name := "i32.and", inst := .and, types := [.i32, .i32], draw := .two32,
      eval := fun _ a b => some (a &&& b) },
    { name := "i32.eqz", inst := .eqz, types := [.i32], draw := .one32,
      eval := fun _ a _ => some (flag64 (a == 0)) },
    { name := "load", inst := .load64 0, types := [.i32], draw := .addr,
      eval := fun A a _ => (inPage a 0).map A.load },
    { name := "load+8", inst := .load64 8, types := [.i32], draw := .addr,
      eval := fun A a _ => (inPage a 8).map A.load },
    { name := "load+2040", inst := .load64 2040, types := [.i64], draw := .addr,
      eval := fun A a _ => (inPage a 2040).map A.load },
    { name := "global.get 0", inst := .globalGet 0, types := [], draw := .noArgs,
      eval := fun A _ _ => some (A.globals.getD 0 0) },
    { name := "global.get 1", inst := .globalGet 1, types := [], draw := .noArgs,
      eval := fun A _ _ => some (A.globals.getD 1 0) },
    { name := "global.get 3", inst := .globalGet 3, types := [], draw := .noArgs,
      eval := fun A _ _ => some (A.globals.getD 3 0) },
    { name := "store", inst := .store64 0, types := [.i64, .i32], draw := .store,
      eval := fun _ a b => (inPage a 0).map fun _ => b },
    { name := "store+2040", inst := .store64 2040, types := [.i64, .i64], draw := .store,
      eval := fun _ a b => (inPage a 2040).map fun _ => b },
    { name := "global.set 2", inst := .globalSet 2, types := [.i64], draw := .gset,
      eval := fun _ a _ => some a },
    { name := "local.tee 0", inst := .localTee 0, types := [.i64], draw := .one,
      eval := talosLocal (.localTee 0) [.i64], slot := 24 },
    { name := "unreachable", inst := .unreachable, types := [], draw := .noArgs,
      eval := talosTop .unreachable [] },
    { name := "memory.size", inst := .memorySize, types := [], draw := .mem,
      eval := talosTop .memorySize [] },
    { name := "memory.grow", inst := .memoryGrow, types := [.i32], draw := .mem,
      eval := talosTop .memoryGrow [.i32] }]

/-- The constants of `i64.const` and `i32.const` whose code the test checks: words that `ADDI`
alone, `LUI` alone, and both give, with the sign of the lower 12 bits either way. -/
def constants : List UInt64 :=
  [0, 1, 2047, 2048, 4095, 0xFFFFF800, 0xFFFFFFFF, 0x1000, 0x12345000, 0x12345678,
    0x12345FFF, 0x80000000, 0x7FFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x100000000, 0xFFFFF80000000000,
    0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x00000800FFFFF7FF]

/-- The constant forms: `i64.const` of each constant, and `i32.const` of the low words. -/
def constForms : List Form :=
  constants.map (fun v =>
    { name := s!"const {v}", inst := .constI64 v, types := [], draw := .noArgs,
      eval := fun _ _ _ => some v }) ++
  (constants.filter (· < 0x100000000)).map fun v =>
    { name := s!"i32.const {v}", inst := .const v.toUInt32, types := [], draw := .noArgs,
      eval := talosTop (.const v.toUInt32) [] }

def allForms : List Form := forms ++ constForms

/-- The pieces of the test: each form with the bias 0 and with the bias 2,048. -/
def pieces : List (Form × Nat) := allForms.flatMap fun f => [(f, 0), (f, 2048)]

/-- The name of a piece: its form's name, and the bias when it is not 0. -/
def pieceName (p : Form × Nat) : String :=
  if p.2 = 0 then p.1.name else s!"{p.1.name} bias {p.2}"

/-- The code of the piece `p` at slot `j`, or the generator's message. -/
def formCode (j : Nat) (p : Form × Nat) : Except String (List Instr) := do
  let (is, _) ← genInstr (env p.2) [] p.1.types (slotAt j) p.1.inst
  return is

/-- A `UInt64` with the boundaries of signed and unsigned arithmetic of both words weighted. -/
def value64 : Gen UInt64 := do
  match ← below 12 with
  | 0 => return 0
  | 1 => return 1
  | 2 => return 0xFFFFFFFFFFFFFFFF
  | 3 => return 0x8000000000000000
  | 4 => return 0x7FFFFFFFFFFFFFFF
  | 5 => return 0xFFFFFFFF
  | 6 => return 0x100000000
  | 7 => return (← word64) &&& 0xFFFFFFFF
  | 8 => return (← word64) &&& 0xFFFFFFFF00000000
  | _ => word64

/-- The boundary values whose pairs every binary form takes. -/
def boundaries : List UInt64 :=
  [0, 1, 0xFFFFFFFF, 0x100000000, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF,
    0x80000000]

/-- A divisor that reaches the paths of `udivmod64`: high word 0, low word 0, or both nonzero. -/
def divisor : Gen UInt64 := do
  match ← below 8 with
  | 0 => return 0
  | 1 => return (← word64) &&& 0xFFFFFFFF
  | 2 => return (← word64) &&& 0xFFFF
  | 3 => return (← word64) &&& 0xFFFFFFFF00000000
  | 4 => return 0x100000000
  | 5 => return (← word64) >>> (← below 64).toUInt64
  | _ => word64

/-- Where a case's result lies: at an offset from the frame or from the area. -/
inductive Res where
  | frame (o : Nat)
  | area (o : Nat)

/-- A case: the form's index, the four operand words, where its result lies, and the pages of the
memory when it runs. -/
structure Case where
  form : Nat
  a : UInt64
  b : UInt64
  res : Res
  pages : Nat := 1

/-- The cases of form `j` from its kind of operands: the pairs of boundaries and `n` drawn pairs
for two operands, and fewer for the others.  The stores go to 24 addresses 2 KiB apart in the
memory past its data, and two stores pass the memory's end. -/
def drawCases (j : Nat) (f : Form) (n : Nat) : Gen (List Case) := do
  let mut out := []
  match f.draw with
  | .two | .div =>
      for a in boundaries do
        for b in boundaries do
          out := out ++ [{ form := j, a, b, res := .frame f.slot }]
      for _ in [0:n] do
        let a ← value64
        let b ← if f.draw matches .div then divisor else value64
        out := out ++ [{ form := j, a, b, res := .frame f.slot }]
  | .shift =>
      for a in boundaries do
        for b in [0, 1, 31, 32, 33, 63, 64, 65, 127, 0xFFFFFFFF] do
          out := out ++ [{ form := j, a, b, res := .frame f.slot }]
      for _ in [0:n] do
        out := out ++
          [{ form := j, a := ← value64, b := (← word64) &&& 0xFF, res := .frame f.slot }]
  | .one =>
      for a in boundaries do
        out := out ++ [{ form := j, a, b := 0, res := .frame f.slot }]
      for _ in [0:n] do
        out := out ++ [{ form := j, a := ← value64, b := 0, res := .frame f.slot }]
  | .two32 =>
      for _ in [0:n] do
        let a := (← value64) &&& 0xFFFFFFFF
        let b ← if (← below 4) = 0 then pure a else pure ((← value64) &&& 0xFFFFFFFF)
        out := out ++ [{ form := j, a, b, res := .frame f.slot }]
  | .one32 =>
      for a in [0, 1, 0xFFFFFFFF] do
        out := out ++ [{ form := j, a, b := 0, res := .frame f.slot }]
      for _ in [0:n / 4] do
        out := out ++ [{ form := j, a := (← value64) &&& 0xFFFFFFFF, b := 0, res := .frame f.slot }]
  | .noArgs => out := [{ form := j, a := 0, b := 0, res := .frame f.slot }]
  | .addr =>
      let off := match f.inst with
        | .load64 o => o.toNat
        | _ => 0
      let edges : List UInt64 :=
        [0, 8, UInt64.ofNat (65528 - off), UInt64.ofNat (65536 - off), 0x100000000, 0x10000,
          0xFFFFFFF8]
      for a in edges do
        let a := if f.types = [.i32] then a &&& 0xFFFFFFFF else a
        out := out ++ [{ form := j, a, b := 0, res := .frame f.slot }]
      for _ in [0:n / 4] do
        let a := 8 * (← below ((dataBytes - 8) / 8 + 1)).toUInt64
        let a := if a.toNat ≥ off then a - off.toUInt64 else a
        out := out ++ [{ form := j, a, b := 0, res := .frame f.slot }]
  | .store =>
      let off := match f.inst with
        | .store64 o => o.toNat
        | _ => 0
      let mut k := 0
      for _ in [0:n / 4] do
        let a := 0x4000 + 2048 * (k % 24)
        k := k + 1
        out := out ++
          [{ form := j, a := a.toUInt64, b := ← word64, res := .area (4096 + a + off) }]
      for a in [UInt64.ofNat (65536 - off), 0x100000000] do
        out := out ++ [{ form := j, a, b := ← word64, res := .frame f.slot }]
  | .gset =>
      for _ in [0:n / 4] do
        out := out ++ [{ form := j, a := ← word64, b := 0, res := .area 24 }]
  | .mem => pure ()
  return out

/-- The steps of `memory.size` and `memory.grow`, each the form's name, the bias, and the operand,
from a memory of one page under the cap of 4: for each bias, growths by 0, by a delta that fits
the cap, to the cap, by one that does not fit, and by `0xFFFFFFFF`, with the size between them. -/
def memSteps : List (String × Nat × UInt64) :=
  [("memory.size", 0, 0), ("memory.grow", 0, 0), ("memory.grow", 0, 1), ("memory.size", 0, 0),
    ("memory.grow", 0, 3), ("memory.grow", 0, 0xFFFFFFFF), ("memory.size", 2048, 0),
    ("memory.grow", 2048, 0), ("memory.grow", 2048, 2), ("memory.size", 2048, 0),
    ("memory.grow", 2048, 1), ("memory.grow", 2048, 0xFFFFFFFF), ("memory.size", 2048, 0)]

/-- The cases of `memSteps`, each with the pages that Talos's runs of the steps before it leave. -/
def memCases : List Case := Id.run do
  let mut pages := 1
  let mut out := []
  for (name, bias, a) in memSteps do
    match pieces.zipIdx.find? fun (p, _) => p.1.name = name ∧ p.2 = bias with
    | some (p, j) =>
        out := out ++ [{ form := j, a, b := 0, res := .frame 0, pages }]
        pages := talosPages p.1.inst p.1.types pages a 0
    | none => pure ()
  return out

/-- The area's data and the cases of every form, `n` drawn pairs for each binary form, from the
seed. -/
def casesOf (seed : UInt64) (n : Nat) : AreaData × List Case := Id.run do
  let (A, rng) := genArea.run ⟨seed⟩
  let mut rng := rng
  let mut out := []
  for (p, j) in pieces.zipIdx do
    let (cs, r) := (drawCases j p.1 n).run rng
    rng := r
    out := out ++ cs
  -- loads and global reads before stores and global writes, which change the area
  let early := out.filter fun c => !(pieces[c.form]?.any fun p =>
    p.1.draw matches .store || p.1.draw matches .gset)
  let late := out.filter fun c => pieces[c.form]?.any fun p =>
    p.1.draw matches .store || p.1.draw matches .gset
  return (A, early ++ late ++ memCases)

/-- The operand words of a case as the frame's two slots: slot 0 holds `a` and slot 1 holds `b`,
except that a form with one operand and a constant or a global's read leave slot 1 at 0. -/
def Case.words (c : Case) : List UInt32 :=
  [c.a.toUInt32, (c.a >>> 32).toUInt32, c.b.toUInt32, (c.b >>> 32).toUInt32]

/-- The assembly of the test: the harness, the generated pieces, and the area. -/
def harness (seed : UInt64) (n : Nat) : Except String String := do
  let (A, cases) := casesOf seed n
  let codes ← pieces.zipIdx.mapM fun (p, j) => formCode j p
  if codes.any (·.length > 60) then throw "a form's code beyond its slot"
  let words (is : List Instr) := is.map fun i => s!"  .word {hex (encode i).toNat}"
  let ops :=
    ["  .section .genops, \"ax\"", "  .org 0"] ++ words (udivmod64 0) ++ ["  .org 0x100"] ++
    words (udivmod64 2048) ++
    ["  .org 0x200", "  j 1f", "  j 1f", "  j 1f", "  j 1f", "1:", "  la t0, gen_trap",
      "  jr t0"] ++
    (codes.zipIdx.flatMap fun (is, j) =>
      [s!"  .org {hex (0x300 + 0x100 * j)}"] ++ words is ++ ["  jr s1"])
  let area :=
    ["  .section .genarea, \"aw\"", s!"  .word {(sizeWord 1).toNat}", "  .word 0"] ++
    (A.globals.toList.flatMap fun (g : UInt64) =>
      [s!"  .word {hex (g &&& 0xFFFFFFFF).toNat}", s!"  .word {hex (g >>> 32).toNat}"]) ++
    ["  .org 4096", "  .byte " ++ ", ".intercalate (A.bytes.toList.map fun b => hex b.toNat),
      s!"  .org {4096 + 65536 * capPages}"]
  let table := cases.flatMap fun c =>
    [s!"  .word {hex (slotAt c.form).toNat}"] ++
    (c.words.map fun w => s!"  .word {hex w.toNat}") ++
    [match c.res with
      | .area r => s!"  .word {hex (header.toNat + r)}"
      | .frame o => s!"  .word gen_frame + {o}",
    s!"  .word {(pieces[c.form]?.map (·.2)).getD 0}"]
  let run :=
    ["  .text", "  .global _start", "_start:", "  la s2, gen_cases", "  la s3, gen_count",
      "  lw s3, 0(s3)", "  la s4, cosim_out_area", "  li s5, 0",
      "1:", "  bgeu s5, s3, gen_print", "  la x2, gen_frame",
      "  lw t0, 4(s2)", "  sw t0, 0(x2)", "  lw t0, 8(s2)", "  sw t0, 4(x2)",
      "  lw t0, 12(s2)", "  sw t0, 8(x2)", "  lw t0, 16(s2)", "  sw t0, 12(x2)",
      "  lw t0, 24(s2)", "  add x2, x2, t0",
      "  li x1, 0", "  li x3, 0x33333333", "  li x4, 0x44444444", "  li x7, 0x77777777",
      "  lw t0, 0(s2)", "  jalr s1, 0(t0)",
      "  lw s6, 20(s2)", "  lw t0, 0(s6)", "  sw t0, 0(s4)", "  lw t0, 4(s6)", "  sw t0, 4(s4)",
      "  la t1, gen_frame", "  lw t2, 24(s2)", "  add t1, t1, t2", "  sub t0, x2, t1",
      "  sw t0, 8(s4)", s!"  li t1, {hex header.toNat}", "  lw t0, 0(t1)", "  sw t0, 12(s4)",
      "  addi s2, s2, 28", "  addi s4, s4, 16", "  addi s5, s5, 1", "  j 1b",
      "gen_trap:", "  la t1, gen_frame", s!"  li t0, {hex marker.toNat}", "  sw t0, 0(t1)",
      "  sw t0, 4(t1)", "  jr s1"]
  let space := ["  li a0, 32", "  jal x31, putc"]
  let print :=
    ["gen_print:", "  li s0, 0", "  la s4, cosim_out_area", "2:", "  bgeu s0, s3, 9f",
      "  li a0, 71", "  jal x31, putc"] ++ space ++
    ["  mv a1, s0", "  li a2, 8", "  jal x28, puthex"] ++
    ((List.range 4).flatMap fun i =>
      space ++ [s!"  lw a1, {4 * i}(s4)", "  li a2, 8", "  jal x28, puthex"]) ++
    ["  li a0, 10", "  jal x31, putc", "  addi s4, s4, 16", "  addi s0, s0, 1", "  j 2b",
      "9:", "  li t0, 0x100000", "  li t1, 0x5555", "  sw t1, 0(t0)", "3:", "  j 3b"] ++
    (printAsm.dropWhile (· ≠ "putc:"))
  let lines :=
    ["  .option norvc", "  .option norelax"] ++ run ++ print ++ ops ++ area ++
    ["  .data", "  .balign 4", "gen_count:", s!"  .word {cases.length}", "gen_cases:"] ++ table ++
    ["  .bss", "  .balign 8", "  .skip 64", "gen_frame:", "  .skip 64", "cosim_out_area:",
      s!"  .skip {16 * cases.length}"]
  return "\n".intercalate lines ++ "\n"

/-- The frame's address in the model's runs. -/
def modelFrame : UInt32 := 0x80A00000

/-- The result of running the code of `form j` in the model from the case's state, with the size
word of `A.pages` pages: the two words at the result's address, SP, and the size word when the code
reaches its end, the marker in place of the two words when it reaches a trap stub, or `none` when
the model stops or runs 2,000 steps. -/
def modelRun (A : AreaData) (code : UInt32 → Option UInt32) (endA : UInt32) (bias : Nat)
    (c : Case) :
    Option (UInt32 × UInt32 × UInt32 × UInt32) := Id.run do
  let ws := c.words
  let areaByte (off : Nat) : UInt8 :=
    if off < 4 then ((sizeWord A.pages) >>> (8 * off).toUInt32).toUInt8
    else if 8 ≤ off ∧ off < 8 + 8 * A.globals.size then
      (A.globals.getD ((off - 8) / 8) 0 >>> (8 * ((off - 8) % 8)).toUInt64).toUInt8
    else if 4096 ≤ off ∧ off < 4096 + dataBytes then A.bytes.getD (off - 4096) 0
    else 0
  let mem (a : UInt32) : UInt8 :=
    if a - modelFrame < 16 then
      let o := (a - modelFrame).toNat
      (ws.getD (o / 4) 0 >>> (8 * (o % 4)).toUInt32).toUInt8
    else if (a - header).toNat < 4096 + 65536 * capPages then areaByte (a - header).toNat
    else 0
  let plat : Platform :=
    { normal := fun a => a - (modelFrame - 64) < 128 ∨ (a - header).toNat < 4096 + 65536 * capPages,
      device := fun _ => false }
  let mut s : State :=
    { regs := fun i => if i.val = 1 then modelFrame + UInt32.ofNat bias else 0,
      pc := slotAt c.form, mem,
      trace := [], reads := 0 }
  for _ in [0:2000] do
    if s.pc = endA then
      let r := match c.res with
        | .area o => header + UInt32.ofNat o
        | .frame o => modelFrame + UInt32.ofNat o
      return some (load32 s.mem r, load32 s.mem (r + 4), s.regs 1, load32 s.mem header)
    if trapsAt ≤ s.pc ∧ s.pc < trapsAt + 16 then
      return some (marker, marker, s.regs 1, load32 s.mem header)
    match step plat (fun _ => 0) code s with
    | some t => s := t
    | none => return none
  return none

/-- The code map of `udivmod64` and the pieces of the forms. -/
def codeMap (codes : List (List Instr)) : Std.HashMap UInt32 UInt32 := Id.run do
  let mut m : Std.HashMap UInt32 UInt32 := {}
  for b in [0, 2048] do
    for (i, k) in (udivmod64 b).zipIdx do
      m := m.insert (udivAt b + 4 * UInt32.ofNat k) (encode i)
  for k in [0:4] do
    m := m.insert (trapsAt + 4 * UInt32.ofNat k) (encode (Instr.jalTo 0 0))
  for (is, j) in codes.zipIdx do
    for (i, k) in is.zipIdx do
      m := m.insert (slotAt j + 4 * UInt32.ofNat k) (encode i)
  return m

/-- The differences between each printed line and the expected result, and the number of cases
of each form that agree. -/
def check (seed : UInt64) (n : Nat) (lines : List String) :
    Except String (List String × Std.HashMap String Nat) := do
  let (A, cases) := casesOf seed n
  let codes ← pieces.zipIdx.mapM fun (p, j) => formCode j p
  let cm := codeMap codes
  let code := fun a => cm.get? a
  if lines.length ≠ cases.length then
    throw s!"{lines.length} result lines for {cases.length} cases"
  let mut diffs := []
  let mut agree : Std.HashMap String Nat := {}
  for (line, c, k) in (lines.zip cases).zipIdx.map (fun ((l, c), k) => (l, c, k)) do
    let (f, bias) := pieces[c.form]!
    let toks := (line.splitOn " ").filter (· ≠ "")
    let nums := toks.drop 1 |>.map fun t => if t.length = 8 then parseHex t else none
    match nums with
    | [some idx, some lo, some hi, some spv, some size] =>
        let Ac := { A with pages := c.pages }
        let want : UInt32 × UInt32 := match f.eval Ac c.a c.b with
          | some v => (v.toUInt32, (v >>> 32).toUInt32)
          | none => (marker, marker)
        let wantSize := sizeWord (talosPages f.inst f.types c.pages c.a c.b)
        let got := (UInt32.ofNat lo, UInt32.ofNat hi)
        let endA := slotAt c.form + 4 * UInt32.ofNat (codes[c.form]!.length)
        let model := modelRun Ac code endA bias c
        let mut bad := []
        if idx ≠ k then bad := bad ++ [s!"line {idx} for case {k}"]
        if got ≠ want then
          bad := bad ++ [s!"QEMU {hex lo}:{hex hi}, Lean {hex want.1.toNat}:{hex want.2.toNat}"]
        if spv ≠ 0 then bad := bad ++ [s!"QEMU SP changed by {hex spv}"]
        if UInt32.ofNat size ≠ wantSize then
          bad := bad ++ [s!"QEMU size word {hex size}, Talos {hex wantSize.toNat}"]
        match model with
        | some (mlo, mhi, msp, msize) =>
            if (mlo, mhi) ≠ want then
              bad := bad ++ [s!"model {hex mlo.toNat}:{hex mhi.toNat}"]
            if msp ≠ modelFrame + UInt32.ofNat bias then
              bad := bad ++ [s!"model SP {hex msp.toNat}"]
            if msize ≠ wantSize then bad := bad ++ [s!"model size word {hex msize.toNat}"]
        | none => bad := bad ++ ["the model stops"]
        let name := pieceName (f, bias)
        if bad.isEmpty then agree := agree.insert name (agree.getD name 0 + 1)
        else diffs := diffs ++ [s!"case {k}, {name} of {hex c.a.toNat} and {hex c.b.toNat}: " ++
          "; ".intercalate bad]
    | _ => diffs := diffs ++ [s!"case {k}: the line cannot be read: {line}"]
  return (diffs, agree)

/-- The path of `udivmod64` that a division of `a` by `b` takes, or the trap of a zero divisor:
`low` with both high words 0, `high` with the divisor's low word 0, `mid` with the divisor's high
word 0 and the dividend's not, and `wide` with both of the divisor's words nonzero. -/
def divPath (a b : UInt64) : String :=
  if b = 0 then "trap"
  else if b >>> 32 = 0 then (if a >>> 32 = 0 then "low" else "mid")
  else if b &&& 0xFFFFFFFF = 0 then "high" else "wide"

/-- The number of division cases on each path of `udivmod64`, with the quotients below 2^32 on
the path `wide` that are 0 counted apart. -/
def divPaths (seed : UInt64) (n : Nat) : List (String × Nat) :=
  let cases := (casesOf seed n).2.filter fun c =>
    pieces[c.form]?.any fun p => p.1.draw matches .div
  let key (c : Case) :=
    if divPath c.a c.b = "wide" ∧ c.a < c.b then "wide, quotient 0" else divPath c.a c.b
  ["low", "high", "mid", "wide", "wide, quotient 0", "trap"].map fun p =>
    (p, (cases.filter fun c => key c = p).length)

end TestSupport.RV32.GenCheck
