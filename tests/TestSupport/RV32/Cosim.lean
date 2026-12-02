module

public import TestSupport.RV32.Asm

@[expose] public section

/-!
The co-simulation of the RV32IM model of `LeanExe/RV32/Machine.lean` against QEMU's `virt`
machine for 32-bit RISC-V.  `harness` writes an assembly file of cases, each an instruction of one
of the model's forms with a state drawn from SplitMix64: x1 to x7 and a window of 64 bytes of
memory.  The program runs every case from QEMU's reset in Machine mode, without startup code, and
then prints each case's state before and after its instruction on the UART, an NS16550A at
`0x10000000`, and ends QEMU through the SiFive test device at `0x100000`.

A case copies its window into `cosim_win`, adds the window's address to the input words of the
registers that address memory and a landing word's address to the input word of the register of
`JALR`, loads x1 to x7, and jumps to its instruction, the word that `encode` gives.  The 16 words
on each side of the instruction hold `JAL x30` to the case's landing code, so after any
instruction x30 holds the address after the word that execution reached.  The landing code saves
x1 to x7, x30, and the window in the case's output and goes on to the next case, whose start
address the case keeps in x27.  The harness keeps its own state in x25 to x31, which no form of
the model names.  `check` reads the printed lines, runs `exec` on each printed state before the
instruction, with the instruction's address as the program counter and the window as the only
Normal memory, and compares the result with the printed state after it.

The seeded cases draw their fields at random, with register values weighted toward the boundaries
of signed and unsigned arithmetic.  The fixed cases of `fixedCases` follow them, with the values
that the specification singles out: division by 0, shifts by 0, 31, and register amounts from 32
up, the immediates' extremes, x0 as destination and as source, and each branch taken and not
taken in both directions.
-/

namespace TestSupport.RV32

open LeanExe.RV32

/-- The state of SplitMix64. -/
structure Rng where
  s : UInt64

/-- The next output of SplitMix64 and the next state. -/
def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

abbrev Gen := StateM Rng

def word64 : Gen UInt64 := modifyGet fun r => r.next

def word : Gen UInt32 := do return (← word64).toUInt32

def below (n : Nat) : Gen Nat := do
  return (← word64).toNat % n

def fin (n : Nat) (h : 0 < n := by decide) : Gen (Fin n) := do
  return ⟨(← below n) % n, Nat.mod_lt _ h⟩

/-- A register value, with the boundary values of signed and unsigned arithmetic weighted. -/
def value : Gen UInt32 := do
  match ← below 10 with
  | 0 => return 0
  | 1 => return 1
  | 2 => return 0xFFFFFFFF
  | 3 => return 0x80000000
  | 4 => return 0x7FFFFFFF
  | 5 => return 0xFFFF
  | 6 => return (← word) &&& 0xFF
  | _ => word

/-- A register of x1 to x7. -/
def nonzero : Gen (Fin 8) := do return ⟨(← below 7) % 7 + 1, by omega⟩

/-- The words on each side of a case's instruction that hold `JAL x30`. -/
def padRange : Nat := 16

/-- A branch's word offset, from -16 to 16 without 0. -/
def offset : Gen Int := do
  let k ← below (2 * padRange)
  return if k < padRange then Int.ofNat k - padRange else Int.ofNat k - padRange + 1

/-- The bytes of the memory window. -/
def windowSize : Nat := 64

/-- A case: the instruction, x1 to x7 and the window's bytes before the harness's changes, the
registers, 1 to 7, to whose input words the harness adds the window's address, and the register
to whose input word it adds the address of the landing word that `relPad` names, 0 to 32. -/
structure Case where
  instr : Instr
  regs : Array UInt32
  win : Array UInt8
  relWin : List Nat := []
  relPad : Option (Nat × Nat) := none

/-- The forms of `Instr`, all of which the co-simulation covers, in the order of `Instr`. -/
def formCount : Nat := 35

/-- The value that puts an access of the window at `o` at `delta` from the base: `o - delta`. -/
def rel (o : Nat) (delta : UInt32) : UInt32 := UInt32.ofNat o - delta

/-- The case with register `r` of x1 to x7 set to `v`, and unchanged for x0. -/
def Case.set (c : Case) (r : Fin 8) (v : UInt32) : Case :=
  if r.val = 0 then c else { c with regs := c.regs.set! (r.val - 1) v }

/-- The case's value of register `r` of x0 to x7. -/
def Case.get (c : Case) (r : Fin 8) : UInt32 := if r.val = 0 then 0 else c.regs[r.val - 1]!

/-- The R-type forms, in the order of `Instr`. -/
def rForms : Array (Fin 8 → Fin 8 → Fin 8 → Instr) :=
  #[.add, .sub, .and, .or, .xor, .sll, .srl, .sra, .slt, .sltu, .mul, .mulhu, .divu, .remu]

/-- The I-type arithmetic forms, in the order of `Instr`. -/
def iForms : Array (Fin 8 → Fin 8 → Fin 4096 → Instr) := #[.addi, .andi, .ori, .xori, .slti, .sltiu]

/-- The shifts by an immediate, in the order of `Instr`. -/
def shiftForms : Array (Fin 8 → Fin 8 → Fin 32 → Instr) := #[.slli, .srli, .srai]

/-- A case of form `form`, whose state makes the instruction run without stopping the model.  The
second source of an R-type form or a branch takes the first's value one time in four, so that
comparisons see equal operands. -/
def genCase (form : Nat) : Gen Case := do
  let mut regs := #[]
  for _ in [0:7] do
    regs := regs.push (← value)
  let mut win := #[]
  for _ in [0:windowSize] do
    win := win.push (← word).toUInt8
  let c : Case := { instr := .lui 0 0, regs, win }
  if form < 14 then
    let rs1 ← fin 8
    let rs2 ← fin 8
    let c := if (← below 4) = 0 then c.set rs2 (c.get rs1) else c
    return { c with instr := rForms.getD form .add (← fin 8) rs1 rs2 }
  else if form < 20 then
    return { c with instr := iForms.getD (form - 14) .addi (← fin 8) (← fin 8) (← fin 4096) }
  else if form < 23 then
    return { c with instr := shiftForms.getD (form - 20) .slli (← fin 8) (← fin 8) (← fin 32) }
  else if form = 23 then
    return { c with instr := .lui (← fin 8) (← fin 1048576) }
  else if form = 24 ∨ form = 25 then
    let rs1 ← nonzero
    let imm ← fin 4096
    let o := 4 * (← below (windowSize / 4))
    let c := c.set rs1 (rel o (sext 12 imm.val))
    if form = 24 then return { c with instr := .lw (← fin 8) rs1 imm, relWin := [rs1.val] }
    else
      let rs2 ← fin 8
      return { c with
        instr := .sw rs2 rs1 (field 128 (imm.val / 32)) (field 32 imm.val), relWin := [rs1.val] }
  else if form < 32 then
    let rs1 ← fin 8
    let rs2 ← fin 8
    let c := if (← below 4) = 0 then c.set rs2 (c.get rs1) else c
    return { c with instr := Instr.bTo (bForms.getD (form - 26) .beq rs1 rs2) (4 * (← offset)) }
  else if form = 32 then
    return { c with instr := Instr.jalTo (← fin 8) (4 * (← offset)) }
  else if form = 34 then
    return { c with instr := .fencei }
  else
    let rs1 ← nonzero
    let imm ← fin 4096
    let p := Int.toNat ((← offset) + padRange)
    let c := c.set rs1 (UInt32.ofNat (← below 2) - sext 12 imm.val)
    return { c with instr := .jalr (← fin 8) rs1 imm, relPad := some (rs1.val, p) }

def hex (v : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 v)

/-- The assembly of case `k`, whose successor starts at `next`: its code, its initialized data,
and its output area. -/
def caseAsm (k : Nat) (next : String) (c : Case) : List String × List String × List String :=
  let l (s : String) := s!"rvc{k}_{s}"
  let pad (p : Nat) := l s!"p{p}"
  let patch (r : Nat) (base : String) :=
    [s!"  lw x28, {4 * (r - 1)}(x30)", s!"  la x29, {base}", "  add x28, x28, x29",
      s!"  sw x28, {4 * (r - 1)}(x30)"]
  let patches := c.relWin.flatMap fun r => patch r "cosim_win"
  let padPatch := match c.relPad with
    | some (r, p) => patch r (pad p)
    | none => []
  let code :=
    [s!"{l "start"}:", s!"  la x30, {l "in"}"] ++ patches ++ padPatch ++
    ["  addi x29, x30, 28", "  la x28, cosim_win", s!"  li x26, {windowSize}", "1:",
      "  lbu x25, 0(x29)", "  sb x25, 0(x28)", "  addi x29, x29, 1", "  addi x28, x28, 1",
      "  addi x26, x26, -1", "  bnez x26, 1b", s!"  la x31, {l "out"}", s!"  la x27, {next}"] ++
    ((List.range 7).map fun r => s!"  lw x{r + 1}, {4 * r}(x30)") ++
    [s!"  j {l "test"}"] ++
    ((List.range padRange).map fun p => s!"{pad p}: jal x30, {l "land"}") ++
    [s!"{l "test"}: .word {hex (encode c.instr).toNat}"] ++
    ((List.range padRange).map fun i =>
      let p := padRange + 1 + i
      s!"{pad p}: jal x30, {l "land"}") ++
    [s!"{l "land"}:", "  la x29, cosim_save", "  jr x29"]
  let data :=
    ["  .balign 4", s!"{l "in"}:"] ++ (c.regs.toList.map fun v => s!"  .word {hex v.toNat}") ++
    ["  .byte " ++ ", ".intercalate (c.win.toList.map fun b => hex b.toNat)]
  let bss := ["  .balign 4", s!"{l "out"}:", s!"  .skip {32 + windowSize}"]
  (code, data, bss)

/-- The code that saves a case's state and resumes at the address in x27. -/
def saveAsm : List String :=
  ["cosim_save:"] ++ ((List.range 7).map fun r => s!"  sw x{r + 1}, {4 * r}(x31)") ++
  ["  sw x30, 28(x31)", "  la x29, cosim_win", "  addi x28, x31, 32", s!"  li x26, {windowSize}",
    "1:", "  lbu x25, 0(x29)", "  sb x25, 0(x28)", "  addi x29, x29, 1", "  addi x28, x28, 1",
    "  addi x26, x26, -1", "  bnez x26, 1b", "  jr x27"]

/-- The printer: for each case a line "C", the case's number, the instruction's word, its
address, the window's address, x1 to x7 before, the window's bytes before, x1 to x7 and x30 after,
and the window's bytes after, in hexadecimal; then a write of `0x5555` to the SiFive test device,
which ends QEMU with status 0.  `putc` waits for the UART's transmitter holding register to empty
(bit 5 of LSR) and returns through x31, and `puthex` prints the low `a2` digits of `a1` and
returns through x28. -/
def printAsm : List String :=
  let space := ["  li a0, 32", "  jal x31, putc"]
  let words (base : String) (off n : Nat) := (List.range n).flatMap fun i =>
    [s!"  lw a1, {off + 4 * i}({base})", "  li a2, 8", "  jal x28, puthex"] ++ space
  let bytes (base : String) (off : Nat) :=
    [s!"  addi s5, {base}, {off}", s!"  li s6, {windowSize}", "2:", "  lbu a1, 0(s5)", "  li a2, 2",
      "  jal x28, puthex", "  addi s5, s5, 1", "  addi s6, s6, -1", "  bnez s6, 2b"]
  ["cosim_print:", "  li s0, 0", "  la s1, cosim_count", "  lw s1, 0(s1)", "1:",
    "  bgeu s0, s1, 9f", "  slli t0, s0, 2", "  la t1, cosim_test", "  add t1, t1, t0",
    "  lw s2, 0(t1)", "  la t1, cosim_in", "  add t1, t1, t0", "  lw s3, 0(t1)",
    "  la t1, cosim_out", "  add t1, t1, t0", "  lw s4, 0(t1)", "  li a0, 67", "  jal x31, putc"] ++
  space ++ ["  mv a1, s0", "  li a2, 8", "  jal x28, puthex"] ++ space ++
  ["  lw a1, 0(s2)", "  li a2, 8", "  jal x28, puthex"] ++ space ++
  ["  mv a1, s2", "  li a2, 8", "  jal x28, puthex"] ++ space ++
  ["  la a1, cosim_win", "  li a2, 8", "  jal x28, puthex"] ++ space ++
  words "s3" 0 7 ++ bytes "s3" 28 ++ space ++ words "s4" 0 8 ++ bytes "s4" 32 ++
  ["  li a0, 10", "  jal x31, putc", "  addi s0, s0, 1", "  j 1b", "9:", "  li t0, 0x100000",
    "  li t1, 0x5555", "  sw t1, 0(t0)", "3:", "  j 3b",
    "putc:", "  li t5, 0x10000000", "4:", "  lbu t4, 5(t5)", "  andi t4, t4, 32", "  beqz t4, 4b",
    "  sb a0, 0(t5)", "  jr x31",
    "puthex:", "  slli a3, a2, 2", "5:", "  addi a3, a3, -4", "  srl a4, a1, a3", "  andi a4, a4, 15",
    "  li a5, 10", "  blt a4, a5, 6f", "  addi a0, a4, 87", "  j 7f", "6:", "  addi a0, a4, 48",
    "7:", "  jal x31, putc", "  bnez a3, 5b", "  jr x28"]

/-- A fixed case: its name, the form whose case gives its state, and the change of that case. -/
structure Fixed where
  name : String
  form : Nat
  set : Case → Case

/-- The R-type form `mk` on x1 and x2 into x3, with x2 set to `v`. -/
def rWith (mk : Fin 8 → Fin 8 → Fin 8 → Instr) (v : UInt32) (c : Case) : Case :=
  { c.set 2 v with instr := mk 3 1 2 }

/-- The I-type form `mk` with the immediate `v`. -/
def iWith (mk : Fin 8 → Fin 8 → Fin 4096 → Instr) (v : Int) (c : Case) : Case :=
  { c with instr := mk 3 1 (imm12 v) }

/-- The branch `mk` on x1 and x2 to a pad after the instruction when `fwd` holds and before it
otherwise, with x2 set to x1's value when `eq` holds and to x1's value plus 1 otherwise. -/
def branchWith (mk : Fin 8 → Fin 8 → Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr) (fwd eq : Bool)
    (c : Case) : Case :=
  let c := c.set 2 (if eq then c.get 1 else c.get 1 + 1)
  { c with instr := Instr.bTo (mk 1 2) (if fwd then 4 * padRange else -4 * padRange) }

/-- The values that the specification singles out: `DIVU` and `REMU` by 0, shifts by a register
of 31, 32, and `0xFFFFFFFF`, shifts by the immediates 0 and 31, the 12-bit immediates -2048 and
2047, `LUI` of `0xFFFFF`, the R-type forms and `ADDI` with x0 as destination and as source, each
branch taken and not taken to the farthest pads in both directions, and `JAL` and `JALR` with x0
as destination. -/
def fixedForms : List Fixed :=
  [Fixed.mk "divu by 0" 12 (rWith .divu 0), Fixed.mk "remu by 0" 13 (rWith .remu 0)] ++
  ([(5, "sll", Instr.sll), (6, "srl", .srl), (7, "sra", .sra)].flatMap fun (f, nm, mk) =>
    [31, 32, 0xFFFFFFFF].map fun v => Fixed.mk s!"{nm} by {v}" f (rWith mk v)) ++
  ([(20, "slli", Instr.slli), (21, "srli", .srli), (22, "srai", .srai)].flatMap fun (f, nm, mk) =>
    [0, 31].map fun k => Fixed.mk s!"{nm} {k}" f fun c => { c with instr := mk 3 1 (field 32 k) }) ++
  ([(14, "addi", Instr.addi), (15, "andi", .andi), (16, "ori", .ori), (17, "xori", .xori),
      (18, "slti", .slti), (19, "sltiu", .sltiu)].flatMap fun (f, nm, mk) =>
    [-2048, 2047, -1].map fun v => Fixed.mk s!"{nm} {v}" f (iWith mk v)) ++
  [Fixed.mk "lui 0xfffff" 23 fun c => { c with instr := .lui 3 (field 1048576 0xFFFFF) },
    Fixed.mk "add to x0" 0 fun c => { c with instr := .add 0 1 2 },
    Fixed.mk "add from x0" 0 fun c => { c with instr := .add 3 0 2 },
    Fixed.mk "addi to x0" 14 fun c => { c with instr := .addi 0 1 (imm12 5) },
    Fixed.mk "addi from x0" 14 fun c => { c with instr := .addi 3 0 (imm12 (-7)) },
    Fixed.mk "sub from x0" 1 fun c => { c with instr := .sub 3 0 2 }] ++
  ([(26, "beq", Instr.beq), (27, "bne", .bne), (28, "blt", .blt), (29, "bge", .bge),
      (30, "bltu", .bltu), (31, "bgeu", .bgeu)].flatMap fun (f, nm, mk) =>
    [(true, true), (true, false), (false, true), (false, false)].map fun (fwd, eq) =>
      Fixed.mk s!"{nm} {if fwd then "forward" else "backward"} {if eq then "equal" else "unequal"}"
        f (branchWith mk fwd eq)) ++
  [Fixed.mk "jal x0" 32 fun c => { c with instr := Instr.jalTo 0 (4 * padRange) },
    Fixed.mk "jalr x0" 33 fun c => match c.instr with
      | .jalr _ rs1 imm => { c with instr := .jalr 0 rs1 imm }
      | _ => c,
    Fixed.mk "jalr rd = rs1" 33 fun c => match c.instr with
      | .jalr _ rs1 imm => { c with instr := .jalr rs1 rs1 imm }
      | _ => c]

/-- The fixed cases of `fixedForms` from the generator's state `rng`, each with the state of a case
of its form. -/
def fixedCases (rng : Rng) : Array Case := Id.run do
  let mut rng := rng
  let mut out := #[]
  for x in fixedForms do
    let (c, r) := (genCase x.form).run rng
    rng := r
    out := out.push (x.set c)
  return out

/-- The harness of `perForm` cases of each form and of the fixed cases, from the seed `seed`. -/
def harness (seed : UInt64) (perForm : Nat) : String := Id.run do
  let mut rng : Rng := ⟨seed⟩
  let mut cases := #[]
  for form in [0:formCount] do
    for _ in [0:perForm] do
      let (c, r) := (genCase form).run rng
      rng := r
      cases := cases.push c
  cases := cases ++ fixedCases rng
  let n := cases.size
  let parts := cases.toList.zipIdx.map fun (c, k) =>
    caseAsm k (if k + 1 < n then s!"rvc{k + 1}_start" else "cosim_print") c
  let table (name suffix : String) :=
    ["  .balign 4", s!"{name}:"] ++ (List.range n).map fun k => s!"  .word rvc{k}_{suffix}"
  let lines :=
    ["  .option norvc", "  .option norelax", "  .text", "  .global _start", "_start:"] ++
    parts.flatMap (·.1) ++ saveAsm ++ printAsm ++
    ["  .data"] ++ parts.flatMap (·.2.1) ++
    ["  .balign 4", "cosim_count:", s!"  .word {n}"] ++
    table "cosim_in" "in" ++ table "cosim_out" "out" ++ table "cosim_test" "test" ++
    ["  .bss", "  .balign 8", "cosim_win:", s!"  .skip {windowSize}"] ++ parts.flatMap (·.2.2)
  return "\n".intercalate lines ++ "\n"

/-- The value of a hexadecimal numeral without a prefix. -/
def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc ch => acc.bind fun v =>
    if '0' ≤ ch ∧ ch ≤ '9' then some (16 * v + (ch.toNat - '0'.toNat))
    else if 'a' ≤ ch ∧ ch ≤ 'f' then some (16 * v + (ch.toNat - 'a'.toNat + 10))
    else none) (if s.isEmpty then none else some 0)

/-- The bytes of a hexadecimal string, two digits each. -/
def parseBytes (s : String) : Option (Array UInt8) := do
  let cs := s.toList
  if cs.length % 2 ≠ 0 then none
  let mut out := #[]
  for i in [0:cs.length / 2] do
    out := out.push (← parseHex (String.ofList [cs[2 * i]!, cs[2 * i + 1]!])).toUInt8
  return out

/-- The form of the instruction of a printed line and the differences between the model's state
after it and the printed state after it, or the reason that the line cannot be checked.  A line
holds "C", the case's number, the instruction's word, its address, the window's address, x1 to x7
before the instruction, the window's bytes before it, x1 to x7 and x30 after it, and the window's
bytes after it, which must hold `windowSize` bytes. -/
def checkLine (line : String) : Except String (String × List String) := do
  let toks := (line.splitOn " ").filter (· ≠ "") |>.toArray
  if toks.size ≠ 22 then throw s!"a line of {toks.size} fields"
  let num (i : Nat) : Except String Nat :=
    match parseHex toks[i]! with
    | some v => pure v
    | none => throw s!"field {i}, {toks[i]!}, is not hexadecimal"
  let w := UInt32.ofNat (← num 2)
  let p := UInt32.ofNat (← num 3)
  let winAddr := UInt32.ofNat (← num 4)
  let inRegs ← (List.range 7).mapM fun i => do return UInt32.ofNat (← num (5 + i))
  let inWin ← match parseBytes toks[12]! with
    | some b => pure b
    | none => throw "the window before is not hexadecimal"
  let outRegs ← (List.range 8).mapM fun i => do return UInt32.ofNat (← num (13 + i))
  let outWin ← match parseBytes toks[21]! with
    | some b => pure b
    | none => throw "the window after is not hexadecimal"
  if inWin.size ≠ windowSize ∨ outWin.size ≠ windowSize then throw "a window of the wrong size"
  let instr ← match decode w with
    | some i => pure i
    | none => throw s!"the word {hex w.toNat} decodes to no form"
  let s : State :=
    { regs := fun r => if r.val < 7 then inRegs[r.val]! else 0, pc := p,
      mem := fun a => if a - winAddr < UInt32.ofNat windowSize then inWin[(a - winAddr).toNat]!
        else 0,
      trace := [], reads := 0 }
  let plat : Platform :=
    { normal := fun a => a - winAddr < UInt32.ofNat windowSize, device := fun _ => false }
  match exec plat (fun _ => 0) instr s with
  | none => return (formName instr, [s!"{asm instr}: the model stops"])
  | some t =>
      let regDiffs := (List.range 7).filterMap fun r =>
        let want := t.regs ⟨r % 31, Nat.mod_lt _ (by decide)⟩
        if want = outRegs[r]! then none
        else some s!"x{r + 1} {hex outRegs[r]!.toNat}, model {hex want.toNat}"
      let landed := outRegs[7]! - 4
      let winDiffs := (List.range windowSize).filterMap fun i =>
        let want := t.mem (winAddr + UInt32.ofNat i)
        if want = outWin[i]! then none
        else some s!"byte {i} {hex outWin[i]!.toNat}, model {hex want.toNat}"
      let diffs := regDiffs ++
        (if t.pc = landed then [] else [s!"pc {hex landed.toNat}, model {hex t.pc.toNat}"]) ++
        (if t.trace.isEmpty then [] else ["the model's device accesses"]) ++ winDiffs
      return (formName instr, diffs.map (s!"{asm instr}: " ++ ·))

end TestSupport.RV32
