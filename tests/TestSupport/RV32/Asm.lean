module

public import LeanExe.RV32.Encode

@[expose] public section

/-!
The GNU assembler's syntax for the instructions of the RV32IM model of `LeanExe/RV32/Machine.lean`
and the samples of every form that `make rv32-encode` assembles with `riscv64-unknown-elf-as`.
`asm` writes an instruction with its immediates as signed numbers and a branch as a target
relative to `.`, the address of the instruction, so the assembler computes each split field
itself.  The samples set each register field to x0 and to x7, each immediate to 0, to its
smallest and largest values, and to values between, each shift amount to 0, 1, and 31, and the
branch offsets to their limits, and include `FENCE.I`, which has no field.
-/

namespace TestSupport.RV32

open LeanExe.RV32

/-- The name of the register `r` of x0 to x7. -/
def reg (r : Fin 8) : String := s!"x{r.val}"

/-- The target of a branch with the byte offset `off` from the instruction's address, relative to
`.`. -/
def target (off : Int) : String := if off < 0 then s!". - {-off}" else s!". + {off}"

/-- The name of the instruction's form, its constructor's. -/
def formName : Instr → String
  | .add .. => "add" | .sub .. => "sub" | .and .. => "and" | .or .. => "or" | .xor .. => "xor"
  | .sll .. => "sll" | .srl .. => "srl" | .sra .. => "sra" | .slt .. => "slt"
  | .sltu .. => "sltu" | .mul .. => "mul" | .mulhu .. => "mulhu" | .divu .. => "divu"
  | .remu .. => "remu" | .addi .. => "addi" | .andi .. => "andi" | .ori .. => "ori"
  | .xori .. => "xori" | .slti .. => "slti" | .sltiu .. => "sltiu" | .slli .. => "slli"
  | .srli .. => "srli" | .srai .. => "srai" | .lui .. => "lui" | .lw .. => "lw" | .sw .. => "sw"
  | .beq .. => "beq" | .bne .. => "bne" | .blt .. => "blt" | .bge .. => "bge"
  | .bltu .. => "bltu" | .bgeu .. => "bgeu" | .jal .. => "jal" | .jalr .. => "jalr"
  | .fencei => "fence.i"

/-- The 12-bit immediate `imm` read as a signed number. -/
def simm (imm : Fin 4096) : Int := sint (sext 12 imm.val)

/-- The instruction in the GNU assembler's syntax. -/
def asm : Instr → String
  | .add rd rs1 rs2 => s!"add {reg rd}, {reg rs1}, {reg rs2}"
  | .sub rd rs1 rs2 => s!"sub {reg rd}, {reg rs1}, {reg rs2}"
  | .and rd rs1 rs2 => s!"and {reg rd}, {reg rs1}, {reg rs2}"
  | .or rd rs1 rs2 => s!"or {reg rd}, {reg rs1}, {reg rs2}"
  | .xor rd rs1 rs2 => s!"xor {reg rd}, {reg rs1}, {reg rs2}"
  | .sll rd rs1 rs2 => s!"sll {reg rd}, {reg rs1}, {reg rs2}"
  | .srl rd rs1 rs2 => s!"srl {reg rd}, {reg rs1}, {reg rs2}"
  | .sra rd rs1 rs2 => s!"sra {reg rd}, {reg rs1}, {reg rs2}"
  | .slt rd rs1 rs2 => s!"slt {reg rd}, {reg rs1}, {reg rs2}"
  | .sltu rd rs1 rs2 => s!"sltu {reg rd}, {reg rs1}, {reg rs2}"
  | .mul rd rs1 rs2 => s!"mul {reg rd}, {reg rs1}, {reg rs2}"
  | .mulhu rd rs1 rs2 => s!"mulhu {reg rd}, {reg rs1}, {reg rs2}"
  | .divu rd rs1 rs2 => s!"divu {reg rd}, {reg rs1}, {reg rs2}"
  | .remu rd rs1 rs2 => s!"remu {reg rd}, {reg rs1}, {reg rs2}"
  | .addi rd rs1 imm => s!"addi {reg rd}, {reg rs1}, {simm imm}"
  | .andi rd rs1 imm => s!"andi {reg rd}, {reg rs1}, {simm imm}"
  | .ori rd rs1 imm => s!"ori {reg rd}, {reg rs1}, {simm imm}"
  | .xori rd rs1 imm => s!"xori {reg rd}, {reg rs1}, {simm imm}"
  | .slti rd rs1 imm => s!"slti {reg rd}, {reg rs1}, {simm imm}"
  | .sltiu rd rs1 imm => s!"sltiu {reg rd}, {reg rs1}, {simm imm}"
  | .slli rd rs1 shamt => s!"slli {reg rd}, {reg rs1}, {shamt.val}"
  | .srli rd rs1 shamt => s!"srli {reg rd}, {reg rs1}, {shamt.val}"
  | .srai rd rs1 shamt => s!"srai {reg rd}, {reg rs1}, {shamt.val}"
  | .lui rd imm => s!"lui {reg rd}, {imm.val}"
  | .lw rd rs1 imm => s!"lw {reg rd}, {simm imm}({reg rs1})"
  | .sw rs2 rs1 imm7 imm5 =>
      s!"sw {reg rs2}, {sint (sext 12 (imm7.val * 32 + imm5.val))}({reg rs1})"
  | .beq rs1 rs2 b12 imm6 imm4 b11 =>
      s!"beq {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .bne rs1 rs2 b12 imm6 imm4 b11 =>
      s!"bne {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .blt rs1 rs2 b12 imm6 imm4 b11 =>
      s!"blt {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .bge rs1 rs2 b12 imm6 imm4 b11 =>
      s!"bge {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .bltu rs1 rs2 b12 imm6 imm4 b11 =>
      s!"bltu {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .bgeu rs1 rs2 b12 imm6 imm4 b11 =>
      s!"bgeu {reg rs1}, {reg rs2}, {target (sint (bOffset b12 imm6 imm4 b11))}"
  | .jal rd b20 imm10 b11 imm8 => s!"jal {reg rd}, {target (sint (jOffset b20 imm10 b11 imm8))}"
  | .jalr rd rs1 imm => s!"jalr {reg rd}, {simm imm}({reg rs1})"
  | .fencei => "fence.i"

/-- The register numbers of the samples: every field x0, every field x7, and two mixtures. -/
def triples : List (Fin 8 × Fin 8 × Fin 8) := [(0, 0, 0), (7, 7, 7), (1, 2, 3), (6, 5, 4)]

/-- The 12-bit immediates of the samples. -/
def imms : List Int := [0, 1, -1, 2047, -2048, 0x555, -0x2AB]

/-- The B-type forms. -/
def bForms : List (Fin 8 → Fin 8 → Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr) :=
  [.beq, .bne, .blt, .bge, .bltu, .bgeu]

/-- The samples of every form. -/
def samples : List Instr :=
  [Instr.fencei] ++ triples.flatMap fun (d, n, m) =>
    [Instr.add d n m, .sub d n m, .and d n m, .or d n m, .xor d n m, .sll d n m, .srl d n m,
      .sra d n m, .slt d n m, .sltu d n m, .mul d n m, .mulhu d n m, .divu d n m, .remu d n m] ++
    (imms.flatMap fun v =>
      [Instr.addi d n (imm12 v), .andi d n (imm12 v), .ori d n (imm12 v), .xori d n (imm12 v),
        .slti d n (imm12 v), .sltiu d n (imm12 v), .lw d n (imm12 v), Instr.swAt m n v,
        .jalr d n (imm12 v)]) ++
    ([0, 1, 31].flatMap fun k =>
      [Instr.slli d n (field 32 k), .srli d n (field 32 k), .srai d n (field 32 k)]) ++
    ([0, 1, 0xFFFFF, 0x80000, 0x12345].map fun v => Instr.lui d (field 1048576 v)) ++
    ([-4096, 4094, 0, -2, 2, 0x554, -0xAAA].flatMap fun off =>
      bForms.map fun mk => Instr.bTo (mk n m) off) ++
    ([-1048576, 1048574, 0, -2, 2, 0x55554, -0x2AAAA].map fun off => Instr.jalTo d off)

/-- The assembly file of the samples, one instruction a line. -/
def samplesAsm : String :=
  "\n".intercalate ([".option norvc", ".option norelax", ".text"] ++
    samples.map fun i => s!"  {asm i}") ++ "\n"

def hex8 (v : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- The differences between the assembler's bytes `bin` and the encoder's word of each sample, and
the samples whose word in `bin` does not decode to the sample. -/
def checkBytes (bin : ByteArray) : List String := Id.run do
  let word (k : Nat) : UInt32 :=
    bin[4 * k]!.toUInt32 ||| bin[4 * k + 1]!.toUInt32 <<< 8 |||
      bin[4 * k + 2]!.toUInt32 <<< 16 ||| bin[4 * k + 3]!.toUInt32 <<< 24
  let mut out := []
  if bin.size ≠ 4 * samples.length then
    out := out ++ [s!"the assembler wrote {bin.size} bytes, the encoder {4 * samples.length}"]
  for (i, k) in samples.zipIdx do
    let got := word k
    if got ≠ encode i then
      out := out ++ [s!"{asm i}: assembler {hex8 got.toNat}, encoder {hex8 (encode i).toNat}"]
    else
      match decode got with
      | some j => if encodeNat j ≠ encodeNat i then out := out ++ [s!"{asm i}: decoded as {asm j}"]
      | none => out := out ++ [s!"{asm i}: not decoded"]
  return out

end TestSupport.RV32
