module

public import LeanExe.Base

@[expose] public section

/-!
A model of the RV32IM instructions that an integer back end for a 32-bit RISC-V core needs, after
the RISC-V unprivileged specification (The RISC-V Instruction Set Manual, Volume I, 20260120):
register and immediate arithmetic, logic, shifts, and comparisons, `LUI`, word loads and stores,
conditional branches, `JAL`, `JALR`, the multiplications and unsigned divisions of the M
extension, and `FENCE.I` of the Zifencei extension.  A register field of type `Fin 8` names x0 to
x7.

The code lies in a fixed map from addresses to 32-bit words, which a theorem derives from the
image's bytes, so a store never changes what the processor fetches.  `step` fetches the word at the
program counter, decodes it, and executes it.  Every instruction of the model is 32 bits wide, and
`decode` accepts exactly the words that `encodeNat` gives the forms, so it rejects every compressed
(C extension) encoding, every register above x7, and every other instruction.

x0 reads as 0, and a write to it has no effect.  A shift by a register shifts by the low 5 bits of
the register.  `DIVU` by 0 gives 2^32 - 1, and `REMU` by 0 gives the dividend, with no trap (the M
chapter's section on division operations).  A conditional branch reaches the program counter plus
an offset of -4096 to 4094, and `JAL` one of -2^20 to 2^20 - 2.

A word load or store needs an address that is a multiple of 4.  At an address that
`Platform.device` names, a load appends a read event with the next value of the sequence `σ` of
device values, and a store appends a write event.  At an address whose four bytes are Normal
memory, a load or store reads or writes memory, the lowest byte first.  `exec` returns `none` for
every other access, whose result depends on the platform's misaligned-access support and memory
map.  A taken branch, `JAL`, or `JALR` whose target is not a multiple of 4 also stops the model:
without the C extension it raises an instruction-address-misaligned exception, and with it the
processor continues at the target.  A theorem about a run that never stops the model therefore
excludes those states.  The model has no CSRs, privilege modes, interrupts, or exceptions.

`FENCE.I` makes the hart's later instruction fetches observe its earlier stores (the Zifencei
chapter).  The model fetches from its fixed map of code words, so `FENCE.I` advances the program
counter by 4 and changes nothing else; a theorem that joins a copy of code into memory to the map
from which the model fetches places it between the copy and the jump to the copied code.
-/

namespace LeanExe.RV32

/-- Where loads and stores may go.  `normal a` holds when the byte at `a` is Normal memory that the
program may load and store, and `device a` when a word load or store at `a` is an access to a
device register. -/
structure Platform where
  normal : UInt32 → Bool
  device : UInt32 → Bool

/-- A device access: a word load from `a` that returned `v`, or a word store of `v` to `a`. -/
inductive Access where
  | read (a v : UInt32)
  | write (a v : UInt32)
  deriving DecidableEq, Repr

/-- The state that the emitted code uses: x1 to x31, the program counter, the memory as bytes, the
device accesses so far, and the number of device reads so far.  `regs i` holds register
x(i + 1). -/
structure State where
  regs : Fin 31 → UInt32
  pc : UInt32
  mem : UInt32 → UInt8
  trace : List Access
  reads : Nat

/-- The instruction forms of the model.  A register field of type `Fin 8` names x0 to x7, and an
immediate field is the encoding's field: where an encoding splits an immediate, the constructor
carries the parts, and `exec` joins them.  Every form is 32 bits wide. -/
inductive Instr where
  /-- `ADD rd, rs1, rs2`. -/
  | add (rd rs1 rs2 : Fin 8)
  /-- `SUB rd, rs1, rs2`. -/
  | sub (rd rs1 rs2 : Fin 8)
  /-- `AND rd, rs1, rs2`. -/
  | and (rd rs1 rs2 : Fin 8)
  /-- `OR rd, rs1, rs2`. -/
  | or (rd rs1 rs2 : Fin 8)
  /-- `XOR rd, rs1, rs2`. -/
  | xor (rd rs1 rs2 : Fin 8)
  /-- `SLL rd, rs1, rs2`, a shift by the low 5 bits of rs2. -/
  | sll (rd rs1 rs2 : Fin 8)
  /-- `SRL rd, rs1, rs2`, a shift by the low 5 bits of rs2. -/
  | srl (rd rs1 rs2 : Fin 8)
  /-- `SRA rd, rs1, rs2`, a shift by the low 5 bits of rs2. -/
  | sra (rd rs1 rs2 : Fin 8)
  /-- `SLT rd, rs1, rs2`, a signed comparison. -/
  | slt (rd rs1 rs2 : Fin 8)
  /-- `SLTU rd, rs1, rs2`, an unsigned comparison. -/
  | sltu (rd rs1 rs2 : Fin 8)
  /-- `MUL rd, rs1, rs2`, the low word of the product. -/
  | mul (rd rs1 rs2 : Fin 8)
  /-- `MULHU rd, rs1, rs2`, the high word of the unsigned product. -/
  | mulhu (rd rs1 rs2 : Fin 8)
  /-- `DIVU rd, rs1, rs2`. -/
  | divu (rd rs1 rs2 : Fin 8)
  /-- `REMU rd, rs1, rs2`. -/
  | remu (rd rs1 rs2 : Fin 8)
  /-- `ADDI rd, rs1, imm`, with the 12-bit immediate sign-extended. -/
  | addi (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `ANDI rd, rs1, imm`. -/
  | andi (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `ORI rd, rs1, imm`. -/
  | ori (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `XORI rd, rs1, imm`. -/
  | xori (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `SLTI rd, rs1, imm`, a signed comparison. -/
  | slti (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `SLTIU rd, rs1, imm`, an unsigned comparison with the sign-extended immediate. -/
  | sltiu (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `SLLI rd, rs1, shamt`. -/
  | slli (rd rs1 : Fin 8) (shamt : Fin 32)
  /-- `SRLI rd, rs1, shamt`. -/
  | srli (rd rs1 : Fin 8) (shamt : Fin 32)
  /-- `SRAI rd, rs1, shamt`. -/
  | srai (rd rs1 : Fin 8) (shamt : Fin 32)
  /-- `LUI rd, imm`, which writes `imm` shifted left by 12. -/
  | lui (rd : Fin 8) (imm : Fin 1048576)
  /-- `LW rd, imm(rs1)`. -/
  | lw (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `SW rs2, imm(rs1)`, where the immediate is `imm7:imm5`. -/
  | sw (rs2 rs1 : Fin 8) (imm7 : Fin 128) (imm5 : Fin 32)
  /-- `BEQ rs1, rs2` to the program counter plus `b12:b11:imm6:imm4:'0'` read as a signed 13-bit
  number. -/
  | beq (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `BNE rs1, rs2`, with the offset of `BEQ`. -/
  | bne (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `BLT rs1, rs2`, a signed comparison, with the offset of `BEQ`. -/
  | blt (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `BGE rs1, rs2`, a signed comparison, with the offset of `BEQ`. -/
  | bge (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `BLTU rs1, rs2`, an unsigned comparison, with the offset of `BEQ`. -/
  | bltu (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `BGEU rs1, rs2`, an unsigned comparison, with the offset of `BEQ`. -/
  | bgeu (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2)
  /-- `JAL rd` to the program counter plus `b20:imm8:b11:imm10:'0'` read as a signed 21-bit
  number. -/
  | jal (rd : Fin 8) (b20 : Fin 2) (imm10 : Fin 1024) (b11 : Fin 2) (imm8 : Fin 256)
  /-- `JALR rd, imm(rs1)`, to rs1 plus the sign-extended immediate with bit 0 cleared. -/
  | jalr (rd rs1 : Fin 8) (imm : Fin 4096)
  /-- `FENCE.I`, with its fields rd, rs1, and imm 0, the only encoding that the Zifencei chapter
  defines for standard software. -/
  | fencei

/-- The word `funct7:rs2:rs1:funct3:rd:opcode` of an R-type form. -/
def rType (f7 f3 op : Nat) (rd rs1 rs2 : Fin 8) : Nat :=
  f7 * 33554432 + rs2.val * 1048576 + rs1.val * 32768 + f3 * 4096 + rd.val * 128 + op

/-- The word `imm:rs1:funct3:rd:opcode` of an I-type form. -/
def iType (f3 op : Nat) (rd rs1 : Fin 8) (imm : Nat) : Nat :=
  imm * 1048576 + rs1.val * 32768 + f3 * 4096 + rd.val * 128 + op

/-- The word of a B-type form with the funct3 `f3`. -/
def bType (f3 : Nat) (rs1 rs2 : Fin 8) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) :
    Nat :=
  b12.val * 2147483648 + imm6.val * 33554432 + rs2.val * 1048576 + rs1.val * 32768 + f3 * 4096 +
    imm4.val * 256 + b11.val * 128 + 0x63

/-- The word of the instruction `i`, from the instruction listings of the unprivileged
specification: the form's fixed bits plus its fields at their positions, as a sum of natural
numbers. -/
def encodeNat : Instr → Nat
  | .add rd rs1 rs2 => rType 0 0 0x33 rd rs1 rs2
  | .sub rd rs1 rs2 => rType 0x20 0 0x33 rd rs1 rs2
  | .and rd rs1 rs2 => rType 0 7 0x33 rd rs1 rs2
  | .or rd rs1 rs2 => rType 0 6 0x33 rd rs1 rs2
  | .xor rd rs1 rs2 => rType 0 4 0x33 rd rs1 rs2
  | .sll rd rs1 rs2 => rType 0 1 0x33 rd rs1 rs2
  | .srl rd rs1 rs2 => rType 0 5 0x33 rd rs1 rs2
  | .sra rd rs1 rs2 => rType 0x20 5 0x33 rd rs1 rs2
  | .slt rd rs1 rs2 => rType 0 2 0x33 rd rs1 rs2
  | .sltu rd rs1 rs2 => rType 0 3 0x33 rd rs1 rs2
  | .mul rd rs1 rs2 => rType 1 0 0x33 rd rs1 rs2
  | .mulhu rd rs1 rs2 => rType 1 3 0x33 rd rs1 rs2
  | .divu rd rs1 rs2 => rType 1 5 0x33 rd rs1 rs2
  | .remu rd rs1 rs2 => rType 1 7 0x33 rd rs1 rs2
  | .addi rd rs1 imm => iType 0 0x13 rd rs1 imm.val
  | .andi rd rs1 imm => iType 7 0x13 rd rs1 imm.val
  | .ori rd rs1 imm => iType 6 0x13 rd rs1 imm.val
  | .xori rd rs1 imm => iType 4 0x13 rd rs1 imm.val
  | .slti rd rs1 imm => iType 2 0x13 rd rs1 imm.val
  | .sltiu rd rs1 imm => iType 3 0x13 rd rs1 imm.val
  | .slli rd rs1 shamt => iType 1 0x13 rd rs1 shamt.val
  | .srli rd rs1 shamt => iType 5 0x13 rd rs1 shamt.val
  | .srai rd rs1 shamt => iType 5 0x13 rd rs1 (0x400 + shamt.val)
  | .lui rd imm => imm.val * 4096 + rd.val * 128 + 0x37
  | .lw rd rs1 imm => iType 2 0x03 rd rs1 imm.val
  | .sw rs2 rs1 imm7 imm5 =>
      imm7.val * 33554432 + rs2.val * 1048576 + rs1.val * 32768 + 2 * 4096 + imm5.val * 128 + 0x23
  | .beq rs1 rs2 b12 imm6 imm4 b11 => bType 0 rs1 rs2 b12 imm6 imm4 b11
  | .bne rs1 rs2 b12 imm6 imm4 b11 => bType 1 rs1 rs2 b12 imm6 imm4 b11
  | .blt rs1 rs2 b12 imm6 imm4 b11 => bType 4 rs1 rs2 b12 imm6 imm4 b11
  | .bge rs1 rs2 b12 imm6 imm4 b11 => bType 5 rs1 rs2 b12 imm6 imm4 b11
  | .bltu rs1 rs2 b12 imm6 imm4 b11 => bType 6 rs1 rs2 b12 imm6 imm4 b11
  | .bgeu rs1 rs2 b12 imm6 imm4 b11 => bType 7 rs1 rs2 b12 imm6 imm4 b11
  | .jal rd b20 imm10 b11 imm8 =>
      b20.val * 2147483648 + imm10.val * 2097152 + b11.val * 1048576 + imm8.val * 4096 +
        rd.val * 128 + 0x6F
  | .jalr rd rs1 imm => iType 0 0x67 rd rs1 imm.val
  | .fencei => 0x100F

/-- The field `x % n` as an element of `Fin n`. -/
def field (n x : Nat) (h : 0 < n := by decide) : Fin n := ⟨x % n, Nat.mod_lt x h⟩

/-- One instruction of each form, with the fields read from the word `w` at the form's positions,
all fields reduced to the constructors' ranges. -/
def forms (w : Nat) : List Instr :=
  let rd := field 8 (w / 128)
  let rs1 := field 8 (w / 32768)
  let rs2 := field 8 (w / 1048576)
  let imm := field 4096 (w / 1048576)
  let shamt := field 32 (w / 1048576)
  let b12 := field 2 (w / 2147483648)
  let imm6 := field 64 (w / 33554432)
  let imm4 := field 16 (w / 256)
  let b11 := field 2 (w / 128)
  [.add rd rs1 rs2, .sub rd rs1 rs2, .and rd rs1 rs2, .or rd rs1 rs2, .xor rd rs1 rs2,
    .sll rd rs1 rs2, .srl rd rs1 rs2, .sra rd rs1 rs2, .slt rd rs1 rs2, .sltu rd rs1 rs2,
    .mul rd rs1 rs2, .mulhu rd rs1 rs2, .divu rd rs1 rs2, .remu rd rs1 rs2, .addi rd rs1 imm,
    .andi rd rs1 imm, .ori rd rs1 imm, .xori rd rs1 imm, .slti rd rs1 imm, .sltiu rd rs1 imm,
    .slli rd rs1 shamt, .srli rd rs1 shamt, .srai rd rs1 shamt, .lui rd (field 1048576 (w / 4096)),
    .lw rd rs1 imm, .sw rs2 rs1 (field 128 (w / 33554432)) (field 32 (w / 128)),
    .beq rs1 rs2 b12 imm6 imm4 b11, .bne rs1 rs2 b12 imm6 imm4 b11,
    .blt rs1 rs2 b12 imm6 imm4 b11, .bge rs1 rs2 b12 imm6 imm4 b11,
    .bltu rs1 rs2 b12 imm6 imm4 b11, .bgeu rs1 rs2 b12 imm6 imm4 b11,
    .jal rd b12 (field 1024 (w / 2097152)) (field 2 (w / 1048576)) (field 256 (w / 4096)),
    .jalr rd rs1 imm, .fencei]

/-- The instruction whose encoding is the word `w`, or `none` when no form's `encodeNat` equals
it. -/
def decode (w : UInt32) : Option Instr :=
  (forms w.toNat).find? fun c => encodeNat c == w.toNat

namespace State

/-- Register `r` of x0 to x7: 0 for x0. -/
def x (s : State) (r : Fin 8) : UInt32 :=
  if h : r.val = 0 then 0 else s.regs ⟨r.val - 1, by omega⟩

/-- The state with register `r` of x0 to x7 set to `v`, unchanged for x0. -/
def setX (s : State) (r : Fin 8) (v : UInt32) : State :=
  if r.val = 0 then s else { s with regs := fun i => if i.val + 1 = r.val then v else s.regs i }

end State

/-- The word `x` read as a two's complement number. -/
def sint (x : UInt32) : Int :=
  if x.toNat < 2147483648 then x.toNat else (x.toNat : Int) - 4294967296

/-- The field `v` of `bits` bits read as a two's complement number, as a 32-bit word. -/
def sext (bits v : Nat) : UInt32 :=
  if v < 2 ^ (bits - 1) then UInt32.ofNat v else UInt32.ofNat v - UInt32.ofNat (2 ^ bits)

/-- `x` shifted right by `k` below 32, with copies of bit 31 shifted in. -/
def sra (x : UInt32) (k : Nat) : UInt32 := UInt32.ofBitVec (x.toBitVec.sshiftRight k)

/-- 1 when `b` holds, and 0 otherwise. -/
def flag (b : Bool) : UInt32 := if b then 1 else 0

/-- The offset of a B-type form: `b12:b11:imm6:imm4:'0'` sign-extended from 13 bits. -/
def bOffset (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) : UInt32 :=
  sext 13 (b12.val * 4096 + b11.val * 2048 + imm6.val * 32 + imm4.val * 2)

/-- The offset of `JAL`: `b20:imm8:b11:imm10:'0'` sign-extended from 21 bits. -/
def jOffset (b20 : Fin 2) (imm10 : Fin 1024) (b11 : Fin 2) (imm8 : Fin 256) : UInt32 :=
  sext 21 (b20.val * 1048576 + imm8.val * 4096 + b11.val * 2048 + imm10.val * 2)

/-- The four bytes from `a`, the lowest first, as a word. -/
def load32 (m : UInt32 → UInt8) (a : UInt32) : UInt32 :=
  (m a).toUInt32 ||| (m (a + 1)).toUInt32 <<< 8 ||| (m (a + 2)).toUInt32 <<< 16 |||
    (m (a + 3)).toUInt32 <<< 24

/-- The memory `m` with the four bytes from `a` replaced by those of `v`, the lowest first. -/
def store32 (m : UInt32 → UInt8) (a v : UInt32) : UInt32 → UInt8 :=
  fun b => if b - a < 4 then (v >>> ((b - a) * 8)).toUInt8 else m b

/-- Every one of the `k` bytes from `a` is Normal memory. -/
def Platform.mapped (P : Platform) (a : UInt32) (k : Nat) : Bool :=
  (List.range k).all fun i => P.normal (a + UInt32.ofNat i)

/-- A word load from `a`: the value and the state after it, or `none` when the model stops.  A
load from a device address takes the next value of the device sequence `σ` and records it. -/
def loadWord (P : Platform) (σ : Nat → UInt32) (s : State) (a : UInt32) :
    Option (UInt32 × State) :=
  if a % 4 ≠ 0 then none
  else if P.device a then
    some (σ s.reads, { s with trace := s.trace ++ [.read a (σ s.reads)], reads := s.reads + 1 })
  else if P.mapped a 4 then some (load32 s.mem a, s)
  else none

/-- A word store of `v` to `a`: the state after it, or `none` when the model stops. -/
def storeWord (P : Platform) (s : State) (a v : UInt32) : Option State :=
  if a % 4 ≠ 0 then none
  else if P.device a then some { s with trace := s.trace ++ [.write a v] }
  else if P.mapped a 4 then some { s with mem := store32 s.mem a v }
  else none

/-- The state after a branch to `target`, or `none` when `target` is not a multiple of 4. -/
def jump (s : State) (target : UInt32) : Option State :=
  if target % 4 = 0 then some { s with pc := target } else none

/-- The state after the instruction `i` at the program counter, or `none` when the model stops.
`σ` gives the values of the device reads in order.  An instruction that does not branch leaves the
next instruction at the program counter plus 4, and a branch adds its offset to the instruction's
own address. -/
def exec (P : Platform) (σ : Nat → UInt32) (i : Instr) (s : State) : Option State :=
  let next := s.pc + 4
  let op (rd : Fin 8) (v : UInt32) : Option State := some { s.setX rd v with pc := next }
  match i with
  | .add rd rs1 rs2 => op rd (s.x rs1 + s.x rs2)
  | .sub rd rs1 rs2 => op rd (s.x rs1 - s.x rs2)
  | .and rd rs1 rs2 => op rd (s.x rs1 &&& s.x rs2)
  | .or rd rs1 rs2 => op rd (s.x rs1 ||| s.x rs2)
  | .xor rd rs1 rs2 => op rd (s.x rs1 ^^^ s.x rs2)
  | .sll rd rs1 rs2 => op rd (s.x rs1 <<< (s.x rs2 % 32))
  | .srl rd rs1 rs2 => op rd (s.x rs1 >>> (s.x rs2 % 32))
  | .sra rd rs1 rs2 => op rd (sra (s.x rs1) (s.x rs2 % 32).toNat)
  | .slt rd rs1 rs2 => op rd (flag (sint (s.x rs1) < sint (s.x rs2)))
  | .sltu rd rs1 rs2 => op rd (flag (s.x rs1 < s.x rs2))
  | .mul rd rs1 rs2 => op rd (s.x rs1 * s.x rs2)
  | .mulhu rd rs1 rs2 => op rd (UInt32.ofNat ((s.x rs1).toNat * (s.x rs2).toNat / 4294967296))
  | .divu rd rs1 rs2 => op rd (if s.x rs2 = 0 then 0xFFFFFFFF else s.x rs1 / s.x rs2)
  | .remu rd rs1 rs2 => op rd (if s.x rs2 = 0 then s.x rs1 else s.x rs1 % s.x rs2)
  | .addi rd rs1 imm => op rd (s.x rs1 + sext 12 imm.val)
  | .andi rd rs1 imm => op rd (s.x rs1 &&& sext 12 imm.val)
  | .ori rd rs1 imm => op rd (s.x rs1 ||| sext 12 imm.val)
  | .xori rd rs1 imm => op rd (s.x rs1 ^^^ sext 12 imm.val)
  | .slti rd rs1 imm => op rd (flag (sint (s.x rs1) < sint (sext 12 imm.val)))
  | .sltiu rd rs1 imm => op rd (flag (s.x rs1 < sext 12 imm.val))
  | .slli rd rs1 shamt => op rd (s.x rs1 <<< UInt32.ofNat shamt.val)
  | .srli rd rs1 shamt => op rd (s.x rs1 >>> UInt32.ofNat shamt.val)
  | .srai rd rs1 shamt => op rd (sra (s.x rs1) shamt.val)
  | .lui rd imm => op rd (UInt32.ofNat (imm.val * 4096))
  | .lw rd rs1 imm =>
      (loadWord P σ s (s.x rs1 + sext 12 imm.val)).map fun (v, u) =>
        { u.setX rd v with pc := next }
  | .sw rs2 rs1 imm7 imm5 =>
      (storeWord P s (s.x rs1 + sext 12 (imm7.val * 32 + imm5.val)) (s.x rs2)).map fun u =>
        { u with pc := next }
  | .beq rs1 rs2 b12 imm6 imm4 b11 =>
      if s.x rs1 = s.x rs2 then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .bne rs1 rs2 b12 imm6 imm4 b11 =>
      if s.x rs1 ≠ s.x rs2 then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .blt rs1 rs2 b12 imm6 imm4 b11 =>
      if sint (s.x rs1) < sint (s.x rs2) then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .bge rs1 rs2 b12 imm6 imm4 b11 =>
      if sint (s.x rs2) ≤ sint (s.x rs1) then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .bltu rs1 rs2 b12 imm6 imm4 b11 =>
      if s.x rs1 < s.x rs2 then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .bgeu rs1 rs2 b12 imm6 imm4 b11 =>
      if s.x rs2 ≤ s.x rs1 then jump s (s.pc + bOffset b12 imm6 imm4 b11)
      else some { s with pc := next }
  | .jal rd b20 imm10 b11 imm8 => jump (s.setX rd next) (s.pc + jOffset b20 imm10 b11 imm8)
  | .jalr rd rs1 imm => jump (s.setX rd next) ((s.x rs1 + sext 12 imm.val) &&& 0xFFFFFFFE)
  | .fencei => some { s with pc := next }

/-- One step from `s` with the code `code` and the device values `σ`: the fetch of the word at the
program counter, the decoding, and the execution. -/
def step (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (s : State) :
    Option State := do
  let w ← code s.pc
  let i ← decode w
  exec P σ i s

/-- `k` steps from `s`, or `none` when a step stops the model. -/
def run (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) :
    Nat → State → Option State
  | 0, s => some s
  | k + 1, s => (step P σ code s).bind (run P σ code k)

end LeanExe.RV32
