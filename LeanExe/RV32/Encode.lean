module

public import LeanExe.RV32.Machine

@[expose] public section

/-!
The encoder of the model's instruction forms and the lemmas that tie it to the decoder.
`decode_encode` states that the decoder reads every encoded instruction back as itself, and
`decode_sound` that every instruction the decoder reads from a word is the encoding of what it
returns, so the decoder accepts exactly the words that the encoder writes.  `encodeNat_injective`,
which the first lemma uses, states that no two instructions share an encoding.  Each proof reads
fields back with `omega` and uses no bit-vector decision procedure.  The GNU assembler assembles
sample instructions of every form to the same words.
-/

namespace LeanExe.RV32

/-- The word of the instruction `i`, stored with its lowest byte first. -/
def encode (i : Instr) : UInt32 := UInt32.ofNat (encodeNat i)

theorem encodeNat_lt (i : Instr) : encodeNat i < 4294967296 := by
  cases i <;> simp only [encodeNat, rType, iType, bType] <;> omega

/-- Proves the goal `a = b` from `encodeNat a = encodeNat b` in context, for constructors `a` and
`b`: it rewrites an equation of different constructors to `False` and one of the same constructor
to equations of the fields' values, and decides the result with `omega`, which knows the bounds of
`Fin` fields. -/
syntax "injective_tac" : tactic
macro_rules
  | `(tactic| injective_tac) => `(tactic| (
      intro h
      simp only [encodeNat, rType, iType, bType] at h
      all_goals try simp only [reduceCtorEq, Instr.add.injEq, Instr.sub.injEq, Instr.and.injEq,
        Instr.or.injEq, Instr.xor.injEq, Instr.sll.injEq, Instr.srl.injEq, Instr.sra.injEq,
        Instr.slt.injEq, Instr.sltu.injEq, Instr.mul.injEq, Instr.mulhu.injEq, Instr.divu.injEq,
        Instr.remu.injEq, Instr.addi.injEq, Instr.andi.injEq, Instr.ori.injEq, Instr.xori.injEq,
        Instr.slti.injEq, Instr.sltiu.injEq, Instr.slli.injEq, Instr.srli.injEq, Instr.srai.injEq,
        Instr.lui.injEq, Instr.lw.injEq, Instr.sw.injEq, Instr.beq.injEq, Instr.bne.injEq,
        Instr.blt.injEq, Instr.bge.injEq, Instr.bltu.injEq, Instr.bgeu.injEq, Instr.jal.injEq,
        Instr.jalr.injEq, Fin.ext_iff]
      all_goals omega))

set_option maxHeartbeats 4000000 in
/-- No two instructions share an encoding.  The proof compares every pair of forms, so its cost
grows with the square of the number of forms, beyond the default budget of heartbeats. -/
theorem encodeNat_injective {a b : Instr} : encodeNat a = encodeNat b → a = b := by
  cases a <;> cases b <;> injective_tac

set_option maxHeartbeats 4000000 in
/-- The forms that `decode` tries on the word of an instruction include the instruction.  For
each form, the other candidates are different constructors, and the fields of the form's own
candidate read back as the instruction's with `omega`. -/
theorem mem_forms (i : Instr) : i ∈ forms (encodeNat i) := by
  cases i <;>
    simp only [encodeNat, rType, iType, bType, forms, field, List.mem_cons, reduceCtorEq,
      Instr.add.injEq, Instr.sub.injEq, Instr.and.injEq, Instr.or.injEq, Instr.xor.injEq,
      Instr.sll.injEq, Instr.srl.injEq, Instr.sra.injEq, Instr.slt.injEq, Instr.sltu.injEq,
      Instr.mul.injEq, Instr.mulhu.injEq, Instr.divu.injEq, Instr.remu.injEq, Instr.addi.injEq,
      Instr.andi.injEq, Instr.ori.injEq, Instr.xori.injEq, Instr.slti.injEq, Instr.sltiu.injEq,
      Instr.slli.injEq, Instr.srli.injEq, Instr.srai.injEq, Instr.lui.injEq, Instr.lw.injEq,
      Instr.sw.injEq, Instr.beq.injEq, Instr.bne.injEq, Instr.blt.injEq, Instr.bge.injEq,
      Instr.bltu.injEq, Instr.bgeu.injEq, Instr.jal.injEq, Instr.jalr.injEq, Fin.ext_iff,
      List.not_mem_nil, false_or, or_false] <;>
    omega

/-- `find?` returns the element that satisfies the predicate when it is the only one. -/
theorem find?_unique {α : Type} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ l → p a = true → (∀ b ∈ l, p b = true → b = a) → l.find? p = some a
  | [], h, _, _ => by cases h
  | b :: l, hm, hp, hu => by
      by_cases hb : p b = true
      · rw [List.find?_cons_of_pos hb, hu b List.mem_cons_self hb]
      · rw [List.find?_cons_of_neg hb]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hp hb
        · exact find?_unique hm hp fun c hc => hu c (List.mem_cons_of_mem _ hc)

theorem toNat_encode (i : Instr) : (encode i).toNat = encodeNat i :=
  UInt32.toNat_ofNat_of_lt' (encodeNat_lt i)

/-- The decoder reads every encoded instruction back as itself. -/
theorem decode_encode (i : Instr) : decode (encode i) = some i := by
  simp only [decode, toNat_encode]
  exact find?_unique (p := fun c => encodeNat c == encodeNat i) (mem_forms i)
    (beq_iff_eq.mpr rfl) fun b _ hb => encodeNat_injective (beq_iff_eq.mp hb)

/-- Every instruction that the decoder reads from a word is the instruction whose encoding is the
word: the decoder accepts only the words that the encoder writes. -/
theorem decode_sound {w : UInt32} {i : Instr} (h : decode w = some i) : encode i = w := by
  have hf : (forms w.toNat).find? (fun c => encodeNat c == w.toNat) = some i := h
  have hp := List.find?_some hf
  have he : encodeNat i = w.toNat := beq_iff_eq.mp hp
  simp only [encode, he, UInt32.ofNat_toNat]

/-! The forms whose encodings split an immediate, built from the immediate as a number. -/

/-- `SW rs2, v(rs1)`, for `v` from -2048 to 2047. -/
def Instr.swAt (rs2 rs1 : Fin 8) (v : Int) : Instr :=
  let u := (v % 4096).toNat
  .sw rs2 rs1 (field 128 (u / 32)) (field 32 u)

/-- The fields `b12`, `imm6`, `imm4`, and `b11` of a B-type form for the byte offset `off`. -/
def bFields (off : Int) : Fin 2 × Fin 64 × Fin 16 × Fin 2 :=
  let u := (off % 8192).toNat
  (field 2 (u / 4096), field 64 (u / 32), field 16 (u / 2), field 2 (u / 2048))

/-- The B-type form `mk` with the byte offset `off` from the instruction's address, for an even
`off` from -4096 to 4094. -/
def Instr.bTo (mk : Fin 2 → Fin 64 → Fin 16 → Fin 2 → Instr) (off : Int) : Instr :=
  let (b12, imm6, imm4, b11) := bFields off
  mk b12 imm6 imm4 b11

/-- `JAL rd` with the byte offset `off` from the instruction's address, for an even `off` from
-2^20 to 2^20 - 2. -/
def Instr.jalTo (rd : Fin 8) (off : Int) : Instr :=
  let u := (off % 2097152).toNat
  .jal rd (field 2 (u / 1048576)) (field 1024 (u / 2)) (field 2 (u / 2048))
    (field 256 (u / 4096))

/-- The 12-bit field of the immediate `v` from -2048 to 2047. -/
def imm12 (v : Int) : Fin 4096 := field 4096 (v % 4096).toNat

end LeanExe.RV32
