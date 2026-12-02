module

public import LeanExe.RV32.Image
public import LeanExe.RV32.Proof.Memory
public import LeanExe.RV32.Proof.Store

@[expose] public section

/-!
Reset and the image's words for a RISC-V core, after `LeanExe/M7/Proof/Boot.lean`.  A RISC-V core
has no vector table: `Reset org b` states that `b` is a state at the image's entry `org` with an
empty trace and no device read done, every register and every byte of memory arbitrary.
`FileAt code n len org` states that the code map holds from `org` the words of the `len` bytes of
the number `n` that `file_nat%` reads from a file: at `org + 4 j` the word of bytes `4 j` to
`4 j + 3`, the lowest byte at the lowest address, as the processor fetches a word from the
little-endian memory.  `code_of_file` turns the equality of the file's number with the bytes of a
list of words, as `wordBytes` lays them out, into each word at its address, and
`code_of_file_prefix` does the same for the words at the file's start.  `MemAt mem n len org`
states that memory holds the file's bytes from `org`, as it does where a bus maps the flash for
loads, and `load32_memAt` reads a word of the file there.
-/

namespace LeanExe.RV32

open LeanExe.FileNat

variable {code : UInt32 → Option UInt32}

/-- A state at the entry `org` that the processor reaches from reset, with no device access
done. -/
structure Reset (org : UInt32) (b : State) : Prop where
  pc : b.pc = org
  trace : b.trace = []
  reads : b.reads = 0

/-- The word of bytes `j` to `j + 3` of the number `n`, the lowest byte first. -/
def wordAt (n j : Nat) : UInt32 := UInt32.ofNat (n / 256 ^ j % 4294967296)

/-- The code map holds from `org` the words of the `len` bytes of the number `n`. -/
def FileAt (code : UInt32 → Option UInt32) (n len : Nat) (org : UInt32) : Prop :=
  ∀ j, 4 * j + 4 ≤ len → code (org + UInt32.ofNat (4 * j)) = some (wordAt n (4 * j))

theorem natOfBytes_append : ∀ l1 l2 : List UInt8,
    natOfBytes (l1 ++ l2) = natOfBytes l1 + 256 ^ l1.length * natOfBytes l2
  | [], l2 => by simp [natOfBytes]
  | b :: l1, l2 => by
      simp only [List.cons_append, natOfBytes, List.length_cons]
      rw [natOfBytes_append l1 l2, Nat.pow_succ, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc,
        Nat.mul_comm 256 (256 ^ l1.length)]

/-- The four bytes of a word form its number. -/
theorem natOfBytes_wordBytes (w : UInt32) : natOfBytes (wordBytes w) = w.toNat := by
  have hw := toNat_lt32 w
  have e : ∀ k : UInt32, k.toNat < 32 → (w >>> k).toUInt8.toNat = w.toNat / 2 ^ k.toNat % 256 :=
    fun k hk => by
      rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
        Nat.shiftRight_eq_div_pow]
  simp only [wordBytes, natOfBytes]
  rw [e 8 (by decide), e 16 (by decide), e 24 (by decide), UInt32.toNat_toUInt8]
  simp only [show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl, Nat.reducePow]
  omega

theorem length_wordBytes : ∀ ws : List UInt32, (ws.flatMap wordBytes).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
      rw [List.flatMap_cons, List.length_append, length_wordBytes ws, List.length_cons]
      simp only [wordBytes, List.length_cons, List.length_nil]
      omega

/-- Word `k` of the bytes of the words `ws` is `ws[k]`. -/
theorem natOfBytes_words : ∀ (ws : List UInt32) (k : Nat) (hk : k < ws.length),
    natOfBytes (ws.flatMap wordBytes) / 256 ^ (4 * k) % 4294967296 = ws[k].toNat
  | [], _, hk => absurd hk (by simp)
  | w :: ws, 0, _ => by
      have hw := toNat_lt32 w
      rw [List.flatMap_cons, natOfBytes_append, natOfBytes_wordBytes,
        show (wordBytes w).length = 4 from rfl, List.getElem_cons_zero]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reducePow]
      omega
  | w :: ws, k + 1, hk => by
      have hw := toNat_lt32 w
      have ih := natOfBytes_words ws k (by simp at hk; omega)
      rw [List.flatMap_cons, natOfBytes_append, natOfBytes_wordBytes,
        show (wordBytes w).length = 4 from rfl, List.getElem_cons_succ, ← ih,
        show 4 * (k + 1) = 4 + 4 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      simp only [Nat.reducePow]
      omega

/-- The bytes of words form the number whose base-2^32 digits are the words. -/
theorem natOfBytes_flatMap_wordBytes : ∀ ws : List UInt32,
    natOfBytes (ws.flatMap wordBytes) = digitsVal 4294967296 (ws.map UInt32.toNat)
  | [] => rfl
  | w :: ws => by
      rw [List.flatMap_cons, natOfBytes_append, natOfBytes_wordBytes,
        show (wordBytes w).length = 4 from rfl, natOfBytes_flatMap_wordBytes ws, List.map_cons,
        digitsVal]

theorem imageBytes_eq (is : List Instr) : imageBytes is = (is.map encode).flatMap wordBytes := by
  simp only [imageBytes, List.flatMap_map]

/-- The bytes of instructions form the number whose base-2^32 digits are the instructions'
words, which `pairVal` computes in rounds. -/
theorem natOfBytes_imageBytes (is : List Instr) :
    natOfBytes (imageBytes is) = pairVal 64 4294967296 (is.map encodeNat) := by
  rw [imageBytes_eq, natOfBytes_flatMap_wordBytes, pairVal_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact toNat_encode i

/-- A code map that holds the bytes of a file holds the words whose bytes the file holds, each at
its address. -/
theorem code_of_file {ws : List UInt32} {n len : Nat} {org : UInt32}
    (hn : natOfBytes (ws.flatMap wordBytes) = n) (hl : (ws.flatMap wordBytes).length = len)
    (hf : FileAt code n len org) (k : Nat) (hk : k < ws.length) :
    code (org + UInt32.ofNat (4 * k)) = some ws[k] := by
  rw [length_wordBytes] at hl
  rw [hf k (by omega), wordAt, ← hn, natOfBytes_words ws k hk, UInt32.ofNat_toNat]

/-- The number of `l` lies below `256 ^ l.length`. -/
theorem natOfBytes_lt : ∀ l : List UInt8, natOfBytes l < 256 ^ l.length
  | [] => by simp [natOfBytes]
  | b :: l => by
      have hb : b.toNat < 256 := b.toNat_lt
      have ih := natOfBytes_lt l
      simp only [natOfBytes, List.length_cons, Nat.pow_succ]
      have : 256 * natOfBytes l + 256 ≤ 256 ^ l.length * 256 := by
        rw [Nat.mul_comm (256 ^ l.length)]
        exact Nat.mul_le_mul_left 256 ih
      omega

/-- A code map that holds the bytes of a file holds each word of the words with which the file's
bytes start at its address. -/
theorem code_of_file_prefix {ws : List UInt32} {rest : List UInt8} {n len : Nat} {org : UInt32}
    (hn : natOfBytes (ws.flatMap wordBytes ++ rest) = n) (hl : 4 * ws.length ≤ len)
    (hf : FileAt code n len org) (k : Nat) (hk : k < ws.length) :
    code (org + UInt32.ofNat (4 * k)) = some ws[k] := by
  have hA := natOfBytes_words ws k hk
  rw [hf k (by omega), wordAt, ← hn, natOfBytes_append, length_wordBytes]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', ← hA]
  have hX : 256 ^ (4 * ws.length) * natOfBytes rest = 256 ^ (4 * k) *
      (4294967296 * (256 ^ (4 * (ws.length - k - 1)) * natOfBytes rest)) := by
    rw [show 4 * ws.length = 4 * k + 4 + 4 * (ws.length - k - 1) by omega, Nat.pow_add,
      Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc]
  rw [hX, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
  simp only [Nat.reducePow, Nat.mod_mod]

/-- Memory holds from `org` the `len` bytes of the number `n`. -/
def MemAt (mem : UInt32 → UInt8) (n len : Nat) (org : UInt32) : Prop :=
  ∀ k < len, mem (org + UInt32.ofNat k) = byteAt n k

/-- A word of memory that holds a file's bytes is the file's word. -/
theorem load32_memAt {mem : UInt32 → UInt8} {n len : Nat} {org : UInt32}
    (h : MemAt mem n len org) {j : Nat} (hj : j + 4 ≤ len) :
    load32 mem (org + UInt32.ofNat j) = wordAt n j := by
  apply UInt32.toNat_inj.mp
  rw [toNat_load32_of (f := fun k => byteAt n (j + k))
    (fun k hk => by rw [add_ofNat_add]; exact h (j + k) (by omega))]
  simp only [byteAt, wordAt, UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.add_zero, Nat.pow_succ,
    ← Nat.div_div_eq_div_mul]
  simp only [Nat.reducePow] at *
  omega

/-- The word `k` of the words that follow the bytes `head` in a file is that word. -/
theorem wordAt_after {head : List UInt8} {ws : List UInt32} {n : Nat}
    (hn : natOfBytes (head ++ ws.flatMap wordBytes) = n) (k : Nat) (hk : k < ws.length) :
    wordAt n (head.length + 4 * k) = ws[k] := by
  have hlt := natOfBytes_lt head
  rw [wordAt, ← hn, natOfBytes_append, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt,
    Nat.zero_add, natOfBytes_words ws k hk, UInt32.ofNat_toNat]

end LeanExe.RV32
