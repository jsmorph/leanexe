module

public import LeanExe.RV32.Div
public import LeanExe.RV32.Proof.Straight

@[expose] public section

/-!
The theorem of `udivmod64`, after `LeanExe/M7/Proof/Div.lean`: from the routine's entry, with a
nonzero divisor in x5 and x6, the model reaches the return to x1 with the quotient and the
remainder of Lean's `UInt64` division in x3 and x4 and in x5 and x6, keeping x1, x2, the
registers above x7, the device trace, the read count, and every byte outside the 16 bytes below
the frame's base.  `steps_seq` runs straight-line code at a fixed x2 that may write x1, as the
loop does, and `udiv_read` reads the registers and the memory of the state that it gives.  The
tests branch to `low` and `high`, which return the results of `DIVU` and `REMU`, or to `mid` and
`wide`, which store x1, the divisor, and `q1` in the frame (`frameMem`) and leave `r` in x5:x6.
`LoopInv` describes the state at the loop's head with `k` passes left: a remainder `R` below the
divisor `D` in x5:x6, and in x3 the low word's `k` bits not yet taken, `T`, above the quotient's
bits so far, `q`, with `V = (q D + R) 2^k + T`.  `run_pass` keeps it with one pass fewer, and
after the last pass `done` returns with `q1` in x4.  `pair` gives the number of a pair of words,
and `omega` decides the arithmetic over these numbers.  A path takes at most 6 steps through
`low`, 8 through `high`, 750 through `wide`, and 751, the bound `divBound`, through `mid`: 2 for
the tests, 8 for `mid`, 1 for `count`, at most 23 for each of the 32 passes, and 4 for `done`.
-/

namespace LeanExe.RV32

namespace Udiv

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Numbers -/

/-- The number of the pair of words `lo` and `hi`: `hi · 2^32 + lo`. -/
def pair (lo hi : UInt32) : Nat := hi.toNat * 4294967296 + lo.toNat

theorem pair_lt (lo hi : UInt32) : pair lo hi < 18446744073709551616 := by
  have := toNat_lt32 lo
  have := toNat_lt32 hi
  unfold pair
  omega

theorem toNat_hi64 (x : UInt64) :
    (x >>> 32).toUInt32.toNat = x.toNat / 4294967296 % 4294967296 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- A `UInt64` is the number of its low word and its high word. -/
theorem pair_toUInt32 (x : UInt64) : pair x.toUInt32 (x >>> 32).toUInt32 = x.toNat := by
  have : x.toNat < 18446744073709551616 := x.toNat_lt_size
  rw [pair, toNat_hi64, UInt64.toNat_toUInt32]
  simp only [Nat.reducePow]
  omega

/-- The words of a pair whose number is that of a `UInt64` are its low and high words. -/
theorem eq_of_pair {lo hi : UInt32} {x : UInt64} (h : pair lo hi = x.toNat) :
    lo = x.toUInt32 ∧ hi = (x >>> 32).toUInt32 := by
  have := toNat_lt32 lo
  have := toNat_lt32 hi
  unfold pair at h
  constructor <;> apply UInt32.toNat_inj.mp
  · rw [UInt64.toNat_toUInt32]; simp only [Nat.reducePow]; omega
  · rw [toNat_hi64]; omega

theorem div_mod_eq {n d q r : Nat} (h : n = q * d + r) (hr : r < d) : n / d = q ∧ n % d = r := by
  have hd : 0 < d := by omega
  constructor
  · rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The quotient and the remainder by a divisor whose low word is 0. -/
theorem div_high {n0 n1 d1 : Nat} (hn0 : n0 < 4294967296) (hd : 0 < d1) :
    (n1 * 4294967296 + n0) / (d1 * 4294967296) = n1 / d1 ∧
      (n1 * 4294967296 + n0) % (d1 * 4294967296) = n1 % d1 * 4294967296 + n0 := by
  apply div_mod_eq
  · have h := Nat.div_add_mod' n1 d1
    have e : n1 / d1 * (d1 * 4294967296) = n1 / d1 * d1 * 4294967296 := by
      rw [Nat.mul_assoc]
    rw [e]
    generalize n1 / d1 * d1 = p at *
    omega
  · have := Nat.mod_lt n1 hd
    omega

theorem pos_of_mul_eq {p S : Nat} (h : p * S = 2147483648) : 0 < p :=
  Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at h; exact absurd h (by decide)

/-- With `p · S = 2^31`, `T < 2p`, and `q < S`, the top bit of the word `T · S + q` is `T / p`,
and the bits below it are `(T % p) · S + q`. -/
theorem split_bits {T q p S : Nat} (hpS : p * S = 2147483648) (hT : T < 2 * p) (hq : q < S) :
    (T * S + q) / 2147483648 = T / p ∧ (T * S + q) % 2147483648 = T % p * S + q := by
  have hp := pos_of_mul_eq hpS
  have hc : T / p < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hT)
  have hm : T % p < p := Nat.mod_lt T hp
  have e1 : T * S = T / p * 2147483648 + T % p * S := by
    rw [← hpS, ← Nat.mul_assoc, Nat.mul_comm (T / p) p, ← Nat.add_mul, Nat.div_add_mod]
  have hA : T % p * S + S ≤ 2147483648 := by
    rw [← hpS, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right S hm
  rw [e1]
  generalize T / p = c at *
  generalize T % p * S = A at *
  constructor <;> omega

/-- `V = M · 2p + T` is `(2M + T / p) · p + T % p`: a pass takes the top bit of `T` into the
remainder. -/
theorem split_val {V M T p : Nat} (hV : V = M * (2 * p) + T) :
    V = (2 * M + T / p) * p + T % p := by
  have e1 : M * (2 * p) = 2 * (M * p) := Nat.mul_left_comm M 2 p
  have e2 : (2 * M + T / p) * p = 2 * (M * p) + T / p * p := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have e3 := Nat.div_add_mod T p
  rw [e2, Nat.mul_comm (T / p) p]
  rw [e1] at hV
  generalize M * p = W at *
  generalize p * (T / p) = C at *
  omega

/-- A pass keeps `V = (q D + R) · 2^(j+1) + T` with `R < D` as `V = (q' D + R') · 2^j + T % p`
with `R' < D`: with the top bit `c` of `T`, `q'` is `2q + 1` and `R'` is `2R + c - D` when `D` is at
most `2R + c`, and `q'` is `2q` and `R'` is `2R + c` otherwise. -/
theorem pass_val {V D R q T p : Nat} (hT : T < 2 * p) (hR : R < D)
    (hV : V = (q * D + R) * (2 * p) + T) :
    (D ≤ 2 * R + T / p →
      V = ((2 * q + 1) * D + (2 * R + T / p - D)) * p + T % p ∧ 2 * R + T / p - D < D) ∧
    (¬ D ≤ 2 * R + T / p → V = (2 * q * D + (2 * R + T / p)) * p + T % p ∧ 2 * R + T / p < D) := by
  have hV' := split_val hV
  have hc : T / p < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hT)
  have e1 : (2 * q + 1) * D = 2 * (q * D) + D := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have e2 : 2 * q * D = 2 * (q * D) := Nat.mul_assoc 2 q D
  constructor
  · intro h
    have e : (2 * q + 1) * D + (2 * R + T / p - D) = 2 * (q * D + R) + T / p := by
      rw [e1]
      generalize q * D = A
      omega
    exact ⟨by rw [e]; exact hV', by omega⟩
  · intro h
    have e : 2 * q * D + (2 * R + T / p) = 2 * (q * D + R) + T / p := by
      rw [e2]
      generalize q * D = A
      omega
    exact ⟨by rw [e]; exact hV', by omega⟩

theorem pow_split {j : Nat} (hj : j ≤ 31) :
    2 ^ j * 2 ^ (31 - j) = 2147483648 ∧ 2 ^ (32 - j) = 2 * 2 ^ (31 - j) ∧
      2 ^ (j + 1) = 2 * 2 ^ j ∧ 32 - (j + 1) = 31 - j := by
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
  · rw [show 32 - j = 31 - j + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  · rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Words -/

theorem toNat_shr31 (x : UInt32) : (x >>> 31).toNat = x.toNat / 2147483648 := by
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_shl1 (x : UInt32) : (x <<< 1).toNat = x.toNat * 2 % 4294967296 := by
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

/-- The number of a word shifted left by 1 with a bit put in bit 0. -/
theorem toNat_shl1_or (x y : UInt32) (hy : y.toNat < 2) :
    ((x <<< 1) ||| y).toNat = x.toNat * 2 % 4294967296 + y.toNat := by
  have e : x.toNat * 2 % 4294967296 = x.toNat % 2147483648 * 2 ^ 1 := by
    rw [Nat.pow_one]
    omega
  rw [UInt32.toNat_or, toNat_shl1, e, Nat.or_comm, or_add_shift (by rw [Nat.pow_one]; exact hy)]
  exact Nat.add_comm _ _

theorem toNat_shr31_lt (x : UInt32) : (x >>> 31).toNat < 2 := by
  rw [toNat_shr31]
  have := toNat_lt32 x
  omega

/-- The difference of pairs, the low words' borrow taken from the high words. -/
theorem pair_sub (a0 a1 b0 b1 : UInt32) :
    pair (a0 - b0) (a1 - flag (decide (a0 < b0)) - b1) =
      (pair a0 a1 + 18446744073709551616 - pair b0 b1) % 18446744073709551616 := by
  have h0 := toNat_lt32 a0
  have h1 := toNat_lt32 a1
  have h2 := toNat_lt32 b0
  have h3 := toNat_lt32 b1
  have hf : (flag (decide (a0 < b0))).toNat = if a0.toNat < b0.toNat then 1 else 0 := by
    by_cases h : a0 < b0
    · have h' : a0.toNat < b0.toNat := UInt32.lt_iff_toNat_lt.mp h
      simp [flag, h, h']
    · have h' : ¬ a0.toNat < b0.toNat := fun e => h (UInt32.lt_iff_toNat_lt.mpr e)
      simp [flag, h, h']
  unfold pair
  simp only [UInt32.toNat_sub, hf, Nat.reducePow]
  split <;> omega

theorem and_mul_two_pow (x c k : Nat) : x &&& c * 2 ^ k = (x / 2 ^ k &&& c) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · simp only [decide_eq_true h, Bool.true_and, Nat.sub_add_cancel h]
  · simp only [decide_eq_false h, Bool.false_and, Bool.and_false]

/-- `JALR`'s mask leaves a target that is a multiple of 4. -/
theorem mask_ret {x : UInt32} (h : x % 4 = 0) : x &&& 0xFFFFFFFE = x := by
  apply UInt32.toNat_inj.mp
  have hx := toNat_lt32 x
  have h4 : x.toNat % 4 = 0 := by
    have := congrArg UInt32.toNat h
    simpa [UInt32.toNat_mod] using this
  rw [UInt32.toNat_and, show (0xFFFFFFFE : UInt32).toNat = (2 ^ 31 - 1) * 2 ^ 1 from rfl,
    and_mul_two_pow, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]
  omega

/-! ## Immediates and addresses -/

theorem sext_imm12 {v : Int} (h1 : -2048 ≤ v) (h2 : v < 2048) :
    sext 12 (imm12 v).val = UInt32.ofInt v := by
  have e : (imm12 v).val = (v % 4096).toNat % 4096 := rfl
  unfold sext
  rw [e]
  apply UInt32.toNat_inj.mp
  rw [toNat_ofInt32]
  split
  · rename_i h
    rw [UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega
  · rename_i h
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega

/-- x2 plus the immediate of the frame's offset `o` is x2 less the bias plus `o`. -/
theorem add_off {b o : Nat} (hb : b ≤ 2048) (ho : o < 16) (x : UInt32) :
    x + sext 12 (off b o).val = x - UInt32.ofNat b + UInt32.ofNat o := by
  rw [off, sext_imm12 (by omega) (by omega)]
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  simp only [UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_ofNat', toNat_ofInt32,
    Nat.reducePow]
  omega

theorem sw_imm (imm : Fin 4096) :
    sext 12 ((field 128 (imm.val / 32)).val * 32 + (field 32 imm.val).val) = sext 12 imm.val := by
  have e1 : (field 128 (imm.val / 32)).val = imm.val / 32 % 128 := rfl
  have e2 : (field 32 imm.val).val = imm.val % 32 := rfl
  rw [e1, e2, show imm.val / 32 % 128 * 32 + imm.val % 32 = imm.val by omega]

/-- The 16 bytes of the routine's frame from `fb`: `Ram` at a multiple of 4. -/
structure FrameRam (P : Platform) (fb : UInt32) : Prop where
  aligned : fb % 4 = 0
  ram : ∀ j < 16, Ram P (fb + UInt32.ofNat j)

theorem FrameRam.word {fb x2 : UInt32} {b o : Nat} (F : FrameRam P fb)
    (hfb : x2 - UInt32.ofNat b = fb) (hb : b ≤ 2048) (ho : o + 4 ≤ 16) (h4 : o % 4 = 0) :
    WordOk P (x2 + sext 12 (off b o).val) := by
  rw [add_off hb (by omega), hfb]
  exact wordOk_of_ram F.ram F.aligned h4 ho

/-! ## Straight-line code -/

/-- x2 keeps its value and the registers above x7, the device trace, and the read count keep
theirs. -/
structure Same (s t : State) : Prop where
  sp : t.sp = s.sp
  high : ∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i
  trace : t.trace = s.trace
  reads : t.reads = s.reads

theorem Same.refl (s : State) : Same s s := ⟨rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Same.trans {s t u : State} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.sp.trans h1.sp, fun i hi => (h2.high i hi).trans (h1.high i hi), h2.trace.trans h1.trace,
    h2.reads.trans h1.reads⟩

theorem Same.setX {s t : State} (h : Same s t) {r : Fin 8} (v : UInt32) (h2 : r.val ≠ 2) :
    Same s (t.setX r v) :=
  ⟨by rw [← h.sp]; exact t.setX_regs_ne r v 1 (by simp; omega),
    fun i hi => by rw [t.setX_regs_ne r v i (by have := r.isLt; omega)]; exact h.high i hi,
    by rw [t.setX_trace]; exact h.trace, by rw [t.setX_reads]; exact h.reads⟩

theorem Same.withPc {s t : State} (h : Same s t) (p : UInt32) : Same s { t with pc := p } :=
  ⟨h.sp, h.high, h.trace, h.reads⟩

theorem Same.withMem {s t : State} (h : Same s t) (m : UInt32 → UInt8) (p : UInt32) :
    Same s { t with mem := m, pc := p } :=
  ⟨h.sp, h.high, h.trace, h.reads⟩

/-- The forms of straight-line code at a fixed x2: the register forms and the loads and stores
relative to x2, none of which writes x2. -/
def seqForm (i : Instr) : Bool :=
  (match i with
    | .lw _ n _ | .sw _ n _ _ => n.val == 2
    | i => i.regForm) &&
  match i.dest with
  | some d => d.val != 2
  | none => true

/-- The instructions `is` are straight-line code at a fixed x2 whose loads and stores address
words that pass the checks at `x2` plus their immediates. -/
def SeqOk (P : Platform) (x2 : UInt32) (is : List Instr) : Prop :=
  ∀ i ∈ is, seqForm i = true ∧ ∀ o, i.slotImm = some o → WordOk P (x2 + o)

theorem seqOk_regs {x2 : UInt32} {is : List Instr}
    (h : is.all (fun i => seqForm i && i.slotImm.isNone) = true) : SeqOk P x2 is := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact ⟨this.1, fun o ho => by rw [this.2] at ho; cases ho⟩

theorem seqOk_nil {x2 : UInt32} : SeqOk P x2 [] := fun _ h => by cases h

theorem seqOk_cons {x2 : UInt32} {i : Instr} {is : List Instr} (h1 : seqForm i = true)
    (h2 : ∀ o, i.slotImm = some o → WordOk P (x2 + o)) (h : SeqOk P x2 is) :
    SeqOk P x2 (i :: is) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact ⟨h1, h2⟩
  · exact h j hj

theorem noImm {x2 : UInt32} {i : Instr} (h : i.slotImm = none) :
    ∀ o, i.slotImm = some o → WordOk P (x2 + o) := fun o ho => by rw [h] at ho; cases ho

theorem frameImm {fb x2 : UInt32} {b o : Nat} {i : Instr} (F : FrameRam P fb)
    (hfb : x2 - UInt32.ofNat b = fb) (hb : b ≤ 2048) (ho : o + 4 ≤ 16) (h4 : o % 4 = 0)
    (hi : i.slotImm = some (sext 12 (off b o).val)) :
    ∀ o', i.slotImm = some o' → WordOk P (x2 + o') := by
  intro o' h
  rw [hi] at h
  cases h
  exact F.word hfb hb ho h4

theorem slotImm_lw (d r : Fin 8) (imm : Fin 4096) :
    (Instr.lw d r imm).slotImm = some (sext 12 imm.val) := rfl

theorem slotImm_swImm (d r : Fin 8) (imm : Fin 4096) :
    (swImm d r imm).slotImm = some (sext 12 imm.val) := by
  show some (sext 12 ((field 128 (imm.val / 32)).val * 32 + (field 32 imm.val).val)) = _
  rw [sw_imm]

/-- A step of straight-line code whose load or store passes the checks is the model's execution
of it, and it keeps what `Same` names. -/
theorem exec_seqStep {i : Instr} {s : State} (hf : seqForm i = true)
    (hw : ∀ o, i.slotImm = some o → WordOk P (s.sp + o)) :
    exec P σ i s = some (slotStep P σ i s) ∧ Same s (slotStep P σ i s) ∧
      (slotStep P σ i s).pc = s.pc + 4 := by
  cases i
  case lw t n imm =>
    have hn : n = 2 := by simp [seqForm, Instr.dest] at hf; exact Fin.ext hf.1
    subst hn
    obtain ⟨h4, hd, hm⟩ := hw _ rfl
    have ht : t.val ≠ 2 := by simp [seqForm, Instr.dest] at hf; omega
    refine ⟨?_, ((Same.refl s).setX _ ht).withPc _, rfl⟩
    simp only [exec, loadWord, ← sp_eq_x2, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, Option.map_some, slotStep]
  case sw t n imm7 imm5 =>
    have hn : n = 2 := by simp [seqForm, Instr.dest] at hf; exact Fin.ext hf
    subst hn
    obtain ⟨h4, hd, hm⟩ := hw _ rfl
    refine ⟨?_, (Same.refl s).withMem
      (store32 s.mem (s.sp + sext 12 (imm7.val * 32 + imm5.val)) (s.x t)) (s.pc + 4), rfl⟩
    simp only [exec, storeWord, ← sp_eq_x2, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, Option.map_some, slotStep]
  all_goals first
    | (simp [seqForm, Instr.regForm] at hf; done)
    | (rename_i d _ _
       have hd : d.val ≠ 2 := by simp [seqForm, Instr.dest] at hf; omega
       exact ⟨by simp [slotStep, exec], ((Same.refl s).setX _ hd).withPc _, rfl⟩)
    | (rename_i d _
       have hd : d.val ≠ 2 := by simp [seqForm, Instr.dest] at hf; omega
       exact ⟨by simp [slotStep, exec], ((Same.refl s).setX _ hd).withPc _, rfl⟩)

/-- Placed straight-line code whose loads and stores pass the checks takes the model, in one step
for each instruction, to the state that `slotRun` gives, at the address after the code, keeping
what `Same` names. -/
theorem steps_seq {is : List Instr} {s : State} (hok : SeqOk P s.sp is)
    (hc : CodeAt code s.pc is) :
    Steps P σ code is.length s (slotRun P σ is s) ∧
      (slotRun P σ is s).pc = s.pc + UInt32.ofNat (4 * is.length) ∧ Same s (slotRun P σ is s) := by
  induction is generalizing s with
  | nil => exact ⟨.refl _, by rw [slotRun_nil]; simp, Same.refl _⟩
  | cons i is ih =>
      obtain ⟨hf, hw⟩ := hok i List.mem_cons_self
      obtain ⟨he, hk, hpc⟩ := exec_seqStep (P := P) (σ := σ) hf hw
      have hok' : SeqOk P (slotStep P σ i s).sp is := by
        rw [hk.sp]; exact fun j hj => hok j (List.mem_cons_of_mem _ hj)
      obtain ⟨hci, hcs⟩ := CodeAt.cons.mp hc
      rw [← hpc] at hcs
      obtain ⟨r, p, k⟩ := ih hok' hcs
      rw [slotRun_cons]
      refine ⟨steps_exec hci he r, ?_, hk.trans k⟩
      rw [p, hpc, List.length_cons, add4_after]

/-! ## Reading the state after straight-line code -/

theorem slotStep_divu (d r1 r2 : Fin 8) (s : State) : slotStep P σ (.divu d r1 r2) s =
    { s.setX d (if s.x r2 = 0 then 0xFFFFFFFF else s.x r1 / s.x r2) with pc := s.pc + 4 } := rfl

theorem slotStep_remu (d r1 r2 : Fin 8) (s : State) : slotStep P σ (.remu d r1 r2) s =
    { s.setX d (if s.x r2 = 0 then s.x r1 else s.x r1 % s.x r2) with pc := s.pc + 4 } := rfl

theorem slotStep_addi (d r : Fin 8) (imm : Fin 4096) (s : State) : slotStep P σ (.addi d r imm) s =
    { s.setX d (s.x r + sext 12 imm.val) with pc := s.pc + 4 } := rfl

theorem slotStep_ori (d r : Fin 8) (imm : Fin 4096) (s : State) : slotStep P σ (.ori d r imm) s =
    { s.setX d (s.x r ||| sext 12 imm.val) with pc := s.pc + 4 } := rfl

theorem slotStep_srli (d r : Fin 8) (k : Fin 32) (s : State) : slotStep P σ (.srli d r k) s =
    { s.setX d (s.x r >>> UInt32.ofNat k.val) with pc := s.pc + 4 } := rfl

theorem slotStep_slli (d r : Fin 8) (k : Fin 32) (s : State) : slotStep P σ (.slli d r k) s =
    { s.setX d (s.x r <<< UInt32.ofNat k.val) with pc := s.pc + 4 } := rfl

theorem slotStep_or (d r1 r2 : Fin 8) (s : State) : slotStep P σ (.or d r1 r2) s =
    { s.setX d (s.x r1 ||| s.x r2) with pc := s.pc + 4 } := rfl

theorem slotStep_sub (d r1 r2 : Fin 8) (s : State) : slotStep P σ (.sub d r1 r2) s =
    { s.setX d (s.x r1 - s.x r2) with pc := s.pc + 4 } := rfl

theorem slotStep_sltu (d r1 r2 : Fin 8) (s : State) : slotStep P σ (.sltu d r1 r2) s =
    { s.setX d (flag (decide (s.x r1 < s.x r2))) with pc := s.pc + 4 } := rfl

theorem slotStep_lw (d r : Fin 8) (imm : Fin 4096) (s : State) : slotStep P σ (.lw d r imm) s =
    { s.setX d (load32 s.mem (s.sp + sext 12 imm.val)) with pc := s.pc + 4 } := rfl

theorem slotStep_swImm (d r : Fin 8) (imm : Fin 4096) (s : State) :
    slotStep P σ (swImm d r imm) s =
      { s with mem := store32 s.mem (s.sp + sext 12 imm.val) (s.x d), pc := s.pc + 4 } := by
  show { s with
    mem := store32 s.mem (s.sp + sext 12 ((field 128 (imm.val / 32)).val * 32 +
      (field 32 imm.val).val)) (s.x d)
    pc := s.pc + 4 } = _
  rw [sw_imm]

theorem x_withPc (t : State) (p : UInt32) (r : Fin 8) : ({ t with pc := p } : State).x r = t.x r :=
  rfl

theorem x_withMemPc (t : State) (m : UInt32 → UInt8) (p : UInt32) (r : Fin 8) :
    ({ t with mem := m, pc := p } : State).x r = t.x r := rfl

theorem sp_withPc (t : State) (p : UInt32) : ({ t with pc := p } : State).sp = t.sp := rfl

theorem sp_withMemPc (t : State) (m : UInt32 → UInt8) (p : UInt32) :
    ({ t with mem := m, pc := p } : State).sp = t.sp := rfl

theorem base_withPc (t : State) (p : UInt32) (b : Nat) :
    ({ t with pc := p } : State).base b = t.base b := rfl

theorem sp_setX (t : State) (r : Fin 8) (v : UInt32) (h : r.val ≠ 2) : (t.setX r v).sp = t.sp :=
  t.setX_regs_ne r v 1 (by simp; omega)

theorem sp_setX2 (t : State) (v : UInt32) : (t.setX 2 v).sp = v := rfl

theorem setX_zero (t : State) (v : UInt32) : t.setX 0 v = t := rfl

/-- Reads the registers, x2, and the memory of the state that `slotRun` gives. -/
macro "udiv_read" : tactic =>
  `(tactic| simp (disch := decide) only [slotRun_cons, slotRun_nil, slotStep_divu, slotStep_remu,
    slotStep_addi, slotStep_ori, slotStep_srli, slotStep_slli, slotStep_or, slotStep_sub,
    slotStep_sltu, slotStep_lw, slotStep_swImm, x_withPc, x_withMemPc, sp_withPc, sp_withMemPc,
    State.x_setX_same, State.x_setX_ne, sp_setX, State.setX_mem, State.x_zero])

/-! ## Branches and jumps -/

theorem steps_bne_taken {s : State} {r1 r2 : Fin 8} {off : Int} {target : UInt32}
    (hc : CodeAt code s.pc [Instr.bTo (.bne r1 r2) off]) (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (ht : s.pc + UInt32.ofInt off = target) (h4 : target % 4 = 0)
    (hne : s.x r1 ≠ s.x r2) : Steps P σ code 1 s { s with pc := target } := by
  obtain ⟨b12, imm6, imm4, b11, hi, ho⟩ := bTo_fields (.bne r1 r2) he hlo hhi
  rw [hi] at hc
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, ho, ht, ne_eq, hne, not_false_eq_true, ↓reduceIte, jump, h4]

theorem steps_bne_not {s : State} {r1 r2 : Fin 8} {off : Int}
    (hc : CodeAt code s.pc [Instr.bTo (.bne r1 r2) off]) (heq : s.x r1 = s.x r2) :
    Steps P σ code 1 s { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, hi⟩ : ∃ b12 imm6 imm4 b11,
      Instr.bTo (.bne r1 r2) off = .bne r1 r2 b12 imm6 imm4 b11 := ⟨_, _, _, _, rfl⟩
  rw [hi] at hc
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, heq, ne_eq, not_true_eq_false, ↓reduceIte]

theorem steps_bltu_taken {s : State} {r1 r2 : Fin 8} {off : Int} {target : UInt32}
    (hc : CodeAt code s.pc [Instr.bTo (.bltu r1 r2) off]) (he : off % 2 = 0) (hlo : -4096 ≤ off)
    (hhi : off < 4096) (ht : s.pc + UInt32.ofInt off = target) (h4 : target % 4 = 0)
    (hlt : s.x r1 < s.x r2) : Steps P σ code 1 s { s with pc := target } := by
  obtain ⟨b12, imm6, imm4, b11, hi, ho⟩ := bTo_fields (.bltu r1 r2) he hlo hhi
  rw [hi] at hc
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, ho, ht, hlt, ↓reduceIte, jump, h4]

theorem steps_bltu_not {s : State} {r1 r2 : Fin 8} {off : Int}
    (hc : CodeAt code s.pc [Instr.bTo (.bltu r1 r2) off]) (hge : ¬ s.x r1 < s.x r2) :
    Steps P σ code 1 s { s with pc := s.pc + 4 } := by
  obtain ⟨b12, imm6, imm4, b11, hi⟩ : ∃ b12 imm6 imm4 b11,
      Instr.bTo (.bltu r1 r2) off = .bltu r1 r2 b12 imm6 imm4 b11 := ⟨_, _, _, _, rfl⟩
  rw [hi] at hc
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, hge, ↓reduceIte]

theorem steps_jal {s : State} {off : Int} {target : UInt32}
    (hc : CodeAt code s.pc [Instr.jalTo 0 off]) (he : off % 2 = 0) (hlo : -1048576 ≤ off)
    (hhi : off < 1048576) (ht : s.pc + UInt32.ofInt off = target) (h4 : target % 4 = 0) :
    Steps P σ code 1 s { s with pc := target } := by
  obtain ⟨b20, imm10, b11, imm8, hi, ho⟩ := jalTo_fields 0 he hlo hhi
  rw [hi] at hc
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, setX_zero, ho, ht, jump, h4, ↓reduceIte]

theorem steps_ret {s : State} (hc : CodeAt code s.pc [.jalr 0 ra 0]) (h4 : s.ra % 4 = 0) :
    Steps P σ code 1 s { s with pc := s.ra } := by
  refine steps_exec hc ?_ (.refl _)
  have hz : sext 12 (0 : Fin 4096).val = 0 := rfl
  have hm : (s.x ra + sext 12 (0 : Fin 4096).val) &&& 0xFFFFFFFE = s.ra := by
    rw [hz, UInt32.add_zero]
    exact mask_ret h4
  simp only [exec, setX_zero, hm, jump, h4, ↓reduceIte]

theorem steps_lw {s : State} {d : Fin 8} {imm : Fin 4096} (hc : CodeAt code s.pc [.lw d 2 imm])
    (hw : WordOk P (s.sp + sext 12 imm.val)) :
    Steps P σ code 1 s
      { s.setX d (load32 s.mem (s.sp + sext 12 imm.val)) with pc := s.pc + 4 } := by
  obtain ⟨h4, hd, hm⟩ := hw
  refine steps_exec hc ?_ (.refl _)
  simp only [exec, loadWord, ← sp_eq_x2, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
    Bool.false_eq_true, Option.map_some]

/-- Proves an equation of addresses of the forms `a + k` and `a + UInt32.ofInt k`. -/
macro "udiv_pc_eq" : tactic =>
  `(tactic| (apply UInt32.toNat_inj.mp
             simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat, toNat_ofInt32,
               Nat.reducePow, Int.reduceMod, Int.reduceToNat, Int.reduceNeg, List.length_cons,
               List.length_nil] <;>
             omega))


/-! ## Single steps -/

theorem Same.base {s t : State} (h : Same s t) (b : Nat) : t.base b = s.base b := by
  unfold State.base
  rw [h.sp]

/-- `t` keeps the memory of `s`, what `Same` names, and every register of x1 to x7 but `d`. -/
structure Upd (s t : State) (d : Fin 8) : Prop where
  mem : t.mem = s.mem
  same : Same s t
  x : ∀ e : Fin 8, e ≠ d → t.x e = s.x e

theorem Upd.trans {s t u : State} {d : Fin 8} (h1 : Upd s t d) (h2 : Upd t u d) : Upd s u d :=
  ⟨h2.mem.trans h1.mem, h1.same.trans h2.same, fun e he => (h2.x e he).trans (h1.x e he)⟩

theorem Upd.withPc (s : State) (d : Fin 8) (p : UInt32) : Upd s { s with pc := p } d :=
  ⟨rfl, (Same.refl s).withPc p, fun _ _ => rfl⟩

theorem Upd.setX (s : State) {d : Fin 8} (v p : UInt32) (h2 : d.val ≠ 2) :
    Upd s { s.setX d v with pc := p } d :=
  ⟨s.setX_mem d v, ((Same.refl s).setX v h2).withPc p,
    fun e he => by rw [x_withPc, State.x_setX_ne _ _ he]⟩

/-- A register instruction that writes `d` with `v`. -/
theorem steps_reg {s : State} {i : Instr} {d : Fin 8} {v : UInt32} (hc : CodeAt code s.pc [i])
    (he : exec P σ i s = some { s.setX d v with pc := s.pc + 4 }) (hd0 : d.val ≠ 0)
    (hd2 : d.val ≠ 2) : ∃ t, Steps P σ code 1 s t ∧ t.pc = s.pc + 4 ∧ Upd s t d ∧ t.x d = v :=
  ⟨_, steps_exec hc he (.refl _), rfl, Upd.setX s v _ hd2,
    by rw [x_withPc, State.x_setX_same _ _ _ hd0]⟩

/-- `LW d` of the frame's word at offset `o`. -/
theorem steps_lwf {s : State} {d : Fin 8} {b o : Nat} {fb v : UInt32}
    (hc : CodeAt code s.pc [.lw d 2 (off b o)]) (F : FrameRam P fb) (hfb : s.base b = fb)
    (hb : b ≤ 2048) (ho : o + 4 ≤ 16) (h4 : o % 4 = 0)
    (hv : load32 s.mem (fb + UInt32.ofNat o) = v) (hd0 : d.val ≠ 0) (hd2 : d.val ≠ 2) :
    ∃ t, Steps P σ code 1 s t ∧ t.pc = s.pc + 4 ∧ Upd s t d ∧ t.x d = v := by
  have ha : s.sp + sext 12 (off b o).val = fb + UInt32.ofNat o := by
    rw [add_off hb (by omega), ← hfb]
    rfl
  refine ⟨_, steps_lw hc (by rw [ha]; exact wordOk_of_ram F.ram F.aligned h4 ho), rfl,
    Upd.setX s _ _ hd2, ?_⟩
  rw [x_withPc, State.x_setX_same _ _ _ hd0, ha, hv]

theorem split_at {a : UInt32} {l1 l2 : List Instr} {n : Nat} (h : CodeAt code a (l1 ++ l2))
    (hn : 4 * l1.length = n) : CodeAt code a l1 ∧ CodeAt code (a + UInt32.ofNat n) l2 := by
  rw [← hn]
  exact CodeAt.append.mp h

/-! ## Comparisons of pairs -/

theorem pair_lt_hi (a0 b0 : UInt32) {a1 b1 : UInt32} (h : a1 < b1) : pair a0 a1 < pair b0 b1 := by
  have := UInt32.lt_iff_toNat_lt.mp h
  have := toNat_lt32 a0
  unfold pair
  omega

theorem pair_lt_lo {a0 a1 b0 b1 : UInt32} (h1 : a1 = b1) (h : a0 < b0) :
    pair a0 a1 < pair b0 b1 := by
  have := UInt32.lt_iff_toNat_lt.mp h
  unfold pair
  rw [h1]
  omega

theorem pair_ge_hi (a0 b0 : UInt32) {a1 b1 : UInt32} (h : ¬ a1 < b1) (h' : a1 ≠ b1) :
    pair b0 b1 ≤ pair a0 a1 := by
  have h1 : ¬ a1.toNat < b1.toNat := fun e => h (UInt32.lt_iff_toNat_lt.mpr e)
  have h2 : a1.toNat ≠ b1.toNat := fun e => h' (UInt32.toNat_inj.mp e)
  have := toNat_lt32 b0
  unfold pair
  omega

theorem pair_ge_lo {a0 a1 b0 b1 : UInt32} (h1 : a1 = b1) (h : ¬ a0 < b0) :
    pair b0 b1 ≤ pair a0 a1 := by
  have h2 : ¬ a0.toNat < b0.toNat := fun e => h (UInt32.lt_iff_toNat_lt.mpr e)
  unfold pair
  rw [h1]
  omega

/-! ## The pass -/

/-- The shifts of a pass. -/
def shifts : List Instr :=
  [.srli 7 6 31, .slli 6 6 1, .srli 1 5 31, .or 6 6 1, .slli 5 5 1, .srli 1 3 31, .or 5 5 1,
    .slli 3 3 1]

/-- The comparison of a pass. -/
def cmp (b : Nat) : List Instr :=
  [Instr.bTo (.bne 7 0) 24, .lw 7 sp (off b 4), Instr.bTo (.bltu 6 7) 44, Instr.bTo (.bne 6 7) 12,
    .lw 7 sp (off b 0), Instr.bTo (.bltu 5 7) 32]

theorem pass_eq (b : Nat) : pass b = shifts ++ cmp b := rfl

/-- The shifts move `r` in x5:x6 and x3 left by 1, with the bit shifted out of `r` in x7. -/
theorem run_shift {t : State} (hc : CodeAt code t.pc shifts) :
    ∃ u, Steps P σ code 8 t u ∧ u.pc = t.pc + UInt32.ofNat 32 ∧ Same t u ∧ u.mem = t.mem ∧
      u.x 3 = t.x 3 <<< 1 ∧ u.x 4 = t.x 4 ∧ u.x 5 = (t.x 5 <<< 1 ||| t.x 3 >>> 31) ∧
      u.x 6 = (t.x 6 <<< 1 ||| t.x 5 >>> 31) ∧ u.x 7 = t.x 6 >>> 31 := by
  obtain ⟨r, p, k⟩ := steps_seq (P := P) (σ := σ) (seqOk_regs (x2 := t.sp) rfl) hc
  refine ⟨_, r, p, k, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [shifts]; udiv_read) <;> rfl

/-- The comparison branches to `sub`, 24 bytes on, when x7 is set or `r` in x5:x6 is at least the
divisor in the frame, and to `next`, 52 bytes on, otherwise, changing only x7. -/
theorem run_cmp {u : State} {b : Nat} {fb d0 d1 : UInt32} (hc : CodeAt code u.pc (cmp b))
    (hb : b ≤ 2048) (F : FrameRam P fb) (hfb : u.base b = fb)
    (hd0 : load32 u.mem (fb + UInt32.ofNat 0) = d0) (hd1 : load32 u.mem (fb + UInt32.ofNat 4) = d1)
    (h4 : u.pc % 4 = 0) :
    ∃ w, Steps P σ code 6 u w ∧ Upd u w 7 ∧
      (u.x 7 ≠ 0 ∨ pair d0 d1 ≤ pair (u.x 5) (u.x 6) → w.pc = u.pc + UInt32.ofNat 24) ∧
      (¬ (u.x 7 ≠ 0 ∨ pair d0 d1 ≤ pair (u.x 5) (u.x 6)) → w.pc = u.pc + UInt32.ofNat 52) := by
  obtain ⟨c0, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c1, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c2, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c3, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c4, c5⟩ := CodeAt.cons.mp hc
  have t24 : (u.pc + UInt32.ofNat 24) % 4 = 0 := mod4_add h4 (by decide)
  have t52 : (u.pc + UInt32.ofNat 52) % 4 = 0 := mod4_add h4 (by decide)
  by_cases h7 : u.x 7 = 0
  case neg =>
    exact ⟨_, (steps_bne_taken c0 (by decide) (by decide) (by decide) (by udiv_pc_eq) t24
      (by rw [State.x_zero]; exact h7)).mono (by decide), Upd.withPc u 7 _, fun _ => rfl,
      fun h => absurd (Or.inl h7) h⟩
  obtain ⟨u1, r0, p1, m1⟩ : ∃ u1, Steps P σ code 1 u u1 ∧ u1.pc = u.pc + 4 ∧ Upd u u1 7 :=
    ⟨_, steps_bne_not c0 (show u.x 7 = u.x 0 by rw [h7]; rfl), rfl, Upd.withPc u 7 _⟩
  rw [← p1] at c1
  obtain ⟨u2, r1, p2, m2, x2⟩ := steps_lwf (P := P) (σ := σ) (v := d1) c1 F
    (by rw [m1.same.base]; exact hfb) hb (by decide) (by decide) (by rw [m1.mem]; exact hd1)
    (by decide) (by decide)
  rw [show u.pc + 4 + 4 = u2.pc by rw [p2, p1]] at c2
  have e6 : u2.x 6 = u.x 6 := by rw [m2.x 6 (by decide), m1.x 6 (by decide)]
  by_cases h67 : u.x 6 < d1
  · refine ⟨_, ((r0.trans r1).trans (steps_bltu_taken c2 (by decide) (by decide) (by decide)
      (show u2.pc + UInt32.ofInt 44 = u.pc + UInt32.ofNat 52 by rw [p2, p1]; udiv_pc_eq) t52
      (by rw [e6, x2]; exact h67))).mono (by decide), (m1.trans m2).trans (Upd.withPc u2 7 _),
      fun h => absurd h ?_, fun _ => rfl⟩
    intro h
    rcases h with h | h
    · exact h h7
    · exact absurd h (Nat.not_le.mpr (pair_lt_hi _ _ h67))
  obtain ⟨u3, r2, p3, m3, x3⟩ : ∃ u3, Steps P σ code 1 u2 u3 ∧ u3.pc = u2.pc + 4 ∧
      Upd u2 u3 7 ∧ u3.x 7 = d1 :=
    ⟨_, steps_bltu_not c2 (by rw [e6, x2]; exact h67), rfl, Upd.withPc u2 7 _, x2⟩
  rw [show u.pc + 4 + 4 + 4 = u3.pc by rw [p3, p2, p1]] at c3
  have e6' : u3.x 6 = u.x 6 := by rw [m3.x 6 (by decide), e6]
  by_cases h6 : u.x 6 = d1
  case neg =>
    exact ⟨_, (((r0.trans r1).trans r2).trans (steps_bne_taken c3 (by decide) (by decide)
      (by decide) (show u3.pc + UInt32.ofInt 12 = u.pc + UInt32.ofNat 24 by
        rw [p3, p2, p1]; udiv_pc_eq)
      t24 (by rw [e6', x3]; exact h6))).mono (by decide),
      ((m1.trans m2).trans m3).trans (Upd.withPc u3 7 _),
      fun _ => rfl, fun h => absurd (Or.inr (pair_ge_hi _ _ h67 h6)) h⟩
  obtain ⟨u4, r3, p4, m4⟩ : ∃ u4, Steps P σ code 1 u3 u4 ∧ u4.pc = u3.pc + 4 ∧ Upd u3 u4 7 :=
    ⟨_, steps_bne_not c3 (by rw [e6', x3]; exact h6), rfl, Upd.withPc u3 7 _⟩
  rw [show u.pc + 4 + 4 + 4 + 4 = u4.pc by rw [p4, p3, p2, p1]] at c4
  have m14 := ((m1.trans m2).trans m3).trans m4
  obtain ⟨u5, r4, p5, m5, x5⟩ := steps_lwf (P := P) (σ := σ) (v := d0) c4 F
    (by rw [m14.same.base]; exact hfb) hb (by decide) (by decide) (by rw [m14.mem]; exact hd0)
    (by decide) (by decide)
  rw [show u.pc + 4 + 4 + 4 + 4 + 4 = u5.pc by rw [p5, p4, p3, p2, p1]] at c5
  have e5 : u5.x 5 = u.x 5 := by rw [m5.x 5 (by decide), m14.x 5 (by decide)]
  have m15 := m14.trans m5
  have r15 := (((r0.trans r1).trans r2).trans r3).trans r4
  by_cases h5 : u.x 5 < d0
  · exact ⟨_, (r15.trans (steps_bltu_taken c5 (by decide) (by decide) (by decide)
      (show u5.pc + UInt32.ofInt 32 = u.pc + UInt32.ofNat 52 by rw [p5, p4, p3, p2, p1]; udiv_pc_eq)
      t52 (by rw [e5, x5]; exact h5))).mono (by decide), m15.trans (Upd.withPc u5 7 _),
      fun h => absurd h (by
        intro h
        rcases h with h | h
        · exact h h7
        · exact absurd h (Nat.not_le.mpr (pair_lt_lo h6 h5))), fun _ => rfl⟩
  · exact ⟨_, (r15.trans (steps_bltu_not c5 (by rw [e5, x5]; exact h5))).mono (by decide),
      m15.trans (Upd.withPc u5 7 _),
      fun _ => by show u5.pc + 4 = _; rw [p5, p4, p3, p2, p1]; udiv_pc_eq,
      fun h => absurd (Or.inr (pair_ge_lo h6 h5)) h⟩

theorem sext_one : sext 12 (1 : Fin 4096).val = 1 := rfl

/-- `sub` subtracts the divisor in the frame from `r` in x5:x6 and sets bit 0 of x3. -/
theorem run_sub {w : State} {b : Nat} {fb d0 d1 : UInt32} (hc : CodeAt code w.pc (sub b))
    (hb : b ≤ 2048) (F : FrameRam P fb) (hfb : w.base b = fb)
    (hd0 : load32 w.mem (fb + UInt32.ofNat 0) = d0)
    (hd1 : load32 w.mem (fb + UInt32.ofNat 4) = d1) :
    ∃ v, Steps P σ code 7 w v ∧ v.pc = w.pc + UInt32.ofNat 28 ∧ Same w v ∧ v.mem = w.mem ∧
      v.x 3 = (w.x 3 ||| 1) ∧ v.x 4 = w.x 4 ∧ v.x 5 = w.x 5 - d0 ∧
      v.x 6 = w.x 6 - flag (decide (w.x 5 < d0)) - d1 := by
  have a0 : w.sp + sext 12 (off b 0).val = fb + UInt32.ofNat 0 := by
    rw [add_off hb (by decide), ← hfb]
    rfl
  have a4 : w.sp + sext 12 (off b 4).val = fb + UInt32.ofNat 4 := by
    rw [add_off hb (by decide), ← hfb]
    rfl
  have hok : SeqOk P w.sp (sub b) :=
    seqOk_cons rfl (frameImm F hfb hb (by decide) (by decide) (slotImm_lw _ _ _)) <|
    seqOk_cons rfl (noImm rfl) <| seqOk_cons rfl (noImm rfl) <| seqOk_cons rfl (noImm rfl) <|
    seqOk_cons rfl (frameImm F hfb hb (by decide) (by decide) (slotImm_lw _ _ _)) <|
    seqOk_cons rfl (noImm rfl) <| seqOk_cons rfl (noImm rfl) seqOk_nil
  obtain ⟨r, p, k⟩ := steps_seq (P := P) (σ := σ) hok hc
  refine ⟨_, r, p, k, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Udiv.sub]; udiv_read; try simp only [a0, a4, hd0, hd1, sext_one])

/-- `ADDI x4, x4, -1` and `BNE x4, x0, pass`. -/
theorem run_next {v : State} {j : Nat} {target : UInt32} (hc : CodeAt code v.pc next)
    (ht : v.pc + 4 + UInt32.ofInt (-88) = target) (h4 : target % 4 = 0)
    (hk : (v.x 4).toNat = j + 1) :
    ∃ w, Steps P σ code 2 v w ∧ Upd v w 4 ∧ (w.x 4).toNat = j ∧
      (j = 0 → w.pc = v.pc + UInt32.ofNat 8) ∧ (j ≠ 0 → w.pc = target) := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  obtain ⟨v1, r0, p1, m1, x1⟩ := steps_reg (P := P) (σ := σ) (d := 4) c0 rfl (by decide)
    (by decide)
  rw [← p1] at c1
  have hj : (v1.x 4).toNat = j := by
    rw [x1, sext_imm12 (by decide) (by decide)]
    have := toNat_lt32 (v.x 4)
    simp only [UInt32.toNat_add, toNat_ofInt32, Nat.reducePow, Int.reduceMod, Int.reduceToNat,
      Int.reduceNeg]
    omega
  by_cases hj0 : j = 0
  · have hz : v1.x 4 = v1.x 0 := by
      rw [State.x_zero]
      apply UInt32.toNat_inj.mp
      rw [hj, hj0]
      rfl
    exact ⟨_, r0.trans (steps_bne_not c1 hz), m1.trans (Upd.withPc v1 4 _), hj,
      fun _ => by show v1.pc + 4 = _; rw [p1]; udiv_pc_eq, fun h => absurd hj0 h⟩
  · have hz : v1.x 4 ≠ v1.x 0 := by
      rw [State.x_zero]
      intro e
      apply hj0
      rw [← hj, e]
      rfl
    exact ⟨_, r0.trans (steps_bne_taken c1 (by decide) (by decide) (by decide)
      (by rw [p1]; exact ht) h4 hz), m1.trans (Upd.withPc v1 4 _), hj, fun h => absurd h hj0,
      fun _ => rfl⟩

/-! ## The loop -/

/-- The loop's state with `k` passes left, where `V` is `r · 2^32` plus the dividend's low word
before the loop and `D` is the divisor: x2 at the frame `fb` plus the bias, the memory `m`, `k` in
x4, a remainder `R` below `D` in x5:x6, and in x3 the low word's `k` bits not yet taken, `T`,
above the quotient's bits so far, `q`, with `V = (q D + R) 2^k + T`. -/
structure LoopInv (b : Nat) (fb : UInt32) (m : UInt32 → UInt8) (D V k : Nat) (t : State) :
    Prop where
  base : t.base b = fb
  mem : t.mem = m
  count : (t.x 4).toNat = k
  lt : pair (t.x 5) (t.x 6) < D
  bits : ∃ T q, (t.x 3).toNat = T * 2 ^ (32 - k) + q ∧ T < 2 ^ k ∧ q < 2 ^ (32 - k) ∧
    V = (q * D + pair (t.x 5) (t.x 6)) * 2 ^ k + T

/-- The shifts double `r` in x5:x6 and add the top bit of x3, with the bit shifted out of `r`
in x7. -/
theorem shift_pair (x3 x5 x6 : UInt32) :
    pair (x5 <<< 1 ||| x3 >>> 31) (x6 <<< 1 ||| x5 >>> 31) +
        (x6 >>> 31).toNat * 18446744073709551616 =
      2 * pair x5 x6 + (x3 >>> 31).toNat := by
  have h3 := toNat_lt32 x3
  have h5 := toNat_lt32 x5
  have h6 := toNat_lt32 x6
  unfold pair
  rw [toNat_shl1_or _ _ (toNat_shr31_lt _), toNat_shl1_or _ _ (toNat_shr31_lt _), toNat_shr31,
    toNat_shr31, toNat_shr31]
  omega

/-- After the last pass, x3 holds the quotient of `V` by `D` and x5:x6 the remainder.  The steps
are rewrites: `simp only` with `Nat.mul_one` and `Nat.add_zero` on `hV` gave a proof whose kernel
check unfolded the multiplication by 2^32 in `pair` one successor at a time and exhausted 5 GB. -/
theorem LoopInv.final {b : Nat} {fb : UInt32} {m : UInt32 → UInt8} {D V : Nat} {w : State}
    (h : LoopInv b fb m D V 0 w) : (w.x 3).toNat = V / D ∧ pair (w.x 5) (w.x 6) = V % D := by
  obtain ⟨T, q, hX, hT, -, hV⟩ := h.bits
  have hT0 : T = 0 := Nat.lt_one_iff.mp hT
  subst hT0
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hV
  rw [Nat.zero_mul, Nat.zero_add] at hX
  have hdm := div_mod_eq hV h.lt
  exact ⟨by rw [hX, hdm.1], hdm.2.symm⟩

/-- A pass from the loop's head with `j + 1` passes left leaves `j`, in at most 23 steps, and
returns to the head when `j` is not 0 and reaches `done` otherwise. -/
theorem run_pass {a : UInt32} {b : Nat} {fb d0 d1 : UInt32} {m : UInt32 → UInt8} {V j : Nat}
    {t : State} (cP : CodeAt code (a + UInt32.ofNat 116) (pass b))
    (cS : CodeAt code (a + UInt32.ofNat 172) (sub b)) (cN : CodeAt code (a + UInt32.ofNat 200) next)
    (ha : a % 4 = 0) (hb : b ≤ 2048) (F : FrameRam P fb)
    (hd0 : load32 m (fb + UInt32.ofNat 0) = d0) (hd1 : load32 m (fb + UInt32.ofNat 4) = d1)
    (hj : j ≤ 31) (hpc : t.pc = a + UInt32.ofNat 116)
    (hinv : LoopInv b fb m (pair d0 d1) V (j + 1) t) :
    ∃ w, Steps P σ code 23 t w ∧ Same t w ∧ LoopInv b fb m (pair d0 d1) V j w ∧
      (j = 0 → w.pc = a + UInt32.ofNat 208) ∧ (j ≠ 0 → w.pc = a + UInt32.ofNat 116) := by
  rw [pass_eq] at cP
  obtain ⟨cA, cB⟩ := split_at (n := 32) cP rfl
  rw [← hpc] at cA
  obtain ⟨u, r1, pu, ku, mu, u3, u4, u5, u6, u7⟩ := run_shift (P := P) (σ := σ) cA
  have pu' : u.pc = a + UInt32.ofNat 116 + UInt32.ofNat 32 := by rw [pu, hpc]
  rw [← pu'] at cB
  have hfbu : u.base b = fb := by rw [ku.base, hinv.base]
  have hmu : u.mem = m := by rw [mu, hinv.mem]
  have h4u : u.pc % 4 = 0 := by rw [pu', add_ofNat_add]; exact mod4_add ha (by decide)
  obtain ⟨w1, r2, m2, pA, pB⟩ := run_cmp (P := P) (σ := σ) (d0 := d0) (d1 := d1) cB hb F hfbu
    (by rw [hmu]; exact hd0) (by rw [hmu]; exact hd1) h4u
  obtain ⟨T, q, hX, hT, hq, hV⟩ := hinv.bits
  obtain ⟨hpS, hS2, hp2, h32⟩ := pow_split hj
  rw [h32] at hX hq
  rw [hp2] at hT hV
  have hR := hinv.lt
  have hDlt := pair_lt d0 d1
  have hB : T / 2 ^ j < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hT)
  have hsplit := split_bits hpS hT hq
  rw [← hX] at hsplit
  have hsh := shift_pair (t.x 3) (t.x 5) (t.x 6)
  rw [← u5, ← u6, ← u7, toNat_shr31 (t.x 3), hsplit.1] at hsh
  have hc2 : (u.x 7).toNat < 2 := by rw [u7]; exact toNat_shr31_lt _
  have hz : u.x 7 ≠ 0 ↔ (u.x 7).toNat ≠ 0 :=
    ⟨fun h e => h (UInt32.toNat_inj.mp (by rw [e]; rfl)), fun h e => h (by rw [e]; rfl)⟩
  have hR' := pair_lt (u.x 5) (u.x 6)
  have hcond : (u.x 7 ≠ 0 ∨ pair d0 d1 ≤ pair (u.x 5) (u.x 6)) ↔
      pair d0 d1 ≤ 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j := by
    rw [hz]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hX4 : (u.x 3).toNat = (t.x 3).toNat * 2 % 4294967296 := by rw [u3, toNat_shl1]
  obtain ⟨v, e, rv, kv, mv, pv, v4, he, hv3, hecond, hv56⟩ : ∃ v e, Steps P σ code 21 t v ∧
      Same t v ∧ v.mem = m ∧ v.pc = a + UInt32.ofNat 200 ∧ v.x 4 = t.x 4 ∧ e ≤ 1 ∧
      (v.x 3).toNat = (t.x 3).toNat * 2 % 4294967296 + e ∧
      (e = 1 ↔ pair d0 d1 ≤ 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j) ∧
      pair (v.x 5) (v.x 6) + e * pair d0 d1 = 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j := by
    by_cases hge : pair d0 d1 ≤ 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j
    · have pw1 := pA (hcond.mpr hge)
      have cS' : CodeAt code w1.pc (sub b) := cS.at_eq (by rw [pw1, pu']; udiv_pc_eq)
      obtain ⟨v, rv, pv, kv, mv, v3, v4, v5, v6⟩ := run_sub (P := P) (σ := σ) (d0 := d0) (d1 := d1)
        cS' hb F
        (by rw [m2.same.base, hfbu]) (by rw [m2.mem, hmu]; exact hd0)
        (by rw [m2.mem, hmu]; exact hd1)
      have e3 : w1.x 3 = u.x 3 := m2.x 3 (by decide)
      have e5 : w1.x 5 = u.x 5 := m2.x 5 (by decide)
      have e6 : w1.x 6 = u.x 6 := m2.x 6 (by decide)
      refine ⟨v, 1, (r1.trans r2).trans rv, (ku.trans m2.same).trans kv,
        by rw [mv, m2.mem, hmu], by rw [pv, pw1, pu']; udiv_pc_eq,
        by rw [v4, m2.x 4 (by decide), u4], by decide, ?_, ⟨fun _ => hge, fun _ => rfl⟩, ?_⟩
      · rw [v3, e3, u3, toNat_shl1_or _ _ (by decide)]
        rfl
      · rw [v5, v6, e5, e6, pair_sub]
        omega
    · have pw1 := pB (fun h => hge (hcond.mp h))
      have h70 : (u.x 7).toNat = 0 := by
        have h' : ¬ (u.x 7 ≠ 0) := fun h => hge (hcond.mp (Or.inl h))
        rw [hz] at h'
        omega
      refine ⟨w1, 0, ((r1.trans r2).mono (by decide)), ku.trans m2.same,
        by rw [m2.mem, hmu], by rw [pw1, pu']; udiv_pc_eq, by rw [m2.x 4 (by decide), u4],
        by decide, by rw [m2.x 3 (by decide), hX4]; rfl,
        ⟨fun h => absurd h (by decide), fun h => absurd h hge⟩, ?_⟩
      rw [m2.x 5 (by decide), m2.x 6 (by decide)]
      omega
  have cN' : CodeAt code v.pc next := cN.at_eq pv.symm
  obtain ⟨w, rw2, mw, w4, pj0, pj⟩ := run_next (P := P) (σ := σ) (j := j)
    (target := a + UInt32.ofNat 116) cN' (by rw [pv]; udiv_pc_eq) (mod4_add ha (by decide))
    (by rw [v4, hinv.count])
  have w5 : w.x 5 = v.x 5 := mw.x 5 (by decide)
  have w6 : w.x 6 = v.x 6 := mw.x 6 (by decide)
  have w3 : w.x 3 = v.x 3 := mw.x 3 (by decide)
  have hpv := pass_val hT hR hV
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  refine ⟨w, rv.trans rw2, kv.trans mw.same,
    ⟨by rw [mw.same.base, kv.base, hinv.base], by rw [mw.mem, mv], w4, ?_, ?_⟩,
    fun h => by rw [pj0 h, pv]; udiv_pc_eq, pj⟩
  · rw [w5, w6]
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · have := hecond
      omega
    · have := hecond.mp rfl
      omega
  · refine ⟨T % 2 ^ j, 2 * q + e, ?_, Nat.mod_lt _ hp, by rw [hS2]; omega, ?_⟩
    · rw [w3, hv3, hS2, Nat.mul_left_comm]
      have h2 := hsplit.2
      generalize T % 2 ^ j * 2 ^ (31 - j) = A at *
      omega
    · rw [w5, w6]
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · have hlt : ¬ pair d0 d1 ≤ 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j :=
          fun h => absurd (hecond.mpr h) (by decide)
        have h' := (hpv.2 hlt).1
        rw [Nat.add_zero, show pair (v.x 5) (v.x 6) = 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j by
          omega]
        exact h'
      · have hge := hecond.mp rfl
        have h' := (hpv.1 hge).1
        rw [show pair (v.x 5) (v.x 6) = 2 * pair (t.x 5) (t.x 6) + T / 2 ^ j - pair d0 d1 by
          omega]
        exact h'

/-- The loop from its head with `j + 1` passes left reaches `done` after the last pass, in at most
23 steps for each pass. -/
theorem run_loop {a : UInt32} {b : Nat} {fb d0 d1 : UInt32} {m : UInt32 → UInt8} {V : Nat}
    (cP : CodeAt code (a + UInt32.ofNat 116) (pass b))
    (cS : CodeAt code (a + UInt32.ofNat 172) (sub b)) (cN : CodeAt code (a + UInt32.ofNat 200) next)
    (ha : a % 4 = 0) (hb : b ≤ 2048) (F : FrameRam P fb)
    (hd0 : load32 m (fb + UInt32.ofNat 0) = d0) (hd1 : load32 m (fb + UInt32.ofNat 4) = d1) :
    ∀ j, j ≤ 31 → ∀ t : State, t.pc = a + UInt32.ofNat 116 →
      LoopInv b fb m (pair d0 d1) V (j + 1) t →
      ∃ w, Steps P σ code (23 * (j + 1)) t w ∧ Same t w ∧ LoopInv b fb m (pair d0 d1) V 0 w ∧
        w.pc = a + UInt32.ofNat 208 := by
  intro j
  induction j with
  | zero =>
      intro _ t hpc hinv
      obtain ⟨w, r, k, i, h0, -⟩ := run_pass (P := P) (σ := σ) cP cS cN ha hb F hd0 hd1
        (by decide) hpc hinv
      exact ⟨w, r, k, i, h0 rfl⟩
  | succ j ih =>
      intro hj t hpc hinv
      obtain ⟨u, r, k, i, -, h1⟩ := run_pass (P := P) (σ := σ) cP cS cN ha hb F hd0 hd1 hj hpc
        hinv
      obtain ⟨w, rw', kw, iw, pw⟩ := ih (by omega) u (h1 (by omega)) i
      exact ⟨w, (r.trans rw').mono (by omega), k.trans kw, iw, pw⟩

/-- `done` loads `q1` into x4 and x1 from the frame, raises SP by 16, and returns. -/
theorem run_done {w : State} {b : Nat} {fb q1 ra0 : UInt32} (hc : CodeAt code w.pc (done b))
    (hb : b ≤ 2048) (F : FrameRam P fb) (hfb : w.base b = fb)
    (hq : load32 w.mem (fb + UInt32.ofNat 8) = q1) (hr : load32 w.mem (fb + UInt32.ofNat 12) = ra0)
    (h4 : ra0 % 4 = 0) :
    ∃ t, Steps P σ code 4 w t ∧ t.pc = ra0 ∧ t.ra = ra0 ∧ t.sp = w.sp + 16 ∧ t.mem = w.mem ∧
      t.x 3 = w.x 3 ∧ t.x 4 = q1 ∧ t.x 5 = w.x 5 ∧ t.x 6 = w.x 6 ∧
      (∀ i : Fin 31, 7 ≤ i.val → t.regs i = w.regs i) ∧ t.trace = w.trace ∧
      t.reads = w.reads := by
  obtain ⟨c0, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c1, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c2, c3⟩ := CodeAt.cons.mp hc
  obtain ⟨w1, r0, p1, m1, x1⟩ := steps_lwf (P := P) (σ := σ) (v := q1) c0 F hfb hb (by decide)
    (by decide) hq (by decide) (by decide)
  rw [← p1] at c1
  obtain ⟨w2, r1, p2, m2, x2⟩ := steps_lwf (P := P) (σ := σ) (v := ra0) c1 F
    (by rw [m1.same.base]; exact hfb) hb (by decide) (by decide) (by rw [m1.mem]; exact hr)
    (by decide) (by decide)
  rw [show w.pc + 4 + 4 = w2.pc by rw [p2, p1]] at c2
  have r2 : Steps P σ code 1 w2
      { w2.setX 2 (w2.x 2 + sext 12 (16 : Fin 4096).val) with pc := w2.pc + 4 } :=
    steps_exec c2 rfl (.refl _)
  generalize hw3 : ({ w2.setX 2 (w2.x 2 + sext 12 (16 : Fin 4096).val) with pc := w2.pc + 4 } :
    State) = w3 at r2
  rw [show w.pc + 4 + 4 + 4 = w3.pc by rw [← hw3]; show w.pc + 4 + 4 + 4 = w2.pc + 4; rw [p2, p1]]
    at c3
  have e3 : ∀ e : Fin 8, e ≠ 2 → w3.x e = w2.x e := fun e he => by
    rw [← hw3, x_withPc, State.x_setX_ne _ _ he]
  have s3 : w3.sp = w2.sp + 16 := by rw [← hw3]; rfl
  have g3 : ∀ i : Fin 31, i.val + 1 ≠ 2 → w3.regs i = w2.regs i := fun i hi => by
    rw [← hw3]; exact State.setX_regs_ne w2 2 _ i hi
  have ra3 : w3.ra = ra0 := by
    rw [ra_eq_x1, e3 1 (by decide), ← x2]
    rfl
  have k12 := m1.same.trans m2.same
  have mem12 : w2.mem = w.mem := by rw [m2.mem, m1.mem]
  refine ⟨_, ((r0.trans r1).trans r2).trans (steps_ret c3 (by rw [ra3]; exact h4)), ra3, ra3,
    by show w3.sp = _; rw [s3, k12.sp], by show w3.mem = _; rw [← hw3]; exact mem12, ?_,
    ?_, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · show w3.x 3 = _; rw [e3 3 (by decide), m2.x 3 (by decide), m1.x 3 (by decide)]
  · show w3.x 4 = _; rw [e3 4 (by decide), m2.x 4 (by decide), x1]
  · show w3.x 5 = _; rw [e3 5 (by decide), m2.x 5 (by decide), m1.x 5 (by decide)]
  · show w3.x 6 = _; rw [e3 6 (by decide), m2.x 6 (by decide), m1.x 6 (by decide)]
  · show w3.regs i = _; rw [g3 i (by omega), k12.high i hi]
  · show w3.trace = _; rw [← hw3]; exact k12.trace
  · show w3.reads = _; rw [← hw3]; exact k12.reads

/-! ## The frame's memory -/

/-- The memory `m` after the stores of `mid` and `wide`: `w12` at offset 12, `w0` at 0, `w4` at
4, and `w8` at 8 of the frame at `fb`, in that order. -/
def frameMem (m : UInt32 → UInt8) (fb w12 w0 w4 w8 : UInt32) : UInt32 → UInt8 :=
  store32 (store32 (store32 (store32 m (fb + UInt32.ofNat 12) w12) (fb + UInt32.ofNat 0) w0)
    (fb + UInt32.ofNat 4) w4) (fb + UInt32.ofNat 8) w8

theorem dist_frame (fb : UInt32) (i j : Nat) (hi : i < 16) (hj : j < 16) :
    ((fb + UInt32.ofNat i) - (fb + UInt32.ofNat j)).toNat = (i + 4294967296 - j) % 4294967296 := by
  have := toNat_lt32 fb
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat', Nat.reducePow]
  omega

theorem load_far {m : UInt32 → UInt8} {fb v : UInt32} (i j : Nat) (hi : i < 16) (hj : j < 16)
    (h1 : 4 ≤ (j + 4294967296 - i) % 4294967296)
    (h2 : (j + 4294967296 - i) % 4294967296 ≤ 4294967292) :
    load32 (store32 m (fb + UInt32.ofNat i) v) (fb + UInt32.ofNat j) =
      load32 m (fb + UInt32.ofNat j) :=
  load32_store32_far (by rw [dist_frame fb j i hj hi]; exact h1)
    (by rw [dist_frame fb j i hj hi]; exact h2)

theorem frameMem_loads (m : UInt32 → UInt8) (fb w12 w0 w4 w8 : UInt32) :
    load32 (frameMem m fb w12 w0 w4 w8) (fb + UInt32.ofNat 0) = w0 ∧
      load32 (frameMem m fb w12 w0 w4 w8) (fb + UInt32.ofNat 4) = w4 ∧
      load32 (frameMem m fb w12 w0 w4 w8) (fb + UInt32.ofNat 8) = w8 ∧
      load32 (frameMem m fb w12 w0 w4 w8) (fb + UInt32.ofNat 12) = w12 := by
  unfold frameMem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [load_far 8 0 (by decide) (by decide) (by decide) (by decide),
      load_far 4 0 (by decide) (by decide) (by decide) (by decide), load32_store32]
  · rw [load_far 8 4 (by decide) (by decide) (by decide) (by decide), load32_store32]
  · rw [load32_store32]
  · rw [load_far 8 12 (by decide) (by decide) (by decide) (by decide),
      load_far 4 12 (by decide) (by decide) (by decide) (by decide),
      load_far 0 12 (by decide) (by decide) (by decide) (by decide), load32_store32]

/-- The stores of `mid` and `wide` leave every byte outside the frame's 16 bytes. -/
theorem frameMem_far {m : UInt32 → UInt8} {fb w12 w0 w4 w8 a : UInt32}
    (h : 16 ≤ (a - fb).toNat) : frameMem m fb w12 w0 w4 w8 a = m a := by
  have hk : ∀ k : Nat, k ≤ 12 → ¬ a - (fb + UInt32.ofNat k) < 4 := fun k hk => by
    rw [UInt32.lt_iff_toNat_lt]
    have e : (a - (fb + UInt32.ofNat k)).toNat = (a - fb).toNat - k := by
      have := toNat_lt32 a
      have := toNat_lt32 fb
      simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat', Nat.reducePow] at h ⊢
      omega
    rw [e, show (4 : UInt32).toNat = 4 from rfl]
    omega
  unfold frameMem
  rw [store32_far (hk 8 (by decide)), store32_far (hk 4 (by decide)),
    store32_far (hk 0 (by decide)), store32_far (hk 12 (by decide))]

/-! ## The loop's setup and end -/

/-- `count`, the 32 passes, and `done`, from a state at `count` whose frame at `fb` holds the
divisor `D` at offsets 0 and 4, `q1` at 8, and the return address at 12, with a remainder below
`D` in x5:x6: the model returns in at most 741 steps with `q1` in x4 and, for `V` the remainder
times 2^32 plus x3, the quotient of `V` by `D` in x3 and the remainder in x5:x6. -/
theorem run_tail {a : UInt32} {b : Nat} {fb d0 d1 q1 ra0 : UInt32} {s : State}
    (cC : CodeAt code (a + UInt32.ofNat 112) count)
    (cP : CodeAt code (a + UInt32.ofNat 116) (pass b))
    (cS : CodeAt code (a + UInt32.ofNat 172) (sub b)) (cN : CodeAt code (a + UInt32.ofNat 200) next)
    (cD : CodeAt code (a + UInt32.ofNat 208) (done b)) (ha : a % 4 = 0) (hb : b ≤ 2048)
    (F : FrameRam P fb) (hpc : s.pc = a + UInt32.ofNat 112) (hfb : s.base b = fb)
    (hd0 : load32 s.mem (fb + UInt32.ofNat 0) = d0) (hd1 : load32 s.mem (fb + UInt32.ofNat 4) = d1)
    (hq : load32 s.mem (fb + UInt32.ofNat 8) = q1) (hr : load32 s.mem (fb + UInt32.ofNat 12) = ra0)
    (h4 : ra0 % 4 = 0) (hR : pair (s.x 5) (s.x 6) < pair d0 d1) :
    ∃ t, Steps P σ code 741 s t ∧ t.pc = ra0 ∧ t.ra = ra0 ∧ t.sp = s.sp + 16 ∧ t.mem = s.mem ∧
      (t.x 3).toNat = (pair (s.x 5) (s.x 6) * 4294967296 + (s.x 3).toNat) / pair d0 d1 ∧
      t.x 4 = q1 ∧
      pair (t.x 5) (t.x 6) = (pair (s.x 5) (s.x 6) * 4294967296 + (s.x 3).toNat) % pair d0 d1 ∧
      (∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i) ∧ t.trace = s.trace ∧
      t.reads = s.reads := by
  rw [← hpc] at cC
  obtain ⟨s1, r0, p1, m1, x1⟩ := steps_reg (P := P) (σ := σ) (d := 4) cC rfl (by decide)
    (by decide)
  have h32 : (s1.x 4).toNat = 31 + 1 := by rw [x1]; rfl
  have hinv : LoopInv b fb s.mem (pair d0 d1)
      (pair (s.x 5) (s.x 6) * 4294967296 + (s.x 3).toNat) (31 + 1) s1 := by
    refine ⟨by rw [m1.same.base, hfb], m1.mem, h32,
      by rw [m1.x 5 (by decide), m1.x 6 (by decide)]; exact hR, (s.x 3).toNat, 0, ?_,
      toNat_lt32 _, by decide, ?_⟩
    · rw [m1.x 3 (by decide)]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    · rw [m1.x 5 (by decide), m1.x 6 (by decide)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.reduceAdd, Nat.reducePow]
  obtain ⟨w, r1, k1, iw, pw⟩ := run_loop (P := P) (σ := σ) cP cS cN ha hb F hd0 hd1 31
    (by decide) s1 (by rw [p1, hpc]; udiv_pc_eq) hinv
  obtain ⟨t, r2, pt, rat, spt, mt, t3, t4, t5, t6, ht, tt, tr⟩ := run_done (P := P) (σ := σ)
    (q1 := q1) (ra0 := ra0) (cD.at_eq pw.symm) hb F iw.base (by rw [iw.mem]; exact hq)
    (by rw [iw.mem]; exact hr) h4
  have hdm := iw.final
  have k := m1.same.trans k1
  refine ⟨t, (r0.trans r1).trans r2, pt, rat, by rw [spt, k.sp], by rw [mt, iw.mem], ?_, t4, ?_,
    fun i hi => by rw [ht i hi, k.high i hi], by rw [tt, k.trace], by rw [tr, k.reads]⟩
  · rw [t3, hdm.1]
  · rw [t5, t6, hdm.2]

/-- The memory and SP after the first instruction of `mid` or `wide`, `ADDI x2, x2, -16`. -/
theorem steps_frame {s : State} {b : Nat}
    (hc : CodeAt code s.pc [.addi sp sp (imm12 (-16))]) :
    ∃ t, Steps P σ code 1 s t ∧ t.pc = s.pc + 4 ∧ t.sp = s.sp + UInt32.ofInt (-16) ∧
      t.base b = s.base b - 16 ∧ t.mem = s.mem ∧ (∀ e : Fin 8, e ≠ 2 → t.x e = s.x e) ∧
      (∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i) ∧ t.trace = s.trace ∧
      t.reads = s.reads := by
  rw [show (sp : Fin 8) = 2 from rfl] at hc
  have hsp : s.x 2 + sext 12 (imm12 (-16)).val = s.sp + UInt32.ofInt (-16) := by
    rw [sext_imm12 (by decide) (by decide)]
    rfl
  refine ⟨_, steps_exec hc rfl (.refl _), rfl, by rw [sp_withPc, sp_setX2]; exact hsp, ?_,
    s.setX_mem _ _, fun e he => by rw [x_withPc, State.x_setX_ne _ _ he],
    fun i hi => s.setX_regs_ne 2 _ i (by omega), s.setX_trace _ _, s.setX_reads _ _⟩
  show ({ s.setX 2 (s.x 2 + sext 12 (imm12 (-16)).val) with pc := s.pc + 4 } : State).sp -
    UInt32.ofNat b = _
  rw [sp_withPc, sp_setX2, hsp]
  unfold State.base
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 s.sp
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat,
    toNat_ofInt32, Nat.reducePow, Int.reduceMod, Int.reduceToNat, Int.reduceNeg]
  omega

/-- `mid`: the frame with x1, the divisor, and `q1` of the dividend's high word by the divisor,
`r` in x5, and the jump to `count`. -/
theorem run_mid {s : State} {b : Nat} (hc : CodeAt code s.pc (mid b)) (hb : b ≤ 2048)
    (F : FrameRam P (s.base b - 16)) (h5 : s.x 5 ≠ 0) (h4 : (s.pc + UInt32.ofNat 60) % 4 = 0) :
    ∃ t, Steps P σ code 8 s t ∧ t.pc = s.pc + UInt32.ofNat 60 ∧ t.base b = s.base b - 16 ∧
      t.sp = s.sp + UInt32.ofInt (-16) ∧
      t.mem = frameMem s.mem (s.base b - 16) (s.x 1) (s.x 5) (s.x 6) (s.x 4 / s.x 5) ∧
      t.x 3 = s.x 3 ∧ t.x 4 = s.x 4 ∧ t.x 5 = s.x 4 % s.x 5 ∧ t.x 6 = s.x 6 ∧
      (∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i) ∧ t.trace = s.trace ∧
      t.reads = s.reads := by
  obtain ⟨c0, hc⟩ := CodeAt.cons.mp hc
  obtain ⟨c1, c2⟩ := split_at (n := 24) (l1 := [swImm ra sp (off b 12), swImm 5 sp (off b 0),
    swImm 6 sp (off b 4), .divu 7 4 5, swImm 7 sp (off b 8), .remu 5 4 5])
    (l2 := [Instr.jalTo 0 32]) hc rfl
  obtain ⟨s1, r0, p1, sp1, base1, mem1, x1, g1, tr1, rd1⟩ := steps_frame (P := P) (σ := σ) (b := b)
    c0
  rw [← p1] at c1
  have hfb1 : s1.sp - UInt32.ofNat b = s.base b - 16 := base1
  have ad : ∀ o, o + 4 ≤ 16 → s1.sp + sext 12 (off b o).val = s.base b - 16 + UInt32.ofNat o :=
    fun o ho => by rw [add_off hb (by omega), hfb1]
  have hok : SeqOk P s1.sp [swImm ra sp (off b 12), swImm 5 sp (off b 0), swImm 6 sp (off b 4),
      .divu 7 4 5, swImm 7 sp (off b 8), .remu 5 4 5] :=
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (noImm rfl) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (noImm rfl) seqOk_nil
  obtain ⟨r1, pc1, k1⟩ := steps_seq (P := P) (σ := σ) hok c1
  have h5' : s1.x 5 ≠ 0 := by rw [x1 5 (by decide)]; exact h5
  rw [show s.pc + 4 + UInt32.ofNat 24 = (slotRun P σ [swImm ra sp (off b 12),
    swImm 5 sp (off b 0), swImm 6 sp (off b 4), .divu 7 4 5, swImm 7 sp (off b 8),
    .remu 5 4 5] s1).pc by rw [pc1, p1]; rfl] at c2
  refine ⟨_, (r0.trans r1).trans (steps_jal c2 (by decide) (by decide) (by decide)
    (by rw [pc1, p1]; udiv_pc_eq) h4), rfl, by rw [base_withPc, k1.base, base1],
    by rw [sp_withPc, k1.sp, sp1], ?_, ?_, ?_, ?_, ?_,
    fun i hi => by dsimp only; rw [k1.high i hi, g1 i hi],
    by dsimp only; rw [k1.trace, tr1], by dsimp only; rw [k1.reads, rd1]⟩
  · dsimp only
    unfold frameMem
    udiv_read
    simp only [ra, ad 12 (by decide), ad 0 (by decide), ad 4 (by decide), ad 8 (by decide), mem1,
      x1 1 (by decide), x1 4 (by decide), x1 5 (by decide), x1 6 (by decide), h5,
      ↓reduceIte]
  all_goals
    udiv_read
    try simp only [x1 3 (by decide), x1 4 (by decide), x1 5 (by decide), x1 6 (by decide), h5,
      ↓reduceIte]

/-- `wide`: the frame with x1, the divisor, and `q1` 0, the dividend's high word as `r` in
x5:x6, and the fall into `count`. -/
theorem run_wide {s : State} {b : Nat} (hc : CodeAt code s.pc (wide b)) (hb : b ≤ 2048)
    (F : FrameRam P (s.base b - 16)) :
    ∃ t, Steps P σ code 7 s t ∧ t.pc = s.pc + UInt32.ofNat 28 ∧ t.base b = s.base b - 16 ∧
      t.sp = s.sp + UInt32.ofInt (-16) ∧
      t.mem = frameMem s.mem (s.base b - 16) (s.x 1) (s.x 5) (s.x 6) 0 ∧
      t.x 3 = s.x 3 ∧ t.x 5 = s.x 4 ∧ t.x 6 = 0 ∧
      (∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i) ∧ t.trace = s.trace ∧
      t.reads = s.reads := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  obtain ⟨s1, r0, p1, sp1, base1, mem1, x1, g1, tr1, rd1⟩ := steps_frame (P := P) (σ := σ) (b := b)
    c0
  rw [← p1] at c1
  have hfb1 : s1.sp - UInt32.ofNat b = s.base b - 16 := base1
  have ad : ∀ o, o + 4 ≤ 16 → s1.sp + sext 12 (off b o).val = s.base b - 16 + UInt32.ofNat o :=
    fun o ho => by rw [add_off hb (by omega), hfb1]
  have hok : SeqOk P s1.sp [swImm ra sp (off b 12), swImm 5 sp (off b 0), swImm 6 sp (off b 4),
      swImm 0 sp (off b 8), .addi 5 4 0, .addi 6 0 0] :=
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (frameImm F hfb1 hb (by decide) (by decide) (slotImm_swImm _ _ _)) <|
    seqOk_cons rfl (noImm rfl) <| seqOk_cons rfl (noImm rfl) seqOk_nil
  obtain ⟨r1, pc1, k1⟩ := steps_seq (P := P) (σ := σ) hok c1
  have hz : sext 12 (0 : Fin 4096).val = 0 := rfl
  refine ⟨_, r0.trans r1, by rw [pc1, p1]; udiv_pc_eq, by rw [k1.base, base1],
    by rw [k1.sp, sp1], ?_,
    ?_, ?_, ?_, fun i hi => by rw [k1.high i hi, g1 i hi], by rw [k1.trace, tr1],
    by rw [k1.reads, rd1]⟩
  · unfold frameMem
    udiv_read
    simp only [ra, ad 12 (by decide), ad 0 (by decide), ad 4 (by decide), ad 8 (by decide), mem1,
      x1 1 (by decide), x1 5 (by decide), x1 6 (by decide)]
  all_goals (udiv_read; try simp only [x1 3 (by decide), x1 4 (by decide), hz, UInt32.add_zero])

/-! ## The routine -/

theorem udivmod64_pieces {a : UInt32} {b : Nat} (hc : CodeAt code a (udivmod64 b)) :
    CodeAt code a test ∧ CodeAt code (a + UInt32.ofNat 8) low ∧
      CodeAt code (a + UInt32.ofNat 24) big ∧ CodeAt code (a + UInt32.ofNat 28) high ∧
      CodeAt code (a + UInt32.ofNat 52) (mid b) ∧ CodeAt code (a + UInt32.ofNat 84) (wide b) ∧
      CodeAt code (a + UInt32.ofNat 112) count ∧ CodeAt code (a + UInt32.ofNat 116) (pass b) ∧
      CodeAt code (a + UInt32.ofNat 172) (sub b) ∧ CodeAt code (a + UInt32.ofNat 200) next ∧
      CodeAt code (a + UInt32.ofNat 208) (done b) := by
  simp only [udivmod64, List.append_assoc, CodeAt.append, add_ofNat_add] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- From `s` the model reaches, in at most `c` steps, the return to x1 with the quotient of `N` by
`D` in x3:x4 and the remainder in x5:x6, keeping what `Keeps` names and every byte outside the
16 bytes below the frame's base. -/
def Returns (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (b : Nat)
    (s : State) (N D c : Nat) : Prop :=
  ∃ t, Steps P σ code c s t ∧ t.pc = s.ra ∧ pair (t.x 3) (t.x 4) = N / D ∧
    pair (t.x 5) (t.x 6) = N % D ∧ Keeps s t ∧
    ∀ a : UInt32, 16 ≤ (a - (s.base b - 16)).toNat → t.mem a = s.mem a

theorem Returns.back {b : Nat} {s : State} {p : UInt32} {N D c1 c2 : Nat}
    (hr : Steps P σ code c1 s { s with pc := p })
    (h : Returns P σ code b { s with pc := p } N D c2) : Returns P σ code b s N D (c1 + c2) := by
  obtain ⟨t, ht, hpc, hq, hm, hk, hmem⟩ := h
  exact ⟨t, hr.trans ht, hpc, hq, hm, ⟨hk.ra, hk.sp, hk.high, hk.trace, hk.reads⟩, hmem⟩

theorem Returns.mono {b : Nat} {s : State} {N D c c' : Nat} (h : Returns P σ code b s N D c)
    (hc : c ≤ c') : Returns P σ code b s N D c' :=
  let ⟨t, ht, rest⟩ := h
  ⟨t, ht.mono hc, rest⟩

theorem pair_lo (x : UInt32) : pair x 0 = x.toNat := by
  unfold pair
  rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem pair_hi (x : UInt32) : pair 0 x = x.toNat * 4294967296 := by
  unfold pair
  rw [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero]

/-- `low` returns the quotient and the remainder of the low words when both high words are 0. -/
theorem run_low {b : Nat} {s : State} (hc : CodeAt code s.pc low) (hra : s.ra % 4 = 0)
    (h4 : s.x 4 = 0) (h6 : s.x 6 = 0) (h5 : s.x 5 ≠ 0) :
    Returns P σ code b s (pair (s.x 3) (s.x 4)) (pair (s.x 5) (s.x 6)) 4 := by
  obtain ⟨c1, c2⟩ := split_at (n := 12) (l1 := [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0])
    (l2 := [.jalr 0 ra 0]) hc rfl
  obtain ⟨r1, p1, k1⟩ := steps_seq (P := P) (σ := σ) (seqOk_regs (x2 := s.sp) rfl) c1
  rw [show s.pc + UInt32.ofNat 12 = (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).pc by
    rw [p1]; rfl] at c2
  have hz : sext 12 (0 : Fin 4096).val = 0 := rfl
  have hura : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).ra = s.ra := by
    simp only [ra_eq_x1]
    udiv_read
  have u3 : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).x 3 = s.x 3 / s.x 5 := by
    udiv_read
    simp only [h5, ↓reduceIte, hz, UInt32.add_zero]
  have u4 : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).x 4 = s.x 4 := by udiv_read
  have u5 : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).x 5 = s.x 3 % s.x 5 := by
    udiv_read
    simp only [h5, ↓reduceIte]
  have u6 : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).x 6 = s.x 6 := by udiv_read
  have um : (slotRun P σ [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0] s).mem = s.mem := by udiv_read
  refine ⟨_, r1.trans (steps_ret c2 (by rw [hura]; exact hra)), hura, ?_, ?_,
    ⟨hura, k1.sp, k1.high, k1.trace, k1.reads⟩, fun a _ => by dsimp only; rw [um]⟩
  · simp only [x_withPc]
    rw [u3, u4, h4, h6, pair_lo, pair_lo, pair_lo, UInt32.toNat_div]
  · simp only [x_withPc]
    rw [u5, u6, h4, h6, pair_lo, pair_lo, pair_lo, UInt32.toNat_mod]

/-- `high` returns the quotient and the remainder when the divisor's low word is 0. -/
theorem run_high {b : Nat} {s : State} (hc : CodeAt code s.pc high) (hra : s.ra % 4 = 0)
    (h5 : s.x 5 = 0) (h6 : s.x 6 ≠ 0) :
    Returns P σ code b s (pair (s.x 3) (s.x 4)) (pair (s.x 5) (s.x 6)) 6 := by
  obtain ⟨c1, c2⟩ := split_at (n := 20)
    (l1 := [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0])
    (l2 := [.jalr 0 ra 0]) hc rfl
  obtain ⟨r1, p1, k1⟩ := steps_seq (P := P) (σ := σ) (seqOk_regs (x2 := s.sp) rfl) c1
  rw [show s.pc + UInt32.ofNat 20 = (slotRun P σ
    [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).pc by rw [p1]; rfl] at c2
  have hz : sext 12 (0 : Fin 4096).val = 0 := rfl
  have hura : (slotRun P σ
      [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).ra = s.ra := by
    simp only [ra_eq_x1]
    udiv_read
  have u3 : (slotRun P σ [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).x 3 =
      s.x 4 / s.x 6 := by
    udiv_read
    simp only [h6, ↓reduceIte, hz, UInt32.add_zero]
  have u4 : (slotRun P σ [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).x 4 =
      0 := by
    udiv_read
    simp only [hz, UInt32.add_zero]
  have u5 : (slotRun P σ [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).x 5 =
      s.x 3 := by
    udiv_read
    simp only [hz, UInt32.add_zero]
  have u6 : (slotRun P σ [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).x 6 =
      s.x 4 % s.x 6 := by
    udiv_read
    simp only [h6, ↓reduceIte]
  have um : (slotRun P σ
      [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0] s).mem = s.mem := by
    udiv_read
  have hd : 0 < (s.x 6).toNat := by
    have : (s.x 6).toNat ≠ 0 := fun e => h6 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    omega
  have hdh := div_high (n1 := (s.x 4).toNat) (toNat_lt32 (s.x 3)) hd
  have hN : pair (s.x 3) (s.x 4) = (s.x 4).toNat * 4294967296 + (s.x 3).toNat := rfl
  refine ⟨_, r1.trans (steps_ret c2 (by rw [hura]; exact hra)), hura, ?_, ?_,
    ⟨hura, k1.sp, k1.high, k1.trace, k1.reads⟩, fun a _ => by dsimp only; rw [um]⟩
  · simp only [x_withPc]
    rw [u3, u4, h5, pair_lo, pair_hi, hN, hdh.1, UInt32.toNat_div]
  · simp only [x_withPc]
    rw [u5, u6, h5, pair_hi, hN, hdh.2]
    unfold pair
    rw [UInt32.toNat_mod]

/-- The quotient and the remainder of `n1 · 2^32 + n0` by `d0` through those of `n1`. -/
theorem mid_arith {n0 n1 d0 : Nat} (hd : 0 < d0) :
    (n1 * 4294967296 + n0) / d0 = n1 / d0 * 4294967296 + (n1 % d0 * 4294967296 + n0) / d0 ∧
      (n1 * 4294967296 + n0) % d0 = (n1 % d0 * 4294967296 + n0) % d0 := by
  have h := Nat.div_add_mod n1 d0
  have e1 : d0 * (n1 / d0 * 4294967296) = d0 * (n1 / d0) * 4294967296 :=
    (Nat.mul_assoc _ _ _).symm
  have e : n1 * 4294967296 + n0 = (n1 % d0 * 4294967296 + n0) + d0 * (n1 / d0 * 4294967296) := by
    rw [e1]
    generalize d0 * (n1 / d0) = p at h ⊢
    generalize n1 % d0 = r at h ⊢
    omega
  rw [e, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

theorem sp_back (x : UInt32) : x + UInt32.ofInt (-16) + 16 = x := by
  have := toNat_lt32 x
  udiv_pc_eq

/-- The path of `mid`: the dividend's high word is not 0 and the divisor's is 0. -/
theorem run_mid_path {a : UInt32} {b : Nat} {s : State}
    (cM : CodeAt code (a + UInt32.ofNat 52) (mid b))
    (cC : CodeAt code (a + UInt32.ofNat 112) count)
    (cP : CodeAt code (a + UInt32.ofNat 116) (pass b))
    (cS : CodeAt code (a + UInt32.ofNat 172) (sub b)) (cN : CodeAt code (a + UInt32.ofNat 200) next)
    (cD : CodeAt code (a + UInt32.ofNat 208) (done b)) (ha : a % 4 = 0)
    (hpc : s.pc = a + UInt32.ofNat 52) (hra : s.ra % 4 = 0) (hb : b ≤ 2048)
    (F : FrameRam P (s.base b - 16)) (h6 : s.x 6 = 0) (h5 : s.x 5 ≠ 0) :
    Returns P σ code b s (pair (s.x 3) (s.x 4)) (pair (s.x 5) (s.x 6)) 749 := by
  rw [← hpc] at cM
  obtain ⟨t0, r0, p0, base0, sp0, mem0, t03, t04, t05, t06, g0, tr0, rd0⟩ :=
    run_mid (P := P) (σ := σ) cM hb F h5
      (by rw [hpc, add_ofNat_add]; exact mod4_add ha (by decide))
  have hl := frameMem_loads s.mem (s.base b - 16) (s.x 1) (s.x 5) (s.x 6) (s.x 4 / s.x 5)
  rw [← mem0] at hl
  have hd0 : 0 < (s.x 5).toNat := by
    have : (s.x 5).toNat ≠ 0 := fun e => h5 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    omega
  have hD : pair (s.x 5) (s.x 6) = (s.x 5).toNat := by rw [h6, pair_lo]
  have hR : pair (t0.x 5) (t0.x 6) < pair (s.x 5) (s.x 6) := by
    rw [t05, t06, h6, pair_lo, pair_lo, UInt32.toNat_mod]
    exact Nat.mod_lt _ hd0
  obtain ⟨t, r1, pt, rat, spt, mt, tq, t4, tr, ht, ttr, trd⟩ := run_tail (P := P) (σ := σ)
    (d0 := s.x 5) (d1 := s.x 6) (q1 := s.x 4 / s.x 5) (ra0 := s.x 1) cC cP cS cN cD ha hb F
    (by rw [p0, hpc]; udiv_pc_eq) base0 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
    (by rw [← ra_eq_x1]; exact hra) hR
  have hV : pair (t0.x 5) (t0.x 6) * 4294967296 + (t0.x 3).toNat =
      (s.x 4).toNat % (s.x 5).toNat * 4294967296 + (s.x 3).toNat := by
    rw [t05, t06, h6, pair_lo, UInt32.toNat_mod, t03]
  have hN : pair (s.x 3) (s.x 4) = (s.x 4).toNat * 4294967296 + (s.x 3).toNat := rfl
  have hm := mid_arith (n0 := (s.x 3).toNat) (n1 := (s.x 4).toNat) hd0
  refine ⟨t, r0.trans r1, by rw [pt, ra_eq_x1], ?_, ?_,
    ⟨by rw [rat, ra_eq_x1], by rw [spt, sp0, sp_back], fun i hi => by rw [ht i hi, g0 i hi],
      by rw [ttr, tr0], by rw [trd, rd0]⟩,
    fun x hx => by rw [mt, mem0, frameMem_far hx]⟩
  · show (t.x 4).toNat * 4294967296 + (t.x 3).toNat = _
    rw [t4, tq, hD, hN, hV, UInt32.toNat_div]
    exact hm.1.symm
  · rw [tr, hD, hN, hV]
    exact hm.2.symm

/-- The path of `wide`: neither of the divisor's words is 0. -/
theorem run_wide_path {a : UInt32} {b : Nat} {s : State}
    (cW : CodeAt code (a + UInt32.ofNat 84) (wide b))
    (cC : CodeAt code (a + UInt32.ofNat 112) count)
    (cP : CodeAt code (a + UInt32.ofNat 116) (pass b))
    (cS : CodeAt code (a + UInt32.ofNat 172) (sub b)) (cN : CodeAt code (a + UInt32.ofNat 200) next)
    (cD : CodeAt code (a + UInt32.ofNat 208) (done b)) (ha : a % 4 = 0)
    (hpc : s.pc = a + UInt32.ofNat 84) (hra : s.ra % 4 = 0) (hb : b ≤ 2048)
    (F : FrameRam P (s.base b - 16)) (h6 : s.x 6 ≠ 0) :
    Returns P σ code b s (pair (s.x 3) (s.x 4)) (pair (s.x 5) (s.x 6)) 748 := by
  rw [← hpc] at cW
  obtain ⟨t0, r0, p0, base0, sp0, mem0, t03, t05, t06, g0, tr0, rd0⟩ :=
    run_wide (P := P) (σ := σ) cW hb F
  have hl := frameMem_loads s.mem (s.base b - 16) (s.x 1) (s.x 5) (s.x 6) 0
  rw [← mem0] at hl
  have hd1 : 0 < (s.x 6).toNat := by
    have : (s.x 6).toNat ≠ 0 := fun e => h6 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    omega
  have hR : pair (t0.x 5) (t0.x 6) < pair (s.x 5) (s.x 6) := by
    rw [t05, t06, pair_lo]
    have := toNat_lt32 (s.x 4)
    unfold pair
    omega
  obtain ⟨t, r1, pt, rat, spt, mt, tq, t4, tr, ht, ttr, trd⟩ := run_tail (P := P) (σ := σ)
    (d0 := s.x 5) (d1 := s.x 6) (q1 := 0) (ra0 := s.x 1) cC cP cS cN cD ha hb F
    (by rw [p0, hpc]; udiv_pc_eq) base0 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
    (by rw [← ra_eq_x1]; exact hra) hR
  have hV : pair (t0.x 5) (t0.x 6) * 4294967296 + (t0.x 3).toNat = pair (s.x 3) (s.x 4) := by
    rw [t05, t06, pair_lo, t03]
    rfl
  refine ⟨t, r0.trans r1, by rw [pt, ra_eq_x1], ?_, ?_,
    ⟨by rw [rat, ra_eq_x1], by rw [spt, sp0, sp_back], fun i hi => by rw [ht i hi, g0 i hi],
      by rw [ttr, tr0], by rw [trd, rd0]⟩,
    fun x hx => by rw [mt, mem0, frameMem_far hx]⟩
  · show (t.x 4).toNat * 4294967296 + (t.x 3).toNat = _
    rw [t4, tq, hV, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  · rw [tr, hV]

/-- From the routine's entry, with a nonzero divisor, the model returns the quotient and the
remainder of the pairs' numbers in at most `divBound` steps. -/
theorem udivmod64_nat {b : Nat} {s : State} (hc : CodeAt code s.pc (udivmod64 b))
    (ha : s.pc % 4 = 0) (hra : s.ra % 4 = 0) (hb : b ≤ 2048) (F : FrameRam P (s.base b - 16))
    (hd : pair (s.x 5) (s.x 6) ≠ 0) :
    Returns P σ code b s (pair (s.x 3) (s.x 4)) (pair (s.x 5) (s.x 6)) divBound := by
  obtain ⟨cT, cL, cB, cH, cM, cW, cC, cP, cS, cN, cD⟩ := udivmod64_pieces hc
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp cT
  by_cases h6 : s.x 6 = 0
  · have h5 : s.x 5 ≠ 0 := fun h5 => hd (by rw [h5, h6]; rfl)
    have r0 := steps_bne_not (P := P) (σ := σ) c0 (show s.x 6 = s.x 0 by rw [h6]; rfl)
    by_cases h4 : s.x 4 = 0
    · have r1 := steps_bne_not (P := P) (σ := σ) (s := { s with pc := s.pc + 4 }) c1
        (show s.x 4 = s.x 0 by rw [h4]; rfl)
      exact (Returns.back r0 (Returns.back r1
        (run_low (cL.at_eq (by udiv_pc_eq)) hra h4 h6 h5))).mono (by decide)
    · have r1 := steps_bne_taken (P := P) (σ := σ) (s := { s with pc := s.pc + 4 })
        (target := s.pc + UInt32.ofNat 52) c1 (by decide) (by decide) (by decide) (by udiv_pc_eq)
        (mod4_add ha (by decide)) (show s.x 4 ≠ s.x 0 by rw [State.x_zero]; exact h4)
      exact (Returns.back r0 (Returns.back r1
        (run_mid_path cM cC cP cS cN cD ha rfl hra hb F h6 h5))).mono (by decide)
  · obtain ⟨b0⟩ := CodeAt.cons.mp cB
    have r0 := steps_bne_taken (P := P) (σ := σ) (target := s.pc + UInt32.ofNat 24) c0
      (by decide) (by decide) (by decide) (by udiv_pc_eq) (mod4_add ha (by decide))
      (show s.x 6 ≠ s.x 0 by rw [State.x_zero]; exact h6)
    by_cases h5 : s.x 5 = 0
    · have r1 := steps_bne_not (P := P) (σ := σ) (s := { s with pc := s.pc + UInt32.ofNat 24 }) b0
        (show s.x 5 = s.x 0 by rw [h5]; rfl)
      exact (Returns.back r0 (Returns.back r1
        (run_high (cH.at_eq (by udiv_pc_eq)) hra h5 h6))).mono (by decide)
    · have r1 := steps_bne_taken (P := P) (σ := σ) (s := { s with pc := s.pc + UInt32.ofNat 24 })
        (target := s.pc + UInt32.ofNat 84) b0 (by decide) (by decide) (by decide) (by udiv_pc_eq)
        (mod4_add ha (by decide)) (show s.x 5 ≠ s.x 0 by rw [State.x_zero]; exact h5)
      exact (Returns.back r0 (Returns.back r1
        (run_wide_path cW cC cP cS cN cD ha rfl hra hb F h6))).mono (by decide)

theorem sub16_aligned {x : UInt32} (h : x % 4 = 0) : (x - 16) % 4 = 0 := by
  have h4 : x.toNat % 4 = 0 := by
    have := congrArg UInt32.toNat h
    simpa [UInt32.toNat_mod] using this
  have := toNat_lt32 x
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_mod, UInt32.toNat_sub, UInt32.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  omega

end Udiv

open Udiv in
/-- From the entry of `udivmod64 b` placed at `s.pc`, a multiple of 4, with the dividend `n` in x3
and x4 and a nonzero divisor `d` in x5 and x6, each with its low word first, a return address in
x1 that is a multiple of 4, a bias `b` of at most 2,048, a frame's base `s.base b` that is a
multiple of 4 and at least 16, and the 16 bytes below the base `Ram`, the model reaches the return
to x1 in at most `divBound` steps with Lean's `n / d` in x3 and x4 and `n % d` in x5 and x6,
keeping x1, x2, the registers above x7, the device trace, the read count, and every byte outside
the 16 bytes below the base. -/
theorem udivmod64_spec {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}
    {b : Nat} {s : State} {n d : UInt64} (hc : CodeAt code s.pc (udivmod64 b))
    (hpc : s.pc % 4 = 0) (hra : s.ra % 4 = 0) (hb : b ≤ 2048) (hal : s.base b % 4 = 0)
    (hroom : 16 ≤ (s.base b).toNat) (hram : ∀ j < 16, Ram P (s.base b - 16 + UInt32.ofNat j))
    (h3 : s.x 3 = n.toUInt32) (h4 : s.x 4 = (n >>> 32).toUInt32) (h5 : s.x 5 = d.toUInt32)
    (h6 : s.x 6 = (d >>> 32).toUInt32) (hd : d ≠ 0) :
    ∃ t, Steps P σ code divBound s t ∧ t.pc = s.ra ∧
      t.x 3 = (n / d).toUInt32 ∧ t.x 4 = ((n / d) >>> 32).toUInt32 ∧
      t.x 5 = (n % d).toUInt32 ∧ t.x 6 = ((n % d) >>> 32).toUInt32 ∧ Keeps s t ∧
      ∀ a : UInt32, a.toNat < (s.base b).toNat - 16 ∨ (s.base b).toNat ≤ a.toNat →
        t.mem a = s.mem a := by
  have hN : pair (s.x 3) (s.x 4) = n.toNat := by rw [h3, h4, pair_toUInt32]
  have hD : pair (s.x 5) (s.x 6) = d.toNat := by rw [h5, h6, pair_toUInt32]
  have hd' : pair (s.x 5) (s.x 6) ≠ 0 := by
    rw [hD]
    exact fun e => hd (UInt64.toNat_inj.mp e)
  obtain ⟨t, hr, hp, hq, hm, hk, hmem⟩ := udivmod64_nat (P := P) (σ := σ) hc hpc hra hb
    ⟨sub16_aligned hal, hram⟩ hd'
  rw [hN, hD, ← UInt64.toNat_div] at hq
  rw [hN, hD, ← UInt64.toNat_mod] at hm
  obtain ⟨q0, q1⟩ := eq_of_pair hq
  obtain ⟨m0, m1⟩ := eq_of_pair hm
  refine ⟨t, hr, hp, q0, q1, m0, m1, hk, fun a ha => hmem a ?_⟩
  have := toNat_lt32 a
  have := toNat_lt32 (s.base b)
  simp only [UInt32.toNat_sub, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end LeanExe.RV32
