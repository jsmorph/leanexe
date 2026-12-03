module

public import LeanExe.RV32.Proof.Machine
public import LeanExe.RV32.Gen

@[expose] public section

/-!
Words of the model's memory and the code that loads and stores them relative to x2, after
`LeanExe/M7/Proof/Memory.lean`.  `Ram P a` states that the byte at `a` is Normal memory and no
device's, and a word load or store at an address that is a multiple of 4 whose four bytes satisfy
it reads or writes memory.  `load32_store32` reads back the word that a store wrote, and
`load32_store32_far` states that a store leaves every word whose distance from it, modulo 2^32,
lies from 4 to 2^32 - 4.

Slot code is a list of register forms that write neither x1 nor x2 and of loads and stores
relative to x2, the loads into a register other than x1 and x2.  Every register form of the model
falls through and never stops it: `DIVU` and `REMU` by 0 give results, as the M chapter of the
specification states.  `slotRun` executes slot code without the checks of the loads and stores,
and `steps_slots` shows that the model runs placed slot code whose accesses pass the checks to the
state that `slotRun` gives, one step for each instruction, with x1, x2, the device trace, and the
read count as they were.
-/

namespace LeanExe.RV32

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The byte at `a` is Normal memory and no device's. -/
def Ram (P : Platform) (a : UInt32) : Prop := P.normal a = true ∧ P.device a = false

/-- A word load or store at `a` reads or writes memory. -/
def WordOk (P : Platform) (a : UInt32) : Prop :=
  a % 4 = 0 ∧ P.device a = false ∧ P.mapped a 4 = true

theorem toNat_lt32 (x : UInt32) : x.toNat < 4294967296 := x.toNat_lt_size

theorem store32_far {m : UInt32 → UInt8} {a v b : UInt32} (h : ¬ b - a < 4) :
    store32 m a v b = m b := by
  simp only [store32, h, ↓reduceIte]

theorem toNat_sub_add32 (a b k : UInt32) :
    (b + k - a).toNat = ((b - a).toNat + k.toNat) % 4294967296 := by
  have := toNat_lt32 a
  have := toNat_lt32 b
  have := toNat_lt32 k
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_sub]
  simp only [Nat.reducePow]
  omega

/-- A word store at `a` leaves the word at `b` when the distance from `a` to `b`, modulo 2^32,
lies from 4 to 2^32 - 4. -/
theorem load32_store32_far {m : UInt32 → UInt8} {a v b : UInt32} (h1 : 4 ≤ (b - a).toNat)
    (h2 : (b - a).toNat ≤ 4294967292) : load32 (store32 m a v) b = load32 m b := by
  have hk : ∀ k : UInt32, k.toNat < 4 → ¬ b + k - a < 4 := fun k hk => by
    rw [UInt32.lt_iff_toNat_lt, toNat_sub_add32, show (4 : UInt32).toNat = 4 from rfl]
    omega
  have h0 : ¬ b - a < 4 := by
    rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl]
    omega
  unfold load32
  rw [store32_far h0, store32_far (hk 1 (by decide)), store32_far (hk 2 (by decide)),
    store32_far (hk 3 (by decide))]

theorem or_add_shift {x y k : Nat} (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- The four bytes of a word, each shifted to its place, combine to the word. -/
theorem bytes_combine (n : Nat) (hn : n < 4294967296) :
    n % 256 ||| n / 256 % 256 * 256 ||| n / 65536 % 256 * 65536 ||| n / 16777216 % 256 * 16777216
      = n := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, or_add_shift (by omega),
    show (65536 : Nat) = 2 ^ 16 from rfl, or_add_shift (by omega),
    show (16777216 : Nat) = 2 ^ 24 from rfl, or_add_shift (by omega)]
  omega

/-- Byte `k` of `v`, as `store32` writes it, as a number. -/
theorem toNat_byte (v c : UInt32) (k : Nat) (hc : c.toNat = k) (hk : k < 4) :
    ((v >>> (c * 8)).toUInt8.toUInt32).toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_mul, hc,
    show (8 : UInt32).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow,
    show k * 8 % 2 ^ 32 % 32 = 8 * k by omega]

theorem toNat_shiftLeft32 (x j : UInt32) (n : Nat) (hj : j.toNat = n) (hn : n < 32)
    (hx : x.toNat * 2 ^ n < 4294967296) : (x <<< j).toNat = x.toNat * 2 ^ n := by
  rw [UInt32.toNat_shiftLeft, hj, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]
  exact Nat.mod_eq_of_lt hx

/-- A load of the word that a store wrote reads it back. -/
theorem load32_store32 (m : UInt32 → UInt8) (a v : UInt32) : load32 (store32 m a v) a = v := by
  have e : ∀ k : UInt32, a + k - a = k := fun k => by
    rw [UInt32.add_comm, UInt32.add_sub_cancel]
  have hs : ∀ k : UInt32, k < 4 → store32 m a v (a + k) = (v >>> (k * 8)).toUInt8 := fun k hk => by
    simp only [store32, e, hk, ↓reduceIte]
  have h0 : store32 m a v a = (v >>> ((0 : UInt32) * 8)).toUInt8 := by
    simp only [store32, UInt32.sub_self, show (0 : UInt32) < 4 from by decide, ↓reduceIte]
  unfold load32
  rw [h0, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
  apply UInt32.toNat_inj.mp
  have hv := toNat_lt32 v
  have b0 := toNat_byte v 0 0 rfl (by decide)
  have b1 := toNat_byte v 1 1 rfl (by decide)
  have b2 := toNat_byte v 2 2 rfl (by decide)
  have b3 := toNat_byte v 3 3 rfl (by decide)
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.reducePow, Nat.reduceMul]
    at b0 b1 b2 b3
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
    toNat_shiftLeft32 _ 8 8 rfl (by decide) (by rw [b1]; simp only [Nat.reducePow]; omega),
    toNat_shiftLeft32 _ 16 16 rfl (by decide) (by rw [b2]; simp only [Nat.reducePow]; omega),
    toNat_shiftLeft32 _ 24 24 rfl (by decide) (by rw [b3]; simp only [Nat.reducePow]; omega),
    b0, b1, b2, b3]
  exact bytes_combine _ hv

theorem mod4_add {sp : UInt32} {o : Nat} (hsp : sp % 4 = 0) (ho : o % 4 = 0) :
    (sp + UInt32.ofNat o) % 4 = 0 := by
  have h : sp.toNat % 4 = 0 := by
    have := congrArg UInt32.toNat hsp
    simpa [UInt32.toNat_mod] using this
  have := toNat_lt32 sp
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_mod, UInt32.toNat_add, UInt32.toNat_ofNat',
    show (4 : UInt32).toNat = 4 from rfl, show (0 : UInt32).toNat = 0 from rfl, Nat.reducePow]
  omega

/-- The word at `sp + o` of a region of `n` bytes of `Ram` from `sp`, with `sp` and `o` multiples
of 4 and `o + 4 ≤ n`, passes the checks of a load and a store. -/
theorem wordOk_of_ram {sp : UInt32} {n o : Nat} (hram : ∀ j < n, Ram P (sp + UInt32.ofNat j))
    (hsp : sp % 4 = 0) (ho : o % 4 = 0) (hn : o + 4 ≤ n) : WordOk P (sp + UInt32.ofNat o) := by
  refine ⟨mod4_add hsp ho, (hram o (by omega)).2, ?_⟩
  unfold Platform.mapped
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [add_ofNat_add]
  exact (hram (o + i) (by omega)).1

/-! ## Registers -/

namespace State

theorem x_zero (s : State) : s.x 0 = 0 := rfl

theorem x_succ (s : State) (r : Fin 8) (h : r.val ≠ 0) :
    s.x r = s.regs ⟨r.val - 1, by omega⟩ := by
  simp [State.x, h]

theorem x_setX_same (s : State) (r : Fin 8) (v : UInt32) (h : r.val ≠ 0) :
    (s.setX r v).x r = v := by
  unfold State.x State.setX
  simp only [h, ↓reduceIte, ↓reduceDIte, show r.val - 1 + 1 = r.val from by omega]

theorem x_setX_ne (s : State) {r e : Fin 8} (v : UInt32) (h : e ≠ r) :
    (s.setX r v).x e = s.x e := by
  have h' : e.val ≠ r.val := fun h' => h (Fin.ext h')
  unfold State.x State.setX
  by_cases hr : r.val = 0
  · simp [hr]
  · by_cases he : e.val = 0
    · simp [he]
    · simp only [hr, he, ↓reduceIte, ↓reduceDIte, show ¬ (e.val - 1 + 1 = r.val) from by omega]

theorem setX_mem (s : State) (r : Fin 8) (v : UInt32) : (s.setX r v).mem = s.mem := by
  unfold State.setX; split <;> rfl

theorem setX_pc (s : State) (r : Fin 8) (v : UInt32) : (s.setX r v).pc = s.pc := by
  unfold State.setX; split <;> rfl

theorem setX_trace (s : State) (r : Fin 8) (v : UInt32) : (s.setX r v).trace = s.trace := by
  unfold State.setX; split <;> rfl

theorem setX_reads (s : State) (r : Fin 8) (v : UInt32) : (s.setX r v).reads = s.reads := by
  unfold State.setX; split <;> rfl

/-- A write of register `r` keeps every register of the model state's `regs` but `r`'s. -/
theorem setX_regs_ne (s : State) (r : Fin 8) (v : UInt32) (i : Fin 31) (h : i.val + 1 ≠ r.val) :
    (s.setX r v).regs i = s.regs i := by
  unfold State.setX; split
  · rfl
  · simp [h]

end State

/-- The registers x1 and x2 and those above x7 keep their values. -/
structure Keeps (s t : State) : Prop where
  ra : t.ra = s.ra
  sp : t.sp = s.sp
  high : ∀ i : Fin 31, 7 ≤ i.val → t.regs i = s.regs i
  trace : t.trace = s.trace
  reads : t.reads = s.reads

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Keeps.trans {s t u : State} (h1 : Keeps s t) (h2 : Keeps t u) : Keeps s u :=
  ⟨h2.ra.trans h1.ra, h2.sp.trans h1.sp, fun i hi => (h2.high i hi).trans (h1.high i hi),
    h2.trace.trans h1.trace, h2.reads.trans h1.reads⟩

/-- A write of a register other than x1 and x2 keeps them. -/
theorem Keeps.setX {s t : State} (h : Keeps s t) {r : Fin 8} (v : UInt32) (h1 : r.val ≠ 1)
    (h2 : r.val ≠ 2) : Keeps s (t.setX r v) :=
  ⟨by rw [← h.ra]; exact t.setX_regs_ne r v 0 (by simp; omega),
    by rw [← h.sp]; exact t.setX_regs_ne r v 1 (by simp; omega),
    fun i hi => by rw [t.setX_regs_ne r v i (by have := r.isLt; omega)]; exact h.high i hi,
    by rw [t.setX_trace]; exact h.trace, by rw [t.setX_reads]; exact h.reads⟩

theorem Keeps.withPc {s t : State} (h : Keeps s t) (p : UInt32) : Keeps s { t with pc := p } :=
  ⟨h.ra, h.sp, h.high, h.trace, h.reads⟩

theorem Keeps.withMem {s t : State} (h : Keeps s t) (m : UInt32 → UInt8) (p : UInt32) :
    Keeps s { t with mem := m, pc := p } :=
  ⟨h.ra, h.sp, h.high, h.trace, h.reads⟩

/-! ## Slot code -/

/-- The register that `i` writes, for a form that writes one. -/
def Instr.dest : Instr → Option (Fin 8)
  | .add d .. | .sub d .. | .and d .. | .or d .. | .xor d .. | .sll d .. | .srl d .. | .sra d ..
  | .slt d .. | .sltu d .. | .mul d .. | .mulhu d .. | .divu d .. | .remu d .. | .addi d ..
  | .andi d .. | .ori d .. | .xori d .. | .slti d .. | .sltiu d .. | .slli d .. | .srli d ..
  | .srai d .. | .lui d .. | .lw d .. | .jal d .. | .jalr d .. => some d
  | _ => none

/-- The register forms: every form but the loads, stores, branches, jumps, and `FENCE.I`. -/
def Instr.regForm : Instr → Bool
  | .lw .. | .sw .. | .beq .. | .bne .. | .blt .. | .bge .. | .bltu .. | .bgeu .. | .jal ..
  | .jalr .. | .fencei => false
  | _ => true

/-- The forms of slot code: the register forms, the loads relative to x2, and the stores relative
to x2, each writing neither x1 nor x2. -/
def Instr.slotForm (i : Instr) : Bool :=
  (match i with
    | .lw _ n _ | .sw _ n _ _ => n.val == 2
    | i => i.regForm) &&
  match i.dest with
  | some d => d.val != 1 && d.val != 2
  | none => true

/-- The immediate of the load or store `i`, which slot code makes relative to x2. -/
def Instr.slotImm : Instr → Option UInt32
  | .lw _ _ imm => some (sext 12 imm.val)
  | .sw _ _ imm7 imm5 => some (sext 12 (imm7.val * 32 + imm5.val))
  | _ => none

/-- The instructions `is` are slot code whose loads and stores address words that pass the
checks at `x2` plus their immediates. -/
def SlotsOk (P : Platform) (x2 : UInt32) (is : List Instr) : Prop :=
  ∀ i ∈ is, i.slotForm = true ∧ ∀ o, i.slotImm = some o → WordOk P (x2 + o)

/-- The state after the instruction `i` of slot code, with its load or store done without the
checks. -/
def slotStep (P : Platform) (σ : Nat → UInt32) (i : Instr) (s : State) : State :=
  match i with
  | .lw t _ imm => { s.setX t (load32 s.mem (s.sp + sext 12 imm.val)) with pc := s.pc + 4 }
  | .sw t _ imm7 imm5 =>
      { s with
        mem := store32 s.mem (s.sp + sext 12 (imm7.val * 32 + imm5.val)) (s.x t)
        pc := s.pc + 4 }
  | i => (exec P σ i s).getD s

/-- The state after the slot code `is`, executed from `s` without the checks of its loads and
stores. -/
def slotRun (P : Platform) (σ : Nat → UInt32) (is : List Instr) (s : State) : State :=
  is.foldl (fun t i => slotStep P σ i t) s

theorem slotRun_nil (s : State) : slotRun P σ [] s = s := rfl

theorem slotRun_cons (i : Instr) (is : List Instr) (s : State) :
    slotRun P σ (i :: is) s = slotRun P σ is (slotStep P σ i s) := rfl

theorem slotRun_append (l1 l2 : List Instr) (s : State) :
    slotRun P σ (l1 ++ l2) s = slotRun P σ l2 (slotRun P σ l1 s) := by
  simp [slotRun, List.foldl_append]

theorem sp_eq_x2 (s : State) : s.sp = s.x 2 := rfl

theorem add4_after (a : UInt32) (n : Nat) :
    a + 4 + UInt32.ofNat (4 * n) = a + UInt32.ofNat (4 * (n + 1)) := by
  rw [UInt32.add_assoc]
  congr 1
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (4 : UInt32).toNat = 4 from rfl,
    Nat.reducePow]
  omega

theorem ra_eq_x1 (s : State) : s.ra = s.x 1 := rfl

/-- A step of slot code whose load or store passes the checks is the model's execution of it, and
it keeps x1, x2, the registers above x7, the device trace, and the read count. -/
theorem exec_slotStep {i : Instr} {s : State} (hf : i.slotForm = true)
    (hw : ∀ o, i.slotImm = some o → WordOk P (s.sp + o)) :
    exec P σ i s = some (slotStep P σ i s) ∧ Keeps s (slotStep P σ i s) ∧
      (slotStep P σ i s).pc = s.pc + 4 := by
  cases i
  case lw t n imm =>
    have hn : n = 2 := by simp [Instr.slotForm, Instr.dest] at hf; exact Fin.ext hf.1
    subst hn
    obtain ⟨h4, hd, hm⟩ := hw _ rfl
    have ht : t.val ≠ 1 ∧ t.val ≠ 2 := by
      simp [Instr.slotForm, Instr.dest] at hf; omega
    refine ⟨?_, ((Keeps.refl s).setX _ ht.1 ht.2).withPc _, rfl⟩
    simp only [exec, loadWord, ← sp_eq_x2, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, Option.map_some, slotStep]
  case sw t n imm7 imm5 =>
    have hn : n = 2 := by simp [Instr.slotForm, Instr.dest] at hf; exact Fin.ext hf
    subst hn
    obtain ⟨h4, hd, hm⟩ := hw _ rfl
    refine ⟨?_, (Keeps.refl s).withMem
      (store32 s.mem (s.sp + sext 12 (imm7.val * 32 + imm5.val)) (s.x t)) (s.pc + 4), rfl⟩
    simp only [exec, storeWord, ← sp_eq_x2, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, Option.map_some, slotStep]
  all_goals first
    | (simp [Instr.slotForm, Instr.regForm] at hf; done)
    | (rename_i d _ _
       have hd : d.val ≠ 1 ∧ d.val ≠ 2 := by simp [Instr.slotForm, Instr.dest] at hf; omega
       exact ⟨by simp [slotStep, exec], ((Keeps.refl s).setX _ hd.1 hd.2).withPc _, rfl⟩)
    | (rename_i d _
       have hd : d.val ≠ 1 ∧ d.val ≠ 2 := by simp [Instr.slotForm, Instr.dest] at hf; omega
       exact ⟨by simp [slotStep, exec], ((Keeps.refl s).setX _ hd.1 hd.2).withPc _, rfl⟩)

/-- Placed slot code whose loads and stores pass the checks takes the model, in one step for each
instruction, to the state that `slotRun` gives, at the address after the code, with x1, x2, the
registers above x7, the device trace, and the read count as they were. -/
theorem steps_slots {is : List Instr} {s : State} (hok : SlotsOk P s.sp is)
    (hc : CodeAt code s.pc is) :
    Steps P σ code is.length s (slotRun P σ is s) ∧
      (slotRun P σ is s).pc = s.pc + UInt32.ofNat (4 * is.length) ∧ Keeps s (slotRun P σ is s) := by
  induction is generalizing s with
  | nil => exact ⟨.refl _, by rw [slotRun_nil]; simp, Keeps.refl _⟩
  | cons i is ih =>
      obtain ⟨hf, hw⟩ := hok i List.mem_cons_self
      obtain ⟨he, hk, hpc⟩ := exec_slotStep (P := P) (σ := σ) hf hw
      have hok' : SlotsOk P (slotStep P σ i s).sp is := by
        rw [hk.sp]; exact fun j hj => hok j (List.mem_cons_of_mem _ hj)
      obtain ⟨hci, hcs⟩ := CodeAt.cons.mp hc
      rw [← hpc] at hcs
      obtain ⟨r, p, k⟩ := ih hok' hcs
      rw [slotRun_cons]
      refine ⟨steps_exec hci he r, ?_, hk.trans k⟩
      rw [p, hpc, List.length_cons, add4_after]

end LeanExe.RV32
