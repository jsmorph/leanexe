module

public import LeanExe.RV32.Proof.Init
public import LeanExe.RV32.Proof.Boot
public import LeanExe.RV32.Proof.Main
public import TestSupport.RV32.Esp32c3
public import TestSupport.RV32.Oled

@[expose] public section

/-!
The ESP32-C3 board's image run from SRAM, from reset to the program's entry in SRAM, in the
model.  The references are to the ESP32-C3 Technical Reference Manual, version 1.4 (the TRM).

`wdt_ok` and `i2c_ok` state that every access of the watchdogs' list `wdtOps` and of I2C0's list
`i2cOps` names an aligned word of the platform's device space, `0x60000000` to `0x600D0FFF`, which
`platform` and `sramPlatform` share.  `wdt_trace` and `i2c_trace` give their traces as lists of
accesses, where `σ 0` is the value that the list's read-modify-write reads:
`RTC_CNTL_SWD_CONF_REG` with bit 31 set in the watchdogs' list, and `SYSTEM_PERIP_CLK_EN0_REG`
with bit 7 set in I2C0's.

`Reset entry b` of `LeanExe/RV32/Proof/Boot.lean` states that `b` is the state at the direct
boot's entry `0x42000008` with an empty trace and no read done, every register and byte of memory
arbitrary (TRM section 7.2), and `Flash code n len` that the code map holds the words of the
file's `len` bytes, the number `n`, from `flashBase`, `0x42000000`, where the ROM maps the flash
for instruction fetches.  `codeAt_entry` places the instructions of a direct-boot image whose
bytes the file holds at the entry.

`run_copyWords` runs the copy of words to SRAM 1's data bus: each word's store reaches memory
when the four bytes of its address are Normal memory, and afterwards `load32` at
`a + 4 (i + k)` gives word `k`, while every byte outside the copied words keeps its value.
`run_jump` runs `FENCE.I`, which only advances the program counter, and the jump to `sramCode`.
`sram_boot` runs an image that `sramFileOk` checks from `Reset entry` under `platform`, whose
Normal memory includes the program's room `0x3FC80000` to `0x3FC9FFFF`, through the setting of
SP, the initialization `ops`, the copy, and the jump: at `sramCode` SP holds `stackTop`, the
trace is `initTrace ops σ`, and memory holds the program's words from `sramCodeData`.  The fetch
at `sramCode + 4 i` of the word that the copy stored at `sramCodeData + 4 i` is TRM section 3.3.2,
outside the model, so the program's phase takes a code map that holds the program at `sramCode`
and the platform `sramPlatform`, which excludes the program's room.  `sram_ready` gives, for
every state at `sramCode` with SP at `stackTop`, the premises of `main_run` over the stack, the
area, and the device window under `sramPlatform`.
-/

namespace TestSupport.RV32.Esp32c3

open LeanExe.RV32 TestSupport.RV32.Display

/-- Every access of the watchdogs' initialization names a device register. -/
theorem wdt_ok : ∀ op ∈ wdtOps, OpOk platform op := by decide

/-- Every access of I2C0's initialization names a device register. -/
theorem i2c_ok : ∀ op ∈ i2cOps, OpOk platform op := by decide

theorem initReads_wdt : initReads wdtOps = 1 := rfl

theorem initReads_i2c : initReads i2cOps = 1 := rfl

/-- The watchdogs' accesses, where `σ 0` is the value read from `RTC_CNTL_SWD_CONF_REG`. -/
theorem wdt_trace (σ : Nat → UInt32) :
    initTrace wdtOps σ =
      [.write 0x600080A8 0x50D83AA1, .write 0x60008090 0, .write 0x600080A8 0,
        .write 0x600080B0 0x8F1D312A, .read 0x600080AC (σ 0),
        .write 0x600080AC (σ 0 ||| 0x80000000), .write 0x600080B0 0,
        .write 0x6001F064 0x50D83AA1, .write 0x6001F048 0x00400000, .write 0x6001F064 0] := by
  simp [wdtOps, wdtKey, swdKey, initTrace, opTrace, opReads]

/-- I2C0's accesses, where `σ 0` is the value read from `SYSTEM_PERIP_CLK_EN0_REG`. -/
theorem i2c_trace (σ : Nat → UInt32) :
    initTrace i2cOps σ =
      [.read 0x600C0010 (σ 0), .write 0x600C0010 (σ 0 ||| 0x80),
        .write 0x60013054 0x200013, .write 0x60013004 0x31B,
        .write 0x60013000 49, .write 0x60013040 49, .write 0x60013044 49, .write 0x60013048 49,
        .write 0x6001304C 49, .write 0x60013030 10, .write 0x60013034 24,
        .write 0x60013038 9246, .write 0x60013084 50,
        .write 0x60013018 0x708B, .write 0x60013018 0x408B, .write 0x60013050 0x377,
        .write 0x60013024 0x3FFFF, .write 0x60013004 0xB1B,
        .write 0x60004088 4, .write 0x6000408C 4, .write 0x60004568 0x236,
        .write 0x6000456C 0x235, .write 0x60004228 0x46, .write 0x6000422C 0x45,
        .write 0x60004024 0x60, .write 0x60009018 0x1B00, .write 0x6000901C 0x1B00] := by
  simp [i2cOps, initTrace, opTrace]


/-! ## Reset and the flash -/

/-- The code map holds the words of the file's `len` bytes, the number `n`, from `flashBase`,
where the ROM maps the flash for instruction fetches. -/
def Flash (code : UInt32 → Option UInt32) (n len : Nat) : Prop := FileAt code n len flashBase

theorem flatMap_encode : ∀ is : List Instr,
    imageBytes is = (is.map encode).flatMap wordBytes
  | [] => rfl
  | i :: is => by
      rw [imageBytes, List.flatMap_cons, List.map_cons, List.flatMap_cons, ← imageBytes,
        flatMap_encode is]

theorem directBytes_eq (is : List Instr) :
    directBytes is = (magic ++ is.map encode).flatMap wordBytes := by
  rw [directBytes, flatMap_encode, List.flatMap_append]

theorem toNat_ofNat32 {n : Nat} (h : n < 4294967296) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' h

/-- The instructions of a direct-boot image whose bytes the file holds lie at the entry. -/
theorem codeAt_entry {code : UInt32 → Option UInt32} {is : List Instr} {n len : Nat}
    (hn : LeanExe.FileNat.natOfBytes (directBytes is) = n) (hl : (directBytes is).length = len)
    (hf : Flash code n len) : CodeAt code entry is := by
  intro k hk
  rw [directBytes_eq] at hn hl
  have hm : magic.length = 2 := rfl
  have h := code_of_file hn hl hf (k + 2)
    (by rw [List.length_append, List.length_map, hm]; omega)
  have ha : flashBase + UInt32.ofNat (4 * (k + 2)) = entry + 4 * UInt32.ofNat k := by
    rw [four_mul_ofNat, show entry = flashBase + UInt32.ofNat 8 from rfl, add_ofNat_add,
      show 8 + 4 * k = 4 * (k + 2) by omega]
  rw [ha] at h
  rw [h, List.getElem_append_right (by rw [hm]; omega)]
  simp only [hm, Nat.add_sub_cancel, List.getElem_map]

theorem sramFileOk_ok {B : Boot} {m : Wasm.Module} {k : Nat} {s0 : List UInt64} {n len : Nat}
    (hk : sramFileOk B m k s0 n len = true) :
    ∃ prog, genProgram m k s0 sramCode sramLimit devBase 0 0 udivmod64 = .ok prog ∧
      4 * prog.length ≤ sramCodeSize ∧
      LeanExe.FileNat.natOfBytes (directBytes (sramBoot B prog)) = n ∧
      (directBytes (sramBoot B prog)).length = len := by
  unfold sramFileOk at hk
  split at hk
  · rename_i bytes hb
    simp only [Bool.and_eq_true, beq_iff_eq, LeanExe.FileNat.natOfBytesPaired_eq] at hk
    unfold sramImage at hb
    rw [except_bind_ok] at hb
    obtain ⟨prog, hg, hb⟩ := hb
    by_cases hs : 4 * prog.length > sramCodeSize
    · simp [hs] at hb
    · simp only [hs, ↓reduceIte] at hb
      have hb' := except_pure_ok.mp hb
      subst hb'
      exact ⟨prog, hg, by omega, hk.1, hk.2⟩
  · cases hk

/-! ## The copy -/

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The middle of the 4 KiB block of `addr` plus the 12-bit offset of `addr` from it, which
`copyWords` stores with, is `addr`. -/
theorem copy_addr (addr : Nat) :
    UInt32.ofNat (addr / 4096 * 4096 + 2048) +
      sext 12 (imm12 (((addr % 4096 : Nat) : Int) - 2048)).val = UInt32.ofNat addr := by
  rw [sext_imm12 (by omega) (by omega)]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', toNat_ofInt32]
  simp only [Nat.reducePow]
  omega

theorem load32_congr {m1 m2 : UInt32 → UInt8} {a : UInt32}
    (h : ∀ j < 4, m1 (a + UInt32.ofNat j) = m2 (a + UInt32.ofNat j)) :
    load32 m1 a = load32 m2 a := by
  have h0 : m1 a = m2 a := by
    have := h 0 (by decide)
    rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] at this
  have h1 : m1 (a + 1) = m2 (a + 1) := h 1 (by decide)
  have h2 : m1 (a + 2) = m2 (a + 2) := h 2 (by decide)
  have h3 : m1 (a + 3) = m2 (a + 3) := h 3 (by decide)
  simp only [load32, h0, h1, h2, h3]

/-- A store at `a` leaves a byte that lies below `a` or at least 4 above it. -/
theorem store32_off {m : UInt32 → UInt8} {a v b : UInt32} (ha : a.toNat + 4 < 4294967296)
    (hb : b.toNat < a.toNat ∨ a.toNat + 4 ≤ b.toNat) : store32 m a v b = m b := by
  apply store32_far
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub, show (4 : UInt32).toNat = 4 from rfl]
  have := toNat_lt32 b
  omega

/-- The block register of the stores of a word: after the `LUI` and `ADDI` that `copyWords` emits
when x5 does not hold the middle of the word's 4 KiB block, x5 holds it. -/
theorem run_block {s : State} {q : Nat} {cur : Option Nat} {rest : List Instr}
    (hq : q * 4096 + 2048 < 4294967296)
    (hcur : ∀ q', cur = some q' → s.x 5 = UInt32.ofNat (q' * 4096 + 2048))
    (hc : CodeAt code s.pc ((if cur = some q then [] else liWord 5 (q * 4096 + 2048)) ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat
        (4 * (if cur = some q then [] else liWord 5 (q * 4096 + 2048)).length) ∧
      Keeps s t ∧ t.mem = s.mem ∧ t.x 5 = UInt32.ofNat (q * 4096 + 2048) := by
  by_cases h : cur = some q
  · simp only [h, ↓reduceIte] at hc ⊢
    refine ⟨s, .refl _, hc, ?_, Keeps.refl s, rfl, hcur q h⟩
    rw [List.length_nil, Nat.mul_zero]
    exact (UInt32.add_zero _).symm
  · simp only [h, ↓reduceIte] at hc ⊢
    obtain ⟨t, r, c, p, k, m, x, -⟩ := run_liWord (P := P) (σ := σ) (d := 5) (by decide) hq hc
    exact ⟨t, r, c, by rw [p]; rfl, k, m, x⟩

/-- The copy of the words `ws` from word `i` of the bytes at `a`, a multiple of 4 whose words lie
below `2 ^ 32 - 2048`, where every byte of those words is Normal memory and x5 holds the middle of
the block of `cur` when `cur` names one: it ends after its code with x1, SP, the registers above
x7, the trace, and the read count as they were, every copied word in memory, and every other byte
unchanged. -/
theorem run_copyWords {a : Nat} (ha : a % 4 = 0) :
    ∀ (ws : List UInt32) (i : Nat) (cur : Option Nat) (s : State) (rest : List Instr),
    CodeAt code s.pc (copyWords a i cur ws ++ rest) →
    (∀ q, cur = some q → s.x 5 = UInt32.ofNat (q * 4096 + 2048)) →
    a + 4 * (i + ws.length) + 2048 < 4294967296 →
    (∀ j < 4 * ws.length, Ram P (UInt32.ofNat (a + 4 * i + j))) →
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (copyWords a i cur ws).length) ∧ Keeps s t ∧
      (∀ k (hk : k < ws.length), load32 t.mem (UInt32.ofNat (a + 4 * (i + k))) = ws[k]) ∧
      ∀ b : UInt32, (b.toNat < a + 4 * i ∨ a + 4 * (i + ws.length) ≤ b.toNat) →
        t.mem b = s.mem b
  | [], i, cur, s, rest, hc, _, _, _ => by
      refine ⟨s, .refl _, hc, ?_, Keeps.refl s, fun k hk => absurd hk (by simp),
        fun _ _ => rfl⟩
      show s.pc = s.pc + UInt32.ofNat 0
      exact (UInt32.add_zero _).symm
  | w :: ws, i, cur, s, rest, hc, hcur, hfit, hram => by
      simp only [List.length_cons] at hfit hram
      have hcode : copyWords a i cur (w :: ws) =
          (if cur = some ((a + 4 * i) / 4096) then []
            else liWord 5 ((a + 4 * i) / 4096 * 4096 + 2048)) ++
          (movConst 6 w.toNat ++ (swImm (constReg 6 w.toNat) 5
            (imm12 (((a + 4 * i) % 4096 : Nat) - 2048 : Int)) ::
            copyWords a (i + 1) (some ((a + 4 * i) / 4096)) ws)) := by
        simp only [copyWords, List.append_assoc, List.cons_append, List.nil_append]
      rw [hcode, List.append_assoc, List.append_assoc, List.cons_append] at hc
      obtain ⟨t1, r1, c1, p1, k1, m1, x1⟩ :=
        run_block (P := P) (σ := σ) (q := (a + 4 * i) / 4096) (by omega) hcur hc
      obtain ⟨t2, r2, c2, p2, k2, m2, v2, n2⟩ :=
        run_movConst (P := P) (σ := σ) (d := 6) (by decide) (toNat_lt32 w) c1
      rw [UInt32.ofNat_toNat] at v2
      have haddr : t2.x 5 + sext 12 (imm12 (((a + 4 * i) % 4096 : Nat) - 2048 : Int)).val =
          UInt32.ofNat (a + 4 * i) := by
        rw [n2 5 (by decide), x1]
        exact copy_addr _
      have hA : (UInt32.ofNat (a + 4 * i)).toNat = a + 4 * i := toNat_ofNat32 (by omega)
      have hwo :
          WordOk P (t2.x 5 + sext 12 (imm12 (((a + 4 * i) % 4096 : Nat) - 2048 : Int)).val) := by
        rw [haddr]
        have := wordOk_of_ram (P := P) (sp := UInt32.ofNat (a + 4 * i)) (n := 4) (o := 0)
          (fun j hj => by rw [← UInt32.ofNat_add]; exact hram j (by omega))
          (mod4_of_toNat (by rw [hA]; omega)) rfl (by omega)
        rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] at this
      have e3 := exec_sw_ok (P := P) (σ := σ) (s := t2) (t := constReg 6 w.toNat) (n := 5) hwo
      rw [haddr, v2] at e3
      obtain ⟨r3, c3⟩ := reach_one c2 e3 rfl
      generalize hu : ({ t2 with
        mem := store32 t2.mem (UInt32.ofNat (a + 4 * i)) w
        pc := t2.pc + 4 } : State) = u at r3 c3
      have k3 : Keeps t2 u := by rw [← hu]; exact (Keeps.refl t2).withMem _ _
      have um : u.mem = store32 s.mem (UInt32.ofNat (a + 4 * i)) w := by
        rw [← hu]
        show store32 t2.mem _ w = _
        rw [m2, m1]
      have u5 : u.x 5 = UInt32.ofNat ((a + 4 * i) / 4096 * 4096 + 2048) := by
        rw [← hu, State.x_withMem, n2 5 (by decide), x1]
      have up : u.pc = t2.pc + 4 := by rw [← hu]
      obtain ⟨t, r, c, p, k, hl, ho⟩ := run_copyWords ha ws (i + 1) _ u rest c3
        (fun q hq => by cases hq; exact u5) (by omega)
        (fun j hj => by
          rw [show a + 4 * (i + 1) + j = a + 4 * i + (4 + j) by omega]
          exact hram _ (by omega))
      refine ⟨t, r1.trans (r2.trans (r3.trans r)), c, ?_, k1.trans (k2.trans (k3.trans k)),
        fun kk hk => ?_, fun b hb => ?_⟩
      · rw [p, up, p2, p1, hcode]
        simp only [List.length_append, List.length_cons]
        rw [show (4 : UInt32) = UInt32.ofNat 4 from rfl, add_ofNat_add, add_ofNat_add,
          add_ofNat_add]
        congr 2
        omega
      · cases kk with
        | zero =>
            rw [List.getElem_cons_zero, Nat.add_zero]
            rw [load32_congr (m2 := u.mem) fun j hj => by
              rw [← UInt32.ofNat_add]
              exact ho _ (Or.inl (by rw [toNat_ofNat32 (by omega)]; omega))]
            rw [um, load32_store32]
        | succ kk =>
            rw [List.getElem_cons_succ, ← hl kk (by simpa using hk)]
            congr 2
            omega
      · simp only [List.length_cons] at hb
        rw [ho b (by omega), um]
        exact store32_off (by rw [hA]; omega) (by rw [hA]; omega)

/-- `FENCE.I`, `LUI` and `ADDI` of x5, and `JALR x0` reach `sramCode`. -/
theorem run_jump {s : State}
    (hc : CodeAt code s.pc (.fencei :: (liWord 5 sramCode.toNat ++ [.jalr 0 5 0]))) :
    ∃ t, Reach P σ code s t ∧ t.pc = sramCode ∧ Keeps s t ∧ t.mem = s.mem := by
  obtain ⟨r1, c1⟩ := reach_one (P := P) (σ := σ) (u := { s with pc := s.pc + 4 }) hc rfl rfl
  obtain ⟨t2, r2, c2, -, k2, m2, x2, -⟩ :=
    run_liWord (P := P) (σ := σ) (d := 5) (by decide) (toNat_lt32 sramCode) c1
  rw [UInt32.ofNat_toNat] at x2
  have e : exec P σ (.jalr 0 5 0) t2 = some { t2 with pc := sramCode } := by
    simp only [exec, x2, setX_zero, show sext 12 (0 : Fin 4096).val = 0 from rfl,
      UInt32.add_zero, show sramCode &&& 0xFFFFFFFE = sramCode from rfl]
    exact jump_ok _ (by decide)
  refine ⟨_, r1.trans (r2.trans (reach_exec c2 e (.refl _))), rfl,
    ((Keeps.refl s).withPc _).trans (k2.withPc _), ?_⟩
  show t2.mem = s.mem
  exact m2

/-! ## The boot -/

theorem ram_platform {b : UInt32} (h1 : 0x3FC80000 ≤ b.toNat) (h2 : b.toNat < 0x3FCDC000) :
    Ram platform b := by
  have := toNat_lt32 b
  refine ⟨?_, ?_⟩
  · simp only [platform, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_sub,
      UInt32.reduceToNat]
    omega
  · simp only [platform, devBase, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, UInt32.reduceToNat]
    omega

/-- An image run from SRAM whose bytes the kernel's check `hk` finds in flash, with the
initialization `ops`, whose accesses name device registers, run from reset under `platform`: the
model reaches `sramCode` with SP at `stackTop`, the initialization's accesses in the trace, whose
reads take the values of `σ`, and the program's words in memory from `sramCodeData`. -/
theorem sram_boot {ops : List InitOp} (hops : ∀ op ∈ ops, OpOk platform op) {B : Boot}
    (hinit : B.init = initCode ops) (hsp : B.sp = stackTop) {m : Wasm.Module} {k : Nat}
    {s0 : List UInt64} {n len : Nat} (hk : sramFileOk B m k s0 n len = true)
    (hf : Flash code n len) (b : State) (hb : Reset entry b) :
    ∃ prog, genProgram m k s0 sramCode sramLimit devBase 0 0 udivmod64 = .ok prog ∧
      4 * prog.length ≤ sramCodeSize ∧
      ∃ t, Reach platform σ code b t ∧ t.pc = sramCode ∧ t.sp = stackTop ∧
        t.trace = initTrace ops σ ∧ t.reads = initReads ops ∧
        ∀ i (hi : i < prog.length),
          load32 t.mem (sramCodeData + UInt32.ofNat (4 * i)) = encode prog[i] := by
  obtain ⟨prog, hg, hsize, hn, hl⟩ := sramFileOk_ok hk
  have hc := codeAt_entry hn hl hf
  rw [← hb.pc] at hc
  simp only [sramBoot, Boot.start, hinit, hsp, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  obtain ⟨t1, r1, c1, -, -, tr1, rd1, x1, -⟩ :=
    run_li (P := platform) (σ := σ) (d := LeanExe.RV32.sp) (by decide) (toNat_lt32 stackTop) hc
  rw [UInt32.ofNat_toNat] at x1
  obtain ⟨ci, cr⟩ := CodeAt.append.mp c1
  obtain ⟨t2, r2, p2, sp2, tr2, rd2, -⟩ := init_runs (P := platform) (σ := σ) ops hops t1 ci
  rw [← p2] at cr
  have hsz : 4 * prog.length ≤ 0x20000 := hsize
  have hA : sramCodeData.toNat = 0x3FC80000 := rfl
  have hram : ∀ j < 4 * (prog.map encode).length,
      Ram platform (UInt32.ofNat (sramCodeData.toNat + 4 * 0 + j)) := fun j hj => by
    rw [List.length_map] at hj
    rw [hA] at ⊢
    exact ram_platform (by rw [toNat_ofNat32 (by omega)]; omega)
      (by rw [toNat_ofNat32 (by omega)]; omega)
  obtain ⟨t3, r3, c3, -, k3, hl3, -⟩ := run_copyWords (P := platform) (σ := σ) (by decide)
    (prog.map encode) 0 none t2 _ cr (fun _ h => by cases h)
    (by rw [List.length_map, hA]; omega) hram
  obtain ⟨t, r4, p4, k4, m4⟩ := run_jump (P := platform) (σ := σ) c3
  have hσ : (fun j => σ (j + t1.reads)) = σ := by
    funext j
    rw [rd1, hb.reads, Nat.add_zero]
  refine ⟨prog, hg, hsize, t, r1.trans (r2.trans (r3.trans r4)), p4, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [k4.sp, k3.sp, sp2]
    exact x1
  · rw [k4.trace, k3.trace, tr2, tr1, hb.trace, List.nil_append, hσ]
  · rw [k4.reads, k3.reads, rd2, rd1, hb.reads, Nat.zero_add]
  · have := hl3 i (by simpa using hi)
    rw [m4, show sramCodeData + UInt32.ofNat (4 * i) =
      UInt32.ofNat (sramCodeData.toNat + 4 * (0 + i)) by
        rw [Nat.zero_add, UInt32.ofNat_add, UInt32.ofNat_toNat], this, List.getElem_map]

/-! ## The program's phase -/

theorem ram_sram {b : UInt32} (h1 : 0x3FCA0000 ≤ b.toNat) (h2 : b.toNat < 0x3FCDC000) :
    Ram sramPlatform b := by
  have := toNat_lt32 b
  refine ⟨?_, ?_⟩
  · simp only [sramPlatform, sramLimit, stackTop, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, UInt32.reduceToNat, UInt32.reduceSub]
    omega
  · simp only [sramPlatform, platform, devBase, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, UInt32.reduceToNat]
    omega

/-- The 65,536 registers of the requests lie in the device space of `sramPlatform`. -/
theorem sram_devWindow : DevWindow sramPlatform devBase := by
  refine ⟨by decide, fun j hj => ?_⟩
  simp only [sramPlatform, platform, decide_eq_true_eq]
  rw [UInt32.add_comm, UInt32.add_sub_cancel, UInt32.lt_iff_toNat_lt,
    toNat_ofNat32 (by omega)]
  simp only [UInt32.reduceToNat]
  omega

/-- The stack of a program in SRAM below an outgoing area of `n` slots at `stackTop`, down to
`sramLimit`, for a bias of at most 2,048 bytes and a step that needs `need` bytes below it. -/
theorem sram_stackOk {b n need : Nat} (hb : b ≤ 2048) (hfit : 8 * n + need ≤ 0x3C000)
    (s : State) (h : s.base b = stackTop - UInt32.ofNat (8 * n)) :
    StackOk sramPlatform b sramLimit n need s := by
  have hs : (s.base b).toNat = 0x3FCDC000 - 8 * n := by
    rw [h, UInt32.toNat_sub, toNat_ofNat32 (by omega)]
    simp only [stackTop, UInt32.reduceToNat]
    omega
  have hl : sramLimit.toNat = 0x3FCA0000 := rfl
  refine ⟨mod4_of_toNat (by rw [hs]; omega), fun j hj => ram_sram ?_ ?_, by omega, by omega,
    by rw [hl, hs]; omega, fun j hj => ram_sram ?_ ?_, by rw [hl, hs]; omega⟩
  all_goals
    rw [UInt32.toNat_add, toNat_ofNat32 (by omega)]
    simp only [hs, hl, Nat.reducePow] at *
    omega

/-- A state at `sramCode` with SP at `stackTop`, for step `k` of `m` from the state `s0` without
an area, whose bias is at most 2,048 bytes and whose outgoing area and stack's bound fit between
`sramLimit` and `stackTop`: the premises of `main_run` over the stack, the area, and the device
window hold under `sramPlatform`. -/
theorem sram_ready {m : Wasm.Module} {k : Nat} {s0 : List UInt64} (hna : usesArea m k = false)
    (hb : biasOf m k s0 ≤ 2048) (hfit : 8 * (s0.length + 1) + stackBound m k ≤ 0x3C000)
    {α : Type} (st : Wasm.Store α) (t : State) (hsp : t.sp = stackTop) :
    sramCode.toNat % 4 = 0 ∧ DevWindow sramPlatform devBase ∧
      8 * (s0.length + 1) ≤ t.sp.toNat ∧
      StackOk sramPlatform (biasOf m k s0) sramLimit (s0.length + 1) (stackBound m k)
        (t.setX LeanExe.RV32.sp (t.sp - UInt32.ofNat (8 * (s0.length + 1)) +
          UInt32.ofNat (biasOf m k s0))) ∧
      AreaHolds sramPlatform m k 0 0 sramLimit st t := by
  refine ⟨by decide, sram_devWindow, by rw [hsp]; simp only [stackTop, UInt32.reduceToNat]; omega,
    sram_stackOk hb (by omega) _ ?_, fun h => absurd (hna ▸ h) (by decide)⟩
  show t.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat (biasOf m k s0) -
    UInt32.ofNat (biasOf m k s0) = _
  rw [UInt32.add_sub_cancel, hsp]

end TestSupport.RV32.Esp32c3
