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
arbitrary but for the flash's data-bus mapping (TRM section 7.2).  `Flash code n len` states that
the code map holds the words of the file's `len` bytes, the number `n`, from `flashBase`,
`0x42000000`, where the ROM maps the flash for instruction fetches, and `FlashData b n len` that
memory holds the file's bytes from `flashData`, `0x3C000000`, where the data bus reads the same
mapping (TRM section 3.3.3.1 and Table 3.3-2).  `codeAt_sramBoot` places the boot code of an image
whose bytes the file holds at the entry, and `load32_sramProg` reads the program's words from
`flashData + sramProgOffset`.

`run_loop` runs the passes of `copyLoop` by induction on the words left, and `run_copyLoop` the
whole copy: each pass loads a word from the source and stores it at the destination, both Normal
memory and apart, and afterwards `load32` at `sramCodeData + 4 i` gives word `i`.  `run_jump` runs
`FENCE.I`, which only advances the program counter, and the jump to `sramCode`.  `sram_boot` runs
an image that `sramFileOk` checks for a room of `room` bytes, at most 368 KiB, and an area of
`pages` pages from `Reset entry` under `bootPlatform`, whose Normal memory holds SRAM 1 from
`0x3FC80000` to `stackTop`, which contains the room, and the flash's data-bus mapping, through the
setting of SP, the initialization `ops`, the copy, and the jump: at `sramCode` SP holds
`stackTop`, the trace is `initTrace ops σ`, and memory holds the program's words from
`sramCodeData`.  The fetch at `sramCode + 4 i` of the word that the copy stored at
`sramCodeData + 4 i` is TRM section 3.3.2, outside the model, so the program's phase takes a code
map that holds the program at `sramCode` and the platform `sramPlatform room`, which excludes the
program's room.  For a program without an area, `sram_ready` gives, for every state at
`sramCode` with SP at `stackTop`, the premises of `main_run` over the stack, the area, and the
device window under `sramPlatform room`, with the stack's limit at the room's end `sramEnd room`,
and `sram_handover` joins `sram_boot` to it.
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

/-- At reset, memory holds the file's `len` bytes, the number `n`, from `flashData`, where the data
bus maps the flash (TRM section 3.3.3.1 and Table 3.3-2). -/
def FlashData (b : State) (n len : Nat) : Prop := MemAt b.mem n len flashData

theorem sramBytes_eq (B : Boot) (prog : List Instr) :
    sramBytes B prog = (magic ++ (sramBoot B prog.length).map encode).flatMap wordBytes ++
      (List.replicate (sramProgOffset - (directBytes (sramBoot B prog.length)).length) 0 ++
        (prog.map encode).flatMap wordBytes) := by
  rw [sramBytes, ← directBytes_eq, flatMap_encode, List.append_assoc]

theorem sramFileOk_ok {B : Boot} {m : Wasm.Module} {k : Nat} {s0 : List UInt64}
    {n len room pages : Nat} (hk : sramFileOk B m k s0 n len room pages = true) :
    ∃ prog, genProgram m k s0 sramCode (sramLimitOf room pages) devBase (sramHeader room pages)
        pages udivmod64 = .ok prog ∧
      4 * prog.length ≤ room ∧
      (directBytes (sramBoot B prog.length)).length ≤ sramProgOffset ∧
      LeanExe.FileNat.natOfBytes (sramBytes B prog) = n ∧ (sramBytes B prog).length = len := by
  unfold sramFileOk at hk
  split at hk
  · rename_i bytes hb
    simp only [Bool.and_eq_true, beq_iff_eq, LeanExe.FileNat.natOfBytesPaired_eq] at hk
    unfold sramImage at hb
    rw [except_bind_ok] at hb
    obtain ⟨prog, hg, hb⟩ := hb
    by_cases hs : 4 * prog.length > room
    · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hb
    · by_cases ho : sramProgOffset < (directBytes (sramBoot B prog.length)).length
      · simp [hs, ho, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hb
      · simp only [hs, ho, ↓reduceIte] at hb
        have hb' := except_pure_ok.mp hb
        subst hb'
        exact ⟨prog, hg, by omega, by omega, hk.1, hk.2⟩
  · cases hk

theorem length_sramBytes {B : Boot} {prog : List Instr}
    (hh : (directBytes (sramBoot B prog.length)).length ≤ sramProgOffset) :
    (sramBytes B prog).length = sramProgOffset + 4 * prog.length := by
  rw [sramBytes, List.length_append, List.length_append, List.length_replicate, flatMap_encode,
    length_wordBytes, List.length_map]
  omega

/-- The boot code of an image whose bytes the file holds lies at the entry. -/
theorem codeAt_sramBoot {code : UInt32 → Option UInt32} {B : Boot} {prog : List Instr}
    {n len : Nat} (hn : LeanExe.FileNat.natOfBytes (sramBytes B prog) = n)
    (hl : (sramBytes B prog).length = len)
    (hh : (directBytes (sramBoot B prog.length)).length ≤ sramProgOffset)
    (hf : Flash code n len) : CodeAt code entry (sramBoot B prog.length) := by
  intro k hk
  rw [sramBytes_eq] at hn
  have hm : magic.length = 2 := rfl
  have hd : (directBytes (sramBoot B prog.length)).length =
      4 * (magic ++ (sramBoot B prog.length).map encode).length := by
    rw [directBytes_eq, length_wordBytes]
  have h := code_of_file_prefix hn
    (by rw [← hd, ← hl, length_sramBytes hh]; omega) hf (k + 2)
    (by rw [List.length_append, List.length_map, hm]; omega)
  have ha : flashBase + UInt32.ofNat (4 * (k + 2)) = entry + 4 * UInt32.ofNat k := by
    rw [four_mul_ofNat, show entry = flashBase + UInt32.ofNat 8 from rfl, add_ofNat_add,
      show 8 + 4 * k = 4 * (k + 2) by omega]
  rw [ha] at h
  rw [h, List.getElem_append_right (by rw [hm]; omega)]
  simp only [hm, Nat.add_sub_cancel, List.getElem_map]

/-- Memory at reset holds the program's words from `flashData + sramProgOffset`. -/
theorem load32_sramProg {b : State} {B : Boot} {prog : List Instr} {n len : Nat}
    (hn : LeanExe.FileNat.natOfBytes (sramBytes B prog) = n)
    (hl : (sramBytes B prog).length = len)
    (hh : (directBytes (sramBoot B prog.length)).length ≤ sramProgOffset)
    (hd : FlashData b n len) (i : Nat) (hi : i < prog.length) :
    load32 b.mem (flashData + UInt32.ofNat (sramProgOffset + 4 * i)) = encode prog[i] := by
  rw [load32_memAt hd (by rw [← hl, length_sramBytes hh]; omega)]
  rw [sramBytes, flatMap_encode] at hn
  have hlh : (directBytes (sramBoot B prog.length) ++
      List.replicate (sramProgOffset - (directBytes (sramBoot B prog.length)).length) 0).length =
      sramProgOffset := by
    rw [List.length_append, List.length_replicate]
    omega
  have := wordAt_after hn i (by rw [List.length_map]; exact hi)
  rw [hlh, List.getElem_map] at this
  exact this

/-! ## The copy -/

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- A store keeps every word whose four bytes lie apart from its own. -/
theorem load32_store32_apart {m : UInt32 → UInt8} {a v b : UInt32}
    (ha : a.toNat + 4 ≤ 4294967296) (hb : b.toNat + 4 ≤ 4294967296)
    (h : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) :
    load32 (store32 m a v) b = load32 m b := by
  apply load32_store32_far <;> rw [UInt32.toNat_sub] <;> simp only [Nat.reducePow] <;> omega

/-- The loop of `copyLoop`. -/
def loopCode : List Instr :=
  [.lw 4 5 0, swImm 4 6 0, .addi 5 5 4, .addi 6 6 4, Instr.bTo (.bne 6 7) (-16)]

theorem toNat_add_ofNat' {a : UInt32} {k : Nat} (h : a.toNat + k < 4294967296) :
    (a + UInt32.ofNat k).toNat = a.toNat + k := by
  rw [UInt32.toNat_add, toNat_ofNat32 (by omega)]
  simp only [Nat.reducePow]
  omega

/-- The passes of the copy's loop at `L`, from the pass that copies word `k` of `ws`: x5 holds the
source's word `k`, x6 the destination's, and x7 the destination's end, the source holds the words,
and the destination holds the words before `k`.  The words lie apart, each word of both is Normal
memory, and the loop ends after its code with every word of `ws` at the destination and x1, SP,
the registers above x7, the trace, and the read count as they were. -/
theorem run_loop {L src dst : UInt32} {ws : List UInt32} {rest : List Instr}
    (hc : CodeAt code L (loopCode ++ rest)) (hL : L % 4 = 0) (hs4 : src.toNat % 4 = 0)
    (hd4 : dst.toNat % 4 = 0) (hsf : src.toNat + 4 * ws.length < 4294967296)
    (hdf : dst.toNat + 4 * ws.length < 4294967296)
    (hap : src.toNat + 4 * ws.length ≤ dst.toNat ∨ dst.toNat + 4 * ws.length ≤ src.toNat)
    (hrs : ∀ j < 4 * ws.length, Ram P (src + UInt32.ofNat j))
    (hrd : ∀ j < 4 * ws.length, Ram P (dst + UInt32.ofNat j)) :
    ∀ r k (s : State), k + r = ws.length → 0 < r → s.pc = L →
      s.x 5 = src + UInt32.ofNat (4 * k) → s.x 6 = dst + UInt32.ofNat (4 * k) →
      s.x 7 = dst + UInt32.ofNat (4 * ws.length) →
      (∀ i (hi : i < ws.length), load32 s.mem (src + UInt32.ofNat (4 * i)) = ws[i]) →
      (∀ i (hi : i < ws.length), i < k → load32 s.mem (dst + UInt32.ofNat (4 * i)) = ws[i]) →
      ∃ t, Reach P σ code s t ∧ t.pc = L + 20 ∧ Keeps s t ∧
        ∀ i (hi : i < ws.length), load32 t.mem (dst + UInt32.ofNat (4 * i)) = ws[i]
  | 0, _, _, _, hr, _, _, _, _, _, _ => absurd hr (by decide)
  | r + 1, k, s, hkr, _, hpc, h5, h6, h7, hsrc, hdst => by
      have hk : k < ws.length := by omega
      have hc0 := hc
      rw [← hpc] at hc0
      simp only [loopCode, List.cons_append, List.nil_append] at hc0
      -- `LW x4, 0(x5)`
      have hws : WordOk P (s.x 5 + sext 12 (0 : Fin 4096).val) := by
        rw [h5, show sext 12 (0 : Fin 4096).val = 0 from rfl, UInt32.add_zero]
        exact wordOk_of_ram (o := 4 * k) hrs (mod4_of_toNat hs4) (by omega) (by omega)
      have e1 := exec_lw_ok (P := P) (σ := σ) (t := 4) hws
      rw [h5, show sext 12 (0 : Fin 4096).val = 0 from rfl, UInt32.add_zero, hsrc k hk] at e1
      obtain ⟨r1, c1⟩ := reach_one hc0 e1 rfl
      generalize hu1 : ({ s.setX 4 ws[k] with pc := s.pc + 4 } : State) = u1 at r1 c1
      have k1 : Keeps s u1 := by
        rw [← hu1]; exact ((Keeps.refl s).setX _ (by decide) (by decide)).withPc _
      have u1x : ∀ e : Fin 8, e ≠ 4 → u1.x e = s.x e := fun e he => by
        rw [← hu1, State.x_withPc, State.x_setX_ne _ _ he]
      have u14 : u1.x 4 = ws[k] := by
        rw [← hu1, State.x_withPc, State.x_setX_same _ _ _ (by decide)]
      have u1m : u1.mem = s.mem := by rw [← hu1]; exact State.setX_mem _ _ _
      have u1p : u1.pc = s.pc + 4 := by rw [← hu1]
      -- `SW x4, 0(x6)`
      have hwd : WordOk P (u1.x 6 + sext 12 (0 : Fin 4096).val) := by
        rw [u1x 6 (by decide), h6, show sext 12 (0 : Fin 4096).val = 0 from rfl,
          UInt32.add_zero]
        exact wordOk_of_ram (o := 4 * k) hrd (mod4_of_toNat hd4) (by omega) (by omega)
      have e2 := exec_sw_ok (P := P) (σ := σ) (t := 4) hwd
      rw [u1x 6 (by decide), h6, show sext 12 (0 : Fin 4096).val = 0 from rfl, UInt32.add_zero,
        u14, u1m] at e2
      obtain ⟨r2, c2⟩ := reach_one c1 e2 rfl
      generalize hu2 : ({ u1 with
        mem := store32 s.mem (dst + UInt32.ofNat (4 * k)) ws[k]
        pc := u1.pc + 4 } : State) = u2 at r2 c2
      have k2 : Keeps u1 u2 := by rw [← hu2]; exact (Keeps.refl u1).withMem _ _
      have u2x : ∀ e : Fin 8, u2.x e = u1.x e := fun e => by rw [← hu2]; rfl
      have u2m : u2.mem = store32 s.mem (dst + UInt32.ofNat (4 * k)) ws[k] := by rw [← hu2]
      have u2p : u2.pc = u1.pc + 4 := by rw [← hu2]
      -- `ADDI x5, x5, 4` and `ADDI x6, x6, 4`
      obtain ⟨r3, c3⟩ := reach_one (P := P) (σ := σ)
        (u := { u2.setX 5 (u2.x 5 + sext 12 (4 : Fin 4096).val) with pc := u2.pc + 4 }) c2 rfl rfl
      generalize hu3 : ({ u2.setX 5 (u2.x 5 + sext 12 (4 : Fin 4096).val) with
        pc := u2.pc + 4 } : State) = u3 at r3 c3
      obtain ⟨r4, c4⟩ := reach_one (P := P) (σ := σ)
        (u := { u3.setX 6 (u3.x 6 + sext 12 (4 : Fin 4096).val) with pc := u3.pc + 4 }) c3 rfl rfl
      generalize hu4 : ({ u3.setX 6 (u3.x 6 + sext 12 (4 : Fin 4096).val) with
        pc := u3.pc + 4 } : State) = u4 at r4 c4
      have k3 : Keeps u2 u3 := by
        rw [← hu3]; exact ((Keeps.refl u2).setX _ (by decide) (by decide)).withPc _
      have k4 : Keeps u3 u4 := by
        rw [← hu4]; exact ((Keeps.refl u3).setX _ (by decide) (by decide)).withPc _
      have s4 : sext 12 (4 : Fin 4096).val = 4 := rfl
      have u45 : u4.x 5 = src + UInt32.ofNat (4 * (k + 1)) := by
        rw [Nat.mul_succ, ← hu4, State.x_withPc, State.x_setX_ne _ _ (by decide), ← hu3,
          State.x_withPc, State.x_setX_same _ _ _ (by decide), u2x, u1x 5 (by decide), h5, s4,
          show (4 : UInt32) = UInt32.ofNat 4 from rfl, add_ofNat_add]
      have u46 : u4.x 6 = dst + UInt32.ofNat (4 * (k + 1)) := by
        rw [Nat.mul_succ, ← hu4, State.x_withPc, State.x_setX_same _ _ _ (by decide), ← hu3,
          State.x_withPc, State.x_setX_ne _ _ (by decide), u2x, u1x 6 (by decide), h6, s4,
          show (4 : UInt32) = UInt32.ofNat 4 from rfl, add_ofNat_add]
      have u47 : u4.x 7 = s.x 7 := by
        rw [← hu4, State.x_withPc, State.x_setX_ne _ _ (by decide), ← hu3, State.x_withPc,
          State.x_setX_ne _ _ (by decide), u2x, u1x 7 (by decide)]
      have u3m : u3.mem = u2.mem := by rw [← hu3]; exact State.setX_mem _ _ _
      have u4m' : u4.mem = u3.mem := by rw [← hu4]; exact State.setX_mem _ _ _
      have u4m : u4.mem = store32 s.mem (dst + UInt32.ofNat (4 * k)) ws[k] := by
        rw [u4m', u3m, u2m]
      have u3p : u3.pc = u2.pc + 4 := by rw [← hu3]
      have u4p' : u4.pc = u3.pc + 4 := by rw [← hu4]
      have u4p : u4.pc = L + 16 := by
        rw [u4p', u3p, u2p, u1p, hpc]
        simp only [UInt32.add_assoc, UInt32.reduceAdd]
      have hD : (dst + UInt32.ofNat (4 * k)).toNat = dst.toNat + 4 * k :=
        toNat_add_ofNat' (by omega)
      -- the memory after the store
      have hmsrc : ∀ i (hi : i < ws.length),
          load32 u4.mem (src + UInt32.ofNat (4 * i)) = ws[i] := fun i hi => by
        rw [u4m, load32_store32_apart (by rw [hD]; omega)
          (by rw [toNat_add_ofNat' (by omega)]; omega)
          (by rw [hD, toNat_add_ofNat' (by omega)]; omega)]
        exact hsrc i hi
      have hmdst : ∀ i (hi : i < ws.length), i < k + 1 →
          load32 u4.mem (dst + UInt32.ofNat (4 * i)) = ws[i] := fun i hi hik => by
        rw [u4m]
        by_cases hik' : i = k
        · subst hik'
          exact load32_store32 _ _ _
        · rw [load32_store32_apart (by rw [hD]; omega)
            (by rw [toNat_add_ofNat' (by omega)]; omega)
            (by rw [hD, toNat_add_ofNat' (by omega)]; omega)]
          exact hdst i hi (by omega)
      obtain ⟨cb, -⟩ := CodeAt.cons.mp c4
      have k14 : Keeps s u4 := k1.trans (k2.trans (k3.trans k4))
      by_cases hend : k + 1 = ws.length
      · -- the last pass: `BNE` falls through
        have heq : u4.x 6 = u4.x 7 := by rw [u46, u47, h7, hend]
        have r5 := (Udiv.steps_bne_not (P := P) (σ := σ) cb heq).reach
        refine ⟨_, r1.trans (r2.trans (r3.trans (r4.trans r5))), ?_,
          k14.trans ((Keeps.refl u4).withPc _), fun i hi => hmdst i hi (by omega)⟩
        show u4.pc + 4 = L + 20
        rw [u4p, UInt32.add_assoc]
        rfl
      · -- `BNE` back to the loop's start
        have hne : u4.x 6 ≠ u4.x 7 := by
          rw [u46, u47, h7]
          intro h
          have := congrArg UInt32.toNat h
          rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)] at this
          omega
        have r5 := (Udiv.steps_bne_taken (P := P) (σ := σ) (target := L) cb (by decide) (by decide)
          (by decide) (by rw [u4p, UInt32.add_assoc,
            show (16 : UInt32) + UInt32.ofInt (-16) = 0 from rfl, UInt32.add_zero]) hL hne).reach
        obtain ⟨t, rt, pt, kt, mt⟩ := run_loop hc hL hs4 hd4 hsf hdf hap hrs hrd r (k + 1)
          { u4 with pc := L } (by omega) (by omega) rfl u45 u46
          (by show u4.x 7 = _; rw [u47]; exact h7)
          hmsrc hmdst
        exact ⟨t, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans rt)))), pt,
          k14.trans (((Keeps.refl u4).withPc _).trans kt), mt⟩

/-- The copy of the `n` words `ws` from `flashData + sramProgOffset`, where memory holds them, to
`sramCodeData`, where each byte is Normal memory as each byte of the source is: the copy ends
after its code with every word at the destination and x1, SP, the registers above x7, the trace,
and the read count as they were. -/
theorem run_copyLoop {s : State} {ws : List UInt32} {rest : List Instr} (hn : 0 < ws.length)
    (hsize : 4 * ws.length ≤ 0x5C000) (hal : s.pc % 4 = 0)
    (hc : CodeAt code s.pc (copyLoop ws.length ++ rest))
    (hsrc : ∀ i (hi : i < ws.length),
      load32 s.mem (flashData + UInt32.ofNat (sramProgOffset + 4 * i)) = ws[i])
    (hrs : ∀ j < 4 * ws.length, Ram P (flashData + UInt32.ofNat (sramProgOffset + j)))
    (hrd : ∀ j < 4 * ws.length, Ram P (sramCodeData + UInt32.ofNat j)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (copyLoop ws.length).length) ∧ Keeps s t ∧
      ∀ i (hi : i < ws.length), load32 t.mem (sramCodeData + UInt32.ofNat (4 * i)) = ws[i] := by
  have hD0 : sramCodeData.toNat = 0x3FC80000 := rfl
  simp only [copyLoop, List.append_assoc] at hc
  obtain ⟨t1, r1, c1, p1, k1, m1, x15, n1⟩ := run_liWord (P := P) (σ := σ) (d := 5) (by decide)
    (w := flashData.toNat + sramProgOffset) (by decide) hc
  obtain ⟨t2, r2, c2, p2, k2, m2, x26, n2⟩ := run_liWord (P := P) (σ := σ) (d := 6) (by decide)
    (w := sramCodeData.toNat) (by decide) c1
  obtain ⟨t3, r3, c3, p3, k3, m3, x37, n3⟩ := run_liWord (P := P) (σ := σ) (d := 7) (by decide)
    (w := sramCodeData.toNat + 4 * ws.length) (by rw [hD0]; omega) c2
  obtain ⟨-, cr⟩ := CodeAt.append.mp c3
  have hsrc0 : UInt32.ofNat (flashData.toNat + sramProgOffset) = flashData +
      UInt32.ofNat sramProgOffset := by rw [UInt32.ofNat_add, UInt32.ofNat_toNat]
  have hL : t3.pc % 4 = 0 := by
    rw [p3, p2, p1]
    apply mod4_of_toNat
    have : (s.pc + 8 + 8 + 8).toNat % 4 = (s.pc.toNat + 24) % 4 := by
      simp only [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl, Nat.reducePow]
      omega
    rw [this]
    have := (UInt32.toNat_mod s.pc 4)
    have h4 : s.pc.toNat % 4 = 0 := by
      have := congrArg UInt32.toNat hal
      rwa [UInt32.toNat_mod] at this
    omega
  obtain ⟨t, rt, pt, kt, mt⟩ := run_loop (P := P) (σ := σ) (L := t3.pc)
    (src := flashData + UInt32.ofNat sramProgOffset) (dst := sramCodeData) (ws := ws)
    c3 hL (by decide) (by decide)
    (by rw [show (flashData + UInt32.ofNat sramProgOffset).toNat = 0x3C000400 from rfl]; omega)
    (by rw [show sramCodeData.toNat = 0x3FC80000 from rfl]; omega)
    (by rw [show (flashData + UInt32.ofNat sramProgOffset).toNat = 0x3C000400 from rfl,
      show sramCodeData.toNat = 0x3FC80000 from rfl]; omega)
    (fun j hj => by rw [UInt32.add_assoc, ← UInt32.ofNat_add]; exact hrs j hj) hrd
    ws.length 0 t3 (by omega) hn rfl
    (by rw [n3 5 (by decide), n2 5 (by decide), x15, hsrc0]; rfl)
    (by rw [n3 6 (by decide), x26, UInt32.ofNat_toNat]; rfl)
    (by rw [x37, UInt32.ofNat_add, UInt32.ofNat_toNat])
    (fun i hi => by
      rw [m3, m2, m1, UInt32.add_assoc, ← UInt32.ofNat_add]
      exact hsrc i hi)
    (fun i _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨t, r1.trans (r2.trans (r3.trans rt)), ?_, ?_, k1.trans (k2.trans (k3.trans kt)), mt⟩
  · rw [pt]
    exact cr
  · rw [pt, p3, p2, p1, show (copyLoop ws.length).length = 11 from rfl]
    simp only [UInt32.add_assoc, UInt32.reduceAdd]
    rfl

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

/-- The boot's Normal memory: the first 368 KiB of SRAM 1 and the 8 MiB of the flash's data-bus
mapping from `flashData`, which the boot only loads.  Its devices are those of `platform`. -/
def bootPlatform : Platform :=
  { normal := fun b => b - sramCodeData < 0x5C000 || b - flashData < 0x800000
    device := platform.device }

theorem ram_boot {b : UInt32}
    (h : (0x3FC80000 ≤ b.toNat ∧ b.toNat < 0x3FCDC000) ∨
      (0x3C000000 ≤ b.toNat ∧ b.toNat < 0x3C800000)) : Ram bootPlatform b := by
  have := toNat_lt32 b
  refine ⟨?_, ?_⟩
  · simp only [bootPlatform, sramCodeData, flashData, Bool.or_eq_true, decide_eq_true_eq,
      UInt32.lt_iff_toNat_lt, UInt32.toNat_sub, UInt32.reduceToNat]
    omega
  · simp only [bootPlatform, platform, devBase, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, UInt32.reduceToNat]
    omega

theorem opOk_boot {op : InitOp} (h : OpOk platform op) : OpOk bootPlatform op := by
  cases op <;> exact h

/-- An image run from SRAM whose bytes the kernel's check `hk` finds in flash, with the
initialization `ops`, whose accesses name device registers, and a room of at most 368 KiB, run
under `bootPlatform` from reset with memory that holds the file's bytes at the data bus's mapping:
the model reaches `sramCode` with SP at `stackTop`, the initialization's accesses in the trace,
whose reads take the values of `σ`, and the program's words in memory from `sramCodeData`. -/
theorem sram_boot {ops : List InitOp} (hops : ∀ op ∈ ops, OpOk platform op) {B : Boot}
    (hinit : B.init = initCode ops) (hsp : B.sp = stackTop) {m : Wasm.Module} {k : Nat}
    {s0 : List UInt64} {n len room pages : Nat} (hroom : room ≤ 0x5C000)
    (hk : sramFileOk B m k s0 n len room pages = true)
    (hf : Flash code n len) (b : State) (hb : Reset entry b) (hd : FlashData b n len) :
    ∃ prog, genProgram m k s0 sramCode (sramLimitOf room pages) devBase (sramHeader room pages)
        pages udivmod64 = .ok prog ∧
      4 * prog.length ≤ room ∧
      ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.sp = stackTop ∧
        t.trace = initTrace ops σ ∧ t.reads = initReads ops ∧
        ∀ i (hi : i < prog.length),
          load32 t.mem (sramCodeData + UInt32.ofNat (4 * i)) = encode prog[i] := by
  obtain ⟨prog, hg, hsize, hh, hn, hl⟩ := sramFileOk_ok hk
  have hpos : 0 < prog.length := by
    obtain ⟨fs, sig, b', e, main, area, fns, -, -, -, -, -, -, -, hml, -, hprog⟩ := gen_program hg
    rw [hprog, List.length_append, List.length_append, List.length_append, List.length_append,
      hml]
    unfold mainSize
    omega
  have hF : flashData.toNat = 0x3C000000 := rfl
  have hP : sramProgOffset = 0x400 := rfl
  have hc := codeAt_sramBoot hn hl hh hf
  rw [← hb.pc] at hc
  simp only [sramBoot, Boot.start, hinit, hsp, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  obtain ⟨t1, r1, c1, p1, m1, tr1, rd1, x1, -⟩ :=
    run_li (P := bootPlatform) (σ := σ) (d := LeanExe.RV32.sp) (by decide) (toNat_lt32 stackTop)
      hc
  rw [UInt32.ofNat_toNat] at x1
  obtain ⟨ci, cr⟩ := CodeAt.append.mp c1
  obtain ⟨t2, r2, p2, sp2, tr2, rd2, m2⟩ := init_runs (P := bootPlatform) (σ := σ) ops
    (fun op h => opOk_boot (hops op h)) t1 ci
  rw [← p2] at cr
  have hal2 : t2.pc % 4 = 0 := by
    rw [p2, p1, hb.pc, show entry + 8 = entry + UInt32.ofNat 8 from rfl]
    exact mod4_add (mod4_add (by decide) (by decide)) (by omega)
  obtain ⟨t3, r3, c3, -, k3, hl3⟩ := run_copyLoop (P := bootPlatform) (σ := σ)
    (ws := prog.map encode) (by rw [List.length_map]; exact hpos)
    (by rw [List.length_map]; omega) hal2 (by rw [List.length_map]; exact cr)
    (fun i hi => by
      rw [m2, m1, List.getElem_map]
      exact load32_sramProg hn hl hh hd i (by rw [List.length_map] at hi; exact hi))
    (fun j hj => ram_boot (Or.inr (by
      rw [List.length_map] at hj
      rw [toNat_add_ofNat' (by rw [hF, hP]; omega), hF, hP]
      omega)))
    (fun j hj => ram_boot (Or.inl (by
      rw [List.length_map] at hj
      rw [toNat_add_ofNat' (by rw [show sramCodeData.toNat = 0x3FC80000 from rfl]; omega),
        show sramCodeData.toNat = 0x3FC80000 from rfl]
      omega)))
  obtain ⟨t, r4, p4, k4, m4⟩ := run_jump (P := bootPlatform) (σ := σ) c3
  have hσ : (fun j => σ (j + t1.reads)) = σ := by
    funext j
    rw [rd1, hb.reads, Nat.add_zero]
  refine ⟨prog, hg, hsize, t, r1.trans (r2.trans (r3.trans r4)), p4, ?_, ?_, ?_,
    fun i hi => ?_⟩
  · rw [k4.sp, k3.sp, sp2]
    exact x1
  · rw [k4.trace, k3.trace, tr2, tr1, hb.trace, List.nil_append, hσ]
  · rw [k4.reads, k3.reads, rd2, rd1, hb.reads, Nat.zero_add]
  · rw [m4, hl3 i (by rw [List.length_map]; exact hi), List.getElem_map]

/-! ## The program's phase -/

theorem toNat_sramEnd {room : Nat} (h : room ≤ 0x5C000) :
    (sramEnd room).toNat = 0x3FC80000 + room := by
  rw [sramEnd, toNat_add_ofNat' (by rw [show sramCodeData.toNat = 0x3FC80000 from rfl]; omega)]
  rfl

theorem ram_sram {room : Nat} {b : UInt32} (h1 : 0x3FC80000 + room ≤ b.toNat)
    (h2 : b.toNat < 0x3FCDC000) : Ram (sramPlatform room) b := by
  have := toNat_lt32 b
  have he := toNat_sramEnd (room := room) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [sramPlatform, stackTop, decide_eq_true_eq, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, he, UInt32.reduceToNat]
    omega
  · simp only [sramPlatform, platform, devBase, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub, UInt32.reduceToNat]
    omega

/-- The 65,536 registers of the requests lie in the device space of `sramPlatform room`. -/
theorem sram_devWindow (room : Nat) : DevWindow (sramPlatform room) devBase := by
  refine ⟨by decide, fun j hj => ?_⟩
  simp only [sramPlatform, platform, decide_eq_true_eq]
  rw [UInt32.add_comm, UInt32.add_sub_cancel, UInt32.lt_iff_toNat_lt,
    toNat_ofNat32 (by omega)]
  simp only [UInt32.reduceToNat]
  omega

/-- The stack of a program in SRAM below an outgoing area of `n` slots at `stackTop`, down to the
end `sramEnd room` of its code's room, for a bias of at most 2,048 bytes and a step that needs
`need` bytes below it. -/
theorem sram_stackOk {room b n need : Nat} (hb : b ≤ 2048)
    (hfit : 8 * n + need ≤ 0x5C000 - room) (hn : 0 < n) (s : State)
    (h : s.base b = stackTop - UInt32.ofNat (8 * n)) :
    StackOk (sramPlatform room) b (sramEnd room) n need s := by
  have hs : (s.base b).toNat = 0x3FCDC000 - 8 * n := by
    rw [h, UInt32.toNat_sub, toNat_ofNat32 (by omega)]
    simp only [stackTop, UInt32.reduceToNat]
    omega
  have hl := toNat_sramEnd (room := room) (by omega)
  refine ⟨mod4_of_toNat (by rw [hs]; omega), fun j hj => ram_sram ?_ ?_, by omega, by omega,
    by rw [hl, hs]; omega, fun j hj => ram_sram ?_ ?_, by rw [hl, hs]; omega⟩
  all_goals
    rw [UInt32.toNat_add, toNat_ofNat32 (by omega)]
    simp only [hs, hl, Nat.reducePow] at *
    omega

/-- A state at `sramCode` with SP at `stackTop`, for step `k` of `m` from the state `s0` without
an area, whose bias is at most 2,048 bytes and whose outgoing area and stack's bound fit between
the end `sramEnd room` of its code's room and `stackTop`: the premises of `main_run` over the
stack, the area, and the device window hold under `sramPlatform room`. -/
theorem sram_ready {room : Nat} {m : Wasm.Module} {k : Nat} {s0 : List UInt64}
    (hna : usesArea m k = false) (hb : biasOf m k s0 ≤ 2048)
    (hfit : 8 * (s0.length + 1) + stackBound m k ≤ 0x5C000 - room)
    {α : Type} (st : Wasm.Store α) (t : State) (hsp : t.sp = stackTop) :
    sramCode.toNat % 4 = 0 ∧ DevWindow (sramPlatform room) devBase ∧
      8 * (s0.length + 1) ≤ t.sp.toNat ∧
      StackOk (sramPlatform room) (biasOf m k s0) (sramEnd room) (s0.length + 1) (stackBound m k)
        (t.setX LeanExe.RV32.sp (t.sp - UInt32.ofNat (8 * (s0.length + 1)) +
          UInt32.ofNat (biasOf m k s0))) ∧
      AreaHolds (sramPlatform room) m k 0 0 (sramEnd room) st t := by
  refine ⟨by decide, sram_devWindow room,
    by rw [hsp]; simp only [stackTop, UInt32.reduceToNat]; omega,
    sram_stackOk hb hfit (by omega) _ ?_, fun h => absurd (hna ▸ h) (by decide)⟩
  show t.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat (biasOf m k s0) -
    UInt32.ofNat (biasOf m k s0) = _
  rw [UInt32.add_sub_cancel, hsp]

/-- The boot of `sram_boot` hands over to a program without an area: at the state that it
reaches, for every code map that holds the program at `sramCode` and every store, the premises of
`main_run` for the step hold under `sramPlatform room`. -/
theorem sram_handover {ops : List InitOp} (hops : ∀ op ∈ ops, OpOk platform op) {B : Boot}
    (hinit : B.init = initCode ops) (hsp : B.sp = stackTop) {m : Wasm.Module} {k : Nat}
    {s0 : List UInt64} {n len room : Nat} (hna : usesArea m k = false)
    (hb : biasOf m k s0 ≤ 2048) (hfit : 8 * (s0.length + 1) + stackBound m k ≤ 0x5C000 - room)
    (hk : sramFileOk B m k s0 n len room = true) (hf : Flash code n len) (b : State)
    (hr : Reset entry b) (hd : FlashData b n len) :
    ∃ prog, genProgram m k s0 sramCode (sramEnd room) devBase 0 0 udivmod64 = .ok prog ∧
      ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.trace = initTrace ops σ ∧
        t.reads = initReads ops ∧
        ∀ {α : Type} (st : Wasm.Store α),
          sramCode.toNat % 4 = 0 ∧ DevWindow (sramPlatform room) devBase ∧
          8 * (s0.length + 1) ≤ t.sp.toNat ∧
          StackOk (sramPlatform room) (biasOf m k s0) (sramEnd room) (s0.length + 1)
            (stackBound m k)
            (t.setX LeanExe.RV32.sp (t.sp - UInt32.ofNat (8 * (s0.length + 1)) +
              UInt32.ofNat (biasOf m k s0))) ∧
          AreaHolds (sramPlatform room) m k 0 0 (sramEnd room) st t := by
  obtain ⟨prog, hg, -, t, r, p, sp, tr, rd, -⟩ :=
    sram_boot (σ := σ) hops hinit hsp (by omega) hk hf b hr hd
  exact ⟨prog, hg, t, r, p, tr, rd, fun st => sram_ready hna hb hfit st t sp⟩

end TestSupport.RV32.Esp32c3
