module

public import LeanExe.RV32.Boot
public import LeanExe.RV32.Proof.Setup
public import LeanExe.RV32.Proof.Main

@[expose] public section

/-!
The run of an image from its first instruction, after `LeanExe/M7/Proof/Boot.lean` and the boot
theorems of `LeanExe/M7/Proof/Setup.lean`.  A RISC-V core has no vector table: the processor, or
the ROM before it, jumps to the image's first instruction `org` with the other registers and
memory arbitrary, which `Start org b` states with an empty trace and no device read.
`FileAt code n len a` states that the code map holds from `a` the `len` bytes of the number `n`
that `file_nat%` reads from a file, four in each word, the lowest at the lowest address.

`boot_image` turns the kernel's check `bootFileOk pre` of an image into its instructions at the
address after the words `pre`, and `boot_program` divides them into the setting of SP, the
initialization, and the generator's program at the base.  `setup_boot` runs an image of the
layout `Boot.setup` from its first instruction through the setting of SP and the setup to the
initialization's start, where the machine holds the module's initial store in the area.
`setupBoot_run_steps` continues the run through the initialization, which `InitRuns` describes by
the number of its device reads and the accesses that it appends to the trace as a function of the
values that its reads return, and which keeps SP and memory, and through `main_run_steps`, whose
windows read the values after the initialization's.  `setupBoot_run` states the same run without
the counts.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Pipeline LeanExe.Requests LeanExe.FileNat

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The start and the code map -/

/-- A state at the image's first instruction `org`, where the processor starts with no device
access done: the other registers and memory are arbitrary. -/
structure Start (org : UInt32) (b : State) : Prop where
  pc : b.pc = org
  trace : b.trace = []
  reads : b.reads = 0

/-- The word of bytes `j` to `j + 3` of the number `n`, the lowest first. -/
def wordAt (n j : Nat) : UInt32 :=
  UInt32.ofNat ((byteAt n j).toNat + 256 * (byteAt n (j + 1)).toNat +
    65536 * (byteAt n (j + 2)).toNat + 16777216 * (byteAt n (j + 3)).toNat)

/-- The code map holds from `a` the `len` bytes of the number `n`, four in each word, the lowest at
the lowest address. -/
def FileAt (code : UInt32 → Option UInt32) (n len : Nat) (a : UInt32) : Prop :=
  ∀ j, 4 * j + 4 ≤ len → code (a + UInt32.ofNat (4 * j)) = some (wordAt n (4 * j))

/-! ## Bytes and words -/

theorem length_wordBytes (w : UInt32) : (wordBytes w).length = 4 := rfl

theorem length_flatMap_wordBytes :
    ∀ ws : List UInt32, (ws.flatMap wordBytes).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
      rw [List.flatMap_cons, List.length_append, length_flatMap_wordBytes ws, List.length_cons,
        length_wordBytes]
      omega

/-- The bytes of word `k` of `ws` lie at `4 k` to `4 k + 3` of the bytes of the words. -/
theorem getElem?_flatMap_wordBytes : ∀ (ws : List UInt32) (k : Nat) {w : UInt32},
    ws[k]? = some w → ∀ i < 4, (ws.flatMap wordBytes)[4 * k + i]? = (wordBytes w)[i]?
  | [], _, _, h, _, _ => by simp at h
  | v :: ws, 0, w, h, i, hi => by
      rw [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
        List.getElem?_append_left (by rw [length_wordBytes]; exact hi)]
  | v :: ws, k + 1, w, h, i, hi => by
      rw [List.getElem?_cons_succ] at h
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [length_wordBytes]; omega),
        length_wordBytes, show 4 * (k + 1) + i - 4 = 4 * k + i by omega]
      exact getElem?_flatMap_wordBytes ws k h i hi

theorem byteAt_of_getElem? {l : List UInt8} {j : Nat} {b : UInt8} (h : l[j]? = some b) :
    byteAt (natOfBytes l) j = b := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [byteAt_natOfBytes l j hj, e]

/-- The word of the bytes `j` to `j + 3` of a list of bytes that holds there the bytes of `v` is
`v`. -/
theorem wordAt_natOfBytes {l : List UInt8} {j : Nat} {v : UInt32}
    (h : ∀ i < 4, l[j + i]? = (wordBytes v)[i]?) : wordAt (natOfBytes l) j = v := by
  have h0 : byteAt (natOfBytes l) j = v.toUInt8 := byteAt_of_getElem? (h 0 (by decide))
  have h1 : byteAt (natOfBytes l) (j + 1) = (v >>> 8).toUInt8 :=
    byteAt_of_getElem? (h 1 (by decide))
  have h2 : byteAt (natOfBytes l) (j + 2) = (v >>> 16).toUInt8 :=
    byteAt_of_getElem? (h 2 (by decide))
  have h3 : byteAt (natOfBytes l) (j + 3) = (v >>> 24).toUInt8 :=
    byteAt_of_getElem? (h 3 (by decide))
  unfold wordAt
  rw [h0, h1, h2, h3]
  apply UInt32.toNat_inj.mp
  have hv := toNat_lt32 v
  simp only [UInt32.toNat_ofNat', UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, show (8 : UInt32).toNat = 8 from rfl,
    show (16 : UInt32).toNat = 16 from rfl, show (24 : UInt32).toNat = 24 from rfl,
    Nat.reduceMod, Nat.reducePow]
  omega

/-! ## The image -/

/-- The kernel's check of an image's file of the words `pre` and the instructions that `g` gives,
whose bytes the code map holds from `a`, gives the instructions at the address after the words. -/
theorem boot_image {pre : List UInt32} {g : GenM (List Instr)} {n len : Nat} {a : UInt32}
    (hk : bootFileOk pre g n len = true) (hf : FileAt code n len a) :
    ∃ is, g = .ok is ∧ CodeAt code (after a pre.length) is := by
  unfold bootFileOk at hk
  split at hk
  · rename_i is
    simp only [Bool.and_eq_true, beq_iff_eq, natOfBytesPaired_eq] at hk
    obtain ⟨hn, hl⟩ := hk
    have hlen : (bootBytes pre is).length = 4 * (pre.length + is.length) := by
      rw [bootBytes, length_flatMap_wordBytes, List.length_append, List.length_map]
    refine ⟨is, rfl, fun k hk => ?_⟩
    have hw : (pre ++ is.map encode)[pre.length + k]? = some (encode is[k]) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem hk]
      rfl
    rw [after_eq, four_mul_ofNat, add_ofNat_add, ← Nat.mul_add,
      hf (pre.length + k) (by omega), ← hn]
    exact congrArg some (wordAt_natOfBytes (getElem?_flatMap_wordBytes _ _ hw))
  · cases hk

/-- The instructions of `bootProgram B`, placed at the image's first instruction: the setting of
SP, the initialization, and the generator's program at the base. -/
theorem boot_program {B : Boot} {m : Module} {k : Nat} {s0 : List UInt64}
    {limit dev header : UInt32} {pages : Nat} {is : List Instr}
    (h : bootProgram B m k s0 limit dev header pages = .ok is) (hc : CodeAt code B.org is) :
    ∃ prog, genProgram m k s0 B.base limit dev header pages udivmod64 = .ok prog ∧
      CodeAt code B.org (B.start ++ (B.init ++ prog)) ∧ CodeAt code B.base prog := by
  unfold bootProgram at h
  simp only [except_bind_ok, except_pure_ok] at h
  obtain ⟨prog, hprog, rfl⟩ := h
  refine ⟨prog, hprog, by rwa [List.append_assoc] at hc, (CodeAt.append.mp hc).2.at_eq ?_⟩
  rw [Boot.base, after_eq, List.length_append, Boot.start, liWord_length]

theorem add_four_four (a : UInt32) : a + 4 + 4 = after a 2 := by
  rw [after_eq, UInt32.add_assoc]
  exact congrArg (a + ·) (by decide)

/-- The setting of SP placed at the program counter: `LUI` and `ADDI` set x2 to `w` in two steps
and keep the memory, the trace, and the read count. -/
theorem run_start {s : State} {w : Nat} {rest : List Instr} (hw : w < 4294967296)
    (hc : CodeAt code s.pc (liWord sp w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = after s.pc 2 ∧
      t.sp = UInt32.ofNat w ∧ t.mem = s.mem ∧ t.trace = s.trace ∧ t.reads = s.reads := by
  obtain ⟨c1, c2⟩ := CodeAt.append.mp hc
  obtain ⟨c10, c11⟩ := CodeAt.cons.mp c1
  have e0 : exec P σ (.lui sp (field 1048576 (splitWord w).1)) s =
      some (slotRun P σ [.lui sp (field 1048576 (splitWord w).1)] s) := rfl
  have e1 : exec P σ (.addi sp sp (imm12 (splitWord w).2))
      (slotRun P σ [.lui sp (field 1048576 (splitWord w).1)] s) =
      some (slotRun P σ (liWord sp w) s) := rfl
  have p0 : (slotRun P σ [.lui sp (field 1048576 (splitWord w).1)] s).pc = s.pc + 4 := rfl
  have p1 : (slotRun P σ (liWord sp w) s).pc = s.pc + 4 + 4 := rfl
  have hv := (slotRun_liWord (P := P) (σ := σ) sp (by decide) hw s).1
  rw [x_sp_eq] at hv
  exact ⟨_, reach_exec c10 e0 (reach_exec (c11.at_eq p0.symm) e1 (.refl _)),
    c2.at_eq (by rw [p1, liWord_length, add_four_four, after_eq]), by rw [p1, add_four_four], hv,
    rfl, rfl, rfl⟩

/-- An image whose layout `B.setup` gives the setup of the area at `header` for the store of `am`
with a memory of `pages` pages, whose file of the words `pre` and the instructions the kernel's
check `hk` finds in the code map from `a`, run from its first instruction, a multiple of 4, to the
initialization's start: SP holds the layout's initial SP, the trace is empty, no read has
happened, and the machine holds the store in which `am` starts in the area, whose bytes are `Ram`
at a multiple of 4 below the stack's limit `lim`. -/
theorem setup_boot {B : Boot} {am m : Module} {pages : Nat} {gts : List ValueType}
    {header lim limit dev : UInt32} {k : Nat} {s0 : List UInt64} {pre : List UInt32} {a : UInt32}
    {n len : Nat} (hok : setupOk am pages = true) (hgt : globalTypesOf am = some gts)
    (hal : header % 4 = 0) (hram : ∀ j < areaSize pages, Ram P (header + UInt32.ofNat j))
    (hbelow : header.toNat + areaSize pages ≤ lim.toNat)
    (hk : bootFileOk pre (bootProgram (B.setup (setupCode header pages am)) m k s0 limit dev
      header pages) n len = true)
    (hf : FileAt code n len a) (horg : B.org = after a pre.length) (ho : B.org.toNat % 4 = 0)
    (b : State) (hb : Start B.org b) :
    ∃ t, Reach P σ code b t ∧ t.pc = after B.org (2 + (setupCode header pages am).length) ∧
      CodeAt code t.pc B.init ∧ t.sp = B.sp ∧ t.trace = [] ∧ t.reads = 0 ∧
      StoreRel P header lim pages gts (initStore am pages) t := by
  obtain ⟨is, hg, hc⟩ := boot_image hk hf
  rw [← horg] at hc
  obtain ⟨prog, -, hc', -⟩ := boot_program (B := B.setup (setupCode header pages am)) hg hc
  have hc2 : CodeAt code b.pc (liWord sp B.sp.toNat ++
      (setupCode header pages am ++ (B.init ++ prog))) := by
    rw [hb.pc, ← List.append_assoc (setupCode header pages am)]
    exact hc'
  obtain ⟨t1, r1, c1, p1, sp1, m1, tr1, rd1⟩ := run_start (P := P) (σ := σ) (toNat_lt32 B.sp) hc2
  rw [UInt32.ofNat_toNat] at sp1
  have hp1 : t1.pc = after B.org 2 := by rw [p1, hb.pc]
  obtain ⟨t2, r2, c2, p2, k2, hsr⟩ := setup_run (P := P) (σ := σ) hok hgt hal hram hbelow
    (by rw [hp1]; exact after_mod4 ho 2) c1
  refine ⟨t2, r1.trans r2, by rw [p2, hp1, after_after], (CodeAt.append.mp c2).1,
    k2.sp.trans sp1, by rw [k2.trace, tr1, hb.trace], by rw [k2.reads, rd1, hb.reads], hsr⟩

/-! ## The run from the first instruction -/

/-- The initialization `init`, placed at the program counter, a multiple of 4, runs to its end
with SP and memory unchanged, `r` device reads, and the accesses `t0 τ` appended to the trace,
where `τ` gives the values of its reads in order: `τ j` is the value of the read numbered `j` from
the reads before it. -/
def InitRuns (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32)
    (init : List Instr) (t0 : (Nat → UInt32) → List Access) (r : Nat) : Prop :=
  ∀ s : State, CodeAt code s.pc init → s.pc.toNat % 4 = 0 → ∃ t, Reach P σ code s t ∧
    t.pc = after s.pc init.length ∧ t.sp = s.sp ∧
    t.trace = s.trace ++ t0 (fun j => σ (j + s.reads)) ∧ t.reads = s.reads + r ∧ t.mem = s.mem

/-- The image of step `k` of `m`, whose program has an area, in a layout `B.setup` with the setup
of the area of `pages` pages at `header` for the store of `m`, whose file of the words `pre` and
the instructions the kernel's check `hk` finds in the code map from `a`, run from its first
instruction, counted: the setup leaves the store in which `m` starts in the area, the
initialization keeps it and appends `t0 σ` to the trace with its `r` reads, and `main` reaches the
loop's head after the setup's and the initialization's steps and again after each of `N` windows,
window `i` in at most 14 steps of `main`, the reset routine's, and the cost of Talos's run of the
step from the window's state, with the windows' accesses appended, the windows reading `σ` from
`σ r` on.  The step's call leaves the condition `J'`, which holds of the initial store with the
heap `heap`, and the reset routine leads from `J'` to the condition `J` of the next call.  The area's bytes
are `Ram` at a multiple of 4 below the stack's limit `lim`, the image's first instruction lies at a
multiple of 4, its initial SP lies above the outgoing area, and every state whose frame's base lies
at the outgoing area has the stack that `StackOk` states. -/
theorem setupBoot_run_steps {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {header lim dev : UInt32} {pages : Nat} {B : Boot} {pre : List UInt32} {a : UInt32}
    {n len : Nat} {words : G → List UInt64} (hlen : ∀ g, (words g).length = s0.length)
    {tick : G → UInt64 → G × UInt64} {J J' : Heap → Store Unit → Prop}
    (hcall : StepCall m k words tick J J') (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hcov : reachCovered m k = true)
    (hok : setupOk m pages = true) (hal : header % 4 = 0)
    (hram : ∀ j < areaSize pages, Ram P (header + UInt32.ofNat j))
    (hbelow : header.toNat + areaSize pages ≤ lim.toNat) (hdev : DevWindow P dev)
    {heap : Heap} (hat : heap.At (initStore m pages)) (hJ : J' heap (initStore m pages))
    (hk : bootFileOk pre (bootProgram (B.setup (setupCode header pages m)) m k s0 lim dev
      header pages) n len = true)
    (hf : FileAt code n len a) (horg : B.org = after a pre.length) (ho : B.org.toNat % 4 = 0)
    {t0 : (Nat → UInt32) → List Access} {r : Nat} (hinit : InitRuns P σ code B.init t0 r)
    (hfit : 8 * (s0.length + 1) ≤ B.sp.toNat)
    (hstk : ∀ s : State, s.base (biasOf m k s0) = B.sp - UInt32.ofNat (8 * (s0.length + 1)) →
      StackOk P (biasOf m k s0) lim (s0.length + 1) (stackBound m k) s)
    (g0 : G) (hs0 : words g0 = s0) (b : State) (hb : Start B.org b) (N : Nat) :
    Counted P σ code b ((B.setup (setupCode header pages m)).loopHead m k s0) N
      (WindowBound m k header words tick g0 (fun j => σ (j + r)))
      (fun i => t0 σ ++ windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + r))) i) := by
  obtain ⟨hao, -, gts, hgt, -, -⟩ := of_setupOk hok
  obtain ⟨is, hg, hc⟩ := boot_image hk hf
  rw [← horg] at hc
  obtain ⟨prog, hprog, -, hcp⟩ := boot_program (B := B.setup (setupCode header pages m)) hg hc
  obtain ⟨t, rt, pt, ct, spt, trt, rdt, hsr⟩ := setup_boot (P := P) (σ := σ) hok hgt hal hram
    hbelow hk hf horg ho b hb
  obtain ⟨t1, r1, p1, sp1, tr1, rd1, mm1⟩ := hinit t ct (by rw [pt]; exact after_mod4 ho _)
  have hp1 : t1.pc = (B.setup (setupCode header pages m)).base := by
    rw [p1, pt, after_after]
    show _ = after B.org (2 + (setupCode header pages m ++ B.init).length)
    rw [List.length_append, Nat.add_assoc]
  have hsp1 : t1.sp = B.sp := sp1.trans spt
  have h := main_run_steps (P := P) (σ := σ) (code := code) hlen hcall hreset hm hprog hcp
    (by rw [Boot.base]; exact after_mod4 ho _) hcov hdev hat hJ
    (by show pages ≤ 65535; have := cap_lt_of_areaOk hao; omega) g0 hs0 t1 hp1
    (by rw [hsp1]; exact hfit)
    (hstk _ (by rw [← hsp1]; exact UInt32.add_sub_cancel _ _))
    (fun _ => ⟨gts, hgt, hsr.congr fun c _ => by rw [mm1]⟩) N
  rw [tr1, rd1, trt, rdt, List.nil_append, Nat.zero_add] at h
  exact h.of_reach (rt.trans r1)

/-- The run of `setupBoot_run_steps` without the counts: from the image's first instruction, the
model reaches the loop's head of `main` with the initialization's accesses and those of the first
`N` windows in the trace. -/
theorem setupBoot_run {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {header lim dev : UInt32} {pages : Nat} {B : Boot} {pre : List UInt32} {a : UInt32}
    {n len : Nat} {words : G → List UInt64} (hlen : ∀ g, (words g).length = s0.length)
    {tick : G → UInt64 → G × UInt64} {J J' : Heap → Store Unit → Prop}
    (hcall : StepCall m k words tick J J') (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hcov : reachCovered m k = true)
    (hok : setupOk m pages = true) (hal : header % 4 = 0)
    (hram : ∀ j < areaSize pages, Ram P (header + UInt32.ofNat j))
    (hbelow : header.toNat + areaSize pages ≤ lim.toNat) (hdev : DevWindow P dev)
    {heap : Heap} (hat : heap.At (initStore m pages)) (hJ : J' heap (initStore m pages))
    (hk : bootFileOk pre (bootProgram (B.setup (setupCode header pages m)) m k s0 lim dev
      header pages) n len = true)
    (hf : FileAt code n len a) (horg : B.org = after a pre.length) (ho : B.org.toNat % 4 = 0)
    {t0 : (Nat → UInt32) → List Access} {r : Nat} (hinit : InitRuns P σ code B.init t0 r)
    (hfit : 8 * (s0.length + 1) ≤ B.sp.toNat)
    (hstk : ∀ s : State, s.base (biasOf m k s0) = B.sp - UInt32.ofNat (8 * (s0.length + 1)) →
      StackOk P (biasOf m k s0) lim (s0.length + 1) (stackBound m k) s)
    (g0 : G) (hs0 : words g0 = s0) (b : State) (hb : Start B.org b) (N : Nat) :
    ∃ t, Reach P σ code b t ∧ t.pc = (B.setup (setupCode header pages m)).loopHead m k s0 ∧
      t.trace = t0 σ ++ windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + r))) N :=
  (setupBoot_run_steps hlen hcall hreset hm hcov hok hal hram hbelow hdev hat hJ hk hf horg ho
    hinit hfit hstk g0 hs0 b hb N).reach

end LeanExe.RV32
