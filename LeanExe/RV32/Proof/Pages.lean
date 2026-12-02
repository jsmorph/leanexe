module

public import LeanExe.RV32.Proof.Access
public import LeanExe.RV32.Proof.Pair

@[expose] public section

/-!
The simulation of `memory.size` and `memory.grow`, after `sim_memorySize` and `sim_memoryGrow` of
`LeanExe/A64/Proof/Memory.lean`.  Both load the size word, which `StoreRel` relates to the
memory's pages, with `LW` at x5 after `liWord` has set x5 to the area's address, and `pagesOps`
computes the pages from it.  `memory.size` stores the pages as an `i32`.  `memory.grow` computes
the pages into x4, and `growOps` gives, without a branch, the size word of the new pages in x6 and
in x7 1 when the growth would pass the cap and 0 otherwise.  The code stores x6 at the area's
address, the size word of the pages that Talos's `Mem.grow` gives or the old size word after a
failure, and stores the old pages or `0xFFFFFFFF` as the result.  `StoreRel.grow` states the
relation after the store of the size word, which lies below the stack's limit, so the frame keeps
its bytes.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The size word -/

/-- `LW t, 0(x5)` of a word that passes the checks, in one step. -/
theorem steps_lw5 {s : State} {t : Fin 8} (ht : t.val ≠ 1 ∧ t.val ≠ 2)
    (hc : CodeAt code s.pc [.lw t 5 0]) (hw : WordOk P (s.x 5)) :
    Steps P σ code 1 s { s.setX t (load32 s.mem (s.x 5)) with pc := s.pc + 4 } ∧
      Keeps s { s.setX t (load32 s.mem (s.x 5)) with pc := s.pc + 4 } := by
  have e := exec_lw_ok (P := P) (σ := σ) (s := s) (t := t) (n := 5) (imm := 0)
    (by show WordOk P (s.x 5 + sext 12 0); rw [sext_small (by decide)]; simpa using hw)
  rw [show sext 12 (0 : Fin 4096).val = 0 from sext_small (k := 0) (by decide),
    UInt32.add_zero] at e
  exact ⟨steps_exec hc e (.refl _), ((Keeps.refl s).setX _ ht.1 ht.2).withPc _⟩

/-- `SW t, 0(x5)` of a word that passes the checks, in one step. -/
theorem steps_sw5 {s : State} {t : Fin 8} (hc : CodeAt code s.pc [swImm t 5 0])
    (hw : WordOk P (s.x 5)) :
    Steps P σ code 1 s { s with mem := store32 s.mem (s.x 5) (s.x t), pc := s.pc + 4 } ∧
      Keeps s { s with mem := store32 s.mem (s.x 5) (s.x t), pc := s.pc + 4 } := by
  have e := exec_sw_ok (P := P) (σ := σ) (s := s) (t := t) (n := 5) (imm := 0)
    (by show WordOk P (s.x 5 + sext 12 0); rw [sext_small (by decide)]; simpa using hw)
  rw [show sext 12 (0 : Fin 4096).val = 0 from sext_small (k := 0) (by decide),
    UInt32.add_zero] at e
  exact ⟨steps_exec hc e (.refl _), (Keeps.refl s).withMem _ _⟩

/-- The pages from the size word: the word plus 8, shifted right by 16. -/
theorem pages_of_size {p : Nat} (h1 : 1 ≤ p) (h2 : p < 65536) :
    (UInt32.ofNat (p * 65536 - 8) + sext 12 (imm12 8).val) >>> UInt32.ofNat (16 : Fin 32).val =
      UInt32.ofNat p := by
  apply UInt32.toNat_inj.mp
  rw [show sext 12 (imm12 8).val = 8 by decide, show UInt32.ofNat (16 : Fin 32).val = 16 from rfl,
    UInt32.toNat_shiftRight, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
    show (16 : UInt32).toNat = 16 from rfl, show (8 : UInt32).toNat = 8 from rfl,
    Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Nat.reduceMod]
  omega

/-- The size word of `n` pages: `n` shifted left by 16, less 8. -/
theorem size_word {n : Nat} (h1 : 1 ≤ n) (h2 : n < 65536) :
    UInt32.ofNat n <<< UInt32.ofNat (16 : Fin 32).val + sext 12 (imm12 (-8)).val =
      UInt32.ofNat (n * 65536 - 8) := by
  apply UInt32.toNat_inj.mp
  rw [show sext 12 (imm12 (-8)).val = 0xFFFFFFF8 by decide,
    show UInt32.ofNat (16 : Fin 32).val = 16 from rfl, UInt32.toNat_add, UInt32.toNat_shiftLeft,
    UInt32.toNat_ofNat', UInt32.toNat_ofNat', show (16 : UInt32).toNat = 16 from rfl,
    show (0xFFFFFFF8 : UInt32).toNat = 4294967288 from rfl, Nat.shiftLeft_eq]
  simp only [Nat.reducePow, Nat.reduceMod]
  omega

theorem or_ones (x : UInt32) : x ||| 0xFFFFFFFF = 0xFFFFFFFF := by
  apply UInt32.toBitVec_inj.mp
  rw [UInt32.toBitVec_or, show (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 from rfl,
    BitVec.or_allOnes]

/-! ## The store relation after a growth -/

/-- The relation after a growth of the memory to `n` pages within the cap, whose size word the
machine stores at the area's address. -/
theorem StoreRel.grow {area lim : UInt32} {cap : Nat} {gts : List ValueType} {α : Type}
    {st : Store α} {s t : State} (h : StoreRel P area lim cap gts st s) {n : Nat}
    (h1 : st.mem.pages ≤ n) (h2 : n ≤ cap)
    (hmem : t.mem = store32 s.mem area (UInt32.ofNat (n * 65536 - 8))) :
    StoreRel P area lim cap gts { st with mem := { st.mem with pages := n } } t := by
  have hgl := h.glen
  have hlen := h.types.length
  have hc := h.cap_lt
  have hp1 := h.pages.1
  have hmem' : t.mem = store32 s.mem (area + UInt32.ofNat 0) (UInt32.ofNat (n * 65536 - 8)) := by
    rw [hmem, show area + UInt32.ofNat 0 = area by simp]
  refine ⟨h.caps, h.cap_lt, h.glen, ⟨by show 1 ≤ n; omega, h2⟩, ?_, h.types, fun i hi => ?_,
    fun j hj => ?_, h.ram, h.below, h.aligned⟩
  · show load32 t.mem area = UInt32.ofNat (n * 65536 - 8)
    rw [hmem, load32_store32]
  · change i < st.globals.globals.length at hi
    show SlotRel st.globals.globals[i] (load32 t.mem (area + UInt32.ofNat (8 * (i + 1))))
      (load32 t.mem (area + UInt32.ofNat (8 * (i + 1) + 4)))
    rw [hmem', load32_store32_off (by omega) (by omega) (by omega),
      load32_store32_off (by omega) (by omega) (by omega)]
    exact h.globals i hi
  · show t.mem (area + UInt32.ofNat (4096 + j)) = st.mem.bytes j
    rw [hmem', store32_off_far (by omega) (by omega) (by omega)]
    exact h.bytes j hj

/-- A word store below the stack's limit keeps every byte from the frame's base up. -/
theorem aboveSame_store1 {b : Nat} {s t : State} {lim c w : UInt32}
    (hl : lim.toNat ≤ (s.base b).toNat) (hc : c.toNat + 4 ≤ lim.toNat)
    (hmem : t.mem = store32 s.mem c w) : AboveSame (s.base b) s t :=
  fun d hd => by rw [hmem, store32_low (by omega)]

/-- The relation at a state whose x2 and whose memory from the frame's base up are those of
`ms`. -/
theorem Inv.of_above {E : Env} {σs : List ValueType} {sl : Locals} {ms t : State}
    (hinv : Inv P E σs sl ms) (hsp : t.sp = ms.sp) (ha : AboveSame (ms.base E.bias) ms t) :
    Inv P E σs sl t :=
  Inv.pop_above hinv (vs := sl.values) (fun _ _ h => h) (Nat.le_refl _) hinv.types hsp ha

/-! ## `memory.size` -/

theorem sim_memorySize (F : Nat) : InstrSim P σ code F .memorySize := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc hal need D _ _ _
  obtain ⟨A, hA, hlt, h2, h3, rfl, rfl⟩ := gen_memorySize hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have h64 := (hal (by rw [hA]; rfl)).1
      simp only [execOne.eq_def, h64, sizeValue_false]
      have hsrA := hsr A hA
      obtain ⟨-, hp1, hp2⟩ := hsrA.size_toNat
      have hcl := hsrA.cap_lt
      have hh := hinv.len
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hwh : WordOk P A.header := by
        simpa using hsrA.word (o := 0) (by decide) (by unfold areaSize; omega)
      rw [← hpc] at hcode
      obtain ⟨c1, c23⟩ := CodeAt.append.mp hcode
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) (slotsOk_ops (P := P)
        (x2 := ms.sp) (liWord_ops 5 (by decide) A.header.toNat)) c1
      obtain ⟨m1, s1⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.header.toNat)
        ms
      obtain ⟨x51, -⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.header) ms
      rw [UInt32.ofNat_toNat] at x51
      generalize hu1 : slotRun P σ (liWord 5 A.header.toNat) ms = u1 at r1 p1 k1 m1 s1 x51
      rw [← p1] at c23
      obtain ⟨c2, c3⟩ := CodeAt.append.mp c23
      obtain ⟨r2, k2⟩ := steps_lw5 (P := P) (σ := σ) (t := 3) (by decide) c2
        (by rw [x51]; exact hwh)
      generalize hu2 : ({ u1.setX 3 (load32 u1.mem (u1.x 5)) with pc := u1.pc + 4 } : State) = u2
        at r2 k2
      have u2m : u2.mem = ms.mem := by rw [← hu2]; exact (State.setX_mem _ _ _).trans m1
      have u2p : u2.pc = u1.pc + 4 := by rw [← hu2]
      have u23 : u2.x 3 = UInt32.ofNat (st.mem.pages * 65536 - 8) := by
        rw [← hu2, State.x_withPc, State.x_setX_same _ _ _ (by decide), x51, m1, hsrA.size]
      have hb2 : u2.base E.bias = ms.base E.bias := by unfold State.base; rw [k2.sp, s1]
      have hok : SlotsOk P u2.sp (pagesOps 3 ++ st2 E.bias 3 0 (E.frame.opAt σs.length)) :=
        slotsOk_append (slotsOk_ops rfl)
          (slotsOk_sw (ms := u2) h2 (by omega)
            (by rw [hb2]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (by omega) h3 (by rw [hb2]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
      have hc3 : CodeAt code u2.pc (pagesOps 3 ++ st2 E.bias 3 0 (E.frame.opAt σs.length)) :=
        c3.at_eq (by rw [u2p]; addr_eq)
      obtain ⟨r3, p3, k3⟩ := steps_slots (σ := σ) hok hc3
      have hops : (pagesOps 3).all Instr.opForm = true := rfl
      obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops u2
      have x33 : (slotRun P σ (pagesOps 3) u2).x 3 = UInt32.ofNat st.mem.pages := by
        simp only [pagesOps]
        regs_simp
        rw [u23]
        exact pages_of_size hp1 (by omega)
      have hb3 : (slotRun P σ (pagesOps 3) u2).base E.bias = ms.base E.bias := by
        unfold State.base; rw [s3, k2.sp, s1]
      have mz := slotRun_st2 (P := P) (σ := σ) (slotRun P σ (pagesOps 3) u2) 3 0 h2 h3
      rw [m3, u2m, hb3, x33, State.x_zero, ← slotRun_append] at mz
      generalize hz : slotRun P σ (pagesOps 3 ++ st2 E.bias 3 0 (E.frame.opAt σs.length)) u2 = z
        at r3 p3 k3 mz
      refine Outcome.mono (outcome_store (z := z) (r := .i32 (UInt32.ofNat st.mem.pages)) hinv hsr
        (r1.trans (r2.trans r3)) ?_ (by rw [k3.sp, k2.sp, s1])
        (by rw [k3.trace, k2.trace, k1.trace]) (by rw [k3.reads, k2.reads, k1.reads]) mz hlt hb hh
        hinv.stack ⟨rfl, rfl⟩ (Typed.cons trivial hinv.types)) (le_costOne_plain rfl rfl)
      rw [p3, u2p, p1, hpc]
      simp only [pagesOps]
      addr_eq

/-! ## `memory.grow` -/

/-- What `growOps` leaves from the delta `d` in x3 and the pages `p` in x4, at most the cap
`cap`, below 65,536: x4 and x5 keep their values, x7 is 0 when the pages plus the delta lie within
the cap and 1 otherwise, and x6 holds the size word of the pages plus the delta, or of the pages
when the growth would pass the cap. -/
theorem regs_grow (u : State) (d : UInt32) {p cap : Nat} (hp : 1 ≤ p) (hpc : p ≤ cap)
    (hc : cap < 65536) (h3 : u.x 3 = d) (h4 : u.x 4 = UInt32.ofNat p) :
    (slotRun P σ (growOps cap) u).x 4 = UInt32.ofNat p ∧
      (slotRun P σ (growOps cap) u).x 5 = u.x 5 ∧
      (slotRun P σ (growOps cap) u).x 7 = (if p + d.toNat ≤ cap then 0 else 1) ∧
      (slotRun P σ (growOps cap) u).x 6 =
        UInt32.ofNat ((if p + d.toNat ≤ cap then p + d.toNat else p) * 65536 - 8) := by
  unfold growOps
  rw [slotRun_append]
  obtain ⟨x6, xo⟩ := slotRun_liWord (P := P) (σ := σ) 6 (by decide) (w := cap) (by omega) u
  generalize hw : slotRun P σ (liWord 6 cap) u = w at x6 xo
  have w3 : w.x 3 = d := by rw [xo 3 (by decide), h3]
  have w4 : w.x 4 = UInt32.ofNat p := by rw [xo 4 (by decide), h4]
  have w5 : w.x 5 = u.x 5 := xo 5 (by decide)
  have hd := toNat_lt32 d
  regs_simp
  rw [w3, w4, w5, x6]
  have hlt : UInt32.ofNat cap - UInt32.ofNat p < d ↔ ¬ (p + d.toNat ≤ cap) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      simp only [Nat.reducePow]
      omega), UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  by_cases hfit : p + d.toNat ≤ cap
  · rw [decide_eq_false fun h => hlt.mp h hfit, ite_eq_left hfit, ite_eq_left hfit,
      show flag false = 0 from rfl,
      show (0 : UInt32) + sext 12 (imm12 (-1)).val = 0xFFFFFFFF by decide, and_ones,
      show UInt32.ofNat p + d = UInt32.ofNat (p + d.toNat) by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        simp only [Nat.reducePow]
        omega]
    exact ⟨rfl, rfl, rfl, size_word (by omega) (by omega)⟩
  · rw [decide_eq_true (hlt.mpr hfit), ite_eq_right hfit, ite_eq_right hfit,
      show flag true = 1 from rfl,
      show (1 : UInt32) + sext 12 (imm12 (-1)).val = 0 by decide, UInt32.and_zero,
      UInt32.add_zero]
    exact ⟨rfl, rfl, rfl, size_word hp (by omega)⟩

theorem sim_memoryGrow (F : Nat) : InstrSim P σ code F .memoryGrow := by
  intro E ctl σs a is fin hgen hcode _ _ hb hctl α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨A, hA, hb1, hhead, hlt, h0, h1, rfl, rfl⟩ := gen_memoryGrow hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hsrA := hsr A hA
      obtain ⟨-, hp1, hp2⟩ := hsrA.size_toNat
      have hcl := hsrA.cap_lt
      have hh := hinv.len
      have hfit' := hinv.frame.fits
      have hlim := hinv.frame.limit
      have hbA := hsrA.below
      unfold areaSize at hbA
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      obtain ⟨d, vs, hv⟩ := hinv.types.i32_head hhead
      have hvl : vs.length = σs.length - 1 := by rw [hv, List.length_cons] at hh; omega
      have htop := hinv.stack vs.length (.i32 d) (by
        rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
          Nat.sub_self, List.getElem?_cons_zero])
      rw [hvl] at htop
      obtain ⟨hd0, -⟩ := htop
      have hwh : WordOk P A.header := by
        simpa using hsrA.word (o := 0) (by decide) (by unfold areaSize; omega)
      -- the delta and the area's address
      rw [← hpc] at hcode
      obtain ⟨c1, c2⟩ := CodeAt.append.mp hcode
      have hok1 : SlotsOk P ms.sp ([.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
          E.bias))] ++ liWord 5 A.header.toNat) :=
        slotsOk_lw (t := 3) (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_ops (liWord_ops 5 (by decide) _))
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok1 c1
      have e1 := sp_add_spOff h0 (show E.frame.opAt (σs.length - 1) < E.bias + 2048 by omega) ms
      have hl3 : (slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
          E.bias))] ms).x 3 = d := by
        rw [← hd0, ← e1]; rfl
      obtain ⟨x51, xo⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.header)
        (slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ms)
      obtain ⟨m1, s1⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.header.toNat)
        (slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ms)
      rw [UInt32.ofNat_toNat] at x51
      have x31 := xo 3 (by decide)
      rw [hl3] at x31
      rw [← slotRun_append] at m1 s1 x51 x31
      generalize hu1 : slotRun P σ ([.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
        E.bias))] ++ liWord 5 A.header.toNat) ms = u1 at r1 p1 k1 m1 s1 x51 x31
      replace m1 : u1.mem = ms.mem := m1
      replace s1 : u1.sp = ms.sp := s1
      -- the size word
      rw [← p1] at c2
      obtain ⟨cL, c3⟩ := CodeAt.append.mp c2
      obtain ⟨r2, k2⟩ := steps_lw5 (P := P) (σ := σ) (t := 4) (by decide) cL
        (by rw [x51]; exact hwh)
      generalize hu2 : ({ u1.setX 4 (load32 u1.mem (u1.x 5)) with pc := u1.pc + 4 } : State) = u2
        at r2 k2
      have u2m : u2.mem = ms.mem := by rw [← hu2]; exact (State.setX_mem _ _ _).trans m1
      have u2p : u2.pc = u1.pc + 4 := by rw [← hu2]
      have u23 : u2.x 3 = d := by
        rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (by decide), x31]
      have u24 : u2.x 4 = UInt32.ofNat (st.mem.pages * 65536 - 8) := by
        rw [← hu2, State.x_withPc, State.x_setX_same _ _ _ (by decide), x51, m1, hsrA.size]
      have u25 : u2.x 5 = A.header := by
        rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (by decide), x51]
      -- the pages and the growth
      obtain ⟨c3a, c4⟩ := CodeAt.append.mp c3
      replace c3a := c3a.at_eq (b := u2.pc) (by rw [u2p]; addr_eq)
      have hops2 : (pagesOps 4 ++ growOps A.pages).all Instr.opForm = true := by
        rw [List.all_append, growOps, List.all_append, liWord_ops 6 (by decide)]; rfl
      obtain ⟨r3, p3, k3⟩ := steps_slots (σ := σ) (slotsOk_ops (P := P) (x2 := u2.sp) hops2) c3a
      obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops2 u2
      have v4 : (slotRun P σ (pagesOps 4) u2).x 4 = UInt32.ofNat st.mem.pages := by
        simp only [pagesOps]
        regs_simp
        rw [u24]
        exact pages_of_size hp1 (by omega)
      have v3 : (slotRun P σ (pagesOps 4) u2).x 3 = d := by
        simp only [pagesOps]; regs_simp; exact u23
      have v5 : (slotRun P σ (pagesOps 4) u2).x 5 = A.header := by
        simp only [pagesOps]; regs_simp; exact u25
      obtain ⟨g4, g5, g7, g6⟩ := regs_grow (P := P) (σ := σ) (slotRun P σ (pagesOps 4) u2) d hp1
        hp2 hcl v3 v4
      rw [v5, ← slotRun_append] at g5
      rw [← slotRun_append] at g4 g7 g6
      generalize hu3 : slotRun P σ (pagesOps 4 ++ growOps A.pages) u2 = u3
        at r3 p3 k3 m3 s3 g4 g5 g6 g7
      -- the store of the size word
      obtain ⟨cW, c5⟩ := CodeAt.append.mp c4
      replace cW := cW.at_eq (b := u3.pc) (by
        rw [p3, u2p]; simp only [pagesOps, growOps]; addr_eq)
      obtain ⟨r4, k4⟩ := steps_sw5 (P := P) (σ := σ) (t := 6) cW (by rw [g5]; exact hwh)
      generalize hu4 : ({ u3 with mem := store32 u3.mem (u3.x 5) (u3.x 6), pc := u3.pc + 4 } :
        State) = u4 at r4 k4
      have u4m : u4.mem = store32 ms.mem A.header (UInt32.ofNat
          ((if st.mem.pages + d.toNat ≤ A.pages then st.mem.pages + d.toNat else st.mem.pages) *
            65536 - 8)) := by
        rw [← hu4]
        show store32 u3.mem (u3.x 5) (u3.x 6) = _
        rw [m3, u2m, g5, g6]
      have u4x : ∀ e, u4.x e = u3.x e := fun e => by rw [← hu4]; rfl
      have u4p : u4.pc = u3.pc + 4 := by rw [← hu4]
      have hsp4 : u4.sp = ms.sp := by rw [k4.sp, k3.sp, k2.sp, s1]
      have hb4 : u4.base E.bias = ms.base E.bias := base_eq hsp4
      have hab : AboveSame (ms.base E.bias) ms u4 :=
        aboveSame_store1 (lim := E.limit) (by omega) (by omega) u4m
      have hinv4 := Inv.of_above hinv hsp4 hab
      -- the result
      have hok5 : SlotsOk P u4.sp ([.sub 7 0 7, .or 3 4 7] ++
          st2 E.bias 3 0 (E.frame.opAt (σs.length - 1))) :=
        slotsOk_append (slotsOk_ops rfl)
          (slotsOk_sw (ms := u4) h0 (by omega)
            (by rw [hb4]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (by omega) h1 (by rw [hb4]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
      replace c5 := c5.at_eq (b := u4.pc) (by
        rw [u4p, p3, u2p]; simp only [pagesOps, growOps]; addr_eq)
      obtain ⟨r5, p5, k5⟩ := steps_slots (σ := σ) hok5 c5
      have x35 : (slotRun P σ [.sub 7 0 7, .or 3 4 7] u4).x 3 = u3.x 4 ||| (0 - u3.x 7) := by
        regs_simp
        rw [u4x, u4x]
      obtain ⟨m5, s5⟩ := slotRun_ops (P := P) (σ := σ) (ops := [.sub 7 0 7, .or 3 4 7]) rfl u4
      have hb5 : (slotRun P σ [.sub 7 0 7, .or 3 4 7] u4).base E.bias = u4.base E.bias := by
        unfold State.base; rw [s5]
      have mz := slotRun_st2 (P := P) (σ := σ) (slotRun P σ [.sub 7 0 7, .or 3 4 7] u4) 3 0 h0 h1
      rw [m5, hb5, x35, State.x_zero, ← slotRun_append, g4] at mz
      generalize hz : slotRun P σ ([.sub 7 0 7, .or 3 4 7] ++
        st2 E.bias 3 0 (E.frame.opAt (σs.length - 1))) u4 = z at r5 p5 k5 mz
      have hbelow : ∀ h v, vs.reverse[h]? = some v → ValAt E.bias u4 (E.frame.opAt h) v :=
        fun h v hv' => by
          have hl := getElem?_reverse_lt hv'
          obtain ⟨hh8, hhlr, -⟩ := E.frame.opAt_bounds (k := h) (by omega)
          exact (hinv.stack h v (by rw [hv, getElem?_reverse_cons hl]; exact hv')).of_above
            hsp4 hab (by omega)
      have hty := hinv.types
      rw [hv] at hty
      have key : ∀ {st' : Store α} (x : UInt32), StoreOk P E.toShared st' u4 →
          UInt32.ofNat st.mem.pages ||| (0 - u3.x 7) = x →
          Outcome P σ code E ctl (some (.i32 :: σs.tail))
            (after ms.pc (([Instr.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
              E.bias))] ++ liWord 5 A.header.toNat) ++ ([Instr.lw 4 5 0] ++
              ((pagesOps 4 ++ growOps A.pages) ++ ([swImm 6 5 0] ++ ([Instr.sub 7 0 7, .or 3 4 7] ++
                st2 E.bias 3 0 (E.frame.opAt (σs.length - 1))))))).length)
            (.Fallthrough st' { sl with values := .i32 x :: vs })
            (costOne (f + 1) m st sl (ctl.map Ctl.arity) .memoryGrow {}) ms :=
        fun x hsr4 hx => (Outcome.trans hctl (r1.trans (r2.trans (r3.trans r4))) hsp4
          (by rw [k4.trace, k3.trace, k2.trace, k1.trace])
          (by rw [k4.reads, k3.reads, k2.reads, k1.reads]) (BodyKeeps.of_above hinv.frame hab)
          (Below.of_above hinv.frame (by omega) hab)
          (outcome_store (z := z) (r := .i32 x) hinv4 hsr4 r5
            (by rw [p5, u4p, p3, u2p, p1]; simp only [pagesOps, growOps]; addr_eq)
            k5.sp k5.trace k5.reads mz (by omega) (by omega)
            hvl hbelow ⟨hx, rfl⟩ (Typed.cons (t := .i32) trivial hty.tail))).mono
          (le_costOne_plain rfl rfl)
      have hgrow : st.mem.grow d (st.memoryCap m 0) =
          if st.mem.pages + d.toNat ≤ A.pages then
            some ({ st.mem with pages := st.mem.pages + d.toNat }, st.mem.pages)
          else none := by
        simp [Mem.grow, Store.memoryCap, hsrA.caps]
      rw [hpc] at key
      by_cases hfit : st.mem.pages + d.toNat ≤ A.pages
      · rw [ite_eq_left hfit] at hgrow g7 u4m
        simp only [execOne.eq_def, hv, hgrow]
        exact key _ (fun A' hA' => by
          rw [hA] at hA'
          cases hA'
          exact hsrA.grow (by omega) hfit u4m)
          (by rw [g7, UInt32.sub_self, UInt32.or_zero])
      · rw [ite_eq_right hfit] at hgrow g7 u4m
        simp only [execOne.eq_def, hv, hgrow]
        exact key _ (fun A' hA' => by
          rw [hA] at hA'
          cases hA'
          exact hsrA.grow (Nat.le_refl _) hp2 u4m)
          (by rw [g7, show (0 : UInt32) - 1 = 0xFFFFFFFF by decide, or_ones])

end LeanExe.RV32
