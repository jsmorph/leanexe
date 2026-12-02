module

public import LeanExe.RV32.Proof.Constructs

@[expose] public section

/-!
The simulation of the forms that access the area, after `LeanExe/M7/Proof/Access.lean`.  A
program with these forms has an area, so `StoreOk` gives the store relation `StoreRel` at the
area's header `A.header`.  The code sets x5 to the header with `LUI` and `ADDI` and loads or stores
the words of a global at x5 plus `8 (i + 1)`.  A store into the area lies below the stack's limit,
so it keeps every byte of the frame, which `AboveSame` states for the bytes from the frame's base
up.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Words -/

/-- The byte at `c` keeps its value under a word store whose four bytes end at or below `c`. -/
theorem store32_low {m : UInt32 → UInt8} {b v c : UInt32} (h : b.toNat + 4 ≤ c.toNat) :
    store32 m b v c = m c := by
  apply store32_far
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega),
    show (4 : UInt32).toNat = 4 from rfl]
  omega

/-- A word store at the offset `x` from `c` leaves the byte at the offset `o` outside its four
bytes. -/
theorem store32_off_far {m : UInt32 → UInt8} {c v : UInt32} {x o : Nat}
    (hx : x + 4 ≤ 4294967296) (ho : o < 4294967296) (hd : o < x ∨ x + 4 ≤ o) :
    store32 m (c + UInt32.ofNat x) v (c + UInt32.ofNat o) = m (c + UInt32.ofNat o) := by
  apply store32_far
  rw [UInt32.lt_iff_toNat_lt, toNat_sub_offsets c (by omega) ho,
    show (4 : UInt32).toNat = 4 from rfl]
  omega

theorem sext_small {k : Nat} (h : k < 2048) : sext 12 k = UInt32.ofNat k := by
  unfold sext
  simp only [Nat.reduceSub, Nat.reducePow, h, ↓reduceIte]

/-- A word of the area at an offset that is a multiple of 4 passes the checks of a load and a
store. -/
theorem StoreRel.word {area lim : UInt32} {cap : Nat} {gts : List ValueType} {α : Type}
    {st : Store α} {s : State} (h : StoreRel P area lim cap gts st s) {o : Nat}
    (ho : o % 4 = 0) (hn : o + 4 ≤ areaSize cap) : WordOk P (area + UInt32.ofNat o) :=
  wordOk_of_ram h.ram h.aligned ho hn

/-- The relation after the stores of the words `w0` and `w1` of `v`, of the type `gts[i]`, into the
slot of global `i`. -/
theorem StoreRel.setGlobal {area lim : UInt32} {cap : Nat} {gts : List ValueType}
    {α : Type} {st : Store α} {s t : State} (h : StoreRel P area lim cap gts st s) {i : Nat}
    (hi : i < gts.length) {v : Value} {w0 w1 : UInt32} (hv : SlotRel v w0 w1)
    (ht : HasType gts[i] v)
    (hmem : t.mem = store32 (store32 s.mem (area + UInt32.ofNat (8 * (i + 1))) w0)
      (area + UInt32.ofNat (8 * (i + 1) + 4)) w1) :
    StoreRel P area lim cap gts { st with globals := { globals := st.globals.globals.set i v } }
      t := by
  have hgl := h.glen
  have hlen := h.types.length
  have hfar : ∀ o, o + 4 ≤ 8 * (i + 1) ∨ 8 * (i + 1) + 8 ≤ o → o + 4 ≤ 4294967296 →
      load32 t.mem (area + UInt32.ofNat o) = load32 s.mem (area + UInt32.ofNat o) :=
    fun o ho ho' => by
      rw [hmem, load32_store32_off (by omega) ho' (by omega),
        load32_store32_off (by omega) ho' (by omega)]
  refine ⟨h.caps, h.cap_lt, h.glen, h.pages, ?_, h.types.set hi ht, fun j hj => ?_,
    fun j hj => ?_, h.ram, h.below, h.aligned⟩
  · have e := hfar 0 (by omega) (by omega)
    rw [show area + UInt32.ofNat 0 = area by simp] at e
    rw [e]
    exact h.size
  · simp only [List.length_set] at hj
    show SlotRel _ (load32 t.mem (area + UInt32.ofNat (8 * (j + 1))))
      (load32 t.mem (area + UInt32.ofNat (8 * (j + 1) + 4)))
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self, hmem, load32_store32,
        load32_store32_off (by omega) (by omega) (by omega), load32_store32]
      exact hv
    · rw [List.getElem_set_ne (Ne.symm hji), hfar _ (by omega) (by omega),
        hfar _ (by omega) (by omega)]
      exact h.globals j hj
  · show t.mem (area + UInt32.ofNat (4096 + j)) = st.mem.bytes j
    have hcap : cap < 65536 := h.cap_lt
    rw [hmem, store32_off_far (by omega) (by omega) (by omega),
      store32_off_far (by omega) (by omega) (by omega)]
    exact h.bytes j hj

/-! ## Memory changed below the frame -/

/-- Every byte from `lo` up keeps in `t` its value in `s`. -/
def AboveSame (lo : UInt32) (s t : State) : Prop :=
  ∀ c : UInt32, lo.toNat ≤ c.toNat → t.mem c = s.mem c

theorem ValAt.of_above {b : Nat} {s t : State} {o : Nat} {v : Value} (h : ValAt b s o v)
    (hsp : t.sp = s.sp) (ha : AboveSame (s.base b) s t)
    (ho : (s.base b).toNat + o + 8 ≤ 4294967296) : ValAt b t o v := by
  unfold ValAt at h ⊢
  rw [base_eq hsp, load32_above ha (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega),
    load32_above ha (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)]
  exact h

theorem BodyKeeps.of_above {b : Nat} {fr : Frame} {lim : UInt32} {s t : State}
    (hf : FrameOk P b fr lim s) (ha : AboveSame (s.base b) s t) :
    BodyKeeps fr (s.base b) s t := by
  have hfit := hf.fits
  have hs := fr.size_eq
  refine ⟨load32_above ha (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega), fun c hc => ha c (by omega)⟩

theorem Below.of_above {b : Nat} {fr : Frame} {lim : UInt32} {s t : State} {h0 : Nat}
    (hf : FrameOk P b fr lim s) (hb : h0 ≤ fr.height) (ha : AboveSame (s.base b) s t) :
    Below b fr h0 s t := by
  have hfit := hf.fits
  intro h hh
  obtain ⟨hk8, hklr, hlrs⟩ := fr.opAt_bounds (k := h) (by omega)
  refine ⟨?_, ?_⟩ <;>
    exact load32_above ha (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The relation after a pop to the stack `vs`, whose values lie in the slots that they had, from
a state whose memory from the frame's base up and whose x2 are those of `ms`. -/
theorem Inv.pop_above {E : Env} {σs σ' : List ValueType} {sl : Locals} {ms t : State}
    {vs : List Value} (hinv : Inv P E σs sl ms)
    (hsuf : ∀ (h : Nat) (v : Value), vs.reverse[h]? = some v → sl.values.reverse[h]? = some v)
    (hlen : vs.length ≤ sl.values.length) (hty : Typed σ' vs) (hsp : t.sp = ms.sp)
    (ha : AboveSame (ms.base E.bias) ms t) : Inv P E σ' { sl with values := vs } t := by
  have hh := hinv.height
  have hfit := hinv.frame.fits
  refine ⟨by simp only; omega, fun h v hv => ?_, hinv.count, fun i v o hv ho => ?_, hinv.ltypes,
    hinv.frame.congr hsp, hty⟩
  · have hl := getElem?_reverse_lt hv
    obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds (k := h) (by simp only at hl; omega)
    exact (hinv.stack h v (hsuf h v hv)).of_above hsp ha (by omega)
  · obtain ⟨ho8, hob, -, -⟩ := Frame.localOff_bounds ho
    exact (hinv.locals i v o hv ho).of_above hsp ha (by omega)

/-- Two word stores below the stack's limit keep every byte from the frame's base up. -/
theorem aboveSame_store2 {b : Nat} {s t : State} {lim c w0 w1 : UInt32} {x : Nat}
    (hl : lim.toNat ≤ (s.base b).toNat) (hb : c.toNat + x + 8 ≤ lim.toNat)
    (hmem : t.mem = store32 (store32 s.mem (c + UInt32.ofNat x) w0)
      (c + UInt32.ofNat (x + 4)) w1) : AboveSame (s.base b) s t := by
  have hlim := toNat_lt32 lim
  intro d hd
  rw [hmem, store32_low (by rw [toNat_add_ofNat (by omega)]; omega),
    store32_low (by rw [toNat_add_ofNat (by omega)]; omega)]

/-! ## Code of the area -/

/-- Closes an equation of addresses that are a variable plus constants and lengths of code. -/
macro "addr_eq" : tactic =>
  `(tactic| (
      apply UInt32.toNat_inj.mp
      simp only [after_eq, UInt32.toNat_add, UInt32.toNat_ofNat, UInt32.toNat_ofNat', liWord, ld2,
        st2, boundsList, List.length_append, List.length_cons, List.length_nil, toNat_ofInt32,
        Int.reduceMod, Int.reduceToNat, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul,
        Nat.reduceMod] <;>
      omega))

theorem liWord_ops (d : Fin 8) (hd : d.val ≠ 1 ∧ d.val ≠ 2) (w : Nat) :
    (liWord d w).all Instr.opForm = true := by
  simp [liWord, Instr.opForm, Instr.regForm, Instr.slotForm, Instr.dest]; omega

/-- `liWord d w` sets register `d` to `w` and keeps every other register. -/
theorem slotRun_liWord (d : Fin 8) (hd : d.val ≠ 0) {w : Nat} (hw : w < 4294967296)
    (s : State) :
    (slotRun P σ (liWord d w) s).x d = UInt32.ofNat w ∧
      ∀ e : Fin 8, e ≠ d → (slotRun P σ (liWord d w) s).x e = s.x e := by
  have hhi := splitWord_hi w
  have hlo := splitWord_lo w
  have hsum := splitWord_sum hw
  unfold liWord
  rw [slotRun_cons, show slotStep P σ (.lui d (field 1048576 (splitWord w).1)) s =
    slotRun P σ [.lui d (field 1048576 (splitWord w).1)] s from rfl, slotRun_lui,
    slotRun_addi]
  refine ⟨?_, fun e he => ?_⟩
  · rw [State.x_withPc, State.x_setX_same _ _ _ hd, State.x_withPc,
      State.x_setX_same _ _ _ hd, field_lt hhi, sext_imm12 hlo.1 hlo.2, hsum]
  · rw [State.x_withPc, State.x_setX_ne _ _ he, State.x_withPc, State.x_setX_ne _ _ he]

/-- `LW t, imm(n)` whose word passes the checks. -/
theorem exec_lw_ok {s : State} {t n : Fin 8} {imm : Fin 4096}
    (hw : WordOk P (s.x n + sext 12 imm.val)) :
    exec P σ (.lw t n imm) s =
      some { s.setX t (load32 s.mem (s.x n + sext 12 imm.val)) with pc := s.pc + 4 } := by
  obtain ⟨h4, hd, hm⟩ := hw
  simp only [exec, loadWord, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
    Bool.false_eq_true, Option.map_some]

/-- `SW t, imm(n)` whose word passes the checks. -/
theorem exec_sw_ok {s : State} {t n : Fin 8} {imm : Fin 4096}
    (hw : WordOk P (s.x n + sext 12 imm.val)) :
    exec P σ (swImm t n imm) s =
      some { s with mem := store32 s.mem (s.x n + sext 12 imm.val) (s.x t), pc := s.pc + 4 } := by
  obtain ⟨h4, hd, hm⟩ := hw
  simp only [swImm, exec, swImm_imm, storeWord, h4, hd, hm, ne_eq, not_true_eq_false, ↓reduceIte,
    Bool.false_eq_true, Option.map_some]

/-- Two loads at x5 plus `o` and plus `o + 4` into x3 and x4, in two steps. -/
theorem steps_lw34 {s : State} {o : Nat} (h0 : o < 2048) (h1 : o + 4 < 2048)
    (hc : CodeAt code s.pc [.lw 3 5 ⟨o, by omega⟩, .lw 4 5 ⟨o + 4, by omega⟩])
    (hw0 : WordOk P (s.x 5 + UInt32.ofNat o)) (hw1 : WordOk P (s.x 5 + UInt32.ofNat (o + 4))) :
    ∃ t, Steps P σ code 2 s t ∧ t.pc = s.pc + 4 + 4 ∧ Keeps s t ∧ t.mem = s.mem ∧
      t.x 3 = load32 s.mem (s.x 5 + UInt32.ofNat o) ∧
      t.x 4 = load32 s.mem (s.x 5 + UInt32.ofNat (o + 4)) := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  have e0 := exec_lw_ok (P := P) (σ := σ) (s := s) (t := 3) (n := 5) (imm := ⟨o, by omega⟩)
    (by show WordOk P (s.x 5 + sext 12 o); rw [sext_small h0]; exact hw0)
  rw [show sext 12 (⟨o, by omega⟩ : Fin 4096).val = UInt32.ofNat o from sext_small h0] at e0
  generalize hu1 : ({ s.setX 3 (load32 s.mem (s.x 5 + UInt32.ofNat o)) with pc := s.pc + 4 } :
    State) = u1 at e0
  have k1 : Keeps s u1 := by
    rw [← hu1]; exact ((Keeps.refl s).setX _ (by decide) (by decide)).withPc _
  have u15 : u1.x 5 = s.x 5 := by rw [← hu1, State.x_withPc, State.x_setX_ne _ _ (by decide)]
  have u1m : u1.mem = s.mem := by rw [← hu1]; rfl
  have u1p : u1.pc = s.pc + 4 := by rw [← hu1]
  have e1 := exec_lw_ok (P := P) (σ := σ) (s := u1) (t := 4) (n := 5) (imm := ⟨o + 4, by omega⟩)
    (by show WordOk P (u1.x 5 + sext 12 (o + 4)); rw [sext_small h1, u15]; exact hw1)
  rw [show sext 12 (⟨o + 4, by omega⟩ : Fin 4096).val = UInt32.ofNat (o + 4) from
    sext_small h1, u15, u1m] at e1
  rw [← u1p] at c1
  refine ⟨_, steps_exec c0 e0 (steps_exec c1 e1 (Steps.refl _)),
    by show u1.pc + 4 = _; rw [u1p],
    k1.trans (((Keeps.refl u1).setX _ (by decide) (by decide)).withPc _),
    (State.setX_mem _ _ _).trans u1m, ?_, ?_⟩
  · rw [State.x_withPc, State.x_setX_ne _ _ (by decide), ← hu1, State.x_withPc,
      State.x_setX_same _ _ _ (by decide)]
  · rw [State.x_withPc, State.x_setX_same _ _ _ (by decide)]

/-- Two stores of x3 and x4 at x5 plus `o` and plus `o + 4`, in two steps. -/
theorem steps_sw34 {s : State} {o : Nat} (h0 : o < 2048) (h1 : o + 4 < 2048)
    (hc : CodeAt code s.pc [swImm 3 5 ⟨o, by omega⟩, swImm 4 5 ⟨o + 4, by omega⟩])
    (hw0 : WordOk P (s.x 5 + UInt32.ofNat o)) (hw1 : WordOk P (s.x 5 + UInt32.ofNat (o + 4))) :
    ∃ t, Steps P σ code 2 s t ∧ t.pc = s.pc + 4 + 4 ∧ Keeps s t ∧
      t.mem = store32 (store32 s.mem (s.x 5 + UInt32.ofNat o) (s.x 3))
        (s.x 5 + UInt32.ofNat (o + 4)) (s.x 4) := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  have e0 := exec_sw_ok (P := P) (σ := σ) (s := s) (t := 3) (n := 5) (imm := ⟨o, by omega⟩)
    (by show WordOk P (s.x 5 + sext 12 o); rw [sext_small h0]; exact hw0)
  rw [show sext 12 (⟨o, by omega⟩ : Fin 4096).val = UInt32.ofNat o from sext_small h0] at e0
  generalize hu1 : ({ s with
      mem := store32 s.mem (s.x 5 + UInt32.ofNat o) (s.x 3)
      pc := s.pc + 4 } : State) = u1 at e0
  have u1x : ∀ e, u1.x e = s.x e := fun e => by rw [← hu1]; rfl
  have u1p : u1.pc = s.pc + 4 := by rw [← hu1]
  have e1 := exec_sw_ok (P := P) (σ := σ) (s := u1) (t := 4) (n := 5) (imm := ⟨o + 4, by omega⟩)
    (by show WordOk P (u1.x 5 + sext 12 (o + 4)); rw [sext_small h1, u1x]; exact hw1)
  rw [show sext 12 (⟨o + 4, by omega⟩ : Fin 4096).val = UInt32.ofNat (o + 4) from
    sext_small h1, u1x, u1x] at e1
  rw [← u1p] at c1
  refine ⟨_, steps_exec c0 e0 (steps_exec c1 e1 (Steps.refl _)), by rw [u1p],
    by rw [← hu1]; exact ((Keeps.refl s).withMem _ _).withMem _ _, ?_⟩
  show store32 u1.mem _ _ = _
  rw [← hu1]

/-- The outcome when the model reaches, from `ms` in at most `c` steps, the end of an
instruction's code with x2, the device trace, and the read count unchanged and the memory that of
`ms` with the slot of height `k` holding `r`, the top of the new stack `r :: vs`. -/
theorem outcome_store {E : Env} {ctl : List Ctl} {σs σ' : List ValueType} {sl : Locals}
    {ms z : State} {endA : UInt32} {α : Type} {st : Store α} {k c : Nat} {vs : List Value}
    {r : Value} {w0 w1 : UInt32} (hinv : Inv P E σs sl ms) (hsr : StoreOk P E.toShared st ms)
    (hr' : Steps P σ code c ms z)
    (hp : z.pc = endA) (hsp : z.sp = ms.sp) (htr : z.trace = ms.trace) (hrd : z.reads = ms.reads)
    (hmem : z.mem = store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
      (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1)
    (hk : k < E.frame.height) (hb : curBase ctl ≤ k) (hvs : vs.length = k)
    (hbelow : ∀ h v, vs.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v)
    (hr : SlotRel r w0 w1) (hty : Typed σ' (r :: vs)) :
    Outcome P σ code E ctl (some σ') endA (.Fallthrough st { sl with values := r :: vs }) c ms :=
  ⟨σ', rfl, z, hr', hp, hsp, htr, hrd, keeps_write_op hinv.frame hmem hk,
    below_write_op hinv.frame hmem hk hb, Inv.write_op hinv hsp hmem hk hvs hbelow hr hty,
    hsr.congr (keepsBelow_write_op hinv.frame hmem hk)⟩

/-! ## Globals -/

theorem sim_globalGet (F i : Nat) : InstrSim P σ code F (.globalGet i) := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨A, t, hA, ht, hlt, h2, h3, h0, h1, rfl, rfl⟩ := gen_globalGet hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hsrA := hsr A hA
      have hgl := hsrA.types.length
      have hglen := hsrA.glen
      have hi : i < A.globals.length := (List.getElem?_eq_some_iff.mp ht).1
      have hi' : i < st.globals.globals.length := by omega
      simp only [execOne.eq_def, List.getElem?_eq_getElem hi']
      have hh := hinv.len
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hfit := hinv.frame.fits
      rw [← hpc] at hcode
      obtain ⟨c12, c3⟩ := CodeAt.append.mp hcode
      obtain ⟨c1, c2⟩ := CodeAt.append.mp c12
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) (slotsOk_ops (P := P)
        (x2 := ms.sp) (liWord_ops 5 (by decide) A.header.toNat)) c1
      obtain ⟨m1, s1⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.header.toNat)
        ms
      obtain ⟨x51, -⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.header) ms
      rw [UInt32.ofNat_toNat] at x51
      generalize hu1 : slotRun P σ (liWord 5 A.header.toNat) ms = u1 at r1 p1 k1 m1 s1 x51
      rw [show ms.pc + UInt32.ofNat (4 * (liWord 5 A.header.toNat).length) = u1.pc from p1.symm]
        at c2
      obtain ⟨u2, r2, p2, k2, m2, x32, x42⟩ := steps_lw34 (P := P) (σ := σ) h0 h1 c2
        (by rw [x51]; exact hsrA.word (by omega) (by unfold areaSize; omega))
        (by rw [x51]; exact hsrA.word (by omega) (by unfold areaSize; omega))
      rw [x51, m1] at x32 x42
      have hb2 : u2.base E.bias = ms.base E.bias := by unfold State.base; rw [k2.sp, s1]
      have hok : SlotsOk P u2.sp (st2 E.bias 3 4 (E.frame.opAt σs.length)) :=
        slotsOk_sw (ms := u2) h2 (by omega)
          (by rw [hb2]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (by omega) h3 (by rw [hb2]; exact hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _))
      have hc3 : CodeAt code u2.pc (st2 E.bias 3 4 (E.frame.opAt σs.length)) :=
        c3.at_eq (by rw [p2, p1]; addr_eq)
      obtain ⟨r3, p3, k3⟩ := steps_slots (σ := σ) hok hc3
      have m3 := slotRun_st2 (P := P) (σ := σ) u2 3 4 h2 h3
      rw [hb2, m2, m1, x32, x42] at m3
      generalize hz : slotRun P σ (st2 E.bias 3 4 (E.frame.opAt σs.length)) u2 = z at r3 p3 k3 m3
      refine Outcome.mono (outcome_store (z := z) hinv hsr (r1.trans (r2.trans r3)) ?_
        (by rw [k3.sp, k2.sp, s1])
        (by rw [k3.trace, k2.trace, k1.trace]) (by rw [k3.reads, k2.reads, k1.reads]) m3 hlt
        hb (by rw [hh]) hinv.stack (hsrA.globals i hi') (Typed.cons ?_ hinv.types))
        (le_costOne_plain rfl rfl)
      · rw [p3, p2, p1, hpc]; addr_eq
      · have := hsrA.types.getElem hi
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ht
        rw [← ht]
        exact this

theorem sim_globalSet (F i : Nat) : InstrSim P σ code F (.globalSet i) := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨A, hA, hb1, hhead, hlt, c0, c1, h0, rfl, rfl⟩ := gen_globalSet hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hsrA := hsr A hA
      have hgl := hsrA.types.length
      have hglen := hsrA.glen
      have hh := hinv.len
      obtain ⟨v, vs, hv⟩ : ∃ v vs, sl.values = v :: vs := by
        cases hvs : sl.values with
        | nil => rw [hvs] at hh; simp at hh; omega
        | cons v vs => exact ⟨v, vs, rfl⟩
      have hvl : vs.length = σs.length - 1 := by
        rw [hv, List.length_cons] at hh; exact Nat.eq_sub_of_add_eq hh
      obtain ⟨t, ht⟩ : ∃ t, A.globals[i]? = some t := by
        rw [← hhead]
        cases σs with
        | nil => simp at hb1
        | cons t _ => exact ⟨t, rfl⟩
      have hi : i < A.globals.length := (List.getElem?_eq_some_iff.mp ht).1
      have hi' : i < st.globals.globals.length := by omega
      simp only [execOne.eq_def, hv, List.getElem?_eq_getElem hi']
      have htop := hinv.stack vs.length v (by
        rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
          Nat.sub_self, List.getElem?_cons_zero])
      rw [hvl] at htop
      have hty := hinv.types
      rw [hv] at hty
      have hvt : HasType A.globals[i] v := by
        have := hty.head_cons (hhead.trans ht)
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ht
        rw [ht]
        exact this
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hfit := hinv.frame.fits
      have hlim := hinv.frame.limit
      have hbelow := hsrA.below
      unfold areaSize areaPages at hbelow
      rw [← hpc] at hcode
      obtain ⟨c12, c3⟩ := CodeAt.append.mp hcode
      have hok : SlotsOk P ms.sp (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
          liWord 5 A.header.toNat) :=
        slotsOk_append
          (slotsOk_lw (t := 3) (by decide) c0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 4) (by decide) (by omega) c1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _))) (slotsOk_ops (liWord_ops 5 (by decide) _))
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok c12
      obtain ⟨m0, s0, x30, x40, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms c0 c1
      obtain ⟨m1, s1⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 5 (by decide) A.header.toNat)
        (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1))) ms)
      obtain ⟨x51, xo⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 A.header)
        (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1))) ms)
      rw [UInt32.ofNat_toNat] at x51
      have x31 := xo 3 (by decide)
      have x41 := xo 4 (by decide)
      rw [x30] at x31
      rw [x40] at x41
      rw [← slotRun_append] at m1 s1 x51 x31 x41
      generalize hu1 : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        liWord 5 A.header.toNat) ms = u1 at r1 p1 k1 m1 s1 x51 x31 x41
      rw [m0] at m1
      rw [s0] at s1
      rw [show ms.pc + UInt32.ofNat (4 * (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        liWord 5 A.header.toNat).length) = u1.pc from p1.symm] at c3
      obtain ⟨w, rw', pw, kw, memw⟩ := steps_sw34 (P := P) (σ := σ) h0 (by omega) c3
        (by rw [x51]; exact hsrA.word (by omega) (by unfold areaSize; omega))
        (by rw [x51]; exact hsrA.word (by omega) (by unfold areaSize; omega))
      rw [x51, x31, x41, m1] at memw
      have hab : AboveSame (ms.base E.bias) ms w :=
        aboveSame_store2 (lim := E.limit) (by have := hlim.2; omega) (by omega) memw
      have hwsp : w.sp = ms.sp := by rw [kw.sp, s1]
      refine ⟨σs.tail, rfl, w, (r1.trans rw').mono (le_costOne_plain rfl rfl), ?_, hwsp,
        by rw [kw.trace, k1.trace], by rw [kw.reads, k1.reads],
        BodyKeeps.of_above hinv.frame hab,
        Below.of_above hinv.frame (by have := hinv.height; omega) hab,
        Inv.pop_above hinv (fun h u hu => by
          rw [hv, getElem?_reverse_cons (getElem?_reverse_lt hu)]; exact hu)
          (by rw [hv]; simp only [List.length_cons]; omega) hty.tail hwsp hab,
          fun A' hA' => ?_⟩
      · rw [pw, p1, hpc]; addr_eq
      · rw [hA] at hA'
        cases hA'
        exact hsrA.setGlobal hi htop hvt memw

end LeanExe.RV32
