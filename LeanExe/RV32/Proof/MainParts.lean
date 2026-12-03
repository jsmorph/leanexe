module

public import LeanExe.RV32.Proof.StepCall
public import LeanExe.RV32.Proof.Call
public import LeanExe.Requests.Windows

@[expose] public section

/-!
The pieces of `main`'s code, after `LeanExe/M7/Proof/Main.lean`.  `gen_main` inverts `genMain`:
the start, which lowers x2 by the outgoing area of the step's `n + 1` slots less the bias and
stores the initial state's words and 0 into the slots, and the window: `JAL x1` to the reset
routine, `JAL x1` to the step, the decoding of the request in slot `n` (`mainDecode`), `BLT x4, x0` to the write, the read with the
`JAL x0` back to the loop's head, and the write with its `JAL x0` back.  `run_decode` leaves the
request's high word in x4 and the address `dev + 4 r` of its register `r` in x6, and the branch's
condition, x4 below 0 as a signed number, is the request's bit 63 (`decode_write`).  `run_read` and
`run_write` perform the window's one device access and leave slot `n` as the next window reads it.
`run_stores` runs the start's stores of the initial state's words.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Requests

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The start of `main` for the bias `b`, with the stores `wds` of the initial state's words. -/
def mainStartCode (b : Nat) (s0 : List UInt64) (wds : List (List Instr)) : List Instr :=
  addConst sp sp ((b : Int) - (8 * (s0.length + 1) : Nat)) ++ wds.flatten ++
    [swImm 0 sp (imm12 (((8 * s0.length : Nat) : Int) - b)),
      swImm 0 sp (imm12 (((8 * s0.length + 4 : Nat) : Int) - b))]

/-- The decoding of the request in slot `n`: its high word into x4, the index of its register
times 4 into x5, and the address of the register in the device window from `dev` into x6. -/
def mainDecode (b n : Nat) (dev : UInt32) : List Instr :=
  [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b)), .slli 5 4 16, .srli 5 5 14] ++
    liWord 6 dev.toNat ++ [.add 6 6 5]

/-- The read of the device register at x6 into slot `n`, with a high word of 0. -/
def mainRead (b n : Nat) : List Instr :=
  [.lw 3 6 0, swImm 3 sp (imm12 (((8 * n : Nat) : Int) - b)),
    swImm 0 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))]

/-- The write of the low word of slot `n` to the device register at x6, and the clearing of the
slot. -/
def mainWrite (b n : Nat) : List Instr :=
  [.lw 3 sp (imm12 (((8 * n : Nat) : Int) - b)), swImm 3 6 0,
    swImm 0 sp (imm12 (((8 * n : Nat) : Int) - b)),
    swImm 0 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))]

/-- The code of `main` for the step at `step` and the reset routine at `rst` from the state `s0`,
placed at `a`, with the bias `b`. -/
theorem gen_main {a step rst dev : UInt32} {b : Nat} {s0 : List UInt64} {main : List Instr}
    (hg : genMain a step rst dev b s0 = .ok main) :
    ∃ (wds : List (List Instr)) (o0 o1 o2 o3 : Int),
      8 * (s0.length + 1) ≤ 2048 ∧ b ≤ 8 * s0.length + 2048 ∧ 8 * s0.length + 4 < b + 2048 ∧
      (s0.zipIdx.mapM fun x => constCode b x.1 (8 * x.2)) = .ok wds ∧
      main = mainStartCode b s0 wds ++
        ([Instr.jalTo ra o0, Instr.jalTo ra o1] ++ mainDecode b s0.length dev ++
          [Instr.bTo (.blt 4 0) 20]) ++
        (mainRead b s0.length ++ [Instr.jalTo 0 o2]) ++
        (mainWrite b s0.length ++ [Instr.jalTo 0 o3]) ∧
      (o0 % 2 = 0 ∧ -1048576 ≤ o0 ∧ o0 < 1048576 ∧
        after a (mainStartCode b s0 wds).length + UInt32.ofInt o0 = rst) ∧
      (o1 % 2 = 0 ∧ -1048576 ≤ o1 ∧ o1 < 1048576 ∧
        after (after a (mainStartCode b s0 wds).length) 1 + UInt32.ofInt o1 = step) ∧
      (o2 % 2 = 0 ∧ -1048576 ≤ o2 ∧ o2 < 1048576 ∧
        after (after (after a (mainStartCode b s0 wds).length) 9) 3 + UInt32.ofInt o2 =
          after a (mainStartCode b s0 wds).length) ∧
      (o3 % 2 = 0 ∧ -1048576 ≤ o3 ∧ o3 < 1048576 ∧
        after (after (after (after a (mainStartCode b s0 wds).length) 9) 4) 4 +
          UInt32.ofInt o3 = after a (mainStartCode b s0 wds).length) := by
  unfold genMain at hg
  by_cases hc : 2048 < 8 * (s0.length + 1)
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok] at hg
    obtain ⟨q, hq, qh, hqh, wds, hw, j0, hj0, j1, hj1, j2, hj2, j3, hj3, rfl⟩ := hg
    obtain ⟨q1, q2, rfl⟩ := spOff_ok hq
    obtain ⟨p1, p2, rfl⟩ := spOff_ok hqh
    obtain ⟨o0, rfl, e0⟩ := jalAt_ok hj0
    obtain ⟨o1, rfl, e1⟩ := jalAt_ok hj1
    obtain ⟨o2, rfl, e2⟩ := jalAt_ok hj2
    obtain ⟨o3, rfl, e3⟩ := jalAt_ok hj3
    exact ⟨wds, o0, o1, o2, o3, by omega, q1, p2, hw,
      by simp [mainStartCode, mainDecode, mainRead, mainWrite], e0, e1, e2, e3⟩

/-! ## The decoding of a request -/

theorem decode_index (q : UInt64) :
    ((q >>> 32).toUInt32 <<< UInt32.ofNat (16 : Fin 32).val) >>> UInt32.ofNat (14 : Fin 32).val =
      UInt32.ofNat (4 * (reqReg q).toNat) := by
  apply UInt32.toNat_inj.mp
  have h16 : (UInt32.ofNat (16 : Fin 32).val).toNat % 32 = 16 := rfl
  have h14 : (UInt32.ofNat (14 : Fin 32).val).toNat % 32 = 14 := rfl
  rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, h16, h14, Udiv.toNat_hi64,
    UInt32.toNat_ofNat', reqReg_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]
  omega

/-- `BLT x4, x0` of the request's high word branches exactly for a write. -/
theorem decode_write (q : UInt64) : (sint (q >>> 32).toUInt32 < sint 0) ↔ reqWrite q = true := by
  rw [reqWrite_iff]
  have e := Udiv.toNat_hi64 q
  have hq := q.toNat_lt
  unfold sint
  simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.reducePow] at *
  split <;> split <;> omega

/-- The decoding of the request `q`, whose high word lies in slot `n`, leaves the high word in x4
and the address of its register in x6. -/
theorem run_decode {b n : Nat} {dev : UInt32} {s : State} {q : UInt64}
    (hc : CodeAt code s.pc (mainDecode b n dev)) (h1 : b ≤ 8 * n + 4 + 2048)
    (h2 : 8 * n + 4 < b + 2048) (hw : WordOk P (s.base b + UInt32.ofNat (8 * n + 4)))
    (hq : load32 s.mem (s.base b + UInt32.ofNat (8 * n + 4)) = (q >>> 32).toUInt32) :
    ∃ t, Steps P σ code 6 s t ∧ t.pc = s.pc + UInt32.ofNat 24 ∧ Keeps s t ∧ t.mem = s.mem ∧
      t.x 4 = (q >>> 32).toUInt32 ∧ t.x 6 = dev + UInt32.ofNat (4 * (reqReg q).toNat) := by
  have hops : ([.slli 5 4 16, .srli 5 5 14] ++ liWord 6 dev.toNat ++ [.add 6 6 5] :
      List Instr).all Instr.opForm = true := by
    simp only [List.all_append, liWord_ops 6 (by decide) dev.toNat]
    rfl
  have hok : SlotsOk P s.sp (mainDecode b n dev) :=
    slotsOk_lw (t := 4) (by decide) h1 h2 hw (slotsOk_ops hops)
  obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hc
  have hu : slotRun P σ (mainDecode b n dev) s = slotRun P σ [.add 6 6 5]
      (slotRun P σ (liWord 6 dev.toNat) (slotRun P σ [.slli 5 4 16, .srli 5 5 14]
        (slotRun P σ [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] s))) := by
    simp only [mainDecode, List.cons_append, List.nil_append]
    rfl
  obtain ⟨m0, s0', x40⟩ : (slotRun P σ [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] s).mem =
      s.mem ∧ (slotRun P σ [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] s).sp = s.sp ∧
      (slotRun P σ [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] s).x 4 =
        (q >>> 32).toUInt32 := by
    have e1 := sp_add_spOff h1 h2 s
    rw [← hq, ← e1]
    exact ⟨rfl, rfl, rfl⟩
  generalize slotRun P σ [.lw 4 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] s = u0 at hu m0 s0' x40
  have u1x4 : (slotRun P σ [.slli 5 4 16, .srli 5 5 14] u0).x 4 = (q >>> 32).toUInt32 := by
    regs_simp; exact x40
  have u1x5 : (slotRun P σ [.slli 5 4 16, .srli 5 5 14] u0).x 5 =
      UInt32.ofNat (4 * (reqReg q).toNat) := by
    regs_simp; rw [x40]; exact decode_index q
  have u1m : (slotRun P σ [.slli 5 4 16, .srli 5 5 14] u0).mem = u0.mem :=
    (slotRun_ops (P := P) (σ := σ) (ops := [.slli 5 4 16, .srli 5 5 14]) rfl u0).1
  generalize slotRun P σ [.slli 5 4 16, .srli 5 5 14] u0 = u1 at hu u1x4 u1x5 u1m
  obtain ⟨l6, lo⟩ := slotRun_liWord (P := P) (σ := σ) 6 (by decide) (toNat_lt32 dev) u1
  have u2m : (slotRun P σ (liWord 6 dev.toNat) u1).mem = u1.mem :=
    (slotRun_ops (P := P) (σ := σ) (liWord_ops 6 (by decide) dev.toNat) u1).1
  generalize slotRun P σ (liWord 6 dev.toNat) u1 = u2 at hu l6 lo u2m
  refine ⟨_, r1, by rw [p1]; simp only [mainDecode, liWord, List.length_append,
      List.length_cons, List.length_nil], k1, ?_, ?_, ?_⟩
  · rw [hu, (slotRun_ops (P := P) (σ := σ) (ops := [.add 6 6 5]) rfl u2).1, u2m, u1m, m0]
  · rw [hu]
    regs_simp
    rw [lo 4 (by decide), u1x4]
  · rw [hu]
    regs_simp
    rw [l6, lo 5 (by decide), u1x5, UInt32.ofNat_toNat]

/-! ## The device access -/

theorem sext_zero12 : sext 12 (0 : Fin 4096).val = 0 := by decide

theorem swImm_zero_imm : sext 12 ((field 128 ((0 : Fin 4096).val / 32)).val * 32 +
    (field 32 (0 : Fin 4096).val).val) = 0 := by decide

/-- The read of the device register at `a` in x6, whose value slot `n` then holds with a high
word of 0. -/
theorem run_read {b n : Nat} {s : State} {a : UInt32} (hc : CodeAt code s.pc (mainRead b n))
    (h1 : b ≤ 8 * n + 2048) (h2 : 8 * n + 4 < b + 2048) (ha : s.x 6 = a) (hal : a % 4 = 0)
    (hdev : P.device a = true) (hw0 : WordOk P (s.base b + UInt32.ofNat (8 * n)))
    (hw1 : WordOk P (s.base b + UInt32.ofNat (8 * n + 4))) :
    ∃ t, Steps P σ code 3 s t ∧ t.pc = s.pc + UInt32.ofNat 12 ∧ t.sp = s.sp ∧ t.ra = s.ra ∧
      t.trace = s.trace ++ [.read a (σ s.reads)] ∧ t.reads = s.reads + 1 ∧
      t.mem = store32 (store32 s.mem (s.base b + UInt32.ofNat (8 * n)) (σ s.reads))
        (s.base b + UInt32.ofNat (8 * n + 4)) 0 := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  generalize hr : ({ s with
      trace := s.trace ++ [Access.read a (σ s.reads)]
      reads := s.reads + 1 } : State) = s1
  generalize hu : ({ s1.setX 3 (σ s.reads) with pc := s.pc + 4 } : State) = u
  have e0 : exec P σ (.lw 3 6 0) s = some u := by
    rw [← hu, ← hr]
    simp only [exec, loadWord, ha, sext_zero12, UInt32.add_zero, hal, hdev, ne_eq,
      not_true_eq_false, ↓reduceIte, Option.map_some]
  have hux3 : u.x 3 = σ s.reads := by
    rw [← hu, State.x_withPc, State.x_setX_same _ _ _ (by decide)]
  have husp : u.sp = s.sp := by
    rw [← hu]
    show (s1.setX 3 (σ s.reads)).sp = _
    rw [State.sp_setX, ite_eq_right (show ¬ (3 : Fin 8).val = 2 by decide), ← hr]
    rfl
  have hura : u.ra = s.ra := by
    rw [← hu]
    show (s1.setX 3 (σ s.reads)).ra = _
    rw [State.ra_setX, ite_eq_right (show ¬ (3 : Fin 8).val = 1 by decide), ← hr]
    rfl
  have hupc : u.pc = s.pc + 4 := by rw [← hu]
  have hum : u.mem = s.mem := by rw [← hu]; rw [State.setX_mem, ← hr]
  have hutr : u.trace = s.trace ++ [.read a (σ s.reads)] := by
    rw [← hu]; rw [State.setX_trace, ← hr]
  have hurd : u.reads = s.reads + 1 := by rw [← hu]; rw [State.setX_reads, ← hr]
  have hub : u.base b = s.base b := base_eq husp
  rw [← hupc] at c1
  have hok : SlotsOk P u.sp [swImm 3 sp (imm12 (((8 * n : Nat) : Int) - b)),
      swImm 0 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] :=
    slotsOk_sw h1 (by omega) (by rw [hub]; exact hw0)
      (slotsOk_sw (by omega) h2 (by rw [hub]; exact hw1) (slotsOk_nil _))
  obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok c1
  have hm := slotRun_st2 (P := P) (σ := σ) u 3 0 (b := b) (x := 8 * n) h1 h2
  refine ⟨_, steps_exec c0 e0 r1, ?_, k1.sp.trans husp, k1.ra.trans hura, k1.trace.trans hutr,
    k1.reads.trans hurd, ?_⟩
  · rw [p1, hupc]
    simp only [List.length_cons, List.length_nil]
    addr_eq
  · show (slotRun P σ (st2 b 3 0 (8 * n)) u).mem = _
    rw [hm, hux3, hum, hub, State.x_zero]

/-- The write of the low word of slot `n` to the device register at `a` in x6, after which the
slot holds 0. -/
theorem run_write {b n : Nat} {s : State} {a : UInt32} (hc : CodeAt code s.pc (mainWrite b n))
    (h1 : b ≤ 8 * n + 2048) (h2 : 8 * n + 4 < b + 2048) (ha : s.x 6 = a) (hal : a % 4 = 0)
    (hdev : P.device a = true) (hw0 : WordOk P (s.base b + UInt32.ofNat (8 * n)))
    (hw1 : WordOk P (s.base b + UInt32.ofNat (8 * n + 4))) :
    ∃ t, Steps P σ code 4 s t ∧ t.pc = s.pc + UInt32.ofNat 16 ∧ t.sp = s.sp ∧ t.ra = s.ra ∧
      t.trace = s.trace ++ [.write a (load32 s.mem (s.base b + UInt32.ofNat (8 * n)))] ∧
      t.reads = s.reads ∧
      t.mem = store32 (store32 s.mem (s.base b + UInt32.ofNat (8 * n)) 0)
        (s.base b + UInt32.ofNat (8 * n + 4)) 0 := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  obtain ⟨c1, c2⟩ := CodeAt.cons.mp c1
  -- `LW x3` of the slot
  have hok0 : SlotsOk P s.sp [.lw 3 sp (imm12 (((8 * n : Nat) : Int) - b))] :=
    slotsOk_lw (t := 3) (by decide) h1 (by omega) hw0 (slotsOk_nil _)
  obtain ⟨r0, p0, k0⟩ := steps_slots (σ := σ) hok0 c0
  obtain ⟨m0, s0', x30⟩ := slotRun_lw3 (P := P) (σ := σ) s h1 (by omega)
  have x60 : (slotRun P σ [.lw 3 sp (imm12 (((8 * n : Nat) : Int) - b))] s).x 6 = s.x 6 := rfl
  generalize slotRun P σ [.lw 3 sp (imm12 (((8 * n : Nat) : Int) - b))] s = u1
    at r0 p0 k0 m0 s0' x30 x60
  have hu1pc : u1.pc = s.pc + 4 := by rw [p0]; rfl
  rw [← hu1pc] at c1 c2
  -- `SW x3, 0(x6)`
  generalize hu2 : ({ ({ u1 with trace := u1.trace ++ [Access.write a (u1.x 3)] } : State) with
    pc := u1.pc + 4 } : State) = u2
  have e1 : exec P σ (swImm 3 6 0) u1 = some u2 := by
    rw [← hu2]
    simp only [swImm, exec, swImm_zero_imm, x60, ha, UInt32.add_zero, storeWord, hal, hdev,
      ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some]
  have hu2pc : u2.pc = u1.pc + 4 := by rw [← hu2]
  have hu2sp : u2.sp = s.sp := by rw [← hu2]; exact k0.sp
  have hu2ra : u2.ra = s.ra := by rw [← hu2]; exact k0.ra
  have hu2m : u2.mem = s.mem := by rw [← hu2]; exact m0
  have hu2x0 : u2.x 0 = 0 := rfl
  have hu2tr :
      u2.trace = s.trace ++ [.write a (load32 s.mem (s.base b + UInt32.ofNat (8 * n)))] := by
    rw [← hu2]
    show u1.trace ++ [Access.write a (u1.x 3)] = _
    rw [k0.trace, x30]
  have hu2rd : u2.reads = s.reads := by rw [← hu2]; exact k0.reads
  have hub : u2.base b = s.base b := base_eq hu2sp
  rw [← hu2pc] at c2
  have hok : SlotsOk P u2.sp [swImm 0 sp (imm12 (((8 * n : Nat) : Int) - b)),
      swImm 0 sp (imm12 (((8 * n + 4 : Nat) : Int) - b))] :=
    slotsOk_sw h1 (by omega) (by rw [hub]; exact hw0)
      (slotsOk_sw (by omega) h2 (by rw [hub]; exact hw1) (slotsOk_nil _))
  obtain ⟨r2, p2, k2⟩ := steps_slots (σ := σ) hok c2
  have hm := slotRun_st2 (P := P) (σ := σ) u2 0 0 (b := b) (x := 8 * n) h1 h2
  refine ⟨_, r0.trans (steps_exec c1 e1 r2), ?_, k2.sp.trans hu2sp, k2.ra.trans hu2ra,
    k2.trace.trans hu2tr, k2.reads.trans hu2rd, ?_⟩
  · rw [p2, hu2pc, hu1pc]
    simp only [List.length_cons, List.length_nil]
    addr_eq
  · show (slotRun P σ (st2 b 0 0 (8 * n)) u2).mem = _
    rw [hm, hu2x0, hu2m, hub]

/-! ## The stores of the initial state -/

/-- The stores of the words `ws` into the slots from `k`, as `genMain` emits them for the step's
initial state, leave each word in its slot and every byte outside those slots unchanged. -/
theorem run_stores {b : Nat} : ∀ (ws : List UInt64) (k : Nat) {L : List (List Instr)},
    ((ws.zipIdx k).mapM fun x => constCode b x.1 (8 * x.2)) = .ok L → ∀ (u : State),
    (∀ i < ws.length, WordOk P (u.base b + UInt32.ofNat (8 * (k + i))) ∧
      WordOk P (u.base b + UInt32.ofNat (8 * (k + i) + 4))) →
    8 * (k + ws.length) ≤ 4294967296 →
    SlotsOk P u.sp L.flatten ∧ (slotRun P σ L.flatten u).sp = u.sp ∧
      (∀ i (hi : i < ws.length), ValAt b (slotRun P σ L.flatten u) (8 * (k + i)) (.i64 ws[i])) ∧
      (∀ c, (∀ i < ws.length, Outside (u.base b) (8 * (k + i)) c) →
        (slotRun P σ L.flatten u).mem c = u.mem c)
  | [], k, L, h, u, _, _ => by
      simp only [List.zipIdx_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨slotsOk_nil _, rfl, fun i hi => absurd hi (by simp), fun _ _ => rfl⟩
  | w :: ws, k, L, h, u, hw, hfit => by
      simp only [List.zipIdx_cons, List.mapM_cons, except_bind_ok, except_pure_ok] at h
      obtain ⟨c, hc, L', hL', rfl⟩ := h
      unfold constCode at hc
      simp only [except_bind_ok, except_pure_ok] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      obtain ⟨h0, h1, rfl⟩ := stPair_st2 hl
      have hv := w.toNat_lt_size
      simp only [UInt64.size] at hv
      have hops : (movConst 3 (w.toNat % 4294967296) ++ movConst 4 (w.toNat / 4294967296)).all
          Instr.opForm = true := by
        rw [List.all_append, movConst_ops 3 (by decide), movConst_ops 4 (by decide)]; rfl
      obtain ⟨hm0, hs0⟩ := slotRun_ops (P := P) (σ := σ) hops u
      have e0 := slotRun_movConst (P := P) (σ := σ) 3 (by decide)
        (w := w.toNat % 4294967296) (by omega) u
      have e1 := slotRun_movConst (P := P) (σ := σ) 4 (by decide) (w := w.toNat / 4294967296)
        (by omega) (slotRun P σ (movConst 3 (w.toNat % 4294967296)) u)
      have hbase : (slotRun P σ (movConst 3 (w.toNat % 4294967296) ++
          movConst 4 (w.toNat / 4294967296)) u).base b = u.base b := base_eq hs0
      have hw0 := hw 0 (by simp)
      rw [Nat.add_zero] at hw0
      generalize hvd : slotRun P σ (movConst 3 (w.toNat % 4294967296) ++
        movConst 4 (w.toNat / 4294967296) ++ st2 b (constReg 3 (w.toNat % 4294967296))
          (constReg 4 (w.toNat / 4294967296)) (8 * k)) u = v
      have hvsp : v.sp = u.sp := by
        rw [← hvd, slotRun_append]
        exact hs0
      have hvmem : v.mem = store32 (store32 u.mem (u.base b + UInt32.ofNat (8 * k)) w.toUInt32)
          (u.base b + UInt32.ofNat (8 * k + 4)) (w >>> 32).toUInt32 := by
        rw [← hvd, slotRun_append, slotRun_st2 _ _ _ h0 h1, hm0, hbase, slotRun_append,
          e1.2 _ (constReg_ne4 _), e0.1, e1.1, toUInt32_ofNat_lo, toUInt32_ofNat_hi]
      have hvB : v.base b = u.base b := base_eq hvsp
      have hw' : ∀ i < ws.length, WordOk P (v.base b + UInt32.ofNat (8 * (k + 1 + i))) ∧
          WordOk P (v.base b + UInt32.ofNat (8 * (k + 1 + i) + 4)) := fun i hi => by
        rw [hvB, show k + 1 + i = k + (i + 1) by omega]
        exact hw (i + 1) (by simp; omega)
      have hfit' : 8 * (k + 1 + ws.length) ≤ 4294967296 := by simp at hfit; omega
      obtain ⟨ok', sp', val', out'⟩ := run_stores ws (k + 1) hL' v hw' hfit'
      rw [List.flatten_cons, slotRun_append, hvd]
      refine ⟨slotsOk_append (slotsOk_append (slotsOk_ops hops)
          (slotsOk_sw h0 (by omega) hw0.1 (slotsOk_sw (by omega) h1 hw0.2 (slotsOk_nil _))))
          (by rw [← hvsp]; exact ok'), sp'.trans hvsp, fun i hi => ?_, fun c hc => ?_⟩
      · cases i with
        | zero =>
            rw [Nat.add_zero, List.getElem_cons_zero]
            have hslot : ValAt b v (8 * k) (.i64 w) :=
              valAt_store2 hvsp hvmem (by simp at hfit; omega) ⟨rfl, rfl⟩
            refine hslot.congr sp' (slotSame_of_words (slotWords_congr sp' fun j hj => ?_) sp')
            refine out' _ fun i hi => ?_
            exact outside_of_disjoint (by omega) (by omega) (by simp at hfit; omega) hj
        | succ i =>
            rw [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega]
            exact val' i (by simp at hi; omega)
      · rw [out' c fun i hi => by
          rw [hvB, show k + 1 + i = k + (i + 1) by omega]
          exact hc (i + 1) (by simp; omega), hvmem]
        have := hc 0 (by simp)
        rw [Nat.add_zero] at this
        exact store2_outside this

end LeanExe.RV32
