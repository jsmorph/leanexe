module

public import LeanExe.RV32.Init
public import LeanExe.RV32.Proof.Area

@[expose] public section

/-!
The run of a board's initialization of `LeanExe/RV32/Init.lean`, after
`LeanExe/M7/Proof/Init.lean`.  `run_op` runs the code of one access whose address is a device
register: a read appends the read of the register with the next value of `σ`, and a write appends
the write of the value that `opTrace` names, for a read-modify-write the value read with the masks
applied.  `init_runs` composes the accesses by induction on the list, which gives `InitRuns` with
the trace `initTrace ops` and `initReads ops` reads.  The code writes only x5, x6, and x7, so it
keeps SP and memory.  `OpOk` is decidable, so `decide` proves its premise for a list of constant
accesses.
-/

namespace LeanExe.RV32

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- A word access at `a` is an access to a device register. -/
def DevReg (P : Platform) (a : UInt32) : Prop := a % 4 = 0 ∧ P.device a = true

/-- The address of the access `op` is a device register. -/
def OpOk (P : Platform) : InitOp → Prop
  | .rmw a _ _ => DevReg P a
  | .read a => DevReg P a
  | .write a _ => DevReg P a

instance (P : Platform) : DecidablePred (OpOk P)
  | .rmw a _ _ | .read a | .write a _ =>
      inferInstanceAs (Decidable (a % 4 = 0 ∧ P.device a = true))

/-- The initialization `init`, placed at the program counter, runs to its end with SP and memory
unchanged, `r` device reads, and the accesses `t0 τ` appended to the trace, where `τ` gives the
values of its reads in order: `τ j` is the value of the read numbered `j` from the reads before
it. -/
def InitRuns (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32)
    (init : List Instr) (t0 : (Nat → UInt32) → List Access) (r : Nat) : Prop :=
  ∀ s : State, CodeAt code s.pc init → ∃ t, Reach P σ code s t ∧
    t.pc = s.pc + UInt32.ofNat (4 * init.length) ∧ t.sp = s.sp ∧
    t.trace = s.trace ++ t0 (fun j => σ (j + s.reads)) ∧ t.reads = s.reads + r ∧ t.mem = s.mem

theorem initCode_cons (op : InitOp) (ops : List InitOp) :
    initCode (op :: ops) = opCode op ++ initCode ops := by
  simp only [initCode, List.flatMap_cons]

theorem initCode_append (o1 o2 : List InitOp) :
    initCode (o1 ++ o2) = initCode o1 ++ initCode o2 := by
  simp only [initCode, List.flatMap_append]

/-- A placed instruction that executes to a state at the next address. -/
theorem reach_one {s u : State} {i : Instr} {rest : List Instr}
    (hc : CodeAt code s.pc (i :: rest)) (he : exec P σ i s = some u) (hp : u.pc = s.pc + 4) :
    Reach P σ code s u ∧ CodeAt code u.pc rest := by
  obtain ⟨c0, c1⟩ := CodeAt.cons.mp hc
  exact ⟨reach_exec c0 he (.refl u), by rw [hp]; exact c1⟩

/-- `LUI` and `ADDI` set register `d`, which is neither x0, x1, nor x2, to `w` and keep the other
registers, SP, the memory, the trace, and the read count. -/
theorem run_liWord {s : State} {d : Fin 8} (hd : d.val ≠ 0 ∧ d.val ≠ 1 ∧ d.val ≠ 2) {w : Nat}
    (hw : w < 4294967296) {rest : List Instr} (hc : CodeAt code s.pc (liWord d w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + 8 ∧ Keeps s t ∧
      t.mem = s.mem ∧ t.x d = UInt32.ofNat w ∧ ∀ e, e ≠ d → t.x e = s.x e := by
  obtain ⟨c1, c2⟩ := CodeAt.append.mp hc
  have hops := liWord_ops d ⟨hd.2.1, hd.2.2⟩ w
  obtain ⟨r, p, k⟩ := steps_slots (P := P) (σ := σ) (slotsOk_ops (x2 := s.sp) hops) c1
  obtain ⟨hx, hne⟩ := slotRun_liWord (P := P) (σ := σ) d hd.1 hw s
  have hp : (slotRun P σ (liWord d w) s).pc = s.pc + 8 := p
  refine ⟨_, r.reach, ?_, hp, k, (slotRun_ops hops s).1, hx, hne⟩
  rw [hp]
  exact c2

/-- `movConst d w` sets register `constReg d w`, x0 for 0 and `d` otherwise, to `w`, where `d` is
neither x0, x1, nor x2, and keeps the other registers, SP, the memory, the trace, and the read
count. -/
theorem run_movConst {s : State} {d : Fin 8} (hd : d.val ≠ 0 ∧ d.val ≠ 1 ∧ d.val ≠ 2) {w : Nat}
    (hw : w < 4294967296) {rest : List Instr} (hc : CodeAt code s.pc (movConst d w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (movConst d w).length) ∧ Keeps s t ∧ t.mem = s.mem ∧
      t.x (constReg d w) = UInt32.ofNat w ∧ ∀ e, e ≠ d → t.x e = s.x e := by
  obtain ⟨c1, c2⟩ := CodeAt.append.mp hc
  have hops := movConst_ops d ⟨hd.2.1, hd.2.2⟩ w
  obtain ⟨r, p, k⟩ := steps_slots (P := P) (σ := σ) (slotsOk_ops (x2 := s.sp) hops) c1
  obtain ⟨hx, hne⟩ := slotRun_movConst (P := P) (σ := σ) d hd.1 hw s
  exact ⟨_, r.reach, by rw [p]; exact c2, p, k, (slotRun_ops hops s).1, hx, hne⟩

/-- `LUI` and `ADDI` set register `d`, which is not x0, to `w` and keep the other registers, the
memory, the trace, and the read count. -/
theorem run_li {s : State} {d : Fin 8} (hd : d.val ≠ 0) {w : Nat} (hw : w < 4294967296)
    {rest : List Instr} (hc : CodeAt code s.pc (liWord d w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + 8 ∧ t.mem = s.mem ∧
      t.trace = s.trace ∧ t.reads = s.reads ∧ t.x d = UInt32.ofNat w ∧
      ∀ e, e ≠ d → t.x e = s.x e := by
  obtain ⟨hx, hne⟩ := slotRun_liWord (P := P) (σ := σ) d hd hw s
  simp only [liWord, List.cons_append, List.nil_append] at hc
  obtain ⟨r1, c1⟩ :=
    reach_one (u := slotStep P σ (.lui d (field 1048576 (splitWord w).1)) s) hc rfl rfl
  obtain ⟨r2, c2⟩ := reach_one (u := slotRun P σ (liWord d w) s) c1 rfl rfl
  refine ⟨_, r1.trans r2, c2, ?_, ?_, ?_, ?_, hx, hne⟩
  · show s.pc + 4 + 4 = s.pc + 8
    rw [UInt32.add_assoc]
    rfl
  · simp only [liWord, slotRun_cons, slotRun_nil, slotStep, exec, Option.getD_some,
      State.setX_mem]
  · simp only [liWord, slotRun_cons, slotRun_nil, slotStep, exec, Option.getD_some,
      State.setX_trace]
  · simp only [liWord, slotRun_cons, slotRun_nil, slotStep, exec, Option.getD_some,
      State.setX_reads]

/-- A register form that writes x6 with `v`, followed by more code. -/
theorem run_x6 {s : State} {i : Instr} {v : UInt32} {rest : List Instr}
    (hc : CodeAt code s.pc (i :: rest))
    (he : exec P σ i s = some { s.setX 6 v with pc := s.pc + 4 }) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + 4 ∧ Keeps s t ∧
      t.mem = s.mem ∧ t.x 6 = v ∧ ∀ e, e ≠ 6 → t.x e = s.x e := by
  obtain ⟨r, c⟩ := reach_one hc he rfl
  exact ⟨_, r, c, rfl, ((Keeps.refl s).setX v (by decide) (by decide)).withPc _,
    State.setX_mem _ _ _, by rw [State.x_withPc, State.x_setX_same _ _ _ (by decide)],
    fun e he => by rw [State.x_withPc, State.x_setX_ne _ _ he]⟩

/-- A word load of the device register at `a`, the address in register `n`. -/
theorem exec_lwDev {s : State} {t n : Fin 8} {a : UInt32} (ha : s.x n = a) (hd : DevReg P a) :
    exec P σ (.lw t n 0) s =
      some { ({ s with trace := s.trace ++ [Access.read a (σ s.reads)], reads := s.reads + 1 } :
        State).setX t (σ s.reads) with pc := s.pc + 4 } := by
  simp only [exec, loadWord, ha, show sext 12 (0 : Fin 4096).val = 0 from rfl, UInt32.add_zero,
    hd.1, hd.2, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some]

/-- A word store of register `t` to the device register at `a`, the address in register `n`. -/
theorem exec_swDev {s : State} {t n : Fin 8} {a : UInt32} (ha : s.x n = a) (hd : DevReg P a) :
    exec P σ (swImm t n 0) s =
      some { ({ s with trace := s.trace ++ [Access.write a (s.x t)] } : State) with
        pc := s.pc + 4 } := by
  simp only [swImm, exec, swImm_imm, storeWord, ha, show sext 12 (0 : Fin 4096).val = 0 from rfl,
    UInt32.add_zero, hd.1, hd.2, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some]

/-- The read of the device register at `a`, whose address x5 holds, into x6. -/
theorem run_lwDev {s : State} {a : UInt32} {rest : List Instr} (hd : DevReg P a)
    (ha : s.x 5 = a) (hc : CodeAt code s.pc (.lw 6 5 0 :: rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + 4 ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ [Access.read a (σ s.reads)] ∧ t.reads = s.reads + 1 ∧
      t.x 6 = σ s.reads ∧ (∀ e, e ≠ 6 → t.x e = s.x e) ∧ t.mem = s.mem := by
  obtain ⟨r, c⟩ := reach_one hc (exec_lwDev ha hd) rfl
  refine ⟨_, r, c, rfl, ?_, ?_, ?_, ?_, fun e he => ?_,
    State.setX_mem _ 6 (σ s.reads)⟩
  · show (State.setX _ 6 (σ s.reads)).sp = s.sp
    rw [State.sp_setX]
    rfl
  · exact State.setX_trace _ _ _
  · exact State.setX_reads _ _ _
  · rw [State.x_withPc, State.x_setX_same _ _ _ (by decide)]
  · rw [State.x_withPc, State.x_setX_ne _ _ he]
    rfl

/-- The write of x6 to the device register at `a`, whose address x5 holds. -/
theorem run_swDev {s : State} {a : UInt32} {rest : List Instr} (hd : DevReg P a)
    (ha : s.x 5 = a) (hc : CodeAt code s.pc (swImm 6 5 0 :: rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + 4 ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ [Access.write a (s.x 6)] ∧ t.reads = s.reads ∧ t.mem = s.mem := by
  obtain ⟨r, c⟩ := reach_one hc (exec_swDev ha hd) rfl
  exact ⟨_, r, c, rfl, rfl, rfl, rfl, rfl⟩

theorem run_rmw {s : State} {a c v : UInt32} {rest : List Instr} (hd : DevReg P a)
    (hc : CodeAt code s.pc (opCode (.rmw a c v) ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (opCode (.rmw a c v)).length) ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ opTrace (.rmw a c v) (σ s.reads) ∧ t.reads = s.reads + 1 ∧
      t.mem = s.mem := by
  simp only [opCode, List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨t1, r1, c1, p1, k1, m1, a1, -⟩ :=
    run_liWord (P := P) (σ := σ) (d := 5) (by decide) (toNat_lt32 a) hc
  rw [UInt32.ofNat_toNat] at a1
  obtain ⟨t2, r2, c2, p2, sp2, tr2, rd2, v2, k2, m2⟩ := run_lwDev (P := P) (σ := σ) hd a1 c1
  obtain ⟨t3, r3, c3, p3, k3, m3, x3, n3⟩ :=
    run_liWord (P := P) (σ := σ) (d := 7) (by decide) (toNat_lt32 (~~~c)) c2
  rw [UInt32.ofNat_toNat] at x3
  obtain ⟨t4, r4, c4, p4, k4, m4, x4, n4⟩ := run_x6 (P := P) (σ := σ) c3 rfl
  obtain ⟨t5, r5, c5, p5, k5, m5, x5, n5⟩ :=
    run_liWord (P := P) (σ := σ) (d := 7) (by decide) (toNat_lt32 v) c4
  rw [UInt32.ofNat_toNat] at x5
  obtain ⟨t6, r6, c6, p6, k6, m6, x6, n6⟩ := run_x6 (P := P) (σ := σ) c5 rfl
  have a6 : t6.x 5 = a := by
    rw [n6 5 (by decide), n5 5 (by decide), n4 5 (by decide), n3 5 (by decide),
      k2 5 (by decide), a1]
  have v6 : t6.x 6 = σ s.reads &&& ~~~c ||| v := by
    rw [x6, n5 6 (by decide), x5, x4, n3 6 (by decide), x3, v2, k1.reads]
  obtain ⟨t7, r7, c7, p7, sp7, tr7, rd7, m7⟩ := run_swDev (P := P) (σ := σ) hd a6 c6
  refine ⟨t7, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))), c7, ?_, ?_, ?_,
    ?_, by rw [m7, m6, m5, m4, m3, m2, m1]⟩
  · rw [p7, p6, p5, p4, p3, p2, p1]
    simp only [UInt32.add_assoc, UInt32.reduceAdd]
    rfl
  · rw [sp7, k6.sp, k5.sp, k4.sp, k3.sp, sp2, k1.sp]
  · rw [tr7, k6.trace, k5.trace, k4.trace, k3.trace, tr2, k1.trace, k1.reads, v6,
      List.append_assoc]
    rfl
  · rw [rd7, k6.reads, k5.reads, k4.reads, k3.reads, rd2, k1.reads]

theorem run_readOp {s : State} {a : UInt32} {rest : List Instr} (hd : DevReg P a)
    (hc : CodeAt code s.pc (opCode (.read a) ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (opCode (.read a)).length) ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ opTrace (.read a) (σ s.reads) ∧ t.reads = s.reads + 1 ∧
      t.mem = s.mem := by
  simp only [opCode, List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨t1, r1, c1, p1, k1, m1, a1, -⟩ :=
    run_liWord (P := P) (σ := σ) (d := 5) (by decide) (toNat_lt32 a) hc
  rw [UInt32.ofNat_toNat] at a1
  obtain ⟨t2, r2, c2, p2, sp2, tr2, rd2, -, -, m2⟩ := run_lwDev (P := P) (σ := σ) hd a1 c1
  refine ⟨t2, r1.trans r2, c2, ?_, by rw [sp2, k1.sp], ?_, by rw [rd2, k1.reads],
    by rw [m2, m1]⟩
  · rw [p2, p1]
    simp only [UInt32.add_assoc, UInt32.reduceAdd]
    rfl
  · rw [tr2, k1.trace, k1.reads]
    rfl

theorem run_writeOp {s : State} {a v : UInt32} {rest : List Instr} (hd : DevReg P a)
    (hc : CodeAt code s.pc (opCode (.write a v) ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (opCode (.write a v)).length) ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ opTrace (.write a v) (σ s.reads) ∧ t.reads = s.reads ∧
      t.mem = s.mem := by
  simp only [opCode, List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨t1, r1, c1, p1, k1, m1, a1, -⟩ :=
    run_liWord (P := P) (σ := σ) (d := 5) (by decide) (toNat_lt32 a) hc
  rw [UInt32.ofNat_toNat] at a1
  obtain ⟨t2, r2, c2, p2, k2, m2, v2, n2⟩ :=
    run_liWord (P := P) (σ := σ) (d := 6) (by decide) (toNat_lt32 v) c1
  rw [UInt32.ofNat_toNat] at v2
  obtain ⟨t3, r3, c3, p3, sp3, tr3, rd3, m3⟩ :=
    run_swDev (P := P) (σ := σ) hd (by rw [n2 5 (by decide), a1]) c2
  refine ⟨t3, r1.trans (r2.trans r3), c3, ?_, by rw [sp3, k2.sp, k1.sp], ?_,
    by rw [rd3, k2.reads, k1.reads], by rw [m3, m2, m1]⟩
  · rw [p3, p2, p1]
    simp only [UInt32.add_assoc, UInt32.reduceAdd]
    rfl
  · rw [tr3, k2.trace, k1.trace, v2]
    rfl

/-- The code of an access whose address is a device register, followed by more code. -/
theorem run_op {s : State} {op : InitOp} {rest : List Instr} (hd : OpOk P op)
    (hc : CodeAt code s.pc (opCode op ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (opCode op).length) ∧ t.sp = s.sp ∧
      t.trace = s.trace ++ opTrace op (σ s.reads) ∧ t.reads = s.reads + opReads op ∧
      t.mem = s.mem := by
  cases op with
  | rmw a c v => exact run_rmw (a := a) (c := c) (v := v) hd hc
  | read a => exact run_readOp (a := a) hd hc
  | write a v => exact run_writeOp (a := a) (v := v) hd hc

/-- An initialization whose addresses are device registers runs with the trace `initTrace ops`
of the values that its reads return and `initReads ops` reads, and it keeps SP and memory. -/
theorem init_runs : ∀ ops : List InitOp, (∀ op ∈ ops, OpOk P op) →
    InitRuns P σ code (initCode ops) (initTrace ops) (initReads ops)
  | [], _ => fun s _ =>
      ⟨s, .refl _, by
        show s.pc = s.pc + UInt32.ofNat 0
        rw [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero], rfl, (List.append_nil _).symm,
        rfl, rfl⟩
  | op :: ops, h => fun s hc => by
      rw [initCode_cons] at hc
      obtain ⟨t1, r1, c1, p1, sp1, tr1, rd1, mm1⟩ := run_op (h op List.mem_cons_self) hc
      obtain ⟨t2, r2, p2, sp2, tr2, rd2, mm2⟩ :=
        init_runs ops (fun o ho => h o (List.mem_cons_of_mem _ ho)) t1 c1
      have hf : (fun j => σ (j + (s.reads + opReads op))) =
          fun j => σ (j + opReads op + s.reads) := by
        funext j
        congr 1
        omega
      refine ⟨t2, r1.trans r2, ?_, sp2.trans sp1, ?_, ?_, mm2.trans mm1⟩
      · rw [p2, p1, add_ofNat_add, initCode_cons, List.length_append, Nat.mul_add]
      · rw [tr2, tr1, rd1, hf, List.append_assoc]
        simp only [initTrace, Nat.zero_add]
      · rw [rd2, rd1]
        simp only [initReads, List.map_cons, List.sum_cons]
        omega

end LeanExe.RV32
