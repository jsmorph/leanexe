module

public import LeanExe.RV32.Proof.Gens
public import LeanExe.RV32.Proof.Pair

@[expose] public section

/-!
The simulation of the `i64` operations on the two values on top, of the shifts, of `eqzI64`, and
of `i32.eq`, after `LeanExe/M7/Proof/Ops.lean` and the binary forms of
`LeanExe/M7/Proof/Forms.lean`.  Each binary form is `sim_binary` of `Proof/Forms.lean` with the
lemma of `Proof/Pair.lean` that states what its register code leaves.  A shift loads the amount's
low word alone into x5, and `sim_shift` states its simulation from what its register code leaves in
x3 and x4.  `eqzI64` loads one value into x3:x4 and stores the 1 or 0 of `SLTIU` with x0 as the
high word, and `i32.eq` loads the low words alone and stores the low word of its result.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The binary forms -/

theorem sim_addI64 (F : Nat) : InstrSim P σ code F .addI64 :=
  sim_binary (inst := .addI64) (ops := addOps) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a + b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_add (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_subI64 (F : Nat) : InstrSim P σ code F .subI64 :=
  sim_binary (inst := .subI64) (ops := subOps) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a - b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_sub (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_mulI64 (F : Nat) : InstrSim P σ code F .mulI64 :=
  sim_binary (inst := .mulI64) (ops := mulOps) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a * b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_mul (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_andI64 (F : Nat) : InstrSim P σ code F .andI64 :=
  sim_binary (inst := .andI64) (ops := [.and 3 3 5, .and 4 4 6]) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a &&& b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_and (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_orI64 (F : Nat) : InstrSim P σ code F .orI64 :=
  sim_binary (inst := .orI64) (ops := [.or 3 3 5, .or 4 4 6]) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a ||| b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_or (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_xorI64 (F : Nat) : InstrSim P σ code F .xorI64 :=
  sim_binary (inst := .xorI64) (ops := [.xor 3 3 5, .xor 4 4 6]) (res := (3, 4)) (t := .i64)
    (op := fun a b => .i64 (a ^^^ b)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_xor (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_eqI64 (F : Nat) : InstrSim P σ code F .eqI64 :=
  sim_binary (inst := .eqI64) (ops := eqOps) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a = b then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_eq (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_neI64 (F : Nat) : InstrSim P σ code F .neI64 :=
  sim_binary (inst := .neI64) (ops := neOps) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a ≠ b then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_ne (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_ltUI64 (F : Nat) : InstrSim P σ code F .ltUI64 :=
  sim_binary (inst := .ltUI64) (ops := ltOps .sltu) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a < b then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_ltU (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_ltSI64 (F : Nat) : InstrSim P σ code F .ltSI64 :=
  sim_binary (inst := .ltSI64) (ops := ltOps .slt) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a.toInt64 < b.toInt64 then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_ltS (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_geUI64 (F : Nat) : InstrSim P σ code F .geUI64 :=
  sim_binary (inst := .geUI64) (ops := ltOps .sltu ++ notOps) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a ≥ b then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_geU (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_leUI64 (F : Nat) : InstrSim P σ code F .leUI64 :=
  sim_binary (inst := .leUI64) (ops := gtOps .sltu ++ notOps) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a ≤ b then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_leU (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_leSI64 (F : Nat) : InstrSim P σ code F .leSI64 :=
  sim_binary (inst := .leSI64) (ops := gtOps .slt ++ notOps) (res := (3, 0)) (t := .i32)
    (op := fun a b => .i32 (if a.toInt64 ≤ b.toInt64 then 1 else 0)) (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_leS (fun _ _ => trivial) rfl (fun _ => rfl) F

/-! ## Shifts -/

/-- The load of the word at the offset `y` from the frame's base into x5. -/
theorem slotRun_ld5 (w : State) {b y : Nat} (h1 : b ≤ y + 2048) (h2 : y < b + 2048) :
    (slotRun P σ [.lw 5 sp (imm12 ((y : Int) - b))] w).mem = w.mem ∧
      (slotRun P σ [.lw 5 sp (imm12 ((y : Int) - b))] w).sp = w.sp ∧
      (slotRun P σ [.lw 5 sp (imm12 ((y : Int) - b))] w).x 5 =
        load32 w.mem (w.base b + UInt32.ofNat y) ∧
      (slotRun P σ [.lw 5 sp (imm12 ((y : Int) - b))] w).x 3 = w.x 3 ∧
      (slotRun P σ [.lw 5 sp (imm12 ((y : Int) - b))] w).x 4 = w.x 4 := by
  have e1 := sp_add_spOff h1 h2 w
  rw [← e1]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The simulation of a shift that the generator compiles with `genShift`: the loads of the value
below the top into x3:x4 and of the top's low word into x5, the register code `ops`, and the store
of x3:x4, when `ops` leaves the words of `op a b` in x3:x4.  The form costs the instructions of its
code. -/
theorem sim_shift {inst : Instruction} {ops : List Instr} {op : UInt64 → UInt64 → Value}
    (hgen : ∀ E ctl σs a, genInstr E ctl σs a inst = genShift E ctl σs ops)
    (hops : ops.all Instr.opForm = true)
    (hfall : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals) (b a : UInt64)
      (vs : List Value), sl.values = .i64 b :: .i64 a :: vs →
      execOne (f + 1) m st sl inst = .Fallthrough st { sl with values := op a b :: vs })
    (hinvalid : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals),
      (∀ b a vs, sl.values ≠ .i64 b :: .i64 a :: vs) →
      ∃ msg, execOne (f + 1) m st sl inst = .Invalid msg)
    (hval : ∀ (u : State) (a b : UInt64), u.x 3 = a.toUInt32 → u.x 4 = (a >>> 32).toUInt32 →
      u.x 5 = b.toUInt32 → SlotRel (op a b) ((slotRun P σ ops u).x 3) ((slotRun P σ ops u).x 4))
    (htype : ∀ a b, HasType .i64 (op a b)) (hplain : plainForm inst = true)
    (hcost : ∀ ar, ops.length + 5 = (instrSize (fun _ => none) ar 0 inst).1) (F : Nat) :
    InstrSim P σ code F inst := by
  intro E ctl σs a is fin hg hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  rw [hgen] at hg
  obtain ⟨hb2, hlt, h0, h1, h2, h3, rfl, rfl⟩ := gen_shift hg
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      by_cases hshape : ∃ b a vs, sl.values = .i64 b :: .i64 a :: vs
      · obtain ⟨b, a', vs, hv⟩ := hshape
        rw [hfall f m st sl b a' vs hv]
        obtain ⟨hvl, -, ha0, ha1, hb0, -⟩ := hinv.top2 hv
        obtain ⟨hk8, hklr, -⟩ := E.frame.opAt_bounds (k := σs.length - 2) (by omega)
        obtain ⟨hj8, hjlr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hst := hinv.stack
        rw [hv] at hst
        have hok := slotsOk_append (slotsOk_append (slotsOk_append
          (slotsOk_lw (t := 3) (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 4) (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
          (slotsOk_lw (P := P) (t := 5) (by decide) h2 h3
            (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _))) (slotsOk_ops hops))
          (slotsOk_sw (t := 3) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (t := 4) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
        obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
        generalize hu1 : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2))) ms = u1
          at m1 s1 x31 x41
        obtain ⟨m2, s2, x52, x32, x42⟩ := slotRun_ld5 (P := P) (σ := σ) u1 h2 h3
        generalize hu2 : slotRun P σ
          [.lw 5 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] u1 = u2
          at m2 s2 x52 x32 x42
        obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops u2
        have hb1' : u1.base E.bias = ms.base E.bias := by unfold State.base; rw [s1]
        have hb3 : (slotRun P σ ops u2).base E.bias = ms.base E.bias := by
          unfold State.base; rw [s3, s2, s1]
        have hval' := hval u2 a' b (by rw [x32, x31, ha0]) (by rw [x42, x41, ha1])
          (by rw [x52, hb1', m1, hb0])
        refine Outcome.mono (outcome_write (w0 := (slotRun P σ ops u2).x 3)
          (w1 := (slotRun P σ ops u2).x 4) hinv hsr hpc hcode hok ?_ (by omega) (by omega)
          hvl (fun h v hv' => ?_) hval' (Typed.cons (htype a' b) ?_))
          (le_costOne_plain hplain ?_)
        · rw [slotRun_append, slotRun_append, slotRun_append, hu1, hu2,
            slotRun_st2 _ _ _ h0 h1, m3, m2, m1, hb3]
        · have hl := getElem?_reverse_lt hv'
          exact hst h v (by
            rw [getElem?_reverse_cons (by simp; omega), getElem?_reverse_cons hl]; exact hv')
        · have := hinv.types.drop 2
          rw [hv] at this
          simpa using this
        · rw [← hcost]
          simp only [ld2, st2, List.length_append, List.length_cons, List.length_nil]
          omega
      · obtain ⟨msg, he⟩ := hinvalid f m st sl (fun b a vs h => hshape ⟨b, a, vs, h⟩)
        rw [he]
        trivial

theorem sim_shlI64 (F : Nat) : InstrSim P σ code F .shlI64 :=
  sim_shift (inst := .shlI64) (ops := shlOps) (op := fun a b => .i64 (a <<< (b % 64)))
    (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_shl (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_shrUI64 (F : Nat) : InstrSim P σ code F .shrUI64 :=
  sim_shift (inst := .shrUI64) (ops := shrOps) (op := fun a b => .i64 (a >>> (b % 64)))
    (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_shr (fun _ _ => trivial) rfl (fun _ => rfl) F

theorem sim_shrSI64 (F : Nat) : InstrSim P σ code F .shrSI64 :=
  sim_shift (inst := .shrSI64) (ops := sarOps)
    (op := fun a b => .i64 (UInt64.ofNat (BitVec.sshiftRight a.toBitVec (b % 64).toNat).toNat))
    (fun _ _ _ _ => rfl) rfl
    (fun f α m st sl b a vs hv => by simp only [execOne.eq_def, hv]) (by invalid_tac)
    regs_sar (fun _ _ => trivial) rfl (fun _ => rfl) F

/-! ## `i32.eq` -/

/-- The loads of the low words of the slots at the offsets `x` and `y` from the frame's base into
x3 and x5. -/
theorem slotRun_ld35 (w : State) {b x y : Nat} (h0 : b ≤ x + 2048) (h1 : x < b + 2048)
    (h2 : b ≤ y + 2048) (h3 : y < b + 2048) :
    (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b)), .lw 5 sp (imm12 ((y : Int) - b))] w).mem =
        w.mem ∧
      (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b)), .lw 5 sp (imm12 ((y : Int) - b))] w).sp =
        w.sp ∧
      (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b)), .lw 5 sp (imm12 ((y : Int) - b))] w).x 3 =
        load32 w.mem (w.base b + UInt32.ofNat x) ∧
      (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b)), .lw 5 sp (imm12 ((y : Int) - b))] w).x 5 =
        load32 w.mem (w.base b + UInt32.ofNat y) := by
  have e1 := sp_add_spOff h0 h1 w
  have e2 := sp_add_spOff h2 h3 w
  rw [← e1, ← e2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The store of register `t` into the word at the offset `x` from the frame's base. -/
theorem slotRun_sw1 (w : State) (t : Fin 8) {b x : Nat} (h0 : b ≤ x + 2048)
    (h1 : x < b + 2048) :
    (slotRun P σ [swImm t sp (imm12 ((x : Int) - b))] w).mem =
      store32 w.mem (w.base b + UInt32.ofNat x) (w.x t) := by
  simp only [slotRun, List.foldl, swImm, slotStep, swImm_imm, sp_add_spOff h0 h1]

/-- `i32.eq` loads the low words of the two values on top into x3 and x5 and stores the 1 or 0 of
`SLTIU` of their `XOR` into the lower's low word, whose high word stays 0. -/
theorem sim_eq (F : Nat) : InstrSim P σ code F .eq := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  simp only [genInstr] at hgen
  obtain ⟨hb2, hlt, h0, h1, h2, h3, rfl, rfl⟩ := gen_bin32 hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      by_cases hshape : ∃ y x vs, sl.values = .i32 y :: .i32 x :: vs
      · obtain ⟨y, x, vs, hv⟩ := hshape
        simp only [execOne.eq_def, hv]
        have hh := hinv.len
        have hvl : vs.length = σs.length - 2 := by rw [hv] at hh; simp at hh; omega
        have hst := hinv.stack
        rw [hv] at hst
        obtain ⟨hx0, hx1⟩ := hst vs.length (.i32 x) stack_top2.1
        obtain ⟨hy0, -⟩ := hst (vs.length + 1) (.i32 y) stack_top2.2
        rw [hvl] at hx0 hx1
        rw [show vs.length + 1 = σs.length - 1 by omega] at hy0
        obtain ⟨hk8, hklr, -⟩ := E.frame.opAt_bounds (k := σs.length - 2) (by omega)
        obtain ⟨hj8, hjlr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hfit := hinv.frame.fits
        have hops : ([Instr.xor 3 3 5, .sltiu 3 3 1]).all Instr.opForm = true := rfl
        have hok := slotsOk_append (slotsOk_append
          (slotsOk_lw (t := 3) (by decide) h0 h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (P := P) (t := 5) (by decide) h2 h3 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _))) (slotsOk_ops hops))
          (slotsOk_sw (t := 3) h0 h1 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _))
        obtain ⟨m1, s1, x31, x51⟩ := slotRun_ld35 (P := P) (σ := σ) ms h0 h1 h2 h3
        generalize hu1 : slotRun P σ
          [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 2) : Int) - E.bias)),
            .lw 5 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ms = u1
          at m1 s1 x31 x51
        obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops u1
        have hb3 : (slotRun P σ [.xor 3 3 5, .sltiu 3 3 1] u1).base E.bias = ms.base E.bias := by
          unfold State.base; rw [s3, s1]
        have hval := regs_eq32 (P := P) (σ := σ) u1 x y (by rw [x31, hx0]) (by rw [x51, hy0])
        refine Outcome.mono (outcome_write (w0 := if x = y then 1 else 0) (w1 := 0) hinv hsr hpc
          hcode hok ?_ (by omega) (by omega) hvl (fun h v hv' => ?_) ⟨rfl, rfl⟩
          (Typed.cons trivial ?_)) (le_costOne_plain rfl rfl)
        · rw [slotRun_append, slotRun_append, hu1, slotRun_sw1 _ _ h0 h1, m3, m1, hb3, hval]
          generalize (if x = y then (1 : UInt32) else 0) = r
          rw [← hx1, ← load32_store32_off (m := ms.mem) (sp := ms.base E.bias) (v := r)
            (x := E.frame.opAt (σs.length - 2)) (by omega) (by omega) (by omega),
            store32_load32]
        · have hl := getElem?_reverse_lt hv'
          exact hst h v (by
            rw [getElem?_reverse_cons (by simp; omega), getElem?_reverse_cons hl]; exact hv')
        · have := hinv.types.drop 2
          rw [hv] at this
          simpa using this
      · simp only [execOne.eq_def]
        split
        · rename_i y x vs hv
          exact absurd ⟨y, x, vs, hv⟩ hshape
        · trivial

/-! ## `eqzI64` -/

theorem sim_eqzI64 (F : Nat) : InstrSim P σ code F .eqzI64 := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, hlt, h0, h1, rfl, rfl⟩ := gen_eqzI64 hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hh := hinv.len
      by_cases hshape : ∃ x vs, sl.values = .i64 x :: vs
      · obtain ⟨x, vs, hv⟩ := hshape
        simp only [execOne.eq_def, hv]
        have hvl : vs.length = σs.length - 1 := by rw [hv] at hh; simp at hh; omega
        have htop := hinv.stack vs.length (.i64 x) (by
          rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
            Nat.sub_self, List.getElem?_cons_zero])
        rw [hvl] at htop
        obtain ⟨hx0, hx1⟩ := htop
        obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hops : ([Instr.or 3 3 4, .sltiu 3 3 1]).all Instr.opForm = true := rfl
        have hok := slotsOk_append (slotsOk_append
          (slotsOk_lw (t := 3) (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 4) (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _))) (slotsOk_ops (P := P) hops))
          (slotsOk_sw (t := 3) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (t := 0) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
        obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
        generalize hu1 : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1))) ms = u1
          at m1 s1 x31 x41
        obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops u1
        have hb3 : (slotRun P σ [.or 3 3 4, .sltiu 3 3 1] u1).base E.bias = ms.base E.bias := by
          unfold State.base; rw [s3, s1]
        have hval := regs_eqz (P := P) (σ := σ) u1 x (by rw [x31, hx0]) (by rw [x41, hx1])
        refine Outcome.mono (outcome_write hinv hsr hpc hcode hok ?_ hlt (by omega) hvl
          (fun h v hv' => ?_) hval (Typed.cons trivial ?_)) (le_costOne_plain rfl rfl)
        · rw [slotRun_append, slotRun_append, hu1, slotRun_st2 _ _ _ h0 h1, m3, m1, hb3]
        · have hl := getElem?_reverse_lt hv'
          exact hinv.stack h v (by rw [hv, getElem?_reverse_cons hl]; exact hv')
        · have := hinv.types.tail
          rw [hv] at this
          exact this
      · simp only [execOne.eq_def]
        split
        · rename_i x vs hv
          exact absurd ⟨x, vs, hv⟩ hshape
        · trivial

end LeanExe.RV32
