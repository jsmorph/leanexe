module

public import LeanExe.RV32.Proof.Branch
public import LeanExe.ProofKit.Exec

@[expose] public section

/-!
The simulation of the branches `br`, `br_if`, and `return`, after
`LeanExe/M7/Proof/Control.lean`.  A branch to a construct that carries a value copies the top slot
into the slot of the construct's base height through x3 and x4 and then jumps with `JAL x0` to the
construct's target, so the model reaches the target with the carried value where the code after
the target expects it, and with the slots below the base, the slots of the locals, the slot of the
return address, and the bytes outside the frame unchanged.  `br_if` loads the condition's low word
into x3.  For a construct that carries nothing it uses the long branch, `BEQ x3, x0` over a
`JAL x0` to the target, and for one that carries a value it branches with `BEQ x3, x0` past the
copy and the jump.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The relation with the memory unchanged -/

theorem ValAt.of_mem {b : Nat} {s t : State} {o : Nat} {v : Value} (h : ValAt b s o v)
    (hsp : t.sp = s.sp) (hmem : t.mem = s.mem) : ValAt b t o v :=
  h.congr hsp ⟨by rw [hmem], by rw [hmem]⟩

theorem Below.of_mem {b : Nat} {fr : Frame} {h0 : Nat} {s t : State} (hmem : t.mem = s.mem) :
    Below b fr h0 s t :=
  fun _ _ => ⟨by rw [hmem], by rw [hmem]⟩

theorem Inv.localsOk {E : Env} {σs : List ValueType} {sl : Locals} {s : State}
    (h : Inv P E σs sl s) : LocalsOk E (sl.params ++ sl.locals) s :=
  ⟨h.count, h.locals, h.ltypes⟩

theorem LocalsOk.of_mem {E : Env} {ls : List Value} {s t : State} (h : LocalsOk E ls s)
    (hsp : t.sp = s.sp) (hmem : t.mem = s.mem) : LocalsOk E ls t :=
  ⟨h.count, fun i v o h1 h2 => (h.vals i v o h1 h2).of_mem hsp hmem, h.types⟩

/-- The relation after the pop of the top `v` of the stack `v :: vs`, at a state with the x2 and
the memory of `ms`. -/
theorem Inv.pop {E : Env} {σs : List ValueType} {sl : Locals} {ms ms1 : State} {v : Value}
    {vs : List Value} (hinv : Inv P E σs sl ms) (hv : sl.values = v :: vs) (hsp : ms1.sp = ms.sp)
    (hmem : ms1.mem = ms.mem) : Inv P E σs.tail { sl with values := vs } ms1 := by
  have hh := hinv.height
  rw [hv] at hh
  refine ⟨by simp at hh ⊢; omega, fun h v' hv' => ?_, hinv.count,
    fun i v' o h1 h2 => (hinv.locals i v' o h1 h2).of_mem hsp hmem, hinv.ltypes,
    hinv.frame.congr hsp, ?_⟩
  · have hl : h < vs.length := getElem?_reverse_lt hv'
    exact (hinv.stack h v' (by rw [hv, getElem?_reverse_cons hl]; exact hv')).of_mem hsp hmem
  · have h1 := hinv.types
    rw [hv] at h1
    exact h1.tail

/-- The slots of the locals after the store of two words into the operand slot of height `k`. -/
theorem LocalsOk.write_op {E : Env} {σs : List ValueType} {sl : Locals} {ms t : State} {k : Nat}
    {w0 w1 : UInt32} (hinv : Inv P E σs sl ms) (hsp : t.sp = ms.sp)
    (hmem : t.mem = store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
      (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1)
    (hk : k < E.frame.height) : LocalsOk E (sl.params ++ sl.locals) t := by
  have hf := hinv.frame.fits
  obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hk
  refine ⟨hinv.count, fun i v o hv ho => ?_, hinv.ltypes⟩
  obtain ⟨ho8, hob, -, hop⟩ := Frame.localOff_bounds ho
  exact (hinv.locals i v o hv ho).congr hsp (slotSame_store2 hmem (by omega) (by omega)
    (hop k hk))

theorem mod4_of_toNat {a : UInt32} (h : a.toNat % 4 = 0) : a % 4 = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod]
  exact h

theorem after_mod4 {a : UInt32} (h : a.toNat % 4 = 0) (n : Nat) : (after a n).toNat % 4 = 0 := by
  rw [after_eq]
  have := toNat_lt32 a
  rw [UInt32.toNat_add, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- The load of the slot at the offset `x` from the base into x3. -/
theorem slotRun_lw3 (w : State) {b x : Nat} (h1 : b ≤ x + 2048) (h2 : x < b + 2048) :
    (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b))] w).mem = w.mem ∧
      (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b))] w).sp = w.sp ∧
      (slotRun P σ [.lw 3 sp (imm12 ((x : Int) - b))] w).x 3 =
        load32 w.mem (w.base b + UInt32.ofNat x) := by
  have e1 := sp_add_spOff h1 h2 w
  rw [← e1]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Branches to a construct -/

theorem gen_branchTo {E : Env} {t : Ctl} {σs : List ValueType} {a : UInt32} {is : List Instr}
    (hg : branchTo E t σs a = .ok is) :
    t.base + t.arity ≤ σs.length ∧ t.arity ≤ 1 ∧ σs.take t.arity = t.types ∧
      ∃ moves off, ((t.arity = 0 ∧ moves = []) ∨
        (t.arity = 1 ∧ σs.length - 1 < E.frame.height ∧ t.base < E.frame.height ∧
          E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
          E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
          E.bias ≤ E.frame.opAt t.base + 2048 ∧ E.frame.opAt t.base + 4 < E.bias + 2048 ∧
          moves = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
            st2 E.bias 3 4 (E.frame.opAt t.base))) ∧
        off % 2 = 0 ∧ -1048576 ≤ off ∧ off < 1048576 ∧
        after a moves.length + UInt32.ofInt off = t.target ∧
        is = moves ++ [Instr.jalTo 0 off] := by
  unfold branchTo at hg
  by_cases hc : σs.length < t.base + t.arity ∨ t.arity > 1 ∨ σs.take t.arity ≠ t.types
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  have hc' := hc
  simp only [not_or, Nat.not_lt, gt_iff_lt, Ne, Decidable.not_not] at hc'
  obtain ⟨hle, ha1, htake⟩ := hc'
  simp only [hc, ↓reduceIte] at hg
  refine ⟨hle, by omega, htake, ?_⟩
  by_cases h1 : t.arity = 1
  · simp only [h1, ↓reduceIte, except_bind_ok, except_pure_ok] at hg
    obtain ⟨x, hx, y, hy, moves, hm, i, hi, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨hlb, rfl⟩ := Env.op_ok hy
    obtain ⟨l1, l2, hl1, hl2, rfl⟩ := copySlot_ok hm
    obtain ⟨c0, c1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨c2, c3, rfl⟩ := stPair_st2 hl2
    obtain ⟨off, rfl, b1, b2, b3, b4⟩ := jalAt_ok hi
    exact ⟨_, off, .inr ⟨h1, hlt, hlb, c0, c1, c2, c3, rfl⟩, b1, b2, b3, b4, rfl⟩
  · simp only [h1, ↓reduceIte, except_bind_ok, except_pure_ok] at hg
    obtain ⟨moves, rfl, i, hi, rfl⟩ := hg
    obtain ⟨off, rfl, b1, b2, b3, b4⟩ := jalAt_ok hi
    exact ⟨[], off, .inl ⟨by omega, rfl⟩, b1, b2, b3, b4, rfl⟩

/-- The code of a branch to `t` has one instruction and four for each value that it carries. -/
theorem length_branchTo {E : Env} {t : Ctl} {σs : List ValueType} {a : UInt32} {is : List Instr}
    (hg : branchTo E t σs a = .ok is) : is.length = 4 * t.arity + 1 := by
  obtain ⟨-, -, -, moves, off, hmv, -, -, -, -, rfl⟩ := gen_branchTo hg
  rcases hmv with ⟨h0, rfl⟩ | ⟨h1, -, -, -, -, -, -, rfl⟩
  · simp [h0]
  · simp [h1, ld2, st2]

/-- The run of a branch to `t` from a related state, in one step for each instruction, to a target
that is a multiple of 4: the model reaches `t.target` with the value that the branch carries in the
slot of `t.base`, and with x2, the device trace, the read count, the slot of the return address,
the bytes from the end of the parameters up, the slots below `t.base`, the slots of the locals,
and the bytes below the stack's limit unchanged. -/
theorem run_branchTo {E : Env} {t : Ctl} {σs : List ValueType} {a : UInt32} {is : List Instr}
    {sl : Locals} {ms : State} (hg : branchTo E t σs a = .ok is) (hcode : CodeAt code a is)
    (hpc : ms.pc = a) (ht4 : t.target.toNat % 4 = 0) (hinv : Inv P E σs sl ms) :
    ∃ ms', Steps P σ code is.length ms ms' ∧ ms'.pc = t.target ∧ ms'.sp = ms.sp ∧
      ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      BodyKeeps E.frame (ms.base E.bias) ms ms' ∧ Below E.bias E.frame t.base ms ms' ∧
      LocalsOk E (sl.params ++ sl.locals) ms' ∧ Kept E.bias E.frame t sl.values ms' ∧
      KeepsBelow E.limit ms ms' := by
  obtain ⟨hle, ha1, htake, moves, off, hmv, b1, b2, b3, b4, rfl⟩ := gen_branchTo hg
  have hh := hinv.len
  have hhe := hinv.height
  have hkt : Typed t.types (sl.values.take t.arity) := by
    rw [← htake]; exact hinv.types.take t.arity
  have h4 := mod4_of_toNat ht4
  rcases hmv with ⟨h0, rfl⟩ | ⟨h1, hlt, hlb, c0, c1, c2, c3, rfl⟩
  · rw [List.nil_append, ← hpc] at hcode
    have hA : after a ([] : List Instr).length = ms.pc := by rw [after_eq, hpc]; simp
    rw [hA] at b4
    refine ⟨_, steps_jal0 hcode b1 b2 b3 b4 h4, rfl, rfl, rfl, rfl, BodyKeeps.of_mem rfl,
      Below.of_mem rfl, hinv.localsOk.of_mem rfl rfl,
      ⟨by omega, by omega, fun j hj => absurd hj (by omega), hkt⟩, KeepsBelow.of_mem rfl⟩
  · have hfit := hinv.frame.fits
    obtain ⟨ht8, htlr, hlrs⟩ := E.frame.opAt_bounds hlt
    obtain ⟨hb8, hblr, -⟩ := E.frame.opAt_bounds hlb
    rw [← hpc] at hcode
    obtain ⟨hcL, hcJ⟩ := CodeAt.append.mp hcode
    have hok : SlotsOk P ms.sp (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        st2 E.bias 3 4 (E.frame.opAt t.base)) :=
      slotsOk_append
        (slotsOk_lw (t := 3) (by decide) c0 (by omega) (hinv.frame.word (by omega) (by omega))
        (slotsOk_lw (t := 4) (by decide) (by omega) c1 (hinv.frame.word (by omega) (by omega))
        (slotsOk_nil _)))
        (slotsOk_sw (t := 3) c2 (by omega) (hinv.frame.word (by omega) (by omega))
        (slotsOk_sw (t := 4) (by omega) c3 (hinv.frame.word (by omega) (by omega))
        (slotsOk_nil _)))
    obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hcL
    obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms c0 c1
    have hmem : (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        st2 E.bias 3 4 (E.frame.opAt t.base)) ms).mem =
        store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt t.base))
          (load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1)))))
          (ms.base E.bias + UInt32.ofNat (E.frame.opAt t.base + 4))
          (load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1) + 4))) := by
      have hb1 : (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1))) ms).base E.bias =
          ms.base E.bias := by unfold State.base; rw [s1]
      rw [slotRun_append, slotRun_st2 _ _ _ c2 c3, m1, hb1, x31, x41]
    have hJ : (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        st2 E.bias 3 4 (E.frame.opAt t.base)) ms).pc + UInt32.ofInt off = t.target := by
      rw [p1, ← b4, after_eq, hpc]
    rw [← p1] at hcJ
    have rJ := steps_jal0 (P := P) (σ := σ) hcJ b1 b2 b3 hJ h4
    obtain ⟨v, vs, hv⟩ : ∃ v vs, sl.values = v :: vs := by
      cases hvs : sl.values with
      | nil => rw [hvs, List.length_nil] at hh; omega
      | cons v vs => exact ⟨v, vs, rfl⟩
    have hvl : vs.length = σs.length - 1 := by
      rw [hv, List.length_cons] at hh; omega
    have htop := hinv.stack vs.length v (by
      rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
        Nat.sub_self, List.getElem?_cons_zero])
    rw [hvl] at htop
    have hsp : ({ slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
        st2 E.bias 3 4 (E.frame.opAt t.base)) ms with pc := t.target } : State).sp = ms.sp :=
      k1.sp
    refine ⟨_, r1.trans rJ, rfl, hsp, k1.trace, k1.reads,
      keeps_write_op hinv.frame hmem hlb, below_write_op hinv.frame hmem hlb (Nat.le_refl _),
      LocalsOk.write_op hinv hsp hmem hlb, ⟨by omega, by omega, fun j hj => ?_, hkt⟩,
      keepsBelow_write_op hinv.frame hmem hlb⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have e : ∀ p, sl.values[t.arity - 1 - 0]'p = v := fun p => by simp [hv, h1]
    rw [e, Nat.add_zero]
    exact valAt_store2 hsp hmem (by omega) htop

/-! ## `br` and `return` -/

theorem gen_br {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {n : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.br n) = .ok (is, fin)) :
    ∃ t, ctl[n]? = some t ∧ branchTo E t σs a = .ok is ∧ fin = none := by
  cases ht : ctl[n]? with
  | none => simp [genInstr, ht, throw, throwThe, MonadExceptOf.throw] at hg
  | some t =>
      cases hb : branchTo E t σs a with
      | error e => simp [genInstr, ht, hb, bind, Except.bind] at hg
      | ok bs =>
          simp [genInstr, ht, hb, bind, Except.bind, pure, Except.pure] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact ⟨t, rfl, hb, rfl⟩

theorem gen_ret {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {is : List Instr}
    {fin : Option (List ValueType)} (hg : genInstr E ctl σs a .ret = .ok (is, fin)) :
    ∃ t, ctl.getLast? = some t ∧ branchTo E t σs a = .ok is ∧ fin = none := by
  cases ht : ctl.getLast? with
  | none => simp [genInstr, ht, throw, throwThe, MonadExceptOf.throw] at hg
  | some t =>
      cases hb : branchTo E t σs a with
      | error e => simp [genInstr, ht, hb, bind, Except.bind] at hg
      | ok bs =>
          simp [genInstr, ht, hb, bind, Except.bind, pure, Except.pure] at hg
          obtain ⟨rfl, rfl⟩ := hg
          exact ⟨t, rfl, hb, rfl⟩

theorem sim_br (F n : Nat) : InstrSim P σ code F (.br n) := by
  intro E ctl σs a is fin hgen hcode _ _ _ hctl α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨t, ht, hbr, rfl⟩ := gen_br hgen
  cases F with
  | zero => rw [ProofKit.execOne_zero]; trivial
  | succ f =>
      have hex : execOne (f + 1) m st sl (.br n) = .Break n st sl := by
        simp only [execOne.eq_def]
      rw [hex]
      obtain ⟨ms', hr, hp, hsp, htr, hrd, hk, hb, hl, hkt, hkb⟩ :=
        run_branchTo hbr hcode hpc (hctl.aligned t (List.mem_of_getElem? ht)) hinv
      refine ⟨t, ht, ms', hr.mono (le_costOne_plain rfl ?_), hp, hsp, htr, hrd, hk, hb, hl, hkt,
        hsr.congr hkb⟩
      simp [instrSize, List.getElem?_map, ht, length_branchTo hbr]

theorem sim_ret (F : Nat) : InstrSim P σ code F .ret := by
  intro E ctl σs a is fin hgen hcode _ _ _ hctl α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨t, ht, hbr, rfl⟩ := gen_ret hgen
  cases F with
  | zero => rw [ProofKit.execOne_zero]; trivial
  | succ f =>
      have hex : execOne (f + 1) m st sl .ret = .Return st sl.values := by
        simp only [execOne.eq_def]
      rw [hex]
      obtain ⟨ms', hr, hp, hsp, htr, hrd, hk, -, -, hkt, hkb⟩ :=
        run_branchTo hbr hcode hpc (hctl.aligned t (List.mem_of_getLast? ht)) hinv
      refine ⟨t, ht, ms', hr.mono (le_costOne_plain rfl ?_), hp, hsp, htr, hrd, hk, hkt,
        hsr.congr hkb⟩
      simp [instrSize, List.getLast?_map, ht, length_branchTo hbr]

/-! ## `br_if` -/

theorem gen_br_if {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {n : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.br_if n) = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ σs.head? = some .i32 ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) < E.bias + 2048 ∧ fin = some σs.tail ∧
      ∃ t, ctl[n]? = some t ∧
        ((t.arity = 0 ∧ ∃ off, off % 2 = 0 ∧ -1048576 ≤ off ∧ off < 1048576 ∧
            after (after a 1) 1 + UInt32.ofInt off = t.target ∧
            is = [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias)),
              Instr.bTo (.beq 3 0) 8, Instr.jalTo 0 off]) ∨
          (t.arity ≠ 0 ∧ ∃ bs, branchTo E t σs.tail (after a 2) = .ok bs ∧
            is = [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias)),
              Instr.bTo (.beq 3 0) (4 * (4 * t.arity + 2))] ++ bs)) := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ some .i32
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  have hc' := hc
  simp only [not_or, Nat.not_lt, Ne, Decidable.not_not] at hc'
  simp only [hc, ↓reduceIte] at hg
  split at hg
  · rename_i t ht
    simp only [except_bind_ok] at hg
    obtain ⟨o, ho, c, hcimm, hg⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok ho
    obtain ⟨h1, h2, rfl⟩ := spOff_ok hcimm
    by_cases h0 : t.arity = 0
    · simp only [h0, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
      obtain ⟨l, hl, rfl, rfl⟩ := hg
      obtain ⟨off, rfl, q1, q2, q3, q4⟩ := bLong_ok hl
      exact ⟨by omega, hc'.2, hlt, h1, h2, rfl, t, ht, .inl ⟨h0, off, q1, q2, q3, q4, rfl⟩⟩
    · simp only [h0, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
      obtain ⟨bs, hbs, rfl, rfl⟩ := hg
      exact ⟨by omega, hc'.2, hlt, h1, h2, rfl, t, ht, .inr ⟨h0, bs, hbs, rfl⟩⟩
  · exact absurd hg except_throw_ok

/-- `BEQ x3, x0` taken. -/
theorem steps_beq3_taken {u : State} {off : Int} (hc : CodeAt code u.pc [Instr.bTo (.beq 3 0) off])
    (he : off % 2 = 0) (hlo : -4096 ≤ off) (hhi : off < 4096) (h0 : u.x 3 = 0)
    (h4 : (u.pc + UInt32.ofInt off) % 4 = 0) :
    Steps P σ code 1 u { u with pc := u.pc + UInt32.ofInt off } := by
  have e : exec P σ (Instr.bTo (.beq 3 0) off) u =
      some { u with pc := u.pc + UInt32.ofInt off } := by
    simp only [exec_bTo_beq 3 0 he hlo hhi u, State.x_zero, h0, ↓reduceIte]
    exact jump_ok u h4
  exact steps_exec hc e (Steps.refl _)

/-- `BEQ x3, x0` not taken. -/
theorem steps_beq3_fall {u : State} {off : Int} (hc : CodeAt code u.pc [Instr.bTo (.beq 3 0) off])
    (he : off % 2 = 0) (hlo : -4096 ≤ off) (hhi : off < 4096) (h0 : u.x 3 ≠ 0) :
    Steps P σ code 1 u { u with pc := u.pc + 4 } := by
  have e : exec P σ (Instr.bTo (.beq 3 0) off) u = some { u with pc := u.pc + 4 } := by
    simp only [exec_bTo_beq 3 0 he hlo hhi u, State.x_zero, h0, ↓reduceIte]
  exact steps_exec hc e (Steps.refl _)

theorem sim_br_if (F n : Nat) : InstrSim P σ code F (.br_if n) := by
  intro E ctl σs a is fin hgen hcode ha _ _ hctl α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, hhead, hlt, c1, c2, rfl, t, ht, hcase⟩ := gen_br_if hgen
  cases F with
  | zero => rw [ProofKit.execOne_zero]; trivial
  | succ f =>
      obtain ⟨c, vs, hv⟩ := hinv.types.i32_head hhead
      have hh := hinv.len
      have hhe := hinv.height
      have hbase : t.base ≤ curBase ctl := hctl.bases t (List.mem_of_getElem? ht)
      have ht4 := hctl.aligned t (List.mem_of_getElem? ht)
      have hloc := hinv.localsOk
      have hcost : costOne (f + 1) m st sl (ctl.map Ctl.arity) (.br_if n) {} =
          if t.arity = 0 then 3 else 4 * t.arity + 3 := by
        rw [costOne_plain rfl]
        simp [instrSize, List.getElem?_map, ht]
      have hvl : vs.length = σs.length - 1 := by
        rw [hv, List.length_cons] at hh; exact Nat.eq_sub_of_add_eq hh
      have htop : ValAt E.bias ms (E.frame.opAt (σs.length - 1)) (.i32 c) := by
        have := hinv.stack vs.length (.i32 c) (by
          rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
            Nat.sub_self, List.getElem?_cons_zero])
        rwa [hvl] at this
      have hc32 : load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1))) =
          c := htop.1
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hfit := hinv.frame.fits
      have hokL : SlotsOk P ms.sp
          [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] :=
        slotsOk_lw (t := 3) (by decide) c1 c2 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)
      obtain ⟨mL, sL, xL⟩ := slotRun_lw3 (P := P) (σ := σ) ms c1 c2
      have hex1 : c ≠ 0 → execOne (f + 1) m st sl (.br_if n) =
          .Break n st { sl with values := vs } := fun hc0 => by
        simp [execOne.eq_def, hv]
      have hex0 : c = 0 → execOne (f + 1) m st sl (.br_if n) =
          .Fallthrough st { sl with values := vs } := fun hc0 => by
        subst hc0
        simp [execOne.eq_def, hv]
      rw [← hpc] at hcode
      rcases hcase with ⟨h0, off, q1, q2, q3, q4, rfl⟩ | ⟨h0, bs, hbt, rfl⟩
      · -- the long branch to the target of a construct that carries nothing
        obtain ⟨hcL, hcR⟩ := CodeAt.cons.mp hcode
        obtain ⟨hcB, hcJ⟩ := CodeAt.cons.mp hcR
        obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hokL hcL
        generalize hu : slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
          E.bias))] ms = u at r1 p1 k1 mL sL xL
        have hpu : u.pc = after a 1 := by rw [p1, hpc, after_eq]; rfl
        have hx3 : u.x 3 = c := by rw [xL, hc32]
        rw [show ms.pc + 4 = u.pc by rw [hpu, ← hpc, after_eq] <;> rfl] at hcB hcJ
        by_cases hc0 : c = 0
        · rw [hex0 hc0]
          have h8 : (u.pc + UInt32.ofInt 8) % 4 = 0 :=
            add8_mod4 (mod4_of_toNat (by rw [hpu]; exact after_mod4 ha 1))
          have rB := steps_beq3_taken (P := P) (σ := σ) hcB (by decide) (by decide) (by decide)
            (by rw [hx3, hc0]) h8
          refine ⟨σs.tail, rfl, _, (r1.trans rB).mono (by rw [hcost]; simp [h0]), ?_, sL,
            k1.trace, k1.reads, BodyKeeps.of_mem mL, Below.of_mem mL, Inv.pop hinv hv sL mL,
            hsr.congr (KeepsBelow.of_mem mL)⟩
          show u.pc + UInt32.ofInt 8 = after a 3
          rw [hpu, after_eq, after_eq, UInt32.add_assoc]
          rfl
        · rw [hex1 hc0]
          have rB := steps_beq3_fall (P := P) (σ := σ) hcB (by decide) (by decide) (by decide)
            (by rw [hx3]; exact hc0)
          have hJ : ({ u with pc := u.pc + 4 } : State).pc + UInt32.ofInt off = t.target := by
            show u.pc + 4 + UInt32.ofInt off = t.target
            rw [← q4, after_after, hpu, after_eq, after_eq, UInt32.add_assoc a]
            rfl
          have rJ := steps_jal0 (P := P) (σ := σ) (s := { u with pc := u.pc + 4 }) hcJ q1 q2 q3 hJ
            (mod4_of_toNat ht4)
          refine ⟨t, ht, _, (r1.trans (rB.trans rJ)).mono (by rw [hcost]; simp [h0]), rfl, sL,
            k1.trace, k1.reads, BodyKeeps.of_mem mL, Below.of_mem mL, hloc.of_mem sL mL,
            ⟨by omega, by omega, fun j hj => absurd hj (by omega), ?_⟩,
            hsr.congr (KeepsBelow.of_mem mL)⟩
          rw [show t.types = [] from List.eq_nil_of_length_eq_zero h0, h0]
          trivial
      · -- `BEQ` past the copy and the jump of a construct that carries a value
        have ha1 := (gen_branchTo hbt).2.1
        have h1 : t.arity = 1 := by omega
        have hbl : bs.length = 5 := by rw [length_branchTo hbt, h1]
        have hoff : (4 * (4 * (t.arity : Int) + 2)) = 24 := by rw [h1]; rfl
        rw [hoff] at hcode ⊢
        obtain ⟨hc2, hcB'⟩ := CodeAt.append.mp hcode
        obtain ⟨hcL, hcR⟩ := CodeAt.cons.mp hc2
        obtain ⟨hcB, -⟩ := CodeAt.cons.mp hcR
        obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hokL hcL
        generalize hu : slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
          E.bias))] ms = u at r1 p1 k1 mL sL xL
        have hpu : u.pc = after a 1 := by rw [p1, hpc, after_eq]; rfl
        have hx3 : u.x 3 = c := by rw [xL, hc32]
        rw [show ms.pc + 4 = u.pc by rw [hpu, ← hpc, after_eq] <;> rfl] at hcB
        have hil : ([Instr.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias)),
            Instr.bTo (.beq 3 0) 24] ++ bs).length = 7 := by
          rw [List.length_append, hbl]; rfl
        by_cases hc0 : c = 0
        · rw [hex0 hc0]
          have h24 : u.pc + UInt32.ofInt 24 = after a 7 := by
            rw [hpu, after_eq, after_eq, UInt32.add_assoc]; rfl
          have rB := steps_beq3_taken (P := P) (σ := σ) hcB (by decide) (by decide) (by decide)
            (by rw [hx3, hc0]) (by rw [h24]; exact mod4_of_toNat (after_mod4 ha 7))
          refine ⟨σs.tail, rfl, _, (r1.trans rB).mono (by rw [hcost]; simp [h0]), ?_, sL,
            k1.trace, k1.reads, BodyKeeps.of_mem mL, Below.of_mem mL, Inv.pop hinv hv sL mL,
            hsr.congr (KeepsBelow.of_mem mL)⟩
          show u.pc + UInt32.ofInt 24 = after a _
          rw [hil, h24]
        · rw [hex1 hc0]
          have rB := steps_beq3_fall (P := P) (σ := σ) hcB (by decide) (by decide) (by decide)
            (by rw [hx3]; exact hc0)
          have hp2 : ({ u with pc := u.pc + 4 } : State).pc = after a 2 := by
            show u.pc + 4 = _
            rw [hpu, after_eq, after_eq, UInt32.add_assoc]; rfl
          have hcB2 : CodeAt code (after a 2) bs :=
            hcB'.at_eq (by rw [after_eq, hpc] <;> rfl)
          obtain ⟨ms', hr, hp, hsp, htr, hrd, hk, hbw, hl, hkt, hkb⟩ :=
            run_branchTo hbt hcB2 hp2 ht4 (Inv.pop hinv hv (ms1 := { u with pc := u.pc + 4 }) sL mL)
          have hb' : ({ u with pc := u.pc + 4 } : State).base E.bias = ms.base E.bias := by
            unfold State.base; rw [show ({ u with pc := u.pc + 4 } : State).sp = u.sp from rfl, sL]
          rw [hb'] at hk
          refine ⟨t, ht, ms',
            (r1.trans (rB.trans hr)).mono (by rw [hcost]; simp [h1, hbl]),
            hp, hsp.trans sL, htr.trans k1.trace, hrd.trans k1.reads,
            (BodyKeeps.of_mem (t := { u with pc := u.pc + 4 }) mL).trans hk,
            (Below.of_mem (t := { u with pc := u.pc + 4 }) mL).trans hbw sL, hl, hkt,
            hsr.congr ((KeepsBelow.of_mem (t := { u with pc := u.pc + 4 }) mL).trans hkb)⟩

end LeanExe.RV32
