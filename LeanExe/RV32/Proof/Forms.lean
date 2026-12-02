module

public import LeanExe.RV32.Proof.Slots
public import LeanExe.RV32.Proof.Store
public import LeanExe.ProofKit.Locals

@[expose] public section

/-!
The simulation of the forms that copy slots and build constants, after
`LeanExe/M7/Proof/Forms.lean`: `local.get`, `local.set`, `local.tee`, `i64.const`, `i32.const`,
`extendUI32`, and `wrapI64`, of `unreachable`, which traps in Talos, and `outcome_write`, the
outcome of placed slot code whose memory afterwards holds a value in the slot of a height.
`local.set` and `local.tee` share `outcome_local`, and the two constants `sim_genConst`.  The slot
code of a load or a store of a slot at the offset `o` from the frame's base is an access at x2 with
the immediate `o - b` for the program's bias `b`, which `sp_add_spOff` turns into the base plus
`o`.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

theorem after_eq (a : UInt32) (n : Nat) : after a n = a + UInt32.ofNat (4 * n) := by
  unfold after; rw [four_mul_ofNat]

theorem after_after (a : UInt32) (m n : Nat) : after (after a m) n = after a (m + n) := by
  rw [after_eq, after_eq, after_eq, add_ofNat_add, Nat.mul_add]

theorem KeepsBelow.refl (lim : UInt32) (s : State) : KeepsBelow lim s s := fun _ _ => rfl

theorem KeepsBelow.trans {lim : UInt32} {s t u : State} (h1 : KeepsBelow lim s t)
    (h2 : KeepsBelow lim t u) : KeepsBelow lim s u :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem KeepsBelow.of_mem {lim : UInt32} {s t : State} (h : t.mem = s.mem) : KeepsBelow lim s t :=
  fun _ _ => by rw [h]

theorem StoreOk.congr {S : Shared} {α : Type} {st : Store α} {s t : State}
    (h : StoreOk P S st s) (hk : KeepsBelow S.limit s t) : StoreOk P S st t :=
  fun A hA => (h A hA).congr hk

theorem Outcome.mono {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32} {E : Env}
    {ctl : List Ctl} {fin : Option (List ValueType)} {endA : UInt32} {α : Type}
    {r : Continuation α} {c d : Nat} {ms : State} (h : Outcome P σ code E ctl fin endA r c ms)
    (hcd : c ≤ d) : Outcome P σ code E ctl fin endA r d ms := by
  cases r with
  | Fallthrough st' sl' =>
      obtain ⟨σ', hf, ms', hr, rest⟩ := h
      exact ⟨σ', hf, ms', hr.mono hcd, rest⟩
  | Break k st' sl' =>
      obtain ⟨t, ht, ms', hr, rest⟩ := h
      exact ⟨t, ht, ms', hr.mono hcd, rest⟩
  | Return st' vs =>
      obtain ⟨t, ht, ms', hr, rest⟩ := h
      exact ⟨t, ht, ms', hr.mono hcd, rest⟩
  | Trap _ _ => trivial
  | Invalid _ => trivial
  | OutOfFuel => trivial
  | ReturnCall _ _ _ => exact h.elim
  | Throwing _ _ _ _ => exact h.elim

/-- An outcome other than a fall-through states nothing of the types after the code or of its
end. -/
theorem Outcome.of_ne_fall {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}
    {E : Env} {ctl : List Ctl} {fin fin' : Option (List ValueType)} {endA endA' : UInt32}
    {α : Type} {r : Continuation α} {c d : Nat} {ms : State}
    (h : Outcome P σ code E ctl fin endA r c ms) (hcd : c ≤ d)
    (hr : ∀ st sl, r ≠ .Fallthrough st sl) : Outcome P σ code E ctl fin' endA' r d ms := by
  cases r with
  | Fallthrough st' sl' => exact absurd rfl (hr st' sl')
  | Break k st' sl' =>
      obtain ⟨t, ht, ms', hs, rest⟩ := h
      exact ⟨t, ht, ms', hs.mono hcd, rest⟩
  | Return st' vs =>
      obtain ⟨t, ht, ms', hs, rest⟩ := h
      exact ⟨t, ht, ms', hs.mono hcd, rest⟩
  | Trap _ _ => trivial
  | Invalid _ => trivial
  | OutOfFuel => trivial
  | ReturnCall _ _ _ => exact h.elim
  | Throwing _ _ _ _ => exact h.elim

/-! ## Slot code -/

theorem slotsOk_nil (x2 : UInt32) : SlotsOk P x2 [] := fun _ h => absurd h List.not_mem_nil

theorem slotsOk_append {x2 : UInt32} {l1 l2 : List Instr} (h1 : SlotsOk P x2 l1)
    (h2 : SlotsOk P x2 l2) : SlotsOk P x2 (l1 ++ l2) :=
  fun i hi => (List.mem_append.mp hi).elim (h1 i) (h2 i)

theorem slotsOk_lw {b o : Nat} {t : Fin 8} {rest : List Instr} {ms : State}
    (ht : t.val ≠ 1 ∧ t.val ≠ 2) (h1 : b ≤ o + 2048) (h2 : o < b + 2048)
    (hw : WordOk P (ms.base b + UInt32.ofNat o)) (hr : SlotsOk P ms.sp rest) :
    SlotsOk P ms.sp (.lw t sp (imm12 ((o : Int) - b)) :: rest) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · refine ⟨by simp [Instr.slotForm, Instr.dest, sp]; omega, fun o' ho' => ?_⟩
    simp only [Instr.slotImm, Option.some.injEq] at ho'
    rw [← ho', sp_add_spOff h1 h2]; exact hw
  · exact hr i hi

theorem slotsOk_sw {b o : Nat} {t : Fin 8} {rest : List Instr} {ms : State}
    (h1 : b ≤ o + 2048) (h2 : o < b + 2048)
    (hw : WordOk P (ms.base b + UInt32.ofNat o)) (hr : SlotsOk P ms.sp rest) :
    SlotsOk P ms.sp (swImm t sp (imm12 ((o : Int) - b)) :: rest) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · refine ⟨by simp [swImm, Instr.slotForm, Instr.dest, sp], fun o' ho' => ?_⟩
    simp only [swImm, Instr.slotImm, Option.some.injEq] at ho'
    rw [← ho', swImm_imm, sp_add_spOff h1 h2]; exact hw
  · exact hr i hi

/-- The forms of register code: the register forms that write neither x1 nor x2. -/
def Instr.opForm (i : Instr) : Bool := i.regForm && i.slotForm

theorem slotsOk_ops {x2 : UInt32} {ops : List Instr} (h : ops.all Instr.opForm = true) :
    SlotsOk P x2 ops := by
  intro i hi
  have hf := List.all_eq_true.mp h i hi
  simp only [Instr.opForm, Bool.and_eq_true] at hf
  refine ⟨hf.2, fun o ho => ?_⟩
  cases i <;> simp_all [Instr.regForm, Instr.slotImm]

theorem slotStep_op_mem {i : Instr} (h : i.regForm = true) (s : State) :
    (slotStep P σ i s).mem = s.mem := by
  cases i <;> simp_all [Instr.regForm, slotStep, exec, State.setX_mem]

theorem slotRun_ops {ops : List Instr} (h : ops.all Instr.opForm = true) (s : State) :
    (slotRun P σ ops s).mem = s.mem ∧ (slotRun P σ ops s).sp = s.sp := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i is ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hf := h.1
      simp only [Instr.opForm, Bool.and_eq_true] at hf
      obtain ⟨-, hk, -⟩ := exec_slotStep (P := P) (σ := σ) (s := s) hf.2 (fun o ho => by
        cases i <;> simp_all [Instr.regForm, Instr.slotImm])
      obtain ⟨ih1, ih2⟩ := ih h.2 (slotStep P σ i s)
      rw [slotRun_cons]
      exact ⟨ih1.trans (slotStep_op_mem hf.1 s), ih2.trans hk.sp⟩

/-- The slot code of `stPair b lo hi x`. -/
def st2 (b : Nat) (lo hi : Fin 8) (x : Nat) : List Instr :=
  [swImm lo sp (imm12 ((x : Int) - b)), swImm hi sp (imm12 (((x + 4 : Nat) : Int) - b))]

/-- The memory after the stores of two words of slot code at the offsets `x` and `x + 4`. -/
theorem slotRun_st2 (w : State) (lo hi : Fin 8) {b x : Nat} (h1 : b ≤ x + 2048)
    (h2 : x + 4 < b + 2048) :
    (slotRun P σ (st2 b lo hi x) w).mem =
      store32 (store32 w.mem (w.base b + UInt32.ofNat x) (w.x lo))
        (w.base b + UInt32.ofNat (x + 4)) (w.x hi) := by
  simp only [st2, slotRun, List.foldl, swImm, slotStep, State.x_withMem]
  rw [swImm_imm, swImm_imm, sp_add_spOff h1 (by omega)]
  have e := sp_add_spOff (b := b) (o := x + 4) (by omega) h2 w
  simp only [State.sp] at e ⊢
  rw [e]

/-! ## The outcome of a write -/

/-- The outcome of placed slot code whose memory afterwards is that of `ms` with the slot of
height `k` holding `r`, the top of the new stack `r :: vs`, where `vs` holds the values of the
heights below `k` in their slots, in one step for each instruction. -/
theorem outcome_write {E : Env} {ctl : List Ctl} {σs σ' : List ValueType} {sl : Locals}
    {ms : State} {is : List Instr} {a : UInt32} {α : Type} {st : Store α} {k : Nat}
    {vs : List Value} {r : Value} {w0 w1 : UInt32} (hinv : Inv P E σs sl ms)
    (hsr : StoreOk P E.toShared st ms) (hpc : ms.pc = a)
    (hc : CodeAt code a is) (hok : SlotsOk P ms.sp is)
    (hmem : (slotRun P σ is ms).mem =
      store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
        (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1)
    (hk : k < E.frame.height) (hb : curBase ctl ≤ k) (hvs : vs.length = k)
    (hbelow : ∀ h v, vs.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v)
    (hr : SlotRel r w0 w1) (hty : Typed σ' (r :: vs)) :
    Outcome P σ code E ctl (some σ') (after a is.length)
      (.Fallthrough st { sl with values := r :: vs }) is.length ms := by
  rw [← hpc] at hc
  obtain ⟨hr', hp, hk'⟩ := steps_slots (σ := σ) hok hc
  exact ⟨σ', rfl, _, hr', by rw [hp, hpc, after_eq], hk'.sp, hk'.trace, hk'.reads,
    keeps_write_op hinv.frame hmem hk, below_write_op hinv.frame hmem hk hb,
    Inv.write_op hinv hk'.sp hmem hk hvs hbelow hr hty,
    hsr.congr (keepsBelow_write_op hinv.frame hmem hk)⟩

/-! ## The slot code of the helpers -/

/-- The slot code of `ldPair b lo hi x`. -/
def ld2 (b : Nat) (lo hi : Fin 8) (x : Nat) : List Instr :=
  [.lw lo sp (imm12 ((x : Int) - b)), .lw hi sp (imm12 (((x + 4 : Nat) : Int) - b))]

theorem ldPair_ld2 {b : Nat} {lo hi : Fin 8} {o : Nat} {l : List Instr}
    (h : ldPair b lo hi o = .ok l) : b ≤ o + 2048 ∧ o + 4 < b + 2048 ∧ l = ld2 b lo hi o :=
  ldPair_ok h

theorem stPair_st2 {b : Nat} {lo hi : Fin 8} {o : Nat} {l : List Instr}
    (h : stPair b lo hi o = .ok l) : b ≤ o + 2048 ∧ o + 4 < b + 2048 ∧ l = st2 b lo hi o :=
  stPair_ok h

theorem State.sp_withPc (s : State) (p : UInt32) : ({ s with pc := p } : State).sp = s.sp := rfl

theorem State.base_withPc (b : Nat) (s : State) (p : UInt32) :
    ({ s with pc := p } : State).base b = s.base b := rfl

theorem State.base_setX (b : Nat) (s : State) (r : Fin 8) (v : UInt32) (h : r.val ≠ 2) :
    (s.setX r v).base b = s.base b := by
  unfold State.base; simp [State.sp_setX, h]

/-- The loads of the slot at the offset `x` from the base into x3 and x4. -/
theorem slotRun_ld34 (w : State) {b x : Nat} (h1 : b ≤ x + 2048) (h2 : x + 4 < b + 2048) :
    (slotRun P σ (ld2 b 3 4 x) w).mem = w.mem ∧ (slotRun P σ (ld2 b 3 4 x) w).sp = w.sp ∧
      (slotRun P σ (ld2 b 3 4 x) w).x 3 = load32 w.mem (w.base b + UInt32.ofNat x) ∧
      (slotRun P σ (ld2 b 3 4 x) w).x 4 = load32 w.mem (w.base b + UInt32.ofNat (x + 4)) ∧
      (slotRun P σ (ld2 b 3 4 x) w).x 5 = w.x 5 ∧ (slotRun P σ (ld2 b 3 4 x) w).x 6 = w.x 6 ∧
      (slotRun P σ (ld2 b 3 4 x) w).x 7 = w.x 7 ∧ (slotRun P σ (ld2 b 3 4 x) w).ra = w.ra := by
  have e1 := sp_add_spOff h1 (by omega) w
  have e2 := sp_add_spOff (o := x + 4) (by omega) h2 w
  rw [← e1, ← e2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The loads of the slot at the offset `x` from the base into x5 and x6. -/
theorem slotRun_ld56 (w : State) {b x : Nat} (h1 : b ≤ x + 2048) (h2 : x + 4 < b + 2048) :
    (slotRun P σ (ld2 b 5 6 x) w).mem = w.mem ∧ (slotRun P σ (ld2 b 5 6 x) w).sp = w.sp ∧
      (slotRun P σ (ld2 b 5 6 x) w).x 5 = load32 w.mem (w.base b + UInt32.ofNat x) ∧
      (slotRun P σ (ld2 b 5 6 x) w).x 6 = load32 w.mem (w.base b + UInt32.ofNat (x + 4)) ∧
      (slotRun P σ (ld2 b 5 6 x) w).x 3 = w.x 3 ∧ (slotRun P σ (ld2 b 5 6 x) w).x 4 = w.x 4 ∧
      (slotRun P σ (ld2 b 5 6 x) w).x 7 = w.x 7 ∧ (slotRun P σ (ld2 b 5 6 x) w).ra = w.ra := by
  have e1 := sp_add_spOff h1 (by omega) w
  have e2 := sp_add_spOff (o := x + 4) (by omega) h2 w
  rw [← e1, ← e2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Stacks -/

theorem getElem?_reverse_cons {β : Type} {x : β} {l : List β} {h : Nat} (hh : h < l.length) :
    (x :: l).reverse[h]? = l.reverse[h]? := by
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using hh)]

theorem getElem?_reverse_lt {β : Type} {l : List β} {h : Nat} {v : β}
    (hv : l.reverse[h]? = some v) : h < l.length := by
  have := (List.getElem?_eq_some_iff.mp hv).1
  simpa using this

/-! ## `local.get` -/

theorem gen_localGet {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {i : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.localGet i) = .ok (is, fin)) :
    ∃ t src, E.localTypes[i]? = some t ∧ E.frame.localOff i = some src ∧
      σs.length < E.frame.height ∧ E.bias ≤ src + 2048 ∧ src + 4 < E.bias + 2048 ∧
      E.bias ≤ E.frame.opAt σs.length + 2048 ∧ E.frame.opAt σs.length + 4 < E.bias + 2048 ∧
      is = ld2 E.bias 3 4 src ++ st2 E.bias 3 4 (E.frame.opAt σs.length) ∧
      fin = some (t :: σs) := by
  unfold genInstr at hg
  split at hg
  · rename_i t ht
    simp only [except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨src, hsrc, dst, hdst, c, hc, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hdst
    obtain ⟨l1, l2, hl1, hl2, rfl⟩ := copySlot_ok hc
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := stPair_st2 hl2
    exact ⟨t, src, ht, Env.loc_ok hsrc, hlt, h0, h1, h2, h3, rfl, rfl⟩
  · exact absurd hg except_throw_ok

theorem sim_localGet (F i : Nat) : InstrSim P σ code F (.localGet i) := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨t, src, ht, hsrc, hlt, h0, h1, h2, h3, rfl, rfl⟩ := gen_localGet hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hil : i < (sl.params ++ sl.locals).length := by
        rw [hinv.count]; exact (List.getElem?_eq_some_iff.mp ht).1
      obtain ⟨v, hv⟩ : ∃ v, (sl.params ++ sl.locals)[i]? = some v :=
        ⟨_, List.getElem?_eq_getElem hil⟩
      simp only [execOne.eq_def, ProofKit.Locals.get_append, hv]
      have hh := hinv.len
      obtain ⟨hs8, hsb, -, -⟩ := Frame.localOff_bounds hsrc
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hok : SlotsOk P ms.sp (ld2 E.bias 3 4 src ++ st2 E.bias 3 4 (E.frame.opAt σs.length)) :=
        slotsOk_lw (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw h2 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (by omega) h3 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _))))
      obtain ⟨hm, hsp, hx3, hx4, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
      have hbase : (slotRun P σ (ld2 E.bias 3 4 src) ms).base E.bias = ms.base E.bias := by
        unfold State.base; rw [hsp]
      have hval := hinv.locals i v src hv hsrc
      unfold ValAt at hval
      refine (outcome_write (w0 := load32 ms.mem (ms.base E.bias + UInt32.ofNat src))
        (w1 := load32 ms.mem (ms.base E.bias + UInt32.ofNat (src + 4))) hinv hsr hpc hcode hok
        ?_ hlt hb (by rw [hh]) hinv.stack hval
        (Typed.cons (hinv.ltypes i v t src hv ht hsrc) hinv.types)).mono
        (le_costOne_plain rfl rfl)
      rw [slotRun_append, slotRun_st2 _ _ _ h2 h3, hm, hbase, hx3, hx4]

/-! ## `local.set` and `local.tee` -/

theorem gen_localSet {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {i : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.localSet i) = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ σs.head? = E.localTypes[i]? ∧
      σs.length - 1 < E.frame.height ∧ ∃ dst, E.frame.localOff i = some dst ∧
        E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
        E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧ E.bias ≤ dst + 2048 ∧
        dst + 4 < E.bias + 2048 ∧
        is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst ∧
        fin = some σs.tail := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ E.localTypes[i]?
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨src, hsrc, dst, hdst, c, hcp, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hsrc
    obtain ⟨l1, l2, hl1, hl2, rfl⟩ := copySlot_ok hcp
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := stPair_st2 hl2
    simp only [not_or, Ne, Decidable.not_not] at hc
    exact ⟨by omega, hc.2, hlt, dst, Env.loc_ok hdst, h0, h1, h2, h3, rfl, rfl⟩

theorem gen_localTee {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {i : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.localTee i) = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ σs.head? = E.localTypes[i]? ∧
      σs.length - 1 < E.frame.height ∧ ∃ dst, E.frame.localOff i = some dst ∧
        E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
        E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧ E.bias ≤ dst + 2048 ∧
        dst + 4 < E.bias + 2048 ∧
        is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst ∧
        fin = some σs := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ E.localTypes[i]?
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨src, hsrc, dst, hdst, c, hcp, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hsrc
    obtain ⟨l1, l2, hl1, hl2, rfl⟩ := copySlot_ok hcp
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := stPair_st2 hl2
    simp only [not_or, Ne, Decidable.not_not] at hc
    exact ⟨by omega, hc.2, hlt, dst, Env.loc_ok hdst, h0, h1, h2, h3, rfl, rfl⟩

/-- The top `v` of a related stack whose type is that of local `i`: its slot holds it, local `i`
exists, and `v` has the local's type. -/
theorem Inv.local_top {E : Env} {σs : List ValueType} {sl : Locals} {ms : State} {i : Nat}
    (hinv : Inv P E σs sl ms) (h1 : 1 ≤ σs.length) (hhead : σs.head? = E.localTypes[i]?) :
    ∃ v vs, sl.values = v :: vs ∧ i < (sl.params ++ sl.locals).length ∧
      ValAt E.bias ms (E.frame.opAt (σs.length - 1)) v ∧
      ∀ ty, E.localTypes[i]? = some ty → HasType ty v := by
  have hh := hinv.len
  obtain ⟨v, vs, hv⟩ : ∃ v vs, sl.values = v :: vs := by
    cases hvs : sl.values with
    | nil => rw [hvs] at hh; simp at hh; omega
    | cons v vs => exact ⟨v, vs, rfl⟩
  obtain ⟨t, hti⟩ : ∃ t, E.localTypes[i]? = some t := by
    rw [← hhead]
    cases σs with
    | nil => simp at h1
    | cons t _ => exact ⟨t, rfl⟩
  have hil : i < (sl.params ++ sl.locals).length := by
    rw [hinv.count]; exact (List.getElem?_eq_some_iff.mp hti).1
  have hvl : vs.length = σs.length - 1 := by rw [hv] at hh; simp at hh; omega
  have htop := hinv.stack vs.length v (by
    rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
      Nat.sub_self, List.getElem?_cons_zero])
  rw [hvl] at htop
  have hty := hinv.types
  rw [hv] at hty
  refine ⟨v, vs, hv, hil, htop, fun ty hty' => ?_⟩
  rw [hti, Option.some.injEq] at hty'
  subst hty'
  exact hty.head_cons (hhead.trans hti)

/-- The outcome of the copy of the top `v` of the stack into the slot `dst` of local `i`, which
`local.set` and `local.tee` perform, when Talos's locals `s'` hold `v` in local `i` and the stack
`vs`, whose values lie in the slots that they had, in one step for each instruction. -/
theorem outcome_local {E : Env} {ctl : List Ctl} {σs σ' : List ValueType} {sl s' : Locals}
    {ms : State} {a : UInt32} {α : Type} {st : Store α} {i dst : Nat} {v : Value}
    {vs : List Value} (hinv : Inv P E σs sl ms) (hsr : StoreOk P E.toShared st ms)
    (hpc : ms.pc = a)
    (hcode : CodeAt code a (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst))
    (h0 : E.bias ≤ E.frame.opAt (σs.length - 1) + 2048)
    (h1 : E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048) (h2 : E.bias ≤ dst + 2048)
    (h3 : dst + 4 < E.bias + 2048) (hlt : σs.length - 1 < E.frame.height)
    (hb : curBase ctl ≤ E.frame.height) (hdst : E.frame.localOff i = some dst)
    (htop : ValAt E.bias ms (E.frame.opAt (σs.length - 1)) v)
    (hil : i < (sl.params ++ sl.locals).length)
    (hs' : s'.params ++ s'.locals = (sl.params ++ sl.locals).set i v)
    (htv : ∀ ty, E.localTypes[i]? = some ty → HasType ty v)
    (hsuf : ∀ (h : Nat) (u : Value), vs.reverse[h]? = some u → sl.values.reverse[h]? = some u)
    (hlen : vs.length ≤ sl.values.length) (hty : Typed σ' vs) :
    Outcome P σ code E ctl (some σ')
      (after a (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst).length)
      (.Fallthrough st { s' with values := vs })
      (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst).length ms := by
  obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
  obtain ⟨hd8, hdb, -, -⟩ := Frame.localOff_bounds hdst
  have hok : SlotsOk P ms.sp
      (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst) :=
    slotsOk_lw (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
      (slotsOk_lw (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
      (slotsOk_sw h2 (by omega) (hinv.frame.word (by omega) (by omega))
      (slotsOk_sw (by omega) h3 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _))))
  rw [← hpc] at hcode
  obtain ⟨hr', hp, hk'⟩ := steps_slots (σ := σ) hok hcode
  obtain ⟨hm, hsp, hx3, hx4, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
  have hbase : (slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1))) ms).base E.bias =
      ms.base E.bias := by
    unfold State.base; rw [hsp]
  have hmem : (slotRun P σ
      (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ st2 E.bias 3 4 dst) ms).mem =
      store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat dst)
        (load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1)))))
        (ms.base E.bias + UInt32.ofNat (dst + 4))
        (load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1) + 4))) := by
    rw [slotRun_append, slotRun_st2 _ _ _ h2 h3, hm, hbase, hx3, hx4]
  obtain ⟨hk, hbl⟩ := keeps_write_local (b := curBase ctl) hinv.frame hmem hdst hb
  exact ⟨σ', rfl, _, hr', by rw [hp, hpc, after_eq], hk'.sp, hk'.trace, hk'.reads, hk, hbl,
    Inv.write_local hinv hk'.sp hmem hdst hsuf hlen hil hs' htop htv hty,
    hsr.congr (keepsBelow_write_local hinv.frame hmem hdst)⟩

theorem sim_localSet (F i : Nat) : InstrSim P σ code F (.localSet i) := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, hhead, hlt, dst, hdst, h0, h1, h2, h3, rfl, rfl⟩ := gen_localSet hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      obtain ⟨v, vs, hv, hil, htop, htv⟩ := hinv.local_top (by omega) hhead
      obtain ⟨s', hs', hpl, -⟩ := ProofKit.Locals.set?_append sl i v hil
      simp only [execOne.eq_def, hv, hs']
      have hty := hinv.types
      rw [hv] at hty
      exact (outcome_local (vs := vs) hinv hsr hpc hcode h0 h1 h2 h3 hlt (by omega) hdst htop
        hil hpl htv
        (fun h u hu => by rw [hv, getElem?_reverse_cons (getElem?_reverse_lt hu)]; exact hu)
        (by rw [hv]; simp) hty.tail).mono (le_costOne_plain rfl rfl)

theorem sim_localTee (F i : Nat) : InstrSim P σ code F (.localTee i) := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, hhead, hlt, dst, hdst, h0, h1, h2, h3, rfl, rfl⟩ := gen_localTee hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      obtain ⟨v, vs, hv, hil, htop, htv⟩ := hinv.local_top (by omega) hhead
      obtain ⟨s', hs', hpl, hvals⟩ := ProofKit.Locals.set?_append sl i v hil
      simp only [execOne.eq_def, hv, hs']
      have h := outcome_local (σ := σ) (ctl := ctl) (st := st) (s' := s') (vs := sl.values) hinv
        hsr hpc hcode h0 h1 h2 h3 hlt (by omega) hdst htop hil hpl htv (fun _ _ h => h)
        (Nat.le_refl _) hinv.types
      rw [← hvals] at h
      exact h.mono (le_costOne_plain rfl rfl)

/-! ## Constants -/

theorem field_lt {n x : Nat} (h : x < n) (h0 : 0 < n) : (field n x h0).val = x := by
  show x % n = x
  exact Nat.mod_eq_of_lt h

/-- A 12-bit field of a value from -2048 to 2047, sign-extended, is the value. -/
theorem sext_imm12 {v : Int} (h1 : -2048 ≤ v) (h2 : v ≤ 2047) :
    sext 12 (imm12 v).val = UInt32.ofInt v := by
  have e : (imm12 v).val = (v % 4096).toNat % 4096 := rfl
  unfold sext
  rw [e]
  apply UInt32.toNat_inj.mp
  rw [toNat_ofInt32]
  split
  · rename_i h
    rw [UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega
  · rename_i h
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    simp only [Nat.reducePow, Nat.reduceSub] at h ⊢
    omega

theorem splitWord_hi (w : Nat) : (splitWord w).1 < 1048576 := by
  unfold splitWord; exact Nat.mod_lt _ (by decide)

theorem splitWord_lo (w : Nat) : -2048 ≤ (splitWord w).2 ∧ (splitWord w).2 ≤ 2047 := by
  unfold splitWord; dsimp only; split <;> omega

/-- The upper and lower parts of a word build the word. -/
theorem splitWord_sum {w : Nat} (hw : w < 4294967296) :
    UInt32.ofNat ((splitWord w).1 * 4096) + UInt32.ofInt (splitWord w).2 = UInt32.ofNat w := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', toNat_ofInt32]
  unfold splitWord
  dsimp only
  simp only [Nat.reducePow]
  split <;> omega

theorem slotRun_addi (d r : Fin 8) (imm : Fin 4096) (s : State) :
    slotRun P σ [.addi d r imm] s = { s.setX d (s.x r + sext 12 imm.val) with pc := s.pc + 4 } :=
  rfl

theorem slotRun_lui (d : Fin 8) (imm : Fin 1048576) (s : State) :
    slotRun P σ [.lui d imm] s = { s.setX d (UInt32.ofNat (imm.val * 4096)) with pc := s.pc + 4 } :=
  rfl

theorem movConst_ops (d : Fin 8) (hd : d.val ≠ 1 ∧ d.val ≠ 2) (w : Nat) :
    (movConst d w).all Instr.opForm = true := by
  unfold movConst liWord
  split
  · rfl
  · split
    · simp [Instr.opForm, Instr.regForm, Instr.slotForm, Instr.dest]; omega
    · split
      · simp [Instr.opForm, Instr.regForm, Instr.slotForm, Instr.dest]; omega
      · simp [Instr.opForm, Instr.regForm, Instr.slotForm, Instr.dest]; omega

/-- `movConst d w` sets register `constReg d w`, x0 for 0 and `d` otherwise, to `w` and keeps every
other register. -/
theorem slotRun_movConst (d : Fin 8) (hd : d.val ≠ 0) {w : Nat} (hw : w < 4294967296)
    (s : State) :
    (slotRun P σ (movConst d w) s).x (constReg d w) = UInt32.ofNat w ∧
      ∀ e : Fin 8, e ≠ d → (slotRun P σ (movConst d w) s).x e = s.x e := by
  have hhi := splitWord_hi w
  have hlo := splitWord_lo w
  have hsum := splitWord_sum hw
  unfold movConst constReg liWord
  by_cases h0 : w = 0
  · subst h0; exact ⟨rfl, fun _ _ => rfl⟩
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (splitWord w).1 = 0
    · simp only [h1, ↓reduceIte]
      rw [slotRun_addi]
      refine ⟨?_, fun e he => ?_⟩
      · rw [State.x_withPc, State.x_setX_same _ _ _ hd, State.x_zero, UInt32.zero_add,
          sext_imm12 hlo.1 hlo.2, ← hsum, h1, Nat.zero_mul]
        exact (UInt32.zero_add _).symm
      · rw [State.x_withPc, State.x_setX_ne _ _ he]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (splitWord w).2 = 0
      · simp only [h2, ↓reduceIte]
        rw [slotRun_lui]
        refine ⟨?_, fun e he => ?_⟩
        · rw [State.x_withPc, State.x_setX_same _ _ _ hd, field_lt hhi, ← hsum, h2]
          exact (UInt32.add_zero _).symm
        · rw [State.x_withPc, State.x_setX_ne _ _ he]
      · simp only [h2, ↓reduceIte]
        rw [slotRun_cons, show slotStep P σ (.lui d (field 1048576 (splitWord w).1)) s =
          slotRun P σ [.lui d (field 1048576 (splitWord w).1)] s from rfl, slotRun_lui,
          slotRun_addi]
        refine ⟨?_, fun e he => ?_⟩
        · rw [State.x_withPc, State.x_setX_same _ _ _ hd, State.x_withPc,
            State.x_setX_same _ _ _ hd, field_lt hhi, sext_imm12 hlo.1 hlo.2, hsum]
        · rw [State.x_withPc, State.x_setX_ne _ _ he, State.x_withPc, State.x_setX_ne _ _ he]

theorem movConst_length (d : Fin 8) (w : Nat) : (movConst d w).length = wordSize w := by
  unfold movConst wordSize liWord
  split
  · rfl
  · split
    · simp_all
    · split <;> simp_all

theorem toNat_hi64 (x : UInt64) : (x >>> 32).toUInt32.toNat = x.toNat / 4294967296 := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have := x.toNat_lt_size
  simp only [UInt64.size, Nat.reducePow] at this ⊢
  rw [show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem toUInt32_ofNat_lo (v : UInt64) : UInt32.ofNat (v.toNat % 4294967296) = v.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32]
  simp only [Nat.reducePow, Nat.mod_mod]

theorem toUInt32_ofNat_hi (v : UInt64) :
    UInt32.ofNat (v.toNat / 4294967296) = (v >>> 32).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', toNat_hi64]
  have := v.toNat_lt_size
  simp only [UInt64.size, Nat.reducePow] at this ⊢
  omega

theorem constReg_ne4 (w : Nat) : constReg 3 w ≠ 4 := by
  unfold constReg; split <;> decide

theorem gen_const {E : Env} {σs : List ValueType} {v : UInt64} {t : ValueType}
    {is : List Instr} {fin : Option (List ValueType)} (hg : genConst E σs v t = .ok (is, fin)) :
    σs.length < E.frame.height ∧ E.bias ≤ E.frame.opAt σs.length + 2048 ∧
      E.frame.opAt σs.length + 4 < E.bias + 2048 ∧
      is = movConst 3 (v.toNat % 4294967296) ++ movConst 4 (v.toNat / 4294967296) ++
        st2 E.bias (constReg 3 (v.toNat % 4294967296)) (constReg 4 (v.toNat / 4294967296))
          (E.frame.opAt σs.length) ∧
      fin = some (t :: σs) := by
  unfold genConst at hg
  simp only [except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
  obtain ⟨dst, hdst, c, hc, rfl, rfl⟩ := hg
  obtain ⟨hlt, rfl⟩ := Env.op_ok hdst
  unfold constCode at hc
  simp only [except_bind_ok, except_pure_ok] at hc
  obtain ⟨l, hl, rfl⟩ := hc
  obtain ⟨h0, h1, rfl⟩ := stPair_st2 hl
  exact ⟨hlt, h0, h1, rfl, rfl⟩

/-- The simulation of a form that the generator compiles with `genConst`: the words of `v` built
in x3 and x4 and stored into the slot of the new top, when Talos pushes `r`, a value of the type
`t` whose slot holds the words of `v`.  The form costs the instructions of its code. -/
theorem sim_genConst {inst : Instruction} {v : UInt64} {t : ValueType} {r : Value}
    (hgen : ∀ E ctl σs a, genInstr E ctl σs a inst = genConst E σs v t)
    (hfall : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals),
      execOne (f + 1) m st sl inst = .Fallthrough st { sl with values := r :: sl.values })
    (hr : SlotRel r v.toUInt32 (v >>> 32).toUInt32) (ht : HasType t r)
    (hplain : plainForm inst = true)
    (hcost : ∀ ar, constSize v + 2 = (instrSize (fun _ => none) ar 0 inst).1) (F : Nat) :
    InstrSim P σ code F inst := by
  intro E ctl σs a is fin hg hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  rw [hgen] at hg
  obtain ⟨hlt, h0, h1, rfl, rfl⟩ := gen_const hg
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      rw [hfall f m st sl]
      have hh := hinv.len
      have hv := v.toNat_lt_size
      simp only [UInt64.size] at hv
      obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
      have hops : (movConst 3 (v.toNat % 4294967296) ++ movConst 4 (v.toNat / 4294967296)).all
          Instr.opForm = true := by
        rw [List.all_append, movConst_ops 3 (by decide), movConst_ops 4 (by decide)]; rfl
      have hok : SlotsOk P ms.sp (movConst 3 (v.toNat % 4294967296) ++
          movConst 4 (v.toNat / 4294967296) ++
          st2 E.bias (constReg 3 (v.toNat % 4294967296)) (constReg 4 (v.toNat / 4294967296))
            (E.frame.opAt σs.length)) :=
        slotsOk_append (slotsOk_ops hops)
          (slotsOk_sw h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (by omega) h1 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _)))
      obtain ⟨hm, hsp⟩ := slotRun_ops (P := P) (σ := σ) hops ms
      have e0 := slotRun_movConst (P := P) (σ := σ) 3 (by decide)
        (w := v.toNat % 4294967296) (by omega) ms
      have e1 := slotRun_movConst (P := P) (σ := σ) 4 (by decide) (w := v.toNat / 4294967296)
        (by omega) (slotRun P σ (movConst 3 (v.toNat % 4294967296)) ms)
      have hbase : (slotRun P σ (movConst 3 (v.toNat % 4294967296) ++
          movConst 4 (v.toNat / 4294967296)) ms).base E.bias = ms.base E.bias := by
        unfold State.base; rw [hsp]
      refine Outcome.mono (outcome_write (w0 := UInt32.ofNat (v.toNat % 4294967296))
        (w1 := UInt32.ofNat (v.toNat / 4294967296)) hinv hsr hpc hcode hok ?_ hlt hb (by rw [hh])
        hinv.stack ?_ (Typed.cons ht hinv.types)) (le_costOne_plain hplain ?_)
      · rw [slotRun_append, slotRun_st2 _ _ _ h0 h1, hm, hbase, slotRun_append,
          e1.2 _ (constReg_ne4 _), e0.1, e1.1]
      · rw [toUInt32_ofNat_lo, toUInt32_ofNat_hi]
        exact hr
      · rw [← hcost]
        simp [movConst_length, constSize, st2]
        omega

theorem sim_constI64 (F : Nat) (v : UInt64) : InstrSim P σ code F (.constI64 v) :=
  sim_genConst (t := .i64) (r := .i64 v) (fun _ _ _ _ => rfl)
    (fun f α m st sl => by simp only [execOne.eq_def]) ⟨rfl, rfl⟩ trivial rfl (fun _ => rfl) F

/-- The words of an `i32` widened to 64 bits: the `i32` and 0. -/
theorem slotRel_toUInt64 (v : UInt32) :
    SlotRel (.i32 v) v.toUInt64.toUInt32 (v.toUInt64 >>> 32).toUInt32 := by
  refine ⟨UInt32.toUInt32_toUInt64 v, ?_⟩
  apply UInt32.toNat_inj.mp
  rw [toNat_hi64, UInt32.toNat_toUInt64, Nat.div_eq_of_lt (toNat_lt32 v)]
  rfl

theorem sim_const (F : Nat) (v : UInt32) : InstrSim P σ code F (.const v) :=
  sim_genConst (t := .i32) (r := .i32 v) (fun _ _ _ _ => rfl)
    (fun f α m st sl => by simp only [execOne.eq_def]) (slotRel_toUInt64 v) trivial rfl
    (fun _ => rfl) F

/-! ## `unreachable` -/

/-- `unreachable` traps in Talos, whose outcome gives no claim. -/
theorem sim_unreachable (F : Nat) : InstrSim P σ code F .unreachable := by
  intro E ctl σs a is fin _ _ _ _ _ _ α m st sl ms _ _ _ _ need D _ _ _
  cases F <;> simp only [execOne.eq_def, Outcome]

/-! ## Operations on the two values on top -/

theorem gen_bin {E : Env} {ctl : List Ctl} {σs : List ValueType} {ops : List Instr}
    {res : Fin 8 × Fin 8} {t : ValueType} {is : List Instr} {fin : Option (List ValueType)}
    (hg : genBin E ctl σs ops res t = .ok (is, fin)) :
    curBase ctl + 2 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 2) + 2048 ∧
      E.frame.opAt (σs.length - 2) + 4 < E.bias + 2048 ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
        ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ ops ++
        st2 E.bias res.1 res.2 (E.frame.opAt (σs.length - 2)) ∧
      fin = some (t :: σs.drop 2) := by
  unfold genBin at hg
  by_cases hc : σs.length < curBase ctl + 2
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, y, hy, l1, hl1, l2, hl2, l3, hl3, rfl, rfl⟩ := hg
    obtain ⟨-, rfl⟩ := Env.op_ok hx
    obtain ⟨hlt, rfl⟩ := Env.op_ok hy
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := ldPair_ld2 hl2
    obtain ⟨-, -, rfl⟩ := stPair_st2 hl3
    exact ⟨by omega, hlt, h0, h1, h2, h3, rfl, rfl⟩

theorem stack_top2 {vs : List Value} {x y : Value} :
    (y :: x :: vs).reverse[vs.length]? = some x ∧
      (y :: x :: vs).reverse[vs.length + 1]? = some y := by
  simp [List.reverse_cons]

/-- The words of the two `i64`s on top of a related stack. -/
theorem Inv.top2 {E : Env} {σs : List ValueType} {sl : Locals} {ms : State} {b a : UInt64}
    {vs : List Value} (hinv : Inv P E σs sl ms) (hv : sl.values = .i64 b :: .i64 a :: vs) :
    vs.length = σs.length - 2 ∧ 2 ≤ σs.length ∧
      load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 2))) =
        a.toUInt32 ∧
      load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 2) + 4)) =
        (a >>> 32).toUInt32 ∧
      load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1))) =
        b.toUInt32 ∧
      load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1) + 4)) =
        (b >>> 32).toUInt32 := by
  have hh := hinv.len
  have hvl : vs.length = σs.length - 2 := by rw [hv] at hh; simp at hh; omega
  have h2 : 2 ≤ σs.length := by rw [hv] at hh; simp at hh; omega
  have hst := hinv.stack
  rw [hv] at hst
  have ha := hst vs.length (.i64 a) stack_top2.1
  have hbv := hst (vs.length + 1) (.i64 b) stack_top2.2
  rw [hvl] at ha
  rw [show vs.length + 1 = σs.length - 1 by omega] at hbv
  exact ⟨hvl, h2, ha.1, ha.2, hbv.1, hbv.2⟩

/-- The simulation of a form that the generator compiles with `genBin`: the loads of the value
below the top into x3:x4 and of the top into x5:x6, the register code `ops`, and the store of the
pair `res`, when Talos replaces the two `i64`s on top by `op a b` for the lower `a` and the top
`b` and `ops` computes the words of `op a b`.  The form costs the instructions of its code. -/
theorem sim_binary {inst : Instruction} {ops : List Instr} {res : Fin 8 × Fin 8} {t : ValueType}
    {op : UInt64 → UInt64 → Value}
    (hgen : ∀ E ctl σs a, genInstr E ctl σs a inst = genBin E ctl σs ops res t)
    (hops : ops.all Instr.opForm = true)
    (hfall : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals) (b a : UInt64)
      (vs : List Value), sl.values = .i64 b :: .i64 a :: vs →
      execOne (f + 1) m st sl inst = .Fallthrough st { sl with values := op a b :: vs })
    (hinvalid : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals),
      (∀ b a vs, sl.values ≠ .i64 b :: .i64 a :: vs) →
      ∃ msg, execOne (f + 1) m st sl inst = .Invalid msg)
    (hval : ∀ (u : State) (a b : UInt64), u.x 3 = a.toUInt32 → u.x 4 = (a >>> 32).toUInt32 →
      u.x 5 = b.toUInt32 → u.x 6 = (b >>> 32).toUInt32 →
      SlotRel (op a b) ((slotRun P σ ops u).x res.1) ((slotRun P σ ops u).x res.2))
    (htype : ∀ a b, HasType t (op a b)) (hplain : plainForm inst = true)
    (hcost : ∀ ar, ops.length + 6 = (instrSize (fun _ => none) ar 0 inst).1) (F : Nat) :
    InstrSim P σ code F inst := by
  intro E ctl σs a is fin hg hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  rw [hgen] at hg
  obtain ⟨hb2, hlt, h0, h1, h2, h3, rfl, rfl⟩ := gen_bin hg
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      by_cases hshape : ∃ b a vs, sl.values = .i64 b :: .i64 a :: vs
      · obtain ⟨b, a', vs, hv⟩ := hshape
        rw [hfall f m st sl b a' vs hv]
        obtain ⟨hvl, -, ha0, ha1, hb0, hb1⟩ := hinv.top2 hv
        obtain ⟨hk8, hklr, -⟩ := E.frame.opAt_bounds (k := σs.length - 2) (by omega)
        obtain ⟨hj8, hjlr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hst := hinv.stack
        rw [hv] at hst
        have hok := slotsOk_append (slotsOk_append (slotsOk_append
          (slotsOk_lw (t := 3) (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 4) (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
          (slotsOk_lw (P := P) (t := 5) (by decide) h2 (by omega)
            (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 6) (by decide) (by omega) h3 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))) (slotsOk_ops hops))
          (slotsOk_sw (t := res.1) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_sw (t := res.2) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
        obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
        generalize hu1 : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2))) ms = u1
          at m1 s1 x31 x41
        obtain ⟨m2, s2, x52, x62, x32, x42, -⟩ := slotRun_ld56 (P := P) (σ := σ) u1 h2 h3
        generalize hu2 : slotRun P σ (ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1))) u1 = u2
          at m2 s2 x52 x62 x32 x42
        obtain ⟨m3, s3⟩ := slotRun_ops (P := P) (σ := σ) hops u2
        have hb1' : u1.base E.bias = ms.base E.bias := by unfold State.base; rw [s1]
        have hb3 : (slotRun P σ ops u2).base E.bias = ms.base E.bias := by
          unfold State.base; rw [s3, s2, s1]
        have hval' := hval u2 a' b (by rw [x32, x31, ha0]) (by rw [x42, x41, ha1])
          (by rw [x52, hb1', m1, hb0]) (by rw [x62, hb1', m1, hb1])
        refine Outcome.mono (outcome_write (w0 := (slotRun P σ ops u2).x res.1)
          (w1 := (slotRun P σ ops u2).x res.2) hinv hsr hpc hcode hok ?_ (by omega) (by omega)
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

/-- Talos's `Invalid` for an operand stack whose shape the form does not accept. -/
macro "invalid_tac" : tactic =>
  `(tactic| (
    intro f α m st sl hn
    simp only [execOne.eq_def]
    first
    | (split
       · rename_i b a vs hv
         exact absurd hv (hn b a vs)
       · exact ⟨_, rfl⟩)
    | exact ⟨_, rfl⟩))

/-! ## `extendUI32` -/

theorem extend_slot {x lo hi : UInt32} (h : SlotRel (.i32 x) lo hi) :
    SlotRel (.i64 (UInt64.ofNat x.toNat)) lo hi := by
  obtain ⟨rfl, rfl⟩ := h
  have hx := toNat_lt32 lo
  constructor <;> apply UInt32.toNat_inj.mp
  · rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  · rw [toNat_hi64, UInt64.toNat_ofNat']
    simp only [Nat.reducePow, show (0 : UInt32).toNat = 0 from rfl]
    omega

theorem gen_extendUI32 {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .extendUI32 = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ is = [] ∧ fin = some (.i64 :: σs.tail) := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ some .i32
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨by omega, rfl, rfl⟩

theorem sim_extendUI32 (F : Nat) : InstrSim P σ code F .extendUI32 := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, rfl, rfl⟩ := gen_extendUI32 hgen
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      have hh := hinv.len
      by_cases hshape : ∃ x vs, sl.values = .i32 x :: vs
      · obtain ⟨x, vs, hv⟩ := hshape
        simp only [execOne.eq_def, hv]
        have hvl : vs.length = σs.length - 1 := by rw [hv] at hh; simp at hh; omega
        refine ⟨_, rfl, ms, (Steps.refl _).mono (Nat.zero_le _), by rw [hpc, after_eq]; simp, rfl,
          rfl, rfl,
          BodyKeeps.refl _ _ _, Below.refl _ _ _ _,
          ⟨by have h := hinv.height; rw [hv] at h; simpa using h, fun h v hv' => ?_,
            hinv.count, hinv.locals, hinv.ltypes, hinv.frame, ?_⟩, hsr⟩
        · simp only [List.reverse_cons] at hv'
          by_cases hl : h < vs.length
          · rw [List.getElem?_append_left (by simpa using hl)] at hv'
            exact hinv.stack h v (by
              rw [hv, List.reverse_cons, List.getElem?_append_left (by simpa using hl)]
              exact hv')
          · rw [List.getElem?_append_right (by simp; omega)] at hv'
            simp only [List.length_reverse] at hv'
            by_cases he : h = vs.length
            · subst he
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hv'
              subst hv'
              exact extend_slot (hinv.stack vs.length (.i32 x) (by
                rw [hv, List.reverse_cons, List.getElem?_append_right (by simp),
                  List.length_reverse, Nat.sub_self, List.getElem?_cons_zero]))
            · rw [List.getElem?_eq_none (by simp; omega)] at hv'
              cases hv'
        · have := hinv.types.tail
          rw [hv] at this
          exact Typed.cons trivial this
      · simp only [execOne.eq_def]
        split
        · rename_i x vs hv
          exact absurd ⟨x, vs, hv⟩ hshape
        · trivial

/-! ## `wrapI64` -/

theorem gen_wrapI64 {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .wrapI64 = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 4 + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      is = [swImm 0 sp (imm12 (((E.frame.opAt (σs.length - 1) + 4 : Nat) : Int) - E.bias))] ∧
      fin = some (.i32 :: σs.tail) := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, c, hcc, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨h1, h2, rfl⟩ := spOff_ok hcc
    exact ⟨by omega, hlt, h1, h2, rfl, rfl⟩

theorem sim_wrapI64 (F : Nat) : InstrSim P σ code F .wrapI64 := by
  intro E ctl σs a is fin hgen hcode _ _ hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  obtain ⟨hb1, hlt, h1, h2, rfl, rfl⟩ := gen_wrapI64 hgen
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
        obtain ⟨hx0, -⟩ := htop
        obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hok : SlotsOk P ms.sp
            [swImm 0 sp (imm12 (((E.frame.opAt (σs.length - 1) + 4 : Nat) : Int) - E.bias))] :=
          slotsOk_sw h1 h2 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _)
        refine Outcome.mono (outcome_write
          (w0 := load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1))))
          (w1 := 0) hinv hsr hpc hcode hok ?_ hlt (by omega) hvl (fun h v hv' => ?_) ?_
          (Typed.cons trivial ?_)) (le_costOne_plain rfl rfl)
        · rw [store32_load32]
          simp only [slotRun, List.foldl, swImm, slotStep, swImm_imm, sp_add_spOff h1 h2,
            State.x_zero]
        · have hl := getElem?_reverse_lt hv'
          exact hinv.stack h v (by rw [hv, getElem?_reverse_cons hl]; exact hv')
        · refine ⟨?_, rfl⟩
          rw [hx0]
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt32.toNat_ofNat']
          simp only [Nat.reducePow, Nat.mod_mod]
        · have := hinv.types.tail
          rw [hv] at this
          exact this
      · simp only [execOne.eq_def]
        split
        · rename_i x vs hv
          exact absurd ⟨x, vs, hv⟩ hshape
        · trivial

end LeanExe.RV32
