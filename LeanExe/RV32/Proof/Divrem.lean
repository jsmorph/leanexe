module

public import LeanExe.RV32.Proof.Area
public import LeanExe.RV32.Proof.Ops

@[expose] public section

/-!
The simulation of `divUI64` and `remUI64`, after `sim_divrem` of `LeanExe/M7/Proof/Branch.lean`.
The code loads the dividend into x3:x4 and the divisor into x5:x6, sets x7 to the `OR` of the
divisor's words, and branches with `BNE x7, x0` over the `JAL x0` to the stub of a division by
zero, so a nonzero divisor reaches the `JAL x1` to `udivmod64`.  `udivmod64_spec` gives the return
with the quotient in x3:x4 and the remainder in x5:x6, and the code stores the pair of the result.
`udivmod64` changes the 16 bytes below the frame's base, which lie above the stack's limit and
below every slot, so `outcome_store_below` derives the outcome from a memory that agrees with the
stores of the result outside those 16 bytes.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- Two stores read through to memories that agree at the byte. -/
theorem store2_congr {m1 m2 : UInt32 → UInt8} {x y w0 w1 c : UInt32} (h : m1 c = m2 c) :
    store32 (store32 m1 x w0) y w1 c = store32 (store32 m2 x w0) y w1 c := by
  unfold store32
  split
  · rfl
  · split
    · rfl
    · exact h

/-- The outcome when the model reaches `z` from `ms`, in at most `c` steps, at the end of an
instruction's code, with x2, the device trace, and the read count unchanged, and `z`'s memory that
of `ms` with the slot of height `k` holding `r`, the top of the new stack `r :: vs`, at every byte
outside the 16 bytes below the frame's base. -/
theorem outcome_store_below {E : Env} {ctl : List Ctl} {σs σ' : List ValueType} {sl : Locals}
    {ms z : State} {endA : UInt32} {α : Type} {st : Store α} {k c : Nat} {vs : List Value}
    {r : Value} {w0 w1 : UInt32} (hinv : Inv P E σs sl ms) (hsr : StoreOk P E.toShared st ms)
    (hr' : Steps P σ code c ms z)
    (hp : z.pc = endA) (hsp : z.sp = ms.sp) (htr : z.trace = ms.trace) (hrd : z.reads = ms.reads)
    (hmem : ∀ a : UInt32, a.toNat < (ms.base E.bias).toNat - 16 ∨
      (ms.base E.bias).toNat ≤ a.toNat →
      z.mem a = store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
        (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1 a)
    (hk : k < E.frame.height) (hb : curBase ctl ≤ k) (hvs : vs.length = k)
    (hbelow : ∀ h v, vs.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v)
    (hr : SlotRel r w0 w1) (hty : Typed σ' (r :: vs)) :
    Outcome P σ code E ctl (some σ') endA (.Fallthrough st { sl with values := r :: vs }) c
      ms := by
  have hl := hinv.frame.limit
  simp only [divFrame] at hl
  have hlim := toNat_lt32 E.limit
  generalize hM : store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
    (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1 = M at hmem
  generalize hz' : ({ z with mem := M } : State) = z'
  have hm' : z'.mem = store32 (store32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt k)) w0)
      (ms.base E.bias + UInt32.ofNat (E.frame.opAt k + 4)) w1 := by rw [← hz', ← hM]
  have hsp' : z'.sp = ms.sp := by rw [← hz']; exact hsp
  have hbase : z'.base E.bias = ms.base E.bias := base_eq hsp'
  have hab : AboveSame (z'.base E.bias) z' z := fun a ha => by
    rw [hbase] at ha
    rw [← hz']
    exact hmem a (.inr ha)
  have hframe' := hinv.frame.congr hsp'
  have hinv' := Inv.write_op hinv hsp' hm' hk hvs hbelow hr hty
  have hb' : curBase ctl ≤ E.frame.height := by omega
  refine ⟨σ', rfl, z, hr', hp, hsp, htr, hrd, ?_, ?_, ?_, ?_⟩
  · have h1 := keeps_write_op hinv.frame hm' hk
    have h2 := BodyKeeps.of_above hframe' hab
    rw [hbase] at h2
    exact h1.trans h2
  · exact (below_write_op hinv.frame hm' hk hb).trans
      (by have h2 := Below.of_above hframe' hb' hab; exact h2) hsp'
  · exact Inv.pop_above (sl := { sl with values := r :: vs }) hinv' (fun _ _ h => h)
      (Nat.le_refl _) hty (hsp.trans hsp'.symm) hab
  · refine hsr.congr fun a ha => ?_
    rw [hmem a (.inl (by omega))]
    have e := keepsBelow_write_op hinv.frame hm' hk a ha
    rw [← hz'] at e
    exact e

theorem pair_ne_zero {b : UInt64} (hb : b ≠ 0) : b.toUInt32 ||| (b >>> 32).toUInt32 ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := UInt32.or_eq_zero_iff.mp h
  apply hb
  apply UInt64.toNat_inj.mp
  rw [← Udiv.pair_toUInt32 b, h0, h1]
  rfl

/-- The bytes of the 16 below the frame's base are `Ram`. -/
theorem FrameOk.div_ram {b : Nat} {fr : Frame} {lim : UInt32} {s : State}
    (h : FrameOk P b fr lim s) : ∀ j < 16, Ram P (s.base b - 16 + UInt32.ofNat j) := by
  intro j hj
  have hl := h.limit
  have hb := toNat_lt32 (s.base b)
  have e : s.base b - 16 + UInt32.ofNat j =
      lim + UInt32.ofNat ((s.base b).toNat - lim.toNat - 16 + j) := by
    apply UInt32.toNat_inj.mp
    have := toNat_lt32 lim
    simp only [UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_ofNat',
      show (16 : UInt32).toNat = 16 from rfl, Nat.reducePow, divFrame] at hl ⊢
    omega
  rw [e]
  exact h.below _ (by simp only [divFrame] at hl; omega)

/-- The simulation of a division that the generator compiles with `genDiv`, whose result `op a b`
for the dividend `a` and the nonzero divisor `b` `udivmod64` leaves in the pair `res`, in at most
the code's 9 instructions and `udivmod64`'s `divBound`. -/
theorem sim_divrem {inst : Instruction} {res : Fin 8 × Fin 8} {op : UInt64 → UInt64 → UInt64}
    (hgen : ∀ E ctl σs a, genInstr E ctl σs a inst = genDiv E ctl σs a res)
    (hfall : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals) (b a : UInt64)
      (vs : List Value), sl.values = .i64 b :: .i64 a :: vs → b ≠ 0 →
      execOne (f + 1) m st sl inst = .Fallthrough st { sl with values := .i64 (op a b) :: vs })
    (htrap : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals) (b a : UInt64)
      (vs : List Value), sl.values = .i64 b :: .i64 a :: vs → b = 0 →
      ∃ st' msg, execOne (f + 1) m st sl inst = .Trap st' msg)
    (hinvalid : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals),
      (∀ b a vs, sl.values ≠ .i64 b :: .i64 a :: vs) →
      ∃ msg, execOne (f + 1) m st sl inst = .Invalid msg)
    (hres : ∀ (t : State) (a b : UInt64), t.x 3 = (a / b).toUInt32 →
      t.x 4 = ((a / b) >>> 32).toUInt32 → t.x 5 = (a % b).toUInt32 →
      t.x 6 = ((a % b) >>> 32).toUInt32 → SlotRel (.i64 (op a b)) (t.x res.1) (t.x res.2))
    (hcost : ∀ f {α : Type} (m : Module) (st : Store α) (sl : Locals) (ar : List Nat),
      costOne (f + 1) m st sl ar inst {} = 9 + divBound)
    (F : Nat) : InstrSim P σ code F inst := by
  intro E ctl σs a is fin hg hcode hev hdiv hb _ α m st sl ms hinv hsr hpc _ need D _ _ _
  rw [hgen] at hg
  obtain ⟨hb2, hlt, h0, h1, h2, h3, oq, ob, q1, q2, q3, q4, b1, b2, b3, b4, rfl, rfl⟩ :=
    gen_div hg
  obtain ⟨hdc, hd4, hdb⟩ := hdiv
  cases F with
  | zero => simp only [execOne.eq_def, Outcome]
  | succ f =>
      by_cases hshape : ∃ b a vs, sl.values = .i64 b :: .i64 a :: vs
      · obtain ⟨b, a', vs, hv⟩ := hshape
        by_cases hb0 : b = 0
        · obtain ⟨st', msg, he⟩ := htrap f m st sl b a' vs hv hb0
          rw [he]
          trivial
        rw [hfall f m st sl b a' vs hv hb0]
        obtain ⟨hvl, -, ha0, ha1, hbw0, hbw1⟩ := hinv.top2 hv
        obtain ⟨hk8, hklr, -⟩ := E.frame.opAt_bounds (k := σs.length - 2) (by omega)
        obtain ⟨hj8, hjlr, hlrs⟩ := E.frame.opAt_bounds hlt
        have hfit := hinv.frame.fits
        have hlim := hinv.frame.limit
        have ha4 : a % 4 = 0 := mod4_of_toNat hev
        -- the loads and the `OR`
        have hcode' : CodeAt code a
            ((ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
              ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]) ++
              [Instr.bTo (.bne 7 0) 8, Instr.jalTo 0 oq] ++ [Instr.jalTo ra ob] ++
              st2 E.bias res.1 res.2 (E.frame.opAt (σs.length - 2))) := hcode
        obtain ⟨hc3, hcS⟩ := CodeAt.append.mp hcode'
        obtain ⟨hc2, hcJ⟩ := CodeAt.append.mp hc3
        obtain ⟨hcL, hcB⟩ := CodeAt.append.mp hc2
        have hok : SlotsOk P ms.sp (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
            ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]) := slotsOk_append
          (slotsOk_append
          (slotsOk_lw (t := 3) (by decide) h0 (by omega) (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 4) (by decide) (by omega) h1 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))
          (slotsOk_lw (P := P) (t := 5) (by decide) h2 (by omega)
            (hinv.frame.word (by omega) (by omega))
          (slotsOk_lw (t := 6) (by decide) (by omega) h3 (hinv.frame.word (by omega) (by omega))
          (slotsOk_nil _)))) (slotsOk_ops (P := P) (x2 := ms.sp) (ops := [Instr.or 7 5 6]) rfl)
        rw [← hpc] at hcL
        obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hcL
        obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) ms h0 h1
        generalize hu1 : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2))) ms = u1
          at m1 s1 x31 x41
        obtain ⟨m2, s2, x52, x62, x32, x42, -⟩ := slotRun_ld56 (P := P) (σ := σ) u1 h2 h3
        generalize hu2 : slotRun P σ (ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1))) u1 = u2
          at m2 s2 x52 x62 x32 x42
        have hb1' : u1.base E.bias = ms.base E.bias := by unfold State.base; rw [s1]
        have hL : slotRun P σ (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
            ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]) ms =
            slotRun P σ [Instr.or 7 5 6] u2 := by
          rw [slotRun_append, slotRun_append, hu1, hu2]
        rw [hL] at r1 p1 k1
        have v3 : (slotRun P σ [Instr.or 7 5 6] u2).x 3 = a'.toUInt32 := by
          regs_simp; rw [x32, x31, ha0]
        have v4 : (slotRun P σ [Instr.or 7 5 6] u2).x 4 = (a' >>> 32).toUInt32 := by
          regs_simp; rw [x42, x41, ha1]
        have v5 : (slotRun P σ [Instr.or 7 5 6] u2).x 5 = b.toUInt32 := by
          regs_simp; rw [x52, hb1', m1, hbw0]
        have v6 : (slotRun P σ [Instr.or 7 5 6] u2).x 6 = (b >>> 32).toUInt32 := by
          regs_simp; rw [x62, hb1', m1, hbw1]
        have v7 : (slotRun P σ [Instr.or 7 5 6] u2).x 7 = b.toUInt32 ||| (b >>> 32).toUInt32 := by
          regs_simp; rw [x52, x62, hb1', m1, hbw0, hbw1]
        have vm : (slotRun P σ [Instr.or 7 5 6] u2).mem = ms.mem := by
          rw [(slotRun_ops (P := P) (σ := σ) (ops := [Instr.or 7 5 6]) rfl u2).1, m2, m1]
        generalize hu3 : slotRun P σ [Instr.or 7 5 6] u2 = u3 at r1 p1 k1 v3 v4 v5 v6 v7 vm
        have hu3pc : u3.pc = after a 5 := by
          rw [p1, hpc]
          addr_eq
        -- `BNE x7, x0`, taken
        rw [show a + UInt32.ofNat (4 * (ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
            ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]).length) = u3.pc by
          rw [hu3pc]; addr_eq] at hcB
        obtain ⟨hcB1, -⟩ := CodeAt.cons.mp hcB
        have eB : exec P σ (Instr.bTo (.bne 7 0) 8) u3 =
            some { u3 with pc := u3.pc + UInt32.ofInt 8 } := by
          rw [exec_bTo_bne 7 0 (by decide) (by decide) (by decide) u3, State.x_zero, v7,
            ite_eq_left (pair_ne_zero hb0)]
          exact jump_ok u3 (add8_mod4 (by rw [hu3pc]; exact mod4_of_toNat (after_mod4 hev 5)))
        -- `JAL x1` to `udivmod64`
        generalize hu4 : ({ u3 with pc := u3.pc + UInt32.ofInt 8 } : State) = u4 at eB
        have hu4pc : u4.pc = after a 7 := by
          rw [← hu4]
          show u3.pc + UInt32.ofInt 8 = _
          rw [hu3pc]
          addr_eq
        rw [show a + UInt32.ofNat (4 * ((ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
            ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]) ++
            [Instr.bTo (.bne 7 0) 8, Instr.jalTo 0 oq]).length) = u4.pc by
          rw [hu4pc]; addr_eq] at hcJ
        have eJ : exec P σ (Instr.jalTo ra ob) u4 =
            some { u4.setX ra (u4.pc + 4) with pc := E.udivmod } := by
          rw [exec_jalTo ra b1 b2 b3 u4]
          rw [show u4.pc + UInt32.ofInt ob = E.udivmod by rw [hu4pc]; exact b4]
          exact jump_ok _ (mod4_of_toNat hd4)
        generalize hw : ({ u4.setX ra (u4.pc + 4) with pc := E.udivmod } : State) = w at eJ
        have wx : ∀ r : Fin 8, r ≠ ra → w.x r = u3.x r := fun r hr => by
          rw [← hw, State.x_withPc, State.x_setX_ne _ _ hr, ← hu4]
          rfl
        have wpc : w.pc = E.udivmod := by rw [← hw]
        have wra : w.ra = after a 8 := by
          rw [← hw]
          show (u4.setX ra (u4.pc + 4)).ra = _
          rw [State.ra_setX, ite_eq_left (show ra.val = 1 from rfl), hu4pc]
          addr_eq
        have wsp : w.sp = ms.sp := by
          rw [← hw]
          show (u4.setX ra (u4.pc + 4)).sp = _
          rw [State.sp_setX, ite_eq_right (show ¬ ra.val = 2 by decide), ← hu4]
          exact k1.sp
        have wmem : w.mem = ms.mem := by
          rw [← hw]
          show (u4.setX ra (u4.pc + 4)).mem = _
          rw [State.setX_mem, ← hu4]
          exact vm
        have wtr : w.trace = ms.trace := by
          rw [← hw]
          show (u4.setX ra (u4.pc + 4)).trace = _
          rw [State.setX_trace, ← hu4]
          exact k1.trace
        have wrd : w.reads = ms.reads := by
          rw [← hw]
          show (u4.setX ra (u4.pc + 4)).reads = _
          rw [State.setX_reads, ← hu4]
          exact k1.reads
        have wbase : w.base E.bias = ms.base E.bias := base_eq wsp
        -- `udivmod64`
        obtain ⟨t, rt, tpc, t3, t4, t5, t6, kt, tm⟩ := udivmod64_spec (P := P) (σ := σ)
          (b := E.bias) (s := w) (n := a') (d := b) (by rw [wpc]; exact hdc)
          (by rw [wpc]; exact mod4_of_toNat hd4)
          (by rw [wra]; exact mod4_of_toNat (after_mod4 hev 8)) hdb
          (by rw [wbase]; exact hinv.frame.aligned)
          (by rw [wbase]; simp only [divFrame] at hlim; omega)
          (by rw [wbase]; exact hinv.frame.div_ram)
          (by rw [wx 3 (by decide)]; exact v3) (by rw [wx 4 (by decide)]; exact v4)
          (by rw [wx 5 (by decide)]; exact v5) (by rw [wx 6 (by decide)]; exact v6) hb0
        have tsp : t.sp = ms.sp := kt.sp.trans wsp
        have tbase : t.base E.bias = ms.base E.bias := base_eq tsp
        -- the stores of the result
        have hokS : SlotsOk P t.sp (st2 E.bias res.1 res.2 (E.frame.opAt (σs.length - 2))) := by
          rw [tsp]
          exact slotsOk_sw h0 (by omega) (hinv.frame.word (by omega) (by omega))
            (slotsOk_sw (by omega) h1 (hinv.frame.word (by omega) (by omega)) (slotsOk_nil _))
        rw [show a + UInt32.ofNat (4 * ((ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
            ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [Instr.or 7 5 6]) ++
            [Instr.bTo (.bne 7 0) 8, Instr.jalTo 0 oq] ++ [Instr.jalTo ra ob]).length) = t.pc by
          rw [tpc, wra]; addr_eq] at hcS
        obtain ⟨rS, pS, kS⟩ := steps_slots (σ := σ) hokS hcS
        refine Outcome.mono (outcome_store_below hinv hsr
          (r1.trans (steps_exec hcB1 eB (steps_exec hcJ eJ (rt.trans rS)))) ?_
          (kS.sp.trans tsp) (by rw [kS.trace, kt.trace, wtr]) (by rw [kS.reads, kt.reads, wrd])
          (fun c hc => ?_) (by omega) (by omega) hvl (fun h v hv' => ?_)
          (hres t a' b t3 t4 t5 t6)
          (Typed.cons trivial (by have := hinv.types.drop 2; rw [hv] at this; simpa using this)))
          (Nat.le_of_eq (by
            rw [hcost]
            simp only [ld2, st2, List.length_append, List.length_cons, List.length_nil]
            omega))
        · rw [pS, tpc, wra]
          addr_eq
        · rw [slotRun_st2 _ _ _ h0 h1, tbase]
          apply store2_congr
          rw [tm c (by rw [wbase]; exact hc), wmem]
        · have hl := getElem?_reverse_lt hv'
          exact hinv.stack h v (by
            rw [hv, getElem?_reverse_cons (by simp; omega), getElem?_reverse_cons hl]; exact hv')
      · obtain ⟨msg, he⟩ := hinvalid f m st sl (fun b a vs h => hshape ⟨b, a, vs, h⟩)
        rw [he]
        trivial

theorem sim_divUI64 (F : Nat) : InstrSim P σ code F .divUI64 :=
  sim_divrem (inst := .divUI64) (res := (3, 4)) (op := fun a b => a / b) (fun _ _ _ _ => rfl)
    (fun f α m st sl b a vs hv hb => by simp only [execOne.eq_def, hv, hb, ↓reduceIte])
    (fun f α m st sl b a vs hv hb => ⟨st, "integer divide by zero", by
      simp only [execOne.eq_def, hv, hb, ↓reduceIte]⟩)
    (by invalid_tac)
    (fun t a b h3 h4 _ _ => ⟨h3, h4⟩) (fun _ _ _ _ _ _ => costOne_divUI64) F

theorem sim_remUI64 (F : Nat) : InstrSim P σ code F .remUI64 :=
  sim_divrem (inst := .remUI64) (res := (5, 6)) (op := fun a b => a % b) (fun _ _ _ _ => rfl)
    (fun f α m st sl b a vs hv hb => by simp only [execOne.eq_def, hv, hb, ↓reduceIte])
    (fun f α m st sl b a vs hv hb => ⟨st, "integer divide by zero", by
      simp only [execOne.eq_def, hv, hb, ↓reduceIte]⟩)
    (by invalid_tac)
    (fun t a b _ _ h5 h6 => ⟨h5, h6⟩) (fun _ _ _ _ _ _ => costOne_remUI64) F

end LeanExe.RV32
