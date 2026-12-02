module

public import LeanExe.RV32.Proof.Area

@[expose] public section

/-!
The simulation of a call, after `LeanExe/M7/Proof/Call.lean`.  The caller copies the arguments
from the operand slots of their heights into its outgoing area, branches with `JAL x1`, and copies
the results from the outgoing area into the operand slots of their heights.  `run_copies` runs a
list of slot copies whose sources no copy overwrites: afterwards each destination holds the words
of its source, and every byte outside the destinations keeps its value.  The callee's `FunSim`
from `CallsOk` gives its entry, a multiple of 4, and the return to the address after the `JAL`
with the results in the outgoing area and every byte from the caller's base plus the area up
unchanged, which keeps the caller's other slots.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Bytes and slots -/

/-- The byte at `c` lies outside the slot at the offset `x` from `base`. -/
def Outside (base : UInt32) (x : Nat) (c : UInt32) : Prop :=
  8 ≤ (c - (base + UInt32.ofNat x)).toNat

theorem store2_outside {m : UInt32 → UInt8} {base w0 w1 c : UInt32} {x : Nat}
    (h : Outside base x c) :
    store32 (store32 m (base + UInt32.ofNat x) w0) (base + UInt32.ofNat (x + 4)) w1 c = m c := by
  unfold Outside at h
  have e : (c - (base + UInt32.ofNat (x + 4))).toNat =
      (c - (base + UInt32.ofNat x)).toNat - 4 := by
    rw [UInt32.toNat_sub, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at *
    have := toNat_lt32 base
    have := toNat_lt32 c
    simp only [Nat.reducePow] at *
    omega
  rw [store32_far, store32_far]
  · rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl]; omega
  · rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl, e]; omega

/-- The bytes of the slot at the offset `o` lie outside the slot at `x` when the slots do not
overlap. -/
theorem outside_of_disjoint {base : UInt32} {o x : Nat} (hd : o + 8 ≤ x ∨ x + 8 ≤ o)
    (ho : o + 8 ≤ 4294967296) (hx : x + 8 ≤ 4294967296) {k : Nat} (hk : k < 8) :
    Outside base x (base + UInt32.ofNat (o + k)) := by
  unfold Outside
  rw [toNat_sub_offsets base (by omega) (by omega)]
  omega

theorem outside_above {base c : UInt32} {x : Nat} (h : base.toNat + x + 8 ≤ c.toNat) :
    Outside base x c := by
  unfold Outside
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  have := toNat_lt32 c
  have := toNat_lt32 base
  simp only [Nat.reducePow]
  omega

theorem outside_below {base c : UInt32} {x : Nat} (hc : c.toNat < base.toNat)
    (hx : base.toNat + x + 8 ≤ 4294967296) : Outside base x c := by
  unfold Outside
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  have := toNat_lt32 c
  have := toNat_lt32 base
  simp only [Nat.reducePow]
  omega

/-- The two words of the slot at the offset `o` from the frame's base, for the bias `b`. -/
def slotWords (b : Nat) (s : State) (o : Nat) : UInt32 × UInt32 :=
  (load32 s.mem (s.base b + UInt32.ofNat o), load32 s.mem (s.base b + UInt32.ofNat (o + 4)))

/-- A slot whose bytes keep their values keeps its words. -/
theorem slotWords_congr {b : Nat} {s t : State} {o : Nat} (hsp : t.sp = s.sp)
    (h : ∀ k < 8,
      t.mem (s.base b + UInt32.ofNat (o + k)) = s.mem (s.base b + UInt32.ofNat (o + k))) :
    slotWords b t o = slotWords b s o := by
  unfold slotWords
  rw [base_eq hsp]
  congr 1
  · exact load32_congr fun k hk => by rw [add_ofNat_add]; exact h k (by omega)
  · exact load32_congr fun k hk => by
      rw [add_ofNat_add, show o + 4 + k = o + (4 + k) by omega]; exact h (4 + k) (by omega)

theorem slotSame_of_words {b : Nat} {s t : State} {o : Nat} (h : slotWords b t o = slotWords b s o)
    (hsp : t.sp = s.sp) : SlotSame b s t o := by
  unfold slotWords at h
  rw [base_eq hsp] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-! ## Copies -/

/-- One copy of the slot at `x` to the slot at `y`, as slot code. -/
theorem slotRun_copy (w : State) {b x y : Nat} (h1 : b ≤ x + 2048) (h2 : x + 4 < b + 2048)
    (h3 : b ≤ y + 2048) (h4 : y + 4 < b + 2048) :
    (slotRun P σ (ld2 b 3 4 x ++ st2 b 3 4 y) w).mem =
      store32 (store32 w.mem (w.base b + UInt32.ofNat y)
        (load32 w.mem (w.base b + UInt32.ofNat x))) (w.base b + UInt32.ofNat (y + 4))
        (load32 w.mem (w.base b + UInt32.ofNat (x + 4))) := by
  obtain ⟨m1, s1, x31, x41, -⟩ := slotRun_ld34 (P := P) (σ := σ) w h1 h2
  have hb1 : (slotRun P σ (ld2 b 3 4 x) w).base b = w.base b := base_eq s1
  rw [slotRun_append, slotRun_st2 _ _ _ h3 h4, m1, x31, x41, hb1]

/-- Placed copies whose sources lie apart from every destination and whose destinations lie apart
from each other, all within words that the checks accept, in four steps each. -/
theorem run_copies {b : Nat} {s : State} :
    ∀ {codes : List (List Instr)} {src dst : Nat → Nat},
      (∀ i (hi : i < codes.length), CopyCode b codes[i] (src i) (dst i)) →
      (∀ i < codes.length, WordOk P (s.base b + UInt32.ofNat (src i)) ∧
        WordOk P (s.base b + UInt32.ofNat (src i + 4)) ∧
        WordOk P (s.base b + UInt32.ofNat (dst i)) ∧
        WordOk P (s.base b + UInt32.ofNat (dst i + 4))) →
      (∀ i < codes.length, ∀ j < codes.length, src i + 8 ≤ dst j ∨ dst j + 8 ≤ src i) →
      (∀ i < codes.length, ∀ j < codes.length, i ≠ j → dst i + 8 ≤ dst j ∨ dst j + 8 ≤ dst i) →
      (∀ i < codes.length, src i + 8 ≤ 4294967296 ∧ dst i + 8 ≤ 4294967296) →
      CodeAt code s.pc codes.flatten →
      ∃ t, Steps P σ code (4 * codes.length) s t ∧
        t.pc = s.pc + UInt32.ofNat (16 * codes.length) ∧ Keeps s t ∧
        (∀ i < codes.length, slotWords b t (dst i) = slotWords b s (src i)) ∧
        (∀ c, (∀ i < codes.length, Outside (s.base b) (dst i) c) → t.mem c = s.mem c)
  | [], _, _, _, _, _, _, _, _ =>
      ⟨s, .refl _, by simp, Keeps.refl _, fun i hi => absurd hi (by simp), fun _ _ => rfl⟩
  | c :: cs, src, dst, hcp, hw, hsd, hdd, hb, hc => by
      obtain ⟨c0, c1, c2, c3, rfl⟩ := hcp 0 (by simp)
      obtain ⟨w0, w1, w2, w3⟩ := hw 0 (by simp)
      have hok : SlotsOk P s.sp (ld2 b 3 4 (src 0) ++ st2 b 3 4 (dst 0)) :=
        slotsOk_append (slotsOk_lw (t := 3) (by decide) c0 (by omega) w0
          (slotsOk_lw (t := 4) (by decide) (by omega) c1 w1 (slotsOk_nil _)))
          (slotsOk_sw c2 (by omega) w2 (slotsOk_sw (by omega) c3 w3 (slotsOk_nil _)))
      rw [List.flatten_cons] at hc
      obtain ⟨hc1, hc2⟩ := CodeAt.append.mp hc
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hc1
      have hm1 := slotRun_copy (P := P) (σ := σ) s c0 c1 c2 c3
      rw [show s.pc + UInt32.ofNat (4 * (ld2 b 3 4 (src 0) ++ st2 b 3 4 (dst 0)).length) =
          (slotRun P σ (ld2 b 3 4 (src 0) ++ st2 b 3 4 (dst 0)) s).pc by rw [p1]] at hc2
      generalize slotRun P σ (ld2 b 3 4 (src 0) ++ st2 b 3 4 (dst 0)) s = s1 at r1 p1 k1 hm1 hc2
      have hb0 := hb 0 (by simp)
      have hbase1 : s1.base b = s.base b := base_eq k1.sp
      -- the copies after the first read the memory of `s1`, whose sources are those of `s`
      have hsrc : ∀ i < cs.length, slotWords b s1 (src (i + 1)) = slotWords b s (src (i + 1)) :=
        fun i hi => slotWords_congr k1.sp fun k hk => by
          rw [hm1]
          exact store2_outside (outside_of_disjoint (hsd (i + 1) (by simp; omega) 0 (by simp))
            (hb (i + 1) (by simp; omega)).1 hb0.2 hk)
      obtain ⟨t, rt, pt, kt, hwt, hmt⟩ :=
        run_copies (s := s1) (codes := cs) (src := fun i => src (i + 1))
          (dst := fun i => dst (i + 1)) (fun i hi => hcp (i + 1) (by simp; omega))
          (fun i hi => by rw [hbase1]; exact hw (i + 1) (by simp; omega))
          (fun i hi j hj => hsd (i + 1) (by simp; omega) (j + 1) (by simp; omega))
          (fun i hi j hj hij => hdd (i + 1) (by simp; omega) (j + 1) (by simp; omega)
            (by omega))
          (fun i hi => hb (i + 1) (by simp; omega)) hc2
      refine ⟨t, (r1.trans rt).mono (by
          simp only [ld2, st2, List.length_append, List.length_cons, List.length_nil]; omega),
        ?_, k1.trans kt, fun i hi => ?_, fun c hco => ?_⟩
      · rw [pt, p1]
        simp only [ld2, st2, List.length_append, List.length_cons, List.length_nil]
        addr_eq
      · cases i with
        | zero =>
            have e1 : slotWords b t (dst 0) = slotWords b s1 (dst 0) :=
              slotWords_congr kt.sp fun k hk => hmt _ fun j hj => by
                rw [hbase1]
                exact outside_of_disjoint
                  (hdd 0 (by simp) (j + 1) (by simp; omega) (by omega)) hb0.2
                  (hb (j + 1) (by simp; omega)).2 hk
            rw [e1]
            unfold slotWords
            rw [hm1, hbase1, load32_store32, load32_store32_off (by omega) (by omega) (by omega),
              load32_store32]
        | succ i =>
            rw [hwt i (by simp at hi; omega)]
            exact hsrc i (by simp at hi; omega)
      · rw [hmt c fun j hj => by rw [hbase1]; exact hco (j + 1) (by simp; omega), hm1]
        exact store2_outside (hco 0 (by simp))

theorem drop_reverse_getElem? {β : Type} {l : List β} {p j : Nat} (hj : j < l.length - p) :
    (l.drop p).reverse[j]? = l.reverse[j]? := by
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_reverse (by omega),
    List.getElem?_drop]
  simp only [List.length_drop]
  congr 1
  omega

theorem take_reverse_getElem? {β : Type} {l : List β} {p i : Nat} (hp : p ≤ l.length)
    (hi : i < p) : (l.take p).reverse[i]? = l.reverse[l.length - p + i]? := by
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_reverse (by omega),
    List.getElem?_take]
  simp only [List.length_take, Nat.min_eq_left hp, show p - 1 - i < p by omega, ↓reduceIte]
  congr 1
  omega

theorem alignedOne_call {α : Type} {f : Nat} {m : Module} {st : Store α} {sl : Locals} {k : Nat}
    {env : HostEnv α} (h : AlignedOne (f + 1) m st sl (.call k) env) :
    AlignedRun f m k st sl.values env := by
  simp only [AlignedOne] at h
  exact h

/-! ## The call -/

/-- The simulation of a call of function `k`: the copies of the arguments into the outgoing
area, `JAL x1`, the callee's `FunSim` from `CallsOk`, and the copies of the results, whose
instructions besides the callee's `callCost` counts. -/
theorem sim_call (f k : Nat) : InstrSim P σ code (f + 1) (.call k) := by
  intro E ctl σs a is fin hgen hcode hev _ hb _ α m st sl ms hinv hsr hpc hga need D hcl hD hroom
  obtain ⟨target, ps, rs, hk, hbp, hout, htake, args, res, off, hal, hargs, hah, hrl, hres, hrh,
    o1, o2, o3, o4, rfl, rfl⟩ := gen_call hgen
  have hfun : FunSim P σ code m E.toShared need f k (target, ps, rs) :=
    hcl k (target, ps, rs) hk f (by omega)
  have hcc : callCost m k = 4 * ps.length + 1 + 4 * rs.length := hfun.1
  have htg : target.toNat % 4 = 0 := hfun.2.1
  have hcost : costOne (f + 1) m st sl (ctl.map Ctl.arity) (.call k) {} =
      callCost m k + costRun f m k st sl.values {} := costOne_call
  have hh := hinv.len
  have hfit := hinv.frame.fits
  have htop := hinv.frame.top
  have hlim := hinv.frame.limit
  simp only [divFrame] at hlim
  have hsz := E.frame.size_eq
  have hlr := E.frame.lrOff_eq
  have hop : ∀ j, E.frame.opAt j = 8 * (E.frame.out + E.frame.named.length + j) := fun _ => rfl
  generalize hB : ms.base E.bias = B at *
  generalize hp : ps.length = p at *
  generalize hr : rs.length = r at *
  generalize hhd : σs.length = h at *
  -- the copies of the arguments
  have hc0 := hcode
  rw [← hpc] at hc0
  obtain ⟨hc12, hcR⟩ := CodeAt.append.mp hc0
  obtain ⟨hcA, hcB⟩ := CodeAt.append.mp hc12
  have hwA : ∀ i < args.length,
      WordOk P (ms.base E.bias + UInt32.ofNat (E.frame.opAt (h - p + i))) ∧
      WordOk P (ms.base E.bias + UInt32.ofNat (E.frame.opAt (h - p + i) + 4)) ∧
      WordOk P (ms.base E.bias + UInt32.ofNat (8 * i)) ∧
      WordOk P (ms.base E.bias + UInt32.ofNat (8 * i + 4)) := fun i hi => by
    have := hah i (by omega)
    have := hop (h - p + i)
    exact ⟨hinv.frame.word (by omega) (by omega), hinv.frame.word (by omega) (by omega),
      hinv.frame.word (by omega) (by omega), hinv.frame.word (by omega) (by omega)⟩
  obtain ⟨t1, r1, p1, k1, hw1, hm1⟩ := run_copies (P := P) (σ := σ) (b := E.bias)
    (src := fun i => E.frame.opAt (h - p + i)) (dst := fun i => 8 * i) hargs hwA
    (fun i hi j hj => by have := hah i (by omega); have := hop (h - p + i); omega)
    (fun i hi j hj hij => by omega)
    (fun i hi => by have := hah i (by omega); have := hop (h - p + i); omega) hcA
  rw [hB] at hm1
  -- `JAL x1`
  have ht1pc : t1.pc = after a (4 * p) := by
    rw [p1, hpc, hal]
    addr_eq
  rw [show ms.pc + UInt32.ofNat (4 * args.flatten.length) = t1.pc by
    rw [ht1pc, hpc, length_copies hargs, hal]; addr_eq] at hcB
  have eJ : exec P σ (Instr.jalTo ra off) t1 =
      some { t1.setX ra (t1.pc + 4) with pc := target } := by
    rw [exec_jalTo ra o1 o2 o3 t1, show t1.pc + UInt32.ofInt off = target by
      rw [ht1pc]; exact o4]
    exact jump_ok _ (mod4_of_toNat htg)
  generalize hw : ({ t1.setX ra (t1.pc + 4) with pc := target } : State) = w at eJ
  have hwpc : w.pc = target := by rw [← hw]
  have hwra : w.ra = after a (4 * p + 1) := by
    rw [← hw]
    show (t1.setX ra (t1.pc + 4)).ra = _
    rw [State.ra_setX, ite_eq_left (show ra.val = 1 from rfl), ht1pc]
    addr_eq
  have hwsp : w.sp = ms.sp := by
    rw [← hw]
    show (t1.setX ra (t1.pc + 4)).sp = _
    rw [State.sp_setX, ite_eq_right (show ¬ ra.val = 2 by decide)]
    exact k1.sp
  have hwmem : w.mem = t1.mem := by
    rw [← hw]
    show (t1.setX ra (t1.pc + 4)).mem = _
    rw [State.setX_mem]
  have hwtr : w.trace = ms.trace := by
    rw [← hw]
    show (t1.setX ra (t1.pc + 4)).trace = _
    rw [State.setX_trace]
    exact k1.trace
  have hwrd : w.reads = ms.reads := by
    rw [← hw]
    show (t1.setX ra (t1.pc + 4)).reads = _
    rw [State.setX_reads]
    exact k1.reads
  have hwB : w.base E.bias = B := by rw [base_eq hwsp, hB]
  have hkw : KeepsBelow E.limit ms w := fun c hc => by
    rw [hwmem]
    exact hm1 c fun i hi => outside_below (by omega) (by omega)
  -- the callee's simulation
  have hpv : p ≤ sl.values.length := by omega
  have hst : StackOk P E.bias E.limit (max p r) (need k) w := by
    refine ⟨by rw [hwB, ← hB]; exact hinv.frame.aligned, fun j hj => ?_, by rw [hwB]; omega,
      by rw [hwB]; omega, ⟨hlim.1, by rw [hwB]; omega⟩,
      by rw [hwB, ← hB]; exact hinv.frame.below,
      by rw [hwB]; have := hD k (by simp [callsOf]); unfold room at hroom; rw [hB] at hroom; omega⟩
    rw [hwB, ← hB]
    exact hinv.frame.ram j (by omega)
  have hargsW : ArgsAt E.bias w (sl.values.take p) := fun i v hv => by
    have hi : i < p := by
      have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
    rw [take_reverse_getElem? hpv hi, hh] at hv
    have hv0 := hinv.stack (h - p + i) v hv
    unfold ValAt at hv0 ⊢
    have e := hw1 i (by omega)
    unfold slotWords at e
    rw [Prod.mk.injEq] at e
    rw [hwmem, show w.base E.bias = t1.base E.bias from base_eq (hwsp.trans k1.sp.symm), e.1,
      e.2]
    exact hv0
  have hres0 := hfun.2.2 st sl.values w (by simp only; omega)
    (by have := hinv.types.take p; rw [htake] at this; simpa [hp] using this) hwpc
    (by rw [hwra]; exact mod4_of_toNat (after_mod4 hev _)) (by simpa [hp, hr] using hst)
    (by simpa [hp] using hargsW) (hsr.congr hkw)
    (fun h => ⟨(hga h).1, alignedOne_call (hga h).2⟩)
  simp only [execOne.eq_def]
  revert hres0
  cases hR : Wasm.run f m k st sl.values with
  | Trap _ _ => intro _; trivial
  | Invalid _ => intro _; trivial
  | OutOfFuel => intro _; trivial
  | Thrown _ _ _ => intro h; exact h.elim
  | Success vs' st' =>
      intro hres0
      obtain ⟨ms', r2, p2, sp2, ra2, tr2, rd2, hm2, hl2, hd2, hargs2, hty2, hsr2⟩ := hres0
      simp only [hp, hr] at hm2 hl2 hd2 hargs2 hty2
      have hms'sp : ms'.sp = ms.sp := sp2.trans hwsp
      have hms'B : ms'.base E.bias = B := by rw [base_eq hms'sp, hB]
      -- the copies of the results
      have hwR : ∀ j < res.length,
          WordOk P (ms'.base E.bias + UInt32.ofNat (8 * j)) ∧
          WordOk P (ms'.base E.bias + UInt32.ofNat (8 * j + 4)) ∧
          WordOk P (ms'.base E.bias + UInt32.ofNat (E.frame.opAt (h - p + j))) ∧
          WordOk P (ms'.base E.bias + UInt32.ofNat (E.frame.opAt (h - p + j) + 4)) :=
        fun j hj => by
          have := hrh j (by omega)
          have := hop (h - p + j)
          rw [hms'B, ← hB]
          exact ⟨hinv.frame.word (by omega) (by omega), hinv.frame.word (by omega) (by omega),
            hinv.frame.word (by omega) (by omega), hinv.frame.word (by omega) (by omega)⟩
      have hpc2 : ms'.pc = after a (4 * p + 1) := by rw [p2, hwra]
      rw [show ms.pc + UInt32.ofNat (4 * (args.flatten ++ [Instr.jalTo ra off]).length) =
          ms'.pc by
        rw [hpc2, hpc, List.length_append, length_copies hargs, hal]
        simp only [List.length_cons, List.length_nil]
        addr_eq] at hcR
      obtain ⟨t2, r3, p3, k3, hw3, hm3⟩ := run_copies (P := P) (σ := σ) (b := E.bias)
        (src := fun j => 8 * j) (dst := fun j => E.frame.opAt (h - p + j)) hres hwR
        (fun i hi j hj => by have := hrh j (by omega); have := hop (h - p + j); omega)
        (fun i hi j hj hij => by
          have := hrh i (by omega); have := hrh j (by omega)
          have := hop (h - p + i); have := hop (h - p + j); omega)
        (fun j hj => by have := hrh j (by omega); have := hop (h - p + j); omega) hcR
      rw [hms'B] at hm3
      have ht2sp : t2.sp = ms.sp := k3.sp.trans hms'sp
      -- the bytes outside the outgoing area and the results' slots keep their values
      have hkeep : ∀ c : UInt32, B.toNat + 8 * E.frame.out ≤ c.toNat →
          (∀ j < r, Outside B (E.frame.opAt (h - p + j)) c) → t2.mem c = ms.mem c := by
        intro c hc1 hc2
        rw [hm3 c (fun j hj => hc2 j (by omega)), hm2 c (by rw [hwB]; omega), hwmem]
        exact hm1 c fun i hi => outside_above (by omega)
      have hslot : ∀ o, 8 * E.frame.out ≤ o → o + 8 ≤ E.frame.size + 8 * E.frame.params →
          (∀ j < r, o + 8 ≤ E.frame.opAt (h - p + j) ∨ E.frame.opAt (h - p + j) + 8 ≤ o) →
          SlotSame E.bias ms t2 o := fun o ho1 ho2 ho3 =>
        slotSame_of_words (slotWords_congr ht2sp fun k hk => by
          rw [hB]
          exact hkeep _ (by rw [toNat_add_ofNat (by omega)]; omega) fun j hj =>
            outside_of_disjoint (ho3 j hj) (by omega)
              (by have := hrh j (by omega); have := hop (h - p + j); omega) hk) ht2sp
      have hvs' : vs' = vs'.take r ++ sl.values.drop p := by
        rw [← hd2, List.take_append_drop]
      have hhp : h - p + r ≤ E.frame.height := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · have := hinv.height; omega
        · have := hrh (r - 1) (by omega); omega
      refine ⟨_, rfl, t2, (r1.trans (steps_exec hcB eJ (r2.trans r3))).mono
          (by rw [hcost, hcc, hal, hrl]; omega), ?_, ht2sp,
        by rw [k3.trace, tr2, hwtr], by rw [k3.reads, rd2, hwrd],
        ⟨(hslot E.frame.lrOff (by omega) (by omega) fun j hj => by
            have := hrh j (by omega); have := hop (h - p + j); omega).1,
          fun c hc => by rw [hB] at hc; exact hkeep c (by omega) fun j hj => outside_above (by
            have := hrh j (by omega); have := hop (h - p + j); omega)⟩,
        fun j hj => hslot _ (by have := hop j; omega) (by have := hop j; omega) fun j' hj' => by
          have := hop j; have := hop (h - p + j'); omega, ?_, hsr2.congr fun c hc => ?_⟩
      · rw [p3, hpc2, hrl, List.length_append, List.length_append, length_copies hargs,
          length_copies hres, hal, hrl]
        simp only [List.length_cons, List.length_nil]
        addr_eq
      · refine ⟨by rw [hl2]; omega, fun j v hv => ?_, hinv.count, fun i v o hv ho => ?_,
          hinv.ltypes, hinv.frame.congr ht2sp, ?_⟩
        · change vs'.reverse[j]? = some v at hv
          rw [hvs', List.reverse_append] at hv
          by_cases hj : j < h - p
          · rw [List.getElem?_append_left (by simp; omega), drop_reverse_getElem? (by omega)]
              at hv
            exact (hinv.stack j v hv).congr ht2sp (hslot _ (by have := hop j; omega)
              (by have := hop j; omega) fun j' hj' => by
                have := hop j; have := hop (h - p + j'); omega)
          · rw [List.getElem?_append_right (by simp; omega)] at hv
            simp only [List.length_reverse, List.length_drop, hh] at hv
            have hv2 := hargs2 (j - (h - p)) v hv
            have e := hw3 (j - (h - p)) (by
              have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega)
            rw [show h - p + (j - (h - p)) = j by omega] at e
            unfold ValAt at hv2 ⊢
            unfold slotWords at e
            rw [Prod.mk.injEq] at e
            rw [e.1, e.2]
            exact hv2
        · obtain ⟨ho8, hob, -, hop'⟩ := Frame.localOff_bounds ho
          have hlo : 8 * E.frame.out ≤ o := by
            rcases Frame.localOff_eq ho with ⟨-, rfl⟩ | ⟨j, -, -, rfl⟩ <;> omega
          exact (hinv.locals i v o hv ho).congr ht2sp (hslot o hlo hob fun j hj =>
            (hop' (h - p + j) (by omega)))
        · show Typed _ vs'
          rw [hvs']
          exact hty2.append (hinv.types.drop p)
      · exact hm3 c fun j hj => outside_below (by omega)
          (by have := hrh j (by omega); have := hop (h - p + j); omega)

end LeanExe.RV32
