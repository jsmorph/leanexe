module

public import Demos.Scheme.Refinement.PrintSim

@[expose] public section

/-! The family of ports, input, and output: `ports_sim`, the hypothesis `PrimSim portsCost isPorts`
of `StepSpec` for the procedures of `Demos.Scheme.Semantics.Ports.Op`, and `PrimSim.mono`, by
which the shares of the families combine.

A call of the family's procedure with code `c` runs `Ports.arity` and `Ports.apply` of
`Demos/Scheme/Machine/Ports.lean`; a kernel check states the code of each name of `Ports.names`
and its arity.  A call with a port argument is an error of type in both machines.  `eof-object?`
compares its argument's word with `EOFV`.  `read-char` and `peek-char` give the end-of-file object
in the phase `RCHAR`, since the console input of the export `run` has ended, and `read` gives it
through the reader's end of the console input above a frame `R_BASE`.  `write-char` and `newline`
write one byte.  `write` and `display` run the printer of `PrintSim.lean`, which ends at the frame
of the call's continuation, no frame of the printer, and `writeOut` returns the unspecified
value.  The share `portsCost` of `write` and `display` is the length of the printed form, which
bounds the printer's frames.  Each procedure's run is `RuleReach`: the step from `APPLY`, then
steps from `RCHAR`, `READ`, the printer's modes, and `WRITEOUT`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val Proc Frame State Loc Prim Config Fault RunError)

/-! ## The share of the family -/

theorem PrimSim.mono {pc pc' : Prim → List Val → State → Nat} {F : Prim → Prop}
    (hle : ∀ p args s, F p → pc p args s ≤ pc' p args s) (h : PrimSim pc F) : PrimSim pc' F := by
  intro T src φ m tag p args k s w hT hB hp hc hw
  obtain ⟨n, m', hr, hregs, hend⟩ := h T src φ m tag p args k s w hT hB hp hc hw
  have hcost : stepCost pc (.apply (.proc tag (.prim p)) args k s) ≤
      stepCost pc' (.apply (.proc tag (.prim p)) args k s) := by
    simp only [stepCost]; have := hle p args s hp; omega
  refine ⟨n, m', hr, hregs, ?_⟩
  rcases hend with ⟨h1, h2, h3, h4⟩ | h | ⟨φ', h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h1, h2, h3, h4.imp_left fun h => by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨φ', h1, h2, h3, h4, by omega, h6⟩)

/-- The share of the ports family: the length of the printed form for `write` and `display`, and
nothing for every other procedure. -/
def portsCost : Prim → List Val → State → Nat
  | .ports .write, [v], s =>
    ((Demos.Scheme.Semantics.Console.print false s v).map List.length).getD 0
  | .ports .display, [v], s =>
    ((Demos.Scheme.Semantics.Console.print true s v).map List.length).getD 0
  | _, _, _ => 0

/-! ## The dispatch -/

/-- The machine's code of a procedure of the family. -/
def portCode : Demos.Scheme.Semantics.Ports.Op → UInt64
  | .write => O_WRITE | .display => O_DISPLAY | .writeChar => O_WRITECHAR
  | .newline => O_NEWLINE | .read => O_READ | .readChar => O_READCHAR
  | .peekChar => O_PEEKCHAR | .isEofObject => O_ISEOF

/-- Every name of the family's procedures has its code in the machine's table, with the
reference's arity. -/
theorem ports_table : Demos.Scheme.Semantics.primNames.all (fun e =>
    match e.2 with
    | .ports op => codeOfName e.1 == some (portCode op) &&
        Ports.arity (portCode op) == arityBounds op.arity && arityBelow op.arity
    | _ => true) = true := by
  decide +kernel

theorem PrimRep.ports {op : Demos.Scheme.Semantics.Ports.Op} {c : UInt64}
    (hp : PrimRep (.ports op) c) :
    c = portCode op ∧ Ports.arity c = arityBounds op.arity ∧ arityBelow op.arity = true := by
  rcases hp with ⟨n, hn, hc, _⟩ | hu
  swap
  · exfalso
    simp only [unnamedCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  have := List.all_eq_true.mp ports_table _ hn
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  rw [hc] at h1
  cases h1
  exact ⟨rfl, h2, h3⟩

theorem applyPrim_ports (m : Machine) (op : Demos.Scheme.Semantics.Ports.Op) :
    applyPrim names m (portCode op) =
      if decide (m.nargs < (Ports.arity (portCode op)).1) ||
          decide (m.nargs > (Ports.arity (portCode op)).2) then runError m M_ARITY 0
      else Ports.apply m (portCode op) := by
  cases op <;> rfl

theorem step_RCHAR (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = RCHAR) :
    step names src m = Ports.readCharStep src m := by
  unfold step
  simp [hm, RCHAR, PRINT, PRINTK, LINE, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR,
    EXP_AND, EXP_COND, EXP_QQ, CASECL, TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT]

theorem step_WRITEOUT (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = WRITEOUT) :
    step names src m = Ports.writeOut m := by
  unfold step
  simp [hm, RCHAR, WRITEOUT, PRINT, PRINTK, LINE, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED,
    EXP_OR, EXP_AND, EXP_COND, EXP_QQ, CASECL, TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT]

theorem step_READ (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = READ) :
    step names src m = readStep names src m := by
  unfold step
  simp [hm, READ, EVAL, RETURN, APPLY]


/-! ## The ends of the cases -/

section cases

variable {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap}
  {m : Machine} {s : State} {k : List Frame} {w : Demos.Scheme.Semantics.Ports.World}

theorem ValRep.eq_eof_iff {h : Array Slot} {t : Nat} {wd : UInt64} {u : Val}
    (hu : ValRep φ h t T wd u) : (wd == EOFV) = (match u with | .eof => true | _ => false) := by
  have hc := hu.class.1
  cases hu with
  | bool b => cases b <;> rfl
  | nil => rfl
  | unspecified => rfl
  | undefined => rfl
  | eof => rfl
  | _ =>
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e; rw [e] at hc; exact absurd hc (by simp only [valTag]; decide)

/-- The frame on top of a continuation is none or no frame of the printer. -/
theorem KontRep.top_frame {h : Array Slot} {t : Nat} {wk : UInt64} (hB : T.Bottom)
    (hk : KontRep φ h t T wk k) :
    wk = NONE ∨ ∃ i sub n, wk = ref i ∧ 1 ≤ i ∧ i < t ∧ i < 2 ^ 24 ∧
      (h[i]!).kind = mkKind K_FRAME sub n ∧ sub < 256 ∧ sub ≠ P_TAIL ∧ sub ≠ P_VEC ∧
      sub ≠ P_CLOSE := by
  cases hk with
  | nil => exact Or.inl rfl
  | fn hf _ _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | arg hf _ _ _ _ _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | branch hf _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | seq hf _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | assignL hf _ _ _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2,
      hf.2, by decide, by decide, by decide, by decide⟩
  | assignG hf _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | define hf _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | map hf _ _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | forEach hf _ _ _ => exact Or.inr ⟨_, _, _, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2,
      by decide, by decide, by decide, by decide⟩
  | top hT =>
    obtain ⟨i, sub, n, hf, h1, h2, h3, h4⟩ := hB _ _ _ _ _ _ hT
    exact Or.inr ⟨i, sub, n, hf.1.1, hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2, hf.2, h1, h2, h3, h4⟩

/-- `printFrame` with no frame of the printer on top runs the mode in `aux`. -/
theorem printFrame_other {mm : Machine}
    (hk : mm.k = NONE ∨ ∃ i sub n, mm.k = ref i ∧ 1 ≤ i ∧ i < 2 ^ 61 ∧
      (mm.heap[i]!).kind = mkKind K_FRAME sub n ∧ sub < 256 ∧ sub ≠ P_TAIL ∧ sub ≠ P_VEC ∧
      sub ≠ P_CLOSE) :
    printFrame mm = { mm with mode := mm.aux } := by
  unfold printFrame
  rcases hk with hk | ⟨i, sub, n, hk, hi1, hi, hkind, hs, h1, h2, h3⟩
  · simp [hk]
  · have hne : (ref i == NONE) = false := by
      rw [show NONE = ref 0 from rfl]
      simp only [beq_eq_false_iff_ne, ne_eq]
      rw [ref_inj hi (by omega)]; omega
    have hsub : subOf (mm.heap[i]!).kind = sub := by
      rw [hkind]; exact subOf_mkKind (by decide) hs
    simp only [hk, hne, Bool.false_eq_true, if_false, slotAt_ref _ hi, hsub,
      beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]

theorem not_done_of_apply (hmode : m.mode = APPLY) : m.mode ≠ DONE := by rw [hmode]; decide

/-- A call that signals an error in one step, with the world unchanged. -/
theorem ports_error {c : Config} {r : Config × Demos.Scheme.Semantics.Ports.World} {e : RunError}
    (he : EvalOk φ T m s) (hmode : m.mode = APPLY) (hw : WorldRep src m w)
    (hstep : step names src m = runError m (errEntry e) 0) (hd : ∀ y, e ≠ .unbound y)
    (hr : r = (.fault (.error e), w)) :
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w r := by
  refine ⟨_, _, RuleReach.of_off he.live (not_done_of_apply hmode) hstep (.refl _), ?_⟩
  rw [hr]
  exact StepEnd.io hw (stepEnd_error he e 0 fun y h => absurd h (hd y))

end cases


section cases2

variable {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap}
  {m : Machine} {s : State} {k : List Frame} {w : Demos.Scheme.Semantics.Ports.World}

/-- The flags of the console in the export `run`. -/
theorem WorldRep.flags {m : Machine} (hw : WorldRep src m w) : m.flags = F_CIN_EOF := hw.2.1

theorem writeOut_run {mm : Machine} (hs : mm.status = 0) (hh : mm.host = H_RUN) :
    Ports.writeOut mm = { mm with
      outMark := mm.outLen, flags := mm.flags - (mm.flags &&& F_DISPLAY), val := UNSPEC,
      mode := RETURN } := by
  unfold Ports.writeOut
  simp [hs, hh]

theorem writeOut_failed {mm : Machine} (hs : mm.status ≠ 0) : Ports.writeOut mm = mm := by
  unfold Ports.writeOut
  simp [hs]

/-- The machine after the output `w.out ++ b` represents the world with that output. -/
theorem WorldRep.append {m m' : Machine} {b : List UInt8} (hw : WorldRep src m w)
    (hhost : m'.host = m.host) (hflags : m'.flags = F_CIN_EOF) (hpos : m'.pos = m.pos)
    (hmark : m'.outMark = m'.outLen) (he : Emitted m m' (wordsOf b)) :
    WorldRep src m' { w with out := w.out ++ b } := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := hw
  have hlen := he.len
  rw [wordsOf_length] at hlen
  refine ⟨by rw [hhost]; exact h1, hflags, by rw [hpos]; exact h3, h4, hmark, ?_, ?_, ?_⟩
  · show m'.outLen.toNat = (w.out ++ b).length + 1
    rw [hlen, h6, List.length_append]; omega
  · rw [he.below 0 (by omega)]; exact h7
  · intro i hi
    simp only [List.length_append] at hi
    by_cases hil : i < w.out.length
    · rw [he.below (i + 1) (by omega), h8 i hil]
      congr 1
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hil]
    · have e : i + 1 = m.outLen.toNat + (i - w.out.length) := by omega
      rw [e, he.new _ (by rw [wordsOf_length]; omega), wordsOf_get (by omega)]
      congr 1
      simp [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (show w.out.length ≤ i by omega)]

/-- The invariants of evaluation after the printer's or the reader's frames: the slots in use
unchanged, and a frame in every slot in use that was not in use. -/
theorem EvalOk.frames {m' : Machine} (hT : T.Stable) (he : EvalOk φ T m s) (hinv : Inv m')
    (hlive : m'.status = 0) (ht : m.top.toNat ≤ m'.top.toNat)
    (hag : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!)
    (hfr : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind = K_FRAME)
    (hsy : m'.syms = m.syms) : EvalOk φ T m' s :=
  he.extend hT hinv hlive ht hag (fun i hi => by rw [hfr i hi]; decide) hsy
    (fun hl => hl.keep (keep_of_agree φ hag) ht fun i c h1 h2 hu hli => by
      have hk : kindByte (m'.heap[i]!).kind = K_FRAME ∨ kindByte (m'.heap[i]!).kind = 0 := by
        by_cases hu' : Used m'.heap m'.top.toNat i
        · exact Or.inl (hfr i ⟨hu, hu'⟩)
        · right; by_contra hne; exact hu' ⟨h1, h2, hne⟩
      rcases hli with ⟨hkb, _⟩ | ⟨hkb, _⟩
      · rcases hkb with hkb | hkb <;> rcases hk with hk | hk <;> rw [hk] at hkb <;>
          exact absurd hkb (by decide)
      · rcases hk with hk | hk <;> rw [hk] at hkb <;> exact absurd hkb (by decide))

/-- `write-char` and `newline`: one byte, then the unspecified value. -/
theorem ports_byte {c : Config} {r : Config × Demos.Scheme.Semantics.Ports.World} {b : UInt8}
    (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hmode : m.mode = APPLY) (hw : WorldRep src m w)
    (hstep : step names src m = Ports.writeOut (emit m b.toUInt64))
    (hr : r = (.ret .unspecified k s, { w with out := w.out ++ [b] })) :
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w r := by
  refine ⟨_, _, RuleReach.of_off he.live (not_done_of_apply hmode) hstep (.refl _), ?_⟩
  have ho := he.inv.outOk
  subst hr
  by_cases hroom : m.outLen.toNat < m.outCap.toNat
  · have hem := emit_emitted ho hroom b.toUInt64
    have hwo := writeOut_run (mm := emit m b.toUInt64) (by rw [emit_ok hroom]; exact he.live)
      (by rw [emit_ok hroom]; exact hw.1)
    generalize hm2 : Ports.writeOut (emit m b.toUInt64) = m2 at hwo
    have e1 : m2.heap = m.heap := by rw [hwo, emit_ok hroom]
    have e2 : m2.top = m.top := by rw [hwo, emit_ok hroom]
    have e3 : m2.k = m.k := by rw [hwo, emit_ok hroom]
    have e4 : m2.mode = RETURN := by rw [hwo]
    have e5 : m2.val = UNSPEC := by rw [hwo]
    have e6 : m2.status = 0 := by rw [hwo, emit_ok hroom]; exact he.live
    have e7 : m2.syms = m.syms := by rw [hwo, emit_ok hroom]
    have e8 : m2.host = m.host := by rw [hwo, emit_ok hroom]
    have e9 : m2.flags = F_CIN_EOF := by
      rw [hwo, emit_ok hroom]
      show m.flags - (m.flags &&& F_DISPLAY) = _
      rw [hw.flags]; decide
    have e10 : m2.pos = m.pos := by rw [hwo, emit_ok hroom]
    have e11 : m2.outMark = m2.outLen := by rw [hwo]
    have e12 : m2.out = (emit m b.toUInt64).out := by rw [hwo]
    have e13 : m2.outLen = (emit m b.toUInt64).outLen := by rw [hwo]
    have e14 : m2.cap = m.cap := by rw [hwo, emit_ok hroom]
    have e15 : m2.outCap = m.outCap := by rw [hwo, emit_ok hroom]
    have e16 : m2.forms = m.forms := by rw [hwo, emit_ok hroom]
    have e17 : m2.runMode = m.runMode := by rw [hwo, emit_ok hroom]
    have e18 : m2.free = m.free := by rw [hwo, emit_ok hroom]
    have e19 : m2.nfree = m.nfree := by rw [hwo, emit_ok hroom]
    have hem2 : Emitted m m2 [b.toUInt64] :=
      ⟨by rw [e13]; exact hem.len, by rw [e12]; exact hem.size,
        fun i hi => by rw [e12]; exact hem.below i hi, fun j hj => by rw [e12]; exact hem.new j hj⟩
    have hinv2 : Inv m2 := by
      have hlen := hem2.len
      exact PrintSim.inv_of_out he.inv e1 e14 e2 hem2.size
        (by rw [hlen, e15]; simp only [List.length_singleton]; omega) e15 e18 e19
    refine ⟨⟨e16, e17, e14, e15⟩, Or.inr (Or.inr ⟨φ, Grows.refl φ m.heap _,
      keep_of_agree φ (fun i _ => by rw [e1]), ⟨e4, by rw [e5]; exact .unspecified,
        by rw [e1, e2, e3]; exact hk,
        he.frames hT hinv2 e6 (by rw [e2]) (fun i _ => by rw [e1])
          (fun i hi => absurd (show Used m.heap m.top.toNat i by rw [← e1, ← e2]; exact hi.2)
            hi.1) e7⟩,
      WorldRep.append (b := [b]) hw e8 e9 e10 e11 hem2,
      by show room m ≤ room m2 + _; unfold room; rw [e19, e14, e2]; omega,
      StepNew.of_eq e1 e2⟩)⟩
  · rw [emit_full hroom, fail_of_zero he.live, writeOut_failed (by show S_OUTPUT ≠ 0; decide)]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)⟩
    have h6 := hw.2.2.2.2.2.1
    show m.outCap.toNat < (w.out ++ [b]).length + 1
    simp only [List.length_append, List.length_singleton]; omega

/-- `read-char` and `peek-char` at the end of the console input: the end-of-file object. -/
theorem ports_rchar {c : Config} {r : Config × Demos.Scheme.Semantics.Ports.World} {p : UInt64}
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hmode : m.mode = APPLY) (hw : WorldRep src m w)
    (hstep : step names src m = { m with aux := p, mode := RCHAR })
    (hr : r = (.ret .eof k s, w)) :
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w r := by
  have hflags := hw.flags
  have h2 : step names src { m with aux := p, mode := RCHAR } =
      { m with aux := p, val := EOFV, mode := RETURN } := by
    rw [step_RCHAR src rfl]
    unfold Ports.readCharStep
    simp only [hflags]
    rfl
  have r2 := reach_first (src := src) (m := { m with aux := p, mode := RCHAR }) he.live
    (by show RCHAR ≠ DONE; decide)
    (by show RCHAR ≠ EVAL ∧ RCHAR ≠ RETURN ∧ RCHAR ≠ APPLY; decide) h2
  refine ⟨_, _, RuleReach.of_off he.live (not_done_of_apply hmode) hstep r2, ?_⟩
  rw [hr]
  refine StepEnd.io hw ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨⟨rfl, .eof, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩,
      by show room m ≤ room m + _; omega, StepNew.of_eq rfl rfl⟩⟩

end cases2


section cases3

variable {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap}
  {m : Machine} {s : State} {k : List Frame} {w : Demos.Scheme.Semantics.Ports.World}

theorem skipAtmosphere_end {p : UInt64} (hp : src.size ≤ p) : skipAtmosphere src p = p := by
  have hn : ¬ p < src.size := by
    rw [UInt64.le_iff_toNat_le] at hp; rw [UInt64.lt_iff_toNat_lt]; omega
  unfold skipAtmosphere
  rw [repeatWhile_stop0 (by simp [hn])]

/-- The reader at the end of the console input above a frame `R_BASE` of `read`: the end-of-file
object, the frame below, and the flags without those of a read from the console. -/
theorem readStep_base {mm : Machine} {F : Nat} (hpos : src.size ≤ mm.pos)
    (hflags : mm.flags = F_CIN_EOF ||| F_CONSOLE ||| MUTABLE) (hk : mm.k = ref F) (hF1 : 1 ≤ F)
    (hF : F < 2 ^ 61) (hkind : (mm.heap[F]!).kind = mkKind K_FRAME R_BASE 0)
    (hb : (mm.heap[F]!).b = 0) :
    ∃ lc lp tl lo, readStep names src mm = { mm with
      lcol := lc, lpos := lp, tloc := tl, loc := lo, k := (mm.heap[F]!).a, flags := F_CIN_EOF,
      val := EOFV, mode := RETURN } := by
  have hne : (ref F == NONE) = false := by
    rw [show NONE = ref 0 from rfl]
    simp only [beq_eq_false_iff_ne, ne_eq]
    rw [ref_inj hF (by omega)]; omega
  have hsub : subAt mm.heap (ref F) = R_BASE := by
    unfold subAt; rw [slotAt_ref _ hF, hkind]; exact subOf_mkKind (by decide) (by decide)
  have hge : (mm.pos ≥ src.size) = True := by
    apply propext; constructor
    · intro _; trivial
    · intro _; exact hpos
  unfold readStep
  simp only [skipAtmosphere_end hpos, hflags, hk, hne, hsub, hge,
    show ((F_CIN_EOF ||| F_CONSOLE ||| MUTABLE) &&& F_CIN_EOF == 0) = false from rfl,
    show (R_BASE == R_LIST) = false from rfl, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, if_false, if_true, beq_self_eq_true,
    Bool.true_and]
  unfold baseEnd
  simp only [fa_ref _ hF, fb_ref _ hF, hb, show ((0 : UInt64) == 1) = false from rfl,
    Bool.false_eq_true, if_false]
  exact ⟨_, _, _, _, rfl⟩

/-- `read` at the end of the console input: the end-of-file object, through a frame `R_BASE`. -/
theorem ports_read {c : Config} {r : Config × Demos.Scheme.Semantics.Ports.World}
    (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hmode : m.mode = APPLY) (hw : WorldRep src m w)
    (hstep : step names src m = { pushFrame m R_BASE 0 0 0 with
      flags := (pushFrame m R_BASE 0 0 0).flags ||| F_CONSOLE ||| MUTABLE, mode := READ })
    (hcost : 1 ≤ stepCost pc c) (hr : r = (.ret .eof k s, w)) :
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w r := by
  have hm := he.inv
  subst hr
  generalize hm2 : step names src m = m2 at hstep
  have r1 : RuleReach names src 1 m m2 := by
    rw [← hm2]; exact RuleReach.one he.live (not_done_of_apply hmode)
  have hkb : kindByte (mkKind K_FRAME R_BASE 0) = K_FRAME := kindByte_mkKind (by decide) (by decide)
  by_cases hroom : 0 < room m
  · have hok := allocSlot_ok hm hroom (mkKind K_FRAME R_BASE 0) m.k 0 0 0
    rw [pushFrame_ok hm hroom] at hstep
    have hsz : Fresh m 0 < m.heap.size := by rw [hm.size]; exact fresh_lt_cap hm hroom
    have hF61 : Fresh m 0 < 2 ^ 61 := by have := fresh_lt24 hm hroom; omega
    have hslot : m2.heap[Fresh m 0]! = ⟨mkKind K_FRAME R_BASE 0, m.k, 0, 0, 0⟩ := by
      rw [hstep]
      show (m.heap.set! (Fresh m 0) _)[Fresh m 0]! = _
      rw [set_get hsz, ite_eq_left rfl]
    obtain ⟨lc, lp, tl, lo, hrs⟩ := readStep_base (src := src) (mm := m2) (F := Fresh m 0)
      (by rw [hstep]; exact hw.2.2.1) (by rw [hstep]; show m.flags ||| _ ||| _ = _; rw [hw.flags])
      (by rw [hstep]) (fresh_pos hm 0) hF61 (by rw [hslot]) (by rw [hslot])
    have hstep2 := (step_READ src (by rw [hstep])).trans hrs
    generalize hm3 : step names src m2 = m3 at hstep2
    have r2 : ReachOff names src 1 m2 m3 := by
      rw [← hm3]
      exact ReachOff.one (by rw [hstep]; exact he.live) (by rw [hstep]; show READ ≠ DONE; decide)
        (by rw [hstep]; show READ ≠ EVAL ∧ READ ≠ RETURN ∧ READ ≠ APPLY; decide)
    refine ⟨_, m3, RuleReach.of_off he.live (not_done_of_apply hmode) hm2 r2, ?_⟩
    rw [hslot] at hstep2
    have hA : (allocSlot m (mkKind K_FRAME R_BASE 0) m.k 0 0 0).heap = m3.heap := by
      rw [hok, hstep2, hstep]
    have hAt : (allocSlot m (mkKind K_FRAME R_BASE 0) m.k 0 0 0).top = m3.top := by
      rw [hok, hstep2, hstep]
    have hroom3 : room (allocSlot m (mkKind K_FRAME R_BASE 0) m.k 0 0 0) = room m3 := by
      rw [hok, hstep2, hstep]; rfl
    have hag : ∀ i, Used m.heap m.top.toNat i → m3.heap[i]! = m.heap[i]! := fun i hi => by
      rw [← hA]; exact allocSlot_get_used hm _ _ _ _ _ hi
    have hle : m.top.toNat ≤ m3.top.toNat := by rw [← hAt]; exact allocSlot_top_le hm _ _ _ _ _
    have hinv3 : Inv m3 := by
      have := allocSlot_inv hm (mkKind_and_marked (k := K_FRAME) (s := R_BASE) (n := 0) (by decide)
        (by decide)) m.k 0 0 0
      rw [hok] at this
      exact this.of_eq (by rw [hstep2, hstep]) (by rw [hstep2, hstep]) (by rw [hstep2, hstep])
        (by rw [hstep2, hstep]) (by rw [hstep2, hstep]) (by rw [hstep2, hstep])
        (by rw [hstep2, hstep]) (by rw [hstep2, hstep])
    have hfr' : ∀ i, NewIn m m3 i →
        kindByte (m3.heap[i]!).kind = K_FRAME ∧ FrameFree (m3.heap[i]!).kind := by
      intro i hi
      have hu : Used (allocSlot m (mkKind K_FRAME R_BASE 0) m.k 0 0 0).heap
          (allocSlot m (mkKind K_FRAME R_BASE 0) m.k 0 0 0).top.toNat i := by
        rw [hA, hAt]; exact hi.2
      rcases (allocSlot_used hm hroom (by rw [hkb]; decide) m.k 0 0 0 i).mp hu with hu1 | rfl
      · exact absurd hu1 hi.1
      · rw [← hA, allocSlot_get hm hroom, ite_eq_left rfl]
        exact ⟨hkb, FrameFree.frame (by decide) (by decide) (by decide) (by decide)⟩
    have hfr : ∀ i, NewIn m m3 i → kindByte (m3.heap[i]!).kind = K_FRAME :=
      fun i hi => (hfr' i hi).1
    have hrm := allocSlot_room hm hroom (mkKind K_FRAME R_BASE 0) m.k 0 0 0
    have hkeep : Keep φ m.heap m.top.toNat m3.heap := keep_of_agree φ hag
    have hTr : ∀ wq pending rest, T φ m.heap m.top.toNat wq pending rest →
        T φ m3.heap m3.top.toNat wq pending rest := fun _ _ _ hr =>
      hT _ _ _ _ _ _ _ _ _ hkeep (Grows.refl φ m.heap _) hle hr
    have hk3 : m3.k = m.k := by rw [hstep2]
    have hv3 : m3.val = EOFV := by rw [hstep2]
    refine ⟨⟨by rw [hstep2, hstep], by rw [hstep2, hstep], by rw [hstep2, hstep],
      by rw [hstep2, hstep]⟩, Or.inr (Or.inr ⟨φ, Grows.refl φ m.heap _, hkeep,
      ⟨by rw [hstep2], by rw [hv3]; exact .eof,
        by rw [hk3]; exact hk.keep hTr hkeep (Grows.refl φ m.heap _) hle,
        he.frames hT hinv3 (by rw [hstep2, hstep]; exact he.live) hle hag hfr
          (by rw [hstep2, hstep])⟩, ?_, by omega,
      StepNew.of_frames hag hfr' he.links hle⟩)⟩
    have hc3 : consoleRegs m3 = consoleRegs m := by
      rw [hstep2, hstep]
      simp only [consoleRegs, hw.flags]
    exact hw.congr hc3
  · rw [pushFrame_eq, allocSlot_full hm (by omega), fail_of_zero he.live] at hstep
    refine ⟨1, m2, r1, ⟨by rw [hstep], by rw [hstep], by rw [hstep],
      by rw [hstep]⟩, Or.inl ⟨by rw [hstep], by rw [hstep], fun _ _ => by rw [hstep],
      Or.inl (by omega)⟩⟩

end cases3


section print

variable {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap}
  {m : Machine} {s : State} {k : List Frame} {w : Demos.Scheme.Semantics.Ports.World}

theorem PRegs.host {m₁ m₂ : Machine} (hr : PRegs m₁ m₂) : m₂.host = m₁.host := by rw [hr]
theorem PRegs.pos {m₁ m₂ : Machine} (hr : PRegs m₁ m₂) : m₂.pos = m₁.pos := by rw [hr]
theorem PRegs.syms {m₁ m₂ : Machine} (hr : PRegs m₁ m₂) : m₂.syms = m₁.syms := by rw [hr]

/-- `write` and `display` on one argument: the printer, then the unspecified value; or, for a
circular structure, the output limit or out of space. -/
theorem ports_print {d : Bool} {v : Val} {c : Config}
    {r : Config × Demos.Scheme.Semantics.Ports.World} {wv : UInt64}
    (hT : T.Stable) (hB : T.Bottom) (he : EvalOk φ T m s)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (hmode : m.mode = APPLY) (hw : WorldRep src m w)
    (hv : ValRep φ m.heap m.top.toNat T wv v)
    {fl : UInt64} (hfd : (fl &&& F_DISPLAY != 0) = d) (hfc : fl - (fl &&& F_DISPLAY) = F_CIN_EOF)
    (hstep : step names src m = { m with x := wv, aux := WRITEOUT, flags := fl, mode := PRINT })
    (hcost : ∀ b, Demos.Scheme.Semantics.Console.print d s v = some b → b.length < stepCost pc c)
    (hr : r = match Demos.Scheme.Semantics.Console.print d s v with
      | some b => (.ret .unspecified k s, { w with out := w.out ++ b })
      | none => (c, w)) :
    ∃ n m', RuleReach names src n m m' ∧ StepEndIO pc T src φ m m' c w r := by
  have hm := he.inv
  generalize hm1 : step names src m = m1 at hstep
  have r1 : ∀ {k m'}, ReachOff names src k m1 m' → RuleReach names src (k + 1) m m' :=
    RuleReach.of_off he.live (not_done_of_apply hmode) hm1
  have hfl := hw.flags
  have hp1 : PInv m.heap m.top.toNat d m1 := by
    rw [hstep]
    exact ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, he.live, le_rfl, fun _ _ => rfl, rfl,
      fun i h1 h2 => absurd h2 h1, hfd⟩
  have hmode1 : m1.mode = PRINT := by rw [hstep]
  have hx1 : m1.x = wv := by rw [hstep]
  have e_out : m1.out = m.out := by rw [hstep]
  have e_len : m1.outLen = m.outLen := by rw [hstep]
  have e_top : m1.top = m.top := by rw [hstep]
  have e_cap : m1.cap = m.cap := by rw [hstep]
  have e_ocap : m1.outCap = m.outCap := by rw [hstep]
  have e_mark : m1.outMark = m.outMark := by rw [hstep]
  have e_forms : m1.forms = m.forms := by rw [hstep]
  have e_rm : m1.runMode = m.runMode := by rw [hstep]
  have e_k : m1.k = m.k := by rw [hstep]
  have e_aux : m1.aux = WRITEOUT := by rw [hstep]
  have e_host : m1.host = m.host := by rw [hstep]
  have e_pos : m1.pos = m.pos := by rw [hstep]
  have e_syms : m1.syms = m.syms := by rw [hstep]
  have e_flags : m1.flags = fl := by rw [hstep]
  have hlenw := hw.2.2.2.2.2.1
  have hmarkw := hw.2.2.2.2.1
  rcases print_run (src := src) hT he.map he.store he.links hp1 hmode1 hx1 hv with
    ⟨b, hb, k1, m2, hr2, hend⟩ | ⟨hnone, k1, m2, hr2, hst2, hf2⟩
  · rw [hb] at hr
    subst hr
    have hcb := hcost b hb
    rcases hend with ⟨hpre, hmode2, hk2⟩ | ⟨hs2, hcap2, hf2⟩ | ⟨hs2, hcap2, hf2⟩
    · have hk2' : m2.k = m.k := by rw [hk2, e_k]
      have hpf : printFrame m2 = { m2 with mode := m2.aux } := printFrame_other (by
        rcases KontRep.top_frame hB hk with h | ⟨i, sub, n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · exact Or.inl (by rw [hk2', h])
        · refine Or.inr ⟨i, sub, n, by rw [hk2', h1], h2, by omega, ?_, h6, h7, h8, h9⟩
          have hs65 : sub < 65536 := by
            have : sub.toNat < 256 := h6
            show sub.toNat < 65536; omega
          rw [hpre.inv.agree i ⟨h2, h3, by rw [h5, kindByte_mkKind (by decide) hs65]; decide⟩]
          exact h5)
      generalize hm3 : step names src m2 = m3
      have hs3 : m3 = { m2 with mode := m2.aux } := by rw [← hm3, step_PRINTK src hmode2, hpf]
      have r3 : ReachOff names src 1 m2 m3 := by
        rw [← hm3]
        exact ReachOff.one hpre.inv.live (by rw [hmode2]; decide) (by rw [NoGc, hmode2]; decide)
      have hmode3 : m3.mode = WRITEOUT := by
        rw [hs3]; show m2.aux = _; rw [hpre.regs.aux, e_aux]
      have hst3 : m3.status = 0 := by rw [hs3]; exact hpre.inv.live
      have hh3 : m3.host = H_RUN := by
        rw [hs3]; show m2.host = _; rw [hpre.regs.host, e_host]; exact hw.1
      generalize hm4 : step names src m3 = m4
      have hs4 := writeOut_run hst3 hh3
      rw [← step_WRITEOUT src hmode3, hm4] at hs4
      have r4 : ReachOff names src 1 m3 m4 := by
        rw [← hm4]; exact ReachOff.one hst3 (by rw [hmode3]; decide)
          (by rw [NoGc, hmode3]; decide)
      have f_heap : m4.heap = m2.heap := by rw [hs4, hs3]
      have f_top : m4.top = m2.top := by rw [hs4, hs3]
      have f_k : m4.k = m.k := by rw [hs4, hs3]; exact hk2'
      have f_status : m4.status = 0 := by rw [hs4]; exact hst3
      have f_syms : m4.syms = m.syms := by
        rw [hs4, hs3]; show m2.syms = _; rw [hpre.regs.syms, e_syms]
      have f_host : m4.host = m.host := by
        rw [hs4, hs3]; show m2.host = _; rw [hpre.regs.host, e_host]
      have f_flags : m4.flags = F_CIN_EOF := by
        rw [hs4, hs3]
        show m2.flags - (m2.flags &&& F_DISPLAY) = _
        rw [hpre.regs.flags, e_flags]; exact hfc
      have f_pos : m4.pos = m.pos := by
        rw [hs4, hs3]; show m2.pos = _; rw [hpre.regs.pos, e_pos]
      have f_mark : m4.outMark = m4.outLen := by rw [hs4]
      have f_out : m4.out = m2.out := by rw [hs4, hs3]
      have f_len : m4.outLen = m2.outLen := by rw [hs4, hs3]
      have f_cap : m4.cap = m.cap := by rw [hs4, hs3]; show m2.cap = _; rw [hpre.regs.cap, e_cap]
      have f_ocap : m4.outCap = m.outCap := by
        rw [hs4, hs3]; show m2.outCap = _; rw [hpre.regs.outCap, e_ocap]
      have f_forms : m4.forms = m.forms := by
        rw [hs4, hs3]; show m2.forms = _; rw [hpre.regs.forms, e_forms]
      have f_rm : m4.runMode = m.runMode := by
        rw [hs4, hs3]; show m2.runMode = _; rw [hpre.regs.runMode, e_rm]
      have hinv2 := hpre.inv.inv
      have hinv4 : Inv m4 := hinv2.of_eq f_heap (by rw [f_cap, hpre.regs.cap, e_cap]) f_top f_out
        f_len (by rw [f_ocap, hpre.regs.outCap, e_ocap]) (by rw [hs4, hs3]) (by rw [hs4, hs3])
      have hagm : ∀ i, Used m.heap m.top.toNat i → m4.heap[i]! = m.heap[i]! := fun i hi => by
        rw [f_heap]; exact hpre.inv.agree i hi
      have htop4 : m.top.toNat ≤ m4.top.toNat := by rw [f_top]; exact hpre.inv.top
      have hfr4' : ∀ i, NewIn m m4 i →
          kindByte (m4.heap[i]!).kind = K_FRAME ∧ FrameFree (m4.heap[i]!).kind :=
        fun i hi => by
          rw [f_heap]
          exact hpre.inv.frames i hi.1 (by rw [← f_heap, ← f_top]; exact hi.2)
      have hfr4 : ∀ i, NewIn m m4 i → kindByte (m4.heap[i]!).kind = K_FRAME :=
        fun i hi => (hfr4' i hi).1
      have hkeep : Keep φ m.heap m.top.toNat m4.heap := keep_of_agree φ hagm
      have hTr : ∀ wq pending rest, T φ m.heap m.top.toNat wq pending rest →
          T φ m4.heap m4.top.toNat wq pending rest := fun _ _ _ hr =>
        hT _ _ _ _ _ _ _ _ _ hkeep (Grows.refl φ m.heap _) htop4 hr
      have hem : Emitted m m4 (wordsOf b) := hpre.out.congr e_out e_len f_out f_len
      have hroomb : room m ≤ room m4 + b.length := by
        have e1 : room m1 = room m := by rw [hstep]; rfl
        have e4 : room m4 = room m2 := by rw [hs4, hs3]; rfl
        have := hpre.cost
        omega
      refine ⟨_, m4, r1 ((hr2.trans r3).trans r4),
        ⟨f_forms, f_rm, f_cap, f_ocap⟩, Or.inr (Or.inr ⟨φ, Grows.refl φ m.heap _, hkeep,
        ⟨by rw [hs4], by rw [show m4.val = UNSPEC by rw [hs4]]; exact .unspecified,
          by rw [f_k]; exact hk.keep hTr hkeep (Grows.refl φ m.heap _) htop4,
          he.frames hT hinv4 f_status htop4 hagm hfr4 f_syms⟩,
        WorldRep.append hw f_host f_flags f_pos f_mark hem, by omega,
        StepNew.of_frames hagm hfr4' he.links htop4⟩)⟩
    · refine ⟨_, m2, r1 hr2, ⟨hf2.forms.trans e_forms,
        hf2.runMode.trans e_rm, hf2.cap.trans e_cap, hf2.outCap.trans e_ocap⟩,
        Or.inr (Or.inl ⟨hs2, Or.inl ?_⟩)⟩
      rw [e_ocap, e_len] at hcap2
      show m.outCap.toNat < (w.out ++ b).length + 1
      rw [List.length_append]; omega
    · refine ⟨_, m2, r1 hr2, ⟨hf2.forms.trans e_forms,
        hf2.runMode.trans e_rm, hf2.cap.trans e_cap, hf2.outCap.trans e_ocap⟩,
        Or.inl ⟨hs2, hf2.outMark.trans e_mark, fun i hi => ?_, Or.inl ?_⟩⟩
      · rw [hf2.below i (by rw [e_len, ← hmarkw]; exact hi), e_out]
      · have e1 : room m1 = room m := by rw [hstep]; rfl
        omega
  · rw [hnone] at hr
    subst hr
    rcases hst2 with hs2 | hs2
    · exact ⟨_, m2, r1 hr2, ⟨hf2.forms.trans e_forms,
        hf2.runMode.trans e_rm, hf2.cap.trans e_cap, hf2.outCap.trans e_ocap⟩,
        Or.inr (Or.inl ⟨hs2, Or.inr rfl⟩)⟩
    · exact ⟨_, m2, r1 hr2, ⟨hf2.forms.trans e_forms,
        hf2.runMode.trans e_rm, hf2.cap.trans e_cap, hf2.outCap.trans e_ocap⟩,
        Or.inl ⟨hs2, hf2.outMark.trans e_mark,
          fun i hi => by rw [hf2.below i (by rw [e_len, ← hmarkw]; exact hi), e_out], Or.inr rfl⟩⟩

end print


/-! ## The family's calls -/

theorem portCall_print {mm : Machine} {p : UInt64} (hp : p = O_WRITE ∨ p = O_DISPLAY)
    (hn : mm.nargs = UInt64.ofNat 1) :
    Ports.apply mm p = { mm with
      x := fa mm.heap mm.args, aux := WRITEOUT,
      flags := if p == O_DISPLAY then mm.flags ||| F_DISPLAY else mm.flags, mode := PRINT } := by
  rcases hp with rfl | rfl <;>
    simp [Ports.apply, Ports.portCall, hn, O_WRITE, O_DISPLAY, O_WRITECHAR, O_ISEOF]

theorem portCall_extra {mm : Machine} {p : UInt64}
    (hp : (p = O_WRITE ∨ p = O_DISPLAY ∨ p = O_WRITECHAR) ∧ mm.nargs = UInt64.ofNat 2 ∨
      (p = O_NEWLINE ∨ p = O_READ ∨ p = O_READCHAR ∨ p = O_PEEKCHAR) ∧
        mm.nargs = UInt64.ofNat 1) :
    Ports.apply mm p = runError mm M_TYPE 0 := by
  rcases hp with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · rcases hp with rfl | rfl | rfl <;>
      simp [Ports.apply, Ports.portCall, hn, runError, O_WRITE, O_DISPLAY, O_WRITECHAR,
    O_ISEOF]
  · rcases hp with rfl | rfl | rfl | rfl <;>
      simp [Ports.apply, Ports.portCall, hn, runError, O_WRITE, O_DISPLAY, O_WRITECHAR, O_NEWLINE,
        O_READ, O_READCHAR, O_PEEKCHAR, O_ISEOF]

theorem portCall_rchar {mm : Machine} {p : UInt64} (hp : p = O_READCHAR ∨ p = O_PEEKCHAR)
    (hn : mm.nargs = UInt64.ofNat 0) : Ports.apply mm p = { mm with aux := p, mode := RCHAR } := by
  rcases hp with rfl | rfl <;>
    simp [Ports.apply, Ports.portCall, hn, O_WRITE, O_DISPLAY, O_WRITECHAR, O_NEWLINE, O_READ,
      O_READCHAR, O_PEEKCHAR, O_ISEOF]

theorem portCall_read {mm : Machine} (hn : mm.nargs = UInt64.ofNat 0) :
    Ports.apply mm O_READ = { pushFrame mm R_BASE 0 0 0 with
      flags := (pushFrame mm R_BASE 0 0 0).flags ||| F_CONSOLE ||| MUTABLE, mode := READ } := by
  simp [Ports.apply, Ports.portCall, hn, O_WRITE, O_DISPLAY, O_WRITECHAR, O_NEWLINE, O_READ,
    O_ISEOF]

theorem portCall_newline {mm : Machine} (hn : mm.nargs = UInt64.ofNat 0) :
    Ports.apply mm O_NEWLINE = Ports.writeOut (emit mm (10 : UInt8).toUInt64) := by
  simp [Ports.apply, Ports.portCall, hn, O_WRITE, O_DISPLAY, O_WRITECHAR, O_NEWLINE, O_ISEOF]

theorem portCall_writeChar {mm : Machine} (hn : mm.nargs = UInt64.ofNat 1) :
    Ports.apply mm O_WRITECHAR = if isChar (fa mm.heap mm.args) then
      Ports.writeOut (emit mm (charCode (fa mm.heap mm.args))) else runError mm M_TYPE 0 := by
  simp [Ports.apply, Ports.portCall, hn, runError, O_WRITE, O_DISPLAY, O_WRITECHAR,
    O_ISEOF]

theorem portCall_isEof (mm : Machine) :
    Ports.apply mm O_ISEOF = returnVal mm (boolV (fa mm.heap mm.args == EOFV)) := rfl

/-- The world of `read` at the end of the console input. -/
theorem read_world (w : Demos.Scheme.Semantics.Ports.World) (h : w.inp = []) :
    ({ w with inp := [], pos := (Demos.Scheme.Semantics.skipAtmosphere false w.pos w.inp).1 } :
      Demos.Scheme.Semantics.Ports.World) = w := by
  cases w with
  | mk out inp pos =>
    simp only at h
    subst h
    rfl

/-- The hypothesis of the family of ports, input, and output. -/
theorem ports_sim : PrimSim portsCost isPorts := by
  intro T src φ m tag p args k s w hT hB hp hc hw
  obtain ⟨op, rfl⟩ := hp
  obtain ⟨hmode, hfv, ha, hn, hlen, hk, he⟩ := hc
  obtain ⟨c, hval, hpr, htag⟩ := hfv.prim_inv
  obtain ⟨hcode, har, hbelow⟩ := hpr.ports
  subst hcode
  have htag' : tag = Demos.Scheme.Semantics.primTag (.ports op) :=
    he.map.inj _ _ _ htag (he.map.prims _ _ hpr)
  subst htag'
  have hstep : step names src m = applyPrim names m (portCode op) := by
    rw [step_APPLY names src hmode, applyStep_prim hpr.lt hval]
  rw [applyPrim_ports, har, hn, arityBounds_test hbelow hlen] at hstep
  have hinp : w.inp = [] := hw.2.2.2.1
  have hfl := hw.flags
  show ∃ n m', RuleReach names src n m m' ∧ StepEndIO portsCost T src φ m m' _ w
    (if op.arity.accepts args.length then Demos.Scheme.Semantics.Ports.applyIO
      Demos.Scheme.Semantics.Console.print Demos.Scheme.Semantics.Numeric.fixnum op args k s w
     else (.fault (.error .arity), w))
  by_cases hacc : op.arity.accepts args.length = true
  swap
  · rw [if_neg hacc]
    simp only [Bool.not_eq_true] at hacc
    simp only [hacc, Bool.not_false, if_true] at hstep
    exact ports_error (e := .arity) he hmode hw hstep (fun _ h => nomatch h) rfl
  rw [if_pos hacc]
  simp only [hacc, Bool.not_true, Bool.false_eq_true, if_false] at hstep
  have extra : ∀ {r : Config × Demos.Scheme.Semantics.Ports.World},
      Ports.apply m (portCode op) = runError m M_TYPE 0 → r = (.fault (.error .wrongType), w) →
      ∃ n m', RuleReach names src n m m' ∧ StepEndIO portsCost T src φ m m'
        (.apply (.proc (Demos.Scheme.Semantics.primTag (.ports op)) (.prim (.ports op))) args k s)
        w r := fun ha hr =>
    ports_error (e := .wrongType) he hmode hw (hstep.trans ha) (fun _ h => nomatch h) hr
  have hworld : ∀ (op : Demos.Scheme.Semantics.Ports.Op), op = .read →
      Demos.Scheme.Semantics.Ports.applyIO Demos.Scheme.Semantics.Console.print
        Demos.Scheme.Semantics.Numeric.fixnum op [] k s w = (.ret .eof k s, w) := by
    rintro _ rfl
    cases w with
    | mk out inp pos =>
      simp only at hinp
      subst hinp
      rfl
  cases op with
  | write =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
    · obtain ⟨q, hq, hq61, hva, _, _⟩ := ArgList.one_inv ha
      have hx : fa m.heap m.args = (m.heap[q]!).a := by rw [hq, fa_ref _ hq61]
      refine ports_print (d := false) (fl := m.flags) hT hB he hk hmode hw hva
        (by rw [hfl]; decide) (by rw [hfl]; decide)
        (hstep.trans ((portCall_print (Or.inl rfl) hn).trans ?_)) (fun b hb => ?_) rfl
      · rw [hx]; simp [O_WRITE, O_DISPLAY]
      · simp only [stepCost, portsCost, hb, Option.map_some, Option.getD_some]; omega
    · exact extra (portCall_extra (Or.inl ⟨Or.inl rfl, hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | display =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
    · obtain ⟨q, hq, hq61, hva, _, _⟩ := ArgList.one_inv ha
      have hx : fa m.heap m.args = (m.heap[q]!).a := by rw [hq, fa_ref _ hq61]
      refine ports_print (d := true) (fl := m.flags ||| F_DISPLAY) hT hB he hk hmode hw hva
        (by rw [hfl]; decide) (by rw [hfl]; decide)
        (hstep.trans ((portCall_print (Or.inr rfl) hn).trans ?_)) (fun b hb => ?_) rfl
      · rw [hx]; simp [O_DISPLAY]
      · simp only [stepCost, portsCost, hb, Option.map_some, Option.getD_some]; omega
    · exact extra (portCall_extra (Or.inl ⟨Or.inr (Or.inl rfl), hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | writeChar =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
    · obtain ⟨q, hq, hq61, hva, _, _⟩ := ArgList.one_inv ha
      have hx : fa m.heap m.args = (m.heap[q]!).a := by rw [hq, fa_ref _ hq61]
      have hs := hstep.trans (portCall_writeChar hn)
      rw [hx] at hs
      generalize hwa : (m.heap[q]!).a = wa at hva hs
      by_cases hch : ∃ ch, a = .char ch
      · obtain ⟨ch, rfl⟩ := hch
        cases hva with
        | char hc =>
          have h1 : isChar (charWord ch) = true := by unfold isChar; rw [tag_charWord]; rfl
          rw [if_pos h1, charCode_of_charWord] at hs
          exact ports_byte hT he hk hmode hw hs rfl
      · have h1 : isChar wa = false := by
          unfold isChar; rw [hva.class.1]
          cases a with
          | char ch => exact absurd ⟨ch, rfl⟩ hch
          | proc _ q => cases q <;> rfl
          | _ => rfl
        rw [if_neg (by simp [h1])] at hs
        refine ports_error (e := .wrongType) he hmode hw hs (fun _ h => nomatch h) ?_
        cases a with
        | char ch => exact absurd ⟨ch, rfl⟩ hch
        | _ => rfl
    · exact extra (portCall_extra (Or.inl ⟨Or.inr (Or.inr rfl), hn⟩)) (by cases a <;> rfl)
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | newline =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact ports_byte hT he hk hmode hw (hstep.trans (portCall_newline hn)) rfl
    · exact extra (portCall_extra (Or.inr ⟨Or.inl rfl, hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | read =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact ports_read hT he hk hmode hw (hstep.trans (portCall_read hn))
        (by simp only [stepCost]; omega) (hworld .read rfl)
    · exact extra (portCall_extra (Or.inr ⟨Or.inr (Or.inl rfl), hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | readChar =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact ports_rchar he hk hmode hw (hstep.trans (portCall_rchar (Or.inl rfl) hn))
        (by simp [Demos.Scheme.Semantics.Ports.applyIO, hinp])
    · exact extra (portCall_extra (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | peekChar =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact ports_rchar he hk hmode hw (hstep.trans (portCall_rchar (Or.inr rfl) hn))
        (by simp [Demos.Scheme.Semantics.Ports.applyIO, hinp])
    · exact extra (portCall_extra (Or.inr ⟨Or.inr (Or.inr (Or.inr rfl)), hn⟩)) rfl
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
  | isEofObject =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc
    · obtain ⟨q, hq, hq61, hva, _, _⟩ := ArgList.one_inv ha
      have hx : fa m.heap m.args = (m.heap[q]!).a := by rw [hq, fa_ref _ hq61]
      have hs := hstep.trans (portCall_isEof m)
      rw [hx, hva.eq_eof_iff] at hs
      refine ⟨_, _, RuleReach.of_off he.live (not_done_of_apply hmode) hs (.refl _), ?_⟩
      have key := StepEnd.io (pc := portsCost)
        (c := .apply (.proc (Demos.Scheme.Semantics.primTag (.ports .isEofObject))
          (.prim (.ports .isEofObject))) [a] k s) hw
        (stepEnd_ret hk he (.bool (match a with | .eof => true | _ => false)))
      cases a <;> exact key
    · simp [Demos.Scheme.Semantics.Ports.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts] at hacc

end Demos.Scheme.Refinement
