module

public import Demos.Scheme.Refinement.PrepBase
public import Demos.Scheme.Refinement.ExpandAll

@[expose] public section

/-! The proof of `PrepSpec`, the preparation of the program in mode 2 (part R7).

From the end of the reading, the step from `TOP` (`prepStart`) starts the walk of the program's
pairs in the mode `PREP`.  Each datum takes one step from `PREP` (`prepNext`), which calls
`topExpand` at the datum's word, and `topSpec` gives the end of the expansion.  One more step
writes the entry into the pair's field `a` and returns to `PREP` (`prep_datum`): `prepAdd` after
the chain of forms in `TOPCODE`, or `prepError` after a syntax error in `PREPERR`, which first
allocates the node `C_SYNERR`.  The induction over the data (`prep_loop`) runs from a datum to the
end of the list.  Its conclusion holds the evolution of the arena over that run (`PrepEv`), which
writes only the pairs of the data from that datum on, so the entries of the earlier data, the
representations of the data, and the facts of the reading survive it.

Every slot in use stays fixed (`PrepAt.fixed`).  The reading leaves its slots fixed
(`ReadOk.fixed`), and `TopEnd` states that the expansion's new slots are fixed and that it keeps
the slots in use before it.  `prepAdd` writes the word of a code node in use, or `NONE`, into field
`a` of an immutable pair.  The node `C_SYNERR` traces its fields `a`, a duplicate's symbol or
`NONE`, and `b`, `NONE`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm SyntaxError)

/-! ## Registers and steps -/

theorem PrepRegs.refl (m : Machine) : PrepRegs m m := rfl

theorem PrepRegs.trans {m M M' : Machine} (h1 : PrepRegs m M) (h2 : PrepRegs M M') :
    PrepRegs m M' := by
  unfold PrepRegs at *
  rw [h2, h1]

theorem PrepRegs.of_exp_loc {m m' : Machine} {l : UInt64} (h : ExpRegs { m with loc := l } m') :
    PrepRegs m m' := by
  unfold ExpRegs at h
  unfold PrepRegs
  rw [h]

theorem prepRegs_prepAdd (m : Machine) (v : UInt64) : PrepRegs m (prepAdd m v) := rfl

theorem prepRegs_alloc {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    PrepRegs m (allocSlot m kind a b c d) := by
  by_cases h : 0 < room m
  · rw [allocSlot_ok hm h]; rfl
  · rw [allocSlot_full hm (by omega)]
    unfold fail
    split <;> rfl

theorem allocSlot_args {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).args = m.args := by
  by_cases h : 0 < room m
  · rw [allocSlot_ok hm h]
  · rw [allocSlot_full hm (by omega)]
    unfold fail
    split <;> rfl

theorem step_TOP (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = TOP)
    (hr : m.runMode = 2) : step names src m = prepStart m := by
  unfold step
  simp [hm, hr, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ,
    CASECL, TOPWALK, TOP]

theorem step_TOPCODE (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = TOPCODE) (hr : m.runMode = 2) : step names src m = prepAdd m m.val := by
  unfold step
  simp [hm, hr, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ,
    CASECL, TOPWALK, TOP, TOPCODE]

theorem step_PREP (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine} (hm : m.mode = PREP) :
    step names src m = prepNext m := by
  unfold step
  simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ, CASECL,
    TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT, PRINT, PRINTK, LINE, RCHAR, WRITEOUT, RTOP, WAIT,
    FORMDONE, PREP]

theorem step_PREPERR (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = PREPERR) : step names src m = prepError m := by
  unfold step
  simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND, EXP_QQ, CASECL,
    TOPWALK, TOP, TOPCODE, CONV, CONVK, M1NEXT, PRINT, PRINTK, LINE, RCHAR, WRITEOUT, RTOP, WAIT,
    FORMDONE, PREP, PREPERR]

theorem prepCost_cons (d : Datum) (ds : List Datum) :
    prepCost (d :: ds) = topCost d + 1 + prepCost ds := by
  simp [prepCost]

/-! ## Fixed slots -/

/-- The word of a chain of top-level forms refers to its first cell, or to no slot. -/
theorem TopChainRep.anchored {h h' : Array Slot} {t t' : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {w : UInt64} {fs : List TopForm}
    (hc : TopChainRep h t N K w fs) (hN : ∀ i, N i → Used h' t' i) : Anchored h' t' w := by
  cases hc with
  | nil => exact Anchored.none
  | cons hat _ _ => rw [hat.1]; exact anchored_ref (hN _ hat.2.2.1) (by have := hat.2.2.2.1; omega)

/-- Steps that keep the slots in use, do not decrease `top`, and leave the slots they allocate
fixed keep every slot in use fixed. -/
theorem SlotsFixed.extend {m m' : Machine} (hS : SlotsFixed m) (htop : m.top.toNat ≤ m'.top.toNat)
    (hag : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!)
    (hnew : ∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) : SlotsFixed m' := by
  have hU : ∀ j, Used m.heap m.top.toNat j → Used m'.heap m'.top.toNat j := fun j hj =>
    ⟨hj.1, by have := hj.2.1; omega, by rw [hag j hj]; exact hj.2.2⟩
  intro i hi
  by_cases hm : Used m.heap m.top.toNat i
  · exact (hS i hm).mono hU (hag i hm)
  · exact hnew i ⟨hm, hi⟩

/-- A write of a fixed slot with the same kind word over a slot keeps every slot in use fixed. -/
theorem fixed_set {h : Array Slot} {t p : Nat} {s : Slot} (hS : ∀ i, Used h t i → SlotFixed h t i)
    (hsz : p < h.size) (hk : s.kind = (h[p]!).kind) (hs : FixedSlot h t s) :
    ∀ i, Used (h.set! p s) t i → SlotFixed (h.set! p s) t i := by
  have hget := set_get hsz s
  have hkind : ∀ j : Nat, ((h.set! p s)[j]!).kind = (h[j]!).kind := fun j => by
    by_cases e : j = p
    · rw [hget, ite_eq_left e, e, hk]
    · rw [hget, ite_eq_right e]
  have hU : ∀ j, Used h t j → Used (h.set! p s) t j := fun j hj =>
    ⟨hj.1, hj.2.1, by rw [hkind]; exact hj.2.2⟩
  intro i hi
  have hi0 : Used h t i := ⟨hi.1, hi.2.1, by rw [← hkind]; exact hi.2.2⟩
  by_cases e : i = p
  · have hs' : FixedSlot (h.set! p s) t (h.set! p s)[i]! := by
      rw [hget, ite_eq_left e]; exact hs.mono hU
    exact hs'
  · exact (hS i hi0).mono hU (by rw [hget, ite_eq_right e])

/-- The irritant of a duplicate refers to its symbol, a slot in use. -/
theorem SynErr.anchored_dup {h : Array Slot} {t : Nat} {st d : UInt64} {e : SyntaxError}
    (hs : SynErr h t st d e) (hd : st = S_SYNTAX + M_DUPLICATE) : Anchored h t d := by
  cases e with
  | duplicate _ => exact hs.2.anchored
  | keyword _ | badForm _ | unsupported _ | misplaced _ =>
    rw [hs.1] at hd; exact absurd hd (by decide)
  | _ => rw [show st = _ from hs] at hd; exact absurd hd (by decide)

/-- The node `C_SYNERR` that `prepError` allocates is fixed: it traces its fields `a`, the irritant
of a duplicate or `NONE`, and `b`, `NONE`. -/
theorem FixedSlot.synErr {h : Array Slot} {t : Nat} {l st d : UInt64}
    (hd : st = S_SYNTAX + M_DUPLICATE → Anchored h t d) :
    FixedSlot h t ⟨mkKind K_CODE C_SYNERR l,
      if st == S_SYNTAX + M_DUPLICATE then d else NONE, NONE, st, d⟩ := by
  refine FixedSlot.mk' (FixedKind.codeAt C_SYNERR l) (fun _ => ?_) (fun _ => Anchored.none)
    (fun hf => absurd ((traced_count (by decide) (by decide)).mp hf) (by unfold Traced; decide))
    (fun hf => absurd ((traced_count (by decide) (by decide)).mp hf) (by unfold Traced; decide))
  split
  · exact hd (beq_iff_eq.mp ‹_›)
  · exact Anchored.none

/-! ## The machine in the mode `PREP` -/

/-- A machine of the preparation in the mode `PREP` above no frame, with the symbols of the program
below `t0` and none from `t0`, and every slot in use fixed. -/
structure PrepAt (t0 : Nat) (M : Machine) : Prop where
  inv : Inv M
  live : M.status = 0
  mode : M.mode = PREP
  k : M.k = NONE
  runMode : M.runMode = 2
  t0_pos : 1 ≤ t0
  t0_le : t0 ≤ M.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL
  syms : SymsUnique M.heap M.top.toNat
  fixed : SlotsFixed M

theorem prepAdd_eq {M : Machine} {p : Nat} (hf : M.forms = ref p) (hp : p < 2 ^ 61)
    (v : UInt64) :
    prepAdd M v = { M with heap := M.heap.set! p ⟨(M.heap[p]!).kind, v, (M.heap[p]!).b,
      (M.heap[p]!).c, (M.heap[p]!).d⟩, forms := (M.heap[p]!).b, mode := PREP } := by
  simp only [prepAdd, hf, setA_eq M hp, fb_ref_eq M.heap hp]

/-- The end of a datum's preparation: from a machine `M2` whose arena keeps the slots in use at
`M`, with every slot in use fixed, and holds the datum's entry at `M2.val`, `prepAdd` writes the
entry into field `a` of the pair `p` and returns to `PREP` at the next pair. -/
theorem prep_finish {t0 : Nat} {M M2 : Machine} {p : Nat} {d : Datum} (hM : PrepAt t0 M)
    (hu : Used M.heap M.top.toNat p) (hpair : kindByte (M.heap[p]!).kind = K_PAIR)
    (hp61 : p < 2 ^ 61) (hd : DatumRep M.heap M.top.toNat (M.heap[p]!).a d)
    (hp : p ∉ footList M.heap (M.heap[p]!).a d) (hinv2 : Inv M2) (hst2 : M2.status = 0)
    (hk2 : M2.k = NONE) (hrm2 : M2.runMode = 2) (hf2 : M2.forms = ref p)
    (hev : PrepEv (fun _ => False) M.heap M.top.toNat M2.heap M2.top.toNat)
    (hfix2 : SlotsFixed M2) (hva : Anchored M2.heap M2.top.toNat M2.val)
    (hx : PrepXEntry M2.heap M2.top.toNat M2.val (M.heap[p]!).a d) :
    PrepAt t0 (prepAdd M2 M2.val) ∧ (prepAdd M2 M2.val).forms = (M.heap[p]!).b ∧
      room (prepAdd M2 M2.val) = room M2 ∧
      PrepEv (· = p) M.heap M.top.toNat (prepAdd M2 M2.val).heap (prepAdd M2 M2.val).top.toNat ∧
      PrepXEntry (prepAdd M2 M2.val).heap (prepAdd M2 M2.val).top.toNat
        ((prepAdd M2 M2.val).heap[p]!).a (M.heap[p]!).a d ∧
      PrepRegs M2 (prepAdd M2 M2.val) ∧ (prepAdd M2 M2.val).args = M2.args := by
  have hu2 : Used M2.heap M2.top.toNat p := hev.used hu
  have e2 : M2.heap[p]! = M.heap[p]! := hev.same p hu id
  have hsz : p < M2.heap.size := by
    rw [hinv2.size]; have := hu2.1; have := hu2.2.1; have := hinv2.top_le; omega
  have hreg := prepRegs_prepAdd M2 M2.val
  have hargs : (prepAdd M2 M2.val).args = M2.args := rfl
  rw [prepAdd_eq hf2 hp61] at hreg hargs ⊢
  have hget : ∀ j, (M2.heap.set! p ⟨(M2.heap[p]!).kind, M2.val, (M2.heap[p]!).b, (M2.heap[p]!).c,
      (M2.heap[p]!).d⟩)[j]! = if j = p then ⟨(M2.heap[p]!).kind, M2.val, (M2.heap[p]!).b,
      (M2.heap[p]!).c, (M2.heap[p]!).d⟩ else M2.heap[j]! := fun j => set_get hsz _ j
  have hinv1 : Inv { M2 with heap := M2.heap.set! p ⟨(M2.heap[p]!).kind, M2.val, (M2.heap[p]!).b,
      (M2.heap[p]!).c, (M2.heap[p]!).d⟩ } :=
    inv_set hinv2 (not_free_of_kind hinv2 hu2.2.2) fun hlt => hinv2.unmarked p hlt
  have hevA : PrepEv (· = p) M2.heap M2.top.toNat (M2.heap.set! p ⟨(M2.heap[p]!).kind, M2.val,
      (M2.heap[p]!).b, (M2.heap[p]!).c, (M2.heap[p]!).d⟩) M2.top.toNat := by
    refine ⟨le_rfl, fun i _ hi => by rw [hget, ite_eq_right hi], fun i _ hi => ?_,
      fun i hu' hn => ?_⟩
    · subst hi; rw [hget, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
    · have hi : i ≠ p := fun e => hn (e ▸ hu2)
      have hk := hu'.2.2
      rw [hget, ite_eq_right hi] at hk
      exact absurd ⟨hu'.1, hu'.2.1, hk⟩ hn
  have hevT : PrepEv (· = p) M.heap M.top.toNat (M2.heap.set! p ⟨(M2.heap[p]!).kind, M2.val,
      (M2.heap[p]!).b, (M2.heap[p]!).c, (M2.heap[p]!).d⟩) M2.top.toNat :=
    hev.trans hevA fun _ h => h.elim
  have hP : PrepEv.Cells (· = p) M.heap M.top.toNat := fun i hi _ => hi ▸ hpair
  have hP2 : PrepEv.Cells (· = p) M2.heap M2.top.toNat := fun i hi _ => by
    subst hi; rw [e2]; exact hpair
  have hagd : ∀ j ∈ footList M.heap (M.heap[p]!).a d, M2.heap[j]! = M.heap[j]! := fun j hj =>
    hev.same j (hd.foot_used j hj).1 id
  have hd2 : DatumRep M2.heap M2.top.toNat (M.heap[p]!).a d :=
    hd.move (fun _ _ hs => hev.symObj (fun _ h _ => h.elim) hs) hev.top hagd
  have hfe : footList M2.heap (M.heap[p]!).a d = footList M.heap (M.heap[p]!).a d :=
    hd.footList_congr hagd
  refine ⟨⟨hinv1.of_eq rfl rfl rfl rfl rfl rfl, hst2, rfl, hk2, hrm2, hM.t0_pos,
    le_trans hM.t0_le hevT.top, hevT.noSyms hM.t0_pos hM.noSyms, hevT.symsUnique hP hM.syms,
    fixed_set hfix2 hsz rfl (((hfix2 p hu2).of_eq rfl).setA hva)⟩,
    by rw [e2], rfl, hevT, ?_, hreg, hargs⟩
  have hx' := PrepXEntry.move hevA hP2 hd2 (fun j hj e => hp (by rw [← hfe]; exact e ▸ hj)) hx
  show PrepXEntry _ _ ((M2.heap.set! p _)[p]!).a _ d
  rw [hget, ite_eq_left rfl]
  exact hx'

/-- One datum of the preparation: from the mode `PREP` at the pair `p`, the expansion of its datum
and the step that writes its entry reach the mode `PREP` at the next pair, or the outcome *out of
space* when fewer than `topCost d + 1` slots are free. -/
theorem prep_datum (names : Array UInt64) (src : LeanExe.Bytes) {t0 : Nat} {M : Machine} {p : Nat}
    {n : UInt64} {d : Datum} (hM : PrepAt t0 M) (ho : Obj M.top.toNat M.forms p)
    (hkind : (M.heap[p]!).kind = mkKind K_PAIR 0 n)
    (hd : DatumRep M.heap M.top.toNat (M.heap[p]!).a d)
    (htree : (footList M.heap (M.heap[p]!).a d).Nodup)
    (hp : p ∉ footList M.heap (M.heap[p]!).a d) (hsize : datumSize d < 2 ^ 24) :
    ∃ k M1, ReachOff names src k M M1 ∧ PrepRegs M M1 ∧ M1.args = M.args ∧
      ((M1.status = S_SPACE ∧ room M < topCost d + 1) ∨
        (PrepAt t0 M1 ∧ M1.forms = (M.heap[p]!).b ∧ room M ≤ room M1 + (topCost d + 1) ∧
          PrepEv (· = p) M.heap M.top.toNat M1.heap M1.top.toNat ∧
          PrepXEntry M1.heap M1.top.toNat (M1.heap[p]!).a (M.heap[p]!).a d)) := by
  have hp61 : p < 2 ^ 61 := by have := ho.2.2.2; omega
  have hpair : kindByte (M.heap[p]!).kind = K_PAIR := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  have hu : Used M.heap M.top.toNat p := ho.used (by rw [hpair]; decide)
  have hisp : isPair M.heap M.forms = true := by
    rw [ho.1]; unfold isPair isKind kindAt
    rw [isRef_ref hp61, ite_eq_left rfl, slotAt_ref M.heap hp61, hpair]; rfl
  have hfa : fa M.heap M.forms = (M.heap[p]!).a := by rw [ho.1, fa_ref_eq _ hp61]
  have hstep : step names src M =
      topExpand { M with loc := countOf (slotAt M.heap M.forms).kind } (M.heap[p]!).a := by
    rw [step_PREP names src hM.mode]
    unfold prepNext
    simp only [hisp, hfa, ite_true]
  generalize countOf (slotAt M.heap M.forms).kind = l at hstep
  have hstart : ExpStart t0 { { M with loc := l } with x := (M.heap[p]!).a, env := NONE } d [] :=
    { inv := hM.inv.of_eq rfl rfl rfl rfl rfl rfl
      live := hM.live
      t0_pos := hM.t0_pos
      t0_le := hM.t0_le
      noSyms := hM.noSyms
      syms := hM.syms
      data := hd
      scope := .nil
      len := by simp only [List.length_nil, Nat.zero_add]; exact hsize
      depth := fun h => absurd h (by show M.mode ≠ EXP_QQ; rw [hM.mode]; decide)
      tree := htree }
  obtain ⟨n1, M', hrun, hregs, hend, hlits⟩ :=
    topSpec names src t0 d { M with loc := l } (M.heap[p]!).a hstart (Or.inl hM.k)
  have hregs' : M' = _ := hregs
  have hf' : M'.forms = M.forms := by have := congrArg Machine.forms hregs'; exact this
  have hrm' : M'.runMode = 2 := by
    have := congrArg Machine.runMode hregs'; exact this.trans hM.runMode
  have hargs' : M'.args = M.args := by have := congrArg Machine.args hregs'; exact this
  have hpr : PrepRegs M M' := PrepRegs.of_exp_loc hregs
  have hrun0 : ReachOff names src (n1 + 1) M M' :=
    .next hM.live (by rw [hM.mode]; decide)
      ⟨by rw [hM.mode]; decide, by rw [hM.mode]; decide, by rw [hM.mode]; decide⟩
      (by rw [hstep]; exact hrun)
  have hevx : (∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) →
      PrepEv (fun _ => False) M.heap M.top.toNat M'.heap M'.top.toNat := fun hag =>
    ⟨hend.top_le, fun i hu _ => hag i hu, fun _ _ h => h.elim, fun i hu hn => hend.plain i ⟨hn, hu⟩⟩
  rcases hend.out with ⟨hsp, hroom⟩ | ⟨fs, hr, hst', hmode', hk', hroom, hag, hnew, hc⟩ |
      ⟨err, hr, hroom, hag, hnew, hsyn⟩
  · exact ⟨n1 + 1, M', hrun0, hpr, hargs',
      Or.inl ⟨hsp, by change room M < topCost d at hroom; omega⟩⟩
  · -- The chain of the datum's forms in `TOPCODE`.
    have hev := hevx hag
    have hfix' : SlotsFixed M' := SlotsFixed.extend (m := { M with loc := l }) hM.fixed
      hend.top_le hag hnew
    have hsym : ∀ w s, SymObj M'.heap M.top.toNat w s → SymObj M'.heap M'.top.toNat w s :=
      fun _ _ hs => hs.mono hend.top_le
    have hfe : footList M'.heap (M.heap[p]!).a d = footList M.heap (M.heap[p]!).a d :=
      hd.footList_congr fun j hj => hag j (hd.foot_used j hj).1
    obtain ⟨hnd, hin⟩ := hlits fs hr hst'
    obtain ⟨hc', -⟩ := TopChainRep.moveIn (h' := M'.heap) (t' := M'.top.toNat)
      (tc' := M'.top.toNat)
      (N' := fun i => 1 ≤ i ∧ NewIn { M with loc := l } M' i ∧ kindByte (M'.heap[i]!).kind = K_CODE)
      (Q := FootIn M.heap (M.heap[p]!).a d)
      (fun i h1 hi hk => ⟨h1, hi, hk⟩) (fun _ _ _ _ => rfl) hsym
      (fun _ _ hd' _ => hd'.move hsym hend.top_le fun _ _ => rfl) (fun _ _ => rfl) hc hin
    have hx : PrepXEntry M'.heap M'.top.toNat M'.val (M.heap[p]!).a d := by
      unfold PrepXEntry
      rw [hr]
      exact ⟨⟨_, fun i hi => ⟨hi.2.1.2.2.1, hi.2.2⟩, hc'⟩, hnd, fun j hj => by
        show j ∈ footList M'.heap _ d
        rw [hfe]; exact hin j hj⟩
    have hstep' : step names src M' = prepAdd M' M'.val := step_TOPCODE names src hmode' hrm'
    obtain ⟨hA, hB, hC, hD, hE, hF, hG⟩ := prep_finish hM hu hpair hp61 hd hp hend.inv hst'
      (hk'.trans hM.k) hrm' (hf'.trans ho.1) hev hfix' (hc.anchored fun _ hi => hi.2) hx
    refine ⟨n1 + 1 + 1, prepAdd M' M'.val, hrun0.trans (by
        rw [← hstep']
        exact ReachOff.one hst' (by rw [hmode']; decide)
          ⟨by rw [hmode']; decide, by rw [hmode']; decide, by rw [hmode']; decide⟩),
      hpr.trans hF, hG.trans hargs', Or.inr ⟨hA, hB, ?_, hD, hE⟩⟩
    rw [hC]; change room M ≤ room M' + topCost d at hroom; omega
  · -- A syntax error in `PREPERR`.
    obtain ⟨hst', hmode', hse⟩ : M'.status = 0 ∧ M'.mode = PREPERR ∧
        SynErr M'.heap M'.top.toNat M'.val M'.detail err := by
      rcases hsyn with ⟨hne, _, _⟩ | ⟨_, h1, h2, h3⟩
      · exact absurd hrm' hne
      · exact ⟨h1, h2, h3⟩
    have hev := hevx hag
    have hfix' : SlotsFixed M' := SlotsFixed.extend (m := { M with loc := l }) hM.fixed
      hend.top_le hag hnew
    have hstep' : step names src M' = prepError M' := step_PREPERR names src hmode'
    have hrun1 : ReachOff names src (n1 + 1 + 1) M (prepError M') :=
      hrun0.trans (by
        rw [← hstep']
        exact ReachOff.one hst' (by rw [hmode']; decide)
          ⟨by rw [hmode']; decide, by rw [hmode']; decide, by rw [hmode']; decide⟩)
    have hinvk : Inv { M' with k := NONE } := hend.inv.of_eq rfl rfl rfl rfl rfl rfl
    generalize hA : allocSlot { M' with k := NONE } (mkKind K_CODE C_SYNERR M'.loc)
      (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail = A
    have hpe : prepError M' = prepAdd A A.val := by rw [← hA]; rfl
    have hregA : PrepRegs M' A := by
      rw [← hA]; exact (show PrepRegs M' { M' with k := NONE } from rfl).trans
        (prepRegs_alloc hinvk _ _ _ _ _)
    have hargsA : A.args = M'.args := by rw [← hA]; exact allocSlot_args hinvk _ _ _ _ _
    rw [hpe] at hrun1
    by_cases h0 : room M' = 0
    · -- The record of the error finds no free slot.
      have hAs : A.status = S_SPACE := by
        rw [← hA, allocSlot_full hinvk h0, fail_of_zero (m := { M' with k := NONE }) hst']
      refine ⟨_, _, hrun1, hpr.trans (hregA.trans (prepRegs_prepAdd A A.val)), ?_,
        Or.inl ⟨hAs, ?_⟩⟩
      · exact (show (prepAdd A A.val).args = A.args from rfl).trans (hargsA.trans hargs')
      · change room M ≤ room M' + topCost d at hroom; omega
    · have hpos : 0 < room { M' with k := NONE } := by change 0 < room M'; omega
      have hkb0 : kindByte (mkKind K_CODE C_SYNERR M'.loc) = K_CODE :=
        kindByte_mkKind (by decide) (by decide)
      have hok := allocSlot_ok hinvk hpos (mkKind K_CODE C_SYNERR M'.loc)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have hget := allocSlot_get hinvk hpos (mkKind K_CODE C_SYNERR M'.loc)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have hused := allocSlot_used hinvk hpos (by rw [hkb0]; decide)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have hval := allocSlot_val hinvk hpos (mkKind K_CODE C_SYNERR M'.loc)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have hroomA := allocSlot_room hinvk hpos (mkKind K_CODE C_SYNERR M'.loc)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have hinvA := allocSlot_inv hinvk
        (mkKind_and_marked (k := K_CODE) (s := C_SYNERR) (n := M'.loc) (by decide) (by decide))
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      have htopA := allocSlot_top_le hinvk (mkKind K_CODE C_SYNERR M'.loc)
        (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) NONE M'.val M'.detail
      rw [hA] at hok hget hused hval hroomA hinvA htopA
      generalize hq : Fresh { M' with k := NONE } 0 = q at hok hget hused hval
      have hq1 : 1 ≤ q := hq ▸ fresh_pos hinvk 0
      have hqc : q < M'.cap.toNat := hq ▸ fresh_lt_cap hinvk hpos
      have hev2 : PrepEv (fun _ => False) M'.heap M'.top.toNat A.heap A.top.toNat := by
        refine ⟨htopA, fun i hu _ => ?_, fun _ _ h => h.elim, fun i hu hn => ?_⟩
        · have hiq : i ≠ q := by
            intro e; subst e; rw [← hq] at hu; exact fresh_not_used hinvk 0 hu
          rw [hget, ite_eq_right hiq]
        · rcases (hused i).mp hu with hu0 | e
          · exact absurd hu0 hn
          · rw [hget, ite_eq_left e]; show PrepPlain (kindByte (mkKind K_CODE C_SYNERR M'.loc))
            rw [hkb0]; unfold PrepPlain; decide
      have hevA := hev.trans hev2 fun _ h => h
      have hstA : A.status = 0 := by rw [hok]; exact hst'
      have hkA : A.k = NONE := by rw [hok]
      have hrmA : A.runMode = 2 := by rw [hok]; exact hrm'
      have hfA : A.forms = ref p := by rw [hok]; exact hf'.trans ho.1
      have hx : PrepXEntry A.heap A.top.toNat A.val (M.heap[p]!).a d := by
        unfold PrepXEntry
        rw [hr]
        refine ⟨q, M'.loc, ⟨hval, hq1, ((hused q).mpr (Or.inr rfl)).2.1, by
            have := hend.inv.cap_le; omega⟩,
          by rw [hget, ite_eq_left rfl], by rw [hget, ite_eq_left rfl], ?_, ?_⟩
        · rw [hget, ite_eq_left rfl]
          show (if M'.val == S_SYNTAX + M_DUPLICATE then M'.detail else NONE) =
            if M'.val = S_SYNTAX + M_DUPLICATE then M'.detail else NONE
          by_cases hc : M'.val = S_SYNTAX + M_DUPLICATE <;> simp [hc]
        · rw [hget, ite_eq_left rfl]
          exact hse.transfer fun _ _ hs => hev2.symObj (fun _ h _ => h.elim) hs
      have hUA : ∀ j, Used M'.heap M'.top.toNat j → Used A.heap A.top.toNat j := fun _ hj =>
        hev2.used hj
      have hqA : Used A.heap A.top.toNat q := (hused q).mpr (Or.inr rfl)
      have hfixA : SlotsFixed A := by
        intro i hi
        rcases (hused i).mp hi with hi0 | e
        · exact (hfix' i hi0).mono hUA (hev2.same i hi0 id)
        · have hs : FixedSlot A.heap A.top.toNat A.heap[q]! := by
            rw [hget, ite_eq_left rfl]
            exact (FixedSlot.synErr fun hd => hse.anchored_dup hd).mono hUA
          rw [e]; exact hs
      have hvA : Anchored A.heap A.top.toNat A.val := by
        rw [hval]; exact anchored_ref hqA (by have := hend.inv.cap_le; omega)
      obtain ⟨hA1, hB1, hC1, hD1, hE1, hF1, hG1⟩ := prep_finish hM hu hpair hp61 hd hp hinvA hstA
        hkA hrmA hfA hevA hfixA hvA hx
      refine ⟨_, _, hrun1, hpr.trans (hregA.trans hF1),
        hG1.trans (hargsA.trans hargs'), Or.inr ⟨hA1, hB1, ?_, hD1, hE1⟩⟩
      rw [hC1, hroomA]
      change room M ≤ room M' + topCost d at hroom
      change ¬ room M' = 0 at h0
      change room M ≤ room M' - 1 + (topCost d + 1)
      omega

/-! ## The induction over the data -/

/-- The preparation of the data `ds` from the pair `M.forms`: the outcome *out of space* only when
fewer than `prepCost ds` slots are free, or the mode `PREP` after the last pair, with the prepared
program from the first pair, at most `prepCost ds` slots allocated, and an evolution of the arena
that writes only the data's pairs. -/
theorem prep_loop (names : Array UInt64) (src : LeanExe.Bytes) (t0 : Nat) :
    ∀ (ds : List Datum) (M : Machine), PrepAt t0 M →
      ProgRep M.heap M.top.toNat M.forms ds → (progFoot M.heap M.forms ds).Nodup →
      (∀ d ∈ ds, datumSize d < 2 ^ 24) →
      ∃ n M', ReachOff names src n M M' ∧ PrepRegs M M' ∧ M'.args = M.args ∧
        ((M'.status = S_SPACE ∧ room M < prepCost ds) ∨
          (PrepAt t0 M' ∧ M'.forms = NILV ∧ room M ≤ room M' + prepCost ds ∧
            PrepEv (· ∈ progCells M.heap M.forms ds) M.heap M.top.toNat M'.heap M'.top.toNat ∧
            PrepX M'.heap M'.top.toNat M.forms ds (progFoot M.heap M.forms ds)))
  | [], M, hM, hr, _, _ => by
    have hf : M.forms = NILV := hr.nil_inv
    refine ⟨0, M, .refl M, PrepRegs.refl M, rfl, Or.inr ⟨hM, hf, by simp [prepCost], ?_, ?_⟩⟩
    · exact PrepEv.refl _ _ _
    · rw [hf]; exact .nil
  | d :: rest, M, hM, hr, hnd, hsz => by
    obtain ⟨p, n, ho, hkind, hd, hrest⟩ := hr.cons_inv
    have hp61 : p < 2 ^ 61 := by have := ho.2.2.2; omega
    have hw : M.forms = ref p := ho.1
    have hpair : kindByte (M.heap[p]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hu : Used M.heap M.top.toNat p := ho.used (by rw [hpair]; decide)
    have hfoot : progFoot M.heap M.forms (d :: rest) = p :: (footList M.heap (M.heap[p]!).a d ++
        progFoot M.heap (M.heap[p]!).b rest) := by
      rw [hw]
      show refIdx (ref p) :: (footList M.heap (M.heap[refIdx (ref p)]!).a d ++
        progFoot M.heap (M.heap[refIdx (ref p)]!).b rest) = _
      rw [refIdx_ref_eq hp61]
    have hcells : progCells M.heap M.forms (d :: rest) =
        p :: progCells M.heap (M.heap[p]!).b rest := by
      rw [hw]
      show refIdx (ref p) :: progCells M.heap (M.heap[refIdx (ref p)]!).b rest = _
      rw [refIdx_ref_eq hp61]
    rw [hfoot] at hnd
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨htree, hndrest, hdisj⟩ := List.nodup_append.mp hnd'
    obtain ⟨k1, M1, hrun1, hregs1, hargs1, hout1⟩ := prep_datum names src hM ho hkind hd htree
      (fun h => hpn (List.mem_append_left _ h)) (hsz d List.mem_cons_self)
    rcases hout1 with ⟨hsp, hroom1⟩ | ⟨hM1, hf1, hroom1, hev1, hx1⟩
    · exact ⟨k1, M1, hrun1, hregs1, hargs1, Or.inl ⟨hsp, by rw [prepCost_cons]; omega⟩⟩
    have hP1 : PrepEv.Cells (· = p) M.heap M.top.toNat := fun i hi _ => hi ▸ hpair
    obtain ⟨hrest1, hpf, hpc⟩ := ProgRep.move (fun _ _ hs => hev1.symObj hP1 hs) hev1.top hrest
      fun j hj => hev1.same j (hrest.foot_used j hj) fun e =>
        hpn (List.mem_append_right _ (e ▸ hj))
    rw [← hf1] at hrest1 hpf hpc
    obtain ⟨k2, M', hrun2, hregs2, hargs2, hout2⟩ := prep_loop names src t0 rest M1 hM1 hrest1
      (by rw [hpf, hf1]; exact hndrest) fun d' hd' => hsz d' (List.mem_cons_of_mem _ hd')
    rcases hout2 with ⟨hsp, hroom2⟩ | ⟨hM', hf', hroom2, hev2, hpx⟩
    · exact ⟨k1 + k2, M', hrun1.trans hrun2, hregs1.trans hregs2, hargs2.trans hargs1,
        Or.inl ⟨hsp, by rw [prepCost_cons]; omega⟩⟩
    rw [hpc, hf1] at hev2
    rw [hpf, hf1] at hpx
    have hev : PrepEv (· ∈ progCells M.heap M.forms (d :: rest)) M.heap M.top.toNat M'.heap
        M'.top.toNat := by
      rw [hcells]
      exact (hev1.mono fun i hi => List.mem_cons.mpr (Or.inl hi)).trans
        (hev2.mono fun i hi => List.mem_cons_of_mem _ hi) fun _ h => h
    have hnotc : p ∉ progCells M.heap (M.heap[p]!).b rest := fun h =>
      hpn (List.mem_append_right _ (progCells_mem _ _ _ p h))
    have hu1 : Used M1.heap M1.top.toNat p := hev1.used hu
    have e2 : M'.heap[p]! = M1.heap[p]! := hev2.same p hu1 hnotc
    obtain ⟨ek1, eb1⟩ := hev1.cell p hu rfl
    have hP2 : PrepEv.Cells (· ∈ progCells M.heap (M.heap[p]!).b rest) M1.heap M1.top.toNat :=
      fun i hi _ => by
        have hi' : i ∈ progCells M1.heap M1.forms rest := by rw [hpc, hf1]; exact hi
        exact hrest1.cells i hi'
    have hagd1 : ∀ j ∈ footList M.heap (M.heap[p]!).a d, M1.heap[j]! = M.heap[j]! := fun j hj =>
      hev1.same j (hd.foot_used j hj).1 fun e => hpn (List.mem_append_left _ (e ▸ hj))
    have hd1 : DatumRep M1.heap M1.top.toNat (M.heap[p]!).a d :=
      hd.move (fun _ _ hs => hev1.symObj hP1 hs) hev1.top hagd1
    have hfe1 : footList M1.heap (M.heap[p]!).a d = footList M.heap (M.heap[p]!).a d :=
      hd.footList_congr hagd1
    have hnotd : ∀ j ∈ footList M1.heap (M.heap[p]!).a d,
        ¬ j ∈ progCells M.heap (M.heap[p]!).b rest := fun j hj hc => by
      rw [hfe1] at hj
      exact hdisj j hj j (progCells_mem _ _ _ j hc) rfl
    have hx' : PrepXEntry M'.heap M'.top.toNat (M1.heap[p]!).a (M.heap[p]!).a d :=
      PrepXEntry.move hev2 hP2 hd1 hnotd hx1
    have hP : PrepEv.Cells (· ∈ progCells M.heap M.forms (d :: rest)) M.heap M.top.toNat :=
      fun i hi _ => hr.cells i hi
    have hagd : ∀ j ∈ footList M.heap (M.heap[p]!).a d, M'.heap[j]! = M.heap[j]! := fun j hj =>
      hev.same j (hd.foot_used j hj).1 (by
        rw [hcells]
        intro hc
        rcases List.mem_cons.mp hc with e | hc
        · exact hpn (List.mem_append_left _ (e ▸ hj))
        · exact hdisj j hj j (progCells_mem _ _ _ j hc) rfl)
    have hd' : DatumRep M'.heap M'.top.toNat (M.heap[p]!).a d :=
      hd.move (fun _ _ hs => hev.symObj hP hs) hev.top hagd
    have hfe : footList M'.heap (M.heap[p]!).a d = footList M.heap (M.heap[p]!).a d :=
      hd.footList_congr hagd
    refine ⟨k1 + k2, M', hrun1.trans hrun2, hregs1.trans hregs2, hargs2.trans hargs1,
      Or.inr ⟨hM', hf', ?_, hev, ?_⟩⟩
    · rw [prepCost_cons]; omega
    · rw [hfoot, hw]
      have hpx' := PrepX.cons (w := ref p) (n := n)
        ((show Obj M.top.toNat (ref p) p from hw ▸ ho).mono hev.top)
        (by rw [e2, ek1, hkind]) hd' (by rw [e2]; exact hx') (by rw [e2, eb1]; exact hpx)
      rw [hfe] at hpx'
      exact hpx'

/-! ## The statement -/

/-- The statement of the preparation (part R7) holds of the machine. -/
theorem prepSpec : PrepSpec := by
  intro names src m ds hrm hinv hread hsize
  have hstep : step names src m = prepStart m := step_TOP names src hread.mode hrm
  have hM0 : PrepAt m.top.toNat (prepStart m) :=
    ⟨hinv.of_eq rfl rfl rfl rfl rfl rfl, hread.live, rfl, hread.k, hrm, hinv.top_pos, le_rfl,
      fun _ h1 h2 => absurd h2 (by change ¬ _ < m.top.toNat; omega), hread.syms, hread.fixed⟩
  obtain ⟨n, M', hrun, hregs, hargs, hout⟩ :=
    prep_loop names src m.top.toNat ds (prepStart m) hM0 hread.forms hread.tree hsize
  refine ⟨n + 1, M', .next hread.live (by rw [hread.mode]; decide)
    ⟨by rw [hread.mode]; decide, by rw [hread.mode]; decide, by rw [hread.mode]; decide⟩
    (by rw [hstep]; exact hrun), (show PrepRegs m (prepStart m) from rfl).trans hregs, ?_⟩
  rcases hout with ⟨hsp, hroom⟩ | ⟨hM', hf', hroom, hev, hpx⟩
  · exact Or.inl ⟨hsp, hroom⟩
  · have hP : PrepEv.Cells (· ∈ progCells m.heap m.forms ds) m.heap m.top.toNat :=
      fun i hi _ => hread.forms.cells i hi
    have hsyms : M'.syms = m.syms := by
      have := congrArg Machine.syms (show M' = _ from hregs); exact this
    refine Or.inr ⟨hM'.mode, hf', hM'.k, hroom, progFoot m.heap m.forms ds,
      ⟨hM'.inv, hM'.live, ?_, hread.tree, hev.symsUnique hP hread.syms,
        hev.readSyms hP hread.symsOk, ?_, hev.chunkLinks hP hread.links, hev.vecPad hP hread.pad,
        hev.chunkEnds hP hread.ends, hM'.fixed⟩⟩
    · rw [hargs]; exact hpx
    · rw [hsyms]; exact hev.symChain hP hread.chain

end Demos.Scheme.Refinement
