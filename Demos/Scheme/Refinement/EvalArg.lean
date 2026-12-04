module

public import Demos.Scheme.Refinement.EvalCall

@[expose] public section

/-! Steps that only allocate, and the rules of an operator's and an operand's value (§4.1.3).

`Ext m m'` states that `m'` extends `m`: the slots in use in `m` and slot 0 unchanged, new slots
that are no symbols, no code nodes, no frames `E_TOP` or `E_GDEF`, for a frame `E_GSET`, with
the symbol of a code node in use, for a string or a vector, with its chain of chunks ending at
`NONE`, and for a vector, with its padding 0 (`NewSlot.Ok`), no decided outcome, the registers
that every step keeps, and the start of the chain of symbols.  Every relation and the invariants
of evaluation survive it, so a rule that allocates several slots composes its allocations with
`Ext.trans` and states the contents of the allocated slots alone.

The operator's value goes to the call when there are no operands, and otherwise to the first
operand's evaluation under the frames `E_FNV` and `E_ARG`.  The value of an operand joins the
values so far in a fresh pair, the machine's list of the arguments, last first: the call follows
when no operand is left, and otherwise the next operand's evaluation under a fresh frame `E_ARG`
that holds the longer list. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Extensions of the arena -/

/-- `m'` extends `m`: the shape, no decided outcome, the slots in use in `m` and slot 0 unchanged,
new slots that are no symbols, the registers that every step keeps, the start of the chain of
symbols, the links of chunks, and new slots that meet `NewSlot.Ok`. -/
structure Ext (m m' : Machine) : Prop where
  inv : Inv m'
  live : m'.status = 0
  top : m.top.toNat ≤ m'.top.toNat
  agree : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!
  zero : m'.heap[0]! = m.heap[0]!
  noSym : ∀ i, NewIn m m' i → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  regs : EvalRegs m m'
  syms : m'.syms = m.syms
  links : ChunkLinks m.heap m.top.toNat → ChunkLinks m'.heap m'.top.toNat
  newOk : ∀ i, NewIn m m' i → NewSlot.Ok m'.heap m'.top.toNat i

namespace Ext

theorem refl {m : Machine} (hm : Inv m) (hl : m.status = 0) : Ext m m :=
  ⟨hm, hl, le_rfl, fun _ _ => rfl, rfl, fun _ h => absurd h.2 h.1, ⟨rfl, rfl, rfl, rfl⟩, rfl, id,
    fun _ h => absurd h.2 h.1⟩

/-- A slot in use at the start of an extension is in use at its end. -/
theorem used {m m' : Machine} (he : Ext m m') {i : Nat} (hi : Used m.heap m.top.toNat i) :
    Used m'.heap m'.top.toNat i :=
  ⟨hi.1, by have := he.top; have := hi.2.1; omega, by rw [he.agree i hi]; exact hi.2.2⟩

theorem trans {m₁ m₂ m₃ : Machine} (h₁ : Ext m₁ m₂) (h₂ : Ext m₂ m₃) : Ext m₁ m₃ where
  inv := h₂.inv
  live := h₂.live
  top := le_trans h₁.top h₂.top
  agree i hi := by rw [h₂.agree i (h₁.used hi), h₁.agree i hi]
  zero := by rw [h₂.zero, h₁.zero]
  noSym i hi := by
    by_cases hu : Used m₂.heap m₂.top.toNat i
    · rw [h₂.agree i hu]; exact h₁.noSym i ⟨hi.1, hu⟩
    · exact h₂.noSym i ⟨hu, hi.2⟩
  regs := by
    obtain ⟨a1, b1, c1, d1⟩ := h₁.regs
    obtain ⟨a2, b2, c2, d2⟩ := h₂.regs
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩
  syms := h₂.syms.trans h₁.syms
  links hl := h₂.links (h₁.links hl)
  newOk i hi := by
    by_cases hu : Used m₂.heap m₂.top.toNat i
    · exact (h₁.newOk i ⟨hi.1, hu⟩).transfer h₂.top h₂.agree hu
    · exact h₂.newOk i ⟨hu, hi.2⟩

/-- A change of the registers that the invariants do not read.  The free list keeps its equation
by `rfl` at every use that leaves it. -/
theorem congr {m m' m'' : Machine} (he : Ext m m') (h1 : m''.heap = m'.heap)
    (h2 : m''.cap = m'.cap) (h3 : m''.top = m'.top) (h4 : consoleRegs m'' = consoleRegs m')
    (h7 : m''.status = m'.status) (h8 : m''.forms = m'.forms) (h9 : m''.runMode = m'.runMode)
    (h10 : m''.syms = m'.syms) (h11 : m''.free = m'.free := by rfl)
    (h12 : m''.nfree = m'.nfree := by rfl) : Ext m m'' where
  inv := he.inv.of_eq h1 h2 h3 (congrArg (·.2.1) h4) (congrArg (·.2.2.1) h4)
    (congrArg Prod.fst h4) h11 h12
  live := by rw [h7]; exact he.live
  top := by rw [h3]; exact he.top
  agree i hi := by rw [h1]; exact he.agree i hi
  zero := by rw [h1]; exact he.zero
  noSym i hi := by
    have hi' : NewIn m m' i := by unfold NewIn at hi ⊢; rw [h1, h3] at hi; exact hi
    rw [h1]; exact he.noSym i hi'
  regs := by
    obtain ⟨a, b, c, d⟩ := he.regs
    exact ⟨h8.trans a, h9.trans b, h2.trans c, h4.trans d⟩
  syms := h10.trans he.syms
  links hl := by rw [h1, h3]; exact he.links hl
  newOk i hi := by
    have hi' : NewIn m m' i := by unfold NewIn at hi ⊢; rw [h1, h3] at hi; exact hi
    rw [h1, h3]; exact he.newOk i hi'

/-- An allocation of a slot that is no symbol and no frame of the top level, of a definition, or
of an assignment. -/
theorem alloc {m : Machine} (hm : Inv m) (hl : m.status = 0) (h : 0 < room m) {kind : UInt64}
    (hk : Plain (kindByte kind)) (a b c d : UInt64) (hmk : kind &&& MARKED = 0 := by decide)
    (hf : FrameFree kind := by exact FrameFree.of_kind (by decide)) :
    Ext m (allocSlot m kind a b c d) := by
  obtain ⟨hinv, ht, hag, h0, hns, -⟩ := allocSlot_core hm h hk hmk a b c d
  obtain ⟨hst, hsy, hregs, -⟩ := allocSlot_regs hm h kind a b c d
  exact ⟨hinv, by rw [hst]; exact hl, ht, hag, h0, fun i hi => by rw [(hns i hi).2]; exact hk.1,
    hregs, hsy, allocSlot_links hm h hk a b c d, NewSlot.alloc hm h hk hf a b c d⟩

variable {φ : LocMap} {T : TopRel} {m m' : Machine}

theorem keep (he : Ext m m') (φ : LocMap) : Keep φ m.heap m.top.toNat m'.heap :=
  keep_of_agree φ he.agree

theorem topRel (hT : T.Stable) (he : Ext m m') : ∀ w pending rest,
    T φ m.heap m.top.toNat w pending rest → T φ m'.heap m'.top.toNat w pending rest :=
  fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (he.keep φ) (Grows.refl φ m.heap _) he.top hr

theorem val (hT : T.Stable) (he : Ext m m') {w : UInt64} {v : Val}
    (hv : ValRep φ m.heap m.top.toNat T w v) : ValRep φ m'.heap m'.top.toNat T w v :=
  hv.keep (he.topRel hT) (he.keep φ) (Grows.refl φ m.heap _) he.top

theorem args (hT : T.Stable) (he : Ext m m') {w : UInt64} {vs : List Val}
    (hv : ArgList φ m.heap m.top.toNat T w vs) : ArgList φ m'.heap m'.top.toNat T w vs :=
  hv.keep (he.topRel hT) (he.keep φ) (Grows.refl φ m.heap _) he.top

theorem kont (hT : T.Stable) (he : Ext m m') {w : UInt64} {k : List Frame}
    (hk : KontRep φ m.heap m.top.toNat T w k) : KontRep φ m'.heap m'.top.toNat T w k :=
  hk.keep (he.topRel hT) (he.keep φ) (Grows.refl φ m.heap _) he.top

theorem env (he : Ext m m') {w : UInt64} {ρ : Env} (hv : EnvRep φ m.heap m.top.toNat w ρ) :
    EnvRep φ m'.heap m'.top.toNat w ρ :=
  hv.keep (he.keep φ) (fun _ _ e => e) he.top

theorem code (he : Ext m m') {σ : List Var} {w : UInt64} {e : Expr}
    (hc : RunCode φ m.heap m.top.toNat σ w e) : RunCode φ m'.heap m'.top.toNat σ w e :=
  hc.keep (he.keep φ) (fun _ _ e => e) he.top

theorem chain (he : Ext m m') {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : RunChain φ m.heap m.top.toNat σ w es) : RunChain φ m'.heap m'.top.toNat σ w es :=
  hc.keep (he.keep φ) (fun _ _ e => e) he.top

theorem frame (he : Ext m m') {w : UInt64} {i : Nat} {sub n : UInt64}
    (hf : FrameAt m.heap m.top.toNat w i sub n) (hs : sub < 65536) :
    FrameAt m'.heap m'.top.toNat w i sub n ∧ m'.heap[i]! = m.heap[i]! :=
  hf.keep (he.keep (fun _ => none)) he.top hs

theorem evalOk (hT : T.Stable) (he : Ext m m') {s : State} (hev : EvalOk φ T m s) :
    EvalOk φ T m' s :=
  hev.extend hT he.inv he.live he.top he.agree he.noSym he.syms he.links

/-- The facts of the end of a rule whose steps only extend the arena, when the links of the old
arena end at slots in use. -/
theorem stepNew (he : Ext m m') (hl : ChunkLinks m.heap m.top.toNat) : StepNew m m' :=
  ⟨fun i hi => (he.newOk i hi).1, fun i hi => (he.newOk i hi).2.1,
    SymsAssigned.of_kind fun i hu _ => by rw [he.agree i hu],
    VecPadAll.of_ext he.agree (fun i hi => (he.newOk i hi).1) hl, he.top⟩

end Ext

/-- A frame pushed while a slot is free: an extension with the frame at the slot of the
allocation, the continuation register on it, and one slot fewer free. -/
theorem pushFrameN_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) (h : 0 < room m)
    (sub n b c d : UInt64) (hsub : sub < 65536)
    (hf : FrameFree (mkKind K_FRAME sub n) :=
      by exact FrameFree.frame (by decide) (by decide) (by decide) (by decide)) :
    Ext m (pushFrameN m sub n b c d) ∧
    (pushFrameN m sub n b c d).heap[Fresh m 0]! = ⟨mkKind K_FRAME sub n, m.k, b, c, d⟩ ∧
    (pushFrameN m sub n b c d).k = ref (Fresh m 0) ∧
    Fresh m 0 < (pushFrameN m sub n b c d).top.toNat ∧
    room (pushFrameN m sub n b c d) = room m - 1 ∧
    Fresh (pushFrameN m sub n b c d) 0 = Fresh m 1 := by
  have hxa := Ext.alloc hm hl h (kind := mkKind K_FRAME sub n)
    (by rw [kindByte_frame sub n hsub]; decide) m.k b c d (mkKind_and_marked (by decide) hsub) hf
  refine ⟨hxa.congr rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (allocSlot m (mkKind K_FRAME sub n) m.k b c d).heap[Fresh m 0]! = _
    rw [allocSlot_get hm h, if_pos rfl]
  · show (allocSlot m (mkKind K_FRAME sub n) m.k b c d).val = _
    exact allocSlot_val hm h _ _ _ _ _
  · show Fresh m 0 < (allocSlot m (mkKind K_FRAME sub n) m.k b c d).top.toNat
    exact fresh_lt_allocSlot_top hm h _ _ _ _ _
  · show room (allocSlot m (mkKind K_FRAME sub n) m.k b c d) = _
    exact allocSlot_room hm h _ _ _ _ _
  · show Fresh (allocSlot m (mkKind K_FRAME sub n) m.k b c d) 0 = _
    exact allocSlot_fresh hm h _ _ _ _ _ 0

/-- A step that only allocates, ending in a machine that represents the next configuration. -/
theorem stepEnd_ext {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} (he : Ext m m') (hl : ChunkLinks m.heap m.top.toNat)
    (hc : ConfigRep φ T m' c') (hcost : room m ≤ room m' + stepCost pc c) :
    StepEnd pc T φ m m' c c' :=
  ⟨φ, Grows.refl φ m.heap _, he.keep φ, he.regs, Or.inr ⟨hc, hcost, he.stepNew hl⟩⟩

/-- A step that runs out of space after allocations that kept the slots in use. -/
theorem stepEnd_space {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} (hag : ∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!)
    (hst : m'.status = S_SPACE) (hregs : EvalRegs m m')
    (hcap : room m < stepCost pc c) : StepEnd pc T φ m m' c c' :=
  ⟨φ, Grows.refl φ m.heap _, keep_of_agree φ hag, hregs, Or.inl ⟨hst, hcap⟩⟩

/-- A slot that is not in use holds no location's content. -/
theorem MapOk.not_touch {φ : LocMap} {h : Array Slot} {t i : Nat} (hφ : MapOk φ h t)
    (hi : ¬ Used h t i) (f : Fin 4) : ¬ Touch φ i f := by
  rintro ⟨l, hl | ⟨k, hl, _⟩⟩
  · exact hi (hφ.below l _ i hl rfl)
  · exact hi (hφ.below l _ i hl rfl)

/-- A fresh pair, on a slot that was not in use under the map's arena, whose car represents `v` and
whose cdr is the list `vs`, is the list `v :: vs` of the machine's own work. -/
theorem ArgList.fresh {φ : LocMap} {h0 h : Array Slot} {t0 t' : Nat} {T : TopRel}
    (hφ : MapOk φ h0 t0) {i : Nat} (hpos : 1 ≤ i) (hfree : ¬ Used h0 t0 i) (hi : i < t')
    (hi24 : i < 2 ^ 24) (hkb : kindByte (h[i]!).kind = K_PAIR) {v : Val} {vs : List Val}
    (hv : ValRep φ h t' T (h[i]!).a v) (hvs : ArgList φ h t' T (h[i]!).b vs) :
    ArgList φ h t' T (ref i) (v :: vs) :=
  .cons ⟨rfl, hpos, hi, hi24⟩ hkb (hφ.not_touch hfree) hv hvs

theorem KontRep.arg_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {f : Val} {done : List Val} {rest : List Expr} {ρ : Env} {k : List Frame}
    (hk : KontRep φ h t T w (.arg f done rest ρ :: k)) :
    ∃ i j l, FrameAt h t w i E_ARG (UInt64.ofNat done.length) ∧
      done.length + rest.length + 1 < 2 ^ 24 ∧ RunChain φ h t (ρ.map Prod.fst) (h[i]!).b rest ∧
      EnvRep φ h t (h[i]!).c ρ ∧ ArgList φ h t T (h[i]!).d done.reverse ∧
      FrameAt h t (h[i]!).a j E_FNV l ∧ ValRep φ h t T (h[j]!).b f ∧
      KontRep φ h t T (h[j]!).a k := by
  cases hk with
  | arg hf hlen hc he ha hj hv hk => exact ⟨_, _, _, hf, hlen, hc, he, ha, hj, hv, hk⟩

/-- The value of an operand (§4.1.3): with no operand left, the call of the operator's value on the
values in order; otherwise the next operand, under a frame `E_ARG` that holds the values so far
and this one. -/
theorem ret_arg (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {f : Val} {done : List Val} {rest : List Expr} {ρ : Env} {k : List Frame} {s : State}
    (hT : T.Stable) (hc : ConfigRep φ T m (.ret v (.arg f done rest ρ :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.arg f done rest ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.arg f done rest ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, j, lj, hf, hlen, ⟨N, hN, hch⟩, henv, hdone, hj, hfv, hk⟩ := hkr.arg_inv
  have hm := he.inv
  have hdl : UInt64.ofNat done.length < 4294967296 := by
    show (UInt64.ofNat done.length).toNat < 4294967296
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hj61 : j < 2 ^ 61 := hj.1.lt
  have hslotj : slotAt m.heap (m.heap[i]!).a = m.heap[j]! := by rw [hj.1.1]; exact slotAt_ref _ hj61
  have hfnv : fb m.heap (m.heap[i]!).a = (m.heap[j]!).b := by rw [hj.1.1, fb_ref _ hj61]
  have hbelow : fa m.heap (m.heap[i]!).a = (m.heap[j]!).a := by rw [hj.1.1, fa_ref _ hj61]
  have hcount : countOf (m.heap[i]!).kind + 1 = UInt64.ofNat (done.length + 1) := by
    rw [hf.2, countOf_mkKind (by decide) (by decide) hdl, UInt64.ofNat_add]; rfl
  have d1 : (E_ARG == E_FN) = false := rfl
  have d2 : (E_ARG == E_IF) = false := rfl
  have d3 : (E_ARG == E_LSET) = false := rfl
  have d4 : (E_ARG == E_GSET) = false := rfl
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  have hcost : stepCost pc (.ret v (.arg f done rest ρ :: k) s) = 8 := rfl
  let m0 : Machine := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[j]!).kind }
  have hx0 : Ext m m0 := (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  have hl0 : m0.status = 0 := he.live
  have hm0 : Inv m0 := hx0.inv
  have hr0 : room m0 = room m := rfl
  let P := mkKind K_PAIR 0 0
  have hP : Plain (kindByte P) := by decide
  have hPk : kindByte P = K_PAIR := by decide
  let m1 := allocSlot m0 P m.val (m.heap[i]!).d 0 0
  have hrev : (done ++ [v]).reverse = v :: done.reverse := by simp
  have hlen1 : (done ++ [v]).length = done.length + 1 := by simp
  cases rest with
  | nil =>
    have hb : (m.heap[i]!).b = NONE := hch.nil_inv
    have hstep : returnStep m =
        { m1 with val := (m.heap[j]!).b, k := (m.heap[j]!).a, args := m1.val,
                  nargs := UInt64.ofNat (done.length + 1), mode := APPLY } := by
      unfold returnStep
      simp only [hne, hslot, hsub, hb, hfnv, hbelow, hcount, hslotj, d1, d2, d3, d4, beq_self_eq_true,
        Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_false, ite_true]
      rfl
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.arg f done [] ρ :: k) s) = .apply f (done ++ [v]) k s from rfl]
    by_cases h1 : 0 < room m0
    · have hx1 : Ext m m1 := hx0.trans (Ext.alloc hm0 hl0 h1 hP _ _ _ _)
      let m' : Machine := { m1 with
                            val := (m.heap[j]!).b
                            k := (m.heap[j]!).a
                            args := m1.val
                            nargs := UInt64.ofNat (done.length + 1)
                            mode := APPLY }
      have hx : Ext m m' := hx1.congr rfl rfl rfl rfl rfl rfl rfl rfl
      have hslot1 : m1.heap[Fresh m0 0]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
        rw [allocSlot_get hm0 h1, if_pos rfl]
      have hval1 : m1.val = ref (Fresh m0 0) := allocSlot_val hm0 h1 _ _ _ _ _
      have hFt : Fresh m0 0 < m1.top.toNat := fresh_lt_allocSlot_top hm0 h1 _ _ _ _ _
      have hr1 : room m1 = room m0 - 1 := allocSlot_room hm0 h1 _ _ _ _ _
      refine stepEnd_ext hx he.links ⟨rfl, hx.val hT hfv, ?_,
        by show UInt64.ofNat (done.length + 1) = _; rw [hlen1], by rw [hlen1]; omega,
        hx.kont hT hk, hx.evalOk hT he⟩
        (by show room m ≤ room m1 + _; rw [hr1, hcost, hr0]; rw [hr0] at h1; omega)
      show ArgList φ m1.heap m1.top.toNat T m1.val (done ++ [v]).reverse
      rw [hval1, hrev]
      refine ArgList.fresh he.map (fresh_pos hm0 0) (fresh_not_used hm0 0) hFt
        (fresh_lt24 hm0 h1) (by rw [hslot1]; exact hPk) ?_ ?_
      · rw [hslot1]; exact hx1.val hT hv
      · rw [hslot1]; exact hx1.args hT hdone
    · have hf1 : m1 = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        show allocSlot m0 P m.val (m.heap[i]!).d 0 0 = _
        rw [allocSlot_full hm0 (by omega), fail_eq hl0]
      rw [hf1]
      exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
        (by rw [hcost]; rw [hr0] at h1; omega)
  | cons a as =>
    obtain ⟨c, hatc, hcc, hrest⟩ := hch.cons_inv
    have hc61 : c < 2 ^ 61 := by have := hatc.2.2.2.1; omega
    have hbne : ((m.heap[i]!).b == NONE) = false := by
      rw [beq_eq_false_iff_ne]; exact hatc.ne_none
    have hfirst : fa m.heap (m.heap[i]!).b = (m.heap[c]!).a := by rw [hatc.1, fa_ref _ hc61]
    have hrst : fb m.heap (m.heap[i]!).b = (m.heap[c]!).b := by rw [hatc.1, fb_ref _ hc61]
    let N' := UInt64.ofNat (done.length + 1)
    have hN' : N' < 4294967296 := by
      show (UInt64.ofNat (done.length + 1)).toNat < 4294967296
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size, List.length_cons] at hlen ⊢; omega)]
      simp only [List.length_cons] at hlen; omega
    have hstep : returnStep m =
        { pushFrameN m1 E_ARG N' (m.heap[c]!).b (m.heap[i]!).c m1.val with
          x := (m.heap[c]!).a
          env := (m.heap[i]!).c
          mode := EVAL } := by
      unfold returnStep
      simp only [hne, hslot, hsub, hbne, hfnv, hbelow, hcount, hfirst, hrst, hslotj, d1, d2, d3, d4,
        beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_false, ite_true]
      rfl
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.arg f done (a :: as) ρ :: k) s) = .eval a ρ (.arg f (done ++ [v]) as ρ :: k) s
      from rfl, pushFrameN_eq]
    have hFk : Plain (kindByte (mkKind K_FRAME E_ARG N')) := by
      rw [kindByte_frame E_ARG N' (by decide)]; decide
    by_cases h1 : 0 < room m0
    · have hx1 : Ext m m1 := hx0.trans (Ext.alloc hm0 hl0 h1 hP _ _ _ _)
      have hslot1 : m1.heap[Fresh m0 0]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
        rw [allocSlot_get hm0 h1, if_pos rfl]
      have hval1 : m1.val = ref (Fresh m0 0) := allocSlot_val hm0 h1 _ _ _ _ _
      have hFt1 : Fresh m0 0 < m1.top.toNat := fresh_lt_allocSlot_top hm0 h1 _ _ _ _ _
      have hr1 : room m1 = room m0 - 1 := allocSlot_room hm0 h1 _ _ _ _ _
      have hk1 : m1.k = (m.heap[i]!).a := (allocSlot_regs hm0 h1 _ _ _ _ _).2.2.2
      have hm1 : Inv m1 := hx1.inv
      have hl1 : m1.status = 0 := hx1.live
      have hu1 : Used m1.heap m1.top.toNat (Fresh m0 0) :=
        ⟨fresh_pos hm0 0, hFt1, by rw [hslot1]; exact hP.2.2.2.2.1⟩
      let m2 := allocSlot m1 (mkKind K_FRAME E_ARG N') m1.k (m.heap[c]!).b (m.heap[i]!).c m1.val
      by_cases h2 : 0 < room m1
      · have hxa2 : Ext m1 m2 := Ext.alloc hm1 hl1 h2 hFk _ _ _ _
          (mkKind_and_marked (by decide) (by decide))
          (FrameFree.frame (by decide) (by decide) (by decide) (by decide))
        have hx2 : Ext m m2 := hx1.trans hxa2
        let m' : Machine := { m2 with
                              k := m2.val
                              x := (m.heap[c]!).a
                              env := (m.heap[i]!).c
                              mode := EVAL }
        have hx : Ext m m' := hx2.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hslot2 : m2.heap[Fresh m1 0]! =
            ⟨mkKind K_FRAME E_ARG N', (m.heap[i]!).a, (m.heap[c]!).b, (m.heap[i]!).c,
              ref (Fresh m0 0)⟩ := by
          rw [allocSlot_get hm1 h2, if_pos rfl, hk1, hval1]
        have hval2 : m2.val = ref (Fresh m1 0) := allocSlot_val hm1 h2 _ _ _ _ _
        have hFt2 : Fresh m1 0 < m2.top.toNat := fresh_lt_allocSlot_top hm1 h2 _ _ _ _ _
        have hr2 : room m2 = room m1 - 1 := allocSlot_room hm1 h2 _ _ _ _ _
        have hslot1' : m2.heap[Fresh m0 0]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
          rw [hxa2.agree _ hu1, hslot1]
        refine stepEnd_ext hx he.links ⟨rfl, hx.code ⟨N, hN, hcc⟩, hx.env henv, ?_,
          hx.evalOk hT he⟩
          (by show room m ≤ room m2 + _; rw [hr2, hr1, hcost, hr0]; rw [hr0] at h1; omega)
        show KontRep φ m2.heap m2.top.toNat T m2.val (.arg f (done ++ [v]) as ρ :: k)
        rw [hval2]
        obtain ⟨hj', hjsame⟩ := hx.frame hj (by decide)
        refine .arg (i := Fresh m1 0) (j := j) (l := lj)
          ⟨⟨rfl, fresh_pos hm1 0, hFt2, fresh_lt24 hm1 h2⟩, by rw [hslot2, hlen1]⟩
          (by simp only [List.length_cons] at hlen; rw [hlen1]; omega) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hslot2]; exact hx.chain ⟨N, hN, hrest⟩
        · rw [hslot2]; exact hx.env henv
        · rw [hslot2, hrev]
          refine ArgList.fresh he.map (fresh_pos hm0 0) (fresh_not_used hm0 0)
            (lt_of_lt_of_le hFt1 hxa2.top) (fresh_lt24 hm0 h1)
            (by rw [hslot1']; exact hPk) ?_ ?_
          · rw [hslot1']; exact hx.val hT hv
          · rw [hslot1']; exact hx.args hT hdone
        · rw [hslot2]; exact hj'
        · rw [hjsame]; exact hx.val hT hfv
        · rw [hjsame]; exact hx.kont hT hk
      · have hf2 : allocSlot m1 (mkKind K_FRAME E_ARG N') m1.k (m.heap[c]!).b (m.heap[i]!).c
            m1.val = { m1 with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hm1 (by omega), fail_eq hl1]
        rw [hf2]
        exact stepEnd_space (fun x hx => hx1.agree x hx) rfl
          ⟨hx1.regs.1, hx1.regs.2.1, hx1.regs.2.2.1, hx1.regs.2.2.2⟩
          (by rw [hcost]; rw [hr1, hr0] at h2; rw [hr0] at h1; omega)
    · have hf1 : m1 = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        show allocSlot m0 P m.val (m.heap[i]!).d 0 0 = _
        rw [allocSlot_full hm0 (by omega), fail_eq hl0]
      have hf2 : allocSlot m1 (mkKind K_FRAME E_ARG N') m1.k (m.heap[c]!).b (m.heap[i]!).c
          m1.val = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        rw [hf1, allocSlot_full (m := { m0 with status := S_SPACE, detail := 0, mode := DONE })
            (hm0.of_eq rfl rfl rfl rfl rfl rfl) (by show room m0 = 0; omega),
          fail_of_status (show S_SPACE ≠ 0 by decide)]
      rw [hf2]
      exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
        (by rw [hcost]; rw [hr0] at h1; omega)

/-- The operator's value goes to the call when there are no operands, and otherwise to the
first operand's evaluation under the frames `E_FNV`, which holds the value, and `E_ARG`
(§4.1.3). -/
theorem ret_fn (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {args : List Expr} {ρ : Env} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.ret v (.fn args ρ :: k) s)) :
    ∃ n m', RuleReach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.fn args ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.fn args ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, lf, hf, ⟨N, hN, hch⟩, hlen, henv, hk⟩ := hkr.fn_inv
  obtain ⟨hne, hslot, hsub⟩ := returnStep_frame hf (by decide)
  have hm := he.inv
  have d1 : (E_FN == E_ARG) = false := rfl
  have d2 : (E_FN == E_IF) = false := rfl
  have d3 : (E_FN == E_LSET) = false := rfl
  have d4 : (E_FN == E_GSET) = false := rfl
  refine ⟨1, _, RuleReach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  cases args with
  | nil =>
    have hb : (m.heap[i]!).b = NONE := hch.nil_inv
    have hstep : returnStep m =
        { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind, args := NILV, nargs := 0,
                 mode := APPLY } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hb, d1, d2, d3, d4, beq_self_eq_true, Bool.true_or,
        Bool.false_eq_true, ite_false, ite_true]
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.fn [] ρ :: k) s) = .apply v [] k s from rfl]
    exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨⟨rfl, hv, .nil, rfl, by decide, hk, he.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩,
        by show room m ≤ room m + _; omega, StepNew.of_eq rfl rfl⟩⟩
  | cons a as =>
    obtain ⟨j, hatj, hcj, hrest⟩ := hch.cons_inv
    have hj61 : j < 2 ^ 61 := by have := hatj.2.2.2.1; omega
    have hbne : ((m.heap[i]!).b == NONE) = false := by
      rw [beq_eq_false_iff_ne]; exact hatj.ne_none
    have hfirst : fa m.heap (m.heap[i]!).b = (m.heap[j]!).a := by rw [hatj.1, fa_ref _ hj61]
    have hrst : fb m.heap (m.heap[i]!).b = (m.heap[j]!).b := by rw [hatj.1, fb_ref _ hj61]
    have hstep : returnStep m =
        { pushFrameN (pushFrameN { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind }
            E_FNV (countOf (m.heap[i]!).kind) m.val 0 0) E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV with
          x := (m.heap[j]!).a
          env := (m.heap[i]!).c
          mode := EVAL } := by
      unfold returnStep locOf
      simp only [hne, hslot, hsub, hbne, hfirst, hrst, d1, d2, d3, d4, beq_self_eq_true,
        Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
    rw [hstep, show Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.ret v (.fn (a :: as) ρ :: k) s) = .eval a ρ (.arg v [] as ρ :: k) s from rfl]
    have hcost : stepCost pc (.ret v (.fn (a :: as) ρ :: k) s) = 8 := rfl
    have hx0 : Ext m { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } :=
      (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
    have hr0 : room ({ m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } : Machine) =
        room m := rfl
    have hk0 : ({ m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } : Machine).k =
        (m.heap[i]!).a := rfl
    generalize ({ m with k := (m.heap[i]!).a, loc := locOf m (m.heap[i]!).kind } : Machine) = m0
      at hx0 hr0 hk0 ⊢
    have hm0 : Inv m0 := hx0.inv
    have hl0 : m0.status = 0 := hx0.live
    by_cases h1 : 0 < room m0
    · obtain ⟨hxa1, hs1, hk1, hF1t, hr1, -⟩ :=
        pushFrameN_spec hm0 hl0 h1 E_FNV (countOf (m.heap[i]!).kind) m.val 0 0 (by decide)
      generalize pushFrameN m0 E_FNV (countOf (m.heap[i]!).kind) m.val 0 0 = M1
        at hxa1 hs1 hk1 hF1t hr1 ⊢
      have hx1 : Ext m M1 := hx0.trans hxa1
      have hm1 : Inv M1 := hx1.inv
      have hl1 : M1.status = 0 := hx1.live
      have hu1 : Used M1.heap M1.top.toNat (Fresh m0 0) :=
        ⟨fresh_pos hm0 0, hF1t, by
          rw [hs1]; show kindByte (mkKind K_FRAME E_FNV (countOf (m.heap[i]!).kind)) ≠ 0
          rw [kindByte_frame _ _ (by decide)]; decide⟩
      by_cases h2 : 0 < room M1
      · obtain ⟨hxa2, hs2, hk2, hF2t, hr2, -⟩ :=
          pushFrameN_spec hm1 hl1 h2 E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV (by decide)
        generalize pushFrameN M1 E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV = M2
          at hxa2 hs2 hk2 hF2t hr2 ⊢
        have hx : Ext m { M2 with x := (m.heap[j]!).a, env := (m.heap[i]!).c, mode := EVAL } :=
          (hx1.trans hxa2).congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hs1' : M2.heap[Fresh m0 0]! = M1.heap[Fresh m0 0]! := hxa2.agree _ hu1
        refine stepEnd_ext hx he.links ⟨rfl, hx.code ⟨N, hN, hcj⟩, hx.env henv, ?_, hx.evalOk hT he⟩
          (by
            show room m ≤ room M2 + _
            rw [hr2, hr1, hcost, hr0]; rw [hr1, hr0] at h2; rw [hr0] at h1; omega)
        show KontRep φ M2.heap M2.top.toNat T M2.k (.arg v [] as ρ :: k)
        rw [hk2]
        refine .arg (i := Fresh M1 0) (j := Fresh m0 0) (l := countOf (m.heap[i]!).kind)
          ⟨⟨rfl, fresh_pos hm1 0, hF2t, fresh_lt24 hm1 h2⟩, by rw [hs2]; rfl⟩
          (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hs2]; exact hx.chain ⟨N, hN, hrest⟩
        · rw [hs2]; exact hx.env henv
        · rw [hs2]; exact .nil
        · rw [hs2, hk1]
          exact ⟨⟨rfl, fresh_pos hm0 0, lt_of_lt_of_le hF1t hxa2.top, fresh_lt24 hm0 h1⟩,
            by rw [hs1', hs1]⟩
        · rw [hs1', hs1]; exact hx.val hT hv
        · rw [hs1', hs1]; show KontRep φ _ _ T m0.k k; rw [hk0]; exact hx.kont hT hk
      · have hf : pushFrameN M1 E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV =
            { M1 with status := S_SPACE, detail := 0, mode := DONE, k := M1.val } := by
          unfold pushFrameN; rw [allocSlot_full hm1 (by omega), fail_eq hl1]
        rw [hf]
        rw [hr1, hr0] at h2
        exact stepEnd_space (fun x hx => hx1.agree x hx) rfl hx1.regs
          (by rw [hcost]; rw [hr0] at h1; omega)
    · have hf : pushFrameN m0 E_FNV (countOf (m.heap[i]!).kind) m.val 0 0 =
          { m0 with status := S_SPACE, detail := 0, mode := DONE, k := m0.val } := by
        unfold pushFrameN; rw [allocSlot_full hm0 (by omega), fail_eq hl0]
      have hf2 : pushFrameN { m0 with status := S_SPACE, detail := 0, mode := DONE, k := m0.val }
          E_ARG 0 (m.heap[j]!).b (m.heap[i]!).c NILV =
          { m0 with status := S_SPACE, detail := 0, mode := DONE, k := m0.val } := by
        unfold pushFrameN
        rw [allocSlot_full
            (m := { m0 with status := S_SPACE, detail := 0, mode := DONE, k := m0.val })
            (hm0.of_eq rfl rfl rfl rfl rfl rfl) (by show room m0 = 0; omega),
          fail_of_status (show S_SPACE ≠ 0 by decide)]
      rw [hf, hf2]
      exact stepEnd_space (fun x hx => hx0.agree x hx) rfl hx0.regs
        (by rw [hcost]; rw [hr0] at h1; omega)

end Demos.Scheme.Refinement
