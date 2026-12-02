module

public import Demos.Scheme.Refinement.EvalCall

@[expose] public section

/-! Steps that only allocate, and the rule of an operand's value (§4.1.3).

`Ext m m'` states that `m'` extends `m`: the arena of `m` below its allocation index, fresh slots
that are no symbols, no decided outcome, the registers that every step keeps, and the start of the
chain of symbols.  Every relation
and the invariants of evaluation survive it, so a rule that allocates several slots composes its
allocations with `Ext.trans` and states the contents of the fresh slots alone.

The value of an operand joins the values so far in a fresh pair, the machine's list of the
arguments, last first: the call follows when no operand is left, and otherwise the next operand's
evaluation under a fresh frame `E_ARG` that holds the longer list. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-! ## Extensions of the arena -/

/-- `m'` extends `m`: the shape, no decided outcome, the arena of `m` below its allocation index,
fresh slots that are no symbols, the registers that every step keeps, and the start of the chain
of symbols. -/
structure Ext (m m' : Machine) : Prop where
  inv : Inv m'
  live : m'.status = 0
  top : m.top.toNat ≤ m'.top.toNat
  agree : ∀ i < m.top.toNat, m'.heap[i]! = m.heap[i]!
  noSym : ∀ i, m.top.toNat ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  regs : EvalRegs m m'
  syms : m'.syms = m.syms
  links : ChunkLinks m.heap m.top.toNat → ChunkLinks m'.heap m'.top.toNat

namespace Ext

theorem refl {m : Machine} (hm : Inv m) (hl : m.status = 0) : Ext m m :=
  ⟨hm, hl, le_rfl, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by omega), ⟨rfl, rfl, rfl, rfl⟩, rfl,
    id⟩

theorem trans {m₁ m₂ m₃ : Machine} (h₁ : Ext m₁ m₂) (h₂ : Ext m₂ m₃) : Ext m₁ m₃ where
  inv := h₂.inv
  live := h₂.live
  top := le_trans h₁.top h₂.top
  agree i hi := by rw [h₂.agree i (by have := h₁.top; omega), h₁.agree i hi]
  noSym i h1 h2 := by
    by_cases hi : i < m₂.top.toNat
    · rw [h₂.agree i hi]; exact h₁.noSym i h1 hi
    · exact h₂.noSym i (by omega) h2
  regs := by
    obtain ⟨a1, b1, c1, d1⟩ := h₁.regs
    obtain ⟨a2, b2, c2, d2⟩ := h₂.regs
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩
  syms := h₂.syms.trans h₁.syms
  links hl := h₂.links (h₁.links hl)

/-- A change of the registers that the invariants do not read.  The free list, which no step
changes, keeps its equation by `rfl` at every use. -/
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
  noSym i hi hi' := by rw [h1]; exact he.noSym i hi (by rw [h3] at hi'; exact hi')
  regs := by
    obtain ⟨a, b, c, d⟩ := he.regs
    exact ⟨h8.trans a, h9.trans b, h2.trans c, h4.trans d⟩
  syms := h10.trans he.syms
  links hl := by rw [h1, h3]; exact he.links hl

/-- An allocation of a slot that is no symbol. -/
theorem alloc {m : Machine} (hm : Inv m) (hl : m.status = 0) (h : m.top < m.cap) {kind : UInt64}
    (hk : Plain (kindByte kind)) (a b c d : UInt64) : Ext m (allocSlot m kind a b c d) where
  inv := allocSlot_inv hm _ _ _ _ _
  live := by rw [allocSlot_ok hm.free h]; exact hl
  top := by rw [allocSlot_top hm h]; omega
  agree i hi := allocSlot_get_lt hm _ _ _ _ _ hi
  noSym i h1 h2 := by
    rw [allocSlot_top hm h] at h2
    rw [allocSlot_get hm h, if_pos (by omega)]; exact hk.1
  regs := by rw [allocSlot_ok hm.free h]; exact ⟨rfl, rfl, rfl, rfl⟩
  syms := by rw [allocSlot_ok hm.free h]
  links hl := by
    rw [allocSlot_top hm h]
    exact hl.keep (keep_alloc (fun _ => none) hm kind a b c d) (by omega) fun i c h1 h2 =>
      LinksTo.of_plain (by
      rw [allocSlot_get hm h, ite_eq_left (show i = m.top.toNat by omega)]; exact hk)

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

end Ext

/-- A step that only allocates, ending in a machine that represents the next configuration. -/
theorem stepEnd_ext {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} (he : Ext m m') (hc : ConfigRep φ T m' c')
    (hcost : m'.top.toNat ≤ m.top.toNat + stepCost pc c) : StepEnd pc T φ m m' c c' :=
  ⟨φ, Grows.refl φ m.heap _, he.keep φ, he.regs, Or.inr ⟨hc, hcost⟩⟩

/-- A step that runs out of space after allocations that kept the arena below the index. -/
theorem stepEnd_space {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m m' : Machine} {c c' : Config} (hag : ∀ i < m.top.toNat, m'.heap[i]! = m.heap[i]!)
    (hst : m'.status = S_SPACE) (hregs : EvalRegs m m')
    (hcap : m.cap.toNat < m.top.toNat + stepCost pc c) : StepEnd pc T φ m m' c c' :=
  ⟨φ, Grows.refl φ m.heap _, keep_of_agree φ hag, hregs, Or.inl ⟨hst, hcap⟩⟩

/-- A slot at or above the map's bound holds no location's content. -/
theorem MapOk.not_touch {φ : LocMap} {t i : Nat} (hφ : MapOk φ t) (hi : t ≤ i) (f : Fin 4) :
    ¬ Touch φ i f := by
  rintro ⟨l, hl | ⟨k, hl, _⟩⟩
  · have := hφ.below l _ i hl rfl; omega
  · have := hφ.below l _ i hl rfl; omega

/-- A fresh pair whose car represents `v` and whose cdr is the list `vs` is the list `v :: vs` of
the machine's own work. -/
theorem ArgList.fresh {φ : LocMap} {h : Array Slot} {t t' : Nat} {T : TopRel} (hφ : MapOk φ t)
    {i : Nat} (hpos : 1 ≤ i) (hti : t ≤ i) (hi : i < t') (hi24 : i < 2 ^ 24)
    (hkb : kindByte (h[i]!).kind = K_PAIR) {v : Val} {vs : List Val}
    (hv : ValRep φ h t' T (h[i]!).a v) (hvs : ArgList φ h t' T (h[i]!).b vs) :
    ArgList φ h t' T (ref i) (v :: vs) :=
  .cons ⟨rfl, hpos, hi, hi24⟩ hkb (hφ.not_touch hti) hv hvs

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

theorem pushFrameN_eq (m : Machine) (sub n b c d : UInt64) :
    pushFrameN m sub n b c d =
      { allocSlot m (mkKind K_FRAME sub n) m.k b c d with
        k := (allocSlot m (mkKind K_FRAME sub n) m.k b c d).val } := rfl

/-- The value of an operand (§4.1.3): with no operand left, the call of the operator's value on the
values in order; otherwise the next operand, under a frame `E_ARG` that holds the values so far
and this one. -/
theorem ret_arg (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {v : Val}
    {f : Val} {done : List Val} {rest : List Expr} {ρ : Env} {k : List Frame} {s : State}
    (hT : T.Stable) (hc : ConfigRep φ T m (.ret v (.arg f done rest ρ :: k) s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.ret v (.arg f done rest ρ :: k) s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.ret v (.arg f done rest ρ :: k) s)) := by
  obtain ⟨hmode, hv, hkr, he⟩ := hc
  obtain ⟨i, j, lj, hf, hlen, ⟨lo, hi, hlohi, hhi, hch⟩, henv, hdone, hj, hfv, hk⟩ := hkr.arg_inv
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
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_RETURN names src hmode]
  have hcost : stepCost pc (.ret v (.arg f done rest ρ :: k) s) = 8 := rfl
  let m0 : Machine := { m with k := (m.heap[i]!).a, loc := locOf m (m.heap[j]!).kind }
  have hx0 : Ext m m0 := (Ext.refl hm he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
  have hl0 : m0.status = 0 := he.live
  have hm0 : Inv m0 := hx0.inv
  let P := mkKind K_PAIR 0 0
  have hP : Plain (kindByte P) := by decide
  have hPk : kindByte P = K_PAIR := by decide
  let m1 := allocSlot m0 P m.val (m.heap[i]!).d 0 0
  have hlt24 : m.top.toNat < 2 ^ 24 + 1 := hm.top_lt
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
    by_cases h1 : m.top < m.cap
    · have hx1 : Ext m m1 := hx0.trans (Ext.alloc hm0 hl0 h1 hP _ _ _ _)
      let m' : Machine := { m1 with
                            val := (m.heap[j]!).b
                            k := (m.heap[j]!).a
                            args := m1.val
                            nargs := UInt64.ofNat (done.length + 1)
                            mode := APPLY }
      have hx : Ext m m' := hx1.congr rfl rfl rfl rfl rfl rfl rfl rfl
      have htop1 : m1.top.toNat = m.top.toNat + 1 := allocSlot_top hm0 h1 _ _ _ _ _
      have hslot1 : m1.heap[m.top.toNat]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
        rw [allocSlot_get hm0 h1, if_pos rfl]
      have hval1 : m1.val = ref m.top.toNat := allocSlot_val hm0 h1 _ _ _ _ _
      have hlt : m.top.toNat < 2 ^ 24 := by
        have := hm.cap_le; have : m.top.toNat < m.cap.toNat := h1; omega
      refine stepEnd_ext hx ⟨rfl, hx.val hT hfv, ?_,
        by show UInt64.ofNat (done.length + 1) = _; rw [hlen1], by rw [hlen1]; omega,
        hx.kont hT hk, hx.evalOk hT he⟩ (by show m1.top.toNat ≤ _; rw [htop1, hcost]; omega)
      show ArgList φ m1.heap m1.top.toNat T m1.val (done ++ [v]).reverse
      rw [hval1, hrev, htop1]
      refine ArgList.fresh he.map hm.top_pos le_rfl (by omega) hlt (by rw [hslot1]; exact hPk) ?_ ?_
      · rw [hslot1]; exact (htop1 ▸ hx1.val hT hv : _)
      · rw [hslot1]; exact (htop1 ▸ hx1.args hT hdone : _)
    · have hf1 : m1 = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        show allocSlot m0 P m.val (m.heap[i]!).d 0 0 = _
        rw [allocSlot_full (m := m0) hm.free h1, fail_eq hl0]
      rw [hf1]
      exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
        (by have : ¬ m.top.toNat < m.cap.toNat := h1; rw [hcost]; omega)
  | cons a as =>
    obtain ⟨c, hatc, hcc, hrest⟩ := hch.cons_inv
    have hc61 : c < 2 ^ 61 := by have := hatc.2.2.2.2.1; omega
    have hbne : ((m.heap[i]!).b == NONE) = false := by
      rw [beq_eq_false_iff_ne]; exact hatc.ne_none
    have hfirst : fa m.heap (m.heap[i]!).b = (m.heap[c]!).a := by rw [hatc.1, fa_ref _ hc61]
    have hrst : fb m.heap (m.heap[i]!).b = (m.heap[c]!).b := by rw [hatc.1, fb_ref _ hc61]
    let N := UInt64.ofNat (done.length + 1)
    have hN : N < 4294967296 := by
      show (UInt64.ofNat (done.length + 1)).toNat < 4294967296
      rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size, List.length_cons] at hlen ⊢; omega)]
      simp only [List.length_cons] at hlen; omega
    have hstep : returnStep m =
        { pushFrameN m1 E_ARG N (m.heap[c]!).b (m.heap[i]!).c m1.val with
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
    have hFk : Plain (kindByte (mkKind K_FRAME E_ARG N)) := by
      rw [kindByte_frame E_ARG N (by decide)]; decide
    by_cases h1 : m.top < m.cap
    · have hx1 : Ext m m1 := hx0.trans (Ext.alloc hm0 hl0 h1 hP _ _ _ _)
      have htop1 : m1.top.toNat = m.top.toNat + 1 := allocSlot_top hm0 h1 _ _ _ _ _
      have hslot1 : m1.heap[m.top.toNat]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
        rw [allocSlot_get hm0 h1, if_pos rfl]
      have hval1 : m1.val = ref m.top.toNat := allocSlot_val hm0 h1 _ _ _ _ _
      have hk1 : m1.k = (m.heap[i]!).a := by
        show (allocSlot m0 P m.val (m.heap[i]!).d 0 0).k = _; rw [allocSlot_ok (m := m0) hm.free h1]
      have hm1 : Inv m1 := hx1.inv
      have hl1 : m1.status = 0 := hx1.live
      let m2 := allocSlot m1 (mkKind K_FRAME E_ARG N) m1.k (m.heap[c]!).b (m.heap[i]!).c m1.val
      by_cases h2 : m1.top < m1.cap
      · have hx2 : Ext m m2 := hx1.trans (Ext.alloc hm1 hl1 h2 hFk _ _ _ _)
        let m' : Machine := { m2 with
                              k := m2.val
                              x := (m.heap[c]!).a
                              env := (m.heap[i]!).c
                              mode := EVAL }
        have hx : Ext m m' := hx2.congr rfl rfl rfl rfl rfl rfl rfl rfl
        have hx12 : Ext m1 m' :=
          (Ext.alloc hm1 hl1 h2 hFk _ _ _ _).congr rfl rfl rfl rfl rfl rfl rfl rfl
        have htop2 : m2.top.toNat = m.top.toNat + 2 := by
          rw [allocSlot_top hm1 h2, htop1]
        have hslot2 : m2.heap[m.top.toNat + 1]! =
            ⟨mkKind K_FRAME E_ARG N, (m.heap[i]!).a, (m.heap[c]!).b, (m.heap[i]!).c,
              ref m.top.toNat⟩ := by
          rw [allocSlot_get hm1 h2, if_pos htop1.symm, hk1, hval1]
        have hval2 : m2.val = ref (m.top.toNat + 1) := by
          rw [allocSlot_val hm1 h2, htop1]
        have hslot1' : m'.heap[m.top.toNat]! = ⟨P, m.val, (m.heap[i]!).d, 0, 0⟩ := by
          rw [hx12.agree _ (by omega), hslot1]
        have hlt : m.top.toNat + 1 < 2 ^ 24 := by
          have := hm.cap_le; have h2' : m1.top.toNat < m1.cap.toNat := h2
          rw [htop1, show m1.cap = m.cap from hx1.regs.2.2.1] at h2'; omega
        refine stepEnd_ext hx ⟨rfl, hx.code ⟨lo, hi, hlohi, hhi, hcc⟩, hx.env henv, ?_,
          hx.evalOk hT he⟩ (by show m2.top.toNat ≤ _; rw [htop2, hcost]; omega)
        show KontRep φ m2.heap m2.top.toNat T m2.val (.arg f (done ++ [v]) as ρ :: k)
        rw [hval2, htop2]
        obtain ⟨hj', hjsame⟩ := hx.frame hj (by decide)
        refine .arg (i := m.top.toNat + 1) (j := j) (l := lj)
          ⟨⟨rfl, by omega, by omega, hlt⟩, by rw [hslot2, hlen1]⟩
          (by simp only [List.length_cons] at hlen; rw [hlen1]; omega) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hslot2]; exact (htop2 ▸ hx.chain ⟨lo, hi, hlohi, hhi, hrest⟩ : _)
        · rw [hslot2]; exact (htop2 ▸ hx.env henv : _)
        · rw [hslot2, hrev]
          refine ArgList.fresh he.map hm.top_pos le_rfl (by omega) (by omega)
            (by rw [hslot1']; exact hPk) ?_ ?_
          · rw [hslot1']; exact (htop2 ▸ hx.val hT hv : _)
          · rw [hslot1']; exact (htop2 ▸ hx.args hT hdone : _)
        · rw [hslot2]; exact (htop2 ▸ hj' : _)
        · rw [hjsame]; exact (htop2 ▸ hx.val hT hfv : _)
        · rw [hjsame]; exact (htop2 ▸ hx.kont hT hk : _)
      · have hf2 : allocSlot m1 (mkKind K_FRAME E_ARG N) m1.k (m.heap[c]!).b (m.heap[i]!).c
            m1.val = { m1 with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hm1.free h2, fail_eq hl1]
        rw [hf2]
        have hc1 : m1.cap = m.cap := hx1.regs.2.2.1
        exact stepEnd_space (fun x hx => hx1.agree x hx) rfl
          ⟨hx1.regs.1, hx1.regs.2.1, hc1, hx1.regs.2.2.2⟩
          (by have : ¬ m1.top.toNat < m1.cap.toNat := h2
              rw [htop1, hc1] at this; rw [hcost]; omega)
    · have hf1 : m1 = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        show allocSlot m0 P m.val (m.heap[i]!).d 0 0 = _
        rw [allocSlot_full (m := m0) hm.free h1, fail_eq hl0]
      have hf2 : allocSlot m1 (mkKind K_FRAME E_ARG N) m1.k (m.heap[c]!).b (m.heap[i]!).c
          m1.val = { m0 with status := S_SPACE, detail := 0, mode := DONE } := by
        rw [hf1, allocSlot_full (m := { m0 with status := S_SPACE, detail := 0, mode := DONE })
            hm.free h1, fail_of_status (show S_SPACE ≠ 0 by decide)]
      rw [hf2]
      exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
        (by have : ¬ m.top.toNat < m.cap.toNat := h1; rw [hcost]; omega)

end Demos.Scheme.Refinement
