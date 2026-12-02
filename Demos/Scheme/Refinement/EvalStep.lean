module

public import Demos.Scheme.Refinement.EvalCons
public import Demos.Scheme.Refinement.EvalIter

@[expose] public section

/-! The assembly of part R3: `StepSpec` from the theorems of the rules.  Each configuration that
the evaluator's part covers is an evaluation, a return to a frame of the evaluator, or an
application.  A call of a family's procedure is the family's hypothesis `PrimSim`, whose end is
stated against the rule of the console's semantics.  Every other configuration is one of the rule
theorems, which end in `StepEnd` against the reference's `step`.  The console's rule of such a
configuration is `step` with the world unchanged (`stepIO_of_not_ports`), and `StepEnd.io` turns
the end into `StepEndIO`, since the rules keep the registers of the console's world, the only
registers that `WorldRep` reads.  The numeric procedures rest on the hypothesis `NumSim`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The simulation of a standard procedure of `applySimple` whose arity its call meets. -/
def SimpleSim (p : Prim) : Prop :=
  ∀ (pc : Prim → List Val → State → Nat) (T : TopRel) (φ : LocMap) (m : Machine) (tag : Loc)
    (args : List Val) (k : List Frame) (s : State), T.Stable → EvalOk φ T m s →
    KontRep φ m.heap m.top.toNat T m.k k →
    ArgList φ m.heap m.top.toNat T m.args args.reverse →
    m.nargs = UInt64.ofNat args.length → args.length < 2 ^ 24 →
    p.arity.accepts args.length = true →
    StepEnd pc T φ m (applySimple m (primCodeOf p)) (.apply (.proc tag (.prim p)) args k s)
      (simpleRes p args k s)

/-- A call of a standard procedure outside the families: `apply`, `map`, `for-each`, and
`call-with-current-continuation` by their theorems, and the others by `apply_simple`. -/
theorem apply_prim_all (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {p : Prim} {args : List Val} {k : List Frame} {s : State} (hnum : NumSim)
    (hnf : isFamily p = false)
    (happ : SimpleSim .append) (hvec : SimpleSim .listToVector) (hT : T.Stable)
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim p)) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.prim p)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.prim p)) args k s)) := by
  have hc' := hc
  obtain ⟨_, hfv, ha, hn, hlen, hk, he⟩ := hc'
  obtain ⟨c, _, hpr, _⟩ := hfv.prim_inv
  cases p with
  | apply => exact apply_apply names src hT hc
  | callcc => exact apply_callcc names src hT hc
  | map => exact apply_mapStart names src (Or.inl rfl) hT hc
  | forEach => exact apply_mapStart names src (Or.inr rfl) hT hc
  | strings op | flonum op | ports op => exact absurd hnf (by simp [isFamily])
  | not | isBoolean | eq | eqv | isPair | isNull | isProcedure | isVector =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_pred (by simp) he hk ha hacc)
  | car | cdr =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_carCdr (by simp) he hk ha hacc)
  | setCar | setCdr =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_setField (by simp) hT he hk ha hacc)
  | isList | length =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_lengths (by simp) he hk ha hacc)
  | memq | memv =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_mem (by simp) he hk ha hacc)
  | assq | assv =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_ass (by simp) he hk ha hacc)
  | cxr path =>
    have hshort : cxrShort (.cxr path) = true := (hpr.code rfl).2.2.2.2.1
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_cxr (by simpa [cxrShort] using hshort) he hk ha hacc)
  | listRef =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_listRef he hk ha hacc)
  | cons =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_cons hT he hk ha hacc (by show 1 ≤ 8 * (args.length + 1) + _ + _; omega))
  | list =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun _ => simple_list hT he hk ha)
  | reverse =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_reverse hT he hk ha hacc)
  | num op =>
    have hcode : c = numCode op := (hpr.code rfl).1
    subst hcode
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => simple_num hnum he hk ha hn hlen hpr hacc)
  | append =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => happ pc T φ m tag args k s hT he hk ha hn hlen hacc)
  | listToVector =>
    exact apply_simple names src rfl (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) hc
      (fun hacc => hvec pc T φ m tag args k s hT he hk ha hn hlen hacc)

/-- Every rule that the evaluator's part covers, other than a call of a family's procedure, ends in
`StepEnd` against the reference's `step`, given the simulations of `append` and `list->vector`. -/
theorem step_rule (names : Array UInt64) (src : LeanExe.Bytes) {pc : Prim → List Val → State → Nat}
    (happ : SimpleSim .append) (hvec : SimpleSim .listToVector) (hnum : NumSim) {T : TopRel}
    {φ : LocMap} {m : Machine} {c : Config} (hT : T.Stable) (hc : ConfigRep φ T m c)
    (hrule : EvalRule c)
    (hnf : ∀ tag p args k s, c = .apply (.proc tag (.prim p)) args k s → isFamily p = false) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' c (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum c) := by
  cases c with
  | eval e ρ k s =>
    cases e with
    | const k0 => exact eval_const names src hc
    | var x => exact eval_var names src hc
    | app f args => exact eval_app names src hT hc
    | lam fs r body last => exact eval_lam names src hT hc
    | ite c a b => exact eval_ite names src hT hc
    | set x e => exact eval_set names src hT hc
  | ret v k s =>
    cases k with
    | nil => exact (hrule : False).elim
    | cons f k =>
      cases f with
      | fn args ρ => exact ret_fn names src hT hc
      | arg f done rest ρ => exact ret_arg names src hT hc
      | branch a b ρ => exact ret_branch names src hc
      | seq cmds last ρ => exact ret_seq names src hT hc
      | assign x ρ => exact ret_assign names src hT hc hrule
      | define x => exact (hrule : False).elim
      | top pending rest => exact (hrule : False).elim
      | map f lists done => exact ret_map names src hT hc
      | forEach f lists => exact ret_forEach names src hT hc
  | apply f args k s =>
    cases f with
    | proc tag p =>
      cases p with
      | closure fs r body last ρ => exact apply_closure names src hT hc
      | escape k' => exact apply_escape names src hc
      | prim p =>
        exact apply_prim_all names src hnum (hnf tag p args k s rfl) happ hvec hT hc
    | _ => exact apply_nonproc names src rfl hc
  | halt v s => exact (hrule : False).elim
  | fault f => exact (hrule : False).elim

/-- The console's rule of a configuration that calls no procedure of ports is the reference's
`step` with the world unchanged. -/
theorem stepIO_of_not_ports {c : Config} (w : Demos.Scheme.Semantics.Ports.World)
    (h : ∀ tag op args k s, c ≠ .apply (.proc tag (.prim (.ports op))) args k s) :
    stepIO c w = (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum c, w) := by
  cases c with
  | apply f args k s =>
    cases f with
    | proc tag p =>
      cases p with
      | prim p =>
        cases p with
        | ports op => exact absurd rfl (h tag op args k s)
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- `WorldRep` reads only the registers of the console's world. -/
theorem WorldRep.congr {src : LeanExe.Bytes} {m m' : Machine}
    {w : Demos.Scheme.Semantics.Ports.World} (hw : WorldRep src m w)
    (h : consoleRegs m' = consoleRegs m) : WorldRep src m' w := by
  simp only [consoleRegs, Prod.mk.injEq] at h
  obtain ⟨-, hout, hlen, hmark, hhost, hflags, hpos⟩ := h
  unfold WorldRep
  rw [hout, hlen, hmark, hhost, hflags, hpos]
  exact hw

/-- The end of a rule that keeps the registers of the console's world is the end of the console's
rule with the world unchanged: out of space is the first case of `StepEndIO`, with the output and
its mark unchanged, and the machine that represents the configuration after the rule represents the
world too. -/
theorem StepEnd.io {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c c' : Config} {w : Demos.Scheme.Semantics.Ports.World}
    (hw : WorldRep src m w) (h : StepEnd pc T φ m m' c c') :
    StepEndIO pc T src φ m m' c w (c', w) := by
  obtain ⟨φ', hg, hk, ⟨h1, h2, h3, h4⟩, hend⟩ := h
  refine ⟨⟨h1, h2, h3, congrArg Prod.fst h4⟩, ?_⟩
  have hregs := h4
  simp only [consoleRegs, Prod.mk.injEq] at hregs
  obtain ⟨-, hout, -, hmark, -⟩ := hregs
  rcases hend with ⟨hs, hcap⟩ | ⟨hc, htop⟩
  · exact Or.inl ⟨hs, hmark, fun i _ => by rw [hout], Or.inl hcap⟩
  · exact Or.inr (Or.inr ⟨φ', hg, hk, hc, hw.congr h4, htop⟩)

/-- `StepSpec` from the simulations of `append` and `list->vector`: a call of a family's procedure
by the family's hypothesis, and every other rule by `step_rule` and `StepEnd.io`. -/
theorem stepSpec_of {pc : Prim → List Val → State → Nat} (happ : SimpleSim .append)
    (hvec : SimpleSim .listToVector) : StepSpec pc := by
  intro hnum T src φ m c w hT hB hc hw hrule hfam
  by_cases hf : ∃ tag p args k s, c = .apply (.proc tag (.prim p)) args k s ∧ isFamily p = true
  · obtain ⟨tag, p, args, k, s, rfl, hp⟩ := hf
    cases p with
    | strings op => exact (hfam : PrimSim pc isStrings) T src φ m tag _ args k s w hT hB ⟨op, rfl⟩ hc hw
    | flonum op => exact (hfam : PrimSim pc isFlonum) T src φ m tag _ args k s w hT hB ⟨op, rfl⟩ hc hw
    | ports op => exact (hfam : PrimSim pc isPorts) T src φ m tag _ args k s w hT hB ⟨op, rfl⟩ hc hw
    | _ => simp [isFamily] at hp
  · have hnf : ∀ tag p args k s, c = .apply (.proc tag (.prim p)) args k s →
        isFamily p = false := fun tag p args k s e => by
      cases hp : isFamily p
      · rfl
      · exact absurd ⟨tag, p, args, k, s, e, hp⟩ hf
    obtain ⟨n, m', hn, hr, he⟩ := step_rule names src happ hvec hnum hT hc hrule hnf
    rw [stepIO_of_not_ports w fun tag op args k s e => by
      have := hnf tag (.ports op) args k s e; simp [isFamily] at this]
    exact ⟨n, m', hn, hr, he.io hw⟩

end Demos.Scheme.Refinement
