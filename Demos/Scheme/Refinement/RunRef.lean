module

public import Demos.Scheme.Refinement.RenderRef
public import Demos.Scheme.Refinement.EvalStep

@[expose] public section

/-! Facts of the reference alone that the composition of part R7 needs.

The keyword that a syntax error of the prepared program names is one of the 20 keywords
(`restKw_prepare`), and a rule of the evaluator's part reaches neither a final value nor a syntax
error (`stepIO_next`), so every syntax error of a run comes from the prepared program and names one
of the 20 keywords, as `render_fault` requires.  The store of `prepare ds initState` holds no escape
procedure (`noEsc_prepare`), so its relation does not depend on the relation of the frames of the
top level.  `runIO_next` gives the run after one more rule. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim Fault)

/-! ## The errors of the prepared program -/

/-- The errors among the entries `rest` of the prepared program name keywords only. -/
def RestKw (rest : List (Except SyntaxError (List TopForm))) : Prop :=
  ∀ e, Except.error e ∈ rest → SynKw e

theorem RestKw.tail {x : Except SyntaxError (List TopForm)}
    {rest : List (Except SyntaxError (List TopForm))} (h : RestKw (x :: rest)) : RestKw rest :=
  fun e he => h e (List.mem_cons_of_mem _ he)

/-- The errors of the prepared program name keywords only (`expandTop_synKw`). -/
theorem restKw_prepare : ∀ (ds : List Datum) (s : State),
    RestKw (Demos.Scheme.Semantics.prepare ds s).1
  | [], _ => fun _ he => nomatch he
  | d :: ds, s => by
    unfold Demos.Scheme.Semantics.prepare
    cases hd : Demos.Scheme.Semantics.expandTop d with
    | ok tfs =>
      intro e he
      simp only [List.mem_cons, reduceCtorEq, false_or] at he
      exact restKw_prepare ds _ e he
    | error e' =>
      intro e he
      simp only [List.mem_cons, Except.error.injEq] at he
      rcases he with rfl | he
      · exact expandTop_synKw hd
      · exact restKw_prepare ds _ e he

/-! ## The escapes of the initial store -/

/-- The value is no escape procedure. -/
def NotEsc : Val → Prop
  | .proc _ (.escape _) => False
  | _ => True

/-- The store holds no escape procedure. -/
def NoEsc (s : State) : Prop := ∀ v ∈ s.store, NotEsc v

theorem NoEsc.read {s : State} (h : NoEsc s) (l : Loc) : NotEsc (s.read l) := by
  unfold State.read
  rw [List.getD_eq_getElem?_getD]
  cases hl : s.store[l]? with
  | none => trivial
  | some v => exact h v (List.mem_of_getElem? hl)

theorem NoEsc.alloc {s : State} {v : Val} (h : NoEsc s) (hv : NotEsc v) : NoEsc (s.alloc v).2 := by
  intro x hx
  simp only [State.alloc, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact hv

theorem NoEsc.allocAll : ∀ {s : State} {vs : List Val}, NoEsc s → (∀ v ∈ vs, NotEsc v) →
    NoEsc (s.allocAll vs).2
  | _, [], h, _ => h
  | s, v :: vs, h, hv => by
    simp only [State.allocAll]
    exact NoEsc.allocAll (h.alloc (hv v List.mem_cons_self))
      fun x hx => hv x (List.mem_cons_of_mem _ hx)

theorem NoEsc.cons {s : State} {a d : Val} {m : Bool} (h : NoEsc s) (ha : NotEsc a)
    (hd : NotEsc d) : NoEsc (s.cons a d m).2 :=
  (h.alloc ha).alloc hd

mutual

theorem noEsc_ofDatum (m : Bool) : ∀ (d : Datum) {s : State}, NoEsc s →
    NoEsc (s.ofDatum m d).2 ∧ NotEsc (s.ofDatum m d).1
  | .bool _, _, h => ⟨h, trivial⟩
  | .int _, _, h => ⟨h, trivial⟩
  | .char _, _, h => ⟨h, trivial⟩
  | .sym _, _, h => ⟨h, trivial⟩
  | .nil, _, h => ⟨h, trivial⟩
  | .str cs, s, h => by
    refine ⟨?_, trivial⟩
    simp only [State.ofDatum]
    exact (h.alloc (v := .unspecified) trivial).allocAll fun v hv => by
      simp only [List.mem_map] at hv; obtain ⟨c, -, rfl⟩ := hv; trivial
  | .pair a d, s, h => by
    have ⟨h1, ha⟩ := noEsc_ofDatum m a h
    have ⟨h2, hd⟩ := noEsc_ofDatum m d h1
    simp only [State.ofDatum]
    exact ⟨h2.cons ha hd, trivial⟩
  | .vec es, s, h => by
    simp only [State.ofDatum]
    exact ⟨noEsc_ofElems m es (h.alloc (v := .unspecified) trivial), trivial⟩

theorem noEsc_ofElems (m : Bool) : ∀ (d : Datum) {s : State}, NoEsc s → NoEsc (s.ofElems m d).2
  | .pair a d, s, h => by
    have ⟨h1, ha⟩ := noEsc_ofDatum m a h
    simp only [State.ofElems]
    exact noEsc_ofElems m d (h1.alloc ha)
  | .bool _, _, h | .int _, _, h | .char _, _, h | .sym _, _, h | .nil, _, h | .str _, _, h
  | .vec _, _, h => h

end

mutual

theorem noEsc_allocExpr : ∀ (e : Expr) {s : State}, NoEsc s →
    NoEsc (Demos.Scheme.Semantics.allocExpr s e).2
  | .const (.datum d), s, h => by
    simp only [Demos.Scheme.Semantics.allocExpr]
    split
    · have ⟨h1, hv⟩ := noEsc_ofDatum false d h
      exact h1.alloc hv
    · exact h
  | .const (.lit _), _, h | .const .undefined, _, h | .const .unspecified, _, h
  | .const (.prim _), _, h | .var _, _, h => h
  | .app f args, s, h => by
    simp only [Demos.Scheme.Semantics.allocExpr]
    exact noEsc_allocExprs args (noEsc_allocExpr f h)
  | .lam _ _ body last, s, h => by
    simp only [Demos.Scheme.Semantics.allocExpr]
    exact noEsc_allocExpr last (noEsc_allocExprs body h)
  | .ite c t e, s, h => by
    simp only [Demos.Scheme.Semantics.allocExpr]
    exact noEsc_allocExpr e (noEsc_allocExpr t (noEsc_allocExpr c h))
  | .set _ e, s, h => by
    simp only [Demos.Scheme.Semantics.allocExpr]
    exact noEsc_allocExpr e h

theorem noEsc_allocExprs : ∀ (es : List Expr) {s : State}, NoEsc s →
    NoEsc (Demos.Scheme.Semantics.allocExprs s es).2
  | [], _, h => h
  | e :: es, s, h => by
    simp only [Demos.Scheme.Semantics.allocExprs]
    exact noEsc_allocExprs es (noEsc_allocExpr e h)

end

theorem noEsc_allocTops : ∀ (fs : List TopForm) {s : State}, NoEsc s →
    NoEsc (Demos.Scheme.Semantics.allocTops s fs).2
  | [], _, h => h
  | .expr e :: fs, s, h => by
    simp only [Demos.Scheme.Semantics.allocTops]
    exact noEsc_allocTops fs (noEsc_allocExpr e h)
  | .define _ e :: fs, s, h => by
    simp only [Demos.Scheme.Semantics.allocTops]
    exact noEsc_allocTops fs (noEsc_allocExpr e h)

/-- The preparation allocates no escape procedure. -/
theorem noEsc_prepare : ∀ (ds : List Datum) {s : State}, NoEsc s →
    NoEsc (Demos.Scheme.Semantics.prepare ds s).2
  | [], _, h => h
  | d :: ds, s, h => by
    unfold Demos.Scheme.Semantics.prepare
    cases Demos.Scheme.Semantics.expandTop d with
    | ok tfs => exact noEsc_prepare ds (noEsc_allocTops tfs h)
    | error e => exact noEsc_prepare ds h

theorem noEsc_initState : NoEsc Demos.Scheme.Semantics.initState := by
  intro v hv
  simp only [Demos.Scheme.Semantics.initState, List.mem_append, List.mem_replicate,
    List.mem_map] at hv
  rcases hv with (⟨-, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> trivial

/-! ## The configurations after a rule of the evaluator's part -/

/-- A configuration other than a final value and a syntax error. -/
def EvalNext : Config → Prop
  | .halt .. => False
  | .fault (.syntax _) => False
  | _ => True

/-- A result other than a syntax error. -/
def ExOk {α : Type} : Except Fault α → Prop
  | .error (.syntax _) => False
  | _ => True

theorem exOk_map {α β : Type} {f : α → β} {x : Except Fault α} (h : ExOk x) : ExOk (x.map f) := by
  cases x with
  | error e => cases e <;> exact h
  | ok _ => trivial

theorem exOk_numResult (P : Demos.Scheme.Semantics.Numeric.Profile) (n : Int) :
    ExOk (Demos.Scheme.Semantics.numResult P n) := by
  unfold Demos.Scheme.Semantics.numResult; split <;> trivial

theorem exOk_applyNumeric (P : Demos.Scheme.Semantics.Numeric.Profile)
    (op : Demos.Scheme.Semantics.Numeric.Op) (args : List Val) :
    ExOk (Demos.Scheme.Semantics.applyNumeric P op args) := by
  unfold Demos.Scheme.Semantics.applyNumeric
  repeat' (first | split | dsimp only [])
  all_goals first | trivial | exact exOk_numResult P _

theorem exOk_cxrWalk (s : State) : ∀ (path : List Bool) (v : Val),
    ExOk (Demos.Scheme.Semantics.cxrWalk s path v)
  | [], _ => trivial
  | _ :: bs, .pair .. => exOk_cxrWalk s bs _
  | _ :: _, .bool _ | _ :: _, .int _ | _ :: _, .char _ | _ :: _, .sym _ | _ :: _, .nil
  | _ :: _, .unspecified | _ :: _, .undefined | _ :: _, .eof | _ :: _, .proc .. | _ :: _, .vec ..
  | _ :: _, .str .. => trivial

theorem exOk_applySimple (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Prim) (args : List Val)
    (s : State) : ExOk (Demos.Scheme.Semantics.applySimple P p args s) := by
  unfold Demos.Scheme.Semantics.applySimple
  repeat' (first | split | dsimp only [])
  all_goals first
    | trivial
    | exact exOk_map (exOk_numResult P _)
    | exact exOk_map (exOk_cxrWalk s _ _)
    | exact exOk_map (exOk_applyNumeric P _ _)

theorem exOk_stringToNumber (P : Demos.Scheme.Semantics.Numeric.Profile) (r : Nat)
    (bs : List UInt8) (s : State) :
    ExOk (Demos.Scheme.Semantics.Strings.stringToNumber P r bs s) := by
  unfold Demos.Scheme.Semantics.Strings.stringToNumber
  repeat' split
  all_goals trivial

theorem exOk_simple (P : Demos.Scheme.Semantics.Numeric.Profile)
    (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val) (s : State) :
    ExOk (Demos.Scheme.Semantics.Strings.simple P op args s) := by
  unfold Demos.Scheme.Semantics.Strings.simple
  repeat' (first | split | dsimp only [])
  all_goals first | trivial | exact exOk_stringToNumber P _ _ _

theorem next_equalNext (wl : Val) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.Strings.equalNext wl k s) := by
  unfold Demos.Scheme.Semantics.Strings.equalNext
  repeat' split
  all_goals trivial

theorem next_memberNext (assoc : Bool) (x p wl : Val) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.Strings.memberNext assoc x p wl k s) := by
  unfold Demos.Scheme.Semantics.Strings.memberNext
  repeat' (first | split | dsimp only [])
  all_goals trivial

theorem next_strings (P : Demos.Scheme.Semantics.Numeric.Profile)
    (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.Strings.apply P op args k s) := by
  have hs := exOk_simple P op args s
  unfold Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Strings.equalNext
    Demos.Scheme.Semantics.Strings.memberNext
  generalize Demos.Scheme.Semantics.Strings.simple P op args s = r at hs ⊢
  repeat' (first | split | dsimp only [])
  all_goals first
    | (simp only [EvalNext]; done)
    | (cases ‹Fault› <;> first | (simp only [EvalNext]; done) | exact hs)

theorem next_applyIO (print : Bool → State → Val → Option (List UInt8))
    (P : Demos.Scheme.Semantics.Numeric.Profile) (op : Demos.Scheme.Semantics.Ports.Op)
    (args : List Val) (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World) :
    EvalNext (Demos.Scheme.Semantics.Ports.applyIO print P op args k s w).1 := by
  unfold Demos.Scheme.Semantics.Ports.applyIO
  repeat' (first | split | dsimp only [])
  all_goals simp only [EvalNext]

theorem next_mapNext (f : Val) (lists done : List Val) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.mapNext f lists done k s) := by
  unfold Demos.Scheme.Semantics.mapNext
  repeat' split
  all_goals simp only [EvalNext]

theorem next_forEachNext (f : Val) (lists : List Val) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.forEachNext f lists k s) := by
  unfold Demos.Scheme.Semantics.forEachNext
  repeat' split
  all_goals simp only [EvalNext]

theorem next_enterBody (body : List Expr) (last : Expr) (ρ : Env) (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.enterBody body last ρ k s) := by
  unfold Demos.Scheme.Semantics.enterBody
  split <;> trivial

theorem next_applyPrim (P : Demos.Scheme.Semantics.Numeric.Profile) (p : Prim) (args : List Val)
    (k : List Frame) (s : State) :
    EvalNext (Demos.Scheme.Semantics.applyPrim P p args k s) := by
  have hs := exOk_applySimple P p args s
  unfold Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Ports.apply
  generalize Demos.Scheme.Semantics.applySimple P p args s = r at hs ⊢
  repeat' split
  all_goals first
    | (simp only [EvalNext]; done)
    | exact next_mapNext _ _ _ _ _
    | exact next_forEachNext _ _ _ _
    | exact next_strings P _ _ _ _
    | exact next_applyIO _ P _ _ _ _ _
    | (cases ‹Fault› <;> first | (simp only [EvalNext]; done) | exact hs)
    | (rename_i op; cases op)

theorem next_step (P : Demos.Scheme.Semantics.Numeric.Profile) :
    ∀ c : Config, EvalRule c → EvalNext (Demos.Scheme.Semantics.step P c)
  | .eval e ρ k s, _ => by
    simp only [Demos.Scheme.Semantics.step]
    repeat' split
    all_goals simp only [EvalNext, Demos.Scheme.Semantics.unboundError]
  | .apply f args k s, _ => by
    simp only [Demos.Scheme.Semantics.step]
    repeat' split
    all_goals first
      | (simp only [EvalNext]; done)
      | exact next_enterBody _ _ _ _ _
      | exact next_applyPrim P _ _ _ _
  | .ret v (fr :: k) s, h => by
    cases fr with
    | top => exact absurd h id
    | _ =>
      simp only [Demos.Scheme.Semantics.step]
      repeat' split
      all_goals first
        | (simp only [EvalNext, Demos.Scheme.Semantics.unboundError]; done)
        | exact next_enterBody _ _ _ _ _
        | exact next_mapNext _ _ _ _ _
        | exact next_forEachNext _ _ _ _

/-- A rule of the evaluator's part in the console's world reaches neither a final value nor a
syntax error. -/
theorem stepIO_next (c : Config) (w : Demos.Scheme.Semantics.Ports.World) (hc : EvalRule c) :
    EvalNext (stepIO c w).1 := by
  by_cases h : ∃ tag op args k s, c = .apply (.proc tag (.prim (.ports op))) args k s
  · obtain ⟨tag, op, args, k, s, rfl⟩ := h
    simp only [stepIO, Demos.Scheme.Semantics.Console.stepIO]
    split
    · exact next_applyIO _ _ _ _ _ _ _
    · simp only [EvalNext]
  · rw [stepIO_of_not_ports w fun tag op args k s e => h ⟨tag, op, args, k, s, e⟩]
    exact next_step _ c hc

/-! ## Runs of the console's semantics -/

/-- A configuration that is no final value and no fault. -/
def Running : Config → Prop
  | .halt .. => False
  | .fault _ => False
  | _ => True

theorem runIO_stop (P : Demos.Scheme.Semantics.Numeric.Profile)
    {cw : Config × Demos.Scheme.Semantics.Ports.World} (h : ¬ Running cw.1) :
    ∀ n, Demos.Scheme.Semantics.Console.runIO P n cw = cw
  | 0 => rfl
  | n + 1 => by
    obtain ⟨c, w⟩ := cw
    cases c with
    | halt v s => rfl
    | fault f => rfl
    | _ => exact absurd trivial h

theorem runIO_succ (P : Demos.Scheme.Semantics.Numeric.Profile)
    {cw : Config × Demos.Scheme.Semantics.Ports.World} (h : Running cw.1) (n : Nat) :
    Demos.Scheme.Semantics.Console.runIO P (n + 1) cw =
      Demos.Scheme.Semantics.Console.runIO P n (Demos.Scheme.Semantics.Console.stepIO P cw) := by
  obtain ⟨c, w⟩ := cw
  cases c with
  | halt v s => exact absurd h id
  | fault f => exact absurd h id
  | _ => rfl

theorem runIO_add (P : Demos.Scheme.Semantics.Numeric.Profile) (b : Nat) :
    ∀ (a : Nat) (cw : Config × Demos.Scheme.Semantics.Ports.World),
      Demos.Scheme.Semantics.Console.runIO P (a + b) cw =
        Demos.Scheme.Semantics.Console.runIO P b (Demos.Scheme.Semantics.Console.runIO P a cw)
  | 0, cw => by rw [Nat.zero_add]; rfl
  | a + 1, cw => by
    by_cases h : Running cw.1
    · rw [Nat.add_right_comm, runIO_succ P h, runIO_succ P h, runIO_add P b a]
    · rw [runIO_stop P h, runIO_stop P h, runIO_stop P h]

/-- The run after one more rule from a configuration that is no final value and no fault. -/
theorem runIO_next (P : Demos.Scheme.Semantics.Numeric.Profile)
    {cw₀ cw : Config × Demos.Scheme.Semantics.Ports.World} {j : Nat}
    (hj : Demos.Scheme.Semantics.Console.runIO P j cw₀ = cw) (h : Running cw.1) :
    Demos.Scheme.Semantics.Console.runIO P (j + 1) cw₀ =
      Demos.Scheme.Semantics.Console.stepIO P cw := by
  rw [runIO_add P 1 j, hj, runIO_succ P h]; rfl

end Demos.Scheme.Refinement
