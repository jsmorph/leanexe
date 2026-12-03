module

public import Demos.Scheme.Refinement.StartData

@[expose] public section

/-! The literals of the prepared program at the start of the evaluation (part R7).

`allocExpr` replaces each compound constant of an expression by a fresh location that holds the
constant's object, in the order of `codeFoot`.  `CodeRep.alloc` lists the places of the locations
that it appends: those of each object (`DatumRep.prop`) and, after them, field `a` of the constant
node, which `RunConst` gives the literal's location.  Under every map that places the new
locations so, the expander's code with `ExpConst` is the evaluator's code with `RunConst` of the
allocated expression.  The places have no repeats when the literals' slots (`codeFoot`) have
none: two constant nodes whose fields `a` refer to distinct slots are distinct (`PlaceIn`).
`TopChainRep.alloc` states the same of `allocTops`, and `PrepX.alloc` of `prepare` over the
program's pairs, with the places on the slots `F` of `PrepX`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Var Expr Const TopForm Val State allocExpr allocExprs allocTops)

namespace Start

/-! ## Places of literals -/

/-- A place of a literal of code whose literals lie on the slots `X`: a place on a slot of `X` that
is no code node, or field `a` of a code node in use whose field `a` refers to a slot of `X`. -/
def PlaceIn (h : Array Slot) (t : Nat) (X : List Nat) (p : Place) : Prop :=
  DataIn h t X p ∨
    ∃ i, p = .field i 0 ∧ Used h t i ∧ kindByte (h[i]!).kind = K_CODE ∧
      refIdx (h[i]!).a ∈ X

theorem PlaceIn.mono {h : Array Slot} {t : Nat} {X Y : List Nat} {p : Place}
    (hp : PlaceIn h t X p) (hXY : ∀ j ∈ X, j ∈ Y) : PlaceIn h t Y p := by
  rcases hp with hp | ⟨i, e, hu, hk, hr⟩
  · exact Or.inl (hp.mono hXY)
  · exact Or.inr ⟨i, e, hu, hk, hXY _ hr⟩

/-- No place of literals lies in two disjoint parts of a list without repeats. -/
theorem PlaceIn.disj {h : Array Slot} {t : Nat} {X Y : List Nat} {p : Place}
    (hX : PlaceIn h t X p) (hY : PlaceIn h t Y p) (hXY : (X ++ Y).Nodup) : False := by
  rcases hX with hX | ⟨i, rfl, -, hk, hr⟩ <;> rcases hY with hY | ⟨i', e, -, hk', hr'⟩
  · exact hX.disj hY hXY
  · obtain ⟨j, ej, -, -, hc⟩ := hX
    subst e; cases ej; exact hc hk'
  · obtain ⟨j, ej, -, -, hc⟩ := hY
    cases ej; exact hc hk
  · cases e
    exact (List.nodup_append.mp hXY).2.2 _ hr _ hr' rfl

/-- The places `P` of the literals whose slots are `X`: without repeats when `X` has none, each in
`X`, and of the kinds of `PlaceKind`. -/
structure PlacesOk (h : Array Slot) (t : Nat) (X : List Nat) (P : List Place) : Prop where
  nodup : X.Nodup → P.Nodup
  mem : ∀ p ∈ P, PlaceIn h t X p ∧ PlaceKind h p

theorem PlacesOk.nil (h : Array Slot) (t : Nat) (X : List Nat) : PlacesOk h t X [] :=
  ⟨fun _ => List.nodup_nil, fun _ hp => absurd hp List.not_mem_nil⟩

theorem PlacesOk.append {h : Array Slot} {t : Nat} {X Y : List Nat} {A B : List Place}
    (hA : PlacesOk h t X A) (hB : PlacesOk h t Y B) : PlacesOk h t (X ++ Y) (A ++ B) := by
  refine ⟨fun hn => List.nodup_append.mpr ⟨hA.nodup (List.nodup_append.mp hn).1,
    hB.nodup (List.nodup_append.mp hn).2.1, fun p hp q hq e => ?_⟩, fun p hp => ?_⟩
  · subst e; exact PlaceIn.disj (hA.mem p hp).1 (hB.mem p hq).1 hn
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨(hA.mem p hp).1.mono fun j hj => List.mem_append_left _ hj, (hA.mem p hp).2⟩
    · exact ⟨(hB.mem p hp).1.mono fun j hj => List.mem_append_right _ hj, (hB.mem p hp).2⟩

/-- Places in `X` lie in a list `Y` that holds `X` and whose lack of repeats gives `X`'s. -/
theorem PlacesOk.sub {h : Array Slot} {t : Nat} {X Y : List Nat} {P : List Place}
    (hP : PlacesOk h t X P) (hn : Y.Nodup → X.Nodup) (hXY : ∀ j ∈ X, j ∈ Y) :
    PlacesOk h t Y P :=
  ⟨fun hy => hP.nodup (hn hy), fun p hp => ⟨(hP.mem p hp).1.mono hXY, (hP.mem p hp).2⟩⟩

/-! ## Equations of the allocation of literals -/

theorem allocExpr_datum (s : State) {d : Datum} (hd : d.compound = true) :
    allocExpr s (.const (.datum d)) =
      (.const (.lit (s.ofDatum false d).2.store.length),
        ((s.ofDatum false d).2.alloc (s.ofDatum false d).1).2) := by
  rw [allocExpr, ite_eq_left hd]; rfl

theorem allocExpr_atom (s : State) {d : Datum} (hd : d.compound = false) :
    allocExpr s (.const (.datum d)) = (.const (.datum d), s) := by
  rw [allocExpr, ite_eq_right (by simp [hd])]

theorem allocExpr_other (s : State) {k : Const} (hk : ∀ d, k ≠ .datum d) :
    allocExpr s (.const k) = (.const k, s) := by
  cases k with
  | datum d => exact absurd rfl (hk d)
  | _ => rw [allocExpr]; intro d e; cases e

theorem allocExpr_var (s : State) (x : Var) :
    allocExpr s (.var x) = (.var x, s) := by
  rw [allocExpr]

theorem allocExpr_set (s : State) (x : Var) (e : Expr) :
    allocExpr s (.set x e) =
      (.set x (allocExpr s e).1,
        (allocExpr s e).2) := by
  rw [allocExpr]

theorem allocExpr_app (s : State) (f : Expr) (args : List Expr) :
    allocExpr s (.app f args) =
      (.app (allocExpr s f).1
        (allocExprs (allocExpr s f).2 args).1,
        (allocExprs (allocExpr s f).2 args).2) := by
  rw [allocExpr]

theorem allocExpr_lam (s : State) (fs : List Var) (r : Option Var) (body : List Expr)
    (last : Expr) :
    allocExpr s (.lam fs r body last) =
      (.lam fs r (allocExprs s body).1
        (allocExpr (allocExprs s body).2 last).1,
        (allocExpr (allocExprs s body).2 last).2) := by
  rw [allocExpr]

theorem allocExprs_nil (s : State) : allocExprs s [] = ([], s) := by
  rw [allocExprs]

theorem allocExprs_cons (s : State) (e : Expr) (es : List Expr) :
    allocExprs s (e :: es) =
      ((allocExpr s e).1 ::
        (allocExprs (allocExpr s e).2 es).1,
        (allocExprs (allocExpr s e).2 es).2) := by
  rw [allocExprs]

theorem allocExpr_ite (s : State) (c a b : Expr) :
    allocExpr s (.ite c a b) =
      (.ite (allocExpr s c).1 (allocExpr (allocExpr s c).2 a).1
        (allocExpr (allocExpr (allocExpr s c).2 a).2 b).1,
        (allocExpr (allocExpr (allocExpr s c).2 a).2 b).2) := by
  rw [allocExpr]

theorem allocExprs_three (s : State) (c a b : Expr) :
    allocExprs s [c, a, b] =
      ([(allocExpr s c).1, (allocExpr (allocExpr s c).2 a).1,
        (allocExpr (allocExpr (allocExpr s c).2 a).2 b).1],
        (allocExpr (allocExpr (allocExpr s c).2 a).2 b).2) := by
  rw [allocExprs_cons, allocExprs_cons, allocExprs_cons, allocExprs_nil]

theorem allocExprs_append (s : State) :
    ∀ (xs ys : List Expr), allocExprs s (xs ++ ys) =
      ((allocExprs s xs).1 ++
        (allocExprs (allocExprs s xs).2 ys).1,
        (allocExprs (allocExprs s xs).2 ys).2)
  | [], ys => by rw [List.nil_append, allocExprs_nil]; rfl
  | x :: xs, ys => by
    rw [List.cons_append, allocExprs_cons, allocExprs_cons, allocExprs_append _ xs ys]; rfl

theorem allocExprs_length : ∀ (s : State) (es : List Expr),
    (allocExprs s es).1.length = es.length
  | s, [] => by rw [allocExprs_nil]
  | s, e :: es => by
    rw [allocExprs_cons, List.length_cons, List.length_cons, allocExprs_length]

theorem allocTops_nil (s : State) : allocTops s [] = ([], s) := by
  rw [allocTops]

theorem allocTops_expr (s : State) (e : Expr) (fs : List TopForm) :
    allocTops s (.expr e :: fs) =
      (.expr (allocExpr s e).1 ::
        (allocTops (allocExpr s e).2 fs).1,
        (allocTops (allocExpr s e).2 fs).2) := by
  rw [allocTops]

theorem allocTops_define (s : State) (x : Demos.Scheme.Semantics.Sym) (e : Expr)
    (fs : List TopForm) :
    allocTops s (.define x e :: fs) =
      (.define x (allocExpr s e).1 ::
        (allocTops (allocExpr s e).2 fs).1,
        (allocTops (allocExpr s e).2 fs).2) := by
  rw [allocTops]

/-! ## Runs that append to the store -/

/-- The run `f` from every state appends one value for each place of `P` to the store, and under
every map that places the new locations on `P` in order, its result meets `R` and each place holds
its value, when the strings' bytes on the slots `X` are below 128. -/
def Runs (h : Array Slot) (t : Nat) (X : List Nat) (P : List Place) {α : Type}
    (f : State → α × State) (R : LocMap → α → Prop) : Prop :=
  AscFoot h X → ∀ s : State, ∃ V : List Val, (f s).2 = { s with store := s.store ++ V } ∧
    V.length = P.length ∧ ∀ (φ : LocMap) (T : TopRel), MapsFrom φ s.store.length P →
      R φ (f s).1 ∧ PlacesVal φ h t T P V

theorem Runs.map {h : Array Slot} {t : Nat} {X : List Nat} {P : List Place} {α β : Type}
    {f : State → α × State} {g : State → β × State} {R : LocMap → α → Prop}
    {R' : LocMap → β → Prop} (hf : Runs h t X P f R) (hs : ∀ s, (g s).2 = (f s).2)
    (hr : ∀ φ s, R φ (f s).1 → R' φ (g s).1) : Runs h t X P g R' := by
  intro ha s
  obtain ⟨V, e, hl, hv⟩ := hf ha s
  exact ⟨V, by rw [hs, e], hl, fun φ T hm => ⟨hr φ s (hv φ T hm).1, (hv φ T hm).2⟩⟩

theorem Runs.foot {h : Array Slot} {t : Nat} {X Y : List Nat} {P : List Place} {α : Type}
    {f : State → α × State} {R : LocMap → α → Prop} (hf : Runs h t X P f R)
    (hXY : ∀ j ∈ X, j ∈ Y) : Runs h t Y P f R := fun ha => hf (ha.mono hXY)

/-- A run that appends nothing. -/
theorem Runs.nil {h : Array Slot} {t : Nat} {X : List Nat} {α : Type} {f : State → α × State}
    {R : LocMap → α → Prop} (hs : ∀ s, (f s).2 = s) (hr : ∀ φ s, R φ (f s).1) :
    Runs h t X [] f R :=
  fun _ s => ⟨[], by rw [hs, state_append_nil], rfl, fun φ _ _ => ⟨hr φ s, PlacesVal.nil⟩⟩

/-- Two runs in sequence. -/
theorem Runs.seq {h : Array Slot} {t : Nat} {X Y : List Nat} {A B : List Place} {α β : Type}
    {f : State → α × State} {g : State → β × State} {R : LocMap → α → Prop}
    {R' : LocMap → β → Prop} (hf : Runs h t X A f R) (hg : Runs h t Y B g R') :
    Runs h t (X ++ Y) (A ++ B) (fun s => (((f s).1, (g (f s).2).1), (g (f s).2).2))
      (fun φ r => R φ r.1 ∧ R' φ r.2) := by
  intro ha s
  obtain ⟨V, e, hl, hv⟩ := hf (ha.mono fun j hj => List.mem_append_left _ hj) s
  obtain ⟨W, e', hl', hw⟩ := hg (ha.mono fun j hj => List.mem_append_right _ hj) (f s).2
  have hs1 : (f s).2.store.length = s.store.length + A.length := by
    rw [e, List.length_append, hl]
  refine ⟨V ++ W, by rw [e', e]; simp, by simp [hl, hl'], fun φ T hm => ?_⟩
  obtain ⟨r1, p1⟩ := hv φ T hm.left
  obtain ⟨r2, p2⟩ := hw φ T (by rw [hs1]; exact hm.right)
  exact ⟨⟨r1, r2⟩, PlacesVal.append p1 p2 hl.symm⟩

/-! ## The literals of code -/

/-- The places of the literals of the code at `w` for `e` and the run of `allocExpr` on them, after
which the evaluator's code of the allocated expression is at `w`. -/
def CodeProp (h : Array Slot) (t : Nat) (N : Nat → Prop) (σ : List Var) (w : UInt64) (e : Expr) :
    Prop :=
  ∃ P : List Place, PlacesOk h t (codeFoot h w e) P ∧
    Runs h t (codeFoot h w e) P (fun s => allocExpr s e)
      (fun φ e' => CodeRep h t N (RunConst φ h t) σ w e')

/-- The places of the literals of the chain at `w` for `es` and the run of `allocExprs` on them. -/
def ChainProp (h : Array Slot) (t : Nat) (N : Nat → Prop) (σ : List Var) (w : UInt64)
    (es : List Expr) : Prop :=
  ∃ P : List Place, PlacesOk h t (chainFoot h w es) P ∧
    Runs h t (chainFoot h w es) P (fun s => allocExprs s es)
      (fun φ es' => ChainRep h t N (RunConst φ h t) σ w es')

/-- A compound datum's footprint starts at the slot of its word. -/
theorem footList_head (h : Array Slot) (w : UInt64) {d : Datum} (hd : d.compound = true) :
    refIdx w ∈ footList h w d := by
  cases d with
  | pair a d => rw [footList_pair]; exact List.mem_cons_self
  | str bs => rw [footList_str]; exact List.mem_cons_self
  | vec e => rw [footList_vec]; exact List.mem_cons_self
  | _ => simp [Datum.compound] at hd

/-- A code node of `N` in use, where `N` lies below `t`. -/
theorem CodeAt.facts {h : Array Slot} {t : Nat} {N : Nat → Prop} (hN : ∀ i, N i → i < t)
    {w : UInt64} {i : Nat} {sub : UInt64} (ha : CodeAt h N w i sub) (hsub : sub < 65536) :
    w = ref i ∧ i < 2 ^ 61 ∧ Used h t i ∧ kindByte (h[i]!).kind = K_CODE := by
  obtain ⟨hw, h1, hNi, h24, n, hk⟩ := ha
  have hkb : kindByte (h[i]!).kind = K_CODE := by rw [hk]; exact kindByte_mkKind (by decide) hsub
  exact ⟨hw, by omega, ⟨h1, hN i hNi, by rw [hkb]; decide⟩, hkb⟩

/-- A constant other than a datum: no literal. -/
theorem CodeProp.other {h : Array Slot} {t : Nat} {N : Nat → Prop} {σ : List Var} {w : UInt64}
    {i : Nat} {k : Const} (hkd : ∀ d, k ≠ .datum d)
    (hrun : ∀ φ, RunConst φ h t i (h[i]!).a k)
    (ha : CodeAt h N w i C_CONST) : CodeProp h t N σ w (.const k) :=
  ⟨[], by rw [codeFoot_const_other _ _ hkd]; exact PlacesOk.nil _ _ _,
    Runs.nil (fun s => by rw [allocExpr_other s hkd])
      (fun φ s => by rw [allocExpr_other s hkd]; exact .const ha (hrun φ))⟩

mutual

/-- The literals of the expander's code: `allocExpr` turns it into the evaluator's code. -/
theorem CodeRep.alloc {h : Array Slot} {t : Nat} {N : Nat → Prop} (hN : ∀ i, N i → i < t)
    {σ : List Var} {w : UInt64} {e : Expr} :
    CodeRep h t N (ExpConst h t) σ w e → CodeProp h t N σ w e
  | .const (i := i) (k := k) ha hk => by
    obtain ⟨hw, hi, hu, hkb⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    cases k with
    | datum d =>
      have hk' : DatumRep h t (h[i]!).a d := hk
      cases hcd : d.compound with
      | false =>
        refine ⟨[], by rw [codeFoot_const_ref h hi, hcd]; exact PlacesOk.nil _ _ _, ?_⟩
        exact Runs.nil (fun s => by rw [allocExpr_atom s hcd])
          (fun φ s => by rw [allocExpr_atom s hcd]; exact .const ha ⟨hcd, hk'⟩)
      | true =>
        obtain ⟨Pd, nd, md, ad⟩ := DatumRep.prop hk'
        have hfoot : codeFoot h (ref i) (.const (.datum d)) = footList h (h[i]!).a d := by
          rw [codeFoot_const_ref h hi, hcd]; rfl
        have hfi : PlaceIn h t (footList h (h[i]!).a d) (.field i 0) :=
          Or.inr ⟨i, rfl, hu, hkb, footList_head h _ hcd⟩
        have hki : PlaceKind h (.field i 0) :=
          ⟨ne_byteChunk (by rw [hkb]; decide), by rw [hkb]; decide⟩
        refine ⟨Pd ++ [.field i 0], ?_, ?_⟩
        · rw [hfoot]
          refine ⟨fun hn => List.nodup_append.mpr ⟨nd hn, by simp, fun p hp q hq e => ?_⟩,
            fun p hp => ?_⟩
          · simp only [List.mem_singleton] at hq
            subst hq; subst e
            obtain ⟨j, ej, -, -, hc⟩ := (md _ hp).1
            cases ej; exact hc hkb
          · rcases List.mem_append.mp hp with hp | hp
            · exact ⟨Or.inl (md p hp).1, (md p hp).2⟩
            · simp only [List.mem_singleton] at hp; subst hp; exact ⟨hfi, hki⟩
        · rw [hfoot]
          intro hasc s
          obtain ⟨V, ev, lv, rv⟩ := ad hasc s
          have hs1 : (s.ofDatum false d).2.store.length = s.store.length + Pd.length := by
            rw [ev, List.length_append, lv]
          refine ⟨V ++ [(s.ofDatum false d).1], ?_, by simp [lv], fun φ T hm => ?_⟩
          · show (allocExpr s (.const (.datum d))).2 = _
            rw [allocExpr_datum s hcd, alloc_eq, ev]; simp
          obtain ⟨hv, hp⟩ := rv φ T hm.left
          have hm1 : φ (s.store.length + Pd.length) = some (.field i 0) := by
            have := hm.right (m := 0) (by simp); simpa using this
          refine ⟨?_, PlacesVal.append hp (PlacesVal.cons hv PlacesVal.nil) lv.symm⟩
          show CodeRep h t N (RunConst φ h t) σ (ref i) (allocExpr s (.const (.datum d))).1
          rw [allocExpr_datum s hcd, hs1]
          exact .const ha hm1
    | lit l => exact absurd hk id
    | undefined => exact CodeProp.other (by intro d e; cases e) (fun _ => hk) ha
    | unspecified => exact CodeProp.other (by intro d e; cases e) (fun _ => hk) ha
    | prim p => exact CodeProp.other (by intro d e; cases e) (fun _ => hk) ha
  | .lref ha h1 h2 h3 =>
    ⟨[], by rw [codeFoot_var]; exact PlacesOk.nil _ _ _, Runs.nil (fun s => by rw [allocExpr_var])
      (fun φ s => by rw [allocExpr_var]; exact .lref ha h1 h2 h3)⟩
  | .gref ha h1 h2 =>
    ⟨[], by rw [codeFoot_var]; exact PlacesOk.nil _ _ _, Runs.nil (fun s => by rw [allocExpr_var])
      (fun φ s => by rw [allocExpr_var]; exact .gref ha h1 h2)⟩
  | .lset (i := i) ha h1 h2 h3 he => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨P, hok, hr⟩ := CodeRep.alloc hN he
    refine ⟨P, by rw [codeFoot_set_ref h hi]; exact hok, ?_⟩
    rw [codeFoot_set_ref h hi]
    exact hr.map (fun s => by rw [allocExpr_set])
      (fun φ s hc => by rw [allocExpr_set]; exact .lset ha h1 h2 h3 hc)
  | .gset (i := i) ha h1 h2 he => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨P, hok, hr⟩ := CodeRep.alloc hN he
    refine ⟨P, by rw [codeFoot_set_ref h hi]; exact hok, ?_⟩
    rw [codeFoot_set_ref h hi]
    exact hr.map (fun s => by rw [allocExpr_set])
      (fun φ s hc => by rw [allocExpr_set]; exact .gset ha h1 h2 hc)
  | .ite (i := i) ha hch => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨P, hok, hr⟩ := ChainRep.alloc hN hch
    refine ⟨P, by rw [codeFoot_ite_ref h hi]; exact hok, ?_⟩
    rw [codeFoot_ite_ref h hi]
    exact hr.map (fun s => by rw [allocExpr_ite, allocExprs_three])
      (fun φ s hc => by
        rw [allocExprs_three] at hc
        rw [allocExpr_ite]
        exact .ite ha hc)
  | .lam (i := i) ha h1 h2 h3 hch => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨P, hok, hr⟩ := ChainRep.alloc hN hch
    refine ⟨P, by rw [codeFoot_lam_ref h hi]; exact hok, ?_⟩
    rw [codeFoot_lam_ref h hi]
    exact hr.map
      (fun s => by rw [allocExpr_lam, allocExprs_append, allocExprs_cons, allocExprs_nil])
      (fun φ s hc => by
        rw [allocExprs_append, allocExprs_cons, allocExprs_nil] at hc
        rw [allocExpr_lam]
        exact .lam ha h1 h2 h3 hc)
  | .app (i := i) ha hf hargs hlen => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨Pf, okf, rf⟩ := CodeRep.alloc hN hf
    obtain ⟨Pa, oka, ra⟩ := ChainRep.alloc hN hargs
    refine ⟨Pf ++ Pa, by rw [codeFoot_app_ref h hi]; exact okf.append oka, ?_⟩
    rw [codeFoot_app_ref h hi]
    exact (rf.seq ra).map (fun s => by rw [allocExpr_app])
      (fun φ s hc => by
        rw [allocExpr_app]
        exact .app ha hc.1 hc.2 (by rw [allocExprs_length]; exact hlen))

/-- The literals of a chain of the expander's code: `allocExprs` turns it into the evaluator's
chain. -/
theorem ChainRep.alloc {h : Array Slot} {t : Nat} {N : Nat → Prop} (hN : ∀ i, N i → i < t)
    {σ : List Var} {w : UInt64} {es : List Expr} :
    ChainRep h t N (ExpConst h t) σ w es → ChainProp h t N σ w es
  | .nil => ⟨[], by rw [chainFoot_nil]; exact PlacesOk.nil _ _ _, Runs.nil
      (fun s => by rw [allocExprs_nil]) (fun φ s => by rw [allocExprs_nil]; exact .nil)⟩
  | .cons (i := i) ha he hes => by
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨Pe, oke, re⟩ := CodeRep.alloc hN he
    obtain ⟨Ps, oks, rs⟩ := ChainRep.alloc hN hes
    refine ⟨Pe ++ Ps, by rw [chainFoot_cons_ref h hi]; exact oke.append oks, ?_⟩
    rw [chainFoot_cons_ref h hi]
    exact (re.seq rs).map (fun s => by rw [allocExprs_cons])
      (fun φ s hc => by rw [allocExprs_cons]; exact .cons ha hc.1 hc.2)

end

/-! ## The literals of the prepared program -/

/-- The places of the literals of a chain of top-level forms and the run of `allocTops` on them,
after which the evaluator's chain of the allocated forms is at `w`. -/
def TopChainProp (h : Array Slot) (t : Nat) (N : Nat → Prop) (w : UInt64) (fs : List TopForm) :
    Prop :=
  ∃ P : List Place, PlacesOk h t (topChainFoot h w fs) P ∧
    Runs h t (topChainFoot h w fs) P (fun s => allocTops s fs)
      (fun φ fs' => TopChainRep h t N (RunConst φ h t) w fs')

theorem TopChainRep.alloc {h : Array Slot} {t : Nat} {N : Nat → Prop} (hN : ∀ i, N i → i < t)
    {w : UInt64} {fs : List TopForm} (hc : TopChainRep h t N (ExpConst h t) w fs) :
    TopChainProp h t N w fs := by
  induction hc with
  | nil => exact ⟨[], by rw [topChainFoot_nil]; exact PlacesOk.nil _ _ _,
      Runs.nil (fun s => by rw [allocTops_nil]) (fun φ s => by rw [allocTops_nil]; exact .nil)⟩
  | @cons w i f fs ha hf _ ih =>
    obtain ⟨hw, hi, -, -⟩ := CodeAt.facts hN ha (by decide)
    subst hw
    obtain ⟨Ps, oks, rs⟩ := ih
    have hfoot : topChainFoot h (ref i) (f :: fs) =
        topFoot h (h[i]!).a f ++ topChainFoot h (h[i]!).b fs := by
      rw [topChainFoot_cons, fa_ref_eq h hi, fb_ref_eq h hi]
    cases hf with
    | expr hc =>
      obtain ⟨Pe, oke, re⟩ := CodeRep.alloc hN hc
      refine ⟨Pe ++ Ps, by rw [hfoot, topFoot_expr]; exact oke.append oks, ?_⟩
      rw [hfoot, topFoot_expr]
      exact (re.seq rs).map (fun s => by rw [allocTops_expr])
        (fun φ s hc => by rw [allocTops_expr]; exact .cons ha (.expr hc.1) hc.2)
    | @define j x e hd hx hc =>
      obtain ⟨hw', hj, -, -⟩ := CodeAt.facts hN hd (by decide)
      obtain ⟨Pe, oke, re⟩ := CodeRep.alloc hN hc
      have hf' : topFoot h (h[i]!).a (.define x e) = codeFoot h (h[j]!).b e := by
        rw [topFoot_define, hw', fb_ref_eq h hj]
      refine ⟨Pe ++ Ps, by rw [hfoot, hf']; exact oke.append oks, ?_⟩
      rw [hfoot, hf']
      exact (re.seq rs).map (fun s => by rw [allocTops_define])
        (fun φ s hc => by rw [allocTops_define]; exact .cons ha (.define hd hx hc.1) hc.2)

theorem prepare_nil (s : State) : Demos.Scheme.Semantics.prepare [] s = ([], s) := by
  rw [Demos.Scheme.Semantics.prepare]

theorem prepare_ok (s : State) {d : Datum} {ds : List Datum} {fs : List TopForm}
    (he : Demos.Scheme.Semantics.expandTop d = .ok fs) :
    Demos.Scheme.Semantics.prepare (d :: ds) s =
      (.ok (allocTops s fs).1 :: (Demos.Scheme.Semantics.prepare ds (allocTops s fs).2).1,
        (Demos.Scheme.Semantics.prepare ds (allocTops s fs).2).2) := by
  rw [Demos.Scheme.Semantics.prepare, he]

theorem prepare_error (s : State) {d : Datum} {ds : List Datum}
    {e : Demos.Scheme.Semantics.SyntaxError} (he : Demos.Scheme.Semantics.expandTop d = .error e) :
    Demos.Scheme.Semantics.prepare (d :: ds) s =
      (.error e :: (Demos.Scheme.Semantics.prepare ds s).1,
        (Demos.Scheme.Semantics.prepare ds s).2) := by
  rw [Demos.Scheme.Semantics.prepare, he]

/-- A run whose strings' bytes are below 128. -/
theorem Runs.of_asc {h : Array Slot} {t : Nat} {X Y : List Nat} {P : List Place} {α : Type}
    {f : State → α × State} {R : LocMap → α → Prop} (hf : Runs h t X P f R)
    (ha : AscFoot h X) :
    Runs h t Y P f R := fun _ => hf ha

/-- The literals of the prepared program: `prepare` allocates them on places on the slots `F` of
`PrepX`, after which the pairs from `w` represent its entries. -/
theorem PrepX.alloc {h : Array Slot} {t : Nat} {w : UInt64} {ds : List Datum} {F : List Nat}
    (hp : PrepX h t w ds F) (ha : ∀ d ∈ ds, AsciiStrings d) :
    ∃ P : List Place, PlacesOk h t F P ∧
      Runs h t [] P (fun s => Demos.Scheme.Semantics.prepare ds s)
        (fun φ xs => PrepRep φ h t w xs) := by
  induction hp with
  | nil => exact ⟨[], PlacesOk.nil _ _ _, Runs.nil (fun s => by rw [prepare_nil])
      (fun φ s => by rw [prepare_nil]; exact .nil)⟩
  | @cons w wd i n d ds F ho hk hdr hentry _ ih =>
    obtain ⟨Pr, okr, rr⟩ := ih (fun d' hd' => ha d' (List.mem_cons_of_mem _ hd'))
    have hasc : AscFoot h (footList h wd d) := DatumRep.ascFoot hdr (ha d List.mem_cons_self)
    have hsub : ∀ j ∈ footList h wd d ++ F, j ∈ i :: (footList h wd d ++ F) :=
      fun j hj => List.mem_cons_of_mem _ hj
    have hnd : (i :: (footList h wd d ++ F)).Nodup → (footList h wd d ++ F).Nodup :=
      fun hn => (List.nodup_cons.mp hn).2
    unfold PrepXEntry at hentry
    cases he : Demos.Scheme.Semantics.expandTop d with
    | ok fs =>
      rw [he] at hentry
      obtain ⟨⟨N, hN, hch⟩, hlits⟩ := hentry
      obtain ⟨Pt, okt, rt⟩ := TopChainRep.alloc (fun i hi => (hN i hi).1) hch
      have okt' : PlacesOk h t (footList h wd d) Pt :=
        ⟨fun _ => okt.nodup hlits.1,
          fun p hp => ⟨(okt.mem p hp).1.mono hlits.2, (okt.mem p hp).2⟩⟩
      refine ⟨Pt ++ Pr, (okt'.append okr).sub hnd hsub, ?_⟩
      have rt' : Runs h t [] Pt (fun s => allocTops s fs)
          (fun φ fs' => TopChainRep h t N (RunConst φ h t) (h[i]!).a fs') :=
        rt.of_asc (hasc.mono hlits.2)
      exact (rt'.seq rr).map (fun s => by rw [prepare_ok s he])
        (fun φ s hc => by
          rw [prepare_ok s he]
          exact .cons ho hk ⟨N, fun i hi => (hN i hi).1, hc.1⟩ hc.2)
    | error e =>
      rw [he] at hentry
      refine ⟨Pr, okr.sub (fun hn => (List.nodup_append.mp (hnd hn)).2.1)
        (fun j hj => hsub j (List.mem_append_right _ hj)), ?_⟩
      exact rr.map (fun s => by rw [prepare_error s he])
        (fun φ s hc => by rw [prepare_error s he]; exact .cons ho hk hentry hc)

end Start

end Demos.Scheme.Refinement
