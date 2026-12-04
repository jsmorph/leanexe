module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The top level of part R2: `topExpand` meets the reference's `expandTop` (`topSpec_of`) when
every datum meets `XSpec`.

`topExpand` takes one of three paths.  A definition `(define x e)` pushes a frame `X_TOPDEF`, the
run expands `e`, and `retTopDef` puts the node `C_GDEF` in a cell of the chain (`defPath`).  A
`begin` whose body holds only definitions, which the loop of `allDefinitions` decides as the
reference does (`ad_spec`), starts the walk of mode `TOPWALK` (`walkStart`, `walk`): the frame
`X_TOPWALK` holds the current list and the chain's last cell, the first cell holds the stack of
pending lists in pairs, and each definition appends a cell, against `expandTops`.  Any other datum
is an expression under a frame `X_TOPONE` (`exprPath`).  The slots that `topCost` adds to
`expCost` pay for the frame and the cell of the expression path and for the pairs that
`allDefinitions` leaves in use when it takes them from the free list.

The literals of the chain of forms are those of the forms' expressions, each inside the
representation of its expression.  The walk keeps the literals of the forms done and the
representations of the lists not yet walked on disjoint slots of the datum's representation
(`WalkSt.lits`).  Each step of the loop of `allDefinitions` but the last drops a slot of the
representations of the lists left or a pending list, so the loop ends within the arena's size when
the representation is a tree of slots in use (`ad_loop`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw expand expandTop expandTops isKeyword isDefinition)

namespace XTop

/-! ## Keywords -/

theorem kwCode_define : kwCode (kw "define") = KW_DEFINE := by decide +kernel

theorem kwCode_begin : kwCode (kw "begin") = KW_BEGIN := by decide +kernel

theorem begin_ne_define : kw "begin" ≠ kw "define" := by decide +kernel

theorem begin_beq_define : (kw "begin" == kw "define") = false := by decide +kernel

theorem kwCode_spec {s : Sym} (hs : kwCode s ≠ 0) :
    ∃ i, ∃ hi : i < Demos.Scheme.Semantics.keywords.length,
      Demos.Scheme.Semantics.keywords[i] = s ∧ (kwCode s).toNat = i + 1 := by
  unfold kwCode at hs ⊢
  cases hf : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
  | none => rw [hf] at hs; exact absurd rfl hs
  | some i =>
    obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
    refine ⟨i, hi, beq_iff_eq.mp hp, ?_⟩
    simp only [Option.map_some, Option.getD_some]
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]

/-- Two spellings with one keyword code other than 0 are one keyword. -/
theorem kwCode_inj {s s' : Sym} (h : kwCode s = kwCode s') (h0 : kwCode s ≠ 0) : s = s' := by
  obtain ⟨i, hi, e1, n1⟩ := kwCode_spec h0
  obtain ⟨j, hj, e2, n2⟩ := kwCode_spec (h ▸ h0)
  have : i = j := by rw [h] at n1; omega
  subst this
  rw [← e1, ← e2]

theorem kwCode_eq_define (s : Sym) : (kwCode s == KW_DEFINE) = decide (s = kw "define") := by
  by_cases e : s = kw "define"
  · subst e; rw [kwCode_define]; simp
  · have : kwCode s ≠ KW_DEFINE := fun h =>
      e (kwCode_inj (h.trans kwCode_define.symm) (by rw [h]; decide))
    simp [this, e]

theorem kwCode_eq_begin (s : Sym) : (kwCode s == KW_BEGIN) = decide (s = kw "begin") := by
  by_cases e : s = kw "begin"
  · subst e; rw [kwCode_begin]; simp
  · have : kwCode s ≠ KW_BEGIN := fun h =>
      e (kwCode_inj (h.trans kwCode_begin.symm) (by rw [h]; decide))
    simp [this, e]

/-! ## The reference -/

/-- The forms of a datum that is an expression. -/
def topExpr (d : Datum) : Except SyntaxError (List TopForm) :=
  match expand d with
  | .ok e => .ok [.expr e]
  | .error err => .error err

theorem top_define_ok (x : Sym) (e : Datum) :
    expandTop (.pair (.sym (kw "define")) (.pair (.sym x) (.pair e .nil))) =
      if isKeyword x then .error (.keyword x) else
        match expand e with
        | .ok y => .ok [.define x y]
        | .error err => .error err := by
  unfold expandTop
  by_cases hk : isKeyword x = true
  · simp [hk]
  · simp only [beq_self_eq_true, ite_true, hk, Bool.false_eq_true, ite_false]
    cases expand e <;> rfl

theorem top_define_short (a b c : Datum) :
    expandTop (.pair (.sym (kw "define")) (.pair (.pair a b) c)) =
      .error (.unsupported (kw "define")) := by
  unfold expandTop; simp

theorem top_define_bad {rest : Datum} (h1 : ∀ x e, rest ≠ .pair (.sym x) (.pair e .nil))
    (h2 : ∀ a b c, rest ≠ .pair (.pair a b) c) :
    expandTop (.pair (.sym (kw "define")) rest) = .error (.badForm (kw "define")) := by
  unfold expandTop
  split <;> simp_all

theorem top_begin {rest : Datum} (h : Demos.Scheme.Semantics.allDefinitions rest = true) :
    expandTop (.pair (.sym (kw "begin")) rest) = expandTops rest := by
  unfold expandTop
  simp [h, begin_ne_define]

theorem top_expr {d : Datum} (h1 : ∀ rest, d ≠ .pair (.sym (kw "define")) rest)
    (h2 : ∀ rest, d = .pair (.sym (kw "begin")) rest →
      Demos.Scheme.Semantics.allDefinitions rest = false) :
    expandTop d = topExpr d := by
  unfold expandTop
  split
  · next s rest =>
    have e1 : s ≠ kw "define" := fun e => h1 rest (by rw [e])
    have e2 : ¬ (s = kw "begin" ∧ Demos.Scheme.Semantics.allDefinitions rest = true) :=
      fun ⟨e, e'⟩ => by rw [h2 rest (by rw [e])] at e'; exact absurd e' (by decide)
    simp only [beq_iff_eq, e1, ite_false, Bool.and_eq_true, e2]
    unfold topExpr; cases expand _ <;> rfl
  · unfold topExpr; cases expand _ <;> rfl

/-! ## Lists of data -/

/-- The sizes of the data of a list, summed. -/
def sizes : List Datum → Nat
  | [] => 0
  | d :: ds => datumSize d + sizes ds

/-- The weights of the data of a list, summed. -/
def costs : List Datum → Nat
  | [] => 0
  | d :: ds => datumCost d + costs ds

/-- Whether each datum of a list is a list of definitions. -/
def allDefs : List Datum → Bool
  | [] => true
  | d :: ds => Demos.Scheme.Semantics.allDefinitions d && allDefs ds

/-- The keyword code of the operator of a combination, or 0. -/
def kwOf : Datum → UInt64
  | .pair (.sym s) _ => kwCode s
  | _ => 0

/-- The element of a list of definitions: a definition, a `begin`, or anything else. -/
theorem elem_cases (e : Datum) : (∃ r, e = .pair (.sym (kw "define")) r) ∨
    (∃ r, e = .pair (.sym (kw "begin")) r) ∨
    (kwOf e ≠ KW_DEFINE ∧ kwOf e ≠ KW_BEGIN ∧ isDefinition e = false) := by
  by_cases hp : ∃ s b, e = .pair (.sym s) b
  · obtain ⟨s, b, rfl⟩ := hp
    by_cases e1 : s = kw "define"
    · exact Or.inl ⟨b, by rw [e1]⟩
    by_cases e2 : s = kw "begin"
    · exact Or.inr (Or.inl ⟨b, by rw [e2]⟩)
    have h1 := kwCode_eq_define s
    have h2 := kwCode_eq_begin s
    simp only [e1, e2, decide_false, beq_eq_false_iff_ne] at h1 h2
    refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
    simp [isDefinition, e1, e2]
  · have h0 : kwOf e = 0 := by
      unfold kwOf; split
      · next s b => exact absurd ⟨s, b, rfl⟩ hp
      · rfl
    have hd : isDefinition e = false := by
      unfold isDefinition; split
      · next s b => exact absurd ⟨s, b, rfl⟩ hp
      · rfl
    exact Or.inr (Or.inr ⟨by rw [h0]; decide, by rw [h0]; decide, hd⟩)

theorem kwOf_datum {h : Array Slot} {t : Nat} {w : UInt64} {e : Datum} (hd : DatumRep h t w e) :
    (if isPair h w = true then keywordOf h (fa h w) else 0) = kwOf e := by
  rw [isPair_datum hd]
  cases hd with
  | pair ho hk ha hb =>
    simp only [datumKind, beq_self_eq_true, ite_true]
    rw [ho.1, fa_at h ho.lt]
    next a d =>
    cases a with
    | sym s => exact (DatumRep.sym_inv ha).keywordOf
    | _ =>
      unfold keywordOf
      rw [isKind_datum ha]
      simp [datumKind, kwOf, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]
  | _ => simp [datumKind, kwOf, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]

/-! ## Ends of the top level -/

variable {t0 : Nat} {m M : Machine}

/-- The state after a failed allocation, with no bound on the free slots: the outcome *out of
space*, and the shape and the registers of the start. -/
structure Sp (t0 : Nat) (m M : Machine) : Prop where
  inv : Inv M
  regs : ExpRegs m M
  top_le : m.top.toNat ≤ M.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m M
  status : M.status = S_SPACE

theorem spOfSpent (hs : Spent t0 m M) : Sp t0 m M :=
  ⟨hs.inv, hs.regs, hs.top_le, hs.noSyms, hs.plain, hs.status⟩

theorem Sp.topEnd {cost : Nat} {r : Except SyntaxError (List TopForm)} (hs : Sp t0 m M)
    (hroom : room m < cost) : TopEnd t0 m M cost r :=
  ⟨hs.inv, hs.top_le, hs.noSyms, fun i hi => hs.plain i hi.2 fun h => hi.1 h.1,
    Or.inl ⟨hs.status, hroom⟩⟩

theorem Sp.upd (hs : Sp t0 m M) (x env val nargs mode k : UInt64) :
    Sp t0 m { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, hs.regs.trans rfl, hs.top_le, hs.noSyms, hs.plain,
    hs.status⟩

theorem Sp.alloc (hs : Sp t0 m M) {kind : UInt64} (hk : NewKind kind) (a b c d : UInt64) :
    Sp t0 m (allocSlot M kind a b c d) := by
  have hM := hs.inv
  by_cases h : 0 < room M
  · have hget := allocSlot_get hM h kind a b c d
    have hle := allocSlot_top_le hM kind a b c d
    refine ⟨allocSlot_inv hM hk.2 _ _ _ _, by rw [allocSlot_ok hM h]; exact hs.regs.trans rfl,
      le_trans hs.top_le hle, fun i h1 h2 => ?_, fun i hU hc => ?_,
      by rw [allocSlot_ok hM h]; exact hs.status⟩
    · rw [hget]
      by_cases e : i = Fresh M 0
      · rw [ite_eq_left e]; exact hk.plain.1
      · rw [ite_eq_right e]
        by_cases hi : i < M.top.toNat
        · exact hs.noSyms i h1 hi
        · exact absurd (allocSlot_above hM h kind a b c d (by omega) h2) e
    · rcases (allocSlot_used hM h hk.ne_zero a b c d i).mp hU with hu | e
      · have e : i ≠ Fresh M 0 := fun e => fresh_not_used hM 0 (e ▸ hu)
        rw [hget, ite_eq_right e] at hc ⊢
        exact hs.plain i hu hc
      · rw [hget, ite_eq_left e]; exact hk.plain
  · rw [allocSlot_full hM (by omega), fail_of_status (by rw [hs.status]; decide)]; exact hs

/-- A failed subexpansion after steps that extend the start. -/
theorem Sp.of_xend {tc : Nat} {M' : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} (hX : XExt m M) (he : XEnd t0 tc M M' σ cost r)
    (hst : M'.status = S_SPACE) : Sp t0 m M' :=
  ⟨he.inv, hX.regs.trans he.regs, le_trans hX.top he.top_le, he.noSyms, hX.plain_trans he.plain,
    hst⟩

/-- The frame register of a start of the top level refers to no slot or to a slot in use. -/
theorem anchored_k (hm : Inv m)
    (hk : m.k = NONE ∨
      ∃ j, m.k = ref j ∧ Used m.heap m.top.toNat j ∧ subAt m.heap m.k ≠ X_TOPWALK) :
    Anchored m.heap m.top.toNat m.k := by
  rcases hk with e | ⟨j, e, hu, -⟩
  · rw [e]; exact Anchored.none
  · rw [e]; exact anchored_used hm hu

/-- A syntax error after steps that extend the start. -/
theorem endSyntax {cost : Nat} {err : SyntaxError} {R : Except SyntaxError (List TopForm)}
    (ht0 : 1 ≤ t0) (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hX : XExt m M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err) (hR : R = .error err)
    (hroom : room m ≤ room M + cost) :
    ExpRegs m (syntaxError M entry detail) ∧ TopEnd t0 m (syntaxError M entry detail) cost R := by
  obtain ⟨v, st, md, e, hend⟩ := syntaxError_end hX.live entry detail hne he
  rw [e] at hend ⊢
  rw [hR]
  exact ⟨hX.regs.trans rfl, hX.inv.of_eq rfl rfl rfl rfl rfl rfl, hX.top,
    fun i h1 h2 => hX.noSyms ht0 hns i h1 h2, fun i hi => hX.plain i hi.2 fun h => hi.1 h.1,
    Or.inr (Or.inr ⟨err, rfl, hroom, hX.agree, hX.fixed, hend⟩)⟩

/-- The error of a subexpansion after steps that extend the start. -/
theorem endXError {tc : Nat} {M' : Machine} {σ : List Var} {c cost : Nat} {err : SyntaxError}
    {r : Except SyntaxError Expr} {R : Except SyntaxError (List TopForm)}
    (hX : XExt m M) (he : XEnd t0 tc M M' σ c r)
    (hroom : room m ≤ room M' + cost)
    (hag : ∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!)
    (hfix : ∀ i, NewIn M M' i → SlotFixed M'.heap M'.top.toNat i) (hsyn : SynEnd M' err)
    (hR : R = .error err) :
    ExpRegs m M' ∧ TopEnd t0 m M' cost R := by
  rw [hR]
  refine ⟨hX.regs.trans he.regs, he.inv, le_trans hX.top he.top_le, he.noSyms,
    fun i hi => (hX.plain_trans he.plain) i hi.2 fun h => hi.1 h.1,
    Or.inr (Or.inr ⟨err, rfl, hroom, fun i hi => ?_, hX.fixed_end he.top_le hag hfix, hsyn⟩)⟩
  rw [hag i (hX.used hi), hX.agree i hi]

/-- The end with the chain of the forms in mode `TOPCODE`. -/
theorem endOk {cost : Nat} {fs : List TopForm} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hX : XExt m M) (hmode : M.mode = TOPCODE) (hk : M.k = m.k) (hroom : room m ≤ room M + cost)
    (hc : TopChainRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap m.top.toNat) M.val fs) :
    TopEnd t0 m M cost (.ok fs) :=
  ⟨hX.inv, hX.top, fun i h1 h2 => hX.noSyms ht0 hns i h1 h2,
    fun i hi => hX.plain i hi.2 fun h => hi.1 h.1,
    Or.inr (Or.inl ⟨fs, rfl, hX.live, hmode, hk, hroom, hX.agree, hX.fixed, hc⟩)⟩

/-- The start of the expansion of an expression of the top level. -/
theorem start {d e : Datum} {w : UInt64} (hs : ExpStart t0 { m with x := w, env := NONE } d [])
    (hX : XExt m M) (hmode : M.mode = EXPAND) (henv : M.env = NONE)
    (hdat : DatumRep M.heap m.top.toNat M.x e) (hlen : datumSize e < 2 ^ 24)
    (htree : (footList M.heap M.x e).Nodup) (hk : Anchored M.heap M.top.toNat M.k) :
    XStart t0 m.top.toNat M e [] :=
  ⟨hX.inv, hX.live, hs.t0_pos, hs.t0_le, hX.top, XExt.noSyms (m := m) hs.t0_pos hs.noSyms hX,
    SymsUnique.ext (m := m) hs.syms hX,
    .dat hdat, fun _ => hdat, by rw [henv]; exact .nil,
    by simp only [List.length_nil, Nat.zero_add]; exact hlen,
    fun h => absurd (hmode.symm.trans h) (by decide), htree, hk⟩

/-! ## Literals of the forms -/

/-- The literals of the forms of a successful end `m'` with the result `R` lie in `U`. -/
abbrev TLits (m' : Machine) (R : Except SyntaxError (List TopForm)) (U : Nat → Prop) : Prop :=
  ∀ fs, R = .ok fs → m'.status = 0 → TopLitsIn m'.heap m'.val fs U

theorem TLits.of_ne {m' : Machine} {R : Except SyntaxError (List TopForm)} {U : Nat → Prop}
    (h : m'.status ≠ 0) : TLits m' R U := fun _ _ h' => absurd h' h

theorem TLits.of_err {m' : Machine} {R : Except SyntaxError (List TopForm)} {U : Nat → Prop}
    {err : SyntaxError} (hR : R = .error err) : TLits m' R U := fun _ h _ => by
  rw [hR] at h; cases h

theorem Sp.ne {m' : Machine} (hs : Sp t0 m m') : m'.status ≠ 0 := by rw [hs.status]; decide

/-- A list without repeats of slots from 1 below `t` has at most `t - 1` elements. -/
theorem nodup_length_le {l : List Nat} {t : Nat} (hn : l.Nodup) (hb : ∀ j ∈ l, 1 ≤ j ∧ j < t) :
    l.length ≤ t - 1 := by
  have := hn.length_le_of_subset (l₂ := List.range' 1 (t - 1)) (fun j hj => by
    have := hb j hj; rw [List.mem_range'_1]; omega)
  rwa [List.length_range'] at this

/-- A list without repeats stays without repeats when a list without repeats whose elements lie in
its middle part `X` replaces `X`. -/
theorem nodup_mid {T X Y R : List Nat} (hn : (T ++ (X ++ R)).Nodup) (hY : Y.Nodup)
    (hYX : ∀ j ∈ Y, j ∈ X) : (T ++ (Y ++ R)).Nodup := by
  obtain ⟨hT, hXR, hdT⟩ := List.nodup_append.mp hn
  obtain ⟨-, hR, hdXR⟩ := List.nodup_append.mp hXR
  refine List.nodup_append.mpr ⟨hT, List.nodup_append.mpr ⟨hY, hR, fun a ha b hb =>
    hdXR a (hYX a ha) b hb⟩, fun a ha b hb => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hdT a ha b (List.mem_append_left _ (hYX b hb))
  · exact hdT a ha b (List.mem_append_right _ hb)

/-- Dropping two elements from the middle of a list gives a sublist. -/
theorem sublist_drop2 (T X Y S : List Nat) (a b : Nat) :
    List.Sublist (T ++ (X ++ (Y ++ S))) (T ++ ((a :: ((b :: X) ++ Y)) ++ S)) := by
  refine List.Sublist.append_left ?_ _
  simp only [List.cons_append, List.append_assoc]
  exact (List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)

/-- The literals of a definition's expression, which lie in the representation `X` of the
expression inside the representation `E` of the definition, take the definition's place among the
literals done and the lists left. -/
theorem lits_def {U : Nat → Prop} {T X E F S Y : List Nat} {a : Nat} (hXE : List.Sublist X E)
    (hold : (T ++ ((a :: (E ++ F)) ++ S)).Nodup ∧ ∀ j ∈ T ++ ((a :: (E ++ F)) ++ S), U j)
    (hY : Y.Nodup) (hYX : ∀ j ∈ Y, j ∈ X) :
    ((T ++ Y) ++ (F ++ S)).Nodup ∧ ∀ j ∈ (T ++ Y) ++ (F ++ S), U j := by
  have hsub : List.Sublist (T ++ (X ++ (F ++ S))) (T ++ ((a :: (E ++ F)) ++ S)) := by
    refine List.Sublist.append_left ?_ _
    simp only [List.cons_append, List.append_assoc]
    exact (hXE.append (List.Sublist.refl _)).trans (List.sublist_cons_self _ _)
  refine ⟨by rw [List.append_assoc]; exact nodup_mid (hsub.nodup hold.1) hY hYX,
    fun j hj => hold.2 j (hsub.subset ?_)⟩
  rw [List.append_assoc] at hj
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ (hYX j h))
    · exact List.mem_append_right _ (List.mem_append_right _ h)

/-! ## The allocation index restored -/

theorem linked_lower {h : Array Slot} {t t' : Nat} {link : Slot → UInt64} {w : UInt64}
    {is : List Nat} (hl : Linked h t link w is) (hb : ∀ i ∈ is, i < t') :
    Linked h t' link w is := by
  induction is generalizing w with
  | nil => exact hl
  | cons j is ih =>
    obtain ⟨e, h1, -, hr⟩ := hl
    exact ⟨e, h1, hb j (by simp), ih hr fun i hi => hb i (by simp [hi])⟩

theorem inv_restore {t : UInt64} (hM : Inv M) (h1 : 1 ≤ t.toNat) (h2 : t.toNat ≤ M.top.toNat)
    (hf : ∀ i ∈ freeSlots M, i < t.toNat) : Inv { M with top := t } :=
  ⟨hM.size, hM.cap_le, h1, by have := hM.top_le; exact le_trans h2 this, hM.out_size, hM.len_le,
    hM.outCap_le, linked_lower hM.freeList hf, hM.freeLen, hM.freeKind,
    fun i hi => hM.unmarked i (by change i < t.toNat at hi; omega)⟩

/-- The allocation index restored to the start's, when the free list lies below it and the new
slots below it are fixed under it. -/
theorem XExt.restore (hm : Inv m) (hX : XExt m M) (hf : ∀ i ∈ freeSlots M, i < m.top.toNat)
    (hfix : ∀ i, NewIn m M i → i < m.top.toNat → SlotFixed M.heap m.top.toNat i) :
    XExt m { M with top := m.top } :=
  ⟨inv_restore hX.inv hm.top_pos hX.top hf, hX.live, le_rfl, hX.agree,
    fun i hi => ⟨(hX.kinds i ⟨hi.1, hi.2.mono hX.top⟩).1, hfix i ⟨hi.1, hi.2.mono hX.top⟩ hi.2.2.1⟩,
    hX.regs.trans rfl⟩

theorem Sp.restore (hm : Inv m) (hs : Sp t0 m M) (hf : ∀ i ∈ freeSlots M, i < m.top.toNat) :
    Sp t0 m { M with top := m.top } :=
  ⟨inv_restore hs.inv hm.top_pos hs.top_le hf, hs.regs.trans rfl, le_rfl,
    fun i h1 h2 => hs.noSyms i h1 (by change i < m.top.toNat at h2; have := hs.top_le; omega),
    fun i hU hc => hs.plain i (hU.mono hs.top_le) hc, hs.status⟩

/-! ## Stacks of pending lists -/

/-- A stack of pending lists in pairs below `t`, from the word `p` to the word `bot`: each pair
holds a list in field `a` and the rest of the stack in field `b`. -/
inductive Stk (h : Array Slot) (tc t : Nat) (bot : UInt64) : UInt64 → List Datum → Prop
  | nil : Stk h tc t bot bot []
  | cons {p i ld ls} : Obj t p i → (h[i]!).kind = mkKind K_PAIR 0 0 → DatumRep h tc (h[i]!).a ld →
      Stk h tc t bot (h[i]!).b ls → Stk h tc t bot p (ld :: ls)

theorem Stk.same {h h' : Array Slot} {tc t t' : Nat} {bot p : UInt64} {ls : List Datum}
    (hd : DataSame h h' t) (htc : tc ≤ t) (ht : t ≤ t') (hs : Stk h tc t bot p ls) :
    Stk h' tc t' bot p ls := by
  induction hs with
  | nil => exact .nil
  | @cons p i ld ls ho hk ha _ ih =>
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hk]; exact kindByte_mkKind (by decide) (by decide)
    have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
    exact .cons (ho.mono ht) (by rw [e]; exact hk) (by rw [e]; exact ha.same (hd.mono htc))
      (by rw [e]; exact ih)

theorem Stk.ext {tc : Nat} {bot p : UInt64} {ls : List Datum} {M' : Machine} (hX : XExt M M')
    (htc : tc ≤ M.top.toNat) (hs : Stk M.heap tc M.top.toNat bot p ls) :
    Stk M'.heap tc M'.top.toNat bot p ls :=
  hs.same (DataSame.of_agree hX.agree) htc hX.top

/-- The word of a stack refers to its first pair, or is the word of its bottom. -/
theorem Stk.anchored {h : Array Slot} {tc t : Nat} {bot p : UInt64} {ls : List Datum}
    (hs : Stk h tc t bot p ls) (hb : Anchored h t bot) : Anchored h t p := by
  cases hs with
  | nil => exact hb
  | cons ho hk _ _ =>
    exact Anchored.obj ho (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)

/-- The rest of a stack below its first pair. -/
theorem Stk.pop {h : Array Slot} {tc t : Nat} {bot : UInt64} {i : Nat} {ld : Datum}
    {ls : List Datum} (hs : Stk h tc t bot (ref i) (ld :: ls)) (hi : i < 2 ^ 61) :
    Stk h tc t bot (h[i]!).b ls := by
  cases hs with
  | cons ho _ _ hr =>
    obtain rfl := (ref_inj hi ho.lt).mp ho.1
    exact hr

/-- The slots of the representations of the pending lists of a stack. -/
def stkFoot (h : Array Slot) : UInt64 → List Datum → List Nat
  | _, [] => []
  | p, l :: ls => footList h (h[refIdx p]!).a l ++ stkFoot h (h[refIdx p]!).b ls

theorem stkFoot_cons_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) (l : Datum)
    (ls : List Datum) :
    stkFoot h (ref i) (l :: ls) = footList h (h[i]!).a l ++ stkFoot h (h[i]!).b ls := by
  rw [stkFoot, refIdx_ref_eq hi]

/-- The pending lists' representations in an arena that keeps the data. -/
theorem Stk.stkFoot_same {h h' : Array Slot} {tc t : Nat} {bot p : UInt64} {ls : List Datum}
    (hd : DataSame h h' t) (htc : tc ≤ t) (hs : Stk h tc t bot p ls) :
    stkFoot h' p ls = stkFoot h p ls := by
  induction hs with
  | nil => rfl
  | @cons p i ld ls ho hk ha _ ih =>
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hk]; exact kindByte_mkKind (by decide) (by decide)
    have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
    rw [ho.1, stkFoot_cons_ref _ ho.lt, stkFoot_cons_ref _ ho.lt, e, ih,
      ha.footList_same (hd.mono htc)]

/-! ## The loop of `allDefinitions` -/

/-- The state of the loop of `allDefinitions`: the machine, the current list, the stack of
pending lists, and the flag of the end. -/
abbrev ADState := Machine × UInt64 × UInt64 × UInt64

def adCond (s : ADState) : Bool := s.2.2.2 == 0 && s.1.status == 0

def adStep (s : ADState) : ADState :=
  let m := s.1
  let cur := s.2.1
  let stack := s.2.2.1
  if isPair m.heap cur then
    let e := fa m.heap cur
    let kw := if isPair m.heap e then keywordOf m.heap (fa m.heap e) else 0
    let rest := fb m.heap cur
    if kw == KW_DEFINE then (m, rest, stack, 0)
    else if kw == KW_BEGIN then
      let inner := fb m.heap e
      let m := allocSlot m (mkKind K_PAIR 0 0) rest stack 0 0
      let v := m.val
      (m, inner, v, 0)
    else (m, cur, stack, 2)
  else if cur == NILV then
    if stack == NILV then (m, cur, stack, 1)
    else
      let next := fa m.heap stack
      let below := fb m.heap stack
      (m, next, below, 0)
  else (m, cur, stack, 2)

theorem allDefinitions_eq (m : Machine) (l : UInt64) :
    allDefinitions m l =
      ({ (LeanExe.repeatWhile m.cap (m, l, NILV, 0) adCond adStep).1 with top := m.top },
        (LeanExe.repeatWhile m.cap (m, l, NILV, 0) adCond adStep).2.2.2 == 1) := rfl

theorem go_stop {k : Nat} {s : ADState} (h : adCond s = false) :
    LeanExe.repeatWhile.go adCond adStep k s = s := by
  cases k <;> simp [LeanExe.repeatWhile.go, h]

/-- The end of the loop of `allDefinitions` from `m0`: the flag 1 exactly when the reference
finds only definitions, with every allocated pair still a pair and those below the start's
allocation index fixed under it, or the outcome *out of space*. -/
def ADEnd (t0 : Nat) (m0 : Machine) (R0 : Nat) (b0 : Bool) (s : ADState) : Prop :=
  (XExt m0 s.1 ∧ (∀ i ∈ freeSlots s.1, i < m0.top.toNat) ∧
    (∀ i, NewIn m0 s.1 i → i < m0.top.toNat → SlotFixed s.1.heap m0.top.toNat i) ∧
    room m0 ≤ room s.1 + R0 ∧ s.1.k = m0.k ∧ (s.2.2.2 == 1) = b0) ∨
  (Spent t0 m0 s.1 ∧ room m0 ≤ R0 ∧ (s.2.2.2 == 1) = false)

theorem isPair_nil (h : Array Slot) : isPair h NILV = false := by
  rw [isPair_datum (DatumRep.nil (h := h) (t := 0))]; rfl

theorem adStep_pair {M : Machine} {sw : UInt64} {i : Nat} (hi : i < 2 ^ 61)
    (hp : isPair M.heap (ref i) = true) {kwv : UInt64}
    (hk : (if isPair M.heap (M.heap[i]!).a = true then keywordOf M.heap (fa M.heap (M.heap[i]!).a)
      else 0) = kwv) :
    adStep (M, ref i, sw, 0) =
      if kwv == KW_DEFINE then (M, (M.heap[i]!).b, sw, 0)
      else if kwv == KW_BEGIN then
        (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0, fb M.heap (M.heap[i]!).a,
          (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0).val, 0)
      else (M, ref i, sw, 2) := by
  unfold adStep
  simp only [hp, ite_true, fa_at _ hi, fb_at _ hi, hk]

theorem adStep_end (M : Machine) : adStep (M, NILV, NILV, 0) = (M, NILV, NILV, 1) := by
  unfold adStep; simp [isPair_nil]

theorem adStep_pop (M : Machine) {p : Nat} (hp : p < 2 ^ 61) :
    adStep (M, NILV, ref p, 0) = (M, (M.heap[p]!).a, (M.heap[p]!).b, 0) := by
  have hne : (ref p == NILV) = false := by
    rw [beq_eq_false_iff_ne]; exact ne_ref_of_tag (by decide) hp |>.symm
  unfold adStep; simp only [isPair_nil, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
    hne, fa_at _ hp, fb_at _ hp]

theorem adStep_other {M : Machine} {cw sw : UInt64} (hp : isPair M.heap cw = false)
    (hn : (cw == NILV) = false) : adStep (M, cw, sw, 0) = (M, cw, sw, 2) := by
  unfold adStep; simp [hp, hn]

theorem ad_loop {t0 : Nat} {m0 : Machine} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (R0 : Nat) (b0 : Bool) :
    ∀ (k : Nat) (M : Machine) (cw sw : UInt64) (cur : Datum) (ls : List Datum),
      XExt m0 M → (∀ i ∈ freeSlots M, i < m0.top.toNat) →
      (∀ i, NewIn m0 M i → i < m0.top.toNat → SlotFixed M.heap m0.top.toNat i) →
      (freeSlots M = [] ∨ Stk M.heap m0.top.toNat m0.top.toNat NILV sw ls) → M.k = m0.k →
      DatumRep M.heap m0.top.toNat cw cur → Stk M.heap m0.top.toNat M.top.toNat NILV sw ls →
      room m0 + (datumSize cur + sizes ls) ≤ room M + R0 →
      b0 = (Demos.Scheme.Semantics.allDefinitions cur && allDefs ls) →
      (footList M.heap cw cur).length + (stkFoot M.heap sw ls).length + ls.length < k →
      ADEnd t0 m0 R0 b0 (LeanExe.repeatWhile.go adCond adStep k (M, cw, sw, 0)) := by
  intro k
  induction k with
  | zero => intro M cw sw cur ls _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro M cw sw cur ls hX hf hI hJ hkM hd hst hroom hb hk
    have htc : m0.top.toNat ≤ M.top.toNat := hX.top
    rw [LeanExe.repeatWhile.go, ite_eq_left (by simp [adCond, hX.live])]
    have hfin : ∀ (s : ADState), s = (M, cw, sw, 2) → b0 = false →
        ADEnd t0 m0 R0 b0 (LeanExe.repeatWhile.go adCond adStep k s) := by
      rintro s rfl hb'
      rw [go_stop (by simp [adCond])]
      exact Or.inl ⟨hX, hf, hI, by show room m0 ≤ room M + R0; omega, hkM, by rw [hb']; rfl⟩
    have hother : isPair M.heap cw = false → (cw == NILV) = false → b0 = false →
        ADEnd t0 m0 R0 b0 (LeanExe.repeatWhile.go adCond adStep k (adStep (M, cw, sw, 0))) :=
      fun h1 h2 h3 => hfin _ (adStep_other h1 h2) h3
    have hnn : ∀ {d : Datum}, DatumRep M.heap m0.top.toNat cw d → d ≠ .nil → (cw == NILV) = false :=
      fun hd' hn => by rw [beq_eq_false_iff_ne]; intro e; exact hn (hd'.eq_nil.mp e)
    cases cur with
    | nil =>
      have hcw : cw = NILV := hd.eq_nil.mpr rfl
      subst hcw
      cases hst with
      | nil =>
        rw [adStep_end, go_stop (by simp [adCond])]
        refine Or.inl ⟨hX, hf, hI, by show room m0 ≤ room M + R0; simp only [sizes] at hroom; omega,
          hkM, ?_⟩
        rw [hb]; rfl
      | @cons p i ld ls' ho hki hda hrest =>
        rw [ho.1, stkFoot_cons_ref _ ho.lt] at hk
        rw [ho.1, adStep_pop M ho.lt]
        refine ih M _ _ ld ls' hX hf hI (hJ.imp id fun h => by rw [ho.1] at h; exact h.pop ho.lt)
          hkM hda hrest ?_ ?_ ?_
        · simp only [sizes, datumSize] at hroom; omega
        · rw [hb]; simp [allDefs, Demos.Scheme.Semantics.allDefinitions]
        · simp only [List.length_append, List.length_cons] at hk
          have h0 : footList M.heap NILV Datum.nil = [] := rfl
          rw [h0, List.length_nil] at hk; omega
    | pair e more =>
      obtain ⟨i, n, ho, hki, hde, hdm⟩ := hd.pair_inv
      have hcw := ho.1
      subst hcw
      have hp : isPair M.heap (ref i) = true := by rw [isPair_datum hd]; rfl
      have hkw := kwOf_datum hde
      rw [adStep_pair ho.lt hp hkw]
      have hsz : datumSize (.pair e more) = datumSize e + datumSize more + 1 := rfl
      rw [footList_pair_ref _ ho.lt] at hk
      simp only [List.length_cons, List.length_append] at hk
      rcases elem_cases e with ⟨r, rfl⟩ | ⟨inner, rfl⟩ | ⟨h1, h2, h3⟩
      · have : (kwOf (.pair (.sym (kw "define")) r) == KW_DEFINE) = true := by
          simp [kwOf, kwCode_define]
        rw [ite_eq_left this]
        refine ih M _ _ more ls hX hf hI hJ hkM hdm hst ?_ ?_ ?_
        · omega
        · rw [hb]; simp [Demos.Scheme.Semantics.allDefinitions, isDefinition]
        · omega
      · have h1 : (kwOf (.pair (.sym (kw "begin")) inner) == KW_DEFINE) = false := by
          simp [kwOf, kwCode_begin, KW_BEGIN, KW_DEFINE]
        have h2 : (kwOf (.pair (.sym (kw "begin")) inner) == KW_BEGIN) = true := by
          simp [kwOf, kwCode_begin]
        rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h2]
        obtain ⟨ie, ne, hoe, hke, hds, hdi⟩ := hde.pair_inv
        have hfb : fb M.heap (M.heap[i]!).a = (M.heap[ie]!).b := by rw [hoe.1, fb_at _ hoe.lt]
        rw [hfb]
        have hsz2 : datumSize (.pair (.sym (kw "begin")) inner) = datumSize inner + 2 := by
          simp only [datumSize]; omega
        by_cases hr : 0 < room M
        · have hM := hX.inv
          have hFS : FixedSlot M.heap M.top.toNat ⟨mkKind K_PAIR 0 0, (M.heap[i]!).b, sw, 0, 0⟩ :=
            FixedSlot.all (FixedKind.pair 0) (hdm.anchored.mono fun _ hj => hj.mono htc)
              (hst.anchored (Anchored.of_tag (by decide))) Anchored.zero Anchored.zero
          have hXa : XExt M (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0) :=
            (XExt.refl hM hX.live).alloc hr (NewKind.pair 0) _ _ _ _ hFS
          have hFu := (allocSlot_used hM hr (kind := mkKind K_PAIR 0 0)
            (by rw [kindByte_mkKind (by decide) (by decide)]; decide)
            (M.heap[i]!).b sw 0 0 (Fresh M 0)).mpr (Or.inr rfl)
          have hFs : (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0).heap[Fresh M 0]! =
              ⟨mkKind K_PAIR 0 0, (M.heap[i]!).b, sw, 0, 0⟩ := by
            rw [allocSlot_get hM hr, ite_eq_left rfl]
          have hq61 : Fresh M 0 < 2 ^ 24 := by
            have := hM.cap_le; have := fresh_lt_cap hM hr; omega
          have hDS : DataSame M.heap (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0).heap
              M.top.toNat := DataSame.of_agree hXa.agree
          have hU0 : ∀ j, Used M.heap m0.top.toNat j →
              Used (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b sw 0 0).heap m0.top.toNat j :=
            fun j hj => ⟨hj.1, hj.2.1, by
              rw [allocSlot_get_used hM _ _ _ _ _ (hj.mono htc)]; exact hj.2.2⟩
          -- a pair below the start's allocation index comes from the free list, which serves
          -- every earlier pair of the stack too
          have hstk0 : Fresh M 0 < m0.top.toNat →
              Stk M.heap m0.top.toNat m0.top.toNat NILV sw ls := fun hlt0 =>
            hJ.resolve_left fun hn => by
              have h0 : M.nfree.toNat = 0 := by rw [← hM.freeLen, hn]; rfl
              rw [fresh_of_le (by omega)] at hlt0; omega
          have hFS0 : Fresh M 0 < m0.top.toNat →
              FixedSlot M.heap m0.top.toNat ⟨mkKind K_PAIR 0 0, (M.heap[i]!).b, sw, 0, 0⟩ :=
            fun hlt0 => FixedSlot.all (FixedKind.pair 0) hdm.anchored
              ((hstk0 hlt0).anchored (Anchored.of_tag (by decide))) Anchored.zero Anchored.zero
          refine ih _ _ _ inner (more :: ls) (hX.alloc hr (NewKind.pair 0) _ _ _ _ hFS) ?_ ?_ ?_ ?_
            ?_ ?_ ?_ ?_ ?_
          · rw [allocSlot_freeSlots hM hr]
            exact fun j hj => hf j (List.mem_of_mem_tail hj)
          · intro j hj hj0
            by_cases e : j = Fresh M 0
            · show FixedSlot _ _ _
              rw [allocSlot_get hM hr, ite_eq_left e]
              exact (hFS0 (by rw [← e]; exact hj0)).mono hU0
            · have hjM : Used M.heap M.top.toNat j :=
                ((allocSlot_used hM hr (NewKind.pair 0).ne_zero _ _ _ _ j).mp hj.2).resolve_right e
              exact (hI j ⟨hj.1, hjM⟩ hj0).mono hU0 (by rw [allocSlot_get hM hr, ite_eq_right e])
          · by_cases hn : freeSlots M = []
            · left; rw [allocSlot_freeSlots hM hr, hn]; rfl
            · right
              have hlt0 : Fresh M 0 < m0.top.toNat := by
                have h0 : 0 < M.nfree.toNat := Nat.pos_of_ne_zero fun h =>
                  hn (List.eq_nil_of_length_eq_zero (by rw [hM.freeLen]; exact h))
                rw [fresh_of_lt h0]; exact hf _ (hM.fresh_mem h0)
              rw [allocSlot_val hM hr]
              exact .cons ⟨rfl, hFu.1, hlt0, hq61⟩ (by rw [hFs])
                (by rw [hFs]; exact hdm.ext hXa htc)
                (by rw [hFs]; exact (hstk0 hlt0).same (hDS.mono htc) le_rfl le_rfl)
          · rw [allocSlot_ok hM hr]; exact hkM
          · exact hdi.ext hXa htc
          · rw [allocSlot_val hM hr]
            refine .cons ⟨rfl, hFu.1, hFu.2.1, by
                have := hM.cap_le; have := fresh_lt_cap hM hr; omega⟩
              (by rw [hFs]) (by rw [hFs]; exact hdm.ext hXa htc)
              (by rw [hFs]; exact hst.ext hXa htc)
          · rw [allocSlot_room hM hr]; simp only [sizes] at hroom ⊢; omega
          · rw [hb]; simp [Demos.Scheme.Semantics.allDefinitions, isDefinition, allDefs,
              begin_beq_define, Bool.and_assoc]
          · rw [allocSlot_val hM hr, stkFoot_cons_ref _ (by omega), hFs]
            dsimp only
            rw [hdi.footList_same (hDS.mono htc), hdm.footList_same (hDS.mono htc),
              hst.stkFoot_same hDS htc]
            rw [hoe.1, footList_pair_ref _ hoe.lt] at hk
            have h0 : footList M.heap (M.heap[ie]!).a (.sym (kw "begin")) = [] := rfl
            simp only [h0, List.length_cons, List.length_append, List.length_nil] at hk ⊢
            omega
        · have h0 : room M = 0 := by omega
          rw [go_stop (by
            rw [allocSlot_full hX.inv h0, fail_of_zero hX.live]; simp [adCond, S_SPACE])]
          refine Or.inr ⟨Spent.of_full hX ht0 hns h0 _ _ _ _ _, by omega, rfl⟩
      · rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
        rw [go_stop (by simp [adCond])]
        refine Or.inl ⟨hX, hf, hI, by show room m0 ≤ room M + R0; omega, hkM, ?_⟩
        rw [hb]; simp [Demos.Scheme.Semantics.allDefinitions, h3]
    | _ =>
      refine hother (by rw [isPair_datum hd]; rfl) (hnn hd (by simp)) ?_
      rw [hb]; simp [Demos.Scheme.Semantics.allDefinitions]

/-- `allDefinitions` against the reference: the result of the reference with the allocated pairs
in use, or the outcome *out of space*. -/
theorem ad_spec {t0 : Nat} {m : Machine} {wr : UInt64} {rest : Datum} (hm : Inv m)
    (hl : m.status = 0) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hd : DatumRep m.heap m.top.toNat wr rest) (hfuel : (footList m.heap wr rest).length < m.cap.toNat) :
    (XExt m (allDefinitions m wr).1 ∧ room m ≤ room (allDefinitions m wr).1 + datumSize rest ∧
      (allDefinitions m wr).1.k = m.k ∧
      (allDefinitions m wr).2 = Demos.Scheme.Semantics.allDefinitions rest) ∨
    (Sp t0 m (allDefinitions m wr).1 ∧ room m ≤ datumSize rest ∧
      (allDefinitions m wr).2 = false) := by
  have hloop := ad_loop ht0 hns (datumSize rest) (Demos.Scheme.Semantics.allDefinitions rest)
    m.cap.toNat m wr NILV rest [] (XExt.refl hm hl) (fun i hi => (hm.free_mem hi).2)
    (fun _ h _ => absurd h.2 h.1) (Or.inr .nil) rfl hd .nil
    (by simp [sizes]) (by simp [allDefs]) (by simp only [stkFoot, List.length_nil]; omega)
  have e : LeanExe.repeatWhile m.cap (m, wr, NILV, 0) adCond adStep =
      LeanExe.repeatWhile.go adCond adStep m.cap.toNat (m, wr, NILV, 0) := rfl
  rw [allDefinitions_eq, e]
  generalize LeanExe.repeatWhile.go adCond adStep m.cap.toNat (m, wr, NILV, 0) = st at hloop ⊢
  dsimp only
  rcases hloop with ⟨hX, hf, hI, hr, hk, hb⟩ | ⟨hs, hr, hb⟩
  · refine Or.inl ⟨XExt.restore hm hX hf hI, ?_, hk, hb⟩
    have := hX.top
    have h2 : room st.1 ≤ st.1.nfree.toNat + (st.1.cap.toNat - m.top.toNat) := by
      unfold room; omega
    show room m ≤ st.1.nfree.toNat + (st.1.cap.toNat - m.top.toNat) + _
    omega
  · refine Or.inr ⟨(spOfSpent hs).restore hm (by rw [hs.freeSlots_nil]; simp), hr, hb⟩

/-! ## Returns to the frames of the top level -/

theorem expandReturn_topOne {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_TOPONE) :
    expandReturn M = { node { M with k := s.a } C_CHAIN M.val NONE 0 with mode := TOPCODE } := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hs, hsub, X_LIST, X_BIND, X_APPOP, X_ARGS, X_LAMBDA, X_BEGIN, X_IF,
    X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE, X_CASEWALK, X_QQCONS, X_QQAPPEND, X_QQWRAP,
    X_QQVEC, X_TOPONE]

theorem expandReturn_topDef {M : Machine} {f : Nat} {s : Slot} (hk : M.k = ref f)
    (hf61 : f < 2 ^ 61) (hs : M.heap[f]! = s) (hsub : subOf s.kind = X_TOPDEF) :
    expandReturn M = retTopDef M := by
  unfold expandReturn
  simp [hk, slotAt_ref _ hf61, hs, hsub, X_LIST, X_BIND, X_APPOP, X_ARGS, X_LAMBDA, X_BEGIN, X_IF,
    X_SET, X_LET, X_LETREC, X_OR, X_CONDIF, X_CASE, X_CASEWALK, X_QQCONS, X_QQAPPEND, X_QQWRAP,
    X_QQVEC, X_TOPONE, X_TOPDEF]

theorem step_TOPWALK (names : Array UInt64) (src : LeanExe.Bytes) {M : Machine}
    (hm : M.mode = TOPWALK) : step names src M = topWalk M := by
  unfold step; simp [hm, EVAL, RETURN, APPLY, READ, EXPAND, EXPANDED, EXP_OR, EXP_AND, EXP_COND,
    EXP_QQ, CASECL, TOPWALK]

/-- The code of a subexpansion from `M1` to `M2`, after later steps that extend `M2`, with the
constants and the symbols of the start `m`. -/
theorem code_move {M1 M2 M3 : Machine} {σ : List Var} {v : UInt64} {e : Expr} {N : Nat → Prop}
    (hX1 : XExt m M1) (hX12 : XExt M1 M2) (hX23 : XExt M2 M3) (hN : ∀ i, NewIn M1 M2 i → N i)
    (hc : CodeRep M2.heap M1.top.toNat (NewIn M1 M2) (ExpConst M2.heap m.top.toNat) σ v e) :
    CodeRep M3.heap m.top.toNat N (ExpConst M3.heap m.top.toNat) σ v e := by
  have hX3 := (hX1.trans hX12).trans hX23
  have htc : m.top.toNat ≤ M2.top.toNat := le_trans hX1.top hX12.top
  refine hc.move hN (fun i _ hi _ => hX23.agree i hi.2) (fun w s hs => ?_)
    (DataSame.of_agree fun i hi => hX23.agree i (hi.mono htc))
  exact (((hs.keep (Keep.refl (fun _ => none) _ _) hX12.top).back hX12).back hX1).ext hX3 le_rfl

/-! ## A datum as an expression -/

/-- The machine `M` with the registers of the expander set. -/
abbrev regs (M : Machine) (x env val nargs mode k : UInt64) : Machine :=
  { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k }

/-- The expression path of `topExpand`: the frame `X_TOPONE`, the expansion of the datum, and
the cell of its form. -/
theorem exprPath (hx : ∀ d, XSpec d) (names : Array UInt64) (src : LeanExe.Bytes) {d : Datum}
    {w : UInt64} (hs : ExpStart t0 { m with x := w, env := NONE } d []) (hX : XExt m M)
    (hk : M.k = m.k) (hkm : Anchored m.heap m.top.toNat m.k)
    (hroom : room m ≤ room M + datumSize d) :
    ∃ n m', ReachOff names src n
      { pushFrame M X_TOPONE 0 0 0 with x := w, env := NONE, mode := EXPAND } m' ∧
      ExpRegs m m' ∧ TopEnd t0 m m' (topCost d) (topExpr d) ∧
      TLits m' (topExpr d) (FootIn m.heap w d) := by
  have hM := hX.inv
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  have hlen : datumSize d < 2 ^ 24 := by have := hs.len; simpa using this
  unfold topCost
  by_cases hr : 0 < room M
  · have hA := hX.alloc hr (NewKind.frame X_TOPONE 0) M.k 0 0 0
      (FixedSlot.frame (by decide) (by rw [hk]; exact hX.anchored hkm) Anchored.zero Anchored.zero
        Anchored.zero)
    obtain ⟨A, hAe⟩ : ∃ A, A = allocSlot M (mkKind K_FRAME X_TOPONE 0) M.k 0 0 0 := ⟨_, rfl⟩
    have hM1e : { pushFrame M X_TOPONE 0 0 0 with x := w, env := NONE, mode := EXPAND } =
        { A with x := w, env := NONE, val := A.val, nargs := A.nargs, mode := EXPAND,
                 k := A.val } := by rw [hAe]; rfl
    rw [hM1e]
    obtain ⟨M1, hM1⟩ : ∃ M1, { A with x := w, env := NONE, val := A.val, nargs := A.nargs,
                                      mode := EXPAND, k := A.val } = M1 := ⟨_, rfl⟩
    rw [hM1]
    rw [← hAe] at hA
    have hX1 : XExt m M1 := hM1 ▸ hA.upd _ _ _ _ _ _
    have hF : M1.heap[Fresh M 0]! = ⟨mkKind K_FRAME X_TOPONE 0, M.k, 0, 0, 0⟩ := by
      rw [← hM1]; show A.heap[Fresh M 0]! = _
      rw [hAe, allocSlot_get hM hr, ite_eq_left rfl]
    have hFu : Used M1.heap M1.top.toNat (Fresh M 0) := by
      rw [← hM1]; show Used A.heap A.top.toNat _
      rw [hAe]
      exact (allocSlot_used hM hr (kind := mkKind K_FRAME X_TOPONE 0)
        (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
    have hk1 : M1.k = ref (Fresh M 0) := by
      rw [← hM1]; show A.val = _; rw [hAe]; exact allocSlot_val hM hr _ _ _ _ _
    have hroom1 : room M1 = room M - 1 := by
      rw [← hM1]; show room A = _; rw [hAe]; exact allocSlot_room hM hr _ _ _ _ _
    have hM1x : M1.x = w := by rw [← hM1]
    have hfd : footList M1.heap w d = footList m.heap w d := hs.data.footList_ext hX1 le_rfl
    have hst : XStart t0 m.top.toNat M1 d [] :=
      start hs hX1 (by rw [← hM1]) (by rw [← hM1])
        (by rw [hM1x]; exact hs.data.ext hX1 le_rfl) hlen (by rw [hM1x, hfd]; exact hs.tree)
        (by rw [hk1]; exact anchored_used hX1.inv hFu)
    obtain ⟨n1, M2, hr1, he, hl⟩ := hx d names src t0 m.top.toNat M1 [] _ hst
      (modeResult_expand (by rw [← hM1]) d)
    rcases he.out with ⟨hst2, hlt⟩ | ⟨e, hed, hst2, hmode2, hk2, hroom2, hag2, hkinds2, hcode⟩ |
        ⟨err, hed, hroomE, hag2, hfix2, hsyn⟩
    · have hsp := Sp.of_xend hX1 he hst2
      refine ⟨n1, M2, hr1, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
      unfold expCost at hlt ⊢; omega
    · have hX12 : XExt M1 M2 := ⟨he.inv, hst2, he.top_le, hag2, hkinds2, he.regs⟩
      have hX2 := hX1.trans hX12
      have hF2 : M2.heap[Fresh M 0]! = ⟨mkKind K_FRAME X_TOPONE 0, M.k, 0, 0, 0⟩ := by
        rw [hag2 _ hFu, hF]
      have hF61 : Fresh M 0 < 2 ^ 61 := by have := fresh_lt_cap hM hr; have := hM.cap_le; omega
      have hstep : step names src M2 =
          { node { M2 with k := M.k } C_CHAIN M2.val NONE 0 with mode := TOPCODE } :=
        (step_EXPANDED names src hmode2).trans
          (expandReturn_topOne (by rw [hk2, hk1]) hF61 hF2 (subOf_frame _ _))
      have hrun : ReachOff names src (n1 + 1) M1
          { node { M2 with k := M.k } C_CHAIN M2.val NONE 0 with mode := TOPCODE } :=
        hr1.trans (hstep ▸ ReachOff.one hst2 (by rw [hmode2]; decide)
          ⟨by rw [hmode2]; decide, by rw [hmode2]; decide, by rw [hmode2]; decide⟩)
      have hXk : XExt m { M2 with k := M.k } := hX2.upd M2.x M2.env M2.val M2.nargs M2.mode M.k
      have hM2 : Inv { M2 with k := M.k } := hXk.inv
      have hFr : Fresh { M2 with k := M.k } 0 = Fresh M2 0 := rfl
      obtain ⟨B, hB⟩ : ∃ B, B = allocSlot { M2 with k := M.k } (codeKind C_CHAIN) M2.val NONE 0 0 :=
        ⟨_, rfl⟩
      have hfc : FixedSlot M2.heap M2.top.toNat ⟨codeKind C_CHAIN, M2.val, NONE, 0, 0⟩ :=
        FixedSlot.code (by decide) (hcode.anchored fun _ hi => hi.2) Anchored.none Anchored.zero
      by_cases hr2 : 0 < room M2
      · have hXB : XExt m B := hB ▸ hXk.alloc hr2 (NewKind.code C_CHAIN) M2.val NONE 0 0 hfc
        have hXc := hXB.upd M2.x M2.env (ref (Fresh M2 0)) M2.nargs TOPCODE M.k
        have hcell : B.heap[Fresh M2 0]! = ⟨codeKind C_CHAIN, M2.val, NONE, 0, 0⟩ := by
          rw [hB, allocSlot_get hM2 hr2, hFr, ite_eq_left rfl]
        have heq : { node { M2 with k := M.k } C_CHAIN M2.val NONE 0 with mode := TOPCODE } =
            regs B M2.x M2.env (ref (Fresh M2 0)) M2.nargs TOPCODE M.k := by
          unfold node; rw [hB, allocSlot_ok hM2 hr2, hFr]
        rw [heq] at hrun
        rw [show topExpr d = .ok [.expr e] by unfold topExpr; rw [hed]]
        have hX23 : XExt M2 (regs B M2.x M2.env (ref (Fresh M2 0)) M2.nargs TOPCODE M.k) :=
          (hB ▸ ((XExt.refl he.inv hst2).upd M2.x M2.env M2.val M2.nargs M2.mode M.k).alloc
            hr2 (NewKind.code C_CHAIN) M2.val NONE 0 0 hfc).upd _ _ _ _ _ _
        have hc61 : Fresh M2 0 < 2 ^ 61 := by
          have h1 : Fresh M2 0 < M2.cap.toNat := fresh_lt_cap hM2 hr2
          have h2 : M2.cap.toNat ≤ 2 ^ 24 := hM2.cap_le
          omega
        refine ⟨n1 + 1, _, hrun, hXc.regs, endOk ht0 hns hXc rfl hk ?_ ?_, ?_⟩
        rotate_left 2
        · intro fs hfs _
          cases hfs
          show TopLitsIn B.heap (ref (Fresh M2 0)) [.expr e] _
          have hfoot : topChainFoot B.heap (ref (Fresh M2 0)) [.expr e] =
              codeFoot M2.heap M2.val e := by
            rw [topChainFoot_cons, fa_ref_eq _ hc61, fb_ref_eq _ hc61, hcell, topChainFoot_nil,
              List.append_nil]
            exact hcode.codeFoot_ext hX23 (fun _ hi => hi.2) (le_trans hX1.top hX12.top)
          obtain ⟨hn, hin⟩ := hl e hed hst2
          unfold TopLitsIn
          rw [hfoot]
          refine ⟨hn, fun j hj => ?_⟩
          have := hin j hj
          change j ∈ footList M1.heap M1.x d at this
          rw [hM1x, hfd] at this
          exact this
        · show room m ≤ room B + _
          rw [hB, allocSlot_room hM2 hr2]
          change room M2 - 1 + _ ≥ _
          unfold expCost at hroom2 ⊢; omega
        · have hc24 : Fresh M2 0 < 2 ^ 24 := by
            have h1 : Fresh M2 0 < M2.cap.toNat := fresh_lt_cap hM2 hr2
            have h2 : M2.cap.toNat ≤ 2 ^ 24 := hM2.cap_le
            omega
          have hBu : Used B.heap B.top.toNat (Fresh M2 0) := by
            rw [hB]
            exact (allocSlot_used hM2 hr2 (kind := codeKind C_CHAIN)
              (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr hFr.symm)
          have hcN : NewIn m (regs B M2.x M2.env (ref (Fresh M2 0)) M2.nargs TOPCODE M.k)
              (Fresh M2 0) := ⟨fun hu => fresh_not_used hM2 0 (hXk.used hu), hBu⟩
          refine .cons ⟨rfl, fresh_pos hM2 0, hcN, hc24, 0, ?_⟩ (.expr ?_) ?_
          · show (B.heap[Fresh M2 0]!).kind = _
            rw [hcell]; rfl
          · show CodeRep _ _ _ _ _ (B.heap[Fresh M2 0]!).a e
            rw [hcell]
            have hX23 : XExt M2 (regs B M2.x M2.env (ref (Fresh M2 0)) M2.nargs TOPCODE M.k) :=
              (hB ▸ ((XExt.refl he.inv hst2).upd M2.x M2.env M2.val M2.nargs M2.mode M.k).alloc
                hr2 (NewKind.code C_CHAIN) M2.val NONE 0 0 hfc).upd _ _ _ _ _ _
            exact code_move hX1 hX12 hX23 (fun i hi => ⟨fun hu => hi.1 (hX1.used hu),
              hX23.used hi.2⟩) hcode
          · show TopChainRep _ _ _ _ (B.heap[Fresh M2 0]!).b _
            rw [hcell]; exact .nil
      · have h0 : room M2 = 0 := by omega
        have hsp := Spent.of_full hXk ht0 hns h0 (codeKind C_CHAIN) M2.val NONE 0 0
        rw [← hB] at hsp
        have hsp' := (spOfSpent hsp).upd M2.x M2.env M2.val M2.nargs TOPCODE M.k
        have heq : { node { M2 with k := M.k } C_CHAIN M2.val NONE 0 with mode := TOPCODE } =
            regs B M2.x M2.env M2.val M2.nargs TOPCODE M.k := by
          unfold node; rw [hB, allocSlot_full hXk.inv h0, fail_of_zero hXk.live]
        rw [heq] at hrun
        refine ⟨n1 + 1, _, hrun, hsp'.regs, hsp'.topEnd ?_, TLits.of_ne hsp'.ne⟩
        unfold expCost at hroom2 ⊢; omega
    · have hR : topExpr d = .error err := by unfold topExpr; rw [hed]
      obtain ⟨hregs, hend⟩ := endXError (cost := expCost d + datumSize d + 2) hX1 he
        (by unfold expCost at hroomE ⊢; omega) hag2 hfix2 hsyn
        (R := topExpr d) hR
      exact ⟨n1, M2, hr1, hregs, hend, TLits.of_err hR⟩
  · have h0 : room M = 0 := by omega
    have hsp := (spOfSpent (Spent.of_full hX ht0 hns h0 (mkKind K_FRAME X_TOPONE 0) M.k 0 0 0)).upd
      w NONE (allocSlot M (mkKind K_FRAME X_TOPONE 0) M.k 0 0 0).val
      (allocSlot M (mkKind K_FRAME X_TOPONE 0) M.k 0 0 0).nargs EXPAND
      (allocSlot M (mkKind K_FRAME X_TOPONE 0) M.k 0 0 0).val
    refine ⟨0, _, .refl _, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
    unfold expCost; omega

/-! ## `topExpand` on the shapes of a datum -/

theorem topExpand_shaped {m : Machine} {w wr : UInt64} {i0 : Nat}
    (hkw : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) = KW_DEFINE)
    (hrest : (if isPair m.heap w = true then fb m.heap w else NONE) = wr)
    (hsl : slotAt m.heap w = m.heap[i0]!)
    (hsh : (isPair m.heap wr && isKind m.heap (fa m.heap wr) K_SYMBOL &&
      isPair m.heap (fb m.heap wr) && fb m.heap (fb m.heap wr) == NILV) = true) :
    topExpand m w =
      if keywordOf m.heap (fa m.heap wr) != 0 then
        syntaxError m M_KEYWORD (keywordOf m.heap (fa m.heap wr))
      else { pushFrameN m X_TOPDEF (countOf (m.heap[i0]!).kind) (fa m.heap wr) 0 0 with
             x := fa m.heap (fb m.heap wr), env := NONE, mode := EXPAND } := by
  unfold topExpand
  simp only [hkw, hrest, hsh, hsl, beq_self_eq_true, ite_true]

theorem topExpand_short {m : Machine} {w wr : UInt64}
    (hkw : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) = KW_DEFINE)
    (hrest : (if isPair m.heap w = true then fb m.heap w else NONE) = wr)
    (hsh : (isPair m.heap wr && isKind m.heap (fa m.heap wr) K_SYMBOL &&
      isPair m.heap (fb m.heap wr) && fb m.heap (fb m.heap wr) == NILV) = false)
    (hso : (isPair m.heap wr && isPair m.heap (fa m.heap wr)) = true) :
    topExpand m w = syntaxError m M_UNSUPPORTED KW_DEFINE := by
  unfold topExpand
  simp only [hkw, hrest, hsh, hso, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]

theorem topExpand_bad {m : Machine} {w wr : UInt64}
    (hkw : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) = KW_DEFINE)
    (hrest : (if isPair m.heap w = true then fb m.heap w else NONE) = wr)
    (hsh : (isPair m.heap wr && isKind m.heap (fa m.heap wr) K_SYMBOL &&
      isPair m.heap (fb m.heap wr) && fb m.heap (fb m.heap wr) == NILV) = false)
    (hso : (isPair m.heap wr && isPair m.heap (fa m.heap wr)) = false) :
    topExpand m w = syntaxError m M_BADFORM KW_DEFINE := by
  unfold topExpand
  simp only [hkw, hrest, hsh, hso, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]

theorem topExpand_begin {m : Machine} {w wr : UInt64}
    (hkw : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) = KW_BEGIN)
    (hrest : (if isPair m.heap w = true then fb m.heap w else NONE) = wr) :
    topExpand m w =
      if (allDefinitions m wr).2 then
        { pushFrame (node (allDefinitions m wr).1 C_CHAIN 0 NONE 0) X_TOPWALK wr
            (node (allDefinitions m wr).1 C_CHAIN 0 NONE 0).val
            (node (allDefinitions m wr).1 C_CHAIN 0 NONE 0).val with mode := TOPWALK }
      else { pushFrame (allDefinitions m wr).1 X_TOPONE 0 0 0 with
             x := w, env := NONE, mode := EXPAND } := by
  have hb : (KW_BEGIN == KW_DEFINE) = false := by decide
  unfold topExpand
  simp only [hkw, hrest, hb, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]

theorem topExpand_expr {m : Machine} {w : UInt64} {kv : UInt64}
    (hkw : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) = kv)
    (h1 : kv ≠ KW_DEFINE) (h2 : kv ≠ KW_BEGIN) :
    topExpand m w = { pushFrame m X_TOPONE 0 0 0 with x := w, env := NONE, mode := EXPAND } := by
  have e1 : (kv == KW_DEFINE) = false := by simp [h1]
  have e2 : (kv == KW_BEGIN) = false := by simp [h2]
  unfold topExpand
  simp only [hkw, e1, e2, Bool.false_eq_true, ite_false]

/-! ## `topWalk` on the shapes of the current list -/

section TopWalk

variable {M : Machine} {K wcur wl wfirst : UInt64}

theorem topWalk_begin (hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_TOPWALK 0, K, wcur, wl, wfirst⟩)
    {we wmore winner pw : UInt64} (hpc : isPair M.heap wcur = true) (hfa : fa M.heap wcur = we)
    (hfb : fb M.heap wcur = wmore) (hpe : isPair M.heap we = true)
    (hkb : keywordOf M.heap (fa M.heap we) = KW_BEGIN) (hin : fb M.heap we = winner)
    (hpw : fc M.heap wfirst = pw) :
    topWalk M = setB (setC (allocSlot M (mkKind K_PAIR 0 0) wmore pw 0 0) wfirst
      (allocSlot M (mkKind K_PAIR 0 0) wmore pw 0 0).val) M.k winner := by
  unfold topWalk
  simp only [hsl, hpc, hfa, hfb, hpe, hkb, hin, hpw, beq_self_eq_true, Bool.and_true, ite_true]

theorem topWalk_def (hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_TOPWALK 0, K, wcur, wl, wfirst⟩)
    {we wmore wr : UInt64} (hpc : isPair M.heap wcur = true) (hfa : fa M.heap wcur = we)
    (hfb : fb M.heap wcur = wmore) (hpe : isPair M.heap we = true)
    (hkb : (keywordOf M.heap (fa M.heap we) == KW_BEGIN) = false) (hr : fb M.heap we = wr) :
    topWalk M =
      let L := countOf (slotAt M.heap we).kind
      let M' := setB { M with loc := if L != 0 then L else M.loc } M.k wmore
      if (isPair M.heap wr && isKind M.heap (fa M.heap wr) K_SYMBOL &&
          isPair M.heap (fb M.heap wr) && fb M.heap (fb M.heap wr) == NILV) = true then
        if keywordOf M.heap (fa M.heap wr) != 0 then
          syntaxError M' M_KEYWORD (keywordOf M.heap (fa M.heap wr))
        else { pushFrameN M' X_TOPDEF L (fa M.heap wr) 0 0 with
               x := fa M.heap (fb M.heap wr), env := NONE, mode := EXPAND }
      else if (isPair M.heap wr && isPair M.heap (fa M.heap wr)) = true then
        syntaxError M' M_UNSUPPORTED KW_DEFINE
      else syntaxError M' M_BADFORM KW_DEFINE := by
  unfold topWalk
  simp only [hsl, hpc, hfa, hfb, hpe, hkb, hr, Bool.and_false, Bool.false_eq_true, ite_true,
    ite_false]
  split <;> simp_all

theorem topWalk_pop (hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_TOPWALK 0, K, wcur, wl, wfirst⟩)
    {pw : UInt64} (hpc : isPair M.heap wcur = false) (hpw : fc M.heap wfirst = pw)
    (hpn : (pw != 0 && pw != NONE) = true) (hpp : isPair M.heap pw = true) :
    topWalk M = setC (setB M M.k (fa M.heap pw)) wfirst (fb M.heap pw) := by
  unfold topWalk
  simp only [hsl, hpc, hpw, hpn, hpp, Bool.false_eq_true, ite_true, ite_false]

theorem topWalk_end (hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_TOPWALK 0, K, wcur, wl, wfirst⟩)
    (hpc : isPair M.heap wcur = false) (hpw : fc M.heap wfirst = 0) :
    topWalk M = { M with k := K, val := fb M.heap wfirst, mode := TOPCODE } := by
  unfold topWalk
  simp only [hsl, hpc, hpw, Bool.false_eq_true, ite_false, bne_self_eq_false, Bool.false_and]

end TopWalk

/-! ## The chain of the walk -/

theorem topRep_frame {h h' : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s) (hK : ∀ i w k, N i → K i w k → K' i w k)
    {w : UInt64} {f : TopForm} : TopRep h t N K w f → TopRep h' t' N' K' w f
  | .expr hc => .expr (hc.frame hN hcode hsym hK)
  | .define ha hs hc => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .define ha' (by rw [e]; exact hsym _ _ hs) (by rw [e]; exact hc.frame hN hcode hsym hK)

/-- The cells of the walk's chain from the cell `i` to the last cell `l`: the cells after `i`
hold the forms `fs`.  The cells lie in `NC` and the nodes of the forms in `NF`. -/
inductive Seg (h : Array Slot) (t : Nat) (NC NF : Nat → Prop) (K : Nat → UInt64 → Const → Prop) :
    Nat → Nat → List TopForm → Prop
  | last {i} : Seg h t NC NF K i i []
  | cons {i j l f fs} : (h[i]!).b = ref j → CodeAt h NC (ref j) j C_CHAIN →
      TopRep h t NF K (h[j]!).a f → Seg h t NC NF K j l fs → Seg h t NC NF K i l (f :: fs)

theorem Seg.frame {h h' : Array Slot} {t t' : Nat} {NC NC' NF NF' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hC : ∀ i, NC i → NC' i)
    (hrep : ∀ w f, TopRep h t NF K w f → TopRep h' t' NF' K' w f) {l : Nat}
    (hl : (h[l]!).b = NONE)
    (hcells : ∀ x, NC x → (h'[x]!).kind = (h[x]!).kind ∧ (h'[x]!).a = (h[x]!).a ∧
      (x ≠ l → (h'[x]!).b = (h[x]!).b)) :
    ∀ {i : Nat} {fs : List TopForm}, NC i → Seg h t NC NF K i l fs → Seg h' t' NC' NF' K' i l fs
  | _, _, _, .last => .last
  | i, _, hi, .cons (j := j) hb hc hr hs => by
    have hil : i ≠ l := by
      rintro rfl; rw [hl] at hb; exact ref_ne_none hc.2.1 (by have := hc.2.2.2.1; omega) hb.symm
    obtain ⟨hjk, hja, -⟩ := hcells j hc.2.2.1
    obtain ⟨n, hn⟩ := hc.2.2.2.2
    exact .cons (by rw [(hcells i hi).2.2 hil]; exact hb)
      ⟨hc.1, hc.2.1, hC j hc.2.2.1, hc.2.2.2.1, n, by rw [hjk]; exact hn⟩
      (by rw [hja]; exact hrep _ _ hr) (Seg.frame hC hrep hl hcells hc.2.2.1 hs)

theorem Seg.snoc {h : Array Slot} {t : Nat} {NC NF : Nat → Prop} {K : Nat → UInt64 → Const → Prop}
    {l c : Nat} {f : TopForm} (hb : (h[l]!).b = ref c) (hc : CodeAt h NC (ref c) c C_CHAIN)
    (hr : TopRep h t NF K (h[c]!).a f) :
    ∀ {i : Nat} {fs : List TopForm}, Seg h t NC NF K i l fs → Seg h t NC NF K i c (fs ++ [f])
  | _, _, .last => .cons hb hc hr .last
  | _, _, .cons hb' hc' hr' hs => .cons hb' hc' hr' (Seg.snoc hb hc hr hs)

theorem Seg.close {h : Array Slot} {t : Nat} {NC NF N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} (hC : ∀ i, NC i → N i) (hF : ∀ i, NF i → N i) {l : Nat}
    (hl : (h[l]!).b = NONE) :
    ∀ {i : Nat} {fs : List TopForm}, Seg h t NC NF K i l fs → TopChainRep h t N K (h[i]!).b fs
  | _, _, .last => by rw [hl]; exact .nil
  | _, _, .cons hb hc hr hs => by
    rw [hb]
    exact .cons ⟨hc.1, hc.2.1, hC _ hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
      (topRep_frame hF (fun _ _ _ _ => rfl) (fun _ _ hs => hs) (fun _ _ _ _ hk => hk) hr)
      (Seg.close hC hF hl hs)

/-- The literals of the forms after the cell `i`, in an arena that keeps the cells' fields `a`,
their fields `b` but the last cell's, and the literals of the forms. -/
theorem Seg.foot_frame {h h' : Array Slot} {t : Nat} {NC NF : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {l : Nat} (hl : (h[l]!).b = NONE)
    (hcells : ∀ x, NC x → (h'[x]!).a = (h[x]!).a ∧ (x ≠ l → (h'[x]!).b = (h[x]!).b))
    (hforms : ∀ w f, TopRep h t NF K w f → topFoot h' w f = topFoot h w f) :
    ∀ {i : Nat} {fs : List TopForm}, NC i → Seg h t NC NF K i l fs →
      topChainFoot h' (h'[i]!).b fs = topChainFoot h (h[i]!).b fs
  | _, _, _, .last => rfl
  | i, _, hi, .cons (j := j) hb hc hr hs => by
    have hil : i ≠ l := by
      rintro rfl; rw [hl] at hb; exact ref_ne_none hc.2.1 (by have := hc.2.2.2.1; omega) hb.symm
    have hj61 : j < 2 ^ 61 := by have := hc.2.2.2.1; omega
    rw [(hcells i hi).2 hil, hb, topChainFoot_cons, topChainFoot_cons, fa_ref_eq _ hj61,
      fa_ref_eq _ hj61, fb_ref_eq _ hj61, fb_ref_eq _ hj61, (hcells j hc.2.2.1).1, hforms _ _ hr,
      Seg.foot_frame hl hcells hforms hc.2.2.1 hs]

/-- The literals of the forms after the cell `i` when the last cell links to a cell `c` of one
more form. -/
theorem Seg.foot_snoc {h : Array Slot} {t : Nat} {NC NF : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {l c : Nat} {f : TopForm} (hb : (h[l]!).b = ref c)
    (hc61 : c < 2 ^ 61) :
    ∀ {i : Nat} {fs : List TopForm}, Seg h t NC NF K i l fs →
      topChainFoot h (h[i]!).b (fs ++ [f]) = topChainFoot h (h[i]!).b fs ++ topFoot h (h[c]!).a f
  | _, _, .last => by
    rw [List.nil_append, hb, topChainFoot_cons, fa_ref_eq _ hc61]
    simp only [topChainFoot_nil, List.append_nil, List.nil_append]
  | _, _, .cons (j := j) hb' hc' _ hs => by
    have hj61 : j < 2 ^ 61 := by have := hc'.2.2.2.1; omega
    rw [List.cons_append, hb', topChainFoot_cons, topChainFoot_cons, fa_ref_eq _ hj61,
      fb_ref_eq _ hj61, Seg.foot_snoc hb hc61 hs, List.append_assoc]

/-! ## The reference's walk -/

/-- The forms of two parts in order, with the first error. -/
def cat (a b : Except SyntaxError (List TopForm)) : Except SyntaxError (List TopForm) :=
  match a, b with
  | .ok x, .ok y => .ok (x ++ y)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- The forms of the lists `ds` in order. -/
def tops : List Datum → Except SyntaxError (List TopForm)
  | [] => .ok []
  | d :: ds => cat (expandTops d) (tops ds)

/-- The forms `fs` before the result `r`. -/
def after (fs : List TopForm) (r : Except SyntaxError (List TopForm)) :
    Except SyntaxError (List TopForm) :=
  match r with
  | .ok a => .ok (fs ++ a)
  | .error e => .error e

theorem cat_assoc (a b c : Except SyntaxError (List TopForm)) :
    cat (cat a b) c = cat a (cat b c) := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;> simp [cat]

theorem expandTops_pair (d more : Datum) :
    expandTops (.pair d more) = cat (expandTop d) (expandTops more) := by
  rw [expandTops]; rcases expandTop d with _ | _ <;> rcases expandTops more with _ | _ <;> rfl

theorem expandTops_nil : expandTops .nil = .ok [] := by rw [expandTops]

theorem after_ok (fs a : List TopForm) (r : Except SyntaxError (List TopForm)) :
    after fs (cat (.ok a) r) = after (fs ++ a) r := by
  rcases r with _ | _ <;> simp [cat, after]

/-! ## The walk of a `begin` of definitions -/

/-- A state of the walk of a `begin` of definitions from the start `m0` with the cost `C`: the frame
`X_TOPWALK` at slot `f` with the current list `cur` and the last cell `l`, the first cell `c0`
with the stack of the pending lists `ls`, the cells `Cw` of the chain, and the forms `fs` of the
definitions done.  The literals of the forms done and the representations of the lists not yet
walked take disjoint slots of `U`. -/
structure WalkSt (m0 : Machine) (C : Nat) (U : Nat → Prop) (M : Machine) (f c0 l : Nat)
    (Cw : Nat → Prop) (wcur pw : UInt64) (cur : Datum) (ls : List Datum) (fs : List TopForm) :
    Prop where
  ext : XExt m0 M
  mode : M.mode = TOPWALK
  k : M.k = ref f
  frame : M.heap[f]! = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wcur, ref l, ref c0⟩
  f_new : NewIn m0 M f
  cells : ∀ x, Cw x → NewIn m0 M x ∧ (M.heap[x]!).kind = codeKind C_CHAIN
  f_cell : ¬ Cw f
  c0_cell : Cw c0
  l_cell : Cw l
  lb : (M.heap[l]!).b = NONE
  pend : (M.heap[c0]!).c = pw
  stk : Stk M.heap m0.top.toNat M.top.toNat 0 pw ls
  curRep : DatumRep M.heap m0.top.toNat wcur cur
  seg : Seg M.heap m0.top.toNat Cw (fun i => NewIn m0 M i ∧ ¬ Cw i ∧ i ≠ f)
    (ExpConst M.heap m0.top.toNat) c0 l fs
  defs : Demos.Scheme.Semantics.allDefinitions cur = true ∧ allDefs ls = true
  cost : room m0 + 32 * (datumCost cur + costs ls) ≤ room M + C
  size : datumSize cur + sizes ls < 2 ^ 24
  lits : (topChainFoot M.heap (M.heap[c0]!).b fs ++
      (footList M.heap wcur cur ++ stkFoot M.heap pw ls)).Nodup ∧
    ∀ j ∈ topChainFoot M.heap (M.heap[c0]!).b fs ++
      (footList M.heap wcur cur ++ stkFoot M.heap pw ls), U j

section Walk

variable {m0 M : Machine} {C f c0 l : Nat} {U : Nat → Prop} {Cw : Nat → Prop} {wcur pw : UInt64}
  {cur : Datum}
  {ls : List Datum} {fs : List TopForm}

theorem WalkSt.lt61 (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) {i : Nat}
    (hi : NewIn m0 M i) : i < 2 ^ 61 := by
  have := hi.2.2.1; have := w.ext.inv.top_lt; omega

theorem WalkSt.slot (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) :
    slotAt M.heap M.k = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wcur, ref l, ref c0⟩ := by
  rw [w.k, slotAt_ref _ (w.lt61 w.f_new), w.frame]

theorem WalkSt.fc0 (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) :
    fc M.heap (ref c0) = pw := by
  rw [fc_at _ (w.lt61 (w.cells c0 w.c0_cell).1), w.pend]

theorem WalkSt.noGc (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) : NoGc M :=
  ⟨by rw [w.mode]; decide, by rw [w.mode]; decide, by rw [w.mode]; decide⟩

theorem WalkSt.run (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) (names : Array UInt64)
    (src : LeanExe.Bytes) : ReachOff names src 1 M (topWalk M) := by
  rw [← step_TOPWALK names src w.mode]
  exact ReachOff.one w.ext.live (by rw [w.mode]; decide) w.noGc

/-- The chain's code moved to a later arena that keeps the forms' nodes, the data, and the
symbols of the start. -/
theorem WalkSt.rep (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) {M' : Machine}
    (hX : XExt m0 M') (htop : M.top.toNat ≤ M'.top.toNat) {Cw' : Nat → Prop} {f' : Nat}
    (hag : ∀ i, Used M.heap M.top.toNat i → ¬ Cw i → i ≠ f → M'.heap[i]! = M.heap[i]!)
    (hN : ∀ i, NewIn m0 M i → ¬ Cw i → i ≠ f → ¬ Cw' i ∧ i ≠ f')
    (hdat : DataSame M.heap M'.heap m0.top.toNat) (wv : UInt64) (fm : TopForm) :
    TopRep M.heap m0.top.toNat (fun i => NewIn m0 M i ∧ ¬ Cw i ∧ i ≠ f)
      (ExpConst M.heap m0.top.toNat) wv fm →
    TopRep M'.heap m0.top.toNat (fun i => NewIn m0 M' i ∧ ¬ Cw' i ∧ i ≠ f')
      (ExpConst M'.heap m0.top.toNat) wv fm := by
  refine topRep_frame (fun i ⟨h1, h2, h3⟩ => ⟨⟨h1.1, h1.2.1, lt_of_lt_of_le h1.2.2.1 htop,
      by rw [hag i h1.2 h2 h3]; exact h1.2.2.2⟩, hN i h1 h2 h3⟩)
    (fun i _ ⟨h1, h2, h3⟩ _ => hag i h1.2 h2 h3)
    (fun wv' s hs => ((hs.keep (Keep.refl (fun _ => none) _ _) w.ext.top).back w.ext).ext hX le_rfl)
    (fun _ _ _ _ hk => hk.same hdat)

/-- The last step of the walk: the chain of the forms in mode `TOPCODE`. -/
theorem walk_end (w : WalkSt m0 C U M f c0 l Cw wcur pw .nil [] fs) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (names : Array UInt64) (src : LeanExe.Bytes) {R : Except SyntaxError (List TopForm)}
    (hR : R = after fs (tops [.nil])) :
    ∃ n m', ReachOff names src n M m' ∧ ExpRegs m0 m' ∧ TopEnd t0 m0 m' C R ∧ TLits m' R U := by
  have hX := w.ext
  have hw : wcur = NILV := w.curRep.eq_nil.mpr rfl
  have hp : pw = 0 := by cases w.stk; rfl
  subst hw hp
  have hstep := topWalk_end w.slot (isPair_nil _) w.fc0
  have hX' := hX.upd M.x M.env (fb M.heap (ref c0)) M.nargs TOPCODE m0.k
  refine ⟨1, _, hstep ▸ w.run names src, hX'.regs, ?_⟩
  rw [hR]
  simp only [tops, expandTops_nil, cat, List.append_nil, after]
  refine ⟨?_, fun fs' hfs _ => ?_⟩
  swap
  · cases hfs
    show TopLitsIn M.heap (fb M.heap (ref c0)) fs U
    rw [fb_at _ (w.lt61 (w.cells c0 w.c0_cell).1)]
    have h0 : footList M.heap NILV Datum.nil = [] := rfl
    have h1 : stkFoot M.heap 0 [] = [] := rfl
    have := w.lits
    rw [h0, h1, List.append_nil, List.append_nil] at this
    exact this
  refine endOk ht0 hns hX' rfl rfl ?_ ?_
  · have := w.cost; simp only [costs] at this; show room m0 ≤ room M + C; omega
  · show TopChainRep M.heap _ _ _ (fb M.heap (ref c0)) fs
    rw [fb_at _ (w.lt61 (w.cells c0 w.c0_cell).1)]
    exact Seg.close (fun i hi => (w.cells i hi).1) (fun i hi => hi.1) w.lb w.seg

/-- A slot in use stays in use after a write of a slot with a kind. -/
theorem used_set {h : Array Slot} {t i j : Nat} (s : Slot) (hs : kindByte s.kind ≠ 0)
    (hj : Used h t j) : Used (h.set! i s) t j := by
  refine ⟨hj.1, hj.2.1, ?_⟩
  by_cases hsz : i < h.size
  · rw [set_get hsz]; split
    · exact hs
    · exact hj.2.2
  · rw [set_get_out hsz]; exact hj.2.2

theorem not_data {h : Array Slot} {i : Nat}
    (hk : (h[i]!).kind = codeKind C_CHAIN ∨ (h[i]!).kind = mkKind K_FRAME X_TOPWALK 0) :
    ¬ ((kindByte (h[i]!).kind ≠ K_CODE ∧ kindByte (h[i]!).kind ≠ K_FRAME) ∨
      (h[i]!).kind = mkKind K_FRAME X_SCOPE 0) := by
  rcases hk with hk | hk
  · rw [hk, kindByte_codeKind _ (by decide)]; decide
  · rw [hk, kindByte_frame _ _ (by decide)]; decide

theorem WalkSt.data (w : WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs) {i : Nat}
    (hd : (kindByte (M.heap[i]!).kind ≠ K_CODE ∧ kindByte (M.heap[i]!).kind ≠ K_FRAME) ∨
      (M.heap[i]!).kind = mkKind K_FRAME X_SCOPE 0) : i ≠ f ∧ ¬ Cw i :=
  ⟨fun e => not_data (Or.inr (e ▸ w.frame ▸ rfl)) hd,
    fun hc => not_data (Or.inl (w.cells i hc).2) hd⟩

/-- The step of the walk at the end of a list with a pending list: the pending list resumes. -/
theorem walk_pop {l1 : Datum} {ls' : List Datum}
    (w : WalkSt m0 C U M f c0 l Cw wcur pw .nil (l1 :: ls') fs) :
    ∃ wcur' pw', WalkSt m0 C U (topWalk M) f c0 l Cw wcur' pw' l1 ls' fs := by
  have hX := w.ext
  have hM := hX.inv
  have hw : wcur = NILV := w.curRep.eq_nil.mpr rfl
  subst hw
  obtain ⟨p, ho, hkp, hda, hdb⟩ : ∃ p, Obj M.top.toNat pw p ∧
      (M.heap[p]!).kind = mkKind K_PAIR 0 0 ∧ DatumRep M.heap m0.top.toNat (M.heap[p]!).a l1 ∧
      Stk M.heap m0.top.toNat M.top.toNat 0 (M.heap[p]!).b ls' := by
    cases w.stk with
    | cons ho hk ha hb => exact ⟨_, ho, hk, ha, hb⟩
  have hpw := ho.1
  subst hpw
  have hp61 := ho.lt
  have hpp : isPair M.heap (ref p) = true := by
    unfold isPair isKind; rw [kindAt_obj _ ho, hkp, kindByte_mkKind (by decide) (by decide)]; rfl
  have hpn : (ref p != 0 && ref p != NONE) = true := by
    have h1 : ref p ≠ 0 := ne_ref_of_tag (by decide) hp61 |>.symm
    have h2 : ref p ≠ NONE := ref_ne_none ho.2.1 hp61
    simp [h1, h2]
  have hstep := topWalk_pop w.slot (isPair_nil _) w.fc0 hpn hpp
  rw [w.k, fa_at _ hp61, fb_at _ hp61] at hstep
  have hf61 := w.lt61 w.f_new
  have hc0 := w.cells c0 w.c0_cell
  have hc61 := w.lt61 hc0.1
  have hfc : f ≠ c0 := fun e => w.f_cell (e ▸ w.c0_cell)
  have hfsz : f < M.heap.size := lt_size_of_kind w.f_new.2.2.2
  have hcsz : c0 < M.heap.size := lt_size_of_kind hc0.1.2.2.2
  set wa := (M.heap[p]!).a
  set wb := (M.heap[p]!).b
  obtain ⟨S1, hS1⟩ : ∃ S : Slot, S = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wa, ref l, ref c0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Slot,
      S = ⟨(M.heap[c0]!).kind, (M.heap[c0]!).a, (M.heap[c0]!).b, wb, (M.heap[c0]!).d⟩ := ⟨_, rfl⟩
  have e1 : setB M (ref f) wa = { M with heap := M.heap.set! f S1 } := by
    rw [setB_eq _ hf61, w.frame, hS1]
  rw [e1] at hstep
  generalize hM1 : { M with heap := M.heap.set! f S1 } = M1 at hstep
  have hfS1 : FixedSlot M.heap M.top.toNat S1 := by
    rw [hS1]
    exact FixedSlot.setB ((hX.fixed f w.f_new).of_eq w.frame)
      (hda.anchored.mono fun _ hj => hj.mono hX.top)
  have hX1 : XExt m0 M1 := hM1 ▸ hX.write w.f_new _ (by rw [hS1]; exact NewKind.frame _ _) hfS1
  have hg1 : ∀ i, M1.heap[i]! = if i = f then S1 else M.heap[i]! := fun i => by
    rw [← hM1]; exact set_get hfsz _ i
  have hU1 : ∀ j, Used M.heap M.top.toNat j → Used M1.heap M1.top.toNat j := fun j hj => by
    rw [← hM1]; exact used_set S1 (by rw [hS1, kindByte_frame _ _ (by decide)]; decide) hj
  have hc01 : M1.heap[c0]! = M.heap[c0]! := by rw [hg1, ite_eq_right (Ne.symm hfc)]
  have e2 : setC M1 (ref c0) wb = { M1 with heap := M1.heap.set! c0 S2 } := by
    rw [setC_eq _ hc61, hc01, hS2]
  rw [e2] at hstep
  have hc0n1 : NewIn m0 M1 c0 := hc0.1.mono (by rw [← hM1]) (by rw [hc01])
  have hfS2 : FixedSlot M1.heap M1.top.toNat S2 := by
    rw [hS2]
    exact FixedSlot.setC ((hX1.fixed c0 hc0n1).of_eq hc01) ((hdb.anchored Anchored.zero).mono hU1)
  have hX2 := hX1.write hc0n1 S2 (by rw [hS2, hc0.2]; exact NewKind.code _) hfS2
  rw [← hstep] at hX2
  have hcsz1 : c0 < M1.heap.size := by rw [← hM1]; simp [hcsz]
  have hg : ∀ i, (topWalk M).heap[i]! = if i = c0 then S2 else if i = f then S1 else
      M.heap[i]! := by
    intro i; rw [hstep]; show (M1.heap.set! c0 _)[i]! = _; rw [set_get hcsz1, hg1]
  have htop : (topWalk M).top = M.top := by rw [hstep, ← hM1]
  have hag : ∀ i, i ≠ c0 → i ≠ f → (topWalk M).heap[i]! = M.heap[i]! := fun i h1 h2 => by
    rw [hg, ite_eq_right h1, ite_eq_right h2]
  have hds : ∀ t, DataSame M.heap (topWalk M).heap t := fun t i _ hd => by
    obtain ⟨h1, h2⟩ := w.data hd
    exact hag i (fun e : i = c0 => h2 (e ▸ w.c0_cell)) h1
  have hcells : ∀ x, Cw x → (topWalk M).heap[x]! = if x = c0 then S2 else M.heap[x]! :=
    fun x hx => by
      rw [hg]; split
      · rfl
      · rw [ite_eq_right (fun e : x = f => w.f_cell (e ▸ hx))]
  have hkinds : ∀ x, Cw x → ((topWalk M).heap[x]!).kind = (M.heap[x]!).kind ∧
      ((topWalk M).heap[x]!).a = (M.heap[x]!).a ∧ ((topWalk M).heap[x]!).b = (M.heap[x]!).b :=
    fun x hx => by
      rw [hcells x hx]; split
      · next e => subst e; rw [hS2]; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  refine ⟨wa, wb, hX2, ?_, ?_, ?_, ?_, fun x hx => ?_, w.f_cell, w.c0_cell, w.l_cell, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · have hTC : topChainFoot (topWalk M).heap ((topWalk M).heap[c0]!).b fs =
        topChainFoot M.heap (M.heap[c0]!).b fs :=
      Seg.foot_frame w.lb (fun x hx => ⟨(hkinds x hx).2.1, fun _ => (hkinds x hx).2.2⟩)
        (fun _ _ hr => hr.topFoot_same (fun i _ hi _ => hag i (fun e => hi.2.1 (e ▸ w.c0_cell))
          hi.2.2) (hds _)) w.c0_cell w.seg
    have h0 : footList M.heap NILV Datum.nil = [] := rfl
    have hold := w.lits
    rw [h0, stkFoot_cons_ref _ hp61, List.nil_append] at hold
    rw [hTC, hda.footList_same (hds _), hdb.stkFoot_same (hds _) hX.top]
    exact hold
  · rw [hstep, ← hM1]; exact w.mode
  · rw [hstep, ← hM1]; exact w.k
  · rw [hg, ite_eq_right hfc, ite_eq_left rfl, hS1]
  · exact w.f_new.mono (by rw [htop]) (by rw [hg, ite_eq_right hfc, ite_eq_left rfl, w.frame, hS1])
  · obtain ⟨hk1, -, -⟩ := hkinds x hx
    exact ⟨(w.cells x hx).1.mono (by rw [htop]) (by rw [hk1]), by rw [hk1]; exact (w.cells x hx).2⟩
  · rw [(hkinds l w.l_cell).2.2]; exact w.lb
  · rw [hcells c0 w.c0_cell, ite_eq_left rfl, hS2]
  · rw [htop]; exact hdb.same (hds _) hX.top le_rfl
  · exact hda.same (hds _)
  · refine Seg.frame (fun _ h => h) (w.rep hX2 (by rw [htop]) (fun i _ h1 h2 => hag i
      (fun e => h1 (e ▸ w.c0_cell)) h2) (fun _ _ h1 h2 => ⟨h1, h2⟩) (hds _)) w.lb
      (fun x hx => ⟨(hkinds x hx).1, (hkinds x hx).2.1, fun _ => (hkinds x hx).2.2⟩) w.c0_cell w.seg
  · have := w.defs.2; simp only [allDefs, Bool.and_eq_true] at this; exact this
  · have := w.cost; simp only [costs, datumCost] at this ⊢
    show room m0 + _ ≤ room (topWalk M) + C
    have : room (topWalk M) = room M := by rw [hstep, ← hM1]; rfl
    omega
  · have := w.size; simp only [sizes, datumSize] at this ⊢; omega

/-- The step of the walk at a `begin`: the rest of the list waits in a pending pair, and the walk
enters the `begin`'s list. -/
theorem walk_begin {inner more : Datum}
    (w : WalkSt m0 C U M f c0 l Cw wcur pw (.pair (.pair (.sym (kw "begin")) inner) more) ls fs)
    (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL) :
    (Sp t0 m0 (topWalk M) ∧ room m0 < C) ∨
      ∃ wcur' pw', WalkSt m0 C U (topWalk M) f c0 l Cw wcur' pw' inner (more :: ls) fs := by
  have hX := w.ext
  have hM := hX.inv
  obtain ⟨i, n, ho, hki, hde, hdm⟩ := w.curRep.pair_inv
  obtain ⟨ie, ne, hoe, hke, hdb, hdi⟩ := hde.pair_inv
  have hwc := ho.1
  subst hwc
  have hi61 := ho.lt
  have hie61 := hoe.lt
  have hpc : isPair M.heap (ref i) = true := by rw [isPair_datum w.curRep]; rfl
  have hpe : isPair M.heap (M.heap[i]!).a = true := by rw [isPair_datum hde]; rfl
  have hkb : keywordOf M.heap (fa M.heap (M.heap[i]!).a) = KW_BEGIN := by
    rw [hoe.1, fa_at _ hie61, (DatumRep.sym_inv hdb).keywordOf, kwCode_begin]
  have hin : fb M.heap (M.heap[i]!).a = (M.heap[ie]!).b := by rw [hoe.1, fb_at _ hie61]
  have hstep := topWalk_begin w.slot hpc (fa_at _ hi61) (fb_at _ hi61) hpe hkb hin w.fc0
  rw [w.k] at hstep
  have hcost := w.cost
  have hdc : datumCost (.pair (.pair (.sym (kw "begin")) inner) more) =
      datumCost inner + datumCost more + 3 := by simp only [datumCost]; omega
  by_cases hr : 0 < room M
  swap
  · have h0 : room M = 0 := by omega
    have hsp := ((Spent.of_full hX ht0 hns h0 (mkKind K_PAIR 0 0) (M.heap[i]!).b pw 0 0).setC
      (ref c0) (allocSlot M (mkKind K_PAIR 0 0) (M.heap[i]!).b pw 0 0).val).setB (ref f)
      (M.heap[ie]!).b
    rw [← hstep] at hsp
    refine Or.inl ⟨spOfSpent hsp, ?_⟩
    rw [h0] at hcost; omega
  refine Or.inr ?_
  have hf61 := w.lt61 w.f_new
  have hc0 := w.cells c0 w.c0_cell
  have hc61 := w.lt61 hc0.1
  have hfc : f ≠ c0 := fun e => w.f_cell (e ▸ w.c0_cell)
  set q := Fresh M 0
  have hqU : ∀ j, Used M.heap M.top.toNat j → j ≠ q := fun j hj e =>
    fresh_not_used hM 0 (show Used M.heap M.top.toNat q from e ▸ hj)
  have hqf : f ≠ q := hqU f w.f_new.2
  have hqc : c0 ≠ q := hqU c0 hc0.1.2
  set wm := (M.heap[i]!).b
  set wi := (M.heap[ie]!).b
  obtain ⟨P, hP⟩ : ∃ S : Slot, S = ⟨mkKind K_PAIR 0 0, wm, pw, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S : Slot, S = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wi, ref l, ref c0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Slot,
      S = ⟨(M.heap[c0]!).kind, (M.heap[c0]!).a, (M.heap[c0]!).b, ref q, (M.heap[c0]!).d⟩ := ⟨_, rfl⟩
  generalize hA : allocSlot M (mkKind K_PAIR 0 0) wm pw 0 0 = A at hstep
  have hXA : XExt m0 A := hA ▸ hX.alloc hr (NewKind.pair 0) wm pw 0 0
    (FixedSlot.all (FixedKind.pair 0) (hdm.anchored.mono fun _ hj => hj.mono hX.top)
      (w.stk.anchored Anchored.zero) Anchored.zero Anchored.zero)
  have hgA : ∀ j, A.heap[j]! = if j = q then P else M.heap[j]! := fun j => by
    rw [← hA, allocSlot_get hM hr, hP]
  have hvA : A.val = ref q := by rw [← hA]; exact allocSlot_val hM hr _ _ _ _ _
  have htA : M.top.toNat ≤ A.top.toNat := by rw [← hA]; exact allocSlot_top_le hM _ _ _ _ _
  have hqA : Used A.heap A.top.toNat q := by
    rw [← hA]
    exact (allocSlot_used hM hr (kind := mkKind K_PAIR 0 0)
      (by rw [kindByte_mkKind (by decide) (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hroomA : room A = room M - 1 := by rw [← hA]; exact allocSlot_room hM hr _ _ _ _ _
  have hkA : A.k = M.k := by rw [← hA, allocSlot_ok hM hr]
  have hmA : A.mode = M.mode := by rw [← hA, allocSlot_ok hM hr]
  have hc0A : A.heap[c0]! = M.heap[c0]! := by rw [hgA, ite_eq_right hqc]
  have hfA : A.heap[f]! = M.heap[f]! := by rw [hgA, ite_eq_right hqf]
  have hcszA : c0 < A.heap.size := lt_size_of_kind (by rw [hc0A]; exact hc0.1.2.2.2)
  have hfszA : f < A.heap.size := lt_size_of_kind (by rw [hfA]; exact w.f_new.2.2.2)
  rw [hvA, setC_eq _ hc61, hc0A, ← hS2] at hstep
  generalize hA1 : { A with heap := A.heap.set! c0 S2 } = A1 at hstep
  have hc0nA : NewIn m0 A c0 := hc0.1.mono htA (by rw [hc0A])
  have hfS2 : FixedSlot A.heap A.top.toNat S2 := by
    rw [hS2]; exact FixedSlot.setC ((hXA.fixed c0 hc0nA).of_eq hc0A) (anchored_used hXA.inv hqA)
  have hXA1 : XExt m0 A1 := hA1 ▸ hXA.write hc0nA S2 (by rw [hS2, hc0.2]; exact NewKind.code _) hfS2
  have hgA1 : ∀ j, A1.heap[j]! = if j = c0 then S2 else A.heap[j]! := fun j => by
    rw [← hA1]; exact set_get hcszA _ j
  have hfA1 : A1.heap[f]! = M.heap[f]! := by rw [hgA1, ite_eq_right hfc, hfA]
  have hfszA1 : f < A1.heap.size := by rw [← hA1]; simp [hfszA]
  rw [setB_eq _ hf61, hfA1, w.frame, ← hS1] at hstep
  have hfnA1 : NewIn m0 A1 f :=
    w.f_new.mono (by rw [← hA1]; exact htA) (by rw [hfA1])
  have hUA1 : ∀ j, Used M.heap M.top.toNat j → Used A1.heap A1.top.toNat j := fun j hj => by
    rw [← hA1]
    have hjA : Used A.heap A.top.toNat j := by
      rw [← hA]; exact (allocSlot_used hM hr (NewKind.pair 0).ne_zero _ _ _ _ j).mpr (Or.inl hj)
    exact used_set S2 (by rw [hS2]; exact hc0.1.2.2.2) hjA
  have hfS1 : FixedSlot A1.heap A1.top.toNat S1 := by
    rw [hS1]
    exact FixedSlot.setB ((hXA1.fixed f hfnA1).of_eq (hfA1.trans w.frame))
      ((hdi.anchored.mono fun _ hj => hj.mono hX.top).mono hUA1)
  have hX3 := hXA1.write hfnA1 S1 (by rw [hS1]; exact NewKind.frame _ _) hfS1
  rw [← hstep] at hX3
  have hg : ∀ j, (topWalk M).heap[j]! =
      if j = f then S1 else if j = c0 then S2 else if j = q then P else M.heap[j]! := by
    intro j; rw [hstep]; show (A1.heap.set! f S1)[j]! = _
    rw [set_get hfszA1, hgA1, hgA]
  have htop : A.top = (topWalk M).top := by rw [hstep, ← hA1]
  have hag : ∀ j, Used M.heap M.top.toNat j → j ≠ c0 → j ≠ f → (topWalk M).heap[j]! = M.heap[j]! :=
    fun j hj h1 h2 => by rw [hg, ite_eq_right h2, ite_eq_right h1, ite_eq_right (hqU j hj)]
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap (topWalk M).heap t := fun t ht j hj hd => by
    obtain ⟨h1, h2⟩ := w.data hd
    exact hag j (hj.mono ht) (fun e : j = c0 => h2 (e ▸ w.c0_cell)) h1
  have hkinds : ∀ x, Cw x → ((topWalk M).heap[x]!).kind = (M.heap[x]!).kind ∧
      ((topWalk M).heap[x]!).a = (M.heap[x]!).a ∧ ((topWalk M).heap[x]!).b = (M.heap[x]!).b :=
    fun x hx => by
      have hxf : x ≠ f := fun e => w.f_cell (e ▸ hx)
      have hxq : x ≠ q := hqU x (w.cells x hx).1.2
      rw [hg, ite_eq_right hxf]
      split
      · next e => subst e; rw [hS2]; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  have hqf' : (topWalk M).heap[q]! = P := by
    rw [hg, ite_eq_right (Ne.symm hqf), ite_eq_right (Ne.symm hqc), ite_eq_left rfl]
  have hqU' : Used (topWalk M).heap (topWalk M).top.toNat q :=
    ⟨hqA.1, by rw [← htop]; exact hqA.2.1,
      by rw [hqf', hP, kindByte_mkKind (by decide) (by decide)]; decide⟩
  have htle : M.top.toNat ≤ (topWalk M).top.toNat := by rw [← htop]; exact htA
  refine ⟨wi, ref q, hX3, ?_, ?_, ?_, ?_, fun x hx => ?_, w.f_cell, w.c0_cell, w.l_cell, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · have hTC : topChainFoot (topWalk M).heap ((topWalk M).heap[c0]!).b fs =
        topChainFoot M.heap (M.heap[c0]!).b fs :=
      Seg.foot_frame w.lb (fun x hx => ⟨(hkinds x hx).2.1, fun _ => (hkinds x hx).2.2⟩)
        (fun _ _ hr => hr.topFoot_same (fun i _ hi _ => hag i hi.1.2
          (fun e => hi.2.1 (e ▸ w.c0_cell)) hi.2.2) (hds _ hX.top)) w.c0_cell w.seg
    have hq61 : q < 2 ^ 61 := by have := fresh_lt_cap hM hr; have := hM.cap_le; omega
    have hold := w.lits
    have h0 : footList M.heap (M.heap[ie]!).a (.sym (kw "begin")) = [] := rfl
    rw [footList_pair_ref _ hi61, hoe.1, footList_pair_ref _ hie61, h0, List.nil_append] at hold
    rw [hTC, hdi.footList_same (hds _ hX.top), stkFoot_cons_ref _ hq61, hqf', hP]
    dsimp only
    rw [hdm.footList_same (hds _ hX.top), w.stk.stkFoot_same (hds _ le_rfl) hX.top]
    exact ⟨(sublist_drop2 _ _ _ _ i ie).nodup hold.1,
      fun j hj => hold.2 j ((sublist_drop2 _ _ _ _ i ie).subset hj)⟩
  · rw [hstep, ← hA1, hmA]; exact w.mode
  · rw [hstep, ← hA1, hkA]; exact w.k
  · rw [hg, ite_eq_left rfl, hS1]
  · exact w.f_new.mono htle (by rw [hg, ite_eq_left rfl, w.frame, hS1])
  · obtain ⟨hk1, -, -⟩ := hkinds x hx
    exact ⟨(w.cells x hx).1.mono htle (by rw [hk1]), by rw [hk1]; exact (w.cells x hx).2⟩
  · rw [(hkinds l w.l_cell).2.2]; exact w.lb
  · rw [hg, ite_eq_right hfc.symm, ite_eq_left rfl, hS2]
  · refine .cons ⟨rfl, hqU'.1, hqU'.2.1, by have := fresh_lt_cap hM hr; have := hM.cap_le; omega⟩
      (by rw [hqf', hP]) (by rw [hqf', hP]; exact hdm.same (hds _ hX.top))
      (by rw [hqf', hP]; exact w.stk.same (hds _ le_rfl) hX.top htle)
  · exact hdi.same (hds _ hX.top)
  · refine Seg.frame (fun _ h => h) (w.rep hX3 htle (fun j hj h1 h2 => hag j hj
      (fun e : j = c0 => h1 (e ▸ w.c0_cell)) h2) (fun _ _ h1 h2 => ⟨h1, h2⟩) (hds _ hX.top)) w.lb
      (fun x hx => ⟨(hkinds x hx).1, (hkinds x hx).2.1, fun _ => (hkinds x hx).2.2⟩) w.c0_cell w.seg
  · have h1 := w.defs.1
    have h2 := w.defs.2
    simp only [Demos.Scheme.Semantics.allDefinitions, isDefinition, begin_beq_define,
      beq_self_eq_true, Bool.true_and, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨h1.1, by simp only [allDefs, Bool.and_eq_true]; exact ⟨h1.2, h2⟩⟩
  · have hroomT : room (topWalk M) = room M - 1 := by
      rw [← hroomA, hstep, ← hA1]; rfl
    simp only [costs]; rw [hdc] at hcost; rw [hroomT]; omega
  · have := w.size; simp only [sizes, datumSize] at this ⊢; omega

end Walk

/-! ## The nodes of a definition -/

theorem countOf_lt (w : UInt64) : countOf w < 4294967296 := by
  unfold countOf
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  show _ < 4294967296
  omega

theorem newKind_code (sub L : UInt64) (hs : sub < 65536 := by decide) :
    NewKind (mkKind K_CODE sub L) :=
  ⟨Or.inl (kindByte_mkKind (by decide) hs), mkKind_and_marked (by decide) hs⟩

theorem retTopDef_top {M : Machine} {F : Nat} {L K wx b c : UInt64} (hk : M.k = ref F)
    (hF61 : F < 2 ^ 61) (hs : M.heap[F]! = ⟨mkKind K_FRAME X_TOPDEF L, K, wx, b, c⟩)
    (hL : L < 4294967296) (hw : (K != NONE && subAt M.heap K == X_TOPWALK) = false) :
    retTopDef M = { node (nodeAt { M with k := K } C_GDEF L wx M.val 0) C_CHAIN
      (nodeAt { M with k := K } C_GDEF L wx M.val 0).val NONE 0 with mode := TOPCODE } := by
  unfold retTopDef
  simp only [hk, slotAt_ref _ hF61, hs, countOf_frame X_TOPDEF L (by decide) hL, hw,
    Bool.false_eq_true, ite_false]

theorem retTopDef_walk {M : Machine} {F : Nat} {L K wx b c : UInt64} (hk : M.k = ref F)
    (hF61 : F < 2 ^ 61) (hs : M.heap[F]! = ⟨mkKind K_FRAME X_TOPDEF L, K, wx, b, c⟩)
    (hL : L < 4294967296) (hw : (K != NONE && subAt M.heap K == X_TOPWALK) = true) :
    retTopDef M =
      { setC (setB (node (nodeAt { M with k := K } C_GDEF L wx M.val 0) C_CHAIN
          (nodeAt { M with k := K } C_GDEF L wx M.val 0).val NONE 0) (fc M.heap K)
          (node (nodeAt { M with k := K } C_GDEF L wx M.val 0) C_CHAIN
            (nodeAt { M with k := K } C_GDEF L wx M.val 0).val NONE 0).val) K
          (node (nodeAt { M with k := K } C_GDEF L wx M.val 0) C_CHAIN
            (nodeAt { M with k := K } C_GDEF L wx M.val 0).val NONE 0).val with
        mode := TOPWALK } := by
  unfold retTopDef
  simp only [hk, slotAt_ref _ hF61, hs, countOf_frame X_TOPDEF L (by decide) hL, hw, ite_true]

/-- The two nodes of a definition when two slots are free: the node `C_GDEF` and the cell of the
chain that holds it. -/
theorem defNodes {M : Machine} (hM : Inv M) (hl : M.status = 0) (hr : 2 ≤ room M)
    (L wx v : UInt64) (hwx : Anchored M.heap M.top.toNat wx) (hv : Anchored M.heap M.top.toNat v) :
    XExt M (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0) ∧
    SameRegs M (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0) ∧
    (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0).val =
      ref (Fresh M 1) ∧
    (∀ j, (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0).heap[j]! =
      if j = Fresh M 1 then ⟨codeKind C_CHAIN, ref (Fresh M 0), NONE, 0, 0⟩
      else if j = Fresh M 0 then ⟨mkKind K_CODE C_GDEF L, wx, v, 0, 0⟩ else M.heap[j]!) ∧
    room (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0) =
      room M - 2 ∧
    NewIn M (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0)
      (Fresh M 0) ∧
    NewIn M (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0)
      (Fresh M 1) ∧
    Fresh M 0 ≠ Fresh M 1 ∧ Fresh M 1 < 2 ^ 24 ∧ Fresh M 0 < 2 ^ 24 := by
  have hr0 : 0 < room M := by omega
  simp only [show nodeAt M C_GDEF L wx v 0 = allocSlot M (mkKind K_CODE C_GDEF L) wx v 0 0 from rfl,
    node]
  generalize hGe : allocSlot M (mkKind K_CODE C_GDEF L) wx v 0 0 = G
  have hXG : XExt M G := hGe ▸ (XExt.refl hM hl).alloc hr0 (newKind_code C_GDEF L) wx v 0 0
    (FixedSlot.code (by decide) hwx hv Anchored.zero)
  have hG := hXG.inv
  have hrG : room G = room M - 1 := hGe ▸ allocSlot_room hM hr0 _ _ _ _ _
  have hr1 : 0 < room G := by rw [hrG]; omega
  have hFG : Fresh G 0 = Fresh M 1 := hGe ▸ allocSlot_fresh hM hr0 _ _ _ _ _ 0
  have hvG : G.val = ref (Fresh M 0) := hGe ▸ allocSlot_val hM hr0 _ _ _ _ _
  have hGu : Used G.heap G.top.toNat (Fresh M 0) := by
    rw [← hGe]
    exact (allocSlot_used hM hr0 (kind := mkKind K_CODE C_GDEF L)
      (by rw [kindByte_mkKind (by decide) (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hXGN := (XExt.refl hG hXG.live).alloc hr1 (NewKind.code C_CHAIN) G.val NONE 0 0
    (FixedSlot.code (by decide) (by rw [hvG]; exact anchored_used hG hGu) Anchored.none
      Anchored.zero)
  have h01 : Fresh M 0 ≠ Fresh M 1 := fun e => by have := fresh_inj hM e; omega
  have hc1 := fresh_lt_cap hM (q := 1) (by omega)
  have hc0 := fresh_lt_cap hM (q := 0) hr0
  have hcap := hM.cap_le
  refine ⟨hXG.trans hXGN, ?_, ?_, fun j => ?_, ?_, ⟨fresh_not_used hM 0, ?_⟩,
    ⟨fresh_not_used hM 1, ?_⟩, h01, by omega, by omega⟩
  · rw [allocSlot_ok hG hr1, ← hGe, allocSlot_ok hM hr0]; rfl
  · rw [allocSlot_val hG hr1, hFG]
  · rw [allocSlot_get hG hr1, hFG, hvG, ← hGe, allocSlot_get hM hr0]
  · rw [allocSlot_room hG hr1, hrG]; omega
  · exact hXGN.used hGu
  · rw [← hFG]
    exact (allocSlot_used hG hr1 (kind := codeKind C_CHAIN)
      (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)

/-- The two nodes of a definition when fewer than two slots are free: *out of space*. -/
theorem defNodes_spent {m0 M : Machine} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL)
    (hX : XExt m0 M) (hr : room M < 2) (L wx v : UInt64) :
    Spent t0 m0
      (node (nodeAt M C_GDEF L wx v 0) C_CHAIN (nodeAt M C_GDEF L wx v 0).val NONE 0) := by
  by_cases h0 : room M = 0
  · exact (Spent.of_full hX ht0 hns h0 _ _ _ _ _).node _ _ _ _
  · have hr0 : 0 < room M := by omega
    have hXG := hX.weak.alloc hr0 (newKind_code C_GDEF L) wx v 0 0
    have hrG : room (nodeAt M C_GDEF L wx v 0) = 0 := by
      have := allocSlot_room hX.inv hr0 (mkKind K_CODE C_GDEF L) wx v 0 0
      unfold nodeAt; omega
    exact Spent.of_fullK hXG ht0 hns hrG _ _ _ _ _

/-! ## A definition at the top level -/

theorem datumCost_define (x : Sym) (e : Datum) :
    datumCost (.pair (.sym (kw "define")) (.pair (.sym x) (.pair e .nil))) = datumCost e + 6 := by
  simp only [datumCost]; omega

/-- A definition `(define x e)` with a variable `x`: the frame `X_TOPDEF`, the expansion of `e`,
and the node `C_GDEF` in a cell of the chain, in mode `TOPCODE` above the start's frames. -/
theorem defPath (hx : ∀ d, XSpec d) (names : Array UInt64) (src : LeanExe.Bytes) {d : Datum}
    {w : UInt64} (hs : ExpStart t0 { m with x := w, env := NONE } d [])
    (hk : m.k = NONE ∨ ∃ j, m.k = ref j ∧ Used m.heap m.top.toNat j ∧ subAt m.heap m.k ≠ X_TOPWALK)
    {x : Sym} {e : Datum} (hd : d = .pair (.sym (kw "define")) (.pair (.sym x) (.pair e .nil)))
    (hkx : isKeyword x = false) {L wx we : UInt64} (hL : L < 4294967296)
    (hwx : SymObj m.heap m.top.toNat wx x) (hwe : DatumRep m.heap m.top.toNat we e)
    (hsub : List.Sublist (footList m.heap we e) (footList m.heap w d)) :
    ∃ n m', ReachOff names src n
      { pushFrameN m X_TOPDEF L wx 0 0 with x := we, env := NONE, mode := EXPAND } m' ∧
      ExpRegs m m' ∧ TopEnd t0 m m' (topCost d) (expandTop d) ∧
      TLits m' (expandTop d) (FootIn m.heap w d) := by
  have hm : Inv m := hs.inv.of_eq rfl rfl rfl rfl rfl rfl
  have hl : m.status = 0 := hs.live
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  have hlen : datumSize d < 2 ^ 24 := by have := hs.len; simpa using this
  have hX0 := XExt.refl hm hl
  have hR : expandTop d = match expand e with
      | .ok y => .ok [.define x y]
      | .error err => .error err := by
    rw [hd, top_define_ok]; simp [hkx]
  have hcost : topCost d = 32 * (datumCost e + 6) + datumSize d + 2 := by
    unfold topCost expCost; rw [hd, datumCost_define]
  have hle : datumSize e < datumSize d := by rw [hd]; simp only [datumSize]; omega
  rw [hcost]
  obtain ⟨A, hAe⟩ : ∃ A, A = allocSlot m (mkKind K_FRAME X_TOPDEF L) m.k wx 0 0 := ⟨_, rfl⟩
  have hM1e : { pushFrameN m X_TOPDEF L wx 0 0 with x := we, env := NONE, mode := EXPAND } =
      regs A we NONE A.val A.nargs EXPAND A.val := by rw [hAe]; rfl
  rw [hM1e]
  by_cases hr : 0 < room m
  swap
  · have h0 : room m = 0 := by omega
    have hsp := (spOfSpent (hAe ▸ Spent.of_full hX0 ht0 hns h0 (mkKind K_FRAME X_TOPDEF L) m.k wx 0
      0)).upd we NONE A.val A.nargs EXPAND A.val
    exact ⟨0, _, .refl _, hsp.regs, hsp.topEnd (by omega), TLits.of_ne hsp.ne⟩
  have hXA : XExt m A := hAe ▸ hX0.alloc hr (NewKind.frame X_TOPDEF L) m.k wx 0 0
    (FixedSlot.frame (by decide) (anchored_k hm hk) hwx.anchored Anchored.zero Anchored.zero)
  generalize hM1 : regs A we NONE A.val A.nargs EXPAND A.val = M1
  have hX1 : XExt m M1 := hM1 ▸ hXA.upd _ _ _ _ _ _
  have hF : M1.heap[Fresh m 0]! = ⟨mkKind K_FRAME X_TOPDEF L, m.k, wx, 0, 0⟩ := by
    rw [← hM1]; show A.heap[Fresh m 0]! = _
    rw [hAe, allocSlot_get hm hr, ite_eq_left rfl]
  have hFu : Used M1.heap M1.top.toNat (Fresh m 0) := by
    rw [← hM1]; show Used A.heap A.top.toNat _
    rw [hAe]
    exact (allocSlot_used hm hr (kind := mkKind K_FRAME X_TOPDEF L)
      (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hk1 : M1.k = ref (Fresh m 0) := by
    rw [← hM1]; show A.val = _; rw [hAe]; exact allocSlot_val hm hr _ _ _ _ _
  have hroom1 : room M1 = room m - 1 := by
    rw [← hM1]; show room A = _; rw [hAe]; exact allocSlot_room hm hr _ _ _ _ _
  have hM1x : M1.x = we := by rw [← hM1]
  have hfe : footList M1.heap we e = footList m.heap we e := hwe.footList_ext hX1 le_rfl
  have hst : XStart t0 m.top.toNat M1 e [] :=
    start hs hX1 (by rw [← hM1]) (by rw [← hM1])
      (by rw [hM1x]; exact hwe.ext hX1 le_rfl) (by omega)
      (by rw [hM1x, hfe]; exact hsub.nodup hs.tree) (by rw [hk1]; exact anchored_used hX1.inv hFu)
  obtain ⟨n1, M2, hr1, he, hl⟩ := hx e names src t0 m.top.toNat M1 [] _ hst
    (modeResult_expand (by rw [← hM1]) e)
  rcases he.out with ⟨hst2, hlt⟩ | ⟨y, hey, hst2, hmode2, hk2, hroom2, hag2, hkinds2, hcode⟩ |
      ⟨err, hey, hroomE, hag2, hfix2, hsyn⟩
  · have hsp := Sp.of_xend hX1 he hst2
    refine ⟨n1, M2, hr1, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
    unfold expCost at hlt; omega
  · have hX12 : XExt M1 M2 := ⟨he.inv, hst2, he.top_le, hag2, hkinds2, he.regs⟩
    have hX2 := hX1.trans hX12
    have hF61 : Fresh m 0 < 2 ^ 61 := by have := fresh_lt_cap hm hr; have := hm.cap_le; omega
    have hF2 : M2.heap[Fresh m 0]! = ⟨mkKind K_FRAME X_TOPDEF L, m.k, wx, 0, 0⟩ := by
      rw [hag2 _ hFu, hF]
    have hk2' : M2.k = ref (Fresh m 0) := by rw [hk2, hk1]
    have hw : (m.k != NONE && subAt M2.heap m.k == X_TOPWALK) = false := by
      rcases hk with hk | ⟨j, hj, hju, hsub⟩
      · rw [hk]; rfl
      · have e : subAt M2.heap m.k = subAt m.heap m.k := by
          rw [hj]; unfold subAt
          rw [slotAt_ref _ (by have := hju.2.1; have := hm.top_lt; omega),
            slotAt_ref _ (by have := hju.2.1; have := hm.top_lt; omega), hX2.agree j hju]
        rw [e]; simp [hsub]
    have hstep : step names src M2 =
        { node (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0) C_CHAIN
          (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0).val NONE 0 with mode := TOPCODE } :=
      (step_EXPANDED names src hmode2).trans ((expandReturn_topDef hk2' hF61 hF2
        (subOf_frame _ _)).trans (retTopDef_top hk2' hF61 hF2 hL hw))
    have hrun := hr1.trans (hstep ▸ ReachOff.one (names := names) (src := src) hst2
      (by rw [hmode2]; decide)
      ⟨by rw [hmode2]; decide, by rw [hmode2]; decide, by rw [hmode2]; decide⟩)
    have hXk : XExt m { M2 with k := m.k } := hX2.upd M2.x M2.env M2.val M2.nargs M2.mode m.k
    rw [hR, hey]
    by_cases hr2 : 2 ≤ room M2
    · obtain ⟨hXN, hsame, hval, hheap, hroomN, hgN, hcN, hgc, hc24, hg24⟩ :=
        defNodes hXk.inv hXk.live (show 2 ≤ room { M2 with k := m.k } from hr2) L wx M2.val
          (hX2.anchored hwx.anchored) (hcode.anchored fun _ hi => hi.2)
      generalize hN : node (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0) C_CHAIN
        (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0).val NONE 0 = N at hrun hXN hsame
      rw [hN] at hval hheap hroomN hgN hcN
      have hFr : ∀ q, Fresh { M2 with k := m.k } q = Fresh M2 q := fun _ => rfl
      simp only [hFr] at hheap hgN hcN hval hgc hc24 hg24
      have hX3 := (hXk.trans hXN).upd N.x N.env N.val N.nargs TOPCODE N.k
      have hX23 : XExt M2 (regs N N.x N.env N.val N.nargs TOPCODE N.k) :=
        (((XExt.refl he.inv hst2).upd M2.x M2.env M2.val M2.nargs M2.mode m.k).trans hXN).upd _ _
          _ _ _ _
      have hNk : N.k = m.k := by rw [hsame]
      have hNroom : room (regs N N.x N.env N.val N.nargs TOPCODE N.k) = room M2 - 2 := hroomN
      have hc : (N.heap[Fresh M2 1]!) = ⟨codeKind C_CHAIN, ref (Fresh M2 0), NONE, 0, 0⟩ := by
        rw [hheap, ite_eq_left rfl]
      have hg : (N.heap[Fresh M2 0]!) = ⟨mkKind K_CODE C_GDEF L, wx, M2.val, 0, 0⟩ := by
        rw [hheap, ite_eq_right hgc, ite_eq_left rfl]
      have hnew : ∀ q, NewIn { M2 with k := m.k } N q →
          NewIn m (regs N N.x N.env N.val N.nargs TOPCODE N.k) q := fun q hq =>
        ⟨fun hu => hq.1 (hXk.used hu), hq.2⟩
      have hX23' : XExt M2 N :=
        ((XExt.refl he.inv hst2).upd M2.x M2.env M2.val M2.nargs M2.mode m.k).trans hXN
      refine ⟨n1 + 1, _, by rw [show { N with mode := TOPCODE } =
        regs N N.x N.env N.val N.nargs TOPCODE N.k from rfl] at hrun; exact hrun, hX3.regs,
        endOk ht0 hns hX3 rfl hNk ?_ ?_, ?_⟩
      rotate_left 2
      · intro fs hfs _
        cases hfs
        show TopLitsIn N.heap N.val [.define x y] _
        have hc61 : Fresh M2 1 < 2 ^ 61 := by omega
        have hg61 : Fresh M2 0 < 2 ^ 61 := by omega
        have hfoot : topChainFoot N.heap N.val [.define x y] = codeFoot M2.heap M2.val y := by
          rw [hval, topChainFoot_cons, fa_ref_eq _ hc61, fb_ref_eq _ hc61, hc, topChainFoot_nil,
            List.append_nil]
          dsimp only
          rw [topFoot_define, fb_ref_eq _ hg61, hg]
          dsimp only
          exact hcode.codeFoot_ext hX23' (fun _ hi => hi.2) (le_trans hX1.top hX12.top)
        obtain ⟨hn, hin⟩ := hl y hey hst2
        unfold TopLitsIn
        rw [hfoot]
        refine ⟨hn, fun j hj => ?_⟩
        have := hin j hj
        change j ∈ footList M1.heap M1.x e at this
        rw [hM1x, hfe] at this
        exact hsub.subset this
      · rw [hNroom]; unfold expCost at hroom2; omega
      · show TopChainRep N.heap _ _ _ N.val _
        rw [hval]
        refine .cons ⟨rfl, fresh_pos hX2.inv 1, hnew _ hcN, hc24, 0, by rw [hc]; rfl⟩ ?_
          (by rw [hc]; exact .nil)
        rw [hc]
        refine .define ⟨rfl, fresh_pos hX2.inv 0, hnew _ hgN, hg24, L, by rw [hg]⟩
          (by rw [hg]; exact hwx.ext hX3 le_rfl) ?_
        rw [hg]
        have hX23' : XExt M2 N :=
          ((XExt.refl he.inv hst2).upd M2.x M2.env M2.val M2.nargs M2.mode m.k).trans hXN
        exact code_move hX1 hX12 hX23' (fun i hi => ⟨fun hu => hi.1 (hX1.used hu),
          hX23'.used hi.2⟩) hcode
    · have hr2' : room { M2 with k := m.k } < 2 := by
        have : room { M2 with k := m.k } = room M2 := rfl
        omega
      have hsp0 := defNodes_spent ht0 hns hXk hr2' L wx M2.val
      generalize hN : node (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0) C_CHAIN
        (nodeAt { M2 with k := m.k } C_GDEF L wx M2.val 0).val NONE 0 = N at hrun hsp0
      have hsp := (spOfSpent hsp0).upd N.x N.env N.val N.nargs TOPCODE N.k
      rw [show { N with mode := TOPCODE } = regs N N.x N.env N.val N.nargs TOPCODE N.k from rfl]
        at hrun
      refine ⟨n1 + 1, _, hrun, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
      unfold expCost at hroom2; omega
  · have hRe : expandTop d = .error err := by rw [hR, hey]
    obtain ⟨hregs, hend⟩ := endXError (cost := 32 * (datumCost e + 6) + datumSize d + 2) hX1 he
      (by unfold expCost at hroomE; omega) hag2 hfix2 hsyn (R := expandTop d) hRe
    exact ⟨n1, M2, hr1, hregs, hend, TLits.of_err hRe⟩

/-! ## The shape of a definition -/

theorem datumKind_ne_sym {a : Datum} (h : ∀ x, a ≠ .sym x) : datumKind a ≠ K_SYMBOL := by
  cases a <;> simp_all [datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

theorem datumKind_ne_pair {a : Datum} (h : ∀ x y, a ≠ .pair x y) : datumKind a ≠ K_PAIR := by
  cases a <;> simp_all [datumKind, K_SYMBOL, K_PAIR, K_STRING, K_VECTOR]

/-- The tests of the shape of a definition on the word `wr` of the datum after `define`: a
variable and an expression, the procedure shorthand, or any other datum. -/
theorem defShape {h : Array Slot} {t : Nat} {wr : UInt64} {re : Datum} (hr : DatumRep h t wr re) :
    (∃ x e, re = .pair (.sym x) (.pair e .nil) ∧
      (isPair h wr && isKind h (fa h wr) K_SYMBOL && isPair h (fb h wr) &&
        fb h (fb h wr) == NILV) = true ∧
      SymObj h t (fa h wr) x ∧ DatumRep h t (fa h (fb h wr)) e) ∨
    ((∃ a b c, re = .pair (.pair a b) c) ∧
      (isPair h wr && isKind h (fa h wr) K_SYMBOL && isPair h (fb h wr) &&
        fb h (fb h wr) == NILV) = false ∧
      (isPair h wr && isPair h (fa h wr)) = true) ∨
    ((∀ x e, re ≠ .pair (.sym x) (.pair e .nil)) ∧ (∀ a b c, re ≠ .pair (.pair a b) c) ∧
      (isPair h wr && isKind h (fa h wr) K_SYMBOL && isPair h (fb h wr) &&
        fb h (fb h wr) == NILV) = false ∧
      (isPair h wr && isPair h (fa h wr)) = false) := by
  by_cases hp : ∃ a b, re = .pair a b
  swap
  · have hpw : isPair h wr = false := by
      rw [isPair_datum hr]; simpa using datumKind_ne_pair (fun x y e => hp ⟨x, y, e⟩)
    refine Or.inr (Or.inr ⟨fun x e h' => hp ⟨_, _, h'⟩, fun a b c h' => hp ⟨_, _, h'⟩, ?_, ?_⟩) <;>
      simp [hpw]
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨i, n, ho, hk, ha, hb⟩ := hr.pair_inv
  have hpw : isPair h wr = true := by rw [isPair_datum hr]; rfl
  have hfa : fa h wr = (h[i]!).a := by rw [ho.1, fa_at h ho.lt]
  have hfb : fb h wr = (h[i]!).b := by rw [ho.1, fb_at h ho.lt]
  by_cases ha' : ∃ x, a = .sym x
  swap
  · have hks : isKind h (h[i]!).a K_SYMBOL = false := by
      rw [isKind_datum ha]; simpa using datumKind_ne_sym (fun x e => ha' ⟨x, e⟩)
    by_cases hap : ∃ a1 a2, a = .pair a1 a2
    · obtain ⟨a1, a2, rfl⟩ := hap
      have hpa : isPair h (h[i]!).a = true := by rw [isPair_datum ha]; rfl
      exact Or.inr (Or.inl ⟨⟨a1, a2, b, rfl⟩, by simp [hpw, hfa, hks], by simp [hpw, hfa, hpa]⟩)
    · have hpa : isPair h (h[i]!).a = false := by
        rw [isPair_datum ha]; simpa using datumKind_ne_pair (fun x y e => hap ⟨x, y, e⟩)
      refine Or.inr (Or.inr ⟨fun x e h' => ha' ⟨x, by injection h'⟩,
        fun a1 a2 c h' => hap ⟨a1, a2, by injection h'⟩, by simp [hpw, hfa, hks],
        by simp [hpw, hfa, hpa]⟩)
  obtain ⟨x, rfl⟩ := ha'
  have hks : isKind h (h[i]!).a K_SYMBOL = true := by rw [isKind_datum ha]; rfl
  have hpa : isPair h (h[i]!).a = false := by rw [isPair_datum ha]; rfl
  have hno : ∀ a1 a2 c, Datum.pair (.sym x) b ≠ .pair (.pair a1 a2) c := fun _ _ _ h' => by
    injection h' with h1; cases h1
  by_cases hb' : ∃ e c, b = .pair e c
  swap
  · have hpb : isPair h (h[i]!).b = false := by
      rw [isPair_datum hb]; simpa using datumKind_ne_pair (fun x y e => hb' ⟨x, y, e⟩)
    refine Or.inr (Or.inr ⟨fun x' e' h' => hb' ⟨e', .nil, by injection h'⟩, hno,
      by simp [hpw, hfa, hfb, hks, hpb], by simp [hpw, hfa, hpa]⟩)
  obtain ⟨e, c, rfl⟩ := hb'
  obtain ⟨ib, nb, hob, hkb, hea, hcb⟩ := hb.pair_inv
  have hpb : isPair h (h[i]!).b = true := by rw [isPair_datum hb]; rfl
  have hfa2 : fa h (h[i]!).b = (h[ib]!).a := by rw [hob.1, fa_at h hob.lt]
  have hfb2 : fb h (h[i]!).b = (h[ib]!).b := by rw [hob.1, fb_at h hob.lt]
  by_cases hc : c = .nil
  · subst hc
    have hn : (h[ib]!).b = NILV := hcb.eq_nil.mpr rfl
    refine Or.inl ⟨x, e, rfl, by simp [hpw, hfa, hfb, hks, hpb, hfb2, hn], ?_, ?_⟩
    · rw [hfa]; exact ha.sym_inv
    · rw [hfb, hfa2]; exact hea
  · have hn : ((h[ib]!).b == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro e'; exact hc (hcb.eq_nil.mp e')
    refine Or.inr (Or.inr ⟨fun x' e' h' => hc (by injection h' with _ h2; injection h2), hno,
      by simp [hpw, hfa, hfb, hks, hpb, hfb2, hn], by simp [hpw, hfa, hpa]⟩)

/-! ## A definition in the walk -/

theorem XExt.loc {m M : Machine} (hX : XExt m M) (v : UInt64) : XExt m { M with loc := v } :=
  ⟨hX.inv.of_eq rfl rfl rfl rfl rfl rfl, hX.live, hX.top, hX.agree, hX.kinds, hX.regs.trans rfl⟩

theorem tops_error {e more : Datum} {ls : List Datum} {fs : List TopForm} {err : SyntaxError}
    (h : expandTop e = .error err) : after fs (tops (.pair e more :: ls)) = .error err := by
  simp only [tops, expandTops_pair, h, cat, after]

theorem tops_ok {e more : Datum} {ls : List Datum} {fs a : List TopForm}
    (h : expandTop e = .ok a) :
    after fs (tops (.pair e more :: ls)) = after (fs ++ a) (tops (more :: ls)) := by
  simp only [tops, expandTops_pair, h, cat_assoc]; exact after_ok _ _ _

/-- The step of the walk at a definition: an error of its shape, or the frame `X_TOPDEF`, the
expansion of its expression, and the cell of its form appended to the chain, from which the walk
continues with the rest of the list as `ih` states. -/
theorem walk_def (hx : ∀ d, XSpec d) (names : Array UInt64) (src : LeanExe.Bytes) {d0 : Datum}
    {w0 : UInt64} (hs : ExpStart t0 { m0 with x := w0, env := NONE } d0 []) {re more : Datum}
    (w : WalkSt m0 C U M f c0 l Cw wcur pw (.pair (.pair (.sym (kw "define")) re) more) ls fs)
    {R : Except SyntaxError (List TopForm)}
    (hR : R = after fs (tops (.pair (.pair (.sym (kw "define")) re) more :: ls)))
    (ih : ∀ (M' : Machine) (l' : Nat) (Cw' : Nat → Prop) (wcur' : UInt64) (fs' : List TopForm),
      WalkSt m0 C U M' f c0 l' Cw' wcur' pw more ls fs' → R = after fs' (tops (more :: ls)) →
      ∃ n m', ReachOff names src n M' m' ∧ ExpRegs m0 m' ∧ TopEnd t0 m0 m' C R ∧ TLits m' R U) :
    ∃ n m', ReachOff names src n M m' ∧ ExpRegs m0 m' ∧ TopEnd t0 m0 m' C R ∧ TLits m' R U := by
  have hX := w.ext
  have hM := hX.inv
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  have hm0 : Inv m0 := hs.inv.of_eq rfl rfl rfl rfl rfl rfl
  obtain ⟨i, n, ho, hki, hde, hdm⟩ := w.curRep.pair_inv
  obtain ⟨ie, ne, hoe, hke, hdd, hdr⟩ := hde.pair_inv
  have hwc := ho.1
  subst hwc
  have hi61 := ho.lt
  have hie61 := hoe.lt
  have hpc : isPair M.heap (ref i) = true := by rw [isPair_datum w.curRep]; rfl
  have hpe : isPair M.heap (M.heap[i]!).a = true := by rw [isPair_datum hde]; rfl
  have hkb : (keywordOf M.heap (fa M.heap (M.heap[i]!).a) == KW_BEGIN) = false := by
    rw [hoe.1, fa_at _ hie61, (DatumRep.sym_inv hdd).keywordOf, kwCode_define]; decide
  have hr : fb M.heap (M.heap[i]!).a = (M.heap[ie]!).b := by rw [hoe.1, fb_at _ hie61]
  have hstep := topWalk_def w.slot hpc (fa_at _ hi61) (fb_at _ hi61) hpe hkb hr
  have hsl : slotAt M.heap (M.heap[i]!).a = M.heap[ie]! := by rw [hoe.1, slotAt_ref _ hie61]
  rw [hsl] at hstep
  simp only [] at hstep
  have hrun0 := w.run names src
  have hcost := w.cost
  have hdc : datumCost (.pair (.pair (.sym (kw "define")) re) more) =
      datumCost re + datumCost more + 3 := by simp only [datumCost]; omega
  rw [hdc] at hcost
  have hf61 := w.lt61 w.f_new
  have hfsz : f < M.heap.size := lt_size_of_kind w.f_new.2.2.2
  obtain ⟨wr, hwr⟩ : ∃ v, v = (M.heap[ie]!).b := ⟨_, rfl⟩
  obtain ⟨wm, hwm⟩ : ∃ v, v = (M.heap[i]!).b := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ v, v = countOf (M.heap[ie]!).kind := ⟨_, rfl⟩
  obtain ⟨lv, hlv⟩ : ∃ v, v = (if L != 0 then L else M.loc) := ⟨_, rfl⟩
  rw [← hwr, ← hwm, ← hL, ← hlv] at hstep
  rw [← hwr] at hdr
  rw [← hwm] at hdm
  obtain ⟨S1, hS1⟩ : ∃ S : Slot, S = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wm, ref l, ref c0⟩ :=
    ⟨_, rfl⟩
  have hM'e :
      setB { M with loc := lv } M.k wm = { M with loc := lv, heap := M.heap.set! f S1 } := by
    have e := w.k
    rw [e, setB_eq _ hf61]
    simp only [w.frame, hS1]
  rw [hM'e] at hstep
  generalize hM' : { M with loc := lv, heap := M.heap.set! f S1 } = M' at hstep
  have hfS1 : FixedSlot M.heap M.top.toNat S1 := by
    rw [hS1]
    exact FixedSlot.setB ((hX.fixed f w.f_new).of_eq w.frame)
      (hdm.anchored.mono fun _ hj => hj.mono hX.top)
  have hX' : XExt m0 M' :=
    hM' ▸ (XExt.loc hX lv).write w.f_new S1 (by rw [hS1]; exact NewKind.frame _ _) hfS1
  have hg' : ∀ j, M'.heap[j]! = if j = f then S1 else M.heap[j]! := fun j => by
    rw [← hM']; exact set_get hfsz _ j
  have hk' : M'.k = ref f := by rw [← hM', w.k]
  have htop' : M'.top = M.top := by rw [← hM']
  have hfU' : Used M'.heap M'.top.toNat f :=
    ⟨w.f_new.2.1, by rw [htop']; exact w.f_new.2.2.1, by
      rw [hg', ite_eq_left rfl, hS1, kindByte_frame _ _ (by decide)]; decide⟩
  have hroom' : room M' = room M := by rw [← hM']; rfl
  have hFr' : ∀ q, Fresh M' q = Fresh M q := fun q => by
    rw [← hM']; exact fresh_set hM (not_free_of_kind hM w.f_new.2.2.2) S1 q
  have hU' : ∀ j, Used M.heap M.top.toNat j → j ≠ f → Used M'.heap M'.top.toNat j :=
    fun j hj hjf => ⟨hj.1, by rw [htop']; exact hj.2.1, by rw [hg', ite_eq_right hjf]; exact hj.2.2⟩
  have hreach : ∀ {M'' : Machine}, topWalk M = M'' → ReachOff names src 1 M M'' :=
    fun e => e ▸ hrun0
  have hdef : Demos.Scheme.Semantics.allDefinitions more = true := by
    have := w.defs.1
    simp only [Demos.Scheme.Semantics.allDefinitions, isDefinition, beq_self_eq_true,
      Bool.true_or, Bool.true_and] at this
    exact this
  rcases defShape hdr with ⟨x, init, rfl, hsh, hsx, hdi⟩ | ⟨⟨a, b, c, rfl⟩, hsh, hso⟩ |
      ⟨h1, h2, hsh, hso⟩
  rotate_left
  · -- the procedure shorthand
    rw [hsh, hso] at hstep
    simp only [Bool.false_eq_true, ite_false, ite_true] at hstep
    have hRe : R = .error (.unsupported (kw "define")) := by
      rw [hR]; exact tops_error (top_define_short a b c)
    obtain ⟨hregs, hend⟩ := endSyntax (cost := C) (R := R) ht0 hns hX' M_UNSUPPORTED KW_DEFINE
      (by decide)
      (err := .unsupported (kw "define")) ⟨rfl, kwCode_define.symm⟩ hRe (by omega)
    exact ⟨1, _, hreach hstep, hregs, hend, TLits.of_err hRe⟩
  · -- any other shape
    rw [hsh, hso] at hstep
    simp only [Bool.false_eq_true, ite_false] at hstep
    have hRe : R = .error (.badForm (kw "define")) := by
      rw [hR]; exact tops_error (top_define_bad h1 h2)
    obtain ⟨hregs, hend⟩ := endSyntax (cost := C) (R := R) ht0 hns hX' M_BADFORM KW_DEFINE
      (by decide)
      (err := .badForm (kw "define")) ⟨rfl, kwCode_define.symm⟩ hRe (by omega)
    exact ⟨1, _, hreach hstep, hregs, hend, TLits.of_err hRe⟩
  -- a variable and an expression
  rw [hsh] at hstep
  simp only [ite_true, hsx.keywordOf] at hstep
  generalize hwx : fa M.heap wr = wx at hstep hsx
  have hsx0 : SymObj m0.heap m0.top.toNat wx x :=
    (hsx.keep (Keep.refl (fun _ => none) _ _) hX.top).back hX
  generalize hwi : fa M.heap (fb M.heap wr) = wi at hstep hdi
  by_cases hkx : isKeyword x = true
  · have hne : (kwCode x != 0) = true := by simp [kwCode_keyword hkx]
    simp only [hne, ite_true] at hstep
    have hRe : R = .error (.keyword x) := by
      rw [hR]; exact tops_error (by rw [top_define_ok]; simp [hkx])
    obtain ⟨hregs, hend⟩ := endSyntax (cost := C) (R := R) ht0 hns hX' M_KEYWORD (kwCode x)
      (by decide)
      (err := .keyword x) ⟨rfl, rfl⟩ hRe (by omega)
    exact ⟨1, _, hreach hstep, hregs, hend, TLits.of_err hRe⟩
  have hkx' : isKeyword x = false := by simpa using hkx
  have hz : (kwCode x != 0) = false := by simp [(kwCode_eq_zero x).mpr hkx']
  simp only [hz, Bool.false_eq_true, ite_false] at hstep
  -- the frame of the definition
  have hdsz : datumSize init < 2 ^ 24 := by
    have := w.size; simp only [datumSize] at this; omega
  have hdci : datumCost (.pair (.sym x) (.pair init .nil)) = datumCost init + 4 := by
    simp only [datumCost]; omega
  rw [hdci] at hcost
  obtain ⟨A, hAe⟩ : ∃ A, A = allocSlot M' (mkKind K_FRAME X_TOPDEF L) M'.k wx 0 0 := ⟨_, rfl⟩
  have hM1e : { pushFrameN M' X_TOPDEF L wx 0 0 with x := wi, env := NONE, mode := EXPAND } =
      regs A wi NONE A.val A.nargs EXPAND A.val := by rw [hAe]; rfl
  rw [hM1e] at hstep
  have hrun1 := hreach hstep
  by_cases hr0 : 0 < room M
  swap
  · have h0 : room M' = 0 := by omega
    have hsp := (spOfSpent (hAe ▸ Spent.of_full hX' ht0 hns h0 (mkKind K_FRAME X_TOPDEF L) M'.k wx 0
      0)).upd wi NONE A.val A.nargs EXPAND A.val
    exact ⟨1, _, hrun1, hsp.regs, hsp.topEnd (by omega), TLits.of_ne hsp.ne⟩
  have hM' := hX'.inv
  have hr' : 0 < room M' := by omega
  have hXA : XExt m0 A := hAe ▸ hX'.alloc hr' (NewKind.frame X_TOPDEF L) M'.k wx 0 0
    (FixedSlot.frame (by decide) (by rw [hk']; exact anchored_used hM' hfU')
      (hX'.anchored hsx0.anchored) Anchored.zero Anchored.zero)
  generalize hM1 : regs A wi NONE A.val A.nargs EXPAND A.val = M1 at hrun1
  have hX1 : XExt m0 M1 := hM1 ▸ hXA.upd _ _ _ _ _ _
  have hgA : ∀ j, A.heap[j]! = if j = Fresh M 0 then ⟨mkKind K_FRAME X_TOPDEF L, ref f, wx, 0, 0⟩
      else M'.heap[j]! := fun j => by rw [hAe, allocSlot_get hM' hr', hFr', hk']
  have hg1 : ∀ j, M1.heap[j]! = if j = Fresh M 0 then ⟨mkKind K_FRAME X_TOPDEF L, ref f, wx, 0, 0⟩
      else M'.heap[j]! := fun j => by rw [← hM1]; exact hgA j
  have hFu : Used M1.heap M1.top.toNat (Fresh M 0) := by
    rw [← hM1]; show Used A.heap A.top.toNat _
    rw [hAe, ← hFr' 0]
    exact (allocSlot_used hM' hr' (kind := mkKind K_FRAME X_TOPDEF L)
      (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hk1 : M1.k = ref (Fresh M 0) := by
    rw [← hM1]; show A.val = _; rw [hAe, allocSlot_val hM' hr', hFr']
  have hroom1 : room M1 = room M - 1 := by
    rw [← hM1]; show room A = _; rw [hAe, allocSlot_room hM' hr', hroom']
  have hU1 : ∀ j, Used M'.heap M'.top.toNat j → Used M1.heap M1.top.toNat j ∧
      M1.heap[j]! = M'.heap[j]! := fun j hj => by
    have e : M1.heap[j]! = M'.heap[j]! := by
      rw [← hM1]; show A.heap[j]! = _; rw [hAe]; exact allocSlot_get_used hM' _ _ _ _ _ hj
    refine ⟨⟨hj.1, ?_, by rw [e]; exact hj.2.2⟩, e⟩
    rw [← hM1]; show j < A.top.toNat
    have := allocSlot_top_le hM' (mkKind K_FRAME X_TOPDEF L) M'.k wx 0 0
    rw [← hAe] at this; have := hj.2.1; omega
  have hDS1 : DataSame M.heap M1.heap m0.top.toNat := fun j hj hd => by
    have hjf : j ≠ f := (w.data hd).1
    have hjU : Used M.heap M.top.toNat j := hj.mono hX.top
    rw [(hU1 j (hU' j hjU hjf)).2, hg', ite_eq_right hjf]
  have hM1x : M1.x = wi := by rw [← hM1]
  have hfi : footList M1.heap wi init = footList M.heap wi init := hdi.footList_same hDS1
  have hXE : List.Sublist (footList M.heap wi init)
      (footList M.heap (M.heap[i]!).a (.pair (.sym (kw "define")) (.pair (.sym x) (.pair init .nil)))) := by
    rw [← hwi]
    refine ((footList_car_sublist M.heap (fb M.heap wr) init .nil).trans
      (footList_cdr_sublist M.heap wr (.sym x) _)).trans ?_
    have := footList_cdr_sublist M.heap (M.heap[i]!).a (.sym (kw "define"))
      (.pair (.sym x) (.pair init .nil))
    rwa [hr, ← hwr] at this
  have hold := w.lits
  rw [footList_pair_ref _ hi61, ← hwm] at hold
  have hst : XStart t0 m0.top.toNat M1 init [] :=
    start hs hX1 (by rw [← hM1]) (by rw [← hM1])
      (by rw [hM1x]; exact hdi.same hDS1) hdsz
      (by
        rw [hM1x, hfi]
        refine hXE.nodup (List.Sublist.nodup ?_ hold.1)
        exact ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)).trans
          ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)))
      (by rw [hk1]; exact anchored_used hX1.inv hFu)
  obtain ⟨n1, M2, hr1, he, hl⟩ := hx init names src t0 m0.top.toNat M1 [] _ hst
    (modeResult_expand (by rw [← hM1]) init)
  rcases he.out with ⟨hst2, hlt⟩ | ⟨y, hey, hst2, hmode2, hk2, hroom2, hag2, hkinds2, hcode⟩ |
      ⟨err, hey, hroomE, hag2, hfix2, hsyn⟩
  · have hsp := Sp.of_xend hX1 he hst2
    refine ⟨1 + n1, M2, hrun1.trans hr1, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
    unfold expCost at hlt; omega
  rotate_left
  · have hRe : R = .error err := by
      rw [hR]; exact tops_error (by rw [top_define_ok]; simp [hkx', hey])
    obtain ⟨hregs, hend⟩ := endXError (cost := C) hX1 he (by unfold expCost at hroomE; omega)
      hag2 hfix2 hsyn (R := R) hRe
    exact ⟨1 + n1, M2, hrun1.trans hr1, hregs, hend, TLits.of_err hRe⟩
  -- the return to the frame of the definition
  have hX12 : XExt M1 M2 := ⟨he.inv, hst2, he.top_le, hag2, hkinds2, he.regs⟩
  have hX2 := hX1.trans hX12
  have hF61 : Fresh M 0 < 2 ^ 61 := by have := fresh_lt_cap hM hr0; have := hM.cap_le; omega
  have hF2 : M2.heap[Fresh M 0]! = ⟨mkKind K_FRAME X_TOPDEF L, ref f, wx, 0, 0⟩ := by
    rw [hag2 _ hFu, hg1, ite_eq_left rfl]
  have hk2' : M2.k = ref (Fresh M 0) := by rw [hk2, hk1]
  -- the slots in use at `M` other than the frame keep their contents up to `M2`
  have hU2 : ∀ j, Used M.heap M.top.toNat j → j ≠ f → Used M2.heap M2.top.toNat j ∧
      M2.heap[j]! = M.heap[j]! := fun j hj hjf => by
    obtain ⟨h1, h2⟩ := hU1 j (hU' j hj hjf)
    refine ⟨hX12.used h1, ?_⟩
    rw [hag2 j h1, h2, hg', ite_eq_right hjf]
  have hf2 : M2.heap[f]! = S1 := by
    obtain ⟨h1, h2⟩ := hU1 f hfU'
    rw [hag2 f h1, h2, hg', ite_eq_left rfl]
  have hfU2 : Used M2.heap M2.top.toNat f := hX12.used (hU1 f hfU').1
  have hw : (ref f != NONE && subAt M2.heap (ref f) == X_TOPWALK) = true := by
    have h1 : ref f ≠ NONE := ref_ne_none w.f_new.2.1 hf61
    have h2 : subAt M2.heap (ref f) = X_TOPWALK := by
      unfold subAt; rw [slotAt_ref _ hf61, hf2, hS1]; exact subOf_frame _ _
    simp [h1, h2]
  have hfc2 : fc M2.heap (ref f) = ref l := by rw [fc_at _ hf61, hf2, hS1]
  have hLlt : L < 4294967296 := by rw [hL]; exact countOf_lt _
  have hstep2 := (step_EXPANDED names src hmode2).trans ((expandReturn_topDef hk2' hF61 hF2
    (subOf_frame _ _)).trans (retTopDef_walk hk2' hF61 hF2 hLlt hw))
  rw [hfc2] at hstep2
  have hrun2 := hr1.trans (hstep2 ▸ ReachOff.one (names := names) (src := src) hst2
    (by rw [hmode2]; decide)
    ⟨by rw [hmode2]; decide, by rw [hmode2]; decide, by rw [hmode2]; decide⟩)
  have hXk : XExt m0 { M2 with k := ref f } := hX2.upd M2.x M2.env M2.val M2.nargs M2.mode (ref f)
  have hcN : ∀ j, Cw j → j ≠ f := fun j hj e => w.f_cell (e ▸ hj)
  have hl2 := hU2 l (w.cells l w.l_cell).1.2 (hcN l w.l_cell)
  have hl61 := w.lt61 (w.cells l w.l_cell).1
  by_cases hr2 : 2 ≤ room M2
  swap
  · have hr2' : room { M2 with k := ref f } < 2 := by
      have : room { M2 with k := ref f } = room M2 := rfl
      omega
    have hsp0 := defNodes_spent ht0 hns hXk hr2' L wx M2.val
    generalize hN : node (nodeAt { M2 with k := ref f } C_GDEF L wx M2.val 0) C_CHAIN
      (nodeAt { M2 with k := ref f } C_GDEF L wx M2.val 0).val NONE 0 = N at hrun2 hsp0
    have hsp1 := (hsp0.setB (ref l) N.val).setC (ref f) N.val
    generalize hQ : setC (setB N (ref l) N.val) (ref f) N.val = Q at hrun2 hsp1
    have hsp := (spOfSpent hsp1).upd Q.x Q.env Q.val Q.nargs TOPWALK Q.k
    rw [show { Q with mode := TOPWALK } = regs Q Q.x Q.env Q.val Q.nargs TOPWALK Q.k from rfl]
      at hrun2
    refine ⟨1 + n1 + 1, _, hrun1.trans hrun2, hsp.regs, hsp.topEnd ?_, TLits.of_ne hsp.ne⟩
    unfold expCost at hroom2; omega
  obtain ⟨hXN, hsame, hval, hheap, hroomN, hgN, hcNw, hgc, hc24, hg24⟩ :=
    defNodes hXk.inv hXk.live (show 2 ≤ room { M2 with k := ref f } from hr2) L wx M2.val
      (hX2.anchored hsx0.anchored) (hcode.anchored fun _ hi => hi.2)
  generalize hN : node (nodeAt { M2 with k := ref f } C_GDEF L wx M2.val 0) C_CHAIN
    (nodeAt { M2 with k := ref f } C_GDEF L wx M2.val 0).val NONE 0 = N at hrun2 hXN hsame
  rw [hN] at hval hheap hroomN hgN hcNw
  have hFr2 : ∀ q, Fresh { M2 with k := ref f } q = Fresh M2 q := fun _ => rfl
  simp only [hFr2] at hheap hgN hcNw hval hgc hc24 hg24
  generalize hg : Fresh M2 0 = g at hheap hgN hcNw hval hgc hc24 hg24
  generalize hc : Fresh M2 1 = c at hheap hgN hcNw hval hgc hc24 hg24
  have hNU : ∀ j, Used M2.heap M2.top.toNat j → N.heap[j]! = M2.heap[j]! := fun j hj =>
    hXN.agree j hj
  have hgU2 : ∀ j, Used M2.heap M2.top.toNat j → j ≠ g ∧ j ≠ c := fun j hj =>
    ⟨fun e => hgN.1 (e ▸ hj), fun e => hcNw.1 (e ▸ hj)⟩
  have hNk : N.k = ref f := by rw [hsame]
  have hNl : N.heap[l]! = M.heap[l]! := by rw [hNU l hl2.1, hl2.2]
  have hNf : N.heap[f]! = S1 := by rw [hNU f hfU2, hf2]
  have hlf : l ≠ f := hcN l w.l_cell
  obtain ⟨Sl, hSl⟩ : ∃ S : Slot,
      S = ⟨(M.heap[l]!).kind, (M.heap[l]!).a, ref c, (M.heap[l]!).c, (M.heap[l]!).d⟩ := ⟨_, rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ S : Slot, S = ⟨mkKind K_FRAME X_TOPWALK 0, m0.k, wm, ref c, ref c0⟩ :=
    ⟨_, rfl⟩
  have hlsz : l < N.heap.size := lt_size_of_kind (by rw [hNl]; exact (w.cells l w.l_cell).1.2.2.2)
  have e1 : setB N (ref l) N.val = { N with heap := N.heap.set! l Sl } := by
    rw [setB_eq _ hl61, hval, hNl, hSl]
  generalize hN1 : { N with heap := N.heap.set! l Sl } = N1 at e1
  have hg1' : ∀ j, N1.heap[j]! = if j = l then Sl else N.heap[j]! := fun j => by
    rw [← hN1]; exact set_get hlsz _ j
  have hN1f : N1.heap[f]! = S1 := by rw [hg1', ite_eq_right (Ne.symm hlf), hNf]
  have hfsz1 : f < N1.heap.size := lt_size_of_kind (by
    rw [hN1f, hS1, kindByte_frame _ _ (by decide)]; decide)
  have e2 : setC N1 (ref f) N.val = { N1 with heap := N1.heap.set! f Sf } := by
    rw [setC_eq _ hf61, hval, hN1f, hS1, hSf]
  rw [e1, e2] at hrun2
  generalize hM5 : { { N1 with heap := N1.heap.set! f Sf } with mode := TOPWALK } = M5 at hrun2
  -- the arena of `M5`
  have hg5 : ∀ j, M5.heap[j]! = if j = f then Sf else if j = l then Sl else N.heap[j]! :=
    fun j => by rw [← hM5]; show (N1.heap.set! f Sf)[j]! = _; rw [set_get hfsz1, hg1']
  have hXN0 : XExt m0 N := hXk.trans hXN
  have hlN : NewIn m0 N l := ⟨(w.cells l w.l_cell).1.1, hXN.used hl2.1⟩
  have hfSl : FixedSlot N.heap N.top.toNat Sl := by
    rw [hSl]; exact FixedSlot.setB ((hXN0.fixed l hlN).of_eq hNl) (anchored_used hXN0.inv hcNw.2)
  have hX4 : XExt m0 N1 := hN1 ▸ hXN0.write hlN Sl
    (by rw [hSl, (w.cells l w.l_cell).2]; exact NewKind.code _) hfSl
  have hfU1 : Used N1.heap N1.top.toNat f := by
    refine ⟨w.f_new.2.1, ?_, by rw [hN1f, hS1, kindByte_frame _ _ (by decide)]; decide⟩
    rw [← hN1]; exact (hXN.used hfU2).2.1
  have hcU1 : Used N1.heap N1.top.toNat c := by
    rw [← hN1]; exact used_set Sl (by rw [hSl]; exact (w.cells l w.l_cell).1.2.2.2) hcNw.2
  have hfSf : FixedSlot N1.heap N1.top.toNat Sf := by
    rw [hSf]
    exact FixedSlot.setC ((hX4.fixed f ⟨w.f_new.1, hfU1⟩).of_eq (hN1f.trans hS1))
      (anchored_used hX4.inv hcU1)
  have hX5 : XExt m0 M5 := by
    rw [← hM5]
    exact (hX4.write ⟨w.f_new.1, hfU1⟩ Sf (by rw [hSf]; exact NewKind.frame _ _) hfSf).upd
      _ _ _ _ _ _
  have htop5 : M5.top = N.top := by rw [← hM5, ← hN1]
  have hk5 : M5.k = ref f := by rw [← hM5, ← hN1]; exact hNk
  have hroom5 : room M5 = room M2 - 2 := by
    have e : room M5 = room N := by rw [← hM5, ← hN1]; rfl
    rw [e, hroomN]; rfl
  have hMt : M.top.toNat ≤ M5.top.toNat := by
    have h1 : M'.top.toNat ≤ M1.top.toNat := by
      rw [← hM1]; show M'.top.toNat ≤ A.top.toNat; rw [hAe]; exact allocSlot_top_le hM' _ _ _ _ _
    have h2 : M2.top.toNat ≤ N.top.toNat := hXN.top
    have h3 := hX12.top
    rw [htop5, ← htop']; omega
  have hNg : N.heap[g]! = ⟨mkKind K_CODE C_GDEF L, wx, M2.val, 0, 0⟩ := by
    rw [hheap, ite_eq_right hgc, ite_eq_left rfl]
  have hNc : N.heap[c]! = ⟨codeKind C_CHAIN, ref g, NONE, 0, 0⟩ := by rw [hheap, ite_eq_left rfl]
  have hcf : c ≠ f := (hgU2 f hfU2).2.symm
  have hgf : g ≠ f := (hgU2 f hfU2).1.symm
  have hcl : c ≠ l := (hgU2 l hl2.1).2.symm
  have hgl : g ≠ l := (hgU2 l hl2.1).1.symm
  have h5g : M5.heap[g]! = ⟨mkKind K_CODE C_GDEF L, wx, M2.val, 0, 0⟩ := by
    rw [hg5, ite_eq_right hgf, ite_eq_right hgl, hNg]
  have h5c : M5.heap[c]! = ⟨codeKind C_CHAIN, ref g, NONE, 0, 0⟩ := by
    rw [hg5, ite_eq_right hcf, ite_eq_right hcl, hNc]
  have h5l : M5.heap[l]! = Sl := by rw [hg5, ite_eq_right hlf, ite_eq_left rfl]
  have h5f : M5.heap[f]! = Sf := by rw [hg5, ite_eq_left rfl]
  -- the slots of `M2` other than the frame and the last cell keep their contents
  have hag52 : ∀ j, Used M2.heap M2.top.toNat j → j ≠ f → j ≠ l → M5.heap[j]! = M2.heap[j]! :=
    fun j hj h1 h2 => by rw [hg5, ite_eq_right h1, ite_eq_right h2, hNU j hj]
  have hag5 : ∀ j, Used M.heap M.top.toNat j → j ≠ f → j ≠ l → M5.heap[j]! = M.heap[j]! :=
    fun j hj h1 h2 => by rw [hag52 j (hU2 j hj h1).1 h1 h2, (hU2 j hj h1).2]
  have hds : ∀ t, t ≤ M.top.toNat → DataSame M.heap M5.heap t := fun t ht j hj hd => by
    obtain ⟨h1, h2⟩ := w.data hd
    exact hag5 j (hj.mono ht) h1 (fun e : j = l => h2 (e ▸ w.l_cell))
  have hds2 : DataSame M2.heap M5.heap m0.top.toNat := fun j hj hd => by
    have hjf : j ≠ f := fun e => not_data (Or.inr (by rw [e, hf2, hS1])) hd
    have hjl : j ≠ l := fun e => not_data (Or.inl (by
      rw [e, hl2.2]; exact (w.cells l w.l_cell).2)) hd
    exact hag52 j (hj.mono (le_trans hX1.top hX12.top)) hjf hjl
  have hUsed5 : ∀ j, Used M.heap M.top.toNat j → j ≠ f →
      (M5.heap[j]!).kind = (M.heap[j]!).kind ∧ (M5.heap[j]!).a = (M.heap[j]!).a ∧
        (j ≠ l → (M5.heap[j]!).b = (M.heap[j]!).b) := fun j hj hjf => by
    by_cases hjl : j = l
    · subst hjl; rw [h5l, hSl]; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
    · rw [hag5 j hj hjf hjl]; exact ⟨rfl, rfl, fun _ => rfl⟩
  have hnewC : ∀ x, Cw x → NewIn m0 M5 x ∧ (M5.heap[x]!).kind = codeKind C_CHAIN := fun x hx => by
    have hxf := hcN x hx
    have hk := (hUsed5 x (w.cells x hx).1.2 hxf).1
    exact ⟨(w.cells x hx).1.mono hMt (by rw [hk]), by rw [hk]; exact (w.cells x hx).2⟩
  have hcU2 : ¬ Used M2.heap M2.top.toNat c := fun h => (hgU2 c h).2 rfl
  have hgU2' : ¬ Used M2.heap M2.top.toNat g := fun h => (hgU2 g h).1 rfl
  have hcNew : NewIn m0 M5 c := ⟨fun h => hcU2 (hX2.used h),
    ⟨hcNw.2.1, by rw [htop5]; exact hcNw.2.2.1, by
      rw [h5c, kindByte_codeKind _ (by decide)]; decide⟩⟩
  have hgNew : NewIn m0 M5 g := ⟨fun h => hgU2' (hX2.used h),
    ⟨hgN.2.1, by rw [htop5]; exact hgN.2.2.1, by
      rw [h5g, kindByte_mkKind (by decide) (by decide)]; decide⟩⟩
  have hCwU : ∀ x, Cw x → Used M2.heap M2.top.toNat x := fun x hx => (hU2 x (w.cells x hx).1.2
    (hcN x hx)).1
  have hR' : R = after (fs ++ [.define x y]) (tops (more :: ls)) := by
    rw [hR]; exact tops_ok (by rw [top_define_ok]; simp [hkx', hey])
  have hl1 : Used M1.heap M1.top.toNat l := (hU1 l (hU' l (w.cells l w.l_cell).1.2 hlf)).1
  have hf1 : Used M1.heap M1.top.toNat f := (hU1 f hfU').1
  have hnf : ∀ i, NewIn M1 M2 i → i ≠ f ∧ i ≠ l := fun i hi =>
    ⟨fun e => hi.1 (e ▸ hf1), fun e => hi.1 (e ▸ hl1)⟩
  have hseg5 : Seg M5.heap m0.top.toNat (fun j => Cw j ∨ j = c)
      (fun i => NewIn m0 M5 i ∧ ¬ (Cw i ∨ i = c) ∧ i ≠ f) (ExpConst M5.heap m0.top.toNat) c0 l fs :=
    Seg.frame (fun _ h => Or.inl h) (w.rep hX5 hMt (fun i hi h1 h2 => hag5 i hi h2
      (fun e : i = l => h1 (e ▸ w.l_cell)))
      (fun i hi h1 h2 => ⟨fun h => h.elim h1 (fun e => hcU2 (e ▸ (hU2 i hi.2 h2).1)), h2⟩)
      (hds _ hX.top)) w.lb
      (fun x hx => hUsed5 x (w.cells x hx).1.2 (hcN x hx)) w.c0_cell w.seg
  have hc61 : c < 2 ^ 61 := by omega
  have hg61 : g < 2 ^ 61 := by omega
  have hTC : topChainFoot M5.heap (M5.heap[c0]!).b (fs ++ [.define x y]) =
      topChainFoot M.heap (M.heap[c0]!).b fs ++ codeFoot M2.heap M2.val y := by
    rw [Seg.foot_snoc (by rw [h5l, hSl]) hc61 hseg5,
      Seg.foot_frame w.lb (fun x hx => ⟨(hUsed5 x (w.cells x hx).1.2 (hcN x hx)).2.1,
        (hUsed5 x (w.cells x hx).1.2 (hcN x hx)).2.2⟩)
        (fun _ _ hr => hr.topFoot_same (fun i _ hi _ => hag5 i hi.1.2 hi.2.2
          (fun e => hi.2.1 (e ▸ w.l_cell))) (hds _ hX.top)) w.c0_cell w.seg, h5c]
    dsimp only
    rw [topFoot_define, fb_ref_eq _ hg61, h5g]
    dsimp only
    rw [hcode.codeFoot_same (fun i _ hi _ => hag52 i hi.2 (hnf i hi).1 (hnf i hi).2) hds2]
  have hW : WalkSt m0 C U M5 f c0 c (fun j => Cw j ∨ j = c) wm pw more ls (fs ++ [.define x y]) := by
    refine ⟨hX5, by rw [← hM5], hk5, by rw [h5f, hSf], ⟨w.f_new.1, ?_⟩, ?_, ?_, Or.inl w.c0_cell,
      Or.inr rfl, by rw [h5c], ?_, ?_, ?_, ?_, ⟨hdef, w.defs.2⟩, ?_, ?_, ?_⟩
    rotate_right
    · rw [hTC, hdm.footList_same (hds _ hX.top), w.stk.stkFoot_same (hds _ le_rfl) hX.top]
      obtain ⟨hn, hin⟩ := hl y hey hst2
      exact lits_def hXE hold hn fun j hj => by
        have := hin j hj
        change j ∈ footList M1.heap M1.x init at this
        rwa [hM1x, hfi] at this
    · exact ⟨w.f_new.2.1, by rw [htop5]; exact (hXN.used hfU2).2.1, by
        rw [h5f, hSf, kindByte_frame _ _ (by decide)]; decide⟩
    · rintro x (hx | rfl)
      · exact hnewC x hx
      · exact ⟨hcNew, by rw [h5c]⟩
    · rintro (h | h)
      · exact w.f_cell h
      · exact hcf h.symm
    · have hc0f := hcN c0 w.c0_cell
      by_cases hc0l : c0 = l
      · rw [hc0l, h5l, hSl, ← hc0l]; exact w.pend
      · rw [hag5 c0 (w.cells c0 w.c0_cell).1.2 hc0f hc0l]; exact w.pend
    · exact w.stk.same (hds _ le_rfl) hX.top hMt
    · exact hdm.same (hds _ hX.top)
    · refine Seg.snoc (by rw [h5l, hSl]) ⟨rfl, hcNw.2.1, Or.inr rfl, hc24, 0, by rw [h5c]; rfl⟩ ?_
        hseg5
      rw [h5c]
      refine .define ⟨rfl, hgN.2.1, ⟨hgNew, fun h => h.elim (fun h' => hgU2' (hCwU g h'))
        (fun e => hgc e), hgf⟩, hg24, L, by rw [h5g]⟩ (by
          rw [h5g]
          exact ((hsx.keep (Keep.refl (fun _ => none) _ _) hX.top).back hX).ext hX5 le_rfl) ?_
      rw [h5g]
      refine hcode.move (fun i hi => ⟨⟨fun hu => hi.1 (hX1.used hu), hi.2.1,
        by have := hi.2.2.1; have h2 : M2.top.toNat ≤ N.top.toNat := hXN.top; rw [htop5]; omega,
        by rw [hag52 i hi.2 (hnf i hi).1 (hnf i hi).2]; exact hi.2.2.2⟩,
        fun h => h.elim (fun h' => hi.1 ?_) (fun e => hcU2 (e ▸ hi.2)), (hnf i hi).1⟩)
        (fun i _ hi _ => hag52 i hi.2 (hnf i hi).1 (hnf i hi).2)
        (fun w' s' hs' => (((hs'.keep (Keep.refl (fun _ => none) _ _) hX12.top).back hX12).back
          hX1).ext hX5 le_rfl) hds2
      exact (hU1 i (hU' i (w.cells i h').1.2 (hcN i h'))).1
    · rw [hroom5]; unfold expCost at hroom2; omega
    · have := w.size; simp only [datumSize] at this ⊢; omega
  obtain ⟨n', m', hr', hregs, hend, hlit⟩ := ih M5 c _ wm _ hW hR'
  exact ⟨1 + n1 + 1 + n', m', (hrun1.trans hrun2).trans hr', hregs, hend, hlit⟩

/-! ## The walk -/

/-- From every state of the walk, the run reaches the end of the reference's result `R`. -/
theorem walk (hx : ∀ d, XSpec d) (names : Array UInt64) (src : LeanExe.Bytes) {m0 : Machine}
    {d0 : Datum} {w0 : UInt64} (hs : ExpStart t0 { m0 with x := w0, env := NONE } d0 []) (C : Nat)
    (R : Except SyntaxError (List TopForm)) :
    ∀ (k : Nat) (M : Machine) (f c0 l : Nat) (Cw : Nat → Prop) (wcur pw : UInt64) (cur : Datum)
      (ls : List Datum) (fs : List TopForm), datumSize cur + sizes ls ≤ k →
      WalkSt m0 C U M f c0 l Cw wcur pw cur ls fs → R = after fs (tops (cur :: ls)) →
      ∃ n m', ReachOff names src n M m' ∧ ExpRegs m0 m' ∧ TopEnd t0 m0 m' C R ∧
        TLits m' R U := by
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m0.top.toNat → kindByte (m0.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  intro k
  induction k with
  | zero => intro M f c0 l Cw wcur pw cur ls fs hk; have := datumSize_pos cur; omega
  | succ k ih =>
    intro M f c0 l Cw wcur pw cur ls fs hk w hR
    cases cur with
    | nil =>
      cases ls with
      | nil => exact walk_end w ht0 hns names src hR
      | cons l1 ls' =>
        obtain ⟨wcur', pw', w'⟩ := walk_pop w
        obtain ⟨n, m', hr, hregs, hend, hlit⟩ := ih _ f c0 l Cw wcur' pw' l1 ls' fs
          (by simp only [sizes, datumSize] at hk ⊢; omega) w'
          (by rw [hR]; simp only [tops, expandTops_nil]; rw [after_ok, List.append_nil])
        exact ⟨1 + n, m', (w.run names src).trans hr, hregs, hend, hlit⟩
    | pair e more =>
      have hd := w.defs.1
      simp only [Demos.Scheme.Semantics.allDefinitions, Bool.and_eq_true] at hd
      rcases elem_cases e with ⟨re, rfl⟩ | ⟨inner, rfl⟩ | ⟨-, -, h3⟩
      · exact walk_def hx names src hs w hR fun M' l' Cw' wcur' fs' w' hR' =>
          ih M' f c0 l' Cw' wcur' pw more ls fs'
            (by simp only [datumSize] at hk ⊢; omega) w' hR'
      · rcases walk_begin w ht0 hns with ⟨hsp, hlt⟩ | ⟨wcur', pw', w'⟩
        · exact ⟨1, _, w.run names src, hsp.regs, hsp.topEnd hlt, TLits.of_ne hsp.ne⟩
        · have hin : Demos.Scheme.Semantics.allDefinitions inner = true := by
            have := hd.1
            simp only [isDefinition, begin_beq_define, beq_self_eq_true, Bool.true_and,
              Bool.false_or] at this
            exact this
          obtain ⟨n, m', hr, hregs, hend, hlit⟩ := ih _ f c0 l Cw wcur' pw' inner (more :: ls) fs
            (by simp only [sizes, datumSize] at hk ⊢; omega) w'
            (by rw [hR]; simp only [tops, expandTops_pair, top_begin hin, cat_assoc])
          exact ⟨1 + n, m', (w.run names src).trans hr, hregs, hend, hlit⟩
      · rw [h3] at hd; exact absurd hd.1 (by decide)
    | _ =>
      have hd := w.defs.1
      simp [Demos.Scheme.Semantics.allDefinitions] at hd

/-- The start of the walk of a `begin` of definitions: the first cell of the chain and the frame
`X_TOPWALK`. -/
theorem walkStart (hx : ∀ d, XSpec d) (names : Array UInt64) (src : LeanExe.Bytes) {d : Datum}
    {w : UInt64} (hs : ExpStart t0 { m with x := w, env := NONE } d []) {rest : Datum}
    (hd : d = .pair (.sym (kw "begin")) rest)
    (hall : Demos.Scheme.Semantics.allDefinitions rest = true) {wr : UInt64}
    (hdr : DatumRep m.heap m.top.toNat wr rest)
    (hsub : List.Sublist (footList m.heap wr rest) (footList m.heap w d)) (hX : XExt m M)
    (hkM : M.k = m.k) (hkm : Anchored m.heap m.top.toNat m.k)
    (hroom : room m ≤ room M + datumSize rest) :
    ∃ n m', ReachOff names src n { pushFrame (node M C_CHAIN 0 NONE 0) X_TOPWALK wr
      (node M C_CHAIN 0 NONE 0).val (node M C_CHAIN 0 NONE 0).val with mode := TOPWALK } m' ∧
      ExpRegs m m' ∧ TopEnd t0 m m' (topCost d) (expandTop d) ∧
      TLits m' (expandTop d) (FootIn m.heap w d) := by
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  have hM := hX.inv
  have hsz : datumSize d = datumSize rest + 2 := by rw [hd]; simp only [datumSize]; omega
  have hdc : datumCost d = datumCost rest + 2 := by rw [hd]; simp only [datumCost]; omega
  have hlen : datumSize d < 2 ^ 24 := by have := hs.len; simpa using this
  have hR : expandTop d = after [] (tops [rest]) := by
    rw [hd, top_begin hall]; simp only [tops]
    rcases expandTops rest with _ | _ <;> simp [cat, after]
  obtain ⟨N0, hN0⟩ : ∃ N, N = node M C_CHAIN 0 NONE 0 := ⟨_, rfl⟩
  rw [← hN0]
  have hpe : pushFrame N0 X_TOPWALK wr N0.val N0.val =
      let A := allocSlot N0 (mkKind K_FRAME X_TOPWALK 0) N0.k wr N0.val N0.val
      { A with k := A.val } := rfl
  rw [hpe]
  simp only []
  generalize hA : allocSlot N0 (mkKind K_FRAME X_TOPWALK 0) N0.k wr N0.val N0.val = A
  have hMw : { { A with k := A.val } with mode := TOPWALK } =
      regs A A.x A.env A.val A.nargs TOPWALK A.val := rfl
  rw [hMw]
  have hfc0 : FixedSlot M.heap M.top.toNat ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ :=
    FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero
  by_cases hr : 2 ≤ room M
  swap
  · have hsp : Spent t0 m A := by
      rw [← hA, hN0]
      by_cases h0 : room M = 0
      · exact (Spent.of_full hX ht0 hns h0 _ _ _ _ _).alloc _ _ _ _ _
      · have hr0 : 0 < room M := by omega
        have hXN := hX.alloc hr0 (NewKind.code C_CHAIN) 0 NONE 0 0 hfc0
        have hrN : room (node M C_CHAIN 0 NONE 0) = 0 := by
          have := allocSlot_room hM hr0 (codeKind C_CHAIN) 0 NONE 0 0
          unfold node; omega
        exact Spent.of_full hXN ht0 hns hrN _ _ _ _ _
    have hsp' := (spOfSpent hsp).upd A.x A.env A.val A.nargs TOPWALK A.val
    refine ⟨0, _, .refl _, hsp'.regs, hsp'.topEnd ?_, TLits.of_ne hsp'.ne⟩
    unfold topCost expCost; omega
  have hr0 : 0 < room M := by omega
  have hXN : XExt m N0 := hN0 ▸ hX.alloc hr0 (NewKind.code C_CHAIN) 0 NONE 0 0 hfc0
  have hN0m := hXN.inv
  have hrN : room N0 = room M - 1 := by rw [hN0]; exact allocSlot_room hM hr0 _ _ _ _ _
  have hrN0 : 0 < room N0 := by omega
  have hc0 : N0.val = ref (Fresh M 0) := by rw [hN0]; exact allocSlot_val hM hr0 _ _ _ _ _
  have hgN : ∀ j, N0.heap[j]! = if j = Fresh M 0 then ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩
      else M.heap[j]! := fun j => by rw [hN0]; exact allocSlot_get hM hr0 _ _ _ _ _ j
  have hFN : Fresh N0 0 = Fresh M 1 := by rw [hN0]; exact allocSlot_fresh hM hr0 _ _ _ _ _ 0
  have hkN : N0.k = M.k := by rw [hN0]; unfold node; rw [allocSlot_ok hM hr0]
  generalize hc : Fresh M 0 = c0 at hc0 hgN
  generalize hf : Fresh M 1 = f at hFN
  have hgA : ∀ j, A.heap[j]! = if j = f then
      ⟨mkKind K_FRAME X_TOPWALK 0, m.k, wr, ref c0, ref c0⟩ else N0.heap[j]! := fun j => by
    rw [← hA, allocSlot_get hN0m hrN0, hFN, hkN, hkM, hc0]
  have hvA : A.val = ref f := by rw [← hA, allocSlot_val hN0m hrN0, hFN]
  have hroomA : room A = room M - 2 := by
    rw [← hA, allocSlot_room hN0m hrN0, hrN]; omega
  have hcU : Used N0.heap N0.top.toNat c0 := by
    rw [← hc, hN0]
    exact (allocSlot_used hM hr0 (kind := codeKind C_CHAIN)
      (by rw [kindByte_codeKind _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hfr :
      FixedSlot N0.heap N0.top.toNat ⟨mkKind K_FRAME X_TOPWALK 0, N0.k, wr, N0.val, N0.val⟩ :=
    FixedSlot.frame (by decide) (by rw [hkN, hkM]; exact hXN.anchored hkm)
      (hXN.anchored hdr.anchored) (by rw [hc0]; exact anchored_used hN0m hcU)
      (by rw [hc0]; exact anchored_used hN0m hcU)
  have hXA : XExt m A := hA ▸ hXN.alloc hrN0 (NewKind.frame X_TOPWALK 0) N0.k wr N0.val N0.val hfr
  have hX5 := hXA.upd A.x A.env A.val A.nargs TOPWALK A.val
  have hfU : Used A.heap A.top.toNat f := by
    rw [← hA, ← hFN]
    exact (allocSlot_used hN0m hrN0 (kind := mkKind K_FRAME X_TOPWALK 0)
      (by rw [kindByte_frame _ _ (by decide)]; decide) _ _ _ _ _).mpr (Or.inr rfl)
  have hfc : f ≠ c0 := fun e => fresh_not_used hN0m 0 (by rw [hFN, e]; exact hcU)
  have hcA : A.heap[c0]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [hgA, ite_eq_right (Ne.symm hfc), hgN, ite_eq_left rfl]
  have hfA : A.heap[f]! = ⟨mkKind K_FRAME X_TOPWALK 0, m.k, wr, ref c0, ref c0⟩ := by
    rw [hgA, ite_eq_left rfl]
  have hcUA : Used A.heap A.top.toNat c0 := (hA ▸ (XExt.refl hN0m hXN.live).alloc hrN0
    (NewKind.frame X_TOPWALK 0) N0.k wr N0.val N0.val hfr).used hcU
  have hcN : NewIn m (regs A A.x A.env A.val A.nargs TOPWALK A.val) c0 :=
    ⟨fun h => fresh_not_used hM 0 (by rw [hc]; exact hX.used h), hcUA⟩
  have hfN : NewIn m (regs A A.x A.env A.val A.nargs TOPWALK A.val) f :=
    ⟨fun h => fresh_not_used hN0m 0 (by rw [hFN]; exact hXN.used h), hfU⟩
  have hW : WalkSt m (topCost d) (FootIn m.heap w d)
      (regs A A.x A.env A.val A.nargs TOPWALK A.val) f c0 c0 (fun j => j = c0) wr 0 rest [] [] := by
    refine ⟨hX5, rfl, hvA, hfA, hfN, ?_, hfc, rfl, rfl, by rw [hcA], by rw [hcA], .nil, ?_, .last,
      ⟨hall, rfl⟩, ?_, ?_, ?_⟩
    rotate_right
    · have hf : footList (regs A A.x A.env A.val A.nargs TOPWALK A.val).heap wr rest =
          footList m.heap wr rest := hdr.footList_ext hX5 le_rfl
      show (([] : List Nat) ++ (footList _ wr rest ++ [])).Nodup ∧
        ∀ j ∈ ([] : List Nat) ++ (footList _ wr rest ++ []), FootIn m.heap w d j
      rw [List.nil_append, List.append_nil, hf]
      exact ⟨hsub.nodup hs.tree, fun j hj => hsub.subset hj⟩
    · rintro x rfl; exact ⟨hcN, by rw [hcA]⟩
    · exact hdr.ext hX5 le_rfl
    · show room m + 32 * (datumCost rest + 0) ≤ room A + _
      rw [hroomA]; unfold topCost expCost; rw [hdc, hsz]; omega
    · show datumSize rest + 0 < _; omega
  exact walk hx names src hs (topCost d) (expandTop d) _ _ f c0 c0 _ wr 0 rest [] [] le_rfl hW hR

end XTop

open XTop in
/-- The top level of part R2 from the statement of every datum: `topExpand` meets `expandTop`. -/
theorem topSpec_of (hx : ∀ d, XSpec d) : TopSpec := by
  intro names src t0 d m w hs hk
  have hm : Inv m := hs.inv.of_eq rfl rfl rfl rfl rfl rfl
  have hl : m.status = 0 := hs.live
  have ht0 := hs.t0_pos
  have hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL := hs.noSyms
  have hd : DatumRep m.heap m.top.toNat w d := hs.data
  have hkw := kwOf_datum hd
  have hX0 := XExt.refl hm hl
  have hkm := anchored_k hm hk
  have hexpr : (∀ rest, d ≠ .pair (.sym (kw "define")) rest) →
      (∀ rest, d = .pair (.sym (kw "begin")) rest →
        Demos.Scheme.Semantics.allDefinitions rest = false) →
      kwOf d ≠ KW_DEFINE → kwOf d ≠ KW_BEGIN →
      ∃ n m', ReachOff names src n (topExpand m w) m' ∧ ExpRegs m m' ∧
        TopEnd t0 m m' (topCost d) (expandTop d) ∧ TLits m' (expandTop d) (FootIn m.heap w d) :=
    fun h1 h2 h3 h4 => by
    rw [topExpand_expr hkw h3 h4, top_expr h1 h2]
    exact exprPath hx names src hs hX0 rfl hkm (by omega)
  by_cases hp : ∃ s rest, d = .pair (.sym s) rest
  swap
  · have h0 : kwOf d = 0 := by
      unfold kwOf; split
      · next s b => exact absurd ⟨s, b, rfl⟩ hp
      · rfl
    exact hexpr (fun r e => hp ⟨_, r, e⟩) (fun r e => absurd ⟨_, r, e⟩ hp)
      (by rw [h0]; decide) (by rw [h0]; decide)
  obtain ⟨s, rest, rfl⟩ := hp
  obtain ⟨i0, n0, ho, hk0, hds, hdr⟩ := hd.pair_inv
  have hpw : isPair m.heap w = true := by rw [isPair_datum hd]; rfl
  have hrest : (if isPair m.heap w = true then fb m.heap w else NONE) = (m.heap[i0]!).b := by
    rw [hpw, ite_eq_left rfl, ho.1, fb_at _ ho.lt]
  have hsl : slotAt m.heap w = m.heap[i0]! := by rw [ho.1, slotAt_ref _ ho.lt]
  have hwr : fb m.heap w = (m.heap[i0]!).b := by rw [ho.1, fb_at _ ho.lt]
  by_cases e1 : s = kw "define"
  · subst e1
    have hkw' : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) =
        KW_DEFINE := by rw [hkw]; exact kwCode_define
    rcases defShape hdr with ⟨x, e, rfl, hsh, hsx, hde⟩ | ⟨⟨a, b, c, rfl⟩, hsh, hso⟩ |
        ⟨h1, h2, hsh, hso⟩
    · rw [topExpand_shaped hkw' hrest hsl hsh, hsx.keywordOf]
      by_cases hkx : isKeyword x = true
      · have hne : (kwCode x != 0) = true := by simp [kwCode_keyword hkx]
        rw [ite_eq_left hne]
        have hR : expandTop (.pair (.sym (kw "define")) (.pair (.sym x) (.pair e .nil))) =
            .error (.keyword x) := by rw [top_define_ok]; simp [hkx]
        obtain ⟨hregs, hend⟩ := endSyntax (cost := topCost _) (R := expandTop _) ht0 hns hX0
          M_KEYWORD (kwCode x) (by decide) (err := .keyword x) ⟨rfl, rfl⟩ hR (Nat.le_add_right _ _)
        exact ⟨0, _, .refl _, hregs, hend, TLits.of_err hR⟩
      · have hkx' : isKeyword x = false := by simpa using hkx
        have hz : (kwCode x != 0) = false := by simp [(kwCode_eq_zero x).mpr hkx']
        rw [ite_eq_right (by rw [hz]; decide)]
        have h1 := footList_cdr_sublist m.heap w (.sym (kw "define")) (.pair (.sym x) (.pair e .nil))
        rw [hwr] at h1
        exact defPath hx names src hs hk rfl hkx' (countOf_lt _) hsx hde
          (((footList_car_sublist _ _ e .nil).trans (footList_cdr_sublist _ _ (.sym x) _)).trans h1)
    · rw [topExpand_short hkw' hrest hsh hso]
      obtain ⟨hregs, hend⟩ := endSyntax (cost := topCost _) (R := expandTop _) ht0 hns hX0
        M_UNSUPPORTED KW_DEFINE (by decide) (err := .unsupported (kw "define"))
        ⟨rfl, kwCode_define.symm⟩ (top_define_short a b c) (Nat.le_add_right _ _)
      exact ⟨0, _, .refl _, hregs, hend, TLits.of_err (top_define_short a b c)⟩
    · rw [topExpand_bad hkw' hrest hsh hso]
      obtain ⟨hregs, hend⟩ := endSyntax (cost := topCost _) (R := expandTop _) ht0 hns hX0
        M_BADFORM KW_DEFINE (by decide) (err := .badForm (kw "define"))
        ⟨rfl, kwCode_define.symm⟩ (top_define_bad h1 h2) (Nat.le_add_right _ _)
      exact ⟨0, _, .refl _, hregs, hend, TLits.of_err (top_define_bad h1 h2)⟩
  by_cases e2 : s = kw "begin"
  swap
  · have h3 := kwCode_eq_define s
    have h4 := kwCode_eq_begin s
    simp only [e1, e2, decide_false, beq_eq_false_iff_ne] at h3 h4
    exact hexpr (fun r e => e1 (by injection e with h; injection h))
      (fun r e => absurd (by injection e with h; injection h) e2) h3 h4
  subst e2
  have hkw' : (if isPair m.heap w = true then keywordOf m.heap (fa m.heap w) else 0) =
      KW_BEGIN := by rw [hkw]; exact kwCode_begin
  rw [topExpand_begin hkw' hrest]
  have hfuel : (footList m.heap (m.heap[i0]!).b rest).length < m.cap.toNat := by
    have hle := nodup_length_le (l := footList m.heap w (.pair (.sym (kw "begin")) rest)) hs.tree
      (fun j hj => let hu := (hd.foot_used j hj).1; ⟨hu.1, hu.2.1⟩)
    have h0 : footList m.heap (m.heap[i0]!).a (.sym (kw "begin")) = [] := rfl
    rw [ho.1, footList_pair_ref _ ho.lt, h0] at hle
    simp only [List.length_cons, List.nil_append] at hle
    have htl : m.top.toNat ≤ max m.cap.toNat 1 := hm.top_le
    rw [Nat.max_def] at htl
    split at htl <;> omega
  have hsubR : List.Sublist (footList m.heap (m.heap[i0]!).b rest)
      (footList m.heap w (.pair (.sym (kw "begin")) rest)) := by
    rw [← hwr]; exact footList_cdr_sublist _ _ _ _
  rcases ad_spec hm hl ht0 hns hdr hfuel with ⟨hXa, hra, hka, hba⟩ | ⟨hsp, hra, hba⟩
  · by_cases hall : Demos.Scheme.Semantics.allDefinitions rest = true
    · rw [hba, hall, ite_eq_left rfl]
      exact walkStart hx names src hs rfl hall hdr hsubR hXa hka hkm hra
    · have hall' : Demos.Scheme.Semantics.allDefinitions rest = false := by simpa using hall
      rw [hba, hall', ite_eq_right (by decide)]
      rw [top_expr (fun r e => begin_ne_define (by injection e with h; injection h))
        (fun r e => by injection e with _ h; rw [← h]; exact hall')]
      exact exprPath hx names src hs hXa hka hkm (by simp only [datumSize]; omega)
  · rw [hba, ite_eq_right (by decide), pushFrame_eq]
    simp only []
    generalize hA : allocSlot (allDefinitions m (m.heap[i0]!).b).1 (mkKind K_FRAME X_TOPONE 0)
      (allDefinitions m (m.heap[i0]!).b).1.k 0 0 0 = A
    have hsp' := (hA ▸ hsp.alloc (NewKind.frame X_TOPONE 0) _ 0 0 0).upd w NONE A.val A.nargs
      EXPAND A.val
    refine ⟨0, _, .refl _, ?_, ?_, TLits.of_ne hsp'.ne⟩
    · show ExpRegs m (regs A w NONE A.val A.nargs EXPAND A.val)
      exact hsp'.regs
    · show TopEnd t0 m (regs A w NONE A.val A.nargs EXPAND A.val) _ _
      refine hsp'.topEnd ?_
      unfold topCost expCost; simp only [datumSize] at hra ⊢; omega

end Demos.Scheme.Refinement
