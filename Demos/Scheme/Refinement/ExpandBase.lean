module

public import Demos.Scheme.Refinement.ExpandSpec

@[expose] public section

/-! The cases of part R2 that end in one step: an atom or a string becomes a constant node, an
identifier becomes a variable node at its lexical address or its symbol, and a keyword, the empty
combination, and a vector are syntax errors.  `expEnd_node` and `expEnd_error` state the end of
an expansion whose last step allocates one node or signals an error, for reuse by the other
cases. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Fixed slots -/

/-- The slot `s` is fixed below `t` (`SlotFixed`, for a slot given by its contents): its kind is
`FixedKind`, and its traced fields but a symbol's value refer to slots in use. -/
def FixedSlot (h : Array Slot) (t : Nat) (s : Slot) : Prop :=
  FixedKind s.kind ∧
    ∀ f, Traced s.kind f → ¬ (kindByte s.kind = K_SYMBOL ∧ f = 1) → Anchored h t (s.field f)

theorem Anchored.mono {h h' : Array Slot} {t t' : Nat} (hU : ∀ j, Used h t j → Used h' t' j)
    {w : UInt64} (hw : Anchored h t w) : Anchored h' t' w :=
  fun j h1 h2 e => hU j (hw j h1 h2 e)

theorem Anchored.of_tag {h : Array Slot} {t : Nat} {w : UInt64} (hw : w &&& 7 ≠ 1) :
    Anchored h t w :=
  fun _ _ h2 e => absurd e (ne_ref_of_tag hw h2)

theorem Anchored.none {h : Array Slot} {t : Nat} : Anchored h t NONE :=
  fun _ h1 h2 e => absurd e.symm (ref_ne_none h1 h2)

theorem Anchored.zero {h : Array Slot} {t : Nat} : Anchored h t 0 := Anchored.of_tag (by decide)

theorem anchored_ref {h : Array Slot} {t j : Nat} (hu : Used h t j) (hj : j < 2 ^ 61) :
    Anchored h t (ref j) := fun _ _ h2 e => by
  rw [(ref_inj hj h2).mp e] at hu; exact hu

theorem Anchored.obj {h : Array Slot} {t : Nat} {w : UInt64} {i : Nat} (ho : Obj t w i)
    (hk : kindByte (h[i]!).kind ≠ 0) : Anchored h t w := by
  rw [ho.1]; exact anchored_ref (ho.used hk) (by have := ho.2.2.2; omega)

theorem DatumRep.anchored {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) : Anchored h t w := by
  cases hd with
  | bool b => exact Anchored.of_tag (by rw [tag_boolV]; decide)
  | int _ _ => exact Anchored.of_tag (by rw [tag_fixWord]; decide)
  | char _ => exact Anchored.of_tag (by rw [tag_charWord]; decide)
  | nil => exact Anchored.of_tag (by decide)
  | sym hs =>
    obtain ⟨i, hi⟩ := hs
    exact Anchored.obj hi.1 (by rw [hi.2.1.kindByte]; decide)
  | str hs _ => exact Anchored.obj hs.1 (by rw [hs.2.1]; decide)
  | pair ho hk _ _ => exact Anchored.obj ho (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)
  | vec hv _ => exact Anchored.obj hv.1 (by rw [hv.2.1]; decide)

theorem SymObj.anchored {h : Array Slot} {t : Nat} {w : UInt64} {s : Sym} (hs : SymObj h t w s) :
    Anchored h t w :=
  let ⟨_, hi⟩ := hs; Anchored.obj hi.1 (by rw [hi.2.1.kindByte]; decide)

theorem ScopeRep.anchored {h : Array Slot} {t : Nat} {w : UInt64} {σ : List Var}
    (hs : ScopeRep h t w σ) : Anchored h t w := by
  cases hs with
  | nil => exact Anchored.none
  | cons ho hk _ _ => exact Anchored.obj ho (by rw [hk, kindByte_frame _ _ (by decide)]; decide)

/-- A kind word that no store write changes: a code node, a frame, or an immutable pair. -/
theorem FixedKind.of_kindByte {kind : UInt64}
    (hk : kindByte kind = K_CODE ∨ kindByte kind = K_FRAME ∨
      (kindByte kind = K_PAIR ∧ kind &&& MUTABLE = 0)) : FixedKind kind := by
  intro f hf
  unfold storeField at hf
  have c1 : (K_CODE == K_PAIR) = false := by decide
  have c2 : (K_CODE == K_CELL) = false := by decide
  have c3 : (K_CODE == K_SYMBOL) = false := by decide
  have c4 : (K_CODE == K_CHUNK) = false := by decide
  have f1 : (K_FRAME == K_PAIR) = false := by decide
  have f2 : (K_FRAME == K_CELL) = false := by decide
  have f3 : (K_FRAME == K_SYMBOL) = false := by decide
  have f4 : (K_FRAME == K_CHUNK) = false := by decide
  have p2 : (K_PAIR == K_CELL) = false := by decide
  have p3 : (K_PAIR == K_SYMBOL) = false := by decide
  have p4 : (K_PAIR == K_CHUNK) = false := by decide
  rcases hk with hk | hk | ⟨hk, hm⟩ <;> rw [hk] at hf
  · simp only [c1, c2, c3, c4, Bool.false_and, Bool.or_false, Bool.false_eq_true] at hf
  · simp only [f1, f2, f3, f4, Bool.false_and, Bool.or_false, Bool.false_eq_true] at hf
  · simp only [hm, p2, p3, p4, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_eq_true] at hf

theorem FixedKind.code (sub : UInt64) (hs : sub < 65536 := by decide) : FixedKind (codeKind sub) :=
  FixedKind.of_kindByte (Or.inl (kindByte_codeKind sub hs))

theorem FixedKind.codeAt (sub l : UInt64) (hs : sub < 65536 := by decide) :
    FixedKind (mkKind K_CODE sub l) :=
  FixedKind.of_kindByte (Or.inl (kindByte_mkKind (by decide) hs))

theorem FixedKind.frame (sub n : UInt64) (hs : sub < 65536 := by decide) :
    FixedKind (mkKind K_FRAME sub n) :=
  FixedKind.of_kindByte (Or.inr (Or.inl (kindByte_frame sub n hs)))

theorem FixedKind.pair (n : UInt64) : FixedKind (mkKind K_PAIR 0 n) :=
  FixedKind.of_kindByte (Or.inr (Or.inr ⟨kindByte_mkKind (by decide) (by decide),
    mkKind_and_mutable (by decide) (by decide)⟩))

/-- A slot whose traced fields refer to slots in use. -/
theorem FixedSlot.mk' {h : Array Slot} {t : Nat} {kind a b c d : UInt64} (hk : FixedKind kind)
    (ha : Traced kind 0 → Anchored h t a) (hb : Traced kind 1 → Anchored h t b)
    (hc : Traced kind 2 → Anchored h t c) (hd : Traced kind 3 → Anchored h t d) :
    FixedSlot h t ⟨kind, a, b, c, d⟩ :=
  ⟨hk, fun f hf _ => match f with
    | 0 => ha hf
    | 1 => hb hf
    | 2 => hc hf
    | 3 => hd hf⟩

/-- A slot whose fields refer to slots in use. -/
theorem FixedSlot.all {h : Array Slot} {t : Nat} {kind a b c d : UInt64} (hk : FixedKind kind)
    (ha : Anchored h t a) (hb : Anchored h t b) (hc : Anchored h t c) (hd : Anchored h t d) :
    FixedSlot h t ⟨kind, a, b, c, d⟩ :=
  FixedSlot.mk' hk (fun _ => ha) (fun _ => hb) (fun _ => hc) (fun _ => hd)

theorem FixedSlot.mono {h h' : Array Slot} {t t' : Nat} (hU : ∀ j, Used h t j → Used h' t' j)
    {s : Slot} (hs : FixedSlot h t s) : FixedSlot h' t' s :=
  ⟨hs.1, fun f h1 h2 => (hs.2 f h1 h2).mono hU⟩

theorem SlotFixed.mono {h h' : Array Slot} {t t' : Nat} (hU : ∀ j, Used h t j → Used h' t' j)
    {i : Nat} (he : h'[i]! = h[i]!) (hs : SlotFixed h t i) : SlotFixed h' t' i := by
  show FixedSlot h' t' h'[i]!
  rw [he]; exact FixedSlot.mono hU hs

theorem SlotFixed.of_eq {h : Array Slot} {t i : Nat} {s : Slot} (hs : SlotFixed h t i)
    (he : h[i]! = s) : FixedSlot h t s := he ▸ hs

theorem FixedSlot.setA {h : Array Slot} {t : Nat} {s : Slot} (hs : FixedSlot h t s) {w : UInt64}
    (hw : Anchored h t w) : FixedSlot h t ⟨s.kind, w, s.b, s.c, s.d⟩ :=
  ⟨hs.1, fun f hf hn => match f with
    | 0 => hw
    | 1 => hs.2 1 hf hn
    | 2 => hs.2 2 hf hn
    | 3 => hs.2 3 hf hn⟩

theorem FixedSlot.setB {h : Array Slot} {t : Nat} {s : Slot} (hs : FixedSlot h t s) {w : UInt64}
    (hw : Anchored h t w) : FixedSlot h t ⟨s.kind, s.a, w, s.c, s.d⟩ :=
  ⟨hs.1, fun f hf hn => match f with
    | 0 => hs.2 0 hf hn
    | 1 => hw
    | 2 => hs.2 2 hf hn
    | 3 => hs.2 3 hf hn⟩

theorem FixedSlot.setC {h : Array Slot} {t : Nat} {s : Slot} (hs : FixedSlot h t s) {w : UInt64}
    (hw : Anchored h t w) : FixedSlot h t ⟨s.kind, s.a, s.b, w, s.d⟩ :=
  ⟨hs.1, fun f hf hn => match f with
    | 0 => hs.2 0 hf hn
    | 1 => hs.2 1 hf hn
    | 2 => hw
    | 3 => hs.2 3 hf hn⟩

theorem FixedSlot.setD {h : Array Slot} {t : Nat} {s : Slot} (hs : FixedSlot h t s) {w : UInt64}
    (hw : Anchored h t w) : FixedSlot h t ⟨s.kind, s.a, s.b, s.c, w⟩ :=
  ⟨hs.1, fun f hf hn => match f with
    | 0 => hs.2 0 hf hn
    | 1 => hs.2 1 hf hn
    | 2 => hs.2 2 hf hn
    | 3 => hw⟩

/-- The word of code refers to its root node. -/
theorem CodeRep.anchored {h h' : Array Slot} {t t' : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h t N K σ w e) (hN : ∀ i, N i → Used h' t' i) : Anchored h' t' w := by
  have : ∃ i sub, CodeAt h N w i sub := by cases hc <;> exact ⟨_, _, by assumption⟩
  obtain ⟨i, sub, hat⟩ := this
  rw [hat.1]; exact anchored_ref (hN i hat.2.2.1) (by have := hat.2.2.2.1; omega)

/-- The word of a chain refers to its first cell, or to no slot. -/
theorem ChainRep.anchored {h h' : Array Slot} {t t' : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : ChainRep h t N K σ w es) (hN : ∀ i, N i → Used h' t' i) : Anchored h' t' w := by
  cases hc with
  | nil => exact Anchored.none
  | cons hat _ _ => rw [hat.1]; exact anchored_ref (hN _ hat.2.2.1) (by have := hat.2.2.2.1; omega)

/-- A code node whose fields refer to slots in use. -/
theorem FixedSlot.code {h : Array Slot} {t : Nat} {sub n a b c : UInt64} (hs : sub < 65536)
    (ha : Anchored h t a) (hb : Anchored h t b) (hc : Anchored h t c) :
    FixedSlot h t ⟨mkKind K_CODE sub n, a, b, c, 0⟩ :=
  FixedSlot.all (FixedKind.codeAt sub n hs) ha hb hc Anchored.zero

/-- A frame whose fields refer to slots in use. -/
theorem FixedSlot.frame {h : Array Slot} {t : Nat} {sub n a b c d : UInt64} (hs : sub < 65536)
    (ha : Anchored h t a) (hb : Anchored h t b) (hc : Anchored h t c) (hd : Anchored h t d) :
    FixedSlot h t ⟨mkKind K_FRAME sub n, a, b, c, d⟩ :=
  FixedSlot.all (FixedKind.frame sub n hs) ha hb hc hd

/-- The traced fields of the kind word `mkKind k s n` do not depend on the count `n`. -/
theorem traced_count {k s n : UInt64} {f : Fin 4} (hk : k < 256) (hs : s < 256) :
    Traced (mkKind k s n) f ↔ Traced (mkKind k s 0) f := by
  have hs' : s < 65536 := by have : s.toNat < 256 := hs; show s.toNat < 65536; omega
  have hk' : k < 65536 := by have : k.toNat < 256 := hk; show k.toNat < 65536; omega
  unfold Traced
  have e : tracedFields (mkKind k s n) = tracedFields (mkKind k s 0) := by
    simp only [tracedFields, kindByte_mkKind hk hs', subOf_mkKind hk' hs]
  rw [e]

/-- A slot with another kind word, which no store write changes and which traces no more fields,
and the same fields. -/
theorem FixedSlot.rekind {h : Array Slot} {t : Nat} {K K' a b c d : UInt64}
    (hfk : FixedKind K') (htr : ∀ f, Traced K' f → Traced K f) (hsym : kindByte K ≠ K_SYMBOL)
    (hf : FixedSlot h t ⟨K, a, b, c, d⟩) : FixedSlot h t ⟨K', a, b, c, d⟩ :=
  ⟨hfk, fun f hf' _ => match f with
    | 0 => hf.2 0 (htr 0 hf') (fun h' => hsym h'.1)
    | 1 => hf.2 1 (htr 1 hf') (fun h' => hsym h'.1)
    | 2 => hf.2 2 (htr 2 hf') (fun h' => hsym h'.1)
    | 3 => hf.2 3 (htr 3 hf') (fun h' => hsym h'.1)⟩

/-- A slot with another count in its kind word and the same fields. -/
theorem FixedSlot.recount {h : Array Slot} {t : Nat} {k sub n n' a b c d : UInt64} (hk : k < 256)
    (hs : sub < 256) (hsym : k ≠ K_SYMBOL) (hfk : FixedKind (mkKind k sub n'))
    (hf : FixedSlot h t ⟨mkKind k sub n, a, b, c, d⟩) :
    FixedSlot h t ⟨mkKind k sub n', a, b, c, d⟩ := by
  have hs' : sub < 65536 := by have : sub.toNat < 256 := hs; show sub.toNat < 65536; omega
  exact FixedSlot.rekind hfk (fun f h' => (traced_count hk hs).mpr ((traced_count hk hs).mp h'))
    (by rw [kindByte_mkKind hk hs']; exact hsym) hf

/-! ## Ends of one step -/

theorem fail_eq {m : Machine} (h : m.status = 0) (st d : UInt64) :
    fail m st d = { m with status := st, detail := d, mode := DONE } := fail_of_zero h st d

/-- The kind byte of a slot that links to no chunk: no string, vector, or chunk. -/
abbrev NoLink (kb : UInt64) : Prop := kb ≠ K_STRING ∧ kb ≠ K_VECTOR ∧ kb ≠ K_CHUNK

/-- No slot is in use in `m'` and not in `m` when the two have one arena and one index. -/
theorem not_newIn {m m' : Machine} (h1 : m'.heap = m.heap) (h2 : m'.top = m.top) (i : Nat) :
    ¬ NewIn m m' i := by
  rintro ⟨hn, hu⟩; rw [h1, h2] at hu; exact hn hu

/-- The machine after a syntax error from a machine whose status is 0: in mode 2 the error's
record for the preparation, and in the other modes the outcome. -/
theorem syntaxError_eq {m : Machine} (hl : m.status = 0) (entry detail : UInt64) :
    syntaxError m entry detail =
      if m.runMode = 2 then { m with val := S_SYNTAX + entry, detail := detail, mode := PREPERR }
      else { m with status := S_SYNTAX + entry, detail := detail, mode := DONE } := by
  unfold syntaxError
  by_cases h : m.runMode = 2
  · rw [ite_eq_left (by simp [h, hl]), ite_eq_left h]
  · rw [ite_eq_right (by simp [h]), ite_eq_right h]
    exact fail_eq hl _ _

/-- A syntax error from a machine whose status is 0 changes only `val`, `status`, `detail`, and
`mode`, and ends the expansion there (`SynEnd`). -/
theorem syntaxError_end {m : Machine} {err : SyntaxError} (hl : m.status = 0)
    (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr m.heap m.top.toNat (S_SYNTAX + entry) detail err) :
    ∃ v st md, syntaxError m entry detail =
        { m with val := v, status := st, detail := detail, mode := md } ∧
      SynEnd (syntaxError m entry detail) err := by
  rw [syntaxError_eq hl]
  by_cases h : m.runMode = 2
  · rw [ite_eq_left h]
    exact ⟨_, _, _, rfl, Or.inr ⟨h, hl, rfl, he⟩⟩
  · rw [ite_eq_right h]
    exact ⟨_, _, _, rfl, Or.inl ⟨h, hne, he⟩⟩

/-- An expansion that ends with a syntax error and changes nothing else. -/
theorem expEnd_error {t0 : Nat} {m : Machine} {σ : List Var} {cost : Nat} {err : SyntaxError}
    (hs : ExpStart t0 m d σ) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr m.heap m.top.toNat (S_SYNTAX + entry) detail err) :
    ExpEnd t0 m (syntaxError m entry detail) σ cost (.error err) := by
  obtain ⟨v, st, md, e, hend⟩ := syntaxError_end hs.live entry detail hne he
  rw [e] at hend ⊢
  exact ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, rfl, le_rfl, hs.noSyms,
    fun i hi => absurd hi (not_newIn rfl rfl i),
    Or.inr (Or.inr ⟨err, rfl, Nat.le_add_right _ _, fun _ _ => rfl,
      fun i hi => absurd hi (not_newIn rfl rfl i), hend⟩)⟩

/-- An expansion whose one step allocates the node of the code, a fixed slot, and returns it. -/
theorem expEnd_node {t0 : Nat} {m : Machine} {σ : List Var} {cost : Nat} {e : Expr}
    (hs : ExpStart t0 m d σ) (sub a b c : UInt64) (hsub : sub < 65536) (hcost : 1 ≤ cost)
    (hfix : FixedSlot m.heap m.top.toNat ⟨codeKind sub, a, b, c, 0⟩)
    (hc : 0 < room m → CodeRep (node m sub a b c).heap m.top.toNat (NewIn m (node m sub a b c))
      (ExpConst (node m sub a b c).heap m.top.toNat) σ (ref (Fresh m 0)) e) :
    ExpEnd t0 m (expanded (node m sub a b c) (node m sub a b c).val) σ cost (.ok e) := by
  have hm := hs.inv
  by_cases h : 0 < room m
  · obtain ⟨hinv, hval, hslot, hother, htop, habove, hnew, hroom, _⟩ := node_end hm h sub a b c hsub
    have hcode := hc h
    have hn : expanded (node m sub a b c) (node m sub a b c).val =
        { node m sub a b c with mode := EXPANDED } := by
      show { node m sub a b c with val := (node m sub a b c).val, mode := EXPANDED } = _
      rfl
    have hnode : node m sub a b c =
        { m with heap := (node m sub a b c).heap, top := (node m sub a b c).top,
                 val := (node m sub a b c).val, free := (node m sub a b c).free,
                 nfree := (node m sub a b c).nfree } := by
      unfold node; rw [allocSlot_ok hm h]
    have hkb : kindByte (codeKind sub) = K_CODE := kindByte_codeKind sub hsub
    rw [hn]
    refine ⟨hinv.of_eq rfl rfl rfl rfl rfl rfl, ?_, htop, ?_, ?_, ?_⟩
    · show { node m sub a b c with mode := EXPANDED } = _
      rw [hnode]
    · intro i hi hi'
      show kindByte ((node m sub a b c).heap[i]!).kind ≠ K_SYMBOL
      change i < (node m sub a b c).top.toNat at hi'
      by_cases e : i = Fresh m 0
      · subst e; rw [hslot]; show kindByte (codeKind sub) ≠ _
        rw [hkb]; decide
      · rw [hother i e]
        by_cases hlt : i < m.top.toNat
        · exact hs.noSyms i hi hlt
        · exact absurd (habove i (by omega) hi') e
    · intro i hi
      have e : i = Fresh m 0 := (hnew i).mp hi
      show kindByte ((node m sub a b c).heap[i]!).kind ≠ K_SYMBOL ∧
        NoLink (kindByte ((node m sub a b c).heap[i]!).kind)
      rw [e, hslot]; show kindByte (codeKind sub) ≠ _ ∧ NoLink (kindByte (codeKind sub))
      rw [hkb]; decide
    · refine Or.inr (Or.inl ⟨e, rfl, ?_, rfl, ?_, ?_, fun i hi => hother i ?_, fun i hi => ?_, ?_⟩)
      · show (node m sub a b c).status = 0
        rw [hnode]; exact hs.live
      · show (node m sub a b c).k = m.k
        rw [hnode]
      · show room m ≤ room (node m sub a b c) + cost
        rw [hroom]; omega
      · rintro rfl; exact fresh_not_used hm 0 hi
      · rw [(hnew i).mp hi]
        show FixedSlot (node m sub a b c).heap (node m sub a b c).top.toNat
          (node m sub a b c).heap[Fresh m 0]!
        rw [hslot]
        refine hfix.mono fun j hj => ⟨hj.1, by have := hj.2.1; omega, ?_⟩
        rw [hother j fun e => fresh_not_used hm 0 (e ▸ hj)]; exact hj.2.2
      · show CodeRep (node m sub a b c).heap _ (NewIn m (node m sub a b c)) _ σ
          (node m sub a b c).val e
        rw [hval]; exact hcode
  · have h0 : room m = 0 := by omega
    have hn : node m sub a b c = { m with status := S_SPACE, detail := 0, mode := DONE } := by
      unfold node; rw [allocSlot_full hm h0, fail_eq hs.live]
    have hn' : expanded (node m sub a b c) (node m sub a b c).val =
        { m with status := S_SPACE, detail := 0, mode := EXPANDED, val := m.val } := by
      rw [hn]; rfl
    rw [hn']
    refine ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, rfl, le_rfl, hs.noSyms,
      fun i hi => absurd hi (not_newIn rfl rfl i), Or.inl ⟨rfl, ?_⟩⟩
    omega

/-- The node at the slot of the next allocation is a code node that the allocation put in use. -/
theorem node_at {m M : Machine} (hm : Inv m) (h : 0 < room m) {sub a b c : UInt64}
    (hslot : M.heap[Fresh m 0]! = ⟨codeKind sub, a, b, c, 0⟩)
    (hnew : ∀ j, NewIn m M j ↔ j = Fresh m 0) :
    CodeAt M.heap (NewIn m M) (ref (Fresh m 0)) (Fresh m 0) sub :=
  ⟨rfl, fresh_pos hm 0, (hnew _).mpr rfl,
    by have := fresh_lt_cap hm h; have := hm.cap_le; omega, 0,
    (congrArg Slot.kind hslot).trans rfl⟩

theorem datumSize_pos (d : Datum) : 1 ≤ datumSize d := by
  cases d <;> simp [datumSize]

theorem datumCost_pos (d : Datum) : 1 ≤ datumCost d := by
  cases d <;> simp [datumCost]

/-- The sum of a datum's weight and the number of pairs on its spine is at most twice the number of
its constructors. -/
theorem datumCost_listLen_le (d : Datum) : datumCost d + listLen d ≤ 2 * datumSize d := by
  induction d with
  | pair a d iha ihd => simp only [datumCost, listLen, datumSize]; omega
  | vec e ih => simp only [datumCost, listLen, datumSize]; omega
  | _ => simp [datumCost, listLen, datumSize]

theorem datumCost_le (d : Datum) : datumCost d ≤ 2 * datumSize d := by
  have := datumCost_listLen_le d; omega

/-! ## The tests of `expandStep` on a datum's word -/

theorem isKind_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (k : UInt64) : isKind h w k = (datumKind d == k) := by
  unfold isKind; rw [hd.kindAt]

theorem isPair_datum {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d) :
    isPair h w = (datumKind d == K_PAIR) := isKind_datum hd K_PAIR

/-- `expandStep` on an atom or a string: a constant node. -/
theorem expandStep_const {m : Machine} {t : Nat} {d : Datum} (hd : DatumRep m.heap t m.x d)
    (hk : datumKind d ≠ K_SYMBOL) (hp : datumKind d ≠ K_PAIR) (hv : datumKind d ≠ K_VECTOR)
    (hn : d ≠ .nil) :
    expandStep m = expanded (node m C_CONST m.x 0 0) (node m C_CONST m.x 0 0).val := by
  have hnil : (m.x == NILV) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact hn (hd.eq_nil.mp e)
  unfold expandStep
  simp [hk, hp, hv, hnil, isKind_datum hd, isPair_datum hd]

/-- An atom or a string expands to the constant that quotes it. -/
theorem expand_const (names : Array UInt64) (src : LeanExe.Bytes) {t0 : Nat} {m : Machine}
    {d : Datum} {σ : List Var} (hs : ExpStart t0 m d σ) (hm : m.mode = EXPAND)
    (hd : (∃ b, d = .bool b) ∨ (∃ n, d = .int n) ∨ (∃ c, d = .char c) ∨ (∃ s, d = .str s)) :
    ∃ n m', ReachOff names src n m m' ∧
      ExpEnd t0 m m' σ (expCost d) (Demos.Scheme.Semantics.expand d) := by
  have hex : Demos.Scheme.Semantics.expand d = .ok (.const (.datum d)) := by
    rcases hd with ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨c, rfl⟩ | ⟨s, rfl⟩ <;> rfl
  have hk : datumKind d ≠ K_SYMBOL ∧ datumKind d ≠ K_PAIR ∧ datumKind d ≠ K_VECTOR ∧ d ≠ .nil := by
    rcases hd with ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨c, rfl⟩ | ⟨s, rfl⟩ <;>
      simp [datumKind, K_SYMBOL, K_PAIR, K_VECTOR, K_STRING]
  refine ⟨1, _, ReachOff.one hs.live (by rw [hm]; decide)
    ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩, ?_⟩
  rw [step_EXPAND names src hm, expandStep_const hs.data hk.1 hk.2.1 hk.2.2.1 hk.2.2.2, hex]
  refine expEnd_node hs _ _ _ _ (by decide) (by unfold expCost; have := datumCost_pos d; omega)
    (FixedSlot.all (FixedKind.code _) hs.data.anchored Anchored.zero Anchored.zero Anchored.zero)
    fun h => ?_
  obtain ⟨_, _, hslot, hother, _, _, hnew, _, _⟩ := node_end hs.inv h C_CONST m.x 0 0
  have hsame : DataSame m.heap (node m C_CONST m.x 0 0).heap m.top.toNat :=
    DataSame.of_agree fun i hi => hother i fun e => fresh_not_used hs.inv 0 (e ▸ hi)
  refine .const (node_at hs.inv h hslot hnew) ?_
  rw [hslot]
  exact hs.data.same hsame

theorem DatumRep.sym_inv {h : Array Slot} {t : Nat} {w : UInt64} {s : Sym}
    (hd : DatumRep h t w (.sym s)) : SymObj h t w s := by
  cases hd with | sym h => exact h

/-- The empty combination and a vector are syntax errors (§4.1.3). -/
theorem expand_nil_vec (names : Array UInt64) (src : LeanExe.Bytes) {t0 : Nat} {m : Machine}
    {d : Datum} {σ : List Var} (hs : ExpStart t0 m d σ) (hm : m.mode = EXPAND)
    (hd : d = .nil ∨ ∃ e, d = .vec e) :
    ∃ n m', ReachOff names src n m m' ∧
      ExpEnd t0 m m' σ (expCost d) (Demos.Scheme.Semantics.expand d) := by
  refine ⟨1, _, ReachOff.one hs.live (by rw [hm]; decide)
    ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩, ?_⟩
  rw [step_EXPAND names src hm]
  rcases hd with rfl | ⟨e, rfl⟩
  · have hn : (m.x == NILV) = true := by rw [beq_iff_eq]; exact hs.data.eq_nil.mpr rfl
    have : expandStep m = syntaxError m M_EMPTY 0 := by
      unfold expandStep
      simp [datumKind, K_SYMBOL, K_PAIR, isKind_datum hs.data, isPair_datum hs.data, hn]
    rw [this]
    exact expEnd_error hs _ _ (by decide) rfl
  · have hn : (m.x == NILV) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact absurd (hs.data.eq_nil.mp h) (by simp)
    have : expandStep m = syntaxError m M_VECTOR 0 := by
      unfold expandStep
      simp [datumKind, K_SYMBOL, K_PAIR, K_VECTOR, isKind_datum hs.data, isPair_datum hs.data, hn]
    rw [this]
    exact expEnd_error hs _ _ (by decide) rfl

/-- An identifier: a keyword is a syntax error (§2.1), and a variable becomes the node of its
lexical address in the scope, or of its symbol at the top level. -/
theorem expand_sym (names : Array UInt64) (src : LeanExe.Bytes) {t0 : Nat} {m : Machine}
    {s : Sym} {σ : List Var} (hs : ExpStart t0 m (.sym s) σ) (hm : m.mode = EXPAND) :
    ∃ n m', ReachOff names src n m m' ∧
      ExpEnd t0 m m' σ (expCost (.sym s)) (Demos.Scheme.Semantics.expand (.sym s)) := by
  refine ⟨1, _, ReachOff.one hs.live (by rw [hm]; decide)
    ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩, ?_⟩
  rw [step_EXPAND names src hm]
  have hsym : SymObj m.heap m.top.toNat m.x s := hs.data.sym_inv
  have hkw := hsym.keywordOf
  have hk : isKind m.heap m.x K_SYMBOL = true := by rw [isKind_datum hs.data]; rfl
  have hp : isPair m.heap m.x = false := by rw [isPair_datum hs.data]; rfl
  by_cases hkey : Demos.Scheme.Semantics.isKeyword s = true
  · have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hkey]
    have : expandStep m = syntaxError m M_KEYWORD (kwCode s) := by
      unfold expandStep
      simp only [hp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hk, hkw, hne]
    rw [this]
    have hex : Demos.Scheme.Semantics.expand (.sym s) = .error (.keyword s) := by
      simp [Demos.Scheme.Semantics.expand, hkey]
    rw [hex]
    exact expEnd_error hs _ _ (by decide) ⟨rfl, rfl⟩
  · have hkf : Demos.Scheme.Semantics.isKeyword s = false := by simpa using hkey
    have hz : (kwCode s != 0) = false := by simp [(kwCode_eq_zero s).mpr hkf]
    have hex : Demos.Scheme.Semantics.expand (.sym s) = .ok (.var (.id s)) := by
      simp [Demos.Scheme.Semantics.expand, hkf]
    rw [hex]
    have hlook := hs.scope.lookupScope hs.syms (by have := hs.len; omega) hsym
    have hvar : varCode m m.x = if (scopeResult σ (.id s)).2 then
        node m C_LREF (UInt64.ofNat (scopeResult σ (.id s)).1) 0 0 else node m C_GREF m.x 0 0 := by
      unfold varCode; rw [hlook]
    have hstep : expandStep m = expanded (varCode m m.x) (varCode m m.x).val := by
      unfold expandStep
      simp only [hp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hk, hkw, hz]
    rw [hstep, hvar]
    cases hsi : scopeIndex σ (.id s) with
    | some n =>
      have hr : scopeResult σ (.id s) = (n, true) := by unfold scopeResult; rw [hsi]
      rw [hr]
      simp only [ite_true]
      refine expEnd_node hs _ _ _ _ (by decide) (by unfold expCost datumCost; omega)
        (FixedSlot.mk' (FixedKind.code _) (fun h => absurd h (by unfold Traced; decide))
          (fun _ => Anchored.zero)
          (fun _ => Anchored.zero) (fun _ => Anchored.zero)) fun h => ?_
      obtain ⟨_, _, hslot, _, _, _, hnew, _, _⟩ := node_end hs.inv h C_LREF (UInt64.ofNat n) 0 0
      have hn24 : n < 2 ^ 24 := by
        have := scopeIndex_lt hsi; have := hs.len; omega
      exact .lref (node_at hs.inv h hslot hnew) (by rw [hslot]) hn24 hsi
    | none =>
      have hr : scopeResult σ (.id s) = (σ.length, false) := by unfold scopeResult; rw [hsi]
      rw [hr]
      simp only [Bool.false_eq_true, ite_false]
      refine expEnd_node hs _ _ _ _ (by decide) (by unfold expCost datumCost; omega)
        (FixedSlot.all (FixedKind.code _) hsym.anchored Anchored.zero Anchored.zero Anchored.zero)
        fun h => ?_
      obtain ⟨_, _, hslot, hother, _, _, hnew, _, _⟩ := node_end hs.inv h C_GREF m.x 0 0
      refine .gref (node_at hs.inv h hslot hnew) ?_ hsi
      rw [hslot]
      exact hsym.same (DataSame.of_agree fun i hi => hother i fun e =>
        fresh_not_used hs.inv 0 (e ▸ hi))

end Demos.Scheme.Refinement
