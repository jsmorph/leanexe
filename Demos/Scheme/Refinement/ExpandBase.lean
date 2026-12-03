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
    Or.inr (Or.inr ⟨err, rfl, Nat.le_add_right _ _, fun _ _ => rfl, hend⟩)⟩

/-- An expansion whose one step allocates the node of the code and returns it. -/
theorem expEnd_node {t0 : Nat} {m : Machine} {σ : List Var} {cost : Nat} {e : Expr}
    (hs : ExpStart t0 m d σ) (sub a b c : UInt64) (hsub : sub < 65536) (hcost : 1 ≤ cost)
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
    · refine Or.inr (Or.inl ⟨e, rfl, ?_, rfl, ?_, ?_, fun i hi => hother i ?_, ?_⟩)
      · show (node m sub a b c).status = 0
        rw [hnode]; exact hs.live
      · show (node m sub a b c).k = m.k
        rw [hnode]
      · show room m ≤ room (node m sub a b c) + cost
        rw [hroom]; omega
      · rintro rfl; exact fresh_not_used hm 0 hi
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
      refine expEnd_node hs _ _ _ _ (by decide) (by unfold expCost datumCost; omega) fun h => ?_
      obtain ⟨_, _, hslot, _, _, _, hnew, _, _⟩ := node_end hs.inv h C_LREF (UInt64.ofNat n) 0 0
      have hn24 : n < 2 ^ 24 := by
        have := scopeIndex_lt hsi; have := hs.len; omega
      exact .lref (node_at hs.inv h hslot hnew) (by rw [hslot]) hn24 hsi
    | none =>
      have hr : scopeResult σ (.id s) = (σ.length, false) := by unfold scopeResult; rw [hsi]
      rw [hr]
      simp only [Bool.false_eq_true, ite_false]
      refine expEnd_node hs _ _ _ _ (by decide) (by unfold expCost datumCost; omega) fun h => ?_
      obtain ⟨_, _, hslot, hother, _, _, hnew, _, _⟩ := node_end hs.inv h C_GREF m.x 0 0
      refine .gref (node_at hs.inv h hslot hnew) ?_ hsi
      rw [hslot]
      exact hsym.same (DataSame.of_agree fun i hi => hother i fun e =>
        fresh_not_used hs.inv 0 (e ▸ hi))

end Demos.Scheme.Refinement
