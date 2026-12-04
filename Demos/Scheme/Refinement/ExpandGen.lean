module

public import Demos.Scheme.Refinement.CodeFootLemmas

@[expose] public section

/-! The induction of part R2.  `ExpanderSpec` follows from `XSpec`, a statement of every datum that
generalizes it in two ways.  The constants of the code are data below a bound `tc` that may lie
below the start's allocation index, so that a subexpansion, which starts after its owner's nodes,
yields constants that its owner's statement accepts.  In mode `EXP_QQ`, the datum may be a list of
fresh pairs whose cars are data below `tc` (`MixRep`), the list that the quasiquotation of a vector
builds of the vector's elements.  The end `XEnd` adds that every slot the expansion allocates is a
code node, a frame, or a pair without the collector's mark (`NewKind`), so that the symbols, strings,
and chunks of the start keep their relations.

`XExt m M` is the extension of a start `m` along an expansion's successful steps: every slot in use
at the start is unchanged, and every slot in use in `M` and not in `m` has a new kind.  `Spent` is
the state after an allocation failed: no slot is left to allocate, so every later allocation fails
again, and the rest of the step keeps the shape and the outcome *out of space*. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Statements -/

/-- The kind of a slot that an expansion allocates: a code node, a frame, or a pair, without the
collector's mark. -/
def NewKind (kind : UInt64) : Prop :=
  (kindByte kind = K_CODE ∨ kindByte kind = K_FRAME ∨ kindByte kind = K_PAIR) ∧
    kind &&& MARKED = 0

/-- The kind byte of a slot that an expansion allocates or rewrites: no symbol, and no link to a
chunk. -/
abbrev XPlain (kb : UInt64) : Prop := kb ≠ K_SYMBOL ∧ NoLink kb

/-- A datum, or a list of pairs below `t` whose cars are data below `tc`. -/
inductive MixRep (h : Array Slot) (tc t : Nat) : UInt64 → Datum → Prop
  | dat {w d} : DatumRep h tc w d → MixRep h tc t w d
  | pair {w i n a d} : Obj t w i → (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h tc (h[i]!).a a →
      MixRep h tc t (h[i]!).b d → MixRep h tc t w (.pair a d)

/-- A slot that an expansion allocated: of a new kind, and fixed. -/
def NewSlot (h : Array Slot) (t i : Nat) : Prop := NewKind (h[i]!).kind ∧ SlotFixed h t i

theorem MixRep.anchored {h : Array Slot} {tc t : Nat} (htc : tc ≤ t) {w : UInt64} {d : Datum}
    (hd : MixRep h tc t w d) : Anchored h t w := by
  cases hd with
  | dat hd => exact hd.anchored.mono fun _ hj => hj.mono htc
  | pair ho hk _ _ => exact Anchored.obj ho (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide)

/-- The start of an expansion with the constants below `tc`. -/
structure XStart (t0 tc : Nat) (m : Machine) (d : Datum) (σ : List Var) : Prop where
  inv : Inv m
  live : m.status = 0
  t0_pos : 1 ≤ t0
  t0_le : t0 ≤ tc
  tc_le : tc ≤ m.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL
  syms : SymsUnique m.heap m.top.toNat
  data : MixRep m.heap tc m.top.toNat m.x d
  datum : m.mode ≠ EXP_QQ → DatumRep m.heap tc m.x d
  scope : ScopeRep m.heap m.top.toNat m.env σ
  len : σ.length + datumSize d < 2 ^ 24
  depth : m.mode = EXP_QQ → m.nargs.toNat + datumSize d < 2 ^ 32
  tree : (footList m.heap m.x d).Nodup
  k : Anchored m.heap m.top.toNat m.k

/-- The slots in use in `m'` that are not slots in use in `m` with the same kind word are plain:
those that the steps from `m` to `m'` allocated or whose kind they changed. -/
def PlainFrom (m m' : Machine) : Prop :=
  ∀ i, Used m'.heap m'.top.toNat i →
    ¬ (Used m.heap m.top.toNat i ∧ (m'.heap[i]!).kind = (m.heap[i]!).kind) →
    XPlain (kindByte (m'.heap[i]!).kind)

/-- The end of an expansion with the constants below `tc`.  Every slot in use at the end that the
expansion allocated or whose kind changed is plain.  The run is out of space only when fewer than
`cost` slots are free at the start, and at every other end it has allocated at most `cost` slots,
each of them fixed. -/
structure XEnd (t0 tc : Nat) (m m' : Machine) (σ : List Var) (cost : Nat)
    (r : Except SyntaxError Expr) : Prop where
  inv : Inv m'
  regs : ExpRegs m m'
  top_le : m.top.toNat ≤ m'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m m'
  out : (m'.status = S_SPACE ∧ room m < cost) ∨
    (∃ e, r = .ok e ∧ m'.status = 0 ∧ m'.mode = EXPANDED ∧ m'.k = m.k ∧
      room m ≤ room m' + cost ∧ (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → NewSlot m'.heap m'.top.toNat i) ∧
      CodeRep m'.heap m.top.toNat (NewIn m m') (ExpConst m'.heap tc) σ m'.val e) ∨
    (∃ err, r = .error err ∧ room m ≤ room m' + cost ∧
      (∀ i, Used m.heap m.top.toNat i → m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, NewIn m m' i → SlotFixed m'.heap m'.top.toNat i) ∧ SynEnd m' err)

/-- The generalized statement for one datum, with the literals of the code on disjoint slots of the
datum's representation. -/
def XSpec (d : Datum) : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc : Nat) (m : Machine) (σ : List Var)
    (r : Except SyntaxError Expr), XStart t0 tc m d σ → modeResult m.mode m.nargs d = some r →
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ (expCost d) r ∧
      ∀ e, r = .ok e → m'.status = 0 → LitsIn m'.heap m'.val e (FootIn m.heap m.x d)

/-- The statement for every datum smaller than `N`, the hypothesis of the induction. -/
def XBelow (N : Nat) : Prop := ∀ d, datumSize d < N → XSpec d

theorem xspec_all (hstep : ∀ N d, XBelow N → datumSize d = N → XSpec d) : ∀ d, XSpec d := by
  have : ∀ N, XBelow N := by
    intro N
    induction N with
    | zero => intro d hd; omega
    | succ N ih =>
      intro d hd
      by_cases e : datumSize d = N
      · exact hstep N d ih e
      · exact ih d (by omega)
  exact fun d => this (datumSize d + 1) d (by omega)

theorem XStart.of_expStart {t0 : Nat} {m : Machine} {d : Datum} {σ : List Var}
    (hs : ExpStart t0 m d σ) (hk : Anchored m.heap m.top.toNat m.k) : XStart t0 m.top.toNat m d σ :=
  ⟨hs.inv, hs.live, hs.t0_pos, hs.t0_le, le_rfl, hs.noSyms, hs.syms, .dat hs.data,
    fun _ => hs.data, hs.scope, hs.len, hs.depth, hs.tree, hk⟩

theorem XEnd.toExpEnd {t0 : Nat} {m m' : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} (he : XEnd t0 m.top.toNat m m' σ cost r) :
    ExpEnd t0 m m' σ cost r := by
  refine ⟨he.inv, he.regs, he.top_le, he.noSyms, fun i hi => he.plain i hi.2 fun h => hi.1 h.1, ?_⟩
  rcases he.out with h | ⟨e, h1, h2, h3, h4, h5, h6, h7, h8⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, h1, h2, h3, h4, h5, h6, fun i hi => (h7 i hi).2, h8⟩)
  · exact Or.inr (Or.inr h)

theorem expanderSpec_of (h : ∀ d, XSpec d) : ExpanderSpec := by
  intro names src t0 d m σ r hs hk hr
  obtain ⟨n, m', hrun, he, hl⟩ := h d names src t0 m.top.toNat m σ r (XStart.of_expStart hs hk) hr
  exact ⟨n, m', hrun, he.toExpEnd, hl⟩

/-! ## Registers -/

theorem ExpRegs.iff {m M : Machine} : ExpRegs m M ↔
    (M.out = m.out ∧ M.cap = m.cap ∧ M.outLen = m.outLen ∧ M.outCap = m.outCap ∧
      M.pos = m.pos ∧ M.args = m.args ∧ M.forms = m.forms ∧ M.syms = m.syms ∧ M.aux = m.aux ∧
      M.runMode = m.runMode ∧ M.host = m.host ∧ M.req = m.req ∧ M.reqPort = m.reqPort ∧
      M.reqStart = m.reqStart ∧ M.reqLen = m.reqLen ∧ M.reqMode = m.reqMode ∧
      M.outMark = m.outMark ∧ M.inBase = m.inBase ∧ M.lcol = m.lcol ∧ M.lpos = m.lpos ∧
      M.tloc = m.tloc ∧ M.flags = m.flags) := by
  cases m; cases M
  simp only [ExpRegs, Machine.mk.injEq]
  constructor
  · intro h; simp only [h, and_self]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, and_self]

theorem ExpRegs.refl (m : Machine) : ExpRegs m m := rfl

theorem ExpRegs.trans {m M M' : Machine} (h1 : ExpRegs m M) (h2 : ExpRegs M M') :
    ExpRegs m M' := by
  rw [ExpRegs.iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
    b21, b22⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    b20.trans a20, b21.trans a21, b22.trans a22⟩

theorem ExpRegs.cap {m M : Machine} (h : ExpRegs m M) : M.cap = m.cap := (ExpRegs.iff.mp h).2.1

/-! ## Kinds of new slots -/

theorem NewKind.code (sub : UInt64) (hs : sub < 65536 := by decide) : NewKind (codeKind sub) :=
  ⟨Or.inl (kindByte_codeKind sub hs), mkKind_and_marked (by decide) hs⟩

theorem NewKind.frame (sub n : UInt64) (hs : sub < 65536 := by decide) :
    NewKind (mkKind K_FRAME sub n) :=
  ⟨Or.inr (Or.inl (kindByte_frame sub n hs)), mkKind_and_marked (by decide) hs⟩

theorem NewKind.pair (n : UInt64) : NewKind (mkKind K_PAIR 0 n) :=
  ⟨Or.inr (Or.inr (kindByte_mkKind (by decide) (by decide))), mkKind_and_marked (by decide) (by decide)⟩

theorem NewKind.plain {kind : UInt64} (hk : NewKind kind) : XPlain (kindByte kind) := by
  rcases hk.1 with h | h | h <;> rw [h] <;> decide

theorem NewKind.noLink {kind : UInt64} (hk : NewKind kind) : NoLink (kindByte kind) := hk.plain.2

theorem NewKind.ne_zero {kind : UInt64} (hk : NewKind kind) : kindByte kind ≠ 0 := by
  rcases hk.1 with h | h | h <;> rw [h] <;> decide

theorem not_newKind {kind k : UInt64} (hk : kindByte kind = k) (h1 : k ≠ K_CODE)
    (h2 : k ≠ K_FRAME) (h3 : k ≠ K_PAIR) : ¬ NewKind kind := by
  rintro ⟨h | h | h, -⟩ <;> rw [hk] at h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- A slot that the steps allocated stays allocated in a later machine that keeps its kind
byte. -/
theorem NewIn.mono {m M M' : Machine} {i : Nat} (hi : NewIn m M i)
    (htop : M.top.toNat ≤ M'.top.toNat)
    (hk : kindByte (M'.heap[i]!).kind = kindByte (M.heap[i]!).kind) : NewIn m M' i :=
  ⟨hi.1, hi.2.1, by have := hi.2.2.1; omega, by rw [hk]; exact hi.2.2.2⟩

/-! ## Extensions along successful steps -/

/-- `M` follows the start `m` along successful steps: the slots in use at the start are unchanged,
and every slot in use in `M` and not in `m` is a code node, a frame, or a pair, and fixed. -/
structure XExt (m M : Machine) : Prop where
  inv : Inv M
  live : M.status = 0
  top : m.top.toNat ≤ M.top.toNat
  agree : ∀ i, Used m.heap m.top.toNat i → M.heap[i]! = m.heap[i]!
  kinds : ∀ i, NewIn m M i → NewSlot M.heap M.top.toNat i
  regs : ExpRegs m M

theorem NewSlot.mono {h h' : Array Slot} {t t' : Nat} (hU : ∀ j, Used h t j → Used h' t' j)
    {i : Nat} (he : h'[i]! = h[i]!) (hs : NewSlot h t i) : NewSlot h' t' i :=
  ⟨by rw [he]; exact hs.1, hs.2.mono hU he⟩

namespace XExt

theorem refl {m : Machine} (hm : Inv m) (hl : m.status = 0) : XExt m m :=
  ⟨hm, hl, le_rfl, fun _ _ => rfl, fun _ h => absurd h.2 h.1, rfl⟩

/-- A slot in use at the start stays in use. -/
theorem used {m M : Machine} (hx : XExt m M) {i : Nat} (hi : Used m.heap m.top.toNat i) :
    Used M.heap M.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := hx.top; omega, by rw [hx.agree i hi]; exact hi.2.2⟩

/-- The slots that the steps allocated are fixed. -/
theorem fixed {m M : Machine} (hx : XExt m M) : ∀ i, NewIn m M i → SlotFixed M.heap M.top.toNat i :=
  fun i hi => (hx.kinds i hi).2

/-- A slot in use in `M` that has no new kind was in use at the start, with the same contents. -/
theorem back_used {m M : Machine} (hx : XExt m M) {i : Nat} (hU : Used M.heap M.top.toNat i)
    (hk : ¬ NewKind (M.heap[i]!).kind) : Used m.heap m.top.toNat i ∧ M.heap[i]! = m.heap[i]! := by
  by_cases hu : Used m.heap m.top.toNat i
  · exact ⟨hu, hx.agree i hu⟩
  · exact absurd (hx.kinds i ⟨hu, hU⟩).1 hk

/-- The slots that the steps from `m` allocated are fixed at an end `M'` of a run from `M`, which
extends `m`, when the run keeps the slots in use at `M` and its own new slots are fixed. -/
theorem fixed_end {m M M' : Machine} (hx : XExt m M) (htop : M.top.toNat ≤ M'.top.toNat)
    (hag : ∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!)
    (hfix : ∀ i, NewIn M M' i → SlotFixed M'.heap M'.top.toNat i) :
    ∀ i, NewIn m M' i → SlotFixed M'.heap M'.top.toNat i := by
  have hU : ∀ j, Used M.heap M.top.toNat j → Used M'.heap M'.top.toNat j := fun j hj =>
    ⟨hj.1, by have := hj.2.1; omega, by rw [hag j hj]; exact hj.2.2⟩
  intro i hi
  by_cases hM : Used M.heap M.top.toNat i
  · exact (hx.kinds i ⟨hi.1, hM⟩).2.mono hU (hag i hM)
  · exact hfix i ⟨hM, hi.2⟩

theorem trans {m M M' : Machine} (h1 : XExt m M) (h2 : XExt M M') : XExt m M' := by
  refine ⟨h2.inv, h2.live, le_trans h1.top h2.top, fun i hi => ?_, fun i hi => ?_,
    h1.regs.trans h2.regs⟩
  · rw [h2.agree i (h1.used hi), h1.agree i hi]
  · by_cases hM : Used M.heap M.top.toNat i
    · exact (h1.kinds i ⟨hi.1, hM⟩).mono (fun j hj => h2.used hj) (h2.agree i hM)
    · exact h2.kinds i ⟨hM, hi.2⟩

/-- The registers of the expander may change. -/
theorem upd {m M : Machine} (hx : XExt m M) (x env val nargs mode k : UInt64) :
    XExt m { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

theorem noSyms {t0 : Nat} {m M : Machine} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL := by
  intro i hi hi'
  by_cases hu : Used m.heap m.top.toNat i
  · rw [hx.agree i hu]; exact hns i hi hu.2.1
  · by_cases hz : kindByte (M.heap[i]!).kind = 0
    · rw [hz]; decide
    · exact (hx.kinds i ⟨hu, by omega, hi', hz⟩).1.plain.1

/-- A successful allocation of a fixed slot of a new kind. -/
theorem alloc {m M : Machine} (hx : XExt m M) (h : 0 < room M) {kind : UInt64}
    (hk : NewKind kind) (a b c d : UInt64) (hf : FixedSlot M.heap M.top.toNat ⟨kind, a, b, c, d⟩) :
    XExt m (allocSlot M kind a b c d) := by
  have hM := hx.inv
  have hU : ∀ j, Used M.heap M.top.toNat j →
      Used (allocSlot M kind a b c d).heap (allocSlot M kind a b c d).top.toNat j :=
    fun j hj => (allocSlot_used hM h hk.ne_zero a b c d j).mpr (Or.inl hj)
  refine ⟨allocSlot_inv hM hk.2 _ _ _ _, by rw [allocSlot_ok hM h]; exact hx.live,
    le_trans hx.top (allocSlot_top_le hM _ _ _ _ _), fun i hi => ?_, fun i hi => ?_,
    by rw [allocSlot_ok hM h]; exact hx.regs.trans rfl⟩
  · rw [allocSlot_get_used hM _ _ _ _ _ (hx.used hi)]; exact hx.agree i hi
  · by_cases e : i = Fresh M 0
    · refine ⟨by rw [allocSlot_get hM h, ite_eq_left e]; exact hk, ?_⟩
      show FixedSlot _ _ _
      rw [allocSlot_get hM h, ite_eq_left e]; exact hf.mono hU
    · rcases (allocSlot_used hM h hk.ne_zero a b c d i).mp hi.2 with hu | e'
      · exact (hx.kinds i ⟨hi.1, hu⟩).mono hU (by rw [allocSlot_get hM h, ite_eq_right e])
      · exact absurd e' e

/-- A write of a slot that the steps allocated, with a fixed slot of a new kind. -/
theorem write {m M : Machine} (hx : XExt m M) {i : Nat} (hi : NewIn m M i)
    (s : Slot) (hk : NewKind s.kind) (hf : FixedSlot M.heap M.top.toNat s) :
    XExt m { M with heap := M.heap.set! i s } := by
  have hM := hx.inv
  have hsz : i < M.heap.size := lt_size_of_kind hi.2.2.2
  have hg : ∀ j, (M.heap.set! i s)[j]! = if j = i then s else M.heap[j]! := set_get hsz s
  have hU : ∀ j, Used M.heap M.top.toNat j → Used (M.heap.set! i s) M.top.toNat j := fun j hj =>
    ⟨hj.1, hj.2.1, by
      rw [hg]
      by_cases e : j = i
      · rw [ite_eq_left e]; exact hk.ne_zero
      · rw [ite_eq_right e]; exact hj.2.2⟩
  refine ⟨inv_set hM (not_free_of_kind hM hi.2.2.2) (fun _ => hk.2), hx.live, hx.top,
    fun j hj => ?_, fun j hj => ?_, hx.regs.trans rfl⟩
  · show (M.heap.set! i s)[j]! = _
    rw [hg, ite_eq_right (fun (e : j = i) => hi.1 (e ▸ hj))]; exact hx.agree j hj
  · show NewSlot (M.heap.set! i s) M.top.toNat j
    by_cases e : j = i
    · refine ⟨by rw [hg, ite_eq_left e]; exact hk, ?_⟩
      show FixedSlot _ _ _
      rw [hg, ite_eq_left e]; exact hf.mono hU
    · obtain ⟨hn, h1, h2, h3⟩ := hj
      change kindByte ((M.heap.set! i s)[j]!).kind ≠ 0 at h3
      rw [hg, ite_eq_right e] at h3
      exact (hx.kinds j ⟨hn, h1, h2, h3⟩).mono hU (by rw [hg, ite_eq_right e])

/-- Every slot in use in `M` that the steps from `m` allocated or whose kind they changed is
plain. -/
theorem plain {m M : Machine} (hx : XExt m M) : PlainFrom m M := by
  intro i hU hc
  by_cases hu : Used m.heap m.top.toNat i
  · exact absurd ⟨hu, by rw [hx.agree i hu]⟩ hc
  · exact (hx.kinds i ⟨hu, hU⟩).1.plain

/-- The plain slots after a run from `M` that extends `m` along successful steps. -/
theorem plain_trans {m M M' : Machine} (hx : XExt m M) (hp : PlainFrom M M') : PlainFrom m M' := by
  intro i hU hc
  by_cases h1 : Used M.heap M.top.toNat i ∧ (M'.heap[i]!).kind = (M.heap[i]!).kind
  · rw [h1.2]
    by_cases hu : Used m.heap m.top.toNat i
    · exact absurd ⟨hu, by rw [h1.2, hx.agree i hu]⟩ hc
    · exact (hx.kinds i ⟨hu, h1.1⟩).1.plain
  · exact hp i hU h1

end XExt

/-- `XExt` without the fixed slots: the extension that a count of allocations keeps, which serves
only to reach the outcome *out of space*. -/
structure XExtK (m M : Machine) : Prop where
  inv : Inv M
  live : M.status = 0
  top : m.top.toNat ≤ M.top.toNat
  agree : ∀ i, Used m.heap m.top.toNat i → M.heap[i]! = m.heap[i]!
  kinds : ∀ i, NewIn m M i → NewKind (M.heap[i]!).kind
  regs : ExpRegs m M

theorem XExt.weak {m M : Machine} (hx : XExt m M) : XExtK m M :=
  ⟨hx.inv, hx.live, hx.top, hx.agree, fun i hi => (hx.kinds i hi).1, hx.regs⟩

namespace XExtK

theorem used {m M : Machine} (hx : XExtK m M) {i : Nat} (hi : Used m.heap m.top.toNat i) :
    Used M.heap M.top.toNat i :=
  ⟨hi.1, by have := hi.2.1; have := hx.top; omega, by rw [hx.agree i hi]; exact hi.2.2⟩

theorem upd {m M : Machine} (hx : XExtK m M) (x env val nargs mode k : UInt64) :
    XExtK m { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

theorem alloc {m M : Machine} (hx : XExtK m M) (h : 0 < room M) {kind : UInt64}
    (hk : NewKind kind) (a b c d : UInt64) : XExtK m (allocSlot M kind a b c d) := by
  have hM := hx.inv
  refine ⟨allocSlot_inv hM hk.2 _ _ _ _, by rw [allocSlot_ok hM h]; exact hx.live,
    le_trans hx.top (allocSlot_top_le hM _ _ _ _ _), fun i hi => ?_, fun i hi => ?_,
    by rw [allocSlot_ok hM h]; exact hx.regs.trans rfl⟩
  · rw [allocSlot_get_used hM _ _ _ _ _ (hx.used hi)]; exact hx.agree i hi
  · rw [allocSlot_get hM h]
    by_cases e : i = Fresh M 0
    · rw [ite_eq_left e]; exact hk
    · rw [ite_eq_right e]
      rcases (allocSlot_used hM h hk.ne_zero a b c d i).mp hi.2 with hu | e'
      · exact hx.kinds i ⟨hi.1, hu⟩
      · exact absurd e' e

theorem noSyms {t0 : Nat} {m M : Machine} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExtK m M) : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL := by
  intro i hi hi'
  by_cases hu : Used m.heap m.top.toNat i
  · rw [hx.agree i hu]; exact hns i hi hu.2.1
  · by_cases hz : kindByte (M.heap[i]!).kind = 0
    · rw [hz]; decide
    · exact (hx.kinds i ⟨hu, by omega, hi', hz⟩).plain.1

theorem plain {m M : Machine} (hx : XExtK m M) : PlainFrom m M := by
  intro i hU hc
  by_cases hu : Used m.heap m.top.toNat i
  · exact absurd ⟨hu, by rw [hx.agree i hu]⟩ hc
  · exact (hx.kinds i ⟨hu, hU⟩).plain

theorem plain_trans {m M M' : Machine} (hx : XExtK m M) (hp : PlainFrom M M') : PlainFrom m M' := by
  intro i hU hc
  by_cases h1 : Used M.heap M.top.toNat i ∧ (M'.heap[i]!).kind = (M.heap[i]!).kind
  · rw [h1.2]
    by_cases hu : Used m.heap m.top.toNat i
    · exact absurd ⟨hu, by rw [h1.2, hx.agree i hu]⟩ hc
    · exact (hx.kinds i ⟨hu, h1.1⟩).plain
  · exact hp i hU h1

end XExtK

/-! ## Transfers of the start's relations -/

/-- A word that refers to no slot or to a slot in use at the start does so after steps that extend
the start. -/
theorem XExt.anchored {m M : Machine} (hx : XExt m M) {w : UInt64}
    (hw : Anchored m.heap m.top.toNat w) : Anchored M.heap M.top.toNat w :=
  hw.mono fun _ hj => hx.used hj

/-- The reference of a slot in use. -/
theorem anchored_used {M : Machine} (hm : Inv M) {j : Nat} (hu : Used M.heap M.top.toNat j) :
    Anchored M.heap M.top.toNat (ref j) :=
  anchored_ref hu (by have := hm.top_lt; have := hu.2.1; omega)

theorem DatumRep.ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    {w : UInt64} {d : Datum} (hd : DatumRep m.heap tc w d) : DatumRep M.heap tc w d :=
  hd.same (DataSame.of_agree fun i hi => hx.agree i (hi.mono htc))

theorem SymObj.ext {t : Nat} {m M : Machine} (hx : XExt m M) (ht : t ≤ m.top.toNat)
    {w : UInt64} {s : Sym} (hs : SymObj m.heap t w s) : SymObj M.heap t w s :=
  hs.same (DataSame.of_agree fun i hi => hx.agree i (hi.mono ht))

theorem ScopeRep.ext {m M : Machine} (hx : XExt m M) {w : UInt64} {σ : List Var}
    (hs : ScopeRep m.heap m.top.toNat w σ) : ScopeRep M.heap M.top.toNat w σ :=
  (hs.same (DataSame.of_agree hx.agree)).keep (Keep.refl (fun _ => none) _ _) hx.top

theorem MixRep.ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat) :
    ∀ {w : UInt64} {d : Datum}, MixRep m.heap tc m.top.toNat w d →
      MixRep M.heap tc M.top.toNat w d
  | _, _, .dat hd => .dat (hd.ext hx htc)
  | _, _, .pair ho hk ha hd => by
    have e := hx.agree _ (ho.used (by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide))
    exact .pair (ho.mono hx.top) (by rw [e]; exact hk) (by rw [e]; exact ha.ext hx htc)
      (by rw [e]; exact MixRep.ext hx htc hd)

/-- A symbol in use after steps that extend `m` was in use at `m`: neither the symbol nor its
spelling has a new kind. -/
theorem SymAt.back {m M : Machine} (hx : XExt m M) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt M.heap M.top.toNat w i s) : SymAt m.heap m.top.toNat w i s := by
  obtain ⟨hu, e⟩ := hx.back_used hs.used
    (not_newKind hs.2.1.kindByte (by decide) (by decide) (by decide))
  refine hs.transfer ⟨hu.2.1, by rw [e], by rw [← e]; exact hs.2.1⟩ fun k hk hkk => ?_
  obtain ⟨hu', e'⟩ := hx.back_used hk (by
    rcases hkk with hkk | hkk
    · exact not_newKind hkk (by decide) (by decide) (by decide)
    · exact not_newKind (k := K_CHUNK)
        (by rw [hkk]; exact kindByte_mkKind (by decide) (by decide)) (by decide) (by decide)
        (by decide))
  exact ⟨hu'.2.1, e'.symm⟩

theorem SymObj.back {m M : Machine} (hx : XExt m M) {w : UInt64} {s : Sym}
    (hs : SymObj M.heap M.top.toNat w s) : SymObj m.heap m.top.toNat w s :=
  let ⟨i, hi⟩ := hs; ⟨i, hi.back hx⟩

theorem SymsUnique.ext {m M : Machine} (hu : SymsUnique m.heap m.top.toNat) (hx : XExt m M) :
    SymsUnique M.heap M.top.toNat :=
  fun i j s hi hj => hu i j s (hi.back hx) (hj.back hx)

/-- The start of a subexpansion from a machine that extends the owner's start, for a datum whose
representation has no repeats. -/
theorem XStart.subNodup {t0 tc : Nat} {m M : Machine} {d d' : Datum} {σ σ' : List Var}
    (hs : XStart t0 tc m d σ) (hx : XExt m M) (hdat : MixRep M.heap tc M.top.toNat M.x d')
    (hdatum : M.mode ≠ EXP_QQ → DatumRep M.heap tc M.x d')
    (hsc : ScopeRep M.heap M.top.toNat M.env σ') (hlen : σ'.length + datumSize d' < 2 ^ 24)
    (hdepth : M.mode = EXP_QQ → M.nargs.toNat + datumSize d' < 2 ^ 32)
    (htree : (footList M.heap M.x d').Nodup) (hk : Anchored M.heap M.top.toNat M.k) :
    XStart t0 tc M d' σ' :=
  ⟨hx.inv, hx.live, hs.t0_pos, hs.t0_le, le_trans hs.tc_le hx.top, hx.noSyms hs.t0_pos hs.noSyms,
    hs.syms.ext hx, hdat, hdatum, hsc, hlen, hdepth, htree, hk⟩

/-- The start of a subexpansion from a machine that extends the owner's start, for a datum whose
representation is a sublist of the owner's datum's. -/
theorem XStart.sub {t0 tc : Nat} {m M : Machine} {d d' : Datum} {σ σ' : List Var}
    (hs : XStart t0 tc m d σ) (hx : XExt m M) (hdat : MixRep M.heap tc M.top.toNat M.x d')
    (hdatum : M.mode ≠ EXP_QQ → DatumRep M.heap tc M.x d')
    (hsc : ScopeRep M.heap M.top.toNat M.env σ') (hlen : σ'.length + datumSize d' < 2 ^ 24)
    (hdepth : M.mode = EXP_QQ → M.nargs.toNat + datumSize d' < 2 ^ 32)
    (htree : List.Sublist (footList M.heap M.x d') (footList m.heap m.x d))
    (hk : Anchored M.heap M.top.toNat M.k) : XStart t0 tc M d' σ' :=
  hs.subNodup hx hdat hdatum hsc hlen hdepth (htree.nodup hs.tree) hk

/-! ## Footprints after later steps -/

/-- The slots of the representation of a datum or of a list of pairs are slots in use below `t`. -/
theorem MixRep.foot_used {h : Array Slot} {tc t : Nat} (htc : tc ≤ t) {w : UInt64} {d : Datum}
    (hd : MixRep h tc t w d) : ∀ j ∈ footList h w d, Used h t j := by
  induction hd with
  | dat hd => exact fun j hj => (hd.foot_used j hj).1.mono htc
  | @pair w i n a d ho hk ha _ ih =>
    intro j hj
    obtain ⟨hw, h1, h2, hi⟩ := ho
    subst hw
    rw [footList_pair_ref _ (by omega)] at hj
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]; exact ⟨h1, h2, by rw [hk, kindByte_mkKind (by decide) (by decide)]; decide⟩
    · rcases List.mem_append.mp hj with hj | hj
      · exact (ha.foot_used j hj).1.mono htc
      · exact ih j hj

/-- The footprint of a datum or of a list of pairs in an arena that keeps the footprint's slots. -/
theorem MixRep.footList_congr {h h' : Array Slot} {tc t : Nat} {w : UInt64} {d : Datum}
    (hd : MixRep h tc t w d) (hag : ∀ j ∈ footList h w d, h'[j]! = h[j]!) :
    footList h' w d = footList h w d := by
  induction hd with
  | dat hd => exact hd.footList_congr hag
  | @pair w i n a d ho hk ha _ ih =>
    obtain ⟨hw, _, _, hi⟩ := ho
    subst hw
    rw [footList_pair_ref _ (by omega)] at hag
    rw [footList_pair_ref _ (by omega), footList_pair_ref _ (by omega), hag i List.mem_cons_self,
      ha.footList_congr fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)),
      ih fun j hj => hag j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))]

/-- The footprint of a datum below `tc` after steps that extend `m`. -/
theorem DatumRep.footList_ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    {w : UInt64} {d : Datum} (hd : DatumRep m.heap tc w d) : footList M.heap w d = footList m.heap w d :=
  hd.footList_congr fun j hj => hx.agree j (((hd.foot_used j hj).1).mono htc)

/-- The footprint of a datum or of a list of pairs after steps that extend `m`. -/
theorem MixRep.footList_ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    {w : UInt64} {d : Datum} (hd : MixRep m.heap tc m.top.toNat w d) :
    footList M.heap w d = footList m.heap w d :=
  hd.footList_congr fun j hj => hx.agree j (hd.foot_used htc j hj)

/-- The footprint of the datum of a start after steps that extend it. -/
theorem XStart.footList_ext {t0 tc : Nat} {m M : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (hx : XExt m M) : footList M.heap m.x d = footList m.heap m.x d :=
  hs.data.footList_ext hx hs.tc_le

/-- The literals' footprint of code whose nodes are in use, after steps that extend the arena. -/
theorem CodeRep.codeFoot_ext {tc t : Nat} {m M : Machine} {N : Nat → Prop} (hx : XExt m M)
    (hN : ∀ i, N i → Used m.heap m.top.toNat i) (htc : tc ≤ m.top.toNat) {σ : List Var}
    {w : UInt64} {e : Expr} (hc : CodeRep m.heap t N (ExpConst m.heap tc) σ w e) :
    codeFoot M.heap w e = codeFoot m.heap w e :=
  hc.codeFoot_same (fun i _ hi _ => hx.agree i (hN i hi))
    (DataSame.of_agree fun i hi => hx.agree i (hi.mono htc))

/-- The literals' footprint of a chain whose nodes are in use, after steps that extend the
arena. -/
theorem ChainRep.chainFoot_ext {tc t : Nat} {m M : Machine} {N : Nat → Prop} (hx : XExt m M)
    (hN : ∀ i, N i → Used m.heap m.top.toNat i) (htc : tc ≤ m.top.toNat) {σ : List Var}
    {w : UInt64} {es : List Expr} (hc : ChainRep m.heap t N (ExpConst m.heap tc) σ w es) :
    chainFoot M.heap w es = chainFoot m.heap w es :=
  hc.chainFoot_same (fun i _ hi _ => hx.agree i (hN i hi))
    (DataSame.of_agree fun i hi => hx.agree i (hi.mono htc))

/-! ## Constants and code after later writes -/

theorem ExpConst.same {h h' : Array Slot} {tc : Nat} (hd : DataSame h h' tc)
    {i : Nat} {w : UInt64} {k : Const} (hk : ExpConst h tc i w k) : ExpConst h' tc i w k := by
  cases k with
  | datum d => exact DatumRep.same hd hk
  | lit _ => exact hk
  | undefined => exact hk
  | unspecified => exact hk
  | prim _ => exact hk

/-- Code moved to a later arena that keeps its nodes, the data below `tc`, and the symbols, with a
larger node set. -/
theorem CodeRep.move {h h' : Array Slot} {tc t t' : Nat} {N N' : Nat → Prop}
    (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s) (hdat : DataSame h h' tc)
    {σ : List Var} {w : UInt64} {e : Expr} (hc : CodeRep h t N (ExpConst h tc) σ w e) :
    CodeRep h' t' N' (ExpConst h' tc) σ w e :=
  CodeRep.frame hN hcode hsym (fun _ _ _ _ hk => hk.same hdat) hc

theorem ChainRep.move {h h' : Array Slot} {tc t t' : Nat} {N N' : Nat → Prop}
    (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s) (hdat : DataSame h h' tc)
    {σ : List Var} {w : UInt64} {es : List Expr} (hc : ChainRep h t N (ExpConst h tc) σ w es) :
    ChainRep h' t' N' (ExpConst h' tc) σ w es :=
  ChainRep.frame hN hcode hsym (fun _ _ _ _ hk => hk.same hdat) hc

/-! ## The state after a failed allocation -/

/-- After an allocation failed: the outcome *out of space*, no slot left to allocate, and the shape
and the registers of the start. -/
structure Spent (t0 : Nat) (m M : Machine) : Prop where
  inv : Inv M
  regs : ExpRegs m M
  top_le : m.top.toNat ≤ M.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL
  plain : PlainFrom m M
  status : M.status = S_SPACE
  full : room M = 0

namespace Spent

variable {t0 : Nat} {m M : Machine}

theorem of_fullK {M0 : Machine} (hx : XExtK m M0) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M0 = 0) (kind a b c d : UInt64) : Spent t0 m (allocSlot M0 kind a b c d) := by
  rw [allocSlot_full hx.inv h, fail_of_zero hx.live]
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms ht0 hns i h1 h2, hx.plain, rfl, h⟩

theorem of_full {M0 : Machine} (hx : XExt m M0) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : room M0 = 0) (kind a b c d : UInt64) : Spent t0 m (allocSlot M0 kind a b c d) :=
  of_fullK hx.weak ht0 hns h kind a b c d

theorem alloc (hs : Spent t0 m M) (kind a b c d : UInt64) :
    Spent t0 m (allocSlot M kind a b c d) := by
  rw [allocSlot_full hs.inv hs.full, fail_of_status (by rw [hs.status]; decide)]; exact hs

theorem fail (hs : Spent t0 m M) (st d : UInt64) : Spent t0 m (Machine.fail M st d) := by
  rw [fail_of_status (by rw [hs.status]; decide)]; exact hs

/-- A syntax error after a failed allocation keeps the outcome *out of space*, in every mode. -/
theorem syntaxError (hs : Spent t0 m M) (entry d : UInt64) :
    Spent t0 m (Machine.syntaxError M entry d) := by
  have h0 : (M.status == 0) = false := by rw [hs.status]; decide
  simp only [Machine.syntaxError, h0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact hs.fail _ _

theorem upd (hs : Spent t0 m M) (x env val nargs mode k : UInt64) :
    Spent t0 m { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl, hs.regs.trans rfl, hs.top_le, hs.noSyms, hs.plain,
    hs.status, hs.full⟩

/-- No slot is on the free list. -/
theorem freeSlots_nil (hs : Spent t0 m M) : freeSlots M = [] := by
  have : M.nfree.toNat = 0 := by have := hs.full; unfold room at this; omega
  unfold freeSlots; rw [this]; rfl

theorem write (hs : Spent t0 m M) (i : Nat) (s : Slot)
    (hk : (XPlain (kindByte s.kind) ∧ s.kind &&& MARKED = 0) ∨ s.kind = (M.heap[i]!).kind) :
    Spent t0 m { M with heap := M.heap.set! i s } := by
  have hmk : i < M.top.toNat → s.kind &&& MARKED = 0 := fun hi => by
    rcases hk with hk | hk
    · exact hk.2
    · rw [hk]; exact hs.inv.unmarked i hi
  refine ⟨inv_set hs.inv (by rw [hs.freeSlots_nil]; exact List.not_mem_nil) hmk,
    hs.regs.trans rfl, hs.top_le, fun j hj hj' => ?_, fun j hU hc => ?_, hs.status, hs.full⟩
  · show kindByte ((M.heap.set! i s)[j]!).kind ≠ K_SYMBOL
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz]
      by_cases e : j = i
      · rw [ite_eq_left e]
        rcases hk with hk | hk
        · exact hk.1.1
        · rw [hk, ← e]; exact hs.noSyms j hj hj'
      · rw [ite_eq_right e]; exact hs.noSyms j hj hj'
    · rw [set_get_out hsz]; exact hs.noSyms j hj hj'
  · show XPlain (kindByte ((M.heap.set! i s)[j]!).kind)
    obtain ⟨h1, h2, h3⟩ := hU
    change kindByte ((M.heap.set! i s)[j]!).kind ≠ 0 at h3
    change ¬ (Used m.heap m.top.toNat j ∧ ((M.heap.set! i s)[j]!).kind = (m.heap[j]!).kind) at hc
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz] at h3 hc ⊢
      by_cases e : j = i
      · rw [ite_eq_left e] at h3 hc ⊢
        rcases hk with hk | hk
        · exact hk.1
        · rw [hk] at h3 hc ⊢; rw [← e] at h3 hc ⊢; exact hs.plain j ⟨h1, h2, h3⟩ hc
      · rw [ite_eq_right e] at h3 hc ⊢; exact hs.plain j ⟨h1, h2, h3⟩ hc
    · rw [set_get_out hsz] at h3 hc ⊢; exact hs.plain j ⟨h1, h2, h3⟩ hc

theorem setA (hs : Spent t0 m M) (v w : UInt64) : Spent t0 m (Machine.setA M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setB (hs : Spent t0 m M) (v w : UInt64) : Spent t0 m (Machine.setB M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setC (hs : Spent t0 m M) (v w : UInt64) : Spent t0 m (Machine.setC M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setD (hs : Spent t0 m M) (v w : UInt64) : Spent t0 m (Machine.setD M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setCount (hs : Spent t0 m M) (fr sub n : UInt64) (hsub : sub < 65536 := by decide) :
    Spent t0 m (Machine.setCount M fr sub n) :=
  hs.write _ _ (Or.inl ⟨(NewKind.frame sub n hsub).plain, mkKind_and_marked (by decide) hsub⟩)

theorem node (hs : Spent t0 m M) (sub a b c : UInt64) :
    Spent t0 m (Machine.node M sub a b c) := hs.alloc _ _ _ _ _

theorem pushFrame (hs : Spent t0 m M) (sub b c d : UInt64) :
    Spent t0 m (Machine.pushFrame M sub b c d) := by
  rw [pushFrame_eq]; exact (hs.alloc _ _ _ _ _).upd _ _ _ _ _ _

theorem pushFrameN (hs : Spent t0 m M) (sub n b c d : UInt64) :
    Spent t0 m (Machine.pushFrameN M sub n b c d) := (hs.alloc _ _ _ _ _).upd _ _ _ _ _ _

theorem ite {c : Prop} [Decidable c] {M1 M2 : Machine} (h1 : c → Spent t0 m M1)
    (h2 : ¬ c → Spent t0 m M2) : Spent t0 m (if c then M1 else M2) := by
  by_cases e : c
  · rw [if_pos e]; exact h1 e
  · rw [if_neg e]; exact h2 e

/-- The outcome *out of space* as an end of the expansion. -/
theorem xend {tc cost : Nat} {σ : List Var} {r : Except SyntaxError Expr}
    (hs : Spent t0 m M) (hroom : room m < cost) : XEnd t0 tc m M σ cost r :=
  ⟨hs.inv, hs.regs, hs.top_le, hs.noSyms, hs.plain, Or.inl ⟨hs.status, hroom⟩⟩

end Spent

/-! ## Sequencing a subexpansion -/

/-- The owner's end after a subexpansion from `M`, which extends the owner's start `m`: the
subexpansion's outcome *out of space* and its errors end the owner, and its code continues it.
The slots that the owner allocated before `M` and the subexpansion's cost fit in the owner's. -/
theorem XEnd.bind {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc : Nat} {m M M' : Machine}
    {σ σ' : List Var} {c cost : Nat} {r R : Except SyntaxError Expr}
    (hx : XExt m M) (he : XEnd t0 tc M M' σ' c r) (hc : room m + c ≤ room M + cost)
    (herr : ∀ err, r = .error err → R = .error err)
    (hok : ∀ e, r = .ok e → M'.status = 0 → M'.mode = EXPANDED → M'.k = M.k → XExt m M' →
      (∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) → room M ≤ room M' + c →
      CodeRep M'.heap M.top.toNat (NewIn M M') (ExpConst M'.heap tc) σ' M'.val e →
      ∃ n m'', ReachOff names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R) :
    ∃ n m'', ReachOff names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R := by
  rcases he.out with ⟨hst, hlt⟩ | ⟨e, hr, hst, hmode, hk, hroom, hag, hkinds, hcode⟩ |
      ⟨err, hr, hroom, hag, hfix, hsyn⟩
  · exact ⟨0, M', .refl _, he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inl ⟨hst, by omega⟩⟩
  · exact hok e hr hst hmode hk
      (hx.trans ⟨he.inv, hst, he.top_le, hag, hkinds, he.regs⟩) hag hroom hcode
  · refine ⟨0, M', .refl _, he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inr (Or.inr ⟨err, herr err hr, by omega,
        fun i hi => ?_, hx.fixed_end he.top_le hag hfix, hsyn⟩)⟩
    rw [hag i (hx.used hi), hx.agree i hi]

/-- `XEnd.bind` with a clause `Q` of the owner's end that holds when the status is not 0 and when
the owner's result is an error, such as the literals' clause of `XSpec`. -/
theorem XEnd.bindWith {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc : Nat}
    {m M M' : Machine} {σ σ' : List Var} {c cost : Nat} {r R : Except SyntaxError Expr}
    {Q : Machine → Prop} (hx : XExt m M) (he : XEnd t0 tc M M' σ' c r)
    (hc : room m + c ≤ room M + cost) (herr : ∀ err, r = .error err → R = .error err)
    (hQ : M'.status ≠ 0 → Q M') (hQe : ∀ err, R = .error err → Q M')
    (hok : ∀ e, r = .ok e → M'.status = 0 → M'.mode = EXPANDED → M'.k = M.k → XExt m M' →
      (∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) → room M ≤ room M' + c →
      CodeRep M'.heap M.top.toNat (NewIn M M') (ExpConst M'.heap tc) σ' M'.val e →
      ∃ n m'', ReachOff names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R ∧ Q m'') :
    ∃ n m'', ReachOff names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R ∧ Q m'' := by
  rcases he.out with ⟨hst, hlt⟩ | ⟨e, hr, hst, hmode, hk, hroom, hag, hkinds, hcode⟩ |
      ⟨err, hr, hroom, hag, hfix, hsyn⟩
  · exact ⟨0, M', .refl _, ⟨he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inl ⟨hst, by omega⟩⟩,
      hQ (by rw [hst]; decide)⟩
  · exact hok e hr hst hmode hk
      (hx.trans ⟨he.inv, hst, he.top_le, hag, hkinds, he.regs⟩) hag hroom hcode
  · refine ⟨0, M', .refl _, ⟨he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inr (Or.inr ⟨err, herr err hr, by omega,
        fun i hi => ?_, hx.fixed_end he.top_le hag hfix, hsyn⟩)⟩, hQe err (herr err hr)⟩
    rw [hag i (hx.used hi), hx.agree i hi]

/-- The end of an expansion whose last step returns the code `v` above the start's frames. -/
theorem XEnd.ok {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {e : Expr}
    (ht0 : 1 ≤ t0) (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (hmode : M.mode = EXPANDED) (hk : M.k = m.k)
    (hcost : room m ≤ room M + cost)
    (hcode : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ M.val e) :
    XEnd t0 tc m M σ cost (.ok e) :=
  ⟨hx.inv, hx.regs, hx.top, fun i h1 h2 => hx.noSyms ht0 hns i h1 h2, hx.plain,
    Or.inr (Or.inl ⟨e, rfl, hx.live, hmode, hk, hcost, hx.agree, hx.kinds, hcode⟩)⟩

/-- The end of an expansion whose last step signals a syntax error. -/
theorem XEnd.error {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {err : SyntaxError}
    (ht0 : 1 ≤ t0) (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err)
    (hroom : room m ≤ room M + cost) :
    XEnd t0 tc m (syntaxError M entry detail) σ cost (.error err) := by
  obtain ⟨v, st, md, e, hend⟩ := syntaxError_end hx.live entry detail hne he
  rw [e] at hend ⊢
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms ht0 hns i h1 h2, hx.plain,
    Or.inr (Or.inr ⟨err, rfl, hroom, hx.agree, hx.fixed, hend⟩)⟩

/-! ## Data -/

theorem DatumRep.pair_inv {h : Array Slot} {t : Nat} {w : UInt64} {a d : Datum}
    (hd : DatumRep h t w (.pair a d)) : ∃ i n, Obj t w i ∧ (h[i]!).kind = mkKind K_PAIR 0 n ∧
      DatumRep h t (h[i]!).a a ∧ DatumRep h t (h[i]!).b d := by
  cases hd with
  | pair ho hk ha hd => exact ⟨_, _, ho, hk, ha, hd⟩

theorem MixRep.pair_inv {h : Array Slot} {tc t : Nat} {w : UInt64} {a d : Datum}
    (htc : tc ≤ t) (hd : MixRep h tc t w (.pair a d)) :
    ∃ i n, Obj t w i ∧ (h[i]!).kind = mkKind K_PAIR 0 n ∧ DatumRep h tc (h[i]!).a a ∧
      MixRep h tc t (h[i]!).b d := by
  cases hd with
  | dat hd =>
    obtain ⟨i, n, ho, hk, ha, hb⟩ := hd.pair_inv
    exact ⟨i, n, ho.mono htc, hk, ha, .dat hb⟩
  | pair ho hk ha hd => exact ⟨_, _, ho, hk, ha, hd⟩

theorem fa_at (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fa h (ref i) = (h[i]!).a := by
  unfold fa; rw [slotAt_ref h hi]

theorem fb_at (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fb h (ref i) = (h[i]!).b := by
  unfold fb; rw [slotAt_ref h hi]

theorem fc_at (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fc h (ref i) = (h[i]!).c := by
  unfold fc; rw [slotAt_ref h hi]

theorem fd_at (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fd h (ref i) = (h[i]!).d := by
  unfold fd; rw [slotAt_ref h hi]

end Demos.Scheme.Refinement
