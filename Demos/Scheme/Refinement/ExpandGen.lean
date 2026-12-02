module

public import Demos.Scheme.Refinement.ExpandBase

@[expose] public section

/-! The induction of part R2.  `ExpanderSpec` follows from `XSpec`, a statement of every datum that
generalizes it in two ways.  The constants of the code are data below a bound `tc` that may lie
below the start's allocation index, so that a subexpansion, which starts above its owner's nodes,
yields constants that its owner's statement accepts.  In mode `EXP_QQ`, the datum may be a list of
fresh pairs above `tc` whose cars are data below it (`MixRep`), the list that the quasiquotation of a
vector builds of the vector's elements.  The end `XEnd` adds that every slot the expansion allocates
is a code node, a frame, or a pair (`NewKind`), so that the symbols, strings, and chunks of the
start keep their relations.

`XExt m M` is the extension of a start `m` along an expansion's successful steps, and `Spent` is
the state after an allocation failed: every later allocation fails again, so the rest of the step
keeps the shape and the outcome *out of space*. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Statements -/

/-- The kind of a slot that an expansion allocates: a code node, a frame, or a pair. -/
def NewKind (kind : UInt64) : Prop :=
  kindByte kind = K_CODE ∨ kindByte kind = K_FRAME ∨ kindByte kind = K_PAIR

/-- A datum, or a list of pairs below `t` whose cars are data below `tc`. -/
inductive MixRep (h : Array Slot) (tc t : Nat) : UInt64 → Datum → Prop
  | dat {w d} : DatumRep h tc w d → MixRep h tc t w d
  | pair {w i n a d} : Obj t w i → (h[i]!).kind = mkKind K_PAIR 0 n → DatumRep h tc (h[i]!).a a →
      MixRep h tc t (h[i]!).b d → MixRep h tc t w (.pair a d)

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

/-- The end of an expansion with the constants below `tc`.  Every slot below the end's index that
the expansion allocated or whose kind changed links to no chunk. -/
structure XEnd (t0 tc : Nat) (m m' : Machine) (σ : List Var) (cost : Nat)
    (r : Except SyntaxError Expr) : Prop where
  inv : Inv m'
  regs : ExpRegs m m'
  top_le : m.top.toNat ≤ m'.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < m'.top.toNat → kindByte (m'.heap[i]!).kind ≠ K_SYMBOL
  plain : ∀ i, i < m'.top.toNat → (m.top.toNat ≤ i ∨ (m'.heap[i]!).kind ≠ (m.heap[i]!).kind) →
    NoLink (kindByte (m'.heap[i]!).kind)
  out : (m'.status = S_SPACE ∧ m.cap.toNat < m.top.toNat + cost) ∨
    (∃ e, r = .ok e ∧ m'.status = 0 ∧ m'.mode = EXPANDED ∧ m'.k = m.k ∧
      m'.top.toNat ≤ m.top.toNat + cost ∧ (∀ i < m.top.toNat, m'.heap[i]! = m.heap[i]!) ∧
      (∀ i, m.top.toNat ≤ i → i < m'.top.toNat → NewKind (m'.heap[i]!).kind) ∧
      CodeRep m'.heap m.top.toNat m'.top.toNat (ExpConst m'.heap tc) σ m'.val e) ∨
    (∃ err, r = .error err ∧ m'.status ≠ 0 ∧ (∀ i < m.top.toNat, m'.heap[i]! = m.heap[i]!) ∧
      SynErr m'.heap m'.top.toNat m'.status m'.detail err)

/-- The generalized statement for one datum. -/
def XSpec (d : Datum) : Prop :=
  ∀ (names : Array UInt64) (src : LeanExe.Bytes) (t0 tc : Nat) (m : Machine) (σ : List Var)
    (r : Except SyntaxError Expr), XStart t0 tc m d σ → modeResult m.mode m.nargs d = some r →
    ∃ n m', Reach names src n m m' ∧ XEnd t0 tc m m' σ (expCost d) r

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
    (hs : ExpStart t0 m d σ) : XStart t0 m.top.toNat m d σ :=
  ⟨hs.inv, hs.live, hs.t0_pos, hs.t0_le, le_rfl, hs.noSyms, hs.syms, .dat hs.data,
    fun _ => hs.data, hs.scope, hs.len, hs.depth⟩

theorem XEnd.toExpEnd {t0 : Nat} {m m' : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} (he : XEnd t0 m.top.toNat m m' σ cost r) :
    ExpEnd t0 m m' σ cost r := by
  refine ⟨he.inv, he.regs, he.top_le, he.noSyms, fun i h1 h2 => he.plain i h2 (Or.inl h1), ?_⟩
  rcases he.out with h | ⟨e, h1, h2, h3, h4, h5, h6, _, h8⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, h1, h2, h3, h4, h5, h6, h8⟩)
  · exact Or.inr (Or.inr h)

theorem expanderSpec_of (h : ∀ d, XSpec d) : ExpanderSpec := by
  intro names src t0 d m σ r hs hr
  obtain ⟨n, m', hrun, he⟩ := h d names src t0 m.top.toNat m σ r (XStart.of_expStart hs) hr
  exact ⟨n, m', hrun, he.toExpEnd⟩

/-! ## Registers -/

theorem ExpRegs.iff {m M : Machine} : ExpRegs m M ↔
    (M.out = m.out ∧ M.cap = m.cap ∧ M.outLen = m.outLen ∧ M.outCap = m.outCap ∧
      M.pos = m.pos ∧ M.args = m.args ∧ M.forms = m.forms ∧ M.syms = m.syms ∧ M.aux = m.aux ∧
      M.runMode = m.runMode ∧ M.host = m.host ∧ M.req = m.req ∧ M.reqPort = m.reqPort ∧
      M.reqStart = m.reqStart ∧ M.reqLen = m.reqLen ∧ M.reqMode = m.reqMode ∧
      M.outMark = m.outMark ∧ M.inBase = m.inBase ∧ M.lcol = m.lcol ∧ M.lpos = m.lpos ∧
      M.tloc = m.tloc ∧ M.flags = m.flags ∧ M.free = m.free ∧ M.nfree = m.nfree) := by
  cases m; cases M
  simp only [ExpRegs, Machine.mk.injEq]
  constructor
  · intro h; simp only [h, and_self]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, and_self]

theorem ExpRegs.refl (m : Machine) : ExpRegs m m := rfl

theorem ExpRegs.trans {m M M' : Machine} (h1 : ExpRegs m M) (h2 : ExpRegs M M') :
    ExpRegs m M' := by
  rw [ExpRegs.iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
    b21, b22, b23, b24⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24⟩

theorem ExpRegs.cap {m M : Machine} (h : ExpRegs m M) : M.cap = m.cap := (ExpRegs.iff.mp h).2.1

/-! ## Extensions along successful steps -/

/-- `M` follows the start `m` along successful steps: the slots below the start are unchanged,
and every slot above it is a code node, a frame, or a pair. -/
structure XExt (m M : Machine) : Prop where
  inv : Inv M
  live : M.status = 0
  top : m.top.toNat ≤ M.top.toNat
  agree : ∀ i < m.top.toNat, M.heap[i]! = m.heap[i]!
  kinds : ∀ i, m.top.toNat ≤ i → i < M.top.toNat → NewKind (M.heap[i]!).kind
  regs : ExpRegs m M

namespace XExt

theorem refl {m : Machine} (hm : Inv m) (hl : m.status = 0) : XExt m m :=
  ⟨hm, hl, le_rfl, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by omega), rfl⟩

theorem trans {m M M' : Machine} (h1 : XExt m M) (h2 : XExt M M') : XExt m M' := by
  refine ⟨h2.inv, h2.live, le_trans h1.top h2.top, fun i hi => ?_, fun i hi hi' => ?_,
    h1.regs.trans h2.regs⟩
  · rw [h2.agree i (by have := h1.top; omega), h1.agree i hi]
  · by_cases e : i < M.top.toNat
    · rw [h2.agree i e]; exact h1.kinds i hi e
    · exact h2.kinds i (by omega) hi'

/-- The registers of the expander may change. -/
theorem upd {m M : Machine} (hx : XExt m M) (x env val nargs mode k : UInt64) :
    XExt m { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds,
    hx.regs.trans rfl⟩

theorem noSyms {t0 : Nat} {m M : Machine}
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL := by
  intro i hi hi'
  by_cases e : i < m.top.toNat
  · rw [hx.agree i e]; exact hns i hi e
  · rcases hx.kinds i (by omega) hi' with h | h | h <;> rw [h] <;> decide

/-- A successful allocation of a slot of a new kind. -/
theorem alloc {m M : Machine} (hx : XExt m M) (h : M.top < M.cap) {kind : UInt64}
    (hk : NewKind kind) (a b c d : UInt64) : XExt m (allocSlot M kind a b c d) := by
  have hM := hx.inv
  have htop := allocSlot_top hM h kind a b c d
  refine ⟨allocSlot_inv hM _ _ _ _ _, by rw [allocSlot_ok hM.free h]; exact hx.live,
    by rw [htop]; have := hx.top; omega,
    fun i hi => ?_, fun i hi hi' => ?_, ?_⟩
  · rw [allocSlot_get_lt hM _ _ _ _ _ (by have := hx.top; omega)]; exact hx.agree i hi
  · rw [allocSlot_get hM h]
    by_cases e : i = M.top.toNat
    · rw [if_pos e]; exact hk
    · rw [if_neg e]; exact hx.kinds i hi (by omega)
  · rw [allocSlot_ok hM.free h]; exact hx.regs.trans rfl

/-- A write of a slot that the steps allocated, with a slot of a new kind. -/
theorem write {m M : Machine} (hx : XExt m M) {i : Nat} (hi : m.top.toNat ≤ i)
    (s : Slot) (hk : NewKind s.kind) : XExt m { M with heap := M.heap.set! i s } := by
  have hM := hx.inv
  refine ⟨inv_set hM i s, hx.live, hx.top, fun j hj => ?_, fun j hj hj' => ?_, hx.regs.trans rfl⟩
  · show (M.heap.set! i s)[j]! = _
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz, if_neg (by omega)]; exact hx.agree j hj
    · rw [set_get_out hsz]; exact hx.agree j hj
  · show NewKind ((M.heap.set! i s)[j]!).kind
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz]
      by_cases e : j = i
      · rw [if_pos e]; exact hk
      · rw [if_neg e]; exact hx.kinds j hj hj'
    · rw [set_get_out hsz]; exact hx.kinds j hj hj'

end XExt

theorem NewKind.code (sub : UInt64) (hs : sub < 65536 := by decide) : NewKind (codeKind sub) :=
  Or.inl (kindByte_codeKind sub hs)

theorem NewKind.frame (sub n : UInt64) (hs : sub < 65536 := by decide) :
    NewKind (mkKind K_FRAME sub n) :=
  Or.inr (Or.inl (kindByte_frame sub n hs))

theorem NewKind.noLink {kind : UInt64} (hk : NewKind kind) : NoLink (kindByte kind) := by
  rcases hk with h | h | h <;> rw [h] <;> decide

/-- Every slot below `M`'s index that the steps from `m` allocated or whose kind they changed links
to no chunk. -/
theorem XExt.plain {m M : Machine} (hx : XExt m M) : ∀ i, i < M.top.toNat →
    (m.top.toNat ≤ i ∨ (M.heap[i]!).kind ≠ (m.heap[i]!).kind) →
    NoLink (kindByte (M.heap[i]!).kind) := by
  intro i hi hc
  by_cases e : i < m.top.toNat
  · exfalso
    rcases hc with hc | hc
    · omega
    · exact hc (by rw [hx.agree i e])
  · exact (hx.kinds i (by omega) hi).noLink

/-- The slots that link to no chunk after a run from `M` that extends `m` along successful
steps. -/
theorem XExt.plain_trans {m M M' : Machine} (hx : XExt m M)
    (hp : ∀ i, i < M'.top.toNat → (M.top.toNat ≤ i ∨ (M'.heap[i]!).kind ≠ (M.heap[i]!).kind) →
      NoLink (kindByte (M'.heap[i]!).kind)) :
    ∀ i, i < M'.top.toNat → (m.top.toNat ≤ i ∨ (M'.heap[i]!).kind ≠ (m.heap[i]!).kind) →
      NoLink (kindByte (M'.heap[i]!).kind) := by
  intro i hi hc
  by_cases h1 : M.top.toNat ≤ i ∨ (M'.heap[i]!).kind ≠ (M.heap[i]!).kind
  · exact hp i hi h1
  · obtain ⟨h2, h3⟩ := not_or.mp h1
    have e : (M'.heap[i]!).kind = (M.heap[i]!).kind := Decidable.byContradiction h3
    rw [e]
    by_cases h4 : m.top.toNat ≤ i
    · exact (hx.kinds i h4 (by omega)).noLink
    · exfalso
      rcases hc with hc | hc
      · exact h4 hc
      · exact hc (by rw [e, hx.agree i (by omega)])

/-! ## Transfers of the start's relations -/

theorem DatumRep.ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat)
    {w : UInt64} {d : Datum} (hd : DatumRep m.heap tc w d) : DatumRep M.heap tc w d :=
  hd.same (DataSame.of_agree fun i hi => hx.agree i (by omega))

theorem SymObj.ext {t : Nat} {m M : Machine} (hx : XExt m M) (ht : t ≤ m.top.toNat)
    {w : UInt64} {s : Sym} (hs : SymObj m.heap t w s) : SymObj M.heap t w s :=
  hs.same (DataSame.of_agree fun i hi => hx.agree i (by omega))

theorem ScopeRep.ext {m M : Machine} (hx : XExt m M) {w : UInt64} {σ : List Var}
    (hs : ScopeRep m.heap m.top.toNat w σ) : ScopeRep M.heap M.top.toNat w σ :=
  (hs.same (DataSame.of_agree hx.agree)).keep (Keep.refl (fun _ => none) _ _) hx.top

theorem MixRep.ext {tc : Nat} {m M : Machine} (hx : XExt m M) (htc : tc ≤ m.top.toNat) :
    ∀ {w : UInt64} {d : Datum}, MixRep m.heap tc m.top.toNat w d →
      MixRep M.heap tc M.top.toNat w d
  | _, _, .dat hd => .dat (hd.ext hx htc)
  | _, _, .pair ho hk ha hd => by
    have e := hx.agree _ ho.2.2.1
    exact .pair (ho.mono hx.top) (by rw [e]; exact hk) (by rw [e]; exact ha.ext hx htc)
      (by rw [e]; exact MixRep.ext hx htc hd)

theorem not_newKind {kind k : UInt64} (hk : kindByte kind = k) (h1 : k ≠ K_CODE)
    (h2 : k ≠ K_FRAME) (h3 : k ≠ K_PAIR) : ¬ NewKind kind := by
  rintro (h | h | h) <;> rw [hk] at h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem lt_of_not_new {h : Array Slot} {lo lo' : Nat}
    (hk : ∀ i, lo' ≤ i → i < lo → NewKind (h[i]!).kind) {i : Nat} (hi : i < lo)
    (hn : ¬ NewKind (h[i]!).kind) : i < lo' := by
  by_cases e : i < lo'
  · exact e
  · exact absurd (hk i (by omega) hi) hn

theorem ChunkList.lower {h : Array Slot} {lo lo' : Nat}
    (hk : ∀ i, lo' ≤ i → i < lo → NewKind (h[i]!).kind) {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h lo ok c cs → ChunkList h lo' ok c cs
  | _, [], _ => trivial
  | _, _ :: _, ⟨ho, hkb, hok, hrest⟩ =>
    ⟨⟨ho.1, ho.2.1, lt_of_not_new hk ho.2.2.1 (not_newKind hkb (by decide) (by decide)
      (by decide)), ho.2.2.2⟩, hkb, hok, ChunkList.lower hk hrest⟩

/-- A symbol, its spelling, and its chunks are no code node, frame, or pair, so a symbol below
`lo` lies below `lo'` when every slot between them is one. -/
theorem SymAt.lower {h : Array Slot} {lo lo' : Nat}
    (hk : ∀ i, lo' ≤ i → i < lo → NewKind (h[i]!).kind) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt h lo w i s) : SymAt h lo' w i s := by
  obtain ⟨ho, hkind, j, cs, ⟨hoj, hkj, haj, hn, hlen, hcl⟩, hbytes⟩ := hs
  have k1 : kindByte (h[i]!).kind = K_SYMBOL := by rw [hkind]; exact kindByte_symbol _ (kwCode_lt s)
  have k2 : kindByte (h[j]!).kind = K_STRING := by rw [hkj]; exact kindByte_flagged _ _ (by decide)
  have i1 := lt_of_not_new hk ho.2.2.1 (not_newKind k1 (by decide) (by decide) (by decide))
  have i2 := lt_of_not_new hk hoj.2.2.1 (not_newKind k2 (by decide) (by decide) (by decide))
  exact ⟨⟨ho.1, ho.2.1, i1, ho.2.2.2⟩, hkind, j, cs,
    ⟨⟨hoj.1, hoj.2.1, i2, hoj.2.2.2⟩, hkj, haj, hn, hlen, hcl.lower hk⟩, hbytes⟩

theorem SymObj.lower {h : Array Slot} {lo lo' : Nat}
    (hk : ∀ i, lo' ≤ i → i < lo → NewKind (h[i]!).kind) {w : UInt64} {s : Sym}
    (hs : SymObj h lo w s) : SymObj h lo' w s :=
  let ⟨i, hi⟩ := hs; ⟨i, hi.lower hk⟩

theorem SymAt.back {m M : Machine} (hx : XExt m M) {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt M.heap M.top.toNat w i s) : SymAt m.heap m.top.toNat w i s :=
  (hs.lower hx.kinds).same (DataSame.of_agree fun j hj => (hx.agree j hj).symm)

theorem SymsUnique.ext {m M : Machine} (hu : SymsUnique m.heap m.top.toNat) (hx : XExt m M) :
    SymsUnique M.heap M.top.toNat :=
  fun i j s hi hj => hu i j s (hi.back hx) (hj.back hx)

/-- The start of a subexpansion from a machine that extends the owner's start. -/
theorem XStart.sub {t0 tc : Nat} {m M : Machine} {d d' : Datum} {σ σ' : List Var}
    (hs : XStart t0 tc m d σ) (hx : XExt m M) (hdat : MixRep M.heap tc M.top.toNat M.x d')
    (hdatum : M.mode ≠ EXP_QQ → DatumRep M.heap tc M.x d')
    (hsc : ScopeRep M.heap M.top.toNat M.env σ') (hlen : σ'.length + datumSize d' < 2 ^ 24)
    (hdepth : M.mode = EXP_QQ → M.nargs.toNat + datumSize d' < 2 ^ 32) : XStart t0 tc M d' σ' :=
  ⟨hx.inv, hx.live, hs.t0_pos, hs.t0_le, le_trans hs.tc_le hx.top, hx.noSyms hs.noSyms,
    hs.syms.ext hx, hdat, hdatum, hsc, hlen, hdepth⟩

/-! ## Constants and code after later writes -/

theorem ExpConst.same {h h' : Array Slot} {tc : Nat} (hag : ∀ i < tc, h'[i]! = h[i]!)
    {i : Nat} {w : UInt64} {k : Const} (hk : ExpConst h tc i w k) : ExpConst h' tc i w k := by
  cases k with
  | datum d => exact DatumRep.same (DataSame.of_agree hag) hk
  | lit _ => exact hk
  | undefined => exact hk
  | unspecified => exact hk
  | prim _ => exact hk

/-- Code in a range of slots survives a change of the arena that keeps those slots and the slots
below the range. -/
theorem CodeRep.keepRange {h h' : Array Slot} {tc lo hi : Nat} (htc : tc ≤ lo)
    (hbelow : ∀ i < lo, h'[i]! = h[i]!) (hrange : ∀ i, lo ≤ i → i < hi → h'[i]! = h[i]!)
    {σ : List Var} {w : UInt64} {e : Expr} (hc : CodeRep h lo hi (ExpConst h tc) σ w e) :
    CodeRep h' lo hi (ExpConst h' tc) σ w e :=
  CodeRep.frame (fun i h1 h2 _ => hrange i h1 h2)
    (fun _ _ hs => hs.same (DataSame.of_agree hbelow))
    (fun _ _ _ _ _ hk => hk.same fun i hi => hbelow i (by omega)) hc

theorem ChainRep.keepRange {h h' : Array Slot} {tc lo hi : Nat} (htc : tc ≤ lo)
    (hbelow : ∀ i < lo, h'[i]! = h[i]!) (hrange : ∀ i, lo ≤ i → i < hi → h'[i]! = h[i]!)
    {σ : List Var} {w : UInt64} {es : List Expr} (hc : ChainRep h lo hi (ExpConst h tc) σ w es) :
    ChainRep h' lo hi (ExpConst h' tc) σ w es :=
  ChainRep.frame (fun i h1 h2 _ => hrange i h1 h2)
    (fun _ _ hs => hs.same (DataSame.of_agree hbelow))
    (fun _ _ _ _ _ hk => hk.same fun i hi => hbelow i (by omega)) hc

/-! ## The state after a failed allocation -/

/-- After an allocation failed: the outcome *out of space*, the index at most `B`, and the shape
and the registers of the start. -/
structure Spent (t0 : Nat) (m : Machine) (B : Nat) (M : Machine) : Prop where
  inv : Inv M
  regs : ExpRegs m M
  top_le : m.top.toNat ≤ M.top.toNat
  noSyms : ∀ i, t0 ≤ i → i < M.top.toNat → kindByte (M.heap[i]!).kind ≠ K_SYMBOL
  plain : ∀ i, i < M.top.toNat → (m.top.toNat ≤ i ∨ (M.heap[i]!).kind ≠ (m.heap[i]!).kind) →
    NoLink (kindByte (M.heap[i]!).kind)
  status : M.status = S_SPACE
  full : ¬ M.top < M.cap
  bound : M.top.toNat ≤ B

namespace Spent

variable {t0 B : Nat} {m M : Machine}

theorem of_full {M0 : Machine} (hx : XExt m M0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : ¬ M0.top < M0.cap) (kind a b c d : UInt64) :
    Spent t0 m M0.top.toNat (allocSlot M0 kind a b c d) := by
  rw [allocSlot_full hx.inv.free h, fail_of_zero hx.live]
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms hns i h1 h2, hx.plain, rfl, h, le_rfl⟩

theorem alloc (hs : Spent t0 m B M) (kind a b c d : UInt64) :
    Spent t0 m B (allocSlot M kind a b c d) := by
  rw [allocSlot_full hs.inv.free hs.full, fail_of_status (by rw [hs.status]; decide)]; exact hs

theorem fail (hs : Spent t0 m B M) (st d : UInt64) : Spent t0 m B (Machine.fail M st d) := by
  rw [fail_of_status (by rw [hs.status]; decide)]; exact hs

theorem upd (hs : Spent t0 m B M) (x env val nargs mode k : UInt64) :
    Spent t0 m B { M with x := x, env := env, val := val, nargs := nargs, mode := mode, k := k } :=
  ⟨hs.inv.of_eq rfl rfl rfl rfl rfl rfl rfl, hs.regs.trans rfl, hs.top_le, hs.noSyms, hs.plain,
    hs.status, hs.full, hs.bound⟩

theorem write (hs : Spent t0 m B M) (i : Nat) (s : Slot)
    (hk : (¬ kindByte s.kind = K_SYMBOL ∧ NoLink (kindByte s.kind)) ∨
      s.kind = (M.heap[i]!).kind) :
    Spent t0 m B { M with heap := M.heap.set! i s } := by
  refine ⟨inv_set hs.inv i s, hs.regs.trans rfl, hs.top_le, fun j hj hj' => ?_,
    fun j hj hc => ?_, hs.status, hs.full, hs.bound⟩
  · show kindByte ((M.heap.set! i s)[j]!).kind ≠ K_SYMBOL
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz]
      by_cases e : j = i
      · rw [if_pos e]
        rcases hk with hk | hk
        · exact hk.1
        · rw [hk, ← e]; exact hs.noSyms j hj hj'
      · rw [if_neg e]; exact hs.noSyms j hj hj'
    · rw [set_get_out hsz]; exact hs.noSyms j hj hj'
  · show NoLink (kindByte ((M.heap.set! i s)[j]!).kind)
    change j < M.top.toNat at hj
    change m.top.toNat ≤ j ∨ ((M.heap.set! i s)[j]!).kind ≠ (m.heap[j]!).kind at hc
    by_cases hsz : i < M.heap.size
    · rw [set_get hsz] at hc ⊢
      by_cases e : j = i
      · rw [if_pos e] at hc ⊢
        rcases hk with hk | hk
        · exact hk.2
        · rw [hk] at hc ⊢; rw [← e] at hc ⊢; exact hs.plain j hj hc
      · rw [if_neg e] at hc ⊢; exact hs.plain j hj hc
    · rw [set_get_out hsz] at hc ⊢; exact hs.plain j hj hc

theorem setA (hs : Spent t0 m B M) (v w : UInt64) : Spent t0 m B (Machine.setA M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setB (hs : Spent t0 m B M) (v w : UInt64) : Spent t0 m B (Machine.setB M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setC (hs : Spent t0 m B M) (v w : UInt64) : Spent t0 m B (Machine.setC M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setD (hs : Spent t0 m B M) (v w : UInt64) : Spent t0 m B (Machine.setD M v w) :=
  hs.write _ _ (Or.inr rfl)

theorem setCount (hs : Spent t0 m B M) (fr sub n : UInt64) (hsub : sub < 65536 := by decide) :
    Spent t0 m B (Machine.setCount M fr sub n) :=
  hs.write _ _ (Or.inl (by
    show ¬ kindByte (mkKind K_FRAME sub n) = _ ∧ NoLink (kindByte (mkKind K_FRAME sub n))
    rw [kindByte_frame sub n hsub]; decide))

theorem node (hs : Spent t0 m B M) (sub a b c : UInt64) :
    Spent t0 m B (Machine.node M sub a b c) := hs.alloc _ _ _ _ _

theorem pushFrame (hs : Spent t0 m B M) (sub b c d : UInt64) :
    Spent t0 m B (Machine.pushFrame M sub b c d) := by
  rw [pushFrame_eq]; exact (hs.alloc _ _ _ _ _).upd _ _ _ _ _ _

theorem pushFrameN (hs : Spent t0 m B M) (sub n b c d : UInt64) :
    Spent t0 m B (Machine.pushFrameN M sub n b c d) := (hs.alloc _ _ _ _ _).upd _ _ _ _ _ _

theorem ite {c : Prop} [Decidable c] {M1 M2 : Machine} (h1 : c → Spent t0 m B M1)
    (h2 : ¬ c → Spent t0 m B M2) : Spent t0 m B (if c then M1 else M2) := by
  by_cases e : c
  · rw [if_pos e]; exact h1 e
  · rw [if_neg e]; exact h2 e

/-- The outcome *out of space* as an end of the expansion. -/
theorem xend {tc cost : Nat} {σ : List Var} {r : Except SyntaxError Expr}
    (hs : Spent t0 m B M) (hB : B < m.top.toNat + cost) : XEnd t0 tc m M σ cost r := by
  have hc : M.cap = m.cap := hs.regs.cap
  have : M.cap.toNat ≤ M.top.toNat := by
    have := hs.full; simp only [UInt64.lt_iff_toNat_lt] at this; omega
  refine ⟨hs.inv, hs.regs, hs.top_le, hs.noSyms, hs.plain, Or.inl ⟨hs.status, ?_⟩⟩
  rw [← hc]; have := hs.bound; omega

end Spent

/-! ## Sequencing a subexpansion -/

/-- The owner's end after a subexpansion from `M`, which extends the owner's start `m`: the
subexpansion's outcome *out of space* and its errors end the owner, and its code continues it. -/
theorem XEnd.bind {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc : Nat} {m M M' : Machine}
    {σ σ' : List Var} {c cost : Nat} {r R : Except SyntaxError Expr}
    (hx : XExt m M) (he : XEnd t0 tc M M' σ' c r) (hc : M.top.toNat + c ≤ m.top.toNat + cost)
    (herr : ∀ err, r = .error err → R = .error err)
    (hok : ∀ e, r = .ok e → M'.status = 0 → M'.mode = EXPANDED → M'.k = M.k → XExt m M' →
      (∀ i < M.top.toNat, M'.heap[i]! = M.heap[i]!) → M'.top.toNat ≤ M.top.toNat + c →
      CodeRep M'.heap M.top.toNat M'.top.toNat (ExpConst M'.heap tc) σ' M'.val e →
      ∃ n m'', Reach names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R) :
    ∃ n m'', Reach names src n M' m'' ∧ XEnd t0 tc m m'' σ cost R := by
  have hcap : M.cap = m.cap := hx.regs.cap
  rcases he.out with ⟨hst, hlt⟩ | ⟨e, hr, hst, hmode, hk, htop, hag, hkinds, hcode⟩ |
      ⟨err, hr, hst, hag, hsyn⟩
  · refine ⟨0, M', .refl _, he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inl ⟨hst, ?_⟩⟩
    rw [← hcap]; omega
  · refine hok e hr hst hmode hk ⟨he.inv, hst, le_trans hx.top he.top_le, fun i hi => ?_,
      fun i hi hi' => ?_, hx.regs.trans he.regs⟩ hag htop hcode
    · rw [hag i (by have := hx.top; omega)]; exact hx.agree i hi
    · by_cases e' : i < M.top.toNat
      · rw [hag i e']; exact hx.kinds i hi e'
      · exact hkinds i (by omega) hi'
  · refine ⟨0, M', .refl _, he.inv, hx.regs.trans he.regs, le_trans hx.top he.top_le,
      he.noSyms, hx.plain_trans he.plain, Or.inr (Or.inr ⟨err, herr err hr, hst, fun i hi => ?_,
        hsyn⟩)⟩
    rw [hag i (by have := hx.top; omega)]; exact hx.agree i hi

/-- The end of an expansion whose last step returns the code `v` above the start's frames. -/
theorem XEnd.ok {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {e : Expr}
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (hmode : M.mode = EXPANDED) (hk : M.k = m.k)
    (hcost : M.top.toNat ≤ m.top.toNat + cost)
    (hcode : CodeRep M.heap m.top.toNat M.top.toNat (ExpConst M.heap tc) σ M.val e) :
    XEnd t0 tc m M σ cost (.ok e) :=
  ⟨hx.inv, hx.regs, hx.top, fun i h1 h2 => hx.noSyms hns i h1 h2, hx.plain,
    Or.inr (Or.inl ⟨e, rfl, hx.live, hmode, hk, hcost, hx.agree, hx.kinds, hcode⟩)⟩

/-- The end of an expansion whose last step signals a syntax error. -/
theorem XEnd.error {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {err : SyntaxError}
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err) :
    XEnd t0 tc m (syntaxError M entry detail) σ cost (.error err) := by
  have e : syntaxError M entry detail =
      { M with status := S_SYNTAX + entry, detail := detail, mode := DONE } := fail_eq hx.live _ _
  rw [e]
  exact ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl rfl, hx.regs.trans rfl, hx.top,
    fun i h1 h2 => hx.noSyms hns i h1 h2, hx.plain, Or.inr (Or.inr ⟨err, rfl, hne, hx.agree, he⟩)⟩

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
