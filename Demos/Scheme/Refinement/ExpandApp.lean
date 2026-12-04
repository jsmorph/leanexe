module

public import Demos.Scheme.Refinement.ExpandForms

@[expose] public section

/-! The cases of part R2 for the atoms, the calls, `quote`, `if`, `set!`, `begin`, and the special
forms that end in one step with a syntax error.  An atom ends in one step.  A call whose operator
is a variable builds the node `C_APP` with the variable's code in its first step, and a call whose
operator is another datum expands the operator under a frame `X_APPOP` first; both then walk the
operands under a frame `X_ARGS`.  `quote` makes a constant node, `if` walks its three parts under a
frame `X_IF`, `set!` expands its expression under a frame `X_SET`, and `begin` walks its body under
a frame `X_BEGIN` and returns the code of `((lambda () body))`.  The literals of each code take
disjoint slots of the representation of the form's datum (`LitsIn`): those of a call's operator
and operands, and those of the elements of a walk, lie in disjoint parts of it. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim kw)

namespace XApp

/-! ## Steps -/

theorem result_eq {m : Machine} {d : Datum} {r : Except SyntaxError Expr} (hm : m.mode = EXPAND)
    (hr : modeResult m.mode m.nargs d = some r) : r = Demos.Scheme.Semantics.expand d := by
  rw [modeResult_expand hm] at hr; exact (Option.some.inj hr).symm

theorem reach_expand (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hl : m.status = 0) (hm : m.mode = EXPAND) : ReachOff names src 1 m (expandStep m) := by
  rw [← step_EXPAND names src hm]
  exact ReachOff.one hl (by rw [hm]; decide)
    ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩

theorem reach_return (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hl : m.status = 0) (hm : m.mode = EXPANDED) : ReachOff names src 1 m (expandReturn m) := by
  rw [← step_EXPANDED names src hm]
  exact ReachOff.one hl (by rw [hm]; decide)
    ⟨by rw [hm]; decide, by rw [hm]; decide, by rw [hm]; decide⟩

/-- The location that `expandStep` gives `loc` at a list: the list's count, or `loc` when the count
is 0. -/
def loc1 (m : Machine) : UInt64 :=
  if countOf (slotAt m.heap m.x).kind != 0 then countOf (slotAt m.heap m.x).kind else m.loc

theorem loc_ite (M : Machine) (c : UInt64) :
    (if c != 0 then { M with loc := c } else M) = { M with loc := if c != 0 then c else M.loc } := by
  split <;> rfl

theorem loc_if (m : Machine) :
    (if countOf (slotAt m.heap m.x).kind != 0 then
      { m with loc := countOf (slotAt m.heap m.x).kind } else m) = { m with loc := loc1 m } :=
  loc_ite m _

theorem ext_loc {m M : Machine} (hx : XExt m M) (L : UInt64) : XExt m { M with loc := L } :=
  ⟨hx.inv.of_eq rfl rfl rfl rfl rfl rfl, hx.live, hx.top, hx.agree, hx.kinds, hx.regs.trans rfl⟩

/-! ## Words of data -/

theorem pair_parts {h : Array Slot} {t : Nat} {w : UInt64} {a b : Datum}
    (hd : DatumRep h t w (.pair a b)) :
    isPair h w = true ∧ DatumRep h t (fa h w) a ∧ DatumRep h t (fb h w) b := by
  obtain ⟨i, n, ho, _, ha, hb⟩ := hd.pair_inv
  refine ⟨by rw [isPair_datum hd]; rfl, ?_, ?_⟩
  · rw [ho.1, fa_at _ ho.lt]; exact ha
  · rw [ho.1, fb_at _ ho.lt]; exact hb

theorem not_pair {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hp : ∀ a b, d ≠ .pair a b) : isPair h w = false := by
  rw [isPair_datum hd]
  cases d with
  | pair a b => exact absurd rfl (hp a b)
  | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]

theorem not_sym {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hs : ∀ s, d ≠ .sym s) : isKind h w K_SYMBOL = false := by
  rw [isKind_datum hd]
  cases d with
  | sym s => exact absurd rfl (hs s)
  | _ => simp [datumKind, K_PAIR, K_SYMBOL, K_STRING, K_VECTOR]

theorem nil_true {h : Array Slot} {t : Nat} {w : UInt64} (hd : DatumRep h t w .nil) :
    (w == NILV) = true := beq_iff_eq.mpr (hd.eq_nil.mpr rfl)

theorem nil_false {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum} (hd : DatumRep h t w d)
    (hn : d ≠ .nil) : (w == NILV) = false := beq_eq_false_iff_ne.mpr fun e => hn (hd.eq_nil.mp e)

/-! ## The first step of a list -/

theorem expandStep_kw {m : Machine} {t : Nat} {s : Sym} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym s) rest))
    (hk : Demos.Scheme.Semantics.isKeyword s = true) :
    expandStep m = expandForm { m with loc := loc1 m } (kwCode s) m.x := by
  obtain ⟨i, n, ho, hki, ha, hb⟩ := hd.pair_inv
  have hsym : SymObj m.heap t (m.heap[i]!).a s := ha.sym_inv
  have hp : isPair m.heap m.x = true := by rw [isPair_datum hd]; rfl
  have hks : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hfa : fa m.heap m.x = (m.heap[i]!).a := by rw [ho.1]; exact fa_at _ ho.lt
  have hfk : isKind m.heap (m.heap[i]!).a K_SYMBOL = true := by rw [isKind_datum ha]; rfl
  have hkw := hsym.keywordOf
  have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hk]
  unfold expandStep
  simp only [hp, hks, hfa, hfk, hkw, hne, ite_true, Bool.false_eq_true, ite_false, loc_if]

/-- The operands of a call after its node `app`: the code `app` for no operands, and otherwise a
first cell, the frame `X_ARGS` in the scope `envf M` of the machine `M` before the frame, and the
walk of the operands from the word `g M` of the machine `M` after it. -/
def argsStep (M : Machine) (app wl : UInt64) (g envf : Machine → UInt64) : Machine :=
  if wl == NILV then expanded M app
  else
    let M := node M C_CHAIN 0 NONE 0
    let cell := M.val
    let M := setB M app cell
    let M := pushFrame { M with env := envf M } X_ARGS app 0 0
    startList M cell (g M)

theorem expandStep_appSym {m : Machine} {t : Nat} {s : Sym} {rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair (.sym s) rest))
    (hk : Demos.Scheme.Semantics.isKeyword s = false) :
    expandStep m =
      let M := varCode { m with loc := loc1 m } (fa m.heap m.x)
      let M := nodeAt M C_APP (countOf (slotAt m.heap m.x).kind) M.val NONE 0
      argsStep M M.val (fb M.heap m.x) (fun M' => fb M'.heap m.x) (fun M' => M'.env) := by
  obtain ⟨i, n, ho, hki, ha, hb⟩ := hd.pair_inv
  have hp : isPair m.heap m.x = true := by rw [isPair_datum hd]; rfl
  have hks : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hfa : fa m.heap m.x = (m.heap[i]!).a := by rw [ho.1]; exact fa_at _ ho.lt
  have hfk : isKind m.heap (m.heap[i]!).a K_SYMBOL = true := by rw [isKind_datum ha]; rfl
  have hkw := ha.sym_inv.keywordOf
  have hz : (kwCode s != 0) = false := by simp [(kwCode_eq_zero s).mpr hk]
  unfold expandStep argsStep
  simp only [hp, hks, hfa, hfk, hkw, hz, ite_true, Bool.false_eq_true, ite_false, loc_if]

theorem expandStep_appGen {m : Machine} {t : Nat} {f rest : Datum}
    (hd : DatumRep m.heap t m.x (.pair f rest)) (hf : ∀ s, f ≠ .sym s) :
    expandStep m =
      { pushFrame (nodeAt { m with loc := loc1 m } C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE 0)
          X_APPOP (nodeAt { m with loc := loc1 m } C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE
            0).val
          (fb (nodeAt { m with loc := loc1 m } C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE
            0).heap m.x)
          (nodeAt { m with loc := loc1 m } C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE 0).env
        with x := fa m.heap m.x } := by
  obtain ⟨hp, hfd, _⟩ := pair_parts hd
  have hks : isKind m.heap m.x K_SYMBOL = false := by rw [isKind_datum hd]; rfl
  have hfk : isKind m.heap (fa m.heap m.x) K_SYMBOL = false := not_sym hfd hf
  unfold expandStep
  simp only [hp, hks, hfk, ite_true, Bool.false_eq_true, ite_false, loc_if]

/-! ## The frames that receive a code -/

theorem ret_if {M : Machine} {fr : Nat} {K b c d : UInt64} (hk : M.k = ref fr)
    (hfr : fr < 2 ^ 61) (hs : M.heap[fr]! = ⟨mkKind K_FRAME X_IF 0, K, b, c, d⟩) :
    expandReturn M = expanded { M with k := K } b := by
  unfold expandReturn
  simp only [hk, slotAt_ref _ hfr, hs, subOf_frame X_IF 0]
  rfl

theorem ret_set {M : Machine} {fr : Nat} {K b c d : UInt64} (hk : M.k = ref fr)
    (hfr : fr < 2 ^ 61) (hs : M.heap[fr]! = ⟨mkKind K_FRAME X_SET 0, K, b, c, d⟩) :
    expandReturn M = expanded (setB { M with k := K } b M.val) b := by
  unfold expandReturn
  simp only [hk, slotAt_ref _ hfr, hs, subOf_frame X_SET 0]
  rfl

theorem ret_appop {M : Machine} {fr : Nat} {K b c d : UInt64} (hk : M.k = ref fr)
    (hfr : fr < 2 ^ 61) (hs : M.heap[fr]! = ⟨mkKind K_FRAME X_APPOP 0, K, b, c, d⟩) :
    expandReturn M = argsStep (setA { M with k := K } b M.val) b c (fun _ => c) (fun _ => d) := by
  have e : expandReturn M = retAppOp M := by
    unfold expandReturn
    simp only [hk, slotAt_ref _ hfr, hs, subOf_frame X_APPOP 0]
    rfl
  rw [e]
  unfold retAppOp argsStep
  simp only [hk, slotAt_ref _ hfr, hs]

theorem ret_args {M : Machine} {fr : Nat} {K b c d : UInt64} (hk : M.k = ref fr)
    (hfr : fr < 2 ^ 61) (hs : M.heap[fr]! = ⟨mkKind K_FRAME X_ARGS 0, K, b, c, d⟩) :
    ∃ L, expandReturn M = if M.val == LISTIMPROPER then syntaxError { M with loc := L } M_IMPROPER 0
      else expanded { M with loc := L, k := K } b := by
  refine ⟨if countOf (slotAt M.heap b).kind != 0 then countOf (slotAt M.heap b).kind else M.loc, ?_⟩
  have hx : (X_ARGS == X_ARGS || X_ARGS == X_LAMBDA || X_ARGS == X_BEGIN || X_ARGS == X_LET ||
      X_ARGS == X_LETREC) = true := by decide
  have hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_ARGS 0, K, b, c, d⟩ := by
    rw [hk, slotAt_ref _ hfr, hs]
  unfold expandReturn
  simp only [hsl, subOf_frame X_ARGS 0, hx, ite_true, loc_ite]
  rfl

theorem ret_begin {M : Machine} {fr : Nat} {K b c d : UInt64} (hk : M.k = ref fr)
    (hfr : fr < 2 ^ 61) (hs : M.heap[fr]! = ⟨mkKind K_FRAME X_BEGIN 0, K, b, c, d⟩) :
    ∃ L, expandReturn M = if M.val == LISTIMPROPER then syntaxError { M with loc := L } M_BADFORM c
      else expanded (beginCore { M with loc := L, k := K } (fc M.heap b))
        (beginCore { M with loc := L, k := K } (fc M.heap b)).val := by
  refine ⟨if countOf (slotAt M.heap b).kind != 0 then countOf (slotAt M.heap b).kind else M.loc, ?_⟩
  have hx : (X_BEGIN == X_ARGS || X_BEGIN == X_LAMBDA || X_BEGIN == X_BEGIN || X_BEGIN == X_LET ||
      X_BEGIN == X_LETREC) = true := by decide
  have hsl : slotAt M.heap M.k = ⟨mkKind K_FRAME X_BEGIN 0, K, b, c, d⟩ := by
    rw [hk, slotAt_ref _ hfr, hs]
  unfold expandReturn
  simp only [hsl, subOf_frame X_BEGIN 0, hx, ite_true, loc_ite]
  rfl

/-! ## Allocations and writes -/

/-- `M'` follows `M`, an extension of the start `m`, by the allocation of the slot `s` at `i`. -/
structure Alloc (m M M' : Machine) (i : Nat) (s : Slot) : Prop where
  ext : XExt m M'
  slot : M'.heap[i]! = s
  other : ∀ j, j ≠ i → M'.heap[j]! = M.heap[j]!
  room : room M' + 1 = room M
  fresh : ¬ Used M.heap M.top.toNat i
  new : NewIn m M' i
  top : M.top.toNat ≤ M'.top.toNat
  pos : 1 ≤ i
  lt : i < 2 ^ 24
  val : M'.val = ref i
  env : M'.env = M.env
  x : M'.x = M.x
  mode : M'.mode = M.mode

theorem alloc_of {m M : Machine} (hx : XExt m M) (h : 0 < room M) {kind : UInt64}
    (hk : NewKind kind) (a b c d : UInt64) (hf : FixedSlot M.heap M.top.toNat ⟨kind, a, b, c, d⟩) :
    Alloc m M (allocSlot M kind a b c d) (Fresh M 0) ⟨kind, a, b, c, d⟩ ∧
      (allocSlot M kind a b c d).k = M.k := by
  have hM := hx.inv
  have e := allocSlot_ok hM h kind a b c d
  refine ⟨⟨hx.alloc h hk a b c d hf, ?_, fun j hj => ?_, ?_, fresh_not_used hM 0,
    ⟨fun hu => fresh_not_used hM 0 (hx.used hu),
      (allocSlot_used hM h hk.ne_zero a b c d _).mpr (Or.inr rfl)⟩,
    allocSlot_top_le hM _ _ _ _ _, fresh_pos hM 0,
    by have := fresh_lt_cap hM h; have := hM.cap_le; omega, allocSlot_val hM h _ _ _ _ _,
    by rw [e], by rw [e], by rw [e]⟩, by rw [e]⟩
  · rw [allocSlot_get hM h, ite_eq_left rfl]
  · rw [allocSlot_get hM h, ite_eq_right hj]
  · rw [allocSlot_room hM h]; omega

theorem newKind_code (sub n : UInt64) (hs : sub < 65536 := by decide) :
    NewKind (mkKind K_CODE sub n) :=
  ⟨Or.inl (kindByte_mkKind (by decide) hs), mkKind_and_marked (by decide) hs⟩

theorem node_of {m M : Machine} (hx : XExt m M) (h : 0 < room M) (sub a b c : UInt64)
    (hf : FixedSlot M.heap M.top.toNat ⟨codeKind sub, a, b, c, 0⟩)
    (hs : sub < 65536 := by decide) :
    Alloc m M (node M sub a b c) (Fresh M 0) ⟨codeKind sub, a, b, c, 0⟩ ∧
      (node M sub a b c).k = M.k :=
  alloc_of hx h (NewKind.code sub hs) a b c 0 hf

theorem nodeAt_of {m M : Machine} (hx : XExt m M) (h : 0 < room M) (sub l a b c : UInt64)
    (hf : FixedSlot M.heap M.top.toNat ⟨mkKind K_CODE sub l, a, b, c, 0⟩)
    (hs : sub < 65536 := by decide) :
    Alloc m M (nodeAt M sub l a b c) (Fresh M 0) ⟨mkKind K_CODE sub l, a, b, c, 0⟩ ∧
      (nodeAt M sub l a b c).k = M.k :=
  alloc_of hx h (newKind_code sub l hs) a b c 0 hf

theorem push_of {m M : Machine} (hx : XExt m M) (h : 0 < room M) (sub b c d : UInt64)
    (hf : FixedSlot M.heap M.top.toNat ⟨mkKind K_FRAME sub 0, M.k, b, c, d⟩)
    (hs : sub < 65536 := by decide) :
    Alloc m M (pushFrame M sub b c d) (Fresh M 0) ⟨mkKind K_FRAME sub 0, M.k, b, c, d⟩ ∧
      (pushFrame M sub b c d).k = ref (Fresh M 0) := by
  obtain ⟨A, -⟩ := alloc_of hx h (NewKind.frame sub 0 hs) M.k b c d hf
  exact ⟨⟨A.ext.upd _ _ _ _ _ _, A.slot, A.other, A.room, A.fresh, A.new, A.top, A.pos, A.lt,
    A.val, A.env, A.x, A.mode⟩, A.val⟩

/-- A write of a slot that the steps from `m` allocated. -/
theorem write_of {m M : Machine} (hx : XExt m M) {i : Nat} (hi : NewIn m M i) (s : Slot)
    (hk : NewKind s.kind) (hf : FixedSlot M.heap M.top.toNat s) :
    XExt m { M with heap := M.heap.set! i s } ∧ (M.heap.set! i s)[i]! = s ∧
      ∀ j, j ≠ i → (M.heap.set! i s)[j]! = M.heap[j]! := by
  have hsz : i < M.heap.size := lt_size_of_kind hi.2.2.2
  exact ⟨hx.write hi s hk hf, by rw [set_get hsz, ite_eq_left rfl],
    fun j hj => by rw [set_get hsz, ite_eq_right hj]⟩

/-- The slots in use before an allocation stay in use. -/
theorem Alloc.used {m M M' : Machine} {i : Nat} {s : Slot} (A : Alloc m M M' i s) :
    ∀ j, Used M.heap M.top.toNat j → Used M'.heap M'.top.toNat j := fun j hj =>
  ⟨hj.1, by have := hj.2.1; have := A.top; omega, by
    rw [A.other j fun e => A.fresh (e ▸ hj)]; exact hj.2.2⟩

theorem new_lt {m M : Machine} (hx : XExt m M) {i : Nat} (hi : NewIn m M i) : i < 2 ^ 24 := by
  have := hi.2.2.1; have := hx.inv.top_lt; have := hx.inv.top_le; have := hx.inv.cap_le
  omega

/-- A slot that the steps allocated stays allocated in a later machine that keeps it. -/
theorem new_mono {m M M' : Machine} {i : Nat} (hi : NewIn m M i)
    (htop : M.top.toNat ≤ M'.top.toNat) (he : M'.heap[i]! = M.heap[i]!) : NewIn m M' i :=
  hi.mono htop (by rw [he])

theorem used_mono {h h' : Array Slot} {t t' i : Nat} (hi : Used h t i) (ht : t ≤ t')
    (he : h'[i]! = h[i]!) : Used h' t' i :=
  ⟨hi.1, by have := hi.2.1; omega, by rw [he]; exact hi.2.2⟩

theorem used_kind {h h' : Array Slot} {t t' i : Nat} (hi : Used h t i) (ht : t ≤ t')
    (he : (h'[i]!).kind = (h[i]!).kind) : Used h' t' i :=
  ⟨hi.1, by have := hi.2.1; omega, by rw [he]; exact hi.2.2⟩

theorem new_kind {m M M' : Machine} {i : Nat} (hi : NewIn m M i)
    (htop : M.top.toNat ≤ M'.top.toNat) (he : (M'.heap[i]!).kind = (M.heap[i]!).kind) :
    NewIn m M' i :=
  hi.mono htop (by rw [he])

/-! ## The state after a failed allocation -/

theorem spent_startList {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (cell l : UInt64) :
    Spent t0 m (startList M cell l) := by
  unfold startList
  exact Spent.ite (fun _ => (hs.pushFrame _ _ _ _).upd _ _ _ _ _ _) (fun _ => hs.upd _ _ _ _ _ _)

theorem spent_startBody {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (lam body kw : UInt64) :
    Spent t0 m (startBody M lam body kw) := by
  unfold startBody
  exact Spent.ite (fun _ => spent_startList ((hs.node _ _ _ _).setC _ _) _ _)
    (fun _ => hs.syntaxError _ _)

theorem spent_argsStep {t0 : Nat} {m M : Machine} (hs : Spent t0 m M) (app wl : UInt64)
    (g envf : Machine → UInt64) : Spent t0 m (argsStep M app wl g envf) := by
  unfold argsStep
  exact Spent.ite (fun _ => hs.upd _ _ _ _ _ _)
    (fun _ => spent_startList ((((hs.node _ _ _ _).setB _ _).upd _ _ _ _ _ _).pushFrame _ _ _ _) _ _)

/-! ## Moves of data and code -/

theorem kind_ne_code {s : Slot}
    (hk : (kindByte s.kind ≠ K_CODE ∧ kindByte s.kind ≠ K_FRAME) ∨
      s.kind = mkKind K_FRAME X_SCOPE 0) : kindByte s.kind ≠ K_CODE := by
  rcases hk with ⟨h1, _⟩ | h2
  · exact h1
  · rw [h2]; decide

/-- A datum survives a change of the arena that keeps every slot in use that is no code node. -/
theorem dat_move {h h' : Array Slot} {T t : Nat} (ht : t ≤ T)
    (hag : ∀ i, Used h T i → kindByte (h[i]!).kind ≠ K_CODE → h'[i]! = h[i]!)
    {w : UInt64} {d : Datum} (hd : DatumRep h t w d) : DatumRep h' t w d :=
  hd.same fun i hi hk => hag i (hi.mono ht) (kind_ne_code hk)

/-- A scope survives a change of the arena that keeps every slot in use that is no code node. -/
theorem scope_move {h h' : Array Slot} {T T' : Nat} (hT : T ≤ T')
    (hag : ∀ i, Used h T i → kindByte (h[i]!).kind ≠ K_CODE → h'[i]! = h[i]!)
    {w : UInt64} {σ : List Var} (hs : ScopeRep h T w σ) : ScopeRep h' T' w σ :=
  (hs.same fun i hi hk => hag i hi (kind_ne_code hk)).keep (Keep.refl (fun _ => none) _ _) hT

/-- A symbol of the start in a later machine. -/
theorem sym_move {m M M' : Machine} {t : Nat} (hx : XExt m M) (hx' : XExt m M')
    (ht : t ≤ M.top.toNat) {w : UInt64} {s : Sym} (hs : SymObj M.heap t w s) :
    SymObj M'.heap m.top.toNat w s :=
  ((hs.keep (Keep.refl (fun _ => none) _ _) ht).back hx).ext hx' le_rfl

/-- Code moves from `M` to a later `M'` that keeps every slot in use but `ap`, a code node, when
its nodes are slots in use in `M` other than `ap` that the start did not use. -/
theorem code_move {tc tM : Nat} {m M M' : Machine} {N : Nat → Prop} {ap : Nat} {σ : List Var}
    {w : UInt64} {e : Expr} (hx : XExt m M) (hx' : XExt m M') (htc : tc ≤ m.top.toNat)
    (htM : tM ≤ M.top.toNat) (htop : M.top.toNat ≤ M'.top.toNat)
    (hap : ∀ i, Used M.heap M.top.toNat i → i = ap → kindByte (M.heap[i]!).kind = K_CODE)
    (hag : ∀ i, Used M.heap M.top.toNat i → i ≠ ap → M'.heap[i]! = M.heap[i]!)
    (hN : ∀ i, N i → Used M.heap M.top.toNat i ∧ ¬ Used m.heap m.top.toNat i ∧ i ≠ ap)
    (hc : CodeRep M.heap tM N (ExpConst M.heap tc) σ w e) :
    CodeRep M'.heap m.top.toNat (NewIn m M') (ExpConst M'.heap tc) σ w e := by
  refine CodeRep.move (fun i hi => ?_) (fun i _ hi _ => ?_) (fun w s hs => sym_move hx hx' htM hs)
    (fun i hi hk => ?_) hc
  · obtain ⟨hu, hnu, hne⟩ := hN i hi
    exact ⟨hnu, used_mono hu htop (hag i hu hne)⟩
  · obtain ⟨hu, _, hne⟩ := hN i hi
    exact hag i hu hne
  · have hu : Used M.heap M.top.toNat i := hi.mono (le_trans htc hx.top)
    exact hag i hu fun e => kind_ne_code hk (hap i hu e)

theorem chain_move {tc tM : Nat} {m M M' : Machine} {N : Nat → Prop} {ap : Nat} {σ : List Var}
    {w : UInt64} {es : List Expr} (hx : XExt m M) (hx' : XExt m M') (htc : tc ≤ m.top.toNat)
    (htM : tM ≤ M.top.toNat) (htop : M.top.toNat ≤ M'.top.toNat)
    (hap : ∀ i, Used M.heap M.top.toNat i → i = ap → kindByte (M.heap[i]!).kind = K_CODE)
    (hag : ∀ i, Used M.heap M.top.toNat i → i ≠ ap → M'.heap[i]! = M.heap[i]!)
    (hN : ∀ i, N i → Used M.heap M.top.toNat i ∧ ¬ Used m.heap m.top.toNat i ∧ i ≠ ap)
    (hc : ChainRep M.heap tM N (ExpConst M.heap tc) σ w es) :
    ChainRep M'.heap m.top.toNat (NewIn m M') (ExpConst M'.heap tc) σ w es := by
  refine ChainRep.move (fun i hi => ?_) (fun i _ hi _ => ?_) (fun w s hs => sym_move hx hx' htM hs)
    (fun i hi hk => ?_) hc
  · obtain ⟨hu, hnu, hne⟩ := hN i hi
    exact ⟨hnu, used_mono hu htop (hag i hu hne)⟩
  · obtain ⟨hu, _, hne⟩ := hN i hi
    exact hag i hu hne
  · have hu : Used M.heap M.top.toNat i := hi.mono (le_trans htc hx.top)
    exact hag i hu fun e => kind_ne_code hk (hap i hu e)

/-- Slot 0 is never in use, so it serves as the excepted slot of `code_move` and `chain_move` when
no slot is excepted. -/
theorem zero_code {h : Array Slot} {t i : Nat} (hu : Used h t i) (e : i = 0) :
    kindByte (h[i]!).kind = K_CODE := absurd hu.1 (by omega)

theorem new_ne_zero {m M : Machine} {i : Nat} (hi : NewIn m M i) :
    Used M.heap M.top.toNat i ∧ ¬ Used m.heap m.top.toNat i ∧ i ≠ 0 :=
  ⟨hi.2, hi.1, by have := hi.2.1; omega⟩

/-! ## Literals -/

/-- The clause of the literals at an end `m'` with the result `R`: the code of a success takes
disjoint slots of `U`. -/
abbrev LitsEnd (R : Except SyntaxError Expr) (m' : Machine) (U : Nat → Prop) : Prop :=
  ∀ e, R = .ok e → m'.status = 0 → LitsIn m'.heap m'.val e U

theorem LitsEnd.error {err : SyntaxError} {m' : Machine} {U : Nat → Prop} :
    LitsEnd (.error err) m' U := fun _ h => nomatch h

theorem LitsEnd.of_fail {R : Except SyntaxError Expr} {m' : Machine} {U : Nat → Prop}
    (h : m'.status ≠ 0) : LitsEnd R m' U := fun _ _ h0 => absurd h0 h

theorem LitsEnd.ok {e : Expr} {m' : Machine} {U : Nat → Prop} (h : LitsIn m'.heap m'.val e U) :
    LitsEnd (.ok e) m' U := fun _ he _ => by cases he; exact h

/-- After a failed allocation, the outcome *out of space* is an end of the expansion, and the
clause of the literals holds, since the status is not 0. -/
theorem spent_end {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat}
    {r : Except SyntaxError Expr} {U : Nat → Prop} (hs : Spent t0 m M) (hroom : room m < cost) :
    XEnd t0 tc m M σ cost r ∧ LitsEnd r M U :=
  ⟨hs.xend hroom, LitsEnd.of_fail (by rw [hs.status]; decide)⟩

/-- A syntax error is an end of the expansion, and the clause of the literals holds. -/
theorem error_end {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {err : SyntaxError}
    {U : Nat → Prop} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (entry detail : UInt64) (hne : S_SYNTAX + entry ≠ 0)
    (he : SynErr M.heap M.top.toNat (S_SYNTAX + entry) detail err)
    (hroom : room m ≤ room M + cost) :
    XEnd t0 tc m (syntaxError M entry detail) σ cost (.error err) ∧
      LitsEnd (.error err) (syntaxError M entry detail) U :=
  ⟨XEnd.error ht0 hns hx entry detail hne he hroom, LitsEnd.error⟩

/-! ## The representations of the parts of a pair -/

theorem mem_car {h : Array Slot} {w : UInt64} {a d : Datum} {j : Nat}
    (hj : j ∈ footList h (fa h w) a) : j ∈ footList h w (.pair a d) :=
  (footList_car_sublist h w a d).subset hj

theorem mem_cdr {h : Array Slot} {w : UInt64} {a d : Datum} {j : Nat}
    (hj : j ∈ footList h (fb h w) d) : j ∈ footList h w (.pair a d) :=
  (footList_cdr_sublist h w a d).subset hj

theorem nodup_car {h : Array Slot} {w : UInt64} {a d : Datum}
    (hn : (footList h w (.pair a d)).Nodup) : (footList h (fa h w) a).Nodup :=
  (footList_car_sublist h w a d).nodup hn

theorem nodup_cdr {h : Array Slot} {w : UInt64} {a d : Datum}
    (hn : (footList h w (.pair a d)).Nodup) : (footList h (fb h w) d).Nodup :=
  (footList_cdr_sublist h w a d).nodup hn

/-- The data below `t` are the same in an arena that keeps every slot in use below `T` that is no
code node. -/
theorem data_same {h h' : Array Slot} {t T : Nat} (ht : t ≤ T)
    (hag : ∀ i, Used h T i → kindByte (h[i]!).kind ≠ K_CODE → h'[i]! = h[i]!) :
    DataSame h h' t :=
  fun i hi hk => hag i (hi.mono ht) (kind_ne_code hk)

/-- The words of a pair's parts in a later arena that keeps the data. -/
theorem fa_same {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) {w : UInt64} {a d : Datum}
    (hr : DatumRep h t w (.pair a d)) : fa h' w = fa h w ∧ fb h' w = fb h w := by
  obtain ⟨i, n, ho, hk, -, -⟩ := hr.pair_inv
  have hkb : kindByte (h[i]!).kind = K_PAIR := by
    rw [hk]; exact kindByte_mkKind (by decide) (by decide)
  have e : h'[i]! = h[i]! := hd i (ho.used (by rw [hkb]; decide))
    (Or.inl ⟨by rw [hkb]; decide, by rw [hkb]; decide⟩)
  rw [ho.1, fa_at _ ho.lt, fa_at _ ho.lt, fb_at _ ho.lt, fb_at _ ho.lt, e]
  exact ⟨rfl, rfl⟩

/-- The representations of a pair's parts in a later arena that keeps the data. -/
theorem parts_same {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) {w : UInt64}
    {a d : Datum} (hr : DatumRep h t w (.pair a d)) :
    footList h' (fa h' w) a ++ footList h' (fb h' w) d =
      footList h (fa h w) a ++ footList h (fb h w) d := by
  have e := hr.footList_same hd
  rw [footList_pair, footList_pair] at e
  exact (List.cons.inj e).2

/-- The literal of a constant node whose field `a` holds the word `w` of the datum `d`, in a later
arena that keeps the data. -/
theorem litsIn_const {h h' : Array Slot} {t : Nat} (hd : DataSame h h' t) {w wn : UInt64}
    {d : Datum} (hr : DatumRep h t w d) (hwn : fa h' wn = w) {U : Nat → Prop}
    (hN : (footList h w d).Nodup) (hU : ∀ j ∈ footList h w d, U j) :
    LitsIn h' wn (.const (.datum d)) U := by
  unfold LitsIn
  rw [codeFoot_const, hwn]
  by_cases hc : d.compound = true
  · rw [ite_eq_left hc, hr.footList_same hd]; exact ⟨hN, hU⟩
  · rw [ite_eq_right hc]; exact ⟨List.nodup_nil, fun j hj => by cases hj⟩

/-! ## Ends -/

theorem codeAt_of {h : Array Slot} {N : Nat → Prop} {i : Nat} {sub n a b c d : UInt64}
    (hs : h[i]! = ⟨mkKind K_CODE sub n, a, b, c, d⟩) (h1 : 1 ≤ i) (hN : N i) (hlt : i < 2 ^ 24) :
    CodeAt h N (ref i) i sub := ⟨rfl, h1, hN, hlt, n, by rw [hs]⟩

/-- An expansion whose last step allocates the node of its code and returns it. -/
theorem end_alloc {t0 tc : Nat} {m M : Machine} {σ : List Var} {cost : Nat} {e : Expr}
    {U : Nat → Prop} (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (hx : XExt m M) (hk : M.k = m.k) {kind : UInt64} (hkind : NewKind kind) (a b c : UInt64)
    (hf : FixedSlot M.heap M.top.toNat ⟨kind, a, b, c, 0⟩) (hcost : room m < room M + cost)
    (hcode : Alloc m M (allocSlot M kind a b c 0) (Fresh M 0) ⟨kind, a, b, c, 0⟩ →
      CodeRep (allocSlot M kind a b c 0).heap m.top.toNat (NewIn m (allocSlot M kind a b c 0))
        (ExpConst (allocSlot M kind a b c 0).heap tc) σ (ref (Fresh M 0)) e ∧
      LitsIn (allocSlot M kind a b c 0).heap (ref (Fresh M 0)) e U) :
    XEnd t0 tc m (expanded (allocSlot M kind a b c 0) (allocSlot M kind a b c 0).val) σ cost
      (.ok e) ∧
      LitsEnd (.ok e) (expanded (allocSlot M kind a b c 0) (allocSlot M kind a b c 0).val) U := by
  by_cases h : 0 < room M
  · obtain ⟨A, hk'⟩ := alloc_of hx h hkind a b c 0 hf
    obtain ⟨hc, hl⟩ := hcode A
    refine ⟨XEnd.ok ht0 hns (A.ext.upd _ _ _ _ _ _) rfl (hk'.trans hk) ?_ ?_, LitsEnd.ok ?_⟩
    · show room m ≤ room (allocSlot M kind a b c 0) + cost
      have := A.room; omega
    · show CodeRep _ _ _ _ σ (allocSlot M kind a b c 0).val e
      rw [A.val]; exact hc
    · show LitsIn (allocSlot M kind a b c 0).heap (allocSlot M kind a b c 0).val e U
      rw [A.val]; exact hl
  · exact spent_end ((Spent.of_full hx ht0 hns (by omega) kind a b c 0).upd _ _ _ _ _ _) (by omega)

/-- A step that signals a syntax error from the start with a new location. -/
theorem form_error {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc : Nat} {m : Machine}
    {d : Datum} {σ : List Var} {cost : Nat} {err : SyntaxError} {U : Nat → Prop}
    (hs : XStart t0 tc m d σ) (hmode : m.mode = EXPAND) {L entry detail : UInt64}
    (hstep : expandStep m = syntaxError { m with loc := L } entry detail)
    (hne : S_SYNTAX + entry ≠ 0) (he : SynErr m.heap m.top.toNat (S_SYNTAX + entry) detail err) :
    ∃ n m', ReachOff names src n m m' ∧ XEnd t0 tc m m' σ cost (.error err) ∧
      LitsEnd (.error err) m' U :=
  ⟨1, _, reach_expand names src hs.live hmode, by
    rw [hstep]
    exact error_end hs.t0_pos hs.noSyms (ext_loc (XExt.refl hs.inv hs.live) L) entry detail hne
      he (Nat.le_add_right _ _)⟩

/-! ## The reference's forms -/

/-- The reference's result of a keyword that is none of the forms before `define`. -/
theorem ref_late {s : Sym} (rest : Datum) (h0 : Demos.Scheme.Semantics.isKeyword s = true)
    (h1 : (s == kw "quote") = false) (h2 : (s == kw "lambda") = false)
    (h3 : (s == kw "if") = false) (h4 : (s == kw "set!") = false)
    (h5 : (s == kw "begin") = false) (h6 : (s == kw "let") = false)
    (h7 : (s == kw "letrec") = false) (h8 : (s == kw "and") = false)
    (h9 : (s == kw "or") = false) (h10 : (s == kw "cond") = false)
    (h11 : (s == kw "case") = false) (h12 : (s == kw "quasiquote") = false) :
    Demos.Scheme.Semantics.expand (.pair (.sym s) rest) =
      if s == kw "define" then .error .definition
      else if s == kw "delay" || s == kw "do" || s == kw "let*" then .error (.unsupported s)
      else .error (.misplaced s) := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

theorem ref_quote (rest : Datum) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "quote")) rest) =
      match rest with
      | .pair d .nil => .ok (Demos.Scheme.Semantics.quoteCore d)
      | _ => .error (.badForm (kw "quote")) := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only []
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  rfl

/-- The keywords whose forms end in one step with an error: none of the forms before `define`. -/
def lateKw (s : Sym) : Bool :=
  Demos.Scheme.Semantics.isKeyword s && !(s == kw "quote") && !(s == kw "lambda") &&
    !(s == kw "if") && !(s == kw "set!") && !(s == kw "begin") && !(s == kw "let") &&
    !(s == kw "letrec") && !(s == kw "and") && !(s == kw "or") && !(s == kw "cond") &&
    !(s == kw "case") && !(s == kw "quasiquote")

theorem ref_late' {s : Sym} (rest : Datum) (h : lateKw s = true) :
    Demos.Scheme.Semantics.expand (.pair (.sym s) rest) =
      if s == kw "define" then .error .definition
      else if s == kw "delay" || s == kw "do" || s == kw "let*" then .error (.unsupported s)
      else .error (.misplaced s) := by
  simp only [lateKw, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ref_late rest h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- The form of a keyword whose expansion is one step that signals an error. -/
theorem late_spec {s : Sym} {entry detail : UInt64} {err : SyntaxError}
    (hk : Demos.Scheme.Semantics.isKeyword s = true)
    (hform : ∀ M form, expandForm M (kwCode s) form = syntaxError M entry detail)
    (hne : S_SYNTAX + entry ≠ 0) (hsyn : ∀ h t, SynErr h t (S_SYNTAX + entry) detail err)
    (href : ∀ rest, Demos.Scheme.Semantics.expand (.pair (.sym s) rest) = .error err) :
    FormSpec s := by
  intro N rest _ _ names src t0 tc m σ r hmode hs hr
  obtain rfl := result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  rw [href rest]
  exact form_error (L := loc1 m) hs hmode (by rw [expandStep_kw hdat hk, hform]) hne (hsyn _ _)

/-- The reference's `if` with three parts. -/
def ifResult (c t e : Datum) : Except SyntaxError Expr :=
  match Demos.Scheme.Semantics.expand c, Demos.Scheme.Semantics.expand t,
    Demos.Scheme.Semantics.expand e with
  | .ok x, .ok y, .ok z => .ok (.ite x y z)
  | .error err, _, _ => .error err
  | _, .error err, _ => .error err
  | _, _, .error err => .error err

theorem ref_if (rest : Datum) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "if")) rest) =
      match rest with
      | .pair c (.pair t (.pair e .nil)) => ifResult c t e
      | .pair _ (.pair _ .nil) => .error (.unsupported (kw "if"))
      | _ => .error (.badForm (kw "if")) := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only []
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  rfl

theorem if_res_ok {c t e : Datum} {es : List Expr} {p : Bool}
    (h : expandList (.pair c (.pair t (.pair e .nil))) = .ok (es, p)) :
    ∃ x y z, es = [x, y, z] ∧ p = true ∧ ifResult c t e = .ok (.ite x y z) := by
  unfold ifResult
  cases hc : Demos.Scheme.Semantics.expand c with
  | error e1 => simp [expandList, hc] at h
  | ok x =>
    cases ht : Demos.Scheme.Semantics.expand t with
    | error e2 => simp [expandList, hc, ht] at h
    | ok y =>
      cases he : Demos.Scheme.Semantics.expand e with
      | error e3 => simp [expandList, hc, ht, he] at h
      | ok z =>
        simp only [expandList, hc, ht, he, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, y, z, rfl, rfl, rfl⟩

theorem if_res_err {c t e : Datum} {err : SyntaxError}
    (h : expandList (.pair c (.pair t (.pair e .nil))) = .error err) :
    ifResult c t e = .error err := by
  unfold ifResult
  cases hc : Demos.Scheme.Semantics.expand c with
  | error e1 => simp only [expandList, hc] at h; cases h; rfl
  | ok x =>
    cases ht : Demos.Scheme.Semantics.expand t with
    | error e2 => simp only [expandList, hc, ht] at h; cases h; rfl
    | ok y =>
      cases he : Demos.Scheme.Semantics.expand e with
      | error e3 => simp only [expandList, hc, ht, he] at h; cases h; rfl
      | ok z => simp [expandList, hc, ht, he] at h

/-- The machine's tests of `if` fail on a form with neither three parts nor two. -/
theorem if_bad {h : Array Slot} {t : Nat} {w : UInt64} {rest : Datum} (hd : DatumRep h t w rest)
    (h1 : ∀ c a b, rest = .pair c (.pair a (.pair b .nil)) → False)
    (h2 : ∀ c a, rest = .pair c (.pair a .nil) → False) :
    (isPair h w && isPair h (fb h w) && isPair h (fb h (fb h w)) && fb h (fb h (fb h w)) == NILV)
        = false ∧
      (isPair h w && isPair h (fb h w) && fb h (fb h w) == NILV) = false := by
  cases rest with
  | pair c r1 =>
    obtain ⟨hp, -, hr1⟩ := pair_parts hd
    rw [hp]
    cases r1 with
    | pair a r2 =>
      obtain ⟨hp1, -, hr2⟩ := pair_parts hr1
      rw [hp1]
      cases r2 with
      | pair b r3 =>
        obtain ⟨hp2, -, hr3⟩ := pair_parts hr2
        rw [hp2, nil_false hr3 (fun e => h1 c a b (by rw [e])), nil_false hr2 (by simp)]
        simp
      | nil => exact (h2 c a rfl).elim
      | _ => rw [not_pair hr2 (by simp), nil_false hr2 (by simp)]; simp
    | _ => rw [not_pair hr1 (by simp)]; simp
  | _ => rw [not_pair hd (by simp)]; simp

/-- The reference's `set!` of a symbol. -/
def setResult (x : Sym) (e : Datum) : Except SyntaxError Expr :=
  if Demos.Scheme.Semantics.isKeyword x then .error (.keyword x) else
  match Demos.Scheme.Semantics.expand e with
  | .ok y => .ok (.set (.id x) y)
  | .error err => .error err

theorem ref_set (rest : Datum) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "set!")) rest) =
      match rest with
      | .pair (.sym x) (.pair e .nil) => setResult x e
      | _ => .error (.badForm (kw "set!")) := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only []
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    ite_eq_left (by decide +kernel)]
  rfl

/-- The machine's test of `set!` fails on a form other than `(set! x e)` with a symbol `x`. -/
theorem set_bad {h : Array Slot} {t : Nat} {w : UInt64} {rest : Datum} (hd : DatumRep h t w rest)
    (hb : ∀ x e, rest = .pair (.sym x) (.pair e .nil) → False) :
    (isPair h w && isKind h (fa h w) K_SYMBOL && isPair h (fb h w) && fb h (fb h w) == NILV) =
      false := by
  cases rest with
  | pair a r1 =>
    obtain ⟨hp, ha, hr1⟩ := pair_parts hd
    rw [hp]
    cases a with
    | sym x =>
      rw [show isKind h (fa h w) K_SYMBOL = true by rw [isKind_datum ha]; rfl]
      cases r1 with
      | pair e r2 =>
        obtain ⟨hp1, -, hr2⟩ := pair_parts hr1
        rw [hp1, nil_false hr2 (fun e' => hb x e (by rw [e']))]
        simp
      | _ => rw [not_pair hr1 (by simp)]; simp
    | _ => rw [not_sym ha (by simp)]; simp
  | _ => rw [not_pair hd (by simp)]; simp

/-- The reference's `begin`. -/
def beginResult (rest : Datum) : Except SyntaxError Expr :=
  match Demos.Scheme.Semantics.expandBody (kw "begin") rest with
  | .ok (cs, l) => .ok (Demos.Scheme.Semantics.beginCore cs l)
  | .error e => .error e

theorem ref_begin (rest : Datum) :
    Demos.Scheme.Semantics.expand (.pair (.sym (kw "begin")) rest) = beginResult rest := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only []
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  rfl

/-- The reference's call with a variable as operator. -/
def symResult (s : Sym) (rest : Datum) : Except SyntaxError Expr :=
  match Demos.Scheme.Semantics.expandArgs rest with
  | .ok args => .ok (.app (.var (.id s)) args)
  | .error e => .error e

theorem ref_sym (s : Sym) (rest : Datum) (hk : Demos.Scheme.Semantics.isKeyword s = false) :
    Demos.Scheme.Semantics.expand (.pair (.sym s) rest) = symResult s rest := by
  conv_lhs => rw [Demos.Scheme.Semantics.expand.eq_def]
  simp only []
  rw [ite_eq_left (by simp [hk])]
  rfl

/-- The reference's call with another datum as operator. -/
def genResult (f rest : Datum) : Except SyntaxError Expr :=
  match Demos.Scheme.Semantics.expand f, Demos.Scheme.Semantics.expandArgs rest with
  | .ok fe, .ok args => .ok (.app fe args)
  | .error e, _ => .error e
  | _, .error e => .error e

theorem ref_gen (f rest : Datum) (hf : ∀ s, f ≠ .sym s) :
    Demos.Scheme.Semantics.expand (.pair f rest) = genResult f rest := by
  cases f with
  | sym s => exact absurd rfl (hf s)
  | _ => rfl

/-! ## Lists of expressions in the reference -/

theorem list_len {d : Datum} : ∀ {es : List Expr} {p : Bool}, expandList d = .ok (es, p) →
    es.length ≤ datumSize d := by
  induction d with
  | pair a d _ ihd =>
    intro es p h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      cases hd : expandList d with
      | error e => simp [expandList, ha, hd] at h
      | ok v =>
        obtain ⟨xs, q⟩ := v
        simp only [expandList, ha, hd, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := ihd hd
        simp only [List.length_cons, datumSize]; omega
  | _ =>
    intro es p h
    simp only [expandList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

theorem args_ok {d : Datum} : ∀ {es : List Expr} {p : Bool}, expandList d = .ok (es, p) →
    Demos.Scheme.Semantics.expandArgs d = if p then .ok es else .error .improper := by
  induction d with
  | pair a d _ ihd =>
    intro es p h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      cases hd : expandList d with
      | error e => simp [expandList, ha, hd] at h
      | ok v =>
        obtain ⟨xs, q⟩ := v
        simp only [expandList, ha, hd, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := ihd hd
        cases q with
        | true =>
          simp only [ite_true] at ih
          simp only [Demos.Scheme.Semantics.expandArgs, ha, ih, ite_true]
        | false =>
          simp only [Bool.false_eq_true, ite_false] at ih
          simp only [Demos.Scheme.Semantics.expandArgs, ha, ih, Bool.false_eq_true, ite_false]
  | nil =>
    intro es p h
    simp only [expandList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | _ =>
    intro es p h
    simp only [expandList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem args_err {d : Datum} : ∀ {err : SyntaxError}, expandList d = .error err →
    Demos.Scheme.Semantics.expandArgs d = .error err := by
  induction d with
  | pair a d _ ihd =>
    intro err h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e =>
      simp only [expandList, ha] at h; cases h
      simp only [Demos.Scheme.Semantics.expandArgs, ha]
    | ok x =>
      cases hd : expandList d with
      | error e =>
        simp only [expandList, ha, hd] at h; cases h
        simp only [Demos.Scheme.Semantics.expandArgs, ha, ihd hd]
      | ok v => obtain ⟨xs, q⟩ := v; simp [expandList, ha, hd] at h
  | _ => intro err h; simp [expandList] at h

theorem body_nonpair (k : Sym) {d : Datum} (hp : ∀ a b, d ≠ .pair a b) :
    Demos.Scheme.Semantics.expandBody k d = .error (.badForm k) := by
  cases d with
  | pair a b => exact absurd rfl (hp a b)
  | _ => rfl

theorem body_ok (k : Sym) {a b : Datum} : ∀ {es : List Expr},
    expandList (.pair a b) = .ok (es, true) →
    ∃ cs l, es = cs ++ [l] ∧ Demos.Scheme.Semantics.expandBody k (.pair a b) = .ok (cs, l) := by
  induction b generalizing a with
  | pair a' b' _ ihb =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      cases hd : expandList (.pair a' b') with
      | error e => simp only [expandList] at hd; simp [expandList, ha, hd] at h
      | ok v =>
        obtain ⟨xs, q⟩ := v
        have h' := h
        simp only [expandList] at hd
        simp only [expandList, ha, hd, Except.ok.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨cs, l, rfl, hb⟩ := ihb (a := a') (by simp only [expandList]; exact hd)
        refine ⟨x :: cs, l, rfl, ?_⟩
        rw [Demos.Scheme.Semantics.expandBody.eq_2 k a (.pair a' b') (by simp), ha, hb]
  | nil =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      simp only [expandList, ha, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨[], x, rfl, by rw [Demos.Scheme.Semantics.expandBody.eq_1, ha]⟩
  | _ =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x => simp [expandList, ha] at h

theorem body_improper (k : Sym) {a b : Datum} : ∀ {es : List Expr},
    expandList (.pair a b) = .ok (es, false) →
    Demos.Scheme.Semantics.expandBody k (.pair a b) = .error (.badForm k) := by
  induction b generalizing a with
  | pair a' b' _ ihb =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      cases hd : expandList (.pair a' b') with
      | error e => simp only [expandList] at hd; simp [expandList, ha, hd] at h
      | ok v =>
        obtain ⟨xs, q⟩ := v
        have h' := h
        simp only [expandList] at hd
        simp only [expandList, ha, hd, Except.ok.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rw [Demos.Scheme.Semantics.expandBody.eq_2 k a (.pair a' b') (by simp), ha,
          ihb (a := a') (by simp only [expandList]; exact hd)]
  | nil =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x => simp [expandList, ha] at h
  | _ =>
    intro es h
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp [expandList, ha] at h
    | ok x =>
      rw [Demos.Scheme.Semantics.expandBody.eq_2 k a _ (by simp), ha,
        body_nonpair k (by simp)]

theorem body_err (k : Sym) {a b : Datum} : ∀ {err : SyntaxError},
    expandList (.pair a b) = .error err →
    Demos.Scheme.Semantics.expandBody k (.pair a b) = .error err := by
  induction b generalizing a with
  | pair a' b' _ ihb =>
    intro err h
    rw [Demos.Scheme.Semantics.expandBody.eq_2 k a (.pair a' b') (by simp)]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp only [expandList, ha] at h; cases h; rfl
    | ok x =>
      cases hd : expandList (.pair a' b') with
      | error e =>
        have h' := h
        simp only [expandList] at hd
        simp only [expandList, ha, hd] at h'
        cases h'
        rw [ihb (a := a') (by simp only [expandList]; exact hd)]
      | ok v =>
        obtain ⟨xs, q⟩ := v
        simp only [expandList] at hd
        simp [expandList, ha, hd] at h
  | nil =>
    intro err h
    rw [Demos.Scheme.Semantics.expandBody.eq_1]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp only [expandList, ha] at h; cases h; rfl
    | ok x => simp [expandList, ha] at h
  | _ =>
    intro err h
    rw [Demos.Scheme.Semantics.expandBody.eq_2 k a _ (by simp)]
    cases ha : Demos.Scheme.Semantics.expand a with
    | error e => simp only [expandList, ha] at h; cases h; rfl
    | ok x => simp [expandList, ha] at h

/-! ## Phases of a form -/

theorem stop {names : Array UInt64} {src : LeanExe.Bytes} {M : Machine} {P : Machine → Prop}
    (h : P M) : ∃ n m', ReachOff names src n M m' ∧ P m' := ⟨0, M, .refl _, h⟩

theorem first_step {names : Array UInt64} {src : LeanExe.Bytes} {m : Machine}
    {P : Machine → Prop} (hl : m.status = 0) (hm : m.mode = EXPAND)
    (h : ∃ n m', ReachOff names src n (expandStep m) m' ∧ P m') :
    ∃ n m', ReachOff names src n m m' ∧ P m' :=
  let ⟨n, m', hr, hp⟩ := h; ⟨1 + n, m', (reach_expand names src hl hm).trans hr, hp⟩

theorem then_return {names : Array UInt64} {src : LeanExe.Bytes} {W : Machine}
    {P : Machine → Prop} (hl : W.status = 0) (hm : W.mode = EXPANDED)
    (h : ∃ n m', ReachOff names src n (expandReturn W) m' ∧ P m') :
    ∃ n m', ReachOff names src n W m' ∧ P m' :=
  let ⟨n, m', hr, hp⟩ := h; ⟨1 + n, m', (reach_return names src hl hm).trans hr, hp⟩

theorem spent_alloc {t0 : Nat} {m M : Machine} (hx : XExt m M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : ¬ 0 < room M) (kind a b c d : UInt64) : Spent t0 m (allocSlot M kind a b c d) :=
  Spent.of_full hx ht0 hns (by omega) kind a b c d

theorem spent_push {t0 : Nat} {m M : Machine} (hx : XExt m M) (ht0 : 1 ≤ t0)
    (hns : ∀ i, t0 ≤ i → i < m.top.toNat → kindByte (m.heap[i]!).kind ≠ K_SYMBOL)
    (h : ¬ 0 < room M) (sub b c d : UInt64) : Spent t0 m (pushFrame M sub b c d) := by
  rw [pushFrame_eq]; exact (spent_alloc hx ht0 hns h _ _ _ _ _).upd _ _ _ _ _ _

/-- The node of a variable's code, at its lexical address in the scope or its symbol. -/
theorem var_node {t0 tc : Nat} {m : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) {M : Machine} (hMh : M.heap = m.heap) (hMe : M.env = m.env)
    {w : UInt64} {s : Sym} (hw : SymObj m.heap tc w s) :
    ∃ sub a, varCode M w = node M sub a 0 0 ∧ sub < 65536 ∧
      (Traced (codeKind sub) 0 → Anchored m.heap m.top.toNat a) ∧
      ∀ (h : Array Slot) (N : Nat → Prop) (i : Nat) (K : Nat → UInt64 → Const → Prop),
        h[i]! = ⟨codeKind sub, a, 0, 0, 0⟩ → 1 ≤ i → N i → i < 2 ^ 24 →
        (∀ w s, SymObj m.heap m.top.toNat w s → SymObj h m.top.toNat w s) →
        CodeRep h m.top.toNat N K σ (ref i) (.var (.id s)) := by
  have hsym : SymObj m.heap m.top.toNat w s := hw.keep (Keep.refl (fun _ => none) _ _) hs.tc_le
  unfold varCode
  rw [hMh, hMe, hs.scope.lookupScope hs.syms (by have := hs.len; omega) hsym]
  cases hsi : scopeIndex σ (.id s) with
  | some n =>
    have hr : scopeResult σ (.id s) = (n, true) := by unfold scopeResult; rw [hsi]
    have hn24 : n < 2 ^ 24 := by have := scopeIndex_lt hsi; have := hs.len; omega
    refine ⟨C_LREF, UInt64.ofNat n, by rw [hr]; rfl, by decide,
      fun h => absurd h (by unfold Traced; decide),
      fun h N i K hi h1 hN hlt _ => .lref (codeAt_of hi h1 hN hlt) (by rw [hi]) hn24 hsi⟩
  | none =>
    have hr : scopeResult σ (.id s) = (σ.length, false) := by unfold scopeResult; rw [hsi]
    refine ⟨C_GREF, w, by rw [hr]; rfl, by decide, fun _ => hsym.anchored,
      fun h N i K hi h1 hN hlt hsy => .gref (codeAt_of hi h1 hN hlt) (by rw [hi]; exact hsy _ _ hsym)
        hsi⟩

/-- The node of an assignment's code, at the variable's lexical address or its symbol, with the
code `we` of the expression in field `b`. -/
theorem set_node {t0 tc : Nat} {m : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (M : Machine) {w : UInt64} {s : Sym} (hw : SymObj m.heap tc w s)
    (l : UInt64) :
    ∃ sub a, (if (lookupScope m.heap m.env w).2 then
        nodeAt M C_LSET l (lookupScope m.heap m.env w).1 0 0 else nodeAt M C_GSET l w 0 0) =
        nodeAt M sub l a 0 0 ∧ sub < 65536 ∧
      (Traced (mkKind K_CODE sub l) 0 → Anchored m.heap m.top.toNat a) ∧
      ∀ (h : Array Slot) (N : Nat → Prop) (i : Nat) (K : Nat → UInt64 → Const → Prop)
        (we : UInt64) (e : Expr), h[i]! = ⟨mkKind K_CODE sub l, a, we, 0, 0⟩ → 1 ≤ i → N i →
        i < 2 ^ 24 → (∀ w s, SymObj m.heap m.top.toNat w s → SymObj h m.top.toNat w s) →
        CodeRep h m.top.toNat N K σ we e → CodeRep h m.top.toNat N K σ (ref i) (.set (.id s) e) := by
  have hsym : SymObj m.heap m.top.toNat w s := hw.keep (Keep.refl (fun _ => none) _ _) hs.tc_le
  rw [hs.scope.lookupScope hs.syms (by have := hs.len; omega) hsym]
  cases hsi : scopeIndex σ (.id s) with
  | some n =>
    have hr : scopeResult σ (.id s) = (n, true) := by unfold scopeResult; rw [hsi]
    have hn24 : n < 2 ^ 24 := by have := scopeIndex_lt hsi; have := hs.len; omega
    refine ⟨C_LSET, UInt64.ofNat n, by rw [hr]; rfl, by decide,
      fun h => absurd ((traced_count (by decide) (by decide)).mp h) (by unfold Traced; decide),
      fun h N i K we e hi h1 hN hlt _ he => .lset (codeAt_of hi h1 hN hlt) (by rw [hi]) hn24 hsi
        (by rw [hi]; exact he)⟩
  | none =>
    have hr : scopeResult σ (.id s) = (σ.length, false) := by unfold scopeResult; rw [hsi]
    refine ⟨C_GSET, w, by rw [hr]; rfl, by decide, fun _ => hsym.anchored,
      fun h N i K we e hi h1 hN hlt hsy he => .gset (codeAt_of hi h1 hN hlt)
        (by rw [hi]; exact hsy _ _ hsym) hsi (by rw [hi]; exact he)⟩

/-- The walk of a list of expressions from the first cell `c` under the owner's frame on top of
`M`: out of space, the first error, or the owner's continuation from the token of the list's
end, with the literals of the chain on disjoint slots of the list's representation. -/
theorem walk_bind {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m d0 σ0)
    {M : Machine} {c : Nat} {wl : UInt64} {a rest : Datum} {σ σ' : List Var} {cost : Nat}
    {R : Except SyntaxError Expr} {U : Nat → Prop}
    (hx : XExt m M) (hl : DatumRep M.heap tc wl (.pair a rest))
    (htree : (footList M.heap wl (.pair a rest)).Nodup)
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hc : NewIn m M c)
    (hck : (M.heap[c]!).kind = codeKind C_CHAIN) (hcb : (M.heap[c]!).b = NONE)
    (hMk : Anchored M.heap M.top.toNat M.k)
    (hN : datumSize (.pair a rest) < N) (hlen : σ.length + datumSize (.pair a rest) < 2 ^ 24)
    (hcost : room m + 1 + 32 * (datumCost a + datumCost rest) ≤ room M + cost)
    (herr : ∀ err, expandList (.pair a rest) = .error err → R = .error err)
    (hok : ∀ es p W', expandList (.pair a rest) = .ok (es, p) → XExt m W' →
      W'.mode = EXPANDED → W'.k = M.k → W'.val = (if p then LISTDONE else LISTIMPROPER) →
      M.top.toNat ≤ W'.top.toNat → room M ≤ room W' + 1 + 32 * (datumCost a + datumCost rest) →
      (∀ i, Used M.heap M.top.toNat i → i ≠ c → W'.heap[i]! = M.heap[i]!) →
      ChainRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc) σ (ref c) es →
      (chainFoot W'.heap (ref c) es).Nodup →
      (∀ j ∈ chainFoot W'.heap (ref c) es, j ∈ footList M.heap wl (.pair a rest)) →
      ∃ n m', ReachOff names src n W' m' ∧ XEnd t0 tc m m' σ' cost R ∧ LitsEnd R m' U) :
    ∃ n m', ReachOff names src n (startList M (ref c) wl) m' ∧ XEnd t0 tc m m' σ' cost R ∧
      LitsEnd R m' U := by
  have htc := hs0.tc_le
  have hp := (pair_parts hl).1
  have hW : startList M (ref c) wl =
      { pushFrame M X_LIST (fb M.heap wl) (ref c) M.env with
        x := fa (pushFrame M X_LIST (fb M.heap wl) (ref c) M.env).heap wl, mode := EXPAND } := by
    unfold startList; rw [ite_eq_left hp]
  rw [hW]
  by_cases h : 0 < room M
  swap
  · exact stop (spent_end ((spent_push hx hs0.t0_pos hs0.noSyms h _ _ _ _).upd _ _ _ _ _ _)
      (by omega))
  obtain ⟨A, hAk⟩ := push_of hx h X_LIST (fb M.heap wl) (ref c) M.env
    (FixedSlot.frame (by decide) hMk
      ((pair_parts hl).2.2.anchored.mono fun _ hj => hj.mono (le_trans htc hx.top))
      (anchored_used hx.inv hc.2) hsc.anchored)
  set P := pushFrame M X_LIST (fb M.heap wl) (ref c) M.env with hP
  have hfr : ¬ Used M.heap M.top.toNat (Fresh M 0) := A.fresh
  have hcf : c ≠ Fresh M 0 := fun e => hfr (e ▸ hc.2)
  have hag : ∀ i, Used M.heap M.top.toNat i → P.heap[i]! = M.heap[i]! := fun i hi =>
    A.other i fun e => hfr (e ▸ hi)
  have hl' : DatumRep P.heap tc wl (.pair a rest) :=
    dat_move (le_trans htc hx.top) (fun i hi _ => hag i hi) hl
  have hdP : DataSame M.heap P.heap tc := data_same (le_trans htc hx.top) fun i hi _ => hag i hi
  have hT : footList P.heap (fa P.heap wl) a ++ footList P.heap (fb M.heap wl) rest =
      footList M.heap (fa M.heap wl) a ++ footList M.heap (fb M.heap wl) rest := by
    have e := parts_same hdP hl
    rw [(fa_same hdP hl).2] at e
    exact e
  have hw : WalkAt tc m { P with x := fa P.heap wl, mode := EXPAND } (Fresh M 0) c M.k
      (fb M.heap wl) a rest σ := by
    refine ⟨A.ext.upd _ _ _ _ _ _, rfl, (pair_parts hl').2.1,
      dat_move (le_trans htc hx.top) (fun i hi _ => hag i hi) (pair_parts hl).2.2, ?_, hAk, ?_, ?_,
      ?_, A.new, new_mono hc A.top (A.other c hcf), Ne.symm hcf, ?_⟩
    · show ScopeRep P.heap P.top.toNat P.env σ
      rw [A.env]; exact scope_move A.top (fun i hi _ => hag i hi) hsc
    · show P.heap[Fresh M 0]! = ⟨mkKind K_FRAME X_LIST 0, M.k, fb M.heap wl, ref c, P.env⟩
      rw [A.slot, A.env]
    · show (P.heap[c]!).kind = _
      rw [A.other c hcf, hck]
    · show (P.heap[c]!).b = _
      rw [A.other c hcf, hcb]
    · show (footList P.heap (fa P.heap wl) a ++ footList P.heap (fb M.heap wl) rest).Nodup
      rw [hT]; exact footList_parts_nodup htree
  obtain ⟨n, W', hr, hwe⟩ := list_walk (names := names) (src := src) IH hs0 rest a _ (Fresh M 0) c
    M.k (fb M.heap wl) σ hN hlen hw
  have hroomW : room { P with x := fa P.heap wl, mode := EXPAND } = room P := rfl
  have hAr := A.room
  rcases hwe.out with ⟨hst, hlt⟩ |
      ⟨es, p, hres, hx', hm', hk', hv', htop', hroom', hun', hch', hnd', hsub'⟩ |
      ⟨err, hres, hroom', hag', hfix', -, hsyn⟩
  · exact ⟨n, W', hr, ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
      Or.inl ⟨hst, by omega⟩⟩, LitsEnd.of_fail (by rw [hst]; decide)⟩
  · have hagW : ∀ i, Used M.heap M.top.toNat i → i ≠ c → W'.heap[i]! = M.heap[i]! := by
      intro i hi hic
      rw [hun' i (used_mono hi A.top (hag i hi)) hic (fun e => hfr (e ▸ hi))]
      exact hag i hi
    have hsubW : ∀ j ∈ chainFoot W'.heap (ref c) es, j ∈ footList M.heap wl (.pair a rest) := by
      intro j hj
      have h1 := hsub' j hj
      change j ∈ footList P.heap (fa P.heap wl) a ++ footList P.heap (fb M.heap wl) rest at h1
      rw [hT] at h1
      exact (footList_parts_sublist M.heap wl a rest).subset h1
    obtain ⟨n2, m', hr2, he2⟩ := hok es p W' hres hx' hm' hk' hv' (le_trans A.top htop')
      (by omega) hagW hch' hnd' hsubW
    exact ⟨n + n2, m', hr.trans hr2, he2⟩
  · rw [herr err hres]
    exact ⟨n, W', hr, ⟨hwe.inv, hwe.regs, hwe.top_le, hwe.noSyms, hwe.plain,
      Or.inr (Or.inr ⟨err, rfl, by omega, hag', hfix', hsyn⟩)⟩, LitsEnd.error⟩

/-- A subexpansion of the datum `d` from `M` in mode `EXPAND`, sequenced with the owner's
continuation from its code and the literals of that code. -/
theorem sub_bind {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m d0 σ0)
    {M : Machine} {d : Datum} {σ σ' : List Var} {cost : Nat} {R : Except SyntaxError Expr}
    {U : Nat → Prop}
    (hx : XExt m M) (hmode : M.mode = EXPAND) (hd : DatumRep M.heap tc M.x d)
    (htree : (footList M.heap M.x d).Nodup) (hMk : Anchored M.heap M.top.toNat M.k)
    (hsc : ScopeRep M.heap M.top.toNat M.env σ) (hN : datumSize d < N)
    (hlen : σ.length + datumSize d < 2 ^ 24) (hcost : room m + expCost d ≤ room M + cost)
    (herr : ∀ err, Demos.Scheme.Semantics.expand d = .error err → R = .error err)
    (hok : ∀ e M', Demos.Scheme.Semantics.expand d = .ok e → M'.status = 0 →
      M'.mode = EXPANDED → M'.k = M.k → XExt m M' →
      (∀ i, Used M.heap M.top.toNat i → M'.heap[i]! = M.heap[i]!) →
      M.top.toNat ≤ M'.top.toNat → room M ≤ room M' + expCost d →
      CodeRep M'.heap M.top.toNat (NewIn M M') (ExpConst M'.heap tc) σ M'.val e →
      LitsIn M'.heap M'.val e (FootIn M.heap M.x d) →
      ∃ n m', ReachOff names src n M' m' ∧ XEnd t0 tc m m' σ' cost R ∧ LitsEnd R m' U) :
    ∃ n m', ReachOff names src n M m' ∧ XEnd t0 tc m m' σ' cost R ∧ LitsEnd R m' U := by
  have hstart : XStart t0 tc M d σ := hs0.subNodup hx (.dat hd) (fun _ => hd) hsc hlen
    (fun h => absurd (hmode.symm.trans h) (by decide)) htree hMk
  obtain ⟨n1, M', hr1, he1, hl1⟩ := IH d hN names src t0 tc M σ _ hstart
    (modeResult_expand hmode d)
  obtain ⟨n2, m'', hr2, he2⟩ := XEnd.bindWith (names := names) (src := src) hx he1 hcost herr
    LitsEnd.of_fail (fun _ h => h ▸ LitsEnd.error) fun e h1 h2 h3 h4 h5 h6 h7 h8 =>
      hok e M' h1 h2 h3 h4 h5 h6 he1.top_le h7 h8 (hl1 e h1 h2)
  exact ⟨n1 + n2, m'', hr1.trans hr2, he2⟩

/-- The operands of a call from its node `ap`, whose field `a` holds the operator's code `wf`:
for no operands the code of the call, and otherwise the walk of the operands under a frame
`X_ARGS`, then the code of the call or the error of an improper list.  The literals of the
operator's code lie in `Lf`, which the representation of the operands does not meet. -/
theorem args_end {names : Array UInt64} {src : LeanExe.Bytes} {t0 tc N : Nat} {m : Machine}
    {d0 : Datum} {σ0 : List Var} (IH : XBelow N) (hs0 : XStart t0 tc m d0 σ0)
    {M0 M : Machine} {ap : Nat} {L wf E : UInt64} {tM : Nat} {Nf : Nat → Prop} {fe : Expr}
    {rest : Datum} {wl : UInt64} {g envf : Machine → UInt64} {σ : List Var} {cost : Nat}
    {R : Except SyntaxError Expr} {U : Nat → Prop} {Lf : List Nat}
    (hx0 : XExt m M0) (hx : XExt m M) (hk : M.k = m.k)
    (hap : M.heap[ap]! = ⟨mkKind K_CODE C_APP L, wf, NONE, 0, 0⟩) (hapn : NewIn m M ap)
    (htop0 : M0.top.toNat ≤ M.top.toNat) (htM : tM ≤ M0.top.toNat)
    (hag0 : ∀ i, Used M0.heap M0.top.toNat i → i ≠ ap → M.heap[i]! = M0.heap[i]!)
    (hap0 : ∀ i, Used M0.heap M0.top.toNat i → i = ap → kindByte (M0.heap[i]!).kind = K_CODE)
    (hNf : ∀ i, Nf i → Used M0.heap M0.top.toNat i ∧ ¬ Used m.heap m.top.toNat i ∧ i ≠ ap)
    (hfe : CodeRep M0.heap tM Nf (ExpConst M0.heap tc) σ wf fe)
    (hl : DatumRep M.heap tc wl rest)
    (hfN : (codeFoot M0.heap wf fe).Nodup) (hfL : ∀ j ∈ codeFoot M0.heap wf fe, j ∈ Lf)
    (hLN : (Lf ++ footList M.heap wl rest).Nodup)
    (hLU : ∀ j ∈ Lf ++ footList M.heap wl rest, U j)
    (henv : ∀ M' : Machine, M'.env = M.env → envf M' = E)
    (hsc : ScopeRep M.heap M.top.toNat E σ)
    (hg : ∀ M' : Machine, (∀ i, Used M.heap M.top.toNat i → i ≠ ap → M'.heap[i]! = M.heap[i]!) →
      g M' = wl)
    (hN : datumSize rest < N) (hlen : σ.length + datumSize rest < 2 ^ 24)
    (hcost : room m + 32 * datumCost rest ≤ room M + cost)
    (hres_ok : ∀ args, Demos.Scheme.Semantics.expandArgs rest = .ok args → R = .ok (.app fe args))
    (hres_err : ∀ err, Demos.Scheme.Semantics.expandArgs rest = .error err → R = .error err) :
    ∃ n m', ReachOff names src n (argsStep M (ref ap) wl g envf) m' ∧
      XEnd t0 tc m m' σ cost R ∧ LitsEnd R m' U := by
  have htc := hs0.tc_le
  have ht0 := hs0.t0_pos
  have hns := hs0.noSyms
  have hapU : Used M.heap M.top.toNat ap := hapn.2
  have hap24 : ap < 2 ^ 24 := new_lt hx hapn
  have hap61 : ap < 2 ^ 61 := by omega
  have hapc : kindByte (M.heap[ap]!).kind = K_CODE := by
    rw [hap]; exact kindByte_mkKind (by decide) (by decide)
  have hdc := datumCost_pos rest
  have hagF0 : ∀ F : Machine, (∀ i, Used M.heap M.top.toNat i → i ≠ ap → F.heap[i]! = M.heap[i]!) →
      ∀ i, Used M0.heap M0.top.toNat i → i ≠ ap → F.heap[i]! = M0.heap[i]! := by
    intro F hagF i hi hne
    rw [hagF i (used_mono hi htop0 (hag0 i hi hne)) hne, hag0 i hi hne]
  have hfe' : ∀ F : Machine, XExt m F → M.top.toNat ≤ F.top.toNat →
      (∀ i, Used M.heap M.top.toNat i → i ≠ ap → F.heap[i]! = M.heap[i]!) →
      CodeRep F.heap m.top.toNat (NewIn m F) (ExpConst F.heap tc) σ wf fe := by
    intro F hxF htF hagF
    exact code_move hx0 hxF htc htM (le_trans htop0 htF) hap0 (hagF0 F hagF) hNf hfe
  have hfF : ∀ F : Machine,
      (∀ i, Used M.heap M.top.toNat i → i ≠ ap → F.heap[i]! = M.heap[i]!) →
      codeFoot F.heap wf fe = codeFoot M0.heap wf fe := by
    intro F hagF
    refine hfe.codeFoot_same (fun i _ hi _ => ?_)
      (data_same (le_trans htc hx0.top) fun i hi hk => ?_)
    · obtain ⟨hu, -, hne⟩ := hNf i hi
      exact hagF0 F hagF i hu hne
    · exact hagF0 F hagF i hi fun e => hk (hap0 i hi e)
  have hnc : ∀ (F : Machine), (∀ i, Used M.heap M.top.toNat i → i ≠ ap → F.heap[i]! = M.heap[i]!) →
      ∀ i, Used M.heap M.top.toNat i → kindByte (M.heap[i]!).kind ≠ K_CODE →
        F.heap[i]! = M.heap[i]! :=
    fun F hagF i hi hk => hagF i hi fun e => hk (e ▸ hapc)
  by_cases hnil : rest = .nil
  · subst hnil
    have hcode : CodeRep M.heap m.top.toNat (NewIn m M) (ExpConst M.heap tc) σ (ref ap)
        (.app fe []) :=
      .app (codeAt_of hap hapn.2.1 hapn hap24)
        (by rw [hap]; exact hfe' M hx le_rfl fun _ _ _ => rfl) (by rw [hap]; exact .nil)
        (by simp)
    have hlits : LitsIn M.heap (ref ap) (.app fe []) U := by
      have e : codeFoot M.heap (ref ap) (.app fe []) = codeFoot M0.heap wf fe := by
        rw [codeFoot_app_ref _ hap61, hap, chainFoot_nil, List.append_nil]
        exact hfF M fun _ _ _ => rfl
      rw [LitsIn, e]
      exact ⟨hfN, fun j hj => hLU j (List.mem_append_left _ (hfL j hj))⟩
    refine stop ?_
    unfold argsStep
    rw [ite_eq_left (nil_true hl), hres_ok [] rfl]
    exact ⟨XEnd.ok ht0 hns (hx.upd _ _ _ _ _ _) rfl hk (show room m ≤ room M + cost by omega) hcode,
      LitsEnd.ok hlits⟩
  have hw : (wl == NILV) = false := nil_false hl hnil
  unfold argsStep
  rw [hw]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : 0 < room M
  swap
  · exact stop (spent_end (spent_startList ((((spent_alloc hx ht0 hns h1 _ _ _ _ _).setB _ _).upd _
      _ _ _ _ _).pushFrame _ _ _ _) _ _) (by omega))
  obtain ⟨A2, hA2k⟩ := node_of hx h1 C_CHAIN 0 NONE 0
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  set M2 := node M C_CHAIN 0 NONE 0 with hM2
  generalize hc : Fresh M 0 = c at A2
  rw [A2.val]
  have hcap : c ≠ ap := fun e => A2.fresh (e ▸ hapU)
  have hap2 : M2.heap[ap]! = ⟨mkKind K_CODE C_APP L, wf, NONE, 0, 0⟩ := by
    rw [A2.other ap (Ne.symm hcap), hap]
  have hapn2 : NewIn m M2 ap := new_mono hapn A2.top (A2.other ap (Ne.symm hcap))
  rw [setB_eq _ hap61, hap2]
  obtain ⟨X3, hs3, ho3⟩ := write_of A2.ext hapn2 ⟨mkKind K_CODE C_APP L, wf, ref c, 0, 0⟩
    (newKind_code C_APP L)
    (FixedSlot.setB (((hx.fixed ap hapn).of_eq hap).mono A2.used) (anchored_used A2.ext.inv A2.new.2))
  set M3 := { M2 with heap := M2.heap.set! ap ⟨mkKind K_CODE C_APP L, wf, ref c, 0, 0⟩ } with hM3
  have hs3' : M3.heap[ap]! = ⟨mkKind K_CODE C_APP L, wf, ref c, 0, 0⟩ := hs3
  have ho3' : ∀ j, j ≠ ap → M3.heap[j]! = M2.heap[j]! := ho3
  have henv3 : envf M3 = E := henv M3 A2.env
  have X3' : XExt m { M3 with env := envf M3 } := X3.upd _ _ _ _ _ _
  have hr3 : room { M3 with env := envf M3 } = room M2 := rfl
  have hAr2 := A2.room
  by_cases h3 : 0 < room { M3 with env := envf M3 }
  swap
  · exact stop (spent_end (spent_startList (spent_push X3' ht0 hns h3 _ _ _ _) _ _) (by omega))
  obtain ⟨A4, hA4k⟩ := push_of X3' h3 X_ARGS (ref ap) 0 0
    (FixedSlot.frame (by decide) (by show Anchored _ _ M2.k; rw [hA2k, hk]; exact X3'.anchored hs0.k)
      (anchored_used X3'.inv (used_kind hapn2.2 le_rfl (by rw [hs3, hap2]))) Anchored.zero
      Anchored.zero)
  set M4 := pushFrame { M3 with env := envf M3 } X_ARGS (ref ap) 0 0 with hM4
  generalize hfr : Fresh { M3 with env := envf M3 } 0 = fr at A4 hA4k
  have hAr4 := A4.room
  have hcU3 : Used M3.heap M3.top.toNat c := used_mono A2.new.2 le_rfl (ho3' c hcap)
  have hfrc : fr ≠ c := fun e => A4.fresh (e ▸ hcU3)
  have hapU3 : Used M3.heap M3.top.toNat ap := used_kind hapn2.2 le_rfl (by rw [hs3', hap2])
  have hfrap : fr ≠ ap := fun e => A4.fresh (e ▸ hapU3)
  have hagM4 : ∀ i, Used M.heap M.top.toNat i → i ≠ ap → M4.heap[i]! = M.heap[i]! := by
    intro i hi hne
    have hic : i ≠ c := fun e => A2.fresh (e ▸ hi)
    have hi3 : Used M3.heap M3.top.toNat i :=
      used_mono hi A2.top (by rw [ho3' i hne, A2.other i hic])
    have hifr : i ≠ fr := fun e => A4.fresh (e ▸ hi3)
    rw [A4.other i hifr]
    show M3.heap[i]! = _
    rw [ho3' i hne, A2.other i hic]
  rw [hg M4 hagM4]
  have htop4 : M.top.toNat ≤ M4.top.toNat := le_trans A2.top A4.top
  have hfr4 : M4.heap[fr]! = ⟨mkKind K_FRAME X_ARGS 0, m.k, ref ap, 0, 0⟩ := by
    rw [A4.slot]
    show (⟨mkKind K_FRAME X_ARGS 0, M2.k, ref ap, 0, 0⟩ : Slot) = _
    rw [hA2k, hk]
  have hap4 : M4.heap[ap]! = ⟨mkKind K_CODE C_APP L, wf, ref c, 0, 0⟩ := by
    rw [A4.other ap (Ne.symm hfrap)]; exact hs3'
  have hc4 : M4.heap[c]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [A4.other c (Ne.symm hfrc)]
    show M3.heap[c]! = _
    rw [ho3' c hcap, A2.slot]
  have hfr61 : fr < 2 ^ 61 := by have := A4.lt; omega
  have hd4 : DataSame M.heap M4.heap tc := data_same (le_trans htc hx.top) (hnc M4 hagM4)
  have hl4 : DatumRep M4.heap tc wl rest := dat_move (le_trans htc hx.top) (hnc M4 hagM4) hl
  have hfoot4 : footList M4.heap wl rest = footList M.heap wl rest := hl.footList_same hd4
  by_cases hpr : ∃ a r, rest = .pair a r
  · obtain ⟨a, r, rfl⟩ := hpr
    have hsc4 : ScopeRep M4.heap M4.top.toNat M4.env σ := by
      rw [A4.env]
      show ScopeRep _ _ (envf M3) σ
      rw [henv3]
      exact scope_move htop4 (hnc M4 hagM4) hsc
    have hcn4 : NewIn m M4 c := new_mono A2.new (le_trans (le_of_eq rfl) A4.top) (by
      rw [hc4, A2.slot])
    refine walk_bind IH hs0 A4.ext hl4 (by rw [hfoot4]; exact (List.nodup_append.mp hLN).2.1)
      hsc4 hcn4 (by rw [hc4]) (by rw [hc4]) (by rw [hA4k]; exact anchored_used A4.ext.inv A4.new.2)
      hN hlen (by simp only [datumCost] at hcost; omega) (fun err h => hres_err err (args_err h)) ?_
    intro es p W' hres hxW hmW hkW hvW htopW hroomW hagW hchW hndW hsubW
    have hfrW : W'.heap[fr]! = ⟨mkKind K_FRAME X_ARGS 0, m.k, ref ap, 0, 0⟩ := by
      rw [hagW fr A4.new.2 hfrc, hfr4]
    have hkW' : W'.k = ref fr := by rw [hkW, hA4k]
    obtain ⟨L', hret⟩ := ret_args hkW' hfr61 hfrW
    refine then_return hxW.live hmW ?_
    rw [hret]
    cases p with
    | false =>
      have hc : (W'.val == LISTIMPROPER) = true := by rw [hvW]; rfl
      rw [ite_eq_left hc, hres_err .improper (by rw [args_ok hres]; rfl)]
      refine stop ?_
      exact error_end (err := .improper) ht0 hns (ext_loc hxW L') M_IMPROPER 0 (by decide) rfl
        (show room m ≤ room W' + cost by simp only [datumCost] at hcost; omega)
    | true =>
      have hc : (W'.val == LISTIMPROPER) = false := by rw [hvW]; rfl
      rw [ite_eq_right (by rw [hc]; decide), hres_ok es (by rw [args_ok hres]; rfl)]
      have hapUW : Used M4.heap M4.top.toNat ap := used_kind hapU htop4 (by rw [hap4, hap])
      have hapW : W'.heap[ap]! = ⟨mkKind K_CODE C_APP L, wf, ref c, 0, 0⟩ := by
        rw [hagW ap hapUW hcap.symm, hap4]
      have hagF : ∀ i, Used M.heap M.top.toNat i → i ≠ ap → W'.heap[i]! = M.heap[i]! := by
        intro i hi hne
        have hic : i ≠ c := fun e => A2.fresh (e ▸ hi)
        rw [hagW i (used_mono hi htop4 (hagM4 i hi hne)) hic, hagM4 i hi hne]
      have hcode : CodeRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc) σ (ref ap)
          (.app fe es) :=
        .app (codeAt_of hapW hapn.2.1 (new_kind hapn (le_trans htop4 htopW) (by rw [hapW, hap]))
            hap24) (by rw [hapW]; exact hfe' W' hxW (le_trans htop4 htopW) hagF)
          (by rw [hapW]; exact hchW)
          (by have := list_len hres; omega)
      have hlits : LitsIn W'.heap (ref ap) (.app fe es) U := by
        have e : codeFoot W'.heap (ref ap) (.app fe es) =
            codeFoot M0.heap wf fe ++ chainFoot W'.heap (ref c) es := by
          rw [codeFoot_app_ref _ hap61, hapW]
          dsimp only
          rw [hfF W' hagF]
        refine LitsIn.append e hfN hndW hfL (fun j hj => ?_) hLN hLU
        have h1 := hsubW j hj
        rw [hfoot4] at h1
        exact h1
      have hroomF : room m ≤ room W' + cost := by simp only [datumCost] at hcost; omega
      refine stop ?_
      exact ⟨XEnd.ok ht0 hns ((ext_loc hxW L').upd _ _ _ _ _ _) rfl rfl hroomF hcode,
        LitsEnd.ok hlits⟩
  · have hargs : Demos.Scheme.Semantics.expandArgs rest = .error .improper := by
      cases rest with
      | nil => exact absurd rfl hnil
      | pair a r => exact absurd ⟨a, r, rfl⟩ hpr
      | _ => rfl
    have hnp : isPair M4.heap wl = false := not_pair hl4 fun a r e => hpr ⟨a, r, e⟩
    have hsl : startList M4 (ref c) wl = expanded M4 LISTIMPROPER := by
      unfold startList; rw [hnp]; rfl
    rw [hsl, hres_err _ hargs]
    have hxE : XExt m (expanded M4 LISTIMPROPER) := A4.ext.upd _ _ _ _ _ _
    obtain ⟨L', hret⟩ := ret_args (M := expanded M4 LISTIMPROPER) hA4k hfr61 hfr4
    refine then_return hxE.live rfl ?_
    rw [hret]
    simp only [expanded, beq_self_eq_true, ↓reduceIte]
    refine stop ?_
    exact error_end (err := .improper) ht0 hns (ext_loc hxE L') M_IMPROPER 0 (by decide) rfl
      (by
        have e : ∀ M : Machine, room { expanded M LISTIMPROPER with loc := L' } = room M :=
          fun _ => rfl
        rw [e]; omega)

/-! ## Atoms -/

theorem atom_const {t0 tc : Nat} {m : Machine} {d : Datum} {σ : List Var}
    (hs : XStart t0 tc m d σ) (hdat : DatumRep m.heap tc m.x d) (hk : datumKind d ≠ K_SYMBOL)
    (hp : datumKind d ≠ K_PAIR) (hv : datumKind d ≠ K_VECTOR) (hn : d ≠ .nil) :
    XEnd t0 tc m (expandStep m) σ (expCost d) (.ok (.const (.datum d))) ∧
      LitsEnd (.ok (.const (.datum d))) (expandStep m) (FootIn m.heap m.x d) := by
  rw [expandStep_const hdat hk hp hv hn]
  have hx0 := XExt.refl hs.inv hs.live
  refine end_alloc hs.t0_pos hs.noSyms hx0 rfl (NewKind.code C_CONST) m.x 0 0
    (FixedSlot.code (by decide) (hdat.anchored.mono fun _ hj => hj.mono hs.tc_le) Anchored.zero
      Anchored.zero)
    (by unfold expCost; have := datumCost_pos d; omega) fun A => ?_
  have hag : ∀ i, Used m.heap m.top.toNat i → kindByte (m.heap[i]!).kind ≠ K_CODE →
      (allocSlot m (codeKind C_CONST) m.x 0 0 0).heap[i]! = m.heap[i]! :=
    fun i hi _ => A.other i fun e => A.fresh (e ▸ hi)
  refine ⟨.const (codeAt_of A.slot A.pos A.new A.lt) ?_, litsIn_const (data_same hs.tc_le hag) hdat
    (by rw [fa_ref_eq _ (by have := A.lt; omega), A.slot]) hs.tree fun j hj => hj⟩
  rw [A.slot]
  exact dat_move hs.tc_le hag hdat

theorem atom_sym {t0 tc : Nat} {m : Machine} {s : Sym} {σ : List Var} {U : Nat → Prop}
    (hs : XStart t0 tc m (.sym s) σ) (hdat : DatumRep m.heap tc m.x (.sym s)) :
    XEnd t0 tc m (expandStep m) σ (expCost (.sym s))
      (Demos.Scheme.Semantics.expand (.sym s)) ∧
      LitsEnd (Demos.Scheme.Semantics.expand (.sym s)) (expandStep m) U := by
  have hsym : SymObj m.heap tc m.x s := hdat.sym_inv
  have hsymT : SymObj m.heap m.top.toNat m.x s := hsym.keep (Keep.refl (fun _ => none) _ _) hs.tc_le
  have hkw := hsym.keywordOf
  have hk : isKind m.heap m.x K_SYMBOL = true := by rw [isKind_datum hdat]; rfl
  have hp : isPair m.heap m.x = false := by rw [isPair_datum hdat]; rfl
  have hx0 := XExt.refl hs.inv hs.live
  by_cases hkey : Demos.Scheme.Semantics.isKeyword s = true
  · have hne : (kwCode s != 0) = true := by simp [kwCode_keyword hkey]
    have : expandStep m = syntaxError m M_KEYWORD (kwCode s) := by
      unfold expandStep
      simp only [hp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hk, hkw, hne]
    rw [this]
    have hex : Demos.Scheme.Semantics.expand (.sym s) = .error (.keyword s) := by
      simp [Demos.Scheme.Semantics.expand, hkey]
    rw [hex]
    exact error_end hs.t0_pos hs.noSyms hx0 _ _ (by decide) ⟨rfl, rfl⟩ (Nat.le_add_right _ _)
  · have hkf : Demos.Scheme.Semantics.isKeyword s = false := by simpa using hkey
    have hz : (kwCode s != 0) = false := by simp [(kwCode_eq_zero s).mpr hkf]
    have hex : Demos.Scheme.Semantics.expand (.sym s) = .ok (.var (.id s)) := by
      simp [Demos.Scheme.Semantics.expand, hkf]
    rw [hex]
    have hlook := hs.scope.lookupScope hs.syms (by have := hs.len; omega) hsymT
    have hvar : varCode m m.x = if (scopeResult σ (.id s)).2 then
        node m C_LREF (UInt64.ofNat (scopeResult σ (.id s)).1) 0 0 else node m C_GREF m.x 0 0 := by
      unfold varCode; rw [hlook]
    have hstep : expandStep m = expanded (varCode m m.x) (varCode m m.x).val := by
      unfold expandStep
      simp only [hp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hk, hkw, hz]
    rw [hstep, hvar]
    have hc1 : 1 ≤ expCost (.sym s) := by unfold expCost datumCost; omega
    cases hsi : scopeIndex σ (.id s) with
    | some n =>
      have hr : scopeResult σ (.id s) = (n, true) := by unfold scopeResult; rw [hsi]
      rw [hr]
      simp only [ite_true]
      have hn24 : n < 2 ^ 24 := by
        have := scopeIndex_lt hsi; have := hs.len; omega
      exact end_alloc hs.t0_pos hs.noSyms hx0 rfl (NewKind.code C_LREF) _ 0 0
        (FixedSlot.mk' (FixedKind.code _) (fun h => absurd h (by unfold Traced; decide))
          (fun _ => Anchored.zero) (fun _ => Anchored.zero) (fun _ => Anchored.zero)) (by omega)
        fun A => ⟨.lref (codeAt_of A.slot A.pos A.new A.lt) (by rw [A.slot]) hn24 hsi,
          LitsIn.var _ _ _ _⟩
    | none =>
      have hr : scopeResult σ (.id s) = (σ.length, false) := by unfold scopeResult; rw [hsi]
      rw [hr]
      simp only [Bool.false_eq_true, ite_false]
      exact end_alloc hs.t0_pos hs.noSyms hx0 rfl (NewKind.code C_GREF) _ 0 0
        (FixedSlot.code (by decide) hsymT.anchored Anchored.zero Anchored.zero) (by omega)
        fun A => ⟨.gref (codeAt_of A.slot A.pos A.new A.lt)
          (by rw [A.slot]; exact hsymT.ext A.ext le_rfl) hsi, LitsIn.var _ _ _ _⟩

end XApp

/-- An atom, a string, the empty combination, a vector, or an identifier ends in one step: a
constant node, a syntax error, or the node of a variable. -/
theorem xspec_atom (d : Datum) (hd : ∀ a b, d ≠ .pair a b) : XSpecMode EXPAND d := by
  intro names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat : DatumRep m.heap tc m.x d := hs.datum (by rw [hmode]; decide)
  have hx0 : XExt m m := XExt.refl hs.inv hs.live
  refine ⟨1, _, XApp.reach_expand names src hs.live hmode, ?_⟩
  cases d with
  | pair a b => exact absurd rfl (hd a b)
  | nil =>
    have hn : (m.x == NILV) = true := XApp.nil_true hdat
    have : expandStep m = syntaxError m M_EMPTY 0 := by
      unfold expandStep
      simp [datumKind, K_SYMBOL, K_PAIR, isKind_datum hdat, isPair_datum hdat, hn]
    rw [this]
    exact XApp.error_end hs.t0_pos hs.noSyms hx0 _ _ (by decide) rfl (Nat.le_add_right _ _)
  | vec e =>
    have hn : (m.x == NILV) = false := XApp.nil_false hdat (by simp)
    have : expandStep m = syntaxError m M_VECTOR 0 := by
      unfold expandStep
      simp [datumKind, K_SYMBOL, K_PAIR, K_VECTOR, isKind_datum hdat, isPair_datum hdat, hn]
    rw [this]
    exact XApp.error_end hs.t0_pos hs.noSyms hx0 _ _ (by decide) rfl (Nat.le_add_right _ _)
  | sym s => exact XApp.atom_sym hs hdat
  | bool b =>
    exact XApp.atom_const hs hdat (by simp [datumKind, K_SYMBOL]) (by simp [datumKind, K_PAIR])
      (by simp [datumKind, K_VECTOR]) (by simp)
  | int n =>
    exact XApp.atom_const hs hdat (by simp [datumKind, K_SYMBOL]) (by simp [datumKind, K_PAIR])
      (by simp [datumKind, K_VECTOR]) (by simp)
  | char c =>
    exact XApp.atom_const hs hdat (by simp [datumKind, K_SYMBOL]) (by simp [datumKind, K_PAIR])
      (by simp [datumKind, K_VECTOR]) (by simp)
  | str s =>
    exact XApp.atom_const hs hdat (by simp [datumKind, K_SYMBOL, K_STRING])
      (by simp [datumKind, K_PAIR, K_STRING]) (by simp [datumKind, K_VECTOR, K_STRING]) (by simp)

/-! ## The forms that end in one step with an error

`define` where an expression is required, the forms `delay`, `do`, and `let*`, which the profile
omits, and the keywords `=>`, `else`, `unquote`, and `unquote-splicing` as the keyword of an
expression end in one step with the reference's syntax error. -/

theorem formSpec_define : FormSpec (kw "define") :=
  XApp.late_spec (entry := M_DEFINITION) (detail := 0) (err := .definition) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "define") = KW_DEFINE by decide +kernel]; rfl)
    (by decide) (fun _ _ => rfl)
    (fun rest => by rw [XApp.ref_late' rest (by decide +kernel), ite_eq_left (by decide +kernel)])

theorem formSpec_delay : FormSpec (kw "delay") :=
  XApp.late_spec (entry := M_UNSUPPORTED) (detail := KW_DELAY)
    (err := .unsupported (kw "delay")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "delay") = KW_DELAY by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_left (by decide +kernel)])

theorem formSpec_do : FormSpec (kw "do") :=
  XApp.late_spec (entry := M_UNSUPPORTED) (detail := KW_DO)
    (err := .unsupported (kw "do")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "do") = KW_DO by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_left (by decide +kernel)])

theorem formSpec_letStar : FormSpec (kw "let*") :=
  XApp.late_spec (entry := M_UNSUPPORTED) (detail := KW_LETSTAR)
    (err := .unsupported (kw "let*")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "let*") = KW_LETSTAR by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_left (by decide +kernel)])

theorem formSpec_arrow : FormSpec (kw "=>") :=
  XApp.late_spec (entry := M_MISPLACED) (detail := KW_ARROW)
    (err := .misplaced (kw "=>")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "=>") = KW_ARROW by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_right (by decide +kernel)])

theorem formSpec_else : FormSpec (kw "else") :=
  XApp.late_spec (entry := M_MISPLACED) (detail := KW_ELSE)
    (err := .misplaced (kw "else")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "else") = KW_ELSE by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_right (by decide +kernel)])

theorem formSpec_unquote : FormSpec (kw "unquote") :=
  XApp.late_spec (entry := M_MISPLACED) (detail := KW_UNQUOTE)
    (err := .misplaced (kw "unquote")) (by decide +kernel)
    (fun M form => by rw [show kwCode (kw "unquote") = KW_UNQUOTE by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_right (by decide +kernel)])

theorem formSpec_unquoteSplicing : FormSpec (kw "unquote-splicing") :=
  XApp.late_spec (entry := M_MISPLACED) (detail := KW_UNQUOTE_SPLICING)
    (err := .misplaced (kw "unquote-splicing")) (by decide +kernel)
    (fun M form => by
      rw [show kwCode (kw "unquote-splicing") = KW_UNQUOTE_SPLICING by decide +kernel]; rfl)
    (by decide) (fun _ _ => ⟨rfl, by decide +kernel⟩)
    (fun rest => by
      rw [XApp.ref_late' rest (by decide +kernel), ite_eq_right (by decide +kernel),
        ite_eq_right (by decide +kernel)])

/-! ## `quote` -/

/-- `(quote d)` becomes a constant node of `d`; every other form of `quote` is a syntax error. -/
theorem formSpec_quote : FormSpec (kw "quote") := by
  intro N rest _ _ names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have hx1 : XExt m { m with loc := XApp.loc1 m } := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  obtain ⟨_, -, hrest⟩ := XApp.pair_parts hdat
  refine ⟨1, _, XApp.reach_expand names src hs.live hmode, ?_⟩
  rw [XApp.expandStep_kw hdat (by decide +kernel),
    show kwCode (kw "quote") = KW_QUOTE by decide +kernel, XApp.ref_quote]
  have hform : ∀ M form, expandForm M KW_QUOTE form =
      if isPair M.heap (fb M.heap form) && fb M.heap (fb M.heap form) == NILV then
        expanded (node M C_CONST (fa M.heap (fb M.heap form)) 0 0)
          (node M C_CONST (fa M.heap (fb M.heap form)) 0 0).val
      else syntaxError M M_BADFORM KW_QUOTE := fun _ _ => rfl
  split
  · rename_i d
    obtain ⟨hp, hd, hn⟩ := XApp.pair_parts hrest
    have hc : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = true := by
      rw [hp, XApp.nil_true hn]; rfl
    rw [hform]
    dsimp only
    rw [ite_eq_left hc]
    refine XApp.end_alloc hs.t0_pos hs.noSyms hx1 rfl (NewKind.code C_CONST) _ 0 0
      (FixedSlot.code (by decide) (hd.anchored.mono fun _ hj => hj.mono hs.tc_le) Anchored.zero
        Anchored.zero)
      (by show room m < room m + _; unfold expCost; simp only [datumCost]; omega) fun A => ?_
    refine ⟨.const (XApp.codeAt_of A.slot A.pos A.new A.lt) ?_,
      XApp.litsIn_const (XApp.data_same hs.tc_le fun i hi _ => A.other i fun e => A.fresh (e ▸ hi))
        hd (by rw [fa_ref_eq _ (by have := A.lt; omega), A.slot])
        (XApp.nodup_car (XApp.nodup_cdr hs.tree)) fun j hj => XApp.mem_cdr (XApp.mem_car hj)⟩
    rw [A.slot]
    exact XApp.dat_move hs.tc_le (fun i hi _ => by
      rw [A.other i fun e => A.fresh (e ▸ hi)]) hd
  · rename_i hne
    have hc : (isPair m.heap (fb m.heap m.x) && fb m.heap (fb m.heap m.x) == NILV) = false := by
      cases rest with
      | pair d r =>
        obtain ⟨hp, -, hr⟩ := XApp.pair_parts hrest
        rw [hp, XApp.nil_false hr (fun e => hne d (by rw [e]))]; rfl
      | _ => rw [XApp.not_pair hrest (by simp)]; rfl
    rw [hform]
    dsimp only
    rw [ite_eq_right (by rw [hc]; decide)]
    exact XApp.error_end hs.t0_pos hs.noSyms hx1 _ _ (by decide) ⟨rfl, by decide +kernel⟩
      (Nat.le_add_right _ _)

/-! ## Calls -/

/-- A call whose operator is a variable: the node of the variable's code and the node `C_APP` in
the first step, then the operands. -/
theorem xspec_appSym (N : Nat) (s : Sym) (rest : Datum) (IH : XBelow N)
    (hN : datumSize (.pair (.sym s) rest) = N) (hk : Demos.Scheme.Semantics.isKeyword s = false) :
    XSpecMode EXPAND (.pair (.sym s) rest) := by
  intro names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  obtain ⟨_, hfd, hrest⟩ := XApp.pair_parts hdat
  obtain ⟨i0, n0, ho0, hk0, -, -⟩ := hdat.pair_inv
  have hi0 : Used m.heap m.top.toNat i0 :=
    (ho0.mono htc).used (by rw [hk0, kindByte_mkKind (by decide) (by decide)]; decide)
  rw [XApp.ref_sym s rest hk]
  refine XApp.first_step hs.live hmode ?_
  rw [XApp.expandStep_appSym hdat hk]
  dsimp only
  set M1 := { m with loc := XApp.loc1 m } with hM1
  have hx1 : XExt m M1 := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  have hr1 : room M1 = room m := rfl
  obtain ⟨sub, a, hvc, hsub, hta, hcode⟩ := XApp.var_node hs (M := M1) rfl rfl hfd.sym_inv
  rw [hvc]
  have hcost0 : 2 + 32 * datumCost rest ≤ expCost (.pair (.sym s) rest) := by
    unfold expCost; simp only [datumCost]; omega
  have hdc := datumCost_pos rest
  by_cases h1 : 0 < room M1
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end
      (XApp.spent_argsStep ((XApp.spent_alloc hx1 ht0 hns h1 _ _ _ _ _).alloc _ _ _ _ _) _ _ _ _)
      (by omega)
  obtain ⟨A2, hA2k⟩ := XApp.node_of hx1 h1 sub a 0 0
    (FixedSlot.mk' (FixedKind.code sub hsub) hta (fun _ => Anchored.zero) (fun _ => Anchored.zero)
      (fun _ => Anchored.zero)) hsub
  set M2 := node M1 sub a 0 0 with hM2
  generalize hv : Fresh M1 0 = v at A2
  rw [A2.val]
  have hA2r := A2.room
  by_cases h2 : 0 < room M2
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end
      (XApp.spent_argsStep (XApp.spent_alloc A2.ext ht0 hns h2 _ _ _ _ _) _ _ _ _) (by omega)
  obtain ⟨A3, hA3k⟩ := XApp.nodeAt_of A2.ext h2 C_APP (countOf (slotAt m.heap m.x).kind) (ref v)
    NONE 0 (FixedSlot.code (by decide) (anchored_used A2.ext.inv A2.new.2) Anchored.none Anchored.zero)
  set M3 := nodeAt M2 C_APP (countOf (slotAt m.heap m.x).kind) (ref v) NONE 0 with hM3
  generalize hap : Fresh M2 0 = ap at A3
  rw [A3.val]
  have hA3r := A3.room
  have hvap : v ≠ ap := fun e => A3.fresh (e ▸ A2.new.2)
  have hv3 : M3.heap[v]! = ⟨codeKind sub, a, 0, 0, 0⟩ := by rw [A3.other v hvap, A2.slot]
  have hvn3 : NewIn m M3 v := XApp.new_mono A2.new A3.top (A3.other v hvap)
  have hapc3 : kindByte (M3.heap[ap]!).kind = K_CODE := by
    rw [A3.slot]; exact kindByte_mkKind (by decide) (by decide)
  have hdat3 : DatumRep M3.heap tc m.x (.pair (.sym s) rest) :=
    XApp.dat_move htc (fun i hi _ => A3.ext.agree i hi) hdat
  have hi03 : Used M3.heap M3.top.toNat i0 := A3.ext.used hi0
  have hi0ap : i0 ≠ ap := fun e => A3.fresh (e ▸ A2.ext.used hi0)
  have hd3 : DataSame m.heap M3.heap tc := XApp.data_same htc fun i hi _ => A3.ext.agree i hi
  have hft3 : footList M3.heap (fb M3.heap m.x) rest = footList m.heap (fb m.heap m.x) rest := by
    rw [(XApp.fa_same hd3 hdat).2]; exact hrest.footList_same hd3
  refine XApp.args_end (M0 := M3) (Nf := fun i => i = v) (E := m.env) (Lf := []) IH hs A3.ext
    A3.ext (by rw [hA3k, hA2k]) A3.slot A3.new le_rfl A3.ext.top (fun _ _ _ => rfl)
    (fun i _ e => by rw [e]; exact hapc3)
    (fun i e => by subst e; exact ⟨hvn3.2, hvn3.1, hvap⟩)
    (hcode M3.heap (fun i => i = v) v _ hv3 A2.pos rfl A2.lt fun w s h => h.ext A3.ext le_rfl)
    (XApp.pair_parts hdat3).2.2
    (by rw [codeFoot_var]; exact List.nodup_nil)
    (fun j hj => by rw [codeFoot_var] at hj; cases hj)
    (by rw [List.nil_append, hft3]; exact XApp.nodup_cdr hs.tree)
    (fun j hj => by rw [List.nil_append, hft3] at hj; exact XApp.mem_cdr hj)
    (fun M' e => by show M'.env = m.env; rw [e, A3.env, A2.env])
    (hs.scope.ext A3.ext)
    (fun M' hag => by
      show fb M'.heap m.x = fb M3.heap m.x
      unfold fb
      rw [ho0.1, slotAt_ref _ ho0.lt, slotAt_ref _ ho0.lt, hag i0 hi03 hi0ap])
    (by simp only [datumSize] at hN; omega)
    (by have := hs.len; simp only [datumSize] at this; omega)
    (by omega)
    (fun args h => by unfold XApp.symResult; rw [h])
    (fun err h => by unfold XApp.symResult; rw [h])

/-- A call whose operator is no symbol: the node `C_APP` and the frame `X_APPOP` in the first step,
the expansion of the operator, then the operands. -/
theorem xspec_appGen (N : Nat) (f rest : Datum) (IH : XBelow N) (hN : datumSize (.pair f rest) = N)
    (hf : ∀ s, f ≠ .sym s) : XSpecMode EXPAND (.pair f rest) := by
  intro names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  obtain ⟨_, hfd, hrest⟩ := XApp.pair_parts hdat
  rw [XApp.ref_gen f rest hf]
  refine XApp.first_step hs.live hmode ?_
  rw [XApp.expandStep_appGen hdat hf]
  set M1 := { m with loc := XApp.loc1 m } with hM1
  have hx1 : XExt m M1 := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  have hr1 : room M1 = room m := rfl
  have hcost0 : 2 + 32 * datumCost f + 32 * datumCost rest ≤ expCost (.pair f rest) := by
    unfold expCost; simp only [datumCost]; omega
  have hdc := datumCost_pos rest
  by_cases h1 : 0 < room M1
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end
      (((XApp.spent_alloc hx1 ht0 hns h1 _ _ _ _ _).pushFrame _ _ _ _).upd _ _ _ _ _ _) (by omega)
  obtain ⟨A2, hA2k⟩ := XApp.nodeAt_of hx1 h1 C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE 0
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  set M2 := nodeAt M1 C_APP (countOf (slotAt m.heap m.x).kind) 0 NONE 0 with hM2
  generalize hap : Fresh M1 0 = ap at A2
  rw [A2.val]
  have hA2r := A2.room
  by_cases h2 : 0 < room M2
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end ((XApp.spent_push A2.ext ht0 hns h2 _ _ _ _).upd _ _ _ _ _ _) (by omega)
  obtain ⟨A3, hA3k⟩ := XApp.push_of A2.ext h2 X_APPOP (ref ap) (fb M2.heap m.x) M2.env
    (FixedSlot.frame (by decide) (by rw [hA2k]; exact A2.ext.anchored hs.k)
      (anchored_used A2.ext.inv A2.new.2)
      ((XApp.pair_parts (XApp.dat_move htc (fun i hi _ => A2.ext.agree i hi) hdat)).2.2.anchored.mono
        fun _ hj => hj.mono (le_trans htc A2.ext.top))
      (by rw [A2.env]; exact (hs.scope.ext A2.ext).anchored))
  set M3 := pushFrame M2 X_APPOP (ref ap) (fb M2.heap m.x) M2.env with hM3
  generalize hfr : Fresh M2 0 = fr at A3 hA3k
  have hA3r := A3.room
  have hapU2 : Used M2.heap M2.top.toNat ap := A2.new.2
  have hfrap : fr ≠ ap := fun e => A3.fresh (e ▸ hapU2)
  have hap3 : M3.heap[ap]! = ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind), 0, NONE, 0,
      0⟩ := by rw [A3.other ap (Ne.symm hfrap), A2.slot]
  have hapU3 : Used M3.heap M3.top.toNat ap :=
    XApp.used_mono hapU2 A3.top (A3.other ap (Ne.symm hfrap))
  have hfr3 : M3.heap[fr]! = ⟨mkKind K_FRAME X_APPOP 0, m.k, ref ap, fb M2.heap m.x, m.env⟩ := by
    rw [A3.slot, hA2k, A2.env]
  have hdat2 : DatumRep M2.heap tc m.x (.pair f rest) :=
    XApp.dat_move htc (fun i hi _ => A2.ext.agree i hi) hdat
  have hxs : XExt m { M3 with x := fa m.heap m.x } := A3.ext.upd _ _ _ _ _ _
  have hd3 : DataSame m.heap M3.heap tc := XApp.data_same htc fun i hi _ => A3.ext.agree i hi
  have hff3 : footList M3.heap (fa m.heap m.x) f = footList m.heap (fa m.heap m.x) f :=
    hfd.footList_same hd3
  refine XApp.sub_bind IH hs hxs (by show M3.mode = EXPAND; rw [A3.mode, A2.mode]; exact hmode)
    (XApp.dat_move htc (fun i hi _ => A3.ext.agree i hi) hfd)
    (by show (footList M3.heap (fa m.heap m.x) f).Nodup; rw [hff3]; exact XApp.nodup_car hs.tree)
    (by show Anchored _ _ M3.k; rw [hA3k]; exact anchored_used A3.ext.inv A3.new.2)
    (by show ScopeRep M3.heap M3.top.toNat M3.env σ; rw [A3.env, A2.env]; exact hs.scope.ext A3.ext)
    (by simp only [datumSize] at hN; omega)
    (by have := hs.len; simp only [datumSize] at this; omega)
    (by
      show room m + expCost f ≤ room M3 + expCost (.pair f rest)
      unfold expCost at hcost0 ⊢; omega)
    (fun err h => by unfold XApp.genResult; rw [h]) ?_
  intro fe M' hfe hst hmo hk' hxM' hag' htop' hroom' hcode' hlits
  have hroom'' : room M3 ≤ room M' + expCost f := hroom'
  have hfrW : M'.heap[fr]! = ⟨mkKind K_FRAME X_APPOP 0, m.k, ref ap, fb M2.heap m.x, m.env⟩ := by
    rw [hag' fr A3.new.2, hfr3]
  have hkW : M'.k = ref fr := by rw [hk']; exact hA3k
  have hfr61 : fr < 2 ^ 61 := by have := A3.lt; omega
  refine XApp.then_return hst hmo ?_
  rw [XApp.ret_appop hkW hfr61 hfrW]
  have hapW : M'.heap[ap]! = ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind), 0, NONE, 0,
      0⟩ := by rw [hag' ap hapU3, hap3]
  have hap61 : ap < 2 ^ 61 := by have := A2.lt; omega
  have hset : setA { M' with k := m.k } (ref ap) M'.val =
      { M' with heap := M'.heap.set! ap ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind),
          M'.val, NONE, 0, 0⟩, k := m.k } := by
    rw [setA_eq _ hap61]
    show { M' with heap := M'.heap.set! ap ⟨(M'.heap[ap]!).kind, M'.val, (M'.heap[ap]!).b,
      (M'.heap[ap]!).c, (M'.heap[ap]!).d⟩, k := m.k } = _
    rw [hapW]
  rw [hset]
  have hapnM' : NewIn m M' ap :=
    XApp.new_mono A2.new (le_trans A3.top htop') (by rw [hapW, A2.slot])
  obtain ⟨X4, hs4, ho4⟩ := XApp.write_of hxM' hapnM'
    ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind), M'.val, NONE, 0, 0⟩
    (XApp.newKind_code C_APP _)
    (FixedSlot.code (by decide) (hcode'.anchored fun i hi => hi.2) Anchored.none Anchored.zero)
  have X4' : XExt m { M' with heap := M'.heap.set! ap ⟨mkKind K_CODE C_APP
      (countOf (slotAt m.heap m.x).kind), M'.val, NONE, 0, 0⟩, k := m.k } := X4.upd _ _ _ _ _ _
  have hr4 : room { M' with heap := M'.heap.set! ap ⟨mkKind K_CODE C_APP
      (countOf (slotAt m.heap m.x).kind), M'.val, NONE, 0, 0⟩, k := m.k } = room M' := rfl
  have hrs : room { M3 with x := fa m.heap m.x } = room M3 := rfl
  have hl2 : DatumRep M2.heap tc (fb M2.heap m.x) rest := (XApp.pair_parts hdat2).2.2
  have hag2 : ∀ i, Used M2.heap M2.top.toNat i → kindByte (M2.heap[i]!).kind ≠ K_CODE →
      (M'.heap.set! ap ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind), M'.val, NONE, 0,
        0⟩)[i]! = M2.heap[i]! := by
    intro i hi hkc
    have hkap : kindByte (M2.heap[ap]!).kind = K_CODE := by
      rw [A2.slot]; exact kindByte_mkKind (by decide) (by decide)
    have hiap : i ≠ ap := fun e => hkc (e ▸ hkap)
    have hifr : i ≠ fr := fun e => A3.fresh (e ▸ hi)
    rw [ho4 i hiap, hag' i (XApp.used_mono hi A3.top (A3.other i hifr)), A3.other i hifr]
  have hdM : DataSame m.heap (M'.heap.set! ap
      ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind), M'.val, NONE, 0, 0⟩) tc :=
    XApp.data_same htc fun i hi hk => by
    have e2 := A2.ext.agree i hi
    rw [hag2 i (A2.ext.used hi) (by rw [e2]; exact hk), e2]
  have hftM : footList (M'.heap.set! ap ⟨mkKind K_CODE C_APP (countOf (slotAt m.heap m.x).kind),
      M'.val, NONE, 0, 0⟩) (fb M2.heap m.x) rest = footList m.heap (fb m.heap m.x) rest := by
    rw [(XApp.fa_same (XApp.data_same htc fun i hi _ => A2.ext.agree i hi) hdat).2]
    exact hrest.footList_same hdM
  refine XApp.args_end (M0 := M') (Nf := NewIn { M3 with x := fa m.heap m.x } M')
    (E := m.env) (Lf := footList m.heap (fa m.heap m.x) f) IH hs hxM' X4' rfl hs4
    (XApp.new_kind hapnM' le_rfl (by rw [hs4, hapW])) le_rfl htop'
    (fun i _ hne => ho4 i hne)
    (fun i _ e => by rw [e, hapW]; exact kindByte_mkKind (by decide) (by decide))
    (fun i hi => ⟨hi.2, fun hu => hi.1 (hxs.used hu), fun e => hi.1 (e ▸ hapU3)⟩) hcode'
    (XApp.dat_move (le_trans htc (le_trans hx1.top A2.top)) hag2 hl2)
    hlits.1
    (fun j hj => by
      have h1 := hlits.2 j hj
      change j ∈ footList M3.heap (fa m.heap m.x) f at h1
      rwa [hff3] at h1)
    (by rw [hftM]; exact footList_parts_nodup hs.tree)
    (fun j hj => by
      rw [hftM] at hj
      rcases List.mem_append.mp hj with h | h
      · exact XApp.mem_car h
      · exact XApp.mem_cdr h)
    (fun _ _ => rfl) (hs.scope.ext X4') (fun _ _ => rfl)
    (by simp only [datumSize] at hN; omega)
    (by have := hs.len; simp only [datumSize] at this; omega)
    (by
      show room m + 32 * datumCost rest ≤ room M' + expCost (.pair f rest)
      unfold expCost at hroom'' hcost0 ⊢; omega)
    (fun args h => by unfold XApp.genResult; rw [hfe, h])
    (fun err h => by unfold XApp.genResult; rw [hfe, h])

/-! ## `if` -/

/-- `(if c t e)` walks its three parts under a frame `X_IF` and returns the node `C_IF`; the form
with two parts is unsupported, and every other form is a syntax error. -/
theorem formSpec_if : FormSpec (kw "if") := by
  intro N rest IH hN names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hx1 : XExt m { m with loc := XApp.loc1 m } := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  obtain ⟨_, -, hrest⟩ := XApp.pair_parts hdat
  have hstep : expandStep m = expandIf { m with loc := XApp.loc1 m } m.x := by
    rw [XApp.expandStep_kw hdat (by decide +kernel),
      show kwCode (kw "if") = KW_IF by decide +kernel]
    rfl
  rw [XApp.ref_if]
  refine XApp.first_step hs.live hmode ?_
  split
  · rename_i c t e
    obtain ⟨hp0, -, hr0⟩ := XApp.pair_parts hrest
    obtain ⟨hp1, -, hr1⟩ := XApp.pair_parts hr0
    obtain ⟨hp2, -, hr2⟩ := XApp.pair_parts hr1
    have hcond : (isPair m.heap (fb m.heap m.x) && isPair m.heap (fb m.heap (fb m.heap m.x)) &&
        isPair m.heap (fb m.heap (fb m.heap (fb m.heap m.x))) &&
        fb m.heap (fb m.heap (fb m.heap (fb m.heap m.x))) == NILV) = true := by
      rw [hp0, hp1, hp2, XApp.nil_true hr2]; rfl
    rw [hstep]
    unfold expandIf
    dsimp only
    rw [ite_eq_left hcond]
    set M1 := { m with loc := XApp.loc1 m } with hM1
    have hr1' : room M1 = room m := rfl
    have hcost : 4 + 32 * (datumCost c + datumCost (.pair t (.pair e .nil))) ≤
        expCost (.pair (.sym (kw "if")) (.pair c (.pair t (.pair e .nil)))) := by
      unfold expCost; simp only [datumCost]; omega
    by_cases h1 : 0 < room M1
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end (XApp.spent_startList
        (((XApp.spent_alloc hx1 ht0 hns h1 _ _ _ _ _).alloc _ _ _ _ _).pushFrame _ _ _ _) _ _)
        (by omega)
    obtain ⟨A2, hA2k⟩ := XApp.node_of hx1 h1 C_CHAIN 0 NONE 0
      (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
    set M2 := node M1 C_CHAIN 0 NONE 0 with hM2
    generalize hcv : Fresh M1 0 = cl at A2
    rw [A2.val]
    have hA2r := A2.room
    by_cases h2 : 0 < room M2
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end (XApp.spent_startList
        ((XApp.spent_alloc A2.ext ht0 hns h2 _ _ _ _ _).pushFrame _ _ _ _) _ _) (by omega)
    obtain ⟨A3, hA3k⟩ := XApp.nodeAt_of A2.ext h2 C_IF (countOf (slotAt m.heap m.x).kind) (ref cl)
      0 0 (FixedSlot.code (by decide) (anchored_used A2.ext.inv A2.new.2) Anchored.zero Anchored.zero)
    set M3 := nodeAt M2 C_IF (countOf (slotAt m.heap m.x).kind) (ref cl) 0 0 with hM3
    generalize hifv : Fresh M2 0 = ifn at A3
    rw [A3.val]
    have hA3r := A3.room
    by_cases h3 : 0 < room M3
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end (XApp.spent_startList (XApp.spent_push A3.ext ht0 hns h3 _ _ _ _) _ _)
        (by omega)
    obtain ⟨A4, hA4k⟩ := XApp.push_of A3.ext h3 X_IF (ref ifn) 0 0
      (FixedSlot.frame (by decide) (by rw [hA3k, hA2k]; exact A3.ext.anchored hs.k)
        (anchored_used A3.ext.inv A3.new.2) Anchored.zero Anchored.zero)
    set M4 := pushFrame M3 X_IF (ref ifn) 0 0 with hM4
    generalize hfrv : Fresh M3 0 = fr at A4 hA4k
    have hA4r := A4.room
    have hclU2 : Used M2.heap M2.top.toNat cl := A2.new.2
    have hcli : cl ≠ ifn := fun e => A3.fresh (e ▸ hclU2)
    have hifU3 : Used M3.heap M3.top.toNat ifn := A3.new.2
    have hclU3 : Used M3.heap M3.top.toNat cl := XApp.used_mono hclU2 A3.top (A3.other cl hcli)
    have hclf : cl ≠ fr := fun e => A4.fresh (e ▸ hclU3)
    have hiff : ifn ≠ fr := fun e => A4.fresh (e ▸ hifU3)
    have hcl4 : M4.heap[cl]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
      rw [A4.other cl hclf, A3.other cl hcli, A2.slot]
    have hif4 : M4.heap[ifn]! =
        ⟨mkKind K_CODE C_IF (countOf (slotAt m.heap m.x).kind), ref cl, 0, 0, 0⟩ := by
      rw [A4.other ifn hiff, A3.slot]
    have hfr4 : M4.heap[fr]! = ⟨mkKind K_FRAME X_IF 0, m.k, ref ifn, 0, 0⟩ := by
      rw [A4.slot, hA3k, hA2k]
    have hrest4 : DatumRep M4.heap tc (fb m.heap m.x) (.pair c (.pair t (.pair e .nil))) :=
      XApp.dat_move htc (fun i hi _ => A4.ext.agree i hi) hrest
    have hsc4 : ScopeRep M4.heap M4.top.toNat M4.env σ := by
      rw [A4.env, A3.env, A2.env]; exact hs.scope.ext A4.ext
    have hd4 : DataSame m.heap M4.heap tc := XApp.data_same htc fun i hi _ => A4.ext.agree i hi
    have hft4 := hrest.footList_same hd4
    refine XApp.walk_bind IH hs A4.ext hrest4 (by rw [hft4]; exact XApp.nodup_cdr hs.tree) hsc4
      (XApp.new_mono A2.new (le_trans A3.top A4.top) (by rw [hcl4, A2.slot])) (by rw [hcl4])
      (by rw [hcl4]) (by rw [hA4k]; exact anchored_used A4.ext.inv A4.new.2)
      (by simp only [datumSize] at hN ⊢; omega)
      (by have := hs.len; simp only [datumSize] at this ⊢; omega) (by omega)
      (fun err h => XApp.if_res_err h) ?_
    intro es p W' hres hxW hmW hkW hvW htopW hroomW hagW hchW hndW hsubW
    obtain ⟨x, y, z, rfl, rfl, hR⟩ := XApp.if_res_ok hres
    rw [hR]
    have hfrW : W'.heap[fr]! = ⟨mkKind K_FRAME X_IF 0, m.k, ref ifn, 0, 0⟩ := by
      rw [hagW fr A4.new.2 (Ne.symm hclf), hfr4]
    have hifW : W'.heap[ifn]! =
        ⟨mkKind K_CODE C_IF (countOf (slotAt m.heap m.x).kind), ref cl, 0, 0, 0⟩ := by
      rw [hagW ifn (XApp.used_mono hifU3 A4.top (A4.other ifn hiff)) (Ne.symm hcli), hif4]
    have hkW' : W'.k = ref fr := by rw [hkW, hA4k]
    have hfr61 : fr < 2 ^ 61 := by have := A4.lt; omega
    refine XApp.then_return hxW.live hmW ?_
    rw [XApp.ret_if hkW' hfr61 hfrW]
    have hcode : CodeRep W'.heap m.top.toNat (NewIn m W') (ExpConst W'.heap tc) σ (ref ifn)
        (.ite x y z) :=
      .ite (XApp.codeAt_of hifW A3.pos
          (XApp.new_mono A3.new (le_trans A4.top htopW) (by rw [hifW, A3.slot])) A3.lt)
        (by rw [hifW]; exact hchW)
    have hlits : LitsIn W'.heap (ref ifn) (.ite x y z)
        (FootIn m.heap m.x (.pair (.sym (kw "if")) (.pair c (.pair t (.pair e .nil))))) := by
      rw [LitsIn, codeFoot_ite_ref _ (by have := A3.lt; omega), hifW]
      dsimp only
      refine ⟨hndW, fun j hj => XApp.mem_cdr ?_⟩
      have h1 := hsubW j hj
      rwa [hft4] at h1
    have hroomF : room m ≤ room W' +
        expCost (.pair (.sym (kw "if")) (.pair c (.pair t (.pair e .nil)))) := by omega
    refine XApp.stop ?_
    exact ⟨XEnd.ok ht0 hns (hxW.upd _ _ _ _ _ _) rfl rfl hroomF hcode, XApp.LitsEnd.ok hlits⟩
  · rename_i a b
    obtain ⟨hp0, -, hr0⟩ := XApp.pair_parts hrest
    obtain ⟨hp1, -, hr1⟩ := XApp.pair_parts hr0
    have hc3 : (isPair m.heap (fb m.heap m.x) && isPair m.heap (fb m.heap (fb m.heap m.x)) &&
        isPair m.heap (fb m.heap (fb m.heap (fb m.heap m.x))) &&
        fb m.heap (fb m.heap (fb m.heap (fb m.heap m.x))) == NILV) = false := by
      rw [hp0, hp1, XApp.not_pair hr1 (by simp)]; rfl
    have hc2 : (isPair m.heap (fb m.heap m.x) && isPair m.heap (fb m.heap (fb m.heap m.x)) &&
        fb m.heap (fb m.heap (fb m.heap m.x)) == NILV) = true := by
      rw [hp0, hp1, XApp.nil_true hr1]; rfl
    rw [hstep]
    unfold expandIf
    dsimp only
    rw [ite_eq_right (by rw [hc3]; decide), ite_eq_left hc2]
    refine XApp.stop ?_
    exact XApp.error_end (err := .unsupported (kw "if")) ht0 hns hx1 _ _ (by decide)
      ⟨rfl, by decide +kernel⟩ (Nat.le_add_right _ _)
  · rename_i h1 h2
    obtain ⟨hc3, hc2⟩ := XApp.if_bad hrest h1 h2
    rw [hstep]
    unfold expandIf
    dsimp only
    rw [ite_eq_right (by rw [hc3]; decide), ite_eq_right (by rw [hc2]; decide)]
    refine XApp.stop ?_
    exact XApp.error_end (err := .badForm (kw "if")) ht0 hns hx1 _ _ (by decide)
      ⟨rfl, by decide +kernel⟩ (Nat.le_add_right _ _)

/-! ## `set!` -/

/-- `(set! x e)` builds the node of the assignment, at the lexical address of `x` or its symbol, and
expands `e` under a frame `X_SET`; a keyword `x` and every other form are syntax errors. -/
theorem formSpec_set : FormSpec (kw "set!") := by
  intro N rest IH hN names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hx1 : XExt m { m with loc := XApp.loc1 m } := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  obtain ⟨_, -, hrest⟩ := XApp.pair_parts hdat
  have hstep : expandStep m = expandSet { m with loc := XApp.loc1 m } m.x := by
    rw [XApp.expandStep_kw hdat (by decide +kernel),
      show kwCode (kw "set!") = KW_SET by decide +kernel]
    rfl
  rw [XApp.ref_set]
  refine XApp.first_step hs.live hmode ?_
  split
  · rename_i x e
    obtain ⟨hp0, hx0, hr0⟩ := XApp.pair_parts hrest
    obtain ⟨hp1, -, hr1⟩ := XApp.pair_parts hr0
    have hsx : SymObj m.heap tc (fa m.heap (fb m.heap m.x)) x := hx0.sym_inv
    have hcond : (isPair m.heap (fb m.heap m.x) &&
        isKind m.heap (fa m.heap (fb m.heap m.x)) K_SYMBOL &&
        isPair m.heap (fb m.heap (fb m.heap m.x)) &&
        fb m.heap (fb m.heap (fb m.heap m.x)) == NILV) = true := by
      rw [hp0, show isKind m.heap (fa m.heap (fb m.heap m.x)) K_SYMBOL = true by
        rw [isKind_datum hx0]; rfl, hp1, XApp.nil_true hr1]; rfl
    rw [hstep]
    unfold expandSet
    dsimp only
    rw [ite_eq_left hcond, hsx.keywordOf]
    unfold XApp.setResult
    by_cases hkx : Demos.Scheme.Semantics.isKeyword x = true
    · rw [ite_eq_left (by simp [kwCode_keyword hkx]), ite_eq_left hkx]
      refine XApp.stop ?_
      exact XApp.error_end (err := .keyword x) ht0 hns hx1 _ _ (by decide) ⟨rfl, rfl⟩
        (Nat.le_add_right _ _)
    have hkf : Demos.Scheme.Semantics.isKeyword x = false := by simpa using hkx
    rw [ite_eq_right (show ¬ ((kwCode x != 0) = true) by simp [(kwCode_eq_zero x).mpr hkf]),
      ite_eq_right (show ¬ (Demos.Scheme.Semantics.isKeyword x = true) by simp [hkf])]
    obtain ⟨sub, a, hnode, hsub, hta, hcode⟩ := XApp.set_node hs { m with loc := XApp.loc1 m } hsx
      (countOf (slotAt m.heap m.x).kind)
    rw [hnode]
    set M1 := { m with loc := XApp.loc1 m } with hM1
    have hr1' : room M1 = room m := rfl
    have hcost : 2 + expCost e ≤
        expCost (.pair (.sym (kw "set!")) (.pair (.sym x) (.pair e .nil))) := by
      unfold expCost; simp only [datumCost]; omega
    have hce : 1 ≤ expCost e := by unfold expCost; have := datumCost_pos e; omega
    by_cases h1 : 0 < room M1
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end
        (((XApp.spent_alloc hx1 ht0 hns h1 _ _ _ _ _).pushFrame _ _ _ _).upd _ _ _ _ _ _) (by omega)
    obtain ⟨A2, hA2k⟩ := XApp.nodeAt_of hx1 h1 sub (countOf (slotAt m.heap m.x).kind) a 0 0
      (FixedSlot.mk' (FixedKind.codeAt sub _ hsub) hta (fun _ => Anchored.zero)
        (fun _ => Anchored.zero) (fun _ => Anchored.zero)) hsub
    set M2 := nodeAt M1 sub (countOf (slotAt m.heap m.x).kind) a 0 0 with hM2
    generalize hsv : Fresh M1 0 = sn at A2
    rw [A2.val]
    have hA2r := A2.room
    by_cases h2 : 0 < room M2
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end ((XApp.spent_push A2.ext ht0 hns h2 _ _ _ _).upd _ _ _ _ _ _) (by omega)
    obtain ⟨A3, hA3k⟩ := XApp.push_of A2.ext h2 X_SET (ref sn) 0 0
      (FixedSlot.frame (by decide) (by rw [hA2k]; exact A2.ext.anchored hs.k)
        (anchored_used A2.ext.inv A2.new.2) Anchored.zero Anchored.zero)
    set M3 := pushFrame M2 X_SET (ref sn) 0 0 with hM3
    generalize hfrv : Fresh M2 0 = fr at A3 hA3k
    have hA3r := A3.room
    have hsnU2 : Used M2.heap M2.top.toNat sn := A2.new.2
    have hsnf : sn ≠ fr := fun e => A3.fresh (e ▸ hsnU2)
    have hsn3 : M3.heap[sn]! = ⟨mkKind K_CODE sub (countOf (slotAt m.heap m.x).kind), a, 0, 0, 0⟩ :=
      by rw [A3.other sn hsnf, A2.slot]
    have hsnU3 : Used M3.heap M3.top.toNat sn := XApp.used_mono hsnU2 A3.top (A3.other sn hsnf)
    have hfr3 : M3.heap[fr]! = ⟨mkKind K_FRAME X_SET 0, m.k, ref sn, 0, 0⟩ := by
      rw [A3.slot, hA2k]
    have hrest3 := XApp.dat_move htc (fun i hi _ => A3.ext.agree i hi) hrest
    have hxs : XExt m { M3 with x := fa M3.heap (fb M3.heap (fb m.heap m.x)), mode := EXPAND } :=
      A3.ext.upd _ _ _ _ _ _
    have hrs : room { M3 with x := fa M3.heap (fb M3.heap (fb m.heap m.x)), mode := EXPAND } =
      room M3 := rfl
    have hd3 : DataSame m.heap M3.heap tc := XApp.data_same htc fun i hi _ => A3.ext.agree i hi
    have hfe3 : footList M3.heap (fa M3.heap (fb M3.heap (fb m.heap m.x))) e =
        footList m.heap (fa m.heap (fb m.heap (fb m.heap m.x))) e := by
      rw [(XApp.fa_same hd3 hrest).2, (XApp.fa_same hd3 hr0).1]
      exact (XApp.pair_parts hr0).2.1.footList_same hd3
    refine XApp.sub_bind IH hs hxs rfl (XApp.pair_parts (XApp.pair_parts hrest3).2.2).2.1
      (by
        show (footList M3.heap (fa M3.heap (fb M3.heap (fb m.heap m.x))) e).Nodup
        rw [hfe3]; exact XApp.nodup_car (XApp.nodup_cdr (XApp.nodup_cdr hs.tree)))
      (by show Anchored _ _ M3.k; rw [hA3k]; exact anchored_used A3.ext.inv A3.new.2)
      (by
        show ScopeRep M3.heap M3.top.toNat M3.env σ
        rw [A3.env, A2.env]; exact hs.scope.ext A3.ext)
      (by simp only [datumSize] at hN; omega)
      (by have := hs.len; simp only [datumSize] at this; omega) (by omega)
      (fun err h => by rw [h]) ?_
    intro e' M' hee hst hmo hk' hxM' hag' htop' hroom' hcode' hlits
    rw [hee]
    have hfrW : M'.heap[fr]! = ⟨mkKind K_FRAME X_SET 0, m.k, ref sn, 0, 0⟩ := by
      rw [hag' fr A3.new.2, hfr3]
    have hkW : M'.k = ref fr := by rw [hk']; exact hA3k
    have hfr61 : fr < 2 ^ 61 := by have := A3.lt; omega
    refine XApp.then_return hst hmo ?_
    rw [XApp.ret_set hkW hfr61 hfrW]
    have hsnW : M'.heap[sn]! = ⟨mkKind K_CODE sub (countOf (slotAt m.heap m.x).kind), a, 0, 0, 0⟩ :=
      by rw [hag' sn hsnU3, hsn3]
    have hsn61 : sn < 2 ^ 61 := by have := A2.lt; omega
    have hset : setB { M' with k := m.k } (ref sn) M'.val =
        { M' with heap := M'.heap.set! sn ⟨mkKind K_CODE sub (countOf (slotAt m.heap m.x).kind), a,
            M'.val, 0, 0⟩, k := m.k } := by
      rw [setB_eq _ hsn61]
      show { M' with heap := M'.heap.set! sn ⟨(M'.heap[sn]!).kind, (M'.heap[sn]!).a, M'.val,
        (M'.heap[sn]!).c, (M'.heap[sn]!).d⟩, k := m.k } = _
      rw [hsnW]
    rw [hset]
    have hsnn : NewIn m M' sn := XApp.new_mono A2.new (le_trans A3.top htop') (by rw [hsnW, A2.slot])
    obtain ⟨X4, hs4, ho4⟩ := XApp.write_of hxM' hsnn
      ⟨mkKind K_CODE sub (countOf (slotAt m.heap m.x).kind), a, M'.val, 0, 0⟩
      (XApp.newKind_code sub _ hsub)
      (FixedSlot.setB ((hxM'.fixed sn hsnn).of_eq hsnW) (hcode'.anchored fun i hi => hi.2))
    have X4' : XExt m { M' with heap := M'.heap.set! sn ⟨mkKind K_CODE sub
        (countOf (slotAt m.heap m.x).kind), a, M'.val, 0, 0⟩, k := m.k } := X4.upd _ _ _ _ _ _
    have hcodeE := XApp.code_move hxM' X4' htc htop' le_rfl
      (fun i _ e => by rw [e, hsnW]; exact kindByte_mkKind (by decide) hsub)
      (fun i _ hne => ho4 i hne)
      (fun i hi => ⟨hi.2, fun hu => hi.1 (hxs.used hu), fun e => hi.1 (e ▸ hsnU3)⟩) hcode'
    set F := { M' with heap := M'.heap.set! sn ⟨mkKind K_CODE sub
      (countOf (slotAt m.heap m.x).kind), a, M'.val, 0, 0⟩, k := m.k } with hF
    have hs4' : F.heap[sn]! =
        ⟨mkKind K_CODE sub (countOf (slotAt m.heap m.x).kind), a, M'.val, 0, 0⟩ := hs4
    have hcodeF : CodeRep F.heap m.top.toNat (NewIn m F) (ExpConst F.heap tc) σ (ref sn)
        (.set (.id x) e') :=
      hcode F.heap (NewIn m F) sn (ExpConst F.heap tc) M'.val e' hs4' A2.pos
        (XApp.new_kind hsnn le_rfl (by rw [hs4', hsnW])) A2.lt
        (fun w s h => h.ext X4' le_rfl) hcodeE
    have hsnc : kindByte (M'.heap[sn]!).kind = K_CODE := by
      rw [hsnW]; exact kindByte_mkKind (by decide) hsub
    have hlitsF : LitsIn F.heap (ref sn) (.set (.id x) e')
        (FootIn m.heap m.x (.pair (.sym (kw "set!")) (.pair (.sym x) (.pair e .nil)))) := by
      rw [LitsIn, codeFoot_set_ref _ hsn61, hs4']
      dsimp only
      rw [CodeRep.codeFoot_same (h' := F.heap)
        (fun i _ hi _ => ho4 i fun hie => hi.1 (by rw [hie]; exact hsnU3))
        (fun i hi hk => ho4 i fun hie => XApp.kind_ne_code hk (by rw [hie]; exact hsnc)) hcode']
      refine ⟨hlits.1, fun j hj => XApp.mem_cdr (XApp.mem_cdr (XApp.mem_car ?_))⟩
      have h1 := hlits.2 j hj
      change j ∈ footList M3.heap (fa M3.heap (fb M3.heap (fb m.heap m.x))) e at h1
      rwa [hfe3] at h1
    have hroomF : room m ≤ room M' +
        expCost (.pair (.sym (kw "set!")) (.pair (.sym x) (.pair e .nil))) := by omega
    refine XApp.stop ?_
    exact ⟨XEnd.ok ht0 hns (X4'.upd _ _ _ _ _ _) rfl rfl hroomF hcodeF, XApp.LitsEnd.ok hlitsF⟩
  · rename_i hb
    rw [hstep]
    unfold expandSet
    dsimp only
    rw [ite_eq_right (by rw [XApp.set_bad hrest hb]; decide)]
    refine XApp.stop ?_
    exact XApp.error_end (err := .badForm (kw "set!")) ht0 hns hx1 _ _ (by decide)
      ⟨rfl, by decide +kernel⟩ (Nat.le_add_right _ _)

/-! ## `begin` -/

/-- `(begin e …)` walks its body under a frame `X_BEGIN` and returns the code of
`((lambda () e …))`; an empty or improper body is a syntax error. -/
theorem formSpec_begin : FormSpec (kw "begin") := by
  intro N rest IH hN names src t0 tc m σ r hmode hs hr
  obtain rfl := XApp.result_eq hmode hr
  have hdat := hs.datum (by rw [hmode]; decide)
  have ht0 := hs.t0_pos
  have hns := hs.noSyms
  have htc := hs.tc_le
  have hx1 : XExt m { m with loc := XApp.loc1 m } := XApp.ext_loc (XExt.refl hs.inv hs.live) _
  obtain ⟨_, -, hrest⟩ := XApp.pair_parts hdat
  rw [XApp.ref_begin]
  refine XApp.first_step hs.live hmode ?_
  rw [XApp.expandStep_kw hdat (by decide +kernel),
    show kwCode (kw "begin") = KW_BEGIN by decide +kernel]
  have hform : ∀ M form, expandForm M KW_BEGIN form =
      startBody (pushFrame (nodeAt M C_LAMBDA (countOf (slotAt M.heap form).kind) 0 0 NONE) X_BEGIN
          (nodeAt M C_LAMBDA (countOf (slotAt M.heap form).kind) 0 0 NONE).val KW_BEGIN 0)
        (nodeAt M C_LAMBDA (countOf (slotAt M.heap form).kind) 0 0 NONE).val (fb M.heap form)
        KW_BEGIN := fun _ _ => rfl
  rw [hform]
  dsimp only
  set M1 := { m with loc := XApp.loc1 m } with hM1
  have hr1' : room M1 = room m := rfl
  have hcost0 : 3 ≤ expCost (.pair (.sym (kw "begin")) rest) := by
    unfold expCost; simp only [datumCost]; omega
  by_cases h1 : 0 < room M1
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end (XApp.spent_startBody
      ((XApp.spent_alloc hx1 ht0 hns h1 _ _ _ _ _).pushFrame _ _ _ _) _ _ _) (by omega)
  obtain ⟨A2, hA2k⟩ := XApp.nodeAt_of hx1 h1 C_LAMBDA (countOf (slotAt m.heap m.x).kind) 0 0 NONE
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero Anchored.none)
  set M2 := nodeAt M1 C_LAMBDA (countOf (slotAt m.heap m.x).kind) 0 0 NONE with hM2
  generalize hlv : Fresh M1 0 = lam at A2
  rw [A2.val]
  have hA2r := A2.room
  by_cases h2 : 0 < room M2
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end (XApp.spent_startBody (XApp.spent_push A2.ext ht0 hns h2 _ _ _ _) _ _ _)
      (by omega)
  obtain ⟨A3, hA3k⟩ := XApp.push_of A2.ext h2 X_BEGIN (ref lam) KW_BEGIN 0
    (FixedSlot.mk' (FixedKind.frame _ _) (fun _ => by rw [hA2k]; exact A2.ext.anchored hs.k)
      (fun _ => anchored_used A2.ext.inv A2.new.2) (fun h => absurd h (by unfold Traced; decide))
      (fun _ => Anchored.zero))
  set M3 := pushFrame M2 X_BEGIN (ref lam) KW_BEGIN 0 with hM3
  generalize hfrv : Fresh M2 0 = fr at A3 hA3k
  have hA3r := A3.room
  have hrest3 : DatumRep M3.heap tc (fb m.heap m.x) rest :=
    XApp.dat_move htc (fun i hi _ => A3.ext.agree i hi) hrest
  have hlamU2 : Used M2.heap M2.top.toNat lam := A2.new.2
  have hlamf : lam ≠ fr := fun e => A3.fresh (e ▸ hlamU2)
  have hlam3 : M3.heap[lam]! =
      ⟨mkKind K_CODE C_LAMBDA (countOf (slotAt m.heap m.x).kind), 0, 0, NONE, 0⟩ := by
    rw [A3.other lam hlamf, A2.slot]
  have hfr3 : M3.heap[fr]! = ⟨mkKind K_FRAME X_BEGIN 0, m.k, ref lam, KW_BEGIN, 0⟩ := by
    rw [A3.slot, hA2k]
  by_cases hpr : ∃ a b, rest = .pair a b
  swap
  · have hnp := XApp.not_pair hrest3 fun a b e => hpr ⟨a, b, e⟩
    have hsb : startBody M3 (ref lam) (fb m.heap m.x) KW_BEGIN = syntaxError M3 M_BADFORM KW_BEGIN :=
      by unfold startBody; rw [hnp]; rfl
    rw [hsb]
    have hR : XApp.beginResult rest = .error (.badForm (kw "begin")) := by
      unfold XApp.beginResult; rw [XApp.body_nonpair _ fun a b e => hpr ⟨a, b, e⟩]
    rw [hR]
    refine XApp.stop ?_
    exact XApp.error_end (err := .badForm (kw "begin")) ht0 hns A3.ext _ _ (by decide)
      ⟨rfl, by decide +kernel⟩ (by omega)
  obtain ⟨a, b, rfl⟩ := hpr
  have hp3 := (XApp.pair_parts hrest3).1
  have hsb : startBody M3 (ref lam) (fb m.heap m.x) KW_BEGIN =
      startList (setC (node M3 C_CHAIN 0 NONE 0) (ref lam) (node M3 C_CHAIN 0 NONE 0).val)
        (node M3 C_CHAIN 0 NONE 0).val (fb m.heap m.x) := by
    unfold startBody; rw [ite_eq_left hp3]
  rw [hsb]
  have hcost : 6 + 32 * (datumCost a + datumCost b) ≤
      expCost (.pair (.sym (kw "begin")) (.pair a b)) := by
    unfold expCost; simp only [datumCost]; omega
  by_cases h3 : 0 < room M3
  swap
  · refine XApp.stop ?_
    exact XApp.spent_end
      (XApp.spent_startList ((XApp.spent_alloc A3.ext ht0 hns h3 _ _ _ _ _).setC _ _) _ _)
      (by omega)
  obtain ⟨A4, hA4k⟩ := XApp.node_of A3.ext h3 C_CHAIN 0 NONE 0
    (FixedSlot.code (by decide) Anchored.zero Anchored.none Anchored.zero)
  set M4 := node M3 C_CHAIN 0 NONE 0 with hM4
  generalize hcv : Fresh M3 0 = cl at A4
  rw [A4.val]
  have hA4r := A4.room
  have hlamU3 : Used M3.heap M3.top.toNat lam := XApp.used_mono hlamU2 A3.top (A3.other lam hlamf)
  have hlamc : lam ≠ cl := fun e => A4.fresh (e ▸ hlamU3)
  have hlam4 : M4.heap[lam]! =
      ⟨mkKind K_CODE C_LAMBDA (countOf (slotAt m.heap m.x).kind), 0, 0, NONE, 0⟩ := by
    rw [A4.other lam hlamc, hlam3]
  have hlam61 : lam < 2 ^ 61 := by have := A2.lt; omega
  rw [setC_eq _ hlam61, hlam4]
  have hlamn4 : NewIn m M4 lam :=
    XApp.new_mono A2.new (le_trans A3.top A4.top) (by rw [hlam4, A2.slot])
  obtain ⟨X5, hs5, ho5⟩ := XApp.write_of A4.ext hlamn4
    ⟨mkKind K_CODE C_LAMBDA (countOf (slotAt m.heap m.x).kind), 0, 0, ref cl, 0⟩
    (XApp.newKind_code C_LAMBDA _)
    (FixedSlot.code (by decide) Anchored.zero Anchored.zero (anchored_used A4.ext.inv A4.new.2))
  set M5 := { M4 with heap := M4.heap.set! lam ⟨mkKind K_CODE C_LAMBDA
    (countOf (slotAt m.heap m.x).kind), 0, 0, ref cl, 0⟩ } with hM5
  have hs5' : M5.heap[lam]! =
      ⟨mkKind K_CODE C_LAMBDA (countOf (slotAt m.heap m.x).kind), 0, 0, ref cl, 0⟩ := hs5
  have ho5' : ∀ j, j ≠ lam → M5.heap[j]! = M4.heap[j]! := ho5
  have hr5 : room M5 = room M4 := rfl
  have hfrc : fr ≠ cl := fun e => A4.fresh (e ▸ A3.new.2)
  have hcl5 : M5.heap[cl]! = ⟨codeKind C_CHAIN, 0, NONE, 0, 0⟩ := by
    rw [ho5' cl (Ne.symm hlamc), A4.slot]
  have hfrU4 : Used M4.heap M4.top.toNat fr := XApp.used_mono A3.new.2 A4.top (A4.other fr hfrc)
  have hfr5 : M5.heap[fr]! = ⟨mkKind K_FRAME X_BEGIN 0, m.k, ref lam, KW_BEGIN, 0⟩ := by
    rw [ho5' fr (Ne.symm hlamf), A4.other fr hfrc, hfr3]
  have hfrU5 : Used M5.heap M5.top.toNat fr := XApp.used_mono hfrU4 le_rfl (by rw [hfr5,
    A4.other fr hfrc, hfr3])
  have hlamU5 : Used M5.heap M5.top.toNat lam := XApp.used_kind hlamn4.2 le_rfl (by rw [hs5', hlam4])
  have hrest5 : DatumRep M5.heap tc (fb m.heap m.x) (.pair a b) :=
    XApp.dat_move htc (fun i hi _ => X5.agree i hi) hrest
  have hsc5 : ScopeRep M5.heap M5.top.toNat M5.env σ := by
    show ScopeRep M5.heap M5.top.toNat M4.env σ
    rw [A4.env, A3.env, A2.env]; exact hs.scope.ext X5
  have hcn5 : NewIn m M5 cl := XApp.new_mono A4.new le_rfl (by rw [hcl5, A4.slot])
  have hd5 : DataSame m.heap M5.heap tc := XApp.data_same htc fun i hi _ => X5.agree i hi
  have hft5 := hrest.footList_same hd5
  refine XApp.walk_bind IH hs X5 hrest5 (by rw [hft5]; exact XApp.nodup_cdr hs.tree) hsc5 hcn5
    (by rw [hcl5]) (by rw [hcl5])
    (by show Anchored _ _ M4.k; rw [hA4k, hA3k]; exact anchored_used X5.inv hfrU5)
    (by simp only [datumSize] at hN ⊢; omega)
    (by have := hs.len; simp only [datumSize] at this ⊢; omega) (by omega)
    (fun err h => by unfold XApp.beginResult; rw [XApp.body_err _ h]) ?_
  intro es p W' hres hxW hmW hkW hvW htopW hroomW hagW hchW hndW hsubW
  have hfrW : W'.heap[fr]! = ⟨mkKind K_FRAME X_BEGIN 0, m.k, ref lam, KW_BEGIN, 0⟩ := by
    rw [hagW fr hfrU5 hfrc, hfr5]
  have hkW' : W'.k = ref fr := by
    rw [hkW]; show M4.k = ref fr; rw [hA4k, hA3k]
  have hfr61 : fr < 2 ^ 61 := by have := A3.lt; omega
  obtain ⟨L', hret⟩ := XApp.ret_begin hkW' hfr61 hfrW
  refine XApp.then_return hxW.live hmW ?_
  rw [hret]
  cases p with
  | false =>
    have hc : (W'.val == LISTIMPROPER) = true := by rw [hvW]; rfl
    rw [ite_eq_left hc]
    have hR : XApp.beginResult (.pair a b) = .error (.badForm (kw "begin")) := by
      unfold XApp.beginResult; rw [XApp.body_improper _ hres]
    rw [hR]
    refine XApp.stop ?_
    exact XApp.error_end (err := .badForm (kw "begin")) ht0 hns (XApp.ext_loc hxW L') _ _
      (by decide) ⟨rfl, by decide +kernel⟩ (show room m ≤ room W' + _ by omega)
  | true =>
    have hc : (W'.val == LISTIMPROPER) = false := by rw [hvW]; rfl
    rw [ite_eq_right (by rw [hc]; decide)]
    obtain ⟨cs, lst, rfl, hbody⟩ := XApp.body_ok (kw "begin") hres
    have hR : XApp.beginResult (.pair a b) =
        .ok (Demos.Scheme.Semantics.beginCore cs lst) := by
      unfold XApp.beginResult; rw [hbody]
    rw [hR]
    have hlamW : W'.heap[lam]! =
        ⟨mkKind K_CODE C_LAMBDA (countOf (slotAt m.heap m.x).kind), 0, 0, ref cl, 0⟩ := by
      rw [hagW lam hlamU5 hlamc, hs5']
    have hfc : fc W'.heap (ref lam) = ref cl := by rw [fc_at _ hlam61, hlamW]
    rw [hfc]
    unfold beginCore
    dsimp only
    have hxB : XExt m { W' with loc := L', k := m.k } := (XApp.ext_loc hxW L').upd _ _ _ _ _ _
    have hrB : room { W' with loc := L', k := m.k } = room W' := rfl
    by_cases hb1 : 0 < room { W' with loc := L', k := m.k }
    swap
    · refine XApp.stop ?_
      exact XApp.spent_end
        (((XApp.spent_alloc hxB ht0 hns hb1 _ _ _ _ _).alloc _ _ _ _ _).upd _ _ _ _ _ _) (by omega)
    obtain ⟨A6, hA6k⟩ := XApp.node_of hxB hb1 C_LAMBDA 0 0 (ref cl)
      (FixedSlot.code (by decide) Anchored.zero Anchored.zero (hchW.anchored fun i hi => hi.2))
    set B6 := node { W' with loc := L', k := m.k } C_LAMBDA 0 0 (ref cl) with hB6
    generalize hlnv : Fresh { W' with loc := L', k := m.k } 0 = ln at A6
    rw [A6.val]
    have hA6r := A6.room
    refine XApp.stop ?_
    refine XApp.end_alloc ht0 hns A6.ext hA6k (NewKind.code C_APP) (ref ln) NONE 0
      (FixedSlot.code (by decide) (anchored_used A6.ext.inv A6.new.2) Anchored.none Anchored.zero)
      (by omega)
      fun A7 => ?_
    have hlnU : Used B6.heap B6.top.toNat ln := A6.new.2
    have hlnan : ln ≠ Fresh B6 0 := fun e => A7.fresh (e ▸ hlnU)
    have hlnH : (allocSlot B6 (codeKind C_APP) (ref ln) NONE 0 0).heap[ln]! =
        ⟨codeKind C_LAMBDA, 0, 0, ref cl, 0⟩ := by rw [A7.other ln hlnan, A6.slot]
    have hagH : ∀ i, Used W'.heap W'.top.toNat i → i ≠ 0 →
        (allocSlot B6 (codeKind C_APP) (ref ln) NONE 0 0).heap[i]! = W'.heap[i]! := by
      intro i hi _
      have hiln : i ≠ ln := fun e => A6.fresh (e ▸ hi)
      have hi6 : Used B6.heap B6.top.toNat i := XApp.used_mono hi A6.top (A6.other i hiln)
      rw [A7.other i fun e => A7.fresh (e ▸ hi6), A6.other i hiln]
    have hchain := XApp.chain_move (ap := 0) hxW A7.ext htc hxW.top (le_trans A6.top A7.top)
      (fun i hi e => XApp.zero_code hi e) hagH (fun i hi => XApp.new_ne_zero hi) hchW
    have hlits : LitsIn (allocSlot B6 (codeKind C_APP) (ref ln) NONE 0 0).heap (ref (Fresh B6 0))
        (Demos.Scheme.Semantics.beginCore cs lst)
        (FootIn m.heap m.x (.pair (.sym (kw "begin")) (.pair a b))) := by
      have hf7 : Fresh B6 0 < 2 ^ 61 := by have := A7.lt; omega
      have hln61 : ln < 2 ^ 61 := by have := A6.lt; omega
      show LitsIn _ _ (.app (.lam [] none cs lst) []) _
      rw [LitsIn, codeFoot_app_ref _ hf7, A7.slot]
      dsimp only
      rw [codeFoot_lam_ref _ hln61, hlnH, chainFoot_nil, List.append_nil]
      dsimp only
      rw [hchW.chainFoot_same (fun i _ hn _ => hagH i hn.2 (by have := hn.2.1; omega))
        (fun i hi _ => hagH i (hi.mono (le_trans htc hxW.top)) (by have := hi.1; omega))]
      refine ⟨hndW, fun j hj => XApp.mem_cdr ?_⟩
      have h1 := hsubW j hj
      rwa [hft5] at h1
    refine ⟨.app (XApp.codeAt_of A7.slot A7.pos A7.new A7.lt)
      (by
        rw [A7.slot]
        exact .lam (XApp.codeAt_of hlnH A6.pos
            (XApp.new_mono A6.new A7.top (A7.other ln hlnan)) A6.lt)
          (by rw [hlnH]; rfl) (by simp) (by rw [hlnH]; rfl) (by rw [hlnH]; exact hchain))
      (by rw [A7.slot]; exact .nil) (by simp), hlits⟩

end Demos.Scheme.Refinement
