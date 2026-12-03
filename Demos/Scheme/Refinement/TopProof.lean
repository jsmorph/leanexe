module

public import Demos.Scheme.Refinement.TopR

@[expose] public section

/-! The stability of `TopR`, the relation of the frame of the top level in mode 2 (part R7):
`topRStable` proves `TopR.Stable`, `TopR.StableGc`, and `TopR.Bottom`.

The relation names the frame `E_TOP`, the pairs of the prepared program, and code nodes: the nodes
of the chains of top-level forms and the nodes `C_SYNERR` of syntax errors.  None of these slots
holds a store field, so an evolution of the arena under `Keep` keeps each of them whole while the
bound and the map grow.  A collection keeps each of them whole too, since each is live: the frame's
fields `a`, `b`, and `c`, the fields `a` and `b` of a pair, and the fields `a` and `b` of the code
nodes `C_CHAIN`, `C_GDEF`, and `C_SYNERR` are traced, and field `a` of a node `C_SYNERR` holds the
symbol of a duplicate, the only part of a syntax error that lies in the arena. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

/-! ## Inversions -/

theorem TopChainRep.nil_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {w : UInt64} (hc : TopChainRep h t N K w []) : w = NONE := by
  cases hc; rfl

theorem TopChainRep.cons_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {w : UInt64} {f : TopForm} {fs : List TopForm}
    (hc : TopChainRep h t N K w (f :: fs)) :
    ∃ j, CodeAt h N w j C_CHAIN ∧ TopRep h t N K (h[j]!).a f ∧
      TopChainRep h t N K (h[j]!).b fs := by
  cases hc with
  | cons hat hf hfs => exact ⟨_, hat, hf, hfs⟩

theorem TopRep.expr_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {w : UInt64} {e : Expr} (hf : TopRep h t N K w (.expr e)) :
    CodeRep h t N K [] w e := by
  cases hf with
  | expr hc => exact hc

theorem TopRep.define_inv {h : Array Slot} {t : Nat} {N : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} {w : UInt64} {x : Sym} {e : Expr}
    (hf : TopRep h t N K w (.define x e)) :
    ∃ i, CodeAt h N w i C_GDEF ∧ SymObj h t (h[i]!).a x ∧ CodeRep h t N K [] (h[i]!).b e := by
  cases hf with
  | define hat hs hc => exact ⟨_, hat, hs, hc⟩

theorem PrepRep.nil_inv {φ : LocMap} {h : Array Slot} {t : Nat} {w : UInt64}
    (hp : PrepRep φ h t w []) : w = NILV := by
  cases hp; rfl

theorem PrepRep.cons_inv {φ : LocMap} {h : Array Slot} {t : Nat} {w : UInt64}
    {x : Except SyntaxError (List TopForm)} {xs : List (Except SyntaxError (List TopForm))}
    (hp : PrepRep φ h t w (x :: xs)) :
    ∃ i n, Obj t w i ∧ (h[i]!).kind = mkKind K_PAIR 0 n ∧ PrepEntry φ h t (h[i]!).a x ∧
      PrepRep φ h t (h[i]!).b xs := by
  cases hp with
  | cons ho hk hx hxs => exact ⟨_, _, ho, hk, hx, hxs⟩

/-! ## Top-level forms and syntax errors under a change of the arena -/

/-- A top-level form survives a change of the arena that keeps its nodes, a larger node set, and a
change of the symbols' bound that keeps the symbols, for constant relations that survive it. -/
theorem TopRep.frame {h h' : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hK : ∀ i w k, N i → K i w k → K' i w k) {w : UInt64} {f : TopForm} :
    TopRep h t N K w f → TopRep h' t' N' K' w f
  | .expr hc => .expr (hc.frame hN hcode hsym hK)
  | .define ha hs hc => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .define ha' (by rw [e]; exact hsym _ _ hs) (by rw [e]; exact hc.frame hN hcode hsym hK)

/-- The chain of a datum's top-level forms survives such a change. -/
theorem TopChainRep.frame {h h' : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hK : ∀ i w k, N i → K i w k → K' i w k) :
    ∀ {w : UInt64} {fs : List TopForm}, TopChainRep h t N K w fs → TopChainRep h' t' N' K' w fs
  | _, _, .nil => .nil
  | _, _, .cons ha hf hfs => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .cons ha' (by rw [e]; exact hf.frame hN hcode hsym hK)
      (by rw [e]; exact TopChainRep.frame hN hcode hsym hK hfs)

/-- A top-level form under the evaluator's constants, with its nodes below `t`, survives `Keep`
under a larger map and a larger bound. -/
theorem TopRep.keepRun {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {N : Nat → Prop} (hN : ∀ i, N i → i < t)
    {w : UInt64} {f : TopForm} (hf : TopRep h t N (RunConst φ h t) w f) :
    TopRep h' t' N (RunConst φ' h' t') w f :=
  hf.frame (fun _ e => e) (hk.codeSame hN) (fun _ _ hsym => hsym.keep hk ht)
    (fun _ _ _ _ hc => RunConst.keep hk hs ht hc)

/-- The chain of a datum's top-level forms under the evaluator's constants survives `Keep` under a
larger map and a larger bound. -/
theorem RunTopChain.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {w : UInt64} {fs : List TopForm}
    (hc : RunTopChain φ h t w fs) : RunTopChain φ' h' t' w fs := by
  obtain ⟨N, hN, hc⟩ := hc
  exact ⟨N, fun i hi => by have := hN i hi; omega,
    hc.frame (fun _ e => e) (hk.codeSame hN) (fun _ _ hsym => hsym.keep hk ht)
      (fun _ _ _ _ hc => RunConst.keep hk hs ht hc)⟩

/-- A syntax error's status and irritant keep their relation in another arena that keeps the
symbol of a duplicate. -/
theorem SynErr.transfer {h h' : Array Slot} {t t' : Nat} {st d : UInt64} {e : SyntaxError}
    (hs : SynErr h t st d e)
    (hsym : ∀ x, st = S_SYNTAX + M_DUPLICATE → SymObj h t d x → SymObj h' t' d x) :
    SynErr h' t' st d e := by
  cases e with
  | duplicate x => exact ⟨hs.1, hsym x hs.1 hs.2⟩
  | _ => exact hs

/-- The status of a syntax error is not 0. -/
theorem SynErr.status_ne {h : Array Slot} {t : Nat} {st d : UInt64} {e : SyntaxError}
    (hs : SynErr h t st d e) : st ≠ 0 := by
  cases e with
  | keyword _ | badForm _ | unsupported _ | duplicate _ | misplaced _ => rw [hs.1]; decide
  | _ => rw [show st = _ from hs]; decide

/-- The record of a syntax error survives `Keep` and a larger bound. -/
theorem SynNode.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hk : Keep φ h t h')
    (ht : t ≤ t') {w : UInt64} {e : SyntaxError} (hn : SynNode h t w e) : SynNode h' t' w e := by
  obtain ⟨i, n, ho, hkind, hb, ha, hse⟩ := hn
  have hkb : kindByte (h[i]!).kind = K_CODE := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  have hi : Used h t i := ho.used (by rw [hkb]; decide)
  have hsame : h'[i]! = h[i]! := slot_eq_of (hk.kind hi (by rw [hkb]; decide)) fun f =>
    hk.field hi f (storeField_of_kindByte f (by rw [hkb]; decide) (by rw [hkb]; decide)
      (by rw [hkb]; decide) (by rw [hkb]; decide))
  refine ⟨i, n, ho.mono ht, by rw [hsame]; exact hkind, by rw [hsame]; exact hb,
    by rw [hsame]; exact ha, ?_⟩
  rw [hsame]
  exact hse.transfer fun _ _ hs => hs.keep hk ht

/-- The prepared program survives `Keep` under a larger map and a larger bound: its pairs, which
the reader built immutable, and its code nodes hold no store field. -/
theorem PrepRep.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {w : UInt64}
    {xs : List (Except SyntaxError (List TopForm))} (hp : PrepRep φ h t w xs) :
    PrepRep φ' h' t' w xs := by
  induction hp with
  | nil => exact .nil
  | @cons w i n x xs ho hkind hx _ ih =>
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hi : Used h t i := ho.used (by rw [hkb]; decide)
    have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f => by
      rw [hkind]; exact storeField_pair_immutable n f
    refine .cons (ho.mono ht) (by rw [hk.kind hi (by rw [hkb]; decide)]; exact hkind) ?_
      (by rw [show (h'[i]!).b = (h[i]!).b from hk.field hi 1 (hsf 1)]; exact ih)
    rw [show (h'[i]!).a = (h[i]!).a from hk.field hi 0 (hsf 0)]
    cases x with
    | ok fs => exact RunTopChain.keep hk hs ht hx
    | error e => exact SynNode.keep hk ht hx

/-- `TopR` survives the evolution of the arena and the growth of the map. -/
theorem topR_stable : TopR.Stable := by
  intro φ φ' h h' t t' w pending rest hk hg ht hr
  obtain ⟨i, n, hf, ha, hb, hc⟩ := hr
  obtain ⟨hf', hsame⟩ := hf.keep hk ht (by decide)
  exact ⟨i, n, hf', by rw [hsame]; exact ha, by rw [hsame]; exact hb.keep hk hg.1 ht,
    by rw [hsame]; exact hc.keep hk hg.1 ht⟩

/-! ## A collection -/

section Gc

variable {m m' : Machine} {ys : List Nat} {φ φ' : LocMap}

/-- The record of a syntax error at a live word survives a collection: the node is live, and so is
the symbol of a duplicate in its traced field `a`. -/
theorem SynNode.gc (G : GcRel.GcRun m ys m') {w : UInt64} {e : SyntaxError}
    (hn : SynNode m.heap m.top.toNat w e) (hw : GcRel.LiveW m ys w) :
    SynNode m'.heap m.top.toNat w e := by
  obtain ⟨i, n, ho, hkind, hb, ha, hse⟩ := hn
  have hkb : kindByte (m.heap[i]!).kind = K_CODE := by
    rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
  have hl := GcRel.live_of_obj ho (by rw [hkb]; decide) hw
  have hsame := G.same hl (by rw [hkb]; decide)
  have hwa : GcRel.LiveW m ys (m.heap[i]!).a := G.fieldW hl (f := 0) (by
    rw [hkind]; exact GcRel.traced_mkKind (by decide) (by decide) (by decide))
  refine ⟨i, n, ho, by rw [hsame]; exact hkind, by rw [hsame]; exact hb, by rw [hsame]; exact ha,
    ?_⟩
  rw [hsame]
  refine hse.transfer fun _ hst hs => G.symObj hs ?_
  rw [ha, ite_eq_left hst] at hwa
  exact hwa

/-- The chain of a datum's top-level forms at a live word survives a collection. -/
theorem RunTopChain.gc (G : GcRel.GcRun m ys m') (R : GcRel.Restricts m ys φ φ') {w : UInt64}
    {fs : List TopForm} (hc : RunTopChain φ m.heap m.top.toNat w fs) (hw : GcRel.LiveW m ys w) :
    RunTopChain φ' m'.heap m.top.toNat w fs :=
  let ⟨N, hN, hc⟩ := hc; ⟨N, hN, G.topChainRep (G.runConstGc R) hN hc hw⟩

/-- The prepared program at a live word survives a collection: its pairs are live, and so are the
entries in their fields `a`. -/
theorem PrepRep.gc (G : GcRel.GcRun m ys m') (R : GcRel.Restricts m ys φ φ') {w : UInt64}
    {xs : List (Except SyntaxError (List TopForm))} (hp : PrepRep φ m.heap m.top.toNat w xs) :
    GcRel.LiveW m ys w → PrepRep φ' m'.heap m.top.toNat w xs := by
  induction hp with
  | nil => exact fun _ => .nil
  | @cons w i n x xs ho hkind hx _ ih =>
    intro hw
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hl := GcRel.live_of_obj ho (by rw [hkb]; decide) hw
    have hsame := G.same hl (by rw [hkb]; decide)
    refine .cons ho (by rw [hsame]; exact hkind) ?_ (by
      rw [hsame]; exact ih (G.fieldW hl (GcRel.traced_three (Or.inl hkb) (f := 1) (by decide))))
    rw [hsame]
    have hwa := G.fieldW hl (GcRel.traced_three (Or.inl hkb) (f := 0) (by decide))
    cases x with
    | ok fs => exact RunTopChain.gc G R hx hwa
    | error e => exact SynNode.gc G hx hwa

end Gc

/-- `TopR` survives a collection: the frame is live, and so are the slots that its traced fields
reach. -/
theorem topR_stableGc : TopR.StableGc := by
  intro φ m ys m' w pending rest hp hys hC _ hw hr
  have G : GcRel.GcRun m ys m' := ⟨hp, hC, hys⟩
  have R := gcMap_restricts φ m ys
  obtain ⟨i, n, hf, ha, hb, hc⟩ := hr
  obtain ⟨hf', hsame, hW⟩ := G.frameAt hf (by decide) hw
  exact ⟨i, n, hf', by rw [hsame]; exact ha, by rw [hsame]; exact hb.gc G R (hW 1 (by decide)),
    by rw [hsame]; exact hc.gc G R (hW 2 (by decide))⟩

/-- The frame `E_TOP` is no frame of the printer. -/
theorem topR_bottom : TopR.Bottom := by
  intro φ h t w pending rest hr
  obtain ⟨i, n, hf, -⟩ := hr
  exact ⟨i, E_TOP, n, hf, by decide, by decide, by decide, by decide⟩

/-- The stability properties of `TopR` that part R7 needs. -/
theorem topRStable : TopRStable := ⟨topR_stable, topR_stableGc, topR_bottom⟩

end Demos.Scheme.Refinement
