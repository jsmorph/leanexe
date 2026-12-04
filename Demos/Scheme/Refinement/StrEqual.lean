module

public import Demos.Scheme.Refinement.StrText

@[expose] public section

/-! `equal?`, `member`, and `assoc` (§6.3) and their continuations `equalNext`, `memberNext`, and
`assocNext`, which compare one pair of values at each call: `StrSim` for each of the six.

The reference's `listTail` allocates the pending comparisons in fresh mutable pairs from the last
value, and the machine builds the same list.  `pushPairs` builds a list from its last value, which
`EvalOk.ofFresh` places.  The loop of `equalChildren` over two vectors builds its list from the
first value and links each pair to the next with `setB` (`vecLoop_spec`); `EvalOk.ofChain` places
a list whose pairs lie at any distinct slots that were not in use.  `equalChildren_spec` relates the machine's
`equalChildren` to the reference's for two values that are `eqv`, two pairs, two vectors, two
strings, by `compareStrings_one_iff` of `StrText.lean`, and any other two values.  A machine that
runs out of space keeps its status and the registers that a rule keeps, whatever it writes after
(`NoSpace`).

The machine's `memberNext` tests for a pair before it reads the cdr of its second argument, and
for `assocNext` before it reads the argument's car and the car of the car of that cdr.  For a
value that is no pair it takes the word `UNDEF`, which represents the `.undefined` that the
reference's `carVal` and `cdrVal` give (`carVal_rep`, `cdrVal_rep`).  `memberNext_sim` thus
holds for every argument, and with it `StrSim` of `memberNext` and of `assocNext`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

namespace StrEq

/-! ## Out of space -/

/-- `M` ran out of space after `m`: its outcome, the registers that every rule keeps, and the
empty free list, which a failed allocation leaves and the writes after it keep. -/
def NoSpace (m M : Machine) : Prop := M.status = S_SPACE ∧ EvalRegs m M ∧ M.free = NONE

theorem regs_trans {m₁ m₂ m₃ : Machine} (h₁ : EvalRegs m₁ m₂) (h₂ : EvalRegs m₂ m₃) :
    EvalRegs m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem sameRegs_trans {m₁ m₂ m₃ : Machine} (h₁ : SameRegs m₁ m₂) (h₂ : SameRegs m₂ m₃) :
    SameRegs m₁ m₃ := by
  unfold SameRegs at *
  rw [h₂, h₁]

/-- An allocation keeps a machine out of space: with an empty free list it takes slot `top` or
fails, and keeps the status. -/
theorem NoSpace.alloc {m M : Machine} (h : NoSpace m M) (kind a b c d : UInt64) :
    NoSpace m (allocSlot M kind a b c d) := by
  unfold allocSlot
  rw [ite_eq_right (by rw [h.2.2]; decide)]
  split
  · exact h
  · rw [fail_of_status (by rw [h.1]; decide)]; exact h

theorem NoSpace.setB {m M : Machine} (h : NoSpace m M) (v x : UInt64) : NoSpace m (setB M v x) := h

/-- An allocation with no free slot runs out of space. -/
theorem noSpace_full {m M : Machine} (hl : M.status = 0) (hr : EvalRegs m M) (hM : Inv M)
    (h : room M = 0) (kind a b c d : UInt64) : NoSpace m (allocSlot M kind a b c d) := by
  rw [allocSlot_full hM h, fail_of_zero hl]; exact ⟨rfl, hr, (hM.stuck h).1⟩

/-- A rule that ran out of space when fewer slots than its cost were free. -/
theorem NoSpace.stepEndIO {pc : Prim → List Val → State → Nat} {T : TopRel}
    {src : LeanExe.Bytes}
    {φ : LocMap} {m M : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (h : NoSpace m M)
    (hcap : room m < stepCost pc c) : StepEndIO pc T src φ m M c w r := by
  obtain ⟨hs, ⟨h1, h2, h3, h4⟩, -⟩ := h
  have h4' := h4
  simp only [consoleRegs, Prod.mk.injEq] at h4'
  obtain ⟨hoc, hout, -, hmark, -⟩ := h4'
  exact ⟨⟨h1, h2, h3, hoc⟩, Or.inl ⟨hs, hmark, fun i _ => by rw [hout], Or.inl hcap⟩⟩

/-! ## Fresh pairs from the last element -/

theorem PAIR_eq : Strings.PAIR = PAIRM := by decide

theorem plain_PAIR : Plain (kindByte Strings.PAIR) := by rw [PAIR_eq, kindByte_PAIRM]; decide

theorem frame_PAIR : kindByte Strings.PAIR ≠ K_FRAME := by rw [PAIR_eq, kindByte_PAIRM]; decide

/-- The machine after fresh pairs of the words `ws`, the first pair's cdr `acc` and each later
pair's cdr the pair before it, as the family builds a list from its last element. -/
def pushPairs (m : Machine) (acc : UInt64) : List UInt64 → Machine
  | [] => m
  | w :: ws =>
    pushPairs (allocSlot m Strings.PAIR w acc 0 0) (allocSlot m Strings.PAIR w acc 0 0).val ws

theorem NoSpace.pushPairs {m M : Machine} (h : NoSpace m M) :
    ∀ (acc : UInt64) (ws : List UInt64), NoSpace m (pushPairs M acc ws)
  | _, [] => h
  | _, _ :: ws => NoSpace.pushPairs (h.alloc _ _ _ _ _) _ ws

/-- `pushPairs` allocates its pairs at the slots of the next allocations, or runs out of space when
fewer slots are free. -/
theorem pushPairs_spec : ∀ (ws : List UInt64) {m : Machine} (acc : UInt64), Inv m →
    m.status = 0 →
    (ws.length ≤ room m ∧ Ext m (pushPairs m acc ws) ∧ Allocs m (pushPairs m acc ws) ws.length ∧
      SameRegs m (pushPairs m acc ws) ∧
      FreshPairs (pushPairs m acc ws).heap m acc ws.length (fun j => ws[j]!) ∧
      (pushPairs m acc ws).val =
        (if ws = [] then m.val else ref (Fresh m (ws.length - 1)))) ∨
    (NoSpace m (pushPairs m acc ws) ∧ room m < ws.length)
  | [], m, _, hm, hl => Or.inl ⟨Nat.zero_le _, Ext.refl hm hl, Allocs.refl m, rfl,
      fun j hj => absurd hj (by simp), rfl⟩
  | w :: ws, m, acc, hm, hl => by
    by_cases hc : 0 < room m
    · have hx1 := Ext.alloc hm hl hc plain_PAIR w acc 0 0
      have ha1 := (Allocs.refl m).step hm hc Strings.PAIR w acc 0 0
      have hs1 := allocSlot_get hm hc Strings.PAIR w acc 0 0 (Fresh m 0)
      rw [ite_eq_left rfl] at hs1
      have hv1 := allocSlot_val hm hc Strings.PAIR w acc 0 0
      have hr1 : SameRegs m (allocSlot m Strings.PAIR w acc 0 0) :=
        SameRegs.alloc (show SameRegs m m from rfl) hm hc _ _ _ _ _
      rw [pushPairs]
      generalize allocSlot m Strings.PAIR w acc 0 0 = m1 at hx1 ha1 hs1 hv1 hr1
      have hF1 : ∀ q, Fresh m1 q = Fresh m (q + 1) := fun q => by rw [ha1.fresh]
      rcases pushPairs_spec ws m1.val hx1.inv hx1.live with
        ⟨hle2, hx2, ha2, hr2, hf2, hv2⟩ | ⟨hsp, hlt⟩
      · have hsp1 := ha1.spent
        refine Or.inl ⟨by simp; omega, hx1.trans hx2, ?_, sameRegs_trans hr1 hr2, ?_, ?_⟩
        · have := ha1.trans ha2
          rw [Nat.add_comm] at this
          simpa using this
        · intro j hj
          cases j with
          | zero =>
            simp only [ite_true, List.getElem!_cons_zero]
            rw [ha2.same _ (fun q _ e => by rw [hF1] at e; have := fresh_inj hm e; omega), hs1,
              PAIR_eq]
          | succ j =>
            have := hf2 j (by simp at hj; omega)
            rw [hF1] at this
            rw [this, hv1]
            simp only [List.getElem!_cons_succ, Nat.add_one_ne_zero, ite_false,
              Nat.add_sub_cancel]
            congr 2
            by_cases hj0 : j = 0
            · subst hj0; simp
            · rw [ite_eq_right hj0, hF1, show j - 1 + 1 = j by omega]
        · rw [hv2, hv1]
          by_cases hw : ws = []
          · subst hw; simp
          · simp only [hw, ite_false, reduceCtorEq, List.length_cons, Nat.add_sub_cancel]
            rw [hF1, show ws.length - 1 + 1 = ws.length by
              have := List.length_pos_of_ne_nil hw; omega]
      · have hsp1 := ha1.spent
        exact Or.inr ⟨⟨hsp.1, regs_trans hx1.regs hsp.2.1, hsp.2.2⟩, by simp; omega⟩
    · rw [pushPairs]
      have hsp : NoSpace m (allocSlot m Strings.PAIR w acc 0 0) :=
        noSpace_full hl ⟨rfl, rfl, rfl, rfl⟩ hm (by omega) _ _ _ _ _
      exact Or.inr ⟨hsp.pushPairs _ ws, by simp; omega⟩

/-! ## The reference's fresh lists -/

/-- The value of the suffix from element `j` of the reference's fresh list of `n` values before
`tv` whose locations start at `L`: the pair of element `j`, whose car and cdr are the locations
`L + 2 * (n - 1 - j)` and the one after it, or `tv` past the last element. -/
def tailVal (L n : Nat) (tv : Val) (j : Nat) : Val :=
  if j < n then .pair (L + 2 * (n - 1 - j)) (L + 2 * (n - 1 - j) + 1) true else tv
/-- The reference's `listTail` allocates the pairs from the last element, two locations for each:
the car and the cdr of element `j` are the locations `L + 2 * (n - 1 - j)` and the one after it. -/
theorem listTail_spec (s : State) (tv : Val) : ∀ vs : List Val,
    (s.listTail vs tv).2.globals = s.globals ∧ s.store <+: (s.listTail vs tv).2.store ∧
      (s.listTail vs tv).2.store.length = s.store.length + 2 * vs.length ∧
      (s.listTail vs tv).1 = tailVal s.store.length vs.length tv 0 ∧
      ∀ j < vs.length,
        (s.listTail vs tv).2.read (s.store.length + 2 * (vs.length - 1 - j)) = vs[j]! ∧
        (s.listTail vs tv).2.read (s.store.length + 2 * (vs.length - 1 - j) + 1) =
          tailVal s.store.length vs.length tv (j + 1)
  | [] => ⟨rfl, List.prefix_refl _, by show s.store.length = _; simp, by simp [tailVal]; rfl,
      fun j hj => absurd hj (by simp)⟩
  | v :: vs => by
    obtain ⟨hg, hp, hl, hv, hr⟩ := listTail_spec s tv vs
    generalize hR : s.listTail vs tv = R at hg hp hl hv hr
    have e : s.listTail (v :: vs) tv = R.2.cons v R.1 true := by rw [← hR]; rfl
    rw [e]
    have hst : (R.2.cons v R.1 true).2.store = R.2.store ++ [v] ++ [R.1] := rfl
    have hval : (R.2.cons v R.1 true).1 = .pair R.2.store.length (R.2.store.length + 1) true := by
      simp [State.cons, State.alloc]
    have hread : ∀ l, l < R.2.store.length → (R.2.cons v R.1 true).2.read l = R.2.read l :=
      fun l hl' => State.read_prefix
        (by rw [hst, List.append_assoc]; exact List.prefix_append _ _) hl'
    have hread0 : (R.2.cons v R.1 true).2.read R.2.store.length = v := by
      show (R.2.store ++ [v] ++ [R.1]).getD R.2.store.length .undefined = v; simp
    have hread1 : (R.2.cons v R.1 true).2.read (R.2.store.length + 1) = R.1 := by
      show (R.2.store ++ [v] ++ [R.1]).getD (R.2.store.length + 1) .undefined = R.1; simp
    refine ⟨hg, ?_, by rw [hst]; simp [hl]; omega, ?_, ?_⟩
    · rw [hst, List.append_assoc]; exact hp.trans (List.prefix_append _ _)
    · rw [hval, hl]; simp [tailVal]
    · intro j hj
      cases j with
      | zero =>
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem!_cons_zero]
        rw [← hl, hread0, hread1, hv]
        unfold tailVal
        by_cases h0 : vs.length = 0
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; refine ⟨rfl, ?_⟩; congr 2
      | succ j =>
        simp only [List.length_cons] at hj
        have hj' : j < vs.length := by omega
        obtain ⟨h1, h2⟩ := hr j hj'
        simp only [List.length_cons, List.getElem!_cons_succ]
        rw [show s.store.length + 2 * (vs.length + 1 - 1 - (j + 1)) =
          s.store.length + 2 * (vs.length - 1 - j) by omega]
        rw [hread _ (by rw [hl]; omega), hread _ (by rw [hl]; omega), h1, h2]
        refine ⟨rfl, ?_⟩
        unfold tailVal
        by_cases h0 : j + 1 < vs.length
        · rw [ite_eq_left h0, ite_eq_left (by omega),
            show vs.length + 1 - 1 - (j + 1 + 1) = vs.length - 1 - (j + 1) by omega]
        · rw [ite_eq_right h0, ite_eq_right (by omega)]


/-- The map after the reference's fresh list of `n` values whose locations start at `L`, on pairs
at the slots `sl j`: the car and the cdr of element `j` are fields 0 and 1 of slot `sl j`. -/
def chainMap (φ : LocMap) (L n : Nat) (sl : Nat → Nat) : LocMap := fun (l : Nat) =>
  if L ≤ l ∧ l < L + 2 * n then
    some (.field (sl (n - 1 - (l - L) / 2)) (if (l - L) % 2 = 0 then 0 else 1))
  else φ l

theorem chainMap_car (φ : LocMap) {L n j : Nat} (sl : Nat → Nat) (hj : j < n) :
    chainMap φ L n sl (L + 2 * (n - 1 - j)) = some (.field (sl j) 0) := by
  unfold chainMap
  rw [ite_eq_left (by omega), show n - 1 - (L + 2 * (n - 1 - j) - L) / 2 = j by omega,
    ite_eq_left (by omega)]

theorem chainMap_cdr (φ : LocMap) {L n j : Nat} (sl : Nat → Nat) (hj : j < n) :
    chainMap φ L n sl (L + 2 * (n - 1 - j) + 1) = some (.field (sl j) 1) := by
  unfold chainMap
  rw [ite_eq_left (by omega), show n - 1 - (L + 2 * (n - 1 - j) + 1 - L) / 2 = j by omega,
    ite_eq_right (by omega)]

theorem chainMap_old (φ : LocMap) {L n : Nat} (sl : Nat → Nat) {l : Nat}
    (hl : l < L ∨ L + 2 * n ≤ l) :
    chainMap φ L n sl l = φ l := by
  unfold chainMap; rw [ite_eq_right (by omega)]

/-- The places of `chainMap`: the fields of the pairs at the fresh locations, and `φ` elsewhere. -/
theorem chainMap_inv {φ : LocMap} {L n : Nat} {sl : Nat → Nat} {l : Nat} {p : Place}
    (h : chainMap φ L n sl l = some p) :
    (∃ j < n, (p = .field (sl j) 0 ∧ l = L + 2 * (n - 1 - j)) ∨
        (p = .field (sl j) 1 ∧ l = L + 2 * (n - 1 - j) + 1)) ∨
      ((l < L ∨ L + 2 * n ≤ l) ∧ φ l = some p) := by
  unfold chainMap at h
  by_cases hr : L ≤ l ∧ l < L + 2 * n
  · rw [ite_eq_left hr] at h
    refine Or.inl ⟨n - 1 - (l - L) / 2, by omega, ?_⟩
    by_cases he : (l - L) % 2 = 0
    · rw [ite_eq_left he] at h
      exact Or.inl ⟨(Option.some.inj h).symm, by omega⟩
    · rw [ite_eq_right he] at h
      exact Or.inr ⟨(Option.some.inj h).symm, by omega⟩
  · rw [ite_eq_right hr] at h
    exact Or.inr ⟨by omega, h⟩

/-- Fresh pairs at the slots `sl j` of `M`, slots that were not in use in `m`, each holding the word
`w j` of element `j` of `vs` and linked to the next element's pair, the last to `acc`, are the
reference's fresh list of `vs` before `tv` (`State.listTail`), whose locations are the pairs'
fields. -/
theorem EvalOk.ofChain {φ : LocMap} {T : TopRel} {m M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m M) {acc : UInt64} {tv : Val}
    (hacc : ValRep φ m.heap m.top.toNat T acc tv) (vs : List Val) (sl : Nat → Nat)
    (w : Nat → UInt64)
    (hsl : ∀ j < vs.length, ¬ Used m.heap m.top.toNat (sl j) ∧ 1 ≤ sl j ∧ sl j < M.top.toNat ∧
      sl j < 2 ^ 24)
    (hinj : ∀ i j, i < vs.length → j < vs.length → sl i = sl j → i = j)
    (hslot : ∀ j < vs.length, (M.heap[sl j]!).kind = PAIRM ∧ (M.heap[sl j]!).a = w j ∧
      (M.heap[sl j]!).b = if j + 1 < vs.length then ref (sl (j + 1)) else acc)
    (hv : ∀ j < vs.length, ValRep φ m.heap m.top.toNat T (w j) vs[j]!) :
    ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T M (s.listTail vs tv).2 ∧
      ValRep φ' M.heap M.top.toNat T (if vs.length = 0 then acc else ref (sl 0))
        (s.listTail vs tv).1 := by
  obtain ⟨hgl, hpre, hlen, hval, hread⟩ := listTail_spec s tv vs
  let L := s.store.length
  let n := vs.length
  let t := m.top.toNat
  let φ' := chainMap φ L n sl
  have hstore : ∀ l : Nat, ∀ p, φ l = some p → l < L := fun l p e => (he.store l p e).1
  have hsub : φ.Sub φ' := fun l p e => by
    show chainMap φ L n sl l = some p
    rw [chainMap_old φ sl (Or.inl (hstore l p e))]; exact e
  have hused : ∀ j < n, Used M.heap M.top.toNat (sl j) := fun j hj =>
    ⟨(hsl j hj).2.1, (hsl j hj).2.2.1, by rw [(hslot j hj).1]; decide⟩
  have hnewslot : ∀ (l : Nat) p, φ' l = some p → φ l = none →
      ∃ j < n, p = .field (sl j) 0 ∨ p = .field (sl j) 1 := by
    intro l p e e'
    rcases chainMap_inv e with ⟨j, hj, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, e2⟩
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr rfl⟩
    · rw [e2] at e'; cases e'
  have hg : Grows φ φ' m.heap t := by
    refine ⟨hsub, fun l p e e' i hi => Or.inl ?_⟩
    obtain ⟨j, hj, rfl | rfl⟩ := hnewslot l p e e' <;> (cases hi; exact (hsl j hj).1)
  have hmap : MapOk φ' M.heap M.top.toNat := by
    refine he.map.grow (hx.keep φ) hx.top hsub (fun l p e e' => ?_) (fun l1 l2 p e1 e2 n1 n2 => ?_)
    · obtain ⟨j, hj, rfl | rfl⟩ := hnewslot l p e e' <;>
        exact ⟨sl j, rfl, (hsl j hj).1, hused j hj, fun k h => by cases h⟩
    · rcases chainMap_inv e1 with ⟨j1, hj1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, o1⟩ <;>
        rcases chainMap_inv e2 with ⟨j2, hj2, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩ | ⟨_, o2⟩
      · rw [hinj j1 j2 hj1 hj2 (Place.field.inj h2).1]
      · exact absurd (Place.field.inj h2).2 (by decide)
      · rw [o2] at n2; cases n2
      · exact absurd (Place.field.inj h2).2 (by decide)
      · rw [hinj j1 j2 hj1 hj2 (Place.field.inj h2).1]
      · rw [o2] at n2; cases n2
      · rw [o1] at n1; cases n1
      · rw [o1] at n1; cases n1
      · rw [o1] at n1; cases n1
  have hT' : ∀ w pending rest, T φ m.heap t w pending rest →
      T φ' M.heap M.top.toNat w pending rest :=
    fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ (hx.keep φ') hg hx.top hr
  have hlift : ∀ {u : UInt64} {v : Val}, ValRep φ m.heap t T u v →
      ValRep φ' M.heap M.top.toNat T u v :=
    fun hu => hu.keep hT' (hx.keep φ') hg hx.top
  have hpair : ∀ j < n, ValRep φ' M.heap M.top.toNat T (ref (sl j)) (tailVal L n tv j) := by
    intro j hj
    unfold tailVal
    rw [ite_eq_left hj]
    refine .pair (m := true) (n := 0) ⟨rfl, (hsl j hj).2.1, (hsl j hj).2.2.1, (hsl j hj).2.2.2⟩
      ?_ (chainMap_car φ sl hj) (chainMap_cdr φ sl hj)
    rw [(hslot j hj).1]; rfl
  have hnext : ∀ j < n, ValRep φ' M.heap M.top.toNat T (M.heap[sl j]!).b
      (tailVal L n tv (j + 1)) := by
    intro j hj
    rw [(hslot j hj).2.2]
    by_cases h1 : j + 1 < n
    · rw [ite_eq_left h1]; exact hpair (j + 1) h1
    · rw [ite_eq_right h1]
      unfold tailVal; rw [ite_eq_right h1]; exact hlift hacc
  refine ⟨φ', hg, ?_, ?_⟩
  · refine he.grow hT hx hg hmap hpre hgl ?_ ?_
    · intro l p e e'
      rcases chainMap_inv e with ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, o⟩
      · refine ⟨by rw [hlen]; show L + 2 * (n - 1 - j) < L + 2 * n; omega, ?_,
          fun i hi => by cases hi; exact (hsl j hj).1⟩
        show ValRep φ' M.heap M.top.toNat T (M.heap[sl j]!).a _
        rw [(hslot j hj).2.1, (hread j hj).1]; exact hlift (hv j hj)
      · refine ⟨by rw [hlen]; show L + 2 * (n - 1 - j) + 1 < L + 2 * n; omega, ?_,
          fun i hi => by cases hi; exact (hsl j hj).1⟩
        show ValRep φ' M.heap M.top.toNat T (M.heap[sl j]!).b _
        rw [(hread j hj).2]; exact hnext j hj
      · rw [o] at e'; cases e'
    · intro l hl hn
      show chainMap φ L n sl l = none
      rw [chainMap_old φ sl (Or.inl hl)]; exact hn
  · rw [hval]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]; unfold tailVal; rw [ite_eq_right (by omega)]; exact hlift hacc
    · rw [ite_eq_right h0]; exact hpair 0 (by omega)

/-! ## The loop over two vectors -/

/-- One step of the loop of `equalChildren` over two vectors, from the state (machine, chunk of
the first vector, chunk of the second, index in the chunks, first pair, last pair): the pairs of
the two elements, the first vector's before the second's, linked after the last pair so far. -/
def vecStep (st : Machine × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let sa := slotAt st.1.heap st.2.1
  let sb := slotAt st.1.heap st.2.2.1
  let r := st.2.2.2.1
  let x := if r == 0 then sa.b else if r == 1 then sa.c else sa.d
  let y := if r == 0 then sb.b else if r == 1 then sb.c else sb.d
  let na := if r == 2 then sa.a else st.2.1
  let nb := if r == 2 then sb.a else st.2.2.1
  let first := st.2.2.2.2.1
  let last := st.2.2.2.2.2
  let m := allocSlot st.1 Strings.PAIR y NONE 0 0
  let py := m.val
  let m := allocSlot m Strings.PAIR x py 0 0
  let px := m.val
  let m := if last == NONE then m else setB m last px
  (m, na, nb, if r == 2 then 0 else r + 1, if last == NONE then px else first, py)

/-- The end of the loop of `equalChildren` over two vectors: the last pair linked to the rest. -/
def vecEnd (st : Machine × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (rest : UInt64) :
    Machine :=
  let m := if st.2.2.2.2.2 == NONE then st.1 else setB st.1 st.2.2.2.2.2 rest
  { m with val := if st.2.2.2.2.2 == NONE then rest else st.2.2.2.2.1 }

/-- The word of element `j` of a vector's payload, as the loop of `equalChildren` selects it. -/
theorem pick_payload (h : Array Slot) (cs : List Nat) (j : Nat) :
    (if UInt64.ofNat (j % 3) == 0 then (h[cs[j / 3]!]!).b
      else if UInt64.ofNat (j % 3) == 1 then (h[cs[j / 3]!]!).c else (h[cs[j / 3]!]!).d) =
      payload h cs j := by
  unfold payload
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h0 | h0 | h0 <;>
    simp only [h0] <;> rfl

/-- The index in the chunk after element `j`. -/
theorem next_index (j : Nat) :
    (if UInt64.ofNat (j % 3) == 2 then (0 : UInt64) else UInt64.ofNat (j % 3) + 1) =
      UInt64.ofNat ((j + 1) % 3) := by
  have : j % 3 < 3 := Nat.mod_lt _ (by omega)
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h0 | h0 | h0 <;>
    rw [h0, show (j + 1) % 3 = (if j % 3 = 2 then 0 else j % 3 + 1) by split <;> omega, h0] <;> rfl

/-- The chunk of element `j + 1`, below the number of elements `N`. -/
theorem next_chunk {h : Array Slot} {cs : List Nat} {N j : Nat} (hlen : cs.length = (N + 2) / 3)
    (hn : ∀ q, q + 1 < cs.length → (h[cs[q]!]!).a = ref cs[q + 1]!) (hj : j + 1 < N) :
    (if UInt64.ofNat (j % 3) == 2 then (h[cs[j / 3]!]!).a else ref cs[j / 3]!) =
      ref cs[(j + 1) / 3]! := by
  by_cases h2 : j % 3 = 2
  · rw [h2, ite_eq_left (by decide), hn _ (by omega), show (j + 1) / 3 = j / 3 + 1 by omega]
  · rw [show (j + 1) / 3 = j / 3 by omega]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1) with h0 | h0 <;> rw [h0] <;> rfl


theorem NoSpace.ite_setB {m M : Machine} (h : NoSpace m M) (c : Bool) (v x : UInt64) :
    NoSpace m (if c = true then M else Demos.Scheme.Machine.setB M v x) := by
  cases c
  · exact h.setB v x
  · exact h

theorem ref_ne_none {i : Nat} (h1 : 1 ≤ i) (h2 : i < 2 ^ 61) : (ref i == NONE) = false := by
  rw [show NONE = ref 0 by decide]
  exact beq_eq_false_iff_ne.mpr fun e => by have := (ref_inj h2 (by omega)).mp e; omega

/-- The loop of `equalChildren` over two vectors of `N` elements, whose chunks `csa` and `csb` are in
use: two fresh pairs for each element, the pair of the element of the second vector at the slot of
allocation `2 * q` and the pair of the element of the first after it, at allocation `2 * q + 1`,
each pair of the second vector linked to the next element's first pair; or out of space. -/
theorem vecLoop_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {N : Nat} (hN : N < 2 ^ 32)
    {csa csb : List Nat} (hlenA : csa.length = (N + 2) / 3) (hlenB : csb.length = (N + 2) / 3)
    (hta : ∀ x ∈ csa, Used m.heap m.top.toNat x) (htb : ∀ x ∈ csb, Used m.heap m.top.toNat x)
    (hna : ∀ q, q + 1 < csa.length → (m.heap[csa[q]!]!).a = ref csa[q + 1]!)
    (hnb : ∀ q, q + 1 < csb.length → (m.heap[csb[q]!]!).a = ref csb[q + 1]!)
    {ca cb : UInt64} (ha0 : 0 < N → ca = ref csa[0]!) (hb0 : 0 < N → cb = ref csb[0]!)
    (rest : UInt64) :
    let M := vecEnd (LeanExe.loop (UInt64.ofNat N) (m, ca, cb, 0, NONE, NONE) fun _ => vecStep) rest
    (2 * N ≤ room m ∧ Inv M ∧ SameRegs m M ∧ Allocs m M (2 * N) ∧
      M.val = (if N = 0 then rest else ref (Fresh m 1)) ∧
      ∀ q < N, M.heap[Fresh m (2 * q)]! = ⟨Strings.PAIR, payload m.heap csb q,
          if q + 1 < N then ref (Fresh m (2 * q + 3)) else rest, 0, 0⟩ ∧
        M.heap[Fresh m (2 * q + 1)]! =
          ⟨Strings.PAIR, payload m.heap csa q, ref (Fresh m (2 * q)), 0, 0⟩) ∨
    (NoSpace m M ∧ room m < 2 * N) := by
  dsimp only
  have hPk : Strings.PAIR &&& MARKED = 0 := by decide
  have hNn : (UInt64.ofNat N).toNat = N :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hF61 : ∀ q, q < room m → Fresh m q < 2 ^ 61 := fun q hq => by
    have := fresh_lt24 hm hq; omega
  have hlt61 : ∀ x, Used m.heap m.top.toNat x → x < 2 ^ 61 := fun x hx => by
    have := hx.2.1; have := hm.top_lt; omega
  have hne : ∀ a b, a ≠ b → Fresh m a ≠ Fresh m b := fun a b h e => h (fresh_inj hm e)
  let P : Nat → Machine × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 → Prop := fun j st =>
    (Inv st.1 ∧ SameRegs m st.1 ∧ Allocs m st.1 (2 * j) ∧
      (∀ q < j, st.1.heap[Fresh m (2 * q)]! = ⟨Strings.PAIR, payload m.heap csb q,
          if q + 1 < j then ref (Fresh m (2 * q + 3)) else NONE, 0, 0⟩ ∧
        st.1.heap[Fresh m (2 * q + 1)]! =
          ⟨Strings.PAIR, payload m.heap csa q, ref (Fresh m (2 * q)), 0, 0⟩) ∧
      (j < N → st.2.1 = ref csa[j / 3]! ∧ st.2.2.1 = ref csb[j / 3]!) ∧
      st.2.2.2.1 = UInt64.ofNat (j % 3) ∧
      st.2.2.2.2.1 = (if j = 0 then NONE else ref (Fresh m 1)) ∧
      st.2.2.2.2.2 = (if j = 0 then NONE else ref (Fresh m (2 * j - 2)))) ∨
    (NoSpace m st.1 ∧ room m < 2 * N)
  have h0 : P 0 (m, ca, cb, 0, NONE, NONE) :=
    Or.inl ⟨hm, rfl, Allocs.refl m, fun q hq => absurd hq (by omega),
      fun hN0 => ⟨ha0 hN0, hb0 hN0⟩, rfl, rfl, rfl⟩
  have hs : ∀ j st, j < (UInt64.ofNat N).toNat → P j st →
      P (j + 1) ((fun _ => vecStep) (UInt64.ofNat j) st) := by
    rintro j ⟨M0, ca', cb', r, f, la⟩ hj
      (⟨hM0, hreg, hal, hq, hcur, hr, hf, hla⟩ | ⟨hsp, hcapN⟩)
    · rw [hNn] at hj
      simp only at hM0 hreg hal hq hcur hr hf hla
      obtain ⟨hca', hcb'⟩ := hcur hj
      subst hca' hcb' hr hf hla
      have hja : j / 3 < csa.length := by rw [hlenA]; omega
      have hjb : j / 3 < csb.length := by rw [hlenB]; omega
      have hua : Used m.heap m.top.toNat csa[j / 3]! :=
        hta _ (by rw [getElem!_pos csa (j / 3) hja]; exact List.getElem_mem _)
      have hub : Used m.heap m.top.toNat csb[j / 3]! :=
        htb _ (by rw [getElem!_pos csb (j / 3) hjb]; exact List.getElem_mem _)
      have hsa : slotAt M0.heap (ref csa[j / 3]!) = m.heap[csa[j / 3]!]! := by
        rw [slotAt_ref M0.heap (hlt61 _ hua), hal.used hm hua]
      have hsb : slotAt M0.heap (ref csb[j / 3]!) = m.heap[csb[j / 3]!]! := by
        rw [slotAt_ref M0.heap (hlt61 _ hub), hal.used hm hub]
      have hsl0 : M0.status = 0 := by rw [hreg.status]; exact hl
      have hsp0 := hal.spent
      unfold vecStep
      dsimp only
      rw [hsa, hsb, pick_payload, pick_payload, next_index]
      have hnx : j + 1 < N → (if UInt64.ofNat (j % 3) == 2 then (m.heap[csa[j / 3]!]!).a
            else ref csa[j / 3]!) = ref csa[(j + 1) / 3]! ∧
          (if UInt64.ofNat (j % 3) == 2 then (m.heap[csb[j / 3]!]!).a
            else ref csb[j / 3]!) = ref csb[(j + 1) / 3]! := fun hN1 =>
        ⟨next_chunk hlenA hna hN1, next_chunk hlenB hnb hN1⟩
      by_cases h1 : 0 < room M0
      · have hF0 : Fresh M0 0 = Fresh m (2 * j) := by rw [hal.fresh 0, Nat.zero_add]
        obtain ⟨A1, hA1⟩ : ∃ A1, allocSlot M0 Strings.PAIR (payload m.heap csb j) NONE 0 0 = A1 :=
          ⟨_, rfl⟩
        rw [hA1]
        have hA1inv : Inv A1 := hA1 ▸ allocSlot_inv hM0 hPk _ _ _ _
        have hA1al : Allocs m A1 (2 * j + 1) := hA1 ▸ hal.step hM0 h1 _ _ _ _ _
        have hA1reg : SameRegs m A1 := hA1 ▸ hreg.alloc hM0 h1 _ _ _ _ _
        have hA1val : A1.val = ref (Fresh m (2 * j)) := by
          rw [← hA1, allocSlot_val hM0 h1, hF0]
        have hA1get : ∀ y, A1.heap[y]! = if y = Fresh m (2 * j) then
            ⟨Strings.PAIR, payload m.heap csb j, NONE, 0, 0⟩ else M0.heap[y]! := by
          intro y; rw [← hA1, allocSlot_get hM0 h1, hF0]
        have hsp1 := hA1al.spent
        rw [hA1val]
        by_cases h2 : 0 < room A1
        · have hF1 : Fresh A1 0 = Fresh m (2 * j + 1) := by rw [hA1al.fresh 0, Nat.zero_add]
          obtain ⟨A2, hA2⟩ : ∃ A2, allocSlot A1 Strings.PAIR (payload m.heap csa j)
              (ref (Fresh m (2 * j))) 0 0 = A2 := ⟨_, rfl⟩
          rw [hA2]
          have hA2inv : Inv A2 := hA2 ▸ allocSlot_inv hA1inv hPk _ _ _ _
          have hA2al : Allocs m A2 (2 * (j + 1)) := by
            rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
            exact hA2 ▸ hA1al.step hA1inv h2 _ _ _ _ _
          have hA2reg : SameRegs m A2 := hA2 ▸ hA1reg.alloc hA1inv h2 _ _ _ _ _
          have hA2val : A2.val = ref (Fresh m (2 * j + 1)) := by
            rw [← hA2, allocSlot_val hA1inv h2, hF1]
          have hA2get : ∀ y, A2.heap[y]! = if y = Fresh m (2 * j + 1) then
              ⟨Strings.PAIR, payload m.heap csa j, ref (Fresh m (2 * j)), 0, 0⟩
              else A1.heap[y]! := by
            intro y; rw [← hA2, allocSlot_get hA1inv h2, hF1]
          rw [hA2val]
          left
          by_cases hj0 : j = 0
          · rw [ite_eq_left hj0, ite_eq_left hj0, show (NONE == NONE) = true from rfl,
              ite_eq_left rfl, ite_eq_left rfl]
            refine ⟨hA2inv, hA2reg, hA2al, fun q hq => ?_, hnx, rfl,
              by rw [ite_eq_right (show ¬ (j + 1 = 0) by omega), hj0],
              by rw [ite_eq_right (show ¬ (j + 1 = 0) by omega),
                show 2 * (j + 1) - 2 = 2 * j by omega]⟩
            obtain rfl : q = j := by omega
            refine ⟨?_, ?_⟩
            · rw [hA2get, ite_eq_right (hne (2 * q) (2 * q + 1) (by omega)), hA1get,
                ite_eq_left rfl, ite_eq_right (show ¬ (q + 1 < q + 1) by omega)]
            · rw [hA2get, ite_eq_left rfl]
          · have hlast : (ref (Fresh m (2 * j - 2)) == NONE) = false :=
              ref_ne_none (fresh_pos hm _) (hF61 _ (by omega))
            rw [ite_eq_right hj0, ite_eq_right hj0, hlast, ite_eq_right Bool.false_ne_true,
              ite_eq_right Bool.false_ne_true]
            rw [setB_eq _ (hF61 _ (by omega))]
            have hprev : A2.heap[Fresh m (2 * j - 2)]! =
                ⟨Strings.PAIR, payload m.heap csb (j - 1), NONE, 0, 0⟩ := by
              rw [hA2get, ite_eq_right (hne (2 * j - 2) (2 * j + 1) (by omega)), hA1get,
                ite_eq_right (hne (2 * j - 2) (2 * j) (by omega)),
                show 2 * j - 2 = 2 * (j - 1) by omega, (hq (j - 1) (by omega)).1,
                ite_eq_right (show ¬ (j - 1 + 1 < j) by omega)]
            have hku : kindByte (A2.heap[Fresh m (2 * j - 2)]!).kind ≠ 0 := by
              rw [hprev]; show kindByte Strings.PAIR ≠ 0; decide
            have hsz : Fresh m (2 * j - 2) < A2.heap.size := lt_size_of_kind hku
            refine ⟨inv_set hA2inv (not_free_of_kind hA2inv hku) (fun _ => by
                show (A2.heap[Fresh m (2 * j - 2)]!).kind &&& MARKED = 0; rw [hprev]; exact hPk),
              hA2reg.heap _, hA2al.set hA2inv ⟨2 * j - 2, by omega, rfl⟩ hku _,
              fun q hq' => ?_, hnx, rfl, by rw [ite_eq_right (show ¬ (j + 1 = 0) by omega)],
              by rw [ite_eq_right (show ¬ (j + 1 = 0) by omega),
                show 2 * (j + 1) - 2 = 2 * j by omega]⟩
            show (A2.heap.set! (Fresh m (2 * j - 2)) _)[Fresh m (2 * q)]! = _ ∧
              (A2.heap.set! (Fresh m (2 * j - 2)) _)[Fresh m (2 * q + 1)]! = _
            refine ⟨?_, ?_⟩
            · rw [set_get hsz]
              by_cases hqj : q = j - 1
              · rw [ite_eq_left (show Fresh m (2 * q) = Fresh m (2 * j - 2) by
                    rw [hqj, show 2 * (j - 1) = 2 * j - 2 by omega]), hprev,
                  ite_eq_left (show q + 1 < j + 1 by omega), hqj,
                  show 2 * (j - 1) + 3 = 2 * j + 1 by omega]
              · rw [ite_eq_right (hne (2 * q) (2 * j - 2) (by omega)), hA2get,
                  ite_eq_right (hne (2 * q) (2 * j + 1) (by omega)), hA1get]
                by_cases hqj' : q = j
                · rw [ite_eq_left (show Fresh m (2 * q) = Fresh m (2 * j) by rw [hqj']),
                    ite_eq_right (show ¬ (q + 1 < j + 1) by omega), hqj']
                · rw [ite_eq_right (hne (2 * q) (2 * j) (by omega)), (hq q (by omega)).1,
                    ite_eq_left (show q + 1 < j by omega), ite_eq_left (show q + 1 < j + 1 by omega)]
            · rw [set_get hsz, ite_eq_right (hne (2 * q + 1) (2 * j - 2) (by omega)), hA2get]
              by_cases hqj' : q = j
              · rw [ite_eq_left (show Fresh m (2 * q + 1) = Fresh m (2 * j + 1) by rw [hqj']),
                  hqj']
              · rw [ite_eq_right (hne (2 * q + 1) (2 * j + 1) (by omega)), hA1get,
                  ite_eq_right (hne (2 * q + 1) (2 * j) (by omega)), (hq q (by omega)).2]
        · right
          exact ⟨NoSpace.ite_setB (noSpace_full (by rw [hA1reg.status]; exact hl)
            hA1reg.evalRegs hA1inv (by omega) _ _ _ _ _) _ _ _, by omega⟩
      · right
        exact ⟨NoSpace.ite_setB ((noSpace_full hsl0 hreg.evalRegs hM0 (by omega) _ _ _ _ _).alloc
          _ _ _ _ _) _ _ _, by omega⟩
    · right
      refine ⟨?_, hcapN⟩
      exact NoSpace.ite_setB ((hsp.alloc _ _ _ _ _).alloc _ _ _ _ _) _ _ _
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat N) (f := fun _ => vecStep) P h0 hs
  rw [hNn] at hfin
  generalize LeanExe.loop (UInt64.ofNat N) (m, ca, cb, 0, NONE, NONE) (fun _ => vecStep) = st
    at hfin ⊢
  rcases hfin with ⟨hM, hreg, hal, hq, -, -, hf, hla⟩ | ⟨hsp, hcapN⟩
  · left
    have hsp0 := hal.spent
    unfold vecEnd
    rw [hla, hf]
    by_cases hN0 : N = 0
    · rw [ite_eq_left hN0, ite_eq_left hN0, ite_eq_left hN0, show (NONE == NONE) = true from rfl,
        ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨by omega, hM.of_eq rfl rfl rfl rfl rfl rfl, hreg.val _, hal.congr rfl rfl rfl,
        rfl, fun q hq => absurd hq (by omega)⟩
    · have hlast : (ref (Fresh m (2 * N - 2)) == NONE) = false :=
        ref_ne_none (fresh_pos hm _) (hF61 _ (by omega))
      rw [ite_eq_right hN0, ite_eq_right hN0, ite_eq_right hN0, hlast,
        ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      rw [setB_eq _ (hF61 _ (by omega))]
      have hprev := (hq (N - 1) (by omega)).1
      rw [show 2 * (N - 1) = 2 * N - 2 by omega, ite_eq_right (by omega)] at hprev
      have hku : kindByte (st.1.heap[Fresh m (2 * N - 2)]!).kind ≠ 0 := by
        rw [hprev]; show kindByte Strings.PAIR ≠ 0; decide
      have hsz : Fresh m (2 * N - 2) < st.1.heap.size := lt_size_of_kind hku
      refine ⟨by omega, (inv_set hM (not_free_of_kind hM hku) (fun _ => by
          show (st.1.heap[Fresh m (2 * N - 2)]!).kind &&& MARKED = 0; rw [hprev]; exact hPk)).of_eq
          rfl rfl rfl rfl rfl rfl, (hreg.heap _).val _,
        (hal.set hM ⟨2 * N - 2, by omega, rfl⟩ hku _).congr rfl rfl rfl, rfl, fun q hq' => ?_⟩
      show (st.1.heap.set! (Fresh m (2 * N - 2)) _)[Fresh m (2 * q)]! = _ ∧
        (st.1.heap.set! (Fresh m (2 * N - 2)) _)[Fresh m (2 * q + 1)]! = _
      refine ⟨?_, ?_⟩
      · rw [set_get hsz]
        by_cases hqN : q + 1 = N
        · rw [ite_eq_left (show Fresh m (2 * q) = Fresh m (2 * N - 2) by
              rw [show 2 * N - 2 = 2 * q by omega]), hprev,
            ite_eq_right (show ¬ (q + 1 < N) by omega), show N - 1 = q by omega]
        · rw [ite_eq_right (hne (2 * q) (2 * N - 2) (by omega)), (hq q hq').1,
            ite_eq_left (show q + 1 < N by omega), ite_eq_left (show q + 1 < N by omega)]
      · rw [set_get hsz, ite_eq_right (hne (2 * q + 1) (2 * N - 2) (by omega)), (hq q hq').2]
  · right
    refine ⟨?_, hcapN⟩
    unfold vecEnd
    exact NoSpace.ite_setB hsp _ _ _

/-! ## The comparisons after one comparison -/

/-- A chain of chunks starts at its first chunk, and field `a` of each chunk links to the next. -/
theorem ChunkList.next_eq {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs →
      (0 < cs.length → c = ref cs[0]!) ∧
        ∀ q, q + 1 < cs.length → (h[cs[q]!]!).a = ref cs[q + 1]!
  | _, [], _ => ⟨fun h0 => absurd h0 (by simp), fun _ hq => absurd hq (by simp)⟩
  | _, i :: cs, ⟨ho, _, _, hr⟩ => by
    obtain ⟨h0, hl⟩ := ChunkList.next_eq hr
    refine ⟨fun _ => by simpa using ho.1, fun q hq => ?_⟩
    cases q with
    | zero => simpa using h0 (by simp at hq; omega)
    | succ q => simpa using hl q (by simp at hq; omega)

/-- The values of two lists of the same length, interleaved: element `2 * q` from the first and
element `2 * q + 1` from the second. -/
theorem flatMap_zip {α β : Type} [Inhabited α] [Inhabited β] (f : α × α → List β)
    (g1 g2 : α → β) (hf : ∀ x y, f (x, y) = [g1 x, g2 y]) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      ((l1.zip l2).flatMap f).length = 2 * l1.length ∧
      ∀ e < 2 * l1.length, ((l1.zip l2).flatMap f)[e]! =
        if e % 2 = 0 then g1 l1[e / 2]! else g2 l2[e / 2]!
  | [], [], _ => ⟨rfl, fun e he => absurd he (by simp)⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: l1, y :: l2, h => by
    obtain ⟨hlen, hget⟩ := flatMap_zip f g1 g2 hf l1 l2 (by simpa using h)
    simp only [List.zip_cons_cons, List.flatMap_cons, hf, List.length_append, List.length_cons,
      List.length_nil, hlen]
    refine ⟨by omega, fun e he => ?_⟩
    match e, he with
    | 0, _ => simp
    | 1, _ => simp
    | e + 2, he =>
      rw [show [g1 x, g2 y] ++ (l1.zip l2).flatMap f = g1 x :: g2 y :: (l1.zip l2).flatMap f
        from rfl, List.getElem!_cons_succ, List.getElem!_cons_succ, hget e (by omega),
        show (e + 2) % 2 = e % 2 by omega, show (e + 2) / 2 = e / 2 + 1 by omega,
        List.getElem!_cons_succ, List.getElem!_cons_succ]

/-- The machine's `equalChildren` by the kinds of its two values. -/
theorem equalChildren_eq (m : Machine) (a b rest : UInt64) :
    Strings.equalChildren m a b rest =
      if a == b then ({ m with val := rest }, true)
      else if isPair m.heap a && isPair m.heap b then
        (pushPairs m rest [fb m.heap b, fb m.heap a, fa m.heap b, fa m.heap a], true)
      else if isKind m.heap a K_VECTOR && isKind m.heap b K_VECTOR &&
          fa m.heap a == fa m.heap b then
        (vecEnd (LeanExe.loop (fa m.heap a) (m, fb m.heap a, fb m.heap b, 0, NONE, NONE)
          fun _ => vecStep) rest, true)
      else if isKind m.heap a K_STRING && isKind m.heap b K_STRING then
        ({ m with val := rest }, Strings.compareStrings m.heap a b false == 1)
      else (m, false) := by
  unfold Strings.equalChildren
  dsimp only
  by_cases h1 : (a == b) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (isPair m.heap a && isPair m.heap b) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; simp only [h2, ite_true]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : (isKind m.heap a K_VECTOR && isKind m.heap b K_VECTOR) = true
      · simp only [h3, ite_true, Bool.true_and]
        by_cases h4 : (fa m.heap a == fa m.heap b) = true
        · rw [ite_eq_left h4, ite_eq_left h4]; rfl
        · rw [ite_eq_right h4, ite_eq_right h4]
          by_cases h5 : (isKind m.heap a K_STRING && isKind m.heap b K_STRING) = true
          · rw [ite_eq_left h5, ite_eq_left h5, h5, Bool.true_and]
          · rw [ite_eq_right h5, ite_eq_right h5]
      · simp only [h3, Bool.false_and, Bool.false_eq_true, ite_false]
        by_cases h5 : (isKind m.heap a K_STRING && isKind m.heap b K_STRING) = true
        · simp only [h5, ite_true, Bool.true_and]
        · simp only [h5, Bool.false_eq_true, ite_false]

/-- The end of the machine's `equalChildren` from `m`, the machine `M` and the test `ok`, against
the reference's comparisons `r` of `va` with another value before the rest `vr`: for `none`, the
test fails and the arena is `m`'s; for `some xs`, the test passes and the machine holds the
reference's fresh list of `xs` before `vr` in its value, having allocated at most
`4 + 2 * vecLength va` slots, or runs out of space when fewer slots are free. -/
def ChildrenEnd (φ : LocMap) (T : TopRel) (m : Machine) (s : State) (va vr : Val) (M : Machine)
    (ok : Bool) : Option (List Val) → Prop
  | none => ok = false ∧ ∃ v, M = { m with val := v }
  | some xs => ok = true ∧
      ((∃ φ', Grows φ φ' m.heap m.top.toNat ∧ Ext m M ∧ M.k = m.k ∧
          room m ≤ room M + (4 + 2 * vecLength va) ∧
          EvalOk φ' T M (s.listTail xs vr).2 ∧
          ValRep φ' M.heap M.top.toNat T M.val (s.listTail xs vr).1) ∨
        (NoSpace m M ∧ room m < 4 + 2 * vecLength va))

/-- No comparisons follow for values that are not `eqv` and not two pairs, two vectors, or two
strings. -/
theorem equalChildren_none (s : State) {va vb : Val}
    (h1 : Demos.Scheme.Semantics.eqv va vb = false)
    (h2 : (Demos.Scheme.Semantics.isPairVal va && Demos.Scheme.Semantics.isPairVal vb) = false)
    (h3 : (isVecVal va && isVecVal vb) = false)
    (h4 : (Str.isStrVal va && Str.isStrVal vb) = false) :
    Demos.Scheme.Semantics.Strings.equalChildren s va vb = none := by
  unfold Demos.Scheme.Semantics.Strings.equalChildren
  rw [h1, ite_eq_right (by decide)]
  cases va <;> cases vb <;> first | rfl |
    simp [Demos.Scheme.Semantics.isPairVal, isVecVal, Str.isStrVal] at h2 h3 h4


/-- The machine's `equalChildren` against the reference's, given the machine's comparison of two
strings: two values that are `eqv`, two pairs, two vectors, two strings, or any other two values. -/
theorem equalChildren_spec {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) {a b rest : UInt64} {va vb vr : Val}
    (ha : ValRep φ m.heap m.top.toNat T a va) (hb : ValRep φ m.heap m.top.toNat T b vb)
    (hr : ValRep φ m.heap m.top.toNat T rest vr)
    (hstr : ∀ tag1 l1 mu1 tag2 l2 mu2, va = .str tag1 l1 mu1 → vb = .str tag2 l2 mu2 →
      (Strings.compareStrings m.heap a b false == 1) =
        (Demos.Scheme.Semantics.Strings.chars s l1 == Demos.Scheme.Semantics.Strings.chars s l2)) :
    ChildrenEnd φ T m s va vr (Strings.equalChildren m a b rest).1
      (Strings.equalChildren m a b rest).2
      (Demos.Scheme.Semantics.Strings.equalChildren s va vb) := by
  have hm := he.inv
  have hl := he.live
  rw [equalChildren_eq]
  have heqv : (a == b) = Demos.Scheme.Semantics.eqv va vb := ha.eqv he.map he.syms hb
  have hsame : ChildrenEnd φ T m s va vr { m with val := rest } true (some []) :=
    ⟨rfl, Or.inl ⟨φ, Grows.refl φ m.heap _,
      (Ext.refl hm hl).congr rfl rfl rfl rfl rfl rfl rfl rfl, rfl,
      by show room m ≤ room m + _; omega,
      he.congr rfl rfl rfl rfl rfl rfl rfl rfl, hr⟩⟩
  by_cases h1 : Demos.Scheme.Semantics.eqv va vb = true
  · rw [heqv, ite_eq_left h1]
    have href : Demos.Scheme.Semantics.Strings.equalChildren s va vb = some [] := by
      unfold Demos.Scheme.Semantics.Strings.equalChildren; rw [ite_eq_left h1]
    rw [href]; exact hsame
  have h1' : Demos.Scheme.Semantics.eqv va vb = false := by simpa using h1
  rw [heqv, h1']; simp only [Bool.false_eq_true, ite_false]
  have hp : (isPair m.heap a && isPair m.heap b) =
      (Demos.Scheme.Semantics.isPairVal va && Demos.Scheme.Semantics.isPairVal vb) := by
    rw [ha.isPair, hb.isPair]
  by_cases h2 : (Demos.Scheme.Semantics.isPairVal va && Demos.Scheme.Semantics.isPairVal vb) = true
  · rw [hp, ite_eq_left h2]
    obtain ⟨la1, ld1, mu1, rfl⟩ : ∃ la ld mu, va = .pair la ld mu := by
      cases va <;> simp_all [Demos.Scheme.Semantics.isPairVal]
    obtain ⟨la2, ld2, mu2, rfl⟩ : ∃ la ld mu, vb = .pair la ld mu := by
      cases vb <;> simp_all [Demos.Scheme.Semantics.isPairVal]
    have href :
        Demos.Scheme.Semantics.Strings.equalChildren s (.pair la1 ld1 mu1) (.pair la2 ld2 mu2) =
        some [s.read la1, s.read la2, s.read ld1, s.read ld2] := by
      unfold Demos.Scheme.Semantics.Strings.equalChildren
      rw [h1']; simp only [Bool.false_eq_true, ite_false]
    rw [href]
    obtain ⟨p, hpa, -, hp61, hcar1, hcdr1⟩ := ha.pair_parts he.store rfl
    obtain ⟨q, hqb, -, hq61, hcar2, hcdr2⟩ := hb.pair_parts he.store rfl
    refine ⟨rfl, ?_⟩
    rcases pushPairs_spec [fb m.heap b, fb m.heap a, fa m.heap b, fa m.heap a] rest hm hl with
      ⟨hle, hx, hal, hreg, hfp, hval⟩ | ⟨hsp, hcapN⟩
    · left
      obtain ⟨φ', hg, he', hv'⟩ := EvalOk.ofFresh hT he hr
        [s.read ld2, s.read ld1, s.read la2, s.read la1] hx hle (fun j hj => hal.lt j hj) hfp
        (fun j hj => by
          match j, hj with
          | 0, _ => rw [hqb, fb_ref _ hq61]; exact hcdr2
          | 1, _ => rw [hpa, fb_ref _ hp61]; exact hcdr1
          | 2, _ => rw [hqb, fa_ref _ hq61]; exact hcar2
          | 3, _ => rw [hpa, fa_ref _ hp61]; exact hcar1)
      refine ⟨φ', hg, hx, hreg.k, by have := hal.spent; simp [vecLength] at this ⊢; omega, he', ?_⟩
      rw [hval, ite_eq_right (by simp)]
      exact hv'
    · right
      exact ⟨hsp, by simp [vecLength] at hcapN ⊢; omega⟩
  have h2' :
      (Demos.Scheme.Semantics.isPairVal va && Demos.Scheme.Semantics.isPairVal vb) = false := by
    simpa using h2
  rw [hp, h2']; simp only [Bool.false_eq_true, ite_false]
  have hv :
      (isKind m.heap a K_VECTOR && isKind m.heap b K_VECTOR) = (isVecVal va && isVecVal vb) := by
    rw [ha.isVector, hb.isVector]
  by_cases h3 : (isVecVal va && isVecVal vb) = true
  · obtain ⟨tg1, l1, mu1, rfl⟩ : ∃ tg l mu, va = .vec tg l mu := by
      cases va <;> simp_all [isVecVal]
    obtain ⟨tg2, l2, mu2, rfl⟩ : ∃ tg l mu, vb = .vec tg l mu := by
      cases vb <;> simp_all [isVecVal]
    match ha, hb with
    | .vec (i := i1) (cs := cs1) hsh1 _ hls1, .vec (i := i2) (cs := cs2) hsh2 _ hls2 =>
    obtain ⟨ho1, _, hlen1, hn1, hcs1, hcl1⟩ := hsh1
    obtain ⟨ho2, _, hlen2, hn2, hcs2, hcl2⟩ := hsh2
    have hfaa : fa m.heap a = UInt64.ofNat l1.length := by rw [ho1.1, fa_ref _ ho1.lt, hlen1]
    have hfab : fa m.heap b = UInt64.ofNat l2.length := by rw [ho2.1, fa_ref _ ho2.lt, hlen2]
    rw [hv, h3, Bool.true_and, hfaa, hfab]
    by_cases h4 : l1.length = l2.length
    · rw [h4]; simp only [beq_self_eq_true, ite_true]; rw [← h4]
      let f : Loc × Loc → List Val := fun (x, y) => [s.read x, s.read y]
      have href :
          Demos.Scheme.Semantics.Strings.equalChildren s (.vec tg1 l1 mu1) (.vec tg2 l2 mu2) =
          some ((l1.zip l2).flatMap f) := by
        unfold Demos.Scheme.Semantics.Strings.equalChildren
        rw [h1']; simp only [Bool.false_eq_true, ite_false]
        simp only [h4, beq_self_eq_true, ite_true]
        rfl
      rw [href]
      refine ⟨rfl, ?_⟩
      obtain ⟨hxl, hxg⟩ := flatMap_zip f s.read s.read (fun _ _ => rfl) l1 l2 h4
      obtain ⟨ha0, hna⟩ := ChunkList.next_eq hcl1
      obtain ⟨hb0, hnb⟩ := ChunkList.next_eq hcl2
      have hfba : fb m.heap a = (m.heap[i1]!).b := by rw [ho1.1, fb_ref _ ho1.lt]
      have hfbb : fb m.heap b = (m.heap[i2]!).b := by rw [ho2.1, fb_ref _ ho2.lt]
      rw [hfba, hfbb]
      rcases vecLoop_spec hm hl (N := l1.length) hn1 hcs1 (by rw [hcs2, h4])
          (fun x hx => ChunkList.used hcl1 x hx) (fun x hx => ChunkList.used hcl2 x hx)
          hna hnb (fun h0 => ha0 (by rw [hcs1]; omega)) (fun h0 => hb0 (by rw [hcs2]; omega))
          rest with ⟨hle, hinv, hreg, hal, hval, hq⟩ | ⟨hsp, hcapN⟩
      · left
        generalize vecEnd (LeanExe.loop (UInt64.ofNat l1.length)
          (m, (m.heap[i1]!).b, (m.heap[i2]!).b, 0, NONE, NONE) fun _ => vecStep) rest = M
          at hinv hreg hal hval hq ⊢
        let N := l1.length
        have hsl : ∀ e < 2 * N, e + 1 - 2 * (e % 2) < 2 * N := fun e he => by omega
        have hx : Ext m M := hal.ext hm hinv (by rw [hreg.status]; exact hl) hreg.evalRegs
          hreg.syms (fun i hi => by
            obtain ⟨q, rfl | rfl⟩ : ∃ q, i = 2 * q ∨ i = 2 * q + 1 := ⟨i / 2, by omega⟩
            · rw [(hq q (by omega)).1]; exact plain_PAIR
            · rw [(hq q (by omega)).2]; exact plain_PAIR) fun i hi => by
            obtain ⟨q, rfl | rfl⟩ : ∃ q, i = 2 * q ∨ i = 2 * q + 1 := ⟨i / 2, by omega⟩
            · rw [(hq q (by omega)).1]; exact frame_PAIR
            · rw [(hq q (by omega)).2]; exact frame_PAIR
        obtain ⟨φ', hg, he', hv'⟩ := EvalOk.ofChain hT he hx hr ((l1.zip l2).flatMap f)
          (fun e => Fresh m (e + 1 - 2 * (e % 2)))
          (fun e => if e % 2 = 0 then payload m.heap cs1 (e / 2) else payload m.heap cs2 (e / 2))
          (fun e hel => by
            rw [hxl] at hel
            exact ⟨fresh_not_used hm _, fresh_pos hm _, hal.lt _ (hsl e hel),
              fresh_lt24 hm (by have := hsl e hel; omega)⟩)
          (fun i j hi hj e => by rw [hxl] at hi hj; have := fresh_inj hm e; omega)
          (fun e hel => by
            rw [hxl] at hel
            obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
            · rw [show 2 * q + 1 - 2 * (2 * q % 2) = 2 * q + 1 by omega,
                (hq q (by omega)).2, ← PAIR_eq,
                ite_eq_left (by omega : 2 * q % 2 = 0), show 2 * q / 2 = q by omega, hxl,
                ite_eq_left (by omega : 2 * q + 1 < 2 * N),
                show 2 * q + 1 + 1 - 2 * ((2 * q + 1) % 2) = 2 * q by omega]
              exact ⟨rfl, rfl, rfl⟩
            · rw [show 2 * q + 1 + 1 - 2 * ((2 * q + 1) % 2) = 2 * q by omega,
                (hq q (by omega)).1, ← PAIR_eq,
                ite_eq_right (by omega : ¬ (2 * q + 1) % 2 = 0),
                show (2 * q + 1) / 2 = q by omega, hxl]
              refine ⟨rfl, rfl, ?_⟩
              by_cases hq1 : q + 1 < N
              · rw [ite_eq_left hq1, ite_eq_left (by omega : 2 * q + 1 + 1 < 2 * N),
                  show 2 * q + 1 + 1 + 1 - 2 * ((2 * q + 1 + 1) % 2) = 2 * q + 3 by omega]
              · rw [ite_eq_right hq1, ite_eq_right (by omega : ¬ 2 * q + 1 + 1 < 2 * N)])
          (fun e hel => by
            rw [hxl] at hel
            rw [hxg e hel]
            by_cases he2 : e % 2 = 0
            · rw [ite_eq_left he2, ite_eq_left he2]
              exact (he.store _ _ (hls1 (e / 2) (by omega))).2
            · rw [ite_eq_right he2, ite_eq_right he2]
              exact (he.store _ _ (hls2 (e / 2) (by omega))).2)
        refine ⟨φ', hg, hx, hreg.k, by have := hal.spent; simp [vecLength]; omega, he', ?_⟩
        have hw : (if l1.length = 0 then rest else ref (Fresh m 1)) =
            (if ((l1.zip l2).flatMap f).length = 0 then rest
              else ref (Fresh m (0 + 1 - 2 * (0 % 2)))) := by
          rw [hxl]
          by_cases hN0 : l1.length = 0
          · rw [ite_eq_left hN0, ite_eq_left (by omega)]
          · rw [ite_eq_right hN0, ite_eq_right (by omega)]
        rw [hval, hw]; exact hv'
      · right
        exact ⟨hsp, by simp [vecLength]; omega⟩
    · have hne : (UInt64.ofNat l1.length == UInt64.ofNat l2.length) = false :=
        beq_eq_false_iff_ne.mpr fun e => h4 (ofNat_len_inj hn1 hn2 e)
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      have hs' : (isKind m.heap a K_STRING && isKind m.heap b K_STRING) = false := by
        rw [Str.isString_eq ha, Str.isString_eq hb]; rfl
      rw [hs']; simp only [Bool.false_eq_true, ite_false]
      have href :
          Demos.Scheme.Semantics.Strings.equalChildren s (.vec tg1 l1 mu1) (.vec tg2 l2 mu2) =
          none := by
        unfold Demos.Scheme.Semantics.Strings.equalChildren
        rw [h1']; simp only [Bool.false_eq_true, ite_false]
        simp [h4]
      rw [href]
      exact ⟨rfl, m.val, rfl⟩
  have h3' : (isVecVal va && isVecVal vb) = false := by simpa using h3
  rw [hv, h3']; simp only [Bool.false_and]; simp only [Bool.false_eq_true, ite_false]
  have hs : (isKind m.heap a K_STRING && isKind m.heap b K_STRING) =
      (Str.isStrVal va && Str.isStrVal vb) := by
    rw [Str.isString_eq ha, Str.isString_eq hb]
  rw [hs]
  by_cases h5 : (Str.isStrVal va && Str.isStrVal vb) = true
  · rw [ite_eq_left h5]
    obtain ⟨tg1, l1, mu1, rfl⟩ : ∃ tg l mu, va = .str tg l mu := by
      cases va <;> simp_all [Str.isStrVal]
    obtain ⟨tg2, l2, mu2, rfl⟩ : ∃ tg l mu, vb = .str tg l mu := by
      cases vb <;> simp_all [Str.isStrVal]
    rw [hstr _ _ _ _ _ _ rfl rfl]
    have href : Demos.Scheme.Semantics.Strings.equalChildren s (.str tg1 l1 mu1) (.str tg2 l2 mu2) =
        if Demos.Scheme.Semantics.Strings.chars s l1 == Demos.Scheme.Semantics.Strings.chars s l2
        then some [] else none := by
      unfold Demos.Scheme.Semantics.Strings.equalChildren
      rw [h1']; simp only [Bool.false_eq_true, ite_false]
    rw [href]
    cases Demos.Scheme.Semantics.Strings.chars s l1 == Demos.Scheme.Semantics.Strings.chars s l2
    · exact ⟨rfl, rest, rfl⟩
    · exact hsame
  · have h5' : (Str.isStrVal va && Str.isStrVal vb) = false := by simpa using h5
    rw [h5']; simp only [Bool.false_eq_true, ite_false]; rw [equalChildren_none s h1' h2' h3' h5']
    exact ⟨rfl, m.val, rfl⟩


/-! ## The machine's steps -/

/-- The machine after `M` that applies the procedure with the code `code` to the list of
arguments in `M`'s value, of `n` elements. -/
def callNext (M : Machine) (code n : UInt64) : Machine :=
  { M with val := mkPrim code, args := M.val, nargs := n, mode := APPLY }

/-- The next call of `member` or `assoc`. -/
theorem continueMember_eq (m : Machine) (code x p wl : UInt64) :
    Strings.continueMember m code x p wl = callNext (pushPairs m NILV [x, p, wl]) code 3 := rfl

/-- `equal?`: the fresh list of its two arguments, and the call of `equalNext`. -/
theorem startEqual_equal (m : Machine) :
    Strings.startEqual m S_EQUAL =
      callNext (pushPairs (pushPairs m NILV [fa m.heap m.args, fa m.heap (fb m.heap m.args)]) NILV
        [(pushPairs m NILV [fa m.heap m.args, fa m.heap (fb m.heap m.args)]).val]) S_EQUALNEXT 1 :=
  rfl

/-- `member` and `assoc` (`assoc` holds): the check of the list, and the first comparison. -/
def memberStart (m : Machine) (assoc : Bool) : Machine :=
  let x := fa m.heap m.args
  let y := fa m.heap (fb m.heap m.args)
  let key := if assoc then fa m.heap (fa m.heap x) else fa m.heap x
  if !((properLength m.heap m.cap x).2 && (!assoc || allPairs m.heap x)) then
    fail m (S_ERROR + M_TYPE) 0
  else if !isPair m.heap x then { m with val := FALSE, mode := RETURN }
  else
    callNext (pushPairs (pushPairs m NILV [key, y]) NILV
      [y, x, (pushPairs m NILV [key, y]).val]) (if assoc then S_ASSOCNEXT else S_MEMBERNEXT) 3

theorem startEqual_member (m : Machine) : Strings.startEqual m S_MEMBER = memberStart m false := by
  unfold Strings.startEqual memberStart
  rw [show (S_MEMBER == S_EQUAL) = false by decide, show (S_MEMBER == S_ASSOC) = false by decide]
  simp only [Bool.false_eq_true, ite_false]
  cases hp : isPair m.heap (fa m.heap m.args)
  · simp only [Bool.not_false, ite_true]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rfl

theorem startEqual_assoc (m : Machine) : Strings.startEqual m S_ASSOC = memberStart m true := by
  unfold Strings.startEqual memberStart
  rw [show (S_ASSOC == S_EQUAL) = false by decide, show (S_ASSOC == S_ASSOC) = true by decide]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  cases hp : isPair m.heap (fa m.heap m.args)
  · simp only [Bool.not_false, ite_true]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rfl

/-- One comparison of `equal?`. -/
def equalStep (m : Machine) : Machine :=
  let wl := fa m.heap m.args
  if !(isPair m.heap wl && isPair m.heap (fb m.heap wl)) then { m with val := TRUE, mode := RETURN }
  else
    let r := Strings.equalChildren m (fa m.heap wl) (fa m.heap (fb m.heap wl))
      (fb m.heap (fb m.heap wl))
    if !r.2 then { r.1 with val := FALSE, mode := RETURN }
    else callNext (pushPairs r.1 NILV [r.1.val]) S_EQUALNEXT 1

theorem equalNext_eq (m : Machine) : Strings.equalNext m = equalStep m := by
  unfold Strings.equalNext equalStep
  dsimp only
  cases (isPair m.heap (fa m.heap m.args) && isPair m.heap (fb m.heap (fa m.heap m.args)))
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; rfl

/-- One comparison of `member`, or of `assoc` when `assoc` holds. -/
def memberStep (m : Machine) (assoc : Bool) : Machine :=
  let wl := fa m.heap m.args
  let p := fa m.heap (fb m.heap m.args)
  let x := fa m.heap (fb m.heap (fb m.heap m.args))
  let q := if isPair m.heap p then fb m.heap p else UNDEF
  let code := if assoc then S_ASSOCNEXT else S_MEMBERNEXT
  if !isPair m.heap wl then
    { m with val := if assoc then (if isPair m.heap p then fa m.heap p else UNDEF) else p,
             mode := RETURN }
  else if !isPair m.heap (fb m.heap wl) then { m with val := FALSE, mode := RETURN }
  else
    let r := Strings.equalChildren m (fa m.heap wl) (fa m.heap (fb m.heap wl))
      (fb m.heap (fb m.heap wl))
    if r.2 then callNext (pushPairs r.1 NILV [x, p, r.1.val]) code 3
    else if isPair m.heap q then
      let key := if assoc then
          (if isPair m.heap (fa m.heap q) then fa m.heap (fa m.heap q) else UNDEF)
        else fa m.heap q
      callNext (pushPairs (pushPairs r.1 NILV [key, x]) NILV
        [x, q, (pushPairs r.1 NILV [key, x]).val]) code 3
    else { r.1 with val := FALSE, mode := RETURN }

theorem memberNext_eq (m : Machine) (assoc : Bool) :
    Strings.memberNext m assoc = memberStep m assoc := by
  unfold Strings.memberNext memberStep
  dsimp only
  cases h1 : isPair m.heap (fa m.heap m.args)
  · rfl
  cases h2 : isPair m.heap (fb m.heap (fa m.heap m.args))
  · rfl
  simp only [Bool.and_self, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize Strings.equalChildren m (fa m.heap (fa m.heap m.args))
    (fa m.heap (fb m.heap (fa m.heap m.args))) (fb m.heap (fb m.heap (fa m.heap m.args))) = r
  obtain ⟨M, ok⟩ := r
  generalize (if isPair m.heap (fa m.heap (fb m.heap m.args)) then
    fb m.heap (fa m.heap (fb m.heap m.args)) else UNDEF) = q
  cases ok <;> cases isPair m.heap q <;>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, continueMember_eq, pushPairs]


theorem NoSpace.callNext {m M : Machine} (h : NoSpace m M) (code n : UInt64) :
    NoSpace m (callNext M code n) := h

/-- The next call of a procedure without a name, `p` with the code `code`, on fresh arguments
whose words `ws` represent the values `vs` in a machine `M1` that extends `m`: the arguments in
fresh pairs, the last first, or out of space when fewer slots are free. -/
theorem callNext_end {T : TopRel} {src : LeanExe.Bytes} {φ φ1 : LocMap} {m M1 : Machine}
    {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s1 : State} {k : List Frame}
    {p : Prim} {code : UInt64} (hp : (p, code) ∈ unnamedCodes) (hT : T.Stable)
    (hw : WorldRep src m w) (hg : Grows φ φ1 m.heap m.top.toNat) (hx : Ext m M1)
    (hlm : ChunkLinks m.heap m.top.toNat)
    (hk : KontRep φ1 M1.heap M1.top.toNat T M1.k k) (he1 : EvalOk φ1 T M1 s1)
    (ws : List UInt64) (vs : List Val) (hlen : ws.length = vs.length) (hne : ws ≠ [])
    (h24 : vs.length < 2 ^ 24)
    (hvs : ∀ j < vs.length, ValRep φ1 M1.heap M1.top.toNat T ws[j]! vs[j]!)
    (hcost : room m + ws.length ≤ room M1 + stepCost strCost c) :
    StepEndIO strCost T src φ m (callNext (pushPairs M1 NILV ws) code (UInt64.ofNat vs.length)) c
      w (.apply (Demos.Scheme.Semantics.primVal p) vs k s1, w) := by
  rcases pushPairs_spec ws NILV hx.inv hx.live with
    ⟨hle, hx2, hal2, hreg2, hfp, hval⟩ | ⟨hsp, hcap⟩
  · have hxf : Ext m (callNext (pushPairs M1 NILV ws) code (UInt64.ofNat vs.length)) :=
      (hx.trans hx2).congr rfl rfl rfl rfl rfl rfl rfl rfl
    have he2 := hx2.evalOk hT he1
    have hargs := ArgList.ofFresh (h := (pushPairs M1 NILV ws).heap)
      (t' := (pushPairs M1 NILV ws).top.toNat) he1.map hx.inv (tl := []) .nil vs
      (w := fun j => ws[j]!) (by rw [← hlen]; exact hfp) (by rw [← hlen]; exact hle)
      (fun j hj => hal2.lt j (by rw [hlen]; exact hj))
      (fun j hj => hx2.val hT (hvs j hj))
    rw [List.append_nil] at hargs
    have hn0 : vs.length ≠ 0 := by
      rw [← hlen]; intro h0; exact hne (List.eq_nil_of_length_eq_zero h0)
    have hv2 : (pushPairs M1 NILV ws).val = freshHead M1 NILV vs.length := by
      rw [hval, ite_eq_right hne, hlen]
      unfold freshHead
      rw [ite_eq_right hn0]
    obtain ⟨r1, r2, r3, r4⟩ := hxf.regs
    refine ⟨⟨r1, r2, r3, congrArg Prod.fst r4⟩, Or.inr (Or.inr ⟨φ1, hg, hxf.keep φ1,
      ⟨rfl, .prim (Or.inr hp) (he2.map.prims p code (Or.inr hp)), ?_, rfl, h24, ?_,
        he2.congr rfl rfl rfl rfl rfl rfl rfl rfl⟩, hw.congr r4, ?_,
      hxf.stepNew hlm⟩)⟩
    · show ArgList φ1 _ _ T (pushPairs M1 NILV ws).val vs.reverse
      rw [hv2]; exact hargs
    · show KontRep φ1 _ _ T (pushPairs M1 NILV ws).k k
      rw [hreg2.k]; exact hx2.kont hT hk
    · show room m ≤ room (pushPairs M1 NILV ws) + _
      have := hal2.spent
      omega
  · exact (NoSpace.callNext ⟨hsp.1, regs_trans hx.regs hsp.2.1, hsp.2.2⟩ code _).stepEndIO
      (by omega)

/-- The reference's `carVal` of the family and `carOf` of the evaluator agree. -/
theorem carVal_eq (s : State) (v : Val) :
    Demos.Scheme.Semantics.Strings.carVal s v = Demos.Scheme.Semantics.carOf s v := by
  cases v <;> rfl

theorem cdrVal_eq (s : State) (v : Val) :
    Demos.Scheme.Semantics.Strings.cdrVal s v = Demos.Scheme.Semantics.cdrOf s v := by
  cases v <;> rfl

/-- The machine's car of a word after its test for a pair, `UNDEF` for a value that is no pair, is
the reference's `carVal`. -/
theorem carVal_rep {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {u : UInt64} {v : Val} (hv : ValRep φ h t T u v) :
    ValRep φ h t T (if isPair h u then fa h u else UNDEF)
      (Demos.Scheme.Semantics.Strings.carVal s v) := by
  rw [hv.isPair]
  cases hp : Demos.Scheme.Semantics.isPairVal v
  · simp only [Bool.false_eq_true, ite_false]
    cases v <;> first | exact .undefined | simp [Demos.Scheme.Semantics.isPairVal] at hp
  · obtain ⟨i, hu, -, hi61, hca, -⟩ := hv.pair_parts hs hp
    simp only [ite_true]
    rw [hu, fa_ref _ hi61, carVal_eq]; exact hca

/-- The machine's cdr of a word after its test for a pair, `UNDEF` for a value that is no pair, is
the reference's `cdrVal`. -/
theorem cdrVal_rep {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {u : UInt64} {v : Val} (hv : ValRep φ h t T u v) :
    ValRep φ h t T (if isPair h u then fb h u else UNDEF)
      (Demos.Scheme.Semantics.Strings.cdrVal s v) := by
  rw [hv.isPair]
  cases hp : Demos.Scheme.Semantics.isPairVal v
  · simp only [Bool.false_eq_true, ite_false]
    cases v <;> first | exact .undefined | simp [Demos.Scheme.Semantics.isPairVal] at hp
  · obtain ⟨i, hu, -, hi61, -, hcd⟩ := hv.pair_parts hs hp
    simp only [ite_true]
    rw [hu, fb_ref _ hi61, cdrVal_eq]; exact hcd

/-- The pairs of a proper list: none for `()`, and the list itself first for a pair. -/
theorem pairs_head {s : State} {v : Val} {ps : List Val} (h : s.pairs? v = some ps) :
    (ps = [] ∧ v = .nil) ∨
      (∃ ps', ps = v :: ps' ∧ Demos.Scheme.Semantics.isPairVal v = true) := by
  unfold State.pairs? at h
  generalize s.store.length + 1 = fuel at h
  cases fuel with
  | zero => cases v <;> simp [State.pairsAux] at h; exact Or.inl ⟨h, rfl⟩
  | succ fuel =>
    cases v with
    | nil => simp [State.pairsAux] at h; exact Or.inl ⟨h, rfl⟩
    | pair a d mu =>
      simp only [State.pairsAux, Option.map_eq_some_iff] at h
      obtain ⟨ps', _, rfl⟩ := h
      exact Or.inr ⟨ps', rfl, rfl⟩
    | _ => simp [State.pairsAux] at h

/-- The call of the continuation `op` of `member` or `assoc` at the code `code` after the fresh
list of the key `x` and the value `kv` that it compares with: the arguments `x`, `lst`, and that
list. -/
theorem memberCall {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {k : List Frame} {s : State} {x lst kv : Val}
    {X Y K : UInt64} {op : Demos.Scheme.Semantics.Strings.Op} {code : UInt64}
    (hp : (Prim.strings op, code) ∈ unnamedCodes) (hT : T.Stable) (hw : WorldRep src m w)
    (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hX : ValRep φ m.heap m.top.toNat T X lst) (hY : ValRep φ m.heap m.top.toNat T Y x)
    (hK : ValRep φ m.heap m.top.toNat T K kv)
    (hcost : 5 ≤ stepCost strCost c) :
    StepEndIO strCost T src φ m
      (callNext (pushPairs (pushPairs m NILV [K, Y]) NILV [Y, X, (pushPairs m NILV [K, Y]).val])
        code 3) c w
      (.apply (Demos.Scheme.Semantics.primVal (.strings op)) [x, lst, (s.listTail [x, kv] .nil).1] k
        (s.listTail [x, kv] .nil).2, w) := by
  rcases pushPairs_spec [K, Y] NILV he.inv he.live with
    ⟨hle, hx, hal, hreg, hfp, hval⟩ | ⟨hsp, hcap⟩
  · obtain ⟨φ1, hg, he1, hv1⟩ := EvalOk.ofFresh hT he .nil [kv, x] hx hle
      (fun j hj => hal.lt j hj) hfp
      (fun j hj => match j, hj with
        | 0, _ => hK
        | 1, _ => hY)
    refine callNext_end hp hT hw hg hx he.links (by rw [hreg.k]; exact hx.kontG hT hg hk) he1
      [Y, X, (pushPairs m NILV [K, Y]).val] [x, lst, (s.listTail [x, kv] .nil).1] rfl (by simp)
      (by simp) (fun j hj => ?_) (by have := hal.spent; simp at this ⊢; omega)
    match j, hj with
    | 0, _ => exact hx.valG hT hg hY
    | 1, _ => exact hx.valG hT hg hX
    | 2, _ => rw [hval, ite_eq_right (by simp)]; exact hv1
  · exact ((hsp.pushPairs _ _).callNext _ _).stepEndIO (by simp at hcap; omega)

/-- The machine's comparison of two strings is the reference's comparison of their characters. -/
theorem compare_chars {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {a b : UInt64} {va vb : Val} (ha : ValRep φ m.heap m.top.toNat T a va)
    (hb : ValRep φ m.heap m.top.toNat T b vb) :
    ∀ tag1 l1 mu1 tag2 l2 mu2, va = .str tag1 l1 mu1 → vb = .str tag2 l2 mu2 →
      (Strings.compareStrings m.heap a b false == 1) =
        (Demos.Scheme.Semantics.Strings.chars s l1 ==
          Demos.Scheme.Semantics.Strings.chars s l2) := by
  rintro _ _ _ _ _ _ rfl rfl
  obtain ⟨_, _, _, _, _, hra, _, _⟩ := ha.strRead he.store
  obtain ⟨_, _, _, _, _, hrb, _, _⟩ := hb.strRead he.store
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact compareStrings_one_iff hra hrb

/-- The pending comparisons of a value that represents a list of at least two values, at the
words of the machine: its first two values and the rest. -/
theorem pending_words {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    {W : UInt64} {la ld lb lr : Loc} {mu mu2 : Bool}
    (hw : ValRep φ m.heap m.top.toNat T W (.pair la ld mu)) (hld : s.read ld = .pair lb lr mu2) :
    isPair m.heap W = true ∧ isPair m.heap (fb m.heap W) = true ∧
      ValRep φ m.heap m.top.toNat T (fa m.heap W) (s.read la) ∧
      ValRep φ m.heap m.top.toNat T (fa m.heap (fb m.heap W)) (s.read lb) ∧
      ValRep φ m.heap m.top.toNat T (fb m.heap (fb m.heap W)) (s.read lr) := by
  obtain ⟨p, hpW, -, hp61, hcar, hcdr⟩ := hw.pair_parts he.store rfl
  have hcdr' : ValRep φ m.heap m.top.toNat T (m.heap[p]!).b (.pair lb lr mu2) := by
    rw [← hld]; exact hcdr
  obtain ⟨q, hqW, -, hq61, hcar2, hcdr2⟩ := hcdr'.pair_parts he.store rfl
  refine ⟨by rw [hw.isPair]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [hpW, fb_ref _ hp61, hcdr'.isPair]; rfl
  · rw [hpW, fa_ref _ hp61]; exact hcar
  · rw [hpW, fb_ref _ hp61, hqW, fa_ref _ hq61]; exact hcar2
  · rw [hpW, fb_ref _ hp61, hqW, fb_ref _ hq61]; exact hcdr2

end StrEq

open StrEq

/-- `equal?` (§6.3) starts its comparisons: the call of `equalNext` on the fresh list of its two
arguments. -/
theorem str_equal : StrSim .equal := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨a, b, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  obtain ⟨hya, hxb⟩ := Str.args2 ha
  show StepEndIO _ _ _ _ _ (Strings.startEqual m S_EQUAL) _ _ _
  rw [startEqual_equal]
  have hm := he.inv
  have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .equal
      [a, b] k s = .apply (Demos.Scheme.Semantics.primVal (.strings .equalNext))
        [(s.listTail [a, b] .nil).1] k (s.listTail [a, b] .nil).2 := rfl
  rw [href]
  rcases pushPairs_spec [fa m.heap m.args, fa m.heap (fb m.heap m.args)] NILV hm he.live with
    ⟨hle, hx, hal, hreg, hfp, hval⟩ | ⟨hsp, hcap⟩
  · obtain ⟨φ1, hg, he1, hv1⟩ := EvalOk.ofFresh hT he .nil [b, a] hx hle
      (fun j hj => hal.lt j hj) hfp
      (fun j hj => match j, hj with
        | 0, _ => hxb
        | 1, _ => hya)
    refine callNext_end (by decide) hT hw hg hx he.links
      (by rw [hreg.k]; exact hx.kontG hT hg hk) he1
      [(pushPairs m NILV [fa m.heap m.args, fa m.heap (fb m.heap m.args)]).val]
      [(s.listTail [a, b] .nil).1] rfl (by simp) (by simp) (fun j hj => ?_) ?_
    · match j, hj with
      | 0, _ => rw [hval, ite_eq_right (by simp)]; exact hv1
    · have := hal.spent; simp [stepCost, strCost] at this ⊢; omega
  · exact ((hsp.pushPairs _ _).callNext _ _).stepEndIO
      (by simp [stepCost, strCost] at hcap ⊢; omega)

/-- `member` (§6.3) checks its list, as `memv` does, and starts the comparisons of the key with
the car of the list's first pair. -/
theorem str_member : StrSim .member := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨x, lst, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  obtain ⟨hyx, hxl⟩ := Str.args2 ha
  have hm := he.inv
  show StepEndIO _ _ _ _ _ (Strings.startEqual m S_MEMBER) _ _ _
  rw [startEqual_member]
  unfold memberStart
  dsimp only
  simp only [Demos.Scheme.Semantics.Strings.apply]
  have hP := hxl.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
  cases hps : s.pairs? lst with
  | none =>
    rw [hps] at hP
    simp only [hP, Bool.false_and, Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | some ps =>
    rw [hps] at hP
    obtain ⟨is, hch, hpa, hpl⟩ := hP
    simp only [hpl, Bool.false_eq_true, ite_false]
    rcases pairs_head hps with ⟨rfl, rfl⟩ | ⟨ps', rfl, hpair⟩
    · rw [show isPair m.heap (fa m.heap m.args) = false by rw [hxl.isPair]; rfl]
      simp only [Bool.not_false, ite_true]
      exact Str.retBool hk he hw false
    · rw [show isPair m.heap (fa m.heap m.args) = true by rw [hxl.isPair]; exact hpair]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨p, hpX, -, hp61, hcar, -⟩ := hxl.pair_parts he.store hpair
      refine memberCall (op := .memberNext) (by decide) hT hw he hk hxl hyx ?_
        (by simp [stepCost]; omega)
      rw [hpX, fa_ref _ hp61]
      simp only [Demos.Scheme.Semantics.Strings.memberKey, Bool.false_eq_true, ite_false, carVal_eq]
      exact hcar

/-- `assoc` (§6.3) checks its list of pairs, as `assv` does, and starts the comparisons of the key
with the car of the list's first element. -/
theorem str_assoc : StrSim .assoc := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨x, lst, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  obtain ⟨hyx, hxl⟩ := Str.args2 ha
  have hm := he.inv
  show StepEndIO _ _ _ _ _ (Strings.startEqual m S_ASSOC) _ _ _
  rw [startEqual_assoc]
  unfold memberStart
  dsimp only
  simp only [Demos.Scheme.Semantics.Strings.apply, elems_eq]
  have hP := hxl.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
  cases hps : s.pairs? lst with
  | none =>
    rw [hps] at hP
    simp only [hP, Bool.false_and, Bool.not_false, ite_true, Option.map_none]
    exact Str.wrongType he hw
  | some ps =>
    rw [hps] at hP
    obtain ⟨is, hch, hpa, hpl⟩ := hP
    have hcars := PairAt.cars he.store hpa
    have hap : allPairs m.heap (fa m.heap m.args) =
        (ps.map (Demos.Scheme.Semantics.carOf s)).all Demos.Scheme.Semantics.isPairVal := by
      unfold allPairs
      rw [scan_chain hch (isPair m.heap)]
      exact Forall₂.all_eq (fun _ _ hv => hv.isPair) hcars
    simp only [hpl, hap, Option.map_some]
    cases hall : (ps.map (Demos.Scheme.Semantics.carOf s)).all Demos.Scheme.Semantics.isPairVal
    · simp only [Bool.not_true, Bool.or_false, Bool.and_false, Bool.not_false, ite_true]
      exact Str.wrongType he hw
    · simp only [Bool.not_true, Bool.or_true, Bool.and_self, Bool.false_eq_true, ite_false]
      rcases pairs_head hps with ⟨rfl, rfl⟩ | ⟨ps', rfl, hpair⟩
      · rw [show isPair m.heap (fa m.heap m.args) = false by rw [hxl.isPair]; rfl]
        simp only [Bool.not_false, ite_true, Demos.Scheme.Semantics.isPairVal,
          Bool.false_eq_true, ite_false]
        exact Str.retBool hk he hw false
      · rw [show isPair m.heap (fa m.heap m.args) = true by rw [hxl.isPair]; exact hpair]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, hpair, ite_true]
        obtain ⟨p, hpX, -, hp61, hcar, -⟩ := hxl.pair_parts he.store hpair
        have hcp :
            Demos.Scheme.Semantics.isPairVal (Demos.Scheme.Semantics.carOf s lst) = true := by
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          exact hall.1
        obtain ⟨p2, hp2, -, hp261, hcar2, -⟩ := hcar.pair_parts he.store hcp
        refine memberCall (op := .assocNext) (by decide) hT hw he hk hxl hyx ?_
          (by simp [stepCost]; omega)
        rw [hpX, fa_ref _ hp61, hp2, fa_ref _ hp261]
        simp only [Demos.Scheme.Semantics.Strings.memberKey, ite_true, carVal_eq]
        exact hcar2

/-- `equalNext`: one comparison of `equal?` (§6.3), `#t` when none remain, `#f` when the first two
values differ, and otherwise the call on the comparisons that remain. -/
theorem str_equalNext : StrSim .equalNext := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨wl, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hwl := Str.arg1 ha
  have hm := he.inv
  show StepEndIO _ _ _ _ _ (Strings.equalNext m) _ _ _
  rw [equalNext_eq]
  unfold equalStep
  simp only [Demos.Scheme.Semantics.Strings.apply]
  by_cases hp : ∃ la ld mu, wl = .pair la ld mu
  · obtain ⟨la, ld, mu, rfl⟩ := hp
    by_cases hq : ∃ lb lr mu2, s.read ld = .pair lb lr mu2
    · obtain ⟨lb, lr, mu2, hld⟩ := hq
      obtain ⟨h1, h2, hva, hvb, hvr⟩ := pending_words he hwl hld
      simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
      have spec := equalChildren_spec hT he hva hvb hvr (compare_chars he hva hvb)
      unfold Demos.Scheme.Semantics.Strings.equalNext
      simp only [hld]
      generalize Strings.equalChildren m (fa m.heap (fa m.heap m.args))
        (fa m.heap (fb m.heap (fa m.heap m.args))) (fb m.heap (fb m.heap (fa m.heap m.args))) = r
        at spec ⊢
      generalize Demos.Scheme.Semantics.Strings.equalChildren s (s.read la) (s.read lb) = E
        at spec ⊢
      obtain ⟨M, ok⟩ := r
      cases E with
      | none =>
        obtain ⟨rfl, v, rfl⟩ := spec
        exact Str.retBool hk he hw false
      | some xs =>
        obtain ⟨rfl, ⟨φ1, hg, hx, hk1, htop, he1, hv1⟩ | ⟨hsp, hcap⟩⟩ := spec
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          refine callNext_end (by decide) hT hw hg hx he.links
            (by rw [hk1]; exact hx.kontG hT hg hk) he1
            [M.val] [(s.listTail xs (s.read lr)).1] rfl (by simp) (by simp)
            (fun j hj => match j, hj with | 0, _ => hv1) ?_
          simp [stepCost, strCost, strShare, Demos.Scheme.Semantics.Strings.carVal] at htop ⊢
          omega
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          exact ((hsp.pushPairs _ _).callNext _ _).stepEndIO (by
            simp [stepCost, strCost, strShare, Demos.Scheme.Semantics.Strings.carVal] at hcap ⊢
            omega)
    · have hcdr := (hwl.pair_parts he.store rfl)
      obtain ⟨p, hpW, -, hp61, -, hcdr⟩ := hcdr
      have hnp : Demos.Scheme.Semantics.isPairVal (s.read ld) = false := by
        cases h : s.read ld <;> simp_all [Demos.Scheme.Semantics.isPairVal]
      have h2 : isPair m.heap (fb m.heap (fa m.heap m.args)) = false := by
        rw [hpW, fb_ref _ hp61, hcdr.isPair]; exact hnp
      simp only [h2, Bool.and_false, Bool.not_false, ite_true]
      have href : Demos.Scheme.Semantics.Strings.equalNext (.pair la ld mu) k s =
          .ret (.bool true) k s := by
        simp only [Demos.Scheme.Semantics.Strings.equalNext]
        cases h : s.read ld <;> first | rfl | exact absurd ⟨_, _, _, h⟩ hq
      rw [href]
      exact Str.retBool hk he hw true
  · have h1 : isPair m.heap (fa m.heap m.args) = false := by
      rw [hwl.isPair]
      cases wl <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hp
    simp only [h1, Bool.false_and, Bool.not_false, ite_true]
    have href : Demos.Scheme.Semantics.Strings.equalNext wl k s = .ret (.bool true) k s := by
      unfold Demos.Scheme.Semantics.Strings.equalNext
      cases wl <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hp
    rw [href]
    exact Str.retBool hk he hw true

/-- One comparison of `member`, or of `assoc` when `assoc` holds, with the arguments `wl`, `p`,
and `x`, for every value `p`. -/
theorem memberNext_sim (assoc : Bool) {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap}
    {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {x p wl : Val}
    {k : List Frame} {s : State} (hT : T.Stable) (hw : WorldRep src m w)
    (ha : ArgList φ m.heap m.top.toNat T m.args [wl, p, x])
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (he : EvalOk φ T m s)
    (hcost : 32 + 2 * vecLength (Demos.Scheme.Semantics.Strings.carVal s wl) ≤ stepCost strCost c) :
    StepEndIO strCost T src φ m (memberStep m assoc) c w
      (Demos.Scheme.Semantics.Strings.memberNext assoc x p wl k s, w) := by
  obtain ⟨hX, hP, hWL⟩ := Str.args3 ha
  have hm := he.inv
  have hcode : (Prim.strings (if assoc then .assocNext else .memberNext),
      (if assoc then S_ASSOCNEXT else S_MEMBERNEXT)) ∈ unnamedCodes := by
    cases assoc <;> decide
  have hQ := cdrVal_rep he.store hP
  unfold memberStep
  dsimp only
  generalize (if isPair m.heap (fa m.heap (fb m.heap m.args)) then
    fb m.heap (fa m.heap (fb m.heap m.args)) else UNDEF) = Q at hQ ⊢
  by_cases hwp : ∃ la ld mu, wl = .pair la ld mu
  · obtain ⟨la, ld, mu, rfl⟩ := hwp
    simp only [Demos.Scheme.Semantics.Strings.memberNext]
    by_cases hq2 : ∃ lb lr mu2, s.read ld = .pair lb lr mu2
    · obtain ⟨lb, lr, mu2, hld⟩ := hq2
      obtain ⟨h1, h2, hva, hvb, hvr⟩ := pending_words he hWL hld
      simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, hld]
      have spec := equalChildren_spec hT he hva hvb hvr (compare_chars he hva hvb)
      generalize Strings.equalChildren m (fa m.heap (fa m.heap m.args))
        (fa m.heap (fb m.heap (fa m.heap m.args))) (fb m.heap (fb m.heap (fa m.heap m.args))) = r
        at spec ⊢
      generalize Demos.Scheme.Semantics.Strings.equalChildren s (s.read la) (s.read lb) = E
        at spec ⊢
      obtain ⟨M, ok⟩ := r
      cases E with
      | none =>
        obtain ⟨rfl, v, rfl⟩ := spec
        simp only [Bool.false_eq_true, ite_false]
        rw [show isPair m.heap Q =
          Demos.Scheme.Semantics.isPairVal (Demos.Scheme.Semantics.Strings.cdrVal s p)
          from hQ.isPair]
        cases hqp : Demos.Scheme.Semantics.isPairVal (Demos.Scheme.Semantics.Strings.cdrVal s p)
        · simp only [Bool.false_eq_true, ite_false]
          exact Str.retBool hk he hw false
        · simp only [ite_true]
          have hQa : ValRep φ m.heap m.top.toNat T (fa m.heap Q)
              (Demos.Scheme.Semantics.Strings.carVal s
                (Demos.Scheme.Semantics.Strings.cdrVal s p)) := by
            have h := carVal_rep he.store hQ
            rwa [ite_eq_left (hQ.isPair.trans hqp)] at h
          have hK : ValRep φ m.heap m.top.toNat T
              (if assoc then
                  (if isPair m.heap (fa m.heap Q) then fa m.heap (fa m.heap Q) else UNDEF)
                else fa m.heap Q)
              (Demos.Scheme.Semantics.Strings.memberKey assoc s
                (Demos.Scheme.Semantics.Strings.cdrVal s p)) := by
            unfold Demos.Scheme.Semantics.Strings.memberKey
            cases assoc
            · simp only [Bool.false_eq_true, ite_false]; exact hQa
            · simp only [ite_true]; exact carVal_rep he.store hQa
          exact memberCall (m := { m with val := v }) hcode hT hw
            (he.congr rfl rfl rfl rfl rfl rfl rfl rfl) hk hQ hX hK (by omega)
      | some xs =>
        obtain ⟨rfl, ⟨φ1, hg, hx, hk1, htop, he1, hv1⟩ | ⟨hsp, hcap⟩⟩ := spec
        · simp only [ite_true]
          refine callNext_end hcode hT hw hg hx he.links (by rw [hk1]; exact hx.kontG hT hg hk) he1
            [fa m.heap (fb m.heap (fb m.heap m.args)), fa m.heap (fb m.heap m.args), M.val]
            [x, p, (s.listTail xs (s.read lr)).1] rfl (by simp) (by simp)
            (fun j hj => ?_) ?_
          · match j, hj with
            | 0, _ => exact hx.valG hT hg hX
            | 1, _ => exact hx.valG hT hg hP
            | 2, _ => exact hv1
          · simp [Demos.Scheme.Semantics.Strings.carVal] at htop hcost
            simp only [List.length_cons, List.length_nil]
            omega
        · simp only [ite_true]
          exact ((hsp.pushPairs _ _).callNext _ _).stepEndIO (by
            simp [Demos.Scheme.Semantics.Strings.carVal] at hcap hcost
            omega)
    · obtain ⟨q, hpW, -, hq61, -, hcdr⟩ := hWL.pair_parts he.store rfl
      have hnp : Demos.Scheme.Semantics.isPairVal (s.read ld) = false := by
        cases h : s.read ld <;> simp_all [Demos.Scheme.Semantics.isPairVal]
      have h1 : isPair m.heap (fa m.heap m.args) = true := by rw [hWL.isPair]; rfl
      have h2 : isPair m.heap (fb m.heap (fa m.heap m.args)) = false := by
        rw [hpW, fb_ref _ hq61, hcdr.isPair]; exact hnp
      simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      cases h : s.read ld
      all_goals first | exact Str.retBool hk he hw false | exact absurd ⟨_, _, _, h⟩ hq2
  · have h1 : isPair m.heap (fa m.heap m.args) = false := by
      rw [hWL.isPair]
      cases wl <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hwp
    simp only [h1, Bool.not_false, ite_true]
    have hret : Demos.Scheme.Semantics.Strings.memberNext assoc x p wl k s =
        .ret (if assoc then Demos.Scheme.Semantics.Strings.carVal s p else p) k s := by
      unfold Demos.Scheme.Semantics.Strings.memberNext
      cases wl <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hwp
    rw [hret]
    cases assoc
    · simp only [Bool.false_eq_true, ite_false]
      exact Str.ret hk he hP hw
    · simp only [ite_true]
      exact Str.ret hk he (carVal_rep he.store hP) hw

/-- `memberNext`: one comparison of `member` (§6.3). -/
theorem str_memberNext : StrSim .memberNext := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨x, p, wl, rfl⟩ := Str.three rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  show StepEndIO _ _ _ _ _ (Strings.memberNext m false) _ _
    (Demos.Scheme.Semantics.Strings.memberNext false x p wl k s, w)
  rw [memberNext_eq]
  exact memberNext_sim false hT hw ha hk he (by simp [stepCost, strCost, strShare])

/-- `assocNext`: one comparison of `assoc` (§6.3). -/
theorem str_assocNext : StrSim .assocNext := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨x, p, wl, rfl⟩ := Str.three rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  show StepEndIO _ _ _ _ _ (Strings.memberNext m true) _ _
    (Demos.Scheme.Semantics.Strings.memberNext true x p wl k s, w)
  rw [memberNext_eq]
  exact memberNext_sim true hT hw ha hk he (by simp [stepCost, strCost, strShare])

end Demos.Scheme.Refinement
