module

public import Demos.Scheme.Refinement.StrText

@[expose] public section

/-! The procedures of strings that build a fresh list or a fresh string (§6.7): `StrSim` for
`string->list`, `list->string`, `string`, `make-string`, `substring`, and `string-append`.

`string->list` allocates a fresh mutable pair for each character from the first and links each
pair to the next with `setB` (`stringToList_spec`).  The reference's `State.list` allocates two
locations for each pair from the last element, and the map `fwdMap` places the car and the cdr of
element `j` on the fields of the pair at slot `m.top + j` (`EvalOk.ofForward`).

The other procedures allocate a fresh mutable string with `newString` and then write its bytes:
`list->string` and `string` with `fillFromList` from a chain of pairs whose cars are characters
(`fillEnd`), after `charListCount` checks the list (`charList`, `charListCount_chain`), and
`string` after `reverseList` copies its arguments, whose list holds the last first, in their
order; `make-string` with the fill byte of `newString` (`makeEnd`); `substring` with one
`copyBytes` (`copyEnd`); and `string-append` with one `copyBytes` for each argument, the last
first, after a loop that tests the arguments and adds their lengths (`sum_spec`, `copies_spec`).
`EvalOk.freshString` of `StrText.lean` relates the fresh string to the reference's
`Strings.newString` (`freshEnd`).  A string of `2 ^ 32` bytes or more runs out of space in
`newString` before any allocation (`newString_big`).  After a failed allocation the machine
continues with writes into the arena, which out of space leaves free, and keeps its status and the
registers of `EvalRegs` (`Stays`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

namespace StrBuilds

/-! ## Out of space -/

/-- `M'` keeps the status of `M` and the registers of `EvalRegs`, as every step after a failed
allocation does. -/
def Stays (M M' : Machine) : Prop := M'.status = M.status ∧ EvalRegs M M'

theorem Stays.refl (M : Machine) : Stays M M := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Stays.trans {M₁ M₂ M₃ : Machine} (h₁ : Stays M₁ M₂) (h₂ : Stays M₂ M₃) : Stays M₁ M₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem evalRegs_trans {M₁ M₂ M₃ : Machine} (h₁ : EvalRegs M₁ M₂) (h₂ : EvalRegs M₂ M₃) :
    EvalRegs M₁ M₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem Stays.heap (M : Machine) (H : Array Slot) : Stays M { M with heap := H } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem allocSlot_stays {M : Machine} (h : M.status ≠ 0) (kind a b c d : UInt64) :
    Stays M (allocSlot M kind a b c d) := by
  unfold allocSlot
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [fail_of_status h]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `newString` after a failed allocation keeps the status and the registers. -/
theorem newString_stays {M : Machine} (h : M.status ≠ 0) (n b flag : UInt64) :
    Stays M (Strings.newString M n b flag) := by
  rw [newString_eq]
  split
  · rw [fail_of_status h]; exact Stays.refl M
  · have hfin := LeanExe.Dialect.loop_induction (n := (n + 23) / 24) (init := (M, NONE))
      (f := strStep n b flag ((n + 23) / 24)) (fun _ st => Stays M st.1) (Stays.refl M)
      (fun j st _ hP => hP.trans (allocSlot_stays (by rw [hP.1]; exact h) _ _ _ _ _))
    exact hfin.trans (allocSlot_stays (by rw [hfin.1]; exact h) _ _ _ _ _)

/-- `fillFromList` writes the arena alone. -/
theorem fillFromList_heap (M : Machine) (s l : UInt64) :
    ∃ H, Strings.fillFromList M s l = { M with heap := H } := by
  rw [fillFromList_eq]
  obtain ⟨H, hH⟩ := LeanExe.Dialect.loop_induction (n := fa M.heap s)
    (init := (M, l, fb M.heap s, (0 : UInt64))) (f := fun _ st => fillStep st)
    (fun _ st => ∃ H, st.1 = { M with heap := H }) ⟨M.heap, rfl⟩ (fun j st _ hP => by
      obtain ⟨H, hH⟩ := hP
      show ∃ H', Strings.setChunkByte st.1 _ _ _ = _
      rw [hH]; exact ⟨_, rfl⟩)
  exact ⟨H, hH⟩

/-- `copyBytes` writes the arena alone. -/
theorem copyBytes_heap (M : Machine) (src p0 dst q0 count : UInt64) :
    ∃ H, Strings.copyBytes M src p0 dst q0 count = { M with heap := H } := by
  rw [copyBytes_eq]
  obtain ⟨H, hH⟩ := LeanExe.Dialect.loop_induction (n := count)
    (init := (M, Strings.chunkAt M.heap src p0, p0 % 24, Strings.chunkAt M.heap dst q0, q0 % 24))
    (f := fun _ st => copyStep st)
    (fun _ st => ∃ H, st.1 = { M with heap := H }) ⟨M.heap, rfl⟩ (fun j st _ hP => by
      obtain ⟨H, hH⟩ := hP
      show ∃ H', Strings.setChunkByte st.1 _ _ _ = _
      rw [hH]; exact ⟨_, rfl⟩)
  exact ⟨H, hH⟩

/-- A call that runs out of space, with the registers of `EvalRegs`, when the arena lacks the
rule's cost in free slots. -/
theorem space {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (hst : m'.status = S_SPACE)
    (hr : EvalRegs m m') (hcap : m.cap.toNat < m.top.toNat + stepCost pc c) :
    StepEndIO pc T src φ m m' c w r := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have h4' := h4
  simp only [consoleRegs, Prod.mk.injEq] at h4'
  obtain ⟨hoc, hout, -, hmark, -⟩ := h4'
  exact ⟨⟨h1, h2, h3, hoc⟩, Or.inl ⟨hst, hmark, fun i _ => by rw [hout], Or.inl hcap⟩⟩

/-! ## Fresh lists in the order of their elements -/

/-- Fresh mutable pairs at the `n` slots from `m.top` extend the arena. -/
theorem Ext.ofPairs {m : Machine} (hm : Inv m) (hl : m.status = 0) {H : Array Slot} {n : Nat}
    (hsz : H.size = m.heap.size) (hcap : n = 0 ∨ m.top.toNat + n ≤ m.cap.toNat)
    (hag : ∀ i < m.top.toNat, H[i]! = m.heap[i]!)
    (hk : ∀ j < n, (H[m.top.toNat + j]!).kind = PAIRM) (V : UInt64) :
    Ext m { m with heap := H, top := UInt64.ofNat (m.top.toNat + n), val := V } := by
  have hc := hm.cap_le
  have htl := hm.top_le
  have htp := hm.top_pos
  have hT : (UInt64.ofNat (m.top.toNat + n)).toNat = m.top.toNat + n :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; rcases hcap with h | h <;> omega)
  have hpl : ∀ i, m.top.toNat ≤ i → i < m.top.toNat + n → Plain (kindByte (H[i]!).kind) := by
    intro i h1 h2
    rw [show i = m.top.toNat + (i - m.top.toNat) by omega, hk _ (by omega)]
    show Plain (kindByte PAIRM); decide
  refine ⟨⟨by show H.size = _; rw [hsz, hm.size], hc, by show 1 ≤ _; rw [hT]; omega,
      by show _ ≤ max m.cap.toNat 1; rw [hT]; rcases hcap with h | h <;> omega,
      hm.out_size, hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩, hl,
    by show _ ≤ _; rw [hT]; omega, hag, fun i h1 h2 => (hpl i h1 (by rw [hT] at h2; exact h2)).1,
    ⟨rfl, rfl, rfl, rfl⟩, rfl,
    fun hlk => hlk.keep (keep_of_agree (fun _ => none) hag) (by show _ ≤ _; rw [hT]; omega)
      fun i c h1 h2 => LinksTo.of_plain (hpl i h1 (by rw [hT] at h2; exact h2))⟩

/-- The reference's fresh list of `vs` before `tv`: two locations for each value from the store's
end, the last value's first, so the car of value `j` is at `L + 2 (n - 1 - j)` and its cdr after
it. -/
theorem listTail_spec (s : State) (tv : Val) : ∀ vs : List Val,
    (s.listTail vs tv).2.store.length = s.store.length + 2 * vs.length ∧
    s.store <+: (s.listTail vs tv).2.store ∧ (s.listTail vs tv).2.globals = s.globals ∧
    (s.listTail vs tv).1 = (if vs.length = 0 then tv else
      .pair (s.store.length + 2 * (vs.length - 1)) (s.store.length + 2 * (vs.length - 1) + 1)
        true) ∧
    ∀ j < vs.length,
      (s.listTail vs tv).2.read (s.store.length + 2 * (vs.length - 1 - j)) = vs[j]! ∧
      (s.listTail vs tv).2.read (s.store.length + 2 * (vs.length - 1 - j) + 1) =
        (if j + 1 < vs.length then .pair (s.store.length + 2 * (vs.length - 2 - j))
          (s.store.length + 2 * (vs.length - 2 - j) + 1) true else tv)
  | [] => ⟨rfl, List.prefix_refl _, rfl, rfl, fun j hj => absurd hj (by simp)⟩
  | v :: vs => by
    obtain ⟨hlen, hpre, hglob, hhead, hread⟩ := listTail_spec s tv vs
    rw [listTail_cons]
    generalize s.listTail vs tv = r at hlen hpre hglob hhead hread
    obtain ⟨rv, rs⟩ := r
    simp only at hlen hpre hglob hhead hread
    have hst : (rs.cons v rv true).2.store = rs.store ++ [v] ++ [rv] := rfl
    have hv : (rs.cons v rv true).1 = .pair rs.store.length (rs.store.length + 1) true := by
      simp [State.cons, State.alloc]
    have hrd : ∀ l, l < rs.store.length → (rs.cons v rv true).2.read l = rs.read l :=
      fun l hl => State.read_prefix
        (by rw [hst, List.append_assoc]; exact List.prefix_append _ _) hl
    have hr0 : (rs.cons v rv true).2.read rs.store.length = v := by
      show (rs.store ++ [v] ++ [rv]).getD rs.store.length .undefined = v; simp
    have hr1 : (rs.cons v rv true).2.read (rs.store.length + 1) = rv := by
      show (rs.store ++ [v] ++ [rv]).getD (rs.store.length + 1) .undefined = rv; simp
    simp only [List.length_cons]
    refine ⟨by rw [hst]; simp [hlen]; omega, ?_, hglob, ?_, fun j hj => ?_⟩
    · rw [hst, List.append_assoc]; exact hpre.trans (List.prefix_append _ _)
    · rw [hv, ite_eq_right (by omega), hlen]; congr 1
    · cases j with
      | zero =>
        rw [show s.store.length + 2 * (vs.length + 1 - 1 - 0) = rs.store.length by omega, hr0, hr1,
          hhead]
        refine ⟨rfl, ?_⟩
        by_cases h0 : vs.length = 0
        · rw [ite_eq_left h0, ite_eq_right (by omega)]
        · rw [ite_eq_right h0, ite_eq_left (by omega)]; congr 1
      | succ j =>
        have hj' : j < vs.length := by omega
        obtain ⟨h1, h2⟩ := hread j hj'
        rw [show s.store.length + 2 * (vs.length + 1 - 1 - (j + 1)) =
            s.store.length + 2 * (vs.length - 1 - j) by omega,
          show s.store.length + 2 * (vs.length + 1 - 2 - (j + 1)) =
            s.store.length + 2 * (vs.length - 2 - j) by omega,
          hrd _ (by omega), hrd _ (by omega), h1, h2]
        refine ⟨by simp, ?_⟩
        by_cases hlt : j + 1 < vs.length
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- The map after the reference's fresh list of `n` values whose locations start at `L`, placed on
fresh pairs from slot `t` in the order of the list: the car and the cdr of value `j`, at `L + 2
(n - 1 - j)` and the location after it, on the fields `a` and `b` of slot `t + j`. -/
def fwdMap (φ : LocMap) (L t n : Nat) : LocMap := fun (l : Nat) =>
  if L ≤ l ∧ l < L + 2 * n then some (.field (t + (n - 1 - (l - L) / 2)) ⟨(l - L) % 2, by omega⟩)
  else φ l

/-- Fresh mutable pairs at the slots from `m.top`, each linked by field `b` to the next and the
last to `acc`, whose cars represent `vs`: the reference's fresh list `s.listTail vs tv`, whose
locations are the pairs' fields under `fwdMap`. -/
theorem EvalOk.ofForward {φ : LocMap} {T : TopRel} {m M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m M) {vs : List Val} {acc : UInt64} {tv : Val}
    (htop : M.top.toNat = m.top.toNat + vs.length)
    (hacc : ValRep φ m.heap m.top.toNat T acc tv) {w : Nat → UInt64}
    (hslot : ∀ j < vs.length, (M.heap[m.top.toNat + j]!).kind = PAIRM ∧
      (M.heap[m.top.toNat + j]!).a = w j ∧
      (M.heap[m.top.toNat + j]!).b = if j + 1 < vs.length then ref (m.top.toNat + j + 1) else acc)
    (hv : ∀ j < vs.length, ValRep φ m.heap m.top.toNat T (w j) vs[j]!) :
    Grows φ (fwdMap φ s.store.length m.top.toNat vs.length) m.heap m.top.toNat ∧
    EvalOk (fwdMap φ s.store.length m.top.toNat vs.length) T M (s.listTail vs tv).2 ∧
    ValRep (fwdMap φ s.store.length m.top.toNat vs.length) M.heap M.top.toNat T
      (if vs.length = 0 then acc else ref m.top.toNat) (s.listTail vs tv).1 := by
  obtain ⟨L, hL⟩ : ∃ L, L = s.store.length := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = vs.length := ⟨_, rfl⟩
  rw [← hL, ← ht, ← hn]
  rw [← ht] at hacc hslot hv htop
  rw [← hn] at hslot hv htop
  obtain ⟨hlen, hpre, hglob, hhead, hread⟩ := listTail_spec s tv vs
  rw [← hL, ← hn] at hlen hhead hread
  have h24 : t + n ≤ 2 ^ 24 := by have := hx.inv.top_le; have := hx.inv.cap_le; omega
  have htp : 1 ≤ t := by have := he.inv.top_pos; omega
  have hnone : ∀ l : Nat, L ≤ l → φ l = none := fun l hl =>
    he.store.none_of_ge (show s.store.length ≤ l by omega)
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = fwdMap φ L t n := ⟨_, rfl⟩
  rw [← hφ']
  have hin : ∀ l : Nat, L ≤ l → l < L + 2 * n →
      φ' l = some (.field (t + (n - 1 - (l - L) / 2)) ⟨(l - L) % 2, by omega⟩) := fun l h1 h2 => by
    rw [hφ']; unfold fwdMap; rw [ite_eq_left ⟨h1, h2⟩]
  have hout : ∀ l : Nat, ¬ (L ≤ l ∧ l < L + 2 * n) → φ' l = φ l := fun l h => by
    rw [hφ']; unfold fwdMap; rw [ite_eq_right h]
  have hcar : ∀ j < n, φ' (L + 2 * (n - 1 - j)) = some (.field (t + j) 0) := fun j hj => by
    rw [hin _ (by omega) (by omega)]
    congr 2
    · omega
    · exact Fin.ext (by show (L + 2 * (n - 1 - j) - L) % 2 = 0; omega)
  have hcdr : ∀ j < n, φ' (L + 2 * (n - 1 - j) + 1) = some (.field (t + j) 1) := fun j hj => by
    rw [hin _ (by omega) (by omega)]
    congr 2
    · omega
    · exact Fin.ext (by show (L + 2 * (n - 1 - j) + 1 - L) % 2 = 1; omega)
  have hnew : ∀ (l : Nat) p, φ' l = some p → φ l = none → L ≤ l ∧ l < L + 2 * n ∧
      p = .field (t + (n - 1 - (l - L) / 2)) ⟨(l - L) % 2, by omega⟩ := by
    intro l p e e'
    by_cases hr : L ≤ l ∧ l < L + 2 * n
    · rw [hin l hr.1 hr.2] at e; exact ⟨hr.1, hr.2, (Option.some.inj e).symm⟩
    · rw [hout l hr, e'] at e; cases e
  have hsub : φ.Sub φ' := fun l p e => by
    rw [hout l (fun h => by rw [hnone l h.1] at e; cases e)]; exact e
  have hmap : MapOk φ' (t + n) := by
    refine he.map.extend hsub (fun (l : Nat) p e e' => ?_) (fun (l l' : Nat) p e1 e2 n1 n2 => ?_)
      (by rw [← ht]; omega)
    · obtain ⟨h1, h2, rfl⟩ := hnew l p e e'
      exact ⟨_, _, rfl, by rw [← ht]; omega, by omega⟩
    · obtain ⟨h1, h2, rfl⟩ := hnew l _ e1 n1
      obtain ⟨h1', h2', e3⟩ := hnew l' _ e2 n2
      simp only [Place.field.injEq, Fin.mk.injEq] at e3
      show @Eq Nat l l'
      omega
  have hg : Grows φ φ' m.heap t := ⟨hsub, fun l p e e' i hi => by
    obtain ⟨_, _, rfl⟩ := hnew l p e e'
    cases hi; exact Or.inl (by omega)⟩
  have hgt : Grows φ φ' m.heap m.top.toNat := by rw [← ht]; exact hg
  have hlift : ∀ {u : UInt64} {v : Val}, ValRep φ m.heap t T u v →
      ValRep φ' M.heap M.top.toNat T u v := fun hu => Ext.valG hT hx hgt (by rw [← ht]; exact hu)
  have hpair : ∀ j < n, ValRep φ' M.heap M.top.toNat T (ref (t + j))
      (.pair (L + 2 * (n - 1 - j)) (L + 2 * (n - 1 - j) + 1) true) := fun j hj =>
    .pair (i := t + j) (n := 0) ⟨rfl, by omega, by omega, by omega⟩
      (by rw [(hslot j hj).1]; rfl) (hcar j hj) (hcdr j hj)
  refine ⟨hg, ?_, ?_⟩
  · refine he.grow hT hx hgt (by rw [htop]; exact hmap) hpre hglob ?_ ?_
    · intro (l : Nat) p e e'
      obtain ⟨h1, h2, rfl⟩ := hnew l p e e'
      refine ⟨by rw [hlen]; omega, ?_, fun i hi => by cases hi; omega⟩
      obtain ⟨j, hj, hlj⟩ : ∃ j, j < n ∧ (l - L) / 2 = n - 1 - j :=
        ⟨n - 1 - (l - L) / 2, by omega, by omega⟩
      have hs : t + (n - 1 - (l - L) / 2) = t + j := by omega
      obtain ⟨hk, ha, hb⟩ := hslot j hj
      obtain ⟨hr0, hr1⟩ := hread j hj
      by_cases hpar : (l - L) % 2 = 0
      · have hf : (⟨(l - L) % 2, by omega⟩ : Fin 4) = 0 := Fin.ext (by show (l - L) % 2 = 0; omega)
        have hl : l = L + 2 * (n - 1 - j) := by omega
        rw [hf, hs]
        show ValRep φ' M.heap M.top.toNat T (M.heap[t + j]!).a _
        rw [ha, hl, hr0]; exact hlift (hv j hj)
      · have hf : (⟨(l - L) % 2, by omega⟩ : Fin 4) = 1 := Fin.ext (by show (l - L) % 2 = 1; omega)
        have hl : l = L + 2 * (n - 1 - j) + 1 := by omega
        rw [hf, hs]
        show ValRep φ' M.heap M.top.toNat T (M.heap[t + j]!).b _
        rw [hb, hl, hr1]
        by_cases hlt : j + 1 < n
        · rw [ite_eq_left hlt, ite_eq_left hlt, show n - 2 - j = n - 1 - (j + 1) by omega]
          exact hpair (j + 1) hlt
        · rw [ite_eq_right hlt, ite_eq_right hlt]; exact hlift hacc
    · intro (l : Nat) hl hn'
      rw [hout l (by omega)]; exact hn'
  · rw [hhead]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hlift hacc
    · rw [ite_eq_right h0, ite_eq_right h0]
      have := hpair 0 (by omega)
      rw [Nat.add_zero, show n - 1 - 0 = n - 1 by omega] at this
      exact this

/-! ## Loop of `stringToList` -/

/-- One step of the loop of `stringToList`. -/
def listStep (st : Machine × UInt64 × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 × UInt64 :=
  let h := st.1.heap
  let b := Strings.chunkByte h st.2.1 st.2.2.1
  let next := Strings.nextChunk h st.2.1 st.2.2.1
  let last := st.2.2.2.2
  let first := st.2.2.2.1
  let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| MUTABLE) (mkChar b) NILV 0 0
  let p := m.val
  let m := if last == NONE then m else setB m last p
  (m, next, Strings.nextOffset st.2.2.1, if last == NONE then p else first, p)

theorem stringToList_eq (m : Machine) (s : UInt64) :
    Strings.stringToList m s =
      { (LeanExe.loop (fa m.heap s) (m, fb m.heap s, (0 : UInt64), NILV, NONE)
          fun _ st => listStep st).1 with
        val := (LeanExe.loop (fa m.heap s) (m, fb m.heap s, (0 : UInt64), NILV, NONE)
          fun _ st => listStep st).2.2.2.1 } := rfl

theorem listStep_of {M A : Machine} {c o f la : UInt64}
    (hA : allocSlot M PAIRM (mkChar (Strings.chunkByte M.heap c o)) NILV 0 0 = A) :
    listStep (M, c, o, f, la) =
      (if la == NONE then A else setB A la A.val, Strings.nextChunk M.heap c o,
        Strings.nextOffset o, if la == NONE then A.val else f, A.val) := by
  rw [← hA]; rfl

theorem ref_ne_NONE {i : Nat} (h1 : 1 ≤ i) (h2 : i < 2 ^ 61) : (ref i == NONE) = false := by
  rw [beq_eq_false_iff_ne, show NONE = ref 0 from rfl]
  intro e; have := (ref_inj h2 (by omega)).mp e; omega

theorem ite_setB (B : Machine) (b : Bool) (v w : UInt64) :
    Stays B (if b then B else setB B v w) ∧ (if b then B else setB B v w).top = B.top ∧
      (if b then B else setB B v w).cap = B.cap ∧
      (if b then B else setB B v w).free = B.free := by
  cases b
  · exact ⟨Stays.heap B _, rfl, rfl, rfl⟩
  · exact ⟨Stays.refl B, rfl, rfl, rfl⟩

/-- `stringToList` of a string of the bytes `bs` whose chunks lie below the allocation index: fresh
mutable pairs from `m.top` that hold the characters in order, each linked to the next and the last
to `()`, or out of space when the arena lacks a slot for each byte. -/
theorem stringToList_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {x : UInt64}
    {cs : List Nat} {bs : List UInt8} (hr : StrRead m.heap x cs bs)
    (hcs : ∀ c ∈ cs, c < m.top.toNat) :
    ((bs.length = 0 ∨ m.top.toNat + bs.length ≤ m.cap.toNat) ∧ ∃ H,
      Strings.stringToList m x =
        { m with
          heap := H, top := UInt64.ofNat (m.top.toNat + bs.length),
          val := if bs.length = 0 then NILV else ref m.top.toNat } ∧
      H.size = m.heap.size ∧ (∀ i < m.top.toNat, H[i]! = m.heap[i]!) ∧
      ∀ j < bs.length, H[m.top.toNat + j]! = ⟨PAIRM, charWord bs[j]!,
        if j + 1 < bs.length then ref (m.top.toNat + j + 1) else NILV, 0, 0⟩) ∨
    (m.cap.toNat < m.top.toNat + bs.length ∧ (Strings.stringToList m x).status = S_SPACE ∧
      EvalRegs m (Strings.stringToList m x)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = bs.length := ⟨_, rfl⟩
  rw [← ht, ← hn]
  have hn32 : n < 2 ^ 32 := by rw [hn]; exact hr.lt
  have hfit : n ≤ 24 * cs.length := by rw [hn]; exact hr.fits
  have hcap := hm.cap_le
  have hsize := hm.size
  have htl := hm.top_le
  have htp := hm.top_pos
  let sl : Nat → Nat → Slot := fun k j =>
    ⟨PAIRM, charWord bs[j]!, if j + 1 < k then ref (t + j + 1) else NILV, 0, 0⟩
  let I : Nat → Machine × UInt64 × UInt64 × UInt64 × UInt64 → Prop := fun k st =>
    (∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + k ∧
      H.size = m.heap.size ∧ (∀ i < t, H[i]! = m.heap[i]!) ∧ (∀ j < k, H[t + j]! = sl k j) ∧
      (k = 0 ∨ t + k ≤ m.cap.toNat) ∧ st.2.2.2.1 = (if k = 0 then NILV else ref t) ∧
      st.2.2.2.2 = (if k = 0 then NONE else ref (t + k - 1)) ∧
      (k < 24 * cs.length → (st.2.1, st.2.2.1) = cursorAt cs k)) ∨
    (st.1.status = S_SPACE ∧ ¬ st.1.top < st.1.cap ∧ st.1.free = NONE ∧ EvalRegs m st.1 ∧
      m.cap.toNat < t + n)
  have h0 : I 0 (m, fb m.heap x, (0 : UInt64), NILV, NONE) :=
    Or.inl ⟨m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
      fun j hj => absurd hj (by omega), Or.inl rfl, rfl, rfl, fun h => by
        show (fb m.heap x, (0 : UInt64)) = (ref cs[0 / 24]!, UInt64.ofNat (0 % 24))
        rw [hr.first (by omega)]; rfl⟩
  have hs : ∀ k st, k < (fa m.heap x).toNat → I k st → I (k + 1) (listStep st) := by
    rintro k ⟨M, c, o, f, la⟩ hk hI
    rw [hr.len, toNat_ofNat32 hr.lt, ← hn] at hk
    rcases hI with ⟨H, T, V, hM, hT, hHs, hag, hq, hck, hf, hla, hcur⟩ |
      ⟨hst, hfull, hfr, hreg, hlt⟩
    · simp only at hM hf hla hcur
      subst hM hf hla
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hcur (by omega))
      subst e1 e2
      have hag' : ∀ y ∈ cs, H[y]! = m.heap[y]! := fun y hy => hag y (by rw [ht]; exact hcs y hy)
      have hcl : ChunkChain H cs := hr.chain.congr fun y hy => by rw [hag' y hy]
      have hkc : k / 24 < cs.length := by omega
      have hmem : cs[k / 24]! ∈ cs := by rw [getElem!_pos cs _ hkc]; exact List.getElem_mem _
      have hbyte : Strings.chunkByte H (ref cs[k / 24]!) (UInt64.ofNat (k % 24)) =
          (bs[k]!).toUInt64 := by
        rw [chunkByte_ref H (by have := hcl.get_lt hkc; omega) (by omega)]
        have := hr.bytes k (by omega)
        unfold chunkByte at this ⊢
        rw [hag' _ hmem]; exact this
      have hnx : k + 1 < 24 * cs.length →
          (Strings.nextChunk H (ref cs[k / 24]!) (UInt64.ofNat (k % 24)),
            Strings.nextOffset (UInt64.ofNat (k % 24))) = cursorAt cs (k + 1) := fun h1 => by
        obtain ⟨n1, n2⟩ := cursor_next hcl h1; unfold cursorAt; rw [n1, n2]
      obtain ⟨A, hA⟩ : ∃ A, allocSlot { m with heap := H, top := T, val := V } PAIRM
          (mkChar (Strings.chunkByte H (ref cs[k / 24]!) (UInt64.ofNat (k % 24)))) NILV 0 0 = A :=
        ⟨_, rfl⟩
      rw [listStep_of hA]
      by_cases hlt : t + k < m.cap.toNat
      · left
        have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := by
          show T < m.cap; rw [UInt64.lt_iff_toNat_lt, hT]; exact hlt
        have hsz : t + k < H.size := by rw [hHs, hsize]; omega
        have hT1 : (T + 1).toNat = t + (k + 1) := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          omega
        have hA' : A =
            { m with
              heap := H.set! (t + k) ⟨PAIRM, charWord bs[k]!, NILV, 0, 0⟩, top := T + 1,
              val := ref (t + k) } := by
          rw [← hA, allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt',
            hbyte]
          show { m with heap := H.set! T.toNat _, top := T + 1, val := mkRef T } = _
          rw [mkRef_eq_ref (by omega), hT]; rfl
        subst hA'
        rcases k with _ | k
        · simp only [beq_self_eq_true, ite_true]
          refine ⟨H.set! t ⟨PAIRM, charWord bs[0]!, NILV, 0, 0⟩, T + 1, ref t, rfl, hT1,
            by simp [hHs],
            fun i hi => by rw [set_get (by omega), ite_eq_right (by omega), hag i hi],
            fun j hj => ?_, Or.inr (by omega), rfl, rfl, fun h1 => hnx h1⟩
          rw [show j = 0 by omega, set_get (by omega), ite_eq_left (by omega)]
          simp only [sl]; rw [ite_eq_right (by omega)]
        · rw [show (if k + 1 = 0 then NONE else ref (t + (k + 1) - 1)) = ref (t + k) from by
              rw [ite_eq_right (by omega)]; congr 1,
            ref_ne_NONE (by omega) (by omega)]
          simp only [Bool.false_eq_true, ite_false]
          have hk1 : t + k < 2 ^ 61 := by omega
          rw [setB_eq _ hk1]
          have hprev : (H.set! (t + (k + 1)) ⟨PAIRM, charWord bs[k + 1]!, NILV, 0, 0⟩)[t + k]! =
              ⟨PAIRM, charWord bs[k]!, NILV, 0, 0⟩ := by
            rw [set_get (by omega), ite_eq_right (by omega), hq k (by omega)]
            show (⟨PAIRM, charWord bs[k]!, if k + 1 < k + 1 then ref (t + k + 1) else NILV, 0, 0⟩ :
              Slot) = _
            rw [ite_eq_right (by omega)]
          refine ⟨(H.set! (t + (k + 1)) ⟨PAIRM, charWord bs[k + 1]!, NILV, 0, 0⟩).set! (t + k)
            ⟨PAIRM, charWord bs[k]!, ref (t + (k + 1)), 0, 0⟩, T + 1, ref (t + (k + 1)), ?_, hT1,
            by simp [hHs], fun i hi => by
              rw [set_get (by simp; omega), ite_eq_right (by omega), set_get (by omega),
                ite_eq_right (by omega), hag i hi],
            fun j hj => ?_, Or.inr (by omega), rfl, by rw [ite_eq_right (by omega)]; congr 1,
            fun h1 => hnx h1⟩
          · simp only [hprev]
          · rw [set_get (by simp; omega)]
            by_cases e1 : t + j = t + k
            · rw [ite_eq_left e1, show j = k by omega]
              show _ = (⟨PAIRM, charWord bs[k]!,
                if k + 1 < k + 1 + 1 then ref (t + k + 1) else NILV, 0, 0⟩ : Slot)
              rw [ite_eq_left (by omega), show t + k + 1 = t + (k + 1) by omega]
            · rw [ite_eq_right e1, set_get (by omega)]
              by_cases e2 : t + j = t + (k + 1)
              · rw [ite_eq_left e2, show j = k + 1 by omega]
                show _ = (⟨PAIRM, charWord bs[k + 1]!, if k + 1 + 1 < k + 1 + 1 then
                  ref (t + (k + 1) + 1) else NILV, 0, 0⟩ : Slot)
                rw [ite_eq_right (by omega)]
              · rw [ite_eq_right e2, hq j (by omega)]
                show (⟨PAIRM, charWord bs[j]!, if j + 1 < k + 1 then ref (t + j + 1) else NILV,
                  0, 0⟩ : Slot) = ⟨PAIRM, charWord bs[j]!,
                  if j + 1 < k + 1 + 1 then ref (t + j + 1) else NILV, 0, 0⟩
                rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · right
        have hge : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := by
          show ¬ T < m.cap; rw [UInt64.lt_iff_toNat_lt, hT]; exact hlt
        have hA' : A =
            { m with
              heap := H, top := T, val := V, status := S_SPACE, detail := 0, mode := DONE } := by
          rw [← hA, allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge,
            fail_of_zero (m := { m with heap := H, top := T, val := V }) hl]
        subst hA'
        obtain ⟨hst, htop, hcp, hfr⟩ := ite_setB
          { m with
            heap := H, top := T, val := V, status := S_SPACE, detail := 0, mode := DONE }
          (_ == NONE) _ _
        refine ⟨by rw [hst.1], by rw [htop, hcp]; exact hge, by rw [hfr]; exact hm.free,
          evalRegs_trans ⟨rfl, rfl, rfl, rfl⟩ hst.2, by omega⟩
    · right
      have hA : allocSlot M PAIRM (mkChar (Strings.chunkByte M.heap c o)) NILV 0 0 = M := by
        rw [allocSlot_full hfr hfull, fail_of_status (by rw [hst]; decide)]
      rw [listStep_of hA]
      obtain ⟨hst', htop, hcp, hfr'⟩ := ite_setB M (la == NONE) la M.val
      exact ⟨by rw [hst'.1, hst], by rw [htop, hcp]; exact hfull, by rw [hfr']; exact hfr,
        evalRegs_trans hreg hst'.2, hlt⟩
  have hfin := LeanExe.Dialect.loop_induction (n := fa m.heap x)
    (init := (m, fb m.heap x, (0 : UInt64), NILV, NONE)) (f := fun _ st => listStep st) I h0
    (fun k st hk hI => hs k st hk hI)
  rw [show (fa m.heap x).toNat = n by rw [hr.len, toNat_ofNat32 hr.lt, ← hn]] at hfin
  rw [stringToList_eq]
  generalize LeanExe.loop (fa m.heap x) (m, fb m.heap x, (0 : UInt64), NILV, NONE)
    (fun _ st => listStep st) = st at hfin ⊢
  rcases hfin with ⟨H, T, V, hM, hT, hHs, hag, hq, hck, hf, _, _⟩ | ⟨hst, _, _, hreg, hlt⟩
  · left
    refine ⟨hck, H, ?_, hHs, hag, fun j hj => hq j hj⟩
    rw [hM, hf, show T = UInt64.ofNat (t + n) by rw [← hT, UInt64.ofNat_toNat]]
  · right
    exact ⟨hlt, hst, evalRegs_trans hreg ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## Ends of a call -/

/-- The end of a call that returns the value `v` at the word `V` from a machine `M` that extends
`m`, with a map that grows by places on fresh slots. -/
theorem retFresh {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ φ' : LocMap} {m M : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {V : UInt64} {v : Val} {k : List Frame} {s' : State} (hT : T.Stable) (hw : WorldRep src m w)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (hx : Ext m M) (hkM : M.k = m.k)
    (hg : Grows φ φ' m.heap m.top.toNat) (he : EvalOk φ' T M s')
    (hv : ValRep φ' M.heap M.top.toNat T V v) (hcost : M.top.toNat ≤ m.top.toNat + stepCost pc c) :
    StepEndIO pc T src φ m { M with val := V, mode := RETURN } c w (.ret v k s', w) :=
  StepEnd.io hw (stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
    ⟨rfl, hv, by show KontRep φ' M.heap M.top.toNat T M.k k; rw [hkM]; exact Ext.kontG hT hx hg hk,
      he.of_regs V RETURN⟩ hcost)

theorem fail_space {m : Machine} (hl : m.status = 0) :
    (fail m S_SPACE 0).status = S_SPACE ∧ EvalRegs m (fail m S_SPACE 0) := by
  rw [fail_of_zero hl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `newString` of `2 ^ 32` bytes or more runs out of space before any allocation. -/
theorem newString_big {m : Machine} (hm : Inv m) (hl : m.status = 0) {n : Nat} (hn : 2 ^ 32 ≤ n)
    (hn' : n < 2 ^ 63) (b flag : UInt64) :
    Strings.newString m (UInt64.ofNat n) b flag = fail m S_SPACE 0 := by
  rw [newString_eq, hm.freeCount_eq]
  have hcl := hm.cap_le
  have hK : ((UInt64.ofNat n + 23) / 24).toNat = (n + 23) / 24 := by
    rw [UInt64.toNat_div, UInt64.toNat_add,
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
    show (n + 23) % 2 ^ 64 / 24 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  by_cases htc : m.top.toNat ≤ m.cap.toNat
  · have hsub : (m.cap - m.top).toNat = m.cap.toNat - m.top.toNat :=
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact htc)
    rw [ite_eq_left (by rw [GE.ge, UInt64.le_iff_toNat_le, hsub, hK]; omega)]
  · have htl := hm.top_le
    have hc0 : m.cap = 0 := UInt64.toNat_inj.mp (by show m.cap.toNat = 0; omega)
    have ht1 : m.top = 1 := UInt64.toNat_inj.mp (by show m.top.toNat = 1; omega)
    have hnge : ¬ ((UInt64.ofNat n + 23) / 24 ≥ m.cap - m.top) := by
      rw [hc0, ht1, GE.ge, UInt64.le_iff_toNat_le, hK]
      show ¬ (18446744073709551615 ≤ (n + 23) / 24)
      omega
    rw [ite_eq_right hnge]
    have hfull : ∀ M : Machine, M.top = m.top → M.cap = m.cap → ¬ M.top < M.cap := by
      intro M h1 h2; rw [h1, h2, hc0, UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_zero _
    have hf1 : (fail m S_SPACE 0).top = m.top ∧ (fail m S_SPACE 0).cap = m.cap := by
      rw [fail_of_zero hl]; exact ⟨rfl, rfl⟩
    have hfs : (fail m S_SPACE 0).status ≠ 0 := by
      rw [fail_of_zero hl]; show S_SPACE ≠ 0; decide
    have hstep : ∀ M : Machine, (M = m ∨ M = fail m S_SPACE 0) → ∀ kind a b c d : UInt64,
        allocSlot M kind a b c d = fail m S_SPACE 0 := by
      rintro M (rfl | rfl) kind a b c d
      · rw [allocSlot_full hm.free (hfull M rfl rfl)]
      · rw [allocSlot_full (m := fail m S_SPACE 0) (by rw [fail_of_zero hl]; exact hm.free)
          (hfull _ hf1.1 hf1.2), fail_of_status hfs]
    have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat n + 23) / 24)
      (init := (m, NONE)) (f := strStep (UInt64.ofNat n) b flag ((UInt64.ofNat n + 23) / 24))
      (fun _ st => st.1 = m ∨ st.1 = fail m S_SPACE 0) (Or.inl rfl)
      (fun j st _ hP => Or.inr (hstep st.1 hP _ _ _ _ _))
    exact hstep _ hfin _ _ _ _ _

/-- The end of a call that returns a fresh mutable string of the bytes `bs`, which `newString`
allocated from `m1` and later writes filled: the reference's `Strings.newString`. -/
theorem freshEnd {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m1 M : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {k : List Frame} {s : State} (hT : T.Stable) (hw : WorldRep src m w)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (hx1 : Ext m m1) (hk1 : m1.k = m.k)
    (he1 : EvalOk φ T m1 s) {bs : List UInt8} {n : Nat} (hlen : bs.length = n) (hn : n < 2 ^ 32)
    (hasc : ∀ c ∈ bs, c < 128) (hx : Ext m1 M) (hkM : M.k = m1.k)
    (htop : M.top.toNat = m1.top.toNat + (n + 23) / 24 + 1)
    (hf : FreshStr M.heap m1.top.toNat ((n + 23) / 24) n true)
    (hb : ChunkChars M.heap (freshSlots m1.top.toNat ((n + 23) / 24)) bs)
    (hcost : M.top.toNat ≤ m.top.toNat + stepCost pc c) :
    StepEndIO pc T src φ m
      { M with val := ref (m1.top.toNat + (n + 23) / 24), mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s bs true).1 k
        (Demos.Scheme.Semantics.Strings.newString s bs true).2, w) := by
  obtain ⟨hg, he', hv⟩ := EvalOk.freshString hT he1 hx hlen hn htop hf hb hasc
  exact retFresh hT hw hk (hx1.trans hx) (hkM.trans hk1) (Grows.of_ext hx1 hg) he' hv hcost

/-- The chunks of a fresh string from `m1.top` lie at or above it and below the arena's size, and
are chunks. -/
theorem freshChunks {m1 M : Machine} {C n : Nat} {mu : Bool} (hx : Ext m1 M)
    (hf : FreshStr M.heap m1.top.toNat C n mu) (hc : m1.top.toNat + C < m1.cap.toNat) :
    ∀ x ∈ freshSlots m1.top.toNat C, (m1.top.toNat ≤ x ∧ kindByte (M.heap[x]!).kind = K_CHUNK) ∧
      x < M.heap.size := by
  intro x hx'
  obtain ⟨h1, h2⟩ := mem_freshSlots.mp hx'
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · rw [show x = m1.top.toNat + (x - m1.top.toNat) by omega, (hf.2.2.2 _ (by omega)).1]
    exact kindByte_strChunk mu
  · rw [hx.inv.size, hx.regs.2.2.1]; omega

/-- The end of `list->string` and `string`: `newString` from `m1` and then `fillFromList` from a
chain of pairs below its allocation index whose cars are the characters `cs` return the fresh
string of `cs`, or run out of space. -/
theorem fillEnd {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m1 : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {k : List Frame} {s : State} (hT : T.Stable) (hw : WorldRep src m w)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (hx1 : Ext m m1) (hk1 : m1.k = m.k)
    (he1 : EvalOk φ T m1 s) {l : UInt64} {ps : List Nat} {cs : List UInt8}
    (hch : Chain m1.heap m1.top.toNat l ps) (hlen : ps.length = cs.length)
    (hcar : ∀ j < ps.length, (m1.heap[ps[j]!]!).a = charWord cs[j]!)
    (hasc : ∀ c ∈ cs, c < 128)
    (hcost : m1.top.toNat + (cs.length + 23) / 24 + 1 ≤ m.top.toNat + stepCost pc c) :
    StepEndIO pc T src φ m
      { Strings.fillFromList (Strings.newString m1 (UInt64.ofNat cs.length) 0 (strFlag true))
          (Strings.newString m1 (UInt64.ofNat cs.length) 0 (strFlag true)).val l with
        val := (Strings.newString m1 (UInt64.ofNat cs.length) 0 (strFlag true)).val,
        mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s cs true).1 k
        (Demos.Scheme.Semantics.Strings.newString s cs true).2, w) := by
  have hn32 : cs.length < 2 ^ 32 := by have := hch.length_lt; omega
  rcases newString_fresh he1.inv he1.live hn32 (b := 0) (by decide) true with
    ⟨hcap, hfail⟩ | ⟨hcap, H, T', hM, hT', hx2, hf, hfn⟩
  · rw [hfail]
    obtain ⟨H', hH'⟩ := fillFromList_heap (fail m1 S_SPACE 0) (fail m1 S_SPACE 0).val l
    rw [hH']
    obtain ⟨hs1, hr1⟩ := fail_space he1.live
    have hcp : m1.cap = m.cap := hx1.regs.2.2.1
    exact space hs1 (evalRegs_trans hx1.regs (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩))
      (by rw [hcp] at hcap; omega)
  · rw [hM]
    have hval : ({ m1 with
          heap := H, top := T', val := ref (m1.top.toNat + (cs.length + 23) / 24) } : Machine).val =
        ref (m1.top.toNat + (cs.length + 23) / 24) := rfl
    rw [hval]
    have hpos := he1.inv.top_pos
    have hcl := he1.inv.cap_le
    have hsh := hf.shape hpos rfl hn32 (T := T'.toNat) (by omega) (by omega)
    have hag : ∀ i < m1.top.toNat, H[i]! = m1.heap[i]! := hx2.agree
    have hfc := freshChunks hx2 hf (by omega)
    have hlt : ∀ x ∈ ps, x < m1.top.toNat := fun x hx => (hch.mem_obj hx).1.2.2.1
    obtain ⟨H', hfill, hHs', hout, hka, hfn'⟩ := fillFromList_spec
      (m := { m1 with heap := H, top := T', val := ref (m1.top.toNat + (cs.length + 23) / 24) })
      (s := ref (m1.top.toNat + (cs.length + 23) / 24)) (l := l)
      (cs := freshSlots m1.top.toNat ((cs.length + 23) / 24)) (ps := ps) (bs := cs) (t := T'.toNat)
      (by show fa H _ = _; rw [fa_ref H (by omega)]; exact hf.2.1)
      hn32 (by rw [freshSlots_length]; omega) hsh.chain.1 hsh.chain.2 (freshSlots_nodup _ _)
      (fun x hx => (hfc x hx).2)
      (hch.agree (fun i hi => hag i hi) (by omega)) hlen
      (fun j hj => by
        show (H[ps[j]!]!).a = _
        rw [hag _ (hlt _ (by rw [getElem!_pos ps j hj]; exact List.getElem_mem _))]
        exact hcar j hj)
      (fun x hx hx' => by have := hlt x hx; have := (mem_freshSlots.mp hx').1; omega) hfn
    rw [hfill]
    have hx3 := Ext.write hx2 hHs' hka hout fun x hx => (hfc x hx).1
    have hhd : m1.top.toNat + (cs.length + 23) / 24 ∉
        freshSlots m1.top.toNat ((cs.length + 23) / 24) :=
      fun h => by have := (mem_freshSlots.mp h).2; omega
    have hf' : FreshStr H' m1.top.toNat ((cs.length + 23) / 24) cs.length true :=
      hf.congr hka (by rw [hout _ hhd])
    have hb : ChunkChars H' (freshSlots m1.top.toNat ((cs.length + 23) / 24)) cs :=
      hfn'.toChars (by rw [freshSlots_length]; omega) fun p hp => by rw [ite_eq_left hp]
    exact freshEnd hT hw hk hx1 hk1 he1 rfl hn32 hasc hx3 rfl hT' hf' hb
      (by show T'.toNat ≤ _; omega)

/-- The end of `make-string`: `newString` of `N` bytes `b` returns the fresh string of
`List.replicate N b`, or runs out of space. -/
theorem makeEnd {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {k : List Frame} {s : State} (hT : T.Stable) (hw : WorldRep src m w)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (he : EvalOk φ T m s) {N : Nat} {b : UInt8}
    (hb : b < 128) (hN : N < 2 ^ 62) (hcost : (N + 23) / 24 + 1 ≤ stepCost pc c) :
    StepEndIO pc T src φ m
      { Strings.newString m (UInt64.ofNat N) b.toUInt64 (strFlag true) with mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s (List.replicate N b) true).1 k
        (Demos.Scheme.Semantics.Strings.newString s (List.replicate N b) true).2, w) := by
  obtain ⟨hs1, hr1⟩ := fail_space he.live
  by_cases hN32 : N < 2 ^ 32
  · rcases newString_fresh he.inv he.live hN32 (toUInt64_lt256 b) true with
      ⟨hcap, hfail⟩ | ⟨hcap, H, T', hM, hT', hx, hf, hfn⟩
    · rw [hfail]
      exact space hs1 (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    · rw [hM]
      have hb' : ChunkChars H (freshSlots m.top.toNat ((N + 23) / 24)) (List.replicate N b) :=
        hfn.toChars (by rw [List.length_replicate, freshSlots_length]; omega) fun p hp => by
          rw [List.length_replicate] at hp
          rw [ite_eq_left hp, getElem!_pos _ p (by rw [List.length_replicate]; exact hp),
            List.getElem_replicate]
      exact freshEnd hT hw hk (Ext.refl he.inv he.live) rfl he List.length_replicate hN32
        (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact hb) hx rfl hT' hf hb'
        (by show T'.toNat ≤ _; omega)
  · rw [newString_big he.inv he.live (by omega) (by omega)]
    have := he.inv.cap_le
    exact space hs1 (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩) (by omega)

/-- The end of `substring`: `newString` of `N` bytes and then `copyBytes` of `N` bytes from
position `P` of a string below the allocation index return the fresh string of those bytes, or run
out of space. -/
theorem copyEnd {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {k : List Frame} {s : State} (hT : T.Stable) (hw : WorldRep src m w)
    (hk : KontRep φ m.heap m.top.toNat T m.k k) (he : EvalOk φ T m s) {z : UInt64} {mu : Bool}
    {i : Nat} {csS : List Nat} {bs : List UInt8}
    (hsh : StrShape m.heap m.top.toNat mu z i bs.length csS) (hbs : ChunkChars m.heap csS bs)
    (hasc : ∀ c ∈ bs, c < 128) {P N : Nat} (hPN : P + N ≤ bs.length)
    (hcost : (N + 23) / 24 + 1 ≤ stepCost pc c) :
    StepEndIO pc T src φ m
      { Strings.copyBytes (Strings.newString m (UInt64.ofNat N) 0 (strFlag true)) z
          (UInt64.ofNat P) (Strings.newString m (UInt64.ofNat N) 0 (strFlag true)).val 0
          (UInt64.ofNat N) with
        val := (Strings.newString m (UInt64.ofNat N) 0 (strFlag true)).val, mode := RETURN } c w
      (.ret (Demos.Scheme.Semantics.Strings.newString s ((bs.drop P).take N) true).1 k
        (Demos.Scheme.Semantics.Strings.newString s ((bs.drop P).take N) true).2, w) := by
  have hr := hsh.strRead rfl hbs
  have hN32 : N < 2 ^ 32 := by have := hr.lt; omega
  have hlen : ((bs.drop P).take N).length = N := by
    rw [List.length_take, List.length_drop]; omega
  rcases newString_fresh he.inv he.live hN32 (b := 0) (by decide) true with
    ⟨hcap, hfail⟩ | ⟨hcap, H, T', hM, hT', hx2, hf, hfn⟩
  · rw [hfail]
    obtain ⟨H', hH'⟩ := copyBytes_heap (fail m S_SPACE 0) z (UInt64.ofNat P)
      (fail m S_SPACE 0).val 0 (UInt64.ofNat N)
    rw [hH']
    obtain ⟨hs1, hr1⟩ := fail_space he.live
    exact space hs1 (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩) (by omega)
  · rw [hM]
    have hval : ({ m with
          heap := H, top := T', val := ref (m.top.toNat + (N + 23) / 24) } : Machine).val =
        ref (m.top.toNat + (N + 23) / 24) := rfl
    rw [hval]
    have hpos := he.inv.top_pos
    have hcl := he.inv.cap_le
    have hshD := hf.shape hpos rfl hN32 (T := T'.toNat) (by omega) (by omega)
    have hag : ∀ i < m.top.toNat, H[i]! = m.heap[i]! := hx2.agree
    have hfc := freshChunks hx2 hf (by omega)
    have hcsS : ∀ x ∈ csS, x < m.top.toNat := fun x hx => (hsh.chunk hx).1
    have hrH : StrRead H z csS bs := hr.congr
      (by rw [hsh.1.1, slotAt_ref _ hsh.1.lt, slotAt_ref _ hsh.1.lt]; exact hag _ hsh.1.2.2.1)
      fun x hx => hag x (hcsS x hx)
    obtain ⟨H', hcopy, hHs', hout, hka, hfn'⟩ := copyBytes_spec
      (m := { m with heap := H, top := T', val := ref (m.top.toNat + (N + 23) / 24) })
      (src := z) (dst := ref (m.top.toNat + (N + 23) / 24)) (csS := csS)
      (csD := freshSlots m.top.toNat ((N + 23) / 24)) (bs := bs) hrH hshD.chain.1 hshD.chain.2
      (freshSlots_nodup _ _)
      (fun x hx hx' => by have := hcsS x hx; have := (mem_freshSlots.mp hx').1; omega)
      (fun x hx => (hfc x hx).2) hfn (P := P) (Q := 0) (N := N) hPN
      (by rw [freshSlots_length]; omega) (by omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hcopy
    rw [hcopy]
    have hx3 := Ext.write hx2 hHs' hka hout fun x hx => (hfc x hx).1
    have hhd : m.top.toNat + (N + 23) / 24 ∉ freshSlots m.top.toNat ((N + 23) / 24) :=
      fun h => by have := (mem_freshSlots.mp h).2; omega
    have hf' : FreshStr H' m.top.toNat ((N + 23) / 24) N true :=
      hf.congr hka (by rw [hout _ hhd])
    have hb : ChunkChars H' (freshSlots m.top.toNat ((N + 23) / 24)) ((bs.drop P).take N) :=
      hfn'.toChars (by rw [hlen, freshSlots_length]; omega) fun p hp => by
        rw [hlen] at hp
        rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, getElem!_pos _ p (by rw [hlen]; exact hp),
          List.getElem_take, List.getElem_drop, Nat.sub_zero, getElem!_pos bs _ (by omega)]
    exact freshEnd hT hw hk (Ext.refl he.inv he.live) rfl he hlen hN32
      (fun c hc => hasc c (List.mem_of_mem_drop (List.mem_of_mem_take hc))) hx3 rfl hT' hf' hb
      (by show T'.toNat ≤ _; omega)

/-! ## Lists of characters -/

theorem charsOf_some : ∀ {vs : List Val} {cs : List UInt8},
    Demos.Scheme.Semantics.Strings.charsOf vs = some cs → vs = cs.map Val.char
  | [], cs, h => by
    simp only [Demos.Scheme.Semantics.Strings.charsOf, List.mapM_nil] at h
    cases h; rfl
  | v :: vs, cs, h => by
    cases v with
    | char c =>
      simp only [Demos.Scheme.Semantics.Strings.charsOf, List.mapM_cons] at h
      cases hr : Demos.Scheme.Semantics.Strings.charsOf vs with
      | none =>
        simp only [Demos.Scheme.Semantics.Strings.charsOf] at hr
        simp [hr] at h
      | some cs' =>
        have hr' := hr
        simp only [Demos.Scheme.Semantics.Strings.charsOf] at hr'
        simp only [hr'] at h
        cases h
        rw [charsOf_some hr]; rfl
    | _ => simp [Demos.Scheme.Semantics.Strings.charsOf, List.mapM_cons] at h

theorem charsOf_none : ∀ {vs : List Val},
    Demos.Scheme.Semantics.Strings.charsOf vs = none → vs.all Str.isCharVal = false
  | [], h => by simp [Demos.Scheme.Semantics.Strings.charsOf] at h
  | v :: vs, h => by
    cases v with
    | char c =>
      simp only [Demos.Scheme.Semantics.Strings.charsOf, List.mapM_cons] at h
      cases hr : Demos.Scheme.Semantics.Strings.charsOf vs with
      | none => simp only [List.all_cons]; rw [charsOf_none hr]; rfl
      | some cs' =>
        have hr' := hr
        simp only [Demos.Scheme.Semantics.Strings.charsOf] at hr'
        simp [hr'] at h
    | _ => rfl

theorem all_isChar_map (cs : List UInt8) : (cs.map Val.char).all Str.isCharVal = true := by
  simp [Str.isCharVal]

/-- `charListCount` along a chain within the arena's number of pairs: whether every car is a
character, and then the chain's length. -/
theorem charListCount_chain {h : Array Slot} {t : Nat} {cap w : UInt64} {is : List Nat}
    (hc : Chain h t w is) (hcap : is.length ≤ cap.toNat) (hcap' : cap.toNat ≤ 2 ^ 24) :
    (Strings.charListCount h cap w).2 = is.all (fun i => isChar (h[i]!).a) ∧
      (is.all (fun i => isChar (h[i]!).a) = true →
        (Strings.charListCount h cap w).1 = UInt64.ofNat is.length) := by
  unfold Strings.charListCount
  have hn := hc.length_lt
  have hfuel : (cap + 1).toNat = cap.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  let I : Nat → UInt64 × UInt64 → Prop := fun j st =>
    j ≤ is.length ∧ st = (chainWord is j, UInt64.ofNat j) ∧
      ∀ q < j, isChar (h[is[q]!]!).a = true
  have h0 : I 0 (w, 0) :=
    ⟨Nat.zero_le _, by rw [hc.get.1]; rfl, fun q hq => absurd hq (by omega)⟩
  have hs : ∀ j st, j < (cap + 1).toNat → I j st →
      (isPair h st.1 && isChar (fa h st.1)) = true → I (j + 1) (fb h st.1, st.2 + 1) := by
    rintro j st _ ⟨hj, rfl, hq⟩ hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hp, hch⟩ := hcond
    rw [isPair_chainWord hc] at hp
    have hjn : j < is.length := of_decide_eq_true hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [ite_eq_left hjn]
    rw [hcw, fa_ref _ ho.lt] at hch
    refine ⟨hjn, ?_, fun q hq' => ?_⟩
    · rw [hcw, fb_ref _ ho.lt, hnext]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega),
        show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    · by_cases e : q = j
      · rw [e]; exact hch
      · exact hq q (by omega)
  have hstop : ∀ st, I (cap + 1).toNat st → (isPair h st.1 && isChar (fa h st.1)) = false := by
    intro st hI; have := hI.1; omega
  obtain ⟨j, _, ⟨hj, hst, hq⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs hstop
  rw [hst] at hcond ⊢
  by_cases hjn : j < is.length
  · obtain ⟨ho, hk, _⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [ite_eq_left hjn]
    rw [hcw] at hcond ⊢
    have hpc : isPair h (ref is[j]!) = true := isPair_ref ho hk
    have hch : isChar (h[is[j]!]!).a = false := by
      rw [hpc, Bool.true_and, fa_ref _ ho.lt] at hcond; exact hcond
    have hall : is.all (fun i => isChar (h[i]!).a) = false :=
      List.all_eq_false.mpr ⟨is[j]!, by rw [getElem!_pos is j hjn]; exact List.getElem_mem _,
        by rw [hch]; decide⟩
    rw [hall]
    exact ⟨beq_eq_false_iff_ne.mpr (NILV_ne_ref ho.lt).symm, fun h => by cases h⟩
  · have hje : j = is.length := by omega
    subst hje
    have hcw : chainWord is is.length = NILV := by
      unfold chainWord; rw [ite_eq_right (Nat.lt_irrefl _)]
    have hall : is.all (fun i => isChar (h[i]!).a) = true := List.all_eq_true.mpr fun i hi => by
      obtain ⟨q, hq', rfl⟩ := List.getElem_of_mem hi
      have := hq q hq'; rwa [getElem!_pos is q hq'] at this
    rw [hcw, hall]
    exact ⟨rfl, fun _ => rfl⟩

/-- When `charListCount` finds `()`, the word starts a chain. -/
theorem chain_of_charListCount {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {cap w : UInt64} {v : Val} (hv : ValRep φ h t T w v)
    (hp : (Strings.charListCount h cap w).2 = true) : ∃ is, Chain h t w is := by
  unfold Strings.charListCount at hp
  let I : Nat → UInt64 × UInt64 → Prop := fun _ st =>
    ∃ v', ValRep φ h t T st.1 v' ∧ ∀ is', Chain h t st.1 is' → ∃ is, Chain h t w is
  have h0 : I 0 (w, 0) := ⟨v, hv, fun is' hc => ⟨is', hc⟩⟩
  have hstep : ∀ j st, j < (cap + 1).toNat → I j st →
      (isPair h st.1 && isChar (fa h st.1)) = true → I (j + 1) (fb h st.1, st.2 + 1) := by
    rintro j ⟨w', c⟩ _ ⟨v', hv', himp⟩ hcond
    simp only [Bool.and_eq_true] at hcond
    simp only at hv' himp hcond ⊢
    have hcond' := hcond.1
    rw [hv'.isPair] at hcond'
    cases v' with
    | pair a d m =>
      cases hv' with
      | @pair _ i _ _ _ _ ho hk _ hd =>
        refine ⟨_, by rw [ho.1, fb_ref _ ho.lt]; exact (hs _ _ hd).2,
          fun is' hc => himp (i :: is') ?_⟩
        refine .cons ho (by rw [hk]; exact kindByte_pairKind _ _) ?_
        rw [ho.1, fb_ref _ ho.lt] at hc; exact hc
    | _ => simp [Demos.Scheme.Semantics.isPairVal] at hcond'
  obtain ⟨j, _, ⟨v', _, himp⟩, _⟩ := LeanExe.Dialect.repeatWhile_steps I h0 hstep
  simp only [beq_iff_eq] at hp
  exact himp [] (by rw [hp]; exact .nil)

/-- The machine's `charListCount` and the reference's characters of a list: on a proper list of
characters, the chain of its pairs, whose cars are the characters' words, and its length; on any
other value, `false`. -/
theorem charList {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {cap w : UInt64} {v : Val} (hv : ValRep φ h t T w v)
    (hcap : t ≤ cap.toNat + 1) (hcap' : cap.toNat ≤ 2 ^ 24) :
    match (s.elems? v).bind Demos.Scheme.Semantics.Strings.charsOf with
    | some cs => ∃ is, Chain h t w is ∧ is.length = cs.length ∧
        (∀ j < is.length, (h[is[j]!]!).a = charWord cs[j]!) ∧ (∀ c ∈ cs, c < 128) ∧
        Strings.charListCount h cap w = (UInt64.ofNat cs.length, true) ∧
        ((s.elems? v).map List.length).getD 0 = cs.length
    | none => (Strings.charListCount h cap w).2 = false := by
  cases hq : s.pairs? v with
  | none =>
    have he : s.elems? v = none := by rw [elems_eq, hq]; rfl
    rw [he]
    show (Strings.charListCount h cap w).2 = false
    cases hp : (Strings.charListCount h cap w).2 with
    | false => rfl
    | true =>
      obtain ⟨is, hc⟩ := chain_of_charListCount hs hv hp
      obtain ⟨ps, hf, hpa⟩ := hv.pairs_of_chain hs hc
      have := hc.length_le_store hs hf
      have := hpa (s.store.length + 1) (by omega)
      rw [show s.pairs? v = s.pairsAux (s.store.length + 1) v from rfl, this] at hq
      cases hq
  | some ps =>
    obtain ⟨is, hc, hf⟩ := hv.chain_of_pairs hs _ hq
    have hcars := PairAt.cars hs hf
    have he : s.elems? v = some (ps.map (Demos.Scheme.Semantics.carOf s)) := by
      rw [elems_eq, hq]; rfl
    have hb : (s.elems? v).bind Demos.Scheme.Semantics.Strings.charsOf =
        Demos.Scheme.Semantics.Strings.charsOf (ps.map (Demos.Scheme.Semantics.carOf s)) := by
      rw [he]; rfl
    rw [hb]
    have hlt := hc.length_le_top
    obtain ⟨hcnt2, hcnt1⟩ := charListCount_chain hc (cap := cap) (by omega) hcap'
    have hall : is.all (fun i => isChar (h[i]!).a) =
        (ps.map (Demos.Scheme.Semantics.carOf s)).all Str.isCharVal :=
      Forall₂.all_eq (fun _ _ hr => Str.isChar_eq hr) hcars
    cases hq2 : Demos.Scheme.Semantics.Strings.charsOf
        (ps.map (Demos.Scheme.Semantics.carOf s)) with
    | none =>
      show (Strings.charListCount h cap w).2 = false
      rw [hcnt2, hall, charsOf_none hq2]
    | some cs =>
      show ∃ is, _
      have hes := charsOf_some hq2
      have hlen : is.length = cs.length := by
        rw [hcars.length_eq, hes, List.length_map]
      refine ⟨is, hc, hlen, fun j hj => ?_, fun c hc' => ?_, ?_, ?_⟩
      · have := Forall₂.get hcars j hj
        rw [hes, getElem!_map_lt (by omega)] at this
        exact (Str.char_inv this).1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        have := Forall₂.get hcars j (by omega)
        rw [hes, getElem!_map_lt hj, getElem!_pos cs j hj] at this
        exact (Str.char_inv this).2
      · have h2 : (Strings.charListCount h cap w).2 = true := by
          rw [hcnt2, hall, hes]; exact all_isChar_map cs
        have h1 := hcnt1 (by rw [← hcnt2]; exact h2)
        rw [← hlen, ← h1, ← h2]
      · rw [he]
        show (ps.map (Demos.Scheme.Semantics.carOf s)).length = _
        rw [hes, List.length_map]

/-! ## Arguments of `make-string` and `substring` -/

theorem ofInt_lt_zero {n : Int} (h1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ n)
    (h2 : n ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) : Int64.ofInt n < 0 ↔ n < 0 := by
  rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2, Int64.toInt_zero]

theorem isFix_fixWord (n : Int) : isFix (fixWord n) = true := by
  unfold isFix; rw [tag_fixWord]; rfl

theorem substring_wrong {sv av bv : Val} {k : List Frame} {s : State}
    (h : (Str.isStrVal sv && Str.isIntVal av && Str.isIntVal bv) = false) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .substring
      [sv, av, bv] k s = .fault (.error .wrongType) := by
  cases sv <;> try rfl
  cases av <;> try rfl
  cases bv <;> try rfl
  simp [Str.isStrVal, Str.isIntVal] at h

/-- The machine's test of the indices of `substring` is the reference's. -/
theorem substring_index {a b : Int} {L : Nat} (ha1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ a)
    (ha2 : a ≤ Demos.Scheme.Semantics.Numeric.fixnumMax)
    (hb1 : Demos.Scheme.Semantics.Numeric.fixnumMin ≤ b)
    (hb2 : b ≤ Demos.Scheme.Semantics.Numeric.fixnumMax) (hL : L < 2 ^ 32) :
    (decide (Int64.ofInt a < 0) || decide (Int64.ofInt a > Int64.ofInt b) ||
      decide ((Int64.ofInt b).toUInt64 > UInt64.ofNat L)) =
      !decide (0 ≤ a ∧ a ≤ b ∧ b ≤ (L : Int)) := by
  have e1 := ofInt_lt_zero ha1 ha2
  have e2 : Int64.ofInt a > Int64.ofInt b ↔ b < a := by
    rw [GT.gt, Int64.lt_iff_toInt_lt, int64_ofInt_toInt ha1 ha2, int64_ofInt_toInt hb1 hb2]
  by_cases h1 : a < 0
  · rw [decide_eq_true (e1.mpr h1)]
    simp only [Bool.true_or]
    rw [decide_eq_false (show ¬ (0 ≤ a ∧ a ≤ b ∧ b ≤ (L : Int)) by omega)]; rfl
  · rw [decide_eq_false (fun h => h1 (e1.mp h))]
    by_cases h2 : b < a
    · rw [decide_eq_true (e2.mpr h2),
        decide_eq_false (show ¬ (0 ≤ a ∧ a ≤ b ∧ b ≤ (L : Int)) by omega)]; rfl
    · rw [decide_eq_false (fun h => h2 (e2.mp h))]
      have hb0 : 0 ≤ b := by omega
      have e3 : (Int64.ofInt b).toUInt64 > UInt64.ofNat L ↔ (L : Int) < b := by
        unfold Demos.Scheme.Semantics.Numeric.fixnumMax at hb2
        rw [int64_ofInt_toUInt64 hb0 hb2, GT.gt, UInt64.lt_iff_toNat_lt, toNat_ofNat32 hL,
          UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
        omega
      by_cases h3 : (L : Int) < b
      · rw [decide_eq_true (e3.mpr h3),
          decide_eq_false (show ¬ (0 ≤ a ∧ a ≤ b ∧ b ≤ (L : Int)) by omega)]; rfl
      · rw [decide_eq_false (fun h => h3 (e3.mp h)),
          decide_eq_true (show 0 ≤ a ∧ a ≤ b ∧ b ≤ (L : Int) by omega)]; rfl

/-! ## Arguments of `string-append` -/

/-- The bytes of a string value, and the empty list for any other value. -/
def bytesOf (s : State) (v : Val) : List UInt8 :=
  (Demos.Scheme.Semantics.Strings.strOf s v).getD []

theorem strLength_bytesOf (s : State) (v : Val) : strLength v = (bytesOf s v).length := by
  cases v <;> simp [strLength, bytesOf, Demos.Scheme.Semantics.Strings.strOf, chars_length]

theorem mapM_strOf (s : State) : ∀ vs : List Val,
    vs.mapM (Demos.Scheme.Semantics.Strings.strOf s) =
      if vs.all Str.isStrVal then some (vs.map (bytesOf s)) else none
  | [] => rfl
  | v :: vs => by
    rw [List.mapM_cons, mapM_strOf s vs]
    cases v <;> cases h : vs.all Str.isStrVal <;>
      simp [Demos.Scheme.Semantics.Strings.strOf, Str.isStrVal, bytesOf, h]

/-- The concatenation of the first `j` lists of `rb`, the last of them first. -/
def flatTail (rb : List (List UInt8)) (j : Nat) : List UInt8 := ((rb.take j).reverse).flatten

theorem flatTail_succ {rb : List (List UInt8)} {j : Nat} (hj : j < rb.length) :
    flatTail rb (j + 1) = rb[j]! ++ flatTail rb j := by
  unfold flatTail
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.reverse_append,
    getElem!_pos rb j hj]
  simp

theorem flatTail_mono {rb : List (List UInt8)} {j : Nat} :
    ∀ d, j + d ≤ rb.length → (flatTail rb j).length ≤ (flatTail rb (j + d)).length
  | 0, _ => le_rfl
  | d + 1, hd => by
    rw [show j + (d + 1) = (j + d) + 1 by omega, flatTail_succ (by omega), List.length_append]
    have := flatTail_mono (rb := rb) (j := j) d (by omega); omega

theorem flatten_length_le : ∀ (L : List (List UInt8)), (∀ x ∈ L, x.length < 2 ^ 32) →
    L.flatten.length ≤ L.length * 2 ^ 32
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have := h x List.mem_cons_self
    have := flatten_length_le L fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.add_mul]; omega

theorem getElem!_append_l {a b : List UInt8} {i : Nat} (h : i < a.length) :
    (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i h, List.getElem_append_left h]

theorem getElem!_append_r {a b : List UInt8} {i : Nat} (h : a.length ≤ i)
    (h2 : i < (a ++ b).length) : (a ++ b)[i]! = b[i - a.length]! := by
  rw [getElem!_pos _ i h2, getElem!_pos b _ (by simp at h2; omega), List.getElem_append_right h]

/-- The word and the bytes of a string value. -/
theorem str_word {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {w : UInt64} {v : Val} (hv : ValRep φ h t T w v)
    (hsv : Str.isStrVal v = true) :
    ∃ mu i cs, StrShape h t mu w i (bytesOf s v).length cs ∧ ChunkChars h cs (bytesOf s v) ∧
      StrRead h w cs (bytesOf s v) ∧ ∀ c ∈ bytesOf s v, c < 128 := by
  cases v with
  | str tg ls mu =>
    obtain ⟨i, cs, hsh, _, _, hrd, hasc, _⟩ := hv.strRead hs
    refine ⟨mu, i, cs, ?_, hrd.bytes, hrd, hasc⟩
    show StrShape h t mu w i (Demos.Scheme.Semantics.Strings.chars s ls).length cs
    rw [chars_length]; exact hsh
  | _ => simp [Str.isStrVal] at hsv

theorem bytesOf_lt {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {w : UInt64} {v : Val} (hv : ValRep φ h t T w v) :
    (bytesOf s v).length < 2 ^ 32 := by
  cases hsv : Str.isStrVal v with
  | true =>
    obtain ⟨_, _, _, hsh, _⟩ := str_word hs hv hsv
    exact hsh.2.2.2.1
  | false =>
    cases v <;> simp_all [Str.isStrVal, bytesOf, Demos.Scheme.Semantics.Strings.strOf]

/-- One step of the loop of `string-append` that adds the lengths of the arguments. -/
def sumStep (h : Array Slot) (st : UInt64 × UInt64 × Bool) : UInt64 × UInt64 × Bool :=
  (fb h st.1, st.2.1 + (if isKind h (fa h st.1) K_STRING then fa h (fa h st.1) else 0),
    isKind h (fa h st.1) K_STRING)

/-- The loop of `string-append` that tests the kinds of the arguments and adds their lengths: along
the chain of the arguments, whether every one is a string, and then the length of their bytes. -/
theorem sum_spec {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {w : UInt64} {is : List Nat} {vs : List Val} (hc : Chain h t w is)
    (hcars : List.Forall₂ (fun i v => ValRep φ h t T (h[i]!).a v) is vs) :
    (LeanExe.repeatWhile 16777216 (w, (0 : UInt64), true) (fun st => st.2.2 && isPair h st.1)
        (sumStep h)).2.2 = vs.all Str.isStrVal ∧
      (vs.all Str.isStrVal = true →
        (LeanExe.repeatWhile 16777216 (w, (0 : UInt64), true) (fun st => st.2.2 && isPair h st.1)
          (sumStep h)).2.1 = UInt64.ofNat (flatTail (vs.map (bytesOf s)) vs.length).length) := by
  have hn := hc.length_lt
  have hlen : is.length = vs.length := hcars.length_eq
  have hrb : ∀ q < vs.length, (vs.map (bytesOf s))[q]! = bytesOf s vs[q]! :=
    fun q hq => getElem!_map_lt hq
  let I : Nat → UInt64 × UInt64 × Bool → Prop := fun j st =>
    j ≤ vs.length ∧ st.1 = chainWord is j ∧
      ((st.2.2 = true ∧ (∀ q < j, Str.isStrVal vs[q]! = true) ∧
          st.2.1 = UInt64.ofNat (flatTail (vs.map (bytesOf s)) j).length) ∨
        (st.2.2 = false ∧ ∃ q < j, Str.isStrVal vs[q]! = false))
  have h0 : I 0 (w, 0, true) :=
    ⟨Nat.zero_le _, hc.get.1, Or.inl ⟨rfl, fun q hq => absurd hq (by omega), rfl⟩⟩
  have hs' : ∀ j st, j < (16777216 : UInt64).toNat → I j st →
      (st.2.2 && isPair h st.1) = true → I (j + 1) (sumStep h st) := by
    rintro j ⟨x, sm, ok⟩ _ ⟨hj, hx, hI⟩ hcond
    simp only at hx hI hcond
    subst hx
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hok, hp⟩ := hcond
    rw [isPair_chainWord hc] at hp
    have hjn : j < is.length := of_decide_eq_true hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [ite_eq_left hjn]
    have hv := Forall₂.get hcars j hjn
    rcases hI with ⟨_, hq, hsm⟩ | ⟨hf, _⟩
    · subst hsm
      have hW : fa h (chainWord is j) = (h[is[j]!]!).a := by rw [hcw, fa_ref _ ho.lt]
      have hk : isKind h (fa h (chainWord is j)) K_STRING = Str.isStrVal vs[j]! := by
        rw [hW]; exact Str.isString_eq hv
      refine ⟨by omega, ?_, ?_⟩
      · show fb h (chainWord is j) = _
        rw [hcw, fb_ref _ ho.lt, hnext]
      · unfold sumStep
        dsimp only
        rw [hk]
        cases hsv : Str.isStrVal vs[j]! with
        | true =>
          left
          obtain ⟨_, _, _, _, _, hrd, _⟩ := str_word hs hv hsv
          refine ⟨rfl, fun q hq' => ?_, ?_⟩
          · by_cases e : q = j
            · rw [e]; exact hsv
            · exact hq q (by omega)
          · rw [ite_eq_left rfl, hW, hrd.len, ← UInt64.ofNat_add,
              flatTail_succ (by rw [List.length_map]; omega), List.length_append,
              hrb j (by omega), Nat.add_comm]
        | false => exact Or.inr ⟨rfl, j, by omega, hsv⟩
    · rw [hf] at hok; cases hok
  have hstop : ∀ st, I (16777216 : UInt64).toNat st → (st.2.2 && isPair h st.1) = false := by
    intro st hI; have := hI.1; have : (16777216 : UInt64).toNat = 2 ^ 24 := rfl; omega
  obtain ⟨j, _, ⟨hj, hx, hI⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps_stop I h0 hs' hstop
  rcases hI with ⟨hok, hq, hsm⟩ | ⟨hok, q, hq, hf⟩
  · rw [hok, hx, Bool.true_and, isPair_chainWord hc] at hcond
    have hjn : j = vs.length := by have := of_decide_eq_false hcond; omega
    subst hjn
    have hall : vs.all Str.isStrVal = true := List.all_eq_true.mpr fun v hv => by
      obtain ⟨q, hq', rfl⟩ := List.getElem_of_mem hv
      have := hq q hq'; rwa [getElem!_pos vs q hq'] at this
    rw [hok, hall]; exact ⟨rfl, fun _ => hsm⟩
  · have hall : vs.all Str.isStrVal = false := List.all_eq_false.mpr
      ⟨vs[q]!, by rw [getElem!_pos vs q (by omega)]; exact List.getElem_mem _, by rw [hf]; decide⟩
    rw [hok, hall]; exact ⟨rfl, fun h => by cases h⟩

/-- One step of the loop of `string-append` that copies the arguments, the last first, into the
fresh string `dst`, each before the bytes copied so far. -/
def appendStep (dst : UInt64) (st : Machine × UInt64 × UInt64) : Machine × UInt64 × UInt64 :=
  (Strings.copyBytes st.1 (fa st.1.heap st.2.1) 0 dst
      (st.2.2 - fa st.1.heap (fa st.1.heap st.2.1)) (fa st.1.heap (fa st.1.heap st.2.1)),
    fb st.1.heap st.2.1, st.2.2 - fa st.1.heap (fa st.1.heap st.2.1))

def appendCond (st : Machine × UInt64 × UInt64) : Bool :=
  st.1.status == 0 && isPair st.1.heap st.2.1

/-- The loop of `string-append` that copies the strings whose words are the cars of a chain below
the allocation index, the chain's list of the arguments, into the distinct chunks `csD` of a fresh
string at slot `d`: the chunks hold the bytes of the strings from the last to the first, which is
the order of the arguments, and the arena keeps the slots of no chunk of `csD`, and the kind word
and field `a` of every slot. -/
theorem copies_spec {φ : LocMap} {T : TopRel} {s : State} {m M : Machine}
    (hs : StoreRep φ m.heap m.top.toNat T s) {w : UInt64} {is : List Nat} {vs : List Val}
    (hc : Chain m.heap m.top.toNat w is)
    (hcars : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is vs)
    (hall : vs.all Str.isStrVal = true) (hst : M.status = 0)
    (hag : ∀ i < m.top.toNat, M.heap[i]! = m.heap[i]!) {csD : List Nat} {d : Nat}
    (hcsD : ∀ x ∈ csD, m.top.toNat ≤ x ∧ x < M.heap.size) (hcl : ChunkChain M.heap csD)
    (hd0 : 0 < csD.length → fb M.heap (ref d) = ref csD[0]!) (hnd : csD.Nodup) (hd : d ∉ csD)
    (hd61 : d < 2 ^ 61)
    (hfit : (flatTail (vs.map (bytesOf s)) vs.length).length ≤ 24 * csD.length)
    (h32 : (flatTail (vs.map (bytesOf s)) vs.length).length < 2 ^ 32)
    {f : Nat → UInt64} (hf : ChunkFn M.heap csD f) (hf0 : ∀ p, f p = 0) :
    ∃ H', (LeanExe.repeatWhile 16777216
        (M, w, UInt64.ofNat (flatTail (vs.map (bytesOf s)) vs.length).length) appendCond
        (appendStep (ref d))).1 = { M with heap := H' } ∧ H'.size = M.heap.size ∧
      (∀ x, x ∉ csD → H'[x]! = M.heap[x]!) ∧
      (∀ x : Nat, (H'[x]!).kind = (M.heap[x]!).kind ∧ (H'[x]!).a = (M.heap[x]!).a) ∧
      ChunkFn H' csD (fun q => if q < (flatTail (vs.map (bytesOf s)) vs.length).length then
        ((flatTail (vs.map (bytesOf s)) vs.length)[q]!).toUInt64 else 0) := by
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  rw [← ht] at hs hc hcars hag hcsD
  have hn := hc.length_lt
  have hlen : is.length = vs.length := hcars.length_eq
  obtain ⟨rb, hrb⟩ : ∃ rb, rb = vs.map (bytesOf s) := ⟨_, rfl⟩
  rw [← hrb] at hfit h32 ⊢
  have hrbl : rb.length = vs.length := by rw [hrb, List.length_map]
  have hrbj : ∀ q < vs.length, rb[q]! = bytesOf s vs[q]! := fun q hq => by
    rw [hrb]; exact getElem!_map_lt hq
  obtain ⟨tot, htot⟩ : ∃ tot, tot = (flatTail rb vs.length).length := ⟨_, rfl⟩
  rw [← htot] at hfit h32 ⊢
  have hS : ∀ j, j ≤ vs.length → (flatTail rb j).length ≤ tot := fun j hj => by
    have := flatTail_mono (rb := rb) (j := j) (vs.length - j) (by omega)
    rw [show j + (vs.length - j) = vs.length by omega] at this; omega
  have hstr : ∀ q < vs.length, Str.isStrVal vs[q]! = true := fun q hq =>
    List.all_eq_true.mp hall _ (by rw [getElem!_pos vs q hq]; exact List.getElem_mem _)
  have hchunk : ∀ x ∈ csD, ¬ x < t := fun x hx => by have := (hcsD x hx).1; omega
  let J : Nat → Machine × UInt64 × UInt64 → Prop := fun j st =>
    j ≤ vs.length ∧ ∃ H : Array Slot, st.1 = { M with heap := H } ∧ H.size = M.heap.size ∧
      (∀ x, x ∉ csD → H[x]! = M.heap[x]!) ∧
      (∀ x : Nat, (H[x]!).kind = (M.heap[x]!).kind ∧ (H[x]!).a = (M.heap[x]!).a) ∧
      ChunkFn H csD (fun q => if tot - (flatTail rb j).length ≤ q ∧ q < tot then
        ((flatTail rb j)[q - (tot - (flatTail rb j).length)]!).toUInt64 else 0) ∧
      st.2.1 = chainWord is j ∧ st.2.2 = UInt64.ofNat (tot - (flatTail rb j).length)
  have h0 : J 0 (M, w, UInt64.ofNat tot) := by
    refine ⟨Nat.zero_le _, M.heap, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      hf.congr fun q _ => ?_, hc.get.1, by simp [flatTail]⟩
    rw [hf0, ite_eq_right (by simp [flatTail])]
  have hs' : ∀ j st, j < (16777216 : UInt64).toNat → J j st → appendCond st = true →
      J (j + 1) (appendStep (ref d) st) := by
    rintro j ⟨M', x, pos⟩ _ ⟨hj, H, hM, hHs, hout, hka, hfn, hx, hpos⟩ hcond
    simp only at hM hx hpos
    subst hM hx hpos
    have hagj : ∀ i < t, H[i]! = m.heap[i]! := fun i hi => by
      rw [hout i (fun h' => hchunk i h' hi)]; exact hag i hi
    have hcH : Chain H t w is := hc.agree hagj le_rfl
    unfold appendCond at hcond
    simp only [Bool.and_eq_true] at hcond
    have hp : isPair H (chainWord is j) = true := hcond.2
    rw [isPair_chainWord hcH] at hp
    have hjn : j < is.length := of_decide_eq_true hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    have hcw : chainWord is j = ref is[j]! := by unfold chainWord; rw [ite_eq_left hjn]
    have hv := Forall₂.get hcars j hjn
    obtain ⟨mu, i, csS, hsh, hbs, hrd, _⟩ := str_word hs hv (hstr j (by omega))
    have hW : fa H (chainWord is j) = (m.heap[is[j]!]!).a := by
      rw [hcw, fa_ref _ ho.lt, hagj _ ho.2.2.1]
    have hN : fa H (m.heap[is[j]!]!).a = UInt64.ofNat (bytesOf s vs[j]!).length := by
      rw [hsh.1.1, fa_ref _ hsh.1.lt, hagj _ hsh.1.2.2.1, ← fa_ref _ hsh.1.lt, ← hsh.1.1]
      exact hrd.len
    have hcsS : ∀ y ∈ csS, y < t := fun y hy => (hsh.chunk hy).1
    have hrdH : StrRead H (m.heap[is[j]!]!).a csS (bytesOf s vs[j]!) := hrd.congr
      (by rw [hsh.1.1, slotAt_ref _ hsh.1.lt, slotAt_ref _ hsh.1.lt]; exact hagj _ hsh.1.2.2.1)
      fun y hy => hagj y (hcsS y hy)
    have hsucc := flatTail_succ (rb := rb) (j := j) (by omega)
    rw [hrbj j (by omega)] at hsucc
    have hS1 : (flatTail rb (j + 1)).length =
        (bytesOf s vs[j]!).length + (flatTail rb j).length := by rw [hsucc, List.length_append]
    have hSj1 := hS (j + 1) (by omega)
    rw [hsucc, List.length_append] at hSj1
    obtain ⟨H', hcopy, hHs', hout', hka', hfn'⟩ := copyBytes_spec (m := { M with heap := H })
      (src := (m.heap[is[j]!]!).a) (dst := ref d) (csS := csS) (csD := csD)
      (bs := bytesOf s vs[j]!) hrdH (hcl.congr fun y _ => (hka y).2)
      (fun h0 => by
        show fb H (ref d) = _
        rw [fb_ref _ hd61, hout d hd, ← fb_ref _ hd61]; exact hd0 h0)
      hnd (fun y hy hy' => hchunk y hy' (hcsS y hy)) (fun y hy => by rw [hHs]; exact (hcsD y hy).2)
      hfn (P := 0) (Q := tot - (flatTail rb (j + 1)).length) (N := (bytesOf s vs[j]!).length)
      (by omega) (by rw [hsucc, List.length_append]; omega) (by omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hcopy
    have hsub : UInt64.ofNat (tot - (flatTail rb j).length) -
        UInt64.ofNat (bytesOf s vs[j]!).length =
        UInt64.ofNat (tot - (flatTail rb (j + 1)).length) := by
      rw [ofNat_sub_ofNat (by omega) (by omega), hsucc, List.length_append]; congr 1; omega
    refine ⟨by omega, H', ?_, by rw [hHs', hHs], fun y hy => by rw [hout' y hy, hout y hy],
      fun y => ⟨by rw [(hka' y).1, (hka y).1], by rw [(hka' y).2, (hka y).2]⟩, ?_, ?_, ?_⟩
    · show Strings.copyBytes { M with heap := H } (fa H (chainWord is j)) 0 (ref d)
        (UInt64.ofNat (tot - (flatTail rb j).length) - fa H (fa H (chainWord is j)))
        (fa H (fa H (chainWord is j))) = _
      rw [hW, hN, hsub, hcopy]
    · refine hfn'.congr fun q _ => ?_
      rw [hsucc]
      simp only [List.length_append]
      set l := (bytesOf s vs[j]!).length with hl
      set n := (flatTail rb j).length with hn'
      by_cases h1 : tot - (l + n) ≤ q ∧ q < tot - (l + n) + l
      · have h1' : tot - (l + n) ≤ q ∧ q < tot := ⟨h1.1, by omega⟩
        rw [ite_eq_left h1, ite_eq_left h1',
          getElem!_append_l (show q - (tot - (l + n)) < l by omega)]
        congr 3; omega
      · rw [ite_eq_right h1]
        by_cases h2 : tot - n ≤ q ∧ q < tot
        · have h2' : tot - (l + n) ≤ q ∧ q < tot := ⟨by omega, h2.2⟩
          rw [ite_eq_left h2, ite_eq_left h2',
            getElem!_append_r (show l ≤ q - (tot - (l + n)) by omega)
              (by rw [List.length_append]; omega)]
          congr 2; omega
        · have h2' : ¬ (tot - (l + n) ≤ q ∧ q < tot) := by omega
          rw [ite_eq_right h2, ite_eq_right h2']
    · show fb H (chainWord is j) = _
      rw [hcw, fb_ref _ ho.lt, hagj _ ho.2.2.1, hnext]
    · show UInt64.ofNat (tot - (flatTail rb j).length) - fa H (fa H (chainWord is j)) = _
      rw [hW, hN, hsub]
  have hstop : ∀ st, J (16777216 : UInt64).toNat st → appendCond st = false := by
    intro st hI; have := hI.1; have : (16777216 : UInt64).toNat = 2 ^ 24 := rfl; omega
  obtain ⟨j, _, ⟨hj, H, hM, hHs, hout, hka, hfn, hx, _⟩, hcond⟩ :=
    LeanExe.Dialect.repeatWhile_steps_stop J h0 hs' hstop
  generalize LeanExe.repeatWhile 16777216 (M, w, UInt64.ofNat tot) appendCond
    (appendStep (ref d)) = st at hM hx hcond ⊢
  have hagj : ∀ i < t, H[i]! = m.heap[i]! := fun i hi => by
    rw [hout i (fun h' => hchunk i h' hi)]; exact hag i hi
  unfold appendCond at hcond
  rw [hM, hx] at hcond
  have hc2 : isPair H (chainWord is j) = false := by
    have : (({ M with heap := H } : Machine).status == 0) = true := by
      show (M.status == 0) = true; rw [hst]; rfl
    rw [this, Bool.true_and] at hcond; exact hcond
  rw [isPair_chainWord (hc.agree hagj le_rfl)] at hc2
  have hjn : j = vs.length := by have := of_decide_eq_false hc2; omega
  subst hjn
  refine ⟨H, hM, hHs, hout, hka, hfn.congr fun q _ => ?_⟩
  rw [← htot, Nat.sub_self, Nat.sub_zero]
  simp only [Nat.zero_le, true_and]

end StrBuilds

open StrBuilds

/-! ## `string->list` -/

/-- `string->list` (§6.7) returns a fresh list of the characters of a string, and signals an error
of type on another value. -/
theorem str_stringToList : StrSim .stringToList := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm : Strings.stringsApply names m (strCode .stringToList) =
      if isKind m.heap (fa m.heap m.args) K_STRING then
        { Strings.stringToList m (fa m.heap m.args) with mode := RETURN }
      else fail m (S_ERROR + M_TYPE) 0 := rfl
  rw [hm, Str.isString_eq hx]
  cases hv : Str.isStrVal v with
  | false =>
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringToList [v] k s = .fault (.error .wrongType) := by
      cases v <;> first | rfl | simp [Str.isStrVal] at hv
    rw [href]
    simp only [Bool.false_eq_true, ite_false]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tg, ls, mu, rfl⟩ : ∃ tg ls mu, v = .str tg ls mu := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hv
    simp only [ite_true]
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .stringToList [.str tg ls mu] k s =
        .ret (s.list (ls.map s.read)).1 k (s.list (ls.map s.read)).2 := rfl
    rw [href]
    obtain ⟨i, cs, hsh, _, _, hrd, hasc, hmap⟩ := hx.strRead he.store
    rw [hmap]
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .stringToList)))
        [.str tg ls mu] k s) = 8 * 2 + 4 * copyLen s [.str tg ls mu] + ls.length := rfl
    have hbl := chars_length s ls
    have hlt := hrd.lt
    generalize Demos.Scheme.Semantics.Strings.chars s ls = bs at hrd hasc hbl hlt
    rcases stringToList_spec he.inv he.live hrd (fun c hc => (hsh.chunk hc).1) with
      ⟨hcap, H, hM, hHs, hag, hslots⟩ | ⟨hcap, hst, hr⟩
    · rw [hM]
      have hx' := Ext.ofPairs he.inv he.live hHs hcap hag (fun j hj => by rw [hslots j hj])
        (if bs.length = 0 then NILV else ref m.top.toNat)
      have h24 : m.top.toNat + bs.length < 2 ^ 32 := by
        have := he.inv.top_le; have := he.inv.cap_le
        rcases hcap with h | h <;> omega
      obtain ⟨hg, he', hv'⟩ := EvalOk.ofForward (vs := bs.map Val.char) (acc := NILV)
        (tv := .nil) (w := fun j => charWord bs[j]!) hT he hx'
        (by rw [List.length_map]; exact toNat_ofNat32 h24) .nil
        (fun j hj => by
          rw [List.length_map] at hj ⊢
          rw [hslots j hj]; exact ⟨rfl, rfl, rfl⟩)
        (fun j hj => by
          rw [List.length_map] at hj
          rw [getElem!_map_lt hj]
          exact .char (hasc _ (by rw [getElem!_pos bs j hj]; exact List.getElem_mem _)))
      rw [List.length_map] at hg he' hv'
      exact retFresh hT hw hk hx' rfl hg he' hv'
        (by rw [hcost]; show (UInt64.ofNat (m.top.toNat + bs.length)).toNat ≤ _
            rw [toNat_ofNat32 h24]; omega)
    · exact space hst (evalRegs_trans hr ⟨rfl, rfl, rfl, rfl⟩) (by rw [hcost]; omega)


/-! ## `list->string` and `string` -/

/-- `list->string` (§6.7) returns a fresh mutable string of the characters of a proper list of
characters, and signals an error of type on another value. -/
theorem str_listToString : StrSim .listToString := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm : Strings.stringsApply names m (strCode .listToString) =
      if !(Strings.charListCount m.heap m.cap (fa m.heap m.args)).2 then
        fail m (S_ERROR + M_TYPE) 0
      else
        { Strings.fillFromList
            (Strings.newString { m with val := fa m.heap m.args }
              (Strings.charListCount m.heap m.cap (fa m.heap m.args)).1 0 MUTABLE)
            (Strings.newString { m with val := fa m.heap m.args }
              (Strings.charListCount m.heap m.cap (fa m.heap m.args)).1 0 MUTABLE).val
            (fa m.heap m.args) with
          val := (Strings.newString { m with val := fa m.heap m.args }
            (Strings.charListCount m.heap m.cap (fa m.heap m.args)).1 0 MUTABLE).val,
          mode := RETURN } := rfl
  have e1 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .listToString [v] k s =
      (match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .listToString [v] s with
        | .ok (v, s) => Config.ret v k s
        | .error f => .fault f) := rfl
  have e2 : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .listToString [v] s =
      (match (s.elems? v).bind Demos.Scheme.Semantics.Strings.charsOf with
        | some cs => .ok (Demos.Scheme.Semantics.Strings.newString s cs true)
        | none => .error (.error .wrongType)) := rfl
  rw [hm, e1, e2]
  have hP := charList (cap := m.cap) he.store hx (by have := he.inv.top_le; omega) he.inv.cap_le
  cases hq : (s.elems? v).bind Demos.Scheme.Semantics.Strings.charsOf with
  | none =>
    rw [hq] at hP
    rw [hP]
    exact Str.wrongType he hw
  | some cs =>
    rw [hq] at hP
    obtain ⟨is, hch, hlen, hcar, hasc, hcnt, hcl⟩ := hP
    rw [hcnt]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .listToString))) [v] k s) =
        8 * 2 + 4 * (((s.elems? v).map List.length).getD 0 + 0) + 0 := rfl
    rw [← strFlag_true]
    have hc' : ({ m with val := fa m.heap m.args } : Machine).top.toNat +
        (cs.length + 23) / 24 + 1 ≤ m.top.toNat +
          stepCost strCost (.apply (.proc tag (.prim (.strings .listToString))) [v] k s) := by
      rw [hcost, hcl]; show m.top.toNat + _ + 1 ≤ _; omega
    have hx1 : Ext m { m with val := fa m.heap m.args } :=
      (Ext.refl he.inv he.live).congr rfl rfl rfl rfl rfl rfl rfl rfl
    have he1 : EvalOk φ T { m with val := fa m.heap m.args } s := he.of_regs _ m.mode
    exact fillEnd (m1 := { m with val := fa m.heap m.args }) (l := fa m.heap m.args) hT hw hk hx1
      rfl he1 hch hlen hcar hasc hc'

/-- `string` (§6.7) returns a fresh mutable string of its arguments, which are characters, and
signals an error of type when one of them is no character.  The machine first copies the
arguments, whose list holds the last first, into a fresh list in their order. -/
theorem str_string : StrSim .string := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .string) =
      if !(Strings.charListCount m.heap m.cap m.args).2 then fail m (S_ERROR + M_TYPE) 0
      else
        { Strings.fillFromList
            (Strings.newString (Strings.reverseList m m.args)
              (Strings.charListCount m.heap m.cap m.args).1 0 MUTABLE)
            (Strings.newString (Strings.reverseList m m.args)
              (Strings.charListCount m.heap m.cap m.args).1 0 MUTABLE).val
            (Strings.reverseList m m.args).val with
          val := (Strings.newString (Strings.reverseList m m.args)
            (Strings.charListCount m.heap m.cap m.args).1 0 MUTABLE).val,
          mode := RETURN } := rfl
  have e1 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .string args k s =
      (match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .string args s with
        | .ok (v, s) => Config.ret v k s
        | .error f => .fault f) := rfl
  have e2 : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .string args s =
      (match Demos.Scheme.Semantics.Strings.charsOf args with
        | some cs => .ok (Demos.Scheme.Semantics.Strings.newString s cs true)
        | none => .error (.error .wrongType)) := rfl
  rw [hm, e1, e2]
  obtain ⟨is, hch, hcars⟩ := ha.chain
  have hlt := hch.length_le_top
  obtain ⟨hcnt2, hcnt1⟩ := charListCount_chain hch (cap := m.cap)
    (by have := he.inv.top_le; omega) he.inv.cap_le
  have hall : is.all (fun i => isChar (m.heap[i]!).a) = args.all Str.isCharVal := by
    rw [Forall₂.all_eq (fun _ _ hr => Str.isChar_eq hr) hcars, List.all_reverse]
  have hlenr : is.length = args.length := by rw [hcars.length_eq, List.length_reverse]
  cases hq : Demos.Scheme.Semantics.Strings.charsOf args with
  | none =>
    rw [hcnt2, hall, charsOf_none hq]
    exact Str.wrongType he hw
  | some cs =>
    have hes := charsOf_some hq
    have h2 : (Strings.charListCount m.heap m.cap m.args).2 = true := by
      rw [hcnt2, hall, hes]; exact all_isChar_map cs
    have hlenis : is.length = cs.length := by rw [hlenr, hes, List.length_map]
    have h1 := hcnt1 (by rw [← hcnt2]; exact h2)
    rw [h2, h1, hlenis]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .string))) args k s) =
        8 * (args.length + 1) + 4 * copyLen s args + 0 := rfl
    rw [show Strings.reverseList m m.args = reverseOnto m m.args NILV from rfl, ← strFlag_true]
    rcases reverseOnto_spec he.inv he.live hch (acc := NILV) with
      ⟨hc1, hx1, hsr, htop1, hfp, hhead⟩ | ⟨hcap, hst, _, hr, _⟩
    · have h24 : m.top.toNat + is.length ≤ 2 ^ 24 := by
        have := he.inv.top_le; have := he.inv.cap_le; rcases hc1 with h | h <;> omega
      have hchT := Chain.ofFresh he.inv.top_pos is.length hfp h24
        (reverseOnto m m.args NILV).top.toNat (by omega)
      rw [← hhead] at hchT
      have hk1 : (reverseOnto m m.args NILV).k = m.k := by unfold SameRegs at hsr; rw [hsr]
      refine fillEnd hT hw hk hx1 hk1 (hx1.evalOk hT he) hchT
        (by rw [freshSlots_length, hlenis]) (fun j hj => ?_) (fun c hc' => ?_) ?_
      · rw [freshSlots_length] at hj
        rw [freshSlots_get hj, hfp _ (by omega)]
        show (m.heap[is[is.length - 1 - j]!]!).a = _
        have hv := Forall₂.get hcars (is.length - 1 - j) (by omega)
        rw [getElem!_reverse_lt (by omega), hes, List.length_map,
          show cs.length - 1 - (is.length - 1 - j) = j by omega, getElem!_map_lt (by omega)] at hv
        exact (Str.char_inv hv).1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        have hv := Forall₂.get hcars (is.length - 1 - j) (by omega)
        rw [getElem!_reverse_lt (by omega), hes, List.length_map,
          show cs.length - 1 - (is.length - 1 - j) = j by omega, getElem!_map_lt hj,
          getElem!_pos cs j hj] at hv
        exact (Str.char_inv hv).2
      · rw [hcost, htop1]; omega
    · have hs2 := newString_stays (M := reverseOnto m m.args NILV) (by rw [hst]; decide)
        (UInt64.ofNat cs.length) 0 (strFlag true)
      obtain ⟨H', hH'⟩ := fillFromList_heap
        (Strings.newString (reverseOnto m m.args NILV) (UInt64.ofNat cs.length) 0 (strFlag true))
        (Strings.newString (reverseOnto m m.args NILV) (UInt64.ofNat cs.length) 0
          (strFlag true)).val
        (reverseOnto m m.args NILV).val
      rw [hH']
      exact space (by show (Strings.newString _ _ _ _).status = _; rw [hs2.1, hst])
        (evalRegs_trans hr (evalRegs_trans hs2.2 ⟨rfl, rfl, rfl, rfl⟩))
        (by rw [hcost]; omega)


/-! ## `make-string` -/

/-- `make-string` (§6.7) returns a fresh mutable string of the given length filled with the given
character or with spaces, and signals an error of type on another length or fill. -/
theorem str_makeString : StrSim .makeString := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .makeString) =
      if (!isFix (if m.nargs == 2 then (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)
            else fa m.heap m.args) ||
          (m.nargs == 2 && !isChar (fa m.heap m.args)) ||
          decide (fixVal (if m.nargs == 2 then
            (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) else fa m.heap m.args) < 0))
          = true then fail m (S_ERROR + M_TYPE) 0
      else
        { Strings.newString m (fixVal (if m.nargs == 2 then
              (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)
            else fa m.heap m.args)).toUInt64
            (if m.nargs == 2 then charCode (fa m.heap m.args) else 32) MUTABLE with
          mode := RETURN } := rfl
  have hlen : args.length = 1 ∨ args.length = 2 := by
    have : (1 ≤ args.length && args.length ≤ 2) = true := hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
  have e1 : ∀ vs : List Val, Demos.Scheme.Semantics.Strings.apply
      Demos.Scheme.Semantics.Numeric.fixnum .makeString vs k s =
      (match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .makeString vs s with
        | .ok (v, s) => Config.ret v k s
        | .error f => .fault f) := fun _ => rfl
  rw [hm, ← strFlag_true]
  obtain ⟨a, rfl⟩ | ⟨a, b, rfl⟩ : (∃ a, args = [a]) ∨ ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hlen
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, b, rfl⟩
    · simp at hlen
  · have h2 : (m.nargs == 2) = false := by rw [hn]; rfl
    simp only [h2, Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false]
    have hx := Str.arg1 ha
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .makeString))) [a] k s) =
        8 * 2 + 4 * copyLen s [a] + strShare .makeString [a] s := rfl
    cases hia : Str.isIntVal a with
    | false =>
      rw [Str.isFix_eq hx, hia, e1]
      have href : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .makeString [a] s = .error (.error .wrongType) := by
        cases a <;> first | rfl | simp [Str.isIntVal] at hia
      rw [href]
      simp only [Bool.not_false, Bool.true_or, ite_true]
      exact Str.wrongType he hw
    | true =>
      obtain ⟨n, rfl⟩ : ∃ n, a = .int n := by
        cases a <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hia
      obtain ⟨hxw, h1, h2'⟩ := Str.int_inv hx
      rw [hxw, isFix_fixWord, fixVal_fixWord h1 h2', e1]
      have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .makeString [.int n] s =
          if 0 ≤ n then .ok (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat 32)
            true) else .error (.error .wrongType) := rfl
      rw [hsim]
      simp only [Bool.not_true, Bool.false_or]
      have hmax : n ≤ 2 ^ 61 := by
        unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2'; omega
      by_cases hn0 : 0 ≤ n
      · have hd : decide (Int64.ofInt n < 0) = false := by
          rw [decide_eq_false_iff_not, ofInt_lt_zero h1 h2']; omega
        rw [ite_eq_left hn0, hd, int64_ofInt_toUInt64 hn0 h2',
          show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl]
        simp only [Bool.false_eq_true, ite_false]
        exact makeEnd hT hw hk he (by decide) (by omega)
          (by rw [hcost]; show _ ≤ _ + ((n.toNat + 23) / 24 + 1); omega)
      · have hd : decide (Int64.ofInt n < 0) = true := by
          rw [decide_eq_true_iff, ofInt_lt_zero h1 h2']; omega
        rw [ite_eq_right hn0, hd]
        exact Str.wrongType he hw
  · have h2 : (m.nargs == 2) = true := by rw [hn]; rfl
    simp only [h2, ite_true, Bool.true_and]
    obtain ⟨hy, hx⟩ := Str.args2 ha
    have hge : (m.nargs ≥ 2) := by rw [hn]; show UInt64.ofNat 2 ≥ 2; decide
    rw [ite_eq_left hge]
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .makeString))) [a, b] k s) =
        8 * 3 + 4 * copyLen s [a, b] + strShare .makeString [a, b] s := rfl
    cases hia : Str.isIntVal a with
    | false =>
      rw [Str.isFix_eq hy, hia, e1]
      have href : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .makeString [a, b] s = .error (.error .wrongType) := by
        cases a <;> first | rfl | simp [Str.isIntVal] at hia
      rw [href]
      simp only [Bool.not_false, Bool.true_or, ite_true]
      exact Str.wrongType he hw
    | true =>
      obtain ⟨n, rfl⟩ : ∃ n, a = .int n := by
        cases a <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hia
      obtain ⟨hyw, h1, h2'⟩ := Str.int_inv hy
      rw [hyw, isFix_fixWord, fixVal_fixWord h1 h2', e1]
      simp only [Bool.not_true, Bool.false_or]
      cases hib : Str.isCharVal b with
      | false =>
        rw [Str.isChar_eq hx, hib]
        have href : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
            .makeString [.int n, b] s = .error (.error .wrongType) := by
          cases b <;> first | rfl | simp [Str.isCharVal] at hib
        rw [href]
        simp only [Bool.not_false, Bool.true_or, ite_true]
        exact Str.wrongType he hw
      | true =>
        obtain ⟨c, rfl⟩ : ∃ c, b = .char c := by
          cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isCharVal] at hib
        obtain ⟨hxw, hc128⟩ := Str.char_inv hx
        rw [hxw, Str.isChar_charWord, Str.charCode_charWord]
        have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
            .makeString [.int n, .char c] s =
            if 0 ≤ n then .ok (Demos.Scheme.Semantics.Strings.newString s
              (List.replicate n.toNat c) true) else .error (.error .wrongType) := rfl
        rw [hsim]
        simp only [Bool.not_true, Bool.false_or]
        have hmax : n ≤ 2 ^ 61 := by
          unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2'; omega
        by_cases hn0 : 0 ≤ n
        · have hd : decide (Int64.ofInt n < 0) = false := by
            rw [decide_eq_false_iff_not, ofInt_lt_zero h1 h2']; omega
          rw [ite_eq_left hn0, hd, int64_ofInt_toUInt64 hn0 h2']
          simp only [Bool.false_eq_true, ite_false]
          exact makeEnd hT hw hk he hc128 (by omega)
            (by rw [hcost]; show _ ≤ _ + ((n.toNat + 23) / 24 + 1); omega)
        · have hd : decide (Int64.ofInt n < 0) = true := by
            rw [decide_eq_true_iff, ofInt_lt_zero h1 h2']; omega
          rw [ite_eq_right hn0, hd]
          exact Str.wrongType he hw


/-! ## `substring` -/

/-- `substring` (§6.7) returns a fresh mutable string of the characters of a string between two
indices, signals an error of type on arguments of other types, and an error of index when the
indices are not ordered within the string. -/
theorem str_substring : StrSim .substring := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨sv, av, bv, rfl⟩ := Str.three rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hz, hy, hx⟩ := Str.args3 ha
  have hm : Strings.stringsApply names m (strCode .substring) =
      if (!(isKind m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
            K_STRING && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) &&
            isFix (fa m.heap m.args))) = true then fail m (S_ERROR + M_TYPE) 0
      else if (decide (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) < 0) ||
          decide (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) >
            fixVal (fa m.heap m.args)) ||
          decide ((fixVal (fa m.heap m.args)).toUInt64 >
            (if (isKind m.heap
                  (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
                K_STRING && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) &&
                isFix (fa m.heap m.args)) = true then
              fa m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
            else 0))) = true then fail m (S_ERROR + M_INDEX) 0
      else
        { Strings.copyBytes
            (Strings.newString m (fixVal (fa m.heap m.args) -
              fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 0 MUTABLE)
            (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
            (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64
            (Strings.newString m (fixVal (fa m.heap m.args) -
              fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 0
                MUTABLE).val 0
            (fixVal (fa m.heap m.args) -
              fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 with
          val := (Strings.newString m (fixVal (fa m.heap m.args) -
              fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 0
                MUTABLE).val,
          mode := RETURN } := rfl
  have h3 : (m.nargs == 3) = true := by rw [hn]; rfl
  have hge : (m.nargs ≥ 2) := by rw [hn]; show UInt64.ofNat 3 ≥ 2; decide
  rw [hm, h3, ite_eq_left hge]
  simp only [ite_true]
  rw [Str.isString_eq hz, Str.isFix_eq hy, Str.isFix_eq hx]
  cases hok : (Str.isStrVal sv && Str.isIntVal av && Str.isIntVal bv) with
  | false =>
    rw [substring_wrong hok]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨tg, ls, mu, rfl⟩ : ∃ tg ls mu, sv = .str tg ls mu := by
      cases sv <;> first | exact ⟨_, _, _, rfl⟩ | simp [Str.isStrVal] at hok
    obtain ⟨a, rfl⟩ : ∃ a, av = .int a := by
      cases av <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal, Str.isStrVal] at hok
    obtain ⟨b, rfl⟩ : ∃ b, bv = .int b := by
      cases bv <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal, Str.isStrVal] at hok
    obtain ⟨hyw, ha1, ha2⟩ := Str.int_inv hy
    obtain ⟨hxw, hb1, hb2⟩ := Str.int_inv hx
    obtain ⟨i, cs, hsh, _, _, hrd, hasc, _⟩ := hz.strRead he.store
    have hbl := chars_length s ls
    rw [hyw, hxw, fixVal_fixWord ha1 ha2, fixVal_fixWord hb1 hb2, hrd.len,
      substring_index ha1 ha2 hb1 hb2 (by have := hrd.lt; omega), hbl]
    have e1 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .substring [.str tg ls mu, .int a, .int b] k s =
        (match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
            .substring [.str tg ls mu, .int a, .int b] s with
          | .ok (v, s) => Config.ret v k s
          | .error f => .fault f) := rfl
    have e2 : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .substring [.str tg ls mu, .int a, .int b] s =
        if 0 ≤ a ∧ a ≤ b ∧ b ≤ (ls.length : Int) then
          .ok (Demos.Scheme.Semantics.Strings.newString s
            (((Demos.Scheme.Semantics.Strings.chars s ls).drop a.toNat).take (b - a).toNat) true)
        else .error (.error .index) := rfl
    rw [e1, e2]
    by_cases hidx : 0 ≤ a ∧ a ≤ b ∧ b ≤ (ls.length : Int)
    · rw [decide_eq_true hidx, ite_eq_left hidx]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hba : 0 ≤ b - a := by omega
      have hba2 : b - a ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
        unfold Demos.Scheme.Semantics.Numeric.fixnumMax at hb2 ⊢; omega
      rw [← Int64.ofInt_sub, int64_ofInt_toUInt64 hba hba2, int64_ofInt_toUInt64 hidx.1 ha2,
        ← strFlag_true]
      have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .substring)))
          [.str tg ls mu, .int a, .int b] k s) =
          8 * 4 + 4 * copyLen s [.str tg ls mu, .int a, .int b] + ((ls.length + 23) / 24 + 1) := rfl
      exact copyEnd hT hw hk he (by rw [hbl]; exact hsh) hrd.bytes hasc
        (by rw [hbl]; omega) (by rw [hcost]; omega)
    · rw [decide_eq_false hidx, ite_eq_right hidx]
      simp only [Bool.not_false, ite_true]
      exact Str.index he hw


/-! ## `string-append` -/

/-- `string-append` (§6.7) returns a fresh mutable string of the characters of its arguments, which
are strings, in order, and signals an error of type when one of them is no string.  The machine adds
the lengths of the arguments, then copies them, the last first, each before the bytes copied so
far. -/
theorem str_stringAppend : StrSim .stringAppend := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm : Strings.stringsApply names m (strCode .stringAppend) =
      if (!(LeanExe.repeatWhile 16777216 (m.args, (0 : UInt64), true)
          (fun st => st.2.2 && isPair m.heap st.1) (sumStep m.heap)).2.2) = true then
        fail m (S_ERROR + M_TYPE) 0
      else
        { (LeanExe.repeatWhile 16777216
            (Strings.newString m (LeanExe.repeatWhile 16777216 (m.args, (0 : UInt64), true)
                (fun st => st.2.2 && isPair m.heap st.1) (sumStep m.heap)).2.1 0 MUTABLE, m.args,
              (LeanExe.repeatWhile 16777216 (m.args, (0 : UInt64), true)
                (fun st => st.2.2 && isPair m.heap st.1) (sumStep m.heap)).2.1)
            appendCond
            (appendStep (Strings.newString m (LeanExe.repeatWhile 16777216
              (m.args, (0 : UInt64), true) (fun st => st.2.2 && isPair m.heap st.1)
                (sumStep m.heap)).2.1 0 MUTABLE).val)).1 with
          val := (Strings.newString m (LeanExe.repeatWhile 16777216 (m.args, (0 : UInt64), true)
            (fun st => st.2.2 && isPair m.heap st.1) (sumStep m.heap)).2.1 0 MUTABLE).val,
          mode := RETURN } := rfl
  have e1 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .stringAppend args k s =
      (match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .stringAppend args s with
        | .ok (v, s) => Config.ret v k s
        | .error f => .fault f) := rfl
  have e2 : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .stringAppend args s =
      (match args.mapM (Demos.Scheme.Semantics.Strings.strOf s) with
        | some css => .ok (Demos.Scheme.Semantics.Strings.newString s css.flatten true)
        | none => .error (.error .wrongType)) := rfl
  rw [hm, e1, e2, mapM_strOf]
  obtain ⟨is, hch, hcars⟩ := ha.chain
  obtain ⟨hR2, hR1⟩ := sum_spec he.store hch hcars
  rw [List.all_reverse] at hR2 hR1
  have hargs : ∀ v ∈ args, ∃ u, ValRep φ m.heap m.top.toNat T u v := fun v hv => by
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem (List.mem_reverse.mpr hv)
    have := Forall₂.get hcars q (by rw [hcars.length_eq]; exact hq)
    rw [getElem!_pos args.reverse q hq, e] at this
    exact ⟨_, this⟩
  cases hall : args.all Str.isStrVal with
  | false =>
    rw [hR2, hall]
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact Str.wrongType he hw
  | true =>
    rw [hR1 hall, hR2, hall]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    have hflat : flatTail (args.reverse.map (bytesOf s)) args.reverse.length =
        (args.map (bytesOf s)).flatten := by
      unfold flatTail
      rw [List.take_of_length_le (by simp), List.map_reverse, List.reverse_reverse]
    rw [hflat, ← strFlag_true]
    have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .stringAppend))) args k s) =
        8 * (args.length + 1) + 4 * copyLen s args +
          (((args.map (bytesOf s)).flatten).length + 23) / 24 + 1 := by
      show _ + _ + strSlots (args.map strLength).sum = _
      rw [List.length_flatten, List.map_map]
      have : strLength = List.length ∘ bytesOf s := funext fun v => strLength_bytesOf s v
      rw [← this]; rfl
    have hasc : ∀ c ∈ (args.map (bytesOf s)).flatten, c < 128 := fun c hc' => by
      obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      obtain ⟨u, hu⟩ := hargs v hv
      obtain ⟨_, _, _, _, _, _, ha'⟩ := str_word he.store hu (List.all_eq_true.mp hall v hv)
      exact ha' c hcl
    have hle : ((args.map (bytesOf s)).flatten).length ≤ (args.map (bytesOf s)).length * 2 ^ 32 :=
      flatten_length_le _ fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        obtain ⟨u, hu⟩ := hargs v hv
        exact bytesOf_lt he.store hu
    have hn24 := hch.length_lt
    rw [hcars.length_eq, List.length_reverse] at hn24
    rw [List.length_map] at hle
    obtain ⟨hs1, hr1⟩ := fail_space he.live
    have hstop : ∀ M : Machine, M.status = S_SPACE → ∀ l n : UInt64,
        appendCond (M, l, n) = false := fun M hM l n => by
      unfold appendCond; rw [show M.status = S_SPACE from hM]; rfl
    by_cases h32 : ((args.map (bytesOf s)).flatten).length < 2 ^ 32
    · rcases newString_fresh he.inv he.live h32 (b := 0) (by decide) true with
        ⟨hcap, hfail⟩ | ⟨hcap, H, T', hM, hT', hx2, hf, hfn⟩
      · rw [hfail, repeatWhile_stop0 (hstop _ hs1 _ _)]
        exact space hs1 (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩) (by rw [hcost]; omega)
      · rw [hM]
        have hval : ({ m with
              heap := H, top := T',
              val := ref (m.top.toNat + (((args.map (bytesOf s)).flatten).length + 23) / 24) } :
              Machine).val =
            ref (m.top.toNat + (((args.map (bytesOf s)).flatten).length + 23) / 24) := rfl
        rw [hval]
        have hpos := he.inv.top_pos
        have hcl := he.inv.cap_le
        have hshD := hf.shape hpos rfl h32 (T := T'.toNat) (by omega) (by omega)
        have hfc := freshChunks hx2 hf (by omega)
        have hhd : m.top.toNat + (((args.map (bytesOf s)).flatten).length + 23) / 24 ∉
            freshSlots m.top.toNat ((((args.map (bytesOf s)).flatten).length + 23) / 24) :=
          fun h => by have := (mem_freshSlots.mp h).2; omega
        obtain ⟨H', hloop, hHs', hout, hka, hfn'⟩ := copies_spec
          (M := { m with
            heap := H, top := T',
            val := ref (m.top.toNat + (((args.map (bytesOf s)).flatten).length + 23) / 24) })
          he.store hch hcars (by rw [List.all_reverse]; exact hall) he.live hx2.agree
          (fun x hx => ⟨(hfc x hx).1.1, (hfc x hx).2⟩) hshD.chain.1 hshD.chain.2
          (freshSlots_nodup _ _) hhd (by omega) (by rw [hflat, freshSlots_length]; omega)
          (by rw [hflat]; exact h32) hfn (fun p => by split <;> rfl)
        rw [hflat] at hloop hfn'
        rw [hloop]
        have hx3 := Ext.write hx2 hHs' hka hout fun x hx => (hfc x hx).1
        have hf' := hf.congr hka (by rw [hout _ hhd])
        have hb : ChunkChars H' (freshSlots m.top.toNat
            ((((args.map (bytesOf s)).flatten).length + 23) / 24)) (args.map (bytesOf s)).flatten :=
          hfn'.toChars (by rw [freshSlots_length]; omega) fun p hp => by rw [ite_eq_left hp]
        exact freshEnd hT hw hk (Ext.refl he.inv he.live) rfl he rfl h32 hasc hx3 rfl hT' hf' hb
          (by show T'.toNat ≤ _; rw [hcost]; omega)
    · rw [newString_big he.inv he.live (by omega) (by omega), repeatWhile_stop0 (hstop _ hs1 _ _)]
      have := he.inv.cap_le
      exact space hs1 (evalRegs_trans hr1 ⟨rfl, rfl, rfl, rfl⟩) (by rw [hcost]; omega)

end Demos.Scheme.Refinement
