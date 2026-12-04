module

public import Demos.Scheme.Refinement.EvalAppend

@[expose] public section

/-! `list->vector` (§6.8): a fresh mutable vector of the elements of a proper list.  The machine
allocates the chunks from the last to the first, three elements to a chunk, at the slots of its
next allocations, each chunk linked to the one allocated before it, and then the vector's header,
whose chunk list therefore starts at the first chunk.  The reference allocates the vector's
identity and then a location for each element, which the map places on the header and on the
chunks' payload fields. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The count of a chain's pairs within the fuel. -/
theorem count_chain {h : Array Slot} {t : Nat} {l fuel : UInt64} {is : List Nat}
    (hc : Chain h t l is) (hf : is.length ≤ fuel.toNat) :
    (LeanExe.repeatWhile fuel (l, (0 : UInt64)) (fun s => isPair h s.1)
      (fun s => (fb h s.1, s.2 + 1))).2 = UInt64.ofNat is.length := by
  have hn := hc.length_lt
  let I : Nat → UInt64 × UInt64 → Prop := fun j st =>
    j ≤ is.length ∧ st = (chainWord is j, UInt64.ofNat j)
  have h0 : I 0 (l, 0) := ⟨Nat.zero_le _, by rw [hc.get.1]; rfl⟩
  have hs : ∀ j st, j < fuel.toNat → I j st → isPair h st.1 = true →
      I (j + 1) (fb h st.1, st.2 + 1) := by
    rintro j st _ ⟨_, rfl⟩ hp
    rw [isPair_chainWord hc] at hp
    have hjn : j < is.length := of_decide_eq_true hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hjn
    refine ⟨hjn, ?_⟩
    rw [chainWord_lt hjn, fb_ref _ ho.lt, hnext]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
      show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨j, hj, ⟨hjl, hst⟩, hcond⟩ := LeanExe.Dialect.repeatWhile_steps I h0 hs
  have hje : j = is.length := by
    by_contra hne
    have hlt : j < is.length := by omega
    have := hcond (by omega)
    rw [hst, isPair_chainWord hc, decide_eq_true hlt] at this
    cases this
  rw [hst, hje]

/-- The payload word of element `j` of a vector of `n` elements copied from the chain `is`. -/
def elemWord (h : Array Slot) (is : List Nat) (n j : Nat) : UInt64 :=
  if j < n then (h[is[j]!]!).a else 0

/-- The chunk that the `q`-th step of `listToVector` allocates from `m` for `list->vector`, which
flags every chunk of the mutable vector: it links to the chunk of the step before, at the slot of
allocation `q - 1`, and holds the elements of chunk `C - 1 - q`. -/
def chunkSlot (h : Array Slot) (is : List Nat) (m : Machine) (n C q : Nat) : Slot :=
  ⟨mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE, if q = 0 then NONE else ref (Fresh m (q - 1)),
    elemWord h is n (3 * (C - 1 - q)), elemWord h is n (3 * (C - 1 - q) + 1),
    elemWord h is n (3 * (C - 1 - q) + 2)⟩

/-- One step of the loop of `listToVector` with the mutability flag `flag`. -/
def chunkStep (flag lst n chunks : UInt64) (i : UInt64) (st : Machine × UInt64) :
    Machine × UInt64 :=
  let c := chunks - 1 - i
  let e0 := LeanExe.repeatWhile (3 * c) lst (fun _ => true) fun l => fb st.1.heap l
  let e1 := fb st.1.heap e0
  let e2 := fb st.1.heap e1
  let m := allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| flag) st.2 (fa st.1.heap e0)
    (if 3 * c + 1 < n then fa st.1.heap e1 else 0) (if 3 * c + 2 < n then fa st.1.heap e2 else 0)
  (m, m.val)

theorem listToVector_eq (m : Machine) (lst flag : UInt64) :
    listToVector m lst flag =
      let n := (LeanExe.repeatWhile m.cap (lst, (0 : UInt64)) (fun s => isPair m.heap s.1)
        (fun s => (fb m.heap s.1, s.2 + 1))).2
      let st := LeanExe.loop ((n + 2) / 3) (m, NONE) (chunkStep flag lst n ((n + 2) / 3))
      allocSlot st.1 (mkKind K_VECTOR 0 0 ||| flag) n st.2 0 0 := rfl

theorem ofNat_toNat24 {a : Nat} (ha : a < 2 ^ 24) : (UInt64.ofNat a).toNat = a :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

/-- The words of the chunk of a step, read from an arena that agrees with the start on the slots
in use. -/
theorem chunk_words {m : Machine} {H : Array Slot} {lst : UInt64} {is : List Nat}
    (hc : Chain m.heap m.top.toNat lst is)
    (hag : ∀ x, Used m.heap m.top.toNat x → H[x]! = m.heap[x]!)
    {N c : Nat} (hN : N = is.length) (hc3 : 3 * c < N) :
    let e0 := LeanExe.repeatWhile (3 * UInt64.ofNat c) lst (fun _ => true) fun l => fb H l
    fa H e0 = elemWord m.heap is N (3 * c) ∧
    (if 3 * UInt64.ofNat c + 1 < UInt64.ofNat N then fa H (fb H e0) else 0) =
      elemWord m.heap is N (3 * c + 1) ∧
    (if 3 * UInt64.ofNat c + 2 < UInt64.ofNat N then fa H (fb H (fb H e0)) else 0) =
      elemWord m.heap is N (3 * c + 2) := by
  intro e0
  have hn := hc.length_lt
  have hcH : Chain H m.top.toNat lst is := hc.agree hag le_rfl
  have h3 : 3 * UInt64.ofNat c = UInt64.ofNat (3 * c) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, ofNat_toNat24 (by omega), ofNat_toNat24 (by omega),
      show (3 : UInt64).toNat = 3 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have he0 : e0 = chainWord is (3 * c) := by
    show LeanExe.repeatWhile _ _ _ _ = _
    rw [h3]; exact walk_cdrs hcH (by omega)
  have hcar : ∀ j < is.length, fa H (chainWord is j) = (m.heap[is[j]!]!).a := by
    intro j hj
    obtain ⟨ho, hk, _⟩ := hc.get.2 j hj
    rw [chainWord_lt hj, fa_ref _ ho.lt, hag _ (ho.used (by rw [hk]; decide))]
  have hcdr : ∀ j < is.length, fb H (chainWord is j) = chainWord is (j + 1) := by
    intro j hj
    obtain ⟨ho, hk, hnext⟩ := hc.get.2 j hj
    rw [chainWord_lt hj, fb_ref _ ho.lt, hag _ (ho.used (by rw [hk]; decide)), hnext]
  have hlt : ∀ a : Nat, a < 2 ^ 24 → (3 * UInt64.ofNat c + UInt64.ofNat a <
      UInt64.ofNat N) = (3 * c + a < N) := by
    intro a ha
    apply propext
    show (3 * UInt64.ofNat c + UInt64.ofNat a).toNat < (UInt64.ofNat N).toNat ↔ _
    rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat24 (by omega), ofNat_toNat24 ha,
      ofNat_toNat24 (by omega), show (3 : UInt64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (a := 3 * c) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [he0, hcar _ (by omega)]; unfold elemWord; rw [if_pos hc3]
  · have e := hlt 1 (by decide)
    rw [show (UInt64.ofNat 1) = 1 from rfl] at e
    unfold elemWord
    by_cases h1 : 3 * c + 1 < N
    · rw [if_pos (show 3 * UInt64.ofNat c + 1 < UInt64.ofNat N from by rw [e]; exact h1),
        if_pos h1, he0, hcdr _ (by omega), hcar _ (by omega)]
    · rw [if_neg (show ¬ 3 * UInt64.ofNat c + 1 < UInt64.ofNat N from by rw [e]; exact h1),
        if_neg h1]
  · have e := hlt 2 (by decide)
    rw [show (UInt64.ofNat 2) = 2 from rfl] at e
    unfold elemWord
    by_cases h2 : 3 * c + 2 < N
    · rw [if_pos (show 3 * UInt64.ofNat c + 2 < UInt64.ofNat N from by rw [e]; exact h2),
        if_pos h2, he0, hcdr _ (by omega), hcdr _ (by omega), hcar _ (by omega)]
    · rw [if_neg (show ¬ 3 * UInt64.ofNat c + 2 < UInt64.ofNat N from by rw [e]; exact h2),
        if_neg h2]

theorem chunks_toNat {N : Nat} (hN : N < 2 ^ 24) :
    ((UInt64.ofNat N + 2) / 3).toNat = (N + 2) / 3 := by
  rw [UInt64.toNat_div, UInt64.toNat_add, ofNat_toNat24 hN, show (2 : UInt64).toNat = 2 from rfl,
    show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- The loop of `listToVector` allocates the `C` chunks of a list of `N` elements at the slots of
the next `C` allocations, or runs out of space when fewer than `C` slots are free. -/
theorem chunks_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {lst : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat lst is) :
    let st := LeanExe.loop ((UInt64.ofNat is.length + 2) / 3) (m, NONE)
      (chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3))
    ((is.length + 2) / 3 ≤ room m ∧ Allocs m st.1 ((is.length + 2) / 3) ∧ Inv st.1 ∧
      (∃ H T V F N, st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N }) ∧
      (∀ q < (is.length + 2) / 3, st.1.heap[Fresh m q]! =
        chunkSlot m.heap is m is.length ((is.length + 2) / 3) q) ∧
      st.2 = (if (is.length + 2) / 3 = 0 then NONE else
        ref (Fresh m ((is.length + 2) / 3 - 1)))) ∨
    (room m < (is.length + 2) / 3 ∧ st.1.status = S_SPACE ∧ Inv st.1 ∧ room st.1 = 0 ∧
      (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧
      st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree) := by
  intro st
  obtain ⟨N, hN⟩ : ∃ N, N = is.length := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (N + 2) / 3 := ⟨_, rfl⟩
  have hn := hc.length_lt
  have hK : ((UInt64.ofNat is.length + 2) / 3).toNat = C := by
    rw [chunks_toNat hn, ← hN, ← hC]
  let P : Nat → Machine × UInt64 → Prop := fun j st =>
    (st.2 = (if j = 0 then NONE else ref (Fresh m (j - 1))) ∧ Allocs m st.1 j ∧ Inv st.1 ∧
      (∃ H T V F N, st.1 = { m with heap := H, top := T, val := V, free := F, nfree := N }) ∧
      (∀ q < j, st.1.heap[Fresh m q]! = chunkSlot m.heap is m N C q)) ∨
    (room m < C ∧ st.1.status = S_SPACE ∧ Inv st.1 ∧ room st.1 = 0 ∧
      (∀ x, Used m.heap m.top.toNat x → st.1.heap[x]! = m.heap[x]!) ∧
      st.1 = spaceOf m st.1.heap st.1.top st.1.val st.1.free st.1.nfree)
  have h0 : P 0 (m, NONE) :=
    Or.inl ⟨rfl, Allocs.refl m, hm, ⟨m.heap, m.top, m.val, m.free, m.nfree, rfl⟩,
      fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  have hs : ∀ j s, j < ((UInt64.ofNat is.length + 2) / 3).toNat → P j s →
      P (j + 1) (chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)
        (UInt64.ofNat j) s) := by
    rintro j ⟨M, a⟩ hjK (⟨ha, hA, hMi, ⟨H, T, V, F, N', hMe⟩, hq⟩ | ⟨hlt, hst, hMi, hr0, hag, hsp⟩)
    · simp only at ha hA hMi hMe hq
      subst ha
      rw [hK] at hjK
      have hag' : ∀ x, Used m.heap m.top.toNat x → M.heap[x]! = m.heap[x]! :=
        fun x hx => hA.used hm hx
      have hMs : M.status = 0 := by rw [hMe]; exact hl
      have hK1 : (1 : UInt64) ≤ (UInt64.ofNat is.length + 2) / 3 := by
        rw [UInt64.le_iff_toNat_le, hK]; show 1 ≤ C; omega
      have hs1 : ((UInt64.ofNat is.length + 2) / 3 - 1).toNat = C - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ hK1, hK]; rfl
      have hj1 : UInt64.ofNat j ≤ (UInt64.ofNat is.length + 2) / 3 - 1 := by
        rw [UInt64.le_iff_toNat_le, hs1, ofNat_toNat24 (by omega)]; omega
      have hcq : (UInt64.ofNat is.length + 2) / 3 - 1 - UInt64.ofNat j =
          UInt64.ofNat (C - 1 - j) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ hj1, hs1, ofNat_toNat24 (by omega),
          ofNat_toNat24 (by omega)]
      have h3c : 3 * (C - 1 - j) < N := by omega
      obtain ⟨w0, w1, w2⟩ := chunk_words (H := M.heap) hc hag' hN h3c
      have hstep : (chunkStep MUTABLE lst (UInt64.ofNat is.length)
          ((UInt64.ofNat is.length + 2) / 3) (UInt64.ofNat j)
          (M, if j = 0 then NONE else ref (Fresh m (j - 1)))).1 =
          allocSlot M (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) (if j = 0 then NONE else ref (Fresh m (j - 1)))
            (elemWord m.heap is N (3 * (C - 1 - j))) (elemWord m.heap is N (3 * (C - 1 - j) + 1))
            (elemWord m.heap is N (3 * (C - 1 - j) + 2)) := by
        show allocSlot _ _ _ _ _ _ = _
        rw [hcq, ← hN, w0, w1, w2]
      have hval : (chunkStep MUTABLE lst (UInt64.ofNat is.length)
          ((UInt64.ofNat is.length + 2) / 3) (UInt64.ofNat j)
          (M, if j = 0 then NONE else ref (Fresh m (j - 1)))).2 =
          (chunkStep MUTABLE lst (UInt64.ofNat is.length)
          ((UInt64.ofNat is.length + 2) / 3) (UInt64.ofNat j)
          (M, if j = 0 then NONE else ref (Fresh m (j - 1)))).1.val := rfl
      generalize chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)
        (UInt64.ofNat j) (M, if j = 0 then NONE else ref (Fresh m (j - 1))) = st' at hstep hval ⊢
      obtain ⟨M', a'⟩ := st'
      simp only at hstep hval ⊢
      subst hval hstep
      by_cases hr : 0 < room M
      · have hF : Fresh M 0 = Fresh m j := by rw [hA.fresh 0, Nat.zero_add]
        refine Or.inl ⟨?_, hA.step hMi hr _ _ _ _ _, allocSlot_inv hMi (by decide) _ _ _ _, ?_, ?_⟩
        · rw [allocSlot_val hMi hr, hF, ite_eq_right (show ¬ (j + 1 = 0) by omega), Nat.add_sub_cancel]
        · subst hMe
          exact ⟨_, _, _, _, _, allocSlot_ok hMi hr _ _ _ _ _⟩
        · intro q hq'
          rw [allocSlot_get hMi hr, hF]
          by_cases e : q = j
          · subst e; rw [if_pos rfl]; rfl
          · rw [if_neg (fun h' => e (fresh_inj hm h')), hq q (by omega)]
      · have hr0 : room M = 0 := by omega
        have hfl : allocSlot M (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) (if j = 0 then NONE else ref (Fresh m (j - 1)))
            (elemWord m.heap is N (3 * (C - 1 - j))) (elemWord m.heap is N (3 * (C - 1 - j) + 1))
            (elemWord m.heap is N (3 * (C - 1 - j) + 2)) =
            { M with status := S_SPACE, detail := 0, mode := DONE } := by
          rw [allocSlot_full hMi hr0, fail_of_zero hMs]
        rw [hfl]
        refine Or.inr ⟨by have := hA.spent; omega, rfl, hMi.of_eq rfl rfl rfl rfl rfl rfl, hr0,
          hag', ?_⟩
        subst hMe; rfl
    · simp only at hst hMi hr0 hag hsp
      have hstep : (chunkStep MUTABLE lst (UInt64.ofNat is.length)
          ((UInt64.ofNat is.length + 2) / 3) (UInt64.ofNat j) (M, a)).1 = M := by
        show allocSlot M _ _ _ _ _ = M
        rw [allocSlot_full hMi hr0, fail_of_status (by rw [hst]; decide)]
      exact Or.inr ⟨hlt, by rw [hstep]; exact hst, by rw [hstep]; exact hMi,
        by rw [hstep]; exact hr0, by rw [hstep]; exact hag, by rw [hstep]; exact hsp⟩
  have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat is.length + 2) / 3)
    (f := chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)) P h0
    (fun j s hj hP => hs j s hj hP)
  rw [hK] at hfin
  subst hN hC
  rcases hfin with ⟨hw, hA, hinv, hrec, hq⟩ | hF
  · exact Or.inl ⟨by have := hA.spent; omega, hA, hinv, hrec, hq, hw⟩
  · exact Or.inr hF

/-- The kind word of a mutable vector's header. -/
abbrev VECM : UInt64 := mkKind K_VECTOR 0 0 ||| MUTABLE

/-- The links of chunks after the allocation of a string or a vector at the slots `F q`, `q ≤ C`:
the chunk at `F q`, `q < C`, links to the chunk at `F (q - 1)`, the first to `NONE`, and the
header at `F C` to the last chunk.  Every other slot below the new bound is an old slot,
unchanged, and no old slot other than slot 0 links to a new one, so that every new link names a new
slot and no other slot from 1 links to it. -/
theorem ChunkLinks.vector {h h' : Array Slot} {t t' C : Nat} {F : Nat → Nat} (hl : ChunkLinks h t)
    (ht : t ≤ t') (hinj : ∀ q q', q ≤ C → q' ≤ C → F q = F q' → q = q')
    (hF : ∀ q ≤ C, 1 ≤ F q ∧ F q < t' ∧ F q < 2 ^ 61)
    (hold : ∀ x, x < t' → (∀ q ≤ C, x ≠ F q) → x < t ∧ h'[x]! = h[x]!)
    (hfree : ∀ x c, 1 ≤ x → x < t → c < 2 ^ 61 → LinksTo h x c → ∀ q ≤ C, c ≠ F q)
    (hchunk : ∀ q < C, kindByte (h'[F q]!).kind = K_CHUNK ∧
      (h'[F q]!).a = (if q = 0 then NONE else ref (F (q - 1))))
    (hhead : (kindByte (h'[F C]!).kind = K_STRING ∨ kindByte (h'[F C]!).kind = K_VECTOR) ∧
      (h'[F C]!).b = (if C = 0 then NONE else ref (F (C - 1)))) :
    ChunkLinks h' t' := by
  have hnone : NONE = ref 0 := by decide
  have hnew : ∀ q c, q ≤ C → c < 2 ^ 61 → LinksTo h' (F q) c →
      (q = 0 ∧ c = 0) ∨ (0 < q ∧ c = F (q - 1)) := by
    intro q c hq hc hli
    have hw : ∀ w : UInt64, w = (if q = 0 then NONE else ref (F (q - 1))) → w = ref c →
        (q = 0 ∧ c = 0) ∨ (0 < q ∧ c = F (q - 1)) := by
      intro w hw e
      by_cases hq0 : q = 0
      · rw [ite_eq_left hq0, hnone] at hw; rw [hw] at e
        exact Or.inl ⟨hq0, ((ref_inj (by decide) hc).mp e).symm⟩
      · rw [ite_eq_right hq0] at hw; rw [hw] at e
        exact Or.inr ⟨by omega, ((ref_inj (hF (q - 1) (by omega)).2.2 hc).mp e).symm⟩
    by_cases hqC : q < C
    · obtain ⟨hkb, ha⟩ := hchunk q hqC
      rcases hli with ⟨hkb' | hkb', _⟩ | ⟨_, e⟩
      · rw [hkb] at hkb'; exact absurd hkb' (by decide)
      · rw [hkb] at hkb'; exact absurd hkb' (by decide)
      · exact hw _ ha e
    · obtain rfl : q = C := by omega
      obtain ⟨hkb, hb⟩ := hhead
      rcases hli with ⟨_, e⟩ | ⟨hkb', _⟩
      · exact hw _ hb e
      · rcases hkb with hkb | hkb <;> rw [hkb] at hkb' <;> exact absurd hkb' (by decide)
  have hcls : ∀ x, x < t' → (∃ q, q ≤ C ∧ x = F q) ∨ (x < t ∧ h'[x]! = h[x]!) := by
    intro x hx
    by_cases hex : ∃ q, q ≤ C ∧ x = F q
    · exact Or.inl hex
    · exact Or.inr (hold x hx fun q hq e => hex ⟨q, hq, e⟩)
  have hnewU : ∀ q ≤ C, Used h' t' (F q) := fun q hq => ⟨(hF q hq).1, (hF q hq).2.1, by
    by_cases hqC : q < C
    · rw [(hchunk q hqC).1]; decide
    · obtain rfl : q = C := by omega
      rcases hhead.1 with e | e <;> rw [e] <;> decide⟩
  refine ⟨fun i c hi1 hi hc hli => ?_, fun i j c hi1 hj1 hi hj h1 hc hli hlj => ?_⟩
  · rcases hcls i hi with ⟨q, hq, rfl⟩ | ⟨hit, he⟩
    · rcases hnew q c hq hc hli with ⟨_, rfl⟩ | ⟨hq0, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (hnewU (q - 1) (by omega))
    · have hli' := (LinksTo.congr he).mp hli
      rcases hl.1 i c hi1 hit hc hli' with h0 | hu
      · exact Or.inl h0
      · have hct := hu.2.1
        refine Or.inr ⟨hu.1, by omega, ?_⟩
        rw [(hold c (by omega) fun q hq e => hfree i c hi1 hit hc hli' q hq e).2]
        exact hu.2.2
  · rcases hcls i hi with ⟨q, hq, rfl⟩ | ⟨hit, he⟩ <;>
      rcases hcls j hj with ⟨q', hq', rfl⟩ | ⟨hjt, he'⟩
    · rcases hnew q c hq hc hli with ⟨_, rfl⟩ | ⟨hq0, rfl⟩
      · omega
      · rcases hnew q' _ hq' hc hlj with ⟨_, e⟩ | ⟨hq0', e⟩
        · have := (hF (q - 1) (by omega)).1; omega
        · have := hinj _ _ (by omega) (by omega) e; rw [show q = q' by omega]
    · rcases hnew q c hq hc hli with ⟨_, rfl⟩ | ⟨hq0, rfl⟩
      · omega
      · exact absurd rfl (hfree j _ hj1 hjt hc ((LinksTo.congr he').mp hlj) (q - 1) (by omega))
    · rcases hnew q' c hq' hc hlj with ⟨_, rfl⟩ | ⟨hq0, rfl⟩
      · omega
      · exact absurd rfl (hfree i _ hi1 hit hc ((LinksTo.congr he).mp hli) (q' - 1) (by omega))
    · exact hl.2 i j c hi1 hj1 hit hjt h1 hc ((LinksTo.congr he).mp hli)
        ((LinksTo.congr he').mp hlj)

/-- Every link of a slot from 1 below `t` names slot 0 or a slot in use. -/
def LinksUsed (h : Array Slot) (t : Nat) : Prop :=
  ∀ x c, 1 ≤ x → x < t → c < 2 ^ 61 → LinksTo h x c → c = 0 ∨ Used h t c

/-- The chunks that `listToVector` allocated form the vector's chunk list, from the last. -/
theorem chunkList_fresh {h : Array Slot} {T C : Nat} {m : Machine} (hm : Inv m)
    (hslots : ∀ q < C, (h[Fresh m q]!).kind = mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE ∧
      (h[Fresh m q]!).a = (if q = 0 then NONE else ref (Fresh m (q - 1))))
    (hC : C ≤ room m) (hT : ∀ q < C, Fresh m q < T) : ∀ C', C' ≤ C →
    ChunkList h T (chunkOk CH_VALUES true) (if C' = 0 then NONE else ref (Fresh m (C' - 1)))
      (freshSlots m C')
  | 0, _ => trivial
  | C' + 1, hC' => by
    rw [show freshSlots m (C' + 1) = Fresh m C' :: freshSlots m C' by
        simp [freshSlots, List.range_succ],
      ite_eq_right (by omega), Nat.add_sub_cancel]
    obtain ⟨hk, ha⟩ := hslots C' (by omega)
    refine ⟨⟨rfl, fresh_pos hm C', hT C' (by omega), fresh_lt24 hm (by omega)⟩, by rw [hk]; decide,
      hk.trans (ite_eq_left rfl).symm, ?_⟩
    rw [ha]; exact chunkList_fresh hm hslots hC hT C' (by omega)

/-- Chunks at the slots of the first `C` allocations from `m`, each linked to the one allocated
before it and the first of them to `NONE`, form a chain that ends at `NONE`. -/
theorem chunkEnd_fresh {h : Array Slot} {m : Machine} {C : Nat}
    (ha : ∀ q < C, (h[Fresh m q]!).a = (if q = 0 then NONE else ref (Fresh m (q - 1)))) :
    ∀ C', C' ≤ C →
      ChunkEnd h (if C' = 0 then NONE else ref (Fresh m (C' - 1))) (freshSlots m C')
  | 0, _ => if_pos rfl
  | C' + 1, hC' => by
    rw [show freshSlots m (C' + 1) = Fresh m C' :: freshSlots m C' by
        simp [freshSlots, List.range_succ]]
    show ChunkEnd h (h[Fresh m C']!).a (freshSlots m C')
    rw [ha C' (by omega)]
    exact chunkEnd_fresh ha C' (by omega)

/-- The payload words past the `N` elements of the chunks of `listToVector` are 0. -/
theorem NewSlot.chunkSlot_pad {h : Array Slot} {is : List Nat} {m : Machine} {N C j : Nat}
    (hj1 : N ≤ j) (hj2 : j < 3 * C) :
    (chunkSlot h is m N C (C - 1 - j / 3)).field ⟨j % 3 + 1, by omega⟩ = 0 := by
  have e1 : C - 1 - (C - 1 - j / 3) = j / 3 := by omega
  unfold chunkSlot; rw [e1]
  have e2 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases e2 with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e])]
    show elemWord _ _ _ (3 * (j / 3)) = _
    unfold elemWord; rw [ite_eq_right (by omega)]
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e])]
    show elemWord _ _ _ (3 * (j / 3) + 1) = _
    unfold elemWord; rw [ite_eq_right (by omega)]
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e])]
    show elemWord _ _ _ (3 * (j / 3) + 2) = _
    unfold elemWord; rw [ite_eq_right (by omega)]

/-- `listToVector` on a chain of `N` pairs allocates `C` chunks and the header at the slots of the
next `C + 1` allocations, or runs out of space. -/
theorem listToVector_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {lst : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat lst is)
    (hlu : LinksUsed m.heap m.top.toNat) :
    let M := listToVector m lst MUTABLE
    ((is.length + 2) / 3 + 1 ≤ room m ∧ Ext m M ∧ Allocs m M ((is.length + 2) / 3 + 1) ∧
      M.k = m.k ∧ M.val = ref (Fresh m ((is.length + 2) / 3)) ∧
      M.heap[Fresh m ((is.length + 2) / 3)]! = ⟨VECM, UInt64.ofNat is.length,
        if (is.length + 2) / 3 = 0 then NONE else ref (Fresh m ((is.length + 2) / 3 - 1)),
        0, 0⟩ ∧
      ∀ q < (is.length + 2) / 3, M.heap[Fresh m q]! =
        chunkSlot m.heap is m is.length ((is.length + 2) / 3) q) ∨
    (M.status = S_SPACE ∧ (∀ x, Used m.heap m.top.toNat x → M.heap[x]! = m.heap[x]!) ∧
      EvalRegs m M ∧ room m < (is.length + 2) / 3 + 1) := by
  intro M
  obtain ⟨C, hC⟩ : ∃ C, C = (is.length + 2) / 3 := ⟨_, rfl⟩
  rw [← hC]
  have hn := hc.length_lt
  have hlt := hc.length_le_top
  have htl := hm.top_le
  have hcap := hm.cap_le
  have hcnt := count_chain hc (fuel := m.cap) (by omega)
  have hM : M = listToVector m lst MUTABLE := rfl
  rw [listToVector_eq] at hM
  simp only [hcnt] at hM
  have hspec := chunks_spec hm hl hc
  rw [← hC] at hspec
  generalize LeanExe.loop ((UInt64.ofNat is.length + 2) / 3) (m, NONE)
    (chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)) = st
    at hM hspec
  obtain ⟨M1, w⟩ := st
  simp only at hM hspec
  rcases hspec with ⟨hroom, hA, hMi, ⟨H, T, V, F, N, hst⟩, hq, hw⟩ |
    ⟨hroom, hst, hMi, hr0, hag, hsp⟩
  · subst hw
    by_cases hr : 0 < room M1
    · have hA' := hA.step hMi hr VECM (UInt64.ofNat is.length)
        (if C = 0 then NONE else ref (Fresh m (C - 1))) 0 0
      rw [← hM] at hA'
      have hF : Fresh M1 0 = Fresh m C := by rw [hA.fresh 0, Nat.zero_add]
      have hroom1 : C + 1 ≤ room m := by have := hA.spent; omega
      have hget : ∀ x, M.heap[x]! = if x = Fresh m C then ⟨VECM, UInt64.ofNat is.length,
          if C = 0 then NONE else ref (Fresh m (C - 1)), 0, 0⟩ else M1.heap[x]! := by
        intro x; rw [hM, allocSlot_get hMi hr, hF]
      have hMinv : Inv M := by rw [hM]; exact allocSlot_inv hMi (by decide) _ _ _ _
      have hhd : M.heap[Fresh m C]! = ⟨VECM, UInt64.ofNat is.length,
          if C = 0 then NONE else ref (Fresh m (C - 1)), 0, 0⟩ := by
        rw [hget, ite_eq_left rfl]
      have hch : ∀ q < C, M.heap[Fresh m q]! = chunkSlot m.heap is m is.length C q := by
        intro q hq'
        rw [hget, ite_eq_right (fun e => absurd (fresh_inj hm e) (by omega)), hq q hq']
      have hkinds : ∀ q < C + 1, kindByte (M.heap[Fresh m q]!).kind = K_CHUNK ∨
          kindByte (M.heap[Fresh m q]!).kind = K_VECTOR := by
        intro q hq'
        by_cases e : q = C
        · subst e; rw [hhd]; exact Or.inr (show kindByte VECM = K_VECTOR by decide)
        · rw [hch q (by omega)]
          exact Or.inl (show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) = K_CHUNK by decide)
      obtain ⟨hs1, hy1, hr1, hk1⟩ := allocSlot_regs hMi hr VECM (UInt64.ofNat is.length)
        (if C = 0 then NONE else ref (Fresh m (C - 1))) 0 0
      rw [← hM] at hs1 hy1 hr1 hk1
      have hreg : M.k = m.k ∧ M.status = m.status ∧ EvalRegs m M ∧ M.syms = m.syms :=
        ⟨by rw [hk1, hst], by rw [hs1, hst], by rw [hst] at hr1; exact hr1, by rw [hy1, hst]⟩
      have hx : Ext m M :=
        { inv := hMinv
          live := by rw [hreg.2.1]; exact hl
          top := hA'.top
          agree := fun i hi => hA'.used hm hi
          zero := hA'.zero hm
          noSym := fun i hi => by
            obtain ⟨q, hq', rfl⟩ := hA'.newIn hi
            rcases hkinds q hq' with e | e <;> rw [e] <;> decide
          regs := hreg.2.2.1
          syms := hreg.2.2.2
          links := fun hlk => by
            refine ChunkLinks.vector (C := C) (F := Fresh m) hlk hA'.top
              (fun q q' _ _ e => fresh_inj hm e)
              (fun q hq' => ⟨fresh_pos hm q, hA'.lt q (by omega),
                by have := fresh_lt_cap hm (q := q) (by omega); have := hm.cap_le; omega⟩)
              (fun x hx hne => ?_) (fun x c hx1 hx hc hli q _ e => ?_) (fun q hq' => ?_) ?_
            · refine ⟨?_, hA'.same x fun q hq' => hne q (by omega)⟩
              by_contra hge
              obtain ⟨q, hq', e⟩ := hA'.above x (by omega) hx
              exact hne q (by omega) e
            · rcases hlu x c hx1 hx hc hli with h0 | hu
              · have := fresh_pos hm q; omega
              · rw [e] at hu; exact fresh_not_used hm q hu
            · rw [hch q hq']
              exact ⟨show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) = K_CHUNK by decide, rfl⟩
            · rw [hhd]; exact ⟨Or.inr (show kindByte VECM = K_VECTOR by decide), rfl⟩
          newOk := fun i hi => by
            obtain ⟨q, hq', rfl⟩ := hA'.newIn hi
            by_cases e : q = C
            · rw [e]
              have hN : (UInt64.ofNat is.length).toNat = is.length := ofNat_toNat24 hn
              refine NewSlot.Ok.of_vec (cs := freshSlots m C) (ok := chunkOk CH_VALUES true)
                (by rw [hhd]; exact (show kindByte VECM = K_VECTOR by decide)) ?_ ?_ ?_ ?_
              · rw [hhd, freshSlots_length]
                show C = ((UInt64.ofNat is.length).toNat + 2) / 3
                rw [hN, hC]
              · rw [hhd]
                exact chunkList_fresh hm (fun q hq => by rw [hch q hq]; exact ⟨rfl, rfl⟩)
                  (by have := hA'.spent; omega) (fun q hq => hA'.lt q (by omega)) C le_rfl
              · rw [hhd]
                exact chunkEnd_fresh (fun q hq => by rw [hch q hq]; rfl) C le_rfl
              · intro j hj1 hj2
                have hj1' : is.length ≤ j := by
                  rw [hhd] at hj1; dsimp only at hj1; rwa [hN] at hj1
                rw [freshSlots_length] at hj2
                unfold payload
                rw [freshSlots_get (by omega), hch _ (by omega)]
                exact NewSlot.chunkSlot_pad hj1' hj2
            · have hk : kindByte (M.heap[Fresh m q]!).kind = K_CHUNK := by
                rw [hch q (by omega)]
                exact (show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) = K_CHUNK by decide)
              exact NewSlot.Ok.of_kind (by rw [hk]; decide) (by rw [hk]; decide)
                (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide) }
      refine Or.inl ⟨hroom1, hx, hA', hreg.1, ?_, hhd, hch⟩
      rw [hM, allocSlot_val hMi hr, hF]
    · have hr0 : room M1 = 0 := by omega
      have hMs : M1.status = 0 := by rw [hst]; exact hl
      have hfl : M = { M1 with status := S_SPACE, detail := 0, mode := DONE } := by
        rw [hM, allocSlot_full hMi hr0, fail_of_zero hMs]
      rw [hfl]
      refine Or.inr ⟨rfl, fun x hx => hA.used hm hx, ?_, by have := hA.spent; omega⟩
      rw [hst]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfl : M = M1 := by
      rw [hM, allocSlot_full hMi hr0, fail_of_status (by rw [hst]; decide)]
    rw [hfl]
    refine Or.inr ⟨hst, hag, ?_, by omega⟩
    rw [hsp]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The representation of the vector -/

theorem allocAll_eq (s : State) : ∀ xs : List Val,
    s.allocAll xs = (List.range' s.store.length xs.length, ⟨s.store ++ xs, s.globals⟩)
  | [] => by cases s; simp [State.allocAll]
  | x :: xs => by
    show (s.store.length :: ((⟨s.store ++ [x], s.globals⟩ : State).allocAll xs).1,
      ((⟨s.store ++ [x], s.globals⟩ : State).allocAll xs).2) = _
    rw [allocAll_eq _ xs]
    simp [List.range'_succ]

/-- The map after `list->vector` from `m`: the elements' locations from `L + 1` on the payload
fields of the chunks at the slots of the allocations `C - 1`, ..., 0, the last chunk first. -/
def vecFields (φ : LocMap) (L : Nat) (m : Machine) (C N : Nat) : LocMap := fun (l : Nat) =>
  if L + 1 ≤ l ∧ l < L + 1 + N then
    some (.field (Fresh m (C - 1 - (l - L - 1) / 3)) ⟨(l - L - 1) % 3 + 1, by omega⟩)
  else φ l

theorem vec_index_inj {L C N l l' : Nat} (hC : C = (N + 2) / 3) (h1 : L + 1 ≤ l)
    (h2 : l < L + 1 + N) (h1' : L + 1 ≤ l') (h2' : l' < L + 1 + N)
    (e1 : C - 1 - (l - L - 1) / 3 = C - 1 - (l' - L - 1) / 3)
    (e2 : (l - L - 1) % 3 = (l' - L - 1) % 3) : l = l' := by
  omega

/-- The links of the slots from 1 below `top` name slot 0 or a slot in use. -/
theorem EvalOk.linksUsed {φ : LocMap} {T : TopRel} {m : Machine} {s : State}
    (he : EvalOk φ T m s) : LinksUsed m.heap m.top.toNat :=
  he.links.1

/-- `list->vector` (§6.8) returns a fresh mutable vector of the elements of a proper list, and
signals an error of type on another value. -/
theorem vector_sim : SimpleSim .listToVector := by
  intro pc T φ m tag args k s hT he hk ha _ _ hacc
  have hm := he.inv
  obtain ⟨v, rfl⟩ := simple_one rfl hacc
  have hx0 := argX_one ha
  show StepEnd pc T φ m (if (properLength m.heap m.cap (argX m)).2 then
      returnVal (listToVector m (argX m) MUTABLE) (listToVector m (argX m) MUTABLE).val
    else runError m M_TYPE 0) _ (simpleRes .listToVector [v] k s)
  have hP := hx0.properLength he.store (cap := m.cap) (by have := hm.top_le; omega) hm.cap_le
  cases hps : s.pairs? v with
  | none =>
    rw [hps] at hP; rw [hP]
    have href : simpleRes .listToVector [v] k s = .fault (.error .wrongType) := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_none]
    rw [href]; exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
  | some ps =>
    rw [hps] at hP
    obtain ⟨is, hch, hpa, hpl⟩ := hP
    let xs := ps.map (Demos.Scheme.Semantics.carOf s)
    have hcars : List.Forall₂ (fun i v => ValRep φ m.heap m.top.toNat T (m.heap[i]!).a v) is xs :=
      PairAt.cars he.store hpa
    have hlen : is.length = xs.length := hcars.length_eq
    have hn24 := hch.length_lt
    let s' : State := ⟨s.store ++ [.unspecified] ++ xs, s.globals⟩
    have href : simpleRes .listToVector [v] k s =
        .ret (.vec s.store.length (List.range' (s.store.length + 1) xs.length) true) k s' := by
      simp only [simpleRes, Demos.Scheme.Semantics.applySimple, elems_eq, hps, Option.map_some,
        State.alloc, allocAll_eq]
      simp [s', xs]
    rw [href, hpl, ite_eq_left rfl]
    have hcost : stepCost pc (.apply (.proc tag (.prim .listToVector)) [v] k s) =
        8 * ([v].length + 1) + 4 * copyLen s .listToVector [v] + pc .listToVector [v] s := rfl
    have hcl : copyLen s .listToVector [v] = xs.length := by
      simp [copyLen, elemCount, elems_eq, hps, xs]
    rcases listToVector_spec hm he.live hch he.linksUsed with
      ⟨_, hx, hA, hkM, hval, hhd, hchunks⟩ | ⟨hst, hag, hr, hcap⟩
    · generalize listToVector m (argX m) MUTABLE = M at hx hA hkM hval hhd hchunks ⊢
      obtain ⟨C, hC⟩ : ∃ C, C = (is.length + 2) / 3 := ⟨_, rfl⟩
      rw [← hC] at hA hval hhd hchunks
      have hFl : ∀ q < C + 1, Fresh m q < M.top.toNat := hA.lt
      have hF24 : ∀ q < C + 1, Fresh m q < 2 ^ 24 := fun q hq =>
        fresh_lt24 hm (by have := hA.spent; omega)
      obtain ⟨L, hLs⟩ : ∃ L, L = s.store.length := ⟨_, rfl⟩
      rw [← hLs]
      have hL : ∀ l : Nat, L ≤ l → φ l = none := fun l hl => he.store.none_of_ge (by omega)
      let φ2 := vecFields φ L m C is.length
      let φ' := φ2.set L (.obj (Fresh m C))
      have hφ'L : φ' L = some (.obj (Fresh m C)) := ite_eq_left rfl
      have hφ'f : ∀ l : Nat, L + 1 ≤ l → l < L + 1 + is.length →
          φ' l = some (.field (Fresh m (C - 1 - (l - L - 1) / 3)) ⟨(l - L - 1) % 3 + 1, by omega⟩) :=
        fun l h1 h2 => by
          show (if l = L then _ else (if L + 1 ≤ l ∧ l < L + 1 + is.length then _ else φ l)) = _
          rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
      have hφ'o : ∀ l : Nat, l < L → φ' l = φ l := fun l hl => by
        show (if l = L then _ else (if L + 1 ≤ l ∧ l < L + 1 + is.length then _ else φ l)) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hfield : ∀ (l : Nat) p, φ' l = some p → φ l = none →
          (l = L ∧ p = .obj (Fresh m C)) ∨
          (L + 1 ≤ l ∧ l < L + 1 + is.length ∧
            p = .field (Fresh m (C - 1 - (l - L - 1) / 3)) ⟨(l - L - 1) % 3 + 1, by omega⟩) := by
        intro l p e e'
        by_cases hl : l = L
        · rw [hl, hφ'L] at e; cases e; exact Or.inl ⟨hl, rfl⟩
        · by_cases hr : L + 1 ≤ l ∧ l < L + 1 + is.length
          · rw [hφ'f l hr.1 hr.2] at e; cases e; exact Or.inr ⟨hr.1, hr.2, rfl⟩
          · have : φ' l = φ l := by
              show (if l = L then _ else (if L + 1 ≤ l ∧ l < L + 1 + is.length then _ else φ l)) = _
              rw [ite_eq_right hl, ite_eq_right hr]
            rw [this, e'] at e; cases e
      have hsub : φ.Sub φ' := fun (l : Nat) p e => by
        have hl : l < L := by
          by_contra hc; rw [hL l (by omega)] at e; cases e
        rw [hφ'o l hl]; exact e
      have hu : ∀ q < C + 1, Used M.heap M.top.toNat (Fresh m q) := fun q hq =>
        ⟨fresh_pos hm q, hFl q hq, by
          by_cases e : q = C
          · subst e; rw [hhd]; show kindByte VECM ≠ 0; decide
          · rw [hchunks q (by omega)]
            show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) ≠ 0; decide⟩
      have hmap : MapOk φ' M.heap M.top.toNat := by
        refine he.map.grow (hx.keep φ) hx.top hsub (fun l p e e' => ?_)
          (fun (l l' : Nat) p e1 e2 n1 n2 => ?_)
        · rcases hfield l p e e' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨_, rfl, fresh_not_used hm C, hu C (by omega), fun k h => by cases h⟩
          · exact ⟨_, rfl, fresh_not_used hm _, hu _ (by omega), fun k h => by cases h⟩
        · rcases hfield l _ e1 n1 with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
            rcases hfield l' _ e2 n2 with ⟨h1', e3⟩ | ⟨h1', h2', e3⟩
          · rw [h1, h1']
          · cases e3
          · cases e3
          · simp only [Place.field.injEq, Fin.mk.injEq] at e3
            exact vec_index_inj hC h1 h2 h1' h2' (fresh_inj hm e3.1) (Nat.add_right_cancel e3.2)
      have hg : Grows φ φ' m.heap m.top.toNat := ⟨hsub, fun l p e e' i hi => by
        left
        rcases hfield l p e e' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          (cases hi; exact fresh_not_used hm _)⟩
      have hchunk : ∀ j < is.length,
          (M.heap[Fresh m (C - 1 - j / 3)]!).field ⟨j % 3 + 1, by omega⟩ = (m.heap[is[j]!]!).a := by
        intro j hj
        rw [hchunks _ (by omega)]
        have e1 : C - 1 - (C - 1 - j / 3) = j / 3 := by omega
        unfold chunkSlot; rw [e1]
        have e2 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases e2 with e | e | e
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3)) = _
          unfold elemWord; rw [ite_eq_left (by omega), show 3 * (j / 3) = j by omega]
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3) + 1) = _
          unfold elemWord; rw [ite_eq_left (by omega), show 3 * (j / 3) + 1 = j by omega]
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3) + 2) = _
          unfold elemWord; rw [ite_eq_left (by omega), show 3 * (j / 3) + 2 = j by omega]
      have hev : EvalOk φ' T M s' := by
        refine he.grow hT hx hg hmap ⟨[.unspecified] ++ xs, by simp [s']⟩ rfl ?_
          fun (l : Nat) hl hn => by rw [hφ'o l (by omega)]; exact hn
        intro (l : Nat) p e e'
        rcases hfield l p e e' with ⟨hl, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact ⟨by show l < s'.store.length; simp [s']; omega, trivial,
            fun i hi => by cases hi; exact fresh_not_used hm C⟩
        · refine ⟨by show l < s'.store.length; simp [s']; omega, ?_,
            fun i hi => by cases hi; exact fresh_not_used hm _⟩
          show ValRep φ' M.heap M.top.toNat T (Slot.field (M.heap[(_ : Nat)]!) _) (s'.read l)
          have hj : l - L - 1 < is.length := by omega
          rw [hchunk _ hj]
          have hrd : s'.read l = xs[l - L - 1]! := by
            show (s.store ++ [Val.unspecified] ++ xs).getD l Val.undefined = _
            have := getD_append_right (l := s.store ++ [Val.unspecified]) (l' := xs)
              (k := l - L - 1) (by omega)
            rw [show (s.store ++ [Val.unspecified]).length + (l - L - 1) = l by simp; omega] at this
            exact this
          rw [hrd]
          exact Ext.valG hT hx hg (Forall₂.get hcars _ hj)
      have hvr : ValRep φ' M.heap M.top.toNat T M.val
          (.vec L (List.range' (L + 1) xs.length) true) := by
        rw [hval]
        refine .vec (cs := freshSlots m C)
          ⟨⟨rfl, fresh_pos hm C, hFl C (by omega), hF24 C (by omega)⟩, by rw [hhd]; rfl,
            by rw [hhd, List.length_range', ← hlen], by rw [List.length_range']; omega,
            by rw [freshSlots_length, List.length_range', ← hlen, hC], ?_⟩ hφ'L ?_
        · rw [hhd]
          refine chunkList_fresh hm (fun q hq => ?_) (by have := hA.spent; omega)
            (fun q hq => hFl q (by omega)) C le_rfl
          rw [hchunks q hq]; exact ⟨rfl, rfl⟩
        · intro j hj
          rw [List.length_range'] at hj
          rw [getElem!_pos _ j (by rw [List.length_range']; exact hj), List.getElem_range',
            Nat.one_mul, freshSlots_get (by omega), hφ'f (L + 1 + j) (by omega) (by omega)]
          simp only [Option.some.injEq, Place.field.injEq, Fin.mk.injEq]
          exact ⟨congrArg (Fresh m) (by omega), by omega⟩
      refine stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg he.links
        ⟨rfl, hvr, by show KontRep _ _ _ T M.k k; rw [hkM]; exact Ext.kontG hT hx hg hk,
          hev.of_regs _ _⟩
        (by show room m ≤ room M + _; have := hA.spent; rw [hcost, hcl]; simp; omega)
    · exact stepEnd_space hag hst hr (by rw [hcost, hcl]; simp; omega)

/-- The main theorem of part R3: every rule that the evaluator's part covers is matched by the
steps of one rule (`RuleReach`) of the machine of the export `run` in the console's world, given the
numeric layer and, for a call of a family's procedure, that family's simulation with its share `pc`
of the cost. -/
theorem stepSpec (pc : Prim → List Val → State → Nat) : StepSpec pc :=
  stepSpec_of append_sim vector_sim

end Demos.Scheme.Refinement
