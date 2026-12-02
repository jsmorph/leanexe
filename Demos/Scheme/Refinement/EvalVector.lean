module

public import Demos.Scheme.Refinement.EvalAppend

@[expose] public section

/-! `list->vector` (§6.8): a fresh mutable vector of the elements of a proper list.  The machine
allocates the chunks from the last to the first, three elements to a chunk, each chunk linked to
the one allocated before it, and then the vector's header, whose chunk list therefore starts at the
first chunk.  The reference allocates the vector's identity and then a location for each element,
which the map places on the header and on the chunks' payload fields. -/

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

/-- The chunk that the `q`-th step of `listToVector` allocates at slot `t + q` for `list->vector`,
which flags every chunk of the mutable vector. -/
def chunkSlot (h : Array Slot) (is : List Nat) (t n C q : Nat) : Slot :=
  ⟨mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE, if q = 0 then NONE else ref (t + q - 1),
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

/-- The words of the chunk of a step, read from an arena that agrees with the start below `t`. -/
theorem chunk_words {m : Machine} {H : Array Slot} {lst : UInt64} {is : List Nat}
    (hc : Chain m.heap m.top.toNat lst is) (hag : ∀ x < m.top.toNat, H[x]! = m.heap[x]!)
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
    obtain ⟨ho, _, _⟩ := hc.get.2 j hj
    rw [chainWord_lt hj, fa_ref _ ho.lt, hag _ ho.2.2.1]
  have hcdr : ∀ j < is.length, fb H (chainWord is j) = chainWord is (j + 1) := by
    intro j hj
    obtain ⟨ho, _, hnext⟩ := hc.get.2 j hj
    rw [chainWord_lt hj, fb_ref _ ho.lt, hag _ ho.2.2.1, hnext]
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

/-- The loop of `listToVector` allocates the `C` chunks of a list of `N` elements, or runs out of
space when fewer than `C` slots are free. -/
theorem chunks_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {lst : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat lst is) :
    let st := LeanExe.loop ((UInt64.ofNat is.length + 2) / 3) (m, NONE)
      (chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3))
    (((is.length + 2) / 3 = 0 ∨ m.top.toNat + (is.length + 2) / 3 ≤ m.cap.toNat) ∧
      (∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧
        T.toNat = m.top.toNat + (is.length + 2) / 3 ∧ H.size = m.heap.size ∧
        (∀ x < m.top.toNat, H[x]! = m.heap[x]!) ∧
        (∀ q < (is.length + 2) / 3, H[m.top.toNat + q]! =
          chunkSlot m.heap is m.top.toNat is.length ((is.length + 2) / 3) q)) ∧
      st.2 = (if (is.length + 2) / 3 = 0 then NONE else
        ref (m.top.toNat + (is.length + 2) / 3 - 1))) ∨
    (∃ H T V, st.1 = spaceOf m H T V ∧ (∀ x < m.top.toNat, H[x]! = m.heap[x]!) ∧
      m.cap.toNat < m.top.toNat + (is.length + 2) / 3 ∧ m.cap.toNat ≤ T.toNat) := by
  intro st
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = is.length := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (N + 2) / 3 := ⟨_, rfl⟩
  have hn := hc.length_lt
  have hcap := hm.cap_le
  have hsize := hm.size
  have htl := hm.top_le
  have hK : ((UInt64.ofNat is.length + 2) / 3).toNat = C := by
    rw [chunks_toNat hn, ← hN, ← hC]
  let P : Nat → Machine × UInt64 → Prop := fun j st =>
    (st.2 = (if j = 0 then NONE else ref (t + j - 1)) ∧ ∃ H T V,
        st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
        H.size = m.heap.size ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
        (∀ q < j, H[t + q]! = chunkSlot m.heap is t N C q) ∧ (j = 0 ∨ t + j ≤ m.cap.toNat)) ∨
    (∃ H T V, st.1 = spaceOf m H T V ∧ (∀ x < t, H[x]! = m.heap[x]!) ∧
        m.cap.toNat < t + C ∧ m.cap.toNat ≤ T.toNat)
  have h0 : P 0 (m, NONE) :=
    Or.inl ⟨rfl, m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
      fun q hq => absurd hq (by omega), Or.inl rfl⟩
  have hs : ∀ j s, j < ((UInt64.ofNat is.length + 2) / 3).toNat → P j s →
      P (j + 1) (chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)
        (UInt64.ofNat j) s) := by
    rintro j ⟨M, a⟩ hjK (⟨ha, H, T, V, hM, hT, hHs, hag, hq, _⟩ | ⟨H, T, V, hM, hag, hlt, hle⟩)
    · simp only at ha hM
      subst ha hM
      rw [hK] at hjK
      have hag' : ∀ x < m.top.toNat, H[x]! = m.heap[x]! := fun x hx => hag x (by omega)
      have hK1 : (1 : UInt64) ≤ (UInt64.ofNat is.length + 2) / 3 := by
        rw [UInt64.le_iff_toNat_le, hK]; show 1 ≤ C; omega
      have hs1 : ((UInt64.ofNat is.length + 2) / 3 - 1).toNat = C - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ hK1, hK]; rfl
      have hj1 : UInt64.ofNat j ≤ (UInt64.ofNat is.length + 2) / 3 - 1 := by
        rw [UInt64.le_iff_toNat_le, hs1, ofNat_toNat24 (by omega)]; omega
      have hcq : (UInt64.ofNat is.length + 2) / 3 - 1 - UInt64.ofNat j = UInt64.ofNat (C - 1 - j) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ hj1, hs1, ofNat_toNat24 (by omega), ofNat_toNat24 (by omega)]
      have h3c : 3 * (C - 1 - j) < N := by omega
      obtain ⟨w0, w1, w2⟩ := chunk_words (H := H) hc hag' hN h3c
      rcases em (T.toNat < m.cap.toNat) with hlt | hge
      · left
        have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hlt
        have hT1 : (T + 1).toNat = T.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        refine ⟨?_, H.set! (t + j) (chunkSlot m.heap is t N C j), T + 1, mkRef T, ?_, by omega,
          by simp [hHs], ?_, ?_, Or.inr (by omega)⟩
        · show (allocSlot _ _ _ _ _ _).val = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt']
          show mkRef T = _
          rw [mkRef_eq_ref (by omega : T.toNat < 2 ^ 61), hT, if_neg (show ¬ (j + 1 = 0) by omega)]
          congr 1
        · show allocSlot _ _ _ _ _ _ = _
          rw [hcq, ← hN, w0, w1, w2,
            allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt']
          show _ = { m with
                     heap := H.set! (t + j) (chunkSlot m.heap is t N C j)
                     top := T + 1
                     val := mkRef T }
          congr 2
        · intro x hx; rw [set_get hsz, if_neg (show x ≠ t + j by omega), hag x hx]
        · intro q hq'
          rw [set_get hsz]
          by_cases e : q = j
          · subst e; rw [if_pos rfl]
          · rw [if_neg (show t + q ≠ t + j by omega), hq q (by omega)]
      · right
        have hge' : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hge
        refine ⟨H, T, V, ?_, hag, by omega, by omega⟩
        show allocSlot _ _ _ _ _ _ = _
        rw [allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge',
          fail_of_zero (m := { m with heap := H, top := T, val := V }) hl]
        rfl
    · right
      simp only at hM
      subst hM
      refine ⟨H, T, V, ?_, hag, hlt, hle⟩
      show allocSlot (spaceOf m H T V) _ _ _ _ _ = _
      rw [allocSlot_full (m := spaceOf m H T V) hm.free (show ¬ (spaceOf m H T V).top <
        (spaceOf m H T V).cap from
        fun h => absurd (show T.toNat < m.cap.toNat from h) (by omega)),
        fail_of_status (show (spaceOf m H T V).status ≠ 0 from by show S_SPACE ≠ 0; decide)]
  have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat is.length + 2) / 3)
    (f := chunkStep MUTABLE lst (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)) P h0
    (fun j s hj hP => hs j s hj hP)
  rw [hK] at hfin
  subst ht hN hC
  rcases hfin with ⟨hw, H, T, V, hst, hT, hHs, hag, hq, hjc⟩ | hF
  · exact Or.inl ⟨hjc, ⟨H, T, V, hst, hT, hHs, hag, hq⟩, hw⟩
  · exact Or.inr hF

/-- The kind word of a mutable vector's header. -/
abbrev VECM : UInt64 := mkKind K_VECTOR 0 0 ||| MUTABLE

/-- The links of chunks after `listToVector`: the fresh chunk at `t + q` links to the chunk before
it, the first to `NONE`, and the header at `t + C` to the last chunk, so that every new link names
a slot below `t + C + 1` and no other slot links to the slot that a new slot names. -/
theorem ChunkLinks.vector {h h' : Array Slot} {t C : Nat} (hl : ChunkLinks h t)
    (hag : ∀ x < t, h'[x]! = h[x]!) (h61 : t + C < 2 ^ 61)
    (hchunk : ∀ q < C, kindByte (h'[t + q]!).kind = K_CHUNK ∧
      (h'[t + q]!).a = (if q = 0 then NONE else ref (t + q - 1)))
    (hhead : kindByte (h'[t + C]!).kind = K_VECTOR ∧
      (h'[t + C]!).b = (if C = 0 then NONE else ref (t + C - 1))) :
    ChunkLinks h' (t + C + 1) := by
  have hk : Keep (fun _ => none) h t h' := keep_of_agree _ hag
  have hnone : NONE = ref 0 := by decide
  have key : ∀ (i c : Nat) (w : UInt64), c < 2 ^ 61 → t ≤ i → i ≤ t + C →
      w = (if i - t = 0 then NONE else ref (i - 1)) → w = ref c →
      c = 0 ∨ (c + 1 = i ∧ t ≤ c) := by
    intro i c w hc h1 h2 hw e
    by_cases hq : i - t = 0
    · rw [ite_eq_left hq, hnone] at hw; rw [hw] at e
      exact Or.inl ((ref_inj hc (by omega)).mp e.symm)
    · rw [ite_eq_right hq] at hw; rw [hw] at e
      have := (ref_inj hc (by omega)).mp e.symm
      exact Or.inr ⟨by omega, by omega⟩
  have hnew : ∀ i c, t ≤ i → i < t + C + 1 → c < 2 ^ 61 → LinksTo h' i c →
      c = 0 ∨ (c + 1 = i ∧ t ≤ c) := by
    intro i c h1 h2 hc hli
    by_cases hi : i < t + C
    · obtain ⟨hkb, ha⟩ := hchunk (i - t) (by omega)
      rw [show t + (i - t) = i by omega] at hkb ha
      rcases hli with ⟨hkb' | hkb', _⟩ | ⟨_, e⟩
      · rw [hkb] at hkb'; exact absurd hkb' (by decide)
      · rw [hkb] at hkb'; exact absurd hkb' (by decide)
      · exact key i c _ hc h1 (by omega) ha e
    · obtain rfl : i = t + C := by omega
      obtain ⟨hkb, hb⟩ := hhead
      rcases hli with ⟨_, e⟩ | ⟨hkb', _⟩
      · exact key (t + C) c _ hc (by omega) le_rfl (by rw [hb, show t + C - t = C by omega]) e
      · rw [hkb] at hkb'; exact absurd hkb' (by decide)
  refine ⟨fun i c hi hc hli => ?_, fun i j c hi hj h1 hc hli hlj => ?_⟩
  · by_cases hit : i < t
    · have := hl.1 i c hit hc ((LinksTo.keep hk hit).mp hli); omega
    · rcases hnew i c (by omega) hi hc hli with h0 | ⟨h0, _⟩ <;> omega
  · by_cases hit : i < t <;> by_cases hjt : j < t
    · exact hl.2 i j c hit hjt h1 hc ((LinksTo.keep hk hit).mp hli) ((LinksTo.keep hk hjt).mp hlj)
    · have := hl.1 i c hit hc ((LinksTo.keep hk hit).mp hli)
      rcases hnew j c (by omega) hj hc hlj with h0 | ⟨_, h0⟩ <;> omega
    · have := hl.1 j c hjt hc ((LinksTo.keep hk hjt).mp hlj)
      rcases hnew i c (by omega) hi hc hli with h0 | ⟨_, h0⟩ <;> omega
    · rcases hnew i c (by omega) hi hc hli with h0 | ⟨e1, _⟩ <;>
        rcases hnew j c (by omega) hj hc hlj with h0' | ⟨e2, _⟩ <;> omega

/-- `listToVector` on a chain of `N` pairs allocates `C` chunks and the header, or runs out of
space. -/
theorem listToVector_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {lst : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat lst is) :
    let M := listToVector m lst MUTABLE
    (Ext m M ∧ M.k = m.k ∧ M.top.toNat = m.top.toNat + (is.length + 2) / 3 + 1 ∧
      M.val = ref (m.top.toNat + (is.length + 2) / 3) ∧
      M.heap[m.top.toNat + (is.length + 2) / 3]! = ⟨VECM, UInt64.ofNat is.length,
        if (is.length + 2) / 3 = 0 then NONE else ref (m.top.toNat + (is.length + 2) / 3 - 1),
        0, 0⟩ ∧
      ∀ q < (is.length + 2) / 3, M.heap[m.top.toNat + q]! =
        chunkSlot m.heap is m.top.toNat is.length ((is.length + 2) / 3) q) ∨
    (M.status = S_SPACE ∧ (∀ x < m.top.toNat, M.heap[x]! = m.heap[x]!) ∧ EvalRegs m M ∧
      m.cap.toNat < m.top.toNat + (is.length + 2) / 3 + 1) := by
  intro M
  have hn := hc.length_lt
  have hcap := hm.cap_le
  have hsize := hm.size
  have hlt := hc.length_le_top
  have htl := hm.top_le
  have hcnt := count_chain hc (fuel := m.cap) (by omega)
  have hM : M = listToVector m lst MUTABLE := rfl
  rw [listToVector_eq] at hM
  simp only [hcnt] at hM
  rcases chunks_spec hm hl hc with ⟨hjc, ⟨H, T, V, hst, hT, hHs, hag, hq⟩, hw⟩ | ⟨H, T, V, hst, hag, hlt', hle⟩
  · rw [hst, hw] at hM
    rcases em (T.toNat < m.cap.toNat) with hlt2 | hge
    · have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
          ({ m with heap := H, top := T, val := V } : Machine).cap := hlt2
      rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt'] at hM
      have hT1 : (T + 1).toNat = T.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hsz : T.toNat < H.size := by rw [hHs, hsize]; omega
      rw [hM]
      refine Or.inl ⟨⟨⟨by simp [hHs, hsize], hcap, by show 1 ≤ (T + 1).toNat; omega,
          by show (T + 1).toNat ≤ max m.cap.toNat 1; omega, hm.out_size, hm.len_le,
          hm.outCap_le, hm.free, hm.nfree⟩, hl, by show _ ≤ (T + 1).toNat; omega, ?_, ?_,
          ⟨rfl, rfl, rfl, rfl⟩, rfl,
          ?_⟩,
        rfl, by show (T + 1).toNat = _; omega, ?_, ?_, ?_⟩
      · intro x hx; show (H.set! _ _)[x]! = _
        rw [set_get hsz, if_neg (by omega), hag x hx]
      · intro x hx hx'
        change x < (T + 1).toNat at hx'
        show kindByte ((H.set! _ _)[x]!).kind ≠ K_SYMBOL
        rw [set_get hsz]
        by_cases e : x = T.toNat
        · rw [if_pos e]; show kindByte VECM ≠ K_SYMBOL; decide
        · rw [if_neg e, show x = m.top.toNat + (x - m.top.toNat) by omega, hq _ (by omega)]
          show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) ≠ K_SYMBOL; decide
      · intro hlk
        show ChunkLinks (H.set! _ _) (T + 1).toNat
        rw [hT1, show T.toNat + 1 = m.top.toNat + (is.length + 2) / 3 + 1 by omega]
        refine ChunkLinks.vector hlk (fun x hx => ?_) (by omega) (fun q hq' => ?_) ?_
        · rw [set_get hsz, if_neg (by omega), hag x hx]
        · rw [set_get hsz, if_neg (by omega), hq q hq']
          exact ⟨by show kindByte (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) = K_CHUNK; decide, rfl⟩
        · rw [set_get hsz, if_pos (by omega)]
          exact ⟨by show kindByte (mkKind K_VECTOR 0 0 ||| MUTABLE) = K_VECTOR; decide, rfl⟩
      · show mkRef T = _; rw [mkRef_eq_ref (by omega), hT]
      · show (H.set! _ _)[_]! = _
        rw [set_get hsz, if_pos hT.symm]
      · intro q hq'
        show (H.set! _ _)[_]! = _
        rw [set_get hsz, if_neg (by omega), hq q hq']
    · have hge' : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
          ({ m with heap := H, top := T, val := V } : Machine).cap := hge
      rw [allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge',
        fail_of_zero (m := { m with heap := H, top := T, val := V }) hl] at hM
      rw [hM]
      exact Or.inr ⟨rfl, fun x hx => hag x hx, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩
  · rw [hst] at hM
    rw [allocSlot_full (m := spaceOf m H T V) hm.free (show ¬ (spaceOf m H T V).top <
        (spaceOf m H T V).cap from
        fun h => absurd (show T.toNat < m.cap.toNat from h) (by omega)),
        fail_of_status (show (spaceOf m H T V).status ≠ 0 from by show S_SPACE ≠ 0; decide)] at hM
    rw [hM]
    exact Or.inr ⟨rfl, hag, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩

/-! ## The representation of the vector -/

theorem allocAll_eq (s : State) : ∀ xs : List Val,
    s.allocAll xs = (List.range' s.store.length xs.length, ⟨s.store ++ xs, s.globals⟩)
  | [] => by cases s; simp [State.allocAll]
  | x :: xs => by
    show (s.store.length :: ((⟨s.store ++ [x], s.globals⟩ : State).allocAll xs).1,
      ((⟨s.store ++ [x], s.globals⟩ : State).allocAll xs).2) = _
    rw [allocAll_eq _ xs]
    simp [List.range'_succ]

/-- The chunks that `listToVector` allocated form the vector's chunk list. -/
theorem chunkList_fresh {h : Array Slot} {T t C : Nat} (hpos : 1 ≤ t)
    (hslots : ∀ q < C, (h[t + q]!).kind = mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE ∧
      (h[t + q]!).a = (if q = 0 then NONE else ref (t + q - 1)))
    (h24 : t + C ≤ 2 ^ 24) (hT : t + C ≤ T) : ∀ C', C' ≤ C →
    ChunkList h T (chunkOk CH_VALUES true) (if C' = 0 then NONE else ref (t + C' - 1))
      (freshSlots t C')
  | 0, _ => trivial
  | C' + 1, hC => by
    rw [show freshSlots t (C' + 1) = (t + C') :: freshSlots t C' by
      simp [freshSlots, List.range_succ], if_neg (by omega)]
    obtain ⟨hk, ha⟩ := hslots C' (by omega)
    refine ⟨⟨by congr 1, by omega, by omega, by omega⟩, by rw [hk]; decide,
      hk.trans (ite_eq_left rfl).symm, ?_⟩
    rw [ha]; exact chunkList_fresh hpos hslots h24 hT C' (by omega)

/-- The map after `list->vector`: the elements' locations from `L + 1` on the payload fields of the
chunks from `t`, the last chunk first. -/
def vecFields (φ : LocMap) (L t C N : Nat) : LocMap := fun (l : Nat) =>
  if L + 1 ≤ l ∧ l < L + 1 + N then
    some (.field (t + (C - 1 - (l - L - 1) / 3)) ⟨(l - L - 1) % 3 + 1, by omega⟩)
  else φ l

theorem vec_index_inj {L C N l l' : Nat} (hC : C = (N + 2) / 3) (h1 : L + 1 ≤ l)
    (h2 : l < L + 1 + N) (h1' : L + 1 ≤ l') (h2' : l' < L + 1 + N)
    (e1 : C - 1 - (l - L - 1) / 3 = C - 1 - (l' - L - 1) / 3)
    (e2 : (l - L - 1) % 3 = (l' - L - 1) % 3) : l = l' := by
  omega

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
    rw [href, hpl, if_pos rfl]
    have hcost : stepCost pc (.apply (.proc tag (.prim .listToVector)) [v] k s) =
        8 * ([v].length + 1) + 4 * copyLen s [v] + pc .listToVector [v] s := rfl
    have hcl : copyLen s [v] = xs.length := by simp [copyLen, elems_eq, hps, xs]
    rcases listToVector_spec hm he.live hch with
      ⟨hx, hkM, htop, hval, hhd, hchunks⟩ | ⟨hst, hag, hr, hcap⟩
    · generalize listToVector m (argX m) MUTABLE = M at hx hkM htop hval hhd hchunks ⊢
      have hC24 : m.top.toNat + ((is.length + 2) / 3) < 2 ^ 24 := by
        have := hx.inv.top_le; have := hx.inv.cap_le; omega
      have hL : φ s.store.length = none := he.store.none_of_ge (by omega)
      let φ2 := vecFields φ s.store.length m.top.toNat ((is.length + 2) / 3) is.length
      have hφ2L : φ2 s.store.length = none := by
        show (if s.store.length + 1 ≤ s.store.length ∧ s.store.length < s.store.length + 1 + is.length then _ else φ s.store.length) = none
        rw [if_neg (by omega)]; exact hL
      have hsub : φ.Sub φ2 := by
        intro l p e
        show (if s.store.length + 1 ≤ l ∧ l < s.store.length + 1 + is.length then _ else φ l) = _
        rw [if_neg (fun h => by rw [he.store.none_of_ge (by omega)] at e; cases e)]; exact e
      have hfield : ∀ (l : Nat) p, φ2 l = some p → φ l = none → s.store.length + 1 ≤ l ∧ l < s.store.length + 1 + is.length ∧
          p = .field (m.top.toNat + (((is.length + 2) / 3) - 1 - (l - s.store.length - 1) / 3)) ⟨(l - s.store.length - 1) % 3 + 1, by omega⟩ := by
        intro l p e e'
        by_cases hr : s.store.length + 1 ≤ l ∧ l < s.store.length + 1 + is.length
        · have : φ2 l = _ := if_pos hr
          rw [this] at e; cases e; exact ⟨hr.1, hr.2, rfl⟩
        · have : φ2 l = φ l := if_neg hr
          rw [this, e'] at e; cases e
      have hmap2 : MapOk φ2 (m.top.toNat + ((is.length + 2) / 3)) := by
        refine he.map.extend hsub (fun (l : Nat) p e e' => ?_)
          (fun (l l' : Nat) p e1 e2 n1 n2 => ?_) (by omega)
        · obtain ⟨h1, h2, rfl⟩ := hfield l p e e'
          exact ⟨_, _, rfl, by omega, by omega⟩
        · obtain ⟨h1, h2, rfl⟩ := hfield l _ e1 n1
          obtain ⟨h1', h2', e3⟩ := hfield l' _ e2 n2
          simp only [Place.field.injEq, Fin.mk.injEq] at e3
          exact vec_index_inj rfl h1 h2 h1' h2' (Nat.add_left_cancel e3.1) (Nat.add_right_cancel e3.2)
      let φ' := φ2.set s.store.length (.obj (m.top.toNat + ((is.length + 2) / 3)))
      have hmap : MapOk φ' M.top.toNat :=
        MapOk.set_fresh hmap2 (by omega) hφ2L rfl le_rfl (by omega)
      have hg2 : Grows φ φ2 m.heap m.top.toNat := ⟨hsub, fun l p e e' i hi => by
        obtain ⟨_, _, rfl⟩ := hfield l p e e'
        cases hi; exact Or.inl (by omega)⟩
      have hg : Grows φ φ' m.heap m.top.toNat :=
        hg2.trans (Grows.set_fresh hφ2L rfl (show m.top.toNat ≤ m.top.toNat + ((is.length + 2) / 3) by omega)) le_rfl (fun _ _ => rfl)
      have hchunk : ∀ j < is.length, (M.heap[m.top.toNat + (((is.length + 2) / 3) - 1 - j / 3)]!).field ⟨j % 3 + 1, by omega⟩ =
          (m.heap[is[j]!]!).a := by
        intro j hj
        have hj' : j < is.length := hj
        rw [hchunks _ (by omega)]
        have e1 : (is.length + 2) / 3 - 1 - ((is.length + 2) / 3 - 1 - j / 3) = j / 3 := by omega
        unfold chunkSlot; rw [e1]
        have e2 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases e2 with e | e | e
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3)) = _
          unfold elemWord; rw [if_pos (by omega), show 3 * (j / 3) = j by omega]
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3) + 1) = _
          unfold elemWord; rw [if_pos (by omega), show 3 * (j / 3) + 1 = j by omega]
        · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e])]
          show elemWord _ _ _ (3 * (j / 3) + 2) = _
          unfold elemWord; rw [if_pos (by omega), show 3 * (j / 3) + 2 = j by omega]
      have hev : EvalOk φ' T M s' := by
        refine he.grow hT hx hg hmap ⟨[.unspecified] ++ xs, by simp [s']⟩ rfl ?_ ?_
        swap
        · intro (l : Nat) hl hn
          have h1 : φ' l = φ2 l := ite_eq_right (show l ≠ s.store.length by omega)
          have h2 : φ2 l = φ l := ite_eq_right (show ¬ (s.store.length + 1 ≤ l ∧
            l < s.store.length + 1 + is.length) by omega)
          rw [h1, h2]; exact hn
        intro (l : Nat) p e e'
        by_cases hl : l = s.store.length
        · subst hl
          have : φ' s.store.length = some (.obj (m.top.toNat + ((is.length + 2) / 3))) := if_pos rfl
          rw [this] at e; cases e
          exact ⟨by show s.store.length < s'.store.length; simp [s'], trivial,
            fun i hi => by cases hi; omega⟩
        · have e2 : φ2 l = some p := by
            have : φ' l = φ2 l := if_neg hl
            rw [← this]; exact e
          obtain ⟨h1, h2, rfl⟩ := hfield l p e2 e'
          refine ⟨by show l < s'.store.length; simp [s']; omega, ?_,
            fun i hi => by cases hi; omega⟩
          show ValRep φ' M.heap M.top.toNat T (Slot.field (M.heap[(_ : Nat)]!) _) (s'.read l)
          have hj : l - s.store.length - 1 < is.length := by omega
          rw [hchunk _ hj]
          have hrd : s'.read l = xs[l - s.store.length - 1]! := by
            show (s.store ++ [Val.unspecified] ++ xs).getD l Val.undefined = _
            have := getD_append_right (l := s.store ++ [Val.unspecified]) (l' := xs)
              (k := l - s.store.length - 1) (by omega)
            rw [show (s.store ++ [Val.unspecified]).length + (l - s.store.length - 1) = l by
              simp; omega] at this
            exact this
          rw [hrd]
          exact Ext.valG hT hx hg (Forall₂.get hcars _ hj)
      have hvr : ValRep φ' M.heap M.top.toNat T M.val
          (.vec s.store.length (List.range' (s.store.length + 1) xs.length) true) := by
        rw [hval]
        refine .vec (cs := freshSlots m.top.toNat ((is.length + 2) / 3)) ⟨⟨rfl, by have := hm.top_pos; omega, by omega,
            by omega⟩, by rw [hhd]; rfl, by rw [hhd, List.length_range', ← hlen], by
            rw [List.length_range']; omega, by rw [freshSlots_length, List.length_range', ← hlen],
            ?_⟩ (if_pos rfl) ?_
        · rw [hhd]
          refine chunkList_fresh hm.top_pos (fun q hq => ?_) (by omega) (by omega) ((is.length + 2) / 3) le_rfl
          rw [hchunks q hq]; exact ⟨rfl, rfl⟩
        · intro j hj
          rw [List.length_range'] at hj
          rw [getElem!_pos _ j (by rw [List.length_range']; exact hj), List.getElem_range', Nat.one_mul,
            freshSlots_get (by omega)]
          show (if s.store.length + 1 + j = s.store.length then _ else φ2 (s.store.length + 1 + j)) = _
          rw [if_neg (by omega)]
          show (if s.store.length + 1 ≤ s.store.length + 1 + j ∧ s.store.length + 1 + j < s.store.length + 1 + is.length then _ else _) = _
          rw [if_pos (by omega)]
          simp only [Option.some.injEq, Place.field.injEq, Fin.mk.injEq]
          omega
      refine stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
        ⟨rfl, hvr, by show KontRep _ _ _ T M.k k; rw [hkM]; exact Ext.kontG hT hx hg hk,
          hev.of_regs _ _⟩ (by show M.top.toNat ≤ _; rw [htop, hcost, hcl]; simp; omega)
    · exact stepEnd_space hag hst hr (by rw [hcost, hcl]; simp; omega)

/-- The main theorem of part R3: every rule that the evaluator's part covers is matched by one or
more steps of the machine of the export `run` in the console's world, given the numeric layer and,
for a call of a family's procedure, that family's simulation with its share `pc` of the cost. -/
theorem stepSpec (pc : Prim → List Val → State → Nat) : StepSpec pc :=
  stepSpec_of append_sim vector_sim

end Demos.Scheme.Refinement
