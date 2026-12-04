module

public import Demos.Scheme.Refinement.ReadTok

@[expose] public section

/-! The `)` that closes a vector frame, for part R4: the cells of the frame's list (`list_walk`),
the machine's count of them (`list_count`), the new vector with its chunks from the last
(`vbuild_spec`), and its delivery (`step_vclose`). -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## The list of a vector frame -/

/-- Cell `j` of a list datum at `w`: the pair after `j` links through field `b`, which holds
element `j`; after the last cell, `()`. -/
theorem list_walk {h : Array Slot} {t : Nat} : ∀ {es : List Datum} {w : UInt64},
    DatumRep h t w (Datum.list es) →
    (∀ j, j < es.length → ∃ c, (fb h)^[j] w = ref c ∧ Obj t (ref c) c ∧
      kindByte (h[c]!).kind = K_PAIR ∧ DatumRep h t (h[c]!).a es[j]!) ∧
    (fb h)^[es.length] w = NILV
  | [], w, hd => by
    cases hd
    exact ⟨fun j hj => absurd hj (by simp), rfl⟩
  | e :: es, w, hd => by
    cases hd with
    | @pair _ i n _ _ ho hk ha hd =>
      have hw := ho.1
      subst hw
      obtain ⟨h1, h2⟩ := list_walk hd
      have hfb : fb h (ref i) = (h[i]!).b := fb_ref h ho.lt
      refine ⟨fun j hj => ?_, by rw [List.length_cons, Function.iterate_succ_apply, hfb]; exact h2⟩
      cases j with
      | zero =>
        exact ⟨i, rfl, ⟨rfl, ho.2.1, ho.2.2.1, ho.2.2.2⟩, by rw [hk]; exact pairKind_byte n, ha⟩
      | succ j =>
        obtain ⟨c, hc1, hc2, hc3, hc4⟩ := h1 j (by simp at hj; omega)
        exact ⟨c, by rw [Function.iterate_succ_apply, hfb, hc1], hc2, hc3, hc4⟩

/-- The walk through the cells of a list reads only slots below `t`. -/
theorem walk_congr {h H : Array Slot} {t : Nat} {w : UInt64} {es : List Datum}
    (hd : DatumRep h t w (Datum.list es)) (hH : ∀ x, x < t → H[x]! = h[x]!) :
    ∀ j, j ≤ es.length → (fb H)^[j] w = (fb h)^[j] w := by
  obtain ⟨hw, -⟩ := list_walk hd
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨c, hc, ho, -, -⟩ := hw j (by omega)
    rw [hc, fb_ref H ho.lt, fb_ref h ho.lt, hH c ho.2.2.1]

theorem repeatWhile_true {α : Type} (n : UInt64) (x : α) (f : α → α) :
    LeanExe.repeatWhile n x (fun _ => true) f = f^[n.toNat] x := by
  unfold LeanExe.repeatWhile
  generalize n.toNat = k
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [LeanExe.repeatWhile.go, ite_eq_left rfl, ih, Function.iterate_succ_apply]

/-- The machine's count of the cells of a list. -/
theorem list_count {h : Array Slot} {t : Nat} {w : UInt64} {es : List Datum}
    (hd : DatumRep h t w (Datum.list es)) {cap : UInt64} (hc : es.length ≤ cap.toNat)
    (hn : es.length < 2 ^ 32) :
    (LeanExe.repeatWhile cap (w, (0 : UInt64)) (fun s => isPair h s.1)
      (fun s => (fb h s.1, s.2 + 1))).2 = UInt64.ofNat es.length := by
  obtain ⟨hw, hend⟩ := list_walk hd
  unfold LeanExe.repeatWhile
  have key : ∀ k j, j ≤ es.length → es.length - j ≤ k →
      (LeanExe.repeatWhile.go (fun s : UInt64 × UInt64 => isPair h s.1)
        (fun s => (fb h s.1, s.2 + 1)) k ((fb h)^[j] w, UInt64.ofNat j)).2 =
        UInt64.ofNat es.length := by
    intro k
    induction k with
    | zero =>
      intro j hj hk
      rw [show j = es.length by omega]; rfl
    | succ k ih =>
      intro j hj hk
      rw [LeanExe.repeatWhile.go]
      by_cases hje : j = es.length
      · subst hje
        rw [hend, ite_eq_right (by rw [isPair_nil]; decide)]
      · obtain ⟨c, hc, ho, hkb, -⟩ := hw j (by omega)
        rw [hc, ite_eq_left (isPair_ref ho hkb)]
        have := ih (j + 1) (by omega) (by omega)
        rw [Function.iterate_succ_apply', hc] at this
        rw [ReadL.ofNat_add_one]
        exact this
  exact key cap.toNat 0 (by omega) (by omega)

/-! ## The chunks of a vector -/

/-- The element word that the machine's loop over the chunks of a vector of `n` elements, with
`chunks` chunks, stores in field `b` of the chunk of step `i`, from the list at `lst`. -/
def vA (lst chunks : UInt64) (i : UInt64) (H : Array Slot) : UInt64 :=
  fa H (LeanExe.repeatWhile (3 * (chunks - 1 - i)) lst (fun _ => true) (fb H))

/-- The element word of field `c` of the chunk of step `i`, or 0 past the last element. -/
def vB (lst n chunks : UInt64) (i : UInt64) (H : Array Slot) : UInt64 :=
  if 3 * (chunks - 1 - i) + 1 < n then
    fa H (fb H (LeanExe.repeatWhile (3 * (chunks - 1 - i)) lst (fun _ => true) (fb H)))
  else 0

/-- The element word of field `d` of the chunk of step `i`, or 0 past the last element. -/
def vD (lst n chunks : UInt64) (i : UInt64) (H : Array Slot) : UInt64 :=
  if 3 * (chunks - 1 - i) + 2 < n then
    fa H (fb H (fb H (LeanExe.repeatWhile (3 * (chunks - 1 - i)) lst (fun _ => true) (fb H))))
  else 0

/-- The machine's count of the elements of the list at `lst`. -/
def listCount (m : Machine) (lst : UInt64) : UInt64 :=
  (LeanExe.repeatWhile m.cap (lst, (0 : UInt64)) (fun s => isPair m.heap s.1)
    (fun s => (fb m.heap s.1, s.2 + 1))).2

theorem listToVector_eq (m : Machine) (lst flag : UInt64) :
    listToVector m lst flag =
      allocSlot (LeanExe.loop ((listCount m lst + 2) / 3) (m, NONE) fun i st =>
          (allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| flag) st.2
            (vA lst ((listCount m lst + 2) / 3) i st.1.heap)
            (vB lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)
            (vD lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap),
           (allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| flag) st.2
            (vA lst ((listCount m lst + 2) / 3) i st.1.heap)
            (vB lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)
            (vD lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)).val)).1
        (mkKind K_VECTOR 0 0 ||| flag) (listCount m lst)
        (LeanExe.loop ((listCount m lst + 2) / 3) (m, NONE) fun i st =>
          (allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| flag) st.2
            (vA lst ((listCount m lst + 2) / 3) i st.1.heap)
            (vB lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)
            (vD lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap),
           (allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| flag) st.2
            (vA lst ((listCount m lst + 2) / 3) i st.1.heap)
            (vB lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)
            (vD lst (listCount m lst) ((listCount m lst + 2) / 3) i st.1.heap)).val)).2 0 0 := rfl

theorem ofNat_vchunks {n : Nat} (hn : n < 2 ^ 32) :
    (UInt64.ofNat n + 2) / 3 = UInt64.ofNat ((n + 2) / 3) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_add, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
  show (n + 2) % 2 ^ 64 / 3 = _
  omega

theorem ofNat_cidx {C q k : Nat} (hq : q < C) (hC : C < 2 ^ 32) (hk : k < 3) :
    3 * (UInt64.ofNat C - 1 - UInt64.ofNat q) + UInt64.ofNat k =
      UInt64.ofNat (3 * (C - 1 - q) + k) := by
  apply UInt64.toNat_inj.mp
  have h1 : (1 : UInt64) ≤ UInt64.ofNat C := by
    rw [UInt64.le_iff_toNat_le, toNat_ofNat' (by omega)]; show 1 ≤ C; omega
  have h2 : UInt64.ofNat q ≤ UInt64.ofNat C - 1 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, toNat_ofNat' (by omega),
      toNat_ofNat' (by omega)]; show q ≤ C - 1; omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ h2,
    UInt64.toNat_sub_of_le _ _ h1, toNat_ofNat' (by omega), toNat_ofNat' (by omega),
    toNat_ofNat' (by omega), toNat_ofNat' (by omega)]
  show (3 * (C - 1 - q) % 2 ^ 64 + k) % 2 ^ 64 = 3 * (C - 1 - q) + k
  omega

/-- The words of the chunk of step `q` of `C`: the element words of the list from element
`3 (C - 1 - q)`, and 0 past the last. -/
theorem vwords {h : Array Slot} {t : Nat} {lst : UInt64} {es : List Datum}
    (hd : DatumRep h t lst (Datum.list es)) (hn : es.length < 2 ^ 32) {q : Nat}
    (hq : q < (es.length + 2) / 3) (k : Nat) (hk : k < 3) :
    (if k = 0 then vA lst (UInt64.ofNat ((es.length + 2) / 3)) (UInt64.ofNat q) h
      else if k = 1 then vB lst (UInt64.ofNat es.length) (UInt64.ofNat ((es.length + 2) / 3))
        (UInt64.ofNat q) h
      else vD lst (UInt64.ofNat es.length) (UInt64.ofNat ((es.length + 2) / 3)) (UInt64.ofNat q) h) =
    if 3 * ((es.length + 2) / 3 - 1 - q) + k < es.length then
      fa h ((fb h)^[3 * ((es.length + 2) / 3 - 1 - q) + k] lst) else 0 := by
  set C := (es.length + 2) / 3 with hC
  have h0 := ofNat_cidx (C := C) (q := q) (k := 0) hq (by omega) (by omega)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  have hlt : 3 * (C - 1 - q) < es.length := by omega
  have hrw : LeanExe.repeatWhile (3 * (UInt64.ofNat C - 1 - UInt64.ofNat q)) lst (fun _ => true)
      (fb h) = (fb h)^[3 * (C - 1 - q)] lst := by
    rw [repeatWhile_true, h0, toNat_ofNat' (by omega), Nat.add_zero]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp only [ite_true, Nat.add_zero, ite_eq_left hlt]
    unfold vA; rw [hrw]
  · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
    unfold vB
    have h1 := ofNat_cidx (C := C) (q := q) (k := 1) hq (by omega) (by omega)
    rw [show (UInt64.ofNat 1 : UInt64) = 1 from rfl] at h1
    rw [h1, hrw]
    by_cases hc1 : 3 * (C - 1 - q) + 1 < es.length
    · rw [ite_eq_left ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mpr hc1), ite_eq_left hc1,
        Function.iterate_succ_apply']
    · rw [ite_eq_right (fun h => hc1 ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mp h)),
        ite_eq_right hc1]
  · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false]
    unfold vD
    have h2 := ofNat_cidx (C := C) (q := q) (k := 2) hq (by omega) (by omega)
    rw [show (UInt64.ofNat 2 : UInt64) = 2 from rfl] at h2
    rw [h2, hrw]
    by_cases hc2 : 3 * (C - 1 - q) + 2 < es.length
    · rw [ite_eq_left ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mpr hc2), ite_eq_left hc2,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
    · rw [ite_eq_right (fun h => hc2 ((ReadL.ofNat_lt_ofNat (by omega) (by omega)).mp h)),
        ite_eq_right hc2]

/-- The chunks and the header of a new vector, from its last chunk, hold the element words of the
list at `lst` and zeros after them. -/
theorem vec_rep {h H : Array Slot} {t T : Nat} {lst : UInt64} {es : List Datum}
    (hd : DatumRep h t lst (Datum.list es)) (hn : es.length < 2 ^ 32)
    (htT : t + (es.length + 2) / 3 < T) (h24 : t + (es.length + 2) / 3 < 2 ^ 24) (ht1 : 1 ≤ t)
    (hq : ∀ q, q < (es.length + 2) / 3 → H[t + q]! =
      chunkS (mkKind K_CHUNK CH_VALUES 0) (vA lst (UInt64.ofNat ((es.length + 2) / 3)))
        (vB lst (UInt64.ofNat es.length) (UInt64.ofNat ((es.length + 2) / 3)))
        (vD lst (UInt64.ofNat es.length) (UInt64.ofNat ((es.length + 2) / 3))) h t q)
    (hh : H[t + (es.length + 2) / 3]! = ⟨mkKind K_VECTOR 0 0, UInt64.ofNat es.length,
      if (es.length + 2) / 3 = 0 then NONE else ref (t + (es.length + 2) / 3 - 1), 0, 0⟩) :
    VecShape H T false (ref (t + (es.length + 2) / 3)) (t + (es.length + 2) / 3) es.length
        (spCs t ((es.length + 2) / 3)) ∧
      ∀ j, j < 3 * ((es.length + 2) / 3) → payload H (spCs t ((es.length + 2) / 3)) j =
        if j < es.length then fa h ((fb h)^[j] lst) else 0 := by
  set C := (es.length + 2) / 3 with hC
  have hcl : ∀ C', C' ≤ C → ChunkList H T (chunkOk CH_VALUES false)
      (if C' = 0 then NONE else ref (t + C' - 1)) (spCs t C') := by
    intro C'
    induction C' with
    | zero => intro _; trivial
    | succ C' ih =>
      intro hC'
      rw [ite_eq_right (by omega), show t + (C' + 1) - 1 = t + C' by omega]
      have e := hq C' (by omega)
      have hkb : kindByte (H[t + C']!).kind = K_CHUNK := by
        rw [e]; exact kindByte_mkKind (by decide) (by decide)
      have hok : chunkOk CH_VALUES false (H[t + C']!).kind := by rw [e]; rfl
      refine ⟨⟨rfl, by omega, by omega, by omega⟩, hkb, hok, ?_⟩
      rw [e]
      exact ih (by omega)
  refine ⟨⟨⟨rfl, by omega, by omega, h24⟩, by rw [hh]; rfl, by rw [hh], hn,
    by rw [spCs_length], by rw [hh]; exact hcl C le_rfl⟩, fun j hj => ?_⟩
  unfold payload
  rw [spCs_get t C (j / 3) (by omega), hq _ (by omega)]
  unfold chunkS
  have hw := vwords hd hn (q := C - 1 - j / 3) (by omega) (j % 3) (by omega)
  rw [show 3 * (C - 1 - (C - 1 - j / 3)) + j % 3 = j by omega] at hw
  have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h3 with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by show j % 3 + 1 = 1; omega)]
    rw [e] at hw; exact hw
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by show j % 3 + 1 = 2; omega)]
    rw [e] at hw; exact hw
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by show j % 3 + 1 = 3; omega)]
    rw [e] at hw; exact hw

/-- The invariants after allocations of slots that are no symbols, given the links of chunks
after them, the padding of the new vectors, the ends of the chains of the new strings and vectors,
and the new and the changed slots fixed. -/
theorem Glob.extV {h h' : Array Slot} {t t' : Nat} {syms : UInt64} (hg : Glob h t syms)
    (ht : t ≤ t') (hk : KeepsOther h t h')
    (hkind : ∀ i, 1 ≤ i → i < t → (h'[i]!).kind = (h[i]!).kind)
    (hnew : ∀ i, t ≤ i → i < t' → kindByte (h'[i]!).kind ≠ 0 ∧
      ReadKind (kindByte (h'[i]!).kind) ∧ kindByte (h'[i]!).kind ≠ K_SYMBOL)
    (hpad : ∀ i cs, t ≤ i → i < t' → kindByte (h'[i]!).kind = K_VECTOR →
      cs.length = ((h'[i]!).a.toNat + 2) / 3 → ChunkList h' t' (fun _ => True) (h'[i]!).b cs →
      ∀ j, (h'[i]!).a.toNat ≤ j → j < 3 * cs.length → payload h' cs j = 0)
    (hends : ∀ i, t ≤ i → i < t' →
      (kindByte (h'[i]!).kind = K_STRING ∨ kindByte (h'[i]!).kind = K_VECTOR) → ChunkEndAt h' t' i)
    (hlinks : ChunkLinks h' t')
    (hfix : ∀ i, Used h' t' i → (t ≤ i ∨ h'[i]! ≠ h[i]!) → SlotFixed h' t' i) :
    Glob h' t' syms := by
  have hsym : ∀ i, 1 ≤ i → i < t' → kindByte (h'[i]!).kind = K_SYMBOL → i < t ∧ h'[i]! = h[i]! := by
    intro i h1 h2 hs
    have hit : i < t := by
      by_contra hc
      exact (hnew i (by omega) h2).2.2 hs
    refine ⟨hit, hk i (hg.used h1 hit) ?_ ?_⟩ <;> rw [← hkind i h1 hit, hs] <;> decide
  have hsymat : ∀ i x, SymAt h' t' (ref i) i x → SymAt h t (ref i) i x := by
    intro i x hs
    obtain ⟨hit, e⟩ := hsym i hs.1.2.1 hs.1.2.2.1 hs.2.1.kindByte
    have hkb : kindByte (h[i]!).kind = K_SYMBOL := by rw [← e]; exact hs.2.1.kindByte
    obtain ⟨y, hy, -⟩ := hg.symsOk i hs.1.2.1 hit hkb
    have hy' := symAt_tr hk ht hy
    have : x = y := SymObj.unique ⟨i, hs⟩ ⟨i, hy'⟩
    subst this
    exact hy
  refine ⟨fun i j x hi hj => hg.uniq i j x (hsymat i x hi) (hsymat j x hj), ?_, ?_, hlinks, ?_, ?_,
    fun i h1 h2 hkb cs hlen hcl => ?_, fixed_tr hg.fixed ht hkind hfix⟩
  · intro i h1 h2 hkb
    obtain ⟨hit, e⟩ := hsym i h1 h2 hkb
    obtain ⟨y, hy, hk1, hk2, hk3⟩ := hg.symsOk i h1 hit (by rw [← e]; exact hkb)
    exact ⟨y, symAt_tr hk ht hy, by rw [e]; exact hk1, by rw [e]; exact hk2, hk3⟩
  · obtain ⟨is, hl, hnd, hall⟩ := hg.chain
    have hl' : ∀ {w : UInt64} {is : List Nat}, SymList h t w is → SymList h' t' w is := by
      intro w is hl
      induction is generalizing w with
      | nil => exact hl
      | cons i is ih =>
        obtain ⟨ho, hkb, hr⟩ := hl
        have e := hk.of_kind (K := K_SYMBOL) ho.2.1 ho.2.2.1 hkb (by decide) (by decide) (by decide)
        exact ⟨ho.mono ht, by rw [e]; exact hkb, by rw [e]; exact ih hr⟩
    refine ⟨is, hl' hl, hnd, fun i h1 h2 hkb => ?_⟩
    obtain ⟨hit, e⟩ := hsym i h1 h2 hkb
    exact hall i h1 hit (by rw [← e]; exact hkb)
  · intro i h1 h2
    by_cases hit : i < t
    · rw [hkind i h1 hit]; exact hg.kinds i h1 hit
    · exact ⟨(hnew i (by omega) h2).1, (hnew i (by omega) h2).2.1⟩
  · intro i cs h1 h2 hkb hlen hcl j hj1 hj2
    by_cases hit : i < t
    · have hkb' : kindByte (h[i]!).kind = K_VECTOR := by rw [← hkind i h1 hit]; exact hkb
      have e : h'[i]! = h[i]! := hk.of_kind (K := K_VECTOR) h1 hit hkb' (by decide) (by decide)
        (by decide)
      have hkeep : ∀ x, Used h t x → kindByte (h[x]!).kind = K_CHUNK → h'[x]! = h[x]! :=
        fun x hu hkc => hk.of_kind (K := K_CHUNK) hu.1 hu.2.1 hkc (by decide) (by decide) (by decide)
      have hkd : ∀ x, Used h t x → (h'[x]!).kind = (h[x]!).kind := fun x hu => hkind x hu.1 hu.2.1
      rw [e] at hcl hlen hj1
      have hcl' := chunkList_old hg.links hkeep hkd h1 hit (Or.inl ⟨Or.inr hkb', rfl⟩) hcl
      have hcs : ∀ c ∈ cs, h'[c]! = h[c]! := fun c hc =>
        hkeep c (ChunkList.used hcl' c hc) (chunkList_kind hcl' c hc)
      rw [payload_congr hcs hj2]
      exact hg.pad i cs h1 hit hkb' hlen hcl' j hj1 hj2
    · exact hpad i cs (by omega) h2 hkb hlen hcl j hj1 hj2
  · by_cases hit : i < t
    · exact Glob.ends_old hg hk hkind h1 hit hkb hlen hcl
    · exact hends i (by omega) h2 hkb cs hlen hcl

theorem keeps_of_eq {h h' : Array Slot} {t : Nat} (hk : ∀ x, x < t → h'[x]! = h[x]!) :
    KeepsOther h t h' := fun i hu _ _ => hk i hu.2.1

/-- The slots of the elements of a list, at words that the payload of `cs` repeats from position
`k`, are among the slots of the list. -/
theorem elemFoot_list {h h' : Array Slot} {t t' : Nat} (hk : ∀ x, x < t → h'[x]! = h[x]!)
    (htt : t ≤ t') {cs : List Nat} : ∀ {es : List Datum} {w : UInt64} {k : Nat},
    DatumRep h t w (Datum.list es) →
    (∀ j, j < es.length → payload h' cs (k + j) = fa h ((fb h)^[j] w)) →
    ∀ x, (elemFoot h' cs k (Datum.list es)).count x ≤ (footList h w (Datum.list es)).count x
  | [], _, _, _, _, x => by simp [Datum.list, Datum.ofList, elemFoot]
  | e :: es, w, k, hd, hp, x => by
    cases hd with
    | @pair _ i n _ _ ho hkd ha hd =>
      have hw := ho.1
      subst hw
      have hp0 := hp 0 (by simp)
      rw [Nat.add_zero, Function.iterate_zero_apply, fa_ref h ho.lt] at hp0
      have hfoot : footList h' (h[i]!).a e = footList h (h[i]!).a e :=
        (datumRep_tr (keeps_of_eq hk) htt ha fun y hy => hk y (datumRep_foot_lt ha y hy).2).2
      have ih := elemFoot_list hk htt (es := es) (w := (h[i]!).b) (k := k + 1) hd (fun j hj => by
        have := hp (j + 1) (by simp; omega)
        rw [Function.iterate_succ_apply, fb_ref h ho.lt, show k + (j + 1) = k + 1 + j by omega]
          at this
        exact this) x
      show (footList h' (payload h' cs k) e ++ elemFoot h' cs (k + 1) (Datum.list es)).count x ≤
        (footList h (ref i) (.pair e (Datum.list es))).count x
      rw [footList_pair h ho.lt, hp0, hfoot, List.count_append, List.count_cons, List.count_append]
      omega

/-- The element words of a list agree between two arenas that agree below `t`. -/
theorem vcell_congr {h H : Array Slot} {t : Nat} {lst : UInt64} {es : List Datum}
    (hd : DatumRep h t lst (Datum.list es)) (hH : ∀ x, x < t → H[x]! = h[x]!) :
    ∀ j, j < es.length → fa H ((fb H)^[j] lst) = fa h ((fb h)^[j] lst) := by
  intro j hj
  rw [walk_congr hd hH j (by omega)]
  obtain ⟨c, hc, ho, -, -⟩ := (list_walk hd).1 j hj
  rw [hc, fa_ref H ho.lt, fa_ref h ho.lt, hH c ho.2.2.1]

/-- `listToVector` of the list of `es` at `lst`: the vector at `top + C` with its chunks from
`top`, or out of space. -/
theorem vbuild_spec {m0 P : Machine} (hm : Inv P) (hf : P.free = NONE) (hl : P.status = 0)
    (hr : ReadRegs m0 P) (hg : Glob P.heap P.top.toNat P.syms) {lst : UInt64} {es : List Datum}
    (hd : DatumRep P.heap P.top.toNat lst (Datum.list es)) (hn : es.length < 2 ^ 32)
    (hcap : es.length ≤ P.cap.toNat) {t : Nat} (ht : P.top.toNat = t) {V : Machine}
    (hV : listToVector P lst 0 = V) :
    (t + (es.length + 2) / 3 + 1 ≤ P.cap.toNat ∧ Inv V ∧ V.status = 0 ∧ V.free = NONE ∧
      V.top.toNat = t + (es.length + 2) / 3 + 1 ∧ PRegs P V ∧
      V.val = ref (t + (es.length + 2) / 3) ∧
      Evo P.heap t V.heap (t + (es.length + 2) / 3 + 1) [] ∧
      Glob V.heap (t + (es.length + 2) / 3 + 1) V.syms ∧
      DatumRep V.heap (t + (es.length + 2) / 3 + 1) V.val (.vec (Datum.list es)) ∧
      footList V.heap V.val (.vec (Datum.list es)) = (t + (es.length + 2) / 3) ::
        (spCs t ((es.length + 2) / 3) ++
          elemFoot V.heap (spCs t ((es.length + 2) / 3)) 0 (Datum.list es)) ∧
      ∀ x, (elemFoot V.heap (spCs t ((es.length + 2) / 3)) 0 (Datum.list es)).count x ≤
        (footList P.heap lst (Datum.list es)).count x) ∨
    (P.cap.toNat < t + (es.length + 2) / 3 + 1 ∧ Spent m0 V ∧ KeepK P V) := by
  set C := (es.length + 2) / 3 with hC
  have hcnt : listCount P lst = UInt64.ofNat es.length := list_count hd hcap hn
  rw [listToVector_eq, hcnt, ofNat_vchunks hn, or_zero, or_zero] at hV
  have hK : mkKind K_CHUNK CH_VALUES 0 &&& MARKED = 0 := mkKind_and_marked (by decide) (by decide)
  have hd' := ht ▸ hd
  have hloop := chunkLoop_spec (m0 := m0) hm hf hl hr hK (vA lst (UInt64.ofNat C))
    (vB lst (UInt64.ofNat es.length) (UInt64.ofNat C)) (vD lst (UInt64.ofNat es.length) (UInt64.ofNat C))
    C (by omega) (fun i H hi hH => by
      have hiq : i = UInt64.ofNat i.toNat := UInt64.ofNat_toNat.symm
      generalize i.toNat = q at hi hiq
      subst hiq
      have hdH : DatumRep H P.top.toNat lst (Datum.list es) :=
        (datumRep_tr (keeps_of_eq hH) le_rfl hd fun y hy => hH y (datumRep_foot_lt hd y hy).2).1
      have hc := vcell_congr hd hH
      have w0 := vwords hdH hn hi 0 (by omega)
      have w0' := vwords hd hn hi 0 (by omega)
      have w1 := vwords hdH hn hi 1 (by omega)
      have w1' := vwords hd hn hi 1 (by omega)
      have w2 := vwords hdH hn hi 2 (by omega)
      have w2' := vwords hd hn hi 2 (by omega)
      simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 1 by decide, ite_false] at w0 w0' w1 w1' w2 w2'
      refine ⟨by rw [w0, w0']; split <;> [rw [hc _ (by omega)]; rfl],
        by rw [w1, w1']; split <;> [rw [hc _ (by omega)]; rfl],
        by rw [w2, w2']; split <;> [rw [hc _ (by omega)]; rfl]⟩)
  generalize LeanExe.loop (UInt64.ofNat C) (P, NONE) _ = st at hloop hV
  have hcap0 := hm.cap_le
  have ht1 : 1 ≤ t := ht ▸ hm.top_pos
  rcases hloop with ⟨hle, hSi, hSs, hSf, hSt, hSr, hSb, hSq, hst2⟩ | ⟨hlt, hsp, hkk⟩
  · rw [ht] at hSt hSb hSq hst2
    have hcapS : st.1.cap = P.cap := by rw [hSr]
    by_cases hc : st.1.top < st.1.cap
    · rw [alloc_eq hSi hSf hc, hst2] at hV
      have hct : st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcapS, hSt] at hct
      have hsz : st.1.top.toNat < st.1.heap.size := by rw [hSi.size]; exact hc
      have hinv1 := inv_alloc hSi hSf hc (kind := mkKind K_VECTOR 0 0)
        (mkKind_and_marked (by decide) (by decide)) (UInt64.ofNat es.length)
        (if C = 0 then NONE else ref (t + C - 1)) 0 0
      rw [hV] at hinv1
      subst hV
      generalize hhd : (⟨mkKind K_VECTOR 0 0, UInt64.ofNat es.length,
        if C = 0 then NONE else ref (t + C - 1), 0, 0⟩ : Slot) = hdr at hinv1 ⊢
      rw [hSt] at hsz hinv1 ⊢
      have hget : ∀ x, (st.1.heap.set! (t + C) hdr)[x]! = if x = t + C then hdr else st.1.heap[x]! :=
        fun x => set_get hsz hdr x
      have hqc : ∀ q, q < C → (st.1.heap.set! (t + C) hdr)[t + q]! =
          chunkS (mkKind K_CHUNK CH_VALUES 0) (vA lst (UInt64.ofNat C))
            (vB lst (UInt64.ofNat es.length) (UInt64.ofNat C))
            (vD lst (UInt64.ofNat es.length) (UInt64.ofNat C)) P.heap t q := by
        intro q hq; rw [hget, ite_eq_right (by omega), hSq q hq]
      have hh : (st.1.heap.set! (t + C) hdr)[t + C]! = ⟨mkKind K_VECTOR 0 0, UInt64.ofNat es.length,
          if C = 0 then NONE else ref (t + C - 1), 0, 0⟩ := by rw [hget, ite_eq_left rfl, ← hhd]
      have hkeep : ∀ x, x < t → (st.1.heap.set! (t + C) hdr)[x]! = P.heap[x]! := fun x hx => by
        rw [hget, ite_eq_right (by omega), hSb x hx]
      have hrep := vec_rep (h := P.heap) (H := st.1.heap.set! (t + C) hdr) (T := t + C + 1) hd' hn
        (by omega) (by omega) ht1 hqc hh
      have ev : Evo P.heap t (st.1.heap.set! (t + C) hdr) (t + C + 1) [] :=
        ⟨by omega, fun x hx _ => hkeep x hx, fun x hx => by rw [hkeep x hx],
          fun x hx => absurd hx List.not_mem_nil⟩
      have hnewk : ∀ x, t ≤ x → x < t + C + 1 →
          kindByte ((st.1.heap.set! (t + C) hdr)[x]!).kind = K_CHUNK ∨
          kindByte ((st.1.heap.set! (t + C) hdr)[x]!).kind = K_VECTOR := by
        intro x h1 h2
        by_cases hxC : x = t + C
        · rw [hxC, hh]; exact Or.inr (kindByte_mkKind (by decide) (by decide))
        · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
          rw [hqc q (by omega)]; exact Or.inl (kindByte_mkKind (by decide) (by decide))
      have hlinks : ChunkLinks (st.1.heap.set! (t + C) hdr) (t + C + 1) := by
        refine ChunkLinks.vector (C := C) (F := fun q => t + q) (ht ▸ hg.links) (by omega)
          (fun q q' _ _ e => by simpa using e) (fun q hq => ⟨by omega, by omega, by omega⟩)
          (fun x hx hne => ⟨?_, ?_⟩) (fun x c h1 h2 hc hli q hq => ?_)
          (fun q hq => ⟨?_, ?_⟩) ⟨?_, ?_⟩
        · by_contra hxt
          exact hne (x - t) (by omega) (by omega)
        · have : x < t := by
            by_contra hxt
            exact hne (x - t) (by omega) (by omega)
          exact hkeep x this
        · intro e
          rw [← ht] at h2
          rcases hg.links.1 x c h1 h2 hc hli with h0 | hu
          · omega
          · have := hu.2.1; omega
        · show kindByte ((st.1.heap.set! (t + C) hdr)[t + q]!).kind = K_CHUNK
          rw [hqc q hq]; exact kindByte_mkKind (by decide) (by decide)
        · show ((st.1.heap.set! (t + C) hdr)[t + q]!).a = if q = 0 then NONE else ref (t + (q - 1))
          rw [hqc q hq]
          by_cases h0 : q = 0
          · simp [chunkS, h0]
          · simp only [chunkS, h0, ite_false]; congr 1; omega
        · show kindByte ((st.1.heap.set! (t + C) hdr)[t + C]!).kind = K_STRING ∨ _
          rw [hh]; exact Or.inr (kindByte_mkKind (by decide) (by decide))
        · show ((st.1.heap.set! (t + C) hdr)[t + C]!).b = if C = 0 then NONE else ref (t + (C - 1))
          rw [hh]
          by_cases h0 : C = 0
          · simp [h0]
          · simp only [h0, ite_false]; congr 1; omega
      have hglob : Glob (st.1.heap.set! (t + C) hdr) (t + C + 1) st.1.syms := by
        have hsy : st.1.syms = P.syms := by rw [hSr]
        rw [hsy]
        refine (ht ▸ hg).extV (by omega) (ht ▸ ev.keepsOther) (fun x _ hx => ev.kind x (ht ▸ hx))
          (fun x h1 h2 => ?_) (fun x cs h1 h2 hkb hlen hcl j hj1 hj2 => ?_)
          (fun x h1 h2 hkb => ?_) hlinks (fun x hu hc => ?_)
        · rcases hnewk x (ht ▸ h1) h2 with e | e <;> rw [e] <;>
            exact ⟨by decide, by unfold ReadKind; decide, by decide⟩
        · have hxC : x = t + C := by
            by_contra hne
            obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            rw [hqc q (by omega)] at hkb
            have : kindByte (mkKind K_CHUNK CH_VALUES 0) = K_CHUNK :=
              kindByte_mkKind (by decide) (by decide)
            change kindByte (mkKind K_CHUNK CH_VALUES 0) = K_VECTOR at hkb
            rw [this] at hkb; cases hkb
          subst hxC
          rw [hh] at hlen hcl hj1
          simp only [toNat_ofNat' (show es.length < 2 ^ 64 by omega)] at hlen hj1
          have e1 := chunkList_chainSlots hcl
          have e2 := chunkList_chainSlots hrep.1.2.2.2.2.2
          rw [hh, spCs_length] at e2
          rw [hlen, ← hC, e2] at e1
          subst e1
          rw [(hrep.2 j (by rw [spCs_length] at hj2; omega)), ite_eq_right (by omega)]
        · have hxC : x = t + C := by
            by_contra hne
            obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            have hc : kindByte ((st.1.heap.set! (t + C) hdr)[t + q]!).kind = K_CHUNK := by
              rw [hqc q (by omega)]; exact kindByte_mkKind (by decide) (by decide)
            rw [hc] at hkb; exact absurd hkb (by decide)
          rw [hxC]
          refine hrep.1.chunkEndAt ?_
          rw [hh]
          exact spCs_end (fun q hq => by rw [hqc q hq]; rfl) C le_rfl
        · have hxt : t ≤ x := by
            rcases ev.changed hc with hc | hc
            · exact hc
            · exact absurd hc List.not_mem_nil
          have hx2 := hu.2.1
          have husedN : ∀ y, t ≤ y → y < t + C + 1 →
              Used (st.1.heap.set! (t + C) hdr) (t + C + 1) y := fun y h1 h2 =>
            ⟨by omega, h2, by rcases hnewk y h1 h2 with e | e <;> rw [e] <;> decide⟩
          by_cases hxC : x = t + C
          · rw [hxC]
            exact slotFixed_head hh (Or.inr rfl)
              (anchored_link (C = 0) (by omega) fun _ => husedN _ (by omega) (by omega))
          · obtain ⟨q, rfl⟩ : ∃ q, x = t + q := ⟨x - t, by omega⟩
            have hq : q < C := by omega
            have helem : ∀ j, Anchored (st.1.heap.set! (t + C) hdr) (t + C + 1)
                (if j < es.length then fa P.heap ((fb P.heap)^[j] lst) else 0) := by
              intro j
              split
              · next hj =>
                obtain ⟨c, hcj, ho, -, hdc⟩ := (list_walk hd').1 j hj
                rw [hcj, fa_ref _ ho.lt]
                exact Anchored.mono (fun _ hy => ev.used hy) (datumRep_anchored hdc)
              · exact anchored_zero _ _
            have w0 := vwords hd' hn hq 0 (by omega)
            have w1 := vwords hd' hn hq 1 (by omega)
            have w2 := vwords hd' hn hq 2 (by omega)
            simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
              show (2 : Nat) ≠ 1 by decide, ite_false] at w0 w1 w2
            refine slotFixed_all (hqc q hq) fixedKind_values
              (anchored_link (q = 0) (by omega) fun _ => husedN _ (by omega) (by omega)) ?_ ?_ ?_
            · show Anchored _ _ (vA lst (UInt64.ofNat C) (UInt64.ofNat q) P.heap)
              rw [w0]; exact helem _
            · show Anchored _ _ (vB lst (UInt64.ofNat es.length) (UInt64.ofNat C) (UInt64.ofNat q)
                P.heap)
              rw [w1]; exact helem _
            · show Anchored _ _ (vD lst (UInt64.ofNat es.length) (UInt64.ofNat C) (UInt64.ofNat q)
                P.heap)
              rw [w2]; exact helem _
      have hrepD : DatumRep (st.1.heap.set! (t + C) hdr) (t + C + 1) (ref (t + C))
          (.vec (Datum.list es)) := by
        refine .vec hrep.1 fun j hj => ?_
        rw [hrep.2 j (by omega), ite_eq_left hj]
        obtain ⟨c, hcj, ho, -, hdc⟩ := (list_walk hd').1 j hj
        rw [hcj, fa_ref _ ho.lt]
        exact (datumRep_tr (keeps_of_eq hkeep) (by omega) hdc fun y hy =>
          hkeep y (datumRep_foot_lt hdc y hy).2).1
      have hcs : chainSlots (st.1.heap.set! (t + C) hdr) Slot.a ((es.length + 2) / 3)
          ((st.1.heap.set! (t + C) hdr)[t + C]!).b = spCs t C := by
        have := chunkList_chainSlots hrep.1.2.2.2.2.2
        rw [spCs_length] at this
        exact this
      refine Or.inl ⟨by omega, hinv1, hSs, hSf,
        by show (st.1.top + 1).toNat = _; rw [top_succ_toNat hSi hc, hSt],
        by unfold PRegs at hSr ⊢; rw [hSr], rfl, ev, hglob, hrepD, ?_, ?_⟩
      · show footList _ (ref (t + C)) _ = _
        rw [footList_vec _ (by omega), ← hC, hcs]
      · exact elemFoot_list (t' := t + C + 1) hkeep (by omega) hd' fun j hj => by
          rw [Nat.zero_add, hrep.2 j (by omega), ite_eq_left hj]
    · have hct : ¬ st.1.top.toNat < st.1.cap.toNat := hc
      rw [hcapS, hSt] at hct
      rw [← hV]
      exact Or.inr ⟨by omega, Spent.of_alloc hSi (regs_trans hr hSr.dregs.readRegs) hSf hc hSs _ _ _ _ _,
        KeepK.alloc_full ⟨by rw [hSr], fun x hx => by rw [hSb x (ht ▸ hx)]⟩ hSf hc hSs _ _ _ _ _⟩
  · rw [← hV]
    exact Or.inr ⟨by omega, hsp.alloc _ _ _ _ _, hkk.alloc_spent hsp _ _ _ _ _⟩

theorem list_len_le {h : Array Slot} {t : Nat} : ∀ {es : List Datum} {w : UInt64},
    DatumRep h t w (Datum.list es) → es.length ≤ (footList h w (Datum.list es)).length
  | [], _, _ => by simp
  | e :: es, w, hd => by
    cases hd with
    | @pair _ i n _ _ ho _ _ hd =>
      have hw := ho.1
      subst hw
      have := list_len_le hd
      show es.length + 1 ≤ (footList h (ref i) (.pair e (Datum.list es))).length
      rw [footList_pair h ho.lt]
      simp only [List.length_cons, List.length_append]
      omega

theorem nodup_len_le {L : List Nat} {t : Nat} (hL : L.Nodup) (h : ∀ x ∈ L, 1 ≤ x ∧ x < t) :
    L.length ≤ t - 1 := by
  have hs : L ⊆ List.range' 1 (t - 1) := fun x hx => by
    rw [List.mem_range'_1]; have := h x hx; omega
  have := (List.subperm_of_subset hL hs).length_le
  rwa [List.length_range'] at this

theorem spCs_nodup (t : Nat) : ∀ C, (spCs t C).Nodup
  | 0 => List.nodup_nil
  | C + 1 => List.nodup_cons.mpr ⟨fun h => by have := spCs_mem h; omega, spCs_nodup t C⟩

/-- `)` that closes a vector frame: the vector of its list delivered, or out of space. -/
theorem step_vclose {src : LeanExe.Bytes} {m0 M : Machine} {acc : List Datum} {K2 : List RF}
    {prog : List Datum} {F G : List Nat} {p0 q : Nat}
    (hc : Ctx src m0 M (.vec acc :: K2) prog F G p0 q) :
    StepOk src m0 (readClose M (UInt64.ofNat q)) (closeR (.vec acc :: K2) prog q) := by
  have hH := hc.holds
  have hm := hH.inv
  have hq1 : UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) := (UInt64.ofNat_add q 1).symm
  have hle := hc.le
  have hlt := hc.lt
  have hs := hc.hs
  obtain ⟨i, Gf, F2, ho, hkind, hl, hrest, hF⟩ := hH.frames.inv_vec
  subst hF
  have hflag : M.flags &&& MUTABLE = 0 := by rw [hc.flags]; decide
  have e : readClose M (UInt64.ofNat q) =
      deliver (listToVector (popM M i (UInt64.ofNat (q + 1)))
        (if (M.heap[i]!).b == NONE then NILV else (M.heap[i]!).b) 0)
        (listToVector (popM M i (UInt64.ofNat (q + 1)))
          (if (M.heap[i]!).b == NONE then NILV else (M.heap[i]!).b) 0).val := by
    unfold readClose
    rw [ho.1, ite_eq_right (by simp [ref_ne_none ho.2.1 ho.lt])]
    simp only [subAt_ref _ ho.lt, fb_ref _ ho.lt, fa_ref _ ho.lt, hkind,
      subOf_frame _ _ (by decide : R_VEC < 256), hq1, hflag]
    simp [R_LIST, R_VEC]; rfl
  rw [e]
  show NextOk _ _ _ (deliverR K2 prog (.vec (Datum.list acc.reverse))).1
    (deliverR K2 prog (.vec (Datum.list acc.reverse))).2 (q + 1)
  obtain ⟨hd, hfd⟩ := lrep_datum hl
  generalize (if (M.heap[i]!).b == NONE then NILV else (M.heap[i]!).b) = lst at hd hfd
  have hP := pop_holds hH hrest (UInt64.ofNat (q + 1))
  set P := popM M i (UInt64.ofNat (q + 1)) with hPdef
  have hPh : P.heap = M.heap := rfl
  have hPt : P.top = M.top := rfl
  have hnd := hH.nodup
  have hlt' := hH.lt
  have hGf : Gf.Nodup := by
    have := (List.nodup_append.mp hnd).1
    exact (List.nodup_append.mp (List.nodup_cons.mp this).2).1
  have hGfl : (acc.reverse).length ≤ M.top.toNat - 1 := by
    have h1 := list_len_le hd
    rw [hfd] at h1
    have h2 := nodup_len_le hGf fun x hx => hlt' x (by simp [hx])
    omega
  have hcap0 := hm.cap_le
  have htl := hm.top_le
  have hn : acc.reverse.length < 2 ^ 32 := by
    have : M.top.toNat ≤ 2 ^ 24 + 1 := by
      have := Nat.max_le.mpr ⟨hcap0, show 1 ≤ 2 ^ 24 by decide⟩; omega
    omega
  have hcapn : acc.reverse.length ≤ P.cap.toNat := by
    show _ ≤ M.cap.toNat
    by_cases hc0 : M.cap.toNat = 0
    · have : M.top.toNat ≤ 1 := by rw [hc0] at htl; simpa using htl
      omega
    · have : M.top.toNat ≤ M.cap.toNat := by
        rw [Nat.max_eq_left (by omega)] at htl; exact htl
      omega
  generalize hV : listToVector P lst 0 = V
  have hbuild := vbuild_spec (m0 := m0) hP.inv hP.free hP.live (regs_trans hc.regs rfl) hP.glob hd hn
    hcapn (show P.top.toNat = M.top.toNat from rfl) hV
  have hrl : acc.reverse.length = acc.length := List.length_reverse
  have hPc : P.cap = M.cap := rfl
  set C := (acc.reverse.length + 2) / 3 with hC
  set t := M.top.toNat with htdef
  rcases hbuild with ⟨hle', hinv', hst', hfr', htop', hpr', hval', hev', hglob', hrep', hfoot',
    hcnt'⟩ | ⟨hlt', hsp', hkk'⟩
  · have hI : Holds V K2 prog F2 G := holds_alloc hP hinv' hst' hfr' (by rw [hpr']) (by rw [hpr'])
      (by rw [hpr']) (by rw [htop']; exact hev') (by rw [htop']; exact hglob')
    have hnd2 : (((t + C) :: (spCs t C ++ elemFoot V.heap (spCs t C) 0 (Datum.list acc.reverse)))
        ++ F2 ++ G).Nodup := by
      have hL : (((t + C) :: spCs t C) ++ (Gf ++ F2 ++ G)).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨fun h => by have := spCs_mem h; omega, spCs_nodup t C⟩,
          ?_, fun a ha b hb => ?_⟩
        · have := (List.nodup_append.mp hnd)
          rw [List.nodup_append]
          exact ⟨(List.nodup_cons.mp this.1).2, this.2.1, fun a ha b hb => this.2.2 a
            (List.mem_cons_of_mem _ ha) b hb⟩
        · have h1 : t ≤ a := by
            rcases List.mem_cons.mp ha with rfl | ha
            · omega
            · exact (spCs_mem ha).1
          have h2 : b < t := by
            rcases List.mem_append.mp hb with hb | hb
            · exact (hlt' b (List.mem_append_left _ (List.mem_cons_of_mem _ hb))).2
            · exact (hlt' b (List.mem_append_right _ hb)).2
          omega
      refine nodup_tool hL fun x => ?_
      have := hcnt' x
      rw [hPh, hfd] at this
      simp only [List.count_append, List.count_cons] at this ⊢
      omega
    exact deliver_next (extra := C + 1)
      (Fd := (t + C) :: (spCs t C ++ elemFoot V.heap (spCs t C) 0 (Datum.list acc.reverse)))
      hc.start hm hH.free hc.cap hc.regs hc.cost hI ⟨by rw [htop']; exact hrep', hfoot', hnd2⟩
      (regs_trans (show ReadRegs M P from rfl) hpr'.dregs.readRegs)
      (by show V.mode = READ; rw [hpr']; exact hc.mode)
      (by show V.flags = F_CIN_EOF; rw [hpr']; exact hc.flags)
      (by show V.pos.toNat = _; rw [hpr']; exact toNat_succ (by omega)) (by omega) (by omega)
      (wf_tail hc.wf) (delOk_of (wf_tail hc.wf) (wf_top hc.wf))
      (by show V.top.toNat = _; rw [htop']; omega) (by simp only [pot]; omega)
  · have hroom := room_eq hm hH.free
    rw [hPc] at hlt'
    refine space_of (c := C + 1) hc.start hm hH.free hc.cap (hsp'.deliver_keep hkk' hrest _)
      (by rw [hroom]; show M.cap.toNat - M.top.toNat < _; omega) hc.cost (by omega) (by omega) ?_
    have := dcost_pot K2 prog (.vec (Datum.list acc.reverse))
    simp only [pot]
    omega

end ReadM

end Demos.Scheme.Refinement
