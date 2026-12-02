module

public import Demos.Scheme.Refinement.StrBase

@[expose] public section

/-! The procedures of vectors beyond `vector?` and `list->vector` (§6.8): `StrSim` for
`make-vector`, `vector-length`, `vector->list`, `vector`, `vector-ref`, and `vector-set!`.

`make-vector` and `vector` allocate the chunks of a fresh mutable vector from the last to the
first, each flagged and linked to the chunk allocated before it, and then the header, as
`listToVector` does.  `StrVec.EvalOk.freshVec` places the reference's identity of the vector on the
header and the element locations on the chunks' payload fields.  `vector->list` allocates a fresh
mutable pair for each element from the first and links each to the next, and `StrVec.EvalOk.ofFwd`
places the locations of the reference's list, whose pairs `listTail` allocates from the last
element.  `vector-ref` and `vector-set!` walk the chunk list to the chunk of the index, and
`vector-set!` writes a payload field of a mutable vector's chunk, the place of the element's
location.  `vector->list` and `vector` allocate without a check of the free slots first, and a
failed allocation ends the call out of space, as `StrVec.space` states. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

namespace StrVec

/-! ## Out of space -/

/-- A call that ends out of space when the arena lacks the rule's cost in free slots, with the
registers of `EvalRegs` unchanged. -/
theorem space {pc : Prim → List Val → State → Nat} {T : TopRel} {src : LeanExe.Bytes}
    {φ : LocMap} {m m' : Machine} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    {r : Config × Demos.Scheme.Semantics.Ports.World} (hst : m'.status = S_SPACE)
    (hr : EvalRegs m m') (hcap : m.cap.toNat < m.top.toNat + stepCost pc c) :
    StepEndIO pc T src φ m m' c w r := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have h5 := h4
  simp only [consoleRegs, Prod.mk.injEq] at h5
  obtain ⟨h6, hout, -, hmark, -⟩ := h5
  exact ⟨⟨h1, h2, h3, h6⟩, Or.inl ⟨hst, hmark, fun i _ => by rw [hout], Or.inl hcap⟩⟩

/-! ## Words and indices -/

theorem ofNat32 {a : Nat} (ha : a < 2 ^ 32) : (UInt64.ofNat a).toNat = a :=
  UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem ofNat_div3 {k : Nat} (hk : k < 2 ^ 32) : UInt64.ofNat k / 3 = UInt64.ofNat (k / 3) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, ofNat32 hk, ofNat32 (by omega)]
  rfl

theorem ofNat_mod3 {k : Nat} (hk : k < 2 ^ 32) : UInt64.ofNat k % 3 = UInt64.ofNat (k % 3) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, ofNat32 hk, ofNat32 (by omega)]
  rfl

theorem none_ne_ref {i : Nat} (h1 : 1 ≤ i) (h61 : i < 2 ^ 61) : (ref i == NONE) = false := by
  rw [beq_eq_false_iff_ne, show NONE = ref 0 by decide]
  intro e
  have := (ref_inj h61 (by omega)).mp e
  omega

/-- A count below `2 ^ 32` is an exact integer of the profile. -/
theorem count32_int {n : Nat} (hn : n < 2 ^ 32) :
    Demos.Scheme.Semantics.Numeric.fixnumMin ≤ (n : Int) ∧
      (n : Int) ≤ Demos.Scheme.Semantics.Numeric.fixnumMax := by
  unfold Demos.Scheme.Semantics.Numeric.fixnumMin Demos.Scheme.Semantics.Numeric.fixnumMax
  omega

theorem getD_eq {l : List Loc} {j : Nat} (hj : j < l.length) : l.getD j 0 = l[j]! := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    getElem!_pos l j hj]

/-! ## Chunk lists -/

/-- The chunks of a chunk list in order: its word refers to the first, and the field `a` of each
but the last refers to the next. -/
theorem chunkList_get {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs →
      (cs ≠ [] → w = ref cs[0]!) ∧ ∀ q < cs.length, Obj t (ref cs[q]!) cs[q]! ∧
        kindByte (h[cs[q]!]!).kind = K_CHUNK ∧ ok (h[cs[q]!]!).kind ∧
        (q + 1 < cs.length → (h[cs[q]!]!).a = ref cs[q + 1]!)
  | _, [], _ => ⟨fun hne => absurd rfl hne, fun q hq => absurd hq (by simp)⟩
  | w, i :: cs, hc => by
    obtain ⟨ho, hk, hok, hr⟩ := hc
    have ih := chunkList_get hr
    refine ⟨fun _ => by rw [ho.1]; simp, fun q hq => ?_⟩
    cases q with
    | zero =>
      simp only [List.getElem!_cons_zero]
      refine ⟨⟨rfl, ho.2⟩, hk, hok, fun hq1 => ?_⟩
      have hne : cs ≠ [] := by rintro rfl; simp at hq1
      rw [ih.1 hne]; simp
    | succ q =>
      have hq' : q < cs.length := by simp at hq; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih.2 q hq'
      simp only [List.getElem!_cons_succ]
      exact ⟨h1, h2, h3, fun hq1 => h4 (by simp at hq1; omega)⟩

theorem walk_go {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ (q : Nat) {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs → q < cs.length →
      LeanExe.repeatWhile.go (fun _ => true) (fun c => fa h c) q w = ref cs[q]!
  | _, _, [], _, hq => absurd hq (by simp)
  | 0, w, i :: cs, hc, _ => by
    obtain ⟨ho, -⟩ := hc
    rw [LeanExe.repeatWhile.go, ho.1]; simp
  | q + 1, w, i :: cs, hc, hq => by
    obtain ⟨ho, -, -, hr⟩ := hc
    rw [LeanExe.repeatWhile.go, ite_eq_left rfl, ho.1, fa_ref _ ho.lt,
      walk_go q hr (by simp at hq; omega)]
    simp

/-- A walk of `q` links along a chunk list reaches its chunk `q`. -/
theorem walk_chunks {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {w : UInt64}
    {cs : List Nat} (hc : ChunkList h t ok w cs) {q : Nat} (hq : q < cs.length)
    (h32 : q < 2 ^ 32) :
    LeanExe.repeatWhile (UInt64.ofNat q) w (fun _ => true) (fun c => fa h c) = ref cs[q]! := by
  unfold LeanExe.repeatWhile
  rw [ofNat32 h32]
  exact walk_go q hc hq

/-! ## Reads and writes of elements -/

theorem fd_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : fd h (ref i) = (h[i]!).d := by
  unfold fd; rw [slotAt_ref h hi]

/-- Element `k` of a vector, as `vectorRef` reads it: word `k` of the payload of its chunks. -/
theorem vectorRef_eq {h : Array Slot} {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : VecShape h t mu w i n cs) {k : Nat} (hk : k < n) :
    vectorRef h w (UInt64.ofNat k) = payload h cs k := by
  obtain ⟨ho, -, -, hn, hcl, hch⟩ := hs
  have hq : k / 3 < cs.length := by rw [hcl]; omega
  have hlt := ((chunkList_get hch).2 (k / 3) hq).1.lt
  unfold vectorRef payload
  rw [ofNat_div3 (by omega), ofNat_mod3 (by omega), ho.1, fb_ref _ ho.lt,
    walk_chunks hch hq (by omega)]
  have e : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases e with e | e | e
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e]), e,
      ite_eq_left (by decide), fb_ref _ hlt]
    rfl
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_left (by decide), fc_ref _ hlt]
    rfl
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_right (by decide), fd_ref _ hlt]
    rfl

/-- `vectorSet` writes the payload field of element `k`. -/
theorem vectorSet_eq (m : Machine) {t : Nat} {mu : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : VecShape m.heap t mu w i n cs) {k : Nat} (hk : k < n) (x : UInt64) :
    Strings.vectorSet m w (UInt64.ofNat k) x =
      { m with
        heap :=
          (m.heap.set! cs[k / 3]! ((m.heap[cs[k / 3]!]!).set ⟨k % 3 + 1, by omega⟩ x)) } := by
  obtain ⟨ho, -, -, hn, hcl, hch⟩ := hs
  have hq : k / 3 < cs.length := by rw [hcl]; omega
  have hlt := ((chunkList_get hch).2 (k / 3) hq).1.lt
  unfold Strings.vectorSet
  rw [ofNat_div3 (by omega), ofNat_mod3 (by omega), ho.1, fb_ref _ ho.lt,
    walk_chunks hch hq (by omega)]
  have e : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases e with e | e | e
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e]), e,
      ite_eq_left (by decide)]
    exact setB_slot m hlt x
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_left (by decide)]
    exact setC_eq m hlt x
  · rw [show (⟨k % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_right (by decide)]
    exact setD_eq m hlt x

theorem isMutable_vec {h : Array Slot} {i : Nat} (hi : i < 2 ^ 61) {mu : Bool}
    (hk : (h[i]!).kind = flagged K_VECTOR mu) : isMutable h (ref i) = mu := by
  unfold isMutable; rw [slotAt_ref h hi, hk]; cases mu <;> decide

/-- The payload fields of a mutable vector's chunk are store fields. -/
theorem storeField_chunk {kind : UInt64} (hk : chunkOk CH_VALUES true kind) (f : Fin 4)
    (hf : 0 < f.val) : storeField kind f := by
  have e : kind = mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE := hk
  subst e
  revert f
  decide

/-- The value of element `k` of a vector, which the store gives its payload word. -/
theorem elem_val {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hs : StoreRep φ h t T s) {cs : List Nat} {ls : List Loc}
    (hls : ∀ j < ls.length, φ ls[j]! = some (.field cs[j / 3]! ⟨j % 3 + 1, by omega⟩))
    {k : Nat} (hk : k < ls.length) : ValRep φ h t T (payload h cs k) (s.read ls[k]!) :=
  (hs _ _ (hls k hk)).2

/-! ## Fresh vectors -/

/-- The kind word of a mutable vector's chunk. -/
abbrev VCHM : UInt64 := mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE

/-- The chunk at slot `t + q` of a fresh vector of `C` chunks, the `q`-th that the machine
allocates, from the last chunk: it links to the chunk allocated before it and holds the words of
the elements of chunk `C - 1 - q`, the word `e j` for element `j`. -/
def vecChunk (t C : Nat) (e : Nat → UInt64) (q : Nat) : Slot :=
  ⟨VCHM, if q = 0 then NONE else ref (t + q - 1), e (3 * (C - 1 - q)), e (3 * (C - 1 - q) + 1),
    e (3 * (C - 1 - q) + 2)⟩

/-- The header of a fresh vector of `n` elements after its `C` chunks: the machine extends `m`
with the chunks from the allocation index `t` and the header at `t + C`, whose reference becomes
the value. -/
theorem header_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {n : Nat} {e : Nat → UInt64}
    {H : Array Slot} {T V : UInt64} (hT : T.toNat = m.top.toNat + (n + 2) / 3)
    (hTc : T.toNat < m.cap.toNat) (hHs : H.size = m.heap.size)
    (hag : ∀ x < m.top.toNat, H[x]! = m.heap[x]!)
    (hq : ∀ q < (n + 2) / 3, H[m.top.toNat + q]! = vecChunk m.top.toNat ((n + 2) / 3) e q) :
    let M := allocSlot { m with heap := H, top := T, val := V } VECM (UInt64.ofNat n)
      (if (n + 2) / 3 = 0 then NONE else ref (m.top.toNat + (n + 2) / 3 - 1)) 0 0
    Ext m M ∧ M.k = m.k ∧ M.top.toNat = m.top.toNat + (n + 2) / 3 + 1 ∧
      M.val = ref (m.top.toNat + (n + 2) / 3) ∧
      M.heap[m.top.toNat + (n + 2) / 3]! = ⟨VECM, UInt64.ofNat n,
        if (n + 2) / 3 = 0 then NONE else ref (m.top.toNat + (n + 2) / 3 - 1), 0, 0⟩ ∧
      ∀ q < (n + 2) / 3, M.heap[m.top.toNat + q]! = vecChunk m.top.toNat ((n + 2) / 3) e q := by
  intro M
  have hcap := hm.cap_le
  have hsize := hm.size
  have hlt' : ({ m with heap := H, top := T, val := V } : Machine).top <
      ({ m with heap := H, top := T, val := V } : Machine).cap := hTc
  have hM : M = allocSlot { m with heap := H, top := T, val := V } VECM (UInt64.ofNat n)
      (if (n + 2) / 3 = 0 then NONE else ref (m.top.toNat + (n + 2) / 3 - 1)) 0 0 := rfl
  rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt'] at hM
  have hT1 : (T + 1).toNat = T.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hsz : T.toNat < H.size := by rw [hHs, hsize]; omega
  rw [hM]
  refine ⟨⟨⟨by simp [hHs, hsize], hcap, by show 1 ≤ (T + 1).toNat; omega,
      by show (T + 1).toNat ≤ max m.cap.toNat 1; omega, hm.out_size, hm.len_le,
      hm.outCap_le, hm.free, hm.nfree⟩, hl, by show _ ≤ (T + 1).toNat; omega, ?_, ?_,
      ⟨rfl, rfl, rfl, rfl⟩,
      rfl, ?_⟩, rfl, by show (T + 1).toNat = _; omega, ?_, ?_, ?_⟩
  · intro x hx; show (H.set! _ _)[x]! = _
    rw [set_get hsz, ite_eq_right (by omega), hag x hx]
  · intro x hx hx'
    change x < (T + 1).toNat at hx'
    show kindByte ((H.set! _ _)[x]!).kind ≠ K_SYMBOL
    rw [set_get hsz]
    by_cases e' : x = T.toNat
    · rw [ite_eq_left e']; show kindByte VECM ≠ K_SYMBOL; decide
    · rw [ite_eq_right e', show x = m.top.toNat + (x - m.top.toNat) by omega, hq _ (by omega)]
      show kindByte VCHM ≠ K_SYMBOL; decide
  · intro hlk
    show ChunkLinks (H.set! _ _) (T + 1).toNat
    rw [hT1, show T.toNat + 1 = m.top.toNat + (n + 2) / 3 + 1 by omega]
    refine ChunkLinks.vector hlk (fun x hx => ?_) (by omega) (fun q hq' => ?_) ?_
    · rw [set_get hsz, ite_eq_right (by omega), hag x hx]
    · rw [set_get hsz, ite_eq_right (by omega), hq q hq']
      exact ⟨by show kindByte VCHM = K_CHUNK; decide, rfl⟩
    · rw [set_get hsz, ite_eq_left (by omega)]
      exact ⟨by show kindByte VECM = K_VECTOR; decide, rfl⟩
  · show mkRef T = _; rw [mkRef_eq_ref (by omega), hT]
  · show (H.set! _ _)[_]! = _
    rw [set_get hsz, ite_eq_left hT.symm]
  · intro q hq'
    show (H.set! _ _)[_]! = _
    rw [set_get hsz, ite_eq_right (by omega), hq q hq']

/-- A fresh mutable vector of the values `vs`: with a map that places the reference's identity on
the header and the element locations on the chunks' payload fields, the invariants of evaluation
hold after the reference allocates the identity and the elements' locations. -/
theorem EvalOk.freshVec {φ : LocMap} {T : TopRel} {m M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m M) {n : Nat} {e : Nat → UInt64} {vs : List Val}
    (hn : vs.length = n) (htop : M.top.toNat = m.top.toNat + (n + 2) / 3 + 1)
    (hhd : M.heap[m.top.toNat + (n + 2) / 3]! = ⟨VECM, UInt64.ofNat n,
      if (n + 2) / 3 = 0 then NONE else ref (m.top.toNat + (n + 2) / 3 - 1), 0, 0⟩)
    (hq : ∀ q < (n + 2) / 3, M.heap[m.top.toNat + q]! = vecChunk m.top.toNat ((n + 2) / 3) e q)
    (hv : ∀ j < n, ValRep φ m.heap m.top.toNat T (e j) vs[j]!) :
    ∃ φ', Grows φ φ' m.heap m.top.toNat ∧
      EvalOk φ' T M ⟨s.store ++ [.unspecified] ++ vs, s.globals⟩ ∧
      ValRep φ' M.heap M.top.toNat T (ref (m.top.toNat + (n + 2) / 3))
        (.vec s.store.length (List.range' (s.store.length + 1) n) true) := by
  have hm := he.inv
  have hC24 : m.top.toNat + (n + 2) / 3 < 2 ^ 24 := by
    have := hx.inv.top_le; have := hx.inv.cap_le; omega
  let s' : State := ⟨s.store ++ [.unspecified] ++ vs, s.globals⟩
  have hL : φ s.store.length = none := he.store.none_of_ge (by omega)
  let φ2 := vecFields φ s.store.length m.top.toNat ((n + 2) / 3) n
  have hφ2L : φ2 s.store.length = none := by
    show (if s.store.length + 1 ≤ s.store.length ∧
      s.store.length < s.store.length + 1 + n then _ else φ s.store.length) = none
    rw [ite_eq_right (by omega)]; exact hL
  have hsub : φ.Sub φ2 := by
    intro l p e'
    show (if s.store.length + 1 ≤ l ∧ l < s.store.length + 1 + n then _ else φ l) = _
    rw [ite_eq_right (fun h => by rw [he.store.none_of_ge (by omega)] at e'; cases e')]; exact e'
  have hfield : ∀ (l : Nat) p, φ2 l = some p → φ l = none → s.store.length + 1 ≤ l ∧
      l < s.store.length + 1 + n ∧
      p = .field (m.top.toNat + ((n + 2) / 3 - 1 - (l - s.store.length - 1) / 3))
        ⟨(l - s.store.length - 1) % 3 + 1, by omega⟩ := by
    intro l p e1 e2
    by_cases hr : s.store.length + 1 ≤ l ∧ l < s.store.length + 1 + n
    · have : φ2 l = _ := ite_eq_left hr
      rw [this] at e1; cases e1; exact ⟨hr.1, hr.2, rfl⟩
    · have : φ2 l = φ l := ite_eq_right hr
      rw [this, e2] at e1; cases e1
  have hmap2 : MapOk φ2 (m.top.toNat + (n + 2) / 3) := by
    refine he.map.extend hsub (fun (l : Nat) p e1 e2 => ?_)
      (fun (l l' : Nat) p e1 e2 n1 n2 => ?_) (by omega)
    · obtain ⟨h1, h2, rfl⟩ := hfield l p e1 e2
      exact ⟨_, _, rfl, by omega, by omega⟩
    · obtain ⟨h1, h2, rfl⟩ := hfield l _ e1 n1
      obtain ⟨h1', h2', e3⟩ := hfield l' _ e2 n2
      simp only [Place.field.injEq, Fin.mk.injEq] at e3
      exact vec_index_inj rfl h1 h2 h1' h2' (Nat.add_left_cancel e3.1) (Nat.add_right_cancel e3.2)
  let φ' := φ2.set s.store.length (.obj (m.top.toNat + (n + 2) / 3))
  have hmap : MapOk φ' M.top.toNat :=
    MapOk.set_fresh hmap2 (by omega) hφ2L rfl le_rfl (by omega)
  have hg2 : Grows φ φ2 m.heap m.top.toNat := ⟨hsub, fun l p e1 e2 i hi => by
    obtain ⟨_, _, rfl⟩ := hfield l p e1 e2
    cases hi; exact Or.inl (by omega)⟩
  have hg : Grows φ φ' m.heap m.top.toNat :=
    hg2.trans (Grows.set_fresh hφ2L rfl
      (show m.top.toNat ≤ m.top.toNat + (n + 2) / 3 by omega)) le_rfl (fun _ _ => rfl)
  have hchunk : ∀ j < n, (M.heap[m.top.toNat + ((n + 2) / 3 - 1 - j / 3)]!).field
      ⟨j % 3 + 1, by omega⟩ = e j := by
    intro j hj
    rw [hq _ (by omega)]
    have e1 : (n + 2) / 3 - 1 - ((n + 2) / 3 - 1 - j / 3) = j / 3 := by omega
    unfold vecChunk; rw [e1]
    have e2 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases e2 with h3 | h3 | h3
    · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [h3])]
      show e (3 * (j / 3)) = _; rw [show 3 * (j / 3) = j by omega]
    · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [h3])]
      show e (3 * (j / 3) + 1) = _; rw [show 3 * (j / 3) + 1 = j by omega]
    · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [h3])]
      show e (3 * (j / 3) + 2) = _; rw [show 3 * (j / 3) + 2 = j by omega]
  have hev : EvalOk φ' T M s' := by
    refine he.grow hT hx hg hmap ⟨[.unspecified] ++ vs, by simp [s']⟩ rfl ?_ ?_
    swap
    · intro (l : Nat) hl hn'
      have h1 : φ' l = φ2 l := ite_eq_right (show l ≠ s.store.length by omega)
      have h2 : φ2 l = φ l := ite_eq_right (show ¬ (s.store.length + 1 ≤ l ∧
        l < s.store.length + 1 + n) by omega)
      rw [h1, h2]; exact hn'
    intro (l : Nat) p e1 e2
    by_cases hl : l = s.store.length
    · subst hl
      have : φ' s.store.length = some (.obj (m.top.toNat + (n + 2) / 3)) := ite_eq_left rfl
      rw [this] at e1; cases e1
      exact ⟨by show s.store.length < s'.store.length; simp [s'], trivial,
        fun i hi => by cases hi; omega⟩
    · have e3 : φ2 l = some p := by
        have : φ' l = φ2 l := ite_eq_right hl
        rw [← this]; exact e1
      obtain ⟨h1, h2, rfl⟩ := hfield l p e3 e2
      refine ⟨by show l < s'.store.length; simp [s']; omega, ?_,
        fun i hi => by cases hi; omega⟩
      show ValRep φ' M.heap M.top.toNat T (Slot.field (M.heap[(_ : Nat)]!) _) (s'.read l)
      have hj : l - s.store.length - 1 < n := by omega
      rw [hchunk _ hj]
      have hrd : s'.read l = vs[l - s.store.length - 1]! := by
        show (s.store ++ [Val.unspecified] ++ vs).getD l Val.undefined = _
        have := getD_append_right (l := s.store ++ [Val.unspecified]) (l' := vs)
          (k := l - s.store.length - 1) (by omega)
        rw [show (s.store ++ [Val.unspecified]).length + (l - s.store.length - 1) = l by
          simp; omega] at this
        exact this
      rw [hrd]
      exact Ext.valG hT hx hg (hv _ hj)
  refine ⟨φ', hg, hev, ?_⟩
  refine .vec (cs := freshSlots m.top.toNat ((n + 2) / 3)) ⟨⟨rfl, by have := hm.top_pos; omega,
      by omega, by omega⟩, by rw [hhd]; rfl, by rw [hhd, List.length_range'], by
      rw [List.length_range']; omega, by rw [freshSlots_length, List.length_range'], ?_⟩
    (ite_eq_left rfl) ?_
  · rw [hhd]
    exact chunkList_fresh hm.top_pos (fun q hq' => by rw [hq q hq']; exact ⟨rfl, rfl⟩)
      (by omega) (by omega) ((n + 2) / 3) le_rfl
  · intro j hj
    rw [List.length_range'] at hj
    rw [getElem!_pos _ j (by rw [List.length_range']; exact hj), List.getElem_range',
      Nat.one_mul, freshSlots_get (by omega)]
    show (if s.store.length + 1 + j = s.store.length then _ else
      φ2 (s.store.length + 1 + j)) = _
    rw [ite_eq_right (by omega)]
    show (if s.store.length + 1 ≤ s.store.length + 1 + j ∧
      s.store.length + 1 + j < s.store.length + 1 + n then _ else _) = _
    rw [ite_eq_left (by omega)]
    simp only [Option.some.injEq, Place.field.injEq, Fin.mk.injEq]
    omega

/-- The end of a call that returns a fresh mutable vector of the values `vs`, whose chunks and
header the machine `M` holds. -/
theorem freshVec_end {T : TopRel} {src : LeanExe.Bytes} {φ : LocMap} {m M : Machine}
    {c : Config} {w : Demos.Scheme.Semantics.Ports.World} {s : State} {k : List Frame}
    (hT : T.Stable) (he : EvalOk φ T m s) (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (hw : WorldRep src m w) {n : Nat} {e : Nat → UInt64} {vs : List Val} (hn : vs.length = n)
    (hx : Ext m M) (hkM : M.k = m.k) (htop : M.top.toNat = m.top.toNat + (n + 2) / 3 + 1)
    (hval : M.val = ref (m.top.toNat + (n + 2) / 3))
    (hhd : M.heap[m.top.toNat + (n + 2) / 3]! = ⟨VECM, UInt64.ofNat n,
      if (n + 2) / 3 = 0 then NONE else ref (m.top.toNat + (n + 2) / 3 - 1), 0, 0⟩)
    (hq : ∀ q < (n + 2) / 3, M.heap[m.top.toNat + q]! = vecChunk m.top.toNat ((n + 2) / 3) e q)
    (hv : ∀ j < n, ValRep φ m.heap m.top.toNat T (e j) vs[j]!)
    (hcost : (n + 2) / 3 + 1 ≤ stepCost strCost c) :
    StepEndIO strCost T src φ m { M with mode := RETURN } c w
      (.ret (.vec s.store.length (List.range' (s.store.length + 1) n) true) k
        ⟨s.store ++ [.unspecified] ++ vs, s.globals⟩, w) := by
  obtain ⟨φ', hg, hev, hvr⟩ := EvalOk.freshVec hT he hx hn htop hhd hq hv
  refine StepEnd.io hw (stepEnd_grow (hx.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
    ⟨rfl, ?_, ?_, hev.of_regs M.val RETURN⟩ (by show M.top.toNat ≤ _; omega))
  · show ValRep φ' M.heap M.top.toNat T M.val _; rw [hval]; exact hvr
  · show KontRep φ' M.heap M.top.toNat T M.k k; rw [hkM]; exact Ext.kontG hT hx hg hk

/-- A call with a nonempty argument list has its allocation index within the arena. -/
theorem top_le_cap {φ : LocMap} {T : TopRel} {m : Machine} {v : Val} {vs : List Val}
    (hm : Inv m) (ha : ArgList φ m.heap m.top.toNat T m.args (v :: vs)) :
    m.top.toNat ≤ m.cap.toNat := by
  generalize m.args = w at ha
  cases ha with
  | cons ho hkb _ _ _ =>
    have h1 := lt_size_of_kind (h := m.heap) (by rw [hkb]; decide)
    rw [hm.size] at h1
    have := hm.top_le
    have := ho.2.1
    omega

/-! ## Indices of chunks -/

theorem chunks_toNat32 {N : Nat} (hN : N < 2 ^ 32) :
    ((UInt64.ofNat N + 2) / 3).toNat = (N + 2) / 3 := by
  rw [UInt64.toNat_div, UInt64.toNat_add, ofNat32 hN, show (2 : UInt64).toNat = 2 from rfl,
    show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- The chunk that the `j`-th step of a loop over the chunks fills, from the last. -/
theorem chunk_index {N j : Nat} (hN : N < 2 ^ 32) (hj : j < (N + 2) / 3) :
    ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j).toNat = (N + 2) / 3 - 1 - j := by
  have hK := chunks_toNat32 hN
  have h1 : (1 : UInt64) ≤ (UInt64.ofNat N + 2) / 3 := by
    rw [UInt64.le_iff_toNat_le, hK]; show 1 ≤ (N + 2) / 3; omega
  have hs1 : ((UInt64.ofNat N + 2) / 3 - 1).toNat = (N + 2) / 3 - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1, hK]; rfl
  have hj1 : UInt64.ofNat j ≤ (UInt64.ofNat N + 2) / 3 - 1 := by
    rw [UInt64.le_iff_toNat_le, hs1, ofNat32 (by omega)]; omega
  rw [UInt64.toNat_sub_of_le _ _ hj1, hs1, ofNat32 (by omega)]

theorem lt3_iff {c a n : UInt64} {cN aN nN : Nat} (hc : c.toNat = cN) (ha : a.toNat = aN)
    (hn : n.toNat = nN) (hb : 3 * cN + aN < 2 ^ 64) :
    (3 * c + a < n) ↔ (3 * cN + aN < nN) := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul, hc, ha, hn,
    show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (a := 3 * cN) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem le3_iff {c a n : UInt64} {cN aN nN : Nat} (hc : c.toNat = cN) (ha : a.toNat = aN)
    (hn : n.toNat = nN) (hb : 3 * cN + aN < 2 ^ 64) :
    (3 * c + a ≤ n) ↔ (3 * cN + aN ≤ nN) := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_mul, hc, ha, hn,
    show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (a := 3 * cN) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x y : α) :
    (if p then x else y) = (if q then x else y) := by
  by_cases hq : q
  · rw [ite_eq_left (h.mpr hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.mp hp)), ite_eq_right hq]

/-! ## The loop of `newVector` -/

/-- One step of the loop of `newVector`. -/
def fillStep (n x chunks : UInt64) (i : UInt64) (st : Machine × UInt64) : Machine × UInt64 :=
  let c := chunks - 1 - i
  let m := allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) st.2 x
    (if 3 * c + 1 < n then x else 0) (if 3 * c + 2 < n then x else 0)
  let v := m.val
  (m, v)

theorem newVector_eq (m : Machine) (n x : UInt64) :
    Strings.newVector m n x =
      if (n + 2) / 3 ≥ freeCount m then fail m S_SPACE 0
      else
        let st := LeanExe.loop ((n + 2) / 3) (m, NONE) (fillStep n x ((n + 2) / 3))
        allocSlot st.1 (mkKind K_VECTOR 0 0 ||| MUTABLE) n st.2 0 0 := rfl

/-- The word of element `j` of a fresh vector of `n` elements `x`, and 0 past them. -/
def fillElem (n : Nat) (x : UInt64) (j : Nat) : UInt64 := if j < n then x else 0

theorem vecChunk_fill {t N j : Nat} (hN : N < 2 ^ 32) (hj : j < (N + 2) / 3) (x : UInt64) :
    vecChunk t ((N + 2) / 3) (fillElem N x) j =
      ⟨VCHM, if j = 0 then NONE else ref (t + j - 1), x,
        if 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) + 1 < UInt64.ofNat N then x else 0,
        if 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) + 2 < UInt64.ofNat N then x
        else 0⟩ := by
  have hc := chunk_index hN hj
  unfold vecChunk fillElem
  rw [ite_eq_left (show 3 * ((N + 2) / 3 - 1 - j) < N by omega),
    ite_iff (lt3_iff hc (show (1 : UInt64).toNat = 1 from rfl) (ofNat32 hN) (by omega)).symm,
    ite_iff (lt3_iff hc (show (2 : UInt64).toNat = 2 from rfl) (ofNat32 hN) (by omega)).symm]

/-- The loop of `newVector` allocates the chunks of a fresh vector of `N` elements `x` when the
arena has room for them. -/
theorem fill_spec {m : Machine} (hm : Inv m) {N : Nat} (x : UInt64)
    (hroom : m.top.toNat + (N + 2) / 3 < m.cap.toNat) :
    let st := LeanExe.loop ((UInt64.ofNat N + 2) / 3) (m, NONE)
      (fillStep (UInt64.ofNat N) x ((UInt64.ofNat N + 2) / 3))
    st.2 = (if (N + 2) / 3 = 0 then NONE else ref (m.top.toNat + (N + 2) / 3 - 1)) ∧
    ∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧
      T.toNat = m.top.toNat + (N + 2) / 3 ∧ H.size = m.heap.size ∧
      (∀ y < m.top.toNat, H[y]! = m.heap[y]!) ∧
      ∀ q < (N + 2) / 3, H[m.top.toNat + q]! =
        vecChunk m.top.toNat ((N + 2) / 3) (fillElem N x) q := by
  intro st
  have hcap := hm.cap_le
  have hsize := hm.size
  have hN : N < 2 ^ 32 := by omega
  have hK := chunks_toNat32 hN
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (N + 2) / 3 := ⟨_, rfl⟩
  rw [← hC] at hK
  let P : Nat → Machine × UInt64 → Prop := fun j st =>
    st.2 = (if j = 0 then NONE else ref (t + j - 1)) ∧ ∃ H T V,
      st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
      H.size = m.heap.size ∧ (∀ y < t, H[y]! = m.heap[y]!) ∧
      ∀ q < j, H[t + q]! = vecChunk t C (fillElem N x) q
  have h0 : P 0 (m, NONE) := ⟨rfl, m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
    fun q hq => absurd hq (by omega)⟩
  have hs : ∀ j s, j < ((UInt64.ofNat N + 2) / 3).toNat → P j s →
      P (j + 1) (fillStep (UInt64.ofNat N) x ((UInt64.ofNat N + 2) / 3) (UInt64.ofNat j) s) := by
    rintro j ⟨M, a⟩ hj ⟨ha, H, T, V, hM, hT, hHs, hag, hq⟩
    simp only at ha hM
    subst ha hM
    rw [hK] at hj
    have hlt : ({ m with heap := H, top := T, val := V } : Machine).top <
        ({ m with heap := H, top := T, val := V } : Machine).cap := by
      show T.toNat < m.cap.toNat; omega
    have hT1 : (T + 1).toNat = T.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsz : t + j < H.size := by rw [hHs, hsize]; omega
    have hslot := vecChunk_fill (t := t) hN (show j < (N + 2) / 3 by omega) x
    rw [← hC] at hslot
    refine ⟨?_, H.set! (t + j) (vecChunk t C (fillElem N x) j), T + 1, mkRef T, ?_, by omega,
      by simp [hHs], ?_, ?_⟩
    · show (allocSlot _ _ _ _ _ _).val = _
      rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt]
      show mkRef T = _
      rw [mkRef_eq_ref (by omega : T.toNat < 2 ^ 61), hT,
        ite_eq_right (show ¬ (j + 1 = 0) by omega)]
      congr 1
    · show allocSlot _ _ _ _ _ _ = _
      rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt, hslot, ← hT]
    · intro y hy; rw [set_get hsz, ite_eq_right (show y ≠ t + j by omega), hag y hy]
    · intro q hq'
      rw [set_get hsz]
      by_cases e : q = j
      · subst e; rw [ite_eq_left rfl]
      · rw [ite_eq_right (show t + q ≠ t + j by omega), hq q (by omega)]
  have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat N + 2) / 3)
    (f := fillStep (UInt64.ofNat N) x ((UInt64.ofNat N + 2) / 3)) P h0
    (fun j s hj hP => hs j s hj hP)
  rw [hK] at hfin
  subst ht hC
  exact hfin

/-! ## The loop of `vectorOfArgs` -/

/-- One step of the loop of `vectorOfArgs`. -/
def argsStep (n chunks : UInt64) (i : UInt64) (st : Machine × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 :=
  let c := chunks - 1 - i
  let cnt := if 3 * c + 3 ≤ n then 3 else n - 3 * c
  let h := st.1.heap
  let l0 := st.2.1
  let x0 := fa h l0
  let l1 := fb h l0
  let x1 := if cnt ≥ 2 then fa h l1 else 0
  let l2 := if cnt ≥ 2 then fb h l1 else l1
  let x2 := if cnt ≥ 3 then fa h l2 else 0
  let l3 := if cnt ≥ 3 then fb h l2 else l2
  let e0 := if cnt == 3 then x2 else if cnt == 2 then x1 else x0
  let e1 := if cnt == 3 then x1 else if cnt == 2 then x0 else 0
  let e2 := if cnt == 3 then x0 else 0
  let next := st.2.2
  let m := allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) next e0 e1 e2
  let v := m.val
  (m, l3, v)

theorem vectorOfArgs_eq (m : Machine) (args n : UInt64) :
    Strings.vectorOfArgs m args n =
      let st := LeanExe.loop ((n + 2) / 3) (m, args, NONE) (argsStep n ((n + 2) / 3))
      allocSlot st.1 (mkKind K_VECTOR 0 0 ||| MUTABLE) n st.2.2 0 0 := rfl

/-- The word of element `j` of the vector of `n` arguments whose list, the last argument first,
passes through the pairs `is`, and 0 past them. -/
def argElem (h : Array Slot) (is : List Nat) (n j : Nat) : UInt64 :=
  if j < n then (h[is[n - 1 - j]!]!).a else 0

/-- Step `j` of the loop of `vectorOfArgs`, at chunk `c = (N + 2) / 3 - 1 - j` after the
arguments of the later chunks: the chunk's words are the arguments `3 c`, `3 c + 1`, and `3 c + 2`
that exist, and the list moves past them. -/
theorem args_step {H : Array Slot} {t N j : Nat} {is : List Nat} {lst : UInt64}
    (hc : Chain H t lst is) (hN : is.length = N) (hj : j < (N + 2) / 3) (M : Machine)
    (hH : M.heap = H) (prev : UInt64) :
    argsStep (UInt64.ofNat N) ((UInt64.ofNat N + 2) / 3) (UInt64.ofNat j)
        (M, chainWord is (N - 3 * ((N + 2) / 3 - j)), prev) =
      (allocSlot M VCHM prev (argElem H is N (3 * ((N + 2) / 3 - 1 - j)))
          (argElem H is N (3 * ((N + 2) / 3 - 1 - j) + 1))
          (argElem H is N (3 * ((N + 2) / 3 - 1 - j) + 2)),
        chainWord is (N - 3 * ((N + 2) / 3 - 1 - j)),
        (allocSlot M VCHM prev (argElem H is N (3 * ((N + 2) / 3 - 1 - j)))
          (argElem H is N (3 * ((N + 2) / 3 - 1 - j) + 1))
          (argElem H is N (3 * ((N + 2) / 3 - 1 - j) + 2))).val) := by
  have hn := hc.length_lt
  have hci := chunk_index (N := N) (by omega) hj
  obtain ⟨c, hcd⟩ : ∃ c, c = (N + 2) / 3 - 1 - j := ⟨_, rfl⟩
  rw [← hcd] at hci ⊢
  rw [show (N + 2) / 3 - j = c + 1 by omega]
  have hfa : ∀ p < N, fa H (chainWord is p) = (H[is[p]!]!).a := by
    intro p hp
    obtain ⟨ho, _, _⟩ := hc.get.2 p (by omega)
    rw [chainWord_lt (by omega), fa_ref _ ho.lt]
  have hfb : ∀ p < N, fb H (chainWord is p) = chainWord is (p + 1) := by
    intro p hp
    obtain ⟨ho, _, hnext⟩ := hc.get.2 p (by omega)
    rw [chainWord_lt (by omega), fb_ref _ ho.lt, hnext]
  have hN32 : (UInt64.ofNat N).toNat = N := ofNat32 (by omega)
  have hle := le3_iff (a := 3) (aN := 3) hci rfl hN32 (by omega)
  have hel : ∀ r, 3 * c + r < N →
      argElem H is N (3 * c + r) = (H[is[N - 1 - (3 * c + r)]!]!).a :=
    fun r hr => ite_eq_left hr
  have hel0 : argElem H is N (3 * c) = (H[is[N - 1 - 3 * c]!]!).a := ite_eq_left (by omega)
  by_cases h3 : 3 * c + 3 ≤ N
  · have hcnt : (if 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) + 3 ≤ UInt64.ofNat N
        then (3 : UInt64) else UInt64.ofNat N - 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j))
        = 3 := ite_eq_left (hle.mpr h3)
    simp (config := { decide := true }) only [argsStep, hcnt, hH, ite_true, ite_false]
    rw [hfb _ (by omega), hfb _ (by omega), hfb _ (by omega), hfa _ (by omega), hfa _ (by omega),
      hfa _ (by omega), hel0, hel 1 (by omega), hel 2 (by omega),
      show N - 1 - 3 * c = N - 3 * (c + 1) + 1 + 1 by omega,
      show N - 1 - (3 * c + 1) = N - 3 * (c + 1) + 1 by omega,
      show N - 1 - (3 * c + 2) = N - 3 * (c + 1) by omega,
      show N - 3 * (c + 1) + 1 + 1 + 1 = N - 3 * c by omega]
  · have h3c : 3 * c < N := by omega
    have hsub : 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) ≤ UInt64.ofNat N := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, hci, hN32,
        show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hrest : (UInt64.ofNat N - 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j)).toNat =
        N - 3 * c := by
      rw [UInt64.toNat_sub_of_le _ _ hsub, UInt64.toNat_mul, hci, hN32,
        show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show N - 3 * (c + 1) = 0 by omega]
    by_cases h2 : N = 3 * c + 2
    · have hcnt : (if 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) + 3 ≤ UInt64.ofNat N
          then (3 : UInt64)
          else UInt64.ofNat N - 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j)) = 2 := by
        rw [ite_eq_right (fun h => h3 (hle.mp h))]
        apply UInt64.toNat_inj.mp; rw [hrest]; show N - 3 * c = 2; omega
      simp (config := { decide := true }) only [argsStep, hcnt, hH, ite_true, ite_false]
      rw [hfb _ (by omega), hfb _ (by omega), hfa _ (by omega), hfa _ (by omega), hel0,
        hel 1 (by omega), show N - 1 - 3 * c = 0 + 1 by omega,
        show N - 1 - (3 * c + 1) = 0 by omega, show 0 + 1 + 1 = N - 3 * c by omega]
      unfold argElem
      rw [ite_eq_right (show ¬ 3 * c + 2 < N by omega)]
    · have h1 : N = 3 * c + 1 := by omega
      have hcnt : (if 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j) + 3 ≤ UInt64.ofNat N
          then (3 : UInt64)
          else UInt64.ofNat N - 3 * ((UInt64.ofNat N + 2) / 3 - 1 - UInt64.ofNat j)) = 1 := by
        rw [ite_eq_right (fun h => h3 (hle.mp h))]
        apply UInt64.toNat_inj.mp; rw [hrest]; show N - 3 * c = 1; omega
      simp (config := { decide := true }) only [argsStep, hcnt, hH, ite_false]
      rw [hfb _ (by omega), hfa _ (by omega), hel0, show N - 1 - 3 * c = 0 by omega,
        show 0 + 1 = N - 3 * c by omega]
      unfold argElem
      rw [ite_eq_right (show ¬ 3 * c + 1 < N by omega),
        ite_eq_right (show ¬ 3 * c + 2 < N by omega)]

theorem argElem_agree {h H : Array Slot} {t : Nat} {lst : UInt64} {is : List Nat}
    (hc : Chain h t lst is) (hag : ∀ y < t, H[y]! = h[y]!) (j : Nat) :
    argElem H is is.length j = argElem h is is.length j := by
  unfold argElem
  by_cases hj : j < is.length
  · rw [ite_eq_left hj, ite_eq_left hj, hag _ (hc.get.2 _ (by omega)).1.2.2.1]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- The loop of `vectorOfArgs` on a list of `N` arguments allocates the chunks of a fresh vector
of the arguments, or ends out of space when the arena lacks a chunk's slot. -/
theorem args_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {lst : UInt64}
    {is : List Nat} (hc : Chain m.heap m.top.toNat lst is) :
    let st := LeanExe.loop ((UInt64.ofNat is.length + 2) / 3) (m, lst, NONE)
      (argsStep (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3))
    (st.2.2 = (if (is.length + 2) / 3 = 0 then NONE else
        ref (m.top.toNat + (is.length + 2) / 3 - 1)) ∧
      ∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧
        T.toNat = m.top.toNat + (is.length + 2) / 3 ∧ H.size = m.heap.size ∧
        (∀ y < m.top.toNat, H[y]! = m.heap[y]!) ∧
        ∀ q < (is.length + 2) / 3, H[m.top.toNat + q]! =
          vecChunk m.top.toNat ((is.length + 2) / 3) (argElem m.heap is is.length) q) ∨
    (st.1.status = S_SPACE ∧ EvalRegs m st.1 ∧ ¬ st.1.top < st.1.cap ∧ st.1.free = NONE ∧
      m.cap.toNat ≤ m.top.toNat + (is.length + 2) / 3) := by
  intro st
  have hn := hc.length_lt
  have hcap := hm.cap_le
  have hsize := hm.size
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (is.length + 2) / 3 := ⟨_, rfl⟩
  have hK : ((UInt64.ofNat is.length + 2) / 3).toNat = C := by
    rw [chunks_toNat32 (by omega), hC]
  let P : Nat → Machine × UInt64 × UInt64 → Prop := fun j st =>
    (st.2.1 = chainWord is (is.length - 3 * ((is.length + 2) / 3 - j)) ∧
      st.2.2 = (if j = 0 then NONE else ref (t + j - 1)) ∧
      ∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
        H.size = m.heap.size ∧ (∀ y < t, H[y]! = m.heap[y]!) ∧
        ∀ q < j, H[t + q]! = vecChunk t C (argElem m.heap is is.length) q) ∨
    (st.1.status = S_SPACE ∧ EvalRegs m st.1 ∧ ¬ st.1.top < st.1.cap ∧ st.1.free = NONE ∧
      m.cap.toNat ≤ t + C)
  have h0 : P 0 (m, lst, NONE) := by
    refine Or.inl ⟨?_, rfl, m.heap, m.top, m.val, rfl, by omega, rfl, fun _ _ => rfl,
      fun q hq => absurd hq (by omega)⟩
    show lst = _
    rw [hc.get.1, show is.length - 3 * ((is.length + 2) / 3 - 0) = 0 by omega]
  have hs : ∀ j s, j < ((UInt64.ofNat is.length + 2) / 3).toNat → P j s →
      P (j + 1) (argsStep (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)
        (UInt64.ofNat j) s) := by
    rintro j ⟨M, l, a⟩ hj
      (⟨hl0, ha, H, T, V, hM, hT, hHs, hag, hq⟩ | ⟨hst, hr, hcp, hfr, hle⟩)
    · simp only at hl0 ha hM
      subst hl0 ha hM
      rw [hK] at hj
      have hcH : Chain H t lst is := (ht ▸ hc).agree (fun y hy => hag y hy) le_rfl
      rw [args_step hcH rfl (by omega) _ rfl]
      have hae : ∀ y, argElem H is is.length y = argElem m.heap is is.length y :=
        argElem_agree (ht ▸ hc) hag
      simp only [hae]
      by_cases hTc : T.toNat < m.cap.toNat
      · left
        have hlt : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hTc
        have hT1 : (T + 1).toNat = T.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        refine ⟨?_, ?_, H.set! (t + j) (vecChunk t C (argElem m.heap is is.length) j), T + 1,
          mkRef T, ?_, by omega, by simp [hHs], ?_, ?_⟩
        · show chainWord is _ = _
          congr 1; omega
        · show (allocSlot _ _ _ _ _ _).val = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt]
          show mkRef T = _
          rw [mkRef_eq_ref (by omega : T.toNat < 2 ^ 61), hT,
            ite_eq_right (show ¬ (j + 1 = 0) by omega)]
          congr 1
        · show allocSlot _ _ _ _ _ _ = _
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt]
          unfold vecChunk
          rw [← hT, hC]
        · intro y hy; rw [set_get hsz, ite_eq_right (show y ≠ t + j by omega), hag y hy]
        · intro q hq'
          rw [set_get hsz]
          by_cases e : q = j
          · subst e; rw [ite_eq_left rfl]
          · rw [ite_eq_right (show t + q ≠ t + j by omega), hq q (by omega)]
      · right
        have hge : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hTc
        rw [allocSlot_full (m := { m with heap := H, top := T, val := V }) hm.free hge,
          fail_of_zero (m := { m with heap := H, top := T, val := V }) hl]
        exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, hge, hm.free, by omega⟩
    · right
      show (allocSlot M _ _ _ _ _).status = _ ∧ EvalRegs m (allocSlot M _ _ _ _ _) ∧
        ¬ (allocSlot M _ _ _ _ _).top < (allocSlot M _ _ _ _ _).cap ∧
        (allocSlot M _ _ _ _ _).free = NONE ∧ _
      rw [allocSlot_full hfr hcp, fail_of_status (by rw [hst]; decide)]
      exact ⟨hst, hr, hcp, hfr, hle⟩
  have hfin := LeanExe.Dialect.loop_induction (n := (UInt64.ofNat is.length + 2) / 3)
    (f := argsStep (UInt64.ofNat is.length) ((UInt64.ofNat is.length + 2) / 3)) P h0
    (fun j s hj hP => hs j s hj hP)
  rw [hK] at hfin
  subst ht hC
  rcases hfin with ⟨_, hw, H, T, V, hst, hT, hHs, hag, hq⟩ | hF
  · exact Or.inl ⟨hw, H, T, V, hst, hT, hHs, hag, hq⟩
  · exact Or.inr hF

/-! ## Fresh lists from the first element -/

/-- `n` fresh mutable pairs from slot `t`, the pair `t + j` with the car `w j` and the cdr the next
pair, the last with the cdr `()`. -/
def FwdPairs (h : Array Slot) (t n : Nat) (w : Nat → UInt64) : Prop :=
  ∀ j < n, h[t + j]! = ⟨PAIRM, w j, if j + 1 < n then ref (t + j + 1) else NILV, 0, 0⟩

/-- The map after a fresh list of `n` pairs from slot `t`: the reference's pair allocated `q`-th
from location `B`, the pair of element `n - 1 - q`, has its car and its cdr at the fields `a` and
`b` of slot `t + (n - 1 - q)`. -/
def fwdMap (φ : LocMap) (B t n : Nat) : LocMap := fun (l : Nat) =>
  if B ≤ l ∧ l < B + 2 * n then
    some (.field (t + (n - 1 - (l - B) / 2)) ⟨(l - B) % 2, by omega⟩)
  else φ l

/-- Fresh pairs from the allocation index, each linked to the next, whose cars represent `xs`, are
the reference's fresh list `State.list xs`, whose pairs `listTail` allocates from the last
element. -/
theorem EvalOk.ofFwd {φ : LocMap} {T : TopRel} {m M : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (hx : Ext m M) {n : Nat} (htop : M.top.toNat = m.top.toNat + n)
    {w : Nat → UInt64} (hf : FwdPairs M.heap m.top.toNat n w) {xs : List Val}
    (hn : xs.length = n) (hv : ∀ j < n, ValRep φ m.heap m.top.toNat T (w j) xs[j]!) :
    ∃ φ', Grows φ φ' m.heap m.top.toNat ∧ EvalOk φ' T M (s.list xs).2 ∧
      ValRep φ' M.heap M.top.toNat T (if n = 0 then NILV else ref m.top.toNat)
        (s.list xs).1 := by
  have hm := he.inv
  have h24 : m.top.toNat + n ≤ 2 ^ 24 := by
    have := hx.inv.top_le; have := hx.inv.cap_le; omega
  obtain ⟨B, hB⟩ : ∃ B, B = s.store.length := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  have hpos := hm.top_pos
  rw [← ht] at htop hf h24 ⊢
  have hl : s.list xs = (pairVal B .nil xs.length,
      { s with store := s.store ++ cellsOf B xs .nil }) := by
    rw [hB]; exact listTail_closed s .nil xs
  rw [hl, hn]
  let s' : State := { s with store := s.store ++ cellsOf B xs .nil }
  have hlen' : s'.store.length = B + 2 * n := by
    show (s.store ++ cellsOf B xs .nil).length = _
    rw [List.length_append, cellsOf_length, hB, hn]
  let φ' := fwdMap φ B t n
  have hfield : ∀ (l : Nat) p, φ' l = some p → φ l = none → B ≤ l ∧ l < B + 2 * n ∧
      p = .field (t + (n - 1 - (l - B) / 2)) ⟨(l - B) % 2, by omega⟩ := by
    intro l p e1 e2
    by_cases hr : B ≤ l ∧ l < B + 2 * n
    · have : φ' l = _ := ite_eq_left hr
      rw [this] at e1; cases e1; exact ⟨hr.1, hr.2, rfl⟩
    · have : φ' l = φ l := ite_eq_right hr
      rw [this, e2] at e1; cases e1
  have hsub : φ.Sub φ' := by
    intro l p e
    show (if B ≤ l ∧ l < B + 2 * n then _ else φ l) = _
    rw [ite_eq_right (fun h => by rw [he.store.none_of_ge (by omega)] at e; cases e)]; exact e
  have hmap : MapOk φ' M.top.toNat := by
    refine he.map.extend hsub (fun (l : Nat) p e1 e2 => ?_)
      (fun (l l' : Nat) p e1 e2 n1 n2 => ?_) (by omega)
    · obtain ⟨h1, h2, rfl⟩ := hfield l p e1 e2
      exact ⟨_, _, rfl, by omega, by omega⟩
    · obtain ⟨h1, h2, rfl⟩ := hfield l _ e1 n1
      obtain ⟨h1', h2', e3⟩ := hfield l' _ e2 n2
      simp only [Place.field.injEq, Fin.mk.injEq] at e3
      show l = l'
      omega
  have hg : Grows φ φ' m.heap m.top.toNat := ⟨hsub, fun l p e1 e2 i hi => by
    obtain ⟨_, _, rfl⟩ := hfield l p e1 e2
    cases hi; exact Or.inl (by omega)⟩
  have hpair : ∀ j < n, ∀ L, L = B + 2 * (n - 1 - j) →
      ValRep φ' M.heap M.top.toNat T (ref (t + j)) (.pair L (L + 1) true) := by
    intro j hj L hL
    refine .pair (i := t + j) ⟨rfl, by omega, by omega, by omega⟩ (by rw [hf j hj]; rfl) ?_ ?_
    · show (if B ≤ L ∧ L < B + 2 * n then _ else _) = _
      rw [ite_eq_left (by omega)]
      simp only [Option.some.injEq, Place.field.injEq]
      exact ⟨by omega, Fin.ext (by show (L - B) % 2 = 0; omega)⟩
    · show (if B ≤ L + 1 ∧ L + 1 < B + 2 * n then _ else _) = _
      rw [ite_eq_left (by omega)]
      simp only [Option.some.injEq, Place.field.injEq]
      exact ⟨by omega, Fin.ext (by show (L + 1 - B) % 2 = 1; omega)⟩
  have hev : EvalOk φ' T M s' := by
    refine he.grow hT hx hg hmap ⟨cellsOf B xs .nil, rfl⟩ rfl ?_ ?_
    swap
    · intro (l : Nat) hl' hn'
      show (if B ≤ l ∧ l < B + 2 * n then _ else φ l) = none
      rw [ite_eq_right (by omega)]; exact hn'
    intro (l : Nat) p e1 e2
    obtain ⟨h1, h2, rfl⟩ := hfield l p e1 e2
    refine ⟨by show l < s'.store.length; omega, ?_, fun i hi => by cases hi; omega⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (l - B) / 2 := ⟨_, rfl⟩
    have hrd : s'.read l = (cellsOf B xs .nil)[l - B]! := by
      show (s.store ++ cellsOf B xs .nil).getD l .undefined = _
      have := getD_append_right (l := s.store) (l' := cellsOf B xs .nil) (k := l - B)
        (by rw [cellsOf_length]; omega)
      rw [show s.store.length + (l - B) = l by omega] at this
      exact this
    obtain ⟨hc0, hc1⟩ := cellsOf_get B .nil xs q (by omega)
    rw [hn] at hc0
    have hslot := hf (n - 1 - q) (by omega)
    rcases (show (l - B) % 2 = 0 ∨ (l - B) % 2 = 1 by omega) with h0 | h1'
    · rw [show (⟨(l - B) % 2, by omega⟩ : Fin 4) = 0 from Fin.ext (by simp [h0])]
      show ValRep φ' M.heap M.top.toNat T (M.heap[t + (n - 1 - (l - B) / 2)]!).a (s'.read l)
      rw [← hq, hslot, hrd, show l - B = 2 * q by omega, hc0]
      exact Ext.valG hT hx hg (hv _ (by omega))
    · rw [show (⟨(l - B) % 2, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [h1'])]
      show ValRep φ' M.heap M.top.toNat T (M.heap[t + (n - 1 - (l - B) / 2)]!).b (s'.read l)
      rw [← hq, hslot, hrd, show l - B = 2 * q + 1 by omega, hc1]
      unfold pairVal
      by_cases hq0 : q = 0
      · rw [ite_eq_left hq0, ite_eq_right (show ¬ (n - 1 - q + 1 < n) by omega)]; exact .nil
      · rw [ite_eq_right hq0, ite_eq_left (show n - 1 - q + 1 < n by omega),
          show t + (n - 1 - q) + 1 = t + (n - 1 - q + 1) by omega]
        exact hpair _ (by omega) _ (by omega)
  subst ht
  refine ⟨φ', hg, hev, ?_⟩
  unfold pairVal
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0, ite_eq_left hn0]; exact .nil
  · rw [ite_eq_right hn0, ite_eq_right hn0]
    exact hpair 0 (by omega) _ (by omega)

/-! ## The loop of `vectorToList` -/

/-- One step of the loop of `vectorToList`. -/
def listStep (_ : UInt64) (st : Machine × UInt64 × UInt64 × UInt64 × UInt64) :
    Machine × UInt64 × UInt64 × UInt64 × UInt64 :=
  let s := slotAt st.1.heap st.2.1
  let r := st.2.2.1
  let x := if r == 0 then s.b else if r == 1 then s.c else s.d
  let next := if r == 2 then s.a else st.2.1
  let last := st.2.2.2.2
  let first := st.2.2.2.1
  let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| MUTABLE) x NILV 0 0
  let p := m.val
  let m := if last == NONE then m else setB m last p
  (m, next, if r == 2 then 0 else r + 1, if last == NONE then p else first, p)

theorem vectorToList_eq (m : Machine) (v : UInt64) :
    Strings.vectorToList m v =
      let st := LeanExe.loop (fa m.heap v) (m, fb m.heap v, (0 : UInt64), NILV, NONE) listStep
      { st.1 with val := st.2.2.2.1 } := rfl

theorem payload_read (h : Array Slot) (cs : List Nat) (j : Nat) :
    (if UInt64.ofNat (j % 3) == 0 then (h[cs[j / 3]!]!).b
      else if UInt64.ofNat (j % 3) == 1 then (h[cs[j / 3]!]!).c else (h[cs[j / 3]!]!).d) =
      payload h cs j := by
  unfold payload
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with e | e | e
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by simp [e]), e,
      ite_eq_left (by decide)]
    rfl
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  · rw [show (⟨j % 3 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by simp [e]), e,
      ite_eq_right (by decide), ite_eq_right (by decide)]
    rfl

theorem mod3_succ (j : Nat) :
    (if UInt64.ofNat (j % 3) == 2 then (0 : UInt64) else UInt64.ofNat (j % 3) + 1) =
      UInt64.ofNat ((j + 1) % 3) := by
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with e | e | e
  · rw [e, show (j + 1) % 3 = 1 by omega]; decide
  · rw [e, show (j + 1) % 3 = 2 by omega]; decide
  · rw [e, show (j + 1) % 3 = 0 by omega]; decide

/-- The cursor after element `j` of a vector with more elements: the chunk of element `j + 1`. -/
theorem next_chunk {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} {w : UInt64}
    {cs : List Nat} (hc : ChunkList h t ok w cs) {N j : Nat} (hcl : cs.length = (N + 2) / 3)
    (hj : j + 1 < N) :
    (if UInt64.ofNat (j % 3) == 2 then (h[cs[j / 3]!]!).a else ref cs[j / 3]!) =
      ref cs[(j + 1) / 3]! := by
  rcases (show j % 3 = 2 ∨ j % 3 = 0 ∨ j % 3 = 1 by omega) with e | e | e
  · rw [e, ite_eq_left (by decide), ((chunkList_get hc).2 (j / 3) (by omega)).2.2.2 (by omega),
      show j / 3 + 1 = (j + 1) / 3 by omega]
  · rw [e, ite_eq_right (by decide), show (j + 1) / 3 = j / 3 by omega]
  · rw [e, ite_eq_right (by decide), show (j + 1) / 3 = j / 3 by omega]

/-- A step of `vectorToList` from a machine without room for a pair keeps the outcome out of
space and the registers. -/
theorem listStep_full (i : UInt64) (st : Machine × UInt64 × UInt64 × UInt64 × UInt64)
    (hfr : st.1.free = NONE) (h : ¬ st.1.top < st.1.cap)
    (hs : st.1.status = 0 ∨ st.1.status = S_SPACE) :
    (listStep i st).1.status = S_SPACE ∧ EvalRegs st.1 (listStep i st).1 ∧
      ¬ (listStep i st).1.top < (listStep i st).1.cap ∧ (listStep i st).1.free = NONE := by
  have hf : (fail st.1 S_SPACE 0).status = S_SPACE ∧ EvalRegs st.1 (fail st.1 S_SPACE 0) ∧
      ¬ (fail st.1 S_SPACE 0).top < (fail st.1 S_SPACE 0).cap ∧
      (fail st.1 S_SPACE 0).free = NONE := by
    rcases hs with hs | hs
    · rw [fail_of_zero hs]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, h, hfr⟩
    · rw [fail_of_status (by rw [hs]; decide)]; exact ⟨hs, ⟨rfl, rfl, rfl, rfl⟩, h, hfr⟩
  simp only [listStep]
  rw [allocSlot_full hfr h]
  generalize fail st.1 S_SPACE 0 = F at hf
  split
  · exact hf
  · exact hf

/-- The loop of `vectorToList` on a vector of `N` elements allocates `N` fresh pairs, each linked
to the next, whose cars are the elements' words, or ends out of space. -/
theorem toList_spec {m : Machine} (hm : Inv m) (hl : m.status = 0) {mu : Bool} {w : UInt64}
    {i N : Nat} {cs : List Nat} (hs : VecShape m.heap m.top.toNat mu w i N cs) :
    let st := LeanExe.loop (UInt64.ofNat N) (m, (m.heap[i]!).b, (0 : UInt64), NILV, NONE)
      listStep
    (∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧
      T.toNat = m.top.toNat + N ∧ H.size = m.heap.size ∧
      (N = 0 ∨ m.top.toNat + N ≤ m.cap.toNat) ∧ (∀ y < m.top.toNat, H[y]! = m.heap[y]!) ∧
      FwdPairs H m.top.toNat N (payload m.heap cs) ∧
      st.2.2.2.1 = (if N = 0 then NILV else ref m.top.toNat)) ∨
    (st.1.status = S_SPACE ∧ EvalRegs m st.1 ∧ m.cap.toNat < m.top.toNat + N) := by
  intro st
  obtain ⟨-, -, -, hN32, hcl, hch⟩ := hs
  have hcap := hm.cap_le
  have hsize := hm.size
  have hpos := hm.top_pos
  have hget := chunkList_get hch
  obtain ⟨t, ht⟩ : ∃ t, t = m.top.toNat := ⟨_, rfl⟩
  have hcs : ∀ q < cs.length, cs[q]! < t := fun q hq => by
    rw [ht]; exact (hget.2 q hq).1.2.2.1
  have hcs61 : ∀ q < cs.length, cs[q]! < 2 ^ 61 := fun q hq => (hget.2 q hq).1.lt
  let P : Nat → Machine × UInt64 × UInt64 × UInt64 × UInt64 → Prop := fun j st =>
    (∃ H T V, st.1 = { m with heap := H, top := T, val := V } ∧ T.toNat = t + j ∧
      H.size = m.heap.size ∧ (j = 0 ∨ t + j ≤ m.cap.toNat) ∧
      (∀ y < t, H[y]! = m.heap[y]!) ∧ (∀ q < j, H[t + q]! =
        ⟨PAIRM, payload m.heap cs q, if q + 1 < j then ref (t + q + 1) else NILV, 0, 0⟩) ∧
      (j < N → st.2.1 = ref cs[j / 3]!) ∧ st.2.2.1 = UInt64.ofNat (j % 3) ∧
      st.2.2.2.1 = (if j = 0 then NILV else ref t) ∧
      st.2.2.2.2 = (if j = 0 then NONE else ref (t + j - 1))) ∨
    (st.1.status = S_SPACE ∧ EvalRegs m st.1 ∧ ¬ st.1.top < st.1.cap ∧ st.1.free = NONE ∧
      m.cap.toNat < t + N)
  have h0 : P 0 (m, (m.heap[i]!).b, 0, NILV, NONE) := by
    refine Or.inl ⟨m.heap, m.top, m.val, rfl, by omega, rfl, Or.inl rfl, fun _ _ => rfl,
      fun q hq => absurd hq (by omega), fun hN => ?_, rfl, rfl, rfl⟩
    show (m.heap[i]!).b = ref cs[0]!
    exact hget.1 (fun e => by rw [e] at hcl; simp at hcl; omega)
  have hstep : ∀ j st, j < (UInt64.ofNat N).toNat → P j st →
      P (j + 1) (listStep (UInt64.ofNat j) st) := by
    rintro j ⟨M, ch, r, first, last⟩ hj
      (⟨H, T, V, hM, hT, hHs, hTc, hag, hq, hch', hr, hfirst, hlast⟩ |
        ⟨hst, hreg, hcp, hfr, hle⟩)
    · simp only at hM hch' hr hfirst hlast
      rw [ofNat32 hN32] at hj
      have hchj := hch' hj
      subst hM hr hfirst hlast hchj
      have hq3 : j / 3 < cs.length := by rw [hcl]; omega
      have hslot : slotAt H (ref cs[j / 3]!) = m.heap[cs[j / 3]!]! := by
        rw [slotAt_ref _ (hcs61 _ hq3), hag _ (hcs _ hq3)]
      by_cases hTlt : T.toNat < m.cap.toNat
      · have hlt : ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hTlt
        have hsz : t + j < H.size := by rw [hHs, hsize]; omega
        have hA : allocSlot { m with heap := H, top := T, val := V }
            (mkKind K_PAIR 0 0 ||| MUTABLE) (payload m.heap cs j) NILV 0 0 =
            { m with
              heap := H.set! (t + j) ⟨PAIRM, payload m.heap cs j, NILV, 0, 0⟩
              top := T + 1
              val := ref (t + j) } := by
          rw [allocSlot_ok (m := { m with heap := H, top := T, val := V }) hm.free hlt,
            mkRef_eq_ref (by omega : T.toNat < 2 ^ 61)]
          show { m with heap := H.set! T.toNat _, top := T + 1, val := ref T.toNat } = _
          rw [hT]
        have hnext : j + 1 < N → (if UInt64.ofNat (j % 3) == 2 then (m.heap[cs[j / 3]!]!).a
            else ref cs[j / 3]!) = ref cs[(j + 1) / 3]! := next_chunk hch hcl
        simp only [listStep, hslot, payload_read, mod3_succ, hA]
        have hT1 : (T + 1).toNat = t + (j + 1) := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          omega
        by_cases hj0 : j = 0
        · simp only [show (j = 0) = True from eq_true hj0, ite_true,
            show (NONE == NONE) = true from rfl]
          refine Or.inl ⟨H.set! (t + j) ⟨PAIRM, payload m.heap cs j, NILV, 0, 0⟩, T + 1,
            ref (t + j), rfl, hT1, by simp [hHs], Or.inr (by omega), ?_, ?_, hnext, rfl, ?_, ?_⟩
          · intro y hy
            rw [set_get hsz, ite_eq_right (show y ≠ t + j by omega), hag y hy]
          · intro q hq'
            rw [set_get hsz, ite_eq_left (show t + q = t + j by omega),
              ite_eq_right (show ¬ (q + 1 < j + 1) by omega), show q = j by omega]
          · show ref (t + j) = if j + 1 = 0 then NILV else ref t
            rw [ite_eq_right (show ¬ (j + 1 = 0) by omega), show t + j = t by omega]
          · show ref (t + j) = if j + 1 = 0 then NONE else ref (t + (j + 1) - 1)
            rw [ite_eq_right (show ¬ (j + 1 = 0) by omega), show t + (j + 1) - 1 = t + j by omega]
        · have hne : (ref (t + j - 1) == NONE) = false := none_ne_ref (by omega) (by omega)
          simp only [hj0, ite_false, hne, Bool.false_eq_true]
          rw [setB_eq _ (by omega : t + j - 1 < 2 ^ 61)]
          have hsz1 :
              t + j - 1 < (H.set! (t + j) ⟨PAIRM, payload m.heap cs j, NILV, 0, 0⟩).size := by
            simp only [Array.size_set!]; omega
          refine Or.inl ⟨_, T + 1, ref (t + j), rfl, hT1, by simp [hHs], Or.inr (by omega), ?_,
            ?_, hnext, rfl, ?_, ?_⟩
          · intro y hy
            rw [set_get hsz1, ite_eq_right (show y ≠ t + j - 1 by omega),
              set_get hsz, ite_eq_right (show y ≠ t + j by omega), hag y hy]
          · intro q hq'
            rw [set_get hsz1]
            by_cases e1 : t + q = t + j - 1
            · rw [ite_eq_left e1, set_get hsz, ite_eq_right (show t + j - 1 ≠ t + j by omega),
                show t + j - 1 = t + (j - 1) by omega, hq (j - 1) (by omega),
                ite_eq_right (show ¬ (j - 1 + 1 < j) by omega),
                ite_eq_left (show q + 1 < j + 1 by omega), show j - 1 = q by omega,
                show t + j = t + q + 1 by omega]
            · rw [ite_eq_right e1, set_get hsz]
              by_cases e2 : t + q = t + j
              · rw [ite_eq_left e2, ite_eq_right (show ¬ (q + 1 < j + 1) by omega),
                  show j = q by omega]
              · rw [ite_eq_right e2, hq q (by omega), ite_eq_left (show q + 1 < j by omega),
                  ite_eq_left (show q + 1 < j + 1 by omega)]
          · rw [ite_eq_right (show ¬ (j + 1 = 0) by omega)]
          · rw [ite_eq_right (show ¬ (j + 1 = 0) by omega), show t + (j + 1) - 1 = t + j by omega]
      · have hge : ¬ ({ m with heap := H, top := T, val := V } : Machine).top <
            ({ m with heap := H, top := T, val := V } : Machine).cap := hTlt
        obtain ⟨h1, h2, h3, h4⟩ := listStep_full (UInt64.ofNat j)
          ({ m with heap := H, top := T, val := V }, ref cs[j / 3]!, UInt64.ofNat (j % 3),
            if j = 0 then NILV else ref t, if j = 0 then NONE else ref (t + j - 1)) hm.free hge
            (Or.inl hl)
        exact Or.inr ⟨h1, h2, h3, h4, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := listStep_full (UInt64.ofNat j) (M, ch, r, first, last) hfr hcp
        (Or.inr hst)
      obtain ⟨a1, b1, c1, d1⟩ := hreg
      obtain ⟨a2, b2, c2, d2⟩ := h2
      exact Or.inr ⟨h1, ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩, h3, h4, hle⟩
  have hfin := LeanExe.Dialect.loop_induction (n := UInt64.ofNat N) (f := listStep) P h0
    (fun j s hj hP => hstep j s hj hP)
  rw [ofNat32 hN32] at hfin
  subst ht
  rcases hfin with ⟨H, T, V, hst, hT, hHs, hTc, hag, hq, -, -, hfirst, -⟩ |
      ⟨hst, hr, -, -, hle⟩
  · exact Or.inl ⟨H, T, V, hst, hT, hHs, by omega, hag, hq, hfirst⟩
  · exact Or.inr ⟨hst, hr, hle⟩

/-! ## The reference's rules -/

theorem makeVector_wrong (k : List Frame) (s : State) :
    ∀ v : Val, Str.isIntVal v = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .makeVector [v]
        k s = .fault (.error .wrongType) := by
  intro v hv
  cases v <;> first | rfl | simp [Str.isIntVal] at hv

theorem makeVector_ref (k : List Frame) (s : State) {n : Int} (h0 : 0 ≤ n) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .makeVector
      [.int n] k s =
      .ret (.vec s.store.length (List.range' (s.store.length + 1) n.toNat) true) k
        ⟨s.store ++ [.unspecified] ++ List.replicate n.toNat .unspecified, s.globals⟩ := by
  have hs : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .makeVector [.int n] k s =
      match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .makeVector [.int n] s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := rfl
  have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .makeVector [.int n] s =
      if 0 ≤ n then
        .ok (.vec s.store.length
          ((s.alloc .unspecified).2.allocAll (List.replicate n.toNat .unspecified)).1 true,
          ((s.alloc .unspecified).2.allocAll (List.replicate n.toNat .unspecified)).2)
      else .error (.error .wrongType) := rfl
  rw [hs, hsim, ite_eq_left h0, allocAll_eq]
  simp [State.alloc]

theorem makeVector_neg (k : List Frame) (s : State) {n : Int} (h0 : ¬ 0 ≤ n) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .makeVector
      [.int n] k s = .fault (.error .wrongType) := by
  have hs : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .makeVector [.int n] k s =
      match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .makeVector [.int n] s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := rfl
  have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .makeVector [.int n] s =
      if 0 ≤ n then
        .ok (.vec s.store.length
          ((s.alloc .unspecified).2.allocAll (List.replicate n.toNat .unspecified)).1 true,
          ((s.alloc .unspecified).2.allocAll (List.replicate n.toNat .unspecified)).2)
      else .error (.error .wrongType) := rfl
  rw [hs, hsim, ite_eq_right h0]

theorem vector_ref (args : List Val) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .vector args k s =
      .ret (.vec s.store.length (List.range' (s.store.length + 1) args.length) true) k
        ⟨s.store ++ [.unspecified] ++ args, s.globals⟩ := by
  have hs : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
      .vector args k s =
      match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .vector args s with
      | .ok (v, s) => .ret v k s
      | .error f => .fault f := rfl
  have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
      .vector args s =
      .ok (.vec s.store.length ((s.alloc .unspecified).2.allocAll args).1 true,
        ((s.alloc .unspecified).2.allocAll args).2) := rfl
  rw [hs, hsim, allocAll_eq]
  simp [State.alloc]

theorem vectorRef_wrong (k : List Frame) (s : State) :
    ∀ a b : Val, (isVecVal a && Str.isIntVal b) = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .vectorRef [a, b]
        k s = .fault (.error .wrongType) := by
  intro a b hab
  cases a <;> cases b <;> first | rfl | simp [isVecVal, Str.isIntVal] at hab

theorem vectorSet_wrong (k : List Frame) (s : State) :
    ∀ a b c : Val, (isVecVal a && Str.isIntVal b) = false →
      Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum .vectorSet
        [a, b, c] k s = .fault (.error .wrongType) := by
  intro a b c hab
  cases a <;> cases b <;> first | rfl | simp [isVecVal, Str.isIntVal] at hab

end StrVec

open StrVec

/-! ## `vector-length` -/

theorem str_vectorLength : StrSim .vectorLength := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hx := Str.arg1 ha
  have hm : Strings.stringsApply names m (strCode .vectorLength) =
      if isKind m.heap (fa m.heap m.args) K_VECTOR then
        { m with
          val := mkFix (if isKind m.heap (fa m.heap m.args) K_VECTOR then
            fa m.heap (fa m.heap m.args) else 0).toInt64
          mode := RETURN }
      else fail m (S_ERROR + M_TYPE) 0 := rfl
  rw [hm]
  generalize fa m.heap m.args = wx at hx
  rw [hx.isVector]
  cases v with
  | vec tag' ls mu =>
    cases hx with
    | @vec _ i cs _ _ _ hs _ _ =>
    simp only [isVecVal, ite_true]
    obtain ⟨ho, -, hlen, h32, -⟩ := hs
    rw [ho.1, fa_ref _ ho.lt, hlen, mkFix_count]
    exact Str.ret hk he (.int (count32_int h32).1 (count32_int h32).2) hw
  | proc _ p =>
    cases p <;> exact Str.wrongType he hw
  | _ => exact Str.wrongType he hw

/-! ## `vector-ref` -/

theorem str_vectorRef : StrSim .vectorRef := by
  intro T src φ m tag args k s w _ hc hw hacc
  obtain ⟨a, b, rfl⟩ := Str.two rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hy, hx⟩ := Str.args2 ha
  have h2 : m.nargs ≥ 2 := by rw [hn]; show UInt64.ofNat 2 ≥ 2; decide
  have hm : Strings.stringsApply names m (strCode .vectorRef) =
      if !(isKind m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) K_VECTOR &&
          isFix (fa m.heap m.args)) then fail m (S_ERROR + M_TYPE) 0
      else if fixVal (fa m.heap m.args) < 0 || (fixVal (fa m.heap m.args)).toUInt64 ≥
          (if isKind m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) K_VECTOR &&
              isFix (fa m.heap m.args) then
            fa m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) else 0) then
        fail m (S_ERROR + M_INDEX) 0
      else
        { m with
          val := vectorRef m.heap (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)
            (fixVal (fa m.heap m.args)).toUInt64
          mode := RETURN } := rfl
  rw [hm, ite_eq_left h2]
  generalize fa m.heap (fb m.heap m.args) = wy at hy
  generalize fa m.heap m.args = wx at hx
  rw [hy.isVector, Str.isFix_eq hx]
  cases hab : isVecVal a && Str.isIntVal b with
  | false =>
    rw [vectorRef_wrong k s a b hab]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tag', ls, mu, rfl⟩ : ∃ tag' ls mu, a = .vec tag' ls mu := by
      cases a <;> first | exact ⟨_, _, _, rfl⟩ | simp [isVecVal] at hab
    obtain ⟨n, rfl⟩ : ∃ n, b = .int n := by
      cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hab
    obtain ⟨hxw, h1, h2'⟩ := Str.int_inv hx
    subst hxw
    cases hy with
    | @vec _ i cs _ _ _ hs _ hls =>
    have hs' := hs
    obtain ⟨ho, -, hlen, h32, -⟩ := hs'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [fixVal_fixWord h1 h2', ho.1, fa_ref _ ho.lt, hlen]
    have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
      rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2', Int64.toInt_zero]
    have hs2 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .vectorRef [.vec tag' ls mu, .int n] k s =
        match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .vectorRef [.vec tag' ls mu, .int n] s with
        | .ok (v, s) => .ret v k s
        | .error f => .fault f := rfl
    have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .vectorRef [.vec tag' ls mu, .int n] s =
        if 0 ≤ n ∧ n < ls.length then .ok (s.read (ls.getD n.toNat 0), s)
        else .error (.error .index) := rfl
    rw [hs2, hsim]
    have h2'' := h2'
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2''
    by_cases hin : 0 ≤ n ∧ n < ls.length
    · rw [ite_eq_left hin, int64_ofInt_toUInt64 hin.1 h2']
      have hlt : ¬ (UInt64.ofNat n.toNat ≥ UInt64.ofNat ls.length) := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, ofNat32 h32, ofNat32 (by omega)]
        omega
      simp only [show ¬ Int64.ofInt n < 0 from fun h => by have := hneg.mp h; omega,
        decide_false, hlt, Bool.or_false, Bool.false_eq_true, ite_false]
      rw [← ho.1, vectorRef_eq hs (by omega), getD_eq (by omega)]
      exact Str.ret hk he (elem_val he.store hls (by omega)) hw
    · rw [ite_eq_right hin]
      have hc : (decide (Int64.ofInt n < 0) ||
          decide ((Int64.ofInt n).toUInt64 ≥ UInt64.ofNat ls.length)) = true := by
        by_cases hn0 : n < 0
        · simp [hneg.mpr hn0]
        · have h0 : 0 ≤ n := by omega
          rw [int64_ofInt_toUInt64 h0 h2']
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          right
          rw [ge_iff_le, UInt64.le_iff_toNat_le, ofNat32 h32,
            UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
          omega
      rw [ite_eq_left hc]
      exact Str.index he hw

/-! ## `vector-set!` -/

theorem str_vectorSet : StrSim .vectorSet := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨a, b, c, rfl⟩ := Str.three rfl hacc
  obtain ⟨_, _, ha, hn, _, hk, he⟩ := hc
  obtain ⟨hz, hy, hx⟩ := Str.args3 ha
  have h2 : m.nargs ≥ 2 := by rw [hn]; show UInt64.ofNat 3 ≥ 2; decide
  have h3 : (m.nargs == 3) = true := by rw [hn]; show (UInt64.ofNat 3 == 3) = true; decide
  have hm : Strings.stringsApply names m (strCode .vectorSet) =
      if !(isKind m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
          K_VECTOR && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)) then
        fail m (S_ERROR + M_TYPE) 0
      else if fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) < 0 ||
          (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64 ≥
          (if isKind m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
              K_VECTOR && isFix (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0) then
            fa m.heap (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
          else 0) then
        fail m (S_ERROR + M_INDEX) 0
      else if !isMutable m.heap
          (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0) then
        fail m (S_ERROR + M_IMMUTABLE) 0
      else
        { Strings.vectorSet m (if m.nargs == 3 then fa m.heap (fb m.heap (fb m.heap m.args)) else 0)
            (fixVal (if m.nargs ≥ 2 then fa m.heap (fb m.heap m.args) else 0)).toUInt64
            (fa m.heap m.args) with
          val := UNSPEC
          mode := RETURN } := rfl
  rw [hm, ite_eq_left h2, h3, ite_eq_left rfl]
  generalize fa m.heap (fb m.heap (fb m.heap m.args)) = wz at hz
  generalize fa m.heap (fb m.heap m.args) = wy at hy
  generalize fa m.heap m.args = wx at hx
  rw [hz.isVector, Str.isFix_eq hy]
  cases hab : isVecVal a && Str.isIntVal b with
  | false =>
    rw [vectorSet_wrong k s a b c hab]
    simp only [Bool.not_false, ite_true]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨tag', ls, mu, rfl⟩ : ∃ tag' ls mu, a = .vec tag' ls mu := by
      cases a <;> first | exact ⟨_, _, _, rfl⟩ | simp [isVecVal] at hab
    obtain ⟨n, rfl⟩ : ∃ n, b = .int n := by
      cases b <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hab
    obtain ⟨hyw, h1, h2'⟩ := Str.int_inv hy
    subst hyw
    cases hz with
    | @vec _ i cs _ _ _ hs _ hls =>
    have hs' := hs
    obtain ⟨ho, hkind, hlen, h32, -, hch⟩ := hs'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [fixVal_fixWord h1 h2', ho.1, fa_ref _ ho.lt, hlen]
    have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
      rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2', Int64.toInt_zero]
    have hs2 : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .vectorSet [.vec tag' ls mu, .int n, c] k s =
        match Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
          .vectorSet [.vec tag' ls mu, .int n, c] s with
        | .ok (v, s) => .ret v k s
        | .error f => .fault f := rfl
    have hsim : Demos.Scheme.Semantics.Strings.simple Demos.Scheme.Semantics.Numeric.fixnum
        .vectorSet [.vec tag' ls mu, .int n, c] s =
        if 0 ≤ n ∧ n < ls.length then
          (if mu then .ok (.unspecified, s.write (ls.getD n.toNat 0) c)
           else .error (.error .immutable))
        else .error (.error .index) := rfl
    rw [hs2, hsim]
    have h2'' := h2'
    unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2''
    by_cases hin : 0 ≤ n ∧ n < ls.length
    · rw [ite_eq_left hin, int64_ofInt_toUInt64 hin.1 h2']
      have hlt : ¬ (UInt64.ofNat n.toNat ≥ UInt64.ofNat ls.length) := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, ofNat32 h32, ofNat32 (by omega)]
        omega
      simp only [show ¬ Int64.ofInt n < 0 from fun h => by have := hneg.mp h; omega,
        decide_false, hlt, Bool.or_false, Bool.false_eq_true, ite_false]
      rw [isMutable_vec ho.lt hkind]
      cases mu with
      | false =>
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact Str.immutable he hw
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        have hj : n.toNat < ls.length := by omega
        rw [← ho.1, vectorSet_eq m hs hj, getD_eq hj]
        have hcs := (chunkList_get hch).2 (n.toNat / 3) (by
          rw [hs.2.2.2.2.1]; omega)
        have hsf := storeField_chunk hcs.2.2.1 ⟨n.toNat % 3 + 1, by omega⟩ (by simp)
        have hl := hls n.toNat hj
        have hkp : Keep φ m.heap m.top.toNat (m.heap.set! cs[n.toNat / 3]!
            ((m.heap[cs[n.toNat / 3]!]!).set ⟨n.toNat % 3 + 1, by omega⟩ wx)) :=
          keep_set_place hsf ⟨_, Or.inl hl⟩
        have hev := he.write hT hl hsf hx
        exact StepEnd.io hw ⟨φ, Grows.refl φ m.heap _, hkp, ⟨rfl, rfl, rfl, rfl⟩,
          Or.inr ⟨⟨rfl, .unspecified, hk.keep (fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp
            (Grows.refl φ m.heap _) le_rfl hr) hkp (Grows.refl φ m.heap _) le_rfl,
            hev.of_regs _ _⟩, by show m.top.toNat ≤ _; omega⟩⟩
    · rw [ite_eq_right hin]
      have hc : (decide (Int64.ofInt n < 0) ||
          decide ((Int64.ofInt n).toUInt64 ≥ UInt64.ofNat ls.length)) = true := by
        by_cases hn0 : n < 0
        · simp [hneg.mpr hn0]
        · have h0 : 0 ≤ n := by omega
          rw [int64_ofInt_toUInt64 h0 h2']
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          right
          rw [ge_iff_le, UInt64.le_iff_toNat_le, ofNat32 h32,
            UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
          omega
      rw [ite_eq_left hc]
      exact Str.index he hw

/-! ## `make-vector` -/

theorem str_makeVector : StrSim .makeVector := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm := he.inv
  have htc := top_le_cap hm ha
  have hx := Str.arg1 ha
  have hmach : Strings.stringsApply names m (strCode .makeVector) =
      if !isFix (fa m.heap m.args) || fixVal (fa m.heap m.args) < 0 then
        fail m (S_ERROR + M_TYPE) 0
      else
        { Strings.newVector m (fixVal (fa m.heap m.args)).toUInt64 UNSPEC with mode := RETURN } :=
    rfl
  rw [hmach]
  generalize fa m.heap m.args = wx at hx
  rw [Str.isFix_eq hx]
  cases hv : Str.isIntVal v with
  | false =>
    rw [makeVector_wrong k s v hv]
    simp only [Bool.not_false, Bool.true_or, ite_true]
    exact Str.wrongType he hw
  | true =>
    obtain ⟨n, rfl⟩ : ∃ n, v = .int n := by
      cases v <;> first | exact ⟨_, rfl⟩ | simp [Str.isIntVal] at hv
    obtain ⟨hxw, h1, h2⟩ := Str.int_inv hx
    subst hxw
    rw [fixVal_fixWord h1 h2]
    have hneg : (Int64.ofInt n < 0) ↔ n < 0 := by
      rw [Int64.lt_iff_toInt_lt, int64_ofInt_toInt h1 h2, Int64.toInt_zero]
    by_cases h0 : 0 ≤ n
    · rw [makeVector_ref k s h0, int64_ofInt_toUInt64 h0 h2]
      simp only [Bool.not_true, Bool.false_or,
        show ¬ Int64.ofInt n < 0 from fun h => by have := hneg.mp h; omega, decide_false,
        Bool.false_eq_true, ite_false]
      have h2' := h2
      unfold Demos.Scheme.Semantics.Numeric.fixnumMax at h2'
      have hcost :
          stepCost strCost (.apply (.proc tag (.prim (.strings .makeVector))) [.int n] k s) =
          8 * ([Val.int n].length + 1) + 4 * copyLen s [.int n] + vecSlots n.toNat := rfl
      obtain ⟨N, hN⟩ : ∃ N, N = n.toNat := ⟨_, rfl⟩
      rw [← hN]
      rw [← hN] at hcost
      have hK : ((UInt64.ofNat N + 2) / 3).toNat = (N + 2) / 3 := by
        rw [UInt64.toNat_div, UInt64.toNat_add,
          UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
          show (2 : UInt64).toNat = 2 from rfl, show (3 : UInt64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hfree : (m.cap - m.top).toNat = m.cap.toNat - m.top.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr htc)
      rw [newVector_eq, hm.freeCount_eq]
      by_cases hroom : (UInt64.ofNat N + 2) / 3 ≥ m.cap - m.top
      · rw [ite_eq_left hroom, fail_of_zero he.live]
        refine space rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
        have := UInt64.le_iff_toNat_le.mp hroom
        rw [hK, hfree] at this
        rw [hcost]; unfold vecSlots
        simp only [List.length_cons, List.length_nil]; omega
      · rw [ite_eq_right hroom]
        have hroom' : m.top.toNat + (N + 2) / 3 < m.cap.toNat := by
          have h3 : ¬ (m.cap - m.top).toNat ≤ ((UInt64.ofNat N + 2) / 3).toNat :=
            fun h => hroom (UInt64.le_iff_toNat_le.mpr h)
          rw [hK, hfree] at h3; omega
        obtain ⟨hprev, H, T', V, hst, hT', hHs, hag, hq⟩ := fill_spec hm UNSPEC hroom'
        simp only [hst, hprev]
        obtain ⟨hx', hkM, htop, hval, hhd, hq'⟩ :=
          header_spec (V := V) hm he.live hT' (by omega) hHs hag hq
        refine freshVec_end hT he hk hw (List.length_replicate ..) hx' hkM htop hval hhd hq'
          (fun j hj => ?_) (by rw [hcost]; unfold vecSlots; omega)
        unfold fillElem
        rw [ite_eq_left hj, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
        exact .unspecified
    · rw [makeVector_neg k s h0]
      simp only [Bool.not_true, Bool.false_or, decide_eq_true (hneg.mpr (by omega)), ite_true]
      exact Str.wrongType he hw

/-! ## `vector` -/

theorem str_vector : StrSim .vector := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨_, _, ha, hn, hlen, hk, he⟩ := hc
  have hm := he.inv
  have hmach : Strings.stringsApply names m (strCode .vector) =
      { Strings.vectorOfArgs m m.args m.nargs with mode := RETURN } := rfl
  obtain ⟨is, hch, hcars⟩ := ha.chain
  have hlen' : is.length = args.length := by rw [hcars.length_eq, List.length_reverse]
  rw [hmach, hn, vectorOfArgs_eq, vector_ref, ← hlen']
  have hcost : stepCost strCost (.apply (.proc tag (.prim (.strings .vector))) args k s) =
      8 * (args.length + 1) + 4 * copyLen s args + strShare .vector args s := rfl
  rcases args_spec hm he.live hch with ⟨hprev, H, T', V, hst, hT', hHs, hag, hq⟩ |
      ⟨hst, hr, hcp, hfr, hle⟩
  · simp only [hst, hprev]
    by_cases hTc : T'.toNat < m.cap.toNat
    · obtain ⟨hx', hkM, htop, hval, hhd, hq'⟩ :=
        header_spec (V := V) hm he.live hT' hTc hHs hag hq
      refine freshVec_end hT he hk hw hlen'.symm hx' hkM htop hval hhd hq' (fun j hj => ?_)
        (by rw [hcost]; omega)
      unfold argElem
      rw [ite_eq_left hj]
      have hv := Forall₂.get hcars (is.length - 1 - j) (by omega)
      rwa [getElem!_reverse_lt (by omega), show args.length - 1 - (is.length - 1 - j) = j by
        omega] at hv
    · have hge : ¬ ({ m with heap := H, top := T', val := V } : Machine).top <
          ({ m with heap := H, top := T', val := V } : Machine).cap := hTc
      rw [allocSlot_full (m := { m with heap := H, top := T', val := V }) hm.free hge,
        fail_of_zero (m := { m with heap := H, top := T', val := V }) he.live]
      exact space rfl ⟨rfl, rfl, rfl, rfl⟩ (by rw [hcost]; omega)
  · rw [allocSlot_full hfr hcp, fail_of_status (by rw [hst]; decide)]
    obtain ⟨r1, r2, r3, r4⟩ := hr
    exact space hst ⟨r1, r2, r3, r4⟩ (by rw [hcost]; omega)

/-! ## `vector->list` -/

theorem str_vectorToList : StrSim .vectorToList := by
  intro T src φ m tag args k s w hT hc hw hacc
  obtain ⟨v, rfl⟩ := Str.one rfl hacc
  obtain ⟨_, _, ha, _, _, hk, he⟩ := hc
  have hm := he.inv
  have hx := Str.arg1 ha
  have hmach : Strings.stringsApply names m (strCode .vectorToList) =
      if isKind m.heap (fa m.heap m.args) K_VECTOR then
        { Strings.vectorToList m (fa m.heap m.args) with mode := RETURN }
      else fail m (S_ERROR + M_TYPE) 0 := rfl
  rw [hmach]
  generalize fa m.heap m.args = wx at hx
  rw [hx.isVector]
  cases v with
  | vec tag' ls mu =>
    cases hx with
    | @vec _ i cs _ _ _ hs _ hls =>
    simp only [isVecVal, ite_true]
    have hs' := hs
    obtain ⟨ho, -, hlen, hN32, -⟩ := hs'
    rw [vectorToList_eq, ho.1, fa_ref _ ho.lt, fb_ref _ ho.lt, hlen]
    have hcost : stepCost strCost
        (.apply (.proc tag (.prim (.strings .vectorToList))) [.vec tag' ls mu] k s) =
        8 * ([Val.vec tag' ls mu].length + 1) + 4 * copyLen s [.vec tag' ls mu] + ls.length :=
      rfl
    have href : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
        .vectorToList [.vec tag' ls mu] k s =
        .ret (s.list (ls.map s.read)).1 k (s.list (ls.map s.read)).2 := rfl
    rw [href]
    rcases toList_spec hm he.live hs with ⟨H, T', V, hst, hT', hHs, hTc, hag, hf, hfirst⟩ |
        ⟨hst, hr, hle⟩
    · simp only [hst, hfirst]
      have hx' : Ext m { m with heap := H, top := T', val := V } :=
        ⟨⟨by show H.size = m.cap.toNat; rw [hHs, hm.size], hm.cap_le,
            by show 1 ≤ T'.toNat; have := hm.top_pos; omega,
            by show T'.toNat ≤ max m.cap.toNat 1; have := hm.top_le; omega, hm.out_size,
            hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩, he.live, by show _ ≤ T'.toNat; omega,
          hag,
          fun y h1 h2 => by
            change y < T'.toNat at h2
            show kindByte (H[y]!).kind ≠ K_SYMBOL
            rw [show y = m.top.toNat + (y - m.top.toNat) by omega, hf _ (by omega)]
            show kindByte PAIRM ≠ K_SYMBOL; decide,
          ⟨rfl, rfl, rfl, rfl⟩, rfl,
          fun hl' => hl'.keep (keep_of_agree (fun _ => none) hag) (by show _ ≤ T'.toNat; omega)
            fun y c h1 h2 => LinksTo.of_plain (by
              change y < T'.toNat at h2
              rw [show y = m.top.toNat + (y - m.top.toNat) by omega, hf _ (by omega)]
              show Plain (kindByte PAIRM); decide)⟩
      obtain ⟨φ', hg, hev, hvr⟩ := EvalOk.ofFwd hT he hx' hT' hf (List.length_map ..)
        (fun j hj => by
          rw [getElem!_pos _ j (by simp; omega), List.getElem_map, ← getElem!_pos ls j (by omega)]
          exact elem_val he.store hls (by omega))
      exact StepEnd.io hw (stepEnd_grow (hx'.congr rfl rfl rfl rfl rfl rfl rfl rfl) hg
        ⟨rfl, hvr, Ext.kontG hT hx' hg hk, hev.of_regs _ _⟩
        (by show T'.toNat ≤ _; rw [hcost]; simp only [List.length_cons, List.length_nil]; omega))
    · exact space hst hr (by rw [hcost]; simp only [List.length_cons, List.length_nil]; omega)
  | proc _ p =>
    cases p <;> exact Str.wrongType he hw
  | _ => exact Str.wrongType he hw

end Demos.Scheme.Refinement
