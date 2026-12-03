module

public import Demos.Scheme.Refinement.Rep

@[expose] public section

/-! The evolution of the arena: `Keep` is reflexive and transitive, an allocation and a write of a
slot that is not in use keep every slot in use, a store write at a place keeps the other fields,
`setGlobal` adds the flag `ASSIGNED` to a symbol, and the relations of symbols, data, scopes, code,
environments, values, and continuations survive `Keep`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## The flag `ASSIGNED` -/

theorem kindByte_or_assigned (x : UInt64) : kindByte (x ||| ASSIGNED) = kindByte x := by
  apply UInt64.toNat_inj.mp
  unfold kindByte
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  exact or_two_pow_and (a := 10) (y := 255) (by decide)

theorem or_assigned_and_mutable (x : UInt64) : (x ||| ASSIGNED) &&& MUTABLE = x &&& MUTABLE := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  exact or_two_pow_and (a := 10) (y := 256) (by decide)

theorem or_assigned_and_marked (x : UInt64) : (x ||| ASSIGNED) &&& MARKED = x &&& MARKED := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  exact or_two_pow_and (a := 10) (y := 512) (by decide)

theorem subOf_or_assigned (x : UInt64) : subOf (x ||| ASSIGNED) = subOf x := by
  apply UInt64.toNat_inj.mp
  unfold subOf
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
    UInt64.toNat_or, show (16 : UInt64).toNat % 64 = 16 from rfl]
  show ((x.toNat ||| 2 ^ 10) >>> 16) &&& 255 = (x.toNat >>> 16) &&& 255
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_two_pow]
  have : ¬ 10 = 16 + j := by omega
  simp [this]

theorem or_assigned_or_assigned (x : UInt64) : x ||| ASSIGNED ||| ASSIGNED = x ||| ASSIGNED := by
  rw [UInt64.or_assoc, UInt64.or_self]

theorem storeField_or_assigned (x : UInt64) (f : Fin 4) :
    storeField (x ||| ASSIGNED) f = storeField x f := by
  unfold storeField; rw [kindByte_or_assigned, or_assigned_and_mutable]

/-- The kind word `k'` that `Keep` admits after the kind word `k`: `k`, or for a symbol `k` with the
flag `ASSIGNED`. -/
def KindKept (k k' : UInt64) : Prop := k' = k ∨ (kindByte k = K_SYMBOL ∧ k' = k ||| ASSIGNED)

theorem KindKept.refl (k : UInt64) : KindKept k k := Or.inl rfl

theorem KindKept.trans {k k' k'' : UInt64} (h1 : KindKept k k') (h2 : KindKept k' k'') :
    KindKept k k'' := by
  rcases h1 with rfl | ⟨hs, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, rfl⟩
    · exact Or.inr ⟨hs, rfl⟩
    · exact Or.inr ⟨hs, or_assigned_or_assigned k⟩

theorem KindKept.kindByte {k k' : UInt64} (h : KindKept k k') : kindByte k' = kindByte k := by
  rcases h with rfl | ⟨_, rfl⟩
  · rfl
  · exact kindByte_or_assigned k

theorem KindKept.storeField {k k' : UInt64} (h : KindKept k k') (f : Fin 4) :
    storeField k' f = storeField k f := by
  rcases h with rfl | ⟨_, rfl⟩
  · rfl
  · exact storeField_or_assigned k f

theorem KindKept.marked {k k' : UInt64} (h : KindKept k k') : k' &&& MARKED = k &&& MARKED := by
  rcases h with rfl | ⟨_, rfl⟩
  · rfl
  · exact or_assigned_and_marked k

/-- A kind word that is no symbol's stays. -/
theorem KindKept.eq {k k' : UInt64} (h : KindKept k k') (hns : Demos.Scheme.Machine.kindByte k ≠ K_SYMBOL) :
    k' = k := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · exact absurd h hns

/-! ## `Keep` -/

theorem Keep.kindKept {φ : LocMap} {h h' : Array Slot} {t i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) : KindKept (h[i]!).kind (h'[i]!).kind := (hk i hi).1

theorem Keep.refl (φ : LocMap) (h : Array Slot) (t : Nat) : Keep φ h t h :=
  fun _ _ => ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-- The kind byte of a slot in use stays. -/
theorem Keep.kindByte {φ : LocMap} {h h' : Array Slot} {t i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) : kindByte (h'[i]!).kind = kindByte (h[i]!).kind :=
  (hk.kindKept hi).kindByte

/-- A slot in use stays in use below a larger bound. -/
theorem Keep.used {φ : LocMap} {h h' : Array Slot} {t t' i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) (ht : t ≤ t') : Used h' t' i :=
  ⟨hi.1, by have := hi.2.1; omega, by rw [hk.kindByte hi]; exact hi.2.2⟩

theorem Used.mono {h : Array Slot} {t t' i : Nat} (hi : Used h t i) (ht : t ≤ t') : Used h t' i :=
  ⟨hi.1, by have := hi.2.1; omega, hi.2.2⟩

theorem Keep.trans {φ : LocMap} {h h' h'' : Array Slot} {t t' : Nat} (h₁ : Keep φ h t h')
    (h₂ : Keep φ h' t' h'') (ht : t ≤ t') : Keep φ h t h'' := by
  intro i hi
  obtain ⟨k1, f1⟩ := h₁ i hi
  obtain ⟨k2, f2⟩ := h₂ i (h₁.used hi ht)
  refine ⟨KindKept.trans k1 k2, fun f => ?_⟩
  rcases f1 f with e1 | e1
  · rcases f2 f with e2 | ⟨e2, e3⟩
    · exact Or.inl (e2.trans e1)
    · rw [KindKept.storeField k1] at e2; exact Or.inr ⟨e2, e3⟩
  · exact Or.inr e1

theorem Keep.mono {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} (hk : Keep φ h t h')
    (hs : φ.Sub φ') (ht : t' ≤ t) : Keep φ' h t' h' := by
  intro i hi
  obtain ⟨k1, f1⟩ := hk i (hi.mono ht)
  refine ⟨k1, fun f => ?_⟩
  rcases f1 f with e | ⟨hf, l, hl⟩
  · exact Or.inl e
  · refine Or.inr ⟨hf, l, ?_⟩
    rcases hl with hl | ⟨k, hk, hk'⟩
    · exact Or.inl (hs _ _ hl)
    · exact Or.inr ⟨k, hs _ _ hk, hk'⟩

/-- The kind word of a slot in use that is no symbol stays. -/
theorem Keep.kind {φ : LocMap} {h h' : Array Slot} {t i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) (hns : Demos.Scheme.Machine.kindByte (h[i]!).kind ≠ K_SYMBOL) :
    (h'[i]!).kind = (h[i]!).kind :=
  (hk.kindKept hi).eq hns

/-- An object whose kind word is `k`, of a kind byte other than 0 and the symbol's. -/
theorem Obj.used {h : Array Slot} {t : Nat} {w : UInt64} {i : Nat} (ho : Obj t w i)
    (hk : Demos.Scheme.Machine.kindByte (h[i]!).kind ≠ 0) : Used h t i :=
  ⟨ho.2.1, ho.2.2.1, hk⟩

/-- The kind word of an object that is no symbol stays. -/
theorem Keep.kind_eq {φ : LocMap} {h h' : Array Slot} {t : Nat} {w : UInt64} {i : Nat}
    (hk : Keep φ h t h') (ho : Obj t w i) {k K : UInt64} (hkind : (h[i]!).kind = k)
    (hkb : Demos.Scheme.Machine.kindByte k = K) (h0 : K ≠ 0 := by decide)
    (hs : K ≠ K_SYMBOL := by decide) : (h'[i]!).kind = k := by
  rw [hk.kind (ho.used (by rw [hkind, hkb]; exact h0)) (by rw [hkind, hkb]; exact hs), hkind]

/-- A field that no store write may change keeps its word. -/
theorem Keep.field {φ : LocMap} {h h' : Array Slot} {t i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) (f : Fin 4) (hf : storeField (h[i]!).kind f = false) :
    (h'[i]!).field f = (h[i]!).field f := by
  rcases (hk i hi).2 f with e | ⟨h1, _⟩
  · exact e
  · rw [hf] at h1; exact absurd h1 (by decide)

/-- A field that holds no location's content keeps its word. -/
theorem Keep.field_untouched {φ : LocMap} {h h' : Array Slot} {t i : Nat} (hk : Keep φ h t h')
    (hi : Used h t i) (f : Fin 4) (hf : ¬ Touch φ i f) : (h'[i]!).field f = (h[i]!).field f := by
  rcases (hk i hi).2 f with e | ⟨_, h2⟩
  · exact e
  · exact absurd h2 hf

/-- An arena that agrees with `h` on the slots in use below `t`. -/
theorem keep_of_agree (φ : LocMap) {h h' : Array Slot} {t : Nat}
    (hag : ∀ i, Used h t i → h'[i]! = h[i]!) : Keep φ h t h' :=
  fun i hi => by rw [hag i hi]; exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-- An allocation keeps every slot in use. -/
theorem keep_alloc (φ : LocMap) {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    Keep φ m.heap m.top.toNat (allocSlot m kind a b c d).heap :=
  keep_of_agree φ fun _ hi => allocSlot_get_used hm kind a b c d hi

/-- A write of a slot that is not in use keeps every slot in use. -/
theorem keep_set_unused (φ : LocMap) {h : Array Slot} {t i : Nat} (hi : ¬ Used h t i) (s : Slot) :
    Keep φ h t (h.set! i s) := by
  apply keep_of_agree
  intro j hj
  by_cases hs : i < h.size
  · rw [set_get hs, ite_eq_right (by rintro rfl; exact hi hj)]
  · rw [set_get_out hs]

/-- A write of a slot at or above `t` keeps every slot in use below it. -/
theorem keep_set_above (φ : LocMap) {h : Array Slot} {t i : Nat} (hi : t ≤ i) (s : Slot) :
    Keep φ h t (h.set! i s) :=
  keep_set_unused φ (fun hu => by have := hu.2.1; omega) s

theorem Slot.set_kind (s : Slot) (f : Fin 4) (w : UInt64) : (s.set f w).kind = s.kind := by
  match f with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem Slot.set_field (s : Slot) (f g : Fin 4) (w : UInt64) :
    (s.set f w).field g = if g = f then w else s.field g := by
  match f, g with
  | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl | 0, 3 => rfl
  | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl | 1, 3 => rfl
  | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl | 2, 3 => rfl
  | 3, 0 => rfl | 3, 1 => rfl | 3, 2 => rfl | 3, 3 => rfl

/-- A write of a store field at a place of `φ`. -/
theorem keep_set_place {φ : LocMap} {h : Array Slot} {t i : Nat} {f : Fin 4} {w : UInt64}
    (hf : storeField (h[i]!).kind f) (ht : Touch φ i f) :
    Keep φ h t (h.set! i ((h[i]!).set f w)) := by
  intro j _
  by_cases hs : i < h.size
  · rw [set_get hs]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      refine ⟨Or.inl (Slot.set_kind _ _ _), fun g => ?_⟩
      rw [Slot.set_field]
      by_cases hg : g = f
      · subst hg; exact Or.inr ⟨hf, ht⟩
      · simp [hg]
    · rw [ite_eq_right hj]; exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩
  · rw [set_get_out hs]; exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-- The slot that `setGlobal` writes: the symbol's top-level value `w` and the flag `ASSIGNED`. -/
def _root_.Demos.Scheme.Machine.Slot.assign (s : Slot) (w : UInt64) : Slot :=
  ⟨s.kind ||| ASSIGNED, s.a, w, s.c, s.d⟩

theorem Slot.assign_field (s : Slot) (w : UInt64) (g : Fin 4) :
    (s.assign w).field g = if g = 1 then w else s.field g := by
  match g with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem setGlobal_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setGlobal m (ref i) w = { m with heap := m.heap.set! i ((m.heap[i]!).assign w) } := by
  unfold setGlobal; rw [slotAt_ref _ hi, refIdx_ref hi]; rfl

/-- `setGlobal`'s write of a symbol's top-level value, whose field is a place of `φ`. -/
theorem keep_set_assign {φ : LocMap} {h : Array Slot} {t i : Nat} {w : UInt64}
    (hkb : kindByte (h[i]!).kind = K_SYMBOL) (ht : Touch φ i 1) :
    Keep φ h t (h.set! i ((h[i]!).assign w)) := by
  intro j _
  by_cases hs : i < h.size
  · rw [set_get hs]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      refine ⟨Or.inr ⟨hkb, rfl⟩, fun g => ?_⟩
      match g with
      | 0 => exact Or.inl rfl
      | 1 =>
        refine Or.inr ⟨?_, ht⟩
        unfold storeField; rw [hkb]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]
      | 2 => exact Or.inl rfl
      | 3 => exact Or.inl rfl
    · rw [ite_eq_right hj]; exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩
  · rw [set_get_out hs]; exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩

/-! ## Store fields of the kinds -/

theorem storeField_of_kindByte {kind : UInt64} (f : Fin 4)
    (hk : kindByte kind ≠ K_PAIR) (hc : kindByte kind ≠ K_CELL) (hs : kindByte kind ≠ K_SYMBOL)
    (hch : kindByte kind ≠ K_CHUNK) : storeField kind f = false := by
  unfold storeField
  simp [hk, hc, hs, hch]

theorem storeField_symbol_a {kind : UInt64} (hk : kindByte kind = K_SYMBOL) :
    storeField kind 0 = false := by
  unfold storeField; rw [hk]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]

theorem kindByte_symbol (kw : UInt64) (hkw : kw < 65536) :
    kindByte (mkKind K_SYMBOL kw 0) = K_SYMBOL := kindByte_mkKind (by decide) hkw

theorem kwCode_lt (s : Sym) : kwCode s < 65536 := by
  unfold kwCode
  have : ((Demos.Scheme.Semantics.keywords.findIdx? (· == s)).map (· + 1)).getD 0 ≤ 20 := by
    cases h : Demos.Scheme.Semantics.keywords.findIdx? (· == s) with
    | none => simp
    | some i =>
      have := List.findIdx?_eq_some_iff_findIdx_eq.mp h
      have hl : Demos.Scheme.Semantics.keywords.length = 20 := by decide
      simp only [Option.map_some, Option.getD_some]
      omega
  show (UInt64.ofNat _).toNat < 65536
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  omega

theorem SymKind.kindByte {s : Sym} {k : UInt64} (h : SymKind s k) :
    Demos.Scheme.Machine.kindByte k = K_SYMBOL := by
  rcases h with rfl | rfl
  · exact kindByte_symbol _ (kwCode_lt s)
  · rw [kindByte_or_assigned]; exact kindByte_symbol _ (kwCode_lt s)

theorem SymKind.keep {s : Sym} {k k' : UInt64} (h : SymKind s k) (hk : KindKept k k') :
    SymKind s k' := by
  rcases hk with rfl | ⟨_, rfl⟩
  · exact h
  · rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr (or_assigned_or_assigned _)

/-- The chunks of an immutable string or vector hold no store field. -/
theorem storeField_chunkOk_false {sub kind : UInt64} (hk : chunkOk sub false kind)
    (hsub : sub < 256) (f : Fin 4) : storeField kind f = false := by
  have hk' : kind = mkKind K_CHUNK sub 0 := hk
  subst hk'
  unfold storeField
  have hkb : kindByte (mkKind K_CHUNK sub 0) = K_CHUNK :=
    kindByte_mkKind (by decide) (by
      have : sub.toNat < 256 := hsub
      show sub.toNat < 65536; omega)
  rw [hkb]
  have hm : mkKind K_CHUNK sub 0 &&& MUTABLE = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, mkKind_toNat _ _ _ (by decide) (by
      have : sub.toNat < 256 := hsub
      show sub.toNat < 65536; omega) (by decide)]
    have : sub.toNat < 256 := hsub
    show (K_CHUNK.toNat + sub.toNat * 65536 + (0 : UInt64).toNat * 4294967296) &&& 256 = 0
    rw [show K_CHUNK.toNat = 5 from rfl, show (0 : UInt64).toNat = 0 from rfl]
    rw [Nat.and_comm, show (256 : Nat) = 2 ^ 8 from rfl]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : 8 = j
    · subst hj
      simp only [decide_true, Bool.true_and, Nat.zero_testBit]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_false_iff_not]
      omega
    · simp [hj]
  rw [hm]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]

/-! ## Objects and chunks -/

theorem Obj.mono {t t' : Nat} {w : UInt64} {i : Nat} (h : Obj t w i) (ht : t ≤ t') : Obj t' w i :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩

theorem ChunkList.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {ok : UInt64 → Prop}
    (hk : Keep φ h t h') (ht : t ≤ t') :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ChunkList h' t' ok c cs
  | _, [], _ => trivial
  | _, i :: cs, ⟨ho, hkb, hok, hrest⟩ => by
    have hi : Used h t i := ho.used (by rw [hkb]; decide)
    have hkind := hk.kind hi (by rw [hkb]; decide)
    have ha : (h'[i]!).a = (h[i]!).a := hk.field hi 0 (by
      unfold storeField; rw [hkb]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK])
    refine ⟨ho.mono ht, by rw [hkind]; exact hkb, by rw [hkind]; exact hok, ?_⟩
    rw [ha]; exact ChunkList.keep hk ht hrest

theorem ChunkList.below {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ i ∈ cs, i < t ∧ ok (h[i]!).kind
  | _, [], _, _, hi => absurd hi (List.not_mem_nil)
  | _, j :: cs, ⟨ho, _, hok, hrest⟩, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨ho.2.2.1, hok⟩
    · exact ChunkList.below hrest i hi

/-- The chunks of a chain are slots in use. -/
theorem ChunkList.used {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ∀ i ∈ cs, Used h t i
  | _, [], _, _, hi => absurd hi (List.not_mem_nil)
  | _, j :: cs, ⟨ho, hkb, _, hrest⟩, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ho.used (by rw [hkb]; decide)
    · exact ChunkList.used hrest i hi

theorem StrShape.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {m : Bool} {w : UInt64}
    {i n : Nat} {cs : List Nat} (hs : StrShape h t m w i n cs) (hk : Keep φ h t h')
    (ht : t ≤ t') : StrShape h' t' m w i n cs := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have hkb : kindByte (h[i]!).kind = K_STRING := by
    rw [hkind]; unfold flagged; split <;> decide
  have hi : Used h t i := ho.used (by rw [hkb]; decide)
  have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f =>
    storeField_of_kindByte f (by rw [hkb]; decide) (by rw [hkb]; decide) (by rw [hkb]; decide)
      (by rw [hkb]; decide)
  refine ⟨ho.mono ht, by rw [hk.kind hi (by rw [hkb]; decide)]; exact hkind,
    by rw [← ha]; exact hk.field hi 0 (hsf 0),
    hn, hlen, ?_⟩
  have hb : (h'[i]!).b = (h[i]!).b := hk.field hi 1 (hsf 1)
  rw [hb]; exact hcl.keep hk ht

theorem VecShape.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {m : Bool} {w : UInt64}
    {i n : Nat} {cs : List Nat} (hs : VecShape h t m w i n cs) (hk : Keep φ h t h')
    (ht : t ≤ t') : VecShape h' t' m w i n cs := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have hkb : kindByte (h[i]!).kind = K_VECTOR := by
    rw [hkind]; unfold flagged; split <;> decide
  have hi : Used h t i := ho.used (by rw [hkb]; decide)
  have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f =>
    storeField_of_kindByte f (by rw [hkb]; decide) (by rw [hkb]; decide) (by rw [hkb]; decide)
      (by rw [hkb]; decide)
  refine ⟨ho.mono ht, by rw [hk.kind hi (by rw [hkb]; decide)]; exact hkind,
    by rw [← ha]; exact hk.field hi 0 (hsf 0),
    hn, hlen, ?_⟩
  have hb : (h'[i]!).b = (h[i]!).b := hk.field hi 1 (hsf 1)
  rw [hb]; exact hcl.keep hk ht

/-- The payload of immutable chunks keeps its words. -/
theorem payload_keep {φ : LocMap} {h h' : Array Slot} {t : Nat} {sub : UInt64} {c : UInt64}
    {cs : List Nat} (hsub : sub < 256) (hcl : ChunkList h t (chunkOk sub false) c cs)
    (hk : Keep φ h t h') {j : Nat} (hj : j < 3 * cs.length) : payload h' cs j = payload h cs j := by
  unfold payload
  have hmem : cs[j / 3]! ∈ cs := by
    rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
  exact hk.field (hcl.used _ hmem) _ (storeField_chunkOk_false (hcl.below _ hmem).2 hsub _)

theorem SymAt.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64} {i : Nat} {s : Sym}
    (hs : SymAt h t w i s) (hk : Keep φ h t h') (ht : t ≤ t') : SymAt h' t' w i s := by
  obtain ⟨ho, hkind, j, cs, hstr, hbytes⟩ := hs
  have hi : Used h t i := ho.used (by rw [hkind.kindByte]; decide)
  have ha : (h'[i]!).a = (h[i]!).a := hk.field hi 0 (storeField_symbol_a hkind.kindByte)
  refine ⟨ho.mono ht, hkind.keep (hk.kindKept hi), j, cs, by rw [ha]; exact hstr.keep hk ht, ?_⟩
  intro k hk'
  rw [payload_keep (by decide) hstr.2.2.2.2.2 hk hk']
  exact hbytes k hk'

theorem SymObj.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64} {s : Sym}
    (hs : SymObj h t w s) (hk : Keep φ h t h') (ht : t ≤ t') : SymObj h' t' w s :=
  let ⟨i, hi⟩ := hs; ⟨i, hi.keep hk ht⟩

/-- The car and the cdr of a mutable pair are store fields, whatever its count. -/
theorem storeField_pair_mutable (n : UInt64) (f : Fin 4) (hf : f.val < 2) :
    storeField (pairKind true n) f = true := by
  unfold storeField pairKind
  simp only [↓reduceIte]
  rw [kindByte_or_mutable, kindByte_mkKind (by decide) (by decide), or_mutable_and]
  revert hf; revert f; decide

/-- A pair of the program's text holds no store field, whatever its count. -/
theorem storeField_pair_immutable (n : UInt64) (f : Fin 4) :
    storeField (mkKind K_PAIR 0 n) f = false := by
  unfold storeField
  rw [kindByte_mkKind (by decide) (by decide), mkKind_and_mutable (by decide) (by decide)]
  revert f; decide

theorem DatumRep.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hk : Keep φ h t h') (ht : t ≤ t') : DatumRep h' t' w d := by
  induction hd with
  | bool b => exact .bool b
  | int h1 h2 => exact .int h1 h2
  | char hc => exact .char hc
  | nil => exact .nil
  | sym hs => exact .sym (hs.keep hk ht)
  | str hs hb =>
    refine .str (hs.keep hk ht) fun k hk' => ?_
    rw [payload_keep (by decide) hs.2.2.2.2.2 hk hk']
    exact hb k hk'
  | @pair w i n a d ho hkind _ _ iha ihd =>
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have hi : Used h t i := ho.used (by rw [hkb]; decide)
    have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f => by
      rw [hkind]; exact storeField_pair_immutable n f
    refine .pair (ho.mono ht) (by rw [hk.kind hi (by rw [hkb]; decide)]; exact hkind) ?_ ?_
    · rw [show (h'[i]!).a = (h[i]!).a from hk.field hi 0 (hsf 0)]; exact iha
    · rw [show (h'[i]!).b = (h[i]!).b from hk.field hi 1 (hsf 1)]; exact ihd
  | @vec w i cs es hs _ ih =>
    refine .vec (hs.keep hk ht) fun j hj => ?_
    have hj' : j < 3 * cs.length := by have := hs.2.2.2.2.1; omega
    rw [payload_keep (by decide) hs.2.2.2.2.2 hk hj']
    exact ih j hj

theorem ScopeRep.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64} {σ : List Var}
    (hs : ScopeRep h t w σ) (hk : Keep φ h t h') (ht : t ≤ t') : ScopeRep h' t' w σ := by
  induction hs with
  | nil => exact .nil
  | @cons w i s σ ho hkind hsym _ ih =>
    have hk' := hk.kind_eq ho hkind (kindByte_mkKind (by decide) (by decide))
    have hi : Used h t i := ho.used (by rw [hkind]; decide)
    have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f => by rw [hkind]; revert f; decide
    refine .cons (ho.mono ht) hk' ?_ ?_
    · rw [show (h'[i]!).b = (h[i]!).b from hk.field hi 1 (hsf 1)]; exact hsym.keep hk ht
    · rw [show (h'[i]!).a = (h[i]!).a from hk.field hi 0 (hsf 0)]; exact ih

end Demos.Scheme.Refinement

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## Code -/

theorem kindByte_codeKind (sub : UInt64) (hs : sub < 65536) : kindByte (codeKind sub) = K_CODE :=
  kindByte_mkKind (by decide) hs

theorem CodeAt.kind_byte {h : Array Slot} {N : Nat → Prop} {w : UInt64} {i : Nat} {sub : UInt64}
    (hc : CodeAt h N w i sub) (hsub : sub < 65536 := by decide) :
    kindByte (h[i]!).kind = K_CODE := by
  obtain ⟨n, hn⟩ := hc.2.2.2.2; rw [hn]; exact kindByte_mkKind (by decide) hsub

theorem CodeAt.sub_eq {h : Array Slot} {N : Nat → Prop} {w : UInt64} {i : Nat} {sub : UInt64}
    (hc : CodeAt h N w i sub) (hsub : sub < 256 := by decide) :
    subOf (h[i]!).kind = sub := by
  obtain ⟨n, hn⟩ := hc.2.2.2.2; rw [hn]; exact subOf_mkKind (by decide) hsub

/-- The code slots of `N` of `h'` are those of `h`. -/
def CodeSame (h h' : Array Slot) (N : Nat → Prop) : Prop :=
  ∀ i, 1 ≤ i → N i → kindByte (h[i]!).kind = K_CODE → h'[i]! = h[i]!

theorem CodeAt.frame {h h' : Array Slot} {N N' : Nat → Prop} {w : UInt64} {i : Nat}
    {sub : UInt64} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N) (hc : CodeAt h N w i sub)
    (hsub : sub < 65536 := by decide) : CodeAt h' N' w i sub ∧ h'[i]! = h[i]! := by
  have e := hcode i hc.2.1 hc.2.2.1 (hc.kind_byte hsub)
  obtain ⟨n, hn⟩ := hc.2.2.2.2
  exact ⟨⟨hc.1, hc.2.1, hN i hc.2.2.1, hc.2.2.2.1, n, by rw [e]; exact hn⟩, e⟩

/-- Two slots with the same kind word and fields are equal. -/
theorem slot_eq_of {s s' : Slot} (hk : s'.kind = s.kind) (hf : ∀ f, s'.field f = s.field f) :
    s' = s := by
  cases s; cases s'
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  simp only [Demos.Scheme.Machine.Slot.field] at h0 h1 h2 h3
  simp only at hk
  subst hk h0 h1 h2 h3; rfl

/-- `Keep` keeps every code slot of `N` when `N` lies below `t`. -/
theorem Keep.codeSame {φ : LocMap} {h h' : Array Slot} {t : Nat} {N : Nat → Prop}
    (hk : Keep φ h t h') (hN : ∀ i, N i → i < t) : CodeSame h h' N := by
  intro i h1 hn hkb
  have hu : Used h t i := ⟨h1, hN i hn, by rw [hkb]; decide⟩
  exact slot_eq_of (hk.kind hu (by rw [hkb]; decide)) fun f => hk.field hu f
    (storeField_of_kindByte f (by rw [hkb]; decide) (by rw [hkb]; decide) (by rw [hkb]; decide)
      (by rw [hkb]; decide))

mutual

/-- Code survives a change of the arena that keeps its nodes, a larger node set, and a change of
the symbols' bound that keeps the symbols, for constant relations that survive it. -/
theorem CodeRep.frame {h h' : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hK : ∀ i w k, N i → K i w k → K' i w k)
    {σ : List Var} {w : UInt64} {e : Expr} : CodeRep h t N K σ w e →
    CodeRep h' t' N' K' σ w e
  | .const ha hk => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .const ha' (by rw [e]; exact hK _ _ _ ha.2.2.1 hk)
  | .lref ha hn hn24 hx => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .lref ha' (by rw [e]; exact hn) hn24 hx
  | .gref ha hs hx => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .gref ha' (by rw [e]; exact hsym _ _ hs) hx
  | .lset ha hn hn24 hx he => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .lset ha' (by rw [e]; exact hn) hn24 hx
      (by rw [e]; exact CodeRep.frame hN hcode hsym hK he)
  | .gset ha hs hx he => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .gset ha' (by rw [e]; exact hsym _ _ hs) hx
      (by rw [e]; exact CodeRep.frame hN hcode hsym hK he)
  | .ite ha hch => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .ite ha' (by rw [e]; exact ChainRep.frame hN hcode hsym hK hch)
  | .lam ha hn hlen hr hch => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .lam ha' (by rw [e]; exact hn) hlen (by rw [e]; exact hr)
      (by rw [e]; exact ChainRep.frame hN hcode hsym hK hch)
  | .app ha hf hch hlen => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .app ha' (by rw [e]; exact CodeRep.frame hN hcode hsym hK hf)
      (by rw [e]; exact ChainRep.frame hN hcode hsym hK hch) hlen

theorem ChainRep.frame {h h' : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K K' : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i) (hcode : CodeSame h h' N)
    (hsym : ∀ w s, SymObj h t w s → SymObj h' t' w s)
    (hK : ∀ i w k, N i → K i w k → K' i w k)
    {σ : List Var} {w : UInt64} {es : List Expr} : ChainRep h t N K σ w es →
    ChainRep h' t' N' K' σ w es
  | .nil => .nil
  | .cons ha he hes => by
    obtain ⟨ha', e⟩ := ha.frame hN hcode
    exact .cons ha' (by rw [e]; exact CodeRep.frame hN hcode hsym hK he)
      (by rw [e]; exact ChainRep.frame hN hcode hsym hK hes)

end

/-- Code survives a larger node set and a change of the symbols' bound that keeps the symbols. -/
theorem CodeRep.widen {h : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i)
    (hsym : ∀ w s, SymObj h t w s → SymObj h t' w s) {σ : List Var} {w : UInt64} {e : Expr}
    (hc : CodeRep h t N K σ w e) : CodeRep h t' N' K σ w e :=
  hc.frame hN (fun _ _ _ _ => rfl) hsym (fun _ _ _ _ hk => hk)

theorem ChainRep.widen {h : Array Slot} {t t' : Nat} {N N' : Nat → Prop}
    {K : Nat → UInt64 → Const → Prop} (hN : ∀ i, N i → N' i)
    (hsym : ∀ w s, SymObj h t w s → SymObj h t' w s) {σ : List Var} {w : UInt64}
    {es : List Expr} (hc : ChainRep h t N K σ w es) : ChainRep h t' N' K σ w es :=
  hc.frame hN (fun _ _ _ _ => rfl) hsym (fun _ _ _ _ hk => hk)

/-! ## The evaluator's relations -/

theorem kindByte_frame (sub n : UInt64) (hs : sub < 65536) :
    kindByte (mkKind K_FRAME sub n) = K_FRAME := kindByte_mkKind (by decide) hs

theorem FrameAt.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64} {i : Nat}
    {sub n : UInt64} (hf : FrameAt h t w i sub n) (hk : Keep φ h t h') (ht : t ≤ t')
    (hs : sub < 65536) :
    FrameAt h' t' w i sub n ∧ h'[i]! = h[i]! := by
  have hkb : kindByte (h[i]!).kind = K_FRAME := by rw [hf.2]; exact kindByte_frame sub n hs
  have hi : Used h t i := hf.1.used (by rw [hkb]; decide)
  have hkind := hk.kind hi (by rw [hkb]; decide)
  refine ⟨⟨hf.1.mono ht, by rw [hkind]; exact hf.2⟩, slot_eq_of hkind fun f =>
    hk.field hi f ?_⟩
  exact storeField_of_kindByte f (by rw [hkb]; decide) (by rw [hkb]; decide) (by rw [hkb]; decide)
    (by rw [hkb]; decide)

theorem EnvRep.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {w : UInt64} {ρ : Env}
    (hv : EnvRep φ h t w ρ) : EnvRep φ' h' t' w ρ := by
  induction hv with
  | nil => exact .nil
  | @cons w i x l ρ ho hkind hl _ ih =>
    have hi : Used h t i := ho.used (by rw [hkind]; decide)
    refine .cons (ho.mono ht) (hk.kind_eq ho hkind (kindByte_mkKind (by decide) (by decide)))
      (hs _ _ hl) ?_
    rw [show (h'[i]!).b = (h[i]!).b from hk.field hi 1 (by rw [hkind]; decide)]
    exact ih

theorem RunConst.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {i : Nat} {w : UInt64} {k : Const}
    (hc : RunConst φ h t i w k) : RunConst φ' h' t' i w k := by
  cases k with
  | datum d => exact ⟨hc.1, hc.2.keep (hk.mono (fun _ _ e => e) le_rfl) ht⟩
  | lit l => exact hs _ _ hc
  | undefined => exact hc
  | unspecified => exact hc
  | prim p => exact hc

theorem RunCode.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {σ : List Var} {w : UInt64} {e : Expr}
    (hc : RunCode φ h t σ w e) : RunCode φ' h' t' σ w e := by
  obtain ⟨N, hN, hc⟩ := hc
  refine ⟨N, fun i hi => by have := hN i hi; omega,
    hc.frame (fun _ e => e) (hk.codeSame hN) (fun _ _ hsym => ?_) ?_⟩
  · exact hsym.keep (hk.mono (fun _ _ e => e) le_rfl) ht
  · intro i w k _ hk'
    exact RunConst.keep hk hs ht hk'

theorem RunChain.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat}
    (hk : Keep φ' h t h') (hs : φ.Sub φ') (ht : t ≤ t') {σ : List Var} {w : UInt64}
    {es : List Expr} (hc : RunChain φ h t σ w es) : RunChain φ' h' t' σ w es := by
  obtain ⟨N, hN, hc⟩ := hc
  refine ⟨N, fun i hi => by have := hN i hi; omega,
    hc.frame (fun _ e => e) (hk.codeSame hN) (fun _ _ hsym => ?_) ?_⟩
  · exact hsym.keep (hk.mono (fun _ _ e => e) le_rfl) ht
  · intro i w k _ hk'
    exact RunConst.keep hk hs ht hk'

end Demos.Scheme.Refinement

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-- A slot in use that is no symbol and that `φ` does not touch is not touched by `φ'`. -/
theorem Grows.untouched {φ φ' : LocMap} {h : Array Slot} {t : Nat} (hg : Grows φ φ' h t)
    {i : Nat} (hi : Used h t i) (hns : kindByte (h[i]!).kind ≠ K_SYMBOL) {f : Fin 4}
    (hu : ¬ Touch φ i f) : ¬ Touch φ' i f := by
  rintro ⟨l, hl⟩
  have hp : ∀ p, φ' l = some p → p.slot = some i → φ l = some p := by
    intro p hp hs
    cases e : φ l with
    | some q =>
      have := hg.1 l q e
      rw [hp] at this; cases this; rfl
    | none =>
      rcases hg.2 l p hp e i hs with h1 | ⟨h1, _⟩
      · exact absurd hi h1
      · exact absurd h1 hns
  rcases hl with hl | ⟨k, hk, hk'⟩
  · exact hu ⟨l, Or.inl (hp _ hl rfl)⟩
  · exact hu ⟨l, Or.inr ⟨k, hp _ hk rfl, hk'⟩⟩

theorem StrShape.mono_kind {h : Array Slot} {t : Nat} {m : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hs : StrShape h t m w i n cs) : kindByte (h[i]!).kind = K_STRING := by
  rw [hs.2.1]; unfold flagged; split <;> decide

mutual

theorem ValRep.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel}
    (hT : ∀ w pending rest, T φ h t w pending rest → T φ' h' t' w pending rest)
    (hk : Keep φ' h t h') (hg : Grows φ φ' h t) (ht : t ≤ t') {w : UInt64} {v : Val} :
    ValRep φ h t T w v → ValRep φ' h' t' T w v
  | .bool b => .bool b
  | .int h1 h2 => .int h1 h2
  | .char hc => .char hc
  | .sym hs => .sym (hs.keep (hk.mono (fun _ _ e => e) le_rfl) ht)
  | .nil => .nil
  | .unspecified => .unspecified
  | .undefined => .undefined
  | .eof => .eof
  | .pair ho hkind ha hd => by
    exact .pair (ho.mono ht) (hk.kind_eq ho hkind (kindByte_pairKind _ _)) (hg.1 _ _ ha)
      (hg.1 _ _ hd)
  | .vec hs htag hls =>
    .vec (hs.keep (hk.mono (fun _ _ e => e) le_rfl) ht) (hg.1 _ _ htag)
      (fun j hj => hg.1 _ _ (hls j hj))
  | .str hs htag hls =>
    .str (hs.keep (hk.mono (fun _ _ e => e) le_rfl) ht) (hg.1 _ _ htag)
      (fun j hj => hg.1 _ _ (hls j hj))
  | .prim hp htag => .prim hp (hg.1 _ _ htag)
  | @ValRep.closure _ _ _ _ w i tag fs r body last ρ ho hkind htag hc he => by
    have hi : Used h t i := ho.used (by rw [hkind]; decide)
    have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f => by rw [hkind]; revert f; decide
    refine .closure (ho.mono ht) (hk.kind_eq ho hkind (kindByte_mkKind (by decide) (by decide)))
      (hg.1 _ _ htag) ?_ ?_
    · rw [show (h'[i]!).a = (h[i]!).a from hk.field hi 0 (hsf 0)]
      exact hc.keep hk hg.1 ht
    · rw [show (h'[i]!).b = (h[i]!).b from hk.field hi 1 (hsf 1)]
      exact he.keep hk hg.1 ht
  | @ValRep.escape _ _ _ _ w i tag k ho hkind htag hkr => by
    have hi : Used h t i := ho.used (by rw [hkind]; decide)
    have hsf : ∀ f, storeField (h[i]!).kind f = false := fun f => by rw [hkind]; revert f; decide
    refine .escape (ho.mono ht) (hk.kind_eq ho hkind (kindByte_mkKind (by decide) (by decide)))
      (hg.1 _ _ htag) ?_
    rw [show (h'[i]!).a = (h[i]!).a from hk.field hi 0 (hsf 0)]
    exact KontRep.keep hT hk hg ht hkr

theorem ArgList.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel}
    (hT : ∀ w pending rest, T φ h t w pending rest → T φ' h' t' w pending rest)
    (hk : Keep φ' h t h') (hg : Grows φ φ' h t) (ht : t ≤ t') {w : UInt64} {vs : List Val} :
    ArgList φ h t T w vs → ArgList φ' h' t' T w vs
  | .nil => .nil
  | @ArgList.cons _ _ _ _ w i v vs ho hkb hu hv hvs => by
    have hi : Used h t i := ho.used (by rw [hkb]; decide)
    have hns : kindByte (h[i]!).kind ≠ K_SYMBOL := by rw [hkb]; decide
    have hu' : ∀ f, ¬ Touch φ' i f := fun f => hg.untouched hi hns (hu f)
    refine .cons (ho.mono ht) (by rw [hk.kind hi hns]; exact hkb) hu' ?_ ?_
    · rw [show (h'[i]!).a = (h[i]!).a from hk.field_untouched hi 0 (hu' 0)]
      exact ValRep.keep hT hk hg ht hv
    · rw [show (h'[i]!).b = (h[i]!).b from hk.field_untouched hi 1 (hu' 1)]
      exact ArgList.keep hT hk hg ht hvs

theorem KontRep.keep {φ φ' : LocMap} {h h' : Array Slot} {t t' : Nat} {T : TopRel}
    (hT : ∀ w pending rest, T φ h t w pending rest → T φ' h' t' w pending rest)
    (hk : Keep φ' h t h') (hg : Grows φ φ' h t) (ht : t ≤ t') {w : UInt64}
    {k : List Frame} : KontRep φ h t T w k → KontRep φ' h' t' T w k
  | .nil => .nil
  | .fn hf hc hlen he hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .fn hf' (by rw [e]; exact hc.keep hk hg.1 ht) hlen (by rw [e]; exact he.keep hk hg.1 ht)
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | @KontRep.arg _ _ _ _ w i j l f done rest ρ k hf hlen hc he hd hfv hv hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    obtain ⟨hfv', e'⟩ := hfv.keep hk ht (by decide)
    rw [← e] at hfv'
    exact .arg hf' hlen (by rw [e]; exact hc.keep hk hg.1 ht) (by rw [e]; exact he.keep hk hg.1 ht)
      (by rw [e]; exact ArgList.keep hT hk hg ht hd) hfv'
      (by rw [e']; exact ValRep.keep hT hk hg ht hv)
      (by rw [e']; exact KontRep.keep hT hk hg ht hk')
  | .branch hf hc he hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .branch hf' (by rw [e]; exact hc.keep hk hg.1 ht)
      (by rw [e]; exact he.keep hk hg.1 ht) (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .seq hf hc he hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .seq hf' (by rw [e]; exact hc.keep hk hg.1 ht)
      (by rw [e]; exact he.keep hk hg.1 ht) (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .assignL hf hn hn24 hx he hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .assignL hf' (by rw [e]; exact hn) hn24 hx (by rw [e]; exact he.keep hk hg.1 ht)
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .assignG hf hs hx hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .assignG hf' (by rw [e]; exact hs.keep (hk.mono (fun _ _ e => e) le_rfl) ht) hx
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .define hf hs hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .define hf' (by rw [e]; exact hs.keep (hk.mono (fun _ _ e => e) le_rfl) ht)
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .map hf hv hl hd hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .map hf' (by rw [e]; exact ValRep.keep hT hk hg ht hv)
      (by rw [e]; exact ArgList.keep hT hk hg ht hl) (by rw [e]; exact ArgList.keep hT hk hg ht hd)
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .forEach hf hv hl hk' => by
    obtain ⟨hf', e⟩ := hf.keep hk ht (by decide)
    exact .forEach hf' (by rw [e]; exact ValRep.keep hT hk hg ht hv)
      (by rw [e]; exact ArgList.keep hT hk hg ht hl)
      (by rw [e]; exact KontRep.keep hT hk hg ht hk')
  | .top hT' => .top (hT _ _ _ hT')

end

end Demos.Scheme.Refinement
