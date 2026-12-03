module

public import Demos.Scheme.Refinement.StartCode
public import Demos.Scheme.Refinement.PortsSim

@[expose] public section

/-! The start of the evaluation (part R7): `startSpec` proves `StartSpec`.

The map `startMap` places three kinds of locations.  The identity location of each standard
procedure that has a code is the place of its code (`primMap`): the identity locations of distinct
procedures are distinct, and so are their codes (`prim_codes_inj`, a check of the tables).  The
initial top-level location of each spelling that an interned symbol bears is field `b` of the
symbol (`globMap`), which holds the procedure's word that `initState` binds, or `UNBOUND` when the
spelling has no location.  The locations that `prepare` allocates are placed on the places that
`PrepX.alloc` lists, in order, on the slots `F` of `PrepOk`, which have no repeats.  The three kinds
lie apart: the initial locations are below the length of `initState`'s store, the procedures'
identity locations lie outside the range of the top-level locations, and the literals' places lie
on no symbol. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Val State Loc Prim initState primNames primTag unnamedPrims)

namespace Start

/-- `omega` over locations: `omega` does not see through the abbreviation `Loc` of `Nat`. -/
local macro "lomega" : tactic =>
  `(tactic| ((try unfold Demos.Scheme.Semantics.Loc at *) <;> omega))

/-! ## The codes and identity locations of the standard procedures -/

/-- The machine's code of a standard procedure: `primCodeOf` outside the families, and each
family's code. -/
def primCodeAll : Prim → UInt64
  | .strings op => strCode op
  | .ports op => portCode op
  | p => primCodeOf p

theorem prim_code_all {p : Prim} {c : UInt64} (hp : PrimRep p c) : c = primCodeAll p := by
  cases p with
  | strings op => exact (PrimRep.str_code hp).1
  | ports op => exact (PrimRep.ports hp).1
  | flonum op => exact nomatch op
  | _ => exact (PrimRep.code hp rfl).1

/-- The standard procedures that have codes: those of `primNames` and those without names. -/
def codedPrims : List Prim := primNames.map Prod.snd ++ unnamedCodes.map Prod.fst

theorem prim_mem_coded {p : Prim} {c : UInt64} (hp : PrimRep p c) : p ∈ codedPrims := by
  rcases hp with ⟨n, hn, -⟩ | hu
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(n, p), hn, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(p, c), hu, rfl⟩)

/-- Distinct standard procedures have distinct codes. -/
theorem prim_codes_inj : codedPrims.all (fun p => codedPrims.all fun q =>
    primCodeAll p != primCodeAll q || p == q) = true := by
  decide +kernel

theorem prim_inj_code {p q : Prim} {c : UInt64} (hp : PrimRep p c) (hq : PrimRep q c) :
    p = q := by
  have := List.all_eq_true.mp
    (List.all_eq_true.mp prim_codes_inj p (prim_mem_coded hp)) q (prim_mem_coded hq)
  rw [← prim_code_all hp, ← prim_code_all hq] at this
  simpa using this

/-- The identity location of a standard procedure that has a code: the position of its first name
in `primNames`, or its position among the procedures without names after twice the names. -/
theorem prim_tag {p : Prim} {c : UInt64} (hp : PrimRep p c) :
    (∃ i, ∃ hi : i < primNames.length, primTag p = i ∧ primNames[i].2 = p) ∨
      (∃ j, ∃ hj : j < unnamedPrims.length,
        primTag p = 2 * primNames.length + j ∧ unnamedPrims[j] = p) := by
  rcases hp with ⟨n, hn, -⟩ | hu
  · left
    cases hf : primNames.findIdx? (·.2 == p) with
    | none =>
      exfalso
      have := List.findIdx?_eq_none_iff.mp hf (n, p) hn
      simp at this
    | some i =>
      obtain ⟨hi, hp', -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      refine ⟨i, hi, by unfold primTag; rw [hf], by simpa using hp'⟩
  · right
    have hnone : primNames.findIdx? (·.2 == p) = none := by
      refine List.findIdx?_eq_none_iff.mpr fun e he => ?_
      have := List.all_eq_true.mp (List.all_eq_true.mp prim_names_named e he) _ hu
      simpa using this
    have hmem : p ∈ unnamedPrims := by
      simp only [unnamedCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu
      rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [unnamedPrims]
    cases hf : unnamedPrims.findIdx? (· == p) with
    | none =>
      exfalso
      have := List.findIdx?_eq_none_iff.mp hf p hmem
      simp at this
    | some j =>
      obtain ⟨hj, hp', -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      refine ⟨j, hj, by unfold primTag; rw [hnone, hf]; simp, by simpa using hp'⟩

/-- Distinct standard procedures that have codes have distinct identity locations. -/
theorem prim_inj_tag {p q : Prim} {c c' : UInt64} (hp : PrimRep p c) (hq : PrimRep q c')
    (e : primTag p = primTag q) : p = q := by
  rcases prim_tag hp with ⟨i, hi, ep, hpi⟩ | ⟨j, hj, ep, hpj⟩ <;>
    rcases prim_tag hq with ⟨i', hi', eq', hqi⟩ | ⟨j', hj', eq', hqj⟩
  · rw [ep, eq'] at e; subst e; rw [← hpi, ← hqi]
  · rw [ep, eq'] at e; lomega
  · rw [ep, eq'] at e; lomega
  · rw [ep, eq'] at e
    have : j = j' := by lomega
    subst this; rw [← hpj, ← hqj]

theorem initState_length :
    initState.store.length = 2 * primNames.length + unnamedPrims.length := by
  simp [initState]; omega

/-- The identity location of a standard procedure lies in the initial store and outside the
range of the top-level locations. -/
theorem prim_tag_range {p : Prim} {c : UInt64} (hp : PrimRep p c) :
    primTag p < initState.store.length ∧
      (primTag p < primNames.length ∨ 2 * primNames.length ≤ primTag p) := by
  rw [initState_length]
  have hu3 : unnamedPrims.length = 3 := rfl
  rcases prim_tag hp with ⟨i, hi, ep, -⟩ | ⟨j, hj, ep, -⟩ <;> rw [ep] <;> lomega

/-- The initial top-level locations lie after the identity locations of the named procedures and
before twice their number. -/
theorem init_global_range {x : Sym} {l : Loc} (hg : initState.global x = some l) :
    primNames.length ≤ l ∧ l < 2 * primNames.length := by
  obtain ⟨y, hy⟩ := lookup_mem hg
  simp only [initState, List.mem_map, Prod.mk.injEq] at hy
  obtain ⟨⟨i, e⟩, hie, -, rfl⟩ := hy
  have := (List.of_mem_zip hie).1
  rw [List.mem_range] at this
  lomega

/-- The initial top-level value word of a spelling that has a top-level location: the word of the
procedure that the location holds. -/
theorem init_global_word {x : Sym} {l : Loc} (hg : initState.global x = some l) :
    ∃ p c, initState.read l = .proc (primTag p) (.prim p) ∧ PrimRep p c ∧
      initWord x = mkPrim c := by
  obtain ⟨h1, h2⟩ := StrSym.valueOf_spec x
  have hr : 64 ≤ (codeOfName x).getD 0 ∧ (codeOfName x).getD 0 < 1000 := by
    by_contra hn; rw [h2 hn] at hg; cases hg
  obtain ⟨l', p, hg', hrd, hp⟩ := h1 hr
  rw [hg] at hg'; cases hg'
  refine ⟨p, _, hrd, hp, ?_⟩
  unfold initWord
  cases hc : codeOfName x with
  | none => rw [hc] at hr; exact absurd hr.1 (by decide)
  | some c =>
    rw [hc] at hr
    simp only [Option.getD_some] at hr
    show (if 64 ≤ c ∧ c < 1000 then mkPrim c else UNBOUND) = mkPrim c
    rw [ite_eq_left hr]

/-- The initial top-level value word of a spelling without a top-level location. -/
theorem init_global_none {x : Sym} (hg : initState.global x = none) : initWord x = UNBOUND := by
  obtain ⟨h1, -⟩ := StrSym.valueOf_spec x
  unfold initWord
  cases hc : codeOfName x with
  | none => rfl
  | some c =>
    have hn : ¬ (64 ≤ c ∧ c < 1000) := by
      intro hr
      obtain ⟨l, -, hg', -⟩ := h1 (by rw [hc]; exact hr)
      rw [hg] at hg'; cases hg'
    simp only [hn, ite_false]

/-! ## The map -/

open Classical in
/-- The identity location of each standard procedure that has a code is the place of its code. -/
noncomputable def primMap (l : Loc) : Option Place :=
  if hl : ∃ c p, PrimRep p c ∧ primTag p = l then some (.prim hl.choose) else none

open Classical in
/-- The initial top-level location of a spelling that the interned symbol at slot `j` bears is
field `b` of the symbol. -/
noncomputable def globMap (h : Array Slot) (t : Nat) (l : Loc) : Option Place :=
  if hl : ∃ j x, initState.global x = some l ∧ SymAt h t (ref j) j x then
    some (.field hl.choose 1) else none

/-- The map at the start of the evaluation: the identity locations of the standard procedures and
the initial top-level locations below the length of `initState`'s store, and the places `P` of
the locations that `prepare` allocates after it. -/
noncomputable def startMap (h : Array Slot) (t : Nat) (P : List Place) (l : Loc) : Option Place :=
  if l < initState.store.length then (primMap l).or (globMap h t l)
  else P[l - initState.store.length]?

theorem primMap_some {l : Loc} {p : Place} (hl : primMap l = some p) :
    ∃ c q, p = .prim c ∧ PrimRep q c ∧ primTag q = l := by
  unfold primMap at hl
  split at hl
  · rename_i hex
    cases hl
    obtain ⟨q, hq, e⟩ := hex.choose_spec
    exact ⟨_, q, rfl, hq, e⟩
  · cases hl

theorem primMap_tag {p : Prim} {c : UInt64} (hp : PrimRep p c) :
    primMap (primTag p) = some (.prim c) := by
  have hex : ∃ c p', PrimRep p' c ∧ primTag p' = primTag p := ⟨c, p, hp, rfl⟩
  unfold primMap
  rw [dite_eq_left hex]
  obtain ⟨q, hq, e⟩ := hex.choose_spec
  rw [prim_inj_tag hq hp e] at hq
  rw [PrimRep.unique hq hp]

theorem primMap_global {x : Sym} {l : Loc} (hg : initState.global x = some l) :
    primMap l = none := by
  cases hm : primMap l with
  | none => rfl
  | some p =>
    obtain ⟨c, q, -, hq, rfl⟩ := primMap_some hm
    have h1 := (prim_tag_range hq).2
    have h2 := init_global_range hg
    lomega

theorem globMap_some {h : Array Slot} {t : Nat} {l : Loc} {p : Place}
    (hl : globMap h t l = some p) :
    ∃ j x, p = .field j 1 ∧ initState.global x = some l ∧ SymAt h t (ref j) j x := by
  unfold globMap at hl
  split at hl
  · rename_i hex
    cases hl
    obtain ⟨x, hg, hs⟩ := hex.choose_spec
    exact ⟨_, x, rfl, hg, hs⟩
  · cases hl

theorem globMap_sym {h : Array Slot} {t : Nat} (hsu : SymsUnique h t) {x : Sym} {l : Loc}
    {j : Nat} (hg : initState.global x = some l) (hs : SymAt h t (ref j) j x) :
    globMap h t l = some (.field j 1) := by
  have hex : ∃ j x, initState.global x = some l ∧ SymAt h t (ref j) j x := ⟨j, x, hg, hs⟩
  unfold globMap
  rw [dite_eq_left hex]
  obtain ⟨x', hg', hs'⟩ := hex.choose_spec
  have e : x' = x := StrSym.init_global_inj hg' hg
  subst e
  rw [hsu _ _ _ hs' hs]

/-- Two symbols at one slot bear one spelling. -/
theorem sym_spelling {h : Array Slot} {t : Nat} {j : Nat} {x y : Sym}
    (hx : SymAt h t (ref j) j x) (hy : SymAt h t (ref j) j y) : x = y :=
  SymObj.unique ⟨j, hx⟩ ⟨j, hy⟩

theorem sym_kindByte {h : Array Slot} {t : Nat} {w : UInt64} {j : Nat} {x : Sym}
    (hs : SymAt h t w j x) : kindByte (h[j]!).kind = K_SYMBOL := hs.2.1.kindByte

/-- A place of a literal is no place of the initial map. -/
theorem lit_ne_init {h : Array Slot} {t : Nat} {X : List Nat} {p : Place} (hp : PlaceIn h t X p)
    (hk : PlaceKind h p) {l : Loc} (hl : ((primMap l).or (globMap h t l)) = some p) : False := by
  rcases Option.or_eq_some_iff.mp hl with hm | ⟨-, hm⟩
  · obtain ⟨c, q, rfl, -, -⟩ := primMap_some hm
    rcases hp with ⟨j, ej, -⟩ | ⟨i, e, -⟩
    · cases ej
    · cases e
  · obtain ⟨j, x, rfl, -, hs⟩ := globMap_some hm
    exact hk.2 (sym_kindByte hs)

/-! ## The start of the evaluation -/

theorem startMap_lit {h : Array Slot} {t : Nat} {P : List Place} {l : Loc} {p : Place}
    (hl : ¬ l < initState.store.length) (e : startMap h t P l = some p) :
    P[l - initState.store.length]? = some p := by
  unfold startMap at e; rwa [ite_eq_right hl] at e

theorem startMap_init {h : Array Slot} {t : Nat} {P : List Place} {l : Loc}
    (hl : l < initState.store.length) : startMap h t P l = (primMap l).or (globMap h t l) := by
  unfold startMap; rw [ite_eq_left hl]

/-- The map of the start is a map of `MapOk`. -/
theorem startMap_ok {h : Array Slot} {t : Nat} {F : List Nat} {P : List Place}
    (hP : PlacesOk h t F P) (hF : F.Nodup) :
    MapOk (startMap h t P) h t := by
  have hlit : ∀ {l p}, ¬ l < initState.store.length → startMap h t P l = some p →
      PlaceIn h t F p ∧ PlaceKind h p := fun hl e =>
    hP.mem _ (List.mem_of_getElem? (startMap_lit hl e))
  refine ⟨fun l l' p e e' => ?_, fun l p i e hi => ?_, fun l l' i f k e e2 => ?_,
    fun p c hp => ?_⟩
  · by_cases hl : l < initState.store.length <;> by_cases hl' : l' < initState.store.length
    · rw [startMap_init hl] at e; rw [startMap_init hl'] at e'
      rcases Option.or_eq_some_iff.mp e with hm | ⟨-, hm⟩ <;>
        rcases Option.or_eq_some_iff.mp e' with hm' | ⟨-, hm'⟩
      · obtain ⟨c, q, rfl, hq, rfl⟩ := primMap_some hm
        obtain ⟨c', q', e2, hq', rfl⟩ := primMap_some hm'
        cases e2
        rw [prim_inj_code hq hq']
      · obtain ⟨c, q, rfl, -, -⟩ := primMap_some hm
        obtain ⟨j, x, e2, -, -⟩ := globMap_some hm'
        cases e2
      · obtain ⟨j, x, rfl, -, -⟩ := globMap_some hm
        obtain ⟨c, q, e2, -, -⟩ := primMap_some hm'
        cases e2
      · obtain ⟨j, x, rfl, hg, hs⟩ := globMap_some hm
        obtain ⟨j', x', e2, hg', hs'⟩ := globMap_some hm'
        cases e2
        rw [sym_spelling hs hs', hg'] at hg
        exact (Option.some.inj hg).symm
    · rw [startMap_init hl] at e
      obtain ⟨h1, h2⟩ := hlit hl' e'
      exact (lit_ne_init h1 h2 e).elim
    · rw [startMap_init hl'] at e'
      obtain ⟨h1, h2⟩ := hlit hl e
      exact (lit_ne_init h1 h2 e').elim
    · have g := startMap_lit hl e
      have g' := startMap_lit hl' e'
      obtain ⟨a, ga⟩ := List.getElem?_eq_some_iff.mp g
      obtain ⟨a', ga'⟩ := List.getElem?_eq_some_iff.mp g'
      have := (hP.nodup hF).getElem_inj_iff.mp (ga.trans ga'.symm)
      lomega
  · by_cases hl : l < initState.store.length
    · rw [startMap_init hl] at e
      rcases Option.or_eq_some_iff.mp e with hm | ⟨-, hm⟩
      · obtain ⟨c, q, rfl, -, -⟩ := primMap_some hm
        cases hi
      · obtain ⟨j, x, rfl, -, hs⟩ := globMap_some hm
        cases hi
        exact SymAt.used hs
    · rcases (hlit hl e).1 with ⟨j, ej, -, hu, -⟩ | ⟨j, rfl, hu, -⟩
      · rw [hi] at ej; cases ej; exact hu
      · cases hi; exact hu
  · by_cases hl' : l' < initState.store.length
    · rw [startMap_init hl'] at e2
      rcases Option.or_eq_some_iff.mp e2 with hm | ⟨-, hm⟩
      · obtain ⟨c, q, e3, -, -⟩ := primMap_some hm
        cases e3
      · obtain ⟨j, x, e3, -, -⟩ := globMap_some hm
        cases e3
    · have hkb : (h[i]!).kind = byteChunk := (hlit hl' e2).2
      by_cases hl : l < initState.store.length
      · rw [startMap_init hl] at e
        rcases Option.or_eq_some_iff.mp e with hm | ⟨-, hm⟩
        · obtain ⟨c, q, e3, -, -⟩ := primMap_some hm
          cases e3
        · obtain ⟨j, x, e3, -, hs⟩ := globMap_some hm
          cases e3
          have := sym_kindByte hs
          rw [hkb, byteChunk_kindByte] at this
          exact absurd this (by decide)
      · exact (hlit hl e).2.1 hkb
  · rw [startMap_init (prim_tag_range hp).1, primMap_tag hp]; rfl

theorem global_append (s : State) (V : List Val) (x : Sym) :
    ({ s with store := s.store ++ V } : State).global x = s.global x := rfl

theorem read_append (s : State) (V : List Val) {l : Loc} (hl : l < s.store.length) :
    ({ s with store := s.store ++ V } : State).read l = s.read l :=
  State.read_prefix (List.prefix_append _ _) hl

theorem store_append_length (s : State) (V : List Val) :
    ({ s with store := s.store ++ V } : State).store.length = s.store.length + V.length := by
  simp

/-- The map places the locations from the length of `initState`'s store on `P`. -/
theorem startMap_maps (h : Array Slot) (t : Nat) (P : List Place) :
    MapsFrom (startMap h t P) initState.store.length P := fun k _ => by
  unfold startMap
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-- The store after `prepare`, which appends the values `V` to `initState`'s store: the identity
locations of the standard procedures, the initial top-level locations of the interned symbols'
spellings, whose fields `b` hold the procedures' words, and the allocated locations on `P`. -/
theorem startMap_store {h : Array Slot} {t : Nat} {P : List Place} {V : List Val}
    (hrs : ReadSyms h t) (lV : V.length = P.length)
    (hvals : PlacesVal (startMap h t P) h t TopR P V) :
    StoreRep (startMap h t P) h t TopR { initState with store := initState.store ++ V } := by
  have hlen := store_append_length initState V
  intro l p e
  by_cases hl : l < initState.store.length
  · refine ⟨by rw [hlen]; lomega, ?_⟩
    rw [read_append initState V hl]
    rw [startMap_init hl] at e
    rcases Option.or_eq_some_iff.mp e with hm | ⟨-, hm⟩
    · obtain ⟨c, q, rfl, -, -⟩ := primMap_some hm
      trivial
    · obtain ⟨j, x, rfl, hg, hs⟩ := globMap_some hm
      obtain ⟨p, c, hrd, hp, hw⟩ := init_global_word hg
      obtain ⟨x', hs', -, hb, -⟩ := hrs j hs.1.2.1 hs.1.2.2.1 (sym_kindByte hs)
      rw [sym_spelling hs' hs] at hb
      show ValRep _ _ _ _ (h[j]!).b _
      rw [hb, hw, hrd]
      exact .prim hp (by rw [startMap_init (prim_tag_range hp).1, primMap_tag hp]; rfl)
  · have g := startMap_lit hl e
    have hk : l - initState.store.length < P.length := by
      by_contra hn; rw [List.getElem?_eq_none (by lomega)] at g; cases g
    refine ⟨by rw [hlen, lV]; lomega, ?_⟩
    have hv : V[l - initState.store.length]? =
        some (({ initState with store := initState.store ++ V } : State).read l) := by
      unfold State.read
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by lomega), List.getElem?_eq_getElem (by lomega)]
      rfl
    exact hvals _ p _ g hv

/-- The top-level environment after `prepare`, which is `initState`'s: a symbol whose spelling has
no initial location holds `UNBOUND` and no place, and field `b` of any other symbol is the place of
its spelling's location. -/
theorem startMap_globals {h : Array Slot} {t : Nat} {F : List Nat} {P : List Place}
    (V : List Val) (hsu : SymsUnique h t) (hrs : ReadSyms h t) (hP : PlacesOk h t F P) :
    GlobalsRep (startMap h t P) h t { initState with store := initState.store ++ V } := by
  intro i x hs
  rw [global_append]
  cases hg : initState.global x with
  | none =>
    left
    obtain ⟨x', hs', -, hb, -⟩ := hrs i hs.1.2.1 hs.1.2.2.1 (sym_kindByte hs)
    rw [sym_spelling hs' hs] at hb
    refine ⟨by rw [hb, init_global_none hg], rfl, fun l e => ?_⟩
    by_cases hl : l < initState.store.length
    · rw [startMap_init hl] at e
      rcases Option.or_eq_some_iff.mp e with hm | ⟨-, hm⟩
      · obtain ⟨c, q, e3, -, -⟩ := primMap_some hm
        cases e3
      · obtain ⟨j, y, e3, hg', hs''⟩ := globMap_some hm
        cases e3
        rw [sym_spelling hs'' hs, hg] at hg'
        cases hg'
    · exact (hP.mem _ (List.mem_of_getElem? (startMap_lit hl e))).2.2 (sym_kindByte hs)
  | some l =>
    right
    have hl : l < initState.store.length := by
      have := init_global_range hg; rw [initState_length]; lomega
    refine ⟨l, rfl, ?_⟩
    rw [startMap_init hl, primMap_global hg, globMap_sym hsu hg hs]
    rfl

/-- A spelling without a symbol keeps its initial location, which has no place, with its initial
content. -/
theorem startMap_fresh {h : Array Slot} {t : Nat} {P : List Place} (V : List Val) :
    FreshGlobals (startMap h t P) h t { initState with store := initState.store ++ V } := by
  intro x hx
  rw [global_append]
  refine ⟨rfl, fun l hg => ?_⟩
  have hl : l < initState.store.length := by
    have := init_global_range hg; rw [initState_length]; lomega
  refine ⟨?_, read_append initState V hl⟩
  rw [startMap_init hl, primMap_global hg]
  cases hm : globMap h t l with
  | none => rfl
  | some p =>
    obtain ⟨j, y, -, hg', hs⟩ := globMap_some hm
    rw [StrSym.init_global_inj hg' hg] at hs
    exact (hx j hs).elim

/-- Every spelling keeps its initial location with its initial content. -/
theorem start_unassigned (h : Array Slot) (t : Nat) (V : List Val) :
    Unassigned h t { initState with store := initState.store ++ V } := by
  intro i x _ _
  rw [global_append]
  refine ⟨rfl, fun l hg => read_append initState V ?_⟩
  have := init_global_range hg; rw [initState_length]; lomega

end Start

/-- The start of the evaluation (part R7): at the end of the preparation, the map `startMap`
represents the prepared program and the state of `prepare ds initState`. -/
theorem startSpec : StartSpec := by
  intro m ds F hok hasc
  obtain ⟨P, okP, runP⟩ := Start.PrepX.alloc hok.prep hasc
  obtain ⟨V, eV, lV, rV⟩ := runP (fun c hc => absurd hc List.not_mem_nil) initState
  obtain ⟨hrep, hvals⟩ := rV _ TopR (Start.startMap_maps _ _ P)
  refine ⟨Start.startMap m.heap m.top.toNat P, hrep, ?_⟩
  rw [eV]
  exact ⟨hok.inv, hok.live, Start.startMap_ok okP hok.nodup,
    Start.startMap_store hok.symsOk lV hvals, Start.startMap_globals V hok.syms hok.symsOk okP,
    hok.syms, fun i h1 h2 hk => by
      obtain ⟨x, hs, -, -, ha⟩ := hok.symsOk i h1 h2 hk
      exact ⟨x, hs, ha⟩,
    hok.chain, Start.startMap_fresh V, hok.links, Start.start_unassigned _ _ V⟩

end Demos.Scheme.Refinement
