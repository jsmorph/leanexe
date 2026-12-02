module

public import Demos.Scheme.Refinement.EvalSpec
public import Demos.Scheme.Refinement.ExpandBase

@[expose] public section

/-! The first rule of part R3: a constant (§4.1.2, §7.2's `K`) returns its value in one step of
the machine, which reads the constant node's field `a`: an atom, the object of a literal through
its place, `<undefined>`, the unspecified value, or a standard procedure, whose identity is the
place of its code.

The chain of interned symbols survives `Keep` and fresh slots that are no symbols
(`SymChain.keep`).  A spelling without a symbol keeps its initial top-level location when the
symbols stay, the other spellings keep their locations, and the locations in use without places
keep their contents and gain none (`FreshGlobals.step`); such a location lies in the store, since
every location of the initial top-level environment holds a value. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- Every two names of one standard procedure have one code in the machine's table. -/
theorem prim_codes_agree : Demos.Scheme.Semantics.primNames.all (fun e =>
    Demos.Scheme.Semantics.primNames.all fun e' =>
      e.2 != e'.2 || codeOfName e.1 == codeOfName e'.1) = true := by decide +kernel

/-- No name of `primNames` names a procedure without a name. -/
theorem prim_names_named : Demos.Scheme.Semantics.primNames.all (fun e =>
    unnamedCodes.all fun u => e.2 != u.1) = true := by decide +kernel

theorem PrimRep.unique {p : Prim} {c c' : UInt64} (h : PrimRep p c) (h' : PrimRep p c') :
    c = c' := by
  have hnamed : ∀ n d, (n, p) ∈ Demos.Scheme.Semantics.primNames → (p, d) ∉ unnamedCodes := by
    intro n d hn hu
    have := List.all_eq_true.mp (List.all_eq_true.mp prim_names_named _ hn) _ hu
    simp at this
  rcases h with ⟨n, hn, hc, _⟩ | hu <;> rcases h' with ⟨n', hn', hc', _⟩ | hu'
  · have := List.all_eq_true.mp (List.all_eq_true.mp prim_codes_agree _ hn) _ hn'
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
    rw [hc, hc'] at this
    exact Option.some.inj this
  · exact absurd hu' (hnamed n c' hn)
  · exact absurd hu (hnamed n' c hn')
  · simp only [unnamedCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu hu'
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hu' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1

theorem step_EVAL (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hm : m.mode = EVAL) : step names src m = evalStep m := by
  unfold step; simp [hm, EVAL]

/-- The value of an atom of the program's text. -/
theorem DatumRep.atom_val {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {d : Datum} (hd : DatumRep h t w d) (hc : d.compound = false) (s : State) :
    ValRep φ h t T w (s.ofDatum false d).1 := by
  cases hd with
  | bool b => exact .bool b
  | int h1 h2 => exact .int h1 h2
  | char hlt => exact .char hlt
  | nil => exact .nil
  | sym hs => exact .sym hs
  | str _ _ => simp [Datum.compound] at hc
  | pair _ _ _ _ => simp [Datum.compound] at hc
  | vec _ _ => simp [Datum.compound] at hc

theorem DatumRep.atom_state {h : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hd : DatumRep h t w d) (hc : d.compound = false) (s : State) :
    (s.ofDatum false d).2 = s := by
  cases hd <;> first | rfl | simp [Datum.compound] at hc

/-- The machine after a step that sets the value register and the mode alone keeps the
invariants of evaluation. -/
theorem EvalOk.of_regs {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (he : EvalOk φ T m s)
    (v mode : UInt64) : EvalOk φ T { m with val := v, mode := mode } s :=
  ⟨he.inv.of_eq rfl rfl rfl rfl rfl rfl rfl, he.live, he.map, he.store, he.globals, he.syms,
    he.symsWf, he.chain, he.fresh, he.links⟩

/-- A step that returns a value without touching the arena. -/
theorem stepEnd_ret {pc : Prim → List Val → State → Nat}
    {T : TopRel} {φ : LocMap} {m : Machine} {c : Config} {w : UInt64} {v : Val}
    {k : List Frame} {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k)
    (he : EvalOk φ T m s) (hv : ValRep φ m.heap m.top.toNat T w v) :
    StepEnd pc T φ m (returnVal m w) c (.ret v k s) :=
  ⟨φ, Grows.refl φ m.heap m.top.toNat, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨⟨rfl, hv, hk, he.of_regs _ _⟩, by show m.top.toNat ≤ _; omega⟩⟩

/-- The value of a constant (§7.2's `K`), as the reference's rule returns it. -/
def constVal (s : State) : Const → Val × State
  | .datum d => s.ofDatum false d
  | .lit l => (s.read l, s)
  | .undefined => (.undefined, s)
  | .unspecified => (.unspecified, s)
  | .prim p => (Demos.Scheme.Semantics.primVal p, s)

theorem step_const (c : Const) (ρ : Env) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum (.eval (.const c) ρ k s) =
      .ret (constVal s c).1 k (constVal s c).2 := by
  cases c <;> rfl

/-- A constant returns its value (§4.1.2). -/
theorem eval_const (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {c : Const} {ρ : Env} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.eval (.const c) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.const c) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.const c) ρ k s)) := by
  obtain ⟨hmode, ⟨lo, hi, _, hhi, hcode⟩, _, hk, he⟩ := hc
  cases hcode with
  | @const _ _ i _ hat hK =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_CONST := by
      exact hat.sub_eq
    have hstep : evalStep m = returnVal m (m.heap[i]!).a := by
      unfold evalStep; simp only [hslot, hsub]; simp
    refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep, step_const]
    have hs' : (constVal s c).2 = s := by
      cases c with
      | datum d => exact hK.2.atom_state hK.1 s
      | _ => rfl
    rw [hs']
    refine stepEnd_ret hk he ?_
    cases c with
    | datum d => exact hK.2.atom_val hK.1 s
    | lit l => exact (he.store l _ hK).2
    | undefined => rw [show (m.heap[i]!).a = UNDEF from hK]; exact .undefined
    | unspecified => rw [show (m.heap[i]!).a = UNSPEC from hK]; exact .unspecified
    | prim p =>
      obtain ⟨c, hp, hw⟩ := hK
      rw [hw]
      exact .prim hp (he.map.prims p c hp)

/-! ## The chain of symbols and the spellings without symbols -/

theorem storeField_symbol_c {kind : UInt64} (hk : kindByte kind = K_SYMBOL) :
    storeField kind 2 = false := by
  unfold storeField; rw [hk]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK]

theorem SymList.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hk : Keep φ h t h')
    (ht : t ≤ t') : ∀ (is : List Nat) {w : UInt64}, SymList h t w is → SymList h' t' w is
  | [], _, hl => hl
  | i :: is, _, ⟨ho, hkb, hl⟩ => by
    have hi := ho.2.2.1
    have hc : (h'[i]!).c = (h[i]!).c := hk.field hi 2 (storeField_symbol_c hkb)
    exact ⟨ho.mono ht, by rw [hk.kind hi]; exact hkb, by rw [hc]; exact SymList.keep hk ht is hl⟩

/-- The chain of symbols survives `Keep` and fresh slots that are no symbols. -/
theorem SymChain.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} {w : UInt64}
    (hc : SymChain h t w) (hk : Keep φ h t h') (ht : t ≤ t')
    (hnew : ∀ i, t ≤ i → i < t' → kindByte (h'[i]!).kind ≠ K_SYMBOL) : SymChain h' t' w := by
  obtain ⟨is, hl, hnd, hall⟩ := hc
  refine ⟨is, SymList.keep hk ht is hl, hnd, fun i h1 h2 hkb => ?_⟩
  by_cases hi : i < t
  · exact hall i h1 hi (by rw [← hk.kind hi]; exact hkb)
  · exact absurd hkb (hnew i (by omega) h2)

/-- The value is not `<undefined>`. -/
def defined : Val → Bool
  | .undefined => false
  | _ => true

/-- Every location of the initial top-level environment holds a value. -/
theorem initState_globals_defined : Demos.Scheme.Semantics.initState.globals.all (fun e =>
    defined (Demos.Scheme.Semantics.initState.read e.2)) = true := by decide +kernel

theorem lookup_mem {L : List (Sym × Loc)} {x : Sym} {l : Loc} (h : L.lookup x = some l) :
    ∃ y, (y, l) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons e L ih =>
    obtain ⟨k, v⟩ := e
    unfold List.lookup at h
    split at h
    · cases h; exact ⟨k, by simp⟩
    · obtain ⟨y, hy⟩ := ih h; exact ⟨y, by simp [hy]⟩

/-- A location of the initial top-level environment whose content is the initial one is in use. -/
theorem init_global_lt {s : State} {x : Sym} {l : Nat}
    (hg : Demos.Scheme.Semantics.initState.global x = some l)
    (hr : s.read l = Demos.Scheme.Semantics.initState.read l) : l < s.store.length := by
  obtain ⟨y, hy⟩ := lookup_mem hg
  have h1 : defined (Demos.Scheme.Semantics.initState.read l) = true :=
    List.all_eq_true.mp initState_globals_defined (y, l) hy
  by_contra hn
  have hu : s.read l = .undefined := by
    unfold State.read
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show s.store.length ≤ l by omega)]; rfl
  rw [← hr, hu] at h1
  exact absurd h1 (by decide)

theorem FreshGlobals.lt {φ : LocMap} {h : Array Slot} {t : Nat} {s : State}
    (hf : FreshGlobals φ h t s) {x : Sym} (hx : ∀ i, ¬ SymAt h t (ref i) i x) {l : Nat}
    (hl : s.global x = some l) : l < s.store.length := by
  obtain ⟨hg, hr⟩ := hf x hx
  exact init_global_lt (hg ▸ hl) (hr l hl).2

/-- The spellings without symbols keep their initial locations when the symbols stay, the other
spellings' locations are those before, and the locations in use without places keep their contents
and gain no places. -/
theorem FreshGlobals.step {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hf : FreshGlobals φ h t s) (hk : Keep ψ h t h') (ht : t ≤ t')
    (hglob : ∀ x, (∀ i, ¬ SymAt h t (ref i) i x) → s'.global x = s.global x)
    (hloc : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none ∧ s'.read l = s.read l) :
    FreshGlobals φ' h' t' s' := by
  intro x hx
  have hx0 : ∀ i, ¬ SymAt h t (ref i) i x := fun i hi => hx i (hi.keep hk ht)
  obtain ⟨hg, hr⟩ := hf x hx0
  rw [hglob x hx0]
  refine ⟨hg, fun l hl => ?_⟩
  obtain ⟨hn, hrd⟩ := hr l hl
  obtain ⟨hn', hrd'⟩ := hloc l (hf.lt hx0 hl) hn
  exact ⟨hn', hrd'.trans hrd⟩

theorem State.read_prefix {s s' : State} (hpre : s.store <+: s'.store) {l : Nat}
    (hl : l < s.store.length) : s'.read l = s.read l := by
  obtain ⟨extra, hex⟩ := hpre
  unfold State.read; rw [← hex]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- The spellings without symbols after allocations that extend the store and add places only to
new locations. -/
theorem FreshGlobals.grow {φ φ' ψ : LocMap} {h h' : Array Slot} {t t' : Nat} {s s' : State}
    (hf : FreshGlobals φ h t s) (hk : Keep ψ h t h') (ht : t ≤ t')
    (hpre : s.store <+: s'.store) (hglob : s'.globals = s.globals)
    (hloc : ∀ l : Nat, l < s.store.length → φ l = none → φ' l = none) :
    FreshGlobals φ' h' t' s' :=
  hf.step hk ht (fun x _ => by unfold State.global; rw [hglob])
    fun l hl hn => ⟨hloc l hl hn, State.read_prefix hpre hl⟩

/-! ## The links of chunks -/

/-- The kind byte of a slot that is no symbol and links to no chunk. -/
abbrev Plain (kb : UInt64) : Prop :=
  kb ≠ K_SYMBOL ∧ kb ≠ K_STRING ∧ kb ≠ K_VECTOR ∧ kb ≠ K_CHUNK

theorem LinksTo.of_plain {h : Array Slot} {i c : Nat} (hp : Plain (kindByte (h[i]!).kind)) :
    ¬ LinksTo h i c := by
  rintro (⟨hk | hk, _⟩ | ⟨hk, _⟩)
  · exact hp.2.1 hk
  · exact hp.2.2.1 hk
  · exact hp.2.2.2 hk

/-- A slot below `t` links to the same slots after `Keep`: its kind stays, and the field `b` of a
string or a vector and the field `a` of a chunk are no store fields. -/
theorem LinksTo.keep {φ : LocMap} {h h' : Array Slot} {t i c : Nat} (hk : Keep φ h t h')
    (hi : i < t) : LinksTo h' i c ↔ LinksTo h i c := by
  have hb : (kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) →
      (h'[i]!).b = (h[i]!).b := fun hkb => hk.field hi 1 (by
    rcases hkb with hkb | hkb <;>
      exact storeField_of_kindByte 1 (by rw [hkb]; decide) (by rw [hkb]; decide)
        (by rw [hkb]; decide) (by rw [hkb]; decide))
  have ha : kindByte (h[i]!).kind = K_CHUNK → (h'[i]!).a = (h[i]!).a := fun hkb =>
    hk.field hi 0 (by unfold storeField; rw [hkb]; simp [K_SYMBOL, K_PAIR, K_CELL, K_CHUNK])
  unfold LinksTo
  rw [hk.kind hi]
  constructor
  · rintro (⟨hkb, e⟩ | ⟨hkb, e⟩)
    · exact Or.inl ⟨hkb, by rw [← hb hkb]; exact e⟩
    · exact Or.inr ⟨hkb, by rw [← ha hkb]; exact e⟩
  · rintro (⟨hkb, e⟩ | ⟨hkb, e⟩)
    · exact Or.inl ⟨hkb, by rw [hb hkb]; exact e⟩
    · exact Or.inr ⟨hkb, by rw [ha hkb]; exact e⟩

/-- The links of chunks survive `Keep` and fresh slots that link to no slot. -/
theorem ChunkLinks.keep {φ : LocMap} {h h' : Array Slot} {t t' : Nat} (hl : ChunkLinks h t)
    (hk : Keep φ h t h') (ht : t ≤ t') (hnew : ∀ i c, t ≤ i → i < t' → ¬ LinksTo h' i c) :
    ChunkLinks h' t' := by
  refine ⟨fun i c hi hc hli => ?_, fun i j c hi hj h1 hc hli hlj => ?_⟩
  · by_cases hit : i < t
    · have := hl.1 i c hit hc ((LinksTo.keep hk hit).mp hli); omega
    · exact absurd hli (hnew i c (by omega) hi)
  · by_cases hit : i < t
    · by_cases hjt : j < t
      · exact hl.2 i j c hit hjt h1 hc ((LinksTo.keep hk hit).mp hli)
          ((LinksTo.keep hk hjt).mp hlj)
      · exact absurd hlj (hnew j c (by omega) hj)
    · exact absurd hli (hnew i c (by omega) hi)

/-! ## Allocation -/

theorem State.alloc_prefix (s : State) (v : Val) : s.store <+: (s.alloc v).2.store :=
  ⟨[v], rfl⟩

theorem State.alloc_read (s : State) (v : Val) : (s.alloc v).2.read s.store.length = v := by
  show (s.store ++ [v]).getD s.store.length .undefined = v
  simp

/-- The symbols of the arena after an allocation of a slot that is no symbol are those before. -/
theorem symAt_alloc {m : Machine} (hm : Inv m) (h : m.top < m.cap) {kind a b c d : UInt64}
    (hks : kindByte kind ≠ K_SYMBOL)
    (hwf : ∀ i < m.top.toNat, kindByte (m.heap[i]!).kind = K_SYMBOL →
      ∃ x, SymAt m.heap m.top.toNat (ref i) i x ∧ ∀ b ∈ x, b < 128)
    {i : Nat} {x : Sym}
    (hx : SymAt (allocSlot m kind a b c d).heap (m.top.toNat + 1) (ref i) i x) :
    SymAt m.heap m.top.toNat (ref i) i x := by
  have hit : i < m.top.toNat + 1 := hx.1.2.2.1
  have hkind := hx.2.1
  have hne : i ≠ m.top.toNat := by
    rintro rfl
    rw [allocSlot_get hm h, if_pos rfl] at hkind
    have hk' : kind = mkKind K_SYMBOL (kwCode x) 0 := hkind
    exact hks (by rw [hk']; exact kindByte_symbol _ (kwCode_lt x))
  have hlt : i < m.top.toNat := by omega
  have hold : (allocSlot m kind a b c d).heap[i]! = m.heap[i]! := allocSlot_get_lt hm _ _ _ _ _ hlt
  obtain ⟨x', hx', -⟩ := hwf i hlt (by rw [← hold, hkind]; exact kindByte_symbol _ (kwCode_lt x))
  have hk := keep_alloc (fun _ => none) hm kind a b c d
  have hx'' : SymAt (allocSlot m kind a b c d).heap (m.top.toNat + 1) (ref i) i x' :=
    hx'.keep hk (by omega)
  have : x' = x := SymObj.unique ⟨i, hx''⟩ ⟨i, hx⟩
  rw [← this]; exact hx'

/-- An allocation of a slot that is no symbol, with one fresh location whose place lies on the new
slot, keeps the invariants of evaluation. -/
theorem EvalOk.alloc {φ : LocMap} {T : TopRel} {m : Machine} {s : State} (hT : T.Stable)
    (he : EvalOk φ T m s) (h : m.top < m.cap) (kind a b c d : UInt64)
    (hks : Plain (kindByte kind)) {p : Place} (hp : p.slot = some m.top.toNat) {v : Val}
    (hv : PlaceVal (φ.set s.store.length p) (allocSlot m kind a b c d).heap (m.top.toNat + 1) T
      p v) :
    EvalOk (φ.set s.store.length p) T (allocSlot m kind a b c d) (s.alloc v).2 := by
  have hm := he.inv
  have htop := allocSlot_top hm h kind a b c d
  have hag : ∀ i < m.top.toNat, (allocSlot m kind a b c d).heap[i]! = m.heap[i]! :=
    fun i hi => allocSlot_get_lt hm _ _ _ _ _ hi
  have hlen : φ s.store.length = none := by
    cases e : φ s.store.length with
    | none => rfl
    | some q => exact absurd (he.store _ q e).1 (Nat.lt_irrefl _)
  have hg : Grows φ (φ.set s.store.length p) m.heap m.top.toNat :=
    Grows.set_fresh hlen hp le_rfl
  have hnew : ∀ l q, φ.set s.store.length p l = some q → φ l = none → l = s.store.length ∧ q = p :=
    fun l q e e' => by
      unfold LocMap.set at e
      by_cases hl : l = s.store.length
      · rw [if_pos hl] at e; exact ⟨hl, (Option.some.inj e).symm⟩
      · rw [if_neg hl] at e; rw [e] at e'; cases e'
  have hsym := fun {i x}
      (hx : SymAt (allocSlot m kind a b c d).heap (m.top.toNat + 1) (ref i) i x) =>
    symAt_alloc hm h hks.1 he.symsWf hx
  have hka := keep_alloc (fun _ => none) hm kind a b c d
  refine ⟨allocSlot_inv hm _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [allocSlot_ok hm.free h]; exact he.live
  · rw [htop]; exact he.map.set_fresh (by omega) hlen hp le_rfl (by omega)
  · rw [htop]
    refine StoreRep.grow hT he.store hag hg (by omega) he.map (State.alloc_prefix s v) ?_
    intro l q e e'
    obtain ⟨rfl, rfl⟩ := hnew l q e e'
    exact ⟨by show _ < (s.store ++ [v]).length; simp, by rw [State.alloc_read]; exact hv⟩
  · rw [htop]
    refine GlobalsRep.grow he.globals hag hg (fun i x hx => hsym hx) rfl ?_
    intro l q e e' i hi
    obtain ⟨rfl, rfl⟩ := hnew l q e e'
    rw [hp] at hi; cases hi; exact le_rfl
  · rw [htop]
    intro i j x hi hj
    exact he.syms i j x (hsym hi) (hsym hj)
  · rw [htop]
    intro i hi hk
    have hne : i ≠ m.top.toNat := by
      rintro rfl
      rw [allocSlot_get hm h, if_pos rfl] at hk; exact hks.1 hk
    have hlt : i < m.top.toNat := by omega
    rw [hag i hlt] at hk
    obtain ⟨x, hx, hb⟩ := he.symsWf i hlt hk
    exact ⟨x, hx.keep hka (by omega), hb⟩
  · rw [htop, show (allocSlot m kind a b c d).syms = m.syms by rw [allocSlot_ok hm.free h]]
    exact he.chain.keep hka (by omega) fun i h1 h2 => by
      rw [show i = m.top.toNat by omega, allocSlot_get hm h, ite_eq_left rfl]; exact hks.1
  · rw [htop]
    exact he.fresh.grow hka (by omega) (State.alloc_prefix s v) rfl fun l hl hn => by
      unfold LocMap.set; rw [ite_eq_right (show l ≠ s.store.length by omega)]; exact hn
  · rw [htop]
    exact he.links.keep hka (by omega) fun i c h1 h2 => LinksTo.of_plain (by
      rw [show i = m.top.toNat by omega, allocSlot_get hm h, ite_eq_left rfl]; exact hks)

/-- A `lambda` expression evaluates to a fresh closure of the current environment (§4.1.4), whose
identity is the new closure slot. -/
theorem eval_lam (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {fs : List Var} {r : Option Var} {body : List Expr} {last : Expr} {ρ : Env}
    {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.eval (.lam fs r body last) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.lam fs r body last) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.lam fs r body last) ρ k s)) := by
  obtain ⟨hmode, hcode, henv, hk, he⟩ := hc
  have hcode0 := hcode
  obtain ⟨lo, hi, _, hhi, hcr⟩ := hcode0
  cases hcr with
  | @lam _ _ i _ _ _ _ hat _ _ _ _ =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_LAMBDA := by
      exact hat.sub_eq
    have hstep : evalStep m = returnVal (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0)
        (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).val := by
      unfold evalStep; simp only [hslot, hsub]; simp [C_CONST, C_LREF, C_GREF, C_APP, C_LAMBDA]
    refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
    rw [step_EVAL names src hmode, hstep]
    have hm := he.inv
    have hsc : stepCost pc (.eval (.lam fs r body last) ρ k s) = 8 := rfl
    by_cases h : m.top < m.cap
    · have hlenφ : φ s.store.length = none := by
        cases e : φ s.store.length with
        | none => rfl
        | some q => exact absurd (he.store _ q e).1 (Nat.lt_irrefl _)
      have hg := Grows.set_fresh (h := m.heap) (t := m.top.toNat) hlenφ
        (p := .obj m.top.toNat) rfl le_rfl
      have hka := keep_alloc (φ.set s.store.length (.obj m.top.toNat)) hm (mkKind K_CLOSURE 0 0)
        m.x m.env 0 0
      have htop := allocSlot_top hm h (mkKind K_CLOSURE 0 0) m.x m.env 0 0
      have hev := EvalOk.alloc hT he h (mkKind K_CLOSURE 0 0) m.x m.env 0 0 (by decide)
        (p := .obj m.top.toNat) rfl (v := .unspecified) trivial
      have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
          T (φ.set s.store.length (.obj m.top.toNat))
            (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).heap (m.top.toNat + 1) w pending
            rest := fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hka hg (by omega) hr
      have hslot' := allocSlot_get hm h (mkKind K_CLOSURE 0 0) m.x m.env 0 0 m.top.toNat
      rw [if_pos rfl] at hslot'
      refine ⟨φ.set s.store.length (.obj m.top.toNat), hg, hka, ?_, Or.inr ⟨?_, ?_⟩⟩
      · show EvalRegs m { allocSlot m _ _ _ _ _ with val := _, mode := RETURN }
        rw [allocSlot_ok hm.free h]; exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, ?_, ?_, ?_⟩
        · show ValRep _ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T
            (allocSlot m _ _ _ _ _).val _
          rw [htop, allocSlot_val hm h]
          have hlt : m.top.toNat < 2 ^ 24 := by
            have := hm.top_le; have := hm.cap_le
            have : m.top.toNat < m.cap.toNat := h
            omega
          refine .closure ⟨rfl, hm.top_pos, by omega, hlt⟩ (by rw [hslot']) ?_ ?_ ?_
          · show φ.set s.store.length _ s.store.length = _
            unfold LocMap.set; rw [if_pos rfl]
          · rw [hslot']
            exact hcode.keep hka hg.1 (by omega)
          · rw [hslot']
            exact henv.keep hka hg.1 (by omega)
        · show KontRep _ (allocSlot m _ _ _ _ _).heap (allocSlot m _ _ _ _ _).top.toNat T
            (allocSlot m _ _ _ _ _).k k
          rw [htop, show (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).k = m.k by
            rw [allocSlot_ok hm.free h]]
          exact hk.keep hT' hka hg (by omega)
        · exact hev.of_regs _ _
      · show (allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0).top.toNat ≤ _
        rw [htop, hsc]; omega
    · have hf : allocSlot m (mkKind K_CLOSURE 0 0) m.x m.env 0 0 =
          { m with status := S_SPACE, detail := 0, mode := DONE } := by
        rw [allocSlot_full hm.free h, fail_eq he.live]
      rw [hf]
      refine ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      have : ¬ m.top.toNat < m.cap.toNat := h
      rw [hsc]; omega

/-! ## Variables -/

/-- `UNDEF` is the word of the undefined value alone. -/
theorem ValRep.eq_undef {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : w = UNDEF ↔ v = .undefined := by
  have hc := hv.class
  constructor
  · intro e
    cases hv with
    | undefined => rfl
    | bool b => cases b <;> exact absurd e (by decide)
    | nil => exact absurd e (by decide)
    | unspecified => exact absurd e (by decide)
    | eof => exact absurd e (by decide)
    | _ =>
      exfalso
      have h1 := hc.1
      rw [e] at h1
      exact absurd h1 (by simp only [valTag]; decide)
  · rintro rfl; cases hv; rfl

/-- `UNBOUND` is the word of no value. -/
theorem ValRep.ne_unbound {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) : w ≠ UNBOUND := by
  have hc := hv.class
  intro e
  cases hv with
  | bool b => cases b <;> exact absurd e (by decide)
  | nil => exact absurd e (by decide)
  | unspecified => exact absurd e (by decide)
  | undefined => exact absurd e (by decide)
  | eof => exact absurd e (by decide)
  | _ =>
    have h1 := hc.1
    rw [e] at h1
    exact absurd h1 (by simp only [valTag]; decide)

/-- A step that signals a run-time error without touching the arena. -/
theorem stepEnd_error {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine}
    {c : Config} (he : EvalOk φ T m s)
    (e : RunError) (detail : UInt64)
    (hd : ∀ y, e = .unbound y → SymObj m.heap m.top.toNat detail y) :
    StepEnd pc T φ m (runError m (errEntry e) detail) c (.fault (.error e)) := by
  have hf : runError m (errEntry e) detail =
      { m with status := S_ERROR + errEntry e, detail := detail, mode := DONE } :=
    fail_eq he.live _ _
  rw [hf]
  exact ⟨φ, Grows.refl φ m.heap _, Keep.refl φ m.heap _, ⟨rfl, rfl, rfl, rfl⟩,
    Or.inr ⟨⟨rfl, hd⟩, by show m.top.toNat ≤ _; omega⟩⟩

theorem step_var (x : Var) (ρ : Env) (k : List Frame) (s : State) :
    Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum (.eval (.var x) ρ k s) =
      match Demos.Scheme.Semantics.varLoc ρ s x with
      | some l => match s.read l with
        | .undefined => .fault (.error .undefinedVariable)
        | v => .ret v k s
      | none => .fault (Demos.Scheme.Semantics.unboundError x) := rfl

/-- The value at a location whose place holds the word `w`: the undefined value is an error, and
any other value returns. -/
theorem stepEnd_read {pc : Prim → List Val → State → Nat}
    {T : TopRel} {φ : LocMap} {m : Machine} {c : Config} {k : List Frame}
    {s : State} (hk : KontRep φ m.heap m.top.toNat T m.k k) (he : EvalOk φ T m s) {w : UInt64}
    {l : Loc} (hw : ValRep φ m.heap m.top.toNat T w (s.read l)) {c' : Config}
    (h1 : s.read l = .undefined → c' = .fault (.error .undefinedVariable))
    (h2 : s.read l ≠ .undefined → c' = .ret (s.read l) k s) :
    StepEnd pc T φ m (if w == UNDEF then runError m M_UNDEFINED 0 else returnVal m w) c c' := by
  by_cases hu : s.read l = .undefined
  · have : (w == UNDEF) = true := by rw [beq_iff_eq]; exact hw.eq_undef.mpr hu
    rw [this, if_pos rfl, h1 hu]
    exact stepEnd_error he .undefinedVariable 0 (fun _ h => nomatch h)
  · have : (w == UNDEF) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hu (hw.eq_undef.mp h)
    rw [this, if_neg (by decide), h2 hu]
    exact stepEnd_ret hk he hw

/-- A variable returns the value of its location: a variable of a `lambda` through the cell at its
lexical address, and a top-level variable through its symbol, unbound or undefined an error
(§4.1.1). -/
theorem eval_var (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap}
    {m : Machine} {x : Var} {ρ : Env} {k : List Frame} {s : State}
    (hc : ConfigRep φ T m (.eval (.var x) ρ k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.eval (.var x) ρ k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.eval (.var x) ρ k s)) := by
  obtain ⟨hmode, ⟨lo, hi, hlohi, hhi, hcode⟩, henv, hk, he⟩ := hc
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_EVAL names src hmode, step_var]
  cases hcode with
  | @lref _ _ i _ n hat ha hn24 hsi =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_LREF := by
      exact hat.sub_eq
    obtain ⟨j, l, hcell, hlk, hpl, _, hjt, hj24⟩ := henv.cellAt hn24 hsi
    have hfa : fa m.heap (cellAt m.heap m.env (m.heap[i]!).a) = (m.heap[j]!).a := by
      rw [ha, hcell]; unfold fa; rw [slotAt_ref _ (by omega)]
    have hstep : evalStep m = if (m.heap[j]!).a == UNDEF then runError m M_UNDEFINED 0
        else returnVal m (m.heap[j]!).a := by
      unfold evalStep; simp only [hslot, hsub, hfa]; simp [C_CONST, C_LREF]
    rw [hstep]
    have hvl : Demos.Scheme.Semantics.varLoc ρ s x = some l := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    exact stepEnd_read hk he (he.store l _ hpl).2 (fun hu => by simp only [hu])
      (fun hu => by split <;> simp_all)
  | @gref _ _ i y hat hsym hsi =>
    have hi24 : i < 2 ^ 61 := by have := hat.2.2.2.2.1; omega
    have hslot : slotAt m.heap m.x = m.heap[i]! := by rw [hat.1]; exact slotAt_ref _ hi24
    have hsub : subOf (m.heap[i]!).kind = C_GREF := by
      exact hat.sub_eq
    obtain ⟨j, hj⟩ := hsym
    have hjt' : SymAt m.heap m.top.toNat (m.heap[i]!).a j y :=
      hj.keep (Keep.refl (fun _ => none) m.heap lo) (t' := m.top.toNat)
        (by have := hat.2.2.1; have := hat.2.2.2.1; omega)
    have hjt : SymAt m.heap m.top.toNat (ref j) j y := by rw [← hj.1.1]; exact hjt'
    have hfb : fb m.heap (m.heap[i]!).a = (m.heap[j]!).b := by
      rw [hj.1.1]; unfold fb; rw [slotAt_ref _ hj.1.lt]
    have hlk : ρ.lookup (.id y) = none := by
      have := scopeIndex_map_lookup (.id y) ρ
      rw [hsi] at this
      cases e : ρ.lookup (.id y) with
      | none => rfl
      | some _ => rw [e] at this; cases this
    have hvl : Demos.Scheme.Semantics.varLoc ρ s (.id y) = s.global y := by
      unfold Demos.Scheme.Semantics.varLoc; rw [hlk]
    rw [hvl]
    rcases he.globals j y hjt with ⟨hb, hn, _⟩ | ⟨l, hl, hpl⟩
    · have hstep : evalStep m = runError m M_UNBOUND (m.heap[i]!).a := by
        unfold evalStep; simp only [hslot, hsub, hfb, hb]; simp [C_CONST, C_LREF, C_GREF]
      rw [hstep, hn]
      exact stepEnd_error he (.unbound y) _ fun y' e => by
        cases e; rw [hj.1.1]; exact ⟨j, hjt⟩
    · have hw := (he.store l _ hpl).2
      have hnu : ((m.heap[j]!).b == UNBOUND) = false := by
        rw [beq_eq_false_iff_ne]; exact hw.ne_unbound
      have hstep : evalStep m = if (m.heap[j]!).b == UNDEF then runError m M_UNDEFINED 0
          else returnVal m (m.heap[j]!).b := by
        unfold evalStep; simp only [hslot, hsub, hfb, hnu]; simp [C_CONST, C_LREF, C_GREF]
      rw [hstep, hl]
      exact stepEnd_read hk he hw (fun hu => by simp only [hu])
        (fun hu => by split <;> simp_all)

end Demos.Scheme.Refinement
