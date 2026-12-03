module

public import Demos.Scheme.Refinement.Store

@[expose] public section

/-! Lookups and the footprint of the expander: the relations of data, symbols, and scopes survive
the expander's writes, which change only code nodes and frames other than scope entries; the cell
that `cellAt` reaches at a variable's lexical address is the place of the location that the
reference's `List.lookup` finds; and `lookupScope` finds the lexical address that `scopeIndex`
states. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim)

/-! ## The footprint of the expander -/

/-- Every slot in use below `t` of `h'` other than a code node and a frame that is no scope entry
is the slot of `h`. -/
def DataSame (h h' : Array Slot) (t : Nat) : Prop :=
  ∀ i, Used h t i → ((kindByte (h[i]!).kind ≠ K_CODE ∧ kindByte (h[i]!).kind ≠ K_FRAME) ∨
    (h[i]!).kind = mkKind K_FRAME X_SCOPE 0) → h'[i]! = h[i]!

theorem DataSame.refl (h : Array Slot) (t : Nat) : DataSame h h t := fun _ _ _ => rfl

theorem DataSame.trans {h h' h'' : Array Slot} {t t' : Nat} (h₁ : DataSame h h' t)
    (h₂ : DataSame h' h'' t') (ht : t ≤ t') : DataSame h h'' t := by
  intro i hi hk
  have e := h₁ i hi hk
  have hi' : Used h' t' i := ⟨hi.1, by have := hi.2.1; omega, by rw [e]; exact hi.2.2⟩
  rw [h₂ i hi' (by rw [e]; exact hk), e]

theorem DataSame.of_agree {h h' : Array Slot} {t : Nat} (hag : ∀ i, Used h t i → h'[i]! = h[i]!) :
    DataSame h h' t := fun i hi _ => hag i hi

theorem DataSame.mono {h h' : Array Slot} {t t' : Nat} (hd : DataSame h h' t) (ht : t' ≤ t) :
    DataSame h h' t' := fun i hi hk => hd i (hi.mono ht) hk

/-- A data slot: no code node and no frame. -/
theorem DataSame.data {h h' : Array Slot} {t i : Nat} (hd : DataSame h h' t) (hi : Used h t i)
    (hk : kindByte (h[i]!).kind ≠ K_CODE) (hf : kindByte (h[i]!).kind ≠ K_FRAME) :
    h'[i]! = h[i]! := hd i hi (Or.inl ⟨hk, hf⟩)

theorem ChunkList.same {h h' : Array Slot} {t : Nat} {ok : UInt64 → Prop} (hd : DataSame h h' t) :
    ∀ {c : UInt64} {cs : List Nat}, ChunkList h t ok c cs → ChunkList h' t ok c cs ∧
      ∀ i ∈ cs, h'[i]! = h[i]!
  | _, [], _ => ⟨trivial, fun _ hi => absurd hi List.not_mem_nil⟩
  | _, i :: cs, ⟨ho, hkb, hok, hrest⟩ => by
    have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
    have ⟨hr, hs⟩ := ChunkList.same (ok := ok) (c := (h[i]!).a) (cs := cs) hd hrest
    refine ⟨⟨ho, by rw [e]; exact hkb, by rw [e]; exact hok, by rw [e]; exact hr⟩, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact e
    · exact hs j hj

theorem StrShape.same {h h' : Array Slot} {t : Nat} {m : Bool} {w : UInt64} {i n : Nat}
    {cs : List Nat} (hd : DataSame h h' t) (hs : StrShape h t m w i n cs) :
    StrShape h' t m w i n cs ∧ ∀ j ∈ cs, h'[j]! = h[j]! := by
  obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
  have hkb := StrShape.mono_kind ⟨ho, hkind, ha, hn, hlen, hcl⟩
  have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
  have ⟨hcl', hsame⟩ := hcl.same hd
  exact ⟨⟨ho, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩, hsame⟩

theorem StrBytes.same {h h' : Array Slot} {cs : List Nat} {bs : List UInt8}
    (hsame : ∀ j ∈ cs, h'[j]! = h[j]!) (hb : StrBytes h cs bs) : StrBytes h' cs bs := by
  intro j hj
  have hmem : cs[j / 3]! ∈ cs := by
    rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
  unfold payload; rw [hsame _ hmem]; exact hb j hj

theorem SymAt.same {h h' : Array Slot} {t : Nat} {w : UInt64} {i : Nat} {s : Sym}
    (hd : DataSame h h' t) (hs : SymAt h t w i s) : SymAt h' t w i s := by
  obtain ⟨ho, hkind, j, cs, hstr, hbytes⟩ := hs
  have hkb : kindByte (h[i]!).kind = K_SYMBOL := hkind.kindByte
  have e := hd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
  have ⟨hstr', hsame⟩ := hstr.same hd
  exact ⟨ho, by rw [e]; exact hkind, j, cs, by rw [e]; exact hstr', hbytes.same hsame⟩

theorem SymObj.same {h h' : Array Slot} {t : Nat} {w : UInt64} {s : Sym} (hd : DataSame h h' t)
    (hs : SymObj h t w s) : SymObj h' t w s := let ⟨i, hi⟩ := hs; ⟨i, hi.same hd⟩

theorem DatumRep.same {h h' : Array Slot} {t : Nat} {w : UInt64} {d : Datum}
    (hdd : DataSame h h' t) (hd : DatumRep h t w d) : DatumRep h' t w d := by
  induction hd with
  | bool b => exact .bool b
  | int h1 h2 => exact .int h1 h2
  | char hc => exact .char hc
  | nil => exact .nil
  | sym hs => exact .sym (hs.same hdd)
  | str hs hb =>
    have ⟨hs', hsame⟩ := hs.same hdd
    exact .str hs' (hb.same hsame)
  | @pair w i n a d ho hkind _ _ iha ihd =>
    have hkb : kindByte (h[i]!).kind = K_PAIR := by
      rw [hkind]; exact kindByte_mkKind (by decide) (by decide)
    have e := hdd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
    exact .pair ho (by rw [e]; exact hkind) (by rw [e]; exact iha) (by rw [e]; exact ihd)
  | @vec w i cs es hs _ ih =>
    obtain ⟨ho, hkind, ha, hn, hlen, hcl⟩ := hs
    have hkb : kindByte (h[i]!).kind = K_VECTOR := by rw [hkind]; unfold flagged; decide
    have e := hdd.data (ho.used (by rw [hkb]; decide)) (by rw [hkb]; decide) (by rw [hkb]; decide)
    have ⟨hcl', hsame⟩ := hcl.same hdd
    refine .vec ⟨ho, by rw [e]; exact hkind, by rw [e]; exact ha, hn, hlen, by rw [e]; exact hcl'⟩
      fun j hj => ?_
    have hj' : j < 3 * cs.length := by omega
    have hmem : cs[j / 3]! ∈ cs := by
      rw [getElem!_pos cs (j / 3) (by omega)]; exact List.getElem_mem _
    have : payload h' cs j = payload h cs j := by unfold payload; rw [hsame _ hmem]
    rw [this]; exact ih j hj

theorem ScopeRep.same {h h' : Array Slot} {t : Nat} {w : UInt64} {σ : List Var}
    (hd : DataSame h h' t) (hs : ScopeRep h t w σ) : ScopeRep h' t w σ := by
  induction hs with
  | nil => exact .nil
  | @cons w i s σ ho hkind hsym _ ih =>
    have e := hd i (ho.used (by rw [hkind]; decide)) (Or.inr hkind)
    exact .cons ho (by rw [e]; exact hkind) (by rw [e]; exact hsym.same hd) (by rw [e]; exact ih)

/-! ## Environments -/

theorem scopeIndex_map_lookup (x : Var) :
    ∀ (ρ : Env), (scopeIndex (ρ.map Prod.fst) x).isSome = (ρ.lookup x).isSome
  | [] => rfl
  | (y, l) :: ρ => by
    simp only [List.map_cons, scopeIndex, List.lookup_cons]
    by_cases e : y = x
    · subst e; simp
    · have : (x == y) = false := by simp [Ne.symm e]
      rw [if_neg e, this]; simpa using scopeIndex_map_lookup x ρ

theorem cellAt_succ (h : Array Slot) (env : UInt64) (n : Nat) (hn : n + 1 < 2 ^ 64) :
    cellAt h env (UInt64.ofNat (n + 1)) = cellAt h (fb h env) (UInt64.ofNat n) := by
  unfold cellAt LeanExe.repeatWhile
  rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  rfl

theorem scopeIndex_lt {x : Var} : ∀ {σ : List Var} {n : Nat}, scopeIndex σ x = some n → n < σ.length
  | [], _, hn => by simp [scopeIndex] at hn
  | y :: σ, n, hn => by
    simp only [scopeIndex] at hn
    by_cases e : y = x
    · rw [if_pos e] at hn; cases hn; simp
    · rw [if_neg e] at hn
      cases h1 : scopeIndex σ x with
      | none => rw [h1] at hn; cases hn
      | some n' => rw [h1] at hn; cases hn; have := scopeIndex_lt h1; simp; omega

/-- The cell at a variable's lexical address is the place of the location that the
reference's lookup finds. -/
theorem EnvRep.cellAt {φ : LocMap} {h : Array Slot} {t : Nat} {x : Var} :
    ∀ {ρ : Env} {w : UInt64} {n : Nat}, EnvRep φ h t w ρ → n < 2 ^ 24 →
      scopeIndex (ρ.map Prod.fst) x = some n →
      ∃ i l, Machine.cellAt h w (UInt64.ofNat n) = ref i ∧ ρ.lookup x = some l ∧
        φ l = some (.field i 0) ∧ (h[i]!).kind = mkKind K_CELL 0 0 ∧ i < t ∧ i < 2 ^ 24
  | [], _, _, _, _, hn => by simp [scopeIndex] at hn
  | (y, l) :: ρ, w, n, @EnvRep.cons _ _ _ _ j _ _ _ ho hkind hl hrest, hn24, hn => by
    simp only [List.map_cons, scopeIndex] at hn
    by_cases e : y = x
    · subst e
      rw [if_pos rfl] at hn; cases hn
      refine ⟨_, l, ?_, by simp, hl, hkind, ho.2.2.1, ho.2.2.2⟩
      unfold Machine.cellAt LeanExe.repeatWhile
      rw [show (UInt64.ofNat 0).toNat = 0 from rfl]; exact ho.1
    · rw [if_neg e] at hn
      cases h1 : scopeIndex (ρ.map Prod.fst) x with
      | none => rw [h1] at hn; cases hn
      | some n' =>
        rw [h1] at hn; cases hn
        have hn' : n' + 1 < 2 ^ 24 := hn24
        obtain ⟨i, l', hc, hlk, hpl, hk, hit, hi24⟩ := EnvRep.cellAt hrest (by omega) h1
        refine ⟨i, l', ?_, ?_, hpl, hk, hit, hi24⟩
        · rw [cellAt_succ h w n' (by omega)]
          have : fb h w = (h[j]!).b := by
            unfold fb; rw [ho.1, slotAt_ref h ho.lt]
          rw [this]; exact hc
        · have : (x == y) = false := by simp [Ne.symm e]
          rw [List.lookup_cons, this]; exact hlk

/-! ## Scopes of the expander -/

theorem NONE_eq_ref : NONE = ref 0 := rfl

theorem Obj.ne_none {t : Nat} {w : UInt64} {i : Nat} (ho : Obj t w i) : w ≠ NONE := by
  rw [ho.1, NONE_eq_ref, Ne, ref_inj ho.lt (by omega)]; have := ho.2.1; omega

/-- The result of `lookupScope` for a scope: the position of the first entry of the symbol and
`true`, or the scope's length and `false`. -/
def scopeResult (σ : List Var) (x : Var) : Nat × Bool :=
  match scopeIndex σ x with
  | some n => (n, true)
  | none => (σ.length, false)

theorem lookupScope_go {h : Array Slot} {t : Nat} (hu : SymsUnique h t) {key : UInt64} {s : Sym}
    (hk : SymObj h t key s) :
    ∀ {σ : List Var} {scope : UInt64}, ScopeRep h t scope σ → ∀ (F c : Nat), σ.length < F →
      c + σ.length < 2 ^ 24 →
      let r := LeanExe.repeatWhile.go (fun st : UInt64 × UInt64 => st.1 != NONE && fb h st.1 != key)
        (fun st => (fa h st.1, st.2 + 1)) F (scope, UInt64.ofNat c)
      r.2 = UInt64.ofNat (c + (scopeResult σ (.id s)).1) ∧
        (r.1 != NONE) = (scopeResult σ (.id s)).2
  | [], _, .nil, F, c, hF, _ => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hF; omega⟩
    simp [LeanExe.repeatWhile.go, scopeResult, scopeIndex]
  | _ :: σ, scope, @ScopeRep.cons _ _ _ i s' _ ho hkind hsym hrest, F, c, hF, hc => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hF; omega⟩
    have hfb : fb h scope = (h[i]!).b := by unfold fb; rw [ho.1, slotAt_ref h ho.lt]
    have hfa : fa h scope = (h[i]!).a := by unfold fa; rw [ho.1, slotAt_ref h ho.lt]
    have hne : (scope != NONE) = true := by simp [ho.ne_none]
    have heq : ((h[i]!).b = key) ↔ s' = s := hsym.eq_iff hu hk
    simp only [LeanExe.repeatWhile.go, hne, Bool.true_and, hfb]
    by_cases e : s' = s
    · subst e
      have : ((h[i]!).b != key) = false := by simp [heq.mpr rfl]
      rw [this]
      simp [scopeResult, scopeIndex, ho.ne_none]
    · have : ((h[i]!).b != key) = true := by simp; exact fun h' => e (heq.mp h')
      rw [this, if_pos rfl, hfa]
      simp only [List.length_cons] at hF hc
      have ih := lookupScope_go hu hk hrest F (c + 1) (by omega) (by omega)
      have hadd : UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
          UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
        simp only [show (1 : UInt64).toNat = 1 from rfl]; omega
      rw [hadd]
      have hsr : scopeResult (.id s' :: σ) (.id s) =
          ((scopeResult σ (.id s)).1 + 1, (scopeResult σ (.id s)).2) := by
        have hsi : scopeIndex (.id s' :: σ) (.id s) = (scopeIndex σ (.id s)).map (· + 1) := by
          show (if Var.id s' = Var.id s then some 0 else _) = _
          rw [if_neg (by simp [e])]
        unfold scopeResult
        rw [hsi]
        cases scopeIndex σ (.id s) <;> rfl
      rw [hsr]
      refine ⟨by rw [ih.1]; congr 1; omega, ih.2⟩

/-- `lookupScope` finds the lexical address of an identifier in the scope, or the scope's length
when the scope does not bind it. -/
theorem ScopeRep.lookupScope {h : Array Slot} {t : Nat} (hu : SymsUnique h t) {scope key : UInt64}
    {σ : List Var} {s : Sym} (hs : ScopeRep h t scope σ) (hlen : σ.length < 2 ^ 24)
    (hk : SymObj h t key s) :
    Machine.lookupScope h scope key =
      (UInt64.ofNat (scopeResult σ (.id s)).1, (scopeResult σ (.id s)).2) := by
  unfold Machine.lookupScope LeanExe.repeatWhile
  have := lookupScope_go hu hk hs 16777216 0 (by omega) (by omega)
  simp only [Nat.zero_add] at this
  rw [show (16777216 : UInt64).toNat = 16777216 from rfl, show (0 : UInt64) = UInt64.ofNat 0 from rfl]
  ext
  · exact this.1
  · exact this.2

end Demos.Scheme.Refinement
