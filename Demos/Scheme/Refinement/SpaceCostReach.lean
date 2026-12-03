module

public import Demos.Scheme.Refinement.Space

@[expose] public section

/-! Lower bounds on the space of a configuration (part G8), for the bound of a rule's cost in
`SpaceCostStep.lean`.

`VReach s v l` states that the value `v` reaches the location `l` in the state `s`, and a
configuration reaches every location that a value reaches whose own locations it reaches
(`VReach.rloc`).  A list of distinct locations of the store that a configuration reaches is no
longer than `rlocs` (`length_le_rlocs`).  The cdrs of a proper list are distinct locations of the
store (`cdrLocs`), since a repeated cdr would make the list circular, so a proper list whose
locations a configuration reaches is no longer than `rlocs` (`elems_length_le`).  The pairs of
`listTail` lie on fresh locations that its result reaches (`listTail_fresh`).  `symSum` is the part
of `space` that counts the spellings of symbols. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Sym Val Proc Frame State Loc Config)

namespace SpaceCost

/-! ## Reached locations -/

/-- The value `v` reaches the location `l` in the state `s`: a location that `v` holds, or a
location that the content of a reached location holds. -/
inductive VReach (s : State) (v : Val) : Loc → Prop
  | here {l : Loc} : l ∈ valLocs v → VReach s v l
  | step {l l' : Loc} : VReach s v l → l' ∈ valLocs (s.read l) → VReach s v l'

/-- A value reaches what the content of a location that it holds reaches. -/
theorem VReach.of_read {s : State} {v : Val} {l0 l : Loc} (h0 : l0 ∈ valLocs v)
    (h : VReach s (s.read l0) l) : VReach s v l := by
  induction h with
  | here hl => exact .step (.here h0) hl
  | step _ hl ih => exact .step ih hl

/-- A configuration reaches every location that a value reaches whose locations it reaches. -/
theorem VReach.rloc {c : Config} {s : State} {v : Val} (hs : cfgState c = some s)
    (hv : ∀ l ∈ valLocs v, RLoc c l) {l : Loc} (h : VReach s v l) : RLoc c l := by
  induction h with
  | here hl => exact hv _ hl
  | step _ hl ih => exact .step ih hs hl

theorem read_ge {s : State} {l : Loc} (h : s.store.length ≤ l) : s.read l = .undefined := by
  unfold State.read
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem read_lt {s : State} {l : Loc} (h : s.read l ≠ .undefined) : l < s.store.length :=
  Nat.lt_of_not_le fun hl => h (read_ge hl)

/-- A location of a store reads the same after locations are added to the store. -/
theorem read_ext {s s' : State} {ext : List Val} (he : s'.store = s.store ++ ext) {l : Loc}
    (hl : l < s.store.length) : s'.read l = s.read l := by
  unfold State.read
  rw [he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- A value reaches the same locations after locations are added to the store. -/
theorem VReach.mono {s s' : State} {ext : List Val} (he : s'.store = s.store ++ ext) {v : Val}
    {l : Loc} (h : VReach s v l) : VReach s' v l := by
  induction h with
  | here hl => exact .here hl
  | @step l0 l1 _ hl ih =>
    by_cases hlt : l0 < s.store.length
    · exact .step ih (by rw [read_ext he hlt]; exact hl)
    · rw [read_ge (Nat.le_of_not_lt hlt)] at hl
      simp [valLocs] at hl

/-! ## Counting reached locations -/

open Classical in
/-- Distinct locations of the store that a configuration reaches are no more than `rlocs`. -/
theorem length_le_rlocs {c : Config} {s : State} (hs : cfgState c = some s) {L : List Loc}
    (hn : L.Nodup) (hL : ∀ l ∈ L, l < s.store.length ∧ RLoc c l) :
    L.length ≤ (rlocs c).length := by
  have e : rlocs c = (List.range s.store.length).filter fun l => decide (RLoc c l) := by
    unfold rlocs; rw [hs]
  rw [e]
  refine List.Nodup.length_le_of_subset hn fun l hl => ?_
  obtain ⟨h1, h2⟩ := hL l hl
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h1, decide_eq_true h2⟩

theorem mem_valVals (v : Val) : v ∈ valVals v := by
  cases v with
  | proc tag p => cases p <;> simp [valVals]
  | _ => simp [valVals]

theorem mem_valsVals {v : Val} : ∀ {vs : List Val}, v ∈ vs → v ∈ valsVals vs
  | _ :: _, .head _ => by simp only [valsVals]; exact List.mem_append_left _ (mem_valVals v)
  | _ :: _, .tail _ h => by simp only [valsVals]; exact List.mem_append_right _ (mem_valsVals h)

theorem valLocs_sub {v : Val} :
    ∀ {vs : List Val}, v ∈ vs → ∀ l ∈ valLocs v, l ∈ valsLocs vs
  | _ :: _, .head _, _, hl => by simp only [valsLocs]; exact List.mem_append_left _ hl
  | _ :: _, .tail _ h, _, hl => by
    simp only [valsLocs]; exact List.mem_append_right _ (valLocs_sub h _ hl)

/-! ## The configurations of a call and of a return -/

/-- A call reaches the locations of its arguments. -/
theorem arg_rloc {f v : Val} {args : List Val} {k : List Frame} {s : State} (hv : v ∈ args) :
    ∀ l ∈ valLocs v, RLoc (.apply f args k s) l := by
  intro l hl
  refine .root ?_
  simp only [cfgRoots, List.mem_append]
  exact .inl (.inl (.inl (.inr (valLocs_sub hv l hl))))

/-- The arguments of a call are among its values. -/
theorem arg_mem_allVals {f v : Val} {args : List Val} {k : List Frame} {s : State}
    (hv : v ∈ args) : v ∈ allVals (.apply f args k s) := by
  unfold allVals cfgVals
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_valsVals hv)))

/-- A return reaches the locations of its value. -/
theorem ret_rloc {v : Val} {k : List Frame} {s : State} :
    ∀ l ∈ valLocs v, RLoc (.ret v k s) l := by
  intro l hl
  refine .root ?_
  simp only [cfgRoots, List.mem_append]
  exact .inl (.inl (.inl hl))

/-- The value of a return is among its values. -/
theorem ret_mem_allVals {v : Val} {k : List Frame} {s : State} : v ∈ allVals (.ret v k s) := by
  unfold allVals cfgVals
  exact List.mem_append_left _ (List.mem_append_left _ (mem_valVals v))

/-- A return whose value holds distinct locations of its store has at least as many reached
locations. -/
theorem ret_fresh_le {v : Val} {k : List Frame} {s : State} {L : List Loc}
    (hL : ∀ l ∈ L, l ∈ valLocs v) (hn : L.Nodup) (hlt : ∀ l ∈ L, l < s.store.length) :
    L.length ≤ (rlocs (.ret v k s)).length :=
  length_le_rlocs rfl hn fun l hl => ⟨hlt l hl, ret_rloc l (hL l hl)⟩

/-! ## Proper lists -/

/-- The locations of the cdrs of a list, through at most `fuel` pairs. -/
def cdrLocs (s : State) : Nat → Val → List Loc
  | fuel + 1, .pair _ d _ => d :: cdrLocs s fuel (s.read d)
  | _, _ => []

theorem elemsAux_succ (s : State) (f : Nat) : ∀ (v : Val) (xs : List Val),
    s.elemsAux f v = some xs → s.elemsAux (f + 1) v = some xs := by
  induction f with
  | zero => intro v xs h; cases v <;> simp_all [State.elemsAux]
  | succ f ih =>
    intro v xs h
    cases v with
    | pair a d m =>
      simp only [State.elemsAux] at h ⊢
      cases h' : s.elemsAux f (s.read d) with
      | none => rw [h'] at h; simp at h
      | some ys => rw [h'] at h; rw [ih _ _ h']; exact h
    | _ => simp_all [State.elemsAux]

theorem elemsAux_le (s : State) {f g : Nat} (hfg : f ≤ g) {v : Val} {xs : List Val}
    (h : s.elemsAux f v = some xs) : s.elemsAux g v = some xs := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact elemsAux_succ s _ _ _ ih

theorem elemsAux_det (s : State) {f g : Nat} {v : Val} {xs ys : List Val}
    (h1 : s.elemsAux f v = some xs) (h2 : s.elemsAux g v = some ys) : xs = ys := by
  have := elemsAux_le s (Nat.le_max_left f g) h1
  rw [elemsAux_le s (Nat.le_max_right f g) h2] at this
  exact (Option.some.inj this).symm

/-- After each cdr of a proper list, a shorter proper list follows. -/
theorem cdrLocs_shorter (s : State) (f : Nat) : ∀ (v : Val) (xs : List Val),
    s.elemsAux f v = some xs → ∀ l ∈ cdrLocs s f v,
      ∃ g ys, s.elemsAux g (s.read l) = some ys ∧ ys.length < xs.length := by
  induction f with
  | zero => intro v xs _ l hl; cases v <;> simp [cdrLocs] at hl
  | succ f ih =>
    intro v xs h l hl
    cases v with
    | pair a d m =>
      simp only [State.elemsAux] at h
      cases h' : s.elemsAux f (s.read d) with
      | none => rw [h'] at h; simp at h
      | some ys =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp only [cdrLocs, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨f, ys, h', by simp⟩
        · obtain ⟨g, zs, hz, hlt⟩ := ih _ _ h' l hl
          exact ⟨g, zs, hz, by simp; omega⟩
    | _ => simp [cdrLocs] at hl

theorem cdrLocs_nodup (s : State) (f : Nat) : ∀ (v : Val) (xs : List Val),
    s.elemsAux f v = some xs → (cdrLocs s f v).Nodup := by
  induction f with
  | zero => intro v xs _; cases v <;> simp [cdrLocs]
  | succ f ih =>
    intro v xs h
    cases v with
    | pair a d m =>
      simp only [State.elemsAux] at h
      cases h' : s.elemsAux f (s.read d) with
      | none => rw [h'] at h; simp at h
      | some ys =>
        simp only [cdrLocs]
        refine List.nodup_cons.mpr ⟨fun hd => ?_, ih _ _ h'⟩
        obtain ⟨g, zs, hz, hlt⟩ := cdrLocs_shorter s f _ _ h' d hd
        have := elemsAux_det s h' hz
        subst this
        omega
    | _ => simp [cdrLocs]

theorem cdrLocs_length (s : State) (f : Nat) : ∀ (v : Val) (xs : List Val),
    s.elemsAux f v = some xs → (cdrLocs s f v).length = xs.length := by
  induction f with
  | zero => intro v xs h; cases v <;> simp_all [State.elemsAux, cdrLocs]
  | succ f ih =>
    intro v xs h
    cases v with
    | pair a d m =>
      simp only [State.elemsAux] at h
      cases h' : s.elemsAux f (s.read d) with
      | none => rw [h'] at h; simp at h
      | some ys =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp only [cdrLocs, List.length_cons, ih _ _ h']
    | _ => simp_all [State.elemsAux, cdrLocs]

theorem cdrLocs_reach (s : State) (f : Nat) : ∀ (v : Val) (l : Loc),
    l ∈ cdrLocs s f v → VReach s v l := by
  induction f with
  | zero => intro v l hl; cases v <;> simp [cdrLocs] at hl
  | succ f ih =>
    intro v l hl
    cases v with
    | pair a d m =>
      simp only [cdrLocs, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact .here (by simp [valLocs])
      · exact VReach.of_read (by simp [valLocs]) (ih _ _ hl)
    | _ => simp [cdrLocs] at hl

/-- A proper list whose locations a configuration reaches has no more elements than the
configuration has reached locations. -/
theorem elems_length_le {c : Config} {s : State} (hs : cfgState c = some s) {v : Val}
    (hv : ∀ l ∈ valLocs v, RLoc c l) {xs : List Val} (h : s.elems? v = some xs) :
    xs.length ≤ (rlocs c).length := by
  unfold State.elems? at h
  rw [← cdrLocs_length s _ v xs h]
  refine length_le_rlocs hs (cdrLocs_nodup s _ v xs h) fun l hl =>
    ⟨?_, (cdrLocs_reach s _ v l hl).rloc hs hv⟩
  obtain ⟨g, ys, hg, -⟩ := cdrLocs_shorter s _ v xs h l hl
  refine read_lt fun hu => ?_
  rw [hu] at hg
  cases g <;> simp [State.elemsAux] at hg

/-! ## Allocations -/

theorem cons_fresh (s : State) (a d : Val) (m : Bool) :
    s.cons a d m = (.pair s.store.length (s.store.length + 1) m,
      { s with store := s.store ++ [a, d] }) := by
  simp [State.cons, State.alloc]

/-- The fresh pairs of `listTail`: the store grows by two locations for each value, and the
result reaches every fresh location. -/
theorem listTail_fresh (vs : List Val) : ∀ (s : State) (t : Val),
    (∃ ext, (s.listTail vs t).2.store = s.store ++ ext) ∧
    (s.listTail vs t).2.store.length = s.store.length + 2 * vs.length ∧
    ∀ l, s.store.length ≤ l → l < (s.listTail vs t).2.store.length →
      VReach (s.listTail vs t).2 (s.listTail vs t).1 l := by
  induction vs with
  | nil =>
    intro s t
    refine ⟨⟨[], by simp [State.listTail]⟩, by simp [State.listTail], ?_⟩
    intro l h1 h2
    simp [State.listTail] at h2
    omega
  | cons x vs ih =>
    intro s t
    obtain ⟨⟨ext, he⟩, hlen, hr⟩ := ih s t
    have e : s.listTail (x :: vs) t =
        (s.listTail vs t).2.cons x (s.listTail vs t).1 true := rfl
    rw [e, cons_fresh]
    generalize hq : s.listTail vs t = q at he hlen hr
    obtain ⟨r, s1⟩ := q
    simp only at he hlen hr ⊢
    refine ⟨⟨ext ++ [x, r], by rw [he]; simp⟩, by simp [hlen]; omega, ?_⟩
    intro l h1 h2
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    have hd : l = s1.store.length ∨ l = s1.store.length + 1 ∨ l < s1.store.length := by omega
    rcases hd with rfl | rfl | hl
    · exact .here (by simp [valLocs])
    · exact .here (by simp [valLocs])
    · refine VReach.of_read (l0 := s1.store.length + 1) (by simp [valLocs]) ?_
      have hrd : ({ s1 with store := s1.store ++ [x, r] } : State).read (s1.store.length + 1) =
          r := by
        simp [State.read]
      rw [hrd]
      exact VReach.mono (ext := [x, r]) rfl (hr l h1 hl)

/-! ## Symbols -/

/-- The part of `space` that counts the distinct spellings of symbols. -/
noncomputable def symSum (c : Config) : Nat :=
  (((allVals c).filterMap symOf).eraseDups.map fun x => x.length + 1).sum

theorem space_ge (c : Config) : cfgSize c + (rlocs c).length + symSum c ≤ space c := by
  unfold space symSum
  omega

theorem le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp
      omega

theorem sym_le_symSum {c : Config} {x : Sym} (h : Val.sym x ∈ allVals c) :
    x.length + 1 ≤ symSum c := by
  unfold symSum
  apply le_sum_of_mem
  exact List.mem_map.mpr
    ⟨x, List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, h, rfl⟩), rfl⟩

end SpaceCost

end Demos.Scheme.Refinement
