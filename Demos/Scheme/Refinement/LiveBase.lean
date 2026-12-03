module

public import Demos.Scheme.Refinement.SpaceBound
public import Demos.Scheme.Refinement.CodeFootLemmas

@[expose] public section

/-! The reference's side of the bound of lemma B at one collection (part G8): the values and the
locations that a configuration holds, and the slots that the terms of `space` pay for.

Every value of `allVals c` holds only locations that `c` reaches, and the values inside it, those
of an escape's continuation, lie in `allVals c` as well (`allVals_sub`).  `cover φ m c` lists the
slots that the terms of `space c` pay for: the slot of the place of each location of `rlocs c`;
the frames of the continuation, with the pairs of the lists of values that the frames and the
arguments of a call keep (`cfgSlots`, at most `cfgSize c` slots); for each distinct spelling of
`n` bytes, its symbol, the string of the spelling, and the string's chunks (`symSlots`, at most
`2 * (n + 1)` slots); and for each distinct escape, the frames of its continuation with their
pairs (`escSlots`, at most the continuation's size).  `cover_length` bounds the length of the
cover by `2 * space c`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

namespace LiveCover

/-! ## The values inside a value -/

theorem mem_valVals_self (v : Val) : v ∈ valVals v := by
  match v with
  | .proc _ (.escape _) => exact List.mem_cons_self
  | .proc _ (.closure ..) | .proc _ (.prim _) | .bool _ | .int _ | .char _ | .sym _ | .nil
  | .unspecified | .undefined | .eof | .pair .. | .vec .. | .str .. =>
    exact List.mem_singleton_self _

mutual

/-- A value inside a value holds only values and locations that the outer value holds. -/
theorem valVals_sub : ∀ (v w : Val), w ∈ valVals v →
    (∀ u, u ∈ valVals w → u ∈ valVals v) ∧ ∀ l, l ∈ valLocs w → l ∈ valLocs v
  | .proc t (.escape k), w, hw => by
    change w ∈ Val.proc t (.escape k) :: kontVals k at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fun _ hu => hu, fun _ hl => hl⟩
    · obtain ⟨h1, h2⟩ := kontVals_sub k w hw
      exact ⟨fun u hu => List.mem_cons_of_mem _ (h1 u hu),
        fun l hl => List.mem_cons_of_mem _ (h2 l hl)⟩
  | .proc _ (.closure ..), w, hw | .proc _ (.prim _), w, hw | .bool _, w, hw | .int _, w, hw
  | .char _, w, hw | .sym _, w, hw | .nil, w, hw | .unspecified, w, hw | .undefined, w, hw
  | .eof, w, hw | .pair .., w, hw | .vec .., w, hw | .str .., w, hw => by
    rw [List.mem_singleton.mp hw]; exact ⟨fun _ hu => hu, fun _ hl => hl⟩

theorem frameVals_sub : ∀ (f : Frame) (w : Val), w ∈ frameVals f →
    (∀ u, u ∈ valVals w → u ∈ frameVals f) ∧ ∀ l, l ∈ valLocs w → l ∈ frameLocs f
  | .arg f done rest ρ, w, hw => by
    change w ∈ valVals f ++ valsVals done at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals f ++ valsVals done) ∧
      ∀ l, l ∈ valLocs w → l ∈ valLocs f ++ valsLocs done ++ exprsLits rest ++ envLocs ρ
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := valVals_sub f w hw
      exact ⟨fun u hu => List.mem_append_left _ (h1 u hu), fun l hl => by simp [h2 l hl]⟩
    · obtain ⟨h1, h2⟩ := valsVals_sub done w hw
      exact ⟨fun u hu => List.mem_append_right _ (h1 u hu), fun l hl => by simp [h2 l hl]⟩
  | .map f lists done, w, hw => by
    change w ∈ valVals f ++ valsVals lists ++ valsVals done at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals f ++ valsVals lists ++ valsVals done) ∧
      ∀ l, l ∈ valLocs w → l ∈ valLocs f ++ valsLocs lists ++ valsLocs done
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨h1, h2⟩ := valVals_sub f w hw
        exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [h2 l hl]⟩
      · obtain ⟨h1, h2⟩ := valsVals_sub lists w hw
        exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [h2 l hl]⟩
    · obtain ⟨h1, h2⟩ := valsVals_sub done w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [h2 l hl]⟩
  | .forEach f lists, w, hw => by
    change w ∈ valVals f ++ valsVals lists at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals f ++ valsVals lists) ∧
      ∀ l, l ∈ valLocs w → l ∈ valLocs f ++ valsLocs lists
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := valVals_sub f w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [h2 l hl]⟩
    · obtain ⟨h1, h2⟩ := valsVals_sub lists w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [h2 l hl]⟩
  | .fn .., _, hw | .branch .., _, hw | .seq .., _, hw | .assign .., _, hw | .define _, _, hw
  | .top .., _, hw => absurd hw List.not_mem_nil

theorem kontVals_sub : ∀ (k : List Frame) (w : Val), w ∈ kontVals k →
    (∀ u, u ∈ valVals w → u ∈ kontVals k) ∧ ∀ l, l ∈ valLocs w → l ∈ kontLocs k
  | [], _, hw => absurd hw List.not_mem_nil
  | f :: k, w, hw => by
    change w ∈ frameVals f ++ kontVals k at hw
    change (∀ u, u ∈ valVals w → u ∈ frameVals f ++ kontVals k) ∧
      ∀ l, l ∈ valLocs w → l ∈ frameLocs f ++ kontLocs k
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := frameVals_sub f w hw
      exact ⟨fun u hu => List.mem_append_left _ (h1 u hu),
        fun l hl => List.mem_append_left _ (h2 l hl)⟩
    · obtain ⟨h1, h2⟩ := kontVals_sub k w hw
      exact ⟨fun u hu => List.mem_append_right _ (h1 u hu),
        fun l hl => List.mem_append_right _ (h2 l hl)⟩

theorem valsVals_sub : ∀ (vs : List Val) (w : Val), w ∈ valsVals vs →
    (∀ u, u ∈ valVals w → u ∈ valsVals vs) ∧ ∀ l, l ∈ valLocs w → l ∈ valsLocs vs
  | [], _, hw => absurd hw List.not_mem_nil
  | v :: vs, w, hw => by
    change w ∈ valVals v ++ valsVals vs at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals v ++ valsVals vs) ∧
      ∀ l, l ∈ valLocs w → l ∈ valLocs v ++ valsLocs vs
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := valVals_sub v w hw
      exact ⟨fun u hu => List.mem_append_left _ (h1 u hu),
        fun l hl => List.mem_append_left _ (h2 l hl)⟩
    · obtain ⟨h1, h2⟩ := valsVals_sub vs w hw
      exact ⟨fun u hu => List.mem_append_right _ (h1 u hu),
        fun l hl => List.mem_append_right _ (h2 l hl)⟩

end

theorem mem_valsVals {v : Val} {vs : List Val} (hv : v ∈ vs) : v ∈ valsVals vs := by
  induction vs with
  | nil => exact absurd hv List.not_mem_nil
  | cons u vs ih =>
    change v ∈ valVals u ++ valsVals vs
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ (mem_valVals_self _)
    · exact List.mem_append_right _ (ih hv)

/-! ## The values and the locations of a configuration -/

/-- A value that a configuration holds outside the store holds values that it holds and locations
among its roots. -/
theorem cfgVals_sub {c : Config} {w : Val} (hw : w ∈ cfgVals c) :
    (∀ u, u ∈ valVals w → u ∈ cfgVals c) ∧ ∀ l, l ∈ valLocs w → l ∈ cfgRoots c := by
  cases c with
  | eval e ρ k s =>
    obtain ⟨h1, h2⟩ := kontVals_sub k w hw
    exact ⟨h1, fun l hl => by simp [cfgRoots, h2 l hl]⟩
  | apply f args k s =>
    change w ∈ valVals f ++ valsVals args ++ kontVals k at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals f ++ valsVals args ++ kontVals k) ∧ _
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨h1, h2⟩ := valVals_sub f w hw
        exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [cfgRoots, h2 l hl]⟩
      · obtain ⟨h1, h2⟩ := valsVals_sub args w hw
        exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [cfgRoots, h2 l hl]⟩
    · obtain ⟨h1, h2⟩ := kontVals_sub k w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [cfgRoots, h2 l hl]⟩
  | ret v k s =>
    change w ∈ valVals v ++ kontVals k at hw
    change (∀ u, u ∈ valVals w → u ∈ valVals v ++ kontVals k) ∧ _
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2⟩ := valVals_sub v w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [cfgRoots, h2 l hl]⟩
    · obtain ⟨h1, h2⟩ := kontVals_sub k w hw
      exact ⟨fun u hu => by simp [h1 u hu], fun l hl => by simp [cfgRoots, h2 l hl]⟩
  | halt v s =>
    obtain ⟨h1, h2⟩ := valVals_sub v w hw
    exact ⟨h1, fun l hl => by simp [cfgRoots, h2 l hl]⟩
  | fault f => exact absurd hw List.not_mem_nil

theorem mem_rlocs {c : Config} {s : State} (hs : cfgState c = some s) {l : Loc} :
    l ∈ rlocs c ↔ l < s.store.length ∧ RLoc c l := by
  unfold rlocs; rw [hs]; simp [List.mem_filter, List.mem_range]

theorem read_mem {c : Config} {s : State} (hs : cfgState c = some s) {l : Loc}
    (hl : l ∈ rlocs c) : s.read l ∈ allVals c := by
  unfold allVals; rw [hs]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, mem_valVals_self _⟩)

theorem cfgVals_mem {c : Config} {v : Val} (hv : v ∈ cfgVals c) : v ∈ allVals c := by
  unfold allVals; exact List.mem_append_left _ hv

/-- A value of `allVals c` holds values of `allVals c` and locations that `c` reaches. -/
theorem allVals_sub {c : Config} {w : Val} (hw : w ∈ allVals c) :
    (∀ u, u ∈ valVals w → u ∈ allVals c) ∧ ∀ l, l ∈ valLocs w → RLoc c l := by
  unfold allVals at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨h1, h2⟩ := cfgVals_sub hw
    exact ⟨fun u hu => cfgVals_mem (h1 u hu), fun l hl => .root (h2 l hl)⟩
  · cases hs : cfgState c with
    | none => rw [hs] at hw; exact absurd hw List.not_mem_nil
    | some s =>
      rw [hs] at hw
      obtain ⟨l, hl, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨h1, h2⟩ := valVals_sub _ w hw
      refine ⟨fun u hu => ?_, fun l' hl' => .step ((mem_rlocs hs).mp hl).2 hs (h2 l' hl')⟩
      unfold allVals; rw [hs]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, h1 u hu⟩)

theorem lookup_mem : ∀ {l : List (Sym × Loc)} {x : Sym} {y : Loc}, l.lookup x = some y →
    y ∈ l.map Prod.snd
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, x, y, h => by
    unfold List.lookup at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- The location of a top-level variable is a root. -/
theorem global_root {c : Config} {s : State} (hs : cfgState c = some s) {x : Sym} {l : Loc}
    (hx : s.global x = some l) : RLoc c l := by
  have hm := lookup_mem hx
  refine .root ?_
  cases c with
  | eval e ρ k s' => cases hs; simp [cfgRoots, hm]
  | apply f args k s' => cases hs; simp [cfgRoots, hm]
  | ret v k s' => cases hs; simp [cfgRoots, hm]
  | halt v s' => cases hs; simp [cfgRoots, hm]
  | fault f => cases hs

/-! ## The spellings and the escapes that `space` counts -/

/-- The distinct spellings of the symbols that `c` holds. -/
noncomputable def spellings (c : Config) : List Sym :=
  open Classical in ((allVals c).filterMap symOf).eraseDups

/-- The distinct escapes, identities with continuations, that `c` holds. -/
noncomputable def escapes (c : Config) : List (Loc × List Frame) :=
  open Classical in ((allVals c).filterMap escOf).eraseDups

theorem space_eq (c : Config) :
    space c = cfgSize c + (rlocs c).length + ((spellings c).map fun x => x.length + 1).sum +
      ((escapes c).map fun e => kontSize e.2).sum := rfl

theorem mem_spellings {c : Config} {x : Sym} (hx : Val.sym x ∈ allVals c) : x ∈ spellings c := by
  unfold spellings
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)

open Classical in
theorem mem_escapes {c : Config} {t : Loc} {k : List Frame} (hx : Val.proc t (.escape k) ∈ allVals c) :
    (t, k) ∈ escapes c := by
  unfold escapes
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)

/-! ## The slots that the terms of `space` pay for -/

/-- The slots of the continuation `k` from the frame word `w`: each frame's slot, the frame `E_FNV`
below an operand frame, and the pairs of the lists of values that the frames keep. -/
def kontSlots (h : Array Slot) (w : UInt64) : List Frame → List Nat
  | [] => []
  | .fn .. :: k => refIdx w :: kontSlots h (h[refIdx w]!).a k
  | .arg _ done _ _ :: k =>
    refIdx w :: refIdx (h[refIdx w]!).a :: chainSlots h Slot.b done.length (h[refIdx w]!).d ++
      kontSlots h (h[refIdx (h[refIdx w]!).a]!).a k
  | .branch .. :: k => refIdx w :: kontSlots h (h[refIdx w]!).a k
  | .seq .. :: k => refIdx w :: kontSlots h (h[refIdx w]!).a k
  | .assign .. :: k => refIdx w :: kontSlots h (h[refIdx w]!).a k
  | .define _ :: k => refIdx w :: kontSlots h (h[refIdx w]!).a k
  | .top .. :: _ => [refIdx w]
  | .map _ lists done :: k =>
    refIdx w :: chainSlots h Slot.b lists.length (h[refIdx w]!).c ++
      chainSlots h Slot.b done.length (h[refIdx w]!).d ++ kontSlots h (h[refIdx w]!).a k
  | .forEach _ lists :: k =>
    refIdx w :: chainSlots h Slot.b lists.length (h[refIdx w]!).c ++ kontSlots h (h[refIdx w]!).a k

/-- The slots of the registers of a configuration: the frames of its continuation, and for a call,
the pairs of its arguments. -/
def cfgSlots (m : Machine) : Config → List Nat
  | .eval _ _ k _ => kontSlots m.heap m.k k
  | .ret _ k _ => kontSlots m.heap m.k k
  | .apply _ args k _ => chainSlots m.heap Slot.b args.length m.args ++ kontSlots m.heap m.k k
  | _ => []

open Classical in
/-- The slots of the spelling `x`: its symbol, the string of the spelling, and the string's
chunks. -/
noncomputable def symSlots (h : Array Slot) (t : Nat) (x : Sym) : List Nat :=
  if hx : ∃ i, SymAt h t (ref i) i x then
    Classical.choose hx :: refIdx (h[Classical.choose hx]!).a ::
      chainSlots h Slot.a ((x.length + 23) / 24) (h[refIdx (h[Classical.choose hx]!).a]!).b
  else []

/-- The slots of the frames of an escape's continuation. -/
def escSlots (φ : LocMap) (h : Array Slot) (e : Loc × List Frame) : List Nat :=
  match φ e.1 with
  | some (.obj i) => kontSlots h (h[i]!).a e.2
  | _ => []

/-- The slots that the terms of `space c` pay for. -/
noncomputable def cover (φ : LocMap) (m : Machine) (c : Config) : List Nat :=
  (rlocs c).filterMap (fun l => (φ l).bind Place.slot) ++ cfgSlots m c ++
    (spellings c).flatMap (symSlots m.heap m.top.toNat) ++ (escapes c).flatMap (escSlots φ m.heap)

/-! ## The length of the cover -/

theorem chainSlots_length (h : Array Slot) (link : Slot → UInt64) :
    ∀ (n : Nat) (w : UInt64), (chainSlots h link n w).length ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, w => by
    unfold chainSlots
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (chainSlots_length h link n _)

theorem kontSlots_length (h : Array Slot) : ∀ (w : UInt64) (k : List Frame),
    (kontSlots h w k).length ≤ kontSize k
  | _, [] => Nat.le_refl 0
  | w, f :: k => by
    have hk := fun w' => kontSlots_length h w' k
    cases f with
    | fn args ρ =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons]; have := hk (h[refIdx w]!).a
      omega
    | arg f done rest ρ =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons, List.length_append]
      have := hk (h[refIdx (h[refIdx w]!).a]!).a
      have := chainSlots_length h Slot.b done.length (h[refIdx w]!).d
      omega
    | branch t e ρ =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons]; have := hk (h[refIdx w]!).a
      omega
    | seq cmds last ρ =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons]; have := hk (h[refIdx w]!).a
      omega
    | assign x ρ =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons]; have := hk (h[refIdx w]!).a
      omega
    | define x =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons]; have := hk (h[refIdx w]!).a
      omega
    | top pending rest =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons, List.length_nil]
      omega
    | map f lists done =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons, List.length_append]
      have := hk (h[refIdx w]!).a
      have := chainSlots_length h Slot.b lists.length (h[refIdx w]!).c
      have := chainSlots_length h Slot.b done.length (h[refIdx w]!).d
      omega
    | forEach f lists =>
      simp only [kontSlots, kontSize, frameSize, List.length_cons, List.length_append]
      have := hk (h[refIdx w]!).a
      have := chainSlots_length h Slot.b lists.length (h[refIdx w]!).c
      omega

theorem cfgSlots_length (m : Machine) (c : Config) : (cfgSlots m c).length ≤ cfgSize c := by
  cases c with
  | eval e ρ k s =>
    simp only [cfgSlots, cfgSize]; have := kontSlots_length m.heap m.k k; omega
  | ret v k s =>
    simp only [cfgSlots, cfgSize]; have := kontSlots_length m.heap m.k k; omega
  | apply f args k s =>
    simp only [cfgSlots, cfgSize, List.length_append]
    have := kontSlots_length m.heap m.k k
    have := chainSlots_length m.heap Slot.b args.length m.args
    omega
  | halt v s => simp [cfgSlots]
  | fault f => simp [cfgSlots]

theorem symSlots_length (h : Array Slot) (t : Nat) (x : Sym) :
    (symSlots h t x).length ≤ 2 * (x.length + 1) := by
  unfold symSlots
  split
  · simp only [List.length_cons]
    have := chainSlots_length h Slot.a ((x.length + 23) / 24)
      (h[refIdx (h[Classical.choose ‹∃ i, SymAt h t (ref i) i x›]!).a]!).b
    omega
  · simp

theorem escSlots_length (φ : LocMap) (h : Array Slot) (e : Loc × List Frame) :
    (escSlots φ h e).length ≤ kontSize e.2 := by
  unfold escSlots
  split
  · exact kontSlots_length h _ _
  · exact Nat.zero_le _

theorem sum_map_le {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := sum_map_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem flatMap_length_le {α β : Type} {l : List α} {g : α → List β} {F : α → Nat}
    (h : ∀ x ∈ l, (g x).length ≤ F x) : (l.flatMap g).length ≤ (l.map F).sum := by
  rw [List.length_flatMap]; exact sum_map_le h

theorem sum_map_mul {α : Type} (f : α → Nat) (n : Nat) :
    ∀ l : List α, (l.map fun x => n * f x).sum = n * (l.map f).sum
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_mul f n l, Nat.mul_add]

/-- The cover has at most twice the space's slots. -/
theorem cover_length (φ : LocMap) (m : Machine) (c : Config) :
    (cover φ m c).length ≤ 2 * space c := by
  unfold cover
  rw [space_eq]
  simp only [List.length_append]
  have h1 := List.length_filterMap_le (fun l => (φ l).bind Place.slot) (rlocs c)
  have h2 := cfgSlots_length m c
  have h3 : ((spellings c).flatMap (symSlots m.heap m.top.toNat)).length ≤
      2 * ((spellings c).map fun x => x.length + 1).sum := by
    rw [← sum_map_mul]
    exact flatMap_length_le fun x _ => symSlots_length _ _ x
  have h4 : ((escapes c).flatMap (escSlots φ m.heap)).length ≤
      ((escapes c).map fun e => kontSize e.2).sum :=
    flatMap_length_le fun e _ => escSlots_length φ m.heap e
  omega

end LiveCover

end Demos.Scheme.Refinement
