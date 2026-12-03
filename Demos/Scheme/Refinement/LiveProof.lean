module

public import Demos.Scheme.Refinement.LiveBase
public import Demos.Scheme.Refinement.EvalBase

@[expose] public section

/-! The bound of lemma B at one collection (part G8): `liveBound` proves `LiveBound`.

A live slot is reached from a root through traced fields.  `XW` lists the words whose slots the
proof explains: a word whose slots lie in the program's slots `P`; the word of a value of
`allVals c`; a continuation whose slots lie in the cover and whose values and locations `c` holds;
the frame `E_FNV` below an operand frame; an environment of locations that `c` reaches; a list of
values of the machine's own work whose pairs lie in the cover; the header of a string or a vector
whose chunks lie in the cover; and such a chain of chunks, whose traced payload words are 0 or
words of values of `allVals c`.  `SlotOk j` states that slot `j` lies in `P` and is in use, or lies
in the cover with every traced field a word of `XW`.  The registers of the roots are words of `XW`
(`Ctx.roots`), a symbol with the flag `ASSIGNED` lies in `P`, and an edge from a slot of `SlotOk`
leads to a slot of `SlotOk` (`Ctx.edge_ok`), the top-level value of a symbol of `P` being the
content of a location that `c` reaches.  So every live slot lies in `P` or in the cover, whose
length is at most `2 * space c` (`cover_length`).

The proof assumes nothing of the map but `ConfigRep`: a live slot outside `P` that holds a place is
reached through a relation that names the place for a location that `c` reaches, and the places of
other locations lie on other slots. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError)

namespace LiveCover

/-! ## Words and traced fields -/

local instance tracedDec (k : UInt64) (f : Fin 4) : Decidable (Traced k f) :=
  inferInstanceAs (Decidable (tracedFields k &&& tracedBit f ≠ 0))

theorem points_obj {h : Array Slot} {t : Nat} {w : UInt64} {i j : Nat} (ho : Obj t w i)
    (ht : t ≤ 2 ^ 61) (hj : PointsTo h t w j) : j = i :=
  (ref_inj (by have := hj.2.2.1; omega) ho.lt).mp (hj.1.symm.trans ho.1)

theorem no_points_tag {h : Array Slot} {t : Nat} {w : UInt64} {j : Nat} (ht : t ≤ 2 ^ 61)
    (hw : w &&& 7 ≠ 1) : ¬ PointsTo h t w j := fun hj =>
  ne_ref_of_tag hw (by have := hj.2.2.1; omega) hj.1

theorem no_points_none {h : Array Slot} {t : Nat} {j : Nat} (ht : t ≤ 2 ^ 61) :
    ¬ PointsTo h t NONE j := fun hj =>
  ref_ne_none hj.2.1 (by have := hj.2.2.1; omega) hj.1.symm

theorem no_points_zero {h : Array Slot} {t : Nat} {j : Nat} (ht : t ≤ 2 ^ 61) :
    ¬ PointsTo h t 0 j := fun hj =>
  ref_ne_zero (by have := hj.2.2.1; omega) hj.1.symm

theorem traced_three_iff {w : UInt64}
    (hk : kindByte w = K_PAIR ∨ kindByte w = K_SYMBOL ∨ kindByte w = K_CELL ∨
      kindByte w = K_CLOSURE) {f : Fin 4} : Traced w f ↔ f.val < 2 := by
  unfold Traced; rw [GcRel.tracedFields_three hk]; revert f; decide

theorem traced_text_iff {w : UInt64} (hk : kindByte w = K_STRING ∨ kindByte w = K_VECTOR)
    {f : Fin 4} : Traced w f ↔ f = 1 := by
  have e : tracedFields w = 2 := by
    rcases hk with h | h <;> simp +decide only [tracedFields, h, ↓reduceIte]
  unfold Traced; rw [e]; revert f; decide

/-- The traced fields of a frame do not depend on its count. -/
theorem traced_frame {sub n : UInt64} (hs : sub < 256) {f : Fin 4} :
    Traced (mkKind K_FRAME sub n) f ↔ Traced (mkKind K_FRAME sub 0) f := by
  have hs' : sub < 65536 := by have : sub.toNat < 256 := hs; show sub.toNat < 65536; omega
  unfold Traced
  rw [GcRel.tracedFields_congr (w' := mkKind K_FRAME sub 0)
    (by rw [kindByte_mkKind (by decide) hs', kindByte_mkKind (by decide) hs'])
    (by rw [subOf_mkKind (by decide) hs, subOf_mkKind (by decide) hs])]

/-- A chunk of a string's bytes has only its link traced. -/
theorem traced_bytes {mu : Bool} {kind : UInt64} (hk : chunkOk CH_BYTES mu kind) {f : Fin 4}
    (hf : Traced kind f) : f = 0 := by
  unfold chunkOk at hk; subst hk; revert f; cases mu <;> decide

theorem kindByte_frame' {sub n : UInt64} (hs : sub < 256) :
    kindByte (mkKind K_FRAME sub n) = K_FRAME :=
  kindByte_mkKind (by decide) (by have : sub.toNat < 256 := hs; show sub.toNat < 65536; omega)

theorem subOf_frame {sub n : UInt64} (hs : sub < 256) : subOf (mkKind K_FRAME sub n) = sub :=
  subOf_mkKind (by decide) hs

theorem ChunkList.true' {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs → ChunkList h t (fun _ => True) w cs
  | _, [], _ => trivial
  | _, _ :: _, ⟨ho, hk, _, hr⟩ => ⟨ho, hk, trivial, ChunkList.true' hr⟩

theorem chainSlots_ref {h : Array Slot} {link : Slot → UInt64} {n i : Nat} (h1 : 1 ≤ i)
    (hi : i < 2 ^ 61) : chainSlots h link (n + 1) (ref i) = i :: chainSlots h link n (link h[i]!) := by
  rw [chainSlots, ite_eq_right (ref_ne_none h1 hi), refIdx_ref hi]

theorem refIdx_obj {t : Nat} {w : UInt64} {i : Nat} (ho : Obj t w i) : refIdx w = i := by
  rw [ho.1]; exact refIdx_ref ho.lt

/-- The place of payload word `3 k + f - 1` of a vector, in chunk `k`. -/
theorem vec_field {cs : List Nat} {k : Nat} (hk : k < cs.length) {f : Fin 4} (hf : f ≠ 0) :
    Place.field cs[(3 * k + (f.val - 1)) / 3]! ⟨(3 * k + (f.val - 1)) % 3 + 1, by omega⟩ =
      Place.field cs[k] f := by
  have hf' : f.val ≠ 0 := fun e => hf (Fin.ext e)
  have h4 := f.isLt
  have h1 : (3 * k + (f.val - 1)) / 3 = k := by omega
  have h2 : (⟨(3 * k + (f.val - 1)) % 3 + 1, by omega⟩ : Fin 4) = f := Fin.ext (by simp; omega)
  rw [h2, h1, getElem!_pos cs k hk]

theorem vec_payload (h : Array Slot) {cs : List Nat} {k : Nat} (hk : k < cs.length) {f : Fin 4}
    (hf : f ≠ 0) : payload h cs (3 * k + (f.val - 1)) = (h[cs[k]]!).field f := by
  have hf' : f.val ≠ 0 := fun e => hf (Fin.ext e)
  have h4 := f.isLt
  have h1 : (3 * k + (f.val - 1)) / 3 = k := by omega
  have h2 : (⟨(3 * k + (f.val - 1)) % 3 + 1, by omega⟩ : Fin 4) = f := Fin.ext (by simp; omega)
  unfold payload
  rw [h2, h1, getElem!_pos cs k hk]

/-! ## The words that the proof explains -/

section

variable (φ : LocMap) (m : Machine) (c : Config) (P : List Nat)

/-- The continuation `k` from the word `w` has its slots in the cover, its values in `allVals c`,
and its locations reached by `c`. -/
def KOk (w : UInt64) (k : List Frame) : Prop :=
  (∀ x ∈ kontSlots m.heap w k, x ∈ cover φ m c) ∧ (∀ v ∈ kontVals k, v ∈ allVals c) ∧
    ∀ l ∈ kontLocs k, RLoc c l

/-- The chain of chunks from `w` lies in the cover, ends at `NONE`, and its traced payload words
are 0 or words of values of `allVals c`. -/
def ChainOk (w : UInt64) : Prop :=
  ∃ cs, ChunkList m.heap m.top.toNat (fun _ => True) w cs ∧ ChunkEnd m.heap w cs ∧
    (∀ x ∈ cs, x ∈ cover φ m c) ∧
    ∀ x ∈ cs, ∀ f : Fin 4, f ≠ 0 → Traced (m.heap[x]!).kind f →
      (m.heap[x]!).field f = 0 ∨
        ∃ v ∈ allVals c, ValRep φ m.heap m.top.toNat TopR ((m.heap[x]!).field f) v

/-- The words whose slots the proof explains. -/
def XW (w : UInt64) : Prop :=
  (∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P) ∨
  (∃ v ∈ allVals c, ValRep φ m.heap m.top.toNat TopR w v) ∨
  (∃ k, KontRep φ m.heap m.top.toNat TopR w k ∧ KOk φ m c w k) ∨
  (∃ j l f k, FrameAt m.heap m.top.toNat w j E_FNV l ∧ j ∈ cover φ m c ∧ f ∈ allVals c ∧
    ValRep φ m.heap m.top.toNat TopR (m.heap[j]!).b f ∧
    KontRep φ m.heap m.top.toNat TopR (m.heap[j]!).a k ∧ KOk φ m c (m.heap[j]!).a k) ∨
  (∃ ρ, EnvRep φ m.heap m.top.toNat w ρ ∧ ∀ l ∈ envLocs ρ, RLoc c l) ∨
  (∃ vs, ArgList φ m.heap m.top.toNat TopR w vs ∧
    (∀ x ∈ chainSlots m.heap Slot.b vs.length w, x ∈ cover φ m c) ∧ ∀ v ∈ vs, v ∈ allVals c) ∨
  (∃ j, Obj m.top.toNat w j ∧ j ∈ cover φ m c ∧
    (kindByte (m.heap[j]!).kind = K_STRING ∨ kindByte (m.heap[j]!).kind = K_VECTOR) ∧
    ChainOk φ m c (m.heap[j]!).b) ∨
  ChainOk φ m c w

/-- Slot `j` lies in `P` and is in use, or lies in the cover with every traced field explained. -/
def SlotOk (j : Nat) : Prop :=
  (j ∈ P ∧ Used m.heap m.top.toNat j) ∨
    (j ∈ cover φ m c ∧ ∀ f, Traced (m.heap[j]!).kind f → XW φ m c P ((m.heap[j]!).field f))

end

variable {φ : LocMap} {m : Machine} {c : Config} {P : List Nat}

theorem XW.prog {w : UInt64} (h : ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P) :
    XW φ m c P w := Or.inl h

theorem XW.val {w : UInt64} {v : Val} (hv : v ∈ allVals c)
    (h : ValRep φ m.heap m.top.toNat TopR w v) : XW φ m c P w := Or.inr (Or.inl ⟨v, hv, h⟩)

theorem XW.kont {w : UInt64} {k : List Frame} (h : KontRep φ m.heap m.top.toNat TopR w k)
    (hok : KOk φ m c w k) : XW φ m c P w := Or.inr (Or.inr (Or.inl ⟨k, h, hok⟩))

theorem XW.fnv {w : UInt64} {j : Nat} {l : UInt64} {f : Val} {k : List Frame}
    (hfr : FrameAt m.heap m.top.toNat w j E_FNV l) (hj : j ∈ cover φ m c) (hf : f ∈ allVals c)
    (hv : ValRep φ m.heap m.top.toNat TopR (m.heap[j]!).b f)
    (hk : KontRep φ m.heap m.top.toNat TopR (m.heap[j]!).a k) (hok : KOk φ m c (m.heap[j]!).a k) :
    XW φ m c P w := Or.inr (Or.inr (Or.inr (Or.inl ⟨j, l, f, k, hfr, hj, hf, hv, hk, hok⟩)))

theorem XW.env {w : UInt64} {ρ : Env} (h : EnvRep φ m.heap m.top.toNat w ρ)
    (hl : ∀ l ∈ envLocs ρ, RLoc c l) : XW φ m c P w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, h, hl⟩))))

theorem XW.args {w : UInt64} {vs : List Val} (h : ArgList φ m.heap m.top.toNat TopR w vs)
    (hs : ∀ x ∈ chainSlots m.heap Slot.b vs.length w, x ∈ cover φ m c)
    (hv : ∀ v ∈ vs, v ∈ allVals c) : XW φ m c P w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨vs, h, hs, hv⟩)))))

theorem XW.head {w : UInt64} {j : Nat} (ho : Obj m.top.toNat w j) (hj : j ∈ cover φ m c)
    (hk : kindByte (m.heap[j]!).kind = K_STRING ∨ kindByte (m.heap[j]!).kind = K_VECTOR)
    (hch : ChainOk φ m c (m.heap[j]!).b) : XW φ m c P w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, ho, hj, hk, hch⟩))))))

theorem XW.chain {w : UInt64} (h : ChainOk φ m c w) : XW φ m c P w :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem codeRep_at {h : Array Slot} {t : Nat} {N : Nat → Prop} {K : Nat → UInt64 → Const → Prop}
    {σ : List Var} {w : UInt64} {e : Expr} (hc : CodeRep h t N K σ w e) :
    ∃ i sub, sub < 65536 ∧ CodeAt h N w i sub := by
  cases hc with
  | const ha => exact ⟨_, _, by decide, ha⟩
  | lref ha => exact ⟨_, _, by decide, ha⟩
  | gref ha => exact ⟨_, _, by decide, ha⟩
  | lset ha => exact ⟨_, _, by decide, ha⟩
  | gset ha => exact ⟨_, _, by decide, ha⟩
  | ite ha => exact ⟨_, _, by decide, ha⟩
  | lam ha => exact ⟨_, _, by decide, ha⟩
  | app ha => exact ⟨_, _, by decide, ha⟩

theorem xw_ite {φ : LocMap} {m : Machine} {c : Config} {P : List Nat} (ht : m.top.toNat ≤ 2 ^ 61)
    {b : Bool} {r : UInt64} (h : b = true → XW φ m c P r) : XW φ m c P (if b then r else 0) := by
  cases b
  · exact Or.inl fun j hj => absurd hj (no_points_zero ht)
  · exact h rfl

/-! ## The context of the proof -/

/-- The hypotheses of `LiveBound` at a configuration with the state `s`. -/
structure Ctx (φ : LocMap) (m : Machine) (c : Config) (P : List Nat) (s : State) : Prop where
  ok : EvalOk φ TopR m s
  st : cfgState c = some s
  prog : ProgSlots m P
  pad : VecPadAll m
  ends : ChunkEndAll m

section Ctx

variable {s : State} (C : Ctx φ m c P s)

include C

theorem Ctx.top61 : m.top.toNat ≤ 2 ^ 61 := C.ok.inv.top_le61

/-- The slot of the place of a location that `c` reaches lies in the cover. -/
theorem Ctx.cover_of {l : Loc} {p : Place} {i : Nat} (hl : RLoc c l) (hp : φ l = some p)
    (hi : p.slot = some i) : i ∈ cover φ m c := by
  have hr : l ∈ rlocs c := (mem_rlocs C.st).mpr ⟨(C.ok.store l p hp).1, hl⟩
  unfold cover
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  exact List.mem_filterMap.mpr ⟨l, hr, by rw [hp]; exact hi⟩

/-- The content of a location that `c` reaches, at a field place. -/
theorem Ctx.field_val {l : Loc} {i : Nat} {f : Fin 4} (hl : RLoc c l)
    (hp : φ l = some (.field i f)) :
    s.read l ∈ allVals c ∧ ValRep φ m.heap m.top.toNat TopR ((m.heap[i]!).field f) (s.read l) := by
  obtain ⟨hlt, hv⟩ := C.ok.store l _ hp
  exact ⟨read_mem C.st ((mem_rlocs C.st).mpr ⟨hlt, hl⟩), hv⟩

/-- The top-level value of a symbol in use is explained. -/
theorem Ctx.sym_b {i : Nat} (hu : Used m.heap m.top.toNat i)
    (hk : kindByte (m.heap[i]!).kind = K_SYMBOL) : XW φ m c P ((m.heap[i]!).field 1) := by
  obtain ⟨x, hx, -⟩ := C.ok.symsWf i hu.1 hu.2.1 hk
  rcases C.ok.globals i x hx with ⟨hb, -, -⟩ | ⟨l, hgl, hpl⟩
  · refine XW.prog fun j hj => absurd hj (no_points_tag C.top61 ?_)
    show (m.heap[i]!).b &&& 7 ≠ 1
    rw [hb]; decide
  · obtain ⟨h1, h2⟩ := C.field_val (global_root C.st hgl) hpl
    exact XW.val h1 h2

theorem Ctx.codeAt_prog {N : Nat → Prop} {w : UInt64} {i : Nat}
    {sub : UInt64} (hc : CodeAt m.heap N w i sub) (hs : sub < 65536) :
    ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P := by
  intro j hj
  obtain ⟨hw, h1, hNi, h24, n, hn⟩ := hc
  have e : j = i := (ref_inj (by have := hj.2.2.1; have := C.top61; omega) (by omega)).mp
    (hj.1.symm.trans hw)
  subst e
  exact C.prog.code j hj.2 (by rw [hn]; exact kindByte_mkKind (by decide) hs)

theorem Ctx.runCode {σ : List Var} {w : UInt64} {e : Expr}
    (hc : RunCode φ m.heap m.top.toNat σ w e) : ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P := by
  obtain ⟨N, -, hc⟩ := hc
  obtain ⟨i, sub, hs, ha⟩ := codeRep_at hc
  exact C.codeAt_prog ha hs

theorem Ctx.runChain {σ : List Var} {w : UInt64} {es : List Expr}
    (hc : RunChain φ m.heap m.top.toNat σ w es) :
    ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P := by
  obtain ⟨N, -, hc⟩ := hc
  cases hc with
  | nil => exact fun j hj => absurd hj (no_points_none C.top61)
  | cons ha _ _ => exact C.codeAt_prog ha (by decide)

theorem Ctx.runTopChain {w : UInt64} {fs : List TopForm}
    (hc : RunTopChain φ m.heap m.top.toNat w fs) :
    ∀ j, PointsTo m.heap m.top.toNat w j → j ∈ P := by
  obtain ⟨N, -, hc⟩ := hc
  cases hc with
  | nil => exact fun j hj => absurd hj (no_points_none C.top61)
  | cons ha _ _ => exact C.codeAt_prog ha (by decide)

/-- Field `f` of a frame of subkind `sub` that `ProgSlots.frames` names refers into `P`. -/
theorem Ctx.frame_prog {w : UInt64} {i : Nat} {sub l : UInt64}
    (hfr : FrameAt m.heap m.top.toNat w i sub l) (hs : sub < 256) {f : Fin 4}
    (hf : sub = E_TOP ∧ f = 2 ∨ (sub = E_GSET ∨ sub = E_GDEF) ∧ f = 1) :
    XW φ m c P ((m.heap[i]!).field f) := by
  have hk : kindByte (m.heap[i]!).kind = K_FRAME := by rw [hfr.2]; exact kindByte_frame' hs
  refine XW.prog fun j hj => C.prog.frames i (hfr.1.used (by rw [hk]; decide)) hk f ?_ j hj
  rw [hfr.2, subOf_frame hs]
  exact hf

/-! ## The slots of the explained words -/

theorem Ctx.val_slot {w : UInt64} {v : Val} (hv : ValRep φ m.heap m.top.toNat TopR w v)
    (hva : v ∈ allVals c) {j : Nat} (hj : PointsTo m.heap m.top.toNat w j) : SlotOk φ m c P j := by
  have htag := hv.class.1
  have hlocs := (allVals_sub hva).2
  have ht := C.top61
  cases hv with
  | bool b => exact absurd hj (no_points_tag ht (by rw [htag]; exact (by decide : (2 : UInt64) ≠ 1)))
  | int _ _ => exact absurd hj (no_points_tag ht (by rw [htag]; exact (by decide : (0 : UInt64) ≠ 1)))
  | char _ => exact absurd hj (no_points_tag ht (by rw [htag]; exact (by decide : (3 : UInt64) ≠ 1)))
  | nil => exact absurd hj (no_points_tag ht (by rw [htag]; decide))
  | unspecified => exact absurd hj (no_points_tag ht (by rw [htag]; decide))
  | undefined => exact absurd hj (no_points_tag ht (by rw [htag]; decide))
  | eof => exact absurd hj (no_points_tag ht (by rw [htag]; decide))
  | prim _ _ => exact absurd hj (no_points_tag ht (by rw [htag]; exact (by decide : (4 : UInt64) ≠ 1)))
  | @pair w i la ld mu n ho hk hla hld =>
    rw [points_obj ho ht hj]
    have hkb : kindByte (m.heap[i]!).kind = K_PAIR := by rw [hk]; exact kindByte_pairKind _ _
    have hra : RLoc c la := hlocs la (by simp [valLocs])
    have hrd : RLoc c ld := hlocs ld (by simp [valLocs])
    refine Or.inr ⟨C.cover_of hra hla rfl, fun f hf => ?_⟩
    have hf2 := (traced_three_iff (Or.inl hkb)).mp hf
    match f, hf2 with
    | 0, _ =>
      obtain ⟨h1, h2⟩ := C.field_val hra hla
      exact XW.val h1 h2
    | 1, _ =>
      obtain ⟨h1, h2⟩ := C.field_val hrd hld
      exact XW.val h1 h2
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  | @vec w i cs tag ls mu hs htg hls =>
    rw [points_obj hs.1 ht hj]
    have hkb : kindByte (m.heap[i]!).kind = K_VECTOR := by
      rw [hs.2.1]; exact kindByte_flagged _ _ (by decide)
    have hu : Used m.heap m.top.toNat i := hs.1.used (by rw [hkb]; decide)
    have hlen := hs.2.2.2.2.1
    have hcl := hs.2.2.2.2.2
    have ha : (m.heap[i]!).a.toNat = ls.length := by
      rw [hs.2.2.1, toNat_ofNat_lt (by have := hs.2.2.2.1; omega)]
    have hend : ChunkEnd m.heap (m.heap[i]!).b cs :=
      C.ends i hu (Or.inr hkb) cs (by rw [chunkCount_vec hkb, ha]; exact hlen) (ChunkList.true' hcl)
    have hmem : ∀ j < ls.length, RLoc c ls[j]! := fun j hj' => hlocs _ (by
      simp only [valLocs]
      exact List.mem_cons_of_mem _ (by rw [getElem!_pos ls j hj']; exact List.getElem_mem _))
    refine Or.inr ⟨C.cover_of (hlocs tag (by simp [valLocs])) htg rfl, fun f hf => ?_⟩
    rw [(traced_text_iff (Or.inr hkb)).mp hf]
    refine XW.chain ⟨cs, ChunkList.true' hcl, hend, fun x hx => ?_, fun x hx f hf0 _ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h3 : 3 * k + (1 - 1) < ls.length := by omega
      refine C.cover_of (hmem _ h3) (hls _ h3) ?_
      show some cs[(3 * k + (1 - 1)) / 3]! = some cs[k]
      rw [show (3 * k + (1 - 1)) / 3 = k by omega, getElem!_pos cs k hk]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      by_cases hlt : 3 * k + (f.val - 1) < ls.length
      · have hp := hls _ hlt
        rw [vec_field hk hf0] at hp
        obtain ⟨h1, h2⟩ := C.field_val (hmem _ hlt) hp
        exact Or.inr ⟨_, h1, h2⟩
      · left
        have hf4 := f.isLt
        rw [← vec_payload m.heap hk hf0]
        exact C.pad i hu hkb cs (by rw [ha]; exact hlen) (ChunkList.true' hcl) _ (by omega)
          (by omega)
  | @str w i cs tag ls mu hs htg hls =>
    rw [points_obj hs.1 ht hj]
    have hkb : kindByte (m.heap[i]!).kind = K_STRING := by
      rw [hs.2.1]; exact kindByte_flagged _ _ (by decide)
    have hu : Used m.heap m.top.toNat i := hs.1.used (by rw [hkb]; decide)
    have hlen := hs.2.2.2.2.1
    have hcl := hs.2.2.2.2.2
    have ha : (m.heap[i]!).a.toNat = ls.length := by
      rw [hs.2.2.1, toNat_ofNat_lt (by have := hs.2.2.2.1; omega)]
    have hend : ChunkEnd m.heap (m.heap[i]!).b cs :=
      C.ends i hu (Or.inl hkb) cs (by rw [chunkCount_str hkb, ha]; exact hlen) (ChunkList.true' hcl)
    refine Or.inr ⟨C.cover_of (hlocs tag (by simp [valLocs])) htg rfl, fun f hf => ?_⟩
    rw [(traced_text_iff (Or.inl hkb)).mp hf]
    refine XW.chain ⟨cs, ChunkList.true' hcl, hend, fun x hx => ?_, fun x hx f hf0 hft => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h3 : 24 * k < ls.length := by omega
      refine C.cover_of (hlocs _ ?_) (hls _ h3) ?_
      · simp only [valLocs]
        exact List.mem_cons_of_mem _ (by rw [getElem!_pos ls _ h3]; exact List.getElem_mem _)
      · show some cs[24 * k / 24]! = some cs[k]
        rw [show 24 * k / 24 = k by omega, getElem!_pos cs k hk]
    · exact absurd (traced_bytes (ChunkList.below hcl x hx).2 hft) hf0
  | @sym w x hs =>
    obtain ⟨i, ho, hkind, j', cs, hstr, hbytes⟩ := hs
    rw [points_obj ho ht hj]
    have hkb := hkind.kindByte
    have hsa : SymAt m.heap m.top.toNat (ref i) i x := by
      rw [← ho.1]; exact ⟨ho, hkind, j', cs, hstr, hbytes⟩
    have hss : symSlots m.heap m.top.toNat x = i :: refIdx (m.heap[i]!).a ::
        chainSlots m.heap Slot.a ((x.length + 23) / 24) (m.heap[refIdx (m.heap[i]!).a]!).b := by
      have hex : ∃ i, SymAt m.heap m.top.toNat (ref i) i x := ⟨i, hsa⟩
      unfold symSlots
      rw [dite_eq_left hex, C.ok.syms _ _ x (Classical.choose_spec hex) hsa]
    have hcov : ∀ y ∈ symSlots m.heap m.top.toNat x, y ∈ cover φ m c := fun y hy => by
      unfold cover
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x, mem_spellings hva, hy⟩))
    refine Or.inr ⟨hcov i (by rw [hss]; exact List.mem_cons_self), fun f hf => ?_⟩
    have hf2 := (traced_three_iff (Or.inr (Or.inl hkb))).mp hf
    match f, hf2 with
    | 0, _ =>
      show XW φ m c P (m.heap[i]!).a
      have hjk : kindByte (m.heap[j']!).kind = K_STRING := by
        rw [hstr.2.1]; exact kindByte_flagged _ _ (by decide)
      have hu' : Used m.heap m.top.toNat j' := hstr.1.used (by rw [hjk]; decide)
      have hidx : refIdx (m.heap[i]!).a = j' := refIdx_obj hstr.1
      have hlen := hstr.2.2.2.2.1
      have hcl := hstr.2.2.2.2.2
      have ha : (m.heap[j']!).a.toNat = x.length := by
        rw [hstr.2.2.1, toNat_ofNat_lt (by have := hstr.2.2.2.1; omega)]
      have hend : ChunkEnd m.heap (m.heap[j']!).b cs :=
        C.ends j' hu' (Or.inl hjk) cs (by rw [chunkCount_str hjk, ha]; exact hlen)
          (ChunkList.true' hcl)
      refine XW.head hstr.1 (hcov j' (by rw [hss, hidx]; simp)) (Or.inl hjk)
        ⟨cs, ChunkList.true' hcl, hend, fun y hy => hcov y ?_, fun y hy f hf0 hft => ?_⟩
      · rw [hss, hidx, ← hlen, ChunkList.chainSlots_eq hcl]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
      · exact absurd (traced_bytes (ChunkList.below hcl y hy).2 hft) hf0
    | 1, _ => exact C.sym_b hsa.used hkb
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  | @closure w i tag fs r body last ρ ho hk htg hcode henv =>
    rw [points_obj ho ht hj]
    refine Or.inr ⟨C.cover_of (hlocs tag (by simp [valLocs])) htg rfl, fun f hf => ?_⟩
    rw [hk] at hf
    match f, hf with
    | 0, _ => exact XW.prog (C.runCode hcode)
    | 1, _ => exact XW.env henv fun l hl => hlocs l (by simp [valLocs, procLocs, hl])
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  | @escape w i tag k ho hk htg hkont =>
    rw [points_obj ho ht hj]
    refine Or.inr ⟨C.cover_of (hlocs tag (by simp [valLocs])) htg rfl, fun f hf => ?_⟩
    rw [hk] at hf
    match f, hf with
    | 0, _ =>
      refine XW.kont hkont ⟨fun x hx => ?_, fun u hu => (allVals_sub hva).1 u ?_,
        fun l hl => hlocs l (by simp [valLocs, procLocs, hl])⟩
      · have he : escSlots φ m.heap (tag, k) = kontSlots m.heap (m.heap[i]!).a k := by
          unfold escSlots; simp only [htg]
        unfold cover
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨(tag, k), mem_escapes hva, by rw [he]; exact hx⟩)
      · show u ∈ Val.proc tag (.escape k) :: kontVals k
        exact List.mem_cons_of_mem _ hu
    | 1, h2 => exact absurd h2 (by decide)
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)

theorem Ctx.kont_slot {w : UInt64} {k : List Frame}
    (hk : KontRep φ m.heap m.top.toNat TopR w k) (hok : KOk φ m c w k) {j : Nat}
    (hj : PointsTo m.heap m.top.toNat w j) : SlotOk φ m c P j := by
  have ht := C.top61
  obtain ⟨hcov, hvals, hlocs⟩ := hok
  cases hk with
  | nil => exact absurd hj (no_points_none ht)
  | @fn w i args ρ k l hfr hargs _ henv hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.prog (C.runChain hargs)
    | 2, _ => exact XW.env henv fun l hl => hlocs l (by simp [kontLocs, frameLocs, hl])
    | 3, h2 => exact absurd h2 (by decide)
  | @arg w i j' l f done rest ρ k hfr _ hrest henv hdone hfnv hf hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    have hw' : refIdx (m.heap[i]!).a = j' := refIdx_obj hfnv.1
    have hks : kontSlots m.heap w (.arg f done rest ρ :: k) = i :: j' ::
        (chainSlots m.heap Slot.b done.length (m.heap[i]!).d ++
          kontSlots m.heap (m.heap[j']!).a k) := by
      simp only [kontSlots, hw, hw', List.cons_append]
    have hfv : f ∈ allVals c := hvals f (by simp [kontVals, frameVals, mem_valVals_self])
    refine Or.inr ⟨hcov i (by rw [hks]; exact List.mem_cons_self), fun g hg => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hg
    match g, hg with
    | 0, _ =>
      show XW φ m c P (m.heap[i]!).a
      exact XW.fnv hfnv (hcov j' (by rw [hks]; simp)) hfv hf hk'
        ⟨fun x hx => hcov x (by rw [hks]; simp [hx]), fun v hv => hvals v (by simp [kontVals, hv]),
          fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.prog (C.runChain hrest)
    | 2, _ => exact XW.env henv fun l hl => hlocs l (by simp [kontLocs, frameLocs, hl])
    | 3, _ =>
      show XW φ m c P (m.heap[i]!).d
      refine XW.args hdone (fun x hx => hcov x ?_) fun v hv => hvals v ?_
      · rw [List.length_reverse] at hx; rw [hks]; simp [hx]
      · have hv' : v ∈ done := List.mem_reverse.mp hv
        simp [kontVals, frameVals, mem_valsVals hv']
  | @branch w i c' a b ρ k l hfr hch henv hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.prog (C.runChain hch)
    | 2, _ => exact XW.env henv fun l hl => hlocs l (by simp [kontLocs, frameLocs, hl])
    | 3, h2 => exact absurd h2 (by decide)
  | @seq w i cmds last ρ k l hfr hch henv hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.prog (C.runChain hch)
    | 2, _ => exact XW.env henv fun l hl => hlocs l (by simp [kontLocs, frameLocs, hl])
    | 3, h2 => exact absurd h2 (by decide)
  | @assignL w i x n ρ k l hfr _ _ _ henv hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, h2 => exact absurd h2 (by decide)
    | 2, _ => exact XW.env henv fun l hl => hlocs l (by simp [kontLocs, frameLocs, hl])
    | 3, h2 => exact absurd h2 (by decide)
  | @assignG w i x ρ k l hfr _ _ hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact C.frame_prog hfr (by decide) (Or.inr ⟨Or.inl rfl, rfl⟩)
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  | @define w i x k l hfr _ hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      exact XW.kont hk' ⟨fun x hx => hcov x (by simp [kontSlots, hw]; exact Or.inr hx),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact C.frame_prog hfr (by decide) (Or.inr ⟨Or.inr rfl, rfl⟩)
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  | @map w i f lists done k l hfr hf hlists hdone hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    have hks : kontSlots m.heap w (.map f lists done :: k) = i ::
        (chainSlots m.heap Slot.b lists.length (m.heap[i]!).c ++
          chainSlots m.heap Slot.b done.length (m.heap[i]!).d ++ kontSlots m.heap (m.heap[i]!).a k) := by
      simp only [kontSlots, hw, List.cons_append]
    refine Or.inr ⟨hcov i (by rw [hks]; exact List.mem_cons_self), fun g hg => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hg
    match g, hg with
    | 0, _ =>
      show XW φ m c P (m.heap[i]!).a
      exact XW.kont hk' ⟨fun x hx => hcov x (by rw [hks]; simp [hx]),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.val (hvals f (by simp [kontVals, frameVals, mem_valVals_self])) hf
    | 2, _ =>
      show XW φ m c P (m.heap[i]!).c
      refine XW.args hlists (fun x hx => hcov x (by rw [hks]; simp [hx])) fun v hv => hvals v ?_
      simp [kontVals, frameVals, mem_valsVals hv]
    | 3, _ =>
      show XW φ m c P (m.heap[i]!).d
      refine XW.args hdone (fun x hx => hcov x ?_) fun v hv => hvals v ?_
      · rw [List.length_reverse] at hx; rw [hks]; simp [hx]
      · have hv' : v ∈ done := List.mem_reverse.mp hv
        simp [kontVals, frameVals, mem_valsVals hv']
  | @forEach w i f lists k l hfr hf hlists hk' =>
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    have hks : kontSlots m.heap w (.forEach f lists :: k) = i ::
        (chainSlots m.heap Slot.b lists.length (m.heap[i]!).c ++
          kontSlots m.heap (m.heap[i]!).a k) := by
      simp only [kontSlots, hw, List.cons_append]
    refine Or.inr ⟨hcov i (by rw [hks]; exact List.mem_cons_self), fun g hg => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hg
    match g, hg with
    | 0, _ =>
      show XW φ m c P (m.heap[i]!).a
      exact XW.kont hk' ⟨fun x hx => hcov x (by rw [hks]; simp [hx]),
        fun v hv => hvals v (by simp [kontVals, hv]), fun l hl => hlocs l (by simp [kontLocs, hl])⟩
    | 1, _ => exact XW.val (hvals f (by simp [kontVals, frameVals, mem_valVals_self])) hf
    | 2, _ =>
      show XW φ m c P (m.heap[i]!).c
      refine XW.args hlists (fun x hx => hcov x (by rw [hks]; simp [hx])) fun v hv => hvals v ?_
      simp [kontVals, frameVals, mem_valsVals hv]
    | 3, h2 => exact absurd h2 (by decide)
  | @top w pending rest htop =>
    obtain ⟨i, n, hfr, ha, hb, -⟩ := htop
    rw [points_obj hfr.1 ht hj]
    have hw := refIdx_obj hfr.1
    refine Or.inr ⟨hcov i (by simp [kontSlots, hw]), fun f hf => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hf
    match f, hf with
    | 0, _ =>
      show XW φ m c P (m.heap[i]!).a
      rw [ha]; exact XW.prog fun j hj => absurd hj (no_points_none ht)
    | 1, _ => exact XW.prog (C.runTopChain hb)
    | 2, _ => exact C.frame_prog hfr (by decide) (Or.inl ⟨rfl, rfl⟩)
    | 3, h2 => exact absurd h2 (by decide)

theorem Ctx.chain_slot {w : UInt64} (hch : ChainOk φ m c w) {j : Nat}
    (hj : PointsTo m.heap m.top.toNat w j) : SlotOk φ m c P j := by
  obtain ⟨cs, hcl, hend, hcov, hpay⟩ := hch
  match cs, hcl, hend, hcov, hpay with
  | [], _, hend, _, _ =>
    have e : w = NONE := hend
    rw [e] at hj
    exact absurd hj (no_points_none C.top61)
  | x :: cs, ⟨ho, _, _, hcl'⟩, hend, hcov, hpay =>
    rw [points_obj ho C.top61 hj]
    refine Or.inr ⟨hcov x List.mem_cons_self, fun f hf => ?_⟩
    by_cases hf0 : f = 0
    · subst hf0
      exact XW.chain ⟨cs, hcl', hend, fun y hy => hcov y (List.mem_cons_of_mem _ hy),
        fun y hy => hpay y (List.mem_cons_of_mem _ hy)⟩
    · rcases hpay x List.mem_cons_self f hf0 hf with h0 | ⟨v, hv, hrep⟩
      · exact XW.prog fun j hj => absurd hj (by rw [h0]; exact no_points_zero C.top61)
      · exact XW.val hv hrep

theorem Ctx.xw_slot {w : UInt64} (hx : XW φ m c P w) {j : Nat}
    (hj : PointsTo m.heap m.top.toNat w j) : SlotOk φ m c P j := by
  have ht := C.top61
  rcases hx with h | ⟨v, hv, hr⟩ | ⟨k, hk, hok⟩ | ⟨j', l, f, k, hfr, hjc, hf, hv, hk, hok⟩ |
    ⟨ρ, he, hl⟩ | ⟨vs, ha, hs, hv⟩ | ⟨j', ho, hjc, hk, hch⟩ | hch
  · exact Or.inl ⟨h j hj, hj.2⟩
  · exact C.val_slot hr hv hj
  · exact C.kont_slot hk hok hj
  · rw [points_obj hfr.1 ht hj]
    refine Or.inr ⟨hjc, fun g hg => ?_⟩
    rw [hfr.2, traced_frame (by decide)] at hg
    match g, hg with
    | 0, _ => exact XW.kont hk hok
    | 1, _ => exact XW.val hf hv
    | 2, h2 => exact absurd h2 (by decide)
    | 3, h2 => exact absurd h2 (by decide)
  · cases he with
    | nil => exact absurd hj (no_points_none ht)
    | @cons w i x l ρ ho hk hpl he' =>
      rw [points_obj ho ht hj]
      have hrl : RLoc c l := hl l (by simp [envLocs])
      refine Or.inr ⟨C.cover_of hrl hpl rfl, fun f hf => ?_⟩
      rw [hk] at hf
      match f, hf with
      | 0, _ =>
        obtain ⟨h1, h2⟩ := C.field_val hrl hpl
        exact XW.val h1 h2
      | 1, _ => exact XW.env he' fun l' hl' => hl l' (by simp [envLocs] at hl' ⊢; exact Or.inr hl')
      | 2, h2 => exact absurd h2 (by decide)
      | 3, h2 => exact absurd h2 (by decide)
  · cases ha with
    | nil => exact absurd hj (no_points_tag ht (by decide))
    | @cons w i v vs ho hk _ hv' hvs =>
      rw [points_obj ho ht hj]
      have hch : chainSlots m.heap Slot.b (vs.length + 1) w =
          i :: chainSlots m.heap Slot.b vs.length (m.heap[i]!).b := by
        rw [ho.1]; exact chainSlots_ref ho.2.1 ho.lt
      refine Or.inr ⟨hs i (by simp only [List.length_cons, hch]; exact List.mem_cons_self),
        fun f hf => ?_⟩
      have hf2 := (traced_three_iff (Or.inl hk)).mp hf
      match f, hf2 with
      | 0, _ => exact XW.val (hv v List.mem_cons_self) hv'
      | 1, _ =>
        exact XW.args hvs (fun x hx => hs x (by
            simp only [List.length_cons, hch]; exact List.mem_cons_of_mem _ hx))
          fun u hu => hv u (List.mem_cons_of_mem _ hu)
      | 2, h2 => exact absurd h2 (by decide)
      | 3, h2 => exact absurd h2 (by decide)
  · rw [points_obj ho ht hj]
    refine Or.inr ⟨hjc, fun f hf => ?_⟩
    rw [(traced_text_iff hk).mp hf]
    exact XW.chain hch
  · exact C.chain_slot hch hj

/-- An edge from a slot of `P` or of the cover leads to such a slot. -/
theorem Ctx.edge_ok {i j : Nat} (hi : SlotOk φ m c P i) (he : Edge m.heap m.top.toNat i j) :
    SlotOk φ m c P j := by
  obtain ⟨-, -, -, f, hf, hpt⟩ := he
  rcases hi with ⟨hiP, hiu⟩ | ⟨_, hx⟩
  · by_cases hs : kindByte (m.heap[i]!).kind = K_SYMBOL ∧ f = 1
    · obtain ⟨hk, rfl⟩ := hs
      exact C.xw_slot (C.sym_b hiu hk) hpt
    · exact Or.inl ⟨C.prog.closed i hiP hiu f hf hs j hpt, hpt.2⟩
  · exact C.xw_slot (hx f hf) hpt

/-- The registers of the roots are explained. -/
theorem Ctx.roots (hc : ConfigRep φ TopR m c)
    (hmode : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) : ∀ w ∈ rootWords m, XW φ m c P w := by
  intro w hw
  have ht := C.top61
  have hst := C.st
  cases c with
  | eval e ρ k s' =>
    obtain ⟨hm, hcode, henv, hk, -⟩ := hc
    rcases mem_rootWords hw with rfl | rfl | rfl | rfl | rfl
    · exact XW.kont hk ⟨fun x hx => by unfold cover; simp only [cfgSlots] at *; simp [hx],
        fun v hv => cfgVals_mem hv, fun l hl => .root (by simp [cfgRoots, hl])⟩
    · exact xw_ite ht fun _ => XW.prog (C.runCode hcode)
    · exact xw_ite ht fun _ => XW.env henv fun l hl => .root (by simp [cfgRoots, hl])
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
  | ret v k s' =>
    obtain ⟨hm, hv, hk, -⟩ := hc
    rcases mem_rootWords hw with rfl | rfl | rfl | rfl | rfl
    · exact XW.kont hk ⟨fun x hx => by unfold cover; simp only [cfgSlots] at *; simp [hx],
        fun v hv => cfgVals_mem (by simp [cfgVals, hv]), fun l hl => .root (by simp [cfgRoots, hl])⟩
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
    · exact xw_ite ht fun _ => XW.val (cfgVals_mem (by simp [cfgVals, mem_valVals_self])) hv
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
  | apply f args k s' =>
    obtain ⟨hm, hf, hargs, -, -, hk, -⟩ := hc
    rcases mem_rootWords hw with rfl | rfl | rfl | rfl | rfl
    · exact XW.kont hk ⟨fun x hx => by unfold cover; simp only [cfgSlots] at *; simp [hx],
        fun v hv => cfgVals_mem (by simp [cfgVals, hv]), fun l hl => .root (by simp [cfgRoots, hl])⟩
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
    · exact xw_ite ht fun hb => absurd hb (by rw [hm]; decide)
    · exact xw_ite ht fun _ => XW.val (cfgVals_mem (by simp [cfgVals, mem_valVals_self])) hf
    · refine xw_ite ht fun _ => XW.args hargs (fun x hx => ?_) fun v hv => cfgVals_mem ?_
      · rw [List.length_reverse] at hx
        unfold cover; simp only [cfgSlots]; simp [hx]
      · have hv' : v ∈ args := List.mem_reverse.mp hv
        simp [cfgVals, mem_valsVals hv']
  | halt v s' => exact (GcRel.no_halt hc hmode).elim
  | fault f => cases hst

end Ctx

/-- Every live slot lies in the program's slots or in the cover. -/
theorem live_mem {φ : LocMap} {m : Machine} {c : Config} {P ys : List Nat} {s : State}
    (C : Ctx φ m c P s) (hc : ConfigRep φ TopR m c)
    (hmode : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY) (hpre : GcPre m ys)
    (hys : ∀ i ∈ ys, kindByte (m.heap[i]!).kind = K_SYMBOL) {j : Nat} (hl : Live m ys j) :
    j ∈ P ∨ j ∈ cover φ m c := by
  obtain ⟨r, hr, hreach⟩ := hl
  have h0 : SlotOk φ m c P r := by
    rcases hr with ⟨w, hw, hpt⟩ | ⟨hry, hru, hra⟩
    · exact C.xw_slot (C.roots hc hmode w hw) hpt
    · have hb := hpre.ys_bound r hry
      exact Or.inl ⟨C.prog.assigned r ⟨hb.1, hb.2, hru⟩ (hys r hry) hra, hb.1, hb.2, hru⟩
  have hj : SlotOk φ m c P j := by
    induction hreach with
    | refl => exact h0
    | tail _ he ih => exact C.edge_ok ih he
  rcases hj with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

end LiveCover

open Classical LiveCover in
/-- The bound of lemma B at one collection. -/
theorem liveBound : LiveBound := by
  intro φ m c P ys hc hmode hst hP hpad hend hpre hys
  have key : ∀ s, cfgState c = some s → EvalOk φ TopR m s →
      liveCount m ys ≤ 8 * space c + P.length + 64 := by
    intro s hs hok
    have C : Ctx φ m c P s := ⟨hok, hs, hP, hpad, hend⟩
    have hcov := cover_length φ m c
    unfold liveCount
    refine Nat.le_trans (List.Subperm.length_le (l₂ := P ++ cover φ m c)
      (List.Nodup.subperm (List.Nodup.filter _ List.nodup_range) fun j hj => ?_)) ?_
    · have hl := of_decide_eq_true (List.mem_filter.mp hj).2
      rcases live_mem C hc hmode hpre hys hl with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    · rw [List.length_append]; omega
  cases c with
  | eval e ρ k s => exact key s rfl hc.2.2.2.2
  | apply f args k s => exact key s rfl hc.2.2.2.2.2.2
  | ret v k s => exact key s rfl hc.2.2.2
  | halt v s => exact (GcRel.no_halt hc hmode).elim
  | fault f => exact (GcRel.no_fault hc hst).elim

end Demos.Scheme.Refinement
