module

public import Demos.Scheme.Refinement.Families
public import Demos.Scheme.Refinement.SpaceCostReach

@[expose] public section

/-! The strings and the vectors of a call that a machine represents have distinct element
locations in the store (part G8), for the bound of a rule's cost in `SpaceCostStep.lean`.

`SeqWF c` states that the strings and the vectors among the arguments of a call `c`, and among the
cars of its arguments that are pairs, have distinct element locations, each in the store.  A
machine that represents `c` (`ConfigRep`) gives it (`seqWF_of_rep`): the representation of a
string or a vector maps the element at each position to a place of its chunks, the chunks of one
object are distinct since no two slots link to one chunk (`ChunkLinks`), so distinct positions have
distinct places and hence distinct locations, and every mapped location is in the store
(`StoreRep`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Val Proc Frame State Loc Config)

/-- A string or a vector has distinct element locations, each in the store of `s`.  Any other
value meets the condition. -/
def SeqOk (s : State) (v : Val) : Prop :=
  ∀ tag ls m, (v = .str tag ls m ∨ v = .vec tag ls m) →
    ls.Nodup ∧ ∀ l ∈ ls, l < s.store.length

/-- The arguments of a call, and the cars of its arguments that are pairs, meet `SeqOk`: the
strings and the vectors whose lengths the bound of a rule's cost counts in the space of the
call. -/
def SeqWF (c : Config) : Prop :=
  ∀ f args k s, c = .apply f args k s →
    ∀ v ∈ args, SeqOk s v ∧ ∀ la ld m, v = .pair la ld m → SeqOk s (s.read la)

namespace SpaceCost

/-! ## The chunks of an object -/

theorem chunk_bounds {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {w : UInt64} {cs : List Nat}, ChunkList h t ok w cs →
      ∀ y ∈ cs, 1 ≤ y ∧ y < t ∧ y < 2 ^ 24 ∧ kindByte (h[y]!).kind = K_CHUNK
  | _, [], _, _, hy => by cases hy
  | _, x :: xs, hc, y, hy => by
    obtain ⟨⟨-, h1, h2, h3⟩, hk, -, hc'⟩ := hc
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h1, h2, h3, hk⟩
    · exact chunk_bounds hc' y hy

/-- Every chunk after the first of a chain of chunks has a link from a chunk of the chain. -/
theorem chunk_linked {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} :
    ∀ {w : UInt64} {x : Nat} {xs : List Nat}, ChunkList h t ok w (x :: xs) →
      ∀ z ∈ xs, ∃ y ∈ x :: xs, LinksTo h y z
  | _, _, [], _, _, hz => by cases hz
  | _, x, x' :: xs, hc, z, hz => by
    obtain ⟨-, hk, -, hc'⟩ := hc
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, .inr ⟨hk, hc'.1.1⟩⟩
    · obtain ⟨y, hy, hl⟩ := chunk_linked hc' z hz
      exact ⟨y, List.mem_cons_of_mem x hy, hl⟩

/-- A chain of chunks whose first chunk has a link from a slot outside the chain has distinct
chunks. -/
theorem chunk_nodup {h : Array Slot} {t : Nat} {ok : UInt64 → Prop} (hL : ChunkLinks h t)
    (xs : List Nat) : ∀ {w : UInt64} {x o : Nat}, ChunkList h t ok w (x :: xs) → 1 ≤ o →
      o < t → LinksTo h o x → o ∉ x :: xs → (x :: xs).Nodup := by
  induction xs with
  | nil => intros; simp
  | cons x' xs ih =>
    intro w x o hc ho1 hot hlo hno
    have hx : x ∉ x' :: xs := by
      intro hxs
      obtain ⟨y, hy, hly⟩ := chunk_linked hc x hxs
      obtain ⟨hy1, hyt, -, -⟩ := chunk_bounds hc y hy
      obtain ⟨hx1, -, hx24, -⟩ := chunk_bounds hc x List.mem_cons_self
      have := hL.2 o y x ho1 hy1 hot hyt hx1 (by omega) hlo hly
      exact hno (this ▸ hy)
    obtain ⟨⟨-, hx1, hxt, -⟩, hk, -, hc'⟩ := hc
    exact List.nodup_cons.mpr ⟨hx, ih hc' hx1 hxt (.inr ⟨hk, hc'.1.1⟩) hx⟩

/-- The chunks of a string or a vector at slot `i` are distinct. -/
theorem object_chunks_nodup {h : Array Slot} {t : Nat} {ok : UInt64 → Prop}
    (hL : ChunkLinks h t) {i : Nat} (hi1 : 1 ≤ i) (hit : i < t)
    (hk : kindByte (h[i]!).kind = K_STRING ∨ kindByte (h[i]!).kind = K_VECTOR) {cs : List Nat}
    (hc : ChunkList h t ok (h[i]!).b cs) : cs.Nodup := by
  cases cs with
  | nil => simp
  | cons x xs =>
    refine chunk_nodup hL xs hc hi1 hit (.inl ⟨hk, hc.1.1⟩) fun hm => ?_
    have := (chunk_bounds hc i hm).2.2.2
    rcases hk with hk | hk <;> rw [hk] at this <;> exact absurd this (by decide)

/-! ## Element locations -/

/-- A list of locations that a map sends to places that differ for distinct positions has
distinct locations. -/
theorem places_nodup {φ : LocMap} {ls : List Loc} {g : Nat → Place}
    (hg : ∀ j j', j < ls.length → j' < ls.length → g j = g j' → j = j')
    (hφ : ∀ j < ls.length, φ ls[j]! = some (g j)) : ls.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij he
  have h1 := hφ i hi
  have h2 := hφ j hj
  rw [getElem!_pos ls i hi] at h1
  rw [getElem!_pos ls j hj] at h2
  rw [he] at h1
  have := hg i j hi hj (Option.some.inj (h1.symm.trans h2))
  omega

theorem places_lt {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hst : StoreRep φ h t T s) {ls : List Loc} {g : Nat → Place}
    (hφ : ∀ j < ls.length, φ ls[j]! = some (g j)) : ∀ l ∈ ls, l < s.store.length := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
  have := hφ j hj
  rw [getElem!_pos ls j hj] at this
  exact (hst _ _ this).1

/-- A represented value meets `SeqOk`. -/
theorem seqOk_of_rep {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {s : State}
    (hL : ChunkLinks h t) (hst : StoreRep φ h t T s) {w : UInt64} {v : Val}
    (hv : ValRep φ h t T w v) : SeqOk s v := by
  intro tag ls m he
  rcases he with rfl | rfl
  · cases hv with
    | @str _ i cs _ _ _ hsh _ hls =>
      obtain ⟨⟨-, hi1, hit, -⟩, hkind, -, -, hlen, hc⟩ := hsh
      have hk : kindByte (h[i]!).kind = K_STRING := by
        rw [hkind]; exact kindByte_flagged _ _ (by decide)
      have hcs := object_chunks_nodup hL hi1 hit (.inl hk) hc
      refine ⟨places_nodup (fun j j' hj hj' e => ?_) hls, places_lt hst hls⟩
      simp only [Place.byte.injEq] at e
      have hq : j / 24 = j' / 24 := by
        have hjl : j / 24 < cs.length := by omega
        have hjl' : j' / 24 < cs.length := by omega
        rw [getElem!_pos cs _ hjl, getElem!_pos cs _ hjl'] at e
        exact (List.Nodup.getElem_inj hcs).mp e.1
      omega
  · cases hv with
    | @vec _ i cs _ _ _ hsh _ hls =>
      obtain ⟨⟨-, hi1, hit, -⟩, hkind, -, -, hlen, hc⟩ := hsh
      have hk : kindByte (h[i]!).kind = K_VECTOR := by
        rw [hkind]; exact kindByte_flagged _ _ (by decide)
      have hcs := object_chunks_nodup hL hi1 hit (.inr hk) hc
      refine ⟨places_nodup (fun j j' hj hj' e => ?_) hls, places_lt hst hls⟩
      simp only [Place.field.injEq, Fin.mk.injEq] at e
      have hq : j / 3 = j' / 3 := by
        have hjl : j / 3 < cs.length := by omega
        have hjl' : j' / 3 < cs.length := by omega
        rw [getElem!_pos cs _ hjl, getElem!_pos cs _ hjl'] at e
        exact (List.Nodup.getElem_inj hcs).mp e.1
      omega

theorem ArgList.mem_rep {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} (vs : List Val) :
    ∀ {w : UInt64}, ArgList φ h t T w vs → ∀ v ∈ vs, ∃ w', ValRep φ h t T w' v := by
  induction vs with
  | nil => intro w _ v hv; cases hv
  | cons x xs ih =>
    intro w ha v hv
    cases ha with
    | cons _ _ _ hx ha' =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, hx⟩
      · exact ih ha' v hv

end SpaceCost

open SpaceCost in
/-- A call that a machine represents meets `SeqWF`. -/
theorem seqWF_of_rep {φ : LocMap} {T : TopRel} {m : Machine} {c : Config}
    (hc : ConfigRep φ T m c) : SeqWF c := by
  intro f args k s he
  subst he
  obtain ⟨-, -, ha, -, -, -, hok⟩ := hc
  intro v hv
  obtain ⟨w, hw⟩ := ArgList.mem_rep _ ha v (List.mem_reverse.mpr hv)
  refine ⟨seqOk_of_rep hok.links hok.store hw, fun la ld mm he => ?_⟩
  subst he
  cases hw with
  | pair _ _ hla _ =>
    exact seqOk_of_rep hok.links hok.store (hok.store la _ hla).2

end Demos.Scheme.Refinement
