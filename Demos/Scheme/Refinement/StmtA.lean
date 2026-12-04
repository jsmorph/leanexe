module

public import Demos.Scheme.Refinement.RunAll
public import Demos.Scheme.Refinement.SpaceCost
public import Demos.Scheme.Refinement.SpaceCostStep

@[expose] public section

/-! Statement A of part G8 from lemma B (`statementA`): for all constants `c1` and `c0` of lemma B,
statement A holds at the constants `c1 + 268` and `c0 + 18`.

The proof follows the run of `runStep` from the initial machine alongside the reference's run and
shows that the machine never runs out of space and never reaches the output limit.  Let `C` be the
arena's slots, `L` the program's length, and `B = c1 (N + L) + c0`.

The reading allocates at most `readCost src = 8 L + 16` slots from `top` (`ReadOk.used`) and runs
out of space only when fewer are free at the start, where `C - 1` are free.  The preparation runs
out of space only when fewer than `prepCost ds` slots are free, and `readCost src + prepCost ds` is
at most `268 L + 16` (`readCost_prepCost_le`).  The step after the preparation pushes one frame.
An arena of `268 L + 18` slots covers the three.

Before each step from a machine in a mode of the evaluator, `runStep` collects when fewer than half
the arena's slots are free.  Without a collection, at least `C / 2` slots are free.  After one, at
most `B` slots are in use (lemma B, with the space of every configuration of the reference's run at
most `N`), and every other slot below `top` is on the free list, so at least `C - 1 - B` slots are
free (`room_collect`).  `room_gcStart` gives `R = min (C / 2) (C - 1 - B)` free slots at every
machine of the run in a mode of the evaluator that meets `EvalOk`.  A rule of the evaluator
allocates at most `stepCost familyCost c` slots, at most `16 N + W + 8` (`stepCost_le_space`, with
the space of the configurations before and after the rule at most `N` and the rule's output at most
`W` bytes), and a rule of the frame of the top level at most 8.

`rule_room` restates `rule_end` of part R7 with these bounds.  A rule ends out of space only when
`R` is below its cost, which `R ≥ 16 N + 2 W + 9` excludes.  It ends at the output limit only when
the output after the rule and the status byte exceed the output buffer, which holds `bs`, the final
output, and the status byte, and the output only grows.  It ends at either of them also when it
leaves its configuration and its world unchanged, so that the reference's run repeats it without
end, which the end of the reference's run after `n` rules excludes.  Otherwise it ends at a machine
that represents the next configuration with at least `R` less the rule's cost free, at least
`W + 1`.  The printer of the final value runs out of space only when the free slots are at most the
length of the value's written form, which is at most `W`.  An arena of
`c1 (N + L) + c0 + 32 N + 4 W + 18` slots gives `R ≥ 16 N + 2 W + 9`, and
`(c1 + 268) (N + L + W) + c0 + 18` slots cover it and `268 L + 18`.

The run of `runStep` then reaches the reference's outcome (`forward`), as in `follow` of part R7,
and every fuel of at least the number of its steps gives the same bytes
(`runStepFrom_of_runReach`). -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc Config
  SyntaxError Prim)

namespace StmtA

/-! ## The reference's run -/

/-- The configuration and the world of the reference's run of `src` with an empty console input
after `j` rules. -/
def refRun (src : LeanExe.Bytes) (j : Nat) : Config × Demos.Scheme.Semantics.Ports.World :=
  Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum j
    (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
     Demos.Scheme.Semantics.Ports.World.start [])

/-- A rule of the console's semantics keeps the output and may add to it. -/
theorem stepIO_out_le (P : Demos.Scheme.Semantics.Numeric.Profile)
    (cw : Config × Demos.Scheme.Semantics.Ports.World) :
    cw.2.out.length ≤ (Demos.Scheme.Semantics.Console.stepIO P cw).2.out.length := by
  unfold Demos.Scheme.Semantics.Console.stepIO
  split
  · split
    · unfold Demos.Scheme.Semantics.Ports.applyIO
      repeat' split
      all_goals simp
    · simp
  · simp

/-- The output after more rules holds at least the output before them. -/
theorem runIO_out_le (P : Demos.Scheme.Semantics.Numeric.Profile) :
    ∀ (d : Nat) (cw : Config × Demos.Scheme.Semantics.Ports.World),
      cw.2.out.length ≤ (Demos.Scheme.Semantics.Console.runIO P d cw).2.out.length
  | 0, _ => Nat.le_refl _
  | d + 1, cw => by
    by_cases h : Running cw.1
    · rw [runIO_succ P h]
      exact (stepIO_out_le P cw).trans (runIO_out_le P d _)
    · rw [runIO_stop P h]

/-- A rule that leaves its configuration and world unchanged repeats without end. -/
theorem runIO_fix (P : Demos.Scheme.Semantics.Numeric.Profile)
    {cw : Config × Demos.Scheme.Semantics.Ports.World}
    (h : Demos.Scheme.Semantics.Console.stepIO P cw = cw) :
    ∀ d, Demos.Scheme.Semantics.Console.runIO P d cw = cw
  | 0 => rfl
  | d + 1 => by
    by_cases hr : Running cw.1
    · rw [runIO_succ P hr, h, runIO_fix P h d]
    · exact runIO_stop P hr (d + 1)

/-- The run after `j + d` rules is `d` rules from the run after `j`. -/
theorem refRun_add (src : LeanExe.Bytes) (j d : Nat) :
    refRun src (j + d) =
      Demos.Scheme.Semantics.Console.runIO Demos.Scheme.Semantics.Numeric.fixnum d
        (refRun src j) :=
  runIO_add _ d j _

/-- After a final configuration, the run stays at it. -/
theorem refRun_stop {src : LeanExe.Bytes} {j k : Nat} (h : ¬ Running (refRun src j).1)
    (hk : j ≤ k) : refRun src k = refRun src j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [refRun_add]
  exact runIO_stop _ h d

/-- The output grows along the run. -/
theorem refRun_out_mono {src : LeanExe.Bytes} {j k : Nat} (hk : j ≤ k) :
    (refRun src j).2.out.length ≤ (refRun src k).2.out.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [refRun_add]
  exact runIO_out_le _ d _

/-- A configuration before the final one of the run comes before it. -/
theorem running_lt {src : LeanExe.Bytes} {j n : Nat} (hrun : Running (refRun src j).1)
    (hfin : ¬ Running (refRun src n).1) : j < n := by
  refine Nat.lt_of_not_le fun hle => ?_
  rw [refRun_stop hfin hle] at hrun
  exact hfin hrun

/-- A rule of a run that ends changes its configuration or its world. -/
theorem no_fix {src : LeanExe.Bytes} {j n : Nat} (hrun : Running (refRun src j).1)
    (hfin : ¬ Running (refRun src n).1) :
    stepIO (refRun src j).1 (refRun src j).2 ≠ ((refRun src j).1, (refRun src j).2) := by
  intro h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (running_lt hrun hfin).le
  have e : refRun src n = refRun src j := by
    rw [hd, refRun_add]
    exact runIO_fix _ h d
  rw [e] at hfin
  exact hfin hrun

/-- A configuration that has bytes is final. -/
theorem renderWith_not_running {out : List UInt8} {c : Config} {bs : List UInt8}
    (h : Demos.Scheme.Semantics.Console.renderWith out c = some bs) : ¬ Running c := by
  intro hr
  match c, h, hr with
  | .halt .., _, hr => exact hr
  | .fault _, _, hr => exact hr
  | .eval .., h, _ | .apply .., h, _ | .ret .., h, _ =>
    simp [Demos.Scheme.Semantics.Console.renderWith] at h

/-- The bytes of an outcome hold the status byte and the output. -/
theorem renderWith_length {out : List UInt8} {c : Config} {bs : List UInt8}
    (h : Demos.Scheme.Semantics.Console.renderWith out c = some bs) :
    out.length + 1 ≤ bs.length := by
  match c, h with
  | .halt v s, h =>
    simp only [Demos.Scheme.Semantics.Console.renderWith, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    simp
  | .fault f, h =>
    simp only [Demos.Scheme.Semantics.Console.renderWith] at h
    split at h
    · cases h; simp
    · cases h
  | .eval .., h | .apply .., h | .ret .., h =>
    simp [Demos.Scheme.Semantics.Console.renderWith] at h

/-- The cost of a rule of the frame of the top level and of the return to no frame. -/
theorem stepCost_top {pc : Prim → List Val → State → Nat} {c : Config} (hrun : Running c)
    (hev : ¬ EvalRule c) : stepCost pc c = 8 := by
  match c, hrun, hev with
  | .halt .., hrun, _ => exact hrun.elim
  | .fault _, hrun, _ => exact hrun.elim
  | .eval .., _, hev => exact absurd trivial hev
  | .apply .., _, hev => exact absurd trivial hev
  | .ret _ [] _, _, _ => rfl
  | .ret _ (.top .. :: _) _, _, _ => rfl
  | .ret _ (.fn .. :: _) _, _, hev | .ret _ (.arg .. :: _) _, _, hev
  | .ret _ (.branch .. :: _) _, _, hev | .ret _ (.seq .. :: _) _, _, hev
  | .ret _ (.assign .. :: _) _, _, hev | .ret _ (.define .. :: _) _, _, hev
  | .ret _ (.map .. :: _) _, _, hev | .ret _ (.forEach .. :: _) _, _, hev =>
    exact absurd trivial hev

/-! ## The free slots after a collection -/

/-- A list without repetitions whose elements lie in `l₂` is at most as long as `l₂`. -/
theorem length_le_of_mem : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
    l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: r, l₂, hn, hs => by
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hn
    have hmem : a ∈ l₂ := hs a List.mem_cons_self
    have h := length_le_of_mem (l₂ := l₂.erase a) hr fun x hx =>
      (List.mem_erase_of_ne fun e => ha (by rw [← e]; exact hx)).mpr
        (hs x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem hmem] at h
    have := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

/-- When every number from 1 meets `p` or `q`, the numbers below `t` that meet `p` and those that
meet `q` are together at least `t - 1`. -/
theorem filter_cover (p q : Nat → Bool) (h : ∀ i, 1 ≤ i → p i = true ∨ q i = true) :
    ∀ t, t ≤ ((List.range t).filter p).length + ((List.range t).filter q).length + 1
  | 0 => Nat.zero_le _
  | t + 1 => by
    have ih := filter_cover p q h t
    rw [show List.range (t + 1) = List.range t ++ [t] from List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append]
    by_cases ht : 1 ≤ t
    · rcases h t ht with hp | hq
      · have : (List.filter p [t]).length = 1 := by simp [hp]
        omega
      · have : (List.filter q [t]).length = 1 := by simp [hq]
        omega
    · omega

/-- After a collection, every slot of the arena is in use, free, or slot 0: the free slots and
those in use are together at least `cap - 1`. -/
theorem room_collect {m : Machine} {ys : List Nat} (hm : Inv m) (hC : Collected m ys (collect m))
    (hc : 1 ≤ m.cap.toNat) : m.cap.toNat ≤ room (collect m) + inUse (collect m) + 1 := by
  obtain ⟨fs, -, -, hmem, hlen⟩ := hC.freeList
  have htop := GcRel.top_eq hC
  have hcap := GcRel.cap_eq hC
  have ht : m.top.toNat ≤ m.cap.toNat := by rw [← Nat.max_eq_left hc]; exact hm.top_le
  let p : Nat → Bool := fun i => decide (1 ≤ i ∧ kindByte ((collect m).heap[i]!).kind ≠ 0)
  let q : Nat → Bool := fun i => decide (1 ≤ i ∧ kindByte ((collect m).heap[i]!).kind = 0)
  have hcov := filter_cover p q (fun i hi => by
    by_cases h : kindByte ((collect m).heap[i]!).kind = 0
    · exact Or.inr (by simp [q, hi, h])
    · exact Or.inl (by simp [p, hi, h])) m.top.toNat
  have hq : ((List.range m.top.toNat).filter q).length ≤ fs.length := by
    refine length_le_of_mem (List.Pairwise.filter q List.nodup_range) fun i hi => ?_
    simp only [List.mem_filter, List.mem_range, q, decide_eq_true_eq] at hi
    exact (hmem i).mpr ⟨hi.2.1, hi.1, fun hl => (hC.inUse i hi.2.1 hi.1).mpr hl hi.2.2⟩
  have hin : inUse (collect m) = ((List.range m.top.toNat).filter p).length := by
    unfold inUse; rw [htop]
  unfold room
  rw [hlen, hcap, htop, hin]
  omega

/-! ## The free slots before a step of the evaluator -/

/-- The initial machine's arena, allocation index, and free list. -/
theorem initMachine_regs (cap outCap runMode : UInt64) :
    (initMachine H_RUN cap outCap runMode).cap = min cap MAXCAP ∧
      (initMachine H_RUN cap outCap runMode).top = 1 ∧
      (initMachine H_RUN cap outCap runMode).nfree = 0 := by
  simp only [initMachine, emit, fail]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- An arena or a buffer of at most `2^24` slots keeps its size under `MAXCAP`. -/
theorem min_maxcap {cap : UInt64} (h : cap.toNat ≤ 2 ^ 24) :
    (min cap MAXCAP).toNat = cap.toNat := by
  have hm : MAXCAP.toNat = 2 ^ 24 := rfl
  rw [RenderPf.toNat_min, hm]
  omega

/-- The initial machine has the arena of `cap` slots, all free but slot 0. -/
theorem initMachine_room {cap outCap runMode : UInt64} (h : cap.toNat ≤ 2 ^ 24) :
    (initMachine H_RUN cap outCap runMode).cap.toNat = cap.toNat ∧
      room (initMachine H_RUN cap outCap runMode) = cap.toNat - 1 := by
  obtain ⟨h1, h2, h3⟩ := initMachine_regs cap outCap runMode
  refine ⟨by rw [h1, min_maxcap h], ?_⟩
  unfold room
  rw [h1, h2, h3, min_maxcap h]
  simp

/-- The output buffer of `run` has `outCap` bytes when `outCap` lies from 1 to `2^24`. -/
theorem outSize_toNat {outCap : UInt64} (h1 : 1 ≤ outCap.toNat) (h2 : outCap.toNat ≤ 2 ^ 24) :
    (outSize outCap).toNat = outCap.toNat := by
  unfold outSize
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [h] at h1
    exact absurd h1 (by decide)
  · exact min_maxcap h2

/-- Lemma B as a bound on the free slots: at a machine of the run in a mode of the evaluator, which
meets `EvalOk`, the machine from which `runStep` steps has at least half the arena free, or, after
a collection, all but `c1 (N + |src|) + c0 + 1` slots, when the space of every configuration of the
reference's run is at most `N`. -/
theorem room_gcStart {c1 c0 N : Nat} (hB : LemmaB c1 c0) (hnum : NumSim) {src : LeanExe.Bytes}
    {cap outCap : UInt64} (hsrc : src.data.size < 2 ^ 22)
    (hN : ∀ k, space (refConfig (srcBytes src) k) ≤ N) {a : Nat} {m : Machine} {φ : LocMap}
    {T : TopRel} {s : State} (hr : RunReach names src a (initMachine H_RUN cap outCap 2) m)
    (hs : m.status = 0) (hb : m.mode = EVAL ∨ m.mode = RETURN ∨ m.mode = APPLY)
    (he : EvalOk φ T m s) :
    min (m.cap.toNat / 2) (m.cap.toNat - 1 - (c1 * (N + src.data.size) + c0)) ≤
      room (gcStart m) := by
  have hm := he.inv
  by_cases hc : m.cap.toNat = 0
  · rw [hc]; exact Nat.zero_le _
  have hmode : (m.mode == EVAL || m.mode == RETURN || m.mode == APPLY) = true := by
    rcases hb with h | h | h <;> rw [h] <;> decide
  by_cases hd : collectDue m = true
  · have e : gcStart m = collect m := by
      unfold gcStart; rw [hmode, hd]; rfl
    obtain ⟨k, -, -, hk⟩ := hB hnum src cap outCap a m hsrc hr hs hb hd
    obtain ⟨ys, hp, -⟩ := gcPre_of_evalOk he
    have hroom := room_collect hm (collect_spec hp) (by omega)
    have h1 : c1 * (space (refConfig (srcBytes src) k) + src.data.size) ≤
        c1 * (N + src.data.size) :=
      Nat.mul_le_mul_left _ (by have := hN k; omega)
    rw [e]
    omega
  · have e : gcStart m = m := by
      unfold gcStart; rw [hmode, Bool.eq_false_iff.mpr hd]; rfl
    have hfree : ¬ freeCount m < m.cap / 2 := by
      intro h; exact hd (by unfold collectDue; exact decide_eq_true h)
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div] at hfree
    have := freeCount_toNat hm (by omega)
    rw [e]
    simp only [show (2 : UInt64).toNat = 2 from rfl] at hfree
    omega

/-! ## The rules with their free slots -/

/-- At every machine of the run from `m` in a mode of the evaluator that meets `EvalOk`, the
machine from which `runStep` steps has at least `R` free slots. -/
def RoomFrom (src : LeanExe.Bytes) (R : Nat) (m : Machine) : Prop :=
  ∀ a m₀ φ₀ (T : TopRel) s, RunReach names src a m m₀ → m₀.status = 0 →
    (m₀.mode = EVAL ∨ m₀.mode = RETURN ∨ m₀.mode = APPLY) → EvalOk φ₀ T m₀ s →
    R ≤ room (gcStart m₀)

/-- `RunEnd` with the free slots: one or more steps of `runStep` reach a machine out of space, only
when `R` is below the rule's cost; at the output limit, only when the output after the rule and the
status byte exceed the output buffer; either of them when the rule leaves its configuration and
world unchanged; or a machine that represents the configuration and the world after the rule,
with at least `R` less the rule's cost free. -/
def RoomEnd (src : LeanExe.Bytes) (R : Nat) (m : Machine) (c : Config)
    (w : Demos.Scheme.Semantics.Ports.World) : Prop :=
  ∃ n m', 0 < n ∧ RunReach names src n m m' ∧
    ((m'.status = S_SPACE ∧ (R < stepCost familyCost c ∨ stepIO c w = (c, w))) ∨
     (m'.status = S_OUTPUT ∧
       (m.outCap.toNat < (stepIO c w).2.out.length + 1 ∨ stepIO c w = (c, w))) ∨
     ∃ φ', RunRep src φ' m' (stepIO c w).1 (stepIO c w).2 ∧
       R ≤ room m' + stepCost familyCost c)

/-- `topFinish_end` with the free slots of the machine from which the step starts. -/
theorem topFinish_room {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {R : Nat} (h : TopFinish TopK src φ m c w)
    (hR : R ≤ room (gcStart m)) :
    ∃ m', RunReach names src 1 m m' ∧
      ((m'.status = S_SPACE ∧ R < 1) ∨ ∃ φ', RunRep src φ' m' c w ∧ R ≤ room m' + 1) := by
  obtain ⟨φ₀, m', -, -, hmid, hw₀, hreach, ⟨φ', -, -, -, hend⟩, -⟩ := h
  refine ⟨m', hreach, ?_⟩
  rcases hend with ⟨hs, hlt⟩ | ⟨⟨hc', hw'⟩, hle, -⟩
  · exact Or.inl ⟨hs, by omega⟩
  · refine Or.inr ⟨φ', ⟨hc', hw', fun f hf => ?_, fun v s hv => ?_⟩, by omega⟩
    · rcases hmid with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hf
    · rcases hmid with ⟨_, _, _, _, rfl, -⟩ | ⟨v', s', e, hc₀⟩
      · cases hv
      · rw [hv] at e
        cases e
        have hk : (gcStart m).k = NONE := hc₀.2.2.1.nil_inv
        rw [hreach.one_inv, runStep_eq, step_RETURN names src hc₀.1]
        exact returnStep_nil_k hk hw₀.1

/-- `eval_end` with the free slots. -/
theorem eval_room (hnum : NumSim) {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {R : Nat} (hR : RoomFrom src R m)
    (h : RunRep src φ m c w) (hr : EvalRule c) : RoomEnd src R m c w := by
  obtain ⟨hc, hw, -, -⟩ := h
  obtain ⟨hs, hb, -⟩ := GcRel.evalRule_state hc hr
  obtain ⟨s, he⟩ := GcRel.evalOk_of hc hb hs
  have hR0 := hR 0 m φ TopK s (.refl m) hs hb he
  obtain ⟨φ₀, n, m', -, -, -, -, hn, hreach, hregs, hend⟩ :=
    stepSpec_gc (stepSpec familyCost) hnum topK_stable topK_stableGc topK_bottom hc hw hr
      (familySim c)
  refine ⟨n, m', hn, hreach, ?_⟩
  have hnext := stepIO_next c w hr
  rcases hend with ⟨hs', -, -, hlow⟩ | ⟨hs', hlow⟩ | ⟨φ', -, -, hc', hw', hle, -⟩
  · refine Or.inl ⟨hs', ?_⟩
    rcases hlow with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · refine Or.inr (Or.inl ⟨hs', ?_⟩)
    rwa [← hregs.2.2.2, (RunFrame.RunReach.keeps hreach).outCap] at hlow
  · refine Or.inr (Or.inr ⟨φ', ⟨hc', hw', fun f hf => ?_, fun v s hv => ?_⟩, by omega⟩)
    · rw [hf] at hnext
      cases f with
      | «syntax» e => exact absurd hnext id
      | _ => trivial
    · rw [hv] at hnext; exact absurd hnext id

/-- `nil_end` with the free slots. -/
theorem nil_room {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {v : Val} {s : State}
    {w : Demos.Scheme.Semantics.Ports.World} {R : Nat} (hR : RoomFrom src R m)
    (h : RunRep src φ m (.ret v [] s) w) : RoomEnd src R m (.ret v [] s) w := by
  obtain ⟨hc, hw, -, -⟩ := h
  have he := hc.2.2.2
  have hR0 := hR 0 m φ TopK s (.refl m) he.live (Or.inr (Or.inl hc.1)) he
  obtain ⟨m', hreach, hend⟩ :=
    topFinish_room (topMid_gc topK_stable topK_stableGc (Or.inr ⟨v, s, rfl, hc⟩) hw) hR0
  refine ⟨1, m', Nat.one_pos, hreach, ?_⟩
  rcases hend with ⟨hs, hlt⟩ | ⟨φ', hr, hle⟩
  · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
  · exact Or.inr (Or.inr ⟨φ', hr, show R ≤ room m' + 8 by omega⟩)

/-- `top_end` with the free slots. -/
theorem top_room {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {v : Val}
    {pending : List TopForm} {rest : List (Except SyntaxError (List TopForm))} {k : List Frame}
    {s : State} {w : Demos.Scheme.Semantics.Ports.World} {R : Nat} (hR : RoomFrom src R m)
    (h : RunRep src φ m (.ret v (.top pending rest :: k) s) w) :
    RoomEnd src R m (.ret v (.top pending rest :: k) s) w := by
  obtain ⟨hc, hw, -, -⟩ := h
  have he := hc.2.2.2
  have hkw : RestKw rest := hc.topK_inv.2.2.2.2.1
  have hR0 := hR 0 m φ TopK s (.refl m) he.live (Or.inr (Or.inl hc.1)) he
  obtain ⟨φ₀, -, -, hc₀, hw₀⟩ := gcStart_cases
    (P := fun φ m => ConfigRep φ TopK m (.ret v (.top pending rest :: k) s) ∧ WorldRep src m w)
    ⟨hc, hw⟩ fun hb => by
      obtain ⟨ys, hp, hC, hc'⟩ := collect_configRep topK_stableGc hc hb he.live
      exact ⟨ys, hp, hC, hc', collect_worldRep he.inv hp hw⟩
  have h1 : RunReach names src 1 m (step names src (gcStart m)) :=
    runReach_one he.live (by rw [hc.1]; decide)
  match pending, rest, hc₀, hkw with
  | .expr e :: tfs, rest, hc₀, _ =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topExprK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, hlt⟩ | ⟨⟨hc', hw'⟩, hle, -⟩
    · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
    · exact Or.inr (Or.inr ⟨φ', ⟨hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩,
        show R ≤ _ + 8 by omega⟩)
  | .define x e :: tfs, rest, hc₀, _ =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topDefineK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, hlt⟩ | ⟨⟨hd, hw₁⟩, -, -⟩
    · exact ⟨1, _, Nat.one_pos, h1, Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩⟩
    · have hR1 := hR 1 _ φ₁ TopK s h1 hd.2.2.2.2.live (Or.inl hd.1) hd.2.2.2.2
      obtain ⟨m₂, h2, hend2⟩ :=
        topFinish_room (topMid_gc topK_stable topK_stableGc (Or.inl ⟨x, e, _, s, rfl, hd⟩) hw₁) hR1
      refine ⟨1 + 1, m₂, by omega, h1.trans h2, ?_⟩
      rcases hend2 with ⟨hs, hlt⟩ | ⟨φ₂, hr, hle⟩
      · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
      · exact Or.inr (Or.inr ⟨φ₂, hr, show R ≤ _ + 8 by omega⟩)
  | [], [], hc₀, _ =>
    obtain ⟨φ₁, -, -, -, hend⟩ := (ret_topEndK names src hc₀).1.world hw₀
    rcases hend with ⟨hs, hlt⟩ | ⟨⟨hc₁, hw₁⟩, -, -⟩
    · exact ⟨1, _, Nat.one_pos, h1, Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩⟩
    · have hR1 := hR 1 _ φ₁ TopK s h1 hc₁.2.2.2.live (Or.inr (Or.inl hc₁.1)) hc₁.2.2.2
      obtain ⟨m₂, h2, hend2⟩ :=
        topFinish_room (topMid_gc topK_stable topK_stableGc (Or.inr ⟨v, s, rfl, hc₁⟩) hw₁) hR1
      refine ⟨1 + 1, m₂, by omega, h1.trans h2, ?_⟩
      rcases hend2 with ⟨hs, hlt⟩ | ⟨φ₂, hr, hle⟩
      · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
      · exact Or.inr (Or.inr ⟨φ₂, hr, show R ≤ _ + 8 by omega⟩)
  | [], .ok tfs :: rest, hc₀, _ =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topNextK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, hlt⟩ | ⟨⟨hc', hw'⟩, hle, -⟩
    · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
    · exact Or.inr (Or.inr ⟨φ', ⟨hc', hw', fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩,
        show R ≤ _ + 8 by omega⟩)
  | [], .error er :: rest, hc₀, hkw =>
    obtain ⟨φ', -, -, -, hend⟩ := (ret_topErrorK names src hc₀).1.world hw₀
    refine ⟨1, _, Nat.one_pos, h1, ?_⟩
    rcases hend with ⟨hs, hlt⟩ | ⟨⟨hc', hw'⟩, hle, -⟩
    · exact Or.inl ⟨hs, Or.inl (show R < 8 by omega)⟩
    · refine Or.inr (Or.inr ⟨φ', ⟨hc', hw', fun f hf => ?_, fun v s hv => (by cases hv)⟩,
        show R ≤ _ + 8 by omega⟩)
      cases hf
      exact hkw er List.mem_cons_self

/-- `rule_end` with the free slots: the rule of every configuration that is no final value and no
fault, from a machine that represents it, where every machine of the run from it in a mode of the
evaluator that meets `EvalOk` has at least `R` free slots before its step. -/
theorem rule_room (hnum : NumSim) {src : LeanExe.Bytes} {φ : LocMap} {m : Machine} {c : Config}
    {w : Demos.Scheme.Semantics.Ports.World} {R : Nat} (hR : RoomFrom src R m)
    (h : RunRep src φ m c w) (hrun : Running c) : RoomEnd src R m c w := by
  match c, h, hrun with
  | .eval .., h, _ => exact eval_room hnum hR h trivial
  | .apply .., h, _ => exact eval_room hnum hR h trivial
  | .ret v [] s, h, _ => exact nil_room hR h
  | .ret v (.top pending rest :: k) s, h, _ => exact top_room hR h
  | .ret v (.fn .. :: k) s, h, _ | .ret v (.arg .. :: k) s, h, _
  | .ret v (.branch .. :: k) s, h, _ | .ret v (.seq .. :: k) s, h, _
  | .ret v (.assign .. :: k) s, h, _ | .ret v (.define .. :: k) s, h, _
  | .ret v (.map .. :: k) s, h, _ | .ret v (.forEach .. :: k) s, h, _ =>
    exact eval_room hnum hR h trivial

/-! ## The start of the evaluation -/

/-- `start_step` with a free slot: the step of `PREP` after the last pair reaches a machine that
represents the reference's initial configuration. -/
theorem start_room (src : LeanExe.Bytes) {m : Machine} {ds : List Datum} {F : List Nat}
    {φ : LocMap} {w : Demos.Scheme.Semantics.Ports.World} (hok : PrepOk m ds F)
    (hmode : m.mode = PREP) (hforms : m.forms = NILV) (hk : m.k = NONE)
    (hpr : PrepRep φ m.heap m.top.toNat m.args
      (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1)
    (hev : EvalOk φ TopK m (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2)
    (hw : WorldRep src m w) (hroom : 0 < room m) :
    RunReach names src 1 m (step names src m) ∧
      RunRep src φ (step names src m)
        (.ret .unspecified
          [.top [] (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1]
          (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2) w := by
  have hno : NoGc m := by rw [NoGc, hmode]; decide
  have hd : m.mode ≠ DONE := by rw [hmode]; decide
  refine ⟨(ReachOff.one (names := names) (src := src) hok.live hd hno).runReach, ?_⟩
  have hstep : step names src m = returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC := by
    rw [step_PREP names src hmode]
    simp only [prepNext, hforms, isPair_nil, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep]
  rcases pushFrameN_cases hok.inv hok.live E_TOP 0 NONE m.args 0 (by decide) with
    ⟨h0, -⟩ | ⟨-, hx, hslot, hk', hfr, -⟩
  · omega
  · have hx' := hx.congr (m'' := returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC) rfl rfl rfl
      rfl rfl rfl rfl rfl
    have hslot' : (returnVal (pushFrameN m E_TOP 0 NONE m.args 0) UNSPEC).heap[Fresh m 0]! =
        ⟨mkKind K_FRAME E_TOP 0, NONE, NONE, m.args, 0⟩ := by
      show (pushFrameN m E_TOP 0 NONE m.args 0).heap[Fresh m 0]! = _
      rw [hslot, hk]
    refine ⟨⟨rfl, .unspecified, ?_, hx'.evalOk topK_stable hev⟩, hw.congr hx'.regs.2.2.2,
      fun f hf => (by cases hf), fun v s hv => (by cases hv)⟩
    show KontRep φ _ _ TopK (pushFrameN m E_TOP 0 NONE m.args 0).k _
    rw [hk']
    exact .top ⟨topR_new hx' hslot' hfr ⟨fun _ => False, fun _ h => h.elim, .nil⟩ hpr,
      restKw_prepare ds _⟩

/-! ## The run to the reference's outcome -/

/-- The end of a run at a final configuration that a machine of the run represents: the printer of
a final value, which has more than `W` free slots, or the bytes of a fault, reach a stopped machine
with the reference's bytes `bs`, which fit the output buffer. -/
theorem final_end {src : LeanExe.Bytes} {cap outCap : UInt64} {W : Nat} {bs : List UInt8}
    {a : Nat} {m : Machine} {φ : LocMap} {c : Config} {w : Demos.Scheme.Semantics.Ports.World}
    (hout : Demos.Scheme.Semantics.Console.renderWith w.out c = some bs)
    (hbs : bs.length ≤ w.out.length + 1 + W) (hcap : bs.length ≤ (outSize outCap).toNat)
    (hr : RunReach names src a (initMachine H_RUN cap outCap 2) m) (hrep : RunRep src φ m c w)
    (hhalt : ∀ v s, c = .halt v s → W < room m) (hrun : ¬ Running c) :
    ∃ a' M, RunReach names src a' (initMachine H_RUN cap outCap 2) M ∧ Stopped M ∧
      (finish names (outSize outCap) M).data.data.toList = bs := by
  have hfm : OutFrame m := hr.frame_init
  have hoc : m.outCap = outSize outCap := by
    rw [(hr.frame (initMachine_frame cap outCap 2)).2.1, (RenderPf.init_facts cap outCap 2).2.2.1]
  have hsz : m.outCap.toNat ≤ (outSize outCap).toNat := by rw [hoc]
  obtain ⟨hc, hw, hkw, hk⟩ := hrep
  match c, hout, hhalt, hrun, hc, hkw, hk with
  | .fault f, hout, _, _, hc, hkw, _ =>
    obtain ⟨hs, bs', hbs', hcase⟩ := render_fault hfm hc (hkw f rfl) hw.outRep hsz
    rw [hout] at hbs'
    cases hbs'
    rcases hcase with ⟨-, hfin⟩ | ⟨hlt, -⟩
    · exact ⟨a, m, hr, fun h => hs h.1, hfin⟩
    · rw [hoc] at hlt; omega
  | .halt v s, hout, hhalt, _, hc, _, hk =>
    obtain ⟨k, m', hr', hend⟩ :=
      render_halt (size := outSize outCap) topK_stable hc hw (hk v s rfl) hsz
    rcases hend with ⟨-, hd, bs', hbs', -, hfin⟩ | ⟨-, -, hlt⟩ | ⟨-, -, hle⟩
    · rw [hout] at hbs'
      cases hbs'
      exact ⟨a + k, m', hr.trans hr'.runReach, fun h => h.2 hd, hfin⟩
    · have := hlt bs hout
      rw [hoc] at this
      omega
    · have := hle bs hout
      have := hhalt v s rfl
      omega
  | .eval .., _, _, hrun, _, _, _ => exact absurd trivial hrun
  | .apply .., _, _, hrun, _, _, _ => exact absurd trivial hrun
  | .ret .., _, _, hrun, _, _, _ => exact absurd trivial hrun

/-- From a machine of the run that represents the configuration and the world after `j` rules of
the reference's run, which ends with the bytes `bs` after `n = j + d` rules, the run of `runStep`
reaches a stopped machine whose bytes are `bs`, when every machine of the run in a mode of the
evaluator has at least `R ≥ 16 N + 2 W + 9` slots free before its step, the space of every
configuration is at most `N`, each rule writes at most `W` bytes, the final text has at most `W`
bytes, and `bs` fits the output buffer. -/
theorem forward (hnum : NumSim) {src : LeanExe.Bytes} {cap outCap : UInt64} {n N W R : Nat}
    {bs : List UInt8}
    (hout : Demos.Scheme.Semantics.Console.renderWith (refRun src n).2.out (refRun src n).1 =
      some bs)
    (hN : ∀ k, space (refRun src k).1 ≤ N)
    (hW : ∀ k < n, (refRun src (k + 1)).2.out.length ≤ (refRun src k).2.out.length + W)
    (hbs : bs.length ≤ (refRun src n).2.out.length + 1 + W) (hR : 16 * N + 2 * W + 9 ≤ R)
    (hroom : RoomFrom src R (initMachine H_RUN cap outCap 2))
    (hcap : bs.length ≤ (outSize outCap).toNat) :
    ∀ d j a m φ, j + d = n → RunReach names src a (initMachine H_RUN cap outCap 2) m →
      RunRep src φ m (refRun src j).1 (refRun src j).2 →
      (∀ v s, (refRun src j).1 = .halt v s → W < room m) →
      ∃ a' M, RunReach names src a' (initMachine H_RUN cap outCap 2) M ∧ Stopped M ∧
        (finish names (outSize outCap) M).data.data.toList = bs := by
  have hfin := renderWith_not_running hout
  have hend : ∀ j a m φ, j ≤ n → RunReach names src a (initMachine H_RUN cap outCap 2) m →
      RunRep src φ m (refRun src j).1 (refRun src j).2 →
      (∀ v s, (refRun src j).1 = .halt v s → W < room m) → ¬ Running (refRun src j).1 →
      ∃ a' M, RunReach names src a' (initMachine H_RUN cap outCap 2) M ∧ Stopped M ∧
        (finish names (outSize outCap) M).data.data.toList = bs := by
    intro j a m φ hj hr hrep hhalt hrun
    have e := refRun_stop hrun hj
    rw [e] at hout hbs
    exact final_end hout hbs hcap hr hrep hhalt hrun
  intro d
  induction d with
  | zero =>
    intro j a m φ hj hr hrep hhalt
    exact hend j a m φ (by omega) hr hrep hhalt (by rw [show j = n by omega]; exact hfin)
  | succ d ih =>
    intro j a m φ hj hr hrep hhalt
    by_cases hrun : Running (refRun src j).1
    · have hjn : j < n := by omega
      have hR' : RoomFrom src R m := fun a' m₀ φ₀ T s hr₀ =>
        hroom (a + a') m₀ φ₀ T s (hr.trans hr₀)
      obtain ⟨n', m', -, hr', hstep⟩ := rule_room hnum hR' hrep hrun
      have hnext : refRun src (j + 1) = stepIO (refRun src j).1 (refRun src j).2 :=
        runIO_next _ rfl hrun
      have hoc : m.outCap = outSize outCap := by
        rw [(hr.frame (initMachine_frame cap outCap 2)).2.1,
          (RenderPf.init_facts cap outCap 2).2.2.1]
      have hcost : stepCost familyCost (refRun src j).1 ≤ 16 * N + W + 8 := by
        by_cases hev : EvalRule (refRun src j).1
        · have h1 := stepCost_le_space (refRun src j).1 (refRun src j).2 hrep.1 hev
          rw [← hnext] at h1
          have := hN j
          have := hN (j + 1)
          have := hW j hjn
          omega
        · rw [stepCost_top hrun hev]
          omega
      rcases hstep with ⟨-, hlow⟩ | ⟨-, hlow⟩ | ⟨φ', hrep', hle⟩
      · rcases hlow with h | h
        · omega
        · exact absurd h (no_fix hrun hfin)
      · rcases hlow with h | h
        · rw [← hnext, hoc] at h
          have := refRun_out_mono (src := src) (show j + 1 ≤ n by omega)
          have := renderWith_length hout
          omega
        · exact absurd h (no_fix hrun hfin)
      · rw [← hnext] at hrep'
        exact ih (j + 1) (a + n') m' φ' (by omega) (hr.trans hr') hrep' fun _ _ _ => by omega
    · exact hend j a m φ (by omega) hr hrep hhalt hrun

end StmtA

open StmtA

/-! ## The theorem -/

/-- Part G8, statement A, from lemma B at the constants `c1` and `c0`: proper tail recursion in
space at the constants `c1 + 268` and `c0 + 18`. -/
theorem statementA (c1 c0 : Nat) (hB : LemmaB c1 c0) : StatementA (c1 + 268) (c0 + 18) := by
  intro hnum src n N W bs hsrc hout hN hW hbs cap outCap hcap hcap24 hbo hbo24
  have hl : (srcBytes src).length = src.data.size := by
    unfold srcBytes; rw [Array.length_toList]; rfl
  have hout' : Demos.Scheme.Semantics.Console.renderWith (refRun src n).2.out (refRun src n).1 =
      some bs := hout
  have hfin := renderWith_not_running hout'
  have hNall : ∀ k, space (refRun src k).1 ≤ N := by
    intro k
    by_cases hk : k ≤ n
    · exact hN k hk
    · rw [refRun_stop hfin (by omega : n ≤ k)]; exact hN n (Nat.le_refl n)
  have hbs1 := renderWith_length hout'
  have hoc : (outSize outCap).toNat = outCap.toNat := outSize_toNat (by omega) hbo24
  have hcapO : bs.length ≤ (outSize outCap).toNat := by rw [hoc]; exact hbo
  obtain ⟨hcapI, hroomI⟩ := initMachine_room (outCap := outCap) (runMode := 2) hcap24
  have hmul : (c1 + 268) * (N + src.data.size + W) =
      c1 * (N + src.data.size + W) + 268 * (N + src.data.size + W) := Nat.add_mul _ _ _
  have hmul' : c1 * (N + src.data.size) ≤ c1 * (N + src.data.size + W) :=
    Nat.mul_le_mul_left _ (by omega)
  have hR : 16 * N + 2 * W + 9 ≤
      min (cap.toNat / 2) (cap.toNat - 1 - (c1 * (N + src.data.size) + c0)) := by
    omega
  have hroom : RoomFrom src (min (cap.toNat / 2) (cap.toNat - 1 - (c1 * (N + src.data.size) + c0)))
      (initMachine H_RUN cap outCap 2) := by
    intro a m₀ φ₀ T s hr hs hb he
    have h := room_gcStart hB hnum hsrc hNall hr hs hb he
    rwa [(hr.frame (initMachine_frame cap outCap 2)).1, hcapI] at h
  have hfuel : ∀ {a : Nat} {M : Machine},
      RunReach names src a (initMachine H_RUN cap outCap 2) M → Stopped M →
      (finish names (outSize outCap) M).data.data.toList = bs →
      ∀ fuel : UInt64, a ≤ fuel.toNat → runBytes cap outCap fuel src = bs := by
    intro a M hr hstop hfinM fuel hf
    unfold runBytes
    rw [runWith_eq, runStepFrom_of_runReach hr hstop hf]
    exact hfinM
  obtain ⟨n1, m1, hr1, hend1⟩ := readSpec src cap outCap 2 (by omega)
  have hcap1 : m1.cap.toNat = cap.toNat := by
    rw [(hr1.runReach.frame (initMachine_frame cap outCap 2)).1, hcapI]
  cases hrd : Demos.Scheme.Semantics.readProgram Demos.Scheme.Semantics.Numeric.fixnum
      (srcBytes src) with
  | error f =>
    obtain ⟨hs1, hcase⟩ := render_read (by omega) hrd hend1
    rcases hcase with ⟨-, hlt, -⟩ | ⟨bs', hbs', hcase'⟩
    · rw [hroomI] at hlt; unfold readCost at hlt; omega
    have hst : ¬ Running (refRun src 0).1 := by
      show ¬ Running (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum
        (srcBytes src))
      unfold Demos.Scheme.Semantics.start
      rw [hrd]
      cases f <;> exact id
    rw [refRun_stop hst (Nat.zero_le n)] at hout'
    have e : bs' = bs := by
      have h2 : Demos.Scheme.Semantics.Console.renderWith []
          (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src)) =
          some bs := hout'
      rw [show src.data.data.toList = srcBytes src from rfl, h2] at hbs'
      exact (Option.some.inj hbs').symm
    subst e
    have hoc1 : m1.outCap = outSize outCap := by
      rw [(hr1.runReach.frame (initMachine_frame cap outCap 2)).2.1,
        (RenderPf.init_facts cap outCap 2).2.2.1]
    rcases hcase' with ⟨-, hfinM⟩ | ⟨hlt, -⟩
    · exact ⟨n1, m1, hr1.runReach, fun h => hs1 h.1, hfinM,
        hfuel hr1.runReach (fun h => hs1 h.1) hfinM⟩
    · rw [hoc1] at hlt; omega
  | ok ds =>
    have hend1' := hend1
    rw [show src.data.data.toList = srcBytes src from rfl, hrd] at hend1'
    obtain ⟨hinv1, hregs1, hout1⟩ := hend1'
    rcases hout1 with ⟨-, hlt⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨ds', he, hok⟩
    · rw [hroomI] at hlt; unfold readCost at hlt; omega
    · cases he
    · cases he
    cases he
    have hrm : m1.runMode = 2 := by
      rw [congrArg Machine.runMode hregs1]; exact (initMachine_host cap outCap 2).2
    obtain ⟨n2, m2, hr2, hregs2, hend2⟩ := prepSpec names src m1 ds hrm hinv1 hok fun d hd => by
      have := readProgram_size _ _ ds hrd d hd
      omega
    have hcost := readCost_prepCost_le src ds hrd
    have hroom1 : cap.toNat - (readCost src + 1) ≤ room m1 := by
      have := hok.used
      unfold room
      rw [hinv1.nfree_zero hok.free, hcap1]
      omega
    rcases hend2 with ⟨-, hlt⟩ | ⟨hmode, hforms, hk, hle2, F, hpok⟩
    · omega
    obtain ⟨φ, hpr, hev⟩ := startSpec m2 ds F hpok (readProgram_ascii _ _ ds hrd)
    have hw2 : WorldRep src m2 (Demos.Scheme.Semantics.Ports.World.start []) := by
      have i := RenderPf.init_facts cap outCap 2
      have e1 := congrArg Machine.host hregs2
      have e2 := congrArg Machine.flags hregs2
      have e3 := congrArg Machine.pos hregs2
      have e4 := congrArg Machine.outMark hregs2
      have e5 := congrArg Machine.outLen hregs2
      have e6 := congrArg Machine.out hregs2
      have f1 := congrArg Machine.host hregs1
      have f2 := congrArg Machine.flags hregs1
      have f4 := congrArg Machine.outMark hregs1
      have f5 := congrArg Machine.outLen hregs1
      have f6 := congrArg Machine.out hregs1
      simp only at e1 e2 e3 e4 e5 e6 f1 f2 f4 f5 f6
      refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · rw [e1, f1]; exact (initMachine_host cap outCap 2).1
      · rw [e2, f2]; exact i.2.2.2
      · rw [e3]; exact hok.pos
      · rw [e4, e5, f4, f5, i.1, i.2.1]
      · rw [e5, f5, i.2.1]; rfl
      · rw [e6, f6]; exact initMachine_out cap outCap 2
    have hev' : EvalOk φ TopK m2
        (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2 :=
      hev.anyTop (noEsc_prepare ds noEsc_initState)
    obtain ⟨hr3, hrep3⟩ := start_room src hpok hmode hforms hk hpr hev' hw2 (by omega)
    have hstart0 : refRun src 0 =
        (.ret .unspecified
          [.top [] (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).1]
          (Demos.Scheme.Semantics.prepare ds Demos.Scheme.Semantics.initState).2,
         Demos.Scheme.Semantics.Ports.World.start []) := by
      show (Demos.Scheme.Semantics.start Demos.Scheme.Semantics.Numeric.fixnum (srcBytes src),
        Demos.Scheme.Semantics.Ports.World.start []) = _
      unfold Demos.Scheme.Semantics.start
      rw [hrd]
    have hr123 := (hr1.runReach.trans hr2.runReach).trans hr3
    obtain ⟨a', M, hrM, hstop, hfinM⟩ :=
      forward hnum hout' hNall hW hbs hR hroom hcapO n 0 _ _ φ (by omega) hr123
        (by rw [hstart0]; exact hrep3) (fun v s h => by rw [hstart0] at h; cases h)
    exact ⟨a', M, hrM, hstop, hfinM, hfuel hrM hstop hfinM⟩

end Demos.Scheme.Refinement
