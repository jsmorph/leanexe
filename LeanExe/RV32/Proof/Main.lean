module

public import LeanExe.RV32.Proof.Program
public import LeanExe.RV32.Proof.MainParts
public import LeanExe.RV32.Proof.Reset

@[expose] public section

/-!
`main`'s windows and its loop, after `LeanExe/M7/Proof/Main.lean`.  A window calls the reset
routine and then the step with `JAL x1`, decodes the request in slot `n` of the outgoing area, and
either loads the device
register, whose value slot `n` then holds, or stores the request's low word to it, after which
slot `n` holds 0, and returns to the loop's head with `JAL x0`.  `devBus dev` records a request's
access as the model's device access at `dev + 4 r` for register `r`, so the one access of a
window is `reqEvent (devBus dev)` of `LeanExe/Requests/Windows.lean`.

`main_window_steps` states one window from `run_resetRoutine` and `step_call_steps`, in at most 14
steps of `main`, the reset routine's `resetLen`, and the cost of Talos's run of the step, and
`main_loop` the first `n` windows, by induction on `n`:
the machine returns to the loop's head with the state of `reqRun` in the outgoing area and the
window traces of `reqTrace (devBus dev)` appended to its trace.  The reads of the windows take the
values of `σ` from the number of reads before the loop on.  Each window passes to the reset
routine the store that the call before it left, with a heap at it, the condition `J'` of
`StepCall`, and the area's relation `AreaHolds`; the routine leaves `resetStore m k` of it, which
by `ResetOk` has a heap with the condition `J`, and the window passes that store to `step_call`.
`resetOk_noArea` gives `ResetOk m k J J` for every `J` of a step without an area, whose routine
leaves the store as it is.
The window's device access and its stores into the outgoing area keep `AreaHolds`, since they
leave every byte below the stack's limit.

`Counted` states a run that reaches the loop's head after some number of steps and again after
each window, with a bound on each window's steps, and `main_loop_steps` counts the windows with
the bound `WindowBound`, 14 steps of `main`, `resetLen`, and `costRun` of Talos's run of the
step.
`Counted.uniform` and `Counted.split` turn bounds on `costRun` into bounds on the windows' steps.
`main_start` runs `main`'s start, which lowers x2 by the outgoing area less the bias with
`addConst`, stores the initial state's words, and stores 0 into slot `n`, and `main_run_steps` and
`main_run` state `main` from its entry: the start and then the first `n` windows.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph LeanExe.Pipeline LeanExe.Requests

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The device accesses of requests -/

theorem devAddr_inj {dev : UInt32} {r r' : UInt64} (hr : r.toNat < 65536)
    (hr' : r'.toNat < 65536)
    (h : dev + UInt32.ofNat (4 * r.toNat) = dev + UInt32.ofNat (4 * r'.toNat)) : r = r' := by
  have h1 := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at h1
  have := toNat_lt32 dev
  apply UInt64.toNat_inj.mp
  simp only [Nat.reducePow] at h1
  omega

/-- The register accesses of requests as the model's device accesses: register `r` is the word
at `dev + 4 r`. -/
def devBus (dev : UInt32) : Bus Access where
  read r v := .read (dev + UInt32.ofNat (4 * r.toNat)) v
  write r v := .write (dev + UInt32.ofNat (4 * r.toNat)) v
  readOf r e := match e with
    | .read a v => if a = dev + UInt32.ofNat (4 * r.toNat) then some v else none
    | .write _ _ => none
  writeOf r e := match e with
    | .write a v => if a = dev + UInt32.ofNat (4 * r.toNat) then some v else none
    | .read _ _ => none
  readOf_read r v := by simp
  readOf_read_ne r r' v hr hr' hne := by
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    exact fun h => hne (devAddr_inj hr' hr h).symm
  readOf_write _ _ _ := rfl
  writeOf_write r v := by simp
  writeOf_read _ _ _ := rfl

/-- The device window of `main`'s requests on the platform `P`: `dev` is a multiple of 4, and the
word at `dev + 4 j` is a device register for each of the 65,536 indices `j` of a request. -/
structure DevWindow (P : Platform) (dev : UInt32) : Prop where
  aligned : dev.toNat % 4 = 0
  device : ∀ j < 65536, P.device (dev + UInt32.ofNat (4 * j)) = true

theorem DevWindow.reg {dev : UInt32} (h : DevWindow P dev) (q : UInt64) :
    (dev + UInt32.ofNat (4 * (reqReg q).toNat)) % 4 = 0 ∧
      P.device (dev + UInt32.ofNat (4 * (reqReg q).toNat)) = true :=
  ⟨mod4_add (mod4_of_toNat h.aligned) (by omega), h.device _ (reqReg_lt q)⟩

/-! ## The words of the outgoing area -/

theorem WordsAt.init {b : Nat} {s : State} {ws : List UInt64} {x : UInt64}
    (h : WordsAt b s (ws ++ [x])) : ∀ i (hi : i < ws.length), ValAt b s (8 * i) (.i64 ws[i]) :=
  fun i hi => by
    have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this

theorem WordsAt.last {b : Nat} {s : State} {ws : List UInt64} {x : UInt64}
    (h : WordsAt b s (ws ++ [x])) : ValAt b s (8 * ws.length) (.i64 x) := by
  have := h ws.length (by simp)
  simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] using this

theorem WordsAt.of_parts {b : Nat} {s : State} {ws : List UInt64} {x : UInt64}
    (h1 : ∀ i (hi : i < ws.length), ValAt b s (8 * i) (.i64 ws[i]))
    (h2 : ValAt b s (8 * ws.length) (.i64 x)) : WordsAt b s (ws ++ [x]) := by
  intro i hi
  by_cases hl : i < ws.length
  · rw [List.getElem_append_left hl]
    exact h1 i hl
  · have e : i = ws.length := by simp at hi; omega
    subst e
    simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero] using h2

theorem WordsAt.congr {b : Nat} {s t : State} {ws : List UInt64} (h : WordsAt b s ws)
    (hsp : t.sp = s.sp) (hm : t.mem = s.mem) : WordsAt b t ws := fun i hi =>
  (h i hi).congr hsp ⟨by rw [hm], by rw [hm]⟩

theorem StackOk.congr {b : Nat} {lim : UInt32} {n need : Nat} {s t : State}
    (h : StackOk P b lim n need s) (hsp : t.sp = s.sp) : StackOk P b lim n need t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e := base_eq (b := b) hsp
  exact ⟨e ▸ h1, e ▸ h2, e ▸ h3, e ▸ h4, e ▸ h5, e ▸ h6, e ▸ h7⟩

/-- The two words of slot `n` of the outgoing area, for a stack of `n + 1` slots, pass the checks
of a load and a store. -/
theorem StackOk.words {b : Nat} {lim : UInt32} {n need : Nat} {s : State}
    (h : StackOk P b lim (n + 1) need s) {i : Nat} (hi : i ≤ n) :
    WordOk P (s.base b + UInt32.ofNat (8 * i)) ∧ WordOk P (s.base b + UInt32.ofNat (8 * i + 4)) :=
  ⟨wordOk_of_ram h.ram h.aligned (by omega) (by omega),
    wordOk_of_ram h.ram h.aligned (by omega) (by omega)⟩

theorem AreaHolds.congr {m : Module} {k : Nat} {header lim : UInt32} {α : Type} {st : Store α}
    {s t : State} (h : AreaHolds P m k header pages lim st s) (hk : KeepsBelow lim s t) :
    AreaHolds P m k header pages lim st t :=
  fun hu => let ⟨gts, hg, hr⟩ := h hu; ⟨gts, hg, hr.congr hk⟩

theorem memoryCap_of_caps {st st' : Store Unit} {m : Module} {i : Nat}
    (h : st'.memoryCaps = st.memoryCaps) : st'.memoryCap m i = st.memoryCap m i := by
  unfold Store.memoryCap
  rw [h]

/-- Two stores into slot `n` leave every slot below it. -/
theorem valAt_below {b : Nat} {s t : State} {n i : Nat} {w0 w1 : UInt32} {v : Value}
    (hsp : t.sp = s.sp)
    (hmem : t.mem = store32 (store32 s.mem (s.base b + UInt32.ofNat (8 * n)) w0)
      (s.base b + UInt32.ofNat (8 * n + 4)) w1)
    (hn : 8 * n + 8 ≤ 4294967296) (hi : i < n) (h : ValAt b s (8 * i) v) : ValAt b t (8 * i) v :=
  h.congr hsp (slotSame_store2 hmem hn (by omega) (by omega))

/-- A value read from a device register lies in a slot as an `i64`, zero-extended. -/
theorem slotRel_read (v : UInt32) : SlotRel (.i64 (UInt64.ofNat v.toNat)) v 0 := by
  have := toNat_lt32 v
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  · apply UInt32.toNat_inj.mp
    rw [toNat_hi64, UInt64.toNat_ofNat']
    show 0 = _
    simp only [Nat.reducePow]
    omega

/-! ## One window -/

/-- What `main`'s reset routine gives from the condition `J'` that a call of the step leaves: the
store that the routine leaves has a heap at it with the condition `J` from which the step is
called.  For a step that allocates nothing, `J = J'` and `resetStore` keeps a program's store
when it has no area. -/
def ResetOk (m : Module) (k : Nat) (J J' : Heap → Store Unit → Prop) : Prop :=
  ∀ (heap : Heap) (st : Store Unit), heap.At st → J' heap st →
    ∃ heap0 : Heap, heap0.At (resetStore m k st) ∧ J heap0 (resetStore m k st)

/-- The heap with `top` at `top0`, no free block, and no allocation: the heap in which a module
whose globals start at `top0` and three zeros starts. -/
def startHeap (top0 : UInt64) : Heap :=
  { top := top0, free := [], allocs := 0, releases := 0, frees := 0 }

/-- For a step with an area whose module's globals start at `top0` and three zeros, the reset
routine leads from every store with a heap at it to a store at which `startHeap top0` holds: the
routine writes that heap's globals, and `Heap.At` requires nothing of memory above `top`. -/
theorem resetOk_start {m : Module} {k : Nat} {top0 : UInt64} (hu : usesArea m k = true)
    (hg : m.globals.map (·.init) = [.i64 top0, .i64 0, .i64 0, .i64 0])
    (h4 : 4096 ≤ top0.toNat) (h64 : top0.toNat ≤ 65536) :
    ResetOk m k (fun heap _ => heap = startHeap top0) (fun _ _ => True) := by
  intro heap st hat _
  have hb := hat.base
  have ht := hat.top
  refine ⟨startHeap top0, ⟨?_, .nil, h4, ?_, ?_, nofun, nofun⟩, rfl⟩
  · simp only [resetStore, hu, ↓reduceIte, hg]
    rfl
  · simp only [resetStore, hu, ↓reduceIte]
    show top0.toNat ≤ st.mem.pages * 65536
    have : 1 ≤ st.mem.pages := by
      rcases Nat.eq_zero_or_pos st.mem.pages with h | h
      · rw [h] at ht; omega
      · exact h
    omega
  · simp only [resetStore, hu, ↓reduceIte]
    exact hat.pages

/-- For a step without an area, `resetStore` keeps the store, so the reset routine leads from every
condition `J` to itself. -/
theorem resetOk_noArea {m : Module} {k : Nat} {J : Heap → Store Unit → Prop}
    (hu : usesArea m k = false) : ResetOk m k J J := by
  intro heap st hat hJ
  have h : resetStore m k st = st := by simp [resetStore, hu]
  exact ⟨heap, by rw [h]; exact hat, by rw [h]; exact hJ⟩

/-- The reset routine changes only the globals, so it keeps the memory caps. -/
theorem memoryCap_resetStore (m : Module) (k : Nat) (st : Store Unit) (i : Nat) :
    (resetStore m k st).memoryCap m i = st.memoryCap m i := by
  unfold resetStore
  split <;> rfl

/-- The words of the outgoing area keep their slots when SP and every byte from the stack's limit
up keep their values. -/
theorem WordsAt.of_limit {b : Nat} {lim : UInt32} {n need : Nat} {s t : State}
    {ws : List UInt64} (h : WordsAt b s ws) (hstk : StackOk P b lim n need s) (hl : ws.length ≤ n)
    (hsp : t.sp = s.sp) (hm : ∀ a : UInt32, lim.toNat ≤ a.toNat → t.mem a = s.mem a) :
    WordsAt b t ws := fun i hi =>
  (h i hi).of_above hsp (fun c hc => hm c (by have := hstk.limit; omega))
    (by have := hstk.fits; omega)

/-- One window of `main` from the loop's head, for the step `k` of the generator's program, whose
run `hcall` states: from the state `r` of `reqRun` in the outgoing area and the store `st` in the
area of a program with one, with a heap at it and the condition `J'`, the window calls the reset
routine, which leaves `resetStore m k st` and by `hreset` the condition `J`, then calls the step,
and the machine returns to the loop's head with the state after the window there, the window's
access appended to its trace, its read counted, and the store after the call in the area, which
satisfies `J'`, in at most 14 steps of `main`, the reset routine's, and the steps that `costRun`
gives for Talos's run of the step at some fuel.  The reads before the loop number `r0`, so the
windows read `σ` from `r0` on. -/
theorem main_window_steps {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (r0 : Nat) (r : ReqState G) (ms : State)
    (hpc : ms.pc = after base (mainStart s0 (biasOf m k s0))) (hrd : ms.reads = r.reads + r0)
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k) ms)
    (hsr : AreaHolds P m k header pages limit st ms)
    (hargs : WordsAt (biasOf m k s0) ms (words r.state ++ [r.last])) :
    ∃ (F : Nat) (ms' : State),
      Steps P σ code (14 + resetLen m k header +
        costRun F m k (resetStore m k st) (stepArgs words r.state r.last) {}) ms ms' ∧
      ms'.pc = ms.pc ∧ ms'.sp = ms.sp ∧
      ms'.trace = ms.trace ++ [reqEvent (devBus dev) tick (fun j => σ (j + r0)) r] ∧
      ms'.reads = (reqNext tick (fun j => σ (j + r0)) r).reads + r0 ∧
      WordsAt (biasOf m k s0) ms' (words (reqNext tick (fun j => σ (j + r0)) r).state ++
        [(reqNext tick (fun j => σ (j + r0)) r).last]) ∧
      ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ J' heap' st' ∧
        st'.memoryCaps = st.memoryCaps ∧ AreaHolds P m k header pages limit st' ms' := by
  obtain ⟨main, area, rst, hmain, hml, hcM, hcR, hrst4, harea, hint⟩ := program_main hg hcode hal
  obtain ⟨wds, o0, o1, o2, o3, harea2, h1, h2, -, hmeq, e0, e1, e2, e3⟩ := gen_main hmain
  generalize hbb : biasOf m k s0 = b at hmain hml hmeq h1 h2 e0 e1 e2 e3 harea2
  have hsl : (mainStartCode b s0 wds).length = mainStart s0 b := by
    rw [hmeq] at hml
    simp only [mainSize, mainDecode, mainRead, mainWrite, liWord, List.length_append,
      List.length_cons, List.length_nil] at hml
    omega
  rw [hsl] at e0 e1 e2 e3
  have hpc' : ms.pc = after base (mainStart s0 b) := by rw [hpc, hbb]
  have hal1 : ∀ j, (after base j).toNat % 4 = 0 := fun j => after_mod4 hal j
  -- the code of the window
  rw [hmeq] at hcM
  obtain ⟨hc3, hcWr⟩ := CodeAt.append.mp hcM
  obtain ⟨hc2, hcR'⟩ := CodeAt.append.mp hc3
  obtain ⟨-, hcW⟩ := CodeAt.append.mp hc2
  obtain ⟨hcW1, hcB⟩ := CodeAt.append.mp hcW
  obtain ⟨hcJJ, hcD⟩ := CodeAt.append.mp hcW1
  obtain ⟨hcJ0, hcJ⟩ := CodeAt.cons.mp hcJJ
  obtain ⟨hcRd, hcRJ⟩ := CodeAt.append.mp hcR'
  obtain ⟨hcWt, hcWJ⟩ := CodeAt.append.mp hcWr
  have hcJ0' : CodeAt code ms.pc [Instr.jalTo ra o0] := hcJ0.at_eq (by rw [hpc', hsl, after_eq])
  have hcJ' : CodeAt code (after ms.pc 1) [Instr.jalTo ra o1] := hcJ.at_eq (by
    rw [hpc']
    simp only [hsl]
    addr_eq)
  have hcD' : CodeAt code (after ms.pc 2) (mainDecode b s0.length dev) := hcD.at_eq (by
    rw [hpc']
    simp only [hsl, List.length_cons, List.length_nil]
    addr_eq)
  have hcB' : CodeAt code (after ms.pc 8) [Instr.bTo (.blt 4 0) 20] := hcB.at_eq (by
    rw [hpc']
    simp only [List.length_append, hsl, mainDecode, liWord, List.length_cons, List.length_nil]
    addr_eq)
  have hcRd' : CodeAt code (after ms.pc 9) (mainRead b s0.length) := hcRd.at_eq (by
    rw [hpc']
    simp only [List.length_append, hsl, mainDecode, liWord, List.length_cons, List.length_nil]
    addr_eq)
  have hcRJ' : CodeAt code (after (after ms.pc 9) 3) [Instr.jalTo 0 o2] := hcRJ.at_eq (by
    rw [hpc']
    simp only [List.length_append, hsl, mainDecode, mainRead, liWord, List.length_cons,
      List.length_nil]
    addr_eq)
  have hcWt' : CodeAt code (after (after ms.pc 9) 4) (mainWrite b s0.length) := hcWt.at_eq (by
    rw [hpc']
    simp only [List.length_append, hsl, mainDecode, mainRead, liWord, List.length_cons,
      List.length_nil]
    addr_eq)
  have hcWJ' : CodeAt code (after (after (after ms.pc 9) 4) 4) [Instr.jalTo 0 o3] :=
    hcWJ.at_eq (by
      rw [hpc']
      simp only [List.length_append, hsl, mainDecode, mainRead, mainWrite, liWord,
        List.length_cons, List.length_nil]
      addr_eq)
  rw [← hpc'] at e0 e1 e2 e3
  -- the call of the reset routine
  obtain ⟨z1, z2, z3, z4⟩ := e0
  have eR : exec P σ (Instr.jalTo ra o0) ms =
      some { ms.setX ra (ms.pc + 4) with pc := rst } := by
    rw [exec_jalTo ra z1 z2 z3 ms, z4]
    exact jump_ok _ (mod4_of_toNat hrst4)
  generalize hs0 : ({ ms.setX ra (ms.pc + 4) with pc := rst } : State) = s0' at eR
  have hs0sp : s0'.sp = ms.sp := by
    rw [← hs0]
    show (ms.setX ra (ms.pc + 4)).sp = _
    rw [State.sp_setX, ite_eq_right (show ¬ ra.val = 2 by decide)]
  have hs0ra : s0'.ra = after ms.pc 1 := by
    rw [← hs0]
    show (ms.setX ra (ms.pc + 4)).ra = _
    rw [State.ra_setX, ite_eq_left (show ra.val = 1 from rfl), after_eq]
    rfl
  have hs0m : s0'.mem = ms.mem := by
    rw [← hs0]; show (ms.setX ra (ms.pc + 4)).mem = _; rw [State.setX_mem]
  have hs0tr : s0'.trace = ms.trace := by
    rw [← hs0]; show (ms.setX ra (ms.pc + 4)).trace = _; rw [State.setX_trace]
  have hs0rd : s0'.reads = ms.reads := by
    rw [← hs0]; show (ms.setX ra (ms.pc + 4)).reads = _; rw [State.setX_reads]
  have hs0pc : s0'.pc = rst := by rw [← hs0]
  have hlim := hstk.limit
  obtain ⟨ms1, r1, p1, k1, mno, mhi, hsr1⟩ := run_resetRoutine (P := P) (σ := σ) (code := code)
    harea hint (hcR.at_eq hs0pc.symm)
    (by rw [hs0ra]; exact mod4_of_toNat (after_mod4 (by rw [hpc']; exact hal1 _) 1))
    (hsr.congr (KeepsBelow.of_mem hs0m))
  have hms1pc : ms1.pc = after ms.pc 1 := by rw [p1, hs0ra]
  have hms1sp : ms1.sp = ms.sp := k1.sp.trans hs0sp
  have hms1tr : ms1.trace = ms.trace := k1.trace.trans hs0tr
  have hms1rd : ms1.reads = ms.reads := k1.reads.trans hs0rd
  -- every byte from the stack's limit up keeps its value
  have hm1 : ∀ a : UInt32, limit.toNat ≤ a.toNat → ms1.mem a = ms.mem a := fun a ha => by
    rw [← hs0m]
    cases hu : usesArea m k
    · rw [mno hu]
    · obtain ⟨gts, -, hr⟩ := hsr hu
      have := hr.below
      exact mhi a (by unfold areaSize at this; omega)
  obtain ⟨heap0, hat0, hJ0⟩ := hreset heap st hat hJ
  rw [hbb] at hstk hargs
  have hstk1 : StackOk P b limit (s0.length + 1) (stackBound m k) ms1 := hstk.congr hms1sp
  have hargs1 : WordsAt b ms1 (words r.state ++ [r.last]) :=
    hargs.of_limit hstk (by simp [hlen]) hms1sp hm1
  -- the call of the step
  obtain ⟨q1, q2, q3, q4⟩ := e1
  have eJ : exec P σ (Instr.jalTo ra o1) ms1 =
      some { ms1.setX ra (ms1.pc + 4) with pc := after base (mainSize s0 b) } := by
    rw [exec_jalTo ra q1 q2 q3 ms1, hms1pc, q4]
    exact jump_ok _ (mod4_of_toNat (hal1 _))
  rw [← hms1pc] at hcJ'
  generalize hs1 : ({ ms1.setX ra (ms1.pc + 4) with pc := after base (mainSize s0 b) } : State) =
    s1 at eJ
  have hs1sp : s1.sp = ms1.sp := by
    rw [← hs1]
    show (ms1.setX ra (ms1.pc + 4)).sp = _
    rw [State.sp_setX, ite_eq_right (show ¬ ra.val = 2 by decide)]
  have hs1ra : s1.ra = after ms.pc 2 := by
    rw [← hs1]
    show (ms1.setX ra (ms1.pc + 4)).ra = _
    rw [State.ra_setX, ite_eq_left (show ra.val = 1 from rfl), hms1pc, after_eq, after_eq]
    rw [UInt32.add_assoc]
    rfl
  have hs1m : s1.mem = ms1.mem := by
    rw [← hs1]; show (ms1.setX ra (ms1.pc + 4)).mem = _; rw [State.setX_mem]
  have hs1tr : s1.trace = ms.trace := by
    rw [← hs1]; show (ms1.setX ra (ms1.pc + 4)).trace = _; rw [State.setX_trace, hms1tr]
  have hs1rd : s1.reads = ms.reads := by
    rw [← hs1]; show (ms1.setX ra (ms1.pc + 4)).reads = _; rw [State.setX_reads, hms1rd]
  have hs1pc : s1.pc = after base (mainSize s0 (biasOf m k s0)) := by rw [← hs1, hbb]
  obtain ⟨F, ms2, r2, p2, sp2, -, tr2, rd2, -, wa2, st', heap', hat', hJ', hcaps', hsr2⟩ :=
    step_call_steps (P := P) (σ := σ) (code := code) m k s0 base limit dev header pages is words
      tick J J' (resetStore m k st) heap0 r.state r.last s1
      ⟨hlen, hcall, hm, hg, hcode, hal, hcov, hat0, hJ0,
        by rw [memoryCap_resetStore]; exact hcap, hs1pc,
        by rw [hs1ra, hpc']; exact mod4_of_toNat (after_mod4 (hal1 _) 2),
        by rw [hbb]; exact hstk1.congr hs1sp,
        hsr1.congr (KeepsBelow.of_mem hs1m), by rw [hbb]; exact hargs1.congr hs1sp hs1m⟩
  rw [hbb] at wa2
  have hms2pc : ms2.pc = after ms.pc 2 := by rw [p2, hs1ra]
  have hsp2 : ms2.sp = ms.sp := sp2.trans (hs1sp.trans hms1sp)
  have hB2 : ms2.base b = ms.base b := base_eq hsp2
  have hkb : ∀ (w0 w1 : UInt32) (t : State), t.mem = store32 (store32 ms2.mem
      (ms2.base b + UInt32.ofNat (8 * s0.length)) w0)
      (ms2.base b + UInt32.ofNat (8 * s0.length + 4)) w1 →
      KeepsBelow limit ms2 t := fun w0 w1 t ht a ha => by
    have := hstk.fits
    have := hstk.limit
    rw [ht]
    exact store2_below (by rw [hB2]; omega) (by rw [hB2]; omega)
  obtain ⟨g', q, ht⟩ : ∃ g' q, tick r.state r.last = (g', q) := ⟨_, _, rfl⟩
  rw [ht] at wa2
  have hl' : (words g').length = s0.length := hlen g'
  have hlast := wa2.last
  rw [hl'] at hlast
  obtain ⟨hlo, hhi⟩ := hlast
  obtain ⟨hwq, hwqh⟩ := (hstk.congr hsp2).words (Nat.le_refl s0.length)
  -- the decoding
  rw [← hms2pc] at hcD'
  obtain ⟨t3, r3, p3, k3, m3, x43, x63⟩ := run_decode (P := P) (σ := σ) (dev := dev) (q := q)
    hcD' (by omega) h2 hwqh hhi
  have hpc3 : t3.pc = after ms.pc 8 := by
    rw [p3, hms2pc]
    addr_eq
  rw [← hpc3] at hcB'
  have hsp3 : t3.sp = ms.sp := k3.sp.trans hsp2
  have htr3 : t3.trace = ms.trace := k3.trace.trans (tr2.trans hs1tr)
  have hrd3 : t3.reads = ms.reads := k3.reads.trans (rd2.trans hs1rd)
  have hm3 : t3.mem = ms2.mem := m3
  have hB3 : t3.base b = ms2.base b := base_eq (hsp3.trans hsp2.symm)
  obtain ⟨hal', hdv⟩ := hdev.reg q
  have hreach : Steps P σ code ((resetRoutine m header area).length +
      (costRun F m k (resetStore m k st) (stepArgs words r.state r.last) {} + 6 + 1) + 1)
      ms t3 := steps_exec hcJ0' eR (r1.trans (steps_exec hcJ' eJ (r2.trans r3)))
  obtain ⟨hn1, hn2, hn3, hn4⟩ := reqNext_of (B := devBus dev) (σ := fun j => σ (j + r0)) ht
  have eB := exec_bTo_blt (P := P) (σ := σ) 4 0 (off := 20) (by decide) (by decide) (by decide) t3
  rw [x43, State.x_zero] at eB
  have hR := length_resetRoutine (header := header) harea
  cases hw : reqWrite q
  · -- a read
    rw [ite_eq_right (fun h => by rw [(decode_write q).mp h] at hw; cases hw)] at eB
    rw [hw] at hn2 hn3 hn4
    simp only [Bool.false_eq_true, ↓reduceIte] at hn2 hn3 hn4
    generalize hu4 : ({ t3 with pc := t3.pc + 4 } : State) = u4 at eB
    have hu4pc : u4.pc = after ms.pc 9 := by
      rw [← hu4]
      show t3.pc + 4 = _
      rw [hpc3]
      addr_eq
    have hu4sp : u4.sp = ms.sp := by rw [← hu4]; exact hsp3
    have hu4B : u4.base b = ms2.base b := by rw [← hu4]; exact hB3
    have hu4tr : u4.trace = ms.trace := by rw [← hu4]; exact htr3
    have hu4rd : u4.reads = ms.reads := by rw [← hu4]; exact hrd3
    have hu4m : u4.mem = ms2.mem := by rw [← hu4]; exact hm3
    rw [← hu4pc] at hcRd'
    obtain ⟨t5, r5, p5, sp5, -, tr5, rd5, m5⟩ := run_read (P := P) (σ := σ) hcRd' h1 h2
      (by rw [← hu4]; exact x63) hal' hdv (by rw [hu4B]; exact hwq) (by rw [hu4B]; exact hwqh)
    have hp5 : t5.pc = after (after ms.pc 9) 3 := by
      rw [p5, hu4pc]
      addr_eq
    rw [← hp5] at hcRJ'
    obtain ⟨d1, d2, d3, d4⟩ := e2
    have rJ := steps_jal0 (P := P) (σ := σ) (target := ms.pc) hcRJ' d1 d2 d3
      (by rw [hp5]; exact d4)
      (mod4_of_toNat (by rw [hpc']; exact hal1 _))
    have hsp5 : t5.sp = ms2.sp := sp5.trans (hu4sp.trans hsp2.symm)
    have hm6 : t5.mem = store32 (store32 ms2.mem (ms2.base b + UInt32.ofNat (8 * s0.length))
        (σ (r.reads + r0))) (ms2.base b + UInt32.ofNat (8 * s0.length + 4)) 0 := by
      rw [m5, hu4B, hu4m, hu4rd, hrd]
    refine ⟨F, _, (hreach.trans (steps_exec hcB' eB (r5.trans rJ))).mono (by omega),
      by rw [hpc'], ?_, ?_, ?_, ?_, st', heap', hat', hJ', ?_, hsr2.congr (hkb _ _ _ hm6)⟩
    · show t5.sp = ms.sp
      rw [hsp5, hsp2]
    · show t5.trace = _
      rw [tr5, hn4, hu4tr, hu4rd, hrd]
      rfl
    · show t5.reads = _
      rw [rd5, hn3, hu4rd, hrd]
      omega
    · rw [hn1, hn2]
      refine WordsAt.of_parts (fun i hi => ?_) ?_
      · exact valAt_below (s := ms2) (t := { t5 with pc := after base (mainStart s0 b) })
          hsp5 hm6 (by have := hstk.fits; omega) (by omega) (wa2.init i hi)
      · rw [hl']
        exact valAt_store2 (s := ms2) hsp5 hm6 (by have := hstk.fits; omega) (slotRel_read _)
    · rw [hcaps']; unfold resetStore; split <;> rfl
  · -- a write
    rw [ite_eq_left ((decode_write q).mpr hw)] at eB
    rw [hw] at hn2 hn3 hn4
    simp only [↓reduceIte] at hn2 hn3 hn4
    have hj : t3.pc + UInt32.ofInt 20 = after (after ms.pc 9) 4 := by
      rw [hpc3]
      addr_eq
    rw [hj, jump_ok _ (mod4_of_toNat (by rw [hpc', after_after, after_after]; exact hal1 _))]
      at eB
    generalize hu4 : ({ t3 with pc := after (after ms.pc 9) 4 } : State) = u4 at eB
    have hu4pc : u4.pc = after (after ms.pc 9) 4 := by rw [← hu4]
    have hu4sp : u4.sp = ms.sp := by rw [← hu4]; exact hsp3
    have hu4B : u4.base b = ms2.base b := by rw [← hu4]; exact hB3
    have hu4tr : u4.trace = ms.trace := by rw [← hu4]; exact htr3
    have hu4rd : u4.reads = ms.reads := by rw [← hu4]; exact hrd3
    have hu4m : u4.mem = ms2.mem := by rw [← hu4]; exact hm3
    rw [← hu4pc] at hcWt'
    obtain ⟨t5, r5, p5, sp5, -, tr5, rd5, m5⟩ := run_write (P := P) (σ := σ) hcWt' h1 h2
      (by rw [← hu4]; exact x63) hal' hdv (by rw [hu4B]; exact hwq) (by rw [hu4B]; exact hwqh)
    have hp5 : t5.pc = after (after (after ms.pc 9) 4) 4 := by
      rw [p5, hu4pc]
      addr_eq
    rw [← hp5] at hcWJ'
    obtain ⟨d1, d2, d3, d4⟩ := e3
    have rJ := steps_jal0 (P := P) (σ := σ) (target := ms.pc) hcWJ' d1 d2 d3
      (by rw [hp5]; exact d4)
      (mod4_of_toNat (by rw [hpc']; exact hal1 _))
    have hsp5 : t5.sp = ms2.sp := sp5.trans (hu4sp.trans hsp2.symm)
    have hm6 : t5.mem = store32 (store32 ms2.mem (ms2.base b + UInt32.ofNat (8 * s0.length)) 0)
        (ms2.base b + UInt32.ofNat (8 * s0.length + 4)) 0 := by
      rw [m5, hu4B, hu4m]
    refine ⟨F, _, (hreach.trans (steps_exec hcB' eB (r5.trans rJ))).mono (by omega),
      by rw [hpc'], ?_, ?_, ?_, ?_, st', heap', hat', hJ', ?_, hsr2.congr (hkb _ _ _ hm6)⟩
    · show t5.sp = ms.sp
      rw [hsp5, hsp2]
    · show t5.trace = _
      rw [tr5, hn4, hu4tr, hu4m, hu4B, hlo, ← toUInt32_ofNat_lo]
      rfl
    · show t5.reads = _
      rw [rd5, hn3, hu4rd, hrd]
    · rw [hn1, hn2]
      refine WordsAt.of_parts (fun i hi => ?_) ?_
      · exact valAt_below (s := ms2) (t := { t5 with pc := after base (mainStart s0 b) })
          hsp5 hm6 (by have := hstk.fits; omega) (by omega) (wa2.init i hi)
      · rw [hl']
        exact valAt_store2 (s := ms2) hsp5 hm6 (by have := hstk.fits; omega) ⟨rfl, rfl⟩
    · rw [hcaps']; unfold resetStore; split <;> rfl

/-- One window of `main` from the loop's head, as `main_window_steps` states it, without the
count. -/
theorem main_window {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (r0 : Nat) (r : ReqState G) (ms : State)
    (hpc : ms.pc = after base (mainStart s0 (biasOf m k s0))) (hrd : ms.reads = r.reads + r0)
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k) ms)
    (hsr : AreaHolds P m k header pages limit st ms)
    (hargs : WordsAt (biasOf m k s0) ms (words r.state ++ [r.last])) :
    ∃ ms', Reach P σ code ms ms' ∧ ms'.pc = ms.pc ∧ ms'.sp = ms.sp ∧
      ms'.trace = ms.trace ++ [reqEvent (devBus dev) tick (fun j => σ (j + r0)) r] ∧
      ms'.reads = (reqNext tick (fun j => σ (j + r0)) r).reads + r0 ∧
      WordsAt (biasOf m k s0) ms' (words (reqNext tick (fun j => σ (j + r0)) r).state ++
        [(reqNext tick (fun j => σ (j + r0)) r).last]) ∧
      ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ J' heap' st' ∧
        st'.memoryCaps = st.memoryCaps ∧ AreaHolds P m k header pages limit st' ms' :=
  let ⟨_, ms', hr, rest⟩ := main_window_steps (P := P) (σ := σ) (code := code) hlen hcall hreset
    hm hg hcode hal hcov hdev hat hJ hcap r0 r ms hpc hrd hstk hsr hargs
  ⟨ms', hr.reach, rest⟩

/-- The first `n` windows of `main` from the loop's head with the words of `g0` and 0 in the
outgoing area: the machine returns to the loop's head with the state `reqRun tick g0 σ' n` in the
outgoing area and the traces of the windows appended, where `σ'` takes the values of `σ` from
the reads before the loop on. -/
theorem main_loop {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (g0 : G) (ms : State)
    (hpc : ms.pc = after base (mainStart s0 (biasOf m k s0)))
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k) ms)
    (hsr : AreaHolds P m k header pages limit st ms)
    (hargs : WordsAt (biasOf m k s0) ms (words g0 ++ [0])) (n : Nat) :
    ∃ t, Reach P σ code ms t ∧ t.pc = ms.pc ∧ t.sp = ms.sp ∧
      t.trace = ms.trace ++ windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + ms.reads))) n ∧
      t.reads = (reqRun tick g0 (fun j => σ (j + ms.reads)) n).reads + ms.reads ∧
      WordsAt (biasOf m k s0) t (words (reqRun tick g0 (fun j => σ (j + ms.reads)) n).state ++
        [(reqRun tick g0 (fun j => σ (j + ms.reads)) n).last]) ∧
      ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ J' heap' st' ∧
        st'.memoryCap m 0 ≤ 65535 ∧ AreaHolds P m k header pages limit st' t := by
  induction n with
  | zero =>
      exact ⟨ms, .refl _, rfl, rfl, (List.append_nil _).symm, (Nat.zero_add _).symm, hargs, st,
        heap, hat, hJ, hcap, hsr⟩
  | succ n ih =>
      obtain ⟨t, rt, pt, spt, trt, rdt, wat, st1, heap1, hat1, hJ1, hcap1, hsr1⟩ := ih
      obtain ⟨t', rt', pt', spt', trt', rdt', wat', st2, heap2, hat2, hJ2, hcaps2, hsr2⟩ :=
        main_window (P := P) (σ := σ) (code := code) hlen hcall hreset hm hg hcode hal hcov hdev
          hat1
          hJ1 hcap1 ms.reads (reqRun tick g0 (fun j => σ (j + ms.reads)) n) t (pt.trans hpc) rdt
          (hstk.congr spt) hsr1 wat
      refine ⟨t', rt.trans rt', pt'.trans pt, spt'.trans spt, ?_, rdt', wat', st2, heap2, hat2,
        hJ2, by rw [memoryCap_of_caps hcaps2]; exact hcap1, hsr2⟩
      rw [trt', trt, windows, reqTrace, List.append_assoc]

/-! ## Counted windows -/

/-- A state that zero or more steps reach lies some number of steps on. -/
theorem Reach.run_exists {s t : State} (h : Reach P σ code s t) :
    ∃ L, run P σ code L s = some t := by
  induction h with
  | refl s => exact ⟨0, rfl⟩
  | next hs _ ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨L + 1, by simp only [run, hs, Option.bind_some, hL]⟩

/-- From `b` the run reaches the loop's head `head` after `c` steps and again after each of the
next `n` windows, window `i` taking `cs[i]` steps with `bound i cs[i]`, with the trace `tr i` at the
head after the first `i` windows. -/
def Counted (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (b : State)
    (head : UInt32) (n : Nat) (bound : Nat → Nat → Prop) (tr : Nat → List Access) : Prop :=
  ∃ (c : Nat) (cs : List Nat) (hl : cs.length = n),
    (∀ i (hi : i < n), bound i (cs[i]'(by omega))) ∧
    ∀ i ≤ n, ∃ t, run P σ code (c + (cs.take i).sum) b = some t ∧ t.pc = head ∧ t.trace = tr i

/-- A counted run from a state that the model reaches from `b`. -/
theorem Counted.of_reach {b b1 : State} {head : UInt32} {n : Nat} {bound : Nat → Nat → Prop}
    {tr : Nat → List Access} (hr : Reach P σ code b b1) (h : Counted P σ code b1 head n bound tr) :
    Counted P σ code b head n bound tr := by
  obtain ⟨L, hL⟩ := hr.run_exists
  obtain ⟨c, cs, hl, hb, ht⟩ := h
  refine ⟨L + c, cs, hl, hb, fun i hi => ?_⟩
  obtain ⟨t, rt, pt, trt⟩ := ht i hi
  exact ⟨t, by rw [Nat.add_assoc, run_add, hL, Option.bind_some, rt], pt, trt⟩

/-- The last state of a counted run: the loop's head after the `n` windows. -/
theorem Counted.reach {b : State} {head : UInt32} {n : Nat} {bound : Nat → Nat → Prop}
    {tr : Nat → List Access} (h : Counted P σ code b head n bound tr) :
    ∃ t, Reach P σ code b t ∧ t.pc = head ∧ t.trace = tr n :=
  let ⟨_, _, _, _, ht⟩ := h
  let ⟨t, rt, pt, trt⟩ := ht n (Nat.le_refl n)
  ⟨t, reach_of_run rt, pt, trt⟩

/-- Window `i` of the step `k` of `m` from the state `g0`, whose reads take the values of `σ'`,
takes at most `x` steps: 14 of `main`, the reset routine's for the area at `header`, and the steps
that `costRun` gives for Talos's run of the step from the window's state, at some fuel and
store. -/
def WindowBound (m : Module) (k : Nat) (header : UInt32) {G : Type} (words : G → List UInt64)
    (tick : G → UInt64 → G × UInt64) (g0 : G) (σ' : Nat → UInt32) (i x : Nat) : Prop :=
  ∃ (F : Nat) (st : Store Unit), x ≤ 14 + resetLen m k header + costRun F m k st
    (stepArgs words (reqRun tick g0 σ' i).state (reqRun tick g0 σ' i).last) {}

/-- A counted run of windows whose steps a bound `W` on the cost of every run of the step bounds:
each window takes at most `14 + resetLen m k header + W` steps. -/
theorem Counted.uniform {G : Type} {m : Module} {k : Nat} {header : UInt32}
    {words : G → List UInt64}
    {tick : G → UInt64 → G × UInt64} {g0 : G} {σ' : Nat → UInt32} {b : State} {head : UInt32}
    {n W : Nat} {tr : Nat → List Access}
    (h : Counted P σ code b head n (WindowBound m k header words tick g0 σ') tr)
    (hW : ∀ (F : Nat) (st : Store Unit) (vs : List Value), costRun F m k st vs {} ≤ W) :
    ∃ (c : Nat) (cs : List Nat), cs.length = n ∧ (∀ x ∈ cs, x ≤ 14 + resetLen m k header + W) ∧
      ∀ i ≤ n, ∃ t, run P σ code (c + (cs.take i).sum) b = some t ∧ t.pc = head ∧
        t.trace = tr i := by
  obtain ⟨c, cs, hl, hb, ht⟩ := h
  refine ⟨c, cs, hl, fun x hx => ?_, ht⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨F, st, hF⟩ := hb i (by omega)
  have := hW F st (stepArgs words (reqRun tick g0 σ' i).state (reqRun tick g0 σ' i).last)
  omega

/-- A counted run of windows with two bounds on the cost of the step's runs: `W` bounds every
run, and `V` the runs from the states and values that satisfy `Q`.  Each window takes at most
`14 + resetLen m k header + W` steps, and window `i`, when its state and the value that it
receives satisfy `Q`, at most `14 + resetLen m k header + V`. -/
theorem Counted.split {G : Type} {m : Module} {k : Nat} {header : UInt32}
    {words : G → List UInt64}
    {tick : G → UInt64 → G × UInt64} {g0 : G} {σ' : Nat → UInt32} {b : State} {head : UInt32}
    {n W V : Nat} {tr : Nat → List Access} {Q : G → UInt64 → Prop}
    (h : Counted P σ code b head n (WindowBound m k header words tick g0 σ') tr)
    (hW : ∀ (F : Nat) (st : Store Unit) (vs : List Value), costRun F m k st vs {} ≤ W)
    (hV : ∀ (F : Nat) (st : Store Unit) (g : G) (v : UInt64), Q g v →
      costRun F m k st (stepArgs words g v) {} ≤ V) :
    ∃ (c : Nat) (cs : List Nat), cs.length = n ∧ (∀ x ∈ cs, x ≤ 14 + resetLen m k header + W) ∧
      (∀ i x, cs[i]? = some x → Q (reqRun tick g0 σ' i).state (reqRun tick g0 σ' i).last →
        x ≤ 14 + resetLen m k header + V) ∧
      ∀ i ≤ n, ∃ t, run P σ code (c + (cs.take i).sum) b = some t ∧ t.pc = head ∧
        t.trace = tr i := by
  obtain ⟨c, cs, hl, hb, ht⟩ := h
  refine ⟨c, cs, hl, fun x hx => ?_, fun i x hx hq => ?_, ht⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨F, st, hF⟩ := hb i (by omega)
    have := hW F st (stepArgs words (reqRun tick g0 σ' i).state (reqRun tick g0 σ' i).last)
    omega
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨F, st, hF⟩ := hb i (by omega)
    have := hV F st _ _ hq
    omega

/-- The first `n` windows of `main` from the loop's head, counted: window `i` takes at most 14
steps of `main`, the reset routine's, and the cost of Talos's run of the step from the window's
state. -/
theorem main_loop_steps {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (g0 : G) (ms : State)
    (hpc : ms.pc = after base (mainStart s0 (biasOf m k s0)))
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k) ms)
    (hsr : AreaHolds P m k header pages limit st ms)
    (hargs : WordsAt (biasOf m k s0) ms (words g0 ++ [0])) (n : Nat) :
    Counted P σ code ms ms.pc n
      (WindowBound m k header words tick g0 (fun j => σ (j + ms.reads)))
      (fun i => ms.trace ++
        windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + ms.reads))) i) := by
  suffices key : ∃ (cs : List Nat) (hl : cs.length = n),
      (∀ i (hi : i < n), WindowBound m k header words tick g0 (fun j => σ (j + ms.reads)) i
        (cs[i]'(by omega))) ∧
      (∀ i ≤ n, ∃ t, run P σ code (cs.take i).sum ms = some t ∧ t.pc = ms.pc ∧
        t.trace = ms.trace ++
          windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + ms.reads))) i) ∧
      ∃ t, run P σ code cs.sum ms = some t ∧ t.pc = ms.pc ∧ t.sp = ms.sp ∧
        t.trace = ms.trace ++
          windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + ms.reads))) n ∧
        t.reads = (reqRun tick g0 (fun j => σ (j + ms.reads)) n).reads + ms.reads ∧
        WordsAt (biasOf m k s0) t (words (reqRun tick g0 (fun j => σ (j + ms.reads)) n).state ++
          [(reqRun tick g0 (fun j => σ (j + ms.reads)) n).last]) ∧
        ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ J' heap' st' ∧
          st'.memoryCap m 0 ≤ 65535 ∧ AreaHolds P m k header pages limit st' t by
    obtain ⟨cs, hl, hb, ht, -⟩ := key
    exact ⟨0, cs, hl, hb, fun i hi => by simpa using ht i hi⟩
  induction n with
  | zero =>
      refine ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => ?_, ms, rfl, rfl,
        rfl, (List.append_nil _).symm, (Nat.zero_add _).symm, hargs, st, heap, hat, hJ, hcap,
        hsr⟩
      rw [Nat.le_zero.mp hi]
      exact ⟨ms, rfl, rfl, (List.append_nil _).symm⟩
  | succ n ih =>
      obtain ⟨cs, hl, hb, ht, t, rt, pt, spt, trt, rdt, wat, st1, heap1, hat1, hJ1, hcap1,
        hsr1⟩ := ih
      obtain ⟨F, t', ⟨c', hc', rt'⟩, pt', spt', trt', rdt', wat', st2, heap2, hat2, hJ2, hcaps2,
        hsr2⟩ := main_window_steps (P := P) (σ := σ) (code := code) hlen hcall hreset hm hg
          hcode hal hcov hdev hat1 hJ1 hcap1 ms.reads
          (reqRun tick g0 (fun j => σ (j + ms.reads)) n) t
          (pt.trans hpc) rdt (hstk.congr spt) hsr1 wat
      have hrun : run P σ code (cs ++ [c']).sum ms = some t' := by
        rw [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, run_add, rt,
          Option.bind_some, rt']
      have htr' : t'.trace = ms.trace ++
          windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + ms.reads))) (n + 1) := by
        rw [trt', trt, windows, reqTrace, List.append_assoc]
      refine ⟨cs ++ [c'], by simp [hl], fun i hi => ?_, fun i hi => ?_, t', hrun, pt'.trans pt,
        spt'.trans spt, htr', rdt', wat', st2, heap2, hat2, hJ2,
        by rw [memoryCap_of_caps hcaps2]; exact hcap1, hsr2⟩
      · by_cases hin : i < n
        · rw [List.getElem_append_left (by omega)]
          exact hb i hin
        · rw [List.getElem_concat_length (by omega)]
          rw [show i = n by omega]
          exact ⟨F, resetStore m k st1, hc'⟩
      · by_cases hin : i ≤ n
        · rw [List.take_append_of_le_length (by omega)]
          exact ht i hin
        · have hi' : i = n + 1 := by omega
          subst hi'
          rw [List.take_of_length_le (by simp; omega)]
          exact ⟨t', hrun, pt'.trans pt, htr'⟩

/-! ## `main` from its entry -/

/-- x2 plus `b - n` and less `b`: the base after `main` lowers x2 by the outgoing area `n` and
raises it by the bias `b`. -/
theorem base_after_start (x : UInt32) (b n : Nat) :
    x + UInt32.ofInt ((b : Int) - (n : Int)) - UInt32.ofNat b = x - UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat', toNat_ofInt32,
    Nat.reducePow]
  omega

/-- `main`'s start from its entry: x2 drops by the outgoing area of `s0.length + 1` slots less the
bias, slot `i` receives word `i` of `s0`, and the last slot 0. -/
theorem main_start {b : Nat} {s0 : List UInt64} {wds : List (List Instr)}
    (harea : 8 * (s0.length + 1) ≤ 2048) (h1 : b ≤ 8 * s0.length + 2048)
    (h2 : 8 * s0.length + 4 < b + 2048)
    (hw : (s0.zipIdx.mapM fun x => constCode b x.1 (8 * x.2)) = .ok wds) {s : State}
    (hc : CodeAt code s.pc (mainStartCode b s0 wds))
    (hal : (s.sp - UInt32.ofNat (8 * (s0.length + 1))) % 4 = 0)
    (hfit : 8 * (s0.length + 1) ≤ s.sp.toNat)
    (hram : ∀ j < 8 * (s0.length + 1),
      Ram P (s.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat j)) :
    ∃ t, Reach P σ code s t ∧ t.pc = after s.pc (mainStartCode b s0 wds).length ∧
      t.sp = s.sp + UInt32.ofInt ((b : Int) - (8 * (s0.length + 1) : Nat)) ∧
      t.base b = s.sp - UInt32.ofNat (8 * (s0.length + 1)) ∧ t.trace = s.trace ∧
      t.reads = s.reads ∧ WordsAt b t (s0 ++ [0]) ∧
      ∀ a : UInt32, a.toNat < (t.base b).toNat → t.mem a = s.mem a := by
  have hs := toNat_lt32 s.sp
  obtain ⟨hcA, hcR⟩ := CodeAt.append.mp (CodeAt.append.mp hc).1
  have hcR2 := (CodeAt.append.mp hc).2
  -- `ADDI x2`
  have rA := steps_addConst (P := P) (σ := σ) (rd := sp) (rs := sp)
    (d := (b : Int) - (8 * (s0.length + 1) : Nat)) (by decide) (by omega) (by omega) hcA
  generalize hu1 : ({ s.setX sp (s.x sp + UInt32.ofInt ((b : Int) - (8 * (s0.length + 1) : Nat)))
    with pc := after s.pc (addSize ((b : Int) - (8 * (s0.length + 1) : Nat))) } : State) = u1
    at rA
  have hu1sp : u1.sp = s.sp + UInt32.ofInt ((b : Int) - (8 * (s0.length + 1) : Nat)) := by
    rw [← hu1]
    rfl
  have hu1B : u1.base b = s.sp - UInt32.ofNat (8 * (s0.length + 1)) := by
    unfold State.base
    rw [hu1sp, base_after_start]
  have hu1pc : u1.pc = after s.pc (addConst sp sp ((b : Int) -
      (8 * (s0.length + 1) : Nat))).length := by
    rw [← hu1, addConst_length]
  have hu1m : u1.mem = s.mem := by
    rw [← hu1]
    rfl
  have hu1tr : u1.trace = s.trace := by
    rw [← hu1]
    rfl
  have hu1rd : u1.reads = s.reads := by
    rw [← hu1]
    rfl
  rw [show s.pc + UInt32.ofNat (4 * (addConst sp sp ((b : Int) -
    (8 * (s0.length + 1) : Nat))).length) = u1.pc by rw [hu1pc, after_eq]] at hcR
  -- the stores
  have hal1 : u1.base b % 4 = 0 := by rw [hu1B]; exact hal
  have hram1 : ∀ j < 8 * (s0.length + 1), Ram P (u1.base b + UInt32.ofNat j) := by
    rw [hu1B]; exact hram
  have hwk : ∀ i < s0.length, WordOk P (u1.base b + UInt32.ofNat (8 * (0 + i))) ∧
      WordOk P (u1.base b + UInt32.ofNat (8 * (0 + i) + 4)) := fun i hi =>
    ⟨wordOk_of_ram hram1 hal1 (by omega) (by omega),
      wordOk_of_ram hram1 hal1 (by omega) (by omega)⟩
  have hB1 : (u1.base b).toNat = s.sp.toNat - 8 * (s0.length + 1) := by
    rw [hu1B]
    exact toNat_sub_frame hfit
  obtain ⟨ok1, sp1, val1, out1⟩ := run_stores (P := P) (σ := σ) s0 0 hw u1 hwk (by omega)
  have hok : SlotsOk P u1.sp (wds.flatten ++
      [swImm 0 sp (imm12 (((8 * s0.length : Nat) : Int) - b)),
        swImm 0 sp (imm12 (((8 * s0.length + 4 : Nat) : Int) - b))]) :=
    slotsOk_append ok1 (slotsOk_sw h1 (by omega) (wordOk_of_ram hram1 hal1 (by omega) (by omega))
      (slotsOk_sw (by omega) h2 (wordOk_of_ram hram1 hal1 (by omega) (by omega))
        (slotsOk_nil _)))
  have hcR' : CodeAt code u1.pc (wds.flatten ++
      [swImm 0 sp (imm12 (((8 * s0.length : Nat) : Int) - b)),
        swImm 0 sp (imm12 (((8 * s0.length + 4 : Nat) : Int) - b))]) := by
    refine CodeAt.append.mpr ⟨hcR, ?_⟩
    refine hcR2.at_eq ?_
    rw [hu1pc]
    simp only [List.length_append]
    addr_eq
  obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hcR'
  generalize hv : slotRun P σ wds.flatten u1 = v at sp1 val1 out1
  have hfin : slotRun P σ (wds.flatten ++
      [swImm 0 sp (imm12 (((8 * s0.length : Nat) : Int) - b)),
        swImm 0 sp (imm12 (((8 * s0.length + 4 : Nat) : Int) - b))]) u1 =
      slotRun P σ (st2 b 0 0 (8 * s0.length)) v := by
    rw [slotRun_append, hv]
    rfl
  have hvB : v.base b = u1.base b := base_eq sp1
  have hmem : (slotRun P σ (st2 b 0 0 (8 * s0.length)) v).mem =
      store32 (store32 v.mem (v.base b + UInt32.ofNat (8 * s0.length)) 0)
        (v.base b + UInt32.ofNat (8 * s0.length + 4)) 0 :=
    slotRun_st2 (P := P) (σ := σ) v 0 0 h1 h2
  have hsp : (slotRun P σ (st2 b 0 0 (8 * s0.length)) v).sp = v.sp := rfl
  rw [hfin] at r1 p1 k1
  refine ⟨_, (rA.reach).trans r1.reach, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · rw [p1, hu1pc]
    simp only [mainStartCode, List.length_append, List.length_cons, List.length_nil]
    addr_eq
  · rw [k1.sp, hu1sp]
  · rw [base_eq k1.sp, hu1B]
  · rw [k1.trace, hu1tr]
  · rw [k1.reads, hu1rd]
  · refine WordsAt.of_parts (fun i hi => ?_) ?_
    · have := val1 i hi
      rw [Nat.zero_add] at this
      exact valAt_below hsp hmem (by omega) hi this
    · exact valAt_store2 hsp hmem (by omega) ⟨rfl, rfl⟩
  · rw [base_eq k1.sp, hB1] at hc
    rw [hmem, hvB, store2_below (sp := u1.base b) (x := 8 * s0.length) (by rw [hB1]; omega)
        (by rw [hB1]; omega),
      out1 c fun i hi => outside_below (by rw [hB1]; omega) (by rw [hB1]; omega), hu1m]

/-- `main` from its entry at `base`, counted: the start's steps and those of the first `n`
windows, as `main_loop_steps` states them.  The stack that `StackOk` states is the one at x2 after
the start, which lowers x2 by the outgoing area and raises it by the bias, and `b.setX sp` gives
that x2. -/
theorem main_run_steps {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (g0 : G) (hs0 : words g0 = s0) (b : State)
    (hpc : b.pc = base) (hfit : 8 * (s0.length + 1) ≤ b.sp.toNat)
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k)
      (b.setX sp (b.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat (biasOf m k s0))))
    (hsr : AreaHolds P m k header pages limit st b) (n : Nat) :
    Counted P σ code b (after base (mainStart s0 (biasOf m k s0))) n
      (WindowBound m k header words tick g0 (fun j => σ (j + b.reads)))
      (fun i => b.trace ++
        windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + b.reads))) i) := by
  obtain ⟨f, fs', sig, bb, -, -, -, -, -, -, hbias, main, fns, area, -, hmain, hml, -, his⟩ :=
    gen_program_entry hg
  obtain ⟨wds, o0, o1, o2, o3, harea, h1, h2, hw, hmeq, -, -, -, -⟩ := gen_main hmain
  have hsl : (mainStartCode bb s0 wds).length = mainStart s0 bb := by
    rw [hmeq] at hml
    simp only [mainSize, mainDecode, mainRead, mainWrite, liWord, List.length_append,
      List.length_cons, List.length_nil] at hml
    omega
  have hbb : biasOf m k s0 = bb := hbias
  have hcode' := hcode
  rw [his, hmeq] at hcode'
  have hcM :=
    (CodeAt.append.mp (CodeAt.append.mp (CodeAt.append.mp (CodeAt.append.mp hcode').1).1).1).1
  have hcS := (CodeAt.append.mp (CodeAt.append.mp (CodeAt.append.mp hcM).1).1).1
  rw [← hpc] at hcS
  have hB' : (b.setX sp (b.sp - UInt32.ofNat (8 * (s0.length + 1)) +
      UInt32.ofNat (biasOf m k s0))).base (biasOf m k s0) =
      b.sp - UInt32.ofNat (8 * (s0.length + 1)) := UInt32.add_sub_cancel _ _
  have hal' := hstk.aligned
  have hram' := hstk.ram
  have hlim := hstk.limit
  rw [hB'] at hal' hram' hlim
  obtain ⟨t0, r0, p0, sp0, B0, tr0, rd0, wa0, mem0⟩ := main_start (P := P) (σ := σ) harea h1 h2
    hw hcS hal' hfit hram'
  have hp0 : t0.pc = after base (mainStart s0 (biasOf m k s0)) := by rw [p0, hpc, hsl, hbb]
  have hsp0 : t0.sp = (b.setX sp (b.sp - UInt32.ofNat (8 * (s0.length + 1)) +
      UInt32.ofNat (biasOf m k s0))).sp := by
    show t0.sp = b.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat (biasOf m k s0)
    rw [hbb, ← B0]
    exact (UInt32.sub_add_cancel _ _).symm
  have h := main_loop_steps (P := P) (σ := σ) (code := code) hlen hcall hreset hm hg hcode hal
    hcov hdev
    hat hJ hcap g0 t0 hp0 (hstk.congr hsp0)
    (hsr.congr fun a ha => mem0 a (by rw [B0]; omega)) (by rw [hs0, hbb]; exact wa0) n
  rw [hp0, tr0, rd0] at h
  exact h.of_reach r0

/-- `main` from its entry at `base`, with x2 above the outgoing area and the stack that `StackOk`
states for x2 after the start, as `main_run_steps` states it: the start and the first `n` windows
reach the loop's head with the traces of the windows appended. -/
theorem main_run {G : Type} {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr} {words : G → List UInt64}
    (hlen : ∀ g, (words g).length = s0.length) {tick : G → UInt64 → G × UInt64}
    {J J' : Heap → Store Unit → Prop} (hcall : StepCall m k words tick J J')
    (hreset : ResetOk m k J J') (hm : m.imports = [])
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) (hcov : reachCovered m k = true)
    (hdev : DevWindow P dev) {st : Store Unit} {heap : Heap} (hat : heap.At st) (hJ : J' heap st)
    (hcap : st.memoryCap m 0 ≤ 65535) (g0 : G) (hs0 : words g0 = s0) (b : State)
    (hpc : b.pc = base) (hfit : 8 * (s0.length + 1) ≤ b.sp.toNat)
    (hstk : StackOk P (biasOf m k s0) limit (s0.length + 1) (stackBound m k)
      (b.setX sp (b.sp - UInt32.ofNat (8 * (s0.length + 1)) + UInt32.ofNat (biasOf m k s0))))
    (hsr : AreaHolds P m k header pages limit st b) (n : Nat) :
    ∃ t, Reach P σ code b t ∧ t.pc = after base (mainStart s0 (biasOf m k s0)) ∧
      t.trace = b.trace ++ windows (reqTrace (devBus dev) tick g0 (fun j => σ (j + b.reads))) n :=
  (main_run_steps (P := P) (σ := σ) (code := code) hlen hcall hreset hm hg hcode hal hcov hdev
    hat hJ hcap g0 hs0 b hpc hfit hstk hsr n).reach

end LeanExe.RV32
