module

public import LeanExe.RV32.Proof.Gens
public import LeanExe.ProofKit.Exec
public import Interpreter.Wasm.Semantics.Lemmas

@[expose] public section

/-!
The simulation of instruction lists and of `block`, `loop`, and `if`, after
`LeanExe/M7/Proof/Constructs.lean`.  The generator places a block's end, an `if`'s `else` code, and
its end at the addresses that `instrSize` and `listSize` compute before it emits the bodies, so
the proofs rest on `genList_size`.  A block and a loop emit no code of their own, and a branch to a
loop targets the loop's first instruction.  An `if` loads its condition into x3 and branches with
the long branch, `BNE x3, x0` over a `JAL x0` to the `else` code, and its `then` code ends with a
`JAL x0` to the end.  `construct_outcome` gives the outcome of a construct from its body's: a
fall-through and a branch to the construct reach the construct's end with the values that it keeps
over the stack of its entry, a branch further out and a return pass through, and `Inv.of_kept`
rebuilds the relation at a branch's target.  `sim_loop` proves a loop by induction on the fuel,
since a branch to the loop's head runs the loop again at one less fuel from the stack of its entry.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Aligned runs -/

theorem alignedExec_head {α : Type} {F : Nat} {m : Module} {st : Store α} {sl : Locals}
    {i : Instruction} {rest : Program} {env : HostEnv α}
    (h : AlignedExec F m st sl (i :: rest) env) :
    AlignedOne F m st sl i env := by
  simp only [AlignedExec] at h
  exact h.1

theorem alignedExec_tail {α : Type} {F : Nat} {m : Module} {st st' : Store α} {sl sl' : Locals}
    {i : Instruction} {rest : Program} {env : HostEnv α}
    (h : AlignedExec F m st sl (i :: rest) env)
    (hr : execOne F m st sl i env = .Fallthrough st' sl') : AlignedExec F m st' sl' rest env := by
  simp only [AlignedExec, hr] at h
  exact h.2

theorem alignedOne_iff {α : Type} {f pa ra : Nat} {m : Module} {st : Store α} {sl : Locals}
    {thn els : Program} {pts rts : List ValueType} {env : HostEnv α} {c : UInt32}
    {vs : List Value} (h : AlignedOne (f + 1) m st sl (.iff pa ra thn els pts rts) env)
    (hv : sl.values = .i32 c :: vs) :
    AlignedExec f m st { sl with values := vs } (if c ≠ 0 then thn else els) env := by
  simp only [AlignedOne, hv] at h
  exact h

theorem alignedOne_block {α : Type} {f pa ra : Nat} {m : Module} {st : Store α} {sl : Locals}
    {body : Program} {pts rts : List ValueType} {env : HostEnv α}
    (h : AlignedOne (f + 1) m st sl (.block pa ra body pts rts) env) :
    AlignedExec f m st sl body env := by
  simp only [AlignedOne] at h
  exact h

/-- The aligned run of a loop is its body's and, after a branch back to the loop's head, the
loop's from the next state at one less fuel. -/
theorem alignedOne_loop {α : Type} {f pa ra : Nat} {m : Module} {st : Store α} {sl : Locals}
    {body : Program} {pts rts : List ValueType} {env : HostEnv α}
    (h : AlignedOne (f + 1) m st sl (.loop pa ra body pts rts) env) :
    AlignedExec f m st sl body env ∧
      ∀ st' sl', Wasm.exec f m st sl body env = .Break 0 st' sl' →
        AlignedOne f m st' { sl' with values := sl'.values.take pa ++ sl.values.drop pa }
          (.loop pa ra body pts rts) env := by
  simp only [AlignedOne] at h
  refine ⟨h.1, fun st' sl' he => ?_⟩
  have h2 := h.2
  rw [he] at h2
  exact h2

theorem CallsOk.mono {F G : Nat} {m : Module} {callee : Table} {S : Shared} {need : Nat → Nat}
    (h : CallsOk P σ code F m callee S need) (hle : G ≤ F) :
    CallsOk P σ code G m callee S need :=
  fun k c hk g hg => h k c hk g (by omega)

/-! ## Composition -/

theorem genInstr_base {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {inst : Instruction} {is : List Instr} {σ' : List ValueType} (hcov : coveredInstr inst = true)
    (hg : genInstr E ctl σs a inst = .ok (is, some σ')) (hb : curBase ctl ≤ σs.length) :
    curBase ctl ≤ σ'.length := by
  cases inst with
  | localGet i =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := gen_localGet hg; cases he; simp; omega
  | localSet i =>
      obtain ⟨h1, _, _, _, _, _, _, _, _, _, he⟩ := gen_localSet hg; cases he; simp; omega
  | localTee i =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := gen_localTee hg; cases he; exact hb
  | constI64 v =>
      simp only [genInstr] at hg
      obtain ⟨_, _, _, _, he⟩ := gen_const hg; cases he; simp; omega
  | const v =>
      simp only [genInstr] at hg
      obtain ⟨_, _, _, _, he⟩ := gen_const hg; cases he; simp; omega
  | eq =>
      simp only [genInstr] at hg
      obtain ⟨h1, -, -, -, -, -, -, he⟩ := gen_bin32 hg
      cases he; simp; omega
  | unreachable => obtain ⟨_, he⟩ := gen_unreachable hg; cases he
  | memorySize =>
      obtain ⟨_, _, _, _, _, _, he⟩ := gen_memorySize hg
      cases he; simp; omega
  | memoryGrow =>
      obtain ⟨_, _, h1, _, _, _, _, _, he⟩ := gen_memoryGrow hg
      cases he; simp; omega
  | addI64 | subI64 | andI64 | orI64 | xorI64 | mulI64 | eqI64 | neI64 | ltUI64 | leUI64
  | geUI64 | ltSI64 | leSI64 =>
      simp only [genInstr] at hg
      obtain ⟨h1, -, -, -, -, -, -, he⟩ := gen_bin hg
      cases he; simp; omega
  | eqzI64 => obtain ⟨h1, _, _, _, _, he⟩ := gen_eqzI64 hg; cases he; simp; omega
  | extendUI32 => obtain ⟨h1, _, he⟩ := gen_extendUI32 hg; cases he; simp; omega
  | wrapI64 => obtain ⟨h1, _, _, _, _, he⟩ := gen_wrapI64 hg; cases he; simp; omega
  | load64 off =>
      obtain ⟨_, _, h1, _, _, _, _, _, _, _, _, he⟩ := gen_load64 hg
      cases he; simp; omega
  | store64 off =>
      obtain ⟨_, _, h1, _, _, _, _, _, _, _, _, _, _, _, he⟩ := gen_store64 hg
      cases he; simp; omega
  | globalGet i =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := gen_globalGet hg
      cases he; simp; omega
  | globalSet i =>
      obtain ⟨_, _, h1, _, _, _, _, _, _, he⟩ := gen_globalSet hg
      cases he; simp; omega
  | shlI64 | shrUI64 | shrSI64 =>
      simp only [genInstr] at hg
      obtain ⟨h1, -, -, -, -, -, -, he⟩ := gen_shift hg
      cases he; simp; omega
  | divUI64 | remUI64 =>
      simp only [genInstr] at hg
      obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he⟩ := gen_div hg
      cases he; simp; omega
  | iff pa ra thn els pts rts =>
      obtain ⟨_, _, _, h1, _, _, _, _, he, _⟩ := gen_iff hg
      cases he; simp; omega
  | br n => obtain ⟨_, _, _, he⟩ := gen_br hg; cases he
  | ret => obtain ⟨_, _, _, he⟩ := gen_ret hg; cases he
  | br_if n =>
      obtain ⟨h1, _, _, _, _, he, _⟩ := gen_br_if hg
      cases he; simp; omega
  | block pa ra body pts rts =>
      obtain ⟨_, _, _, he, _⟩ := gen_block hg
      cases he; simp; omega
  | loop pa ra body pts rts =>
      obtain ⟨_, _, _, he, _⟩ := gen_loop hg
      cases he; simp; omega
  | call k =>
      obtain ⟨_, _, _, _, hbp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ := gen_call hg
      cases he; simp; omega
  | _ => simp [coveredInstr] at hcov

/-! ## The enclosing constructs -/

theorem CtlOk.push {ctl : List Ctl} (hctl : CtlOk ctl) {t : Ctl} (hb : curBase ctl ≤ t.base)
    (ha : t.target.toNat % 4 = 0) : CtlOk (t :: ctl) :=
  ⟨List.cons_ne_nil _ _, fun t' ht' => by
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Nat.le_refl _
    · exact Nat.le_trans (hctl.bases t' ht') hb, fun t' ht' => by
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ha
    · exact hctl.aligned t' ht'⟩

theorem getLast?_push {t : Ctl} {ctl : List Ctl} (h : ctl ≠ []) :
    (t :: ctl).getLast? = ctl.getLast? := by
  cases ctl with
  | nil => exact absurd rfl h
  | cons c cs => simp

/-- An outcome from a state that the model reaches from `ms` in at most `c1` steps with x2, the
device trace, the read count, the words that `BodyKeeps` names, and the operand slots below the
innermost base unchanged, as an outcome from `ms` with the steps added. -/
theorem Outcome.trans {E : Env} {ctl : List Ctl} {fin : Option (List ValueType)} {endA : UInt32}
    {α : Type} {r : Continuation α} {ms ms1 : State} {c1 c2 : Nat} (hctl : CtlOk ctl)
    (hr : Steps P σ code c1 ms ms1) (hsp : ms1.sp = ms.sp) (htr : ms1.trace = ms.trace)
    (hrd : ms1.reads = ms.reads) (hk : BodyKeeps E.frame (ms.base E.bias) ms ms1)
    (hb : Below E.bias E.frame (curBase ctl) ms ms1)
    (ho : Outcome P σ code E ctl fin endA r c2 ms1) :
    Outcome P σ code E ctl fin endA r (c1 + c2) ms := by
  cases r with
  | Fallthrough st' sl' =>
      obtain ⟨σ', hf, ms', hr', hp, hsp', htr', hrd', hk', hb', hinv', hsr'⟩ := ho
      rw [base_eq hsp] at hk'
      exact ⟨σ', hf, ms', hr.trans hr', hp, hsp'.trans hsp, htr'.trans htr, hrd'.trans hrd,
        hk.trans hk', hb.trans hb' hsp, hinv', hsr'⟩
  | Break k st' sl' =>
      obtain ⟨t, ht, ms', hr', hp, hsp', htr', hrd', hk', hb', hl', hkt', hsr'⟩ := ho
      rw [base_eq hsp] at hk'
      exact ⟨t, ht, ms', hr.trans hr', hp, hsp'.trans hsp, htr'.trans htr, hrd'.trans hrd,
        hk.trans hk', (hb.mono (hctl.bases t (List.mem_of_getElem? ht))).trans hb' hsp, hl',
        hkt', hsr'⟩
  | Return st' vs =>
      obtain ⟨t, ht, ms', hr', hp, hsp', htr', hrd', hk', hkt', hsr'⟩ := ho
      rw [base_eq hsp] at hk'
      exact ⟨t, ht, ms', hr.trans hr', hp, hsp'.trans hsp, htr'.trans htr, hrd'.trans hrd,
        hk.trans hk', hkt', hsr'⟩
  | Trap _ _ => trivial
  | Invalid _ => trivial
  | OutOfFuel => trivial
  | ReturnCall _ _ _ => exact ho.elim
  | Throwing _ _ _ _ => exact ho.elim

/-! ## Instruction lists -/

/-- The simulation of every covered list at fuel `F` from that of every covered instruction. -/
theorem prog_sim {F : Nat} (hI : ∀ inst, coveredInstr inst = true → InstrSim P σ code F inst) :
    ListSim P σ code F := by
  intro E ctl σs a p
  induction p generalizing σs a with
  | nil =>
      intro is fin _ hg hcode hev hdiv hb hctl α m st sl ms hinv hsr hpc hal need D hcl hD hroom
      obtain ⟨rfl, rfl⟩ := gen_nil hg
      rw [ProofKit.exec_nil]
      exact ⟨σs, rfl, ms, (Steps.refl _).mono (Nat.zero_le _), by rw [hpc, after_eq]; simp, rfl,
        rfl, rfl, BodyKeeps.refl _ _ _, Below.refl _ _ _ _, hinv, hsr⟩
  | cons i rest ih =>
      intro is fin hc hg hcode hev hdiv hb hctl α m st sl ms hinv hsr hpc hal need D hcl hD hroom
      simp only [coveredList, Bool.and_eq_true] at hc
      have hDi : ∀ j ∈ callsOf i, need j ≤ D := fun j hj =>
        hD j (by simp only [callsIn]; exact List.mem_append_left _ hj)
      have hDr : ∀ j ∈ callsIn rest, need j ≤ D := fun j hj =>
        hD j (by simp only [callsIn]; exact List.mem_append_right _ hj)
      have hali : E.area.isSome = true → m.memIs64 = false ∧ AlignedOne F m st sl i {} :=
        fun h => ⟨(hal h).1, alignedExec_head (hal h).2⟩
      obtain ⟨c1, f1, h1, ⟨rfl, his, rfl⟩ | ⟨σ', c2, rfl, h2, rfl⟩⟩ := gen_cons hg
      · subst his
        have hi := hI i hc.1 E ctl σs a _ none h1 hcode hev hdiv hb hctl m st sl ms hinv hsr hpc
          hali need D hcl hDi hroom
        rw [ProofKit.exec_cons, costExec_cons]
        revert hi
        cases execOne F m st sl i with
        | Fallthrough st' sl' =>
            intro hi
            obtain ⟨_, hn, _⟩ := hi
            cases hn
        | _ => intro hi; exact hi.mono (Nat.le_add_right _ _)
      · have hc' := (CodeAt.append (code := code)).mp hcode
        have hi := hI i hc.1 E ctl σs a c1 (some σ') h1 hc'.1 hev hdiv hb hctl m st sl ms hinv hsr
          hpc hali need D hcl hDi hroom
        rw [ProofKit.exec_cons, costExec_cons]
        revert hi
        cases hex : execOne F m st sl i with
        | Fallthrough st' sl' =>
            intro hi
            obtain ⟨σ'', hn, ms1, hr, hp, hsp, htr, hrd, hk, hbl, hinv1, hsr1⟩ := hi
            cases hn
            rw [← after_eq] at hc'
            have ho := ih σ' (after a c1.length) c2 fin hc.2 h2 hc'.2 (after_mod4 hev _)
              hdiv (genInstr_base hc.1 h1 hb) hctl m st' sl' ms1 hinv1 hsr1 hp
              (fun h => ⟨(hal h).1, alignedExec_tail (hal h).2 hex⟩) need D hcl hDr
              (by unfold room at *; rw [base_eq hsp]; exact hroom)
            rw [after_after, ← List.length_append] at ho
            exact Outcome.trans hctl hr hsp htr hrd hk hbl ho
        | _ => intro hi; exact hi.of_ne_fall (Nat.le_add_right _ _) (by intro _ _ h; cases h)

/-! ## Results of constructs -/

/-- The values that a branch to `t` carries, read through the reverse of their prefix. -/
theorem Kept.valAt {b : Nat} {fr : Frame} {t : Ctl} {vs : List Value} {s : State}
    (h : Kept b fr t vs s) {i : Nat} {v : Value} (hv : (vs.take t.arity).reverse[i]? = some v) :
    ValAt b s (fr.opAt (t.base + i)) v := by
  have hl := h.len
  have hi : i < t.arity := by
    have := getElem?_reverse_lt hv
    simp at this
    omega
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_take] at hv
  simp only [List.length_take, Nat.min_eq_left hl, show t.arity - 1 - i < t.arity by omega,
    ↓reduceIte] at hv
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
  rw [← hv]
  exact h.vals i hi

/-- A related stack of exactly the values that a branch to `t`, of base 0, carries. -/
theorem Kept.of_inv {E : Env} {σs : List ValueType} {sl : Locals} {s : State} {t : Ctl}
    (hinv : Inv P E σs sl s) (hb : t.base = 0) (hσ : σs = t.types) :
    Kept E.bias E.frame t sl.values s := by
  have hl := hinv.len
  have hh := hinv.height
  have hla : sl.values.length = t.arity := by rw [hl, hσ]; rfl
  refine ⟨by omega, by rw [hb]; omega, fun j hj => ?_, ?_⟩
  · have := hinv.stack j (sl.values[t.arity - 1 - j]'(by omega)) (by
      rw [List.getElem?_reverse (by omega),
        show sl.values.length - 1 - j = t.arity - 1 - j by omega]
      exact List.getElem?_eq_getElem _)
    rwa [hb, Nat.zero_add]
  · rw [List.take_of_length_le (by omega), ← hσ]
    exact hinv.types

/-- The relation at the target of a branch out of a construct `t`, whose carried values `Kept`
places from `t.base` up, over the stack `below` of the construct's entry, whose slots keep their
values from `ms`. -/
theorem Inv.of_kept {E : Env} {t : Ctl} {below : List Value} {σb : List ValueType}
    {ms ms' : State} {sl' : Locals} (hframe : FrameOk P E.bias E.frame E.limit ms)
    (hsp : ms'.sp = ms.sp)
    (hbelow : ∀ h v, below.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v)
    (hbt : Typed σb below) (hlen : below.length = t.base)
    (hb : Below E.bias E.frame t.base ms ms')
    (hl : LocalsOk E (sl'.params ++ sl'.locals) ms') (hk : Kept E.bias E.frame t sl'.values ms') :
    Inv P E (t.types ++ σb)
      { params := sl'.params, locals := sl'.locals,
        values := sl'.values.take t.types.length ++ below } ms' := by
  have hk1 := hk.len
  have hk2 := hk.fits
  have harity : t.arity = t.types.length := rfl
  refine ⟨by simp [hlen]; omega, fun h v hv => ?_, hl.count, hl.vals, hl.types,
    hframe.congr hsp, hk.types.append hbt⟩
  change (sl'.values.take t.types.length ++ below).reverse[h]? = some v at hv
  rw [List.reverse_append] at hv
  by_cases hh : h < below.length
  · rw [List.getElem?_append_left (by simpa using hh)] at hv
    exact (hbelow h v hv).congr hsp (hb h (by omega))
  · rw [List.getElem?_append_right (by simp; omega)] at hv
    simp only [List.length_reverse] at hv
    have hv' := hk.valAt hv
    rwa [show t.base + (h - below.length) = h by omega] at hv'

/-- The outcome of a construct whose body, under the construct `t` and from `ms1`, gives `r` in at
most `cb` steps, where the model reaches `ms1` from `ms` in at most `c1` steps with x2 and the
memory unchanged, the end `endB` of the body leads to `endT` in at most `cj` steps, and a branch to
`t` reaches `endT`, over the stack `below` of the types `σb`. -/
theorem construct_outcome {E : Env} {ctl : List Ctl} {α : Type} {r : Continuation α} {t : Ctl}
    {below : List Value} {σb : List ValueType} {ms ms1 : State} {fb : Option (List ValueType)}
    {endB endT : UInt32} {ra c1 cb cj : Nat} (hra : t.types.length = ra) (hctl : CtlOk ctl)
    (hb : curBase ctl ≤ t.base) (htg : t.target = endT)
    (hframe : FrameOk P E.bias E.frame E.limit ms)
    (hbelow : ∀ h v, below.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v)
    (hbt : Typed σb below) (hlen : below.length = t.base) (hr1 : Steps P σ code c1 ms ms1)
    (hsp1 : ms1.sp = ms.sp) (htr1 : ms1.trace = ms.trace) (hrd1 : ms1.reads = ms.reads)
    (hmem1 : ms1.mem = ms.mem) (hfb : ∀ x, fb = some x → x = t.types ++ σb)
    (hjump : ∀ s : State, s.pc = endB → ∃ s', Steps P σ code cj s s' ∧ s'.pc = endT ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.trace = s.trace ∧ s'.reads = s.reads)
    (ho : Outcome P σ code E (t :: ctl) fb endB r cb ms1) :
    Outcome P σ code E ctl (some (t.types ++ σb)) endT (ProofKit.blockResult ra below r)
      (c1 + (cb + cj)) ms := by
  subst hra
  cases r with
  | Fallthrough st' sl' =>
      obtain ⟨σ', hf, ms2, hr2, hp2, hsp2, htr2, hrd2, hk2, hb2, hinv2, hsr2⟩ := ho
      have hσ' := hfb σ' hf
      subst hσ'
      obtain ⟨ms3, hr3, hp3, hsp3, hmem3, htr3, hrd3⟩ := hjump ms2 hp2
      have hty' := hinv2.types
      have hl' : sl'.values.length = t.types.length + t.base := by
        rw [← hty'.length, List.length_append, hbt.length, hlen]
      rw [base_eq hsp1] at hk2
      have hsp21 : ms2.sp = ms.sp := hsp2.trans hsp1
      refine ⟨_, rfl, ms3, hr1.trans (hr2.trans hr3), hp3, by rw [hsp3, hsp21],
        by rw [htr3, htr2, htr1], by rw [hrd3, hrd2, hrd1],
        ((BodyKeeps.of_mem hmem1).trans hk2).trans (BodyKeeps.of_mem hmem3), ?_, ?_,
        hsr2.congr (KeepsBelow.of_mem hmem3)⟩
      · exact ((Below.of_mem hmem1).trans (hb2.mono hb) hsp1).trans (Below.of_mem hmem3) hsp21
      · refine ⟨by have := hinv2.height; simp [hlen]; omega, fun h v hv => ?_, hinv2.count,
          fun i v o h1 h2 => (hinv2.locals i v o h1 h2).of_mem hsp3 hmem3, hinv2.ltypes,
          hinv2.frame.congr hsp3, ?_⟩
        · change (sl'.values.take t.types.length ++ below).reverse[h]? = some v at hv
          rw [List.reverse_append] at hv
          by_cases hh : h < below.length
          · rw [List.getElem?_append_left (by simpa using hh)] at hv
            have h1 : SlotSame E.bias ms ms3 (E.frame.opAt h) :=
              ((SlotSame.trans (⟨by rw [hmem1], by rw [hmem1]⟩ : SlotSame E.bias ms ms1 _)
                (hb2 h (by show h < t.base; omega)) hsp1).trans
                (⟨by rw [hmem3], by rw [hmem3]⟩ : SlotSame E.bias ms2 ms3 _) hsp21)
            exact (hbelow h v hv).congr (by rw [hsp3, hsp21]) h1
          · rw [List.getElem?_append_right (by simp; omega)] at hv
            simp only [List.length_reverse] at hv
            have e : sl'.values.reverse[h]? = some v := by
              rw [← List.take_append_drop t.types.length sl'.values, List.reverse_append,
                List.getElem?_append_right (by simp; omega)]
              simp only [List.length_reverse, List.length_drop]
              rw [show h - (sl'.values.length - t.types.length) = h - below.length by omega]
              exact hv
            exact (hinv2.stack h v e).of_mem hsp3 hmem3
        · have := hty'.take t.types.length
          rw [List.take_left] at this
          exact this.append hbt
  | Break k st' sl' =>
      obtain ⟨t', ht', ms2, hr2, hp2, hsp2, htr2, hrd2, hk2, hb2, hl2, hkt2, hsr2⟩ := ho
      rw [base_eq hsp1] at hk2
      have hsp21 : ms2.sp = ms.sp := hsp2.trans hsp1
      cases k with
      | zero =>
          have ht0 : t' = t := by simpa using ht'.symm
          subst ht0
          have hb20 : Below E.bias E.frame t'.base ms ms2 := (Below.of_mem hmem1).trans hb2 hsp1
          exact ⟨_, rfl, ms2, (hr1.trans hr2).mono (by omega), hp2.trans htg, hsp21,
            by rw [htr2, htr1],
            by rw [hrd2, hrd1], (BodyKeeps.of_mem hmem1).trans hk2, hb20.mono hb,
            Inv.of_kept hframe hsp21 hbelow hbt hlen hb20 hl2 hkt2, hsr2⟩
      | succ k =>
          exact ⟨t', by simpa using ht', ms2, (hr1.trans hr2).mono (by omega), hp2, hsp21,
            by rw [htr2, htr1],
            by rw [hrd2, hrd1], (BodyKeeps.of_mem hmem1).trans hk2,
            (Below.of_mem hmem1).trans hb2 hsp1, hl2, hkt2, hsr2⟩
  | Return st' vs =>
      obtain ⟨t', ht', ms2, hr2, hp2, hsp2, htr2, hrd2, hk2, hkt2, hsr2⟩ := ho
      rw [base_eq hsp1] at hk2
      exact ⟨t', by rwa [getLast?_push hctl.nonempty] at ht', ms2, (hr1.trans hr2).mono (by omega),
        hp2,
        hsp2.trans hsp1, by rw [htr2, htr1], by rw [hrd2, hrd1],
        (BodyKeeps.of_mem hmem1).trans hk2, hkt2, hsr2⟩
  | Trap _ _ => trivial
  | Invalid _ => trivial
  | OutOfFuel => trivial
  | ReturnCall _ _ _ => exact ho.elim
  | Throwing _ _ _ _ => exact ho.elim

/-! ## `if` -/

/-- `BNE x3, x0` taken. -/
theorem steps_bne3_taken {u : State} {off : Int} (hc : CodeAt code u.pc [Instr.bTo (.bne 3 0) off])
    (he : off % 2 = 0) (hlo : -4096 ≤ off) (hhi : off < 4096) (h0 : u.x 3 ≠ 0)
    (h4 : (u.pc + UInt32.ofInt off) % 4 = 0) :
    Steps P σ code 1 u { u with pc := u.pc + UInt32.ofInt off } := by
  have e : exec P σ (Instr.bTo (.bne 3 0) off) u =
      some { u with pc := u.pc + UInt32.ofInt off } := by
    simp only [exec_bTo_bne 3 0 he hlo hhi u, State.x_zero, ne_eq, h0, not_false_eq_true,
      ↓reduceIte]
    exact jump_ok u h4
  exact steps_exec hc e (Steps.refl _)

/-- `BNE x3, x0` not taken. -/
theorem steps_bne3_fall {u : State} {off : Int} (hc : CodeAt code u.pc [Instr.bTo (.bne 3 0) off])
    (he : off % 2 = 0) (hlo : -4096 ≤ off) (hhi : off < 4096) (h0 : u.x 3 = 0) :
    Steps P σ code 1 u { u with pc := u.pc + 4 } := by
  have e : exec P σ (Instr.bTo (.bne 3 0) off) u = some { u with pc := u.pc + 4 } := by
    simp only [exec_bTo_bne 3 0 he hlo hhi u, State.x_zero, h0, ne_eq, not_true_eq_false,
      ↓reduceIte]
  exact steps_exec hc e (Steps.refl _)

/-- Code at `a + 4 k` is at `after a n` when `k = n`. -/
theorem CodeAt.of_len {a : UInt32} {l : List Instr} {k n : Nat}
    (h : CodeAt code (a + UInt32.ofNat (4 * k)) l) (hk : k = n) : CodeAt code (after a n) l := by
  subst hk; rwa [after_eq]

theorem sim_iff {f : Nat} (hP : ListSim P σ code f) (pa ra : Nat) (thn els : List Instruction)
    (pts rts : List ValueType) (hct : coveredList thn = true) (hce : coveredList els = true) :
    InstrSim P σ code (f + 1) (.iff pa ra thn els pts rts) := by
  intro E ctl σs a is fin hgen hcode hev hdiv hb hctl α m st sl ms hinv hsr hpc hal need D hcl hD
    hroom
  obtain ⟨rfl, -, hrl, hb1, hhead, hlt, c1, c2, rfl, ti, ta, ei, ea, oq, ob, hti, hei, hta, hea,
    q1, q2, q3, q4, b1, b2, b3, b4, his⟩ := gen_iff hgen
  have st0 := genList_size _ _ _ thn ti ta hct hti
  have se0 := genList_size _ _ _ els ei ea hce hei
  simp only [List.map_cons, Ctl.arity_mk, List.length_reverse, hrl, List.length_tail] at st0 se0
  have hDt : ∀ j ∈ callsIn thn, need j ≤ D := fun j hj =>
    hD j (by simp only [callsOf]; exact List.mem_append_left _ hj)
  have hDe : ∀ j ∈ callsIn els, need j ≤ D := fun j hj =>
    hD j (by simp only [callsOf]; exact List.mem_append_right _ hj)
  generalize (listSize (sigOf E.callee) (ra :: ctl.map (·.arity)) (σs.length - 1) thn).1 = Lt
    at *
  generalize (listSize (sigOf E.callee) (ra :: ctl.map (·.arity)) (σs.length - 1) els).1 = Le
    at *
  have htl : ti.length = Lt := st0.1
  have hel : ei.length = Le := se0.1
  have hend : after a is.length = after (after (after a (3 + Lt)) 1) Le := by
    rw [his]
    simp only [List.length_append, List.length_cons, List.length_nil, htl, hel, after_after]
  rw [hend]
  rw [his] at hcode
  -- the condition
  have hh := hinv.len
  obtain ⟨c, vs, hv⟩ := hinv.types.i32_head hhead
  have halb : E.area.isSome = true → m.memIs64 = false ∧
      AlignedExec f m st { sl with values := vs } (if c ≠ 0 then thn else els) {} :=
    fun h => ⟨(hal h).1, alignedOne_iff (hal h).2 hv⟩
  rw [ProofKit.execOne_iff m st sl {} f 0 ra thn els pts rts c vs hv, List.drop_zero,
    costOne_iff hv]
  have hvl : vs.length = σs.length - 1 := by
    rw [hv, List.length_cons] at hh; exact Nat.eq_sub_of_add_eq hh
  have htop : ValAt E.bias ms (E.frame.opAt (σs.length - 1)) (.i32 c) := by
    have := hinv.stack vs.length (.i32 c) (by
      rw [hv, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
        Nat.sub_self, List.getElem?_cons_zero])
    rwa [hvl] at this
  have hc32 : load32 ms.mem (ms.base E.bias + UInt32.ofNat (E.frame.opAt (σs.length - 1))) =
      c := htop.1
  have hty := hinv.types
  rw [hv] at hty
  obtain ⟨hk8, hklr, hlrs⟩ := E.frame.opAt_bounds hlt
  have hfit := hinv.frame.fits
  -- the pieces of the code
  obtain ⟨hc4, hcE⟩ := CodeAt.append.mp hcode
  obtain ⟨hc3, hcB⟩ := CodeAt.append.mp hc4
  obtain ⟨hc2, hcT⟩ := CodeAt.append.mp hc3
  obtain ⟨hcL, hc2'⟩ := CodeAt.cons.mp hc2
  obtain ⟨hcQ, hcJ⟩ := CodeAt.cons.mp hc2'
  have hcE' : CodeAt code (after (after a (3 + Lt)) 1) ei := by
    rw [after_after]
    exact hcE.of_len (by simp only [List.length_append, List.length_cons, List.length_nil, htl])
  have hcB' : CodeAt code (after a (3 + Lt)) [Instr.jalTo 0 ob] := hcB.of_len (by
    simp only [List.length_append, List.length_cons, List.length_nil, htl])
  have hcT' : CodeAt code (after a 3) ti := hcT.of_len rfl
  -- `LW` and `BNE`
  have hokL : SlotsOk P ms.sp
      [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] :=
    slotsOk_lw (t := 3) (by decide) c1 c2 (hinv.frame.word (by omega) (by omega))
      (slotsOk_nil _)
  obtain ⟨mL, sL, xL⟩ := slotRun_lw3 (P := P) (σ := σ) ms c1 c2
  rw [← hpc] at hcL
  obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hokL hcL
  generalize hu : slotRun P σ [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) -
    E.bias))] ms = u at r1 p1 k1 mL sL xL
  replace r1 : Steps P σ code 1 ms u := r1
  have hpu : u.pc = after a 1 := by rw [p1, hpc, after_eq]; rfl
  have hx3 : u.x 3 = c := by rw [xL, hc32]
  rw [show a + 4 = u.pc by rw [hpu, after_eq] <;> rfl] at hcQ
  let t : Ctl :=
    { target := after (after (after a (3 + Lt)) 1) Le, types := rts.reverse,
      base := σs.length - 1 }
  have hbase : curBase (t :: ctl) ≤ σs.tail.length := by
    show σs.length - 1 ≤ σs.tail.length
    rw [List.length_tail]
    exact Nat.le_refl _
  have hctl' : CtlOk (t :: ctl) := hctl.push (show curBase ctl ≤ σs.length - 1 by omega)
    (after_mod4 (after_mod4 (after_mod4 hev _) _) _)
  have har : (t :: ctl).map Ctl.arity = ra :: ctl.map Ctl.arity := by simp [t, hrl]
  have hroom' : ∀ s : State, s.sp = ms.sp → D ≤ room E s := fun s hs => by
    unfold room at *
    rw [base_eq hs]
    exact hroom
  have hbelow : ∀ h v, vs.reverse[h]? = some v → ValAt E.bias ms (E.frame.opAt h) v :=
    fun h v hv' => hinv.stack h v (by
      rw [hv, getElem?_reverse_cons (getElem?_reverse_lt hv')]; exact hv')
  have hcl' := hcl.mono (Nat.le_succ f)
  by_cases hcz : c = 0
  · -- the `else` code
    rw [ite_eq_right (fun h => h hcz), ite_eq_right (fun h => h hcz)]
    rw [ite_eq_right (fun h => h hcz)] at halb
    have rB := steps_bne3_fall (P := P) (σ := σ) hcQ (by decide) (by decide) (by decide)
      (by rw [hx3, hcz])
    have hJ : ({ u with pc := u.pc + 4 } : State).pc + UInt32.ofInt oq =
        after (after a (3 + Lt)) 1 := by
      show u.pc + 4 + UInt32.ofInt oq = _
      rw [← q4, hpu, after_eq, after_eq] <;> rfl
    rw [show a + 4 + 4 = ({ u with pc := u.pc + 4 } : State).pc by
      show a + 4 + 4 = u.pc + 4
      rw [hpu, after_eq] <;> rfl] at hcJ
    have rJ := steps_jal0 (P := P) (σ := σ) hcJ q1 q2 q3 hJ
      (mod4_of_toNat (after_mod4 (after_mod4 hev _) _))
    obtain ⟨u1, hu1d⟩ : ∃ u1 : State, u1 = { u with pc := after (after a (3 + Lt)) 1 } :=
      ⟨_, rfl⟩
    have rJ' : Steps P σ code 1 { u with pc := u.pc + 4 } u1 := by rw [hu1d]; exact rJ
    have hu1pc : u1.pc = after (after a (3 + Lt)) 1 := by rw [hu1d]
    have hu1sp : u1.sp = ms.sp := by rw [hu1d]; exact sL
    have hu1m : u1.mem = ms.mem := by rw [hu1d]; exact mL
    have hu1tr : u1.trace = ms.trace := by rw [hu1d]; exact k1.trace
    have hu1rd : u1.reads = ms.reads := by rw [hu1d]; exact k1.reads
    have ho := hP E (t :: ctl) σs.tail _ els ei ea hce hei hcE'
      (after_mod4 (after_mod4 hev _) _) hdiv hbase hctl' m st { sl with values := vs } u1
      (Inv.pop hinv hv hu1sp hu1m) (hsr.congr (KeepsBelow.of_mem hu1m)) hu1pc halb need D hcl'
      hDe (hroom' u1 hu1sp)
    rw [hel, har] at ho
    exact (construct_outcome (t := t) (below := vs) (σb := σs.tail)
      (by show rts.reverse.length = ra; rw [List.length_reverse, hrl]) hctl
      (show curBase ctl ≤ σs.length - 1 by omega) rfl hinv.frame hbelow hty.tail hvl
      (r1.trans (rB.trans rJ')) hu1sp hu1tr hu1rd hu1m hea
      (fun s hs => ⟨s, .refl _, hs, rfl, rfl, rfl, rfl⟩) ho).mono (by omega)
  · -- the `then` code
    rw [ite_eq_left hcz, ite_eq_left hcz]
    rw [ite_eq_left hcz] at halb
    have h8 : u.pc + UInt32.ofInt 8 = after a 3 := by
      rw [hpu, after_eq, after_eq, UInt32.add_assoc]; rfl
    have rB := steps_bne3_taken (P := P) (σ := σ) hcQ (by decide) (by decide) (by decide)
      (by rw [hx3]; exact hcz) (by rw [h8]; exact mod4_of_toNat (after_mod4 hev 3))
    obtain ⟨u1, hu1d⟩ : ∃ u1 : State, u1 = { u with pc := after a 3 } := ⟨_, rfl⟩
    have rB' : Steps P σ code 1 u u1 := by rw [hu1d, ← h8]; exact rB
    have hu1pc : u1.pc = after a 3 := by rw [hu1d]
    have hu1sp : u1.sp = ms.sp := by rw [hu1d]; exact sL
    have hu1m : u1.mem = ms.mem := by rw [hu1d]; exact mL
    have hu1tr : u1.trace = ms.trace := by rw [hu1d]; exact k1.trace
    have hu1rd : u1.reads = ms.reads := by rw [hu1d]; exact k1.reads
    have ho := hP E (t :: ctl) σs.tail _ thn ti ta hct hti hcT' (after_mod4 hev _) hdiv hbase
      hctl' m st { sl with values := vs } u1 (Inv.pop hinv hv hu1sp hu1m)
      (hsr.congr (KeepsBelow.of_mem hu1m)) hu1pc halb need D hcl' hDt (hroom' u1 hu1sp)
    rw [htl, after_after, har] at ho
    exact (construct_outcome (t := t) (below := vs) (σb := σs.tail)
      (by show rts.reverse.length = ra; rw [List.length_reverse, hrl]) hctl
      (show curBase ctl ≤ σs.length - 1 by omega) rfl hinv.frame hbelow hty.tail hvl
      (r1.trans rB') hu1sp hu1tr hu1rd hu1m hta
      (fun s hs => ⟨_, steps_jal0 (s := s) (by rw [hs]; exact hcB') b1 b2 b3
        (by rw [hs]; exact b4) (mod4_of_toNat (after_mod4 (after_mod4 (after_mod4 hev _) _) _)),
        rfl, rfl, rfl, rfl, rfl⟩) ho).mono (by omega)

/-! ## `block` and `loop` -/

theorem sim_zero (inst : Instruction) : InstrSim P σ code 0 inst := by
  intro E ctl σs a is fin _ _ _ _ _ _ α m st sl ms _ _ _ _ _ _ _ _ _
  rw [ProofKit.execOne_zero]
  trivial

theorem sim_block {f : Nat} (hP : ListSim P σ code f) (pa ra : Nat) (body : List Instruction)
    (pts rts : List ValueType) (hcov : coveredList body = true) :
    InstrSim P σ code (f + 1) (.block pa ra body pts rts) := by
  intro E ctl σs a is fin hgen hcode hev hdiv hb hctl α m st sl ms hinv hsr hpc hal need D hcl hD
    hroom
  obtain ⟨rfl, -, hrl, rfl, fb, hl, hfb⟩ := gen_block hgen
  have hn := (genList_size _ σs a body is fb hcov hl).1
  simp only [List.map_cons, Ctl.arity_mk, List.length_reverse, hrl] at hn
  let t : Ctl := { target := after a is.length, types := rts.reverse, base := σs.length }
  have hl' : genList E (t :: ctl) σs a body = .ok (is, fb) := by
    show genList E ({ target := after a is.length, types := rts.reverse, base := σs.length } ::
      ctl) σs a body = _
    rw [hn]
    exact hl
  have ho := hP E (t :: ctl) σs a body is fb hcov hl' hcode hev hdiv (Nat.le_refl _)
    (hctl.push hb (after_mod4 hev _)) m st sl ms hinv hsr hpc
    (fun h => ⟨(hal h).1, alignedOne_block (hal h).2⟩) need D (hcl.mono (by omega))
    (fun j hj => hD j (by simpa [callsOf] using hj)) hroom
  have har : (t :: ctl).map Ctl.arity = ra :: ctl.map Ctl.arity := by simp [t, hrl]
  rw [har] at ho
  rw [ProofKit.execOne_block, List.drop_zero, costOne_block]
  exact (construct_outcome (t := t) (below := sl.values) (σb := σs)
    (by show rts.reverse.length = ra; rw [List.length_reverse, hrl]) hctl hb rfl hinv.frame
    hinv.stack hinv.types hinv.len (.refl _) rfl rfl rfl rfl hfb
    (fun s hs => ⟨s, .refl _, hs, rfl, rfl, rfl, rfl⟩) ho).mono (by omega)

/-- The simulation of a loop at every fuel up to `F`, by induction on the fuel: a branch back to
the loop's head reaches the head with the stack of the loop's entry, from which the loop runs again
at one less fuel. -/
theorem sim_loop {F : Nat} (hP : ∀ g < F, ListSim P σ code g) (pa ra : Nat)
    (body : List Instruction) (pts rts : List ValueType) (hcov : coveredList body = true) :
    InstrSim P σ code F (.loop pa ra body pts rts) := by
  suffices key : ∀ g, g ≤ F → InstrSim P σ code g (.loop pa ra body pts rts) from
    key F (Nat.le_refl _)
  intro g
  induction g with
  | zero => exact fun _ => sim_zero _
  | succ f ih =>
      intro hf E ctl σs a is fin hgen hcode hev hdiv hb hctl α m st sl ms hinv hsr hpc hal need D
        hcl hD hroom
      obtain ⟨rfl, -, hrl, rfl, fb, hl, hfb⟩ := gen_loop hgen
      let t : Ctl := { target := a, types := [], base := σs.length }
      have hD' : ∀ j ∈ callsIn body, need j ≤ D := fun j hj => hD j (by simpa [callsOf] using hj)
      have ho := hP f (by omega) E (t :: ctl) σs a body is fb hcov hl hcode hev hdiv
        (Nat.le_refl _) (hctl.push hb hev) m st sl ms hinv hsr hpc
        (fun h => ⟨(hal h).1, (alignedOne_loop (hal h).2).1⟩) need D
        (hcl.mono (by omega)) hD' hroom
      have har : (t :: ctl).map Ctl.arity = 0 :: ctl.map Ctl.arity := by simp [t]
      rw [har] at ho
      rw [execOne_loop_succ f m st sl {} 0 ra body pts rts, costOne_loop]
      revert ho
      cases hex : Wasm.exec f m st sl body with
      | Fallthrough st' sl' =>
          intro ho
          let t2 : Ctl := { target := after a is.length, types := rts.reverse, base := σs.length }
          exact (construct_outcome (t := t2) (r := .Fallthrough st' sl') (below := sl.values)
            (σb := σs) (by show rts.reverse.length = ra; rw [List.length_reverse, hrl]) hctl hb
            rfl hinv.frame hinv.stack hinv.types hinv.len (.refl _) rfl rfl rfl rfl hfb
            (fun s hs => ⟨s, .refl _, hs, rfl, rfl, rfl, rfl⟩) ho).mono (by omega)
      | Break k st' sl' =>
          intro ho
          obtain ⟨t', ht', ms', hr, hp, hsp, htr, hrd, hk, hbl, hloc, hkt, hsr'⟩ := ho
          cases k with
          | zero =>
              have ht0 : t' = t := by simpa using ht'.symm
              subst ht0
              have hinv2 : Inv P E σs
                  { sl' with values := sl'.values.take 0 ++ sl.values.drop 0 } ms' :=
                ⟨hinv.height, fun h v hv => (hinv.stack h v hv).congr hsp
                  (hbl h (by
                    have := getElem?_reverse_lt (l := sl.values) hv
                    rw [hinv.len] at this; exact this)),
                  hloc.count, hloc.vals, hloc.types, hinv.frame.congr hsp, hinv.types⟩
              have ho2 := ih (by omega) E ctl σs a is _ hgen hcode hev hdiv hb hctl m st' _ ms'
                hinv2 hsr' hp (fun h => ⟨(hal h).1, (alignedOne_loop (hal h).2).2 st' sl' hex⟩)
                need D (hcl.mono (by omega)) hD
                (by unfold room at *; rw [base_eq hsp]; exact hroom)
              exact Outcome.trans hctl hr hsp htr hrd hk (hbl.mono hb) ho2
          | succ k =>
              exact ⟨t', by simpa using ht', ms', hr.mono (Nat.le_add_right _ _), hp, hsp, htr,
                hrd, hk, hbl, hloc, hkt, hsr'⟩
      | Return st' vs =>
          intro ho
          obtain ⟨t', ht', ms', hr, rest⟩ := ho
          exact ⟨t', by rwa [getLast?_push hctl.nonempty] at ht', ms',
            hr.mono (Nat.le_add_right _ _), rest⟩
      | Trap _ _ => intro; trivial
      | Invalid _ => intro; trivial
      | OutOfFuel => intro; trivial
      | ReturnCall _ _ _ => intro ho; exact ho.elim
      | Throwing _ _ _ _ => intro ho; exact ho.elim

end LeanExe.RV32
