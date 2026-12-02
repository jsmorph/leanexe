module

public import LeanExe.RV32.Isla.Trace
public import LeanExe.RV32.Encode
public import LeanExe.A64.Isla.Check
public import LeanExe.A64.Isla.Walk
public import LeanExe.RV32.Isla.Profile

@[expose] public section

/-!
Checks of the model's `exec` against Isla's traces of the RISC-V Sail model.  `Agrees` states what
the footprint of one instruction form establishes for one value of the form's fields and one
state, and the theorem of a form quantifies over both.

The footprint's opcode, which `isla_trace%` reads from the trace's opcode file, must have the fields
of the footprint's header and 32 bits, and its word for the fields' values must decode to the
instruction.  For every `σ` that agrees with the profile `π` on the registers outside the model
that the trace reads, whenever `exec` gives a state `s'`, every outcome of the trace from the state
`s` is `s'` with registers `σ'` that differ from `σ` only at the registers `W`, and some path ends
in that outcome.  The statement covers the instruction's decode and execution: the model's
registers, program counter, memory, and device accesses, and the registers outside the model that
they change.  A trace's `assume` events, which Isla records for the configuration's constraints,
end a path in `fail` when false, so the theorem of such a trace carries the constraint as a
premise.
-/

namespace LeanExe.RV32.Isla

open LeanExe.A64.Isla (Footprint Fields Opcode Val Vars Sys acc upd)

/-- The footprint `F` describes the instruction `i` for the fields `f` from the state `s`: the
header names the fields of `F`'s opcode, the opcode has 32 bits, its word decodes to `i`, and for
every `σ` that agrees with the profile `π` on the registers that the trace reads, if `exec` gives
`s'`, every outcome of the trace is `s'` with registers `σ'` that differ from `σ` only at the
registers `W`, and some path ends there. -/
def Agrees (P : Platform) (δ : Nat → UInt32) (π : Sys) (W : List String) (F : Footprint)
    (f : Fields) (i : Instr) (s : State) : Prop :=
  F.segments.map (fun g => (g.name, g.width)) = F.opcode.fields ∧
  F.opcode.width = 32 ∧
  decode (.ofNat (F.opcode.word f)) = some i ∧
  ∀ σ : Sys, (∀ q ∈ reads F.trace, σ.get q.1 q.2 = π.get q.1 q.2) →
    ∀ s', exec P δ i s = some s' →
      ∃ σ', (∀ o, footRun P δ F f s σ o → o = .done s' σ') ∧
        footRun P δ F f s σ (.done s' σ') ∧ ∀ r, r ∉ W → σ' r = σ r

/-- The decoder reads the word of an opcode as the form when the opcode's word is the form's
encoding. -/
theorem decode_word {p : Opcode} {f : Fields} {i : Instr} (h : p.word f = encodeNat i) :
    decode (.ofNat (p.word f)) = some i := by
  rw [h]
  exact decode_encode i

section RunEq

open LeanExe.A64.Isla (Base Exp RVal Trace)

variable {P : Platform} {δ : Nat → UInt32} {ρ : Vars} {s : State} {σ : Sys} {o : Outcome}

/-! Equations of `run` and `runSome`, one for each kind of event, with proofs other than `rfl`.
`simp` unfolds a definition by structural recursion with its own equations, which hold by `rfl`,
as steps that the kernel checks by reducing `run` on the trace that remains; the kernel then
evaluates the values of the variables, such as the product of a sign-extended word with a constant
near 2 ^ 128, digit by digit.  `simp` uses these equations as rewrites instead, which the kernel
checks once here. -/

theorem run_done : run P δ .done ρ s σ o = (o = .done s σ) := by rw [run.eq_def] <;> rfl
theorem run_cases {ts : List Trace} : run P δ (.cases ts) ρ s σ o = runSome P δ ts ρ s σ o := by
  rw [run.eq_def] <;> rfl
theorem run_declare_bv {x w : Nat} {t : Trace} : run P δ (.event (.declare x (.bv w)) t) ρ s σ o =
    match ρ x with
    | none => ∃ n, n < 2 ^ w ∧ run P δ t (ρ.set x (.bits w n)) s σ o
    | some (.bits w' n) => if w' = w ∧ n < 2 ^ w then run P δ t ρ s σ o else o = .fail
    | some _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_declare_bool {x : Nat} {t : Trace} : run P δ (.event (.declare x .bool) t) ρ s σ o =
    match ρ x with
    | none => ∃ b, run P δ t (ρ.set x (.bool b)) s σ o
    | some (.bool _) => run P δ t ρ s σ o
    | some _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_define {x : Nat} {e : Exp} {t : Trace} : run P δ (.event (.define x e) t) ρ s σ o =
    match eval s σ ρ e with
    | some v => run P δ t (ρ.set x v) s σ o
    | none => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_assert {e : Exp} {t : Trace} : run P δ (.event (.assert e) t) ρ s σ o =
    match eval s σ ρ e with
    | some (.bool b) => b = true ∧ run P δ t ρ s σ o
    | _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_assume {e : Exp} {t : Trace} : run P δ (.event (.assume e) t) ρ s σ o =
    match eval s σ ρ e with
    | some (.bool b) => if b then run P δ t ρ s σ o else o = .fail
    | _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_assumeReg {r : String} {al : List String} {v : RVal} {t : Trace} :
    run P δ (.event (.assumeReg r al v) t) ρ s σ o =
    match regGet s σ r al, v.eval ρ with
    | some w, some w' => w = w' ∧ run P δ t ρ s σ o
    | _, _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_readReg {r : String} {al : List String} {v : RVal} {t : Trace} :
    run P δ (.event (.readReg r al v) t) ρ s σ o =
    match regGet s σ r al, (v.eval ρ).bind (acc al) with
    | some w, some w' => w = w' ∧ run P δ t ρ s σ o
    | _, _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_writeReg {r : String} {al : List String} {v : RVal} {t : Trace} :
    run P δ (.event (.writeReg r al v) t) ρ s σ o =
    match ((v.eval ρ).bind (acc al)).bind (regSet s σ r al) with
    | some (s', σ') => run P δ t ρ s' σ' o
    | none => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_readMem {d a : Base} {k : Nat} {t : Trace} :
    run P δ (.event (.readMem d a k) t) ρ s σ o =
    match d.eval ρ, a.eval ρ with
    | some (.bits w x), some (.bits _ y) =>
      if w = 8 * k ∧ y < 4294967296 then
        if device P y k then
          x = (δ s.reads).toNat ∧ run P δ t ρ (devRead s (.ofNat y) (δ s.reads)) σ o
        else x = bytes s.mem (.ofNat y) k ∧ run P δ t ρ s σ o
      else o = .fail
    | _, _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_writeMem {a d : Base} {k : Nat} {t : Trace} :
    run P δ (.event (.writeMem a d k) t) ρ s σ o =
    match a.eval ρ, d.eval ρ with
    | some (.bits _ y), some (.bits w x) =>
      if w = 8 * k ∧ y < 4294967296 then
        if device P y k then
          run P δ t ρ (devWrite s (.ofNat y) (.ofNat x)) σ o
        else run P δ t ρ { s with mem := writeBytes s.mem (.ofNat y) x k } σ o
      else o = .fail
    | _, _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_readGprs {v i : Base} {xs : List Base} {t : Trace} :
    run P δ (.event (.readGprs v i xs) t) ρ s σ o = (o = .fail) := by rw [run.eq_def] <;> rfl
theorem run_writeGprs {i v : Base} {xs : List Base} {t : Trace} :
    run P δ (.event (.writeGprs i v xs) t) ρ s σ o = (o = .fail) := by rw [run.eq_def] <;> rfl
theorem run_abstractCall {f : String} {r : Base} {args : List RVal} {t : Trace} :
    run P δ (.event (.abstractCall f r args) t) ρ s σ o =
    match f, RVal.evalAll ρ args, r.eval ρ with
    | "rX", some [.bits _ k], some (.bits 32 v) =>
      if k < 32 then v = (xIdx s k).toNat ∧ run P δ t ρ s σ o else o = .fail
    | "wX", some [.bits _ k, .bits 32 v], some (.bits 0 _) =>
      if k < 32 then run P δ t ρ (setXIdx s k (.ofNat v)) σ o else o = .fail
    | _, _, _ => o = .fail := by rw [run.eq_def] <;> rfl
theorem run_skip {t : Trace} : run P δ (.event .skip t) ρ s σ o = run P δ t ρ s σ o := by
  rw [run.eq_def] <;> rfl
theorem runSome_nil : runSome P δ [] ρ s σ o = False := by rw [runSome.eq_def] <;> rfl
theorem runSome_cons {t : Trace} {ts : List Trace} :
    runSome P δ (t :: ts) ρ s σ o = (run P δ t ρ s σ o ∨ runSome P δ ts ρ s σ o) := by
  rw [runSome.eq_def] <;> rfl

end RunEq

/-- A second write of a register outside the model replaces the first. -/
theorem set_set (σ : Sys) (r : String) (a b : Val) : (σ.set r a).set r b = σ.set r b := by
  funext q
  by_cases h : q = r <;> simp [LeanExe.A64.Isla.Sys.set, h]

/-- Evaluates the expressions, values, and register accesses of a trace's events: string, natural
number, and constructor comparisons of literals, lookups of variables and registers, the operators
on the bit vectors that result, and the reduction of `a % b` to `a` and of `a / b` to 0 for the
value `a` of a field below `b`.  `omega` proves the side conditions of these rules.  The lemmas in
brackets join the set. -/
syntax "rv_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| rv_simp [$xs,*] $(loc)?) => `(tactic| simp (maxSteps := 100000000) -failIfUnchanged
      (disch := first | decide | omega) only [
      eval, LeanExe.A64.Isla.Base.eval, LeanExe.A64.Isla.RVal.eval, LeanExe.A64.Isla.RVal.evalAll,
      LeanExe.A64.Isla.Base.evalAll, LeanExe.A64.Isla.Base.evalFields, LeanExe.A64.Isla.Nested.eval,
      LeanExe.A64.Isla.Nested.evalFields, LeanExe.A64.Isla.Nested.evalAll,
      LeanExe.A64.Isla.Unop.apply, LeanExe.A64.Isla.Binop.apply, LeanExe.A64.Isla.Binop.arith,
      LeanExe.A64.Isla.lshr, regGet, regSet, part, gprs, partGet, partPut,
      LeanExe.A64.Isla.acc, LeanExe.A64.Isla.upd, runSome_nil, runSome_cons,
      LeanExe.A64.Isla.reduceVars, LeanExe.A64.Isla.Sys.set_apply,
      LeanExe.A64.Isla.Sys.get_set, set_set, List.lookup,
      Option.bind, Option.map, Option.getD, LeanExe.A64.Isla.Val.bits.injEq,
      LeanExe.A64.Isla.Val.bool.injEq, LeanExe.A64.Isla.Val.enum.injEq,
      LeanExe.A64.Isla.Val.struct.injEq, LeanExe.A64.Isla.Val.vec.injEq, Option.some.injEq,
      Prod.mk.injEq, List.cons.injEq, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, eq_self_iff_true, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_true', Bool.not_not, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false,
      Bool.false_or, and_true, true_and, and_self, ne_eq, not_true_eq_false, not_false_eq_true,
      false_and, and_false, or_false, false_or, Nat.pow_zero, Nat.div_one, Nat.mod_mod,
      Nat.zero_add, LeanExe.A64.Isla.nat_add_zero, Nat.zero_mul,
      LeanExe.A64.Isla.fin_mod, LeanExe.A64.Isla.fin_div, Fin.is_lt, ↓reduceIte,
      ↓reduceDIte, reduceCtorEq, String.reduceEq, String.reduceNe, String.reduceBEq,
      String.reduceAppend, String.reduceToList, Char.reduceBEq, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff,
      Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceBEq, Bool.cond_true,
      Bool.cond_false, decide_true, decide_false, $xs,*] $(loc)?)

/-- Turns a statement over the registers that a footprint's trace reads, such as the premise of
`Agrees` on `σ`, into one statement per read: the lemmas in brackets unfold the footprint and
evaluate the profile. -/
syntax "rv_reads " "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| rv_reads [$xs,*] $(loc)?) => `(tactic| simp only [
      LeanExe.A64.Isla.Footprint.trace, reads, readsAll, eventReads, LeanExe.A64.Isla.Exp.regs,
      List.filter, part, gprs, List.lookup, Option.map, Option.isNone, Option.bind,
      LeanExe.A64.Isla.acc, String.reduceEq, String.reduceBEq, ↓reduceIte, Bool.false_eq_true,
      reduceCtorEq, List.nil_append, List.cons_append, List.append_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, forall_const, and_true, $xs,*] $(loc)?)

/-- Proves that registers `σ'` that set the registers of the list `W` in `σ` agree with `σ`
outside `W`. -/
macro "rv_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [LeanExe.A64.Isla.Sys.set_apply, hr, ↓reduceIte]))

/-! Lemmas that the evaluation of a trace uses. -/

/-- A declared variable that a read then fixes. -/
theorem ex_lt_eq {k v : Nat} {p : Nat → Prop} : (∃ n, n < k ∧ v = n ∧ p n) ↔ v < k ∧ p v :=
  ⟨fun ⟨_, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨v, h1, rfl, h3⟩⟩

/-- A declared variable that an abstract call then fixes. -/
theorem ex_lt_eq' {k v : Nat} {p : Nat → Prop} : (∃ n, n < k ∧ n = v ∧ p n) ↔ v < k ∧ p v :=
  ⟨fun ⟨_, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨v, h1, rfl, h3⟩⟩

theorem fin_lt_true {k : Nat} (n : Fin k) {m : Nat} (h : k ≤ m) : (n.val < m) = True := by
  simp only [eq_iff_iff, iff_true]
  have := n.isLt
  omega

theorem toNat_lt32 (x : UInt32) : (x.toNat < 4294967296) = True := by
  simp only [eq_iff_iff, iff_true]
  exact x.toNat_lt

/-- The meaning of `rX` at a register of x0 to x7 is the model's register. -/
theorem xIdx_fin (s : State) (r : Fin 8) : xIdx s r.val = s.x r := by
  unfold xIdx State.x regIdx
  by_cases h : r.val = 0
  · simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [h, ↓reduceIte, ↓reduceDIte, dite_eq_left (show r.val - 1 < 31 by omega)]

/-- The meaning of `wX` at a register of x0 to x7 is the model's write. -/
theorem setXIdx_fin (s : State) (r : Fin 8) (v : UInt32) : setXIdx s r.val v = s.setX r v := rfl

theorem ofNat_toNat32 (a : UInt32) : UInt32.ofNat a.toNat = a := UInt32.ofNat_toNat

theorem ofNat_mod32 (n : Nat) : UInt32.ofNat (n % 4294967296) = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', Nat.reducePow, Nat.mod_mod]

/-- The program counter after a form that does not branch, as the trace computes it. -/
theorem ofNat_pc4 (a : UInt32) : UInt32.ofNat ((a.toNat + 4) % 4294967296) = a + 4 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_add, Nat.reducePow, Nat.mod_mod]
  rfl

theorem toNat_pc4 (a : UInt32) : (a + 4).toNat = (a.toNat + 4) % 4294967296 := by
  simp only [UInt32.toNat_add, Nat.reducePow]
  rfl

/-- Evaluates the footprint `F` on the hypothesis `h`, or on the goal without `at`, in one call of
`rv_simp` with `run` in the set: the call unfolds the trace node by node, binds each variable,
substitutes the value that a read or an abstract call gives, and leaves a formula over the fields
whose leaves are the outcomes of the paths.  The lemmas in brackets join the set. -/
syntax "rv_eval " ident " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? :
  tactic
macro_rules
  | `(tactic| rv_eval $F [$xs,*] $(loc)?) => `(tactic| (
      simp only [footRun, $F:ident, LeanExe.A64.Isla.Footprint.vars, List.foldl, List.lookup,
        String.reduceBEq, Option.getD, $xs,*] $(loc)?
      all_goals rv_simp [run_done, run_cases, run_declare_bv, run_declare_bool, run_define,
        run_assert, run_assume, run_assumeReg, run_readReg, run_writeReg, run_readMem, run_writeMem,
        run_readGprs, run_writeGprs, run_abstractCall, run_skip, ex_lt_eq, ex_lt_eq', fin_lt_true,
        toNat_lt32, xIdx_fin, setXIdx_fin, Outcome.done.injEq, ofNat_pc4, toNat_pc4, $xs,*]
        $(loc)?))

/-- A fork of a trace, whose first branch asserts the negation of the condition that its second
asserts, as a conditional proposition. -/
theorem or_ite_not {c : Prop} [Decidable c] {a b : Prop} :
    ((¬c ∧ a) ∨ (c ∧ b)) = (if c then b else a) := by
  by_cases h : c <;> simp [h]

/-- A fork of a trace whose first branch asserts the condition, as a conditional proposition. -/
theorem or_ite {c : Prop} [Decidable c] {a b : Prop} :
    ((c ∧ a) ∨ (¬c ∧ b)) = (if c then a else b) := by
  by_cases h : c <;> simp [h]

/-- An outcome exists in either branch of a fork. -/
theorem exists_ite_outcome {c : Prop} [Decidable c] {p q : Outcome → Prop} :
    (∃ o, if c then p o else q o) = (if c then ∃ o, p o else ∃ o, q o) := by
  by_cases h : c <;> simp [h]

/-- Every outcome of `p` is `x`, and `p` has an outcome, so `p` has `x`. -/
theorem fwd_exists {p : Outcome → Prop} {x : Outcome} (hf : ∀ o, p o → o = x) (he : ∃ o, p o) :
    (∀ o, p o → o = x) ∧ p x := by
  obtain ⟨o, ho⟩ := he
  exact ⟨hf, hf o ho ▸ ho⟩

/-- Both directions of `Agrees` from one evaluation of the trace into a formula `F`: every outcome
satisfies `F` and conversely, every outcome that satisfies `F` is `x`, and `x` satisfies `F`. -/
theorem both_of_iff {p F : Outcome → Prop} {x : Outcome} (key : ∀ o, p o ↔ F o)
    (hf : ∀ o, F o → o = x) (hx : F x) : (∀ o, p o → o = x) ∧ p x :=
  ⟨fun o h => hf o ((key o).mp h), (key x).mpr hx⟩

/-- A conditional proposition as a disjunction of its two branches. -/
theorem ite_or {c a b : Prop} [Decidable c] : (if c then a else b) ↔ (c ∧ a) ∨ (¬c ∧ b) := by
  by_cases h : c <;> simp [h]

/-- A declared variable before a fork that does not mention it. -/
theorem ex_lt_ite {k : Nat} {c : Prop} [Decidable c] {p q : Nat → Prop} :
    (∃ n, n < k ∧ if c then p n else q n) =
      if c then ∃ n, n < k ∧ p n else ∃ n, n < k ∧ q n := by
  by_cases h : c <;> simp [h]

/-- Proves a formula over the fields, a tree of conjunctions, disjunctions, and conditional
propositions whose leaves are linear facts: it splits each conjunction and each condition, tries
each side of a disjunction, and closes each leaf with `omega`.  It fails unless it closes the
goal. -/
syntax "rv_tree" : tactic
macro_rules
  | `(tactic| rv_tree) => `(tactic| first
      | trivial
      | (refine ⟨?_, ?_⟩ <;> rv_tree)
      | (split <;> rv_tree)
      | (refine Or.inl ?_; rv_tree)
      | (refine Or.inr ?_; rv_tree)
      | omega)

/-- Takes apart the hypothesis `h`, a formula of conjunctions and disjunctions whose leaves are
equations of the outcome, and closes each case: with its leaf when the leaf's outcome is the goal's,
and otherwise by substituting the leaf and simplifying with the lemmas in brackets and the path's
facts, which decide a conditional value such as a quotient. -/
syntax "rv_cases " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_cases $h [$xs,*]) => `(tactic| repeat' (first
      | exact $h
      | (guard_hyp $h : @Eq Outcome _ _
         subst $h:ident
         simp (disch := omega) only [Outcome.done.injEq, and_true, true_and, ↓reduceIte,
           decide_true, decide_false, Bool.false_eq_true, $xs,*, *])
      | (guard_hyp $h : And _ _; obtain ⟨_, $h:ident⟩ := $h:ident)
      | (guard_hyp $h : Or _ _; rcases $h:ident with $h:ident | $h:ident)
      | (guard_hyp $h : False; exact False.elim $h)))

/-- Proves that every outcome of the footprint `F` from the registers that the premise `hσ` gives
is the goal's outcome, and that some path ends there: the forward direction by `rv_eval` and
`rv_cases`; and an outcome, by `rv_eval` of the statement that one exists and `rv_tree` on the
formula over the fields that remains, which the forward direction makes the goal's.  The lemmas in
brackets turn the trace's arithmetic into the model's. -/
syntax "rv_both " ident ppSpace ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_both $F $hσ [$xs,*]) => `(tactic| (
      refine fwd_exists ?_ ?_
      · intro o h
        rv_eval $F [$hσ:ident, $xs,*] at h
        all_goals rv_cases h [$xs,*]
      · rv_eval $F [$hσ:ident, or_ite_not, or_ite, exists_ite_outcome, exists_or, exists_and_left,
          exists_and_right, exists_eq', exists_eq, exists_const, $xs,*]
        all_goals rv_tree))

/-- Proves the part of `Agrees` after `exec`'s state for the footprint `F`, the registers `σ` with
the premise `hσ` as one equation per read, and the outcome's registers `σ` with `nextPC` set to
`v`. -/
syntax "rv_outcome " ident ppSpace ident ppSpace ident ppSpace term:max
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_outcome $F $σ $hσ $v [$xs,*]) => `(tactic| (
      refine ⟨LeanExe.A64.Isla.Sys.set $σ "nextPC" (.bits 32 $v), ?_⟩
      rw [← and_assoc]
      refine ⟨?_, by rv_frame⟩
      rv_both $F $hσ [$xs,*]))

/-- Opens `Agrees` for the footprint `F`: the header and the opcode's width by `decide`, the
opcode's word from the lemmas in brackets, which unfold the fields, and the premise on the
registers outside the model as one equation per read in `hσ`.  `hs` is `exec`'s result. -/
syntax "rv_open " ident ppSpace ident ppSpace ident ppSpace ident
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_open $F $σ $hσ $hs [$xs,*]) => `(tactic| (
      refine ⟨by decide, by decide, decode_word ?_, fun $σ $hσ _ $hs => ?_⟩
      · simp only [LeanExe.A64.Isla.Opcode.word, LeanExe.A64.Isla.Opcode.wordFrom, encodeNat,
          rType, iType, bType, List.lookup, String.reduceBEq, Option.getD, Nat.reducePow,
          Nat.reduceMul, Nat.reduceAdd, $xs,*]
        omega
      rv_reads [$F:ident, sys_get, sys] at $hσ:ident
      simp only [exec, jump] at $hs:ident))

/-- Proves `Agrees` for the footprint `F` and the state `s` of a form that writes one register and
falls through to the next instruction. -/
syntax "rv_agrees " ident ppSpace term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_agrees $F $st [$xs,*]) => `(tactic| (
      rv_open $F σ hσ hs [$xs,*]
      simp only [Option.some.injEq] at hs
      subst hs
      rv_outcome $F σ hσ (((State.pc $st).toNat + 4) % 4294967296) [$xs,*]))

/-- Proves the part of `Agrees` for a jump to `target`, whose `exec` result is `hs`, with the
registers `σ` and the premise `hσ`: `exec` stops unless `target` is a multiple of 4, and the
outcome sets `nextPC` to `target`. -/
syntax "rv_target " ident ppSpace ident ppSpace ident ppSpace ident ppSpace term:max
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_target $F $σ $hσ $hs $target [$xs,*]) => `(tactic| (
      by_cases ha : ($target) % 4 = 0
      · rw [ite_eq_left ha, Option.some.injEq] at $hs:ident
        have : ($target).toNat % 4 = 0 := by
          simpa only [UInt32.toNat_mod, UInt32.reduceToNat, UInt32.toNat_zero] using
            congrArg UInt32.toNat ha
        subst $hs:ident
        rv_outcome $F $σ $hσ ($target).toNat [UInt32.ofNat_toNat, $xs,*]
      · rw [ite_eq_right ha] at $hs:ident
        simp at $hs:ident))

/-- Proves `Agrees` for the footprint `F` of `JAL` or `JALR`, whose target is `target`. -/
syntax "rv_jump " ident ppSpace term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_jump $F $target [$xs,*]) => `(tactic| (
      rv_open $F σ hσ hs [$xs,*]
      rv_target $F σ hσ hs $target [$xs,*]))

/-- Proves `Agrees` for the footprint `F` and the state `s` of a branch on `exec`'s condition `c`
to `target`: in the two cases of `c`, stated over `toNat` of the operands, the jump or the next
instruction. -/
syntax "rv_branch " ident ppSpace term:max ppSpace term:max ppSpace term:max
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_branch $F $st $c $target [$xs,*]) => `(tactic| (
      rv_open $F σ hσ hs [$xs,*]
      by_cases hc : $c
      · rw [ite_eq_left hc] at hs
        simp -failIfUnchanged only [ne_eq, Decidable.not_not, ← UInt32.toNat_inj,
          UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at hc
        rv_target $F σ hσ hs $target [hc, $xs,*]
      · rw [ite_eq_right hc, Option.some.injEq] at hs
        simp -failIfUnchanged only [ne_eq, Decidable.not_not, ← UInt32.toNat_inj,
          UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at hc
        subst hs
        rv_outcome $F σ hσ (((State.pc $st).toNat + 4) % 4294967296) [hc, $xs,*]))

/-- The footprint `F` of a harness for the fields `f` from the state `s`: for every `σ` that agrees
with the profile `π` on the registers that the trace reads, every outcome is the state `s'` with
the registers `g σ`, and some path ends there.  The theorems of the harnesses `isla_footprint_rx`
and `isla_footprint_wx` state with it the meanings of the abstract calls of `rX` and `wX` that
`run` gives. -/
def Runs (P : Platform) (δ : Nat → UInt32) (π : Sys) (F : Footprint) (f : Fields) (s s' : State)
    (g : Sys → Sys) : Prop :=
  ∀ σ : Sys, (∀ q ∈ reads F.trace, σ.get q.1 q.2 = π.get q.1 q.2) →
    (∀ o, footRun P δ F f s σ o → o = .done s' (g σ)) ∧ footRun P δ F f s σ (.done s' (g σ))

/-- Proves `Runs` for the footprint `F` with the lemmas in brackets. -/
syntax "rv_runs " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_runs $F [$xs,*]) => `(tactic| (
      intro σ hσ
      rv_reads [$F:ident, sys_get, sys] at hσ
      rv_both $F hσ [$xs,*]))

end LeanExe.RV32.Isla
