module

public import Demos.Scheme.Refinement.Arena

@[expose] public section

/-! The frame of the output buffer: every step of a run keeps the size of the arena, the capacity
of the output buffer, the size of the array that holds the buffer and the mark stack, and the bound
of the output's length by the capacity.

`OutFrame m` states the facts of the output buffer that the ends of a run need (`render_fault`,
`render_resource`): the array `out` holds `outCap` words and then `cap` words, the output's length
is at most `outCap`, and `outCap` lies from 1 to `2^24`.  `RunFrame.Keeps m m'` states that `m'`
has the arena's size, the buffer's capacity, and the array's size of `m`, and that the output's
length of `m'` is at most the capacity when that of `m` is and the capacity is at least 1.  The
relation is transitive, and every function of the machine relates its machine argument to its
result with no hypothesis on the argument: `emit` and `emitInt` write within the capacity or report
the output limit and keep the length, `Array.set!` keeps the array's size, and the two updates that
restart the output set its length to 1.  Each function `f` that `step` calls has a lemma `f_keeps`:
`Keeps m₀ m` gives `Keeps m₀ (f m)` for all other arguments.  The tactic `keeps` proves such a lemma
from the function's body by the head of each machine term: a hypothesis, `if`, a record update, a
loop, or a call of a function whose lemma precedes.

`runStep_frame` and `step_frame` conclude that a step keeps `cap`, `outCap`, and `OutFrame` for
every machine, `initMachine_frame` that the initial machine of `run` has `OutFrame`, and
`RunReach.frame_init` that every machine of a run from it has `OutFrame`. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine

/-- The facts of the output buffer that the ends of a run need: the array `out` holds the buffer's
`outCap` words and the mark stack's `cap` words, the output's length is at most `outCap`, and
`outCap` lies from 1 to `2^24`. -/
structure OutFrame (m : Machine) : Prop where
  out_size : m.out.size = m.outCap.toNat + m.cap.toNat
  len_le : m.outLen.toNat ≤ m.outCap.toNat
  outCap_pos : 1 ≤ m.outCap.toNat
  outCap_le : m.outCap.toNat ≤ 2 ^ 24

namespace RunFrame

/-- `m'` has the sizes of `m`, and its output's length is at most the capacity when that of `m`
is and the capacity is at least 1. -/
structure Keeps (m m' : Machine) : Prop where
  cap : m'.cap = m.cap
  outCap : m'.outCap = m.outCap
  size : m'.out.size = m.out.size
  len : 1 ≤ m.outCap.toNat → m.outLen.toNat ≤ m.outCap.toNat → m'.outLen.toNat ≤ m'.outCap.toNat

theorem Keeps.refl (m : Machine) : Keeps m m := ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem Keeps.trans {m₁ m₂ m₃ : Machine} (h₁ : Keeps m₁ m₂) (h₂ : Keeps m₂ m₃) : Keeps m₁ m₃ :=
  ⟨h₂.cap.trans h₁.cap, h₂.outCap.trans h₁.outCap, h₂.size.trans h₁.size,
    fun hc hl => h₂.len (by rw [h₁.outCap]; exact hc) (h₁.len hc hl)⟩

theorem Keeps.frame {m m' : Machine} (h : Keeps m m') (hm : OutFrame m) : OutFrame m' :=
  ⟨by rw [h.size, h.cap, h.outCap]; exact hm.out_size, h.len hm.outCap_pos hm.len_le,
    by rw [h.outCap]; exact hm.outCap_pos, by rw [h.outCap]; exact hm.outCap_le⟩

/-! ## The shapes of the machines' terms -/

variable {m₀ : Machine}

theorem Keeps.ite {c : Prop} [Decidable c] {a b : Machine} (ha : Keeps m₀ a) (hb : Keeps m₀ b) :
    Keeps m₀ (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- `Keeps.ite` with the condition in each case. -/
theorem Keeps.ite_of {c : Prop} [Decidable c] {a b : Machine} (ha : c → Keeps m₀ a)
    (hb : ¬ c → Keeps m₀ b) : Keeps m₀ (if c then a else b) := by
  split
  · rename_i hc; exact ha hc
  · rename_i hc; exact hb hc

theorem Keeps.ite_fst {α : Type} {c : Prop} [Decidable c] {a b : Machine × α}
    (ha : Keeps m₀ a.1) (hb : Keeps m₀ b.1) : Keeps m₀ (if c then a else b).1 := by
  split
  · exact ha
  · exact hb

/-- An update of fields other than the output buffer's. -/
theorem Keeps.upd {X : Machine} {heap : Array Slot} {top mode status detail pos x env val args
    nargs k forms syms aux runMode host req reqPort reqStart reqLen reqMode outMark inBase lcol
    lpos tloc loc flags free nfree : UInt64} (h : Keeps m₀ X) :
    Keeps m₀ ⟨heap, X.out, top, X.cap, X.outLen, X.outCap, mode, status, detail, pos, x, env,
      val, args, nargs, k, forms, syms, aux, runMode, host, req, reqPort, reqStart, reqLen,
      reqMode, outMark, inBase, lcol, lpos, tloc, loc, flags, free, nfree⟩ :=
  ⟨h.cap, h.outCap, h.size, h.len⟩

/-- An update that writes a word of the array `out`. -/
theorem Keeps.upd_set {X : Machine} {i : Nat} {w : UInt64} {heap : Array Slot} {top mode status
    detail pos x env val args nargs k forms syms aux runMode host req reqPort reqStart reqLen
    reqMode outMark inBase lcol lpos tloc loc flags free nfree : UInt64} (h : Keeps m₀ X) :
    Keeps m₀ ⟨heap, X.out.set! i w, top, X.cap, X.outLen, X.outCap, mode, status, detail, pos, x,
      env, val, args, nargs, k, forms, syms, aux, runMode, host, req, reqPort, reqStart, reqLen,
      reqMode, outMark, inBase, lcol, lpos, tloc, loc, flags, free, nfree⟩ :=
  ⟨h.cap, h.outCap, by simp only [Array.size_set!]; exact h.size, h.len⟩

/-- An update that writes a word of the array `out` and sets the output's length to 1. -/
theorem Keeps.upd_one {X : Machine} {i : Nat} {w : UInt64} {heap : Array Slot} {top mode status
    detail pos x env val args nargs k forms syms aux runMode host req reqPort reqStart reqLen
    reqMode outMark inBase lcol lpos tloc loc flags free nfree : UInt64} (h : Keeps m₀ X) :
    Keeps m₀ ⟨heap, X.out.set! i w, top, X.cap, 1, X.outCap, mode, status, detail, pos, x,
      env, val, args, nargs, k, forms, syms, aux, runMode, host, req, reqPort, reqStart, reqLen,
      reqMode, outMark, inBase, lcol, lpos, tloc, loc, flags, free, nfree⟩ :=
  ⟨h.cap, h.outCap, by simp only [Array.size_set!]; exact h.size,
    fun hc _ => by rw [h.outCap]; exact hc⟩

theorem Keeps.loop {β : Type} {n : UInt64} {init : Machine × β}
    {f : UInt64 → Machine × β → Machine × β} (h0 : Keeps m₀ init.1)
    (hs : ∀ i s, Keeps m₀ s.1 → Keeps m₀ (f i s).1) : Keeps m₀ (LeanExe.loop n init f).1 :=
  LeanExe.Dialect.loop_induction (fun _ s => Keeps m₀ s.1) h0 fun _ s _ h => hs _ s h

theorem Keeps.loopM {n : UInt64} {init : Machine} {f : UInt64 → Machine → Machine}
    (h0 : Keeps m₀ init) (hs : ∀ i s, Keeps m₀ s → Keeps m₀ (f i s)) :
    Keeps m₀ (LeanExe.loop n init f) :=
  LeanExe.Dialect.loop_induction (fun _ s => Keeps m₀ s) h0 fun _ s _ h => hs _ s h

theorem Keeps.while {β : Type} {fuel : UInt64} {init : Machine × β} {cond : Machine × β → Bool}
    {f : Machine × β → Machine × β} (h0 : Keeps m₀ init.1)
    (hs : ∀ s, Keeps m₀ s.1 → Keeps m₀ (f s).1) :
    Keeps m₀ (LeanExe.repeatWhile fuel init cond f).1 :=
  LeanExe.Dialect.repeatWhile_induction (fun s => Keeps m₀ s.1) h0 fun s h _ => hs s h

theorem Keeps.whileM {fuel : UInt64} {init : Machine} {cond : Machine → Bool}
    {f : Machine → Machine} (h0 : Keeps m₀ init) (hs : ∀ s, Keeps m₀ s → Keeps m₀ (f s)) :
    Keeps m₀ (LeanExe.repeatWhile fuel init cond f) :=
  LeanExe.Dialect.repeatWhile_induction (fun s => Keeps m₀ s) h0 fun s h _ => hs s h

/-! ## The tactic -/

open Lean Meta in
/-- The lemma of `keeps` for the function `c` of the machine: `RunFrame.f_keeps` for
`Demos.Scheme.Machine.f`, and `RunFrame.N.f_keeps` for `Demos.Scheme.Machine.N.f`. -/
meta def keepsLemma (c : Name) : Name :=
  match c.replacePrefix `Demos.Scheme.Machine `Demos.Scheme.Refinement.RunFrame with
  | .str p s => .str p (s ++ "_keeps")
  | n => n

open Lean Meta in
/-- The lemmas that may prove `Keeps m₀ s.1` by the head of `s`, a pair of a machine. -/
meta def keepsPairRules (s : Expr) : MetaM (List Name) := do
  let s ← withReducible (whnf s)
  match s.getAppFn with
  | .const ``ite _ => return [``Keeps.ite_fst]
  | .const ``LeanExe.loop _ => return [``Keeps.loop]
  | .const ``LeanExe.repeatWhile _ => return [``Keeps.while]
  | .const c _ => return [keepsLemma c]
  | _ => throwError "keeps: no rule for the pair {s}"

open Lean Meta in
/-- The lemmas that may prove `Keeps m₀ e` by the head of `e`, a machine. -/
meta def keepsRules (e : Expr) : MetaM (List Name) := do
  let e ← withReducible (whnf e)
  match e.getAppFn with
  | .const ``ite _ => return [``Keeps.ite]
  | .const ``Machine.mk _ => return [``Keeps.upd, ``Keeps.upd_set, ``Keeps.upd_one]
  | .const ``LeanExe.loop _ => return [``Keeps.loopM]
  | .const ``LeanExe.repeatWhile _ => return [``Keeps.whileM]
  | .const ``Prod.fst _ => keepsPairRules e.appArg!
  | .const c _ => return [keepsLemma c]
  | .proj ``Prod 0 s => keepsPairRules s
  | _ => throwError "keeps: no rule for {e}"

open Lean Meta in
/-- A proof of the goal `g`, `Keeps m₀ e` or a universal statement of it, by the structure of `e`:
a hypothesis, or the lemma of the head of `e` and proofs of its premises. -/
meta partial def keepsGoal (g : MVarId) : MetaM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    let (_, g') ← g.intros
    keepsGoal g'
    return
  unless t.isAppOfArity ``Keeps 2 do throwError "keeps: the goal {t} is not of Keeps"
  if ← withReducible g.assumptionCore then return
  let rules ← keepsRules t.appArg!
  let mut gs? : Option (List MVarId) := none
  for r in rules do
    let s ← saveState
    try
      let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels r)
        { synthAssignedInstances := false }
      gs? := some gs
      break
    catch _ => s.restore
  let some gs := gs? | throwError "keeps: no rule of {rules} proves {t}"
  for g' in gs do keepsGoal g'

open Lean Elab Tactic in
/-- A proof of `Keeps m₀ e` by the structure of `e`, from the lemmas of the functions it calls. -/
elab "keeps" : tactic => do
  keepsGoal (← getMainGoal)
  replaceMainGoal []

variable {m : Machine}

/-! ## The arena -/

theorem fail_keeps (h : Keeps m₀ m) {status detail : UInt64} : Keeps m₀ (fail m status detail) := by
  unfold fail; keeps

theorem allocSlot_keeps (h : Keeps m₀ m) {kind a b c d : UInt64} :
    Keeps m₀ (allocSlot m kind a b c d) := by
  unfold allocSlot; keeps

theorem pushFrame_keeps (h : Keeps m₀ m) {sub b c d : UInt64} :
    Keeps m₀ (pushFrame m sub b c d) := by
  unfold pushFrame; keeps

theorem pushFrameN_keeps (h : Keeps m₀ m) {sub n b c d : UInt64} :
    Keeps m₀ (pushFrameN m sub n b c d) := by
  unfold pushFrameN; keeps

theorem setA_keeps (h : Keeps m₀ m) {v w : UInt64} : Keeps m₀ (setA m v w) := by
  unfold setA; keeps

theorem setB_keeps (h : Keeps m₀ m) {v w : UInt64} : Keeps m₀ (setB m v w) := by
  unfold setB; keeps

theorem setC_keeps (h : Keeps m₀ m) {v w : UInt64} : Keeps m₀ (setC m v w) := by
  unfold setC; keeps

theorem setD_keeps (h : Keeps m₀ m) {v w : UInt64} : Keeps m₀ (setD m v w) := by
  unfold setD; keeps

theorem setGlobal_keeps (h : Keeps m₀ m) {y w : UInt64} : Keeps m₀ (setGlobal m y w) := by
  unfold setGlobal; keeps

/-! ## Symbols and vectors -/

theorem spellingString_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes}
    {entry p e len : UInt64} : Keeps m₀ (spellingString names src m entry p e len) := by
  unfold spellingString; keeps

theorem intern_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes}
    {entry p e len : UInt64} : Keeps m₀ (intern names src m entry p e len) := by
  unfold intern; keeps

theorem internKeyword_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes}
    {code : UInt64} : Keeps m₀ (internKeyword names src m code) := by
  unfold internKeyword; keeps

theorem listToVector_keeps (h : Keeps m₀ m) {lst flag : UInt64} :
    Keeps m₀ (listToVector m lst flag) := by
  unfold listToVector; keeps

/-! ## Code nodes -/

theorem node_keeps (h : Keeps m₀ m) {sub a b c : UInt64} : Keeps m₀ (node m sub a b c) := by
  unfold node; keeps

theorem nodeAt_keeps (h : Keeps m₀ m) {sub l a b c : UInt64} : Keeps m₀ (nodeAt m sub l a b c) := by
  unfold nodeAt; keeps

theorem chain2_keeps (h : Keeps m₀ m) {x y : UInt64} : Keeps m₀ (chain2 m x y) := by
  unfold chain2; keeps

theorem callPrim2_keeps (h : Keeps m₀ m) {p x y : UInt64} : Keeps m₀ (callPrim2 m p x y) := by
  unfold callPrim2; keeps

theorem callPrim1_keeps (h : Keeps m₀ m) {p x : UInt64} : Keeps m₀ (callPrim1 m p x) := by
  unfold callPrim1; keeps

theorem beginCore_keeps (h : Keeps m₀ m) {body : UInt64} : Keeps m₀ (beginCore m body) := by
  unfold beginCore; keeps

theorem twoTempLet_keeps (h : Keeps m₀ m) {first rest body : UInt64} :
    Keeps m₀ (twoTempLet m first rest body) := by
  unfold twoTempLet; keeps

theorem orCore_keeps (h : Keeps m₀ m) {first rest : UInt64} : Keeps m₀ (orCore m first rest) := by
  unfold orCore; keeps

theorem andCore_keeps (h : Keeps m₀ m) {first rest : UInt64} : Keeps m₀ (andCore m first rest) := by
  unfold andCore; keeps

/-! ## The printer -/

theorem emit_keeps (h : Keeps m₀ m) {b : UInt64} : Keeps m₀ (emit m b) := by
  refine h.trans ?_
  unfold emit
  split
  · rename_i hlt
    refine ⟨rfl, rfl, by simp only [Array.size_set!], fun _ _ => ?_⟩
    rw [UInt64.lt_iff_toNat_lt] at hlt
    have := m.outCap.toNat_lt
    show (m.outLen + 1).toNat ≤ m.outCap.toNat
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact fail_keeps (Keeps.refl m)

theorem emitEntry_keeps (h : Keeps m₀ m) {names : Array UInt64} {entry : UInt64} :
    Keeps m₀ (emitEntry names m entry) := by
  unfold emitEntry; keeps

theorem emitInt_keeps (h : Keeps m₀ m) {n : Int64} : Keeps m₀ (emitInt m n) := by
  have h1 : Keeps m₀ (if n < 0 then emit m 45 else m) := by keeps
  unfold emitInt
  generalize (if n < 0 then emit m 45 else m) = M at h1 ⊢
  refine Keeps.ite_of (fun _ => fail_keeps h1) fun hle => h1.trans ⟨rfl, rfl, ?_, fun _ _ => ?_⟩
  · exact LeanExe.Dialect.loop_induction
      (fun _ (s : Array UInt64 × UInt64) => s.1.size = M.out.size) rfl
      (fun _ s _ hs => by simp only [Array.size_set!]; exact hs)
  · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hle)

theorem emitString_keeps (h : Keeps m₀ m) {s : UInt64} {quoted : Bool} :
    Keeps m₀ (emitString m s quoted) := by
  unfold emitString; keeps

theorem emitAtom_keeps (h : Keeps m₀ m) {names : Array UInt64} {v : UInt64} :
    Keeps m₀ (emitAtom names m v) := by
  unfold emitAtom; keeps

theorem printStep_keeps (h : Keeps m₀ m) {names : Array UInt64} : Keeps m₀ (printStep names m) := by
  unfold printStep; keeps

theorem printFrame_keeps (h : Keeps m₀ m) : Keeps m₀ (printFrame m) := by
  unfold printFrame; keeps

/-! ## Numbers -/

namespace Numeric

theorem apply_keeps (h : Keeps m₀ m) {op : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Numeric.apply m op) := by
  unfold Demos.Scheme.Machine.Numeric.apply; keeps

end Numeric

/-! ## The reader -/

theorem inputRequest_keeps (h : Keeps m₀ m) {src : LeanExe.Bytes} {next : UInt64} :
    Keeps m₀ (inputRequest src m next) := by
  unfold inputRequest; keeps

theorem baseDeliver_keeps (h : Keeps m₀ m) {fr d : UInt64} : Keeps m₀ (baseDeliver m fr d) := by
  unfold baseDeliver; keeps

theorem baseEnd_keeps (h : Keeps m₀ m) {fr p : UInt64} : Keeps m₀ (baseEnd m fr p) := by
  unfold baseEnd; keeps

theorem appendElem_keeps (h : Keeps m₀ m) {fr d : UInt64} : Keeps m₀ (appendElem m fr d) := by
  unfold appendElem; keeps

theorem deliver_keeps (h : Keeps m₀ m) {d : UInt64} : Keeps m₀ (deliver m d) := by
  unfold deliver; keeps

theorem readString_keeps (h : Keeps m₀ m) {src : LeanExe.Bytes} {p : UInt64} :
    Keeps m₀ (readString src m p) := by
  unfold readString; keeps

theorem readHash_keeps (h : Keeps m₀ m) {src : LeanExe.Bytes} {p : UInt64} :
    Keeps m₀ (readHash src m p) := by
  unfold readHash; keeps

theorem readChar_keeps (h : Keeps m₀ m) {src : LeanExe.Bytes} {p : UInt64} :
    Keeps m₀ (readChar src m p) := by
  unfold readChar; keeps

theorem readAtom_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes} {p : UInt64} :
    Keeps m₀ (readAtom names src m p) := by
  unfold readAtom; keeps

theorem readClose_keeps (h : Keeps m₀ m) {p : UInt64} : Keeps m₀ (readClose m p) := by
  unfold readClose; keeps

theorem readStep_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes} :
    Keeps m₀ (readStep names src m) := by
  unfold readStep; keeps

/-! ## Strings, symbols, and vectors -/

namespace Strings

theorem newString_keeps (h : Keeps m₀ m) {n b flag : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.newString m n b flag) := by
  unfold Demos.Scheme.Machine.Strings.newString; keeps

theorem setChunkByte_keeps (h : Keeps m₀ m) {ch j b : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.setChunkByte m ch j b) := by
  unfold Demos.Scheme.Machine.Strings.setChunkByte; keeps

theorem copyBytes_keeps (h : Keeps m₀ m) {src p0 dst q0 count : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.copyBytes m src p0 dst q0 count) := by
  unfold Demos.Scheme.Machine.Strings.copyBytes; keeps

theorem fillFromList_keeps (h : Keeps m₀ m) {s l : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.fillFromList m s l) := by
  unfold Demos.Scheme.Machine.Strings.fillFromList; keeps

theorem reverseList_keeps (h : Keeps m₀ m) {l : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.reverseList m l) := by
  unfold Demos.Scheme.Machine.Strings.reverseList; keeps

theorem stringToList_keeps (h : Keeps m₀ m) {s : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.stringToList m s) := by
  unfold Demos.Scheme.Machine.Strings.stringToList; keeps

theorem vectorToList_keeps (h : Keeps m₀ m) {v : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.vectorToList m v) := by
  unfold Demos.Scheme.Machine.Strings.vectorToList; keeps

theorem newVector_keeps (h : Keeps m₀ m) {n x : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.newVector m n x) := by
  unfold Demos.Scheme.Machine.Strings.newVector; keeps

theorem vectorOfArgs_keeps (h : Keeps m₀ m) {args n : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.vectorOfArgs m args n) := by
  unfold Demos.Scheme.Machine.Strings.vectorOfArgs; keeps

theorem vectorSet_keeps (h : Keeps m₀ m) {v i x : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.vectorSet m v i x) := by
  unfold Demos.Scheme.Machine.Strings.vectorSet; keeps

theorem equalChildren_keeps (h : Keeps m₀ m) {a b rest : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.equalChildren m a b rest).1 := by
  unfold Demos.Scheme.Machine.Strings.equalChildren; keeps

theorem continueMember_keeps (h : Keeps m₀ m) {code x p wl : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.continueMember m code x p wl) := by
  unfold Demos.Scheme.Machine.Strings.continueMember; keeps

theorem startEqual_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.startEqual m p) := by
  unfold Demos.Scheme.Machine.Strings.startEqual; keeps

theorem equalNext_keeps (h : Keeps m₀ m) : Keeps m₀ (Demos.Scheme.Machine.Strings.equalNext m) := by
  unfold Demos.Scheme.Machine.Strings.equalNext; keeps

theorem memberNext_keeps (h : Keeps m₀ m) {assoc : Bool} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.memberNext m assoc) := by
  unfold Demos.Scheme.Machine.Strings.memberNext; keeps

theorem stringToSymbol_keeps (h : Keeps m₀ m) {names : Array UInt64} {s : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.stringToSymbol names m s) := by
  unfold Demos.Scheme.Machine.Strings.stringToSymbol; keeps

theorem numberToString_keeps (h : Keeps m₀ m) {v r : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.numberToString m v r) := by
  unfold Demos.Scheme.Machine.Strings.numberToString; keeps

theorem stringToNumber_keeps (h : Keeps m₀ m) {s r0 : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.stringToNumber m s r0) := by
  unfold Demos.Scheme.Machine.Strings.stringToNumber; keeps

theorem applySymbols_keeps (h : Keeps m₀ m) {names : Array UInt64} {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.applySymbols names m p) := by
  unfold Demos.Scheme.Machine.Strings.applySymbols; keeps

theorem applyChars_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.applyChars m p) := by
  unfold Demos.Scheme.Machine.Strings.applyChars; keeps

theorem applyStringReads_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.applyStringReads m p) := by
  unfold Demos.Scheme.Machine.Strings.applyStringReads; keeps

theorem applyStringBuilds_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.applyStringBuilds m p) := by
  unfold Demos.Scheme.Machine.Strings.applyStringBuilds; keeps

theorem applyVectors_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.applyVectors m p) := by
  unfold Demos.Scheme.Machine.Strings.applyVectors; keeps

theorem stringsApply_keeps (h : Keeps m₀ m) {names : Array UInt64} {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.stringsApply names m p) := by
  unfold Demos.Scheme.Machine.Strings.stringsApply; keeps

theorem apply_keeps (h : Keeps m₀ m) {names : Array UInt64} {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Strings.apply names m p) := by
  unfold Demos.Scheme.Machine.Strings.apply; keeps

end Strings

/-! ## Flonums -/

namespace Flonum

theorem apply_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Flonum.apply m p) := by
  unfold Demos.Scheme.Machine.Flonum.apply; keeps

end Flonum

/-! ## The expander -/

theorem popFrame_keeps (h : Keeps m₀ m) : Keeps m₀ (popFrame m) := by
  unfold popFrame; keeps

theorem expanded_keeps (h : Keeps m₀ m) {v : UInt64} : Keeps m₀ (expanded m v) := by
  unfold expanded; keeps

theorem syntaxError_keeps (h : Keeps m₀ m) {entry detail : UInt64} :
    Keeps m₀ (syntaxError m entry detail) := by
  unfold syntaxError; keeps

theorem scopeWith_keeps (h : Keeps m₀ m) {scope key : UInt64} :
    Keeps m₀ (scopeWith m scope key) := by
  unfold scopeWith; keeps

theorem varCode_keeps (h : Keeps m₀ m) {key : UInt64} : Keeps m₀ (varCode m key) := by
  unfold varCode; keeps

theorem scopeWithBindings_keeps (h : Keeps m₀ m) {scope l n : UInt64} :
    Keeps m₀ (scopeWithBindings m scope l n) := by
  unfold scopeWithBindings; keeps

theorem setCount_keeps (h : Keeps m₀ m) {fr sub n : UInt64} : Keeps m₀ (setCount m fr sub n) := by
  unfold setCount; keeps

theorem startList_keeps (h : Keeps m₀ m) {cell l : UInt64} : Keeps m₀ (startList m cell l) := by
  unfold startList; keeps

theorem startBody_keeps (h : Keeps m₀ m) {lam body kw : UInt64} :
    Keeps m₀ (startBody m lam body kw) := by
  unfold startBody; keeps

theorem listNext_keeps (h : Keeps m₀ m) : Keeps m₀ (listNext m) := by
  unfold listNext; keeps

theorem startBindings_keeps (h : Keeps m₀ m) {bs kw : UInt64} :
    Keeps m₀ (startBindings m bs kw) := by
  unfold startBindings; keeps

theorem bindNext_keeps (h : Keeps m₀ m) : Keeps m₀ (bindNext m) := by
  unfold bindNext; keeps

theorem expandLambda_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandLambda m form) := by
  unfold expandLambda; keeps

theorem lambdaDone_keeps (h : Keeps m₀ m) : Keeps m₀ (lambdaDone m) := by
  unfold lambdaDone; keeps

theorem expandIf_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandIf m form) := by
  unfold expandIf; keeps

theorem expandSet_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandSet m form) := by
  unfold expandSet; keeps

theorem expandLet_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandLet m form) := by
  unfold expandLet; keeps

theorem expandLetrec_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandLetrec m form) := by
  unfold expandLetrec; keeps

theorem expandCase_keeps (h : Keeps m₀ m) {form : UInt64} : Keeps m₀ (expandCase m form) := by
  unfold expandCase; keeps

theorem expandForm_keeps (h : Keeps m₀ m) {kw form : UInt64} : Keeps m₀ (expandForm m kw form) := by
  unfold expandForm; keeps

theorem expandStep_keeps (h : Keeps m₀ m) : Keeps m₀ (expandStep m) := by
  unfold expandStep; keeps

theorem expandOrAnd_keeps (h : Keeps m₀ m) {flag : UInt64} : Keeps m₀ (expandOrAnd m flag) := by
  unfold expandOrAnd; keeps

theorem expandCondStep_keeps (h : Keeps m₀ m) : Keeps m₀ (expandCondStep m) := by
  unfold expandCondStep; keeps

theorem caseClause_keeps (h : Keeps m₀ m) : Keeps m₀ (caseClause m) := by
  unfold caseClause; keeps

theorem caseBody_keeps (h : Keeps m₀ m) {clauses n : UInt64} : Keeps m₀ (caseBody m clauses n) := by
  unfold caseBody; keeps

theorem expandQQ_keeps (h : Keeps m₀ m) : Keeps m₀ (expandQQ m) := by
  unfold expandQQ; keeps

theorem retAppOp_keeps (h : Keeps m₀ m) : Keeps m₀ (retAppOp m) := by
  unfold retAppOp; keeps

theorem retLet_keeps (h : Keeps m₀ m) : Keeps m₀ (retLet m) := by
  unfold retLet; keeps

theorem retLetrec_keeps (h : Keeps m₀ m) : Keeps m₀ (retLetrec m) := by
  unfold retLetrec; keeps

theorem retCondIf_keeps (h : Keeps m₀ m) : Keeps m₀ (retCondIf m) := by
  unfold retCondIf; keeps

theorem retCase_keeps (h : Keeps m₀ m) : Keeps m₀ (retCase m) := by
  unfold retCase; keeps

theorem retQQPair_keeps (h : Keeps m₀ m) {append : Bool} : Keeps m₀ (retQQPair m append) := by
  unfold retQQPair; keeps

theorem retTopDef_keeps (h : Keeps m₀ m) : Keeps m₀ (retTopDef m) := by
  unfold retTopDef; keeps

theorem expandReturn_keeps (h : Keeps m₀ m) : Keeps m₀ (expandReturn m) := by
  unfold expandReturn; keeps

theorem allDefinitions_keeps (h : Keeps m₀ m) {l : UInt64} : Keeps m₀ (allDefinitions m l).1 := by
  unfold allDefinitions; keeps

theorem topExpand_keeps (h : Keeps m₀ m) {d : UInt64} : Keeps m₀ (topExpand m d) := by
  unfold topExpand; keeps

theorem topWalk_keeps (h : Keeps m₀ m) : Keeps m₀ (topWalk m) := by
  unfold topWalk; keeps

/-! ## Ports -/

namespace Ports

theorem writeOut_keeps (h : Keeps m₀ m) : Keeps m₀ (Demos.Scheme.Machine.Ports.writeOut m) := by
  unfold Demos.Scheme.Machine.Ports.writeOut; keeps

theorem readCharStep_keeps (h : Keeps m₀ m) {src : LeanExe.Bytes} :
    Keeps m₀ (Demos.Scheme.Machine.Ports.readCharStep src m) := by
  unfold Demos.Scheme.Machine.Ports.readCharStep; keeps

theorem portCall_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Ports.portCall m p) := by
  unfold Demos.Scheme.Machine.Ports.portCall; keeps

theorem apply_keeps (h : Keeps m₀ m) {p : UInt64} :
    Keeps m₀ (Demos.Scheme.Machine.Ports.apply m p) := by
  unfold Demos.Scheme.Machine.Ports.apply; keeps

end Ports

/-! ## The evaluator -/

theorem runError_keeps (h : Keeps m₀ m) {entry detail : UInt64} :
    Keeps m₀ (runError m entry detail) := by
  unfold runError; keeps

theorem returnVal_keeps (h : Keeps m₀ m) {v : UInt64} : Keeps m₀ (returnVal m v) := by
  unfold returnVal; keeps

theorem enterBody_keeps (h : Keeps m₀ m) {body env : UInt64} : Keeps m₀ (enterBody m body env) := by
  unfold enterBody; keeps

theorem evalStep_keeps (h : Keeps m₀ m) : Keeps m₀ (evalStep m) := by
  unfold evalStep; keeps

theorem reverseOnto_keeps (h : Keeps m₀ m) {l tail : UInt64} : Keeps m₀ (reverseOnto m l tail) := by
  unfold reverseOnto; keeps

theorem applyClosure_keeps (h : Keeps m₀ m) {f : UInt64} : Keeps m₀ (applyClosure m f) := by
  unfold applyClosure; keeps

theorem carsAndCdrs_keeps (h : Keeps m₀ m) {lists : UInt64} : Keeps m₀ (carsAndCdrs m lists) := by
  unfold carsAndCdrs; keeps

theorem mapNext_keeps (h : Keeps m₀ m) {f lists done : UInt64} {isMap : Bool} :
    Keeps m₀ (mapNext m f lists done isMap) := by
  unfold mapNext; keeps

theorem appendLists_keeps (h : Keeps m₀ m) : Keeps m₀ (appendLists m) := by
  unfold appendLists; keeps

theorem applySimple_keeps (h : Keeps m₀ m) {p : UInt64} : Keeps m₀ (applySimple m p) := by
  unfold applySimple; keeps

theorem applyPrim_keeps (h : Keeps m₀ m) {names : Array UInt64} {p : UInt64} :
    Keeps m₀ (applyPrim names m p) := by
  unfold applyPrim; keeps

theorem applyStep_keeps (h : Keeps m₀ m) {names : Array UInt64} : Keeps m₀ (applyStep names m) := by
  unfold applyStep; keeps

theorem returnStep_keeps (h : Keeps m₀ m) : Keeps m₀ (returnStep m) := by
  unfold returnStep; keeps

theorem startEval_keeps (h : Keeps m₀ m) : Keeps m₀ (startEval m) := by
  unfold startEval; keeps

/-! ## The collector -/

theorem markPush_keeps (h : Keeps m₀ m) {v : UInt64} : Keeps m₀ (markPush m v) := by
  unfold markPush; keeps

theorem markRoots_keeps (h : Keeps m₀ m) : Keeps m₀ (markRoots m) := by
  unfold markRoots; keeps

theorem markLoop_keeps (h : Keeps m₀ m) : Keeps m₀ (markLoop m) := by
  unfold markLoop; keeps

theorem unlinkSymbols_keeps (h : Keeps m₀ m) : Keeps m₀ (unlinkSymbols m) := by
  unfold unlinkSymbols; keeps

theorem sweep_keeps (h : Keeps m₀ m) : Keeps m₀ (sweep m) := by
  unfold sweep; keeps

theorem collect_keeps (h : Keeps m₀ m) : Keeps m₀ (collect m) := by
  unfold collect; keeps

/-! ## The conversion of code -/

theorem prefixList_keeps (h : Keeps m₀ m) {n a b c : UInt64} : Keeps m₀ (prefixList m n a b c) := by
  unfold prefixList; keeps

theorem convStep_keeps (h : Keeps m₀ m) : Keeps m₀ (convStep m) := by
  unfold convStep; keeps

theorem convReturn_keeps (h : Keeps m₀ m) : Keeps m₀ (convReturn m) := by
  unfold convReturn; keeps

theorem m1Next_keeps (h : Keeps m₀ m) : Keeps m₀ (m1Next m) := by
  unfold m1Next; keeps

/-! ## The driver -/

theorem replTop_keeps (h : Keeps m₀ m) : Keeps m₀ (replTop m) := by
  unfold replTop; keeps

theorem topStep_keeps (h : Keeps m₀ m) : Keeps m₀ (topStep m) := by
  unfold topStep; keeps

theorem topExpandNext_keeps (h : Keeps m₀ m) : Keeps m₀ (topExpandNext m) := by
  unfold topExpandNext; keeps

theorem topCode_keeps (h : Keeps m₀ m) : Keeps m₀ (topCode m) := by
  unfold topCode; keeps

theorem prepStart_keeps (h : Keeps m₀ m) : Keeps m₀ (prepStart m) := by
  unfold prepStart; keeps

theorem prepNext_keeps (h : Keeps m₀ m) : Keeps m₀ (prepNext m) := by
  unfold prepNext; keeps

theorem prepAdd_keeps (h : Keeps m₀ m) {v : UInt64} : Keeps m₀ (prepAdd m v) := by
  unfold prepAdd; keeps

theorem prepError_keeps (h : Keeps m₀ m) : Keeps m₀ (prepError m) := by
  unfold prepError; keeps

theorem step_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes} :
    Keeps m₀ (step names src m) := by
  unfold step; keeps

theorem runStep_keeps (h : Keeps m₀ m) {names : Array UInt64} {src : LeanExe.Bytes} :
    Keeps m₀ (runStep names src m) := by
  unfold runStep; keeps

/-! ## Runs -/

variable {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m' : Machine}

theorem Reach.keeps (h : Reach names src n m m') : Keeps m m' := by
  induction h with
  | refl => exact Keeps.refl _
  | next _ _ _ ih => exact (step_keeps (Keeps.refl _)).trans ih

theorem RunReach.keeps (h : RunReach names src n m m') : Keeps m m' := by
  induction h with
  | refl => exact Keeps.refl _
  | next _ _ _ ih => exact (runStep_keeps (Keeps.refl _)).trans ih

end RunFrame

open RunFrame

/-- The facts of the output buffer of a machine with the shape invariant and a buffer of at least
one byte. -/
theorem Inv.outFrame {m : Machine} (hm : Inv m) (hc : 1 ≤ m.outCap.toNat) : OutFrame m :=
  ⟨hm.out_size, hm.len_le, hc, hm.outCap_le⟩

/-- A step of the machine keeps the arena's size, the output buffer's capacity, and `OutFrame`. -/
theorem step_frame {names : Array UInt64} {src : LeanExe.Bytes} {m : Machine} (hm : OutFrame m) :
    (Demos.Scheme.Machine.step names src m).cap = m.cap ∧
      (Demos.Scheme.Machine.step names src m).outCap = m.outCap ∧
      OutFrame (Demos.Scheme.Machine.step names src m) :=
  have h := step_keeps (names := names) (src := src) (Keeps.refl m)
  ⟨h.cap, h.outCap, h.frame hm⟩

/-- A step of a run, a collection when it is due and then `step`, keeps the arena's size, the
output buffer's capacity, and `OutFrame`. -/
theorem runStep_frame {names : Array UInt64} {src : LeanExe.Bytes} {m : Machine}
    (hm : OutFrame m) :
    (runStep names src m).cap = m.cap ∧ (runStep names src m).outCap = m.outCap ∧
      OutFrame (runStep names src m) :=
  have h := runStep_keeps (names := names) (src := src) (Keeps.refl m)
  ⟨h.cap, h.outCap, h.frame hm⟩

/-- The initial machine of `run` has `OutFrame`. -/
theorem initMachine_frame (cap outCap runMode : UInt64) :
    OutFrame (initMachine H_RUN cap outCap runMode) := by
  have hmin : ∀ a : UInt64,
      (min a MAXCAP).toNat ≤ 2 ^ 24 ∧ (a.toNat ≠ 0 → 1 ≤ (min a MAXCAP).toNat) := by
    intro a
    show (if a ≤ MAXCAP then a else MAXCAP).toNat ≤ _ ∧
      (_ → 1 ≤ (if a ≤ MAXCAP then a else MAXCAP).toNat)
    split
    · rename_i h
      rw [UInt64.le_iff_toNat_le] at h
      exact ⟨h, fun h0 => by omega⟩
    · exact ⟨by decide, fun _ => by decide⟩
  have ho : 1 ≤ (outSize outCap).toNat ∧ (outSize outCap).toNat ≤ 2 ^ 24 := by
    unfold outSize
    split
    · decide
    · rename_i h0
      have : outCap.toNat ≠ 0 := fun e => by
        simp only [beq_iff_eq] at h0; exact h0 (UInt64.toNat_inj.mp (by simpa using e))
      exact ⟨(hmin outCap).2 this, (hmin outCap).1⟩
  have hc := (hmin cap).1
  unfold initMachine
  simp only [show (H_RUN == H_RUN) = true from rfl, ↓reduceIte]
  refine (Keeps.upd (emit_keeps (Keeps.refl _))).frame ⟨?_, ?_, ho.1, ho.2⟩
  · rw [LeanExe.Dialect.build_size, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  · show (0 : UInt64).toNat ≤ _
    exact Nat.zero_le _

/-- `n` steps of `step` keep the arena's size, the output buffer's capacity, and `OutFrame`. -/
theorem Reach.frame {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (h : Reach names src n m m') (hm : OutFrame m) :
    m'.cap = m.cap ∧ m'.outCap = m.outCap ∧ OutFrame m' :=
  have hk := RunFrame.Reach.keeps h
  ⟨hk.cap, hk.outCap, hk.frame hm⟩

/-- The steps of `ReachOff` keep the arena's size, the output buffer's capacity, and
`OutFrame`. -/
theorem ReachOff.frame {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (h : ReachOff names src n m m') (hm : OutFrame m) :
    m'.cap = m.cap ∧ m'.outCap = m.outCap ∧ OutFrame m' :=
  h.reach.frame hm

/-- The steps of a rule keep the arena's size, the output buffer's capacity, and `OutFrame`. -/
theorem RuleReach.frame {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (h : RuleReach names src n m m') (hm : OutFrame m) :
    m'.cap = m.cap ∧ m'.outCap = m.outCap ∧ OutFrame m' :=
  h.reach.frame hm

/-- `n` steps of `runStep` keep the arena's size, the output buffer's capacity, and `OutFrame`. -/
theorem RunReach.frame {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (h : RunReach names src n m m') (hm : OutFrame m) :
    m'.cap = m.cap ∧ m'.outCap = m.outCap ∧ OutFrame m' :=
  have hk := RunFrame.RunReach.keeps h
  ⟨hk.cap, hk.outCap, hk.frame hm⟩

/-- Every machine of a run of `run` has `OutFrame`. -/
theorem RunReach.frame_init {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat}
    {cap outCap runMode : UInt64} {m : Machine}
    (h : RunReach names src n (initMachine H_RUN cap outCap runMode) m) : OutFrame m :=
  (h.frame (initMachine_frame cap outCap runMode)).2.2

end Demos.Scheme.Refinement
