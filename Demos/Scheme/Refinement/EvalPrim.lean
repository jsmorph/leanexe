module

public import Demos.Scheme.Refinement.EvalClosure

@[expose] public section

/-! The application of a value that is no procedure, and of `call-with-current-continuation`
(§6.9, §7.2's `cwcc`): a fresh escape procedure that holds the current continuation, whose identity
is the escape's slot, passed in a fresh list of one argument to the procedure. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym Var Expr Const TopForm Val Proc Frame Env State Loc
  SyntaxError Prim Config Fault RunError)

/-- The application of a value that is no procedure is an error (§4.1.3). -/
theorem apply_nonproc (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {f : Val}
    {args : List Val} {k : List Frame} {s : State}
    (hnp : Demos.Scheme.Semantics.isProc f = false) (hc : ConfigRep φ T m (.apply f args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply f args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum (.apply f args k s)) := by
  obtain ⟨hmode, hf, _, _, _, _, he⟩ := hc
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode]
  have hcl := hf.class
  have hprim : isPrim m.val = false := by
    unfold isPrim; rw [hcl.1]
    cases f with
    | proc _ _ => simp [Demos.Scheme.Semantics.isProc] at hnp
    | _ => rfl
  have hk1 : isKind m.heap m.val K_CLOSURE = false := by
    unfold isKind; rw [hcl.2]
    cases f with
    | proc _ _ => simp [Demos.Scheme.Semantics.isProc] at hnp
    | _ => rfl
  have hk2 : isKind m.heap m.val K_ESCAPE = false := by
    unfold isKind; rw [hcl.2]
    cases f with
    | proc _ _ => simp [Demos.Scheme.Semantics.isProc] at hnp
    | _ => rfl
  have hstep : applyStep names m = runError m (errEntry .notProcedure) 0 := by
    unfold applyStep; simp only [hprim, hk1, hk2, Bool.false_eq_true, ite_false]; rfl
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply f args k s) = .fault (.error .notProcedure) := by
    cases f with
    | proc _ _ => simp [Demos.Scheme.Semantics.isProc] at hnp
    | _ => rfl
  rw [hstep, href]
  exact stepEnd_error he .notProcedure 0 (fun _ h => nomatch h)

/-- The machine's test of a procedure is the reference's. -/
theorem ValRep.isProcedure {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {v : Val} (hv : ValRep φ h t T w v) :
    Demos.Scheme.Machine.isProcedure h w = Demos.Scheme.Semantics.isProc v := by
  have hcl := hv.class
  unfold Demos.Scheme.Machine.isProcedure isPrim isKind
  rw [hcl.1, hcl.2]
  cases v with
  | proc _ p => cases p <;> rfl
  | _ => rfl

theorem codeOf_callcc : codeOfName (Demos.Scheme.Semantics.bytes "call/cc") = some P_CALLCC := by
  decide +kernel

theorem primRep_callcc : PrimRep .callcc P_CALLCC :=
  Or.inl ⟨Demos.Scheme.Semantics.bytes "call/cc", by decide +kernel, codeOf_callcc, by decide,
    by decide⟩

theorem ValRep.prim_inv {φ : LocMap} {h : Array Slot} {t : Nat} {T : TopRel} {w : UInt64}
    {tag : Loc} {p : Prim} (hv : ValRep φ h t T w (.proc tag (.prim p))) :
    ∃ c, w = mkPrim c ∧ PrimRep p c ∧ φ tag = some (.prim c) := by
  cases hv with
  | prim hp htag => exact ⟨_, rfl, hp, htag⟩

/-- The step of `APPLY` on a standard procedure with code `c`. -/
theorem applyStep_prim {names : Array UInt64} {m : Machine} {c : UInt64} (hc : c < 1000)
    (hv : m.val = mkPrim c) : applyStep names m = applyPrim names m c := by
  have hp : isPrim m.val = true := by
    unfold isPrim; rw [hv, tag_mkPrim hc]; rfl
  have hcode : primCode m.val = c := by
    rw [hv]; apply UInt64.toNat_inj.mp
    unfold primCode
    rw [UInt64.toNat_shiftRight, mkPrim_toNat (by have : c.toNat < 1000 := hc; omega),
      show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  unfold applyStep; simp only [hp, ite_true, hcode]

/-- `call-with-current-continuation` calls its procedure with a fresh escape procedure that holds
the current continuation (§6.9); a value that is no procedure is an error, and another number of
arguments than one an error of arity. -/
theorem apply_callcc (names : Array UInt64) (src : LeanExe.Bytes)
    {pc : Prim → List Val → State → Nat} {T : TopRel} {φ : LocMap} {m : Machine} {tag : Loc}
    {args : List Val} {k : List Frame} {s : State} (hT : T.Stable)
    (hc : ConfigRep φ T m (.apply (.proc tag (.prim .callcc)) args k s)) :
    ∃ n m', 0 < n ∧ Reach names src n m m' ∧
      StepEnd pc T φ m m' (.apply (.proc tag (.prim .callcc)) args k s)
        (Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
          (.apply (.proc tag (.prim .callcc)) args k s)) := by
  obtain ⟨hmode, hf, hargs, hn, hlen, hk, he⟩ := hc
  obtain ⟨c, hv, hpr, _⟩ := hf.prim_inv
  have hcc : c = P_CALLCC := PrimRep.unique hpr primRep_callcc
  subst hcc
  have hm := he.inv
  refine ⟨1, _, Nat.one_pos, Reach.one he.live (by rw [hmode]; decide), ?_⟩
  rw [step_APPLY names src hmode, applyStep_prim (by decide) hv]
  have harity : primArity P_CALLCC = (1, 1) := by decide
  have href : Demos.Scheme.Semantics.step Demos.Scheme.Semantics.Numeric.fixnum
      (.apply (.proc tag (.prim .callcc)) args k s) =
      if args.length == 1 then
        Demos.Scheme.Semantics.applyPrim Demos.Scheme.Semantics.Numeric.fixnum .callcc args k s
      else .fault (.error .arity) := rfl
  rw [href]
  unfold applyPrim
  simp only [harity, show (P_CALLCC == P_APPLY) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ite_false, ite_true]
  cases args with
  | nil =>
    rw [hn]
    simp only [show (decide (UInt64.ofNat ([] : List Val).length < 1) ||
      decide (UInt64.ofNat ([] : List Val).length > 1)) = true from rfl, ite_true]
    exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
  | cons x rest =>
    cases rest with
    | cons y rest' =>
      have hgt : (decide (m.nargs < 1) || decide (m.nargs > 1)) = true := by
        rw [hn]; simp only [Bool.or_eq_true, decide_eq_true_eq]; right
        show (1 : UInt64).toNat < (UInt64.ofNat (x :: y :: rest').length).toNat
        rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; simp
      rw [if_pos hgt, if_neg (by simp)]
      exact stepEnd_error he .arity 0 (fun _ h => nomatch h)
    | nil =>
      rw [hn]
      simp only [show (decide (UInt64.ofNat [x].length < 1) ||
        decide (UInt64.ofNat [x].length > 1)) = false from rfl, Bool.false_eq_true, ite_false,
        show ([x].length == 1) = true from rfl, ite_true]
      obtain ⟨pa, hpa, hpa61, hx⟩ := hargs.single_inv
      have hfa : fa m.heap m.args = (m.heap[pa]!).a := by rw [hpa, fa_ref _ hpa61]
      rw [hfa, hx.isProcedure]
      unfold Demos.Scheme.Semantics.applyPrim
      cases hpx : Demos.Scheme.Semantics.isProc x with
      | false =>
        simp only [hpx, Bool.not_false, ite_true]
        exact stepEnd_error he .wrongType 0 (fun _ h => nomatch h)
      | true =>
        simp only [hpx, Bool.not_true, Bool.false_eq_true, ite_false]
        have hcost : stepCost pc (.apply (.proc tag (.prim .callcc)) [x] k s) =
            8 * ([x].length + 1) + 4 * copyLen s [x] + pc .callcc [x] s := rfl
        have hE : Plain (kindByte (mkKind K_ESCAPE 0 0)) := by decide
        by_cases h1 : 0 < room m
        · let L := s.store.length
          have hpl : (Place.obj (Fresh m 0)).slot = some (Fresh m 0) := rfl
          have he1 := he.alloc hT h1 (mkKind K_ESCAPE 0 0) m.k 0 0 0 hE hpl (v := .unspecified)
            trivial
          have hx1 := Ext.alloc hm he.live h1 hE m.k 0 0 0
          have hs1 : (allocSlot m (mkKind K_ESCAPE 0 0) m.k 0 0 0).heap[Fresh m 0]! =
              ⟨mkKind K_ESCAPE 0 0, m.k, 0, 0, 0⟩ := by
            rw [allocSlot_get hm h1, ite_eq_left rfl]
          have hv1 := allocSlot_val hm h1 (mkKind K_ESCAPE 0 0) m.k 0 0 0
          have hk1 := (allocSlot_regs hm h1 (mkKind K_ESCAPE 0 0) m.k 0 0 0).2.2.2
          have hr1 := allocSlot_room hm h1 (mkKind K_ESCAPE 0 0) m.k 0 0 0
          have hF1 := fresh_lt_allocSlot_top hm h1 (mkKind K_ESCAPE 0 0) m.k 0 0 0
          have hL : φ L = none := he.store.none_of_ge le_rfl
          have hg1 : Grows φ (φ.set L (.obj (Fresh m 0))) m.heap m.top.toNat :=
            Grows.set_fresh hL hpl (fresh_not_used hm 0)
          generalize allocSlot m (mkKind K_ESCAPE 0 0) m.k 0 0 0 = m1
            at he1 hx1 hs1 hv1 hk1 hr1 hF1 ⊢
          have hm1 := hx1.inv
          by_cases h2 : 0 < room m1
          · have hx2 := Ext.alloc hm1 hx1.live h2 (kind := mkKind K_PAIR 0 0) (by decide)
              m1.val NILV 0 0
            have hs2 : (allocSlot m1 (mkKind K_PAIR 0 0) m1.val NILV 0 0).heap[Fresh m1 0]! =
                ⟨mkKind K_PAIR 0 0, m1.val, NILV, 0, 0⟩ := by
              rw [allocSlot_get hm1 h2, ite_eq_left rfl]
            have hv2 := allocSlot_val hm1 h2 (mkKind K_PAIR 0 0) m1.val NILV 0 0
            have hk2 := (allocSlot_regs hm1 h2 (mkKind K_PAIR 0 0) m1.val NILV 0 0).2.2.2
            have hr2 := allocSlot_room hm1 h2 (mkKind K_PAIR 0 0) m1.val NILV 0 0
            have hF2 := fresh_lt_allocSlot_top hm1 h2 (mkKind K_PAIR 0 0) m1.val NILV 0 0
            generalize allocSlot m1 (mkKind K_PAIR 0 0) m1.val NILV 0 0 = m2
              at hx2 hs2 hv2 hk2 hr2 hF2 ⊢
            have hx12 := hx1.trans hx2
            have hkp : Keep (φ.set L (.obj (Fresh m 0))) m.heap m.top.toNat m2.heap :=
              hx12.keep _
            have hT' : ∀ w pending rest, T φ m.heap m.top.toNat w pending rest →
                T (φ.set L (.obj (Fresh m 0))) m2.heap m2.top.toNat w pending rest :=
              fun _ _ _ hr => hT _ _ _ _ _ _ _ _ _ hkp hg1 hx12.top hr
            let M' : Machine := { m2 with
                                  val := (m.heap[pa]!).a
                                  args := m2.val
                                  nargs := 1
                                  mode := APPLY }
            have hxm : Ext m M' := hx12.congr rfl rfl rfl rfl rfl rfl rfl rfl
            refine stepEnd_grow hxm hg1 ⟨rfl, hx.keep hT' hkp hg1 hx12.top, ?_, rfl, by simp,
              by show KontRep _ _ _ T m2.k k; rw [hk2, hk1]; exact hk.keep hT' hkp hg1 hx12.top,
              (hx2.evalOk hT he1).congr rfl rfl rfl rfl rfl rfl rfl rfl⟩
              (by show room m ≤ room m2 + _
                  rw [hr2, hr1, hcost, List.length_singleton]; omega)
            show ArgList _ m2.heap m2.top.toNat T m2.val [.proc L (.escape k)]
            rw [hv2]
            refine ArgList.fresh he1.map (fresh_pos hm1 0) (fresh_not_used hm1 0) hF2
              (fresh_lt24 hm1 h2) (by rw [hs2]; show kindByte (mkKind K_PAIR 0 0) = K_PAIR; decide)
              ?_ (by rw [hs2]; exact .nil)
            rw [hs2, hv1]
            have hu1 : Used m1.heap m1.top.toNat (Fresh m 0) :=
              ⟨fresh_pos hm 0, hF1, by rw [hs1]; show kindByte (mkKind K_ESCAPE 0 0) ≠ 0; decide⟩
            have hsm : m2.heap[Fresh m 0]! = ⟨mkKind K_ESCAPE 0 0, m.k, 0, 0, 0⟩ := by
              rw [hx2.agree _ hu1, hs1]
            refine .escape ⟨rfl, fresh_pos hm 0, lt_of_lt_of_le hF1 hx2.top, fresh_lt24 hm h1⟩
              (by rw [hsm]) ?_ ?_
            · show (if L = L then _ else _) = _; rw [ite_eq_left rfl]
            · rw [hsm]; exact hk.keep hT' hkp hg1 hx12.top
          · have hf2 : allocSlot m1 (mkKind K_PAIR 0 0) m1.val NILV 0 0 =
                { m1 with status := S_SPACE, detail := 0, mode := DONE } := by
              rw [allocSlot_full hm1 (by omega), fail_of_zero hx1.live]
            rw [hf2]
            exact stepEnd_space (fun y hy => hx1.agree y hy) rfl hx1.regs
              (by rw [hcost, List.length_singleton]; omega)
        · have hf1 : allocSlot m (mkKind K_ESCAPE 0 0) m.k 0 0 0 =
              { m with status := S_SPACE, detail := 0, mode := DONE } := by
            rw [allocSlot_full hm (by omega), fail_of_zero he.live]
          rw [hf1]
          let mf : Machine := { m with status := S_SPACE, detail := 0, mode := DONE }
          have hf2 : allocSlot mf (mkKind K_PAIR 0 0) mf.val NILV 0 0 = mf := by
            rw [allocSlot_full (m := mf) (hm.of_eq rfl rfl rfl rfl rfl rfl) (by show room m = 0; omega),
              fail_of_status (show S_SPACE ≠ 0 by decide)]
          rw [hf2]
          exact stepEnd_space (fun _ _ => rfl) rfl ⟨rfl, rfl, rfl, rfl⟩
            (by rw [hcost, List.length_singleton]; omega)

end Demos.Scheme.Refinement
