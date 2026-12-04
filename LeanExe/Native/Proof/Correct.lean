module

public import LeanExe.Native.Proof.Bridge
public import LeanExe.Native.Proof.Genv

@[expose] public section

/-!
`translate_correct`: every function of a translated program simulates its Talos function.  For
any global environment that holds the program's globals, `lx_pages`, `lx_mem`, and functions,
with `lx_mem` of the `cap` pages of the translation, a run of function `k` by Talos's `run` that
returns or traps is matched by a call of the C function in CompCert's big-step semantics, with
the result, the globals, the memory, and `lx_status` related as `RunOutcome` states.
-/

namespace LeanExe.Native

open Wasm LClight
open LeanExe.Wasi (CFunction)

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => by simp at ha
  | x :: l, l', h, a, ha => by
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, l'', hl, rfl⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b, by simp, hb⟩
      · obtain ⟨b', hb', hfb⟩ := mapM_mem hl a ha
        exact ⟨b', by simp [hb'], hfb⟩

theorem mapM_mem' {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], l', h, b, hb => by simp at h; subst h; simp at hb
  | x :: l, l', h, b, hb => by
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨b0, hb0, l'', hl, rfl⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, by simp, hb0⟩
      · obtain ⟨a, ha, hfa⟩ := mapM_mem' hl b hb
        exact ⟨a, by simp [ha], hfa⟩
theorem violation_foreign {m : Module} {isForeign : ImportDecl → Bool}
    (h : violation m isForeign = none) : ∀ imp ∈ m.imports, isForeign imp = true := by
  unfold violation shapeViolation at h
  cases hall : m.imports.all isForeign with
  | false => simp [hall] at h
  | true => exact List.all_eq_true.mp hall

theorem importFn_nil (imp : ImportDecl) : importFn [] imp = none := rfl

theorem violation_imports {m : Module} (h : violation m (fun imp => (importFn [] imp).isSome) = none) :
    m.imports = [] := by
  cases hi : m.imports with
  | nil => rfl
  | cons imp _ =>
      have := violation_foreign h imp (by simp [hi])
      simp [importFn_nil] at this

theorem violation_memIs64 {m : Module} {isForeign : ImportDecl → Bool}
    (h : violation m isForeign = none) : m.memIs64 = false := by
  unfold violation at h
  cases hs : shapeViolation m isForeign with
  | some r => simp [hs] at h
  | none =>
      cases hm : memoryViolation m.memory with
      | some r => simp [hs, hm] at h
      | none =>
          unfold Module.memIs64
          cases hd : m.memory with
          | none => rfl
          | some d =>
              rw [hd] at hm
              by_cases h64 : d.is64
              · simp [memoryViolation, h64] at hm
              · simpa using h64

theorem funId_inj {k k' : Nat} (h : funId k = funId k') : k = k' := by
  have e : (4 * k + 3 : Nat) = 4 * k' + 3 := h
  omega

theorem funId_div (k : Nat) : funId k / 4 = k := by
  show (4 * k + 3 : Nat) / 4 = k
  omega

theorem guard_some {p : Prop} [Decidable p] {x : Unit} (h : (guard p : Option Unit) = some x) :
    p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

theorem mem_zipIdx_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    (x, i) ∈ l.zipIdx := by
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zipIdx, h]⟩

theorem fdefsOf_import {cap : Nat} {m : Module} {al : Bool} {foreign : List CFunction} {sc : Bool}
    {k : Nat} {imp : ImportDecl} (hk : m.imports[k]? = some imp) :
    (fdefsOf cap m al foreign sc)[k]?.join = (importFn foreign imp).map (bridge cap sc k) := by
  have hlt : k < m.imports.length := (List.getElem?_eq_some_iff.mp hk).1
  unfold fdefsOf
  rw [List.getElem?_append_left (by simp [importFns, hlt])]
  simp [List.getElem?_zipIdx, importFns, hk]

theorem fdefsOf_func {cap : Nat} {m : Module} {al : Bool} {foreign : List CFunction} {sc : Bool}
    {k : Nat} (hk : m.imports[k]? = none) :
    (fdefsOf cap m al foreign sc)[k]?.join = (m.funcs[k - m.imports.length]?).bind
      (trFunction cap (sigsOf m foreign) m.globals.length · al) := by
  have hge : m.imports.length ≤ k := List.getElem?_eq_none_iff.mp hk
  unfold fdefsOf
  rw [List.getElem?_append_right (by simp [importFns, hge])]
  cases hf : m.funcs[k - m.imports.length]? <;> simp [importFns, hf]

theorem sigsOf_func {m : Module} {foreign : List CFunction} {k : Nat} {f : Function}
    {ps rs : List VT} (hk : m.imports[k]? = none) (hf : m.funcs[k - m.imports.length]? = some f)
    (hsig : signatureOf f = some (ps, rs)) : ((sigsOf m foreign)[k]?).join = some (ps, rs) := by
  have hge : m.imports.length ≤ k := List.getElem?_eq_none_iff.mp hk
  unfold sigsOf
  rw [List.getElem?_append_right (by simp [importFns, hge])]
  simp [importFns, hf, hsig]

theorem sigsOf_nil {m : Module} (h : m.imports = []) : sigsOf m [] = m.funcs.map signatureOf := by
  simp [sigsOf, importFns, h]

/-- What the proof uses of a translation whose imports are C functions of `foreign`: the extern
declaration of each C function, and the bridge of each import or the translation of each other
function that the program contains, whose callees the program contains. -/
theorem translate_foreign_spec {m : Module} {cap : Nat} {al : Bool} {foreign : List CFunction}
    {sc : Bool} {T : Translation} (h : translate cap m al foreign sc = some T) :
    m.memIs64 = false ∧
    (∀ j imp f, m.imports[j]? = some imp → importFn foreign imp = some f →
      (extId j, externDef sc f) ∈ T.cprogram.prog_defs) ∧
    ∀ k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      k ∈ T.funcs ∧
      ((∃ imp f, m.imports[k]? = some imp ∧ importFn foreign imp = some f ∧
          fd = bridge cap sc k f) ∨
        (m.imports[k]? = none ∧ ∃ f, m.funcs[k - m.imports.length]? = some f ∧
          trFunction cap (sigsOf m foreign) m.globals.length f al = some fd ∧
          ∀ k', funId k' ∈ callees fd.fn_body →
            ∃ fd', (funId k', globdef.Gfun (fundef.Internal fd')) ∈ T.cprogram.prog_defs)) := by
  simp [translate, Option.bind_eq_some_iff] at h
  obtain ⟨hv, -, decl, -, -, gdefs, -, hclosed, funs, hfuns, rfl⟩ := h
  refine ⟨violation_memIs64 hv, ?_, ?_⟩
  · intro j imp f hj hf
    have hx : (extId j, externDef sc f) ∈ externDefs foreign m sc := by
      simp only [externDefs, List.mem_filterMap]
      exact ⟨(some f, j), mem_zipIdx_of_getElem? (by simp [importFns, hj, hf]), rfl⟩
    simp [hx]
  intro k fd hk
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hk
  rcases hk with hk | ⟨⟨g, i⟩, -, hk⟩ | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · simp at hk
  · simp at hk
  · simp at hk
  · simp at hk
  · simp at hk
  · simp [sqrtDef, sqrtFun] at hk
  · simp [resDefs] at hk
  · simp [externDefs, externDef, externFun] at hk
  · obtain ⟨k0, hk0, hdef⟩ := mapM_mem' hfuns _ hk
    cases hfd0 : (fdefsOf cap m al foreign sc)[k0]?.join with
    | none => simp [funDef, hfd0] at hdef
    | some fd0 =>
    simp [funDef, hfd0] at hdef
    obtain ⟨hid, rfl⟩ := hdef
    have : k0 = k := funId_inj hid
    subst this
    refine ⟨hk0, ?_⟩
    cases himp : m.imports[k0]? with
    | some imp =>
        rw [fdefsOf_import himp] at hfd0
        obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hfd0
        exact .inl ⟨imp, f, rfl, hf, rfl⟩
    | none =>
    rw [fdefsOf_func himp] at hfd0
    obtain ⟨f, hf, htr⟩ := Option.bind_eq_some_iff.mp hfd0
    refine .inr ⟨rfl, f, hf, htr, fun k' hk' => ?_⟩
    have hcall : k' ∈ callsOf cap m k0 al foreign sc := by
      unfold callsOf
      rw [fdefsOf_func himp, hf, Option.bind_some, htr]
      have hm : funId k' % 4 = 3 := by show (4 * k' + 3 : Nat) % 4 = 3; omega
      exact List.mem_filterMap.mpr ⟨funId k', hk', by rw [ite_eq_left hm, funId_div]⟩
    have hin := hclosed k0 hk0 k' hcall
    obtain ⟨d, hd, hfd⟩ := mapM_mem hfuns k' hin
    cases hfd' : (fdefsOf cap m al foreign sc)[k']?.join with
    | none => simp [funDef, hfd'] at hfd
    | some fd' =>
    simp [funDef, hfd'] at hfd
    subst hfd
    exact ⟨fd', by simp [hd]⟩
  · simp only [Prod.mk.injEq] at hk
    have e : (4 * k + 3 : Nat) = 16 := hk.1
    omega
  · simp at hk

/-- What the proof uses of a translation of a module that imports no function. -/
theorem translate_spec {m : Module} {cap : Nat} {al : Bool} {T : Translation}
    (h : translate cap m al = some T) :
    m.imports = [] ∧ m.memIs64 = false ∧
    ∀ k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      ∃ f, m.funcs[k]? = some f ∧ k ∈ T.funcs ∧
        trFunction cap (m.funcs.map signatureOf) m.globals.length f al = some fd ∧
        ∀ k', funId k' ∈ callees fd.fn_body →
          ∃ fd', (funId k', globdef.Gfun (fundef.Internal fd')) ∈ T.cprogram.prog_defs := by
  have himp : m.imports = [] := by
    simp [translate, Option.bind_eq_some_iff] at h
    exact violation_imports h.1
  obtain ⟨h64, -, hfuns⟩ := translate_foreign_spec h
  refine ⟨himp, h64, fun k fd hk => ?_⟩
  obtain ⟨hkf, ⟨imp, f, hi, -⟩ | ⟨-, f, hf, htr, hclosed⟩⟩ := hfuns k fd hk
  · simp [himp] at hi
  · simp only [himp, List.length_nil, Nat.sub_zero] at hf
    rw [sigsOf_nil himp] at htr
    exact ⟨f, hf, hkf, htr, hclosed⟩

theorem translate_nres {m : Module} {cap : Nat} {al : Bool} {foreign : List CFunction}
    {sc : Bool} {T : Translation} (h : translate cap m al foreign sc = some T) :
    T.nres = maxResults m T.funcs := by
  simp [translate, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, decl, -, -, gdefs, -, -, funs, -, rfl⟩ := h
  rfl

/-- Each function index of a translation has its definition in the program. -/
theorem translate_funcs {m : Module} {cap : Nat} {al : Bool} {foreign : List CFunction}
    {sc : Bool} {T : Translation} (h : translate cap m al foreign sc = some T) {k : Nat}
    (hk : k ∈ T.funcs) :
    ∃ fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs := by
  simp [translate, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, decl, -, -, gdefs, -, -, funs, hfuns, rfl⟩ := h
  obtain ⟨d, hd, hfd⟩ := mapM_mem hfuns k hk
  cases hfd' : (fdefsOf cap m al foreign sc)[k]?.join with
  | none => simp [funDef, hfd'] at hfd
  | some fd =>
  simp [funDef, hfd'] at hfd
  subst hfd
  exact ⟨fd, by simp [hd]⟩

theorem trFunction_sig {cap : Nat} {sigs : List (Option (List VT × List VT))} {G : Nat}
    {f : Function} {fd : function} {al : Bool} (h : trFunction cap sigs G f al = some fd) :
    ∃ ps rs, signatureOf f = some (ps, rs) ∧ type_of_function fd = funType ps rs ∧
      resultsOk rs = true ∧ f.results.length = rs.length := by
  obtain ⟨ps, ls, rs, body, nc, hps, -, hrs, hok, -, rfl⟩ := trFunction_spec h
  refine ⟨ps, rs, ?_, ?_, hok, (mapM_length hrs).symm⟩
  · unfold signatureOf
    rw [hps, hrs]
    simp [hok]
  · simp only [type_of_function, funType]
    rw [type_of_params_zipIdx]

theorem maxStep_le (m : Module) (acc k : Nat) : acc ≤ maxStep m acc k := by
  unfold maxStep
  split
  · exact Nat.le_refl _
  · split
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem foldl_maxStep_le (m : Module) : ∀ (ks : List Nat) (acc : Nat),
    acc ≤ ks.foldl (maxStep m) acc
  | [], _ => Nat.le_refl _
  | k :: ks, acc => Nat.le_trans (maxStep_le m acc k) (foldl_maxStep_le m ks _)

theorem le_maxResults (m : Module) {k : Nat} {f : Function} (hi : m.imports[k]? = none)
    (hf : m.funcs[k - m.imports.length]? = some f) (h2 : 2 ≤ f.results.length) :
    ∀ (ks : List Nat) (acc : Nat), k ∈ ks → f.results.length ≤ ks.foldl (maxStep m) acc
  | [], _, h => by simp at h
  | k' :: ks, acc, h => by
      rcases List.mem_cons.mp h with rfl | h
      · refine Nat.le_trans ?_ (foldl_maxStep_le m ks _)
        simp only [maxStep, hi, hf, ite_eq_left h2]
        exact Nat.le_max_right _ _
      · exact le_maxResults m hi hf h2 ks _ h

/-- Several results of a function of a translation fit in `nres` result globals that the
translation's `maxResults` bounds. -/
theorem resOk_of {E : Env} {m : Module} {k : Nat} {f : Function} {ks : List Nat} {rs : List VT}
    (hi : m.imports[k]? = none) (hf : m.funcs[k - m.imports.length]? = some f) (hk : k ∈ ks)
    (hnres : maxResults m ks ≤ E.nres) (hok : resultsOk rs = true)
    (hlen : f.results.length = rs.length) : ResOk E rs := by
  intro h2
  refine ⟨?_, ?_⟩
  · have := le_maxResults m hi hf (by omega) ks 0 hk
    unfold maxResults at hnres
    omega
  · unfold resultsOk at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with h | h
    · omega
    · exact h

section

variable {A : Archi} {X : ExtSem} {E : Env}

/-- Every function of a translated program whose imports are C functions of `foreign` simulates
its Talos function at every fuel, from a host environment whose functions reply as their bridges
do, when `X` realizes each C function and the global environment holds the program's functions
and the C functions of its imports. -/
theorem translate_foreign_correct {m : Module} {cap : Nat} {al : Bool}
    {foreign : List CFunction} {sc : Bool} {T : Translation}
    (h : translate cap m al foreign sc = some T) (hE : EnvOk E)
    (hG : E.globals.length = m.globals.length) (hcap : E.cap = cap)
    (hnres : T.nres ≤ E.nres)
    (hF : ∀ k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      ∃ b, Genv.find_symbol E.ge (funId k) = some b ∧
        Genv.find_funct_ptr E.ge b = some (.Internal fd))
    (hXf : ∀ j imp f, m.imports[j]? = some imp → importFn foreign imp = some f →
      ∃ b, Genv.find_symbol E.ge (extId j) = some b ∧
        Genv.find_funct_ptr E.ge b = some (externFun sc f))
    {R : CFunction → CRequest → trace → CReply → Prop}
    (hX : ∀ f ∈ foreign, X.Realizes f (R f)) :
    ∀ F k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      ∃ ps rs, ((sigsOf m foreign)[k]?).join = some (ps, rs) ∧
        type_of_function fd = funType ps rs ∧ ResOk E rs ∧
        RunSimFun A X E m (ForeignHost foreign R m) al F k ps rs fd := by
  obtain ⟨h64, -, hfuns⟩ := translate_foreign_spec h
  rw [translate_nres h] at hnres
  intro F
  induction F using Nat.strongRecOn with
  | _ F ih =>
      intro k fd hk
      obtain ⟨hkf, ⟨imp, f, himp, hfn, rfl⟩ | ⟨himp, f, hf, htr, hclosed⟩⟩ := hfuns k fd hk
      · obtain ⟨b, hsym, hptr⟩ := hXf k imp f himp hfn
        refine ⟨_, _, sigsOf_import himp hfn, ?_, fun h2 => absurd h2 (by decide),
          bridge_run_sim hE himp hfn (hX f (importFn_spec hfn).1) hsym hptr cap al F⟩
        simp only [type_of_function, bridge, type_of_params_zipIdx]
        rfl
      · obtain ⟨ps, rs, hsig, hty, hok, hlen⟩ := trFunction_sig htr
        have hres : ResOk E rs := resOk_of himp hf hkf hnres hok hlen
        refine ⟨ps, rs, sigsOf_func himp hf hsig, hty, hres, ?_⟩
        refine run_sim_fun (CallOk := fun k' => ∃ fd',
            (funId k', globdef.Gfun (fundef.Internal fd')) ∈ T.cprogram.prog_defs)
          hE himp hf hG.symm hcap.symm h64 htr hsig hres ?_ hclosed
        intro k' ⟨fd', hk'⟩ g hg c hc hca
        obtain ⟨ps', rs', hsig', hty', hres', hrun⟩ := ih g hg k' fd' hk'
        obtain ⟨b, hsym, hptr⟩ := hF k' fd' hk'
        exact ⟨ps', rs', b, fd', by rw [hc]; exact hsig', hsym, hptr, hty', hres',
          by rw [hca]; exact hrun⟩

/-- Every function of a translated program of a module that imports no function simulates its
Talos function at every fuel. -/
theorem translate_correct {m : Module} {cap : Nat} {al : Bool} {T : Translation}
    (h : translate cap m al = some T)
    (hE : EnvOk E) (hG : E.globals.length = m.globals.length) (hcap : E.cap = cap)
    (hnres : T.nres ≤ E.nres)
    (hF : ∀ k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      ∃ b, Genv.find_symbol E.ge (funId k) = some b ∧
        Genv.find_funct_ptr E.ge b = some (.Internal fd)) :
    ∀ F k fd, (funId k, globdef.Gfun (fundef.Internal fd)) ∈ T.cprogram.prog_defs →
      ∃ f ps rs, m.funcs[k]? = some f ∧ signatureOf f = some (ps, rs) ∧
        RunSimFun A X E m (fun _ => True) al F k ps rs fd := by
  obtain ⟨himp, -, hfuns⟩ := translate_spec h
  intro F k fd hk
  obtain ⟨f, hf, -⟩ := hfuns k fd hk
  obtain ⟨ps, rs, hsig, -, -, hrun⟩ := translate_foreign_correct (X := X) h hE hG hcap hnres hF
    (fun j imp f hj => by simp [himp] at hj) (R := fun _ _ _ _ => False)
    (fun f hf => by simp at hf) F k fd hk
  rw [sigsOf_nil himp, List.getElem?_map, hf] at hsig
  exact ⟨f, ps, rs, hf, by simpa using hsig, fun st args m' env _ =>
    hrun st args m' env fun j imp f' hj => by simp [himp] at hj⟩

end

end LeanExe.Native
