module

public import LeanExe.Native.Proof.Init

@[expose] public section

/-!
The theorems `p.inSubset` and `p.translation_funcs` of `verified_compile` from one part per
function.  `verified_compile` defines a module as `compileWith` of a program, so the kernel
compiles the module when it reduces a statement about it, and a statement about the whole
module holds the whole module in one check.  `inSubset_of_parts` derives `InSubset m` from the
module's shape, its memory, and each function's `functionViolation`.
`translate_funcs_of_parts` derives the list of functions of `translate cap m al`, with or without
the test of alignment, from the guards of `translate` on the memory and the globals and from each
function's `callInfo` with the same flag: the functions that its C function calls, or `none` when
it has no C function.  `verified_compile` states the part of each function in its own theorem, as
the encoding's theorems `func_ok_k` do, and proves it by `part_of_getElem?` from the function's
literal `p.code_k`, on which the kernel evaluates `functionViolation` and `callInfoOf`.
-/

namespace LeanExe.Native

open Wasm LClight

/-- The functions that the C function of `k` calls, or `none` when `k` has no C function. -/
def callInfo (cap : Nat) (m : Module) (k : Nat) (alignedAccess : Bool := false) :
    Option (List Nat) :=
  ((fdefsOf cap m alignedAccess)[k]?.join).map fun f =>
    (callees f.fn_body).filterMap fun id => if id % 4 = 3 then some (id / 4) else none

/-- The `callInfo` of each function of `m`.  Compiled code evaluates `callInfo cap m k` by
translating every function of `m` (`fdefsOf`) and reading the `k`-th, so the `callInfo` of each of
`n` functions in turn translates `n * n` functions, and this list translates `n`. -/
def callInfos (cap : Nat) (m : Module) (alignedAccess : Bool := false) : List (Option (List Nat)) :=
  (fdefsOf cap m alignedAccess).map fun f? => f?.map fun f =>
    (callees f.fn_body).filterMap fun id => if id % 4 = 3 then some (id / 4) else none

/-- `callInfo cap m k` of the function `f` at index `k` of `m`: the translation of `f` with the
signatures and globals of `m`.  The kernel evaluates it on the literal of `f` that
`verified_compile` states, where `callInfo` computes the module's function again. -/
def callInfoOf (cap : Nat) (m : Module) (f : Function) (alignedAccess : Bool := false) :
    Option (List Nat) :=
  (trFunction cap (sigsOf m) m.globals.length f alignedAccess).map fun g =>
    (callees g.fn_body).filterMap fun id => if id % 4 = 3 then some (id / 4) else none

theorem importFns_nil {m : Module} (h : m.imports = []) : importFns [] m = [] := by
  simp [importFns, h]

theorem fdefsOf_nil {cap : Nat} {m : Module} {al : Bool} (h : m.imports = []) :
    fdefsOf cap m al = m.funcs.map (trFunction cap (sigsOf m) m.globals.length · al) := by
  simp [fdefsOf, importFns_nil h]

/-- `callInfo` of function `k` of a module that imports no function, from the function. -/
theorem callInfo_of_getElem? {cap : Nat} {m : Module} {k : Nat} {f : Function} {al : Bool}
    {info : Option (List Nat)} (h : m.funcs[k]? = some f)
    (hf : m.imports = [] ∧ callInfoOf cap m f al = info) :
    callInfo cap m k al = info := by
  rw [← hf.2]
  simp [callInfo, callInfoOf, fdefsOf_nil hf.1, h]

/-- The claim of `p.native_part_k` from the function `f` at index `k` of `m`, a module that
imports no function. -/
theorem part_of_getElem? {cap : Nat} {m : Module} {k : Nat} {f : Function} {al : Bool}
    {info : Option (List Nat)} (h : m.funcs[k]? = some f)
    (hf : m.imports = [] ∧ functionViolation k f = none ∧ callInfoOf cap m f al = info) :
    functionViolation k m.funcs[k]! = none ∧ callInfo cap m k al = info := by
  rw [List.getElem!_eq_getElem?_getD, h, Option.getD_some]
  exact ⟨hf.2.1, callInfo_of_getElem? h ⟨hf.1, hf.2.2⟩⟩

theorem callInfos_getElem? (cap : Nat) (m : Module) (k : Nat) (al : Bool) :
    (callInfos cap m al)[k]?.join = callInfo cap m k al := by
  simp only [callInfos, callInfo, List.getElem?_map]
  cases (fdefsOf cap m al)[k]? <;> rfl

/-- `includedOf` from the `callInfo` of each function. -/
def includedFrom (infos : List (Option (List Nat))) : List Nat :=
  closeUnderCalls (fun k => (infos[k]?.join).getD []) (infos.length + 1)
    ((List.range infos.length).filter fun k => (infos[k]?.join).isSome)

/-- The guard of `translate` that the functions of `L` call only functions of `L`, from the
`callInfo` of each function. -/
def closedFrom (infos : List (Option (List Nat))) (L : List Nat) : Bool :=
  L.all fun k => ((infos[k]?.join).getD []).all (L.contains ·)

/-- The guard of `translate` on the memory. -/
def memoryOk (cap : Nat) (m : Module) : Bool :=
  match m.memory with
  | some decl => decide (decl.pagesMin.toNat ≤ cap ∧ cap ≤ 65535)
  | none => false

/-- `some (includedFrom infos)` when the guards of `translate` after its test of the subset hold,
and `none` otherwise, from `infos`, the `callInfo` of each function: the memory fits `cap`, every
global translates, and the included functions call only included functions.  From these guards,
`translate_funcs_of_parts` proves that `includedFrom infos` lists the translation's functions.
`translate` evaluates the same guards through `callsOf`, which translates every function again for
each function. -/
def funcsOfParts (cap : Nat) (m : Module) (infos : List (Option (List Nat))) : Option (List Nat) :=
  let L := includedFrom infos
  if memoryOk cap m && (m.globals.mapM globalDef).isSome && closedFrom infos L then some L else none

theorem inSubset_of_parts {m : Module} {n : Nat} (hs : shapeViolation m = none)
    (hm : memoryViolation m.memory = none) (hn : m.funcs.length = n)
    (hf : ∀ k < n, functionViolation k m.funcs[k]! = none) : InSubset m := by
  simp only [InSubset, violation, hs, hm, List.findSome?_eq_none_iff]
  rintro ⟨f, k⟩ hmem
  have hk : m.funcs[k]? = some f := List.mem_zipIdx_iff_getElem?.mp hmem
  have hlt : k < m.funcs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hf' : m.funcs[k]! = f := by rw [List.getElem!_eq_getElem?_getD, hk]; rfl
  rw [← hf']
  exact hf k (hn ▸ hlt)

theorem imports_of_inSubset {m : Module} (hv : InSubset m) : m.imports = [] := by
  unfold InSubset violation shapeViolation at hv
  cases hi : m.imports with
  | nil => rfl
  | cons imp _ => simp [hi] at hv

theorem callsOf_eq_callInfo (cap : Nat) (m : Module) (k : Nat) {al : Bool} :
    callsOf cap m k al = (callInfo cap m k al).getD [] := by
  unfold callsOf callInfo
  cases (fdefsOf cap m al)[k]?.join <;> rfl

theorem callInfo_isSome (cap : Nat) (m : Module) (k : Nat) {al : Bool} :
    (callInfo cap m k al).isSome = ((fdefsOf cap m al)[k]?.join).isSome := by
  unfold callInfo
  cases (fdefsOf cap m al)[k]?.join <;> rfl

theorem callInfo_of_parts {cap : Nat} {m : Module} {al : Bool} {infos : List (Option (List Nat))}
    (himp : m.imports = []) (hlen : m.funcs.length = infos.length)
    (h : ∀ k < infos.length, callInfo cap m k al = infos[k]?.join) (k : Nat) :
    callInfo cap m k al = infos[k]?.join := by
  by_cases hk : k < infos.length
  · exact h k hk
  · have h1 : (fdefsOf cap m al)[k]? = none :=
      List.getElem?_eq_none (by rw [fdefsOf_nil himp, List.length_map]; omega)
    have h2 : infos[k]? = none := List.getElem?_eq_none (by omega)
    simp [callInfo, h1, h2]

theorem callsOf_of_parts {cap : Nat} {m : Module} {al : Bool} {infos : List (Option (List Nat))}
    (himp : m.imports = []) (hlen : m.funcs.length = infos.length)
    (h : ∀ k < infos.length, callInfo cap m k al = infos[k]?.join) :
    (fun k => callsOf cap m k al) = fun k => (infos[k]?.join).getD [] := by
  funext k
  rw [callsOf_eq_callInfo, callInfo_of_parts himp hlen h]

theorem includedOf_of_parts {cap : Nat} {m : Module} {al : Bool}
    {infos : List (Option (List Nat))} (himp : m.imports = [])
    (hlen : m.funcs.length = infos.length)
    (h : ∀ k < infos.length, callInfo cap m k al = infos[k]?.join) :
    includedOf cap m al = includedFrom infos := by
  have hs : (fun k : Nat => ((fdefsOf cap m al)[k]?.join).isSome) =
      fun k : Nat => (infos[k]?.join).isSome := by
    funext k
    rw [← callInfo_isSome, callInfo_of_parts himp hlen h]
  have hfc : funcCount m = infos.length := by simp [funcCount, himp, hlen]
  unfold includedOf includedFrom
  rw [callsOf_of_parts himp hlen h, hs, hfc]

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) → (l.mapM f).isSome = true
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
      obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp
        (mapM_isSome (l := l) fun x hx => h x (by simp [hx]))
      simp [hb, hl]

theorem translate_funcs_of_parts {cap : Nat} {m : Module} {al : Bool}
    {infos : List (Option (List Nat))} {L : List Nat} {n : Nat} (hv : InSubset m)
    (hmem : memoryOk cap m = true) (hg : (m.globals.mapM globalDef).isSome = true)
    (hn : m.funcs.length = n) (hi : infos.length = n)
    (hparts : ∀ k < n, callInfo cap m k al = infos[k]?.join)
    (hL : includedFrom infos = L) (hc : closedFrom infos L = true) :
    (translate cap m al).map Translation.funcs = some L := by
  have himp : m.imports = [] := imports_of_inSubset hv
  have hlen : m.funcs.length = infos.length := hn.trans hi.symm
  have h : ∀ k < infos.length, callInfo cap m k al = infos[k]?.join :=
    fun k hk => hparts k (hi ▸ hk)
  have hinc : includedOf cap m al = L := (includedOf_of_parts himp hlen h).trans hL
  obtain ⟨decl, hdecl, hcap⟩ :
      ∃ decl, m.memory = some decl ∧ decl.pagesMin.toNat ≤ cap ∧ cap ≤ 65535 := by
    unfold memoryOk at hmem
    cases hd : m.memory with
    | none => rw [hd] at hmem; cases hmem
    | some decl => rw [hd] at hmem; exact ⟨decl, rfl, of_decide_eq_true hmem⟩
  obtain ⟨gdefs, hgdefs⟩ := Option.isSome_iff_exists.mp hg
  have hclosed : ∀ k ∈ L, ∀ j ∈ callsOf cap m k al, j ∈ L := by
    have hc' : (L.all fun k => (callsOf cap m k al).all (L.contains ·)) = true := by
      simp only [callsOf_eq_callInfo, callInfo_of_parts himp hlen h]
      exact hc
    simpa using hc'
  have hfuns : (L.mapM (funDef cap m · al)).isSome = true := by
    apply mapM_isSome
    intro k hk
    have hk' : k ∈ (List.range (funcCount m)).filter
        fun k => ((fdefsOf cap m al)[k]?.join).isSome := by
      rw [← hinc] at hk
      exact (closeUnderCalls_sublist _ _ _).subset hk
    have hsome := (List.mem_filter.mp hk').2
    unfold funDef
    cases hj : (fdefsOf cap m al)[k]?.join with
    | none => rw [hj] at hsome; cases hsome
    | some f => rfl
  obtain ⟨funs, hfuns'⟩ := Option.isSome_iff_exists.mp hfuns
  have hv' : violation m (fun imp => (importFn [] imp).isSome) = none := hv
  simp [translate, hv', hdecl, hcap, hgdefs, hinc, hfuns', importFns_nil himp]
  rw [guard, ite_eq_left hclosed]
  rfl

end LeanExe.Native
