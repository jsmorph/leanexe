module

public import LeanExe.Native.Proof.Run

@[expose] public section

/-!
The simulation of a call of an import that is a C function, `bridge_run_sim`: the bridge of
`Translate.lean` does what Talos's call of the import does, when the import's host function
replies as the bridge does (`BridgeHost`) and the external semantics `X` realizes the C function
(`ExtSem.Realizes`).

`BridgeHost f R hf` states the host function's reply to the core arguments `args` of a call from
the store `st`, in the order of the call's parameters.  When a buffer or a result word does not lie
in memory (`InBounds`), the call traps as an access outside memory.  Otherwise, when a word or a
length lies outside the range of its C type (`CFunction.converts`), the call returns errno 61.
Otherwise the call returns errno 0 after a reply `r` that `R` relates to the request of the call
(`requestOf`), and its memory holds each output of `r` at the address of its buffer and, for a word
result, the reply's word at the result word (`replyMem`).  In each case the call keeps the globals
and the caps of the store; the rest of the store, which holds the host's state, is free.
`ForeignHost foreign R m env` states it for the host function of each import of `m` that is a C
function of `foreign`.  `foreignHostEnv_spec` gives such an environment for every module from a
reply to each request.
-/

namespace LeanExe.Native

open Wasm LClight LeanExe.Wasi

/-! ## The bridge on Talos's store -/

def coreWord : Value → UInt64
  | .i64 n => n
  | _ => 0

def coreAddr : Value → Nat
  | .i32 n => n.toNat
  | _ => 0

/-- The address and length of each buffer of the call, from its core arguments `args`. -/
def windowsOf (call : Call) (args : List Value) : List (Nat × Nat) :=
  (bufferParams call).map fun i =>
    (coreAddr (args.getD i (.i32 0)), coreAddr (args.getD (i + 1) (.i32 0)))

/-- The address of each result word of the call. -/
def resultAddrs (call : Call) (args : List Value) : List Nat :=
  (resultParams call).map fun i => coreAddr (args.getD i (.i32 0))

/-- The request of the call from the core arguments `args` and the memory `wm`. -/
def requestOf (call : Call) (args : List Value) (wm : Wasm.Mem) : CRequest :=
  { words := (wordParams call).map fun i => coreWord (args.getD i (.i64 0))
    buffers := (windowsOf call args).map fun w => wm.readBytes w.1 w.2 }

/-- The buffers and result words of the call lie in a memory of `pages` pages. -/
def InBounds (call : Call) (args : List Value) (pages : Nat) : Prop :=
  (∀ w ∈ windowsOf call args, w.1 + w.2 ≤ pages * 65536) ∧
    ∀ a ∈ resultAddrs call args, a + 8 ≤ pages * 65536

instance (call : Call) (args : List Value) (pages : Nat) :
    Decidable (InBounds call args pages) := by
  unfold InBounds
  infer_instance

/-- `wm` with each output's bytes at its address, in order. -/
def writeOutputs (wm : Wasm.Mem) : List (Nat × List UInt8) → Wasm.Mem
  | [] => wm
  | (a, bytes) :: rest => writeOutputs (wm.writeBytes a bytes) rest

/-- The address of each output buffer with the reply's bytes for it. -/
def outputPairs (f : CFunction) (args : List Value) (r : CReply) : List (Nat × List UInt8) :=
  (outputsOf f.bufferOutputs ((windowsOf f.call args).map (·.1))).zip r.outputs

/-- The memory after a call that replied `r`. -/
def replyMem (f : CFunction) (args : List Value) (wm : Wasm.Mem) (r : CReply) : Wasm.Mem :=
  match f.result with
  | .word _ => (writeOutputs wm (outputPairs f args r)).write64
      (UInt32.ofNat ((resultAddrs f.call args).getD 0 0)) r.result
  | .ignored _ => writeOutputs wm (outputPairs f args r)

/-- `st'` has the memory `wm` and the globals and caps of `st`. -/
def HostKeeps {α : Type} (st st' : Store α) (wm : Wasm.Mem) : Prop :=
  st'.mem = wm ∧ st'.globals = st.globals ∧ st'.memoryCaps = st.memoryCaps

/-- The host function `hf` of an import whose C function is `f` replies as the bridge does. -/
structure BridgeHost {α : Type} (f : CFunction) (R : CRequest → trace → CReply → Prop)
    (hf : HostFn α) : Prop where
  outside : ∀ st args, AllHas (callParams f.call) args → ¬ InBounds f.call args st.mem.pages →
    ∃ st', hf.invoke st args = .Trap st' "out of bounds memory access" ∧ HostKeeps st st' st.mem
  range : ∀ st args, AllHas (callParams f.call) args → InBounds f.call args st.mem.pages →
    f.converts (requestOf f.call args st.mem) = false →
    ∃ st', hf.invoke st args = .Return [.i32 61] st' ∧ HostKeeps st st' st.mem
  reply : ∀ st args, AllHas (callParams f.call) args → InBounds f.call args st.mem.pages →
    f.converts (requestOf f.call args st.mem) = true →
    ∃ t r st', R (requestOf f.call args st.mem) t r ∧ hf.invoke st args = .Return [.i32 0] st' ∧
      HostKeeps st st' (replyMem f args st.mem r)

/-- The host function of each import of `m` that is a C function of `foreign` replies as its
bridge does, with the replies of `R`. -/
def ForeignHost (foreign : List CFunction) (R : CFunction → CRequest → trace → CReply → Prop)
    (m : Module) {α : Type} (env : HostEnv α) : Prop :=
  ∀ (j : Nat) (imp : ImportDecl) (f : CFunction), m.imports[j]? = some imp →
    importFn foreign imp = some f → ∃ hf, env.funcs[j]? = some hf ∧ BridgeHost f (R f) hf

/-! ## A host environment that meets `ForeignHost` -/

/-- A host function of the import `imp` that replies as the bridge of `f` does, with the reply
`reply req` to each request. -/
def bridgeHostFn {α : Type} (imp : ImportDecl) (f : CFunction) (reply : CRequest → CReply) :
    HostFn α where
  params := imp.params
  results := imp.results
  invoke st args :=
    if InBounds f.call args st.mem.pages then
      if f.converts (requestOf f.call args st.mem) then
        .Return [.i32 0]
          { st with mem := replyMem f args st.mem (reply (requestOf f.call args st.mem)) }
      else .Return [.i32 61] st
    else .Trap st "out of bounds memory access"

theorem bridgeHostFn_spec {α : Type} {imp : ImportDecl} {f : CFunction}
    {R : CRequest → trace → CReply → Prop} {reply : CRequest → CReply}
    (h : ∀ req, R req E0 (reply req)) : BridgeHost f R (bridgeHostFn (α := α) imp f reply) where
  outside st args _ hb := ⟨st, by simp [bridgeHostFn, hb], rfl, rfl, rfl⟩
  range st args _ hb hc := ⟨st, by simp [bridgeHostFn, hb, hc], rfl, rfl, rfl⟩
  reply st args _ hb hc := ⟨E0, reply (requestOf f.call args st.mem),
    { st with mem := replyMem f args st.mem (reply (requestOf f.call args st.mem)) }, h _,
    by simp [bridgeHostFn, hb, hc], rfl, rfl, rfl⟩

theorem importFn_spec {foreign : List CFunction} {imp : ImportDecl} {f : CFunction}
    (h : importFn foreign imp = some f) :
    f ∈ foreign ∧ f.bridgeable = true ∧
      imp.params.mapM VT.ofValueType = some (callParams f.call) ∧ imp.results.length = 1 := by
  simp only [importFn, bind, Option.bind_eq_some_iff] at h
  obtain ⟨f', hfind, hif⟩ := h
  split at hif
  · rename_i hc
    cases hif
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨List.mem_of_find?_eq_some hfind, hc.1.1, hc.1.2, by
      simpa using List.length_eq_of_beq hc.2⟩
  · cases hif

/-- A host function of an import that is not a C function: every call traps. -/
def trapHostFn {α : Type} (imp : ImportDecl) : HostFn α where
  params := imp.params
  results := imp.results
  invoke st _ := .Trap st "unreachable"

/-- The host environment whose function of each import of `m` that is a C function of `foreign`
replies as its bridge does, with the replies `reply f`; another import traps. -/
def foreignHostEnv {α : Type} (foreign : List CFunction) (reply : CFunction → CRequest → CReply)
    (m : Module) : HostEnv α where
  funcs := m.imports.map fun imp =>
    match importFn foreign imp with
    | some f => bridgeHostFn imp f (reply f)
    | none => trapHostFn imp

theorem foreignHostEnv_spec {α : Type} {foreign : List CFunction}
    {R : CFunction → CRequest → trace → CReply → Prop} {reply : CFunction → CRequest → CReply}
    (h : ∀ f ∈ foreign, ∀ req, R f req E0 (reply f req)) (m : Module) :
    ForeignHost foreign R m (foreignHostEnv (α := α) foreign reply m) := by
  intro j imp f hj hf
  refine ⟨bridgeHostFn imp f (reply f), by simp [foreignHostEnv, hj, hf], ?_⟩
  exact bridgeHostFn_spec (h f (importFn_spec hf).1)

/-! ## The parameters of a flat call -/

theorem mem_argStarts : ∀ {ps : List Param} {n : Nat} {p : Param} {s : Nat},
    (p, s) ∈ ps.zip (argStarts ps n) →
    n ≤ s ∧ ∀ q < (coreTypes p).length, (ps.flatMap coreTypes)[s - n + q]? = (coreTypes p)[q]?
  | [], _, _, _, h => by simp [argStarts] at h
  | p0 :: ps, n, p, s, h => by
      simp only [argStarts, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · refine ⟨Nat.le_refl _, fun q hq => ?_⟩
        simp only [List.flatMap_cons, Nat.sub_self, Nat.zero_add]
        rw [List.getElem?_append_left hq]
      · obtain ⟨hle, hget⟩ := mem_argStarts h
        refine ⟨by omega, fun q hq => ?_⟩
        simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by omega),
          show s - n + q - (coreTypes p0).length = s - (n + (coreTypes p0).length) + q by omega]
        exact hget q hq

theorem mem_startsOf {sel : Param → Bool} {call : Call} {i : Nat} (h : i ∈ startsOf sel call) :
    ∃ p, sel p = true ∧
      ∀ q < (coreTypes p).length, (callParams call)[i + q]? = (coreTypes p)[q]? := by
  simp only [startsOf, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨p, s⟩, ⟨hmem, hsel⟩, rfl⟩ := h
  obtain ⟨-, hget⟩ := mem_argStarts hmem
  exact ⟨p, hsel, fun q hq => by simpa [callParams] using hget q hq⟩

theorem startsOf_length (sel : Param → Bool) (call : Call) :
    (startsOf sel call).length = (call.params.filter sel).length := by
  unfold startsOf
  rw [List.length_map]
  generalize 0 = n
  induction call.params generalizing n with
  | nil => rfl
  | cons p ps ih =>
      simp only [argStarts, List.zip_cons_cons, List.filter_cons]
      split <;> simp [ih]

theorem bufferParams_types {call : Call} {i : Nat} (h : i ∈ bufferParams call) :
    (callParams call)[i]? = some .i32 ∧ (callParams call)[i + 1]? = some .i32 := by
  obtain ⟨p, hp, hget⟩ := mem_startsOf h
  have hc : coreTypes p = [.i32, .i32] := by cases p <;> simp_all [isBuffer, coreTypes]
  rw [hc] at hget
  exact ⟨by simpa using hget 0 (by simp), hget 1 (by simp)⟩

theorem wordParams_types {call : Call} {i : Nat} (h : i ∈ wordParams call) :
    (callParams call)[i]? = some .i64 := by
  obtain ⟨p, hp, hget⟩ := mem_startsOf h
  have hc : p = .word64 := by simpa using hp
  subst hc
  simpa [coreTypes] using hget 0 (by simp [coreTypes])

theorem resultParams_types {call : Call} {i : Nat} (h : i ∈ resultParams call) :
    (callParams call)[i]? = some .i32 := by
  obtain ⟨p, hp, hget⟩ := mem_startsOf h
  have hc : p = .result64 := by simpa using hp
  subst hc
  simpa [coreTypes] using hget 0 (by simp [coreTypes])

theorem bufferOutputs_length (f : CFunction) :
    f.bufferOutputs.length = (bufferParams f.call).length := by
  unfold CFunction.bufferOutputs bufferParams
  rw [startsOf_length]
  induction f.call.params with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [List.filter_cons, isBuffer, ih]

theorem AllHas.i32_at {ps : List VT} {vs : List Value} (h : AllHas ps vs) {i : Nat}
    (hi : ps[i]? = some .i32) : ∃ a, vs[i]? = some (.i32 a) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨v, hv, ht⟩ := h.get i hlt
  rw [heq] at ht
  obtain ⟨a, rfl⟩ := has_i32 ht
  exact ⟨a, hv⟩

theorem AllHas.i64_at {ps : List VT} {vs : List Value} (h : AllHas ps vs) {i : Nat}
    (hi : ps[i]? = some .i64) : ∃ w, vs[i]? = some (.i64 w) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨v, hv, ht⟩ := h.get i hlt
  rw [heq] at ht
  obtain ⟨w, rfl⟩ := has_i64 ht
  exact ⟨w, hv⟩

theorem AllHas.length_eq : ∀ {ps : List VT} {vs : List Value}, AllHas ps vs →
    vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [AllHas.length_eq h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem getD_of_getElem? {α : Type} {l : List α} {i : Nat} {x d : α} (h : l[i]? = some x) :
    l.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem bridgeable_spec {f : CFunction} (h : f.bridgeable = true) :
    (∀ p ∈ f.params, p.inCall f.call = true) ∧
      ∀ ty, f.result = .word ty → (resultParams f.call).length = 1 := by
  simp only [CFunction.bridgeable, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hin⟩, hres⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨hin, fun ty hr => ?_⟩
  rw [hr] at hres
  simpa using hres

/-! ## Words, conversions, and the arguments of the C function -/

theorem ofNat_add64 {a b : Nat} (h : a + b < 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, toNat_ofNat64 (by omega), toNat_ofNat64 (by omega), toNat_ofNat64 h]
  omega

theorem ofNat_lt64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toNat_ofNat64 ha, toNat_ofNat64 hb]

theorem CParam.arg_isSome (b : block) (req : CRequest) (addrs : List Nat) (p : CParam) :
    (CParam.arg b req addrs p).isSome = p.converts req := by
  cases p <;> rfl

theorem args_of_converts {b : block} {req : CRequest} {addrs : List Nat} :
    ∀ {ps : List CParam}, ps.all (CParam.converts req) = true →
      ∃ vs, ps.mapM (CParam.arg b req addrs) = some vs
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((CParam.arg_isSome b req addrs p).trans h.1)
      obtain ⟨vs, hvs⟩ := args_of_converts (b := b) (addrs := addrs) (ps := ps) h.2
      exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs]⟩

theorem requestOf_word {call : Call} {args : List Value} {wm : Wasm.Mem} {i : Nat}
    (hi : i < (wordParams call).length) :
    (requestOf call args wm).words.getD i 0 =
      coreWord (args.getD ((wordParams call)[i]) (.i64 0)) := by
  simp [requestOf, List.getD_eq_getElem?_getD, hi]

theorem requestOf_length {call : Call} {args : List Value} {wm : Wasm.Mem} {i : Nat}
    (hi : i < (bufferParams call).length) :
    ((requestOf call args wm).buffers.getD i []).length =
      coreAddr (args.getD ((bufferParams call)[i] + 1) (.i32 0)) := by
  simp [requestOf, windowsOf, List.getD_eq_getElem?_getD, hi, Wasm.Mem.readBytes]

section

variable {A : Archi} {ge : genv} {le : temp_env} {m : mem}

theorem cast_long_int (x : UInt64) :
    sem_cast A (.Vlong x) tulong tint m = some (.Vint (UInt32.ofNat (x.toNat % 2 ^ 32))) := by
  rw [← cast_long_uint A m x]
  rcases A with ⟨_ | _, _, _, _, _⟩ <;> rfl

theorem cast_lll (x : UInt64) : sem_cast A (.Vlong x) tlong tlong m = some (.Vlong x) := by
  rcases A with ⟨_ | _, _, _, _, _⟩ <;> rfl

theorem cast_uint_slong (x : UInt32) :
    sem_cast A (.Vint x) tuint tlong m = some (.Vlong (UInt64.ofNat x.toNat)) := by
  rw [← cast_uint_long A m x]
  rcases A with ⟨_ | _, _, _, _, _⟩ <;> rfl

theorem cast_int_to_ulong (si : signedness) (x : UInt32) :
    sem_cast A (.Vint x) (.Tint .I32 si noattr) tulong m = some (.Vlong (cast_int_long si x)) := by
  rcases A with ⟨_ | _, _, _, _, _⟩ <;> rfl

theorem cast_ptr_ptr (b : block) (k : UInt64) (t1 t2 : type) :
    sem_cast A (.Vptr b k) (.Tpointer t1 noattr) (.Tpointer t2 noattr) m = some (.Vptr b k) := by
  rcases A with ⟨_ | _, _, _, _, _⟩ <;> rfl

/-- The address parameter `i`, an `i32` argument, as an `unsigned long long`. -/
theorem eval_wideArg {args : List Value}
    (hle : ∀ i v, args[i]? = some v → le[localId i]? = some (cval v)) {i : Nat} {a : UInt32}
    (ha : args[i]? = some (.i32 a)) :
    eval_expr A ge empty_env le m (wideArg i) (.Vlong (UInt64.ofNat a.toNat)) :=
  .eval_Ecast _ _ _ _ (.eval_Etempvar _ _ _ (hle i _ ha)) (cast_uint_long A m a)

theorem eval_beyondLim {a n : expr} {x y p : Nat}
    (ha : eval_expr A ge empty_env le m a (.Vlong (UInt64.ofNat x))) (hta : typeof a = tulong)
    (hn : eval_expr A ge empty_env le m n (.Vlong (UInt64.ofNat y))) (htn : typeof n = tulong)
    (hl : le[limId]? = some (limVal p)) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hp : p ≤ 65535) :
    eval_expr A ge empty_env le m (beyondLim a n)
      (.Vint (if decide (p * 65536 < x + y) then 1 else 0)) := by
  refine .eval_Ebinop _ _ _ _ _ _ _
    (.eval_Ebinop _ _ _ _ _ _ (.Vlong (UInt64.ofNat x + UInt64.ofNat y)) ha hn ?_)
    (.eval_Etempvar _ _ _ hl) ?_
  · rw [hta, htn]
    exact sem_add_ll A m _ _
  · show sem_binary_operation A .Ogt _ tulong _ tulong m = _
    rw [ofNat_add64 (by omega), limVal, sem_gt_ll A m]
    simp only [ofNat_lt64 (show p * 65536 < 2 ^ 64 by omega) (show x + y < 2 ^ 64 by omega),
      decide_eq_true_eq]

theorem eval_outOfRange {ty : CType} {v e : expr} (h : outOfRange ty v = some e) {w : UInt64}
    (hv : eval_expr A ge empty_env le m v (.Vlong w)) (ht : typeof v = tulong) :
    eval_expr A ge empty_env le m e (.Vint (if !(ty.ofWord w).isSome then 1 else 0)) ∧
      typeof e = tint := by
  have c1 : (UInt64.ofNat 0x80000000 : UInt64).toNat = 0x80000000 := rfl
  have c2 : (UInt64.ofNat 0xFFFFFFFF : UInt64).toNat = 0xFFFFFFFF := rfl
  have c3 : (0x100000000 : UInt64).toNat = 0x100000000 := rfl
  have c4 : (0x80000000 : UInt64).toNat = 0x80000000 := rfl
  have hw := w.toNat_lt
  cases ty <;> simp only [outOfRange, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · refine ⟨.eval_Ebinop _ _ _ _ _ _ _
      (.eval_Ebinop _ _ _ _ _ _ (.Vlong (w + UInt64.ofNat 0x80000000)) hv
        (.eval_Econst_long _ _) ?_) (.eval_Econst_long _ _) ?_, rfl⟩
    · rw [ht]; exact sem_add_ll A m _ _
    · show sem_binary_operation A .Ogt _ tulong _ tulong m = _
      rw [sem_gt_ll A m]
      have key : UInt64.ofNat 0xFFFFFFFF < w + UInt64.ofNat 0x80000000 ↔
          ¬ w + 0x80000000 < 0x100000000 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add,
          c1, c2, c3, c4]
        omega
      by_cases hc : w + 0x80000000 < 0x100000000
      · have h1 : ¬ UInt64.ofNat 0xFFFFFFFF < w + UInt64.ofNat 0x80000000 := by
          rw [key]; exact not_not.mpr hc
        have h2 : (CType.int.ofWord w).isSome = true := by simp [CType.ofWord, hc]
        rw [ite_eq_right h1, h2]; rfl
      · have h2 : (CType.int.ofWord w).isSome = false := by simp [CType.ofWord, hc]
        rw [ite_eq_left (key.mpr hc), h2]; rfl
  · refine ⟨.eval_Ebinop _ _ _ _ _ _ _ hv (.eval_Econst_long _ _) ?_, rfl⟩
    rw [ht]
    show sem_binary_operation A .Ogt _ tulong _ tulong m = _
    rw [sem_gt_ll A m]
    have key : UInt64.ofNat 0xFFFFFFFF < w ↔ ¬ w < 0x100000000 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, c2, c3]
      omega
    by_cases hc : w < 0x100000000
    · have h1 : ¬ UInt64.ofNat 0xFFFFFFFF < w := by rw [key]; exact not_not.mpr hc
      have h2 : (CType.uint.ofWord w).isSome = true := by simp [CType.ofWord, hc]
      rw [ite_eq_right h1, h2]; rfl
    · have h2 : (CType.uint.ofWord w).isSome = false := by simp [CType.ofWord, hc]
      rw [ite_eq_left (key.mpr hc), h2]; rfl

theorem rangeCond_none {call : Call} {p : CParam} (h : CParam.rangeCond call p = none)
    (req : CRequest) : p.converts req = true := by
  cases p with
  | word ty i =>
      cases ty <;> simp_all [CParam.rangeCond, outOfRange, CParam.converts, CType.ofWord]
  | length ty i =>
      cases ty <;> simp_all [CParam.rangeCond, outOfRange, CParam.converts, CType.ofWord]
  | address _ _ => rfl

end

/-! ## Conditions -/

section

variable {A : Archi} {ge : genv} {le : temp_env} {m : mem}

theorem sem_or_int (x y : UInt32) :
    sem_binary_operation A .Oor (.Vint x) tint (.Vint y) tint m = some (.Vint (x ||| y)) := by
  rcases A with ⟨_ | _, _, _, _, _⟩
  all_goals
    rw [← LClight.Int.or_eq]; rfl

theorem or_bits (b c : Bool) :
    ((if b then 1 else 0 : UInt32) ||| (if c then 1 else 0)) = if b || c then 1 else 0 := by
  cases b <;> cases c <;> decide

theorem orAll_eq_none {cs : List expr} (h : orAll cs = none) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons _ _ => simp [orAll] at h

/-- The disjunction of conditions that evaluate to 0 or 1 evaluates to 1 when one of them does. -/
theorem eval_orAll : ∀ (cs : List (expr × Bool)),
    (∀ p ∈ cs, eval_expr A ge empty_env le m p.1 (.Vint (if p.2 then 1 else 0)) ∧
      typeof p.1 = tint) →
    ∀ e, orAll (cs.map (·.1)) = some e →
      eval_expr A ge empty_env le m e (.Vint (if cs.any (·.2) then 1 else 0)) ∧ typeof e = tint
  | [], _, e, h => by simp [orAll] at h
  | (c, b) :: cs, hcs, e, h => by
      obtain ⟨hc, ht⟩ := hcs (c, b) (by simp)
      simp only [List.map_cons, orAll, Option.some.injEq] at h
      cases ho : orAll (cs.map (·.1)) with
      | none =>
          rw [ho] at h
          subst h
          have : cs = [] := by
            have := orAll_eq_none ho
            simpa using this
          subst this
          simpa using ⟨hc, ht⟩
      | some r =>
          rw [ho] at h
          subst h
          obtain ⟨hr, htr⟩ := eval_orAll cs (fun p hp => hcs p (by simp [hp])) r ho
          refine ⟨.eval_Ebinop _ _ _ _ _ _ _ hc hr ?_, rfl⟩
          rw [ht, htr, sem_or_int, or_bits]
          rfl

theorem exec_ifAnyThen_false {X : ExtSem} (cs : List (expr × Bool))
    (hcs : ∀ p ∈ cs, eval_expr A ge empty_env le m p.1 (.Vint (if p.2 then 1 else 0)) ∧
      typeof p.1 = tint)
    (hf : cs.any (·.2) = false) (s : statement) {rest : statement} {t : trace} {le' : temp_env}
    {m' : mem} {out : outcome} (hr : exec_stmt A X ge empty_env le m rest t le' m' out) :
    exec_stmt A X ge empty_env le m (ifAnyThen (cs.map (·.1)) s rest) t le' m' out := by
  unfold ifAnyThen
  cases ho : orAll (cs.map (·.1)) with
  | none => exact hr
  | some e =>
      obtain ⟨he, hte⟩ := eval_orAll cs hcs e ho
      rw [hf] at he
      have hif : exec_stmt A X ge empty_env le m (.Sifthenelse e s .Sskip) E0 le m .Out_normal := by
        refine .exec_Sifthenelse _ _ _ _ _ _ _ false _ _ _ _ he ?_ (.exec_Sskip _ _ _)
        rw [hte]
        simpa using bool_int A m 0
      exact .exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hif hr

theorem exec_ifAnyThen_true {X : ExtSem} (cs : List (expr × Bool))
    (hcs : ∀ p ∈ cs, eval_expr A ge empty_env le m p.1 (.Vint (if p.2 then 1 else 0)) ∧
      typeof p.1 = tint)
    (ht : cs.any (·.2) = true) {s rest : statement} {t : trace} {le' : temp_env} {m' : mem}
    {out : outcome} (hs : exec_stmt A X ge empty_env le m s t le' m' out)
    (hout : out ≠ .Out_normal) :
    exec_stmt A X ge empty_env le m (ifAnyThen (cs.map (·.1)) s rest) t le' m' out := by
  unfold ifAnyThen
  cases ho : orAll (cs.map (·.1)) with
  | none =>
      have := orAll_eq_none ho
      simp only [List.map_eq_nil_iff] at this
      subst this
      simp at ht
  | some e =>
      obtain ⟨he, hte⟩ := eval_orAll cs hcs e ho
      rw [ht] at he
      have hif : exec_stmt A X ge empty_env le m (.Sifthenelse e s .Sskip) t le' m' out := by
        refine .exec_Sifthenelse _ _ _ _ _ _ _ true _ _ _ _ he ?_ hs
        rw [hte]
        simpa using bool_int A m 1
      exact .exec_Sseq_2 _ _ _ _ _ _ _ _ _ hif hout

end

/-! ## Memory -/

theorem contents_fillAt (m : mem) (b : block) (a : Nat) (bytes : List UInt8) (i : Nat) :
    ZMap.get (i : _root_.Int) (Mem.contents_of (fillAt m b a bytes) b) =
      if a ≤ i ∧ i < a + bytes.length then .Byte (bytes.getD (i - a) 0)
      else ZMap.get (i : _root_.Int) (Mem.contents_of m b) := by
  have hc : Mem.contents_of (fillAt m b a bytes) b =
      Mem.setN (bytes.map .Byte) a (Mem.contents_of m b) := by
    simp [Mem.contents_of, fillAt, Std.TreeMap.getD_insert_self]
  rw [hc]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
    have := Mem.setN_at (bytes.map memval.Byte) (a : _root_.Int) (Mem.contents_of m b) j
      (by simp; omega)
    push_cast
    rw [this, List.getElem_map, List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · by_cases hlt : i < a
    · exact Mem.setN_outside _ _ _ _ (by omega)
    · exact Mem.setN_above _ _ _ _ (by simp; omega)

theorem SameExcept.fillAt (m : mem) (b : block) (a : Nat) (bytes : List UInt8) :
    Mem.SameExcept b m (fillAt m b a bytes) := by
  refine ⟨rfl, fun b' hb => ?_⟩
  have : compare b b' ≠ .eq := fun e => hb (Nat.compare_eq_eq.mp e).symm
  simp [Mem.contents_of, LeanExe.Native.fillAt, Std.TreeMap.getD_insert, this]

theorem SameExcept.fillOutputs (b : block) : ∀ (m : mem) (ps : List (Nat × List UInt8)),
    Mem.SameExcept b m (fillOutputs m b ps)
  | m, [] => Mem.SameExcept.refl b m
  | m, (a, bytes) :: ps => (SameExcept.fillAt m b a bytes).trans (SameExcept.fillOutputs b _ ps)

theorem MemRel.fillAt {A : Archi} {E : Env} {wm : Wasm.Mem} {caps : List Nat} {m : mem}
    (hE : EnvOk E) (h : MemRel A E wm caps m) (a : Nat) (bytes : List UInt8) :
    MemRel A E (wm.writeBytes a bytes) caps (LeanExe.Native.fillAt m E.mem a bytes) :=
  h.of_contents hE (SameExcept.fillAt m E.mem a bytes) rfl fun i hi => by
    rw [contents_fillAt, writeBytes_bytes]
    split_ifs
    · rfl
    · exact h.bytes i hi

theorem MemRel.fillOutputs {A : Archi} {E : Env} {caps : List Nat} (hE : EnvOk E) :
    ∀ {wm : Wasm.Mem} {m : mem} (ps : List (Nat × List UInt8)), MemRel A E wm caps m →
      MemRel A E (writeOutputs wm ps) caps (LeanExe.Native.fillOutputs m E.mem ps)
  | _, _, [], h => h
  | _, _, (a, bytes) :: ps, h => MemRel.fillOutputs hE ps (h.fillAt hE a bytes)

/-- `lx_mem` holds the request's buffers at their addresses. -/
theorem layout_of {A : Archi} {E : Env} (hE : EnvOk E) {f : CFunction} {args : List Value}
    {wm : Wasm.Mem} {caps : List Nat} {m : mem} (h : MemRel A E wm caps m)
    (hin : InBounds f.call args wm.pages) :
    Layout f E.mem (requestOf f.call args wm) ((windowsOf f.call args).map (·.1)) m where
  words := by
    simp [requestOf, wordParams, startsOf_length, List.count_eq_length_filter]
  buffers := by simp [requestOf, windowsOf, bufferOutputs_length]
  naddrs := by simp [requestOf]
  holds := by
    intro i output bytes a _ hb ha
    simp only [requestOf, List.getElem?_map] at hb ha
    cases hw : (windowsOf f.call args)[i]? with
    | none => rw [hw] at hb; cases hb
    | some w =>
        rw [hw] at hb ha
        simp only [Option.map_some, Option.some.injEq] at hb ha
        subst hb ha
        have hwin := hin.1 w (List.mem_of_getElem? hw)
        have hcap := h.le_cap
        have hc := hE.cap
        have hlen : (wm.readBytes w.1 w.2).length = w.2 := by simp [Wasm.Mem.readBytes]
        refine ⟨by rw [hlen]; omega, ?_, ?_⟩
        · rw [hlen, Mem.getN_map]
          simp only [Wasm.Mem.readBytes, List.map_map]
          apply List.map_congr_left
          intro j hj
          simp only [List.mem_range] at hj
          simp only [Function.comp]
          have := h.bytes (w.1 + j) (by omega)
          push_cast at this
          exact this
        · intro ofs h1 h2
          rw [hlen] at h2
          obtain ⟨k, rfl⟩ : ∃ k : Nat, ofs = (k : _root_.Int) := ⟨ofs.toNat, by omega⟩
          have hp := h.perm k (by omega)
          split
          · exact hp
          · exact Mem.perm_readable hp

/-! ## The bridge in Clight -/

section

variable {A : Archi} {X : ExtSem} {E : Env} {sc : Bool}

theorem bridge_entry (cap : Nat) (sc : Bool) (j : Nat) (f : CFunction) (vs : List val) (m : mem)
    (hlen : vs.length = (callParams f.call).length) :
    ∃ le, function_entry2 (bridge cap sc j f) vs m empty_env le m ∧
      ∀ i, i < vs.length → le[localId i]? = vs[i]? := by
  obtain ⟨le1, hbind, hget, -⟩ := bind_params (callParams f.call) 0 vs
    (create_undef_temps (bridge cap sc j f).fn_temps) hlen
  refine ⟨le1, .intro le1 rfl ?_ ?_ hbind, fun i hi => by simpa using hget i (by omega)⟩
  · show (var_names ((callParams f.call).zipIdx.map fun x => (localId x.2, x.1.ty))).Nodup
    rw [var_names_params]
    exact List.Pairwise.map localId (fun a b hab e => hab (localId_inj e)) List.nodup_range'
  · intro x hx y hy hxy
    change x ∈ var_names ((callParams f.call).zipIdx.map fun x => (localId x.2, x.1.ty)) at hx
    rw [var_names_params] at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    have hne : y = wordId ∨ y = raddrId ∨ y = limId ∨ y = callId 0 := by
      cases hr : f.result <;>
        simp only [bridge, hr, var_names, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hy <;> tauto
    rcases hne with rfl | rfl | rfl | rfl
    · exact slotId_ne_localId _ _ i hxy.symm
    · exact slotId_ne_localId _ _ i hxy.symm
    · exact localId_ne_limId i hxy
    · exact callId_ne_localId _ i hxy.symm

/-- The value of each argument of the C function, before its cast to the parameter's type. -/
theorem eval_argExpr (hE : EnvOk E) {cap : Nat} {le : temp_env} {m : mem} {f : CFunction}
    {args : List Value} {wm : Wasm.Mem} (hall : AllHas (callParams f.call) args)
    (hle : ∀ i v, args[i]? = some v → le[localId i]? = some (cval v)) {p : CParam}
    (hp : p.inCall f.call = true) {v : val}
    (hv : CParam.arg E.mem (requestOf f.call args wm) ((windowsOf f.call args).map (·.1)) p =
      some v) :
    ∃ v0, eval_expr A E.ge empty_env le m (CParam.argExpr cap f.call p) v0 ∧
      sem_cast A v0 (typeof (CParam.argExpr cap f.call p)) (p.ctype sc) m = some v := by
  cases p with
  | word ty i =>
      simp only [CParam.inCall, decide_eq_true_eq] at hp
      have hmem : (wordParams f.call)[i] ∈ wordParams f.call := List.getElem_mem hp
      obtain ⟨w, hw⟩ := hall.i64_at (wordParams_types hmem)
      have hl := hle _ _ hw
      simp only [CParam.arg, requestOf_word hp, getD_of_getElem? hw, coreWord] at hv
      have hget : (wordParams f.call).getD i 0 = (wordParams f.call)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
      have hte : eval_expr A E.ge empty_env le m
          (.Etempvar (localId ((wordParams f.call).getD i 0)) tulong) (.Vlong w) := by
        rw [hget]; exact .eval_Etempvar _ _ _ hl
      cases ty <;> simp only [CType.ofWord] at hv
      · split at hv
        · cases hv
          exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_long_int w), cast_i32 A m _⟩
        · cases hv
      · split at hv
        · cases hv
          exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_long_uint A m w), cast_i32 A m _⟩
        · cases hv
      all_goals cases hv
      all_goals first
        | exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_ulong_long A m w), cast_lll w⟩
        | exact ⟨_, hte, cast_ll A m w⟩
  | length ty i =>
      simp only [CParam.inCall, decide_eq_true_eq] at hp
      have hmem : (bufferParams f.call)[i] ∈ bufferParams f.call := List.getElem_mem hp
      obtain ⟨n, hn⟩ := hall.i32_at (bufferParams_types hmem).2
      have hl := hle _ _ hn
      simp only [CParam.arg, requestOf_length hp, getD_of_getElem? hn, coreAddr] at hv
      have hget : (bufferParams f.call).getD i 0 = (bufferParams f.call)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
      have hte : eval_expr A E.ge empty_env le m
          (.Etempvar (localId ((bufferParams f.call).getD i 0 + 1)) tuint) (.Vint n) := by
        rw [hget]; exact .eval_Etempvar _ _ _ hl
      have hn32 : n.toNat < 2 ^ 32 := n.toNat_lt
      have hof : (UInt64.ofNat n.toNat).toNat = n.toNat := toNat_ofNat64 (by omega)
      have hback : UInt32.ofNat ((UInt64.ofNat n.toNat).toNat % 2 ^ 32) = n := by
        rw [hof, Nat.mod_eq_of_lt hn32, UInt32.ofNat_toNat]
      cases ty <;> simp only [CType.ofWord] at hv
      · split at hv
        · cases hv
          rw [hback]
          exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_i32 A m _), cast_i32 A m _⟩
        · cases hv
      · split at hv
        · cases hv
          rw [hback]
          exact ⟨_, hte, cast_i32 A m _⟩
        · cases hv
      all_goals cases hv
      all_goals first
        | exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_uint_slong n), cast_lll _⟩
        | exact ⟨_, .eval_Ecast _ _ _ _ hte (cast_uint_long A m n), cast_ll A m _⟩
  | address s i =>
      simp only [CParam.inCall, decide_eq_true_eq] at hp
      have hmem : (bufferParams f.call)[i] ∈ bufferParams f.call := List.getElem_mem hp
      obtain ⟨a, ha⟩ := hall.i32_at (bufferParams_types hmem).1
      have hget : (bufferParams f.call).getD i 0 = (bufferParams f.call)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
      have haddr : ((windowsOf f.call args).map (·.1)).getD i 0 = a.toNat := by
        simp [windowsOf, List.getD_eq_getElem?_getD, hp, ha, coreAddr]
      simp only [CParam.arg, haddr, Option.some.injEq] at hv
      subst hv
      have hw : eval_expr A E.ge empty_env le m (wideArg ((bufferParams f.call).getD i 0))
          (.Vlong (UInt64.ofNat a.toNat)) := by
        rw [hget]; exact eval_wideArg hle ha
      refine ⟨_, .eval_Ecast _ _ _ _ (.eval_Ebinop _ _ _ _ _ _ _
        (.eval_Ecast _ _ _ _ (eval_memVar hE le m cap) rfl) hw ?_) (cast_ptr_ptr _ _ _ _),
        cast_ptr_ptr _ _ _ _⟩
      have ha32 := a.toNat_lt
      exact sem_add_mem_byte A m E.mem _ (by rw [toNat_ofNat64 (by omega)]; exact ha32)

theorem eval_args (hE : EnvOk E) {cap : Nat} {le : temp_env} {m : mem} {f : CFunction}
    {args : List Value} {wm : Wasm.Mem} (hall : AllHas (callParams f.call) args)
    (hle : ∀ i v, args[i]? = some v → le[localId i]? = some (cval v)) :
    ∀ {ps : List CParam} {vs : List val}, (∀ p ∈ ps, p.inCall f.call = true) →
      ps.mapM (CParam.arg E.mem (requestOf f.call args wm) ((windowsOf f.call args).map (·.1))) =
        some vs →
      eval_exprlist A E.ge empty_env le m (ps.map (CParam.argExpr cap f.call))
        (ps.map (CParam.ctype sc)) vs
  | [], vs, _, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact .eval_Enil
  | p :: ps, vs, hin, h => by
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨v, hv, vs', hvs', rfl⟩ := h
      obtain ⟨v0, he, hc⟩ := eval_argExpr (cap := cap) hE hall hle (hin p (by simp)) hv
      exact .eval_Econs _ _ _ _ _ _ _ he hc
        (eval_args hE hall hle (fun q hq => hin q (by simp [hq])) hvs')

/-- The word of the C function's result, as an `unsigned long long`. -/
theorem eval_resultWord {ge : genv} {le : temp_env} {m : mem} {ty : CType} {v : val}
    {w : UInt64} (hl : le[callId 0]? = some v) (hw : ty.toWord v = some w) :
    eval_expr A ge empty_env le m (castTo (.Etempvar (callId 0) ty.ctype) tulong) (.Vlong w) := by
  cases ty <;> cases v <;> simp only [CType.toWord, Option.some.injEq, reduceCtorEq] at hw <;>
    subst hw
  · exact .eval_Ecast _ _ _ _ (.eval_Etempvar _ _ _ hl) (cast_int_to_ulong _ _)
  · exact .eval_Ecast _ _ _ _ (.eval_Etempvar _ _ _ hl) (cast_int_to_ulong _ _)
  all_goals first
    | exact .eval_Ecast _ _ _ _ (.eval_Etempvar _ _ _ hl) (cast_long_ulong A m _)
    | exact .eval_Etempvar _ _ _ hl


theorem StoreRel.keeps {α : Type} {st st' : Store α} {wm : Wasm.Mem} {m : mem}
    (hg : GlobalsRel A E st.globals.globals m) (hm : MemRel A E wm st.memoryCaps m)
    (hk : HostKeeps st st' wm) : StoreRel A E st' m := by
  obtain ⟨h1, h2, h3⟩ := hk
  exact ⟨by rw [h2]; exact hg, by rw [h1, h3]; exact hm⟩

theorem any_rangePairs (call : Call) (req : CRequest) : ∀ (ps : List CParam),
    (ps.filterMap fun p => (CParam.rangeCond call p).map fun e => (e, !(p.converts req))).any
      (·.2) = !(ps.all (CParam.converts req))
  | [] => rfl
  | p :: ps => by
      cases h : CParam.rangeCond call p with
      | none => simp [h, rangeCond_none h req, any_rangePairs call req ps]
      | some e => simp [h, any_rangePairs call req ps]

/-- The simulation of a call of import `j`, whose C function is `f`, by its bridge: from a host
environment whose function of each import replies as its bridge does, when `X` realizes `f`. -/
theorem bridge_run_sim (hE : EnvOk E) {mod : Module} {foreign : List CFunction}
    {R : CFunction → CRequest → trace → CReply → Prop} {j : Nat} {imp : ImportDecl}
    {f : CFunction} (himp : mod.imports[j]? = some imp) (hfn : importFn foreign imp = some f)
    (hX : X.Realizes f (R f)) {b : block} (hsym : Genv.find_symbol E.ge (extId j) = some b)
    (hptr : Genv.find_funct_ptr E.ge b = some (externFun sc f)) (cap : Nat) (al : Bool) (g : Nat) :
    RunSimFun A X E mod (ForeignHost foreign R mod) al g j (callParams f.call) [.i32]
      (bridge cap sc j f) := by
  intro α st args m env hH htyped hg hs _
  obtain ⟨-, hbr, hps, hrs⟩ := importFn_spec hfn
  obtain ⟨hin, hres1⟩ := bridgeable_spec hbr
  obtain ⟨hf, henv, hbh⟩ := hH j imp f himp hfn
  have hnp : imp.params.length = (callParams f.call).length := (mapM_length hps).symm
  obtain ⟨cargs, hcargs⟩ : ∃ c, c = (args.take (callParams f.call).length).reverse := ⟨_, rfl⟩
  have hall : AllHas (callParams f.call) cargs := by rw [hcargs]; exact htyped.2
  have hargv : argVals (callParams f.call) args = cargs.map cval := by
    rw [hcargs]; rfl
  have hpages : st.mem.pages ≤ 65535 := Nat.le_trans hg.2.le_cap hE.cap
  -- The entry and `lim`.
  obtain ⟨le1, hentry, hget1⟩ := bridge_entry cap sc j f (cargs.map cval) m
    (by simp [hall.length_eq])
  have hle1 : ∀ i v, cargs[i]? = some v → le1[localId i]? = some (cval v) := by
    intro i v hv
    have hi : i < cargs.length := (List.getElem?_eq_some_iff.mp hv).1
    rw [hget1 i (by simpa using hi)]
    simp [hv]
  have hlim := exec_limSet (X := X) hE hg.2 le1
  let le2 := le1.insert limId (limVal st.mem.pages)
  have hle2 : ∀ i v, cargs[i]? = some v → le2[localId i]? = some (cval v) := fun i v hv => by
    rw [te_insert_ne _ (localId_ne_limId i).symm]
    exact hle1 i v hv
  have hl2 : le2[limId]? = some (limVal st.mem.pages) := te_insert_same _ _ _
  -- The test of the buffers and result words.
  let wpairs : List (expr × Bool) :=
    (bufferParams f.call).map (fun i => (beyondLim (wideArg i) (wideArg (i + 1)),
      decide (st.mem.pages * 65536 <
        coreAddr (cargs.getD i (.i32 0)) + coreAddr (cargs.getD (i + 1) (.i32 0))))) ++
    (resultParams f.call).map (fun i => (beyondLim (wideArg i) (clong 8),
      decide (st.mem.pages * 65536 < coreAddr (cargs.getD i (.i32 0)) + 8)))
  have hwmap : wpairs.map (·.1) = windowConds f.call := by
    simp [wpairs, windowConds, List.map_append, List.map_map, Function.comp_def]
  have hweval : ∀ p ∈ wpairs, eval_expr A E.ge empty_env le2 m p.1
      (.Vint (if p.2 then 1 else 0)) ∧ typeof p.1 = tint := by
    intro p hp
    simp only [wpairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨ht1, ht2⟩ := bufferParams_types hi
      obtain ⟨a, ha⟩ := hall.i32_at ht1
      obtain ⟨n, hn⟩ := hall.i32_at ht2
      rw [getD_of_getElem? ha, getD_of_getElem? hn]
      exact ⟨eval_beyondLim (eval_wideArg hle2 ha) rfl (eval_wideArg hle2 hn) rfl hl2 a.toNat_lt
        n.toNat_lt hpages, rfl⟩
    · obtain ⟨a, ha⟩ := hall.i32_at (resultParams_types hi)
      rw [getD_of_getElem? ha]
      exact ⟨eval_beyondLim (y := 8) (eval_wideArg hle2 ha) rfl (.eval_Econst_long _ _) rfl hl2
        a.toNat_lt (by omega) hpages, rfl⟩
  have hwany : wpairs.any (·.2) = !decide (InBounds f.call cargs st.mem.pages) := by
    apply Bool.eq_iff_iff.mpr
    simp [wpairs, InBounds, windowsOf, resultAddrs]
  -- The test of the words and lengths.
  let req := requestOf f.call cargs st.mem
  let rpairs : List (expr × Bool) := f.params.filterMap fun p =>
    (CParam.rangeCond f.call p).map fun e => (e, !(p.converts req))
  have hrmap : rpairs.map (·.1) = rangeConds f := by
    simp [rpairs, rangeConds, List.map_filterMap, Option.map_map, Function.comp_def]
  have hreval : ∀ p ∈ rpairs, eval_expr A E.ge empty_env le2 m p.1
      (.Vint (if p.2 then 1 else 0)) ∧ typeof p.1 = tint := by
    intro q hq
    simp only [rpairs, List.mem_filterMap, Option.map_eq_some_iff] at hq
    obtain ⟨p, hp, e, he, rfl⟩ := hq
    have hpin := hin p hp
    cases p with
    | word ty i =>
        simp only [CParam.inCall, decide_eq_true_eq] at hpin
        obtain ⟨w, hw⟩ := hall.i64_at (wordParams_types (List.getElem_mem hpin))
        have hget : (wordParams f.call).getD i 0 = (wordParams f.call)[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpin]; rfl
        have hv : eval_expr A E.ge empty_env le2 m (CParam.wordExpr f.call (.word ty i))
            (.Vlong w) := by
          simp only [CParam.wordExpr, hget]
          exact .eval_Etempvar _ _ _ (hle2 _ _ hw)
        have hreq : req.words.getD i 0 = w := by
          simp only [req]
          rw [requestOf_word hpin, getD_of_getElem? hw]
          rfl
        simp only [CParam.converts, hreq]
        exact eval_outOfRange he hv rfl
    | length ty i =>
        simp only [CParam.inCall, decide_eq_true_eq] at hpin
        obtain ⟨n, hn⟩ := hall.i32_at (bufferParams_types (List.getElem_mem hpin)).2
        have hget : (bufferParams f.call).getD i 0 = (bufferParams f.call)[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpin]; rfl
        have hv : eval_expr A E.ge empty_env le2 m (CParam.wordExpr f.call (.length ty i))
            (.Vlong (UInt64.ofNat n.toNat)) := by
          simp only [CParam.wordExpr, hget]
          exact eval_wideArg hle2 hn
        have hreq : UInt64.ofNat (req.buffers.getD i []).length = UInt64.ofNat n.toNat := by
          simp only [req]
          rw [requestOf_length hpin, getD_of_getElem? hn]
          rfl
        simp only [CParam.converts, hreq]
        exact eval_outOfRange he hv rfl
    | address _ _ => simp [CParam.rangeCond] at he
  have hrany : rpairs.any (·.2) = !f.converts req := any_rangePairs f.call req f.params
  let body := (bridge cap sc j f).fn_body
  by_cases hb : InBounds f.call cargs st.mem.pages
  case neg =>
    obtain ⟨st', hinv, hk⟩ := hbh.outside st cargs hall hb
    obtain ⟨m', htrap, hst', hs'⟩ := trap_exec (X := X) (le := le2) hE hg hs trapOutOfBounds
      (some .i32)
    have hW := exec_ifAnyThen_true wpairs hweval (by rw [hwany, decide_eq_false hb]; rfl)
      (rest := ifAnyThen (rangeConds f) ret61
        (.Ssequence (bridgeCall cap sc j f) (.Sreturn (some (cint 0))))) htrap (by simp [trapOut])
    rw [hwmap] at hW
    have hbody : exec_stmt A X E.ge empty_env le1 m body (E0 ++ E0) le2 m'
        (trapOut (some .i32)) :=
      .exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hlim hW
    have hcall : eval_funcall A X E.ge m (.Internal (bridge cap sc j f))
        (argVals (callParams f.call) args) (E0 ++ E0) m' (zval .i32) := by
      rw [hargv]
      exact .eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ hentry hbody (outcome_zero .i32 m')
        (by rw [blocks_of_empty]; rfl)
    simp only [run, himp, henv, hnp, ← hcargs, hinv]
    exact ⟨_, m', _, hcall, StoreRel.keeps hst'.1 hst'.2 hk,
      by rw [trapCode_oob]; exact hs', by rw [trapCode_oob]; decide⟩
  case pos =>
    have hW : ∀ {rest : statement} {t : trace} {le' : temp_env} {m' : mem} {out : outcome},
        exec_stmt A X E.ge empty_env le2 m rest t le' m' out →
        exec_stmt A X E.ge empty_env le2 m
          (ifAnyThen (windowConds f.call) (trapStmt trapOutOfBounds (some .i32)) rest) t le' m'
          out := by
      intro rest t le' m' out h
      have := exec_ifAnyThen_false (X := X) wpairs hweval (by rw [hwany, decide_eq_true hb]; rfl)
        (trapStmt trapOutOfBounds (some .i32)) h
      rwa [hwmap] at this
    cases hcv : f.converts req
    case false =>
      obtain ⟨st', hinv, hk⟩ := hbh.range st cargs hall hb hcv
      have hR := exec_ifAnyThen_true (X := X) rpairs hreval (by rw [hrany, hcv]; rfl)
        (s := ret61) (rest := .Ssequence (bridgeCall cap sc j f) (.Sreturn (some (cint 0))))
        (.exec_Sreturn_some _ _ _ _ _ (.eval_Econst_int _ _)) (by simp)
      rw [hrmap] at hR
      have hbody : exec_stmt A X E.ge empty_env le1 m body (E0 ++ E0) le2 m
          (.Out_return (some (.Vint (UInt32.ofNat 61), tuint))) :=
        .exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hlim (hW hR)
      have hcall : eval_funcall A X E.ge m (.Internal (bridge cap sc j f))
          (argVals (callParams f.call) args) (E0 ++ E0) m (cval (.i32 61)) := by
        rw [hargv]
        exact .eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ hentry hbody
          (outcome_value (t := .i32) (v := .i32 61) rfl m) (by rw [blocks_of_empty]; rfl)
      simp only [run, himp, henv, hnp, ← hcargs, hinv, hrs]
      exact ⟨_, m, _, hcall, StoreRel.keeps hg.1 hg.2 hk, hs, .i32 61, rfl, rfl, rfl⟩
    case true =>
      obtain ⟨t, r, st', hR, hinv, hk⟩ := hbh.reply st cargs hall hb hcv
      have hR' : ∀ {rest : statement} {t : trace} {le' : temp_env} {m' : mem} {out : outcome},
          exec_stmt A X E.ge empty_env le2 m rest t le' m' out →
          exec_stmt A X E.ge empty_env le2 m (ifAnyThen (rangeConds f) ret61 rest) t le' m' out := by
        intro rest t le' m' out h
        have := exec_ifAnyThen_false (X := X) rpairs hreval (by rw [hrany, hcv]; rfl) ret61 h
        rwa [hrmap] at this
      let addrs := (windowsOf f.call cargs).map (·.1)
      obtain ⟨vargs, hargs⟩ := args_of_converts (b := E.mem) (addrs := addrs) hcv
      obtain ⟨vres, hgives, hext⟩ := hX.complete (symb := E.ge.genv_symb)
        (layout_of hE hg.2 hb) hargs hR
      let m1 := fillOutputs m E.mem ((outputsOf f.bufferOutputs addrs).zip r.outputs)
      have hrel1 : MemRel A E (writeOutputs st.mem (outputPairs f cargs r)) st.memoryCaps m1 :=
        MemRel.fillOutputs hE _ hg.2
      have hse1 : Mem.SameExcept E.mem m m1 := SameExcept.fillOutputs E.mem m _
      have hcallee : eval_expr A E.ge empty_env le2 m (.Evar (extId j) (f.ftype sc))
          (.Vptr b Ptrofs.zero) :=
        .eval_Elvalue _ _ _ _ _ (eval_lvalue_global hsym) (.deref_loc_reference rfl)
      have hfind : Genv.find_funct E.ge (.Vptr b Ptrofs.zero) = some (externFun sc f) := by
        simp [Genv.find_funct, hptr]
      have hevl := eval_args (A := A) (sc := sc) (cap := cap) (le := le2) (m := m) hE hall hle2 hin
        hargs
      have hscall : ∀ optid, exec_stmt A X E.ge empty_env le2 m
          (.Scall optid (.Evar (extId j) (f.ftype sc)) (f.params.map (CParam.argExpr cap f.call))) t
          (set_opttemp optid vres le2) m1 .Out_normal := fun optid =>
        .exec_Scall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hcallee hevl hfind rfl
          (.eval_funcall_external _ _ _ _ _ _ _ _ _ hext)
      have hstore : ∀ {le' : temp_env} {m2 : mem} {t' : trace}, Mem.SameExcept E.mem m1 m2 →
          MemRel A E (replyMem f cargs st.mem r) st.memoryCaps m2 →
          exec_stmt A X E.ge empty_env le2 m (bridgeCall cap sc j f) t' le' m2 .Out_normal →
          RunOutcome A X E (callParams f.call) [.i32] (bridge cap sc j f)
            (run g mod j st args env) args m := by
        intro le' m2 t' hse2 hrel2 hbc
        have hbody : exec_stmt A X E.ge empty_env le1 m body (E0 ++ (t' ++ E0)) le' m2
            (.Out_return (some (.Vint (UInt32.ofNat 0), tuint))) :=
          .exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hlim
            (hW (hR' (.exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hbc
              (.exec_Sreturn_some _ _ _ _ _ (.eval_Econst_int _ _)))))
        have hcall : eval_funcall A X E.ge m (.Internal (bridge cap sc j f))
            (argVals (callParams f.call) args) (E0 ++ (t' ++ E0)) m2
            (cval (.i32 0)) := by
          rw [hargv]
          exact .eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ hentry hbody
            (outcome_value (t := .i32) (v := .i32 0) rfl m2) (by rw [blocks_of_empty]; rfl)
        have hse := hse1.trans hse2
        simp only [run, himp, henv, hnp, ← hcargs, hinv, hrs]
        exact ⟨_, m2, _, hcall,
          StoreRel.keeps (hg.1.sameExcept hse hE.mem_not) hrel2 hk,
          hs.sameExcept hse (fun e => hE.mem_status e.symm), .i32 0, rfl, rfl, rfl⟩
      cases hres : f.result with
      | ignored s =>
          refine hstore (le' := le2) (t' := t) (Mem.SameExcept.refl _ _)
            (by simpa [replyMem, hres] using hrel1) ?_
          simp only [bridgeCall, hres]
          exact hscall none
      | word ty =>
          have hgw : ty.toWord vres = some r.result := by
            have := hgives
            rw [hres] at this
            exact this
          obtain ⟨rp, hrp⟩ : ∃ rp, resultParams f.call = [rp] := by
            have := hres1 ty hres
            match h : resultParams f.call, this with
            | [rp], _ => exact ⟨rp, rfl⟩
          obtain ⟨ra, hra⟩ := hall.i32_at (resultParams_types (i := rp) (by rw [hrp]; simp))
          have hra8 : ra.toNat + 8 ≤ st.mem.pages * 65536 :=
            hb.2 ra.toNat (by simp [resultAddrs, hrp, hra, coreAddr])
          have hcap := hg.2.le_cap
          have hralt := ra.toNat_lt
          let le3 := le2.insert (callId 0) vres
          let le4 := le3.insert wordId (.Vlong r.result)
          let le5 := le4.insert raddrId (.Vlong (UInt64.ofNat ra.toNat))
          have hle4 : ∀ i v, cargs[i]? = some v → le4[localId i]? = some (cval v) := by
            intro i v hv
            have h1 : wordId ≠ localId i := slotId_ne_localId 0 .i64 i
            show ((le2.insert (callId 0) vres).insert wordId (.Vlong r.result))[localId i]? = _
            rw [te_insert_ne _ h1, te_insert_ne _ (callId_ne_localId 0 i)]
            exact hle2 i v hv
          have hset1 : exec_stmt A X E.ge empty_env le3 m1
              (.Sset wordId (castTo (.Etempvar (callId 0) ty.ctype) tulong)) E0 le4 m1
              .Out_normal :=
            .exec_Sset _ _ _ _ _ _ (eval_resultWord (te_insert_same _ _ _) hgw)
          have hset2 : exec_stmt A X E.ge empty_env le4 m1 (.Sset raddrId (wideArg rp)) E0 le5 m1
              .Out_normal :=
            .exec_Sset _ _ _ _ _ _ (eval_wideArg hle4 hra)
          obtain ⟨m2, hst, hse2, hc2⟩ := exec_storeBytes (X := X) hE cap (le := le5)
            (t := raddrId) (vid := wordId) (q := UInt64.ofNat ra.toNat) (x := r.result)
            (te_insert_same _ _ _)
            (by
              have h1 : raddrId ≠ wordId := by decide
              show (le4.insert raddrId _)[wordId]? = _
              rw [te_insert_ne _ h1]
              exact te_insert_same _ _ _)
            7 0 m1 (by omega) (by rw [toNat_ofNat64 (by omega)]; omega)
            (fun i hi => hrel1.perm i hi)
          have hrel2 := MemRel.store_bytes hE hrel1 hse2 hc2 ra (toNat_ofNat64 (by omega))
          have hreply : replyMem f cargs st.mem r =
              (writeOutputs st.mem (outputPairs f cargs r)).write64 ra r.result := by
            simp [replyMem, hres, resultAddrs, hrp, hra, coreAddr]
          refine hstore (le' := le5) (t' := (t ++ E0) ++ (E0 ++ E0)) hse2
            (by rw [hreply]; exact hrel2) ?_
          simp only [bridgeCall, hres, hrp, List.getD_cons_zero]
          exact .exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _
            (.exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ (hscall (some (callId 0))) hset1)
            (.exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ hset2 hst)

/-- What a call of import `j`, whose C function is `f`, needs: the bridge of the import and the C
function in the global environment, and the premise on `X` for `f`. -/
theorem callSim_bridge (hE : EnvOk E) {mod : Module} {foreign : List CFunction}
    {R : CFunction → CRequest → trace → CReply → Prop} {c : FCtx} {g j : Nat}
    {imp : ImportDecl} {f : CFunction} (hsig : (c.sigs[j]?).join = some (callParams f.call, [.i32]))
    (himp : mod.imports[j]? = some imp) (hfn : importFn foreign imp = some f)
    (hX : X.Realizes f (R f)) {cap : Nat} {b : block}
    (hsym : Genv.find_symbol E.ge (funId j) = some b)
    (hptr : Genv.find_funct_ptr E.ge b = some (.Internal (bridge cap sc j f))) {b' : block}
    (hsym' : Genv.find_symbol E.ge (extId j) = some b')
    (hptr' : Genv.find_funct_ptr E.ge b' = some (externFun sc f)) :
    CallSim A X E mod (ForeignHost foreign R mod) c g j :=
  ⟨_, _, b, _, hsig, hsym, hptr, by
      simp only [type_of_function, bridge, type_of_params_zipIdx]; rfl,
    fun h2 => absurd h2 (by decide),
    bridge_run_sim hE himp hfn hX hsym' hptr' cap c.alignedAccess g⟩

theorem sigsOf_import {mod : Module} {foreign : List CFunction} {j : Nat} {imp : ImportDecl}
    {f : CFunction} (himp : mod.imports[j]? = some imp) (hfn : importFn foreign imp = some f) :
    ((sigsOf mod foreign)[j]?).join = some (callParams f.call, [.i32]) := by
  have hj : j < mod.imports.length := (List.getElem?_eq_some_iff.mp himp).1
  rw [sigsOf, List.getElem?_append_left (by simp [importFns, hj])]
  simp [importFns, himp, hfn]

end

end LeanExe.Native
