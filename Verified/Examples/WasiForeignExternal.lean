module

public import Verified.Examples.WasiForeign
public import LeanExe.Native.Proof.Bridge
public import LeanExe.Native.Clight.Determinism

@[expose] public section

/-!
An external semantics `X₀` of the three C functions of the example, with the proofs that it meets
the premise `ExtSem.Realizes` of each and that it is deterministic (`ExtSem.Determ`), and the
call-site lemma `functions_callSim`: the bridge of an import that is one of the three simulates
Talos's call of the import.  `functions_host` gives a host environment that meets the lemma's host
premise, so both premises of the lemma are satisfiable.

`X₀` describes glibc's functions in the "C" locale.  `toupper` takes every `int`: glibc's
`ctype/ctype.c` returns the argument outside `[-128, 256)` and reads the locale's table inside it.
The table of the "C" locale, `_nl_C_LC_CTYPE_toupper` of `locale/C-ctype.c`, maps the lowercase
letters to the uppercase ones, a value in `[-128, -2]` to the value plus 256, the `unsigned char`
of the same byte, and every other value, `EOF` among them, to itself.  `strnlen` reads bytes from its pointer up to the first zero byte or `maxlen` bytes, and
`memset` writes the low byte of its `int` into each byte of its window and returns its pointer.
Each call has no event and leaves the rest of memory unchanged.  A call reads only bytes that
`Byte` values hold, with permission to read them, and writes only bytes that it may write, which is
how `X₀` meets the extension and injection properties of CompCert's `extcall_properties`: a memory
that extends or injects into another holds the same `Byte` values with at least the same
permissions.
-/

namespace Verified.Examples.WasiForeign

open Wasm LClight LeanExe.Wasi LeanExe.Native

/-- glibc's `toupper` in the "C" locale, on the bits of an `int`. -/
def toupperInt (n : int) : int :=
  if 97 ≤ n ∧ n ≤ 122 then n - 32
  else if 0xFFFFFF80 ≤ n ∧ n ≤ 0xFFFFFFFE then n + 256
  else n

/-- The number of bytes before the first zero byte, or the number of bytes when none is zero. -/
def zeroIndex : List UInt8 → Nat
  | [] => 0
  | x :: xs => if x = 0 then 0 else zeroIndex xs + 1

/-- A call of `strnlen` on the `n` bytes from offset `a` of block `b` reads `k` nonzero bytes and
then, unless `k = n`, a zero byte. -/
def StrnlenRead (m : mem) (b : block) (a n k : Nat) : Prop :=
  k ≤ n ∧
    (∀ i < k, ∃ x, x ≠ 0 ∧ ZMap.get ((a + i : Nat) : _root_.Int) (Mem.contents_of m b) = .Byte x ∧
      Mem.perm m b ((a + i : Nat) : _root_.Int) .Cur .Readable) ∧
    (k = n ∨ ZMap.get ((a + k : Nat) : _root_.Int) (Mem.contents_of m b) = .Byte 0 ∧
      Mem.perm m b ((a + k : Nat) : _root_.Int) .Cur .Readable)

def X₀ : ExtSem where
  external_functions_sem name sg _ vargs m t vres m' :=
    t = E0 ∧
      if name = "toupper" ∧ sg = toupperC.sig then
        ∃ n, vargs = [.Vint n] ∧ vres = .Vint (toupperInt n) ∧ m' = m
      else if name = "strnlen" ∧ sg = strnlenC.sig then
        ∃ b ofs n k, vargs = [.Vptr b ofs, .Vlong n] ∧ StrnlenRead m b ofs.toNat n.toNat k ∧
          vres = .Vlong (UInt64.ofNat k) ∧ m' = m
      else if name = "memset" ∧ sg = memsetC.sig then
        ∃ b ofs c n, vargs = [.Vptr b ofs, .Vint c, .Vlong n] ∧
          Mem.range_perm m b ofs.toNat (ofs.toNat + n.toNat) .Cur .Writable ∧
          vres = .Vptr b ofs ∧ m' = fillAt m b ofs.toNat (List.replicate n.toNat c.toUInt8)
      else False

/-- The reply of each of the three functions to a request: the result or output of `X₀`. -/
def reply (f : CFunction) (req : CRequest) : CReply :=
  if f.symbol = "toupper" then
    ⟨cast_int_long .Signed (toupperInt (UInt32.ofNat ((req.words.getD 0 0).toNat % 2 ^ 32))), []⟩
  else if f.symbol = "strnlen" then ⟨UInt64.ofNat (zeroIndex (req.buffers.getD 0 [])), []⟩
  else ⟨0, [List.replicate (req.buffers.getD 0 []).length
    (UInt32.ofNat ((req.words.getD 0 0).toNat % 2 ^ 32)).toUInt8]⟩

/-- The replies of the three functions: no event, and the reply of `reply`. -/
def replies (f : CFunction) (req : CRequest) (t : trace) (r : CReply) : Prop :=
  t = E0 ∧ r = reply f req

theorem reply_toupper (req : CRequest) : reply toupperC req =
    ⟨cast_int_long .Signed (toupperInt (UInt32.ofNat ((req.words.getD 0 0).toNat % 2 ^ 32))), []⟩ :=
  by simp [reply, toupperC]

theorem reply_strnlen (req : CRequest) :
    reply strnlenC req = ⟨UInt64.ofNat (zeroIndex (req.buffers.getD 0 [])), []⟩ := by
  simp [reply, strnlenC]

theorem reply_memset (req : CRequest) : reply memsetC req = ⟨0, [List.replicate
    (req.buffers.getD 0 []).length (UInt32.ofNat ((req.words.getD 0 0).toNat % 2 ^ 32)).toUInt8]⟩ :=
  by simp [reply, memsetC]

/-! ## `strnlen` -/

theorem strnlenRead_unique {m : mem} {b : block} {a n k₁ k₂ : Nat}
    (h₁ : StrnlenRead m b a n k₁) (h₂ : StrnlenRead m b a n k₂) : k₁ = k₂ := by
  have key : ∀ {k k' : Nat}, StrnlenRead m b a n k → StrnlenRead m b a n k' → ¬ k < k' := by
    intro k k' hk hk' hlt
    obtain ⟨x, hx, hget, _⟩ := hk'.2.1 k hlt
    rcases hk.2.2 with heq | ⟨hzero, _⟩
    · have := hk'.1; omega
    · rw [hget] at hzero
      cases hzero
      exact hx rfl
  have := key h₁ h₂
  have := key h₂ h₁
  omega

theorem getN_cons_get {n : Nat} {p : _root_.Int} {c : contents} {x : memval} {xs : List memval}
    (h : Mem.getN (n + 1) p c = x :: xs) : ZMap.get p c = x ∧ Mem.getN n (p + 1) c = xs := by
  simp only [Mem.getN, List.cons.injEq] at h
  exact h

theorem strnlenRead_zeroIndex {m : mem} {b : block} :
    ∀ {a : Nat} {s : List UInt8}, HoldsAt m b a s .Readable →
      StrnlenRead m b a s.length (zeroIndex s)
  | a, [], _ => ⟨Nat.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), Or.inl rfl⟩
  | a, x :: xs, ⟨hget, hperm⟩ => by
      obtain ⟨hx, hrest⟩ := getN_cons_get hget
      have hpa : Mem.perm m b ((a + 0 : Nat) : _root_.Int) .Cur .Readable :=
        hperm _ (by omega) (by simp)
      by_cases h0 : x = 0
      · subst h0
        simp only [zeroIndex]
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i),
          Or.inr ⟨by simpa using hx, hpa⟩⟩
      · simp only [zeroIndex, ite_eq_right h0, List.length_cons]
        have ih := strnlenRead_zeroIndex (a := a + 1) (s := xs)
          ⟨by simpa using hrest, fun ofs h1 h2 => hperm ofs (by omega) (by simp at h2 ⊢; omega)⟩
        refine ⟨by have := ih.1; omega, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact ⟨x, h0, by simpa using hx, hpa⟩
          | succ j =>
            obtain ⟨y, hy, hgy, hpy⟩ := ih.2.1 j (by omega)
            exact ⟨y, hy, by rw [← hgy]; congr 1; omega, by
              have : ((a + (j + 1) : Nat) : _root_.Int) = ((a + 1 + j : Nat) : _root_.Int) := by
                congr 1; omega
              rw [this]; exact hpy⟩
        · rcases ih.2.2 with h | ⟨hz, hp⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨?_, ?_⟩
            · rw [← hz]; congr 2; omega
            · have : ((a + (zeroIndex xs + 1) : Nat) : _root_.Int) =
                  ((a + 1 + zeroIndex xs : Nat) : _root_.Int) := by congr 1; omega
              rw [this]; exact hp

/-! ## The premise for each function -/

theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  have h' : a < 18446744073709551616 := h
  simp [h']

theorem toupper_realizes : X₀.Realizes toupperC (replies toupperC) where
  sound := by
    intro b req addrs m vargs symb t vres m' _ hargs hx
    simp only [CFunction.args, toupperC, List.mapM_cons, List.mapM_nil, CParam.arg,
      CType.ofWord] at hargs
    split at hargs
    · simp only [bind, Option.bind, pure, Option.some.injEq] at hargs
      subst hargs
      obtain ⟨rfl, hx⟩ := hx
      simp only at hx
      obtain ⟨n, hn, rfl, rfl⟩ := hx
      simp only [List.cons.injEq, val.Vint.injEq, and_true] at hn
      subst hn
      exact ⟨_, ⟨rfl, rfl⟩, by rw [reply_toupper]; rfl, by rw [reply_toupper]; rfl⟩
    · simp [bind, Option.bind] at hargs
  complete := by
    intro b req addrs m vargs symb t r _ hargs hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [CFunction.args, toupperC, List.mapM_cons, List.mapM_nil, CParam.arg,
      CType.ofWord] at hargs
    split at hargs
    · simp only [bind, Option.bind, pure, Option.some.injEq] at hargs
      subst hargs
      rw [reply_toupper]
      exact ⟨.Vint (toupperInt (UInt32.ofNat ((req.words.getD 0 0).toNat % 2 ^ 32))), rfl, rfl,
        by simp only; exact ⟨_, rfl, rfl, rfl⟩⟩
    · simp [bind, Option.bind] at hargs

theorem strnlen_realizes : X₀.Realizes strnlenC (replies strnlenC) where
  sound := by
    intro b req addrs m vargs symb t vres m' hl hargs hx
    obtain ⟨_, hbuf, haddr, hholds⟩ := hl
    match hs : req.buffers, ha : addrs, hbuf, haddr with
    | [s], [a], _, _ =>
      obtain ⟨hlt, hh⟩ := hholds 0 false s a rfl (by rw [hs]; rfl) rfl
      simp only [CFunction.args, strnlenC, List.mapM_cons, List.mapM_nil, CParam.arg,
        CType.ofWord, hs, List.getD_cons_zero, bind, Option.bind, pure,
        Option.some.injEq] at hargs
      subst hargs
      obtain ⟨rfl, hx⟩ := hx
      simp only at hx
      obtain ⟨b', ofs, n, k, hv, hread, rfl, rfl⟩ := hx
      simp only [List.cons.injEq, val.Vptr.injEq, val.Vlong.injEq, and_true] at hv
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hread
      have hk := strnlenRead_unique hread (strnlenRead_zeroIndex hh)
      subst hk
      exact ⟨_, ⟨rfl, rfl⟩, by rw [reply_strnlen, hs]; rfl, by rw [reply_strnlen]; rfl⟩
  complete := by
    intro b req addrs m vargs symb t r hl hargs hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨_, hbuf, haddr, hholds⟩ := hl
    match hs : req.buffers, ha : addrs, hbuf, haddr with
    | [s], [a], _, _ =>
      obtain ⟨hlt, hh⟩ := hholds 0 false s a rfl (by rw [hs]; rfl) rfl
      simp only [CFunction.args, strnlenC, List.mapM_cons, List.mapM_nil, CParam.arg,
        CType.ofWord, hs, List.getD_cons_zero, bind, Option.bind, pure,
        Option.some.injEq] at hargs
      subst hargs
      rw [reply_strnlen, hs]
      refine ⟨.Vlong _, rfl, rfl, ?_⟩
      simp only
      refine ⟨b, _, _, _, rfl, ?_, rfl, rfl⟩
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      exact strnlenRead_zeroIndex hh

theorem memset_realizes : X₀.Realizes memsetC (replies memsetC) where
  sound := by
    intro b req addrs m vargs symb t vres m' hl hargs hx
    obtain ⟨hw, hbuf, haddr, hholds⟩ := hl
    match hws : req.words, hs : req.buffers, ha : addrs, hw, hbuf, haddr with
    | [w], [s], [a], _, _, _ =>
      obtain ⟨hlt, hh⟩ := hholds 0 true s a rfl (by rw [hs]; rfl) rfl
      simp only [CFunction.args, memsetC, List.mapM_cons, List.mapM_nil, CParam.arg,
        CType.ofWord, hs, hws, List.getD_cons_zero] at hargs
      split at hargs
      · simp only [bind, Option.bind, pure, Option.some.injEq] at hargs
        subst hargs
        obtain ⟨rfl, hx⟩ := hx
        simp only at hx
        obtain ⟨b', ofs, c, n, hv, _, rfl, rfl⟩ := hx
        simp only [List.cons.injEq, val.Vptr.injEq, val.Vint.injEq, val.Vlong.injEq,
          and_true] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hv
        refine ⟨_, ⟨rfl, rfl⟩, trivial, ?_⟩
        rw [reply_memset, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hs, hws]
        rfl
      · simp [bind, Option.bind] at hargs
  complete := by
    intro b req addrs m vargs symb t r hl hargs hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hw, hbuf, haddr, hholds⟩ := hl
    match hws : req.words, hs : req.buffers, ha : addrs, hw, hbuf, haddr with
    | [w], [s], [a], _, _, _ =>
      obtain ⟨hlt, hh⟩ := hholds 0 true s a rfl (by rw [hs]; rfl) rfl
      simp only [CFunction.args, memsetC, List.mapM_cons, List.mapM_nil, CParam.arg,
        CType.ofWord, hs, hws, List.getD_cons_zero] at hargs
      split at hargs
      · simp only [bind, Option.bind, pure, Option.some.injEq] at hargs
        subst hargs
        rw [reply_memset]
        refine ⟨.Vptr b (UInt64.ofNat a), trivial, ?_⟩
        simp only [X₀]
        refine ⟨trivial, b, _, _, _, rfl, ?_, rfl, ?_⟩
        · rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
          exact hh.2
        · rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hs, hws]
          rfl
      · simp [bind, Option.bind] at hargs

/-! ## Determinism -/

theorem X₀_determ : X₀.Determ := by
  intro name sg symb vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ u₁ u₂ h₁ h₂ _
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨rfl, h₂⟩ := h₂
  refine ⟨rfl, ?_⟩
  by_cases ht : name = "toupper" ∧ sg = toupperC.sig
  · rw [ite_eq_left ht] at h₁ h₂
    obtain ⟨n₁, rfl, rfl, rfl⟩ := h₁
    obtain ⟨n₂, hn, rfl, rfl⟩ := h₂
    simp only [List.cons.injEq, val.Vint.injEq, and_true] at hn
    subst hn
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right ht] at h₁ h₂
  by_cases hs : name = "strnlen" ∧ sg = strnlenC.sig
  · rw [ite_eq_left hs] at h₁ h₂
    obtain ⟨b₁, ofs₁, n₁, k₁, rfl, hr₁, rfl, rfl⟩ := h₁
    obtain ⟨b₂, ofs₂, n₂, k₂, hv, hr₂, rfl, rfl⟩ := h₂
    simp only [List.cons.injEq, val.Vptr.injEq, val.Vlong.injEq, and_true] at hv
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
    rw [strnlenRead_unique hr₁ hr₂]
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right hs] at h₁ h₂
  by_cases hm : name = "memset" ∧ sg = memsetC.sig
  · rw [ite_eq_left hm] at h₁ h₂
    obtain ⟨b₁, ofs₁, c₁, n₁, rfl, _, rfl, rfl⟩ := h₁
    obtain ⟨b₂, ofs₂, c₂, n₂, hv, _, rfl, rfl⟩ := h₂
    simp only [List.cons.injEq, val.Vptr.injEq, val.Vint.injEq, val.Vlong.injEq,
      and_true] at hv
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hv
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right hm] at h₁
  exact h₁.elim

/-! ## Calls of the three functions -/

theorem realizes_functions : ∀ f ∈ functions, X₀.Realizes f (replies f) := by
  intro f hf
  simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact toupper_realizes
  · exact strnlen_realizes
  · exact memset_realizes

/-- The imports of the three functions with the core types of their flat calls. -/
def importOf (f : CFunction) (params : List ValueType) : ImportDecl :=
  { «module» := "libc", name := f.call.name, params := params, results := [.i32] }

theorem importFn_functions :
    importFn functions (importOf toupperC [.i64, .i32]) = some toupperC ∧
      importFn functions (importOf strnlenC [.i32, .i32, .i32]) = some strnlenC ∧
      importFn functions (importOf memsetC [.i32, .i32, .i64]) = some memsetC := by
  decide +kernel

/-- The call-site lemma: a call of an import of `mod` that is one of the three C functions, by its
bridge in the translation, simulates Talos's call of the import from every host environment whose
functions reply as their bridges do with the replies of `replies`. -/
theorem functions_callSim {A : Archi} {E : LeanExe.Native.Env} (hE : EnvOk E) {mod : Module} {c : FCtx}
    (hc : c.sigs = sigsOf mod functions) {g j : Nat} {imp : ImportDecl} {f : CFunction}
    (himp : mod.imports[j]? = some imp) (hfn : importFn functions imp = some f) {cap : Nat}
    {sc : Bool} {b : block} (hsym : Genv.find_symbol E.ge (funId j) = some b)
    (hptr : Genv.find_funct_ptr E.ge b = some (.Internal (bridge cap sc j f))) {b' : block}
    (hsym' : Genv.find_symbol E.ge (extId j) = some b')
    (hptr' : Genv.find_funct_ptr E.ge b' = some (externFun sc f)) :
    CallSim A X₀ E mod (ForeignHost functions replies mod) c g j :=
  callSim_bridge hE (by rw [hc]; exact sigsOf_import himp hfn) himp hfn
    (realizes_functions f (importFn_spec hfn).1) hsym hptr hsym' hptr'

/-- A host environment that meets the host premise of `functions_callSim`, for every module. -/
theorem functions_host {α : Type} (mod : Module) :
    ForeignHost functions replies mod (foreignHostEnv (α := α) functions reply mod) :=
  foreignHostEnv_spec (fun _ _ _ => ⟨rfl, rfl⟩) mod

end Verified.Examples.WasiForeign
