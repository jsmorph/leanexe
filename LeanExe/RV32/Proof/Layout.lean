module

public import LeanExe.RV32.Proof.Step
public import LeanExe.RV32.Proof.Gens
public import LeanExe.Proof.Area

@[expose] public section

/-!
The layout of the RV32IM program that `genProgram` gives, after `LeanExe/M7/Proof/Program.lean`.
`gen_program` inverts `genProgram`: `main`, of `mainSize s0 b` instructions for the program's bias
`b`, the functions that calls reach from the step, the step first, the trap stubs, three or, for a
program with an area, four, and the code `div b`.  `gen_program_entry` adds that the step comes
first among the functions, so that `main`'s call of the step targets the address after `main`.
`gen_functions` places each function at the entry that `entriesFrom` gives it, from
`genFunctions`'s check of each function's length against `functionSize`, and `sigOf_tableOf`
identifies the numbers of parameters and results of the table with those from which the generator
computed the frames.  `program_layout` gathers what the simulation of a call of the step needs of
a program with the code of `udivmod64`: the step's function, the table of the entries, the
addresses that the functions share, the code of `udivmod64` that `DivAt` places, each function's
code at its entry, and an area exactly when `usesArea` holds.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable {code : UInt32 → Option UInt32}

/-! ## The generator's program -/

theorem length_trapStubs (area : Option (List ValueType)) :
    (trapStubs area).length = stubCount area := by
  rw [trapStubs, List.length_replicate]

theorem progBias_le (sig : Nat → Option (Nat × Nat)) (fs : List (Nat × Function)) (n : Nat) :
    progBias sig fs n ≤ 2048 := by
  unfold progBias
  split <;> omega

theorem biasOf_eq {m : Module} {k : Nat} {s0 : List UInt64} {fs : List (Nat × Function)}
    (hfs : (reachFrom m k).mapM (funcOf m) = .ok fs) :
    biasOf m k s0 = progBias (sigIn (callTargets m k) fs) fs (s0.length + 1) := by
  unfold biasOf
  rw [hfs]

theorem gen_program {m : Module} {k : Nat} {s0 : List UInt64} {base limit dev header : UInt32}
    {pages : Nat} {div : Nat → List Instr} {is : List Instr}
    (hg : genProgram m k s0 base limit dev header pages div = .ok is) :
    ∃ fs sig b e main area fns, (reachFrom m k).mapM (funcOf m) = .ok fs ∧
      sig = sigIn (callTargets m k) fs ∧ b = progBias sig fs (s0.length + 1) ∧
      biasOf m k s0 = b ∧
      ((entriesFrom sig (after base (mainSize s0 b)) fs).find? (·.1 = k)).map (·.2) =
        some (e, List.replicate (s0.length + 1) .i64, List.replicate (s0.length + 1) .i64) ∧
      areaOf m fs header pages limit = .ok area ∧
      genMain base e (after (endOf sig (after base (mainSize s0 b)) fs)
        (stubCount area + (div b).length)) dev b s0 = .ok main ∧ main.length = mainSize s0 b ∧
      genFunctions (tableOf (callTargets m k) (entriesFrom sig (after base (mainSize s0 b)) fs))
        (progShared (endOf sig (after base (mainSize s0 b)) fs) header pages limit b area)
        (after base (mainSize s0 b)) fs = .ok fns ∧
      is = main ++ fns ++ trapStubs area ++ div b ++ resetRoutine m header area := by
  unfold genProgram at hg
  simp only [except_bind_ok] at hg
  obtain ⟨fs, hfs, hg⟩ := hg
  split at hg
  · rename_i e ps rs hen
    split at hg
    · rename_i hps
      obtain ⟨rfl, rfl⟩ := hps
      simp only [except_bind_ok, except_pure_ok] at hg
      obtain ⟨e', he', area, harea, main, hmain, hg⟩ := hg
      subst he'
      split at hg
      · simp only [except_bind_ok] at hg
        obtain ⟨_, h, -⟩ := hg
        exact absurd h except_throw_ok
      · rename_i hlen
        simp only [except_bind_ok, except_pure_ok] at hg
        obtain ⟨fns, hfns, rfl⟩ := hg
        exact ⟨fs, _, _, _, main, area, fns, hfs, rfl, rfl, biasOf_eq hfs, hen, harea, hmain,
          by omega, hfns, rfl⟩
    · simp only [except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
  · simp only [except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok

/-- The step `k` is the first function after `main`, and `main`'s call of the step targets the
address after `main`: the program is `main`, generated for that address and for the reset
routine's address after `div b`, the functions that calls reach from `k`, `k` first with
`s0.length + 1` parameters and results of type `i64`, the trap stubs, `div b` for the program's
bias `b`, and the reset routine. -/
theorem gen_program_entry {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {div : Nat → List Instr} {is : List Instr}
    (hg : genProgram m k s0 base limit dev header pages div = .ok is) :
    ∃ f fs' sig b, (reachFrom m k).mapM (funcOf m) = .ok ((k, f) :: fs') ∧
      m.funcs[k]? = some f ∧ f.params = List.replicate (s0.length + 1) .i64 ∧
      f.results = List.replicate (s0.length + 1) .i64 ∧
      sig = sigIn (callTargets m k) ((k, f) :: fs') ∧
      b = progBias sig ((k, f) :: fs') (s0.length + 1) ∧ biasOf m k s0 = b ∧
      ∃ main fns area, areaOf m ((k, f) :: fs') header pages limit = .ok area ∧
        genMain base (after base (mainSize s0 b))
          (after (endOf sig (after base (mainSize s0 b)) ((k, f) :: fs'))
            (stubCount area + (div b).length)) dev b s0 = .ok main ∧
        main.length = mainSize s0 b ∧
        genFunctions
            (tableOf (callTargets m k)
              (entriesFrom sig (after base (mainSize s0 b)) ((k, f) :: fs')))
            (progShared (endOf sig (after base (mainSize s0 b)) ((k, f) :: fs')) header pages limit
              b area)
            (after base (mainSize s0 b)) ((k, f) :: fs') = .ok fns ∧
        is = main ++ fns ++ trapStubs area ++ div b ++ resetRoutine m header area := by
  obtain ⟨fs, sig, b, e, main, area, fns, hfs, hsig, hb, hbias, hen, harea, hmain, hml, hfns,
    rfl⟩ := gen_program hg
  obtain ⟨rest, hrk⟩ := reachFrom_cons m k
  rw [hrk] at hfs
  obtain ⟨f, fs', hkf, rfl⟩ := mapM_funcOf_cons hfs
  rw [← hrk] at hfs
  have hen' : after base (mainSize s0 b) = e ∧ f.params = List.replicate (s0.length + 1) .i64 ∧
      f.results = List.replicate (s0.length + 1) .i64 := by
    simpa [entriesFrom] using hen
  obtain ⟨rfl, hps, hrs⟩ := hen'
  exact ⟨f, fs', sig, b, hfs, hkf, hps, hrs, hsig, hb, hbias, main, fns, area, harea, hmain, hml,
    hfns, rfl⟩

/-! ## The layout of the functions -/

theorem endOf_nil (sig : Nat → Option (Nat × Nat)) (a : UInt32) : endOf sig a [] = a := rfl

/-- The equation of `endOf` for a list with a first function, proved after unfolding `endOf`.
Lean's generation of the equation lemmas of `endOf` reaches the maximum recursion depth, and so
does a proof of this equation by `rfl` alone unless `after` is irreducible. -/
theorem endOf_cons (sig : Nat → Option (Nat × Nat)) (a : UInt32) (j : Nat) (f : Function)
    (rest : List (Nat × Function)) :
    endOf sig a ((j, f) :: rest) = endOf sig (after a (functionSize sig f)) rest := by
  delta endOf
  rfl

theorem find_entriesFrom (sig : Nat → Option (Nat × Nat)) (j : Nat) :
    ∀ (a : UInt32) (fs : List (Nat × Function)),
      ((entriesFrom sig a fs).find? (·.1 = j)).map (fun x => (x.2.2.1.length, x.2.2.2.length)) =
        (fs.find? (·.1 = j)).map (fun x => (x.2.params.length, x.2.results.length))
  | _, [] => rfl
  | a, (j', f) :: rest => by
      by_cases h : j' = j
      · simp [entriesFrom, h]
      · simp only [entriesFrom, List.find?_cons, h, decide_false]
        exact find_entriesFrom sig j _ rest

theorem sigOf_tableOf (targets : List Nat) (sig : Nat → Option (Nat × Nat)) (a : UInt32)
    (fs : List (Nat × Function)) :
    sigOf (tableOf targets (entriesFrom sig a fs)) = sigIn targets fs := by
  funext j
  simp only [sigOf, tableOf, sigIn]
  split
  · rw [Option.map_map]
    exact find_entriesFrom sig j a fs
  · rfl

/-- The code that `genFunctions` lays out from the address `a`, a multiple of 4: its length, the
address after it, and each function's code at its entry. -/
theorem gen_functions {callee : Table} {S : Shared} {sig : Nat → Option (Nat × Nat)}
    (hsig : sigOf callee = sig) :
    ∀ {a : UInt32} {fs : List (Nat × Function)} {is : List Instr},
      genFunctions callee S a fs = .ok is → CodeAt code a is → a.toNat % 4 = 0 →
      is.length = (fs.map fun x => functionSize sig x.2).sum ∧
      endOf sig a fs = after a (fs.map fun x => functionSize sig x.2).sum ∧
      ∀ x ∈ entriesFrom sig a fs, ∃ f fis, (x.1, f) ∈ fs ∧ x.2.2 = (f.params, f.results) ∧
        genFunction callee S x.2.1 f = .ok fis ∧ CodeAt code x.2.1 fis ∧ x.2.1.toNat % 4 = 0
  | a, [], is, hg, _, _ => by
      simp only [genFunctions, pure, Except.pure, Except.ok.injEq] at hg
      subst hg
      refine ⟨rfl, ?_, fun x hx => by simp [entriesFrom] at hx⟩
      simp only [endOf_nil, List.map_nil, List.sum_nil, after_eq, Nat.mul_zero]
      exact (UInt32.add_zero a).symm
  | a, (j, f) :: rest, is, hg, hcode, hal => by
      simp only [genFunctions, except_bind_ok] at hg
      obtain ⟨is1, h1, hg⟩ := hg
      split at hg
      · simp only [except_bind_ok] at hg
        obtain ⟨_, h, -⟩ := hg
        exact absurd h except_throw_ok
      rename_i hlen
      simp only [except_bind_ok, except_pure_ok] at hg
      obtain ⟨is2, h2, rfl⟩ := hg
      rw [hsig] at hlen h2
      have hl1 : is1.length = functionSize sig f := by omega
      obtain ⟨hca, hcb⟩ := CodeAt.append.mp hcode
      rw [hl1, ← after_eq] at hcb
      obtain ⟨hs2, he2, ht2⟩ := gen_functions hsig h2 hcb (after_mod4 hal _)
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [List.length_append, hl1, hs2]
        simp only [List.map_cons, List.sum_cons]
      · simp only [endOf_cons, List.map_cons, List.sum_cons]
        rw [he2, after_after]
      · simp only [entriesFrom, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨f, is1, by simp, rfl, h1, hca, hal⟩
        · obtain ⟨f', fis, hm, hp, hgen, hcd, hal'⟩ := ht2 x hx
          exact ⟨f', fis, List.mem_cons_of_mem _ hm, hp, hgen, hcd, hal'⟩

/-! ## The area -/

/-- A program whose functions do not access the area has none. -/
theorem areaOf_none {m : Module} {fs : List (Nat × Function)} {header : UInt32} {pages : Nat}
    {limit : UInt32} (h : fnsArea fs = false) : areaOf m fs header pages limit = .ok none := by
  unfold areaOf
  rw [h]
  rfl

/-- The area of a program whose functions access it: the module's globals, at most 254 `i32`s and
`i64`s, a memory that `areaOk` accepts for `pages` pages, and the area at `header`, a multiple
of 4, with the stack's limit at or above its end. -/
theorem areaOf_some {m : Module} {fs : List (Nat × Function)} {header : UInt32} {pages : Nat}
    {limit : UInt32} {area : Option (List ValueType)} (h : fnsArea fs = true)
    (ha : areaOf m fs header pages limit = .ok area) :
    ∃ gts, area = some gts ∧ globalTypesOf m = some gts ∧ areaOk m pages = true ∧
      gts.length ≤ 254 ∧ gts.all intType = true ∧ header.toNat % 4 = 0 ∧
      header.toNat + areaSize pages ≤ limit.toNat := by
  unfold areaOf at ha
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
  by_cases hok : areaOk m pages = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
    cases hg : globalTypesOf m with
    | none => simp [hg, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ha
    | some gts =>
        by_cases h254 : 254 < gts.length
        · simp [hg, h254, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ha
        · by_cases hint : gts.all intType = true
          · by_cases h1 : header.toNat % 4 = 0
            · by_cases h2 : limit.toNat < header.toNat + areaSize pages
              · simp [hg, h254, hint, h1, h2, throw, throwThe, MonadExceptOf.throw, bind,
                  Except.bind, pure, Except.pure] at ha
              · simp [hg, h254, hint, h1, h2, bind, Except.bind, pure, Except.pure] at ha
                subst ha
                exact ⟨gts, rfl, rfl, hok, by omega, hint, h1, by omega⟩
            · simp [hg, h254, hint, h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
                pure, Except.pure] at ha
          · simp [hg, h254, hint, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ha
  · simp [hok, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ha

/-- The area of the generator's program, by `usesArea`. -/
theorem area_of_usesArea {m : Module} {k : Nat} {fs : List (Nat × Function)}
    {header : UInt32} {pages : Nat} {limit : UInt32} {area : Option (List ValueType)}
    (hfs : (reachFrom m k).mapM (funcOf m) = .ok fs)
    (ha : areaOf m fs header pages limit = .ok area) :
    (usesArea m k = false → area = none) ∧
      (usesArea m k = true → ∃ gts, area = some gts ∧ globalTypesOf m = some gts ∧
        areaOk m pages = true ∧ gts.length ≤ 254 ∧ gts.all intType = true ∧
        header.toNat % 4 = 0 ∧ header.toNat + areaSize pages ≤ limit.toNat) := by
  unfold usesArea
  rw [hfs]
  refine ⟨fun h => ?_, fun h => areaOf_some h ha⟩
  rw [areaOf_none h] at ha
  cases ha
  rfl

/-! ## The program's layout -/

/-- What the simulation of a call of the step `k` needs of the program that `genProgram` gives
with the code of `udivmod64`, placed at `base`, a multiple of 4.  The step's function `f` comes
first among the functions `(k, f) :: fs'` that calls reach from `k`, with `s0.length + 1`
parameters and results of type `i64`.  The table `callee` of the functions' entries, laid out from
`first`, the address after `main`, gives the numbers of parameters and results `sig` from which
the generator computed the frames.  The addresses `S` that the functions share have the stack's
limit `limit` and the bias `biasOf m k s0`, and `DivAt` places the code of `udivmod64` at its
address.  Each function's code lies at its entry, a multiple of 4, the step's at `first`.  The
program has an area exactly when `usesArea m k` holds, at `header`, a multiple of 4, with the
module's globals, a memory with 32-bit addresses that `areaOk` accepts, and the stack's limit at
or above the area's end. -/
theorem program_layout {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr}
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) :
    ∃ (f : Function) (fs' : List (Nat × Function)) (area : Option (List ValueType))
      (sig : Nat → Option (Nat × Nat)) (first : UInt32) (callee : Table) (S : Shared),
      (reachFrom m k).mapM (funcOf m) = .ok ((k, f) :: fs') ∧ m.funcs[k]? = some f ∧
      f.params = List.replicate (s0.length + 1) .i64 ∧
      f.results = List.replicate (s0.length + 1) .i64 ∧
      areaOf m ((k, f) :: fs') header pages limit = .ok area ∧
      sig = sigIn (callTargets m k) ((k, f) :: fs') ∧
      first = after base (mainSize s0 (biasOf m k s0)) ∧
      callee = tableOf (callTargets m k) (entriesFrom sig first ((k, f) :: fs')) ∧
      S = progShared (endOf sig first ((k, f) :: fs')) header pages limit (biasOf m k s0) area ∧
      sigOf callee = sig ∧ S.limit = limit ∧ S.bias = biasOf m k s0 ∧ DivAt code S ∧
      (k, first, f.params, f.results) ∈ entriesFrom sig first ((k, f) :: fs') ∧
      (∀ x ∈ entriesFrom sig first ((k, f) :: fs'), ∃ f' fis, (x.1, f') ∈ (k, f) :: fs' ∧
        x.2.2 = (f'.params, f'.results) ∧ genFunction callee S x.2.1 f' = .ok fis ∧
        CodeAt code x.2.1 fis ∧ x.2.1.toNat % 4 = 0) ∧
      CodeAt code (after (endOf sig first ((k, f) :: fs'))
        (stubCount area + (udivmod64 (biasOf m k s0)).length)) (resetRoutine m header area) ∧
      (after (endOf sig first ((k, f) :: fs'))
        (stubCount area + (udivmod64 (biasOf m k s0)).length)).toNat % 4 = 0 ∧
      (usesArea m k = false → S.area = none) ∧
      (usesArea m k = true → ∃ A, S.area = some A ∧ A.header = header ∧
        A.pages = pages ∧ globalTypesOf m = some A.globals ∧ m.memIs64 = false ∧
        areaOk m pages = true ∧
        A.globals.length ≤ 254 ∧ A.globals.all intType = true ∧ header.toNat % 4 = 0 ∧
        header.toNat + areaSize pages ≤ limit.toNat) := by
  obtain ⟨f, fs', sig, b, hfs, hkf, hps, hrs, hsig, hb, hbias, main, fns, area, harea, hmain, hml,
    hfns, rfl⟩ := gen_program_entry hg
  subst hbias
  obtain ⟨hno, hyes⟩ := area_of_usesArea hfs harea
  generalize hfirst : after base (mainSize s0 (biasOf m k s0)) = first at hmain hfns
  have htab : sigOf (tableOf (callTargets m k) (entriesFrom sig first ((k, f) :: fs'))) = sig := by
    rw [sigOf_tableOf, hsig]
  have hcode' : CodeAt code base (main ++ (fns ++ (trapStubs area ++
      (udivmod64 (biasOf m k s0) ++ resetRoutine m header area)))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨-, hc1⟩ := CodeAt.append.mp hcode'
  rw [hml, ← after_eq, hfirst] at hc1
  obtain ⟨hcF, hc2⟩ := CodeAt.append.mp hc1
  have hal1 : first.toNat % 4 = 0 := by
    rw [← hfirst]
    exact after_mod4 hal _
  obtain ⟨hfsz, hend, hents⟩ := gen_functions htab hfns hcF hal1
  obtain ⟨-, hcDR⟩ := CodeAt.append.mp hc2
  rw [hfsz, length_trapStubs, ← after_eq, ← after_eq, ← hend] at hcDR
  obtain ⟨hcD, hcR⟩ := CodeAt.append.mp hcDR
  rw [← after_eq, after_after] at hcR
  have hdiv : DivAt code
      (progShared (endOf sig first ((k, f) :: fs')) header pages limit (biasOf m k s0) area) := by
    refine ⟨hcD, ?_, ?_⟩
    · show (after (endOf sig first ((k, f) :: fs')) (stubCount area)).toNat % 4 = 0
      rw [hend]
      exact after_mod4 (after_mod4 hal1 _) _
    · show biasOf m k s0 ≤ 2048
      rw [hb]
      exact progBias_le _ _ _
  refine ⟨f, fs', area, sig, first, _, _, hfs, hkf, hps, hrs, harea, hsig, rfl, rfl, rfl,
    htab, rfl, rfl, hdiv, by rw [entriesFrom]; exact List.mem_cons_self, hents, hcR,
    by rw [hend]; exact after_mod4 (after_mod4 hal1 _) _, fun h => by rw [hno h]; rfl,
    fun h => ?_⟩
  obtain ⟨gts, rfl, hgt, hok, hlen, hint, hhd, hlim⟩ := hyes h
  exact ⟨_, rfl, rfl, rfl, hgt, memIs64_of_areaOk hok, hok, hlen, hint, hhd, hlim⟩

/-- `main` and the reset routine of the generator's program, placed at `base`, a multiple of 4:
`main` is `genMain`'s code for the step after it and for the reset routine at `rst`, a multiple of
4 after `udivmod64`, whose code lies there, and the routine resets the globals exactly when
`usesArea m k` holds, whose types are then `i32`s and `i64`s. -/
theorem program_main {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {is : List Instr}
    (hg : genProgram m k s0 base limit dev header pages udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hal : base.toNat % 4 = 0) :
    ∃ (main : List Instr) (area : Option (List ValueType)) (rst : UInt32),
      genMain base (after base (mainSize s0 (biasOf m k s0))) rst dev (biasOf m k s0) s0 =
        .ok main ∧ main.length = mainSize s0 (biasOf m k s0) ∧ CodeAt code base main ∧
      CodeAt code rst (resetRoutine m header area) ∧ rst.toNat % 4 = 0 ∧
      area.isSome = usesArea m k ∧
      (usesArea m k = true → ∀ gts, globalTypesOf m = some gts → gts.all intType = true) := by
  obtain ⟨f, fs', sig, b, hfs, -, -, -, hsig, -, hbias, main, fns, area, harea, hmain, hml,
    hfns, rfl⟩ := gen_program_entry hg
  subst hbias
  obtain ⟨hno, hyes⟩ := area_of_usesArea hfs harea
  have htab : sigOf (tableOf (callTargets m k)
      (entriesFrom sig (after base (mainSize s0 (biasOf m k s0))) ((k, f) :: fs'))) = sig := by
    rw [sigOf_tableOf, hsig]
  have hcode' : CodeAt code base (main ++ (fns ++ (trapStubs area ++
      (udivmod64 (biasOf m k s0) ++ resetRoutine m header area)))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hcM, hc1⟩ := CodeAt.append.mp hcode'
  rw [hml, ← after_eq] at hc1
  obtain ⟨hcF, hc2⟩ := CodeAt.append.mp hc1
  have hal1 : (after base (mainSize s0 (biasOf m k s0))).toNat % 4 = 0 := after_mod4 hal _
  obtain ⟨hfsz, hend, -⟩ := gen_functions htab hfns hcF hal1
  obtain ⟨-, hcDR⟩ := CodeAt.append.mp hc2
  rw [hfsz, length_trapStubs, ← after_eq, ← after_eq, ← hend] at hcDR
  obtain ⟨-, hcR⟩ := CodeAt.append.mp hcDR
  rw [← after_eq, after_after] at hcR
  refine ⟨main, area, _, hmain, hml, hcM, hcR, by rw [hend]; exact after_mod4 (after_mod4 hal1 _) _,
    ?_, fun h gts hgt => ?_⟩
  · cases hu : usesArea m k
    · rw [hno hu]; rfl
    · obtain ⟨gts, rfl, -⟩ := hyes hu; rfl
  · obtain ⟨gts', rfl, hgt', -, -, hint, -⟩ := hyes h
    rw [hgt] at hgt'
    cases hgt'
    exact hint

end LeanExe.RV32
