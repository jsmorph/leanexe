module

public import LeanExe.RV32.Parts
public import LeanExe.RV32.Proof.Boot
public import LeanExe.RV32.Proof.Layout

@[expose] public section

/-!
The checks of `LeanExe/RV32/Parts.lean` give the generator's program and its bytes, after
`LeanExe/M7/Proof/Parts.lean`.  `slice_append` joins the bytes of two adjacent slices of a number,
and `genFunctions_slices` joins the parts of the functions, from each function's code at its
entry and the sizes `ns`, into the code that `genFunctions` returns.  With the sizes,
`entriesFrom` and `endOf` give the layout that the parts assume, and the table's numbers of
parameters and results are those of the functions.  `genProgram_parts` concludes, for a program
whose functions do not access the area, from the literal facts that `reachedOk` and `biasOk`
check, that `genProgram` succeeds with code whose bytes are a slice of the number.  The reset
routine of such a program is `JALR x0, 0(x1)` alone, which the tail's part holds.
-/

namespace LeanExe.RV32

open Wasm LeanExe.CallGraph LeanExe.FileNat

/-! ## Bytes -/

/-- The bytes of `l1 ++ l2` are those of the number `n` from byte `o` when the bytes of `l1` are
those from `o` and the bytes of `l2` those that follow. -/
theorem slice_append {l1 l2 : List UInt8} {n o : Nat}
    (h1 : natOfBytes l1 = n / 256 ^ o % 256 ^ l1.length)
    (h2 : natOfBytes l2 = n / 256 ^ (o + l1.length) % 256 ^ l2.length) :
    natOfBytes (l1 ++ l2) = n / 256 ^ o % 256 ^ (l1 ++ l2).length := by
  rw [List.length_append, natOfBytes_append, h1, h2, Nat.pow_add 256 l1.length l2.length,
    Nat.mod_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem imageBytes_append (a b : List Instr) :
    imageBytes (a ++ b) = imageBytes a ++ imageBytes b := by
  simp [imageBytes, List.flatMap_append]

theorem length_imageBytes (is : List Instr) : (imageBytes is).length = 4 * is.length := by
  rw [imageBytes_eq, length_wordBytes, List.length_map]

theorem sliceOk_ok {g : GenM (List Instr)} {n off len : Nat} (h : sliceOk g n off len = true) :
    ∃ is, g = .ok is ∧ (imageBytes is).length = len ∧
      natOfBytes (imageBytes is) = n / 256 ^ off % 256 ^ len := by
  unfold sliceOk at h
  split at h
  · rename_i is
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨is, rfl, by rw [length_imageBytes]; exact h.1, by
      rw [natOfBytes_imageBytes]; exact h.2⟩
  · cases h

/-! ## The layout from the sizes -/

theorem find_entriesOfSizes (j : Nat) : ∀ (a : UInt32) (fs : List (Nat × Function))
    (ns : List Nat), ns.length = fs.length →
    ((entriesOfSizes a fs ns).find? (·.1 = j)).map (fun x => (x.2.2.1.length, x.2.2.2.length)) =
      (fs.find? (·.1 = j)).map (fun x => (x.2.params.length, x.2.results.length))
  | _, [], _, _ => rfl
  | _, _ :: _, [], h => by simp at h
  | a, (j', f) :: rest, _ :: ns, h => by
      by_cases hj : j' = j
      · simp [entriesOfSizes, hj]
      · simp only [entriesOfSizes, List.find?_cons, hj, decide_false]
        exact find_entriesOfSizes j _ rest ns (by simpa using h)

/-- The table of the layout from the sizes gives the numbers of parameters and results of the
functions. -/
theorem sigOf_tableOf_sizes (targets : List Nat) (a : UInt32) (fs : List (Nat × Function))
    (ns : List Nat) (h : ns.length = fs.length) :
    sigOf (tableOf targets (entriesOfSizes a fs ns)) = sigIn targets fs := by
  funext j
  simp only [sigOf, tableOf, sigIn]
  split
  · rw [Option.map_map]
    exact find_entriesOfSizes j a fs ns h
  · rfl

/-- With the functions' sizes, `entriesFrom` and `endOf` give the layout from the sizes. -/
theorem entriesFrom_sizes (sig : Nat → Option (Nat × Nat)) :
    ∀ (a : UInt32) (fs : List (Nat × Function)) (ns : List Nat),
      fs.map (fun x => functionSize sig x.2) = ns →
      entriesFrom sig a fs = entriesOfSizes a fs ns ∧ endOf sig a fs = after a ns.sum
  | a, [], ns, h => by
      subst h
      refine ⟨rfl, ?_⟩
      rw [List.map_nil, List.sum_nil, after_eq, Nat.mul_zero, show UInt32.ofNat 0 = 0 from rfl,
        UInt32.add_zero]
      rfl
  | a, (j, f) :: rest, ns, h => by
      subst h
      obtain ⟨h1, h2⟩ := entriesFrom_sizes sig (after a (functionSize sig f)) rest _ rfl
      simp only [entriesFrom, entriesOfSizes, List.map_cons, List.sum_cons]
      rw [endOf_cons, h1, h2, after_after]
      exact ⟨rfl, rfl⟩

/-! ## The functions -/

/-- The code of the functions `fs` that `genFunctions` lays out from `a` with the sizes `ns` has
the bytes of `n` from byte `o` when each function's size is its entry of `ns` and its code at its
entry has the bytes that follow those of the functions before it. -/
theorem genFunctions_slices {callee : Table} {S : Shared} {n : Nat} :
    ∀ (fs : List (Nat × Function)) (ns : List Nat) (a : UInt32) (o : Nat),
      ns.length = fs.length →
      (∀ i (h1 : i < fs.length) (h2 : i < ns.length),
        functionSize (sigOf callee) fs[i].2 = ns[i] ∧
        sliceOk (genFunction callee S (after a (ns.take i).sum) fs[i].2) n
          (o + 4 * (ns.take i).sum) (4 * ns[i]) = true) →
      ∃ fns, genFunctions callee S a fs = .ok fns ∧ (imageBytes fns).length = 4 * ns.sum ∧
        natOfBytes (imageBytes fns) = n / 256 ^ o % 256 ^ (4 * ns.sum)
  | [], ns, a, o, hl, _ => by
      have : ns = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      exact ⟨[], rfl, rfl, by
        rw [show 4 * ([] : List Nat).sum = 0 from rfl, Nat.pow_zero, Nat.mod_one]; rfl⟩
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | (j, f) :: rest, s :: ns, a, o, hl, h => by
      obtain ⟨hs, h0⟩ := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, List.sum_nil, Nat.mul_zero,
        Nat.add_zero] at hs h0
      rw [show after a 0 = a by rw [after_eq]; simp] at h0
      obtain ⟨is1, h1, hl1, hn1⟩ := sliceOk_ok h0
      have hrest : ∀ i (h1 : i < rest.length) (h2 : i < ns.length),
          functionSize (sigOf callee) rest[i].2 = ns[i] ∧
          sliceOk (genFunction callee S (after (after a s) (ns.take i).sum) rest[i].2) n
            (o + 4 * s + 4 * (ns.take i).sum) (4 * ns[i]) = true := by
        intro i hi1 hi2
        have := h (i + 1) (by simp; omega) (by simp; omega)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at this
        rw [after_after, show o + 4 * s + 4 * (ns.take i).sum = o + 4 * (s + (ns.take i).sum) by
          omega]
        exact this
      obtain ⟨fns, hf, hlf, hnf⟩ :=
        genFunctions_slices rest ns (after a s) (o + 4 * s) (by simpa using hl) hrest
      have hlen1 : is1.length = functionSize (sigOf callee) f := by
        rw [length_imageBytes] at hl1
        omega
      refine ⟨is1 ++ fns, ?_, ?_, ?_⟩
      · simp only [genFunctions]
        rw [except_bind_ok]
        refine ⟨is1, h1, ?_⟩
        simp only [hlen1, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hs, except_bind_ok]
        exact ⟨fns, hf, rfl⟩
      · rw [imageBytes_append, List.length_append, hl1, hlf, List.sum_cons]
        omega
      · rw [imageBytes_append, List.sum_cons,
          show 4 * (s + ns.sum) = (imageBytes is1 ++ imageBytes fns).length by
            rw [List.length_append, hl1, hlf]; omega]
        exact slice_append (by rw [hl1]; exact hn1) (by rw [hl1, hlf]; exact hnf)

theorem functionsPartOk_iff {m : Module} {s0 : List UInt64} {base limit header : UInt32}
    {pages b : Nat} {fsIdx targets ns : List Nat} {n off lo hi : Nat} :
    functionsPartOk m s0 base limit header pages b fsIdx targets ns n off lo hi = true ↔
      ∀ i, lo ≤ i → i < hi →
        functionPartOk m s0 base limit header pages b fsIdx targets ns n off i = true := by
  simp only [functionsPartOk, List.all_eq_true, List.mem_range'_1]
  constructor
  · intro h i h1 h2
    exact h i ⟨h1, by omega⟩
  · intro h i hi
    exact h i hi.1 (by omega)

/-- The parts of the functions from `lo` to `mid` and from `mid` to `hi` give those from `lo` to
`hi`. -/
theorem functionsPartOk_append {m : Module} {s0 : List UInt64} {base limit header : UInt32}
    {pages b : Nat} {fsIdx targets ns : List Nat} {n off lo mid hi : Nat}
    (h1 : functionsPartOk m s0 base limit header pages b fsIdx targets ns n off lo mid = true)
    (h2 : functionsPartOk m s0 base limit header pages b fsIdx targets ns n off mid hi = true) :
    functionsPartOk m s0 base limit header pages b fsIdx targets ns n off lo hi = true := by
  rw [functionsPartOk_iff] at h1 h2 ⊢
  intro i hl hh
  by_cases hm : i < mid
  · exact h1 i hl hm
  · exact h2 i (by omega) hh

/-! ## The program -/

/-- `genProgram` from its parts, for a program whose functions do not access the area, with its
call targets `targets` and its bias `b`. -/
theorem genProgram_of {m : Module} {k : Nat} {s0 : List UInt64} {base limit dev header : UInt32}
    {pages : Nat} {div : Nat → List Instr} {fs : List (Nat × Function)} {targets : List Nat}
    {b : Nat} {main fns : List Instr}
    (hfs : (reachFrom m k).mapM (funcOf m) = .ok fs) (ht : callTargets m k = targets)
    (hb : progBias (sigIn targets fs) fs (s0.length + 1) = b)
    (hen : ((entriesFrom (sigIn targets fs) (after base (mainSize s0 b)) fs).find?
        (·.1 = k)).map (·.2) =
      some (after base (mainSize s0 b), List.replicate (s0.length + 1) .i64,
        List.replicate (s0.length + 1) .i64))
    (hA : fnsArea fs = false)
    (hmain : genMain base (after base (mainSize s0 b))
      (after (endOf (sigIn targets fs) (after base (mainSize s0 b)) fs)
        (stubCount none + (div b).length)) dev b s0 = .ok main)
    (hml : main.length = mainSize s0 b)
    (hfns : genFunctions (tableOf targets
        (entriesFrom (sigIn targets fs) (after base (mainSize s0 b)) fs))
      (progShared (endOf (sigIn targets fs) (after base (mainSize s0 b)) fs) header pages limit b
        none)
      (after base (mainSize s0 b)) fs = .ok fns) :
    genProgram m k s0 base limit dev header pages div =
      .ok (main ++ fns ++ trapStubs none ++ div b ++ resetRoutine m header none) := by
  unfold genProgram
  rw [except_bind_ok]
  refine ⟨fs, hfs, ?_⟩
  dsimp only
  rw [ht, hb]
  split
  · rename_i e ps rs heq
    have h2 := heq.symm.trans hen
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [and_self, ↓reduceIte]
    rw [except_bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [except_bind_ok]
    refine ⟨none, areaOf_none hA, ?_⟩
    rw [except_bind_ok]
    refine ⟨main, hmain, ?_⟩
    simp only [hml, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [except_bind_ok]
    exact ⟨fns, hfns, rfl⟩
  · rename_i heq
    exact absurd (heq.symm.trans hen) (by simp)

/-- The program of step `k` of `m` from the state `s0` at `base`, from its parts at byte `off` of
the number `n`, the literal facts of its reached functions `fsIdx`, their call targets `targets`,
and its bias `b`, and the functions' sizes `ns`: `genProgram` succeeds, and its code's bytes are
those of `n` from `off`. -/
theorem genProgram_parts {m : Module} {k : Nat} {s0 : List UInt64}
    {base limit dev header : UInt32} {pages : Nat} {div : Nat → List Instr}
    {fsIdx targets ns : List Nat} {b n off len : Nat}
    (hr : reachedOk m k fsIdx targets = true) (hb : biasOk m s0 fsIdx targets b = true)
    (hmain : mainPartOk m k s0 base dev b fsIdx ns div n off = true)
    (hlen : ns.length = (fnsOf m fsIdx).length)
    (hfun : functionsPartOk m s0 base limit header pages b fsIdx targets ns n off 0 ns.length =
      true)
    (htail : tailPartOk s0 b ns div n off len = true) :
    ∃ is, genProgram m k s0 base limit dev header pages div = .ok is ∧
      (imageBytes is).length = 4 * (mainSize s0 b + ns.sum) + len ∧
      natOfBytes (imageBytes is) = n / 256 ^ off % 256 ^ (4 * (mainSize s0 b + ns.sum) + len) := by
  simp only [reachedOk, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨hreach, htargets⟩ := hr
  unfold mainPartOk at hmain
  split at hmain
  · rename_i x rest hfs
    obtain ⟨j, f⟩ := x
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmain
    obtain ⟨⟨⟨⟨hjk, hps⟩, hrs⟩, hA⟩, hm⟩ := hmain
    replace hA : fnsArea ((j, f) :: rest) = false := by simpa using hA
    subst hjk
    have hbias :
        progBias (sigIn targets ((j, f) :: rest)) ((j, f) :: rest) (s0.length + 1) = b := by
      unfold biasOk at hb
      rw [hfs] at hb
      simpa using hb
    -- `main`
    obtain ⟨mc, hgm, hml, hmn⟩ := sliceOk_ok hm
    rw [except_bind_ok] at hgm
    obtain ⟨main, hgen, hif⟩ := hgm
    have hmain' : main.length = mainSize s0 b ∧ main = mc := by
      split at hif
      · rename_i hl
        exact ⟨hl, except_pure_ok.mp hif⟩
      · exact absurd hif except_throw_ok
    obtain ⟨hmlen, rfl⟩ := hmain'
    -- the functions
    have hreach' : fnsOf m fsIdx = (j, f) :: rest := by simp [fnsOf, hfs]
    rw [hreach'] at hlen
    generalize hfsd : ((j, f) :: rest : List (Nat × Function)) = fs at hfs hlen hreach' hA hbias
    have hsig := sigOf_tableOf_sizes targets (after base (mainSize s0 b)) fs ns hlen
    have hparts : ∀ i (h1 : i < fs.length) (h2 : i < ns.length),
        functionSize (sigOf (tableOf targets
          (entriesOfSizes (after base (mainSize s0 b)) fs ns))) fs[i].2 = ns[i] ∧
        sliceOk (genFunction (tableOf targets
            (entriesOfSizes (after base (mainSize s0 b)) fs ns))
            (progShared (after (after base (mainSize s0 b)) ns.sum) header pages limit b none)
            (after (after base (mainSize s0 b)) (ns.take i).sum) fs[i].2) n
          (off + 4 * mainSize s0 b + 4 * (ns.take i).sum) (4 * ns[i]) = true := by
      intro i h1 h2
      have := (functionsPartOk_iff.mp hfun) i (Nat.zero_le _) h2
      simp only [functionPartOk, hreach', List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Bool.and_eq_true, beq_iff_eq] at this
      rw [show off + 4 * mainSize s0 b + 4 * (ns.take i).sum =
        off + 4 * (mainSize s0 b + (ns.take i).sum) by omega]
      exact this
    obtain ⟨fns, hfns, hlf, hnf⟩ := genFunctions_slices fs ns (after base (mainSize s0 b))
      (off + 4 * mainSize s0 b) hlen hparts
    have hsizes : fs.map (fun x => functionSize (sigIn targets fs) x.2) = ns := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      have := (hparts i (by simpa using h1) h2).1
      rw [hsig] at this
      simp only [List.getElem_map]
      exact this
    obtain ⟨hent, hend⟩ := entriesFrom_sizes _ (after base (mainSize s0 b)) fs ns hsizes
    -- the tail
    obtain ⟨tl, htl, hll, hnl⟩ := sliceOk_ok (by unfold tailPartOk at htail; exact htail)
    rw [except_pure_ok] at htl
    subst htl
    have hen : ((entriesFrom (sigIn targets fs) (after base (mainSize s0 b)) fs).find?
        (·.1 = j)).map (·.2) =
        some (after base (mainSize s0 b), List.replicate (s0.length + 1) .i64,
          List.replicate (s0.length + 1) .i64) := by
      subst hfsd
      simp [entriesFrom, hps, hrs]
    have hrr : resetRoutine m header none = [.jalr 0 ra 0] := rfl
    refine ⟨main ++ fns ++ trapStubs none ++ div b ++ resetRoutine m header none,
      genProgram_of (by rw [hreach]; exact hfs) htargets hbias hen hA (by rw [hend]; exact hgen)
        hmlen (by rw [hent, hend]; exact hfns), ?_, ?_⟩
    · rw [hrr, List.append_assoc, List.append_assoc, List.append_assoc, imageBytes_append,
        imageBytes_append, List.length_append, List.length_append, hml, hlf,
        ← List.append_assoc, hll]
      omega
    · rw [hrr, List.append_assoc, List.append_assoc, List.append_assoc, imageBytes_append,
        imageBytes_append, ← List.append_assoc (trapStubs none),
        show 4 * (mainSize s0 b + ns.sum) + len = (imageBytes main ++ (imageBytes fns ++
            imageBytes (trapStubs none ++ div b ++ [.jalr 0 ra 0]))).length by
          simp only [List.length_append, hml, hlf, hll]; omega]
      refine slice_append (by rw [hml]; exact hmn) (slice_append (by rw [hml, hlf]; exact hnf) ?_)
      rw [hml, hlf, hll, show off + 4 * mainSize s0 b + 4 * ns.sum =
        off + 4 * (mainSize s0 b + ns.sum) by omega]
      exact hnl
  · cases hmain

end LeanExe.RV32
