# A proof about a value that a later argument fixes

A lemma may take a proof about a value that only a later argument determines, such as a proof about the program's tables when only the readiness hypothesis names them.  Lean elaborates the arguments of an application in order, so it elaborates the proof while the value is still a metavariable.  A term such as `List.mem_singleton.mp ht` then fails to unify with `tableAddr ?tables 0`, and the error has the form `Application type mismatch … expected to have type x ∈ [(tableAddr ?m 0, ?m[0])]`.

Make the value an explicit argument placed before the proof, as `Verified.ImplementsTables.call` takes `tables` before the proof that the entry's tables are among the program's.  A proof stated once as a named lemma at the concrete value avoids the problem as well, as `Library.Hashing.Crc.crc32c_table` does, and `Verified.tables_at` states the fact for a list of table indices.  A tactic block also elaborates, because Lean postpones it to the end of the application, but the explicit argument keeps the call readable and the error local.  A function given as a premise meets the same failure: `Verified.Examples.WasiReadAll.exec_message` takes `accepts`, a function over `host.exitTrap`, before the run that fixes its implicit host, so the argument `fun rejected => rejected.1` elaborates while the host is a metavariable and fails with `Invalid projection: Projection operates on types of the form C ...`, and `Verified.Examples.WasiReadAll.linux_exec_succeeded` names the host, `(host := linuxHost F L I replies)`.

A form of the generic call theorem that takes the tables from the readiness hypothesis, after the table proof, fails in this way at every call site.  `Library.Hashing.Sha256.sha256_call` passes `compiled.tables` and then `fun _ ht => ⟨0, by decide, List.mem_singleton.mp ht⟩`, and `Library.Numerics.Float64.Bessel.BesselBytes.y0_entry_call` passes `Verified.tables_at [0, 1, 4, 5, 2] (by decide) rfl`.  The `rfl` evaluates the sizes of the tables before the last index, so a declaration that uses it beyond the first table raises `maxRecDepth`, as the Bessel entries do.

When the later argument fixes a large literal, the unification can unfold the literal until it reaches the maximum recursion depth instead of failing at once.  `ClightN.Proof.program_to_n` of `LeanExe/Native/ClightN/Exec.lean` takes the check `progOk p.prog_defs p.prog_main S = true` before the execution that names the program `p`, and in the SHA-256 instance of N the unification of `?p.prog_defs` with the definitions of the file's program unfolded the program's literal past `maxRecDepth`.  `ClightN.Proof.terminates_n` of `LeanExe/Native/ClightN/Instance.lean`, through which the instances reach `program_to_n`, therefore supplies the program by name: `program_to_n (p := fileProgram fd fm)`.

A large literal reaches the limit in a comparison without a metavariable as well.  A record that a definition reads from a table, such as `Demos.LineRating.Words.profileOf` of the test lines' table `Demos.LineRating.line`, has fields of the form `tab[k]!.toNat`.  A term whose type states one form where the other is expected makes the elaborator compare them, as `(profileOf line k).ambMax` with `line[5]!.toNat`.  When the literal holds hundreds of words, the comparison stops with `maximum recursion depth has been reached`, and `rfl` on the equation of the two forms fails in the same way, while `decide +kernel` proves the equation.  With the limit raised until the comparison passes, `set_option diagnostics true` reports `List.rec` and `HAdd.hAdd` unfolded about once for each word of the literal, so the comparison computes the literal's length, and `unfold` of the record's definition before `rfl` does not avoid it.

Two restatements keep the comparison away from the literal.  A lemma over a variable table makes the comparison cheap, and the concrete theorem applies it, with the facts that need the literal's values proved by `decide +kernel`.  `Demos.LineRating.Spec.coolCoeff_angle_zero` and `Demos.LineRating.Rate.inputValid_admits` take the table as a variable, and `Demos.LineRating.Theorems.line_low_wind` and `Demos.LineRating.Theorems.input_admits` apply them to the test lines, as `Demos.LineRating.Theorems.line_valid` proves the table's validity by `decide +kernel`.  A field of a validity condition stated in the record's terms matches the expected type as it stands.  `Demos.LineRating.Words.InputValid` states its ambient condition with `(profileOf tab (lineOf xs)).ambMin` and `(snapshotOf xs).ambLow`, so `Demos.LineRating.Network.Theorems.network_safe` and `Demos.LineRating.Network.Wscc.network_wscc_safe` pass it to the network specification's safety theorems without the comparison.  Where the comparison happens inside a generated or table proof that cannot be restated, `set_option maxRecDepth 100000 in` raises the limit for the declaration, as `Demos.LineRating.Module.check_call` and `Demos.LineRating.Module.checkWscc_call` do, and as `Demos/LineRating/Verified.lean` does for its compilation.

The reproduction, a record of one field that a definition reads from a literal of 150 words, gives the results of its comments in a file that starts with `module` and in one without the module header.  The section "Measurements of the VKB reproductions" of `Demos/LineRating/journal.md` records these runs, the diagnostics, and the lengths at which `rfl` passes and fails:

```lean
module

@[expose] public section

structure Rec where
  a : Nat

def recOf (t : Array UInt64) : Rec where
  a := t[1]!.toNat

def big : Array UInt64 := #[
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]

-- Fails: maximum recursion depth has been reached.
theorem field_rfl : (recOf big).a = (big)[1]!.toNat := rfl

-- Passes.
theorem field_kernel : (recOf big).a = (big)[1]!.toNat := by decide +kernel

-- Passes.
theorem recOf_a (t : Array UInt64) : (recOf t).a = t[1]!.toNat := rfl

-- Passes.
theorem field_lemma : (recOf big).a = (big)[1]!.toNat := recOf_a big

-- Fails: maximum recursion depth has been reached.
theorem field_hyp (h : (big)[1]!.toNat ≤ 5) : (recOf big).a ≤ 5 := h

-- Passes.
theorem field_rw (h : (big)[1]!.toNat ≤ 5) : (recOf big).a ≤ 5 := by
  rw [recOf_a]
  exact h

-- Passes.
set_option maxRecDepth 2000 in
theorem field_raised : (recOf big).a = (big)[1]!.toNat := rfl

-- Fails: maximum recursion depth has been reached.
theorem field_unfold : (recOf big).a = (big)[1]!.toNat := by
  unfold recOf
  rfl
```
