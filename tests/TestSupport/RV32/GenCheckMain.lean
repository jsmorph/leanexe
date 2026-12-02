module

public import TestSupport.RV32.GenCheck

@[expose] public section

/-!
The command `rv32-gen` of the test of the RV32IM generator's code for the operand forms and of
`udivmod64`.  `rv32-gen gen SEED N OUT` writes to OUT the harness of the forms' cases from the seed
SEED, with N drawn pairs for each binary form.  `rv32-gen check SEED N SERIAL` checks every result
line of the harness's UART output SERIAL against Lean's operations and the model, prints the first
differences, the number of agreeing cases of each form, the number of division cases on each
path of `udivmod64`, and a summary, and exits with status 1 when a line differs or cannot be
read, or when the output holds another number of result lines than the harness has cases.
-/

open TestSupport.RV32 TestSupport.RV32.GenCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", seed, n, out] =>
      match seed.toNat?, n.toNat? with
      | some s, some k =>
          match GenCheck.harness (UInt64.ofNat s) k with
          | .ok text =>
              IO.FS.writeFile out text
              IO.println (s!"rv32-gen: {(casesOf (UInt64.ofNat s) k).2.length} cases of " ++
                s!"{allForms.length} forms, seed {s}")
              return 0
          | .error e =>
              IO.eprintln s!"rv32-gen: {e}"
              return 1
      | _, _ =>
          IO.eprintln "rv32-gen: SEED and N must be natural numbers"
          return 2
  | ["check", seed, n, serial] =>
      match seed.toNat?, n.toNat? with
      | some s, some k =>
          let lines := (← IO.FS.lines serial).filter (·.startsWith "G ")
          match GenCheck.check (UInt64.ofNat s) k lines.toList with
          | .error e =>
              IO.println s!"rv32-gen: {e}"
              return 1
          | .ok (diffs, agree) =>
              for d in diffs.take 20 do
                IO.println s!"differ: {d}"
              let names := agree.toList.map (·.1) |>.toArray.qsort (· < ·)
              IO.println ("rv32-gen: agreeing cases by form: " ++
                ", ".intercalate (names.toList.map fun f => s!"{f} {agree.getD f 0}"))
              IO.println ("rv32-gen: division cases by path of udivmod64: " ++
                ", ".intercalate ((divPaths (UInt64.ofNat s) k).map fun (p, c) => s!"{p} {c}"))
              IO.println (s!"rv32-gen: {lines.size - diffs.length} of {lines.size} cases agree " ++
                "with Lean's operations and the model")
              return if diffs.isEmpty ∧ lines.size > 0 then 0 else 1
      | _, _ =>
          IO.eprintln "rv32-gen: SEED and N must be natural numbers"
          return 2
  | _ =>
      IO.eprintln "usage: rv32-gen gen SEED N OUT | rv32-gen check SEED N SERIAL"
      return 2
