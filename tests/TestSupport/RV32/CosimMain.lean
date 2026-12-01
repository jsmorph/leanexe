module

public import Std.Data.HashMap
public import TestSupport.RV32.Cosim

@[expose] public section

/-!
The command `rv32-cosim` of the co-simulation of the RV32IM model.  `rv32-cosim gen SEED PER_FORM
OUT` writes to OUT the harness of PER_FORM cases of each of the model's forms and of the fixed
cases of `fixedForms`, from the seed SEED.  `rv32-cosim check SERIAL` checks every case line of
the harness's UART output SERIAL against the model, prints the first differences, the number of
agreeing cases of each form, and a summary, and exits with status 1 when a line differs or cannot
be checked, or when the output holds no case line or fewer than COUNT, when COUNT is given.
-/

open TestSupport.RV32

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", seed, perForm, out] =>
      match seed.toNat?, perForm.toNat? with
      | some s, some n =>
          IO.FS.writeFile out (harness (UInt64.ofNat s) n)
          IO.println (s!"rv32-cosim: {n * formCount + fixedForms.length} cases, {n} of each " ++
            s!"of {formCount} forms and {fixedForms.length} fixed, seed {s}")
          return 0
      | _, _ =>
          IO.eprintln "rv32-cosim: SEED and PER_FORM must be natural numbers"
          return 2
  | "check" :: serial :: rest =>
      let want := match rest with
        | [c] => c.toNat?
        | _ => none
      let lines := (← IO.FS.lines serial).filter (·.startsWith "C ")
      let mut bad := 0
      let mut shown := 0
      let mut agree : Std.HashMap String Nat := {}
      for line in lines do
        match checkLine line with
        | .ok (form, []) => agree := agree.insert form (agree.getD form 0 + 1)
        | .ok (_, diffs) =>
            bad := bad + 1
            if shown < 20 then
              shown := shown + 1
              IO.println s!"differ: case {(line.splitOn " ")[1]!}: {"; ".intercalate diffs}"
        | .error e =>
            bad := bad + 1
            if shown < 20 then
              shown := shown + 1
              IO.println s!"unchecked: {e}"
      let forms := agree.toList.map (·.1) |>.toArray.qsort (· < ·)
      IO.println ("rv32-cosim: agreeing cases by form: " ++
        ", ".intercalate (forms.toList.map fun f => s!"{f} {agree.getD f 0}"))
      IO.println (s!"rv32-cosim: {lines.size - bad} of {lines.size} cases of {forms.size} forms " ++
        "agree with the model")
      let complete := match want with
        | some c => lines.size = c
        | none => true
      if !complete then
        IO.println s!"rv32-cosim: the output holds {lines.size} case lines, not {rest.headD ""}"
      return if bad = 0 ∧ lines.size > 0 ∧ complete then 0 else 1
  | _ =>
      IO.eprintln "usage: rv32-cosim gen SEED PER_FORM OUT | rv32-cosim check SERIAL [COUNT]"
      return 2
