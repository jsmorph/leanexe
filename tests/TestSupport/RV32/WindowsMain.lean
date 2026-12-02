module

public import TestSupport.RV32.Windows

@[expose] public section

/-!
The command `rv32-windows` of the runs of the RV32IM back end's programs in the model.
`rv32-windows echo` runs the image of `usart3Tick` from `tests/TestSupport/RV32/Windows.lean` on
the 256 byte values and 44 more, and `rv32-windows gateway` the image of `gwTickUsart3` on six
input records.  Each compares every window's results with native Lean, the echo's output also with
the input with bit 5 of each byte flipped, prints the image's size and bias and the least and the
most instructions of each kind of window, and exits with status 1 on a difference.
-/

open TestSupport.RV32.Windows

def report (P : Prog) (limit : Nat) : IO UInt32 := do
  match runProg P limit with
  | .error e =>
      IO.println s!"rv32-windows: {P.name}: {e}"
      return 1
  | .ok c =>
      for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
        IO.println s!"rv32-windows: {P.name}: {k}: {lo} to {hi} instructions"
      IO.println (s!"rv32-windows: {P.name}: an image of {c.instrs} instructions with the bias " ++
        s!"{c.bias}, {c.windows} windows, {c.steps} steps, {c.output.size} bytes written for " ++
        s!"{P.input.size} read")
      match P.expected with
      | some want =>
          if c.output ≠ want then
            IO.println s!"rv32-windows: {P.name}: the output differs from the expected bytes"
            return 1
      | none => pure ()
      IO.println s!"rv32-windows: {P.name}: every window agrees with native Lean"
      return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["echo"] => report echoProg 2000000
  | ["gateway"] => report (gwProg 6) 100000000
  | _ =>
      IO.eprintln "usage: rv32-windows echo | rv32-windows gateway"
      return 2
