module

public import TestSupport.RV32.Windows

@[expose] public section

/-!
The command `rv32-windows` of the run of the RV32IM back end's echo in the model.  `rv32-windows
echo` runs the image of `usart3Tick` from `tests/TestSupport/RV32/Windows.lean` on the 256 byte
values and 44 more, compares every window's results with native Lean and the output with the
input with bit 5 of each byte flipped, prints the least and the most instructions of each kind of
window, and exits with status 1 on a difference.
-/

open TestSupport.RV32.Windows

def main (args : List String) : IO UInt32 := do
  match args with
  | ["echo"] =>
      let input := (List.range 300).toArray.map fun k => (k * 37 % 256).toUInt8
      match runEcho input 2000000 with
      | .error e =>
          IO.println s!"rv32-windows: {e}"
          return 1
      | .ok c =>
          let want := input.map (· ^^^ 32)
          for (k, (lo, hi)) in c.kinds.toList.toArray.qsort (fun a b => a.1 < b.1) do
            IO.println s!"rv32-windows: {k}: {lo} to {hi} instructions"
          IO.println (s!"rv32-windows: an image of {c.instrs} instructions, {c.windows} windows, " ++
            s!"{c.steps} steps, {c.output.size} bytes written for {input.size} read")
          if c.output ≠ want then
            IO.println "rv32-windows: the output differs from the input with bit 5 flipped"
            return 1
          IO.println ("rv32-windows: every window agrees with native Lean, and every reply is " ++
            "the byte with bit 5 flipped")
          return 0
  | _ =>
      IO.eprintln "usage: rv32-windows echo"
      return 2
