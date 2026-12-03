module

public import Demos.Pump.Command

@[expose] public section

/-- Each successful read produces one flushed output line. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut counts := Demos.Pump.empty
  let mut lineNumber := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then return 0
    lineNumber := lineNumber + 1
    let row := ((line.dropSuffix "\n").dropSuffix "\r").copy
    let some (next, output) := Demos.Pump.step counts row | do
      (← IO.getStderr).putStrLn s!"line {lineNumber} must contain three comma-separated 0/1 flags"
      return 2
    counts := next
    stdout.putStrLn output
    stdout.flush
  return 0
