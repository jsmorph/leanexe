# A record bound to an `if` and then used twice

A definition may bind a record with array fields to an `if` whose branches return the record or a call that changes it, and then pass the record to a function that only reads it before it moves the record into a result.  The reflector then spends more heartbeats on the definition than the Scheme interpreter's compile allows each definition, and the command stops with `(deterministic) timeout at whnf, maximum number of heartbeats has been reached`.

Move the `if` into a listed function of its own and bind the record to that function's call.  `Demos.Scheme.Machine.saveActive` holds the `if`, and `Demos.Scheme.Machine.switchInput` binds its result, reads it through `Demos.Scheme.Machine.portBytes`, and moves it into the pair through `Demos.Scheme.Machine.switchedState`.  The form below, with `Demos.Scheme.Machine.saveInput` and the machine record of `Demos/Scheme/Machine/State.lean`, exhausted 3,000,000 heartbeats in `verified_compile`, while each of its parts compiled alone within 1,000,000: the `if` that returns the record, the pair of the read and the moved record, and a pair of two parameters.  `Demos.Scheme.Machine.switchInput` in the form above compiled within the same limit.

```lean
def switchB (m : Machine) (inp : LeanExe.Bytes) : Machine × LeanExe.Bytes :=
  let a := m.inPort
  let m := if a == 0 || portClosed m a then m else saveInput m inp
  let bytes := portBytes m
  (switchedState m, bytes)
```
