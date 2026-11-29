module

public import Demos.Scheme.Semantics.Outcome

@[expose] public section

/-! The reference semantics in the world of `Ports.World`: the rules of `step`, except that a call
of a procedure of ports, input, and output follows `Ports.applyIO` in the world, and `load` reads
and expands its file, and the bytes of an outcome with the program's console output before its
text.  A run starts with the console input `inp` and a file system, or none.  Its bytes are the
status byte, the bytes written to the console's output port, and the text of the value or the
fault, which the executable's export `run` writes for a run whose input is empty and which has no
file system, and which an engine's session gives as the bytes its host writes to the console
followed by the outcome.

`load` (§6.10.4) reads the whole file, as the profile's choice states, and its data run as the
forms of a program in the top-level environment, above the caller's continuation, with their
syntax errors reached at their forms; a read error of the file ends the run before any of them.
The file's port has an identity of its own, closed before the forms run.  The forms run under a
frame `top`, which `step` halts at when its forms are done; `stepIO` returns their last value to
the caller instead, the only change of a rule of `step` in this module, which a program's frame
`top` at the bottom of the continuation never meets. -/

namespace Demos.Scheme.Semantics.Console

open Numeric Ports

mutual

/-- The displayed form of a value (§6.10.3), through at most `fuel` pairs on any path: the written
form, except that a string's characters and a character appear as themselves. -/
def displayVal (s : State) : Nat → Val → Option (List UInt8)
  | 0, _ => none
  | fuel + 1, v =>
    match v with
    | .char c => some [c]
    | .str _ ls _ => some (ls.map fun l => match s.read l with | .char c => c | _ => 0)
    | .pair a d _ =>
      match displayVal s fuel (s.read a), displayTail s fuel (s.read d) with
      | some x, some y => some (40 :: x ++ y)
      | _, _ => none
    | .vec _ ls _ =>
      match ls with
      | [] => some (bytes "#()")
      | l :: rest =>
        match displayVal s fuel (s.read l), displayElems s fuel (rest.map s.read) with
        | some x, some y => some (35 :: 40 :: x ++ y)
        | _, _ => none
    | _ => writeVal s (fuel + 1) v

/-- The displayed rest of a list after its first element, through the closing parenthesis. -/
def displayTail (s : State) : Nat → Val → Option (List UInt8)
  | 0, _ => none
  | _ + 1, .nil => some [41]
  | fuel + 1, .pair a d _ =>
    match displayVal s fuel (s.read a), displayTail s fuel (s.read d) with
    | some x, some y => some (32 :: x ++ y)
    | _, _ => none
  | fuel + 1, v => (displayVal s fuel v).map fun x => bytes " . " ++ x ++ [41]

/-- The displayed elements of a vector after its first, through the closing parenthesis. -/
def displayElems (s : State) : Nat → List Val → Option (List UInt8)
  | 0, _ => none
  | _ + 1, [] => some [41]
  | fuel + 1, v :: vs =>
    match displayVal s fuel v, displayElems s fuel vs with
    | some x, some y => some (32 :: x ++ y)
    | _, _ => none

end

/-- The printer of the ports family's rules: the written or the displayed form. -/
def print (display : Bool) (s : State) (v : Val) : Option (List UInt8) :=
  if display then displayVal s s.fuel v else writeVal s s.fuel v

/-- `load` of the file `path` with the continuation `k`. -/
def load (P : Profile) (path : List UInt8) (k : List Frame) (s : State) (w : World) :
    Config × World :=
  match w.files with
  | none => (.fault (.error .openFailed), w)
  | some fs =>
    match fs.lookup path with
    | none => (.fault (.error .openFailed), w)
    | some c =>
      let w := { w with next := w.next + 1, closed := w.next :: w.closed }
      match readAll (2 * c.length + 2) P 0 c [] with
      | .error (.error e q) => (.fault (.read e q), w)
      | .error (.restriction r) => (.fault (.restriction r), w)
      | .ok ds =>
        let (forms, s) := prepare ds s
        (.ret .unspecified (.top [] forms :: k) s, w)

/-- One rule of the machine in the world.  A frame `top` without forms left returns the value of
its last form to the frames below it, as `load`'s frame does, and halts only at the bottom of the
continuation, as the frame of a program does. -/
def stepIO (P : Profile) : Config × World → Config × World
  | (.ret v (.top [] [] :: f :: k) s, w) => (.ret v (f :: k) s, w)
  | (.apply (.proc _ (.prim (.ports op))) args k s, w) =>
    if !op.arity.accepts args.length then (.fault (.error .arity), w)
    else match op, args with
      | .load, [.str _ ls _] => load P (chars s ls) k s w
      | _, _ => applyIO print P op args k s w
  | (c, w) => (step P c, w)

/-- The configuration and the world after `n` rules, or the final configuration that an earlier
rule reached. -/
def runIO (P : Profile) : Nat → Config × World → Config × World
  | 0, cw => cw
  | n + 1, cw =>
    match cw.1 with
    | .halt .. | .fault .. => cw
    | _ => runIO P n (stepIO P cw)

/-- The bytes of a final configuration after the output `out`: the status byte, the output, and the
text of the value or the fault. -/
def renderWith (out : List UInt8) : Config → Option (List UInt8)
  | .halt v s => (writeVal s s.fuel v).map (0 :: out ++ ·)
  | .fault f =>
    match f.render with
    | b :: text => some (b :: out ++ text)
    | [] => none
  | _ => none

/-- The bytes of the run of a program for `n` rules with the console input `inp` and the file
system `files`, with the file system after the run, or `none` when the run has not ended. -/
def outcomeFiles (P : Profile) (n : Nat) (inp : List UInt8)
    (files : Option (List (List UInt8 × List UInt8))) (src : List UInt8) :
    Option (List UInt8) × Option (List (List UInt8 × List UInt8)) :=
  let cw := runIO P n (start P src, World.start inp files)
  (renderWith cw.2.out cw.1, cw.2.files)

/-- The bytes of the run of a program for `n` rules with the console input `inp` and no file
system, or `none` when the run has not ended. -/
def outcome (P : Profile) (n : Nat) (inp src : List UInt8) : Option (List UInt8) :=
  (outcomeFiles P n inp none src).1

end Demos.Scheme.Semantics.Console
