module

public import Demos.Scheme.Semantics.Outcome

@[expose] public section

/-! The reference semantics in the console's world: the rules of `step`, except that a call of a
procedure of ports, input, and output follows `Ports.applyIO` in the world, and the bytes of an
outcome with the program's output before its text.  A run starts with the console input `inp`.
Its bytes are the status byte, the bytes written to the current output port, and the text of the
value or the fault, which the executable's export `run` writes for a run whose input is empty, and
which an engine's session gives as the bytes its host writes followed by the outcome. -/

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

/-- One rule of the machine in the world. -/
def stepIO (P : Profile) : Config × World → Config × World
  | (.apply (.proc _ (.prim (.ports op))) args k s, w) =>
    if op.arity.accepts args.length then applyIO print P op args k s w
    else (.fault (.error .arity), w)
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

/-- The bytes of the run of a program for `n` rules with the console input `inp`, or `none` when
the run has not ended. -/
def outcome (P : Profile) (n : Nat) (inp src : List UInt8) : Option (List UInt8) :=
  let cw := runIO P n (start P src, World.start inp)
  renderWith cw.2.out cw.1

end Demos.Scheme.Semantics.Console
