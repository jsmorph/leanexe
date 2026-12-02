module

public import Demos.Scheme.Semantics.Value

@[expose] public section

/-! The rules of the family `Demos.Scheme.Semantics.Ports.Op`, the procedures of ports, input,
and output, which `Demos.Scheme.Semantics.applyPrim` reaches.  The family's operations, arities,
and names are in `Demos/Scheme/Semantics/Syntax.lean`.

The rules act on the console's world: the bytes written to the current output port, in order, and
the bytes of the current input port that no procedure has consumed, with the offset of the first
of them in the input.  `applyIO` takes the printer as its parameter `print`, since the printer of
`Demos/Scheme/Semantics/Outcome.lean` comes after the rules in the order of the modules, and
`Demos/Scheme/Semantics/Console.lean` supplies it and runs the rules in the world.  `apply`, which
the rules of `step` reach, is `applyIO` with an empty input and a printer that writes nothing, so
`step` alone gives a program's value or fault without its output, except that a write of a
circular structure returns there, where the call repeats without end in the console's world.

No value is a port: the current input port and the current output port are the console's, and a
call with an explicit port argument meets the essential arity and signals *wrong type*. -/

namespace Demos.Scheme.Semantics.Ports

/-- The console's world: the output so far, the input not yet consumed, and the offset of its
first byte in the input. -/
structure World where
  out : List UInt8
  inp : List UInt8
  pos : Nat

/-- The world before a run with the console input `inp`. -/
def World.start (inp : List UInt8) : World := ⟨[], inp, 0⟩

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`, in the
world `w`.  `print display s v` is the written form of `v` (§6.10.3), its displayed form when
`display` holds, or `none` for a value whose form does not end, a circular structure, whose call
then repeats without end.  `read` gives fresh mutable storage to the datum it reads (§6.10.2),
and the end of the input gives the end-of-file object.  A byte above 127 is a read error, since
the profile's characters are ASCII.  `readDatum` spends two units of its fuel on each opening
parenthesis, which it reads in two calls, so `read` gives it twice the input's length and more,
which no datum exhausts. -/
def applyIO (print : Bool → State → Val → Option (List UInt8)) (P : Numeric.Profile) (op : Op)
    (args : List Val) (k : List Frame) (s : State) (w : World) : Config × World :=
  match op, args with
  | .write, [v] | .display, [v] =>
    match print (op == .display) s v with
    | some t => (.ret .unspecified k s, { w with out := w.out ++ t })
    | none => (.apply (primVal (.ports op)) args k s, w)
  | .writeChar, [.char c] => (.ret .unspecified k s, { w with out := w.out ++ [c] })
  | .newline, [] => (.ret .unspecified k s, { w with out := w.out ++ [10] })
  | .readChar, [] | .peekChar, [] =>
    match w.inp with
    | [] => (.ret .eof k s, w)
    | c :: rest =>
      if c ≥ 128 then (.fault (.read .badByte w.pos), w)
      else if op == .readChar then (.ret (.char c) k s, { w with inp := rest, pos := w.pos + 1 })
      else (.ret (.char c) k s, w)
  | .read, [] =>
    let (p, bs) := skipAtmosphere false w.pos w.inp
    match bs with
    | [] => (.ret .eof k s, { w with inp := [], pos := p })
    | _ =>
      match readDatum (2 * bs.length + 2) P p bs with
      | .ok (d, p', rest) =>
        let (v, s) := s.ofDatum true d
        (.ret v k s, { w with inp := rest, pos := p' })
      | .error (.error e q) => (.fault (.read e q), w)
      | .error (.restriction r) => (.fault (.restriction r), w)
  | .isEofObject, [v] => (.ret (.bool (match v with | .eof => true | _ => false)) k s, w)
  | _, _ => (.fault (.error .wrongType), w)

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`, in a
world with an empty input whose output no one observes. -/
def apply (P : Numeric.Profile) (op : Op) (args : List Val) (k : List Frame) (s : State) :
    Config :=
  (applyIO (fun _ _ _ => some []) P op args k s (World.start [])).1

end Demos.Scheme.Semantics.Ports
