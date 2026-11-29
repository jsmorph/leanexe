module

public import Demos.Scheme.Semantics.Value

@[expose] public section

/-! The rules of the family `Demos.Scheme.Semantics.Ports.Op`, the procedures of ports, input,
and output, which `Demos.Scheme.Semantics.applyPrim` reaches.  The family's operations, arities,
and names are in `Demos/Scheme/Semantics/Syntax.lean`.

The rules act on a world: the bytes written to the console's output port, in order, the bytes of
the console's input port that no procedure has consumed, with the offset of the first of them in
the input, a file system, which maps names to contents and is absent for the export `run`, the
file ports opened so far, the identities of the closed ports, and the identity of the next file
port.  The console's input port is `.port 1 true` and its output port `.port 2 false`, and file
ports have the identities from 3 on, which no two ports share.  A port for input holds the
contents of its file when it was opened, and a port for output writes its bytes to the end of its
file at each call, after `open-output-file` made the file empty.

`applyIO` takes the printer as its parameter `print`, since the printer of
`Demos/Scheme/Semantics/Outcome.lean` comes after the rules in the order of the modules, and
`Demos/Scheme/Semantics/Console.lean` supplies it, runs the rules in the world, and takes `load`,
which reads and expands a file through functions that also come after the rules.  `apply`, which
the rules of `step` reach, is `applyIO` with an empty input, no file system, and a printer that
writes nothing, in a world that each call starts afresh.  `step` alone therefore gives a
program's value or fault without its output only for a program that closes no port and writes no
circular structure: there a closed console port reads again, and a circular write returns, where
the call repeats without end in the world.  `Console.outcome` gives the meaning of every program.
An input port holds the contents that its file had when the port was opened.
`call-with-input-file` and `call-with-output-file` call their procedure with the new port under a
frame `arg` whose operator is the procedure `closeReturn`, which closes the port when the
procedure returns and returns its value; a continuation that re-enters the procedure after the
return finds the port closed, and closing it again has no effect (§6.10.1). -/

namespace Demos.Scheme.Semantics.Ports

/-- A file port: its identity, its direction, the name of its file, and for input the bytes not
yet consumed, with the offset of the first in the file. -/
structure FilePort where
  id : Nat
  input : Bool
  path : List UInt8
  inp : List UInt8
  pos : Nat

/-- The world of the rules. -/
structure World where
  out : List UInt8
  inp : List UInt8
  pos : Nat
  files : Option (List (List UInt8 × List UInt8))
  ports : List FilePort
  closed : List Nat
  next : Nat

/-- The world before a run with the console input `inp` and the file system `files`. -/
def World.start (inp : List UInt8) (files : Option (List (List UInt8 × List UInt8)) := none) :
    World :=
  ⟨[], inp, 0, files, [], [], 3⟩

/-- The input of the port `id` not yet consumed, with the offset of its first byte. -/
def World.source (w : World) (id : Nat) : List UInt8 × Nat :=
  if id == 1 then (w.inp, w.pos)
  else match w.ports.find? (·.id == id) with
    | some p => (p.inp, p.pos)
    | none => ([], 0)

/-- The world after the input of the port `id` was consumed up to the offset `pos`, with the
rest `inp`. -/
def World.consume (w : World) (id : Nat) (inp : List UInt8) (pos : Nat) : World :=
  if id == 1 then { w with inp := inp, pos := pos }
  else { w with ports := w.ports.map fun p => if p.id == id then { p with inp := inp, pos := pos } else p }

/-- The world after the bytes `t` were written to the output port `id`. -/
def World.emit (w : World) (id : Nat) (t : List UInt8) : World :=
  if id == 2 then { w with out := w.out ++ t }
  else match w.ports.find? (·.id == id), w.files with
    | some p, some fs =>
      { w with files := some (fs.map fun (n, c) => if n == p.path then (n, c ++ t) else (n, c)) }
    | _, _ => w

/-- The world after the port `id` was closed. -/
def World.close (w : World) (id : Nat) : World :=
  if w.closed.contains id then w else { w with closed := id :: w.closed }

/-- The new port for the file `path`, for input or output, with the world after its opening, or
`none` when the file cannot be opened: when the world has no file system, or, for input, no file
of that name. -/
def World.openFile (w : World) (path : List UInt8) (input : Bool) : Option (Val × World) :=
  match w.files with
  | none => none
  | some fs =>
    let id := w.next
    if input then
      match fs.lookup path with
      | some c => some (.port id true, { w with next := id + 1, ports := ⟨id, true, path, c, 0⟩ :: w.ports })
      | none => none
    else
      let fs := if fs.any (·.1 == path) then fs.map fun (n, c) => if n == path then (n, []) else (n, c)
        else fs ++ [(path, [])]
      some (.port id false, { w with next := id + 1, files := some fs, ports := ⟨id, false, path, [], 0⟩ :: w.ports })

/-- The bytes of a string's characters in the store. -/
def chars (s : State) (ls : List Loc) : List UInt8 := ls.map fun l => match s.read l with | .char c => c | _ => 0

/-- An input procedure's rule on the open input port `id`: `read`, `read-char`, or `peek-char`. -/
def input (P : Numeric.Profile) (op : Op) (id : Nat) (k : List Frame) (s : State) (w : World) :
    Config × World :=
  let (inp, pos) := w.source id
  if op == .read then
    let (p, bs) := skipAtmosphere false pos inp
    match bs with
    | [] => (.ret .eof k s, w.consume id [] p)
    | _ =>
      match readDatum (2 * bs.length + 2) P p bs with
      | .ok (d, p', rest) =>
        let (v, s) := s.ofDatum true d
        (.ret v k s, w.consume id rest p')
      | .error (.error e q) => (.fault (.read e q), w)
      | .error (.restriction r) => (.fault (.restriction r), w)
  else
    match inp with
    | [] => (.ret .eof k s, w)
    | c :: rest =>
      if c ≥ 128 then (.fault (.read .badByte pos), w)
      else if op == .readChar then (.ret (.char c) k s, w.consume id rest (pos + 1))
      else (.ret (.char c) k s, w)

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`, in the
world `w`.  `print display s v` is the written form of `v` (§6.10.3), its displayed form when
`display` holds, or `none` for a value whose form does not end, a circular structure, whose call
then repeats without end.  `read` gives fresh mutable storage to the datum it reads (§6.10.2),
and the end of a port's input gives the end-of-file object.  A byte above 127 is a read error,
since the profile's characters are ASCII.  `readDatum` spends two units of its fuel on each
opening parenthesis, which it reads in two calls, so `read` gives it twice the input's length and
more, which no datum exhausts.  A port argument must be a port of the procedure's direction, and
an open one.  `load` here is a file that cannot be opened, since `Console.stepIO` takes it. -/
def applyIO (print : Bool → State → Val → Option (List UInt8)) (P : Numeric.Profile) (op : Op)
    (args : List Val) (k : List Frame) (s : State) (w : World) : Config × World :=
  let closed (id : Nat) : Config × World := (.fault (.error .closedPort), w)
  match op, args with
  | .write, v :: rest | .display, v :: rest =>
    match rest with
    | [] | [.port _ false] =>
      let id := match rest with | [.port id _] => id | _ => 2
      if w.closed.contains id then closed id
      else match print (op == .display) s v with
        | some t => (.ret .unspecified k s, w.emit id t)
        | none => (.apply (primVal (.ports op)) args k s, w)
    | _ => (.fault (.error .wrongType), w)
  | .writeChar, [.char c] | .writeChar, [.char c, .port _ false] =>
    let id := match args with | [_, .port id _] => id | _ => 2
    if w.closed.contains id then closed id else (.ret .unspecified k s, w.emit id [c])
  | .newline, [] | .newline, [.port _ false] =>
    let id := match args with | [.port id _] => id | _ => 2
    if w.closed.contains id then closed id else (.ret .unspecified k s, w.emit id [10])
  | .readChar, [] | .peekChar, [] | .read, [] =>
    if w.closed.contains 1 then closed 1 else input P op 1 k s w
  | .readChar, [.port id true] | .peekChar, [.port id true] | .read, [.port id true] =>
    if w.closed.contains id then closed id else input P op id k s w
  | .isEofObject, [v] => (.ret (.bool (match v with | .eof => true | _ => false)) k s, w)
  | .currentInputPort, [] => (.ret (.port 1 true) k s, w)
  | .currentOutputPort, [] => (.ret (.port 2 false) k s, w)
  | .isInputPort, [v] => (.ret (.bool (match v with | .port _ true => true | _ => false)) k s, w)
  | .isOutputPort, [v] => (.ret (.bool (match v with | .port _ false => true | _ => false)) k s, w)
  | .openInputFile, [.str _ ls _] | .openOutputFile, [.str _ ls _] =>
    match w.openFile (chars s ls) (op == .openInputFile) with
    | some (p, w) => (.ret p k s, w)
    | none => (.fault (.error .openFailed), w)
  | .callWithInputFile, [.str _ ls _, f] | .callWithOutputFile, [.str _ ls _, f] =>
    if !isProc f then (.fault (.error .wrongType), w)
    else match w.openFile (chars s ls) (op == .callWithInputFile) with
      | some (p, w) => (.apply f [p] (.arg (primVal (.ports .closeReturn)) [p] [] [] :: k) s, w)
      | none => (.fault (.error .openFailed), w)
  | .closeInputPort, [.port id true] | .closeOutputPort, [.port id false] =>
    (.ret .unspecified k s, w.close id)
  | .closeReturn, [.port id _, v] => (.ret v k s, w.close id)
  | .load, [.str _ _ _] => (.fault (.error .openFailed), w)
  | _, _ => (.fault (.error .wrongType), w)

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`, in a
world with an empty input and no file system, whose output no one observes. -/
def apply (P : Numeric.Profile) (op : Op) (args : List Val) (k : List Frame) (s : State) :
    Config :=
  (applyIO (fun _ _ _ => some []) P op args k s (World.start [])).1

end Demos.Scheme.Semantics.Ports
