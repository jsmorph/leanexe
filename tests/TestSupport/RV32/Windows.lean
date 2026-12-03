module

public import Std.Data.HashMap
public import LeanExe.RV32.Image
public import LeanExe.RV32.Setup
public import LeanExe.RV32.Proof.Step
public import TestSupport.Bare.Req
public import TestSupport.M7.Crc
public import TestSupport.RV32.Cosim
public import Demos.Energy.Loop

@[expose] public section

/-!
Runs of programs that `LeanExe/RV32/Gen.lean` generates, in the model of
`LeanExe/RV32/Machine.lean`, with a far end that plays a UART's registers, and the instruction
counts of their windows, after the Cortex-M7's `tests/TestSupport/M7/Windows.lean`.  The programs
are the echo `usart3Tick`, function 9 of `reqCompiled.module`, from the state 3, the gateway
`gwTickUsart3`, function 34 of `gwCompiled.module`, from `gwInit`, and the CRC-32 step
`crcUsart3Tick` of `tests/TestSupport/M7/Crc.lean`, function 5 of `crcStepCompiled.module`, from
`crcInit`, whose requests name USART3's registers `USART_ISR`, `USART_RDR`, and `USART_TDR` by their
indices `0x1207`, `0x1209`, and `0x120A` in a window of words from `devBase`.  The gateway's frames
take more than 2 KiB, so its program has the bias 2,048, and the others have the bias 0.  The
CRC-32 step's table lies in linear memory, so its program has an area.

A run takes a `Layout`: the image's place, the platform, the stack's limit and top, which bound the
Normal memory that the run keeps, and the base of the device window.  For the echo, the gateway,
and the CRC-32 step, `ramLayout` places the image at `0x80000000` with `boot`, with SP at
`stackTop`, and its platform names the 1 MiB below `stackTop` as Normal memory and the 65,536 words
from `devBase` as devices.  A program with an area of `pages` pages has it at the base of the
Normal memory, with the stack's limit at its end, and its image places the area's setup of
`LeanExe/RV32/Setup.lean` after the setting of SP.  The run executes the image from its first
instruction with `exec`, the model's step after its fetch and decoding, with the decoding of every
address computed once, from a memory whose bytes are not 0, so that the setup's clearing of the
area shows in the run.  The model's registers and memory are functions, so the run keeps them in an
array and a byte array and writes each step's result back, the four bytes of a store among them.
For a load from a device word, the run passes `exec` the far end's answer as the device value.  The
far end shows a received byte in `USART_ISR` while input bytes remain and room in the transmitter,
except that the first status read before the first byte of each input record and the first before
the first byte of each output record show neither, and every fifth status read shows no room, so
that every kind of window occurs.  A read of `USART_RDR` takes the next input byte, and a write of
`USART_TDR` appends its low byte to the output.

At each arrival at the loop's head after the first, the run compares the words in `main`'s
outgoing area, read at x2 less the program's bias, with the words of the state that the step
computes in native Lean from the state and the value before the window, followed by the value that
the window's request read, or 0 after a write.  The run ends when the far end has sent every input
byte and received the expected number of output bytes.  For the echo it compares the output with
the input with bit 5 of each byte flipped, and for the CRC-32 step, on the bytes of `123456789`,
with the replies that `crc_check` states.  For a program with bounds on its windows, the run also
fails at the first window whose instructions exceed the bound of its kind.

`echo_covered`, `echo_noArea`, and `echo_stackBound` state, by the kernel's evaluation, that the
functions that the echo's step reaches use only the forms that the simulation's statement covers,
that its program has no area, and that a call of the step needs 360 bytes of stack.
`crc_covered` and `crc_setupOk` state that the CRC-32 step's functions use only the covered forms
and that its module fits the setup of an area of 1 page and of 5 pages.
-/

namespace TestSupport.RV32.Windows

open LeanExe.RV32 Wasm TestSupport.Bare

def stackTop : UInt32 := 0x80200000
def stackLimit : UInt32 := 0x80100000
def devBase : UInt32 := 0x40000000

/-- The image's layout: at `0x80000000`, with SP at `stackTop` and no initialization. -/
def boot : Boot := { org := 0x80000000, sp := stackTop, init := [] }

/-- The 1 MiB below `stackTop` as Normal memory, and the 65,536 device words from `devBase`. -/
def platform : Platform :=
  { normal := fun b => b - stackLimit < stackTop - stackLimit,
    device := fun a => a - devBase < 0x40000 }

/-- Where a run places an image: its layout, the platform, the stack's limit and top, which bound
the Normal memory that the run keeps, and the base of the device window. -/
structure Layout where
  boot : Boot
  platform : Platform
  limit : UInt32
  top : UInt32
  dev : UInt32

/-- The layout of the echo's, the gateway's, and the CRC-32 step's runs: the image at
`0x80000000`, the 1 MiB below `stackTop`, and the device window from `devBase`. -/
def ramLayout : Layout := { boot, platform, limit := stackLimit, top := stackTop, dev := devBase }

/-- A UART in a device window: the indices of its receive, transmit, and status registers, the
status bit set while the receiver holds a byte, and the status bits that equal `txRoom` while the
transmitter has room. -/
structure Port where
  rx : UInt64
  tx : UInt64
  status : UInt64
  rxFull : UInt64
  txMask : UInt64
  txRoom : UInt64

def usart3 : Port := ⟨0x1209, 0x120A, 0x1207, 0x20, 0x80, 0x80⟩

/-- The address of register `r` in the window from `dev`. -/
def regAddr (dev : UInt32) (r : UInt64) : UInt32 := dev + 4 * r.toUInt32

/-- A program with requests: its name, module, step's index, the step's state type, initial
state, words, and native step, its UART, the kind of a window from the state and the last value,
the bytes of an input record and of an output record, the input, the number of output bytes at
which the run ends, with the expected output when it is known, the layout of its run, the most
instructions of a window of each kind, when a bound is known, and the pages of the area of a
program with one, or 0. -/
structure Prog where
  name : String
  module : Module
  k : Nat
  G : Type
  s0 : G
  words : G → List UInt64
  tick : G → UInt64 → G × UInt64
  port : Port
  kind : G → UInt64 → String
  inRec : Nat
  outRec : Nat
  input : Array UInt8
  outBytes : Nat
  expected : Option (Array UInt8)
  layout : Layout := ramLayout
  bound : String → Option Nat := fun _ => none
  pages : Nat := 0

/-- The stack's limit of `P`'s image: the end of the area for a program with one, and the base of
the Normal memory otherwise. -/
def Prog.limit (P : Prog) : UInt32 :=
  if P.pages = 0 then P.layout.limit
  else P.layout.limit + UInt32.ofNat (LeanExe.areaSize P.pages)

/-- The boot of `P`'s image: its layout's, with the setup of the area before the initialization
for a program with one. -/
def Prog.boot (P : Prog) : Boot :=
  if P.pages = 0 then P.layout.boot
  else P.layout.boot.setup (setupCode P.layout.limit P.pages P.module)

/-- The instructions of `P`'s image. -/
def Prog.program (P : Prog) : GenM (List Instr) :=
  bootProgram P.boot P.module P.k (P.words P.s0) P.limit P.layout.dev
    (if P.pages = 0 then 0 else P.layout.limit) P.pages

/-- The kind of a window of the echo from its state and value. -/
def echoKind (p : Port) (s v : UInt64) : String :=
  match s &&& 255 with
  | 0 => if v &&& p.rxFull != 0 then "rxne" else "idle"
  | 1 => "byte"
  | 2 => if v &&& p.txMask == p.txRoom then "tx" else "txwait"
  | _ => "sent"

/-- The kind of a window of the gateway from its framing state and value. -/
def gwKind (p : Port) (f : Demos.Energy.GwFrame) (v : UInt64) : String :=
  if f.phase == 0 then (if v &&& p.rxFull != 0 then "rxne" else "idle")
  else if f.phase == 1 then
    (if f.nbyte < 7 then "byte" else if f.nword < 17 then "word" else "tick")
  else if f.phase == 2 then (if v &&& p.txMask == p.txRoom then "tx" else "txwait")
  else if f.nbyte < 7 then "sent" else if f.nword < 5 then "sentword" else "sentrecord"

/-- The echo of `usart3Tick` on the 256 byte values and 44 more. -/
def echoProg : Prog :=
  let input := (List.range 300).toArray.map fun k => (k * 37 % 256).toUInt8
  { name := "echo-usart3", module := reqCompiled.module, k := 9, G := UInt64, s0 := 3,
    words := fun s => [s], tick := usart3Tick, port := usart3, kind := echoKind usart3,
    inRec := 1, outRec := 1, input, outBytes := input.size,
    expected := some (input.map (· ^^^ 32)) }

/-- The bytes of a record of words, 8 to a word with the most significant first. -/
def recordBytes (ws : List UInt64) : List UInt8 :=
  ws.flatMap fun w => (List.range 8).reverse.map fun j => (w >>> (8 * j).toUInt64).toUInt8

/-- The gateway of `gwTickUsart3` on `n` input records of 18 words from SplitMix64, each word
below 2^16, which reach the gateway's checks of ranges and order. -/
def gwProg (n : Nat) : Prog :=
  let words := ((List.range (18 * n)).foldl (fun (r, out) _ =>
    let (w, r') := r.next; (r', out ++ [w % 65536])) ((⟨20261201⟩ : Rng), [])).2
  let input := (recordBytes words).toArray
  { name := "gateway-usart3", module := Demos.Energy.gwCompiled.module, k := 34,
    G := Demos.Energy.GwFrame, s0 := Demos.Energy.gwInit, words := Demos.Energy.gwWords,
    tick := Demos.Energy.gwTickUsart3, port := usart3, kind := gwKind usart3, inRec := 144,
    outRec := 48, input, outBytes := 48 * n, expected := none }

/-- The CRC-32 step `crcUsart3Tick` with an area of `pages` pages on the bytes of `123456789`, whose
replies `crc_check` states: the low bytes of the CRC-32 of each prefix. -/
def crcProg (pages : Nat) : Prog :=
  let input : Array UInt8 := #[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]
  { name := s!"crc-usart3-{pages}", module := TestSupport.M7.Crc.crcStepCompiled.module, k := 5,
    G := UInt64, s0 := TestSupport.M7.Crc.crcInit, words := fun s => [s],
    tick := TestSupport.M7.Crc.crcUsart3Tick, port := usart3, kind := echoKind usart3, inRec := 1,
    outRec := 1, input, outBytes := input.size,
    expected := some #[0xB7, 0xCD, 0xD2, 0xA3, 0x1C, 0x61, 0x9F, 0xAF, 0x26], pages }

/-- The far end: the input, the next input byte, the output, the input and output positions at
which a status read has shown neither a byte nor room, the number of status reads, and the value
that the last device read returned. -/
structure FarEnd where
  input : Array UInt8
  pos : Nat := 0
  output : Array UInt8 := #[]
  heldIn : Option Nat := none
  heldOut : Option Nat := none
  statusReads : Nat := 0
  last : UInt32 := 0

/-- The far end's answer to a word load from the device address `a`, and the far end after the
read. -/
def FarEnd.read (P : Prog) (f : FarEnd) (a : UInt32) : UInt32 × FarEnd :=
  let p := P.port
  if a = regAddr P.layout.dev p.status then
    let holdIn := f.pos % P.inRec = 0 ∧ f.heldIn ≠ some f.pos
    let holdOut := f.output.size % P.outRec = 0 ∧ f.heldOut ≠ some f.output.size ∨
      f.statusReads % 5 = 4
    let rx := f.pos < f.input.size ∧ !holdIn
    let v := (if rx then p.rxFull else 0).toUInt32 |||
      (if holdOut then p.txMask ^^^ p.txRoom else p.txRoom).toUInt32
    let heldIn := if holdIn then some f.pos else f.heldIn
    let heldOut := if holdOut then some f.output.size else f.heldOut
    (v, { f with last := v, heldIn, heldOut, statusReads := f.statusReads + 1 })
  else if a = regAddr P.layout.dev p.rx then
    let v := (f.input.getD f.pos 0).toUInt32
    (v, { f with last := v, pos := f.pos + 1 })
  else (0, { f with last := 0 })

/-- The counts of a run: the instructions of each kind of window, as the least and the most, the
bound of each kind that has one, the number of windows and of steps, the output, the number of
instructions of the image, its bias, the number of instructions of the area's setup, and the steps
from the first instruction to `main`'s entry. -/
structure Counts where
  kinds : Std.HashMap String (Nat × Nat) := {}
  bounds : Std.HashMap String Nat := {}
  windows : Nat := 0
  steps : Nat := 0
  output : Array UInt8 := #[]
  instrs : Nat := 0
  bias : Nat := 0
  setup : Nat := 0
  entry : Nat := 0

/-- The run of `P`'s image for at most `limit` steps, or the first difference from native Lean or
the first window above its kind's bound. -/
def runProg (P : Prog) (limit : Nat) : Except String Counts := do
  let L := P.layout
  let B := P.boot
  let s0 := P.words P.s0
  let is ← P.program
  let mut code : Std.HashMap UInt32 Instr := {}
  for (i, k) in is.zipIdx do
    code := code.insert (B.org + 4 * UInt32.ofNat k) i
  let b := biasOf P.module P.k s0
  let head := B.loopHead P.module P.k s0
  let size := (L.top - L.limit).toNat
  let mut ram := ByteArray.mk ((Array.range size).map fun j => (j * 167 + 89).toUInt8)
  let mut regs : Array UInt32 := Array.replicate 31 0
  let mut pc := B.org
  let mut far : FarEnd := { input := P.input }
  let setup := if P.pages = 0 then 0 else (setupCode L.limit P.pages P.module).length
  let mut counts : Counts := { instrs := is.length, bias := b, setup }
  let mut native : Option (P.G × UInt64) := none
  let mut since := 0
  for _ in [0:limit] do
    if pc = B.base then counts := { counts with entry := counts.steps }
    if pc = head then
      let base := regs[1]! - UInt32.ofNat b
      let word (o : Nat) : UInt64 :=
        let byte (j : Nat) : UInt64 :=
          (ram.get! (base + UInt32.ofNat (o + j) - L.limit).toNat).toUInt64
        (List.range 8).foldl (fun acc j => acc ||| byte j <<< (8 * j).toUInt64) 0
      let n := s0.length
      let got := (List.range (n + 1)).map fun i => word (8 * i)
      match native with
      | none =>
          if got ≠ s0 ++ [0] then throw s!"main's start left {got}"
          native := some (P.s0, 0)
      | some (g, v) =>
          let (g', q) := P.tick g v
          let v' := if q >>> 63 = 1 then 0 else far.last.toUInt64
          if got ≠ P.words g' ++ [v'] then
            throw s!"window {counts.windows}: {got}, native {P.words g' ++ [v']}"
          let kind := P.kind g v
          let (lo, hi) := counts.kinds.getD kind (since, since)
          let kinds := counts.kinds.insert kind (min lo since, max hi since)
          let bound := match counts.bounds.get? kind with
            | some x => some x
            | none => P.bound kind
          if let some x := bound then
            if x < since then
              throw s!"window {counts.windows}, {kind}: {since} instructions, above the bound {x}"
          let bounds := match bound with
            | some x => counts.bounds.insert kind x
            | none => counts.bounds
          counts := { counts with kinds, bounds, windows := counts.windows + 1 }
          native := some (g', v')
      since := 0
      if far.pos = P.input.size ∧ P.outBytes ≤ far.output.size then
        return { counts with output := far.output }
    let i ← match code.get? pc with
      | some i => pure i
      | none => throw s!"no instruction at {pc}"
    let st : State :=
      { regs := fun r => regs[r.val]!, pc,
        mem := fun a => if a - L.limit < UInt32.ofNat size then ram.get! (a - L.limit).toNat
          else 0,
        trace := [], reads := 0 }
    let (dev, far') := match i with
      | .lw _ rs1 imm =>
          let a := st.x rs1 + sext 12 imm.val
          if L.platform.device a then far.read P a else (0, far)
      | _ => (0, far)
    far := far'
    let t ← match exec L.platform (fun _ => dev) i st with
      | some t => pure t
      | none => throw s!"the model stops at {pc} on {repr (encode i)}"
    regs := Array.ofFn t.regs
    match i with
    | .sw _ rs1 imm7 imm5 =>
        let a := st.x rs1 + sext 12 (imm7.val * 32 + imm5.val)
        if a - L.limit < UInt32.ofNat size then
          for j in [0:4] do
            let c := a + UInt32.ofNat j
            ram := ram.set! (c - L.limit).toNat (t.mem c)
    | _ => pure ()
    for e in t.trace do
      match e with
      | .write a v =>
          if a = regAddr L.dev P.port.tx then
            far := { far with output := far.output.push v.toUInt8 }
      | .read _ _ => pure ()
    pc := t.pc
    since := since + 1
    counts := { counts with steps := counts.steps + 1 }
  throw s!"no end after {limit} steps, {far.pos} bytes read and {far.output.size} written"

/-- The functions that the echo's step reaches use only the forms that the simulation covers. -/
theorem echo_covered : reachCovered reqCompiled.module 9 = true := by decide +kernel

/-- The echo's program has no area. -/
theorem echo_noArea : usesArea reqCompiled.module 9 = false := by decide +kernel

/-- A call of the echo's step needs 360 bytes of stack. -/
theorem echo_stackBound : stackBound reqCompiled.module 9 = 360 := by decide +kernel

/-- The functions that the CRC-32 step reaches use only the forms that the simulation covers. -/
theorem crc_covered : reachCovered TestSupport.M7.Crc.crcStepCompiled.module 5 = true := by
  decide +kernel

/-- The CRC-32 step's module fits the setup of an area of 1 page and of 5 pages. -/
theorem crc_setupOk : setupOk TestSupport.M7.Crc.crcStepCompiled.module 1 = true ∧
    setupOk TestSupport.M7.Crc.crcStepCompiled.module 5 = true := by
  decide +kernel

end TestSupport.RV32.Windows
