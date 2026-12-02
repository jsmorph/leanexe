module

public import LeanExe.RV32.Proof.Machine
public import LeanExe.RV32.Gen
public import LeanExe.ProofKit.Typed
public import Interpreter.Wasm.Semantics

@[expose] public section

/-!
The relation of the simulation between a Talos frame and a state of the RV32IM model, at a point of
a function's code whose operand stack has a known height, after `LeanExe/M7/Proof/Relation.lean` and
`LeanExe/M7/Proof/Store.lean`.  Every value lies in a slot of 8 bytes relative to SP, the frame's
base `State.base b`, which x2 exceeds by the program's bias `b`, its low word first: the value at
height `h`, counted from the bottom, in the operand slot of `h`, a parameter in the caller's
outgoing area above the frame, and a declared local that the body names in its slot of the frame.
`SlotRel` relates a Talos value to the slot's words: an `i32` in the low word with a high word of 0,
an `i64` as its low and high words.  `FrameOk` states that SP is a multiple of 4, that the frame and
the parameters above it are `Ram` below 2^32, and that the stack's limit lies from 4096 up to SP, at
least `divFrame` bytes below it, with `Ram` from it to SP, so that `udivmod64` has its 16 bytes
below SP.  Each takes the program's bias.  `StoreRel` places Talos's store in the area.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

/-- The byte at `a` is Normal memory and no device's. -/
def Ram (P : Platform) (a : UInt32) : Prop := P.normal a = true ∧ P.device a = false

/-- A word load or store at `a` reads or writes memory. -/
def WordOk (P : Platform) (a : UInt32) : Prop :=
  a % 4 = 0 ∧ P.device a = false ∧ P.mapped a 4 = true

/-- The words `lo` and `hi` of a slot hold the Talos value `v`. -/
def SlotRel : Value → UInt32 → UInt32 → Prop
  | .i32 x, lo, hi => lo = x ∧ hi = 0
  | .i64 x, lo, hi => lo = x.toUInt32 ∧ hi = (x >>> 32).toUInt32
  | _, _, _ => False

/-- The slot at the offset `o` from SP, for the bias `b`, holds `v`. -/
def ValAt (b : Nat) (s : State) (o : Nat) (v : Value) : Prop :=
  SlotRel v (load32 s.mem (s.base b + UInt32.ofNat o))
    (load32 s.mem (s.base b + UInt32.ofNat (o + 4)))

/-- The two words of the slot at the offset `o` from SP, for the bias `b`, have in `t` the values
that they have in `s`, where `t` has the x2 of `s`. -/
def SlotSame (b : Nat) (s t : State) (o : Nat) : Prop :=
  load32 t.mem (s.base b + UInt32.ofNat o) = load32 s.mem (s.base b + UInt32.ofNat o) ∧
    load32 t.mem (s.base b + UInt32.ofNat (o + 4)) = load32 s.mem (s.base b + UInt32.ofNat (o + 4))

/-- The offset from SP of the operand slot of height `h`. -/
def Frame.opAt (fr : Frame) (h : Nat) : Nat := 8 * (fr.out + fr.named.length + h)

/-- The frame at SP, for the bias `b`, of a function whose layout `fr` gives, above the stack's
limit `lim`. -/
structure FrameOk (P : Platform) (b : Nat) (fr : Frame) (lim : UInt32) (s : State) : Prop where
  aligned : s.base b % 4 = 0
  ram : ∀ j < fr.size + 8 * fr.params, Ram P (s.base b + UInt32.ofNat j)
  fits : (s.base b).toNat + fr.size + 8 * fr.params ≤ 4294967296
  limit : 4096 ≤ lim.toNat ∧ lim.toNat + divFrame ≤ (s.base b).toNat
  below : ∀ j < (s.base b).toNat - lim.toNat, Ram P (lim + UInt32.ofNat j)

/-- The relation at a point of a function whose frame, locals' types, and shared addresses `E`
gives, with an operand stack of the types `σs`, top first: the operand slots hold the values of
the stack, the slots of the parameters and of the named locals hold their values, which have
their types, and the frame satisfies `FrameOk`. -/
structure Inv (P : Platform) (E : Env) (σs : List ValueType) (sl : Locals) (s : State) :
    Prop where
  height : sl.values.length ≤ E.frame.height
  stack : ∀ h v, sl.values.reverse[h]? = some v → ValAt E.bias s (E.frame.opAt h) v
  count : (sl.params ++ sl.locals).length = E.localTypes.length
  locals : ∀ i v o, (sl.params ++ sl.locals)[i]? = some v → E.frame.localOff i = some o →
    ValAt E.bias s o v
  ltypes : ∀ i v t o, (sl.params ++ sl.locals)[i]? = some v → E.localTypes[i]? = some t →
    E.frame.localOff i = some o → HasType t v
  frame : FrameOk P E.bias E.frame E.limit s
  types : Typed σs sl.values

/-- The word of the return address's slot and every byte from the end of the parameters up keep
in `t` their values in `s`, for the frame `fr` at the base `base`. -/
structure BodyKeeps (fr : Frame) (base : UInt32) (s t : State) : Prop where
  ra : load32 t.mem (base + UInt32.ofNat fr.lrOff) = load32 s.mem (base + UInt32.ofNat fr.lrOff)
  above : ∀ a : UInt32, base.toNat + fr.size + 8 * fr.params ≤ a.toNat → t.mem a = s.mem a

/-- The operand slots of the heights below `h0`, for the bias `b`, keep in `t` their words in
`s`. -/
def Below (b : Nat) (fr : Frame) (h0 : Nat) (s t : State) : Prop :=
  ∀ h < h0, SlotSame b s t (fr.opAt h)

/-- The machine holds Talos's store `st` in the area at `area`, below the stack's limit `lim`: the
memory's size less 8 in the word at `area`, global `i`, of the type `gts[i]`, in the slot at
`area + 8 (i + 1)`, and byte `j` of the memory at `area + 4096 + j` for every `j` below `cap` pages.
The memory's cap is `cap` pages, below 65536, and it holds at least 1 page, and the globals are at
most 254, whose slots the 12-bit offsets from `area` reach. -/
structure StoreRel (P : Platform) (area lim : UInt32) (cap : Nat) (gts : List ValueType)
    {α : Type} (st : Store α) (s : State) : Prop where
  caps : st.memoryCaps = [cap]
  cap_lt : cap < 65536
  glen : gts.length ≤ 254
  pages : 1 ≤ st.mem.pages ∧ st.mem.pages ≤ cap
  size : load32 s.mem area = UInt32.ofNat (st.mem.pages * 65536 - 8)
  types : Typed gts st.globals.globals
  globals : ∀ i (hi : i < st.globals.globals.length),
    SlotRel st.globals.globals[i] (load32 s.mem (area + UInt32.ofNat (8 * (i + 1))))
      (load32 s.mem (area + UInt32.ofNat (8 * (i + 1) + 4)))
  bytes : ∀ j < cap * 65536, s.mem (area + UInt32.ofNat (4096 + j)) = st.mem.bytes j
  ram : ∀ j < areaSize cap, Ram P (area + UInt32.ofNat j)
  below : area.toNat + areaSize cap ≤ lim.toNat

end LeanExe.RV32
