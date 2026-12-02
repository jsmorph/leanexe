module

public import LeanExe.A64.Isla.Trace
public import LeanExe.RV32.Machine

@[expose] public section

/-!
The traces that Isla computes for the forms of `LeanExe/RV32/Machine.lean` from the RISC-V Sail
model, `sail-riscv`, as a relation between states of the model.  The syntax, the values, the
operators, and the reader `isla_trace%` are those of `LeanExe/A64/Isla/Trace.lean`, whose
documentation describes them, and the semantics follows the A64 semantics there, with the changes
that the RISC-V state needs.

The registers `x1` to `x31` of the Sail model are the model's x1 to x31, and `PC` is the model's
program counter.  Every other register, among them `nextPC`, lies outside the model, in `σ`.  The
harness `isla_footprint_rv32` of `tests/isla/sail-riscv-rv32.diff` writes `nextPC` with `PC + 4`
before the execution and `PC` with `nextPC` after it, so a trace writes the program counter itself
and a path ends with the model's state as the trace leaves it.

1. A read of `k` bytes at the physical address `a` is a device read when `k` is 4, `a` is below
   2^32, and the platform names `a` a device address: its value must be the next value of the
   device sequence `δ`, and the model's state records the access and counts the read.  A write of
   4 bytes there appends a write event.  Every other read and write below 2^32 concerns the bytes
   of the model's memory, and one from 2^32 ends the path in `fail`.  A trace's memory event carries
   no memory type, so the platform decides which accesses are device accesses.
2. The reader reads no vector primitive of these traces, since `rX` of the Sail model, which
   `tests/isla/rv32-traces.sh` linearizes, reads the registers one by one.
-/

namespace LeanExe.RV32.Isla

open LeanExe.A64.Isla (Base RVal Exp Event Trace Footprint Opcode Fields Val Vars Sys acc upd)

/-- The registers `x1` to `x31` of the Sail model with their indices in `State.regs`. -/
def gprs : List (String × Nat) :=
  [("x1", 0), ("x2", 1), ("x3", 2), ("x4", 3), ("x5", 4), ("x6", 5), ("x7", 6), ("x8", 7),
    ("x9", 8), ("x10", 9), ("x11", 10), ("x12", 11), ("x13", 12), ("x14", 13), ("x15", 14),
    ("x16", 15), ("x17", 16), ("x18", 17), ("x19", 18), ("x20", 19), ("x21", 20), ("x22", 21),
    ("x23", 22), ("x24", 23), ("x25", 24), ("x26", 25), ("x27", 26), ("x28", 27), ("x29", 28),
    ("x30", 29), ("x31", 30)]

/-- A part of the model's state that a register access names. -/
inductive Part where
  | x (i : Nat)
  | pc

/-- The part of the model's state that the register `r` at the accessor path `al` names. -/
def part (r : String) : List String → Option Part
  | [] => if r = "PC" then some .pc else (gprs.lookup r).map .x
  | _ :: _ => none

/-- Register x(i + 1) of the state, and 0 from 31. -/
def regIdx (s : State) (i : Nat) : UInt32 := if h : i < 31 then s.regs ⟨i, h⟩ else 0

/-- Register `k` below 32: 0 for x0, and x`k` otherwise, as `rX` of the Sail model reads it. -/
def xIdx (s : State) (k : Nat) : UInt32 := if k = 0 then 0 else regIdx s (k - 1)

/-- The state after `wX` of the Sail model writes `v` to register `k` below 32: no change for x0. -/
def setXIdx (s : State) (k : Nat) (v : UInt32) : State :=
  if k = 0 then s else { s with regs := fun j => if j.val + 1 = k then v else s.regs j }

/-- The value of a part, a bit vector of width 32. -/
def partGet (s : State) : Part → Val
  | .x i => .bits 32 (regIdx s i).toNat
  | .pc => .bits 32 s.pc.toNat

/-- The state with a part set to `v`, `none` when `v` is not a bit vector of width 32. -/
def partPut (s : State) : Part → Val → Option State
  | .x i, .bits 32 n => some { s with regs := fun j => if j.val = i then .ofNat n else s.regs j }
  | .pc, .bits 32 n => some { s with pc := .ofNat n }
  | _, _ => none

/-- The value of the register `r` at the accessor path `al`: the model's part that they name, or
else the part at `al` of the register outside the model. -/
def regGet (s : State) (σ : Sys) (r : String) (al : List String) : Option Val :=
  match part r al with
  | some p => some (partGet s p)
  | none => σ.get r al

/-- The state and registers after writing `x` to the register `r` at the accessor path `al`.  A
whole register outside the model takes `x` whether or not `σ` holds it. -/
def regSet (s : State) (σ : Sys) (r : String) (al : List String) (x : Val) :
    Option (State × Sys) :=
  match part r al with
  | some p => (partPut s p x).map (·, σ)
  | none =>
    match al with
    | [] => some (s, σ.set r x)
    | _ :: _ => (σ r).bind fun w => (upd al w x).map fun w' => (s, σ.set r w')

/-- The value of an expression, `none` when an operator does not apply to its arguments. -/
def eval (s : State) (σ : Sys) (ρ : Vars) : Exp → Option Val
  | .base b => b.eval ρ
  | .reg r al => regGet s σ r al
  | .un o e => (eval s σ ρ e).bind o.apply
  | .bin o a b =>
    match eval s σ ρ a, eval s σ ρ b with
    | some x, some y => o.apply x y
    | _, _ => none
  | .ite c a b =>
    match eval s σ ρ c, eval s σ ρ a, eval s σ ρ b with
    | some (.bool k), some (.bits w x), some (.bits w' y) =>
      if w = w' then some (.bits w (cond k x y)) else none
    | some (.bool k), some (.bool x), some (.bool y) => some (.bool (cond k x y))
    | some (.bool k), some (.enum x), some (.enum y) => some (.enum (cond k x y))
    | _, _, _ => none

/-- The number whose base-256 digits, the lowest first, are the `k` bytes of `m` from `a`. -/
def bytes (m : UInt32 → UInt8) (a : UInt32) : Nat → Nat
  | 0 => 0
  | k + 1 => (m a).toNat + 256 * bytes m (a + 1) k

/-- The memory `m` with the `k` bytes from `a` set to the base-256 digits of `x`, the lowest
first: the byte at `b` takes digit `(b - a).toNat` when that is below `k`. -/
def writeBytes (m : UInt32 → UInt8) (a : UInt32) (x k : Nat) : UInt32 → UInt8 :=
  fun b => if (b - a).toNat < k then .ofNat (x / 256 ^ (b - a).toNat) else m b

/-- An access of `k` bytes at the physical address `a` below 2^32 is a device access: a word at an
address that the platform names a device address. -/
def device (P : Platform) (a k : Nat) : Bool := k == 4 && P.device (.ofNat a)

/-- The state after a device read of the value `v` at `a`. -/
def devRead (s : State) (a v : UInt32) : State :=
  { s with trace := s.trace ++ [.read a v], reads := s.reads + 1 }

/-- The state after a device write of the value `v` at `a`. -/
def devWrite (s : State) (a v : UInt32) : State := { s with trace := s.trace ++ [.write a v] }

/-- How a path of a trace ends: in a state of the model and the registers outside it, or in
failure. -/
inductive Outcome where
  | done (s : State) (σ : Sys)
  | fail

mutual

/-- Some path of the trace from the state `s`, the registers `σ`, and the variables `ρ` ends in the
outcome `o`, for the platform `P` and the device values `δ`. -/
def run (P : Platform) (δ : Nat → UInt32) : Trace → Vars → State → Sys → Outcome → Prop
  | .done, _, s, σ, o => o = .done s σ
  | .cases ts, ρ, s, σ, o => runSome P δ ts ρ s σ o
  | .event (.declare x (.bv w)) t, ρ, s, σ, o =>
    match ρ x with
    | none => ∃ n, n < 2 ^ w ∧ run P δ t (ρ.set x (.bits w n)) s σ o
    | some (.bits w' n) => if w' = w ∧ n < 2 ^ w then run P δ t ρ s σ o else o = .fail
    | some _ => o = .fail
  | .event (.declare x .bool) t, ρ, s, σ, o =>
    match ρ x with
    | none => ∃ b, run P δ t (ρ.set x (.bool b)) s σ o
    | some (.bool _) => run P δ t ρ s σ o
    | some _ => o = .fail
  | .event (.define x e) t, ρ, s, σ, o =>
    match eval s σ ρ e with
    | some v => run P δ t (ρ.set x v) s σ o
    | none => o = .fail
  | .event (.assert e) t, ρ, s, σ, o =>
    match eval s σ ρ e with
    | some (.bool b) => b = true ∧ run P δ t ρ s σ o
    | _ => o = .fail
  | .event (.assume e) t, ρ, s, σ, o =>
    match eval s σ ρ e with
    | some (.bool b) => if b then run P δ t ρ s σ o else o = .fail
    | _ => o = .fail
  | .event (.assumeReg r al v) t, ρ, s, σ, o =>
    match regGet s σ r al, v.eval ρ with
    | some w, some w' => w = w' ∧ run P δ t ρ s σ o
    | _, _ => o = .fail
  | .event (.readReg r al v) t, ρ, s, σ, o =>
    match regGet s σ r al, (v.eval ρ).bind (acc al) with
    | some w, some w' => w = w' ∧ run P δ t ρ s σ o
    | _, _ => o = .fail
  | .event (.writeReg r al v) t, ρ, s, σ, o =>
    match ((v.eval ρ).bind (acc al)).bind (regSet s σ r al) with
    | some (s', σ') => run P δ t ρ s' σ' o
    | none => o = .fail
  | .event (.readMem d a k) t, ρ, s, σ, o =>
    match d.eval ρ, a.eval ρ with
    | some (.bits w x), some (.bits _ y) =>
      if w = 8 * k ∧ y < 4294967296 then
        if device P y k then
          x = (δ s.reads).toNat ∧ run P δ t ρ (devRead s (.ofNat y) (δ s.reads)) σ o
        else x = bytes s.mem (.ofNat y) k ∧ run P δ t ρ s σ o
      else o = .fail
    | _, _ => o = .fail
  | .event (.writeMem a d k) t, ρ, s, σ, o =>
    match a.eval ρ, d.eval ρ with
    | some (.bits _ y), some (.bits w x) =>
      if w = 8 * k ∧ y < 4294967296 then
        if device P y k then
          run P δ t ρ (devWrite s (.ofNat y) (.ofNat x)) σ o
        else run P δ t ρ { s with mem := writeBytes s.mem (.ofNat y) x k } σ o
      else o = .fail
    | _, _ => o = .fail
  | .event (.readGprs _ _ _) _, _, _, _, o => o = .fail
  | .event (.writeGprs _ _ _) _, _, _, _, o => o = .fail
  | .event (.abstractCall f r args) t, ρ, s, σ, o =>
    match f, RVal.evalAll ρ args, r.eval ρ with
    | "rX", some [.bits _ k], some (.bits 32 v) =>
      if k < 32 then v = (xIdx s k).toNat ∧ run P δ t ρ s σ o else o = .fail
    | "wX", some [.bits _ k, .bits 32 v], some (.bits 0 _) =>
      if k < 32 then run P δ t ρ (setXIdx s k (.ofNat v)) σ o else o = .fail
    | _, _, _ => o = .fail
  | .event .skip t, ρ, s, σ, o => run P δ t ρ s σ o

/-- Some path of some trace of `ts` ends in the outcome `o`. -/
def runSome (P : Platform) (δ : Nat → UInt32) :
    List Trace → Vars → State → Sys → Outcome → Prop
  | [], _, _, _, _ => False
  | t :: ts, ρ, s, σ, o => run P δ t ρ s σ o ∨ runSome P δ ts ρ s σ o

end

/-- Some path of the footprint `F` for the fields `f` ends in the outcome `o`: its trace runs with
the header's variables bound. -/
def footRun (P : Platform) (δ : Nat → UInt32) (F : Footprint) (f : Fields) (s : State) (σ : Sys)
    (o : Outcome) : Prop :=
  run P δ F.trace (F.vars f) s σ o

/-- The registers outside the model that an event reads, with their accessor paths. -/
def eventReads : Event → List (String × List String)
  | .define _ e | .assert e | .assume e => e.regs.filter fun q => (part q.1 q.2).isNone
  | .assumeReg r al _ | .readReg r al _ => if (part r al).isNone then [(r, al)] else []
  | _ => []

mutual

/-- The registers outside the model that a trace reads, with their accessor paths. -/
def reads : Trace → List (String × List String)
  | .done => []
  | .event e t => eventReads e ++ reads t
  | .cases ts => readsAll ts

def readsAll : List Trace → List (String × List String)
  | [] => []
  | t :: ts => reads t ++ readsAll ts

end

end LeanExe.RV32.Isla
