module

public import LeanExe.RV32.Gen

@[expose] public section

/-!
A board's initialization as a list of device accesses, the code that performs them, and the trace
that they give, after `LeanExe/M7/Init.lean`.  An `InitOp` is a read-modify-write of a device
register, a read whose value is discarded, or a write of a constant.  A read-modify-write reads
the register and writes the value read with the bits of a mask cleared and those of another set,
so the value written is a function of the value read, and the register's reset value enters no
statement.

`opCode` places each register's address in x5 with `LUI` and `ADDI` and accesses it with a word
load or store at offset 0, the value in x6 and the masks in x7, each set with `LUI` and `ADDI`.
`initTrace ops σ` is the trace of the accesses of `ops` when the reads return `σ 0`, `σ 1`, and so
on, in order, and `initReads ops` is the number of those reads.
-/

namespace LeanExe.RV32

/-- A device access of a board's initialization. -/
inductive InitOp where
  /-- A read of the register at `a` and a write of the value read with the bits of `clear`
  cleared and the bits of `set` set. -/
  | rmw (a clear set : UInt32)
  /-- A read of the register at `a` whose value the initialization discards. -/
  | read (a : UInt32)
  /-- A write of `v` to the register at `a`. -/
  | write (a v : UInt32)

/-- The instructions of an access. -/
def opCode : InitOp → List Instr
  | .rmw a c v =>
      liWord 5 a.toNat ++ [.lw 6 5 0] ++ liWord 7 (~~~c).toNat ++ [.and 6 6 7] ++
        liWord 7 v.toNat ++ [.or 6 6 7, swImm 6 5 0]
  | .read a => liWord 5 a.toNat ++ [.lw 6 5 0]
  | .write a v => liWord 5 a.toNat ++ liWord 6 v.toNat ++ [swImm 6 5 0]

/-- The instructions of an initialization. -/
def initCode (ops : List InitOp) : List Instr := ops.flatMap opCode

/-- The number of device reads of an access. -/
def opReads : InitOp → Nat
  | .rmw .. | .read _ => 1
  | .write .. => 0

/-- The device accesses of an access whose read, if it has one, returns `x`. -/
def opTrace : InitOp → UInt32 → List Access
  | .rmw a c v, x => [.read a x, .write a (x &&& ~~~c ||| v)]
  | .read a, x => [.read a x]
  | .write a v, _ => [.write a v]

/-- The device accesses of the initialization `ops` when its reads return `σ 0`, `σ 1`, and so
on. -/
def initTrace : List InitOp → (Nat → UInt32) → List Access
  | [], _ => []
  | op :: ops, σ => opTrace op (σ 0) ++ initTrace ops (fun j => σ (j + opReads op))

/-- The number of device reads of the initialization `ops`. -/
def initReads (ops : List InitOp) : Nat := (ops.map opReads).sum

/-- The address of a device access. -/
def Access.addr : Access → UInt32
  | .read a _ | .write a _ => a

end LeanExe.RV32
