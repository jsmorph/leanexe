module

public import LeanExe.RV32.Proof.Relation
public import LeanExe.RV32.Cost
public import LeanExe.ProofKit.AlignedDefs

@[expose] public section

/-!
The statement of the simulation of Talos's `execOne` and `exec` by the generated RV32IM code,
after `LeanExe/M7/Proof/Sim.lean`, as definitions of propositions without proofs.  `Outcome`
relates Talos's continuation for an instruction or an instruction list to what the model does from
a related state at the start of its code, with SP, the device trace, the read count, the word of
the return address's slot, and the bytes from the end of the parameters up as they were.  A
fall-through reaches the end of the code in a related state with the operand slots below the
innermost construct's base unchanged.  A branch `k` levels out reaches the target of the `k`-th
enclosing construct with the values that it carries in the slots from the target's base height,
the slots below that height unchanged, and the locals in their slots, and a return reaches the
function's epilogue with the returned values in the slots from height 0.  Each of the three holds
Talos's store in the area, which `StoreOk` states for a program with an area and leaves empty for
a program without one.  A trap, an invalid state, and the end of the fuel give no claim.  Each
clause reaches its state in at most the steps of a cost: `InstrSim`, `ListSim`, and `FunSim` give
the costs `costOne`, `costExec`, and `costRun` of Talos's run (`LeanExe/RV32/Cost.lean`).

`coveredInstr` and `coveredList` name the forms whose simulation the statement covers: the forms
of the Cortex-M7 back end's simulation, `unreachable`, `local.tee`, `i32.const`, `i32.eq`,
`memory.size`, and `memory.grow`.  `InstrSim F inst` states the simulation of `inst` at fuel
`F` for every placement at an address that is a multiple of 4 that the generator gives it, from a
state whose stack holds at least `D` bytes below SP, where `D` bounds the stack of each call that
`inst` makes.  The address is a multiple of 4 because the model stops on a branch, `JAL`, or
`JALR` to any other address, and every return goes to the address after a `JAL`.  For a program
with an area, the premises add that the module's memory has 32-bit addresses and that Talos's run
makes only aligned 64-bit accesses inside memory, `AlignedOne` of
`LeanExe/ProofKit/AlignedDefs.lean`.  `FunSim` states the simulation of a call of a function from
its entry, with the arguments in the caller's outgoing area and a return address that is a
multiple of 4 in x1, and `CallsOk` that every function of a table satisfies it below a fuel.
`DivAt` places the code of `udivmod64` at the address that the functions share, a multiple of 4,
for a bias of at most 2,048.

`SimulationStatement` is the statement of the simulation theorem: at every fuel the lists of
covered forms simulate, as `list_sim` of `LeanExe/M7/Proof/Constructs.lean` states for the
Cortex-M7, and every covered form simulates when the lists simulate at every lower fuel, as
`instr_sim` states.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32)

mutual
/-- The forms whose simulation the statement covers. -/
def coveredInstr : Instruction → Bool
  | .localGet _ | .localSet _ | .localTee _ | .constI64 _ | .const _ | .andI64 | .orI64 | .xorI64
  | .addI64 | .subI64 | .mulI64 | .eqI64 | .neI64 | .eq | .ltUI64 | .leUI64 | .geUI64 | .ltSI64
  | .leSI64 | .eqzI64 | .extendUI32 | .wrapI64 | .shlI64 | .shrUI64 | .shrSI64 | .divUI64
  | .remUI64 | .load64 _ | .store64 _ | .globalGet _ | .globalSet _ | .memorySize | .memoryGrow
  | .unreachable | .br _ | .br_if _ | .ret | .call _ => true
  | .block _ _ body _ _ | .loop _ _ body _ _ => coveredList body
  | .iff _ _ thn els _ _ => coveredList thn && coveredList els
  | _ => false

/-- Every instruction of `is` is covered. -/
def coveredList : List Instruction → Bool
  | [] => true
  | i :: rest => coveredInstr i && coveredList rest
end

/-- The code of `udivmod64` lies at the address that the functions of a program share, a multiple
of 4, and the program's bias is at most 2,048, as the theorem of `udivmod64` requires. -/
def DivAt (code : UInt32 → Option UInt32) (S : Shared) : Prop :=
  CodeAt code S.udivmod (udivmod64 S.bias) ∧ S.udivmod.toNat % 4 = 0 ∧ S.bias ≤ 2048

/-- For a program with an area, the machine holds Talos's store there as `StoreRel` states it,
below the stack's limit, and for a program without one it states nothing. -/
def StoreOk (S : Shared) {α : Type} (st : Store α) (s : State) : Prop :=
  ∀ A, S.area = some A → StoreRel P A.header S.limit A.pages A.globals st s

/-- The bytes below the stack's limit `lim` keep in `t` their values in `s`. -/
def KeepsBelow (lim : UInt32) (s t : State) : Prop :=
  ∀ a : UInt32, a.toNat < lim.toNat → t.mem a = s.mem a

/-- The enclosing constructs, the function's last, with their bases at or below the innermost
one's and their targets multiples of 4, where a jump may lead. -/
structure CtlOk (ctl : List Ctl) : Prop where
  nonempty : ctl ≠ []
  bases : ∀ t ∈ ctl, t.base ≤ curBase ctl
  aligned : ∀ t ∈ ctl, t.target.toNat % 4 = 0

/-- The values that a branch to `t` carries, the first `t.arity` of `vs`, top first, lie in the
operand slots of the frame `fr` from the height `t.base` up, for the bias `b`. -/
structure Kept (b : Nat) (fr : Frame) (t : Ctl) (vs : List Value) (s : State) : Prop where
  len : t.arity ≤ vs.length
  fits : t.base + t.arity ≤ fr.height
  vals : ∀ j (hj : j < t.arity), ValAt b s (fr.opAt (t.base + j)) (vs[t.arity - 1 - j]'(by omega))
  types : Typed t.types (vs.take t.arity)

/-- The slots of the parameters and of the named locals hold the values `ls` of the locals, which
have the locals' types. -/
structure LocalsOk (E : Env) (ls : List Value) (s : State) : Prop where
  count : ls.length = E.localTypes.length
  vals : ∀ i v o, ls[i]? = some v → E.frame.localOff i = some o → ValAt E.bias s o v
  types : ∀ i v t o, ls[i]? = some v → E.localTypes[i]? = some t →
    E.frame.localOff i = some o → HasType t v

/-- What the model does from `ms` at the code of an instruction or a list, whose end is `endA`,
when Talos gives `r`, in at most `c` steps: `fin` is the types of the operand stack after the
code, `none` when its end is unreachable. -/
def Outcome (E : Env) (ctl : List Ctl) (fin : Option (List ValueType)) (endA : UInt32)
    {α : Type} (r : Continuation α) (c : Nat) (ms : State) : Prop :=
  match r with
  | .Fallthrough st' sl' => ∃ σ', fin = some σ' ∧ ∃ ms', Steps P σ code c ms ms' ∧ ms'.pc = endA ∧
      ms'.sp = ms.sp ∧ ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      BodyKeeps E.frame (ms.base E.bias) ms ms' ∧ Below E.bias E.frame (curBase ctl) ms ms' ∧
      Inv P E σ' sl' ms' ∧
      StoreOk P E.toShared st' ms'
  | .Break k st' sl' => ∃ t, ctl[k]? = some t ∧ ∃ ms', Steps P σ code c ms ms' ∧
      ms'.pc = t.target ∧ ms'.sp = ms.sp ∧ ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      BodyKeeps E.frame (ms.base E.bias) ms ms' ∧ Below E.bias E.frame t.base ms ms' ∧
      LocalsOk E (sl'.params ++ sl'.locals) ms' ∧ Kept E.bias E.frame t sl'.values ms' ∧
      StoreOk P E.toShared st' ms'
  | .Return st' vs => ∃ t, ctl.getLast? = some t ∧ ∃ ms', Steps P σ code c ms ms' ∧
      ms'.pc = t.target ∧ ms'.sp = ms.sp ∧ ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      BodyKeeps E.frame (ms.base E.bias) ms ms' ∧ Kept E.bias E.frame t vs ms' ∧
      StoreOk P E.toShared st' ms'
  | .Trap _ _ => True
  | .Invalid _ => True
  | .OutOfFuel => True
  | .ReturnCall _ _ _ => False
  | .Throwing _ _ _ _ => False

/-- The stack at SP, for the bias `b`, for a call whose parameters and results take `n` slots of
the caller's outgoing area at SP and whose stack needs `need` bytes below SP: SP is a multiple of
4, the outgoing area is `Ram` below 2^32, x2, SP plus the bias, lies below 2^32, and the stack's
limit `lim` lies from 4096 up to SP, at least `need` bytes below it, with `Ram` from it to SP. -/
structure StackOk (b : Nat) (lim : UInt32) (n need : Nat) (s : State) : Prop where
  aligned : s.base b % 4 = 0
  ram : ∀ j < 8 * n, Ram P (s.base b + UInt32.ofNat j)
  fits : (s.base b).toNat + 8 * n ≤ 4294967296
  top : (s.base b).toNat + b < 4294967296
  limit : 4096 ≤ lim.toNat ∧ lim.toNat ≤ (s.base b).toNat
  below : ∀ j < (s.base b).toNat - lim.toNat, Ram P (lim + UInt32.ofNat j)
  room : need ≤ (s.base b).toNat - lim.toNat

/-- The values `vs`, top first, lie in the slots of the outgoing area at SP, for the bias `b`, the
deepest in slot 0. -/
def ArgsAt (b : Nat) (s : State) (vs : List Value) : Prop :=
  ∀ i v, vs.reverse[i]? = some v → ValAt b s (8 * i) v

/-- What the model does from `ms` at the entry of a function with parameters of the types `ps`
and results of the types `rs`, called on the operand stack `vs`, when Talos's run of the call
gives `res`: a success returns, in at most `c` steps, to the address in x1, with SP, x1, the
device trace, and the read count as they were, every byte from SP plus the area of the parameters
and results up unchanged, the results in the outgoing area, and the final store in the area of a
program with one. -/
def CallResult (S : Shared) (ps rs : List ValueType) (vs : List Value) {α : Type} (res : Result α)
    (c : Nat) (ms : State) : Prop :=
  match res with
  | .Success vs' st' => ∃ ms', Steps P σ code c ms ms' ∧ ms'.pc = ms.ra ∧
      ms'.sp = ms.sp ∧ ms'.ra = ms.ra ∧ ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      (∀ a : UInt32, (ms.base S.bias).toNat + 8 * max ps.length rs.length ≤ a.toNat →
        ms'.mem a = ms.mem a) ∧
      vs'.length = rs.length + (vs.length - ps.length) ∧ vs'.drop rs.length = vs.drop ps.length ∧
      ArgsAt S.bias ms' (vs'.take rs.length) ∧ Typed rs.reverse (vs'.take rs.length) ∧
      StoreOk P S st' ms'
  | .Trap _ _ => True
  | .Invalid _ => True
  | .OutOfFuel => True
  | .Thrown _ _ _ => False

/-- The simulation of a call of function `k` of `m`, whose entry and the types of whose
parameters and results `c` gives, at fuel `g`: from the entry, with a return address in x1 that
is a multiple of 4, the stack of `StackOk` for `need k` bytes, the top values of the operand stack
`vs`, of the parameters' types, in the outgoing area, and the store in the area of a program with
one, whose module has 32-bit addresses and whose run of the call makes only aligned accesses, the
model does what `CallResult` states of Talos's run of the call, in at most the steps that `costRun`
gives.  The call's copies of `c`'s parameters and results and its `JAL` are the instructions that
`callCost` counts, and the entry is a multiple of 4, as the `JAL` to it requires. -/
def FunSim (m : Module) (S : Shared) (need : Nat → Nat) (g k : Nat)
    (c : UInt32 × List ValueType × List ValueType) : Prop :=
  callCost m k = 4 * c.2.1.length + 1 + 4 * c.2.2.length ∧ c.1.toNat % 4 = 0 ∧
  ∀ {α : Type} (st : Store α) (vs : List Value) (ms : State), c.2.1.length ≤ vs.length →
    Typed c.2.1.reverse (vs.take c.2.1.length) → ms.pc = c.1 → ms.ra % 4 = 0 →
    StackOk P S.bias S.limit (max c.2.1.length c.2.2.length) (need k) ms →
    ArgsAt S.bias ms (vs.take c.2.1.length) → StoreOk P S st ms →
    (S.area.isSome = true → m.memIs64 = false ∧ AlignedRun g m k st vs {}) →
    CallResult P σ code S c.2.1 c.2.2 vs (Wasm.run g m k st vs) (costRun g m k st vs {}) ms

/-- The functions of the table `callee` simulate at every fuel below `F` in module `m`. -/
def CallsOk (F : Nat) (m : Module) (callee : Table) (S : Shared) (need : Nat → Nat) : Prop :=
  ∀ k c, callee k = some c → ∀ g < F, FunSim P σ code m S need g k c

/-- The bytes of stack between the limit and SP. -/
def room (E : Env) (s : State) : Nat := (s.base E.bias).toNat - E.limit.toNat

/-- The simulation of `inst` at fuel `F`, from a state with at least `D` bytes of stack, for any
`D` at or above `need j` for each function `j` that `inst` calls. -/
def InstrSim (F : Nat) (inst : Instruction) : Prop :=
  ∀ (E : Env) (ctl : List Ctl) (σs : List ValueType) (a : UInt32) (is : List Instr)
    (fin : Option (List ValueType)),
    genInstr E ctl σs a inst = .ok (is, fin) → CodeAt code a is → a.toNat % 4 = 0 →
    DivAt code E.toShared → curBase ctl ≤ σs.length → CtlOk ctl →
    ∀ {α : Type} (m : Module) (st : Store α) (sl : Locals) (ms : State),
      Inv P E σs sl ms → StoreOk P E.toShared st ms → ms.pc = a →
      (E.area.isSome = true → m.memIs64 = false ∧ AlignedOne F m st sl inst {}) →
      ∀ (need : Nat → Nat) (D : Nat),
      CallsOk P σ code F m E.callee E.toShared need → (∀ j ∈ callsOf inst, need j ≤ D) →
      D ≤ room E ms → Outcome P σ code E ctl fin (after a is.length) (execOne F m st sl inst)
        (costOne F m st sl (ctl.map Ctl.arity) inst {}) ms

/-- The simulation of instruction lists at fuel `F`. -/
def ListSim (F : Nat) : Prop :=
  ∀ (E : Env) (ctl : List Ctl) (σs : List ValueType) (a : UInt32) (p : List Instruction)
    (is : List Instr) (fin : Option (List ValueType)), coveredList p = true →
    genList E ctl σs a p = .ok (is, fin) → CodeAt code a is → a.toNat % 4 = 0 →
    DivAt code E.toShared → curBase ctl ≤ σs.length → CtlOk ctl →
    ∀ {α : Type} (m : Module) (st : Store α) (sl : Locals) (ms : State),
      Inv P E σs sl ms → StoreOk P E.toShared st ms → ms.pc = a →
      (E.area.isSome = true → m.memIs64 = false ∧ AlignedExec F m st sl p {}) →
      ∀ (need : Nat → Nat) (D : Nat),
      CallsOk P σ code F m E.callee E.toShared need → (∀ j ∈ callsIn p, need j ≤ D) →
      D ≤ room E ms → Outcome P σ code E ctl fin (after a is.length) (Wasm.exec F m st sl p)
        (costExec F m st sl (ctl.map Ctl.arity) p {}) ms

/-- The statement of the simulation theorem: at every fuel `F` the lists of covered forms
simulate, and every covered form simulates at `F` when the lists simulate at every lower fuel. -/
def SimulationStatement : Prop :=
  ∀ F, ListSim P σ code F ∧
    ((∀ g < F, ListSim P σ code g) → ∀ inst, coveredInstr inst = true → InstrSim P σ code F inst)

end LeanExe.RV32
