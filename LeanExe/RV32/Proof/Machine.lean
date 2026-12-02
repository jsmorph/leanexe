module

public import LeanExe.RV32.Encode

@[expose] public section

/-!
The runs of the RV32IM model that the statements about emitted code name, after
`LeanExe/M7/Proof/Machine.lean`: (a) `Reach`, the states that zero or more steps reach; (b)
`Steps c`, the states that at most `c` steps of `run` reach, which bounds the instructions that a
piece of code executes; and (c) `CodeAt`, instructions placed at an address in the words that
`encode` gives, one every 4 bytes.  x2, `State.sp`, holds the frame's base plus the program's
bias, `State.base` gives the base, and x1, `State.ra`, holds the return address.  Addresses are
32-bit words, so code that a statement places at `a` covers the addresses `a + 4 * UInt32.ofNat k`,
which wrap at 2^32 as the processor's do.
-/

namespace LeanExe.RV32

/-- SP, the register x2. -/
def State.sp (s : State) : UInt32 := s.regs 1

/-- The return address, the register x1. -/
def State.ra (s : State) : UInt32 := s.regs 0

/-- The frame's base, x2 less the bias `b`. -/
def State.base (b : Nat) (s : State) : UInt32 := s.sp - UInt32.ofNat b

/-- The states that zero or more steps reach from a state. -/
inductive Reach (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) :
    State → State → Prop
  | refl (s : State) : Reach P σ code s s
  | next {s t u : State} : step P σ code s = some t → Reach P σ code t u → Reach P σ code s u

/-- At most `c` steps reach `t` from `s`. -/
def Steps (P : Platform) (σ : Nat → UInt32) (code : UInt32 → Option UInt32) (c : Nat)
    (s t : State) : Prop :=
  ∃ n, n ≤ c ∧ run P σ code n s = some t

/-- The instructions `is` lie at `a`, each in the word that `encode` gives and each 4 bytes after
the one before it. -/
def CodeAt (code : UInt32 → Option UInt32) (a : UInt32) (is : List Instr) : Prop :=
  ∀ k (h : k < is.length), code (a + 4 * UInt32.ofNat k) = some (encode is[k])

end LeanExe.RV32
