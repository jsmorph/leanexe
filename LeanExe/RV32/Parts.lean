module

public import LeanExe.RV32.Image

@[expose] public section

/-!
The kernel's check of a generated RV32IM program in parts, after `LeanExe/M7/Parts.lean`.  The
memory of the kernel's evaluation grows with the code that one declaration evaluates, and the
evaluation of `reachFrom` and `callTargets` forces every reached function's body, so the parts
take the reached functions `fsIdx`, the call targets `targets`, and the program's bias `b` as
literal values, which `reachedOk` and `biasOk` check once.  A part states the bytes of `main`, of
a range of functions, or of the trap stubs with `udivmod64` and the reset routine as a slice of
the number that `file_nat%` reads: the `len` bytes from byte `off`, `n / 256 ^ off % 256 ^ len`.
`sliceOk` forms the number of a part's code from its words in base 2^32, which costs the kernel
less than its bytes and equals their number by `natOfBytes_imageBytes`.  A function's part takes
the layout from the list `ns` of the functions' sizes in instructions, so that its check evaluates
the generator on that function alone, and it checks that the function's size is its entry of
`ns`.  `main`'s part takes the sizes too, since `main` calls the reset routine, which follows the
functions, the trap stubs, and `udivmod64`.  `LeanExe/RV32/Proof/Parts.lean` proves that passing
parts give the generator's program and its bytes.
-/

namespace LeanExe.RV32

open Wasm LeanExe.CallGraph LeanExe.FileNat

/-- The generator's result `g` is code of `len` bytes, which are the bytes of the number `n` from
byte `off`. -/
def sliceOk (g : GenM (List Instr)) (n off len : Nat) : Bool :=
  match g with
  | .ok is => 4 * is.length == len &&
      pairVal 64 4294967296 (is.map encodeNat) == n / 256 ^ off % 256 ^ len
  | .error _ => false

/-- The functions of `m` of the indices `fsIdx`, or none when `m` lacks one of them. -/
def fnsOf (m : Module) (fsIdx : List Nat) : List (Nat × Function) :=
  match fsIdx.mapM (funcOf m) with
  | .ok fs => fs
  | .error _ => []

/-- The functions that calls reach from function `k` of `m` are `fsIdx`, and their calls name the
functions `targets`. -/
def reachedOk (m : Module) (k : Nat) (fsIdx targets : List Nat) : Bool :=
  reachFrom m k == fsIdx && callTargets m k == targets

/-- The program's bias for the functions `fsIdx` of `m`, whose calls name `targets`, and an
outgoing area of `s0.length + 1` slots is `b`. -/
def biasOk (m : Module) (s0 : List UInt64) (fsIdx targets : List Nat) (b : Nat) : Bool :=
  match fsIdx.mapM (funcOf m) with
  | .ok fs => progBias (sigIn targets fs) fs (s0.length + 1) == b
  | .error _ => false

/-- The entries of the functions of `fs` laid out one after another from `a` with the sizes `ns`
in instructions, as `entriesFrom` lays them out from their sizes. -/
def entriesOfSizes : UInt32 → List (Nat × Function) → List Nat →
    List (Nat × UInt32 × List ValueType × List ValueType)
  | a, (j, f) :: rest, n :: ns => (j, a, f.params, f.results) :: entriesOfSizes (after a n) rest ns
  | _, _, _ => []

/-- The part of the program of step `k` of `m` from the state `s0` at `base`, with the bias `b`,
that holds `main`, at byte `off` of the number `n`: step `k` comes first among the functions
`fsIdx`, with `s0.length + 1` parameters and results of type `i64`, none of those functions
accesses the area, and `main`'s code for the entry after `main` and for the reset routine after
the functions of the sizes `ns`, the three trap stubs, and `div b` has `mainSize s0 b`
instructions and the bytes of `n` from `off`. -/
def mainPartOk (m : Module) (k : Nat) (s0 : List UInt64) (base dev : UInt32) (b : Nat)
    (fsIdx ns : List Nat) (div : Nat → List Instr) (n off : Nat) : Bool :=
  match fsIdx.mapM (funcOf m) with
  | .ok (x :: rest) =>
      x.1 == k && decide (x.2.params = List.replicate (s0.length + 1) .i64) &&
        decide (x.2.results = List.replicate (s0.length + 1) .i64) && !fnsArea (x :: rest) &&
        sliceOk (do
            let main ← genMain base (after base (mainSize s0 b))
              (after (after (after base (mainSize s0 b)) ns.sum) (stubCount none + (div b).length))
              dev b s0
            if main.length = mainSize s0 b then pure main else throw "main")
          n off (4 * mainSize s0 b)
  | _ => false

/-- The part of that program that holds function `i` of the functions `fsIdx`, laid out with the
sizes `ns`, for a program without an area: under the table of that layout, the function's size is
its entry of `ns`, and its code at its entry has the bytes of `n` that follow `main` and the
functions before it, from byte `off` on. -/
def functionPartOk (m : Module) (s0 : List UInt64) (base limit header : UInt32) (pages b : Nat)
    (fsIdx targets ns : List Nat) (n off i : Nat) : Bool :=
  let fs := fnsOf m fsIdx
  let first := after base (mainSize s0 b)
  let callee := tableOf targets (entriesOfSizes first fs ns)
  match fs[i]?, ns[i]? with
  | some x, some size =>
      functionSize (sigOf callee) x.2 == size &&
        sliceOk (genFunction callee (progShared (after first ns.sum) header pages limit b none)
            (after first (ns.take i).sum) x.2)
          n (off + 4 * (mainSize s0 b + (ns.take i).sum)) (4 * size)
  | _, _ => false

/-- The parts of the functions from `lo` up to `hi`. -/
def functionsPartOk (m : Module) (s0 : List UInt64) (base limit header : UInt32) (pages b : Nat)
    (fsIdx targets ns : List Nat) (n off lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all
    (functionPartOk m s0 base limit header pages b fsIdx targets ns n off)

/-- The part of that program that holds the trap stubs of a program without an area, the code
`div b`, and the reset routine of a program without an area, `JALR x0, 0(x1)`, `len` bytes of `n`
after the functions. -/
def tailPartOk (s0 : List UInt64) (b : Nat) (ns : List Nat) (div : Nat → List Instr)
    (n off len : Nat) : Bool :=
  sliceOk (pure (trapStubs none ++ div b ++ [.jalr 0 ra 0])) n (off + 4 * (mainSize s0 b + ns.sum))
    len

end LeanExe.RV32
