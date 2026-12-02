module

public import LeanExe.Area
public import LeanExe.RV32.Image

@[expose] public section

/-!
The setup of the area of a module's store in the RV32IM model's memory, after
`LeanExe/M7/Setup.lean`, which an image with linear memory runs after the setting of SP and before
the initialization.  The area lies at the address `header` with the layout of `LeanExe/Area.lean`:
the memory's size less 8, the globals from byte 8, and the memory's bytes from byte 4096.  The
image starts with memory arbitrary, so the setup first clears the area's `areaSize pages` bytes
with a loop of word stores, and then stores each nonzero word of the area's prefix
`areaPrefixBytes m` as a constant.  The prefix's words reach memory as immediates of `LUI` and
`ADDI`, which the kernel's check of the image compares with the file.  A copy from flash would
need loads from flash, which stop the model.

`clearLoop` stores x0 at x5, adds 4 to x5, and branches back while x5 lies below x6, the area's
end, so it clears at least one word.  `storeWords` gives, for each nonzero word `i` of the prefix,
`movConst 7` of the word and `SW x7, 4 (i % 512)(x5)`, after a `liWord 5` of the address of the
2 KiB block that holds the word whenever x5 does not hold it yet, since the offset of `SW` reaches
2,047 bytes.  `Boot.setup` places a setup before a layout's initialization.
-/

namespace LeanExe.RV32

open Wasm

/-- The words of the bytes `bs`, four bytes each, the lowest first; fewer than four bytes at the
end give no word. -/
def wordsOf : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) ::
        wordsOf rest
  | [] | [_] | [_, _] | [_, _, _] => []

/-- `SW x0, 0(x5)`, `ADDI x5, x5, 4`, and `BLTU x5, x6` back to the `SW`. -/
def clearLoop : List Instr := [swImm 0 5 0, .addi 5 5 4, Instr.bTo (.bltu 5 6) (-8)]

/-- The stores of the nonzero words `ws` from word `i` of the area at the address `header`, where
x5 holds `header + 2048 * q` when `cur` is `some q`. -/
def storeWords (header : Nat) : Nat → Option Nat → List UInt32 → List Instr
  | _, _, [] => []
  | i, cur, w :: ws =>
      if w = 0 then storeWords header (i + 1) cur ws
      else
        (if cur = some (i / 512) then [] else liWord 5 (header + 2048 * (i / 512))) ++
          movConst 7 w.toNat ++ [swImm 7 5 (field 4096 (4 * (i % 512)))] ++
          storeWords header (i + 1) (some (i / 512)) ws

/-- The setup of the area at `header` of the store of `m` with a memory of `pages` pages: x5 and
x6 for `clearLoop` over the area's `areaSize pages` bytes, the loop, and the stores of the nonzero
words of the area's prefix. -/
def setupCode (header : UInt32) (pages : Nat) (m : Module) : List Instr :=
  liWord 5 header.toNat ++ liWord 6 (header.toNat + areaSize pages) ++ clearLoop ++
    storeWords header.toNat 0 none (wordsOf (areaPrefixBytes m))

/-- The store of `m` fits an area of `pages` pages that the setup can write: the memory fits, the
prefix lies inside the area, and the globals are at most 254 numbers of type `i32` or `i64`. -/
def setupOk (m : Module) (pages : Nat) : Bool :=
  areaOk m pages && decide (areaPrefix m ≤ areaSize pages) &&
    match globalTypesOf m with
    | some gts => decide (gts.length ≤ 254) && gts.all intType
    | none => false

/-- The layout `B` with the setup `su` before its initialization, after the setting of SP. -/
def Boot.setup (B : Boot) (su : List Instr) : Boot := { B with init := su ++ B.init }

end LeanExe.RV32
