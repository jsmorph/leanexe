module

public import LeanExe.RV32.Gen

@[expose] public section

/-!
`udivmod64`, the routine that divides a `UInt64` by a nonzero `UInt64` on RV32IM, whose `DIVU`
and `REMU` divide only 32-bit words.  It takes the dividend `n` in x3 and x4 and the divisor `d`
in x5 and x6, each with its low word first, returns the quotient in x3 and x4 and the remainder in
x5 and x6, changes x7, and returns with `JALR x0, 0(x1)`.  On the paths with a loop it takes 16
bytes below SP, `divFrame`, for the divisor, the quotient's high word, and x1, and it leaves x2 and
x1 as it found them.  x2 holds SP plus the program's bias `b`, so `udivmod64 b` addresses its frame
with the offsets `o - b`.

The routine tests the divisor's high word first.  When it is 0 and the dividend's high word is 0,
`DIVU` and `REMU` of the low words give the quotient and the remainder (`low`).  When the
divisor's high word is not 0 and its low word is 0, the quotient is the dividend's high word
divided by the divisor's high word, which `DIVU` gives, and the remainder is the high words'
remainder, which `REMU` gives, as its high word and the dividend's low word as its low word
(`high`), the path of the remainder by 2^32 that the requests' `writeReq` computes.  Otherwise the
quotient's high word `q1` and a remainder `r` below `d` are formed, so that `n = q1 * 2^32 * d +
r * 2^32 + n0`, where `n0` is the dividend's low word: when the divisor's high word is 0, `q1` and
`r` are the quotient and remainder of the dividend's high word by the divisor (`mid`), and
otherwise `q1` is 0 and `r` is the dividend's high word, below `d` (`wide`).  The quotient's low
word is then that of `r * 2^32 + n0` by `d`, below 2^32 since `r < d`, and 32 passes of a
restoring shift-subtract loop give it (`pass`).  A pass shifts the 96 bits of `r` in x5:x6 and
the remaining dividend bits in x3 left by 1, keeping in x7 the bit shifted out of `r`, and
subtracts `d` from `r`, setting bit 0 of x3, when that bit is set or `r` is at least `d`, so `r`
stays below `d` and x3 holds the quotient's bits after the 32 passes.

The pieces lie one after another at these byte offsets from the routine's address: `test` at 0,
`low` at 8, `big` at 24, `high` at 28, `mid` at 52, `wide` at 84, `count` at 112, `pass` at 116,
`sub` at 172, `next` at 200, and `done` at 208.  Each branch's offset counts from its own
address.
-/

namespace LeanExe.RV32

namespace Udiv

/-- The offset `o` in the routine's frame as the immediate of an access at x2, with the bias
`b`. -/
def off (b o : Nat) : Fin 4096 := imm12 ((o : Int) - b)

/-- `BNE x6, x0, big` and `BNE x4, x0, mid`: the branch to `big` when the divisor's high word is
not 0, to `mid` when the dividend's high word is not 0, and to `low` otherwise. -/
def test : List Instr := [Instr.bTo (.bne 6 0) 24, Instr.bTo (.bne 4 0) 48]

/-- `DIVU x7, x3, x5`, `REMU x5, x3, x5`, `ADDI x3, x7, 0`, and the return: the quotient and the
remainder of the low words, whose high words x4 and x6 are 0. -/
def low : List Instr := [.divu 7 3 5, .remu 5 3 5, .addi 3 7 0, .jalr 0 ra 0]

/-- `BNE x5, x0, wide`: the branch to `wide` when the divisor's low word is not 0. -/
def big : List Instr := [Instr.bTo (.bne 5 0) 60]

/-- `DIVU x7, x4, x6`, `REMU x6, x4, x6`, `ADDI x5, x3, 0`, `ADDI x3, x7, 0`, `ADDI x4, x0, 0`,
and the return: the quotient of the high words, and the remainder of the high words followed by
the dividend's low word. -/
def high : List Instr :=
  [.divu 7 4 6, .remu 6 4 6, .addi 5 3 0, .addi 3 7 0, .addi 4 0 0, .jalr 0 ra 0]

/-- The frame of 16 bytes below SP, with x1 at 12 and the divisor at 0 and 4, `q1` of the
dividend's high word by the divisor's low word at 8, `r` of the same in x5 and the high word 0
of `r` in x6, which holds the divisor's high word 0, and the branch to `count`. -/
def mid (b : Nat) : List Instr :=
  [.addi sp sp (imm12 (-16)), swImm ra sp (off b 12), swImm 5 sp (off b 0), swImm 6 sp (off b 4),
    .divu 7 4 5, swImm 7 sp (off b 8), .remu 5 4 5, Instr.jalTo 0 32]

/-- The frame of 16 bytes below SP, with x1 at 12, the divisor at 0 and 4, and `q1` 0 at 8, and
`r` the dividend's high word in x5 and 0 in x6. -/
def wide (b : Nat) : List Instr :=
  [.addi sp sp (imm12 (-16)), swImm ra sp (off b 12), swImm 5 sp (off b 0), swImm 6 sp (off b 4),
    swImm 0 sp (off b 8), .addi 5 4 0, .addi 6 0 0]

/-- `ADDI x4, x0, 32`: the passes left. -/
def count : List Instr := [.addi 4 0 32]

/-- The shift of a pass and its comparison: the bit shifted out of `r` in x7, `r` and x3 shifted
left by 1 through x1, and the branches to `sub` when x7 is set or `r` is at least the divisor,
which the comparison of the high words and then of the low words, loaded from the frame into x7,
decides, and to `next` otherwise. -/
def pass (b : Nat) : List Instr :=
  [.srli 7 6 31, .slli 6 6 1, .srli 1 5 31, .or 6 6 1, .slli 5 5 1, .srli 1 3 31, .or 5 5 1,
    .slli 3 3 1, Instr.bTo (.bne 7 0) 24, .lw 7 sp (off b 4), Instr.bTo (.bltu 6 7) 44,
    Instr.bTo (.bne 6 7) 12, .lw 7 sp (off b 0), Instr.bTo (.bltu 5 7) 32]

/-- The subtraction of the divisor from `r`, with the borrow of the low words in x1, and bit 0 of
x3 set. -/
def sub (b : Nat) : List Instr :=
  [.lw 7 sp (off b 0), .sltu 1 5 7, .sub 5 5 7, .sub 6 6 1, .lw 7 sp (off b 4), .sub 6 6 7,
    .ori 3 3 1]

/-- `ADDI x4, x4, -1` and `BNE x4, x0, pass`: the next pass while passes are left. -/
def next : List Instr := [.addi 4 4 (imm12 (-1)), Instr.bTo (.bne 4 0) (-88)]

/-- The loop's results: `q1` into x4, x1 from the frame, SP raised, and the return. -/
def done (b : Nat) : List Instr :=
  [.lw 4 sp (off b 8), .lw ra sp (off b 12), .addi sp sp 16, .jalr 0 ra 0]

end Udiv

/-- The instructions that `udivmod64` executes at most, from its entry to its return: 15 outside
its loop on the path of `mid` and 23 for each of its 32 passes. -/
def divBound : Nat := 751

/-- The routine that divides the `UInt64` in x3 and x4 by the nonzero `UInt64` in x5 and x6, for
the bias `b`. -/
def udivmod64 (b : Nat) : List Instr :=
  Udiv.test ++ Udiv.low ++ Udiv.big ++ Udiv.high ++ Udiv.mid b ++ Udiv.wide b ++ Udiv.count ++
    Udiv.pass b ++ Udiv.sub b ++ Udiv.next ++ Udiv.done b

end LeanExe.RV32
