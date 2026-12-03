module

public import LeanExe.RV32.Image
public import TestSupport.Bare.Req

@[expose] public section

/-!
The RV32IM back end's images for QEMU's `sifive_e` machine, after the Cortex-M7's
`tests/TestSupport/M7/Qemu.lean`.  The references are to the sources of QEMU 10.0.13.  The machine
has one hart, an E31 core, whose reset vector in the mask ROM at `0x1004` jumps to the XIP flash at
`0x20400000` (`hw/riscv/sifive_e.c`), which QEMU models as ROM, so the image lies there and no store
changes it.  The RAM is the DTIM, 16 KiB at `0x80000000`, a size that the machine fixes, so the
images serve programs without an area whose stack fits in it.  UART0, a SiFive UART at `0x10013000`
(`hw/char/sifive_uart.c`), has 32-bit registers at word offsets and accepts only accesses of 4
bytes: (a) TXFIFO at 0, whose write puts a byte in the transmit FIFO; (b) RXFIFO at 4, whose read
takes a byte from the receive FIFO, or gives bit 31 when it is empty; (c) TXCTRL at 8; (d) RXCTRL at
12; and (e) IP at 20, whose bit 0 is set while the transmit FIFO holds fewer bytes than TXCTRL's
count and bit 1 while the receive FIFO holds more bytes than RXCTRL's count.  The requests' register
index `r` names the word at `0x10013000 + 4r`, so TXFIFO is index 0, RXFIFO index 1, and IP index 5.

The initialization writes `0x10001` to TXCTRL, which enables the transmitter with a count of 1, so
that IP's bit 0 shows an empty transmit FIFO, and 1 to RXCTRL, which enables the receiver with a
count of 0, so that bit 1 shows a received byte.  Both registers hold 0 at reset, and QEMU then
neither sends nor receives a byte.  `sifiveTick` instantiates the echo's register map for UART0:
data at index 1 to receive and 0 to send, status at index 5, bit 1 while a byte waits, and bit 0 set
while the transmitter has room.  It is function 5 of `sifiveCompiled.module`.

`platform` names the DTIM as Normal memory and the 65,536 words from `devBase` as devices.  SP
starts at the DTIM's top, and the stack's limit is its base.
-/

namespace TestSupport.RV32.Sifive

open LeanExe.RV32 TestSupport.Bare LeanExe.Native

/-- The echo for UART0 of QEMU's `sifive_e`. -/
def sifiveTick (s v : UInt64) : UInt64 × UInt64 := echoTick 1 0 5 2 1 1 s v

verified_compile (pages := 1) (cap := 1) sifiveCompiled := [readReq, writeReq, echoTick,
  sifiveTick]

/-- The device window of the requests: UART0's base. -/
def devBase : UInt32 := 0x10013000

/-- The DTIM as Normal memory, and the 65,536 words from `devBase` as devices. -/
def platform : Platform :=
  { normal := fun b => b - 0x80000000 < 0x4000, device := fun a => a - devBase < 0x40000 }

/-- The stack's limit, the DTIM's base. -/
def stackLimit : UInt32 := 0x80000000

/-- The initial SP, the DTIM's top. -/
def stackTop : UInt32 := 0x80004000

/-- The address of the image, the XIP flash where the reset vector jumps. -/
def flash : UInt32 := 0x20400000

/-- UART0's initialization: x5 to UART0's base, `0x10001` to TXCTRL, and 1 to RXCTRL. -/
def init : List Instr :=
  liWord 5 devBase.toNat ++ liWord 6 0x10001 ++ [swImm 6 5 8, .addi 6 0 1, swImm 6 5 12]

/-- The device accesses of the initialization. -/
def initTrace : List Access := [.write 0x10013008 0x10001, .write 0x1001300C 1]

/-- The image's layout: at the XIP flash, SP at the DTIM's top, and UART0's initialization. -/
def boot : Boot := { org := flash, sp := stackTop, init }

/-- The echo's instructions: the step `sifiveTick`, function 5 of `sifiveCompiled.module`, from
the state 3. -/
def echoProgram : GenM (List Instr) :=
  bootProgram boot sifiveCompiled.module 5 [3] stackLimit devBase 0 0

/-- The bytes of the echo's image. -/
def echoImage : GenM (List UInt8) := do
  return imageBytes (← echoProgram)

/-- The address of the loop's head of the echo's `main`. -/
def echoHead : UInt32 := boot.loopHead sifiveCompiled.module 5 [3]

end TestSupport.RV32.Sifive
