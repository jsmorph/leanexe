module

public import LeanExe.RV32.Image
public import LeanExe.RV32.Init
public import TestSupport.Bare.Req

@[expose] public section

/-!
The RV32IM back end's images for the ESP32-C3's direct boot, after
`tests/TestSupport/RV32/Sifive.lean`.  The references are to the ESP32-C3 Technical Reference
Manual, version 1.4 (the TRM).  When the first 8 bytes of flash are the word `0xAEDB041D` twice,
the ROM of a chip of revision v0.3 or later maps flash through the cache at `0x42000000` for
instruction fetches and jumps to `0x42000008`, the image's ninth byte (TRM section 7.2, and the
README of Espressif's `esp32c3-direct-boot-example`).  The flash is read-only through the cache, so
no store changes the code.  The data bus reaches SRAM 1, 384 KiB at `0x3FC80000` (TRM Table
3.3-1).  The images keep their stack in its first 368 KiB, below the ROM's data near its top, which
they never use.

At the jump, as `diagProgram` recorded on a chip of revision v0.4, the CPU runs from the crystal
divided by 2, 20 MHz, timer group 0's watchdog runs in its flash boot mode and resets the chip
after 26,000,000 cycles of the 20 MHz APB clock, 1.3 s, the RTC watchdog is disabled, and the
super watchdog feeds itself (TRM sections 6.2.4.1 and 12.2.2.4, and `RTC_CNTL_SWD_CONF_REG`
`0x84B00000`).  The initialization nevertheless sets all three: it writes the write-protect key
`0x50D83AA1` to `RTC_CNTL_WDTWPROTECT_REG`, 0 to `RTC_CNTL_WDTCONFIG0_REG`, and 0 to the key
again, writes the key `0x8F1D312A` to `RTC_CNTL_SWD_WPROTECT_REG`, sets
`RTC_CNTL_SWD_AUTO_FEED_EN`, bit 31 of `RTC_CNTL_SWD_CONF_REG`, with a read-modify-write, and
clears the key, and writes the key to `TIMG_WDTWPROTECT_REG` of timer group 0, `0x00400000` to
its `TIMG_WDTCONFIG0_REG`, which clears `TIMG_WDT_EN` and `TIMG_WDT_FLASHBOOT_MOD_EN` and sets
`TIMG_WDT_CONF_UPDATE_EN` so that the change takes effect, and 0 to the key.  The register
addresses are those of ESP-IDF v5.4.1's `rtc_cntl_reg.h` and `timer_group_reg.h`.  `wdtOps` lists
these accesses as the `InitOp`s of `LeanExe/RV32/Init.lean`, and `init` is their code.

UART0 keeps the configuration in which the ROM printed its boot messages: 8 data bits, 1 stop bit,
no parity, and the crystal's 40 MHz divided by 347 3/16, 115,212 baud, on the pins GPIO21 (TX) and
GPIO20 (RX).  Its registers are words from `0x60000000`: `UART_FIFO_REG` at 0, whose read takes a
byte from the receive FIFO and whose write puts one in the transmit FIFO, and `UART_STATUS_REG` at
`0x1C`, with `UART_RXFIFO_CNT` in bits 9 to 0 and `UART_TXFIFO_CNT` in bits 25 to 16 (TRM section
26.6).  `esp32Tick` instantiates the echo's register map: data at index 0 in both directions,
status at index 7, a byte waiting while bits 9 to 0 are not 0, and room to send while bits 25 to
16 are 0, an empty transmit FIFO.

`platform` names the 368 KiB of SRAM 1 as Normal memory and the peripheral space from `0x60000000`
to `0x600D0FFF` as devices: UART0, the RTC controller at `0x60008000`, timer group 0 at
`0x6001F000`, I2C0 at `0x60013000`, and the system registers at `0x600C0000` lie among them.

A program that runs from SRAM: SRAM 1 holds the same bytes at `0x3FC80000` on the data bus and at
`0x40380000` on the instruction bus, in the same order (TRM section 3.3.2 and Table 3.3-1), and the
CPU fetches from it without the cache.  The image `sramImage` holds the program's words from the
file's offset `sramProgOffset`, `0x400`, after the magic, the boot code, and zeros.  The boot code
sets SP, runs the initialization, and copies the program's words from the flash's data-bus mapping
at `0x3C000400` to `0x3FC80000` with a loop of `LW` and `SW`, `copyLoop`.  The data bus reads
byte `k` of the flash at `0x3C000000 + k` through the same mapping as the instruction bus at
`0x42000000 + k` (TRM section 3.3.3.1 and Table 3.3-2).  `FENCE.I` then makes the later
instruction fetches observe the copy (the Zifencei chapter of the unprivileged specification), and
`JALR x0` jumps to `0x40380000`, where the generator placed the program.  `sramImage` takes the
room of the program's code, 128 KiB by default, and the pages of an area, none by default.  The
room starts at `0x3FC80000` and ends at `sramEnd room`, which for the default room is `sramLimit`,
`0x3FCA0000`.  Without an area the stack's limit is the room's end, and with one the area's
header lies at the room's end and the stack's limit at the area's end.  `sramPlatform room` names
only the bytes from the room's end to `stackTop` as Normal memory, so that no store of the program
reaches its code.
-/

namespace TestSupport.RV32.Esp32c3

open LeanExe.RV32 TestSupport.Bare LeanExe.Native

/-- The echo for UART0 of the ESP32-C3. -/
def esp32Tick (s v : UInt64) : UInt64 × UInt64 := echoTick 0 0 7 0x3FF 0x3FF0000 0 s v

verified_compile (pages := 1) (cap := 1) esp32Compiled := [readReq, writeReq, echoTick, esp32Tick]

/-- The device window of the requests: UART0's base. -/
def devBase : UInt32 := 0x60000000

/-- The first 368 KiB of SRAM 1 as Normal memory, and the peripheral space from `devBase`,
`0x60000000` to `0x600D0FFF` (TRM Figure 3.2-1), as devices. -/
def platform : Platform :=
  { normal := fun b => b - 0x3FC80000 < 0x5C000, device := fun a => a - devBase < 0xD1000 }

/-- The stack's limit, the base of SRAM 1. -/
def stackLimit : UInt32 := 0x3FC80000

/-- The initial SP, 368 KiB above the base of SRAM 1. -/
def stackTop : UInt32 := 0x3FCDC000

/-- The address at which the ROM maps the flash's first byte for instruction fetches. -/
def flashBase : UInt32 := 0x42000000

/-- The address of the image's first instruction, where the ROM jumps. -/
def entry : UInt32 := 0x42000008

/-- The two words that select the direct boot, at the start of flash. -/
def magic : List UInt32 := [0xAEDB041D, 0xAEDB041D]

/-- The write-protect key of the RTC watchdog and of the timer groups' watchdogs. -/
def wdtKey : UInt32 := 0x50D83AA1

/-- The write-protect key of the super watchdog. -/
def swdKey : UInt32 := 0x8F1D312A

/-- The watchdogs' accesses: the RTC watchdog disabled, the super watchdog set to feed itself by a
read-modify-write of `RTC_CNTL_SWD_CONF_REG`, and timer group 0's watchdog disabled, each between
writes of its write-protect key and of 0. -/
def wdtOps : List InitOp :=
  [.write 0x600080A8 wdtKey, .write 0x60008090 0, .write 0x600080A8 0,
    .write 0x600080B0 swdKey, .rmw 0x600080AC 0 0x80000000, .write 0x600080B0 0,
    .write 0x6001F064 wdtKey, .write 0x6001F048 0x00400000, .write 0x6001F064 0]

/-- The initialization: the code of the watchdogs' accesses. -/
def init : List Instr := initCode wdtOps

/-- The image's layout: at the direct boot's entry, SP 368 KiB above the base of SRAM 1, and the
watchdogs' initialization. -/
def boot : Boot := { org := entry, sp := stackTop, init }

/-- The bytes of a direct-boot image of the instructions `is`: the two words of `magic`, then the
instructions. -/
def directBytes (is : List Instr) : List UInt8 := magic.flatMap wordBytes ++ imageBytes is

/-- The generator's result `g` gives a direct-boot image whose bytes have the number `n` and the
length `len`. -/
def directFileOk (g : GenM (List Instr)) (n len : Nat) : Bool :=
  match g with
  | .ok is =>
      LeanExe.FileNat.natOfBytesPaired (directBytes is) == n && (directBytes is).length == len
  | .error _ => false

/-- The echo's instructions: the step `esp32Tick`, function 5 of `esp32Compiled.module`, from the
state 3. -/
def echoProgram : GenM (List Instr) :=
  bootProgram boot esp32Compiled.module 5 [3] stackLimit devBase 0 0

/-- The bytes of the echo's image. -/
def echoImage : GenM (List UInt8) := do
  return directBytes (← echoProgram)

/-- The address of the loop's head of the echo's `main`. -/
def echoHead : UInt32 := boot.loopHead esp32Compiled.module 5 [3]

/-- The registers that the diagnostic image records: the reset cause, the RTC watchdog's five
configuration words, the super watchdog's, the RTC clock configuration, timer group 0's six
watchdog words and its clock gate, timer group 1's first three watchdog words, the CPU clock's two
words, the peripheral clock enables and resets, UART0's divider, status, two configuration words,
and core clock, the strapping pins, the eFuse words 0 to 4 of the repeat data, the cache control,
and the MMU entries 0, 1, 63, and 64. -/
def diagRegs : List Nat :=
  [0x60008038, 0x60008090, 0x60008094, 0x60008098, 0x6000809C, 0x600080A0, 0x600080AC, 0x60008070,
    0x6001F048, 0x6001F04C, 0x6001F050, 0x6001F054, 0x6001F058, 0x6001F05C, 0x6001F0FC,
    0x60020048, 0x6002004C, 0x60020050,
    0x600C0008, 0x600C0058, 0x600C0010, 0x600C0018,
    0x60000014, 0x6000001C, 0x60000020, 0x60000024, 0x60000078,
    0x60004038,
    0x60008830, 0x60008834, 0x60008838, 0x6000883C, 0x60008840,
    0x600C4000, 0x600C5000, 0x600C5004, 0x600C50FC, 0x600C5100]

/-- The program's address on the instruction bus in SRAM 1. -/
def sramCode : UInt32 := 0x40380000

/-- The same bytes on the data bus, through which the copy writes the program. -/
def sramCodeData : UInt32 := 0x3FC80000

/-- The default room of the program's code: 128 KiB. -/
def sramCodeSize : Nat := 0x20000

/-- The end on the data bus of a room of `room` bytes for the program's code. -/
def sramEnd (room : Nat) : UInt32 := sramCodeData + UInt32.ofNat room

/-- The stack's limit of a program in SRAM in the default room without an area: the end of the
room on the data bus. -/
def sramLimit : UInt32 := 0x3FCA0000

theorem sramEnd_codeSize : sramEnd sramCodeSize = sramLimit := rfl

/-- The Normal memory of a program in SRAM whose code has a room of `room` bytes: from the room's
end to `stackTop`. -/
def sramPlatform (room : Nat := sramCodeSize) : Platform :=
  { normal := fun b => b - sramEnd room < stackTop - sramEnd room, device := platform.device }

/-- The area's header of a program in SRAM whose code has a room of `room` bytes, for an area of
`pages` pages: the room's end, and 0 without an area. -/
def sramHeader (room pages : Nat) : UInt32 := if pages = 0 then 0 else sramEnd room

/-- The stack's limit of that program: the area's end, and the room's end without an area. -/
def sramLimitOf (room pages : Nat) : UInt32 :=
  if pages = 0 then sramEnd room else sramEnd room + UInt32.ofNat (LeanExe.areaSize pages)

theorem sramHeader_zero (room : Nat) : sramHeader room 0 = 0 := rfl

theorem sramLimitOf_zero (room : Nat) : sramLimitOf room 0 = sramEnd room := rfl

/-- The address at which the data bus maps the flash's first byte, read-only (TRM section 3.3.3.1
and Table 3.3-2). -/
def flashData : UInt32 := 0x3C000000

/-- The offset of the program's first byte in the file of an image whose program runs from SRAM,
after the magic and the boot code. -/
def sramProgOffset : Nat := 0x400

/-- The copy of `n` words from the flash's data bus at `flashData + sramProgOffset` to
`sramCodeData`: x5 holds the source, x6 the destination, and x7 the destination's end, and each
pass loads a word into x4, stores it, advances x5 and x6 by 4, and branches back while x6 differs
from x7, so the loop copies at least one word. -/
def copyLoop (n : Nat) : List Instr :=
  liWord 5 (flashData.toNat + sramProgOffset) ++ liWord 6 sramCodeData.toNat ++
    liWord 7 (sramCodeData.toNat + 4 * n) ++
    [.lw 4 5 0, swImm 4 6 0, .addi 5 5 4, .addi 6 6 4, Instr.bTo (.bne 6 7) (-16)]

/-- The boot code of a direct-boot image whose program of `n` words runs from SRAM: the setting of
SP and the initialization of `B`, the copy of the program to `sramCodeData`, `FENCE.I`, and
`JALR x0` to `sramCode`. -/
def sramBoot (B : Boot) (n : Nat) : List Instr :=
  B.start ++ B.init ++ copyLoop n ++ [.fencei] ++ liWord 5 sramCode.toNat ++ [.jalr 0 5 0]

/-- The bytes of a direct-boot image whose program `prog` runs from SRAM: the magic and the boot
code, zeros up to `sramProgOffset`, and the program's words. -/
def sramBytes (B : Boot) (prog : List Instr) : List UInt8 :=
  directBytes (sramBoot B prog.length) ++
    List.replicate (sramProgOffset - (directBytes (sramBoot B prog.length)).length) 0 ++
    imageBytes prog

/-- The direct-boot image of step `k` of `m` from the state `s0`, run from SRAM, with the device
window from `devBase`, a room of `room` bytes for the program's code, and an area of `pages`
pages, none when `pages` is 0. -/
def sramImage (B : Boot) (m : Wasm.Module) (k : Nat) (s0 : List UInt64)
    (room : Nat := sramCodeSize) (pages : Nat := 0) : GenM (List UInt8) := do
  let prog ← genProgram m k s0 sramCode (sramLimitOf room pages) devBase (sramHeader room pages)
    pages udivmod64
  if 4 * prog.length > room then
    throw s!"a program of {4 * prog.length} bytes exceeds the {room} bytes of its room"
  if sramProgOffset < (directBytes (sramBoot B prog.length)).length then
    throw s!"boot code beyond the program's offset {sramProgOffset}"
  return sramBytes B prog

/-- The bytes of `sramImage B m k s0 room pages` have the number `n` and the length `len`. -/
def sramFileOk (B : Boot) (m : Wasm.Module) (k : Nat) (s0 : List UInt64) (n len : Nat)
    (room : Nat := sramCodeSize) (pages : Nat := 0) : Bool :=
  match sramImage B m k s0 room pages with
  | .ok bytes => LeanExe.FileNat.natOfBytesPaired bytes == n && bytes.length == len
  | .error _ => false

/-- The address of the loop's head of step `k` of `m` from `s0` run from SRAM. -/
def sramHead (m : Wasm.Module) (k : Nat) (s0 : List UInt64) : UInt32 :=
  after sramCode (mainStart s0 (biasOf m k s0))

/-- The diagnostic image, which no theorem covers: at the entry it stores x1 to x6 at the base of
SRAM 1, then each register of `diagRegs` after them, adds 1 to the word at the base of RTC FAST
memory, which a reset keeps, and spins without feeding a watchdog, so that each watchdog reset
records the next boot. -/
def diagProgram : List Instr :=
  liWord 7 0x3FC80000 ++
  (List.range 6).map (fun i => swImm (field 8 (i + 1)) 7 (field 4096 (4 * i))) ++
  (diagRegs.zipIdx.flatMap fun (a, i) =>
    liWord 5 a ++ [.lw 6 5 0, swImm 6 7 (field 4096 (24 + 4 * i))]) ++
  liWord 5 0x50000000 ++ [.lw 6 5 0, .addi 6 6 1, swImm 6 5 0, .jal 0 0 0 0 0]

/-- The bytes of the diagnostic image. -/
def diagImage : GenM (List UInt8) := pure (directBytes diagProgram)

end TestSupport.RV32.Esp32c3
