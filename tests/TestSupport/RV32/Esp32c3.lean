module

public import LeanExe.RV32.Image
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
addresses are those of ESP-IDF v5.4.1's `rtc_cntl_reg.h` and `timer_group_reg.h`.

UART0 keeps the configuration in which the ROM printed its boot messages: 8 data bits, 1 stop bit,
no parity, and the crystal's 40 MHz divided by 347 3/16, 115,212 baud, on the pins GPIO21 (TX) and
GPIO20 (RX).  Its registers are words from `0x60000000`: `UART_FIFO_REG` at 0, whose read takes a
byte from the receive FIFO and whose write puts one in the transmit FIFO, and `UART_STATUS_REG` at
`0x1C`, with `UART_RXFIFO_CNT` in bits 9 to 0 and `UART_TXFIFO_CNT` in bits 25 to 16 (TRM section
26.6).  `esp32Tick` instantiates the echo's register map: data at index 0 in both directions,
status at index 7, a byte waiting while bits 9 to 0 are not 0, and room to send while bits 25 to
16 are 0, an empty transmit FIFO.

`platform` names the 368 KiB of SRAM 1 as Normal memory and the 65,536 words from `0x60000000` as
devices: UART0, the RTC controller at `0x60008000`, and timer group 0 at `0x6001F000` lie among
them.
-/

namespace TestSupport.RV32.Esp32c3

open LeanExe.RV32 TestSupport.Bare LeanExe.Native

/-- The echo for UART0 of the ESP32-C3. -/
def esp32Tick (s v : UInt64) : UInt64 × UInt64 := echoTick 0 0 7 0x3FF 0x3FF0000 0 s v

verified_compile (pages := 1) (cap := 1) esp32Compiled := [readReq, writeReq, echoTick, esp32Tick]

/-- The device window of the requests: UART0's base. -/
def devBase : UInt32 := 0x60000000

/-- The first 368 KiB of SRAM 1 as Normal memory, and the 65,536 words from `devBase` as devices. -/
def platform : Platform :=
  { normal := fun b => b - 0x3FC80000 < 0x5C000, device := fun a => a - devBase < 0x40000 }

/-- The stack's limit, the base of SRAM 1. -/
def stackLimit : UInt32 := 0x3FC80000

/-- The initial SP, 368 KiB above the base of SRAM 1. -/
def stackTop : UInt32 := 0x3FCDC000

/-- The address of the image's first instruction, where the ROM jumps. -/
def entry : UInt32 := 0x42000008

/-- The two words that select the direct boot, at the start of flash. -/
def magic : List UInt32 := [0xAEDB041D, 0xAEDB041D]

/-- The write-protect key of the RTC watchdog and of the timer groups' watchdogs. -/
def wdtKey : Nat := 0x50D83AA1

/-- The write-protect key of the super watchdog. -/
def swdKey : Nat := 0x8F1D312A

/-- The initialization: the RTC watchdog and timer group 0's watchdog disabled, and the super
watchdog set to feed itself.  x5 holds a block's base, and x6 and x7 the values. -/
def init : List Instr :=
  liWord 5 0x60008000 ++ liWord 6 wdtKey ++
  [swImm 6 5 0xA8, swImm 0 5 0x90, swImm 0 5 0xA8] ++
  liWord 6 swdKey ++
  [swImm 6 5 0xB0, .lw 6 5 0xAC, .lui 7 0x80000, .or 6 6 7, swImm 6 5 0xAC, swImm 0 5 0xB0] ++
  liWord 5 0x6001F000 ++ liWord 6 wdtKey ++
  [swImm 6 5 0x64, .lui 6 0x400, swImm 6 5 0x48, swImm 0 5 0x64]

/-- The device accesses of the initialization, where `v` is the value that its read of
`RTC_CNTL_SWD_CONF_REG` returns. -/
def initTrace (v : UInt32) : List Access :=
  [.write 0x600080A8 0x50D83AA1, .write 0x60008090 0, .write 0x600080A8 0,
    .write 0x600080B0 0x8F1D312A, .read 0x600080AC v, .write 0x600080AC (v ||| 0x80000000),
    .write 0x600080B0 0,
    .write 0x6001F064 0x50D83AA1, .write 0x6001F048 0x00400000, .write 0x6001F064 0]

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
