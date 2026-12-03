module

public import LeanExe.Native.Requests
public import LeanExe.RV32.Gen
public import LeanExe.RV32.Init
public import LeanExe.Pipeline.Implements
public import TestSupport.RV32.Font5x7

@[expose] public section

/-!
A driver of the ESP32-C3 board's display for programs with requests: a 0.42 inch OLED of 72 x 40
pixels on an SSD1306-compatible controller at the I2C address `0x3C`, with SDA on GPIO5 and SCL on
GPIO6, which the driver drives through the C3's I2C controller, I2C0 at `0x60013000` (ESP32-C3
Technical Reference Manual, version 1.4, chapter 28; the TRM below), at 20 kHz.

`i2cInit`, a part of an image's initialization, enables I2C0's clock (`SYSTEM_EXT0_CLK_EN`, bit 7
of `SYSTEM_PERIP_CLK_EN0_REG`, TRM Register 16.3) and configures I2C0: `I2C_SCLK` from the 40 MHz
crystal divided by 20, 2 MHz (`I2C_CLK_CONF_REG` `0x200013`, Register 28.16, section 28.4.1),
master mode with open-drain outputs through the pads (`I2C_CTR_REG` `0x31B`, Register 28.11,
section 28.4.6), and in `I2C_SCLK` cycles of 0.5 us a low period of 50, a high period of 31 with
19 for the rise, a data hold of 11 and a sample point of 25, and start hold, restart setup, stop
setup, and stop hold of 50 (section 28.4.7, which also gives the limits that these values meet,
and the SSD1306 datasheet's Table 13-6, whose minimums they exceed), and both input
filters at 7 cycles (`I2C_FILTER_CFG_REG` `0x377`, Register 28.15).  The bus has only the pads'
pull-ups, about 45 kOhm (ESP32-C3 datasheet), and at 100 kHz the display did not acknowledge its
address; 20 kHz leaves 9.5 us for each rise.  It resets both FIFOs, clears the interrupt
bits, and synchronizes the configuration with `I2C_CONF_UPGATE` (section 28.4.5).  It then routes
I2C0's SDA and SCL, GPIO matrix signals 54 and 53 (TRM Table 5.11-1), to GPIO5 and GPIO6 with
their outputs always enabled and open-drain pads, and back to I2C0's inputs, and gives both pins
the GPIO function with input and pull-up (TRM sections 5.4.3 and 5.5.2).  `i2cOps` lists these
accesses as the `InitOp`s of `LeanExe/RV32/Init.lean`, and `i2cInit` is their code.

A transaction of `len` bytes, the address byte first, runs in chunks of at most 32 bytes, the size
of the TX RAM (section 28.4.10), each a command sequence ended by END, or by STOP for the last
(section 28.4.9): the first chunk's sequence is RSTART, WRITE of its bytes with the acknowledgment
checked, and END or STOP, and each later chunk's is WRITE and END or STOP.  For each chunk the
driver writes its bytes to `I2C_DATA_REG`, then the commands to `I2C_COMD0_REG` onward, then
`I2C_CTR_REG` with `I2C_TRANS_START`, reads `I2C_INT_RAW_REG` until END_DETECT, TRANS_COMPLETE,
or an error bit (NACK, ARBITRATION_LOST, TIME_OUT, SCL_ST_TO, SCL_MAIN_ST_TO) is set (Register
28.22), and clears the interrupt bits.  Before the first chunk it resets the TX FIFO and writes
`I2C_CONF_UPGATE` (section 28.5.4.2, steps 4 to 7).

At its start and after every chunk that ended with an error bit, the driver clears the bus,
transaction 1, whose requests `clearReq` gives.  It starts 9 SCL pulses so that a slave that holds
SDA low releases it (section 28.4.4), reads `I2C_SCL_SP_CONF_REG` 256 times as a wait, and ends the
pulses with the count 0 and `I2C_CONF_UPGATE`, as esp-hal v1.2.0 does when its bus clear does not
finish.  It then sends a flush from the byte `0xFF` in the reset FIFO: RSTART, WRITE of one byte
without the acknowledgment check, and STOP, followed by another 256 reads.  The pulses take 0.45 ms
and the flush about 1 ms at 20 kHz, and 256 windows take at least 1.3 ms when a window takes 5 us,
where the integer sum's windows take about 0.45 ms.  ESP-IDF and esp-hal reset the whole peripheral
after an error on the C3, since its `I2C_FSM_RST` does not reliably reset the state machine, but the
system register of that reset lies beyond the requests' window.  Tests on the board determined the
sequence.  After an error that left SDA held low, `I2C_SCL_RST_SLV_EN` stayed 1, and the next
transaction hung without an end or error bit until the count 0 ended the pulses, so the driver waits
a fixed number of reads instead of reading until that bit is 0.  With `I2C_FSM_RST` before the
pulses of every restart, every transaction failed, so the driver does not use it.  After a NACK, the
controller kept the next byte of the aborted chunk and sent it first in every later transaction, so
that the display saw a wrong address.  Neither the FIFO reset nor `I2C_FSM_RST` cleared that byte,
and a transaction of two bytes without the acknowledgment check took only one from the FIFO.  The
flush sends the kept byte, or, when no byte is kept, the byte `0xFF`, a read of the reserved address
`0x7F`.

The position `t` within a transaction from 2 is `64 c + s` for chunk `c` and step `s`:
`s < 32` a byte, 32 to 34 the commands, 35 the start, 36 the reads, 37 the clearing, 40 and 41 the
FIFO reset, and 42 the update bit.

The interface: a program keeps an `Oled`, from `oledInit`, in its state and gives the driver three
lines of 12 characters, each as two words, characters 0 to 7 in the first from its low byte and 8
to 11 in the second's low 4 bytes, where a byte outside `0x20` to `0x7E` shows as ".".  After a
window whose request was the driver's read, `rd` of the state that `oledTurn` returned being 1, the
program passes the value read to `oledTake`.  In a window that it gives the display, it calls
`oledTurn` with the three lines, unless `oledIdle` holds for them, and performs the request that
`oledTurn` returns.  The driver first clears the bus, initializes the controller with `initCmd`,
then clears all 8
pages of 128 columns of the controller's memory, then writes line 1 to page 0, line 2 to page 2,
and line 3 to page 4 of the visible window, which begins at column `colOff` of the controller's
memory, each as 12 cells of the glyph of `TestSupport.RV32.Font5x7` and a blank column, and
afterwards writes again each line whose text differs from the text that it last wrote there, from
a snapshot taken when the line's transaction starts.  `oledIdle` holds when no transaction is in
progress and every line shows its text.  `oledTake`, `oledIdle`, and `oledTurn` are `@[inline]`,
so that a step's window passes no copy of the driver's state to a call, and a program's
`verified_compile` lists `hwReq`, `hwNext`, `initCmd`, `glyph`, and `txByte`, which take and return
words.  `busReq` gives the transitions of a bit-banged transaction for the probe of
`tests/TestSupport/RV32/Esp32c3Oled.lean`.
-/

namespace TestSupport.RV32.Display

open LeanExe.Native LeanExe.RV32 TestSupport.RV32.Font5x7
open LeanExe.Pipeline (Flat)

/-- The driver's state: a control word, the text of the line in transfer, the text that each
line shows, valid for the lines of `drawn`, and the completed chunks in the low half of `acks`
with the chunks that ended with an error bit in its high half.  The control word holds the
transaction `job` in bits 7 to 0, 0 for none, 1 for the bus clear, 2 for the controller's
initialization, 3 to 10 for the clearing of pages 0 to 7, and 11 to 13 for lines 1
to 3, the position `t` in bits 23 to 8, `rd` in bit 24, 1 when the driver's last request read
`I2C_INT_RAW_REG` or `I2C_SCL_SP_CONF_REG`, `drawn` in bits 27 to 25, bit `i` set once line
`i + 1` was written, and `err` in bit 29, set when a chunk ended with an error bit. -/
structure Oled where
  ctl : UInt64
  ta : UInt64
  tb : UInt64
  s1a : UInt64
  s1b : UInt64
  s2a : UInt64
  s2b : UInt64
  s3a : UInt64
  s3b : UInt64
  acks : UInt64

instance : Flat Oled (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64) :=
  ⟨fun d => (d.ctl, d.ta, d.tb, d.s1a, d.s1b, d.s2a, d.s2b, d.s3a, d.s3b, d.acks)⟩

@[inline] def Oled.job (d : Oled) : UInt64 := d.ctl &&& 0xFF
@[inline] def Oled.t (d : Oled) : UInt64 := (d.ctl >>> 8) &&& 0xFFFF
@[inline] def Oled.rd (d : Oled) : UInt64 := (d.ctl >>> 24) &&& 1
@[inline] def Oled.drawn (d : Oled) : UInt64 := (d.ctl >>> 25) &&& 7
@[inline] def Oled.err (d : Oled) : UInt64 := (d.ctl >>> 29) &&& 1

/-- The words of the driver's state, in the order of its `Flat` instance. -/
def oledWords (d : Oled) : List UInt64 :=
  [d.ctl, d.ta, d.tb, d.s1a, d.s1b, d.s2a, d.s2b, d.s3a, d.s3b, d.acks]

/-- The driver at the first step of the bus clear. -/
def oledInit : Oled := ⟨0x2801, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The request of transition `t` of a transaction of `len` bytes on the pins of the masks `sda`
and `scl`, with the byte `cur` in transfer. -/
def busReq (sda scl len cur t : UInt64) : UInt64 :=
  if t == 0 then writeReq 0x1009 sda
  else if t == 1 then writeReq 0x1009 scl
  else
    let u := t - 2
    if u < 28 * len then
      let w := u % 28
      if w < 24 then
        let q := w % 3
        if q == 0 then
          if (cur >>> (7 - w / 3)) &&& 1 == 1 then writeReq 0x100A sda else writeReq 0x1009 sda
        else if q == 1 then writeReq 0x100A scl
        else writeReq 0x1009 scl
      else if w == 24 then writeReq 0x100A sda
      else if w == 25 then writeReq 0x100A scl
      else if w == 26 then readReq 0x100F
      else writeReq 0x1009 scl
    else
      let x := u - 28 * len
      if x == 0 then writeReq 0x1009 sda
      else if x == 1 then writeReq 0x100A scl
      else writeReq 0x100A sda

/-- The column of the controller's memory where the visible window begins. -/
@[inline] def colOff : UInt64 := 28

/-- Byte `k` of the controller's initialization, after its address byte, each command checked
against the SSD1306 datasheet, Rev 1.1, section 9 and the charge pump's note: the control byte of a
stream of commands, then display off (`0xAE`), the clock divider and oscillator `0x80` (`0xD5`), the
multiplex ratio 40 (`0xA8 0x27`), the display offset 0 (`0xD3 0x00`), the charge pump on (`0x8D
0x14`), the start line 0 (`0x40`), normal display (`0xA6`), display of the memory (`0xA4`), page
addressing (`0x20 0x02`), the segment remap (`0xA1`), the reversed COM scan (`0xC8`), the
alternative COM pin configuration (`0xDA 0x12`), the contrast `0xAF` (`0x81`), the precharge
`0x22` (`0xD9`), the VCOMH level `0x20` (`0xDB`), no scroll (`0x2E`), and display on (`0xAF`).  It
follows U8g2's `u8x8_d_ssd1306_72x40_er_init_seq` without its `0xAD 0x30`, which the datasheet does
not define. -/
def initCmd (k : UInt64) : UInt64 :=
  if k == 1 then 0x00 else if k == 2 then 0xAE else if k == 3 then 0xD5 else if k == 4 then 0x80
  else if k == 5 then 0xA8 else if k == 6 then 0x27 else if k == 7 then 0xD3
  else if k == 8 then 0x00 else if k == 9 then 0x8D else if k == 10 then 0x14
  else if k == 11 then 0x40 else if k == 12 then 0xA6 else if k == 13 then 0xA4
  else if k == 14 then 0x20 else if k == 15 then 0x02 else if k == 16 then 0xA1
  else if k == 17 then 0xC8 else if k == 18 then 0xDA else if k == 19 then 0x12
  else if k == 20 then 0x81 else if k == 21 then 0xAF else if k == 22 then 0xD9
  else if k == 23 then 0x22 else if k == 24 then 0xDB else if k == 25 then 0x20
  else if k == 26 then 0x2E else 0xAF

/-- The number of bytes of transaction `j`: the bus clear's 1, the initialization's 28, and a
page's address, three commands with their control bytes, the data's control byte, and 128 columns
for a clearing or 72 for a line. -/
@[inline] def txLen (j : UInt64) : UInt64 :=
  if j == 1 then 1 else if j == 2 then 28 else if j ≤ 10 then 136 else 80

/-- The page of transaction `j` from 3: pages 0 to 7 for the clearings, then 0, 2, and 4. -/
@[inline] def pageOf (j : UInt64) : UInt64 :=
  if j ≤ 10 then j - 3 else if j == 11 then 0 else if j == 12 then 2 else 4

/-- The first column of transaction `j` from 3: 0 for a clearing, `colOff` for a line. -/
@[inline] def colOf (j : UInt64) : UInt64 := if j ≤ 10 then 0 else colOff

/-- Byte `k` of transaction `j`, whose line's text is `ta`, `tb`, with "." for a character outside
`0x20` to `0x7E`. -/
def txByte (j ta tb k : UInt64) : UInt64 :=
  if k == 0 then (if j == 1 then 0xFF else 0x78)
  else if j == 2 then initCmd k
  else if k == 1 || k == 3 || k == 5 then 0x80
  else if k == 2 then (0xB0 : UInt64) ||| pageOf j
  else if k == 4 then colOf j &&& 15
  else if k == 6 then (0x10 : UInt64) ||| (colOf j >>> 4)
  else if k == 7 then 0x40
  else if j ≤ 10 then 0
  else
    let e := k - 8
    let col := e % 6
    if col == 5 then 0
    else
      let p := e / 6
      let c := if p < 8 then (ta >>> (8 * p)) &&& 255 else (tb >>> (8 * (p - 8))) &&& 255
      (glyph (if c < 0x20 || c > 0x7E then 0x2E else c) >>> (8 * col)) &&& 255

/-- Whether line `i`'s text `a`, `b` differs from what the display shows, `sa`, `sb`. -/
@[inline] def stale (d : Oled) (bitI a b sa sb : UInt64) : Bool :=
  d.drawn &&& bitI == 0 || a != sa || b != sb

/-- Whether no transaction is in progress and every line shows its text. -/
@[inline] def oledIdle (d : Oled) (l1a l1b l2a l2b l3a l3b : UInt64) : Bool :=
  d.job == 0 && !(stale d 1 l1a l1b d.s1a d.s1b) && !(stale d 2 l2a l2b d.s2a d.s2b) &&
    !(stale d 4 l3a l3b d.s3a d.s3b)

/-- The bits of `I2C_INT_RAW_REG` that end a chunk: END_DETECT, TRANS_COMPLETE, and the error
bits. -/
@[inline] def endBits : UInt64 := 0x65A8

/-- The error bits of `I2C_INT_RAW_REG`: ARBITRATION_LOST, TIME_OUT, NACK, SCL_ST_TO, and
SCL_MAIN_ST_TO. -/
@[inline] def errBits : UInt64 := 0x6520

/-- The value `v` that the last request read, when that request was the driver's read: in the bus
clear, `I2C_SCL_SP_CONF_REG`, whose value the driver does not use; in a transaction,
`I2C_INT_RAW_REG`, where a bit of `endBits` moves to the clearing step and an error bit also sets
`err`, with the chunk counted in `acks`. -/
@[inline] def oledTake (d : Oled) (v : UInt64) : Oled :=
  if d.rd == 1 then
    let c := d.ctl ^^^ 0x1000000
    if d.job == 1 then { d with ctl := c }
    else if v &&& errBits != 0 then
      { d with ctl := (c + 0x100) ||| 0x20000000, acks := d.acks + 0x100000000 }
    else if v &&& endBits != 0 then { d with ctl := c + 0x100, acks := d.acks + 1 }
    else { d with ctl := c }
  else d

/-- The number of bytes of chunk `c` of a transaction of `len` bytes. -/
@[inline] def chunkLen (len c : UInt64) : UInt64 := if len - 32 * c < 32 then len - 32 * c else 32

/-- The request at the position `t` of the bus clear's pulses: it starts 9 SCL pulses
(`I2C_SCL_SP_CONF_REG` `0x13`, TRM section 28.4.4) and synchronizes at the positions 40 and 41,
waits through 256 reads of `I2C_SCL_SP_CONF_REG` at 42 to 297, and ends the pulses with the count
0 and synchronizes again at 298 and 299. -/
@[inline] def clearPulse (t : UInt64) : UInt64 :=
  if t == 40 then writeReq 0x4C20 0x13
  else if t == 41 then writeReq 0x4C01 0xB1B
  else if t < 298 then readReq 0x4C20
  else if t == 298 then writeReq 0x4C20 0x10
  else writeReq 0x4C01 0xB1B

/-- The request at the position `t` of the bus clear's flush: it resets the TX FIFO, writes the
byte `0xFF`, the commands RSTART, WRITE 1 without the acknowledgment check, and STOP,
synchronizes, and starts the flush at the positions 300 to 307, waits through 256 reads of
`I2C_SCL_SP_CONF_REG` at 308 to 563, and clears the interrupt bits at 564. -/
@[inline] def clearFlush (t : UInt64) : UInt64 :=
  if t == 300 then writeReq 0x4C06 0x608B
  else if t == 301 then writeReq 0x4C06 0x408B
  else if t == 302 then writeReq 0x4C07 0xFF
  else if t == 303 then writeReq 0x4C16 0x3000
  else if t == 304 then writeReq 0x4C17 0x801
  else if t == 305 then writeReq 0x4C18 0x1000
  else if t == 306 then writeReq 0x4C01 0xB1B
  else if t == 307 then writeReq 0x4C01 0x33B
  else if t < 564 then readReq 0x4C20
  else writeReq 0x4C09 0x3FFFF

/-- The request at the position `t` of the bus clear, transaction 1: the pulses, then the
flush. -/
@[inline] def clearReq (t : UInt64) : UInt64 := if t < 300 then clearPulse t else clearFlush t

/-- The request at the position `t` of transaction `j` of `len` bytes whose line's text is `ta`,
`tb`, with the bus clear's requests from `clearReq`. -/
def hwReq (j ta tb len t : UInt64) : UInt64 :=
  if j == 1 then clearReq t
  else
    let c := t >>> 6
    let s := t &&& 63
    let n := chunkLen len c
    let last := 32 * c + n == len
    if s < 32 then writeReq 0x4C07 (txByte j ta tb (32 * c + s))
    else if s == 32 then writeReq 0x4C16 (if c == 0 then 0x3000 else 0x900 ||| n)
    else if s == 33 then
      writeReq 0x4C17 (if c == 0 then 0x900 ||| n else if last then 0x1000 else 0x2000)
    else if s == 34 then writeReq 0x4C18 (if last then 0x1000 else 0x2000)
    else if s == 35 then writeReq 0x4C01 0x33B
    else if s == 36 then readReq 0x4C08
    else if s == 37 then writeReq 0x4C09 0x3FFFF
    else if s == 40 then writeReq 0x4C06 0x608B
    else if s == 41 then writeReq 0x4C06 0x408B
    else writeReq 0x4C01 0xB1B

/-- The position after the request at `t` in transaction `j` of `len` bytes, where `err` is set
when the chunk ended with an error bit; `0xFFFF` after the transaction's last step.  A read's step
stays, since `oledTake` moves past it. -/
def hwNext (j len t err : UInt64) : UInt64 :=
  if j == 1 then (if t == 564 then 0xFFFF else t + 1)
  else
    let c := t >>> 6
    let s := t &&& 63
    let n := chunkLen len c
    if s == 40 || s == 41 then t + 1
    else if s == 42 then 0
    else if s + 1 < n then t + 1
    else if s < 32 then 64 * c + 32
    else if s == 32 then t + 1
    else if s == 33 then (if c == 0 then t + 1 else 64 * c + 35)
    else if s == 34 || s == 35 then t + 1
    else if s == 36 then t
    else if err == 1 || 32 * c + n == len then 0xFFFF
    else 64 * (c + 1)

/-- The control word with the transaction `j` at its first step, 40, from `c`. -/
@[inline] def withJob (c j : UInt64) : UInt64 :=
  (c &&& (0xE000000 : UInt64)) ||| j ||| ((40 : UInt64) <<< 8)

/-- The next request on the display's bus for the lines `l1a` to `l3b`: of the transaction in
progress, or of the transaction of the first line whose text the display does not show.  After the
last step of a transaction, the state names the next setup transaction, or none, and records the
line that the transaction wrote as shown.  After a transaction that ended with an error bit, it
starts again from the bus clear, with no line shown. -/
@[inline] def oledTurn (d : Oled) (l1a l1b l2a l2b l3a l3b : UInt64) : Oled × UInt64 :=
  let d :=
    if d.job != 0 then d
    else if stale d 1 l1a l1b d.s1a d.s1b then
      { d with ctl := withJob d.ctl 11, ta := l1a, tb := l1b }
    else if stale d 2 l2a l2b d.s2a d.s2b then
      { d with ctl := withJob d.ctl 12, ta := l2a, tb := l2b }
    else { d with ctl := withJob d.ctl 13, ta := l3a, tb := l3b }
  let j := d.job
  let len := txLen j
  let t := d.t
  let r := hwReq j d.ta d.tb len t
  let t' := hwNext j len t d.err
  if t' == 0xFFFF then
    let c := d.ctl &&& (0xE000000 : UInt64)
    if d.err == 1 then ({ d with ctl := withJob 0 1 }, r)
    else if j < 10 then ({ d with ctl := withJob c (j + 1) }, r)
    else if j == 10 then ({ d with ctl := c }, r)
    else if j == 11 then ({ d with ctl := c ||| 0x2000000, s1a := d.ta, s1b := d.tb }, r)
    else if j == 12 then ({ d with ctl := c ||| 0x4000000, s2a := d.ta, s2b := d.tb }, r)
    else ({ d with ctl := c ||| 0x8000000, s3a := d.ta, s3b := d.tb }, r)
  else
    let rd : UInt64 := if r >>> 63 == 0 then 0x1000000 else 0
    ({ d with
      ctl := (d.ctl &&& (0x2E000000 : UInt64)) ||| j ||| (t' <<< 8) ||| rd }, r)

/-- The accesses of I2C0's initialization: its clock, by a read-modify-write of
`SYSTEM_PERIP_CLK_EN0_REG`, its configuration, its FIFOs and interrupt bits, the synchronization,
and then the pins, in the GPIO matrix and in the IO MUX. -/
def i2cOps : List InitOp :=
  [.rmw 0x600C0010 0 0x80,
    .write 0x60013054 0x200013, .write 0x60013004 0x31B,
    .write 0x60013000 49, .write 0x60013040 49, .write 0x60013044 49, .write 0x60013048 49,
    .write 0x6001304C 49, .write 0x60013030 10, .write 0x60013034 24,
    .write 0x60013038 (30 + 18 * 512), .write 0x60013084 50,
    .write 0x60013018 0x708B, .write 0x60013018 0x408B, .write 0x60013050 0x377,
    .write 0x60013024 0x3FFFF, .write 0x60013004 0xB1B,
    .write 0x60004088 4, .write 0x6000408C 4, .write 0x60004568 0x236, .write 0x6000456C 0x235,
    .write 0x60004228 0x46, .write 0x6000422C 0x45, .write 0x60004024 0x60,
    .write 0x60009018 0x1B00, .write 0x6000901C 0x1B00]

/-- I2C0's initialization: the code of its accesses. -/
def i2cInit : List Instr := initCode i2cOps

/-- The initialization of the bus's pins `ns`: for each, its IO MUX word, its pad, and its
output's source, then their output bits cleared and their output enables cleared.  x5 holds a
block's base and x6 the values. -/
def gpioInit (ns : List Nat) : List Instr :=
  let mask := ns.foldl (fun m n => m ||| (1 <<< n)) 0
  liWord 5 0x60009000 ++ liWord 6 0x1B00 ++
  ns.map (fun n => swImm 6 5 (field 4096 (4 + 4 * n))) ++
  liWord 5 0x60004000 ++ [.addi 6 0 4] ++
  ns.map (fun n => swImm 6 5 (field 4096 (0x74 + 4 * n))) ++
  [.addi 6 0 0x280] ++ ns.map (fun n => swImm 6 5 (field 4096 (0x554 + 4 * n))) ++
  liWord 6 mask ++ [swImm 6 5 0xC, swImm 6 5 0x28]

end TestSupport.RV32.Display
