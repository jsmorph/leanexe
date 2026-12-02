module

public import LeanExe.RV32.Proof.Init
public import TestSupport.RV32.Esp32c3
public import TestSupport.RV32.Oled

@[expose] public section

/-!
The initializations of the ESP32-C3 board as device accesses.  `wdt_ok` and `i2c_ok` state that
every access of the watchdogs' list `wdtOps` and of I2C0's list `i2cOps` names an aligned word of
the platform's device space, `0x60000000` to `0x600D0FFF`, which `platform` and `sramPlatform`
share.  `wdt_trace` and `i2c_trace` give their traces as lists of accesses, where `σ 0` is the
value that the list's read-modify-write reads: `RTC_CNTL_SWD_CONF_REG` with bit 31 set in the
watchdogs' list, and `SYSTEM_PERIP_CLK_EN0_REG` with bit 7 set in I2C0's.
-/

namespace TestSupport.RV32.Esp32c3

open LeanExe.RV32 TestSupport.RV32.Display

/-- Every access of the watchdogs' initialization names a device register. -/
theorem wdt_ok : ∀ op ∈ wdtOps, OpOk platform op := by decide

/-- Every access of I2C0's initialization names a device register. -/
theorem i2c_ok : ∀ op ∈ i2cOps, OpOk platform op := by decide

theorem initReads_wdt : initReads wdtOps = 1 := rfl

theorem initReads_i2c : initReads i2cOps = 1 := rfl

/-- The watchdogs' accesses, where `σ 0` is the value read from `RTC_CNTL_SWD_CONF_REG`. -/
theorem wdt_trace (σ : Nat → UInt32) :
    initTrace wdtOps σ =
      [.write 0x600080A8 0x50D83AA1, .write 0x60008090 0, .write 0x600080A8 0,
        .write 0x600080B0 0x8F1D312A, .read 0x600080AC (σ 0),
        .write 0x600080AC (σ 0 ||| 0x80000000), .write 0x600080B0 0,
        .write 0x6001F064 0x50D83AA1, .write 0x6001F048 0x00400000, .write 0x6001F064 0] := by
  simp [wdtOps, wdtKey, swdKey, initTrace, opTrace, opReads]

/-- I2C0's accesses, where `σ 0` is the value read from `SYSTEM_PERIP_CLK_EN0_REG`. -/
theorem i2c_trace (σ : Nat → UInt32) :
    initTrace i2cOps σ =
      [.read 0x600C0010 (σ 0), .write 0x600C0010 (σ 0 ||| 0x80),
        .write 0x60013054 0x200013, .write 0x60013004 0x31B,
        .write 0x60013000 49, .write 0x60013040 49, .write 0x60013044 49, .write 0x60013048 49,
        .write 0x6001304C 49, .write 0x60013030 10, .write 0x60013034 24,
        .write 0x60013038 9246, .write 0x60013084 50,
        .write 0x60013018 0x708B, .write 0x60013018 0x408B, .write 0x60013050 0x377,
        .write 0x60013024 0x3FFFF, .write 0x60013004 0xB1B,
        .write 0x60004088 4, .write 0x6000408C 4, .write 0x60004568 0x236,
        .write 0x6000456C 0x235, .write 0x60004228 0x46, .write 0x6000422C 0x45,
        .write 0x60004024 0x60, .write 0x60009018 0x1B00, .write 0x6000901C 0x1B00] := by
  simp [i2cOps, initTrace, opTrace]

end TestSupport.RV32.Esp32c3
