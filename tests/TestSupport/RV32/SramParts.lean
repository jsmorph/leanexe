module

public import LeanExe.RV32.Proof.Parts
public import TestSupport.RV32.Esp32c3Boot

@[expose] public section

/-!
The kernel's check of an ESP32-C3 image run from SRAM in parts.  `sramHeadOk B L n` checks the
image's bytes before the program, the magic, the boot code for a program of `L` words, and zeros
up to `sramProgOffset`, against the first `sramProgOffset` bytes of the number `n`.  The program's
parts of `LeanExe/RV32/Parts.lean` check the bytes from `sramProgOffset` on, and
`sramFileOk_parts` joins them into `sramFileOk`.
-/

namespace TestSupport.RV32.Esp32c3

open LeanExe.RV32 LeanExe.FileNat

/-- The image's bytes before a program of `L` words: the magic, the boot code, and zeros up to
`sramProgOffset`. -/
def sramHeadBytes (B : Boot) (L : Nat) : List UInt8 :=
  directBytes (sramBoot B L) ++
    List.replicate (sramProgOffset - (directBytes (sramBoot B L)).length) 0

/-- The boot code for a program of `L` words ends before `sramProgOffset`, and the image's bytes
before the program are the first `sramProgOffset` bytes of the number `n`. -/
def sramHeadOk (B : Boot) (L n : Nat) : Bool :=
  decide ((directBytes (sramBoot B L)).length ≤ sramProgOffset) &&
    natOfBytesPaired (sramHeadBytes B L) == n % 256 ^ sramProgOffset

/-- The check of an image run from SRAM from its parts: the bytes before the program, and the
program's parts at `sramProgOffset` for the literal facts `fsIdx`, `targets`, and `b` and the
functions' sizes `ns`, with the trap stubs, `udivmod64`, and the reset routine in `tail`
bytes, for a room of `room` bytes and no area. -/
theorem sramFileOk_parts {B : Boot} {m : Wasm.Module} {k : Nat} {s0 : List UInt64}
    {fsIdx targets ns : List Nat} {b n len tail room : Nat}
    (hhead : sramHeadOk B (mainSize s0 b + ns.sum + tail / 4) n = true)
    (hr : reachedOk m k fsIdx targets = true) (hb : biasOk m s0 fsIdx targets b = true)
    (hmain : mainPartOk m k s0 sramCode devBase b fsIdx ns udivmod64 n sramProgOffset = true)
    (hlen : ns.length = (fnsOf m fsIdx).length)
    (hfun : functionsPartOk m s0 sramCode (sramEnd room) 0 0 b fsIdx targets ns n sramProgOffset 0
      ns.length = true)
    (htail : tailPartOk s0 b ns udivmod64 n sramProgOffset tail = true)
    (hsize : 4 * (mainSize s0 b + ns.sum) + tail ≤ room)
    (hl : len = sramProgOffset + (4 * (mainSize s0 b + ns.sum) + tail)) (hn : n < 256 ^ len) :
    sramFileOk B m k s0 n len room = true := by
  obtain ⟨is, hg, hil, hin⟩ :=
    genProgram_parts (limit := sramEnd room) (header := 0) (pages := 0) hr hb hmain hlen hfun htail
  have hL : is.length = mainSize s0 b + ns.sum + tail / 4 := by
    rw [length_imageBytes] at hil
    omega
  unfold sramHeadOk at hhead
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, natOfBytesPaired_eq] at hhead
  obtain ⟨hhl, hhn⟩ := hhead
  rw [← hL] at hhl hhn
  have hs : ¬ 4 * is.length > room := by omega
  have ho : ¬ sramProgOffset < (directBytes (sramBoot B is.length)).length := by omega
  have himg : sramImage B m k s0 room = .ok (sramBytes B is) := by
    unfold sramImage
    simp [sramLimitOf_zero, sramHeader_zero, hg, hs, ho, bind, Except.bind, pure, Except.pure]
  have hhlen : (sramHeadBytes B is.length).length = sramProgOffset := by
    rw [sramHeadBytes, List.length_append, List.length_replicate]
    omega
  have hbytes : sramBytes B is = sramHeadBytes B is.length ++ imageBytes is := rfl
  unfold sramFileOk
  rw [himg]
  simp only [Bool.and_eq_true, beq_iff_eq, natOfBytesPaired_eq]
  have hlen' : (sramBytes B is).length = len := by
    rw [hbytes, List.length_append, hhlen, hil, hl]
  refine ⟨?_, hlen'⟩
  have := slice_append (n := n) (o := 0) (l1 := sramHeadBytes B is.length) (l2 := imageBytes is)
    (by rw [hhn, hhlen, Nat.pow_zero, Nat.div_one])
    (by rw [Nat.zero_add, hhlen, hil, hin])
  rw [← hbytes, hlen', Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hn] at this
  exact this

end TestSupport.RV32.Esp32c3
