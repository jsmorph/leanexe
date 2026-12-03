module

public import TestSupport.RV32.IntBoot
public import TestSupport.RV32.IntSumReplies

@[expose] public section

/-!
The integer sum's board theorem, after `crc_board_prefix` of
`tests/TestSupport/M7/CrcBoardFile.lean`.  `int_call` states Talos's run of `intTick`, function 15
of `intCompiled.module`, from `intCompiled.intTick.aligned`: the module has no tables, so the
invariant `IntInv` between windows is the heap's alignment, which `intInv_initial` gives for the
module's initial store.  `int_stepCall` is the step's call fact that `main_run` takes, with
`IntInv` before and after a call, `resetOk_noArea` the reset routine's fact for a program without
an area, and `devBus_writeOf_ne` states for writes what `devBus`'s law `readOf_read_ne` states for
reads, the premise of `int_replies`.

`int_board_prefix` holds for every image whose bytes pass the kernel's check `hk`.  For every
sequence `σ` of the values that device reads return, every number `N` of windows below `2 ^ 64`,
every code map that holds the file's words in flash and the program's words at `sramCode`, and
every state at the direct boot's entry whose memory holds the file's bytes at the flash's
data-bus mapping, the model reaches `sramCode` under `bootPlatform` with the
initialization's accesses, and from there, under `sramPlatform`, the loop's head with the accesses
`w` of the first `N` windows appended, whose reads take the values of `σ` after the
initialization's two.  The bytes that `w` writes to `UART_FIFO_REG` begin the replies of `specRun`
to the complete lines of the bytes that it reads there, the part of the replies not yet written
is a suffix of the last line's reply, and after one more window the parser's state is that of
`feedAll` over the bytes read and the display words are `numLine` of its count and sum.  One code
map stands for the fetches before and after the copy: the flash's words lie at `0x42000000` and
the program at `0x40380000`, and the processor fetches at `0x40380000 + k` the byte that the copy
stored at `0x3FC80000 + k` (TRM section 3.3.2), which the model does not represent.
-/

namespace TestSupport.RV32.IntSum

open Wasm LeanExe.Pipeline LeanExe.ProofKit LeanExe.Requests LeanExe.RV32 TestSupport.RV32.Esp32c3

/-- What a loop of `intTick` must keep from one window to the next besides the allocator's
invariant: the heap is aligned. -/
def IntInv (heap : Heap) (_ : Store Unit) : Prop := heap.Aligned

/-- The heap of `initialHeap` is aligned. -/
theorem intInv_initial :
    IntInv (Verified.initialHeap intCompiled.tables) intCompiled.module.initialStore :=
  ⟨by decide +kernel, nofun, nofun⟩

/-- The heap of `initialHeap` lies at the module's initial store, whose memory cap the compiler
admits. -/
theorem int_initial :
    (Verified.initialHeap intCompiled.tables).At (intCompiled.module.initialStore : Store Unit) ∧
      (intCompiled.module.initialStore : Store Unit).memoryCap intCompiled.module 0 ≤ 65535 := by
  obtain ⟨hAt, hCap, -⟩ := intCompiled.initial
  exact ⟨hAt, hCap⟩

set_option maxRecDepth 100000 in
/-- A call of the wrapper from a store with a heap at it, the memory cap that the compiler's
theorem admits, and `IntInv`: from some fuel on, every run makes only aligned 64-bit accesses
inside memory, and the call returns the words of `intTick s v` and leaves a store with a heap at
it, the same memory caps, and `IntInv`. -/
theorem int_call (env : HostEnv Unit) {heap : Heap} {store : Store Unit} (s : IntState)
    (v : UInt64) (hAt : heap.At store) (hJ : IntInv heap store)
    (hCap : store.memoryCap intCompiled.module 0 ≤ 65535) :
    (∃ N, ∀ fuel ≥ N, AlignedRun fuel intCompiled.module 15 store
      ((intWords s ++ [v]).map Value.i64).reverse env) ∧
    Runs false env intCompiled.module 15 store ((intWords s ++ [v]).map Value.i64).reverse
      fun final values =>
        ∃ heap' : Heap, heap'.At final ∧ IntInv heap' final ∧
          final.memoryCaps = store.memoryCaps ∧
          values.reverse = (intWords (intTick s v).1 ++ [(intTick s v).2]).map Value.i64 := by
  obtain ⟨hAl, hRun⟩ := intCompiled.intTick.aligned env store heap
    ((intWords s ++ [v]).map Value.i64) (s, v) hAt trivial rfl Separate.nil hCap
    ⟨hJ, nofun, nofun⟩
  exact ⟨hAl, hRun.mono fun final values ⟨heap', hAt', hOwn, hCaps, _, _, hAl', _⟩ =>
    ⟨heap', hAt', hAl', hCaps, hOwn⟩⟩

/-- Talos's run of `intTick` keeps `IntInv`. -/
theorem int_stepCall : StepCall intCompiled.module 15 intWords intTick IntInv IntInv :=
  fun _ _ s v hat hJ hcap =>
    let ⟨hal, hrun⟩ := int_call {} s v hat hJ hcap
    ⟨fun _ => hal, hrun⟩

/-- A write of a register's word on `devBus dev` is no write of another register's. -/
theorem devBus_writeOf_ne (dev : UInt32) (r r' : UInt64) (v : UInt32) (hr : r.toNat < 65536)
    (hr' : r'.toNat < 65536) (hne : r ≠ r') :
    (devBus dev).writeOf r ((devBus dev).write r' v) = none := by
  show (if dev + UInt32.ofNat (4 * r'.toNat) = dev + UInt32.ofNat (4 * r.toNat) then some v
    else none) = none
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
  exact fun h => hne (devAddr_inj hr' hr h).symm

/-- The integer sum on the ESP32-C3 board from reset, for every image whose bytes pass the
kernel's check `hk`: for every sequence `σ` of the values that device reads return, every number
`N` of windows below `2 ^ 64`, every code map that holds the file's words in flash and the
program's words at `sramCode`, and every state at the direct boot's entry whose memory holds the
file's bytes at the flash's data-bus mapping, the model reaches
`sramCode` with the initialization's accesses and then the loop's head with the accesses `w` of
the first `N` windows appended.  The bytes that `w` writes to `UART_FIFO_REG` begin the replies to
the complete lines of the bytes that it reads there, the replies not yet written are a suffix of
the last line's reply, and after one more window the parser's state is that of `feedAll` over the
bytes read and the display words are `numLine` of its count and sum. -/
theorem int_board_prefix {n len : Nat}
    (hk : sramFileOk intBoot intCompiled.module 15 (intWords intInit) n len = true)
    (σ : Nat → UInt32) (N : Nat) (hN : N < 2 ^ 64) :
    ∃ prog, genProgram intCompiled.module 15 (intWords intInit) sramCode sramLimit devBase 0 0
        udivmod64 = .ok prog ∧
      ∀ code : UInt32 → Option UInt32, Flash code n len → CodeAt code sramCode prog →
      ∀ b : State, Reset entry b → FlashData b n len →
        let w := windows (reqTrace (devBus devBase) intTick intInit (fun j => σ (j + 2))) N
        let bs := (dataIn (devBus devBase) intUart w).map UInt64.toUInt8
        let replies := (specRun (0, 0) (completeLines bs)).map replyOf
        let st := (reqRun intTick intInit (fun j => σ (j + 2)) (N + 1)).state
        ∃ t, Reach bootPlatform σ code b t ∧ t.pc = sramCode ∧ t.trace = initTrace intOps σ ∧
          ∃ s, Reach sramPlatform σ code t s ∧ s.pc = intHead ∧
            s.trace = initTrace intOps σ ++ w ∧
            dataOut (devBus devBase) intUart w <+: replies.flatten ∧
            (st.acc = (feedAll (Acc.start 0 0) bs).1 ∧
              (st.l2a, st.l2b) = numLine 0x4E st.acc.count ∧
              (st.l3a, st.l3b) = numLine 0x53 st.acc.sum) ∧
            ∃ rest, dataOut (devBus devBase) intUart w ++ rest = replies.flatten ∧
              rest <:+ replies.getLastD [] := by
  obtain ⟨prog, hg, -, -, -⟩ := sramFileOk_ok hk
  rw [sramLimitOf_zero, sramEnd_codeSize, sramHeader_zero] at hg
  refine ⟨prog, hg, fun code hf hcode b hb hd => ?_⟩
  intro w bs replies st
  obtain ⟨prog', hg', t, r, p, sp, tr, rd, -⟩ := int_boot (σ := σ) hk hf b hb hd
  rw [hg, Except.ok.injEq] at hg'
  subst hg'
  obtain ⟨hal, hdev, hfit, hstk, hsr⟩ :=
    int_ready (intCompiled.module.initialStore : Store Unit) t sp
  obtain ⟨s, rs, ps, trs⟩ := main_run (P := sramPlatform) (σ := σ) (code := code)
    (words := intWords) (tick := intTick) (fun _ => rfl) int_stepCall
    (resetOk_noArea int_noArea) int_imports hg hcode hal
    int_covered hdev int_initial.1 intInv_initial int_initial.2 intInit rfl t p hfit hstk hsr N
  rw [tr, rd] at trs
  exact ⟨t, r, p, tr, s, rs, ps, trs,
    int_replies (devBus devBase) (devBus_writeOf_ne devBase) (fun j => σ (j + 2)) N hN⟩

end TestSupport.RV32.IntSum

#print axioms TestSupport.RV32.IntSum.int_call
#print axioms TestSupport.RV32.IntSum.int_stepCall
#print axioms TestSupport.RV32.IntSum.intInv_initial
#print axioms TestSupport.RV32.IntSum.devBus_writeOf_ne
#print axioms TestSupport.RV32.IntSum.int_board_prefix
