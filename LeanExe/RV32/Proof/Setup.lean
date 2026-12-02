module

public import LeanExe.RV32.Setup
public import LeanExe.RV32.Proof.Access
public import LeanExe.RV32.Proof.Prologue
public import LeanExe.Proof.Area

@[expose] public section

/-!
The run of the setup of `LeanExe/RV32/Setup.lean`, after `LeanExe/M7/Proof/Setup.lean`.
`run_clearLoop` runs `clearLoop` by induction on the number of words from x5 to x6: each pass
stores x0 at x5, adds 4 to x5, and branches back while x5 lies below x6 as unsigned numbers, so the
loop leaves when x5 reaches x6, with every byte from x5's first value below x6 zero.
`run_storeWords` runs the stores of the prefix's nonzero words by induction on the words: the
bytes that `store32` writes for a word are the bytes from which `wordsOf` formed it, and a zero
word's bytes are the zeros that the loop left.  `storeRel_init` derives the relation `StoreRel` for
`initStore m cap`, the store in which a module starts with a memory cap of `cap` pages, from a
memory that holds `areaByte` of the module's initial store at each byte of the area.  `setup_run`
joins them: after the setup, every byte of the area holds `areaByte`, the prefix's bytes by
`areaPrefixBytes_getElem` and the others by `areaByte_tail`, so the machine holds the module's
initial store in the area.  The setup writes x5 to x7 and no other register.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Addresses and bytes -/

theorem ofNat_add_ne {a : UInt32} {x y : Nat} (hx : a.toNat + x < 4294967296)
    (hy : a.toNat + y < 4294967296) (hne : x ≠ y) :
    a + UInt32.ofNat x ≠ a + UInt32.ofNat y := by
  intro h
  have := congrArg UInt32.toNat h
  rw [toNat_add_ofNat hx, toNat_add_ofNat hy] at this
  omega

theorem add_ofNat_congr (a : UInt32) {x y : Nat} (h : x = y) :
    a + UInt32.ofNat x = a + UInt32.ofNat y := by
  rw [h]

/-- A word store at `a` gives the bytes from `a` those of the word. -/
theorem store32_in {m : UInt32 → UInt8} {a v : UInt32} {j : Nat} (hj : j < 4) :
    store32 m a v (a + UInt32.ofNat j) = (v >>> (UInt32.ofNat j * 8)).toUInt8 := by
  have e : a + UInt32.ofNat j - a = UInt32.ofNat j := by
    rw [UInt32.add_comm, UInt32.add_sub_cancel]
  have hlt : UInt32.ofNat j < 4 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', show (4 : UInt32).toNat = 4 from rfl]
    omega
  simp only [store32, e, hlt, ↓reduceIte]

/-- A word store at `a` leaves every byte outside its four. -/
theorem store32_out {m : UInt32 → UInt8} {a v b : UInt32}
    (h : ∀ j < 4, b ≠ a + UInt32.ofNat j) : store32 m a v b = m b := by
  apply store32_far
  intro hlt
  have hj : (b - a).toNat < 4 := by
    rw [UInt32.lt_iff_toNat_lt] at hlt
    exact hlt
  apply h _ hj
  rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]

theorem zero_byte (x : UInt32) : ((0 : UInt32) >>> x).toUInt8 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  simp

/-- Byte `k` of a word, as `store32` writes it, as a number. -/
theorem toNat_wordByte (v : UInt32) {k : Nat} (hk : k < 4) :
    ((v >>> (UInt32.ofNat k * 8)).toUInt8).toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  have := toNat_byte v (UInt32.ofNat k) k (by rw [UInt32.toNat_ofNat']; omega) hk
  rwa [UInt8.toNat_toUInt32] at this

theorem length_wordsOf : ∀ bs : List UInt8, (wordsOf bs).length = bs.length / 4
  | [] => rfl
  | [_] => by simp [wordsOf]
  | [_, _] => by simp [wordsOf]
  | [_, _, _] => by simp [wordsOf]
  | _ :: _ :: _ :: _ :: rest => by
      simp only [wordsOf, List.length_cons, length_wordsOf rest]
      omega

/-- Byte `j` of the bytes `bs` is byte `j % 4` of word `j / 4` of `wordsOf bs`. -/
theorem wordsOf_byte : ∀ (bs : List UInt8) (j : Nat) {w : UInt32}, (wordsOf bs)[j / 4]? = some w →
    bs[j]? = some (w >>> (UInt32.ofNat (j % 4) * 8)).toUInt8
  | [], _, _, h => by
      rw [show wordsOf [] = [] from rfl, List.getElem?_nil] at h; cases h
  | [a], _, _, h => by
      rw [show wordsOf [a] = [] from rfl, List.getElem?_nil] at h; cases h
  | [a, b], _, _, h => by
      rw [show wordsOf [a, b] = [] from rfl, List.getElem?_nil] at h; cases h
  | [a, b, c], _, _, h => by
      rw [show wordsOf [a, b, c] = [] from rfl, List.getElem?_nil] at h; cases h
  | b0 :: b1 :: b2 :: b3 :: rest, j, w, h => by
      have e : wordsOf (b0 :: b1 :: b2 :: b3 :: rest) =
          (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) ::
            wordsOf rest := rfl
      rw [e] at h
      by_cases hj : j < 4
      · rw [show j / 4 = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h
        have hw : w.toNat = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
          rw [← h]
          exact toNat_bytes32 _ _ _ _
        have hb := toNat_wordByte w (k := j % 4) (Nat.mod_lt _ (by decide))
        rw [hw] at hb
        have h0 := b0.toNat_lt
        have h1 := b1.toNat_lt
        have h2 := b2.toNat_lt
        have h3 := b3.toNat_lt
        simp only [Nat.reducePow] at h0 h1 h2 h3
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        all_goals
          first
            | show some b0 = some _
            | show some b1 = some _
            | show some b2 = some _
            | show some b3 = some _
          congr 1
          apply UInt8.toNat_inj.mp
          rw [hb]
          simp only [Nat.reduceMod, Nat.reduceMul, Nat.reducePow]
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
        rw [show (k + 4) / 4 = k / 4 + 1 by omega, List.getElem?_cons_succ] at h
        have ih := wordsOf_byte rest k h
        rw [show (k + 4) % 4 = k % 4 by omega, show k + 4 = k + 1 + 1 + 1 + 1 from rfl,
          List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ]
        exact ih

/-! ## Register code -/

/-- Placed register code whose forms write neither x1 nor x2 runs, one step for each instruction,
to the state that `slotRun` gives, with the memory and what `Keeps` names unchanged. -/
theorem run_ops {s : State} {ops rest : List Instr} (h : ops.all Instr.opForm = true)
    (hc : CodeAt code s.pc (ops ++ rest)) :
    Reach P σ code s (slotRun P σ ops s) ∧ CodeAt code (slotRun P σ ops s).pc rest ∧
      (slotRun P σ ops s).pc = s.pc + UInt32.ofNat (4 * ops.length) ∧
      Keeps s (slotRun P σ ops s) ∧ (slotRun P σ ops s).mem = s.mem := by
  obtain ⟨c1, c2⟩ := CodeAt.append.mp hc
  obtain ⟨r, p, k⟩ := steps_slots (P := P) (σ := σ) (slotsOk_ops (P := P) (x2 := s.sp) h) c1
  exact ⟨r.reach, c2.at_eq p.symm, p, k, (slotRun_ops h s).1⟩

/-- `liWord d w` placed at the program counter sets `d`, one of x3 to x7, to `w` in two steps, and
keeps the memory, the other registers, and what `Keeps` names. -/
theorem run_liWord {s : State} {d : Fin 8} {w : Nat} {rest : List Instr} (hd : 3 ≤ d.val)
    (hw : w < 4294967296) (hc : CodeAt code s.pc (liWord d w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧ t.pc = s.pc + UInt32.ofNat (4 * 2) ∧
      Keeps s t ∧ t.mem = s.mem ∧ t.x d = UInt32.ofNat w ∧ ∀ e, e ≠ d → t.x e = s.x e := by
  obtain ⟨r, c, p, k, m⟩ := run_ops (P := P) (σ := σ) (liWord_ops d (by omega) w) hc
  obtain ⟨hx, he⟩ := slotRun_liWord (P := P) (σ := σ) d (by omega) hw s
  exact ⟨_, r, c, p, k, m, hx, he⟩

/-- `movConst d w` placed at the program counter, for a nonzero `w`, sets `d`, one of x3 to x7, to
`w`, and keeps the memory, the other registers, and what `Keeps` names. -/
theorem run_movConst {s : State} {d : Fin 8} {w : Nat} {rest : List Instr} (hd : 3 ≤ d.val)
    (hw : w < 4294967296) (h0 : w ≠ 0) (hc : CodeAt code s.pc (movConst d w ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (movConst d w).length) ∧
      Keeps s t ∧ t.mem = s.mem ∧ t.x d = UInt32.ofNat w ∧ ∀ e, e ≠ d → t.x e = s.x e := by
  obtain ⟨r, c, p, k, m⟩ := run_ops (P := P) (σ := σ) (movConst_ops d (by omega) w) hc
  obtain ⟨hx, he⟩ := slotRun_movConst (P := P) (σ := σ) d (by omega) hw s
  rw [show constReg d w = d by simp [constReg, h0]] at hx
  exact ⟨_, r, c, p, k, m, hx, he⟩

/-! ## The clearing loop -/

theorem add_four_back (a : UInt32) : a + 4 + 4 + UInt32.ofInt (-8) = a := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 a
  simp only [UInt32.toNat_add, toNat_ofInt32, show (4 : UInt32).toNat = 4 from rfl,
    Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Nat.reducePow]
  omega

theorem add_four_twelve (a : UInt32) : a + 4 + 4 + 4 = a + 12 := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 a
  simp only [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl,
    show (12 : UInt32).toNat = 12 from rfl, Nat.reducePow]
  omega

/-- A pass of `clearLoop` placed at the program counter, a multiple of 4, with the word at x5
Normal memory: the machine stores 0 at x5 and adds 4 to x5, and it returns to the loop's start when
x5 then lies below x6 and reaches the instruction after the loop otherwise. -/
theorem run_clearPass {s : State} (hc : CodeAt code s.pc clearLoop) (hal : s.pc % 4 = 0)
    (hw : WordOk P (s.x 5)) :
    ∃ u, Reach P σ code s u ∧ Keeps s u ∧ u.x 5 = s.x 5 + 4 ∧ u.x 6 = s.x 6 ∧
      u.mem = store32 s.mem (s.x 5) 0 ∧
      u.pc = if s.x 5 + 4 < s.x 6 then s.pc else s.pc + 12 := by
  unfold clearLoop at hc
  obtain ⟨c0, c12⟩ := CodeAt.cons.mp hc
  obtain ⟨c1, c2⟩ := CodeAt.cons.mp c12
  have hs0 : sext 12 (0 : Fin 4096).val = 0 := sext_small (k := 0) (by decide)
  have e0 : exec P σ (swImm 0 5 0) s =
      some { s with mem := store32 s.mem (s.x 5) 0, pc := s.pc + 4 } := by
    rw [exec_sw_ok (by rw [hs0, UInt32.add_zero]; exact hw), hs0, UInt32.add_zero, State.x_zero]
  generalize hu1 : ({ s with mem := store32 s.mem (s.x 5) 0, pc := s.pc + 4 } : State) = u1
    at e0
  have k1 : Keeps s u1 := by rw [← hu1]; exact (Keeps.refl s).withMem _ _
  have u1x : ∀ e, u1.x e = s.x e := fun e => by rw [← hu1]; rfl
  have u1m : u1.mem = store32 s.mem (s.x 5) 0 := by rw [← hu1]
  have u1p : u1.pc = s.pc + 4 := by rw [← hu1]
  have e1 : exec P σ (.addi 5 5 4) u1 = some { u1.setX 5 (s.x 5 + 4) with pc := u1.pc + 4 } := by
    rw [exec_addi, u1x 5, show sext 12 (4 : Fin 4096).val = 4 from sext_small (k := 4) (by decide)]
  generalize hu2 : ({ u1.setX 5 (s.x 5 + 4) with pc := u1.pc + 4 } : State) = u2 at e1
  have k2 : Keeps s u2 := by rw [← hu2]; exact (k1.setX _ (by decide) (by decide)).withPc _
  have u25 : u2.x 5 = s.x 5 + 4 := by
    rw [← hu2, State.x_withPc, State.x_setX_same _ _ _ (by decide)]
  have u26 : u2.x 6 = s.x 6 := by
    rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (by decide), u1x]
  have u2m : u2.mem = store32 s.mem (s.x 5) 0 := by
    rw [← hu2]
    exact (State.setX_mem _ _ _).trans u1m
  have u2p : u2.pc = s.pc + 4 + 4 := by rw [← hu2, u1p]
  have r2 : Reach P σ code s u2 := reach_exec c0 e0 (reach_exec (c1.at_eq u1p.symm) e1 (.refl _))
  have c2' := c2.at_eq u2p.symm
  have e2 := exec_bTo_bltu (P := P) (σ := σ) 5 6 (off := -8) (by decide) (by decide) (by decide) u2
  rw [u25, u26] at e2
  by_cases hlt : s.x 5 + 4 < s.x 6
  · rw [ite_eq_left hlt, u2p, add_four_back, jump_ok _ hal] at e2
    exact ⟨_, r2.trans (reach_exec c2' e2 (.refl _)), k2.withPc _, u25, u26, u2m,
      by rw [ite_eq_left hlt]⟩
  · rw [ite_eq_right hlt, u2p, add_four_twelve] at e2
    exact ⟨_, r2.trans (reach_exec c2' e2 (.refl _)), k2.withPc _, u25, u26, u2m,
      by rw [ite_eq_right hlt]⟩

/-- The run of `clearLoop` placed at the program counter, a multiple of 4, with `lo` in x5 and `hi`
in x6, where `lo` is a multiple of 4 below `hi`, `hi - lo` is a multiple of 4, and every byte from
`lo` below `hi` is `Ram`: the machine reaches the instruction after the loop with every byte from
`lo` below `hi` zero, every other byte kept, and what `Keeps` names unchanged. -/
theorem run_clearLoop {lo hi : UInt32} {s : State} (hc : CodeAt code s.pc clearLoop)
    (hal : s.pc % 4 = 0) (h5 : s.x 5 = lo) (h6 : s.x 6 = hi) (hlt : lo.toNat < hi.toNat)
    (h4 : (hi.toNat - lo.toNat) % 4 = 0) (hlo : lo % 4 = 0)
    (hram : ∀ j < hi.toNat - lo.toNat, Ram P (lo + UInt32.ofNat j)) :
    ∃ t, Reach P σ code s t ∧ t.pc = s.pc + 12 ∧ Keeps s t ∧
      (∀ j < hi.toNat - lo.toNat, t.mem (lo + UInt32.ofNat j) = 0) ∧
      (∀ b, (∀ j < hi.toNat - lo.toNat, b ≠ lo + UInt32.ofNat j) → t.mem b = s.mem b) := by
  obtain ⟨n, hn⟩ : ∃ n, hi.toNat = lo.toNat + 4 * (n + 1) :=
    ⟨(hi.toNat - lo.toNat) / 4 - 1, by omega⟩
  clear hlt h4
  have hhi := toNat_lt32 hi
  induction n generalizing s lo with
  | zero =>
      have hw : WordOk P (s.x 5) := by
        have := wordOk_of_ram (P := P) (sp := lo) (n := 4) (o := 0)
          (fun j hj => hram j (by omega)) hlo rfl (by omega)
        rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, ← h5] at this
      obtain ⟨u, r, k, -, -, um, up⟩ := run_clearPass (P := P) (σ := σ) hc hal hw
      have hge : ¬ s.x 5 + 4 < s.x 6 := by
        rw [h5, h6, UInt32.lt_iff_toNat_lt, show (4 : UInt32) = UInt32.ofNat 4 from rfl,
          toNat_add_ofNat (by omega)]
        omega
      rw [ite_eq_right hge] at up
      refine ⟨u, r, up, k, fun j hj => ?_, fun b hb => ?_⟩
      · rw [um, h5, store32_in (by omega), zero_byte]
      · rw [um, h5, store32_out fun j hj => hb j (by omega)]
  | succ n ih =>
      have hw : WordOk P (s.x 5) := by
        have := wordOk_of_ram (P := P) (sp := lo) (n := 4) (o := 0)
          (fun j hj => hram j (by omega)) hlo rfl (by omega)
        rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, ← h5] at this
      obtain ⟨u, r, k, u5, u6, um, up⟩ := run_clearPass (P := P) (σ := σ) hc hal hw
      have hlo4 : (lo + UInt32.ofNat 4).toNat = lo.toNat + 4 := toNat_add_ofNat (by omega)
      have hlt' : s.x 5 + 4 < s.x 6 := by
        rw [h5, h6, UInt32.lt_iff_toNat_lt, show (4 : UInt32) = UInt32.ofNat 4 from rfl, hlo4]
        omega
      rw [ite_eq_left hlt'] at up
      obtain ⟨t, r', p', k', hz, hk⟩ := ih (s := u) (lo := lo + UInt32.ofNat 4) (hc.at_eq up.symm)
        (by rw [up]; exact hal) (by rw [u5, h5] <;> rfl) (by rw [u6, h6]) (mod4_add hlo rfl)
        (fun j hj => by rw [add_ofNat_add]; exact hram (4 + j) (by omega)) (by omega)
      have hne : ∀ j < 4, ∀ j' < hi.toNat - (lo + UInt32.ofNat 4).toNat,
          lo + UInt32.ofNat j ≠ lo + UInt32.ofNat 4 + UInt32.ofNat j' := fun j hj j' hj' => by
        rw [add_ofNat_add]
        exact ofNat_add_ne (by omega) (by omega) (by omega)
      refine ⟨t, r.trans r', by rw [p', up], k.trans k', fun j hj => ?_, fun b hb => ?_⟩
      · by_cases hj4 : j < 4
        · rw [hk _ (hne j hj4), um, h5, store32_in hj4, zero_byte]
        · have := hz (j - 4) (by omega)
          rwa [add_ofNat_add, show 4 + (j - 4) = j by omega] at this
      · rw [hk b fun j' hj' => by
            rw [add_ofNat_add]
            exact hb (4 + j') (by omega),
          um, h5, store32_out fun j hj => hb j (by omega)]

/-! ## The stores of the prefix -/

/-- The base register of the stores of a word: after the `liWord 5` that `storeWords` emits when
x5 does not hold the address of the word's 2 KiB block, x5 holds that address. -/
theorem run_base {s : State} {header q : Nat} {cur : Option Nat} {rest : List Instr}
    (hq : header + 2048 * q < 4294967296)
    (hcur : ∀ q', cur = some q' → s.x 5 = UInt32.ofNat header + UInt32.ofNat (2048 * q'))
    (hc : CodeAt code s.pc
      ((if cur = some q then [] else liWord 5 (header + 2048 * q)) ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat
        (4 * (if cur = some q then [] else liWord 5 (header + 2048 * q)).length) ∧
      Keeps s t ∧ t.mem = s.mem ∧ t.x 5 = UInt32.ofNat header + UInt32.ofNat (2048 * q) := by
  by_cases h : cur = some q
  · rw [ite_eq_left h] at hc ⊢
    refine ⟨s, .refl _, hc, ?_, Keeps.refl s, rfl, hcur q h⟩
    rw [List.length_nil, Nat.mul_zero]
    exact (UInt32.add_zero _).symm
  · rw [ite_eq_right h] at hc ⊢
    obtain ⟨t, r, c, p, k, m, h5, -⟩ := run_liWord (P := P) (σ := σ) (d := 5) (by decide) hq hc
    exact ⟨t, r, c, p, k, m, by rw [h5, UInt32.ofNat_add]⟩

theorem getElem?_cons_div {α : Type} {w : α} {ws : List α} {j : Nat} {x : α} (hj : j < 4)
    (h : (w :: ws)[j / 4]? = some x) : x = w := by
  rw [show j / 4 = 0 by omega, List.getElem?_cons_zero, Option.some.injEq] at h
  exact h.symm

theorem getElem?_cons_div' {α : Type} {w : α} {ws : List α} {j : Nat} (hj : 4 ≤ j) :
    (w :: ws)[j / 4]? = ws[(j - 4) / 4]? := by
  rw [show j / 4 = (j - 4) / 4 + 1 by omega, List.getElem?_cons_succ]

/-- The stores of the nonzero words `ws` from word `i` of the area at `header`, where every byte
of those words is `Ram` and 0 before the stores: each byte of the words then holds its byte of its
word, as `store32` writes it, every other byte is kept, and what `Keeps` names is unchanged. -/
theorem run_storeWords {header : UInt32} (hal : header % 4 = 0) :
    ∀ (ws : List UInt32) (i : Nat) (cur : Option Nat) (s : State) (rest : List Instr),
    CodeAt code s.pc (storeWords header.toNat i cur ws ++ rest) →
    (∀ q, cur = some q → s.x 5 = header + UInt32.ofNat (2048 * q)) →
    header.toNat + 4 * (i + ws.length) < 4294967296 →
    (∀ j < 4 * ws.length, Ram P (header + UInt32.ofNat (4 * i + j))) →
    (∀ j < 4 * ws.length, s.mem (header + UInt32.ofNat (4 * i + j)) = 0) →
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = s.pc + UInt32.ofNat (4 * (storeWords header.toNat i cur ws).length) ∧ Keeps s t ∧
      (∀ j < 4 * ws.length, ∀ w, ws[j / 4]? = some w →
        t.mem (header + UInt32.ofNat (4 * i + j)) = (w >>> (UInt32.ofNat (j % 4) * 8)).toUInt8) ∧
      (∀ b, (∀ j < 4 * ws.length, b ≠ header + UInt32.ofNat (4 * i + j)) → t.mem b = s.mem b)
  | [], i, cur, s, rest, hc, _, _, _, _ => by
      have e : storeWords header.toNat i cur [] = [] := rfl
      rw [e] at hc ⊢
      refine ⟨s, .refl _, hc, ?_, Keeps.refl s, fun j hj => by simp at hj, fun _ _ => rfl⟩
      rw [List.length_nil, Nat.mul_zero]
      exact (UInt32.add_zero _).symm
  | w :: ws, i, cur, s, rest, hc, hcur, hfit, hram, hzero => by
      simp only [List.length_cons] at hfit hram hzero ⊢
      have hne : ∀ j < 4, ∀ j' < 4 * ws.length,
          header + UInt32.ofNat (4 * i + j) ≠ header + UInt32.ofNat (4 * (i + 1) + j') :=
        fun j hj j' hj' => ofNat_add_ne (by omega) (by omega) (by omega)
      by_cases hw0 : w = 0
      · have hsw : storeWords header.toNat i cur (w :: ws) =
            storeWords header.toNat (i + 1) cur ws := by
          simp only [storeWords, ite_eq_left hw0]
        rw [hsw] at hc
        obtain ⟨t, r, c, p, k, hm, hk⟩ := run_storeWords hal ws (i + 1) cur s rest hc hcur
          (by omega)
          (fun j hj => by
            rw [show 4 * (i + 1) + j = 4 * i + (4 + j) by omega]
            exact hram _ (by omega))
          (fun j hj => by
            rw [show 4 * (i + 1) + j = 4 * i + (4 + j) by omega]
            exact hzero _ (by omega))
        refine ⟨t, r, c, by rw [p, hsw], k, fun j hj x hx => ?_,
          fun b hb => hk b fun j' hj' => by
            rw [show 4 * (i + 1) + j' = 4 * i + (4 + j') by omega]
            exact hb _ (by omega)⟩
        by_cases hj4 : j < 4
        · rw [getElem?_cons_div hj4 hx, hw0, zero_byte, hk _ (hne j hj4)]
          exact hzero j (by omega)
        · rw [getElem?_cons_div' (by omega)] at hx
          have := hm (j - 4) (by omega) x hx
          rwa [show 4 * (i + 1) + (j - 4) = 4 * i + j by omega,
            show (j - 4) % 4 = j % 4 by omega] at this
      · have hcode : storeWords header.toNat i cur (w :: ws) =
            (if cur = some (i / 512) then [] else liWord 5 (header.toNat + 2048 * (i / 512))) ++
              (movConst 7 w.toNat ++ (swImm 7 5 (field 4096 (4 * (i % 512))) ::
                storeWords header.toNat (i + 1) (some (i / 512)) ws)) := by
          simp only [storeWords, ite_eq_right hw0, List.append_assoc, List.cons_append,
            List.nil_append]
        rw [hcode] at hc
        simp only [List.append_assoc, List.cons_append] at hc
        have hcur' : ∀ q', cur = some q' →
            s.x 5 = UInt32.ofNat header.toNat + UInt32.ofNat (2048 * q') := fun q' hq' => by
          rw [UInt32.ofNat_toNat]; exact hcur q' hq'
        obtain ⟨u1, r1, c1, p1, k1, m1, b1⟩ :=
          run_base (P := P) (σ := σ) (q := i / 512) (by omega) hcur' hc
        rw [UInt32.ofNat_toNat] at b1
        have hw0' : w.toNat ≠ 0 := fun h => hw0 (UInt32.toNat_inj.mp h)
        obtain ⟨u2, r2, c2, p2, k2, m2, w2, x2⟩ :=
          run_movConst (P := P) (σ := σ) (d := 7) (by decide) (toNat_lt32 w) hw0' c1
        rw [UInt32.ofNat_toNat] at w2
        have hb2 : u2.x 5 = header + UInt32.ofNat (2048 * (i / 512)) := by
          rw [x2 5 (by decide), b1]
        have hoff : sext 12 (field 4096 (4 * (i % 512))).val = UInt32.ofNat (4 * (i % 512)) := by
          rw [field_lt (by omega) (by decide), sext_small (by omega)]
        have haddr : u2.x 5 + sext 12 (field 4096 (4 * (i % 512))).val =
            header + UInt32.ofNat (4 * i) := by
          rw [hb2, hoff, add_ofNat_add]
          exact add_ofNat_congr _ (by omega)
        have hwo : WordOk P (u2.x 5 + sext 12 (field 4096 (4 * (i % 512))).val) := by
          rw [haddr]
          have := wordOk_of_ram (P := P) (sp := header + UInt32.ofNat (4 * i)) (n := 4) (o := 0)
            (fun j hj => by rw [add_ofNat_add]; exact hram j (by omega)) (mod4_add hal (by omega))
            rfl (by omega)
          rwa [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] at this
        obtain ⟨c3, c4⟩ := CodeAt.cons.mp c2
        have e3 := exec_sw_ok (P := P) (σ := σ) (s := u2) (t := 7) (n := 5) hwo
        rw [haddr, w2] at e3
        generalize hu3 : ({ u2 with
          mem := store32 u2.mem (header + UInt32.ofNat (4 * i)) w
          pc := u2.pc + 4 } : State) = u3 at e3
        have k3 : Keeps s u3 := by rw [← hu3]; exact (k1.trans k2).withMem _ _
        have m3 : u3.mem = store32 s.mem (header + UInt32.ofNat (4 * i)) w := by
          rw [← hu3]
          exact congrArg (fun mm => store32 mm (header + UInt32.ofNat (4 * i)) w) (m2.trans m1)
        have p3 : u3.pc = u2.pc + 4 := by rw [← hu3]
        have b3 : u3.x 5 = header + UInt32.ofNat (2048 * (i / 512)) := by
          rw [← hu3, State.x_withMem, hb2]
        obtain ⟨t, r, c, p, k, hm, hk⟩ := run_storeWords hal ws (i + 1)
          (some (i / 512)) u3 rest (c4.at_eq p3.symm)
          (fun q hq => by cases hq; exact b3)
          (by omega)
          (fun j hj => by
            rw [show 4 * (i + 1) + j = 4 * i + (4 + j) by omega]
            exact hram _ (by omega))
          (fun j hj => by
            rw [m3, store32_out (a := header + UInt32.ofNat (4 * i))
                (b := header + UInt32.ofNat (4 * (i + 1) + j)) fun j' hj' => by
                rw [add_ofNat_add]
                exact (hne j' hj' j hj).symm,
              show 4 * (i + 1) + j = 4 * i + (4 + j) by omega]
            exact hzero _ (by omega))
        refine ⟨t, r1.trans (r2.trans (reach_exec c3 e3 r)), c, ?_, k3.trans k,
          fun j hj x hx => ?_, fun b hb => ?_⟩
        · rw [p, p3, p2, p1, hcode]
          simp only [List.length_append, List.length_cons, add_ofNat_add]
          rw [show (4 : UInt32) = UInt32.ofNat 4 from rfl, add_ofNat_add, add_ofNat_add]
          exact add_ofNat_congr _ (by omega)
        · by_cases hj4 : j < 4
          · rw [getElem?_cons_div hj4 hx, hk _ (hne j hj4), m3, ← add_ofNat_add, store32_in hj4,
              Nat.mod_eq_of_lt hj4]
          · rw [getElem?_cons_div' (by omega)] at hx
            have := hm (j - 4) (by omega) x hx
            rwa [show 4 * (i + 1) + (j - 4) = 4 * i + j by omega,
              show (j - 4) % 4 = j % 4 by omega] at this
        · rw [hk b fun j' hj' => by
              rw [show 4 * (i + 1) + j' = 4 * i + (4 + j') by omega]
              exact hb _ (by omega),
            m3, store32_out (a := header + UInt32.ofNat (4 * i)) (b := b) fun j hj => by
              rw [add_ofNat_add]
              exact hb j (by omega)]

/-! ## The store in which a module starts -/

/-- A slot whose words are those of `wordOf v` holds `v`, for an `i32` or an `i64`. -/
theorem slotRel_wordOf {t : ValueType} {v : Value} (ht : intType t = true) (hv : HasType t v) :
    SlotRel v (wordOf v).toUInt32 (wordOf v >>> 32).toUInt32 := by
  cases t <;> simp only [intType, Bool.false_eq_true] at ht <;> cases v <;>
    simp only [HasType] at hv
  · rename_i x
    refine ⟨UInt32.toUInt32_toUInt64 x, ?_⟩
    apply UInt32.toNat_inj.mp
    rw [wordOf, toNat_hi64, UInt32.toNat_toUInt64]
    have := toNat_lt32 x
    simp only [show (0 : UInt32).toNat = 0 from rfl]
    omega
  · exact ⟨rfl, rfl⟩

/-- A machine whose memory holds at `area` the bytes of the area of the module's initial store
holds that store with a memory of `cap` pages, when the area lies at a multiple of 4, its bytes are
`Ram`, and its end lies at or below the stack's limit `lim`. -/
theorem storeRel_init {m : Module} {cap : Nat} {gts : List ValueType} {s : State}
    {area lim : UInt32} (hok : areaOk m cap = true) (hgt : globalTypesOf m = some gts)
    (hgl : gts.length ≤ 254) (hint : gts.all intType = true)
    (harea : ∀ j < areaSize cap, s.mem (area + UInt32.ofNat j) = areaByte m.initialStore j)
    (hram : ∀ j < areaSize cap, Ram P (area + UInt32.ofNat j))
    (hbelow : area.toNat + areaSize cap ≤ lim.toNat) (hal : area % 4 = 0) :
    StoreRel P area lim cap gts (initStore m cap) s := by
  unfold areaOk at hok
  cases hd : m.memory with
  | none => rw [hd] at hok; cases hok
  | some d =>
      rw [hd] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hok
      have hpg : (initStore m cap).mem.pages = d.pagesMin.toNat := initialStore_pages hd
      have hty : Typed gts (initStore m cap).globals.globals := typed_of_valueTypes _ _ hgt
      have hgl' := hty.length
      refine ⟨rfl, h3, hgl, by rw [hpg]; omega, ?_, hty, fun i hi => ?_, fun j hj => ?_, hram,
        hbelow, hal⟩
      · apply UInt32.toNat_inj.mp
        rw [toNat_load32_lo (x := UInt64.ofNat ((initStore m cap).mem.pages * 65536 - 8))
            fun k hk => by
              rw [harea k (by unfold areaSize; omega)]
              simp only [areaByte, ite_eq_left (show k < 8 by omega)]
              rfl,
          UInt32.toNat_ofNat', UInt64.toNat_ofNat', hpg]
        simp only [Nat.reducePow]
        omega
      · have hi' : i < gts.length := by omega
        have hti := hty.getElem hi'
        have hint' : intType gts[i] = true := List.all_eq_true.mp hint _ (List.getElem_mem hi')
        obtain ⟨e0, e1⟩ := load32_slot (m := s.mem) (a := area + UInt32.ofNat (8 * (i + 1)))
          (x := wordOf (initStore m cap).globals.globals[i]) fun k hk => by
            rw [add_ofNat_add, harea _ (by unfold areaSize; omega)]
            have e1 : (8 * (i + 1) + k) / 8 - 1 = i := by omega
            have e2 : (8 * (i + 1) + k) % 8 = k := by omega
            simp only [areaByte, e1, e2]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            have hi'' : i < (m.initialStore : Store Unit).globals.globals.length := hi
            rw [List.getElem?_eq_getElem hi'']
            rfl
        rw [add_ofNat_add] at e1
        rw [e0, e1]
        exact slotRel_wordOf hint' hti
      · rw [harea _ (by unfold areaSize; omega)]
        simp only [areaByte]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl

/-! ## The setup -/

theorem of_setupOk {m : Module} {pages : Nat} (h : setupOk m pages = true) :
    areaOk m pages = true ∧ areaPrefix m ≤ areaSize pages ∧ ∃ gts, globalTypesOf m = some gts ∧
      gts.length ≤ 254 ∧ gts.all intType = true := by
  unfold setupOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases hg : globalTypesOf m with
  | none => rw [hg] at h3; cases h3
  | some gts =>
      rw [hg] at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact ⟨gts, rfl, h3.1, h3.2⟩

theorem setupCode_length (header : UInt32) (pages : Nat) (m : Module) :
    (setupCode header pages m).length =
      7 + (storeWords header.toNat 0 none (wordsOf (areaPrefixBytes m))).length := by
  simp only [setupCode, clearLoop, List.length_append, liWord_length, List.length_cons,
    List.length_nil] <;> omega

/-- The setup of the area at `header` for the store of `m` with a memory of `pages` pages, placed
at the program counter, a multiple of 4, and followed by `rest`: the area lies at a multiple of 4,
its bytes are `Ram`, and its end lies at or below the stack's limit `lim`, and from any memory the
machine reaches `rest` with the store in which `m` starts in the area and SP, x1, the registers
above x7, the device trace, and the read count unchanged. -/
theorem setup_run {header lim : UInt32} {pages : Nat} {m : Module} {gts : List ValueType}
    {s : State} {rest : List Instr} (hok : setupOk m pages = true)
    (hgt : globalTypesOf m = some gts) (hal : header % 4 = 0)
    (hram : ∀ j < areaSize pages, Ram P (header + UInt32.ofNat j))
    (hbelow : header.toNat + areaSize pages ≤ lim.toNat) (hpc : s.pc.toNat % 4 = 0)
    (hc : CodeAt code s.pc (setupCode header pages m ++ rest)) :
    ∃ t, Reach P σ code s t ∧ CodeAt code t.pc rest ∧
      t.pc = after s.pc (setupCode header pages m).length ∧ Keeps s t ∧
      StoreRel P header lim pages gts (initStore m pages) t := by
  obtain ⟨hao, hpre, gts', hgt', hgl, hint⟩ := of_setupOk hok
  rw [hgt] at hgt'
  cases hgt'
  have hlim := toNat_lt32 lim
  have hfit : header.toNat + areaSize pages < 4294967296 := by omega
  have hsz : 4096 ≤ areaSize pages := by unfold areaSize; omega
  have hcode : setupCode header pages m ++ rest =
      liWord 5 header.toNat ++ (liWord 6 (header.toNat + areaSize pages) ++ (clearLoop ++
        (storeWords header.toNat 0 none (wordsOf (areaPrefixBytes m)) ++ rest))) := by
    simp only [setupCode, List.append_assoc]
  rw [hcode] at hc
  obtain ⟨t1, r1, c1, p1, k1, m1, a1, -⟩ :=
    run_liWord (P := P) (σ := σ) (d := 5) (by decide) (toNat_lt32 header) hc
  obtain ⟨t2, r2, c2, p2, k2, m2, a2, e2⟩ :=
    run_liWord (P := P) (σ := σ) (d := 6) (by decide) hfit c1
  obtain ⟨cl, cs⟩ := CodeAt.append.mp c2
  have hL : (UInt32.ofNat (header.toNat + areaSize pages)).toNat =
      header.toNat + areaSize pages := by
    rw [UInt32.toNat_ofNat']; omega
  have hsz4 : areaSize pages % 4 = 0 := by unfold areaSize; omega
  have hp2 : t2.pc = s.pc + UInt32.ofNat 16 := by rw [p2, p1, add_ofNat_add] <;> rfl
  have hal2 : t2.pc % 4 = 0 := by rw [hp2]; exact mod4_add (mod4_of_toNat hpc) rfl
  obtain ⟨t5, r5, p5, k5, z5, o5⟩ := run_clearLoop (P := P) (σ := σ)
    (lo := header) (hi := UInt32.ofNat (header.toNat + areaSize pages)) cl hal2
    (by rw [e2 5 (by decide), a1, UInt32.ofNat_toNat]) a2
    (by rw [hL]; omega) (by rw [hL]; omega) hal (fun j hj => hram j (by rw [hL] at hj; omega))
  rw [hL, Nat.add_sub_cancel_left] at z5 o5
  have cs' : CodeAt code t5.pc (storeWords header.toNat 0 none (wordsOf (areaPrefixBytes m)) ++
      rest) := cs.at_eq (by rw [p5] <;> rfl)
  have hlen : 4 * (wordsOf (areaPrefixBytes m)).length = areaPrefix m := by
    rw [length_wordsOf, areaPrefixBytes_length]
    have := roundUp_dvd (4096 + dataEnd m) 8
    unfold areaPrefix
    omega
  obtain ⟨t6, r6, c6, p6, k6, hm6, hk6⟩ := run_storeWords (P := P) (σ := σ) hal
    (wordsOf (areaPrefixBytes m)) 0 none t5 rest cs' (fun q hq => by cases hq) (by omega)
    (fun j hj => by rw [Nat.mul_zero, Nat.zero_add]; exact hram j (by omega))
    (fun j hj => by rw [Nat.mul_zero, Nat.zero_add]; exact z5 j (by omega))
  have harea : ∀ j < areaSize pages,
      t6.mem (header + UInt32.ofNat j) = areaByte m.initialStore j := fun j hj => by
    by_cases hjp : j < areaPrefix m
    · obtain ⟨w, hw⟩ : ∃ w, (wordsOf (areaPrefixBytes m))[j / 4]? = some w :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hb := wordsOf_byte _ j hw
      rw [areaPrefixBytes_getElem m j hjp, Option.some.injEq] at hb
      have := hm6 j (by omega) w hw
      rw [Nat.mul_zero, Nat.zero_add] at this
      rw [this, hb]
    · rw [hk6 _ fun j' hj' => by
          rw [Nat.mul_zero, Nat.zero_add]
          exact ofNat_add_ne (by omega) (by omega) (by omega),
        z5 j hj, areaByte_tail m j (by omega)]
  refine ⟨t6, r1.trans (r2.trans (r5.trans r6)), c6, ?_, k1.trans (k2.trans (k5.trans k6)),
    storeRel_init hao hgt hgl hint harea hram hbelow hal⟩
  rw [p6, p5, hp2, after_eq, setupCode_length, show (12 : UInt32) = UInt32.ofNat 12 from rfl,
    add_ofNat_add, add_ofNat_add]
  exact add_ofNat_congr _ (by omega)

end LeanExe.RV32
