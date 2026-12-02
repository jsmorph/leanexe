module

public import LeanExe.RV32.Proof.Control

@[expose] public section

/-!
The code that the generator emits for the forms whose simulation needs more than slot code: the
loads and stores of the area, the accesses of globals, `memory.size`, `memory.grow`,
`unreachable`, `i32.eq`, `eqz`, the shifts, the divisions, calls, `block`, `loop`, `if`, and
lists.  Each lemma states the premises that the generator checks and
the instructions that it emits, with the slot code of `ldPair` and `stPair` as `ld2` and `st2` and
the copies of a call's arguments and results as `CopyCode`.  `genInstr_size` and `genList_size`
state that the code of a covered instruction or list has the length that `instrSize` and
`listSize` compute, on which the addresses of a block's end and of an `if`'s branches rest.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

/-! ## `unreachable`, `i32.eq`, `eqz`, shifts, and divisions -/

theorem gen_unreachable {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .unreachable = .ok (is, fin)) : is.length = 1 ∧ fin = none := by
  unfold genInstr at hg
  simp only [except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
  obtain ⟨j, -, rfl, rfl⟩ := hg
  exact ⟨rfl, rfl⟩

theorem gen_bin32 {E : Env} {ctl : List Ctl} {σs : List ValueType} {ops : List Instr}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genBin32 E ctl σs ops = .ok (is, fin)) :
    curBase ctl + 2 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 2) + 2048 ∧
      E.frame.opAt (σs.length - 2) < E.bias + 2048 ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) < E.bias + 2048 ∧
      is = [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 2) : Int) - E.bias)),
        .lw 5 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ++ ops ++
        [swImm 3 sp (imm12 ((E.frame.opAt (σs.length - 2) : Int) - E.bias))] ∧
      fin = some (.i32 :: σs.drop 2) := by
  unfold genBin32 at hg
  by_cases hc : σs.length < curBase ctl + 2 ∨ σs.take 2 ≠ [.i32, .i32]
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, y, hy, c0, hc0, c1, hc1, c2, hc2, rfl, rfl⟩ := hg
    obtain ⟨-, rfl⟩ := Env.op_ok hx
    obtain ⟨hlt, rfl⟩ := Env.op_ok hy
    obtain ⟨h0, h1, rfl⟩ := spOff_ok hc0
    obtain ⟨h2, h3, rfl⟩ := spOff_ok hc1
    obtain ⟨-, -, rfl⟩ := spOff_ok hc2
    simp only [not_or] at hc
    exact ⟨by omega, hlt, h0, h1, h2, h3, rfl, rfl⟩

theorem gen_eqzI64 {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .eqzI64 = .ok (is, fin)) :
    curBase ctl + 1 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ [.or 3 3 4, .sltiu 3 3 1] ++
        st2 E.bias 3 0 (E.frame.opAt (σs.length - 1)) ∧
      fin = some (.i32 :: σs.tail) := by
  unfold genInstr at hg
  by_cases hc : σs.length < curBase ctl + 1
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, l1, hl1, l2, hl2, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨-, -, rfl⟩ := stPair_st2 hl2
    exact ⟨by omega, hlt, h0, h1, rfl, rfl⟩

theorem gen_shift {E : Env} {ctl : List Ctl} {σs : List ValueType} {ops : List Instr}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genShift E ctl σs ops = .ok (is, fin)) :
    curBase ctl + 2 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 2) + 2048 ∧
      E.frame.opAt (σs.length - 2) + 4 < E.bias + 2048 ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) < E.bias + 2048 ∧
      is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
        [.lw 5 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ++ ops ++
        st2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ∧
      fin = some (.i64 :: σs.drop 2) := by
  unfold genShift at hg
  by_cases hc : σs.length < curBase ctl + 2
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, y, hy, l1, hl1, c, hcy, l3, hl3, rfl, rfl⟩ := hg
    obtain ⟨-, rfl⟩ := Env.op_ok hx
    obtain ⟨hlt, rfl⟩ := Env.op_ok hy
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := spOff_ok hcy
    obtain ⟨-, -, rfl⟩ := stPair_st2 hl3
    exact ⟨by omega, hlt, h0, h1, h2, h3, rfl, rfl⟩

theorem gen_div {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {res : Fin 8 × Fin 8} {is : List Instr} {fin : Option (List ValueType)}
    (hg : genDiv E ctl σs a res = .ok (is, fin)) :
    curBase ctl + 2 ≤ σs.length ∧ σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 2) + 2048 ∧
      E.frame.opAt (σs.length - 2) + 4 < E.bias + 2048 ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      ∃ oq ob, oq % 2 = 0 ∧ -1048576 ≤ oq ∧ oq < 1048576 ∧
        after (after a 5) 1 + UInt32.ofInt oq = E.trapDiv ∧
        ob % 2 = 0 ∧ -1048576 ≤ ob ∧ ob < 1048576 ∧ after a 7 + UInt32.ofInt ob = E.udivmod ∧
        is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 2)) ++
          ld2 E.bias 5 6 (E.frame.opAt (σs.length - 1)) ++ [.or 7 5 6] ++
          [Instr.bTo (.bne 7 0) 8, Instr.jalTo 0 oq] ++ [Instr.jalTo ra ob] ++
          st2 E.bias res.1 res.2 (E.frame.opAt (σs.length - 2)) ∧
        fin = some (.i64 :: σs.drop 2) := by
  unfold genDiv at hg
  by_cases hc : σs.length < curBase ctl + 2
  · simp only [hc, ↓reduceIte, except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, y, hy, l1, hl1, l2, hl2, l3, hl3, j, hj, l4, hl4, rfl, rfl⟩ := hg
    obtain ⟨-, rfl⟩ := Env.op_ok hx
    obtain ⟨hlt, rfl⟩ := Env.op_ok hy
    obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
    obtain ⟨h2, h3, rfl⟩ := ldPair_ld2 hl2
    obtain ⟨oq, rfl, q1, q2, q3, q4⟩ := bLong_ok hl3
    obtain ⟨ob, rfl, b1, b2, b3, b4⟩ := jalAt_ok hj
    obtain ⟨-, -, rfl⟩ := stPair_st2 hl4
    exact ⟨by omega, hlt, h0, h1, h2, h3, oq, ob, q1, q2, q3, q4, b1, b2, b3, b4, rfl, rfl⟩

/-! ## The area -/

/-- The code of `boundsCode b A x off a` with its branches' offsets `o1` and `o2`. -/
def boundsList (b : Nat) (A : AreaShared) (x off : Nat) (o1 o2 : Int) : List Instr :=
  ld2 b 3 4 x ++ liWord 5 A.header.toNat ++ [.lw 6 5 0, .addi 6 6 (imm12 (-(off : Int)))] ++
    [Instr.bTo (.beq 4 0) 8, Instr.jalTo 0 o1] ++ [Instr.bTo (.bgeu 6 3) 8, Instr.jalTo 0 o2] ++
    liWord 5 A.memory.toNat ++ [.add 5 5 3]

theorem gen_bounds {b : Nat} {A : AreaShared} {x off : Nat} {a : UInt32} {bs : List Instr}
    (hg : boundsCode b A x off a = .ok bs) :
    b ≤ x + 2048 ∧ x + 4 < b + 2048 ∧ ∃ o1 o2, o1 % 2 = 0 ∧ -1048576 ≤ o1 ∧ o1 < 1048576 ∧
      after (after a 6) 1 + UInt32.ofInt o1 = A.trapBounds ∧
      o2 % 2 = 0 ∧ -1048576 ≤ o2 ∧ o2 < 1048576 ∧
      after (after a 8) 1 + UInt32.ofInt o2 = A.trapBounds ∧ bs = boundsList b A x off o1 o2 := by
  unfold boundsCode at hg
  simp only [except_bind_ok, except_pure_ok] at hg
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, rfl⟩ := hg
  obtain ⟨h0, h1, rfl⟩ := ldPair_ld2 hl1
  obtain ⟨o1, rfl, p1, p2, p3, p4⟩ := bLong_ok hl2
  obtain ⟨o2, rfl, q1, q2, q3, q4⟩ := bLong_ok hl3
  exact ⟨h0, h1, o1, o2, p1, p2, p3, p4, q1, q2, q3, q4, rfl⟩

theorem length_boundsList (b : Nat) (A : AreaShared) (x off : Nat) (o1 o2 : Int) :
    (boundsList b A x off o1 o2).length = 13 := rfl

theorem gen_load64 {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {off : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.load64 off) = .ok (is, fin)) :
    ∃ A, E.area = some A ∧ curBase ctl + 1 ≤ σs.length ∧
      (σs.head? = some .i32 ∨ σs.head? = some .i64) ∧ off.toNat ≤ 2040 ∧
      σs.length - 1 < E.frame.height ∧ ∃ bs, ∃ (h0 : off.toNat < 2048) (h1 : off.toNat + 4 < 2048),
        boundsCode E.bias A (E.frame.opAt (σs.length - 1)) off.toNat a = .ok bs ∧
        is = bs ++ [.lw 3 5 ⟨off.toNat, by omega⟩, .lw 4 5 ⟨off.toNat + 4, by omega⟩] ++
          st2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ∧
        fin = some (.i64 :: σs.tail) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    by_cases hc : σs.length < curBase ctl + 1 ∨ ¬ (σs.head? = some .i32 ∨ σs.head? = some .i64)
    · simp only [hc, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    by_cases ho : 2040 < off.toNat
    · simp only [hc, ho, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    simp only [hc, ho, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, bs, hbs, c0, hc0, c1, hc1, l, hl, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨h0, rfl⟩ := imm_ok hc0
    obtain ⟨h1, rfl⟩ := imm_ok hc1
    obtain ⟨-, -, rfl⟩ := stPair_st2 hl
    simp only [not_or] at hc
    exact ⟨A, hA, by omega, Classical.byContradiction fun h => hc.2 (not_or.mp h), by omega, hlt,
      bs, h0, h1, hbs, rfl, rfl⟩

theorem gen_store64 {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {off : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.store64 off) = .ok (is, fin)) :
    ∃ A, E.area = some A ∧ curBase ctl + 2 ≤ σs.length ∧ σs.head? = some .i64 ∧
      (σs[1]? = some .i32 ∨ σs[1]? = some .i64) ∧ off.toNat ≤ 2040 ∧
      σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      ∃ bs, ∃ (h0 : off.toNat < 2048) (h1 : off.toNat + 4 < 2048),
        boundsCode E.bias A (E.frame.opAt (σs.length - 2)) off.toNat a = .ok bs ∧
        is = bs ++ ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++
          [swImm 3 5 ⟨off.toNat, by omega⟩, swImm 4 5 ⟨off.toNat + 4, by omega⟩] ∧
        fin = some (σs.drop 2) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    by_cases hc : σs.length < curBase ctl + 2 ∨ σs.head? ≠ some .i64 ∨
        ¬ (σs[1]? = some .i32 ∨ σs[1]? = some .i64)
    · simp only [hc, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    by_cases ho : 2040 < off.toNat
    · simp only [hc, ho, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    simp only [hc, ho, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, y, hy, bs, hbs, l, hl, c0, hc0, c1, hc1, rfl, rfl⟩ := hg
    obtain ⟨-, rfl⟩ := Env.op_ok hx
    obtain ⟨hlt, rfl⟩ := Env.op_ok hy
    obtain ⟨h2, h3, rfl⟩ := ldPair_ld2 hl
    obtain ⟨h0, rfl⟩ := imm_ok hc0
    obtain ⟨h1, rfl⟩ := imm_ok hc1
    simp only [not_or, Ne, Decidable.not_not] at hc
    exact ⟨A, hA, by omega, hc.2.1, Classical.byContradiction fun h => hc.2.2 (not_or.mp h),
      by omega, hlt, h2, h3, bs, h0, h1, hbs, rfl, rfl⟩

theorem gen_globalGet {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {i : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.globalGet i) = .ok (is, fin)) :
    ∃ A t, E.area = some A ∧ A.globals[i]? = some t ∧ σs.length < E.frame.height ∧
      E.bias ≤ E.frame.opAt σs.length + 2048 ∧ E.frame.opAt σs.length + 4 < E.bias + 2048 ∧
      ∃ (h0 : 8 * (i + 1) < 2048) (h1 : 8 * (i + 1) + 4 < 2048),
        is = liWord 5 A.header.toNat ++ [.lw 3 5 ⟨8 * (i + 1), by omega⟩,
          .lw 4 5 ⟨8 * (i + 1) + 4, by omega⟩] ++ st2 E.bias 3 4 (E.frame.opAt σs.length) ∧
        fin = some (t :: σs) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    split at hg
    · rename_i t ht
      simp only [except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
      obtain ⟨c0, hc0, c1, hc1, o, ho, l, hl, rfl, rfl⟩ := hg
      obtain ⟨h0, rfl⟩ := imm_ok hc0
      obtain ⟨h1, rfl⟩ := imm_ok hc1
      obtain ⟨hlt, rfl⟩ := Env.op_ok ho
      obtain ⟨h2, h3, rfl⟩ := stPair_st2 hl
      exact ⟨A, t, hA, ht, hlt, h2, h3, h0, h1, rfl, rfl⟩
    · exact absurd hg except_throw_ok

theorem gen_globalSet {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {i : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.globalSet i) = .ok (is, fin)) :
    ∃ A, E.area = some A ∧ curBase ctl + 1 ≤ σs.length ∧ σs.head? = A.globals[i]? ∧
      σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      ∃ h0 : 8 * (i + 1) < 2048,
        is = ld2 E.bias 3 4 (E.frame.opAt (σs.length - 1)) ++ liWord 5 A.header.toNat ++
          [swImm 3 5 ⟨8 * (i + 1), by omega⟩, swImm 4 5 ⟨8 * (i + 1) + 4, by omega⟩] ∧
        fin = some σs.tail := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ A.globals[i]?
    · simp only [hc, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, l, hl, c0, hc0, c1, hc1, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨h2, h3, rfl⟩ := ldPair_ld2 hl
    obtain ⟨h0, rfl⟩ := imm_ok hc0
    obtain ⟨h1, rfl⟩ := imm_ok hc1
    simp only [not_or, Ne, Decidable.not_not] at hc
    exact ⟨A, hA, by omega, hc.2, hlt, h2, h3, h0, rfl, rfl⟩

theorem gen_memorySize {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .memorySize = .ok (is, fin)) :
    ∃ A, E.area = some A ∧ σs.length < E.frame.height ∧
      E.bias ≤ E.frame.opAt σs.length + 2048 ∧ E.frame.opAt σs.length + 4 < E.bias + 2048 ∧
      is = liWord 5 A.header.toNat ++
        ([.lw 3 5 0] ++ (pagesOps 3 ++ st2 E.bias 3 0 (E.frame.opAt σs.length))) ∧
      fin = some (.i32 :: σs) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    simp only [except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨o, ho, l, hl, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok ho
    obtain ⟨h2, h3, rfl⟩ := stPair_st2 hl
    exact ⟨A, hA, hlt, h2, h3, by simp only [List.append_assoc], rfl⟩

theorem gen_memoryGrow {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a .memoryGrow = .ok (is, fin)) :
    ∃ A, E.area = some A ∧ curBase ctl + 1 ≤ σs.length ∧ σs.head? = some .i32 ∧
      σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) + 4 < E.bias + 2048 ∧
      is = ([.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias))] ++
        liWord 5 A.header.toNat) ++ ([.lw 4 5 0] ++ ((pagesOps 4 ++ growOps A.pages) ++
        ([swImm 6 5 0] ++ ([.sub 7 0 7, .or 3 4 7] ++
          st2 E.bias 3 0 (E.frame.opAt (σs.length - 1)))))) ∧
      fin = some (.i32 :: σs.tail) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i A hA
    by_cases hc : σs.length < curBase ctl + 1 ∨ σs.head? ≠ some .i32
    · simp only [hc, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
    obtain ⟨x, hx, c, hc0, l, hl, rfl, rfl⟩ := hg
    obtain ⟨hlt, rfl⟩ := Env.op_ok hx
    obtain ⟨h0, -, rfl⟩ := spOff_ok hc0
    obtain ⟨-, h1, rfl⟩ := stPair_st2 hl
    simp only [not_or, Ne, Decidable.not_not] at hc
    exact ⟨A, hA, by omega, hc.2, hlt, h0, h1,
      by simp only [List.append_assoc, List.cons_append, List.nil_append], rfl⟩

/-! ## Calls -/

/-- The copy of the slot at the offset `x` into the slot at the offset `y`, for the bias `b`. -/
def CopyCode (b : Nat) (c : List Instr) (x y : Nat) : Prop :=
  b ≤ x + 2048 ∧ x + 4 < b + 2048 ∧ b ≤ y + 2048 ∧ y + 4 < b + 2048 ∧
    c = ld2 b 3 4 x ++ st2 b 3 4 y

theorem copyCode_of {b x y : Nat} {c : List Instr} (h : copySlot b x y = .ok c) :
    CopyCode b c x y := by
  obtain ⟨l1, l2, h1, h2, rfl⟩ := copySlot_ok h
  obtain ⟨c0, c1, rfl⟩ := ldPair_ld2 h1
  obtain ⟨c2, c3, rfl⟩ := stPair_st2 h2
  exact ⟨c0, c1, c2, c3, rfl⟩

theorem length_copies {b : Nat} : ∀ {codes : List (List Instr)} {src dst : Nat → Nat},
    (∀ i (hi : i < codes.length), CopyCode b codes[i] (src i) (dst i)) →
    codes.flatten.length = 4 * codes.length
  | [], _, _, _ => rfl
  | c :: cs, src, dst, h => by
      obtain ⟨-, -, -, -, rfl⟩ := h 0 (by simp)
      rw [List.flatten_cons, List.length_append,
        length_copies (src := fun i => src (i + 1)) (dst := fun i => dst (i + 1))
          fun i hi => h (i + 1) (by simp; omega)]
      simp only [ld2, st2, List.length_append, List.length_cons, List.length_nil,
        List.length_cons]
      omega

theorem mapM_ok {β γ : Type} {f : β → Except String γ} :
    ∀ {l : List β} {r : List γ}, l.mapM f = .ok r →
      r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = .ok r[i]
  | [], r, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | x :: xs, r, h => by
      rw [List.mapM_cons] at h
      simp only [except_bind_ok, except_pure_ok] at h
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      obtain ⟨hl, hf⟩ := mapM_ok hys
      refine ⟨by simp [hl], fun i hi hr => ?_⟩
      cases i with
      | zero => exact hy
      | succ i => exact hf i (by simp at hi; omega) (by simp at hr; omega)

theorem gen_call {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {k : Nat}
    {is : List Instr} {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.call k) = .ok (is, fin)) :
    ∃ target ps rs, E.callee k = some (target, ps, rs) ∧ curBase ctl + ps.length ≤ σs.length ∧
      max ps.length rs.length ≤ E.frame.out ∧ σs.take ps.length = ps.reverse ∧
      ∃ (args res : List (List Instr)) (off : Int), args.length = ps.length ∧
        (∀ i (hi : i < args.length),
          CopyCode E.bias args[i] (E.frame.opAt (σs.length - ps.length + i)) (8 * i)) ∧
        (∀ i < ps.length, σs.length - ps.length + i < E.frame.height) ∧
        res.length = rs.length ∧
        (∀ j (hj : j < res.length),
          CopyCode E.bias res[j] (8 * j) (E.frame.opAt (σs.length - ps.length + j))) ∧
        (∀ j < rs.length, σs.length - ps.length + j < E.frame.height) ∧
        off % 2 = 0 ∧ -1048576 ≤ off ∧ off < 1048576 ∧
        after a (4 * ps.length) + UInt32.ofInt off = target ∧
        is = args.flatten ++ [Instr.jalTo ra off] ++ res.flatten ∧
        fin = some (rs.reverse ++ σs.drop ps.length) := by
  unfold genInstr at hg
  split at hg
  · exact absurd hg except_throw_ok
  · rename_i target ps rs hk
    by_cases hc : σs.length < curBase ctl + ps.length ∨ E.frame.out < max ps.length rs.length ∨
        σs.take ps.length ≠ ps.reverse
    · simp only [hc, ↓reduceIte, except_bind_ok] at hg
      obtain ⟨_, h, -⟩ := hg
      exact absurd h except_throw_ok
    · simp only [hc, ↓reduceIte, except_bind_ok, except_pure_ok, Prod.mk.injEq] at hg
      obtain ⟨args, hargs, res, hres, j, hj, rfl, rfl⟩ := hg
      simp only [not_or, Ne, Decidable.not_not, Nat.not_lt] at hc
      obtain ⟨hal, hai⟩ := mapM_ok hargs
      obtain ⟨hrl, hri⟩ := mapM_ok hres
      simp only [List.length_range] at hal hrl
      obtain ⟨off, rfl, o1, o2, o3, o4⟩ := jalAt_ok hj
      have hargc : ∀ i (hi : i < args.length),
          CopyCode E.bias args[i] (E.frame.opAt (σs.length - ps.length + i)) (8 * i) ∧
            σs.length - ps.length + i < E.frame.height := fun i hi => by
        have h := hai i (by simp; omega) hi
        simp only [List.getElem_range, except_bind_ok] at h
        obtain ⟨o, ho, hcp⟩ := h
        obtain ⟨hlt, rfl⟩ := Env.op_ok ho
        exact ⟨copyCode_of hcp, hlt⟩
      have hresc : ∀ j (hj : j < res.length),
          CopyCode E.bias res[j] (8 * j) (E.frame.opAt (σs.length - ps.length + j)) ∧
            σs.length - ps.length + j < E.frame.height := fun j hj => by
        have h := hri j (by simp; omega) hj
        simp only [List.getElem_range, except_bind_ok] at h
        obtain ⟨o, ho, hcp⟩ := h
        obtain ⟨hlt, rfl⟩ := Env.op_ok ho
        exact ⟨copyCode_of hcp, hlt⟩
      exact ⟨target, ps, rs, hk, by omega, hc.2.1, hc.2.2, args, res, off, hal,
        fun i hi => (hargc i hi).1, fun i hi => (hargc i (by omega)).2, hrl,
        fun j hj => (hresc j hj).1, fun j hj => (hresc j (by omega)).2, o1, o2, o3, o4, rfl, rfl⟩

/-! ## Lists and constructs -/

theorem gen_nil {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {is : List Instr}
    {fin : Option (List ValueType)} (hg : genList E ctl σs a [] = .ok (is, fin)) :
    is = [] ∧ fin = some σs := by
  simp only [genList, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
  exact ⟨hg.1.symm, hg.2.symm⟩

theorem gen_cons {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {i : Instruction} {rest : List Instruction} {is : List Instr} {fin : Option (List ValueType)}
    (hg : genList E ctl σs a (i :: rest) = .ok (is, fin)) :
    ∃ c1 f1, genInstr E ctl σs a i = .ok (c1, f1) ∧
      ((f1 = none ∧ is = c1 ∧ fin = none) ∨
        ∃ σ' c2, f1 = some σ' ∧ genList E ctl σ' (after a c1.length) rest = .ok (c2, fin) ∧
          is = c1 ++ c2) := by
  cases h1 : genInstr E ctl σs a i with
  | error e => simp [genList, h1, bind, Except.bind] at hg
  | ok r =>
      obtain ⟨c1, f1⟩ := r
      refine ⟨c1, f1, rfl, ?_⟩
      cases f1 with
      | none =>
          simp [genList, h1, bind, Except.bind, pure, Except.pure] at hg
          exact .inl ⟨rfl, hg.1.symm, hg.2.symm⟩
      | some σ' =>
          cases h2 : genList E ctl σ' (after a c1.length) rest with
          | error e => simp [genList, h1, h2, bind, Except.bind] at hg
          | ok r2 =>
              obtain ⟨c2, f2⟩ := r2
              simp [genList, h1, h2, bind, Except.bind, pure, Except.pure] at hg
              obtain ⟨rfl, rfl⟩ := hg
              exact .inr ⟨σ', c2, rfl, h2, rfl⟩

theorem any_ne {β : Type} [DecidableEq β] {o : Option β} {n : β}
    (h : ¬ Option.any (fun x => !decide (x = n)) o = true) : ∀ x, o = some x → x = n := by
  intro x hx
  subst hx
  simpa using h

theorem gen_iff {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {pa ra : Nat}
    {thn els : List Instruction} {pts rts : List ValueType} {is : List Instr}
    {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.iff pa ra thn els pts rts) = .ok (is, fin)) :
    let ar := ra :: ctl.map (·.arity)
    let aB := after a (3 + (listSize (sigOf E.callee) ar (σs.length - 1) thn).1)
    let aEnd := after (after aB 1) (listSize (sigOf E.callee) ar (σs.length - 1) els).1
    let inner : List Ctl := { target := aEnd, types := rts.reverse, base := σs.length - 1 } :: ctl
    pa = 0 ∧ ra ≤ 1 ∧ rts.length = ra ∧ curBase ctl + 1 ≤ σs.length ∧ σs.head? = some .i32 ∧
      σs.length - 1 < E.frame.height ∧
      E.bias ≤ E.frame.opAt (σs.length - 1) + 2048 ∧
      E.frame.opAt (σs.length - 1) < E.bias + 2048 ∧ fin = some (rts.reverse ++ σs.tail) ∧
      ∃ ti ta ei ea oq ob, genList E inner σs.tail (after a 3) thn = .ok (ti, ta) ∧
        genList E inner σs.tail (after aB 1) els = .ok (ei, ea) ∧
        (∀ x, ta = some x → x = rts.reverse ++ σs.tail) ∧
        (∀ x, ea = some x → x = rts.reverse ++ σs.tail) ∧
        oq % 2 = 0 ∧ -1048576 ≤ oq ∧ oq < 1048576 ∧
        after (after a 1) 1 + UInt32.ofInt oq = after aB 1 ∧
        ob % 2 = 0 ∧ -1048576 ≤ ob ∧ ob < 1048576 ∧ aB + UInt32.ofInt ob = aEnd ∧
        is = [.lw 3 sp (imm12 ((E.frame.opAt (σs.length - 1) : Int) - E.bias)),
          Instr.bTo (.bne 3 0) 8, Instr.jalTo 0 oq] ++ ti ++ [Instr.jalTo 0 ob] ++ ei := by
  intro ar aB aEnd inner
  by_cases hc : pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra ∨ σs.length < curBase ctl + 1 ∨
      σs.head? ≠ some .i32
  · simp [genInstr, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  have hc' := hc
  simp only [not_or, Ne, Decidable.not_not, Nat.not_lt, gt_iff_lt] at hc'
  obtain ⟨hpa, hra, hrl, hh, hhead⟩ := hc'
  subst hpa
  simp [genInstr, hhead, show ¬ ra > 1 by omega, hrl, show ¬ σs.length < curBase ctl + 1 by omega,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hg
  split at hg
  · cases hg
  rename_i o ho
  split at hg
  · cases hg
  rename_i c hcimm
  split at hg
  · cases hg
  rename_i v hti
  split at hg
  · cases hg
  rename_i v1 hei
  split at hg
  · cases hg
  rename_i hends
  split at hg
  · cases hg
  rename_i l1 hl1
  split at hg
  · cases hg
  rename_i i2 hi2
  cases hg
  obtain ⟨hlt, rfl⟩ := Env.op_ok ho
  obtain ⟨c1, c2, rfl⟩ := spOff_ok hcimm
  obtain ⟨oq, rfl, q1, q2, q3, q4⟩ := bLong_ok hl1
  obtain ⟨ob, rfl, b1, b2, b3, b4⟩ := jalAt_ok hi2
  exact ⟨rfl, by omega, hrl, by omega, hhead, hlt, c1, c2, rfl, v.1, v.2, v1.1, v1.2, oq, ob,
    hti, hei, any_ne (not_or.mp hends).1, any_ne (not_or.mp hends).2, q1, q2, q3, q4, b1, b2, b3,
    b4, by simp⟩

theorem gen_block {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {pa ra : Nat}
    {body : List Instruction} {pts rts : List ValueType} {is : List Instr}
    {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.block pa ra body pts rts) = .ok (is, fin)) :
    let n := (listSize (sigOf E.callee) (ra :: ctl.map (·.arity)) σs.length body).1
    pa = 0 ∧ ra ≤ 1 ∧ rts.length = ra ∧ fin = some (rts.reverse ++ σs) ∧ ∃ fb,
      genList E ({ target := after a n, types := rts.reverse, base := σs.length } :: ctl) σs a
        body = .ok (is, fb) ∧ ∀ x, fb = some x → x = rts.reverse ++ σs := by
  intro n
  by_cases hc : pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra
  · simp [genInstr, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  have hpa : pa = 0 := by omega
  have hra : ¬ ra > 1 := by omega
  have hrl : rts.length = ra := by omega
  subst hpa
  simp [genInstr, hra, hrl, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hg
  split at hg
  · cases hg
  rename_i v hl
  split at hg
  · cases hg
  rename_i hend
  cases hg
  exact ⟨rfl, by omega, hrl, rfl, v.2, hl, any_ne hend⟩

theorem gen_loop {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32} {pa ra : Nat}
    {body : List Instruction} {pts rts : List ValueType} {is : List Instr}
    {fin : Option (List ValueType)}
    (hg : genInstr E ctl σs a (.loop pa ra body pts rts) = .ok (is, fin)) :
    pa = 0 ∧ ra ≤ 1 ∧ rts.length = ra ∧ fin = some (rts.reverse ++ σs) ∧ ∃ fb,
      genList E ({ target := a, types := [], base := σs.length } :: ctl) σs a body =
        .ok (is, fb) ∧ ∀ x, fb = some x → x = rts.reverse ++ σs := by
  by_cases hc : pa ≠ 0 ∨ ra > 1 ∨ rts.length ≠ ra
  · simp [genInstr, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  have hpa : pa = 0 := by omega
  have hra : ¬ ra > 1 := by omega
  have hrl : rts.length = ra := by omega
  subst hpa
  simp [genInstr, hra, hrl, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hg
  split at hg
  · cases hg
  rename_i v hl
  split at hg
  · cases hg
  rename_i hend
  cases hg
  exact ⟨rfl, by omega, hrl, rfl, v.2, hl, any_ne hend⟩

@[simp] theorem Ctl.arity_mk (tg : UInt32) (ts : List ValueType) (b : Nat) :
    (Ctl.mk tg ts b).arity = ts.length := rfl

/-! ## Sizes -/

/-- The generated code of a covered instruction has the length that `instrSize` computes, and its
end is reachable when `instrSize` says so, given the same of the covered lists smaller than the
instruction. -/
theorem genInstr_size_of {E : Env} {ctl : List Ctl} {σs : List ValueType} {a : UInt32}
    {inst : Instruction} {is : List Instr} {fin : Option (List ValueType)}
    (hcov : coveredInstr inst = true)
    (ih : ∀ (ctl : List Ctl) (σs : List ValueType) (a : UInt32) (p : List Instruction)
      (is : List Instr) (fin : Option (List ValueType)), sizeOf p < sizeOf inst →
      coveredList p = true → genList E ctl σs a p = .ok (is, fin) →
      is.length = (listSize (sigOf E.callee) (ctl.map (·.arity)) σs.length p).1)
    (hg : genInstr E ctl σs a inst = .ok (is, fin)) :
    is.length = (instrSize (sigOf E.callee) (ctl.map (·.arity)) σs.length inst).1 ∧
      fin.map List.length = (instrSize (sigOf E.callee) (ctl.map (·.arity)) σs.length inst).2 := by
  cases inst with
  | localGet i =>
      obtain ⟨t, src, -, -, -, -, -, -, -, rfl, rfl⟩ := gen_localGet hg
      exact ⟨rfl, rfl⟩
  | localSet i =>
      obtain ⟨-, -, -, dst, -, -, -, -, -, rfl, rfl⟩ := gen_localSet hg
      exact ⟨rfl, by simp [instrSize]⟩
  | localTee i =>
      obtain ⟨-, -, -, dst, -, -, -, -, -, rfl, rfl⟩ := gen_localTee hg
      exact ⟨rfl, rfl⟩
  | constI64 v =>
      simp only [genInstr] at hg
      obtain ⟨-, -, -, rfl, rfl⟩ := gen_const hg
      exact ⟨by simp [instrSize, movConst_length, constSize, st2]; omega, rfl⟩
  | const v =>
      simp only [genInstr] at hg
      obtain ⟨-, -, -, rfl, rfl⟩ := gen_const hg
      exact ⟨by simp [instrSize, movConst_length, constSize, st2]; omega, rfl⟩
  | eq =>
      simp only [genInstr] at hg
      obtain ⟨hb2, -, -, -, -, -, rfl, rfl⟩ := gen_bin32 hg
      exact ⟨rfl, by simp [instrSize]; omega⟩
  | unreachable =>
      obtain ⟨hl, rfl⟩ := gen_unreachable hg
      exact ⟨by simp [instrSize, hl], by simp [instrSize]⟩
  | memorySize =>
      obtain ⟨A, -, -, -, -, rfl, rfl⟩ := gen_memorySize hg
      exact ⟨by simp [instrSize, liWord, pagesOps, st2], rfl⟩
  | memoryGrow =>
      obtain ⟨A, -, hb1, -, -, -, -, rfl, rfl⟩ := gen_memoryGrow hg
      exact ⟨by simp [instrSize, liWord, pagesOps, growOps, st2], by simp [instrSize]; omega⟩
  | addI64 | subI64 | andI64 | orI64 | xorI64 | mulI64 | eqI64 | neI64 | ltUI64 | leUI64
  | geUI64 | ltSI64 | leSI64 =>
      simp only [genInstr] at hg
      obtain ⟨hb2, -, -, -, -, -, rfl, rfl⟩ := gen_bin hg
      exact ⟨by simp [instrSize, ld2, st2, addOps, subOps, mulOps, eqOps, neOps, ltOps, gtOps,
        notOps], by simp [instrSize]; omega⟩
  | eqzI64 =>
      obtain ⟨hb1, -, -, -, rfl, rfl⟩ := gen_eqzI64 hg
      exact ⟨rfl, by simp [instrSize]; omega⟩
  | extendUI32 =>
      obtain ⟨hb1, rfl, rfl⟩ := gen_extendUI32 hg
      exact ⟨rfl, by simp [instrSize]; omega⟩
  | wrapI64 =>
      obtain ⟨hb1, -, -, -, rfl, rfl⟩ := gen_wrapI64 hg
      exact ⟨rfl, by simp [instrSize]; omega⟩
  | load64 off =>
      obtain ⟨A, -, hb1, -, -, -, bs, h0, h1, hbs, rfl, rfl⟩ := gen_load64 hg
      obtain ⟨-, -, o1, o2, -, -, -, -, -, -, -, -, rfl⟩ := gen_bounds hbs
      exact ⟨by simp [instrSize, boundsList, ld2, st2, liWord], by simp [instrSize]; omega⟩
  | store64 off =>
      obtain ⟨A, -, hb2, -, -, -, -, -, -, bs, h0, h1, hbs, rfl, rfl⟩ := gen_store64 hg
      obtain ⟨-, -, o1, o2, -, -, -, -, -, -, -, -, rfl⟩ := gen_bounds hbs
      exact ⟨by simp [instrSize, boundsList, ld2, liWord], by simp [instrSize]⟩
  | globalGet i =>
      obtain ⟨A, t, -, -, -, -, -, h0, h1, rfl, rfl⟩ := gen_globalGet hg
      exact ⟨rfl, rfl⟩
  | globalSet i =>
      obtain ⟨A, -, hb1, -, -, -, -, h0, rfl, rfl⟩ := gen_globalSet hg
      exact ⟨rfl, by simp [instrSize]⟩
  | shlI64 | shrUI64 | shrSI64 =>
      simp only [genInstr] at hg
      obtain ⟨hb2, -, -, -, -, -, rfl, rfl⟩ := gen_shift hg
      exact ⟨by simp [instrSize, ld2, st2, shlOps, shrOps, sarOps, maskOps],
        by simp [instrSize]; omega⟩
  | divUI64 | remUI64 =>
      simp only [genInstr] at hg
      obtain ⟨hb2, -, -, -, -, -, oq, ob, -, -, -, -, -, -, -, -, rfl, rfl⟩ := gen_div hg
      exact ⟨by simp [instrSize, ld2, st2], by simp [instrSize]; omega⟩
  | iff pa ra thn els pts rts =>
      obtain ⟨rfl, -, hrl, hb1, -, -, -, -, rfl, ti, ta, ei, ea, oq, ob, hti, hei, -, -, -, -, -, -,
        -, -, -, -, rfl⟩ := gen_iff hg
      simp only [coveredInstr, Bool.and_eq_true] at hcov
      have st := ih _ _ _ thn ti ta (by simp; omega) hcov.1 hti
      have se := ih _ _ _ els ei ea (by simp; omega) hcov.2 hei
      simp only [List.map_cons, Ctl.arity_mk, List.length_reverse, hrl, List.length_tail] at st se
      refine ⟨?_, ?_⟩
      · simp only [instrSize, List.length_append, List.length_cons, List.length_nil, st, se]
        omega
      · simp only [instrSize, Option.map_some, List.length_append, List.length_reverse, hrl,
          List.length_tail]
        congr 1
        omega
  | br n =>
      obtain ⟨t, ht, hbr, rfl⟩ := gen_br hg
      exact ⟨by simp [instrSize, ht, length_branchTo hbr], by simp [instrSize]⟩
  | ret =>
      obtain ⟨t, ht, hbr, rfl⟩ := gen_ret hg
      exact ⟨by simp [instrSize, List.getLast?_map, ht, length_branchTo hbr], by simp [instrSize]⟩
  | br_if n =>
      obtain ⟨hb1, -, -, -, -, rfl, t, ht, hcase⟩ := gen_br_if hg
      refine ⟨?_, by simp [instrSize]⟩
      rcases hcase with ⟨h0, off, -, -, -, -, rfl⟩ | ⟨h0, bs, hbt, rfl⟩
      · simp [instrSize, ht, h0]
      · simp [instrSize, ht, h0, length_branchTo hbt]
  | block pa ra body pts rts =>
      obtain ⟨rfl, -, hrl, rfl, fb, hl, -⟩ := gen_block hg
      simp only [coveredInstr] at hcov
      have sb := ih _ _ _ body is fb (by simp; omega) hcov hl
      simp only [List.map_cons, Ctl.arity_mk, List.length_reverse, hrl] at sb
      refine ⟨by simp only [instrSize]; exact sb, ?_⟩
      simp only [instrSize, Option.map_some, List.length_append, List.length_reverse, hrl]
      congr 1
      omega
  | loop pa ra body pts rts =>
      obtain ⟨rfl, -, hrl, rfl, fb, hl, -⟩ := gen_loop hg
      simp only [coveredInstr] at hcov
      have sb := ih _ _ _ body is fb (by simp; omega) hcov hl
      simp only [List.map_cons, Ctl.arity_mk, List.length_nil] at sb
      refine ⟨by simp only [instrSize]; exact sb, ?_⟩
      simp only [instrSize, Option.map_some, List.length_append, List.length_reverse, hrl]
      congr 1
      omega
  | call k =>
      obtain ⟨target, ps, rs, hk, hbp, -, -, args, res, off, hal, hargs, -, hrl, hres, -, -, -, -,
        -, rfl, rfl⟩ := gen_call hg
      have hsig : sigOf E.callee k = some (ps.length, rs.length) := by simp [sigOf, hk]
      refine ⟨?_, ?_⟩
      · simp only [instrSize, hsig, List.length_append, length_copies hargs,
          length_copies hres, hal, hrl, List.length_cons, List.length_nil]
        try omega
      · simp only [instrSize, hsig, Option.map_some, List.length_append, List.length_reverse,
          List.length_drop]
        congr 1
        omega
  | _ => simp [coveredInstr] at hcov

mutual

theorem genInstr_size {E : Env} : (ctl : List Ctl) → (σs : List ValueType) → (a : UInt32) →
    (inst : Instruction) → (is : List Instr) → (fin : Option (List ValueType)) →
    coveredInstr inst = true → genInstr E ctl σs a inst = .ok (is, fin) →
    is.length = (instrSize (sigOf E.callee) (ctl.map (·.arity)) σs.length inst).1 ∧
      fin.map List.length = (instrSize (sigOf E.callee) (ctl.map (·.arity)) σs.length inst).2
  | _, _, _, _, _, _, hcov, hg =>
      genInstr_size_of hcov (fun ctl σs a p is fin _ hc hl =>
        (genList_size ctl σs a p is fin hc hl).1) hg
termination_by _ _ _ inst _ _ _ _ => sizeOf inst
decreasing_by all_goals (try simp_wf); all_goals omega

theorem genList_size {E : Env} : (ctl : List Ctl) → (σs : List ValueType) → (a : UInt32) →
    (p : List Instruction) → (is : List Instr) → (fin : Option (List ValueType)) →
    coveredList p = true → genList E ctl σs a p = .ok (is, fin) →
    is.length = (listSize (sigOf E.callee) (ctl.map (·.arity)) σs.length p).1 ∧
      fin.map List.length = (listSize (sigOf E.callee) (ctl.map (·.arity)) σs.length p).2
  | ctl, σs, a, [], is, fin, _, hg => by
      obtain ⟨rfl, rfl⟩ := gen_nil hg
      exact ⟨rfl, rfl⟩
  | ctl, σs, a, i :: rest, is, fin, hc, hg => by
      simp only [coveredList, Bool.and_eq_true] at hc
      obtain ⟨c1, f1, h1, ⟨hf1, his, hfin⟩ | ⟨σ', c2, hf1, h2, his⟩⟩ := gen_cons hg
      · subst hf1 his hfin
        have s1 := genInstr_size ctl σs a i _ _ hc.1 h1
        refine ⟨?_, ?_⟩
        · simp only [listSize, ← s1.2, Option.map_none]
          exact s1.1
        · simp only [listSize, ← s1.2, Option.map_none]
      · subst hf1 his
        have s1 := genInstr_size ctl σs a i _ _ hc.1 h1
        have s2 := genList_size ctl σ' (after a c1.length) rest c2 fin hc.2 h2
        refine ⟨?_, ?_⟩
        · simp only [listSize, ← s1.2, Option.map_some, List.length_append, s1.1, s2.1]
        · simp only [listSize, ← s1.2, Option.map_some, s2.2]
termination_by _ _ _ p _ _ _ _ => sizeOf p
decreasing_by all_goals (try simp_wf); all_goals omega

end

end LeanExe.RV32
