module

public import LeanExe.RV32.Proof.Area
public import LeanExe.RV32.Proof.Step
public import LeanExe.RV32.Proof.Prologue

@[expose] public section

/-!
The reset routine that `main` calls before each call of the step, `resetRoutine` of
`LeanExe/RV32/Gen.lean`.  In a program with an area it sets x5 to the area's header and stores the
words of the module's initial globals, which the allocator's state occupies, into their slots, and
then returns with `JALR x0, 0(x1)`; without an area it only returns.  `resetStore m k st` is the
store that the routine leaves: Talos's store `st` with the module's initial globals for a step `k`
whose program has an area, and `st` itself otherwise.  `run_resetRoutine` states the routine's run:
from its entry with a return address in x1 that is a multiple of 4, the machine returns there with
x1, x2, the registers above x7, the device trace, and the read count as they were, every byte from
4,096 bytes above the header up unchanged, and `AreaHolds` of `resetStore m k st`.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-- The store that the reset routine of step `k` of `m` leaves from `st`: the module's initial
globals in a program with an area, and `st` otherwise. -/
def resetStore (m : Module) (k : Nat) {α : Type} (st : Store α) : Store α :=
  if usesArea m k then { st with globals := { globals := m.globals.map (·.init) } } else st

/-- The number of instructions of the reset routine of step `k` of `m` with the area at `header`:
`LUI` and `ADDI` of the header, the stores, and `JALR` with an area, and `JALR` alone without
one. -/
def resetLen (m : Module) (k : Nat) (header : UInt32) : Nat :=
  if usesArea m k then 3 + (resetStores 0 (m.globals.map (·.init))).length else 1

theorem length_resetRoutine {m : Module} {k : Nat} {header : UInt32}
    {area : Option (List ValueType)} (h : area.isSome = usesArea m k) :
    (resetRoutine m header area).length = resetLen m k header := by
  cases hu : usesArea m k <;> rw [hu] at h <;>
    simp [resetRoutine, resetLen, h, hu, liWord] <;> omega

/-- The words of a value of type `i32` or `i64` in a slot. -/
theorem slotRel_ofValueType {v : Value} {t : ValueType} (hv : valueType v = some t)
    (ht : intType t = true) : SlotRel v (wordOf v).toUInt32 (wordOf v >>> 32).toUInt32 := by
  cases v with
  | i32 x =>
      refine ⟨by simp [wordOf], ?_⟩
      simp only [wordOf]
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
      have := x.toNat_lt_size
      simp only [UInt32.toNat_toUInt64, UInt32.size] at *
      show x.toNat >>> (32 % 64) % 4294967296 = 0
      rw [Nat.shiftRight_eq_div_pow]
      simp only [Nat.reduceMod, Nat.reducePow]
      rw [Nat.div_eq_of_lt this]
  | i64 x => exact ⟨rfl, rfl⟩
  | f32 x => simp only [valueType, Option.some.injEq] at hv; subst hv; simp [intType] at ht
  | f64 x => simp only [valueType, Option.some.injEq] at hv; subst hv; simp [intType] at ht
  | _ => simp [valueType] at hv

theorem hasType_of_valueType {v : Value} {t : ValueType} (hv : valueType v = some t) :
    HasType t v := by
  cases v <;> simp only [valueType, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;> trivial

/-- `storeWordAt o w` stores the word `w` at x5 plus `o`, keeping x5. -/
theorem run_storeWordAt {s : State} {o w : Nat} (ho : o < 2048) (hw : w < 4294967296)
    (hc : CodeAt code s.pc (storeWordAt o w)) (hok : WordOk P (s.x 5 + UInt32.ofNat o)) :
    ∃ t, Steps P σ code (storeWordAt o w).length s t ∧
      t.pc = after s.pc (storeWordAt o w).length ∧ Keeps s t ∧ t.x 5 = s.x 5 ∧
      t.mem = store32 s.mem (s.x 5 + UInt32.ofNat o) (UInt32.ofNat w) := by
  have hf : (field 4096 o : Fin 4096).val = o := by simp [field]; omega
  have hsx : sext 12 (field 4096 o : Fin 4096).val = UInt32.ofNat o := by
    rw [hf]; exact sext_small ho
  unfold storeWordAt at hc ⊢
  by_cases h0 : w = 0
  · subst h0
    simp only [↓reduceIte] at hc ⊢
    have e := exec_sw_ok (P := P) (σ := σ) (s := s) (t := 0) (n := 5) (imm := field 4096 o)
      (by rw [hsx]; exact hok)
    rw [hsx, State.x_zero] at e
    exact ⟨_, steps_exec hc e (Steps.refl _), by simp [after_eq], (Keeps.refl s).withMem _ _,
      rfl, rfl⟩
  · simp only [h0, ↓reduceIte] at hc ⊢
    obtain ⟨hcM, hcS⟩ := CodeAt.append.mp hc
    have hops := movConst_ops 6 (by decide) w
    obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) (slotsOk_ops (P := P) (x2 := s.sp) hops) hcM
    obtain ⟨hx6, hxo⟩ := slotRun_movConst (P := P) (σ := σ) 6 (by decide) hw s
    rw [show constReg 6 w = 6 from ite_eq_right h0] at hx6
    have hm1 := (slotRun_ops (P := P) (σ := σ) hops s).1
    generalize slotRun P σ (movConst 6 w) s = u at r1 p1 k1 hx6 hxo hm1
    have hu5 : u.x 5 = s.x 5 := hxo 5 (by decide)
    rw [← p1] at hcS
    have e := exec_sw_ok (P := P) (σ := σ) (s := u) (t := 6) (n := 5) (imm := field 4096 o)
      (by rw [hsx, hu5]; exact hok)
    rw [hsx, hu5, hx6, hm1] at e
    generalize hM : store32 s.mem (s.x 5 + UInt32.ofNat o) (UInt32.ofNat w) = M at e
    generalize hv : ({ u with mem := M, pc := u.pc + 4 } : State) = v at e
    have hvm : v.mem = M := by rw [← hv]
    have hv5 : v.x 5 = s.x 5 := by rw [← hv]; exact hu5
    have hvk : Keeps s v := by rw [← hv]; exact k1.withMem _ _
    have hvp : v.pc = u.pc + 4 := by rw [← hv]
    refine ⟨v, (r1.trans (steps_exec hcS e (Steps.refl _))).mono (by simp), ?_, hvk, hv5, hvm⟩
    rw [hvp, p1]
    addr_eq

theorem take_set_succ {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (v : α) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_set]
    by_cases hj : j = i
    · subst hj; simp
    · rw [ite_eq_right (Ne.symm hj), List.getElem_append_left (by simp; omega), List.getElem_take]

/-- The stores of the values `rest` into the slots of globals `i` on, from a state whose x5 holds
the area's header, give the relation of the store whose globals are its first `i` globals followed
by `rest`. -/
theorem run_resetStores {area lim : UInt32} {cap : Nat} {gts : List ValueType}
    (hint : gts.all intType = true) {α : Type} :
    ∀ (rest : List Value) (i : Nat) (st : Store α) (s : State),
    CodeAt code s.pc (resetStores i rest) → s.x 5 = area → StoreRel P area lim cap gts st s →
    i + rest.length = gts.length →
    (∀ j (hj : j < rest.length), valueType rest[j] = gts[i + j]?) →
    ∃ t, Steps P σ code (resetStores i rest).length s t ∧
      t.pc = after s.pc (resetStores i rest).length ∧ Keeps s t ∧
      (∀ a : UInt32, area.toNat + 4096 ≤ a.toNat → t.mem a = s.mem a) ∧
      StoreRel P area lim cap gts
        { st with globals := { globals := st.globals.globals.take i ++ rest } } t
  | [], i, st, s, _, _, hsr, hlen, _ => by
      have hl := hsr.types.length
      refine ⟨s, .refl _, by simp [resetStores, after_eq], Keeps.refl s, fun _ _ => rfl, ?_⟩
      rw [List.append_nil, List.take_of_length_le (by simp at hlen; omega)]
      exact hsr
  | v :: rest, i, st, s, hc, h5, hsr, hlen, hty => by
      have hgl := hsr.glen
      have hl := hsr.types.length
      have hil : i < gts.length := by simp at hlen; omega
      have hv0 : valueType v = some gts[i] := by
        have := hty 0 (by simp)
        simpa [List.getElem?_eq_getElem hil] using this
      have hti : intType gts[i] = true := List.all_eq_true.mp hint _ (List.getElem_mem hil)
      simp only [resetStores] at hc
      obtain ⟨hc01, hcR⟩ := CodeAt.append.mp hc
      obtain ⟨hc0, hc1⟩ := CodeAt.append.mp hc01
      have hal := hsr.aligned
      have hok0 : WordOk P (s.x 5 + UInt32.ofNat (8 * (i + 1))) := by
        rw [h5]; exact hsr.word (by omega) (by unfold areaSize; omega)
      obtain ⟨u1, r1, p1, k1, x1, m1⟩ := run_storeWordAt (P := P) (σ := σ) (by omega)
        (UInt32.toNat_lt_size _) hc0 hok0
      replace hc1 := hc1.at_eq (b := u1.pc) (by rw [p1]; addr_eq)
      have hok1 : WordOk P (u1.x 5 + UInt32.ofNat (8 * (i + 1) + 4)) := by
        rw [x1, h5]; exact hsr.word (by omega) (by unfold areaSize; omega)
      obtain ⟨u2, r2, p2, k2, x2, m2⟩ := run_storeWordAt (P := P) (σ := σ) (by omega)
        (UInt32.toNat_lt_size _) hc1 hok1
      have hm2 : u2.mem = store32 (store32 s.mem (area + UInt32.ofNat (8 * (i + 1)))
          (wordOf v).toUInt32) (area + UInt32.ofNat (8 * (i + 1) + 4))
          (wordOf v >>> 32).toUInt32 := by
        rw [m2, m1, x1, h5, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
      have hsr1 := hsr.setGlobal hil (slotRel_ofValueType hv0 hti) (hasType_of_valueType hv0) hm2
      replace hcR := hcR.at_eq (b := u2.pc) (by rw [p2, p1]; addr_eq)
      have hil' : i < st.globals.globals.length := by omega
      obtain ⟨u3, r3, p3, k3, m3, hsr3⟩ := run_resetStores hint rest (i + 1)
        { st with globals := { globals := st.globals.globals.set i v } } u2 hcR (by rw [x2, x1, h5])
        hsr1 (by simp at hlen; omega) (fun j hj => by
          have := hty (j + 1) (by simp; omega)
          rw [show i + 1 + j = i + (j + 1) by omega]
          simpa using this)
      refine ⟨u3, (r1.trans (r2.trans r3)).mono (by simp [resetStores]), ?_,
        k1.trans (k2.trans k3), fun a ha => ?_, ?_⟩
      · rw [p3, p2, p1]
        simp only [resetStores]
        addr_eq
      · rw [m3 a ha, hm2]
        have hu := toNat_lt32 area
        have ha' := toNat_lt32 a
        rw [store32_low (by rw [toNat_add_ofNat (by omega)]; omega),
          store32_low (by rw [toNat_add_ofNat (by omega)]; omega)]
      · have e : (st.globals.globals.set i v).take (i + 1) ++ rest =
            st.globals.globals.take i ++ v :: rest := by
          rw [take_set_succ _ hil', List.append_assoc]
          rfl
        simpa only [e] using hsr3

theorem mapM_valueType {β : Type} (f : β → Value) :
    ∀ (gs : List β) (ts : List ValueType), gs.mapM (fun g => valueType (f g)) = some ts →
    gs.length = ts.length ∧ ∀ j (hj : j < gs.length), valueType (f gs[j]) = ts[j]?
  | [], ts, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | g :: gs, ts, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h
      obtain ⟨t, ht, ts', hts', rfl⟩ := h
      obtain ⟨hl, hj⟩ := mapM_valueType f gs ts' hts'
      refine ⟨by simp [hl], fun j hjl => ?_⟩
      cases j with
      | zero => simpa using ht
      | succ j => simpa using hj j (by simp at hjl; omega)

/-- The reset routine's run: from its entry with a return address in x1 that is a multiple of 4,
the machine returns there with x1, x2, the registers above x7, the device trace, and the read
count as they were, memory unchanged in a program without an area and from 4,096 bytes above the
header up in one with an area, and the store `resetStore m k st` in the area. -/
theorem run_resetRoutine {m : Module} {k : Nat} {header lim : UInt32} {pages : Nat}
    {area : Option (List ValueType)} (harea : area.isSome = usesArea m k)
    (hint : usesArea m k = true → ∀ gts, globalTypesOf m = some gts → gts.all intType = true)
    {α : Type}
    {st : Store α} {s : State} (hc : CodeAt code s.pc (resetRoutine m header area))
    (hra : s.ra % 4 = 0) (hsr : AreaHolds P m k header pages lim st s) :
    ∃ t, Steps P σ code (resetRoutine m header area).length s t ∧ t.pc = s.ra ∧ Keeps s t ∧
      (usesArea m k = false → t.mem = s.mem) ∧
      (∀ a : UInt32, header.toNat + 4096 ≤ a.toNat → t.mem a = s.mem a) ∧
      AreaHolds P m k header pages lim (resetStore m k st) t := by
  have hand : ∀ u : State, u.ra % 4 = 0 →
      exec P σ (.jalr 0 ra 0) u = some { u with pc := u.ra } := fun u h4 => by
    rw [exec_jalr, setX_zero, show sext 12 (0 : Fin 4096).val = 0 by decide, UInt32.add_zero,
      show u.x ra = u.ra from rfl, and_even h4]
    exact jump_ok u h4
  cases hu : usesArea m k
  · have hno : area.isSome = false := by rw [harea, hu]
    simp only [resetRoutine, hno, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hc ⊢
    have e : resetStore m k st = st := by simp [resetStore, hu]
    rw [e]
    exact ⟨_, steps_exec hc (hand s hra) (Steps.refl _), rfl, (Keeps.refl s).withPc _,
      fun _ => rfl, fun _ _ => rfl, fun h => absurd h (by simp [hu])⟩
  · have hyes : area.isSome = true := by rw [harea, hu]
    obtain ⟨gts, hgt, hsr0⟩ := hsr hu
    simp only [resetRoutine, hyes, ↓reduceIte] at hc ⊢
    obtain ⟨hcLS, hcJ⟩ := CodeAt.append.mp hc
    obtain ⟨hcL, hcS⟩ := CodeAt.append.mp hcLS
    have hops := liWord_ops 5 (by decide) header.toNat
    obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) (slotsOk_ops (P := P) (x2 := s.sp) hops) hcL
    obtain ⟨hx5, -⟩ := slotRun_liWord (P := P) (σ := σ) 5 (by decide) (toNat_lt32 header) s
    rw [UInt32.ofNat_toNat] at hx5
    have hm1 := (slotRun_ops (P := P) (σ := σ) hops s).1
    generalize slotRun P σ (liWord 5 header.toNat) s = u at r1 p1 k1 hx5 hm1
    replace hcS := hcS.at_eq (b := u.pc) (by rw [p1])
    have hgt' : m.globals.mapM (fun g => valueType g.init) = some gts := hgt
    obtain ⟨hl, hty⟩ := mapM_valueType (fun g => g.init) m.globals gts hgt'
    have hsru : StoreRel P header lim pages gts st u := hsr0.congr fun a _ => by rw [hm1]
    obtain ⟨u2, r2, p2, k2, m2, hsr2⟩ := run_resetStores (P := P) (σ := σ) (hint hu gts hgt)
      (m.globals.map (·.init)) 0 st u hcS hx5 hsru (by simp [hl]) (fun j hj => by
        simp only [List.getElem_map, Nat.zero_add]
        exact hty j (by simpa using hj))
    have hra2 : u2.ra = s.ra := k2.ra.trans k1.ra
    replace hcJ := hcJ.at_eq (b := u2.pc) (by rw [p2, p1]; addr_eq)
    refine ⟨{ u2 with pc := u2.ra }, (r1.trans (r2.trans (steps_exec hcJ
      (hand u2 (by rw [hra2]; exact hra)) (Steps.refl _)))).mono (by simp), hra2,
      (k1.trans k2).withPc _, fun h => absurd h (by simp),
      fun a ha => (m2 a ha).trans (by rw [hm1]), fun _ => ⟨gts, hgt, ?_⟩⟩
    have e : resetStore m k st = { st with globals := { globals := m.globals.map (·.init) } } := by
      simp [resetStore, hu]
    rw [e]
    have h3 : StoreRel P header lim pages gts
        { st with globals := { globals := m.globals.map (·.init) } } u2 := by
      simpa only [List.take_zero, List.nil_append] using hsr2
    exact h3.congr fun _ _ => rfl

end LeanExe.RV32
