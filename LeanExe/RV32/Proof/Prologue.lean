module

public import LeanExe.RV32.Proof.Area

@[expose] public section

/-!
The code of a function that `genFunction` emits around its body, after the first part of
`LeanExe/M7/Proof/Function.lean`.  `gen_function` inverts the generator into `FunctionCode`: the
prologue, the clearing of the named declared locals, the body, the copies of the results, and the
epilogue, with the checks that the generator made.  The prologue sets x3 to x2 less the frame's
size and `divFrame`, sets x4 to the stack's limit plus the bias, and branches with `BGEU x3, x4`
over the `JAL` to the stub of the stack, which the model takes when the frame fits above the
limit.  It then lowers x2 by the frame's size and stores x1 into its slot.  The clearing stores x0
into the two words of the slot of each named local, and `run_clearing` states which bytes hold 0
and which keep their values by their distance, modulo 2^32, from the start of each cleared slot.
The epilogue reloads x1, raises x2 by the frame's size, and returns with `JALR x0, 0(x1)`, which
stops the model unless the return address is a multiple of 4.  A change of x2 or x3 by more than
2,047 bytes takes two `ADDI` (`addConst`), and `steps_addConst` runs one or two of them for every
destination register but x0, including x2, which slot code excludes.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## Words and steps -/

theorem ofInt_add32 (x y : Int) : UInt32.ofInt x + UInt32.ofInt y = UInt32.ofInt (x + y) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, toNat_ofInt32, toNat_ofInt32, toNat_ofInt32]
  simp only [Nat.reducePow]
  omega

theorem ofInt_natCast32 (n : Nat) : UInt32.ofInt (n : Int) = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [toNat_ofInt32, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

theorem add_ofInt_neg (x : UInt32) (n : Nat) :
    x + UInt32.ofInt (-(n : Int)) = x - UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  rw [UInt32.toNat_add, UInt32.toNat_sub, toNat_ofInt32, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- x2 is the frame's base plus the bias `b` when their sum lies below 2^32. -/
theorem sp_toNat {b : Nat} {s : State} (h : (s.base b).toNat + b < 4294967296) :
    s.sp.toNat = (s.base b).toNat + b := by
  have hs := toNat_lt32 s.sp
  have e := congrArg UInt32.toNat (show s.base b = s.sp - UInt32.ofNat b from rfl)
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat'] at e
  simp only [Nat.reducePow] at e
  omega

/-- The stack's limit plus the bias lies at or below x2 less a frame of `F` bytes and `divFrame`
when the frame fits above the limit and x2, the frame's base plus the bias, does not wrap. -/
theorem limit_le_sub {x2 base lim : UInt32} {b F : Nat} (hx : x2.toNat = base.toNat + b)
    (hb : base.toNat + b < 4294967296) (hfit : lim.toNat + F + divFrame ≤ base.toNat) :
    UInt32.ofNat (lim.toNat + b) ≤ x2 + UInt32.ofInt (-((F + divFrame : Nat) : Int)) := by
  have hd : divFrame = 16 := rfl
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', UInt32.toNat_add, toNat_ofInt32]
  simp only [Nat.reducePow]
  omega

theorem sub_sub_swap32 (x : UInt32) (m n : Nat) :
    x - UInt32.ofNat m - UInt32.ofNat n = x - UInt32.ofNat n - UInt32.ofNat m := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  simp only [UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- A word that is a multiple of 4 with bit 0 cleared is itself. -/
theorem and_even {x : UInt32} (h : x % 4 = 0) : x &&& 0xFFFFFFFE = x := by
  have h4 : x.toNat % 4 = 0 := by
    have := congrArg UInt32.toNat h
    simpa [UInt32.toNat_mod] using this
  apply UInt32.toNat_inj.mp
  have hx := toNat_lt32 x
  have hq : x.toNat / 2 < 2 ^ 31 := by simp only [Nat.reducePow]; omega
  have e1 : x.toNat = (x.toNat / 2) <<< 1 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl]
    omega
  rw [UInt32.toNat_and, show (0xFFFFFFFE : UInt32).toNat = (2 ^ 31 - 1) <<< 1 from rfl, e1,
    ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hq]

theorem after_zero (a : UInt32) : after a 0 = a := UInt32.add_zero a

theorem after_one (a : UInt32) : after a 1 = a + 4 := rfl

theorem x_sp_eq (s : State) : s.x sp = s.sp := rfl

theorem x_ra_eq (s : State) : s.x ra = s.ra := rfl

theorem exec_addi (d r : Fin 8) (imm : Fin 4096) (s : State) :
    exec P σ (.addi d r imm) s = some { s.setX d (s.x r + sext 12 imm.val) with pc := s.pc + 4 } :=
  rfl

theorem exec_jalr (d r : Fin 8) (imm : Fin 4096) (s : State) :
    exec P σ (.jalr d r imm) s =
      jump (s.setX d (s.pc + 4)) ((s.x r + sext 12 imm.val) &&& 0xFFFFFFFE) :=
  rfl

/-- A write of a register replaces an earlier write of the same register, across a change of the
program counter. -/
theorem State.setX_withPc_setX (s : State) (r : Fin 8) (v w p : UInt32) :
    ({ s.setX r v with pc := p } : State).setX r w = { s.setX r w with pc := p } := by
  by_cases hr : r.val = 0
  · simp only [State.setX, hr, ↓reduceIte]
  · simp only [State.setX, hr, ↓reduceIte]
    congr 1
    funext i
    by_cases hi : i.val + 1 = r.val <;> simp only [hi, ↓reduceIte]

theorem addConst_length (rd rs : Fin 8) (d : Int) : (addConst rd rs d).length = addSize d := by
  unfold addConst addSize
  by_cases h1 : -2048 ≤ d ∧ d ≤ 2047
  · rw [ite_eq_left h1, ite_eq_left h1]
    rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    split <;> rfl

theorem liWord_length (d : Fin 8) (w : Nat) : (liWord d w).length = 2 := rfl

/-- `addConst rd rs d`, for `d` from -4096 to 4094, sets `rd` to `rs` plus `d` in `addSize d`
steps, for every `rd` but x0. -/
theorem steps_addConst {rd rs : Fin 8} {d : Int} (hrd : rd.val ≠ 0) (hlo : -4096 ≤ d)
    (hhi : d ≤ 4094) {s : State} (hc : CodeAt code s.pc (addConst rd rs d)) :
    Steps P σ code (addSize d) s
      { s.setX rd (s.x rs + UInt32.ofInt d) with pc := after s.pc (addSize d) } := by
  unfold addConst at hc
  unfold addSize
  by_cases h1 : -2048 ≤ d ∧ d ≤ 2047
  · rw [ite_eq_left h1] at hc ⊢
    have e := exec_addi (P := P) (σ := σ) rd rs (imm12 d) s
    rw [sext_imm12 h1.1 h1.2, ← after_one] at e
    exact steps_exec hc e (Steps.refl _)
  · rw [ite_eq_right h1] at hc ⊢
    -- the two immediates: the first `v0`, of -2048 or 2047, and the rest `d - v0`
    obtain ⟨v0, hv0, hv1, hv2, hv3, hcv⟩ : ∃ v0 : Int, -2048 ≤ v0 ∧ v0 ≤ 2047 ∧
        -2048 ≤ d - v0 ∧ d - v0 ≤ 2047 ∧
        CodeAt code s.pc [.addi rd rs (imm12 v0), .addi rd rd (imm12 (d - v0))] := by
      by_cases h2 : d < 0
      · rw [ite_eq_left h2] at hc
        exact ⟨-2048, by decide, by decide, by omega, by omega, by
          rw [show d - -2048 = d + 2048 by omega]; exact hc⟩
      · rw [ite_eq_right h2] at hc
        exact ⟨2047, by decide, by decide, by omega, by omega, hc⟩
    obtain ⟨c0, c1⟩ := CodeAt.cons.mp hcv
    have e0 := exec_addi (P := P) (σ := σ) rd rs (imm12 v0) s
    rw [sext_imm12 hv0 hv1] at e0
    generalize hu : ({ s.setX rd (s.x rs + UInt32.ofInt v0) with pc := s.pc + 4 } : State) = u
      at e0
    have hux : u.x rd = s.x rs + UInt32.ofInt v0 := by
      rw [← hu, State.x_withPc, State.x_setX_same _ _ _ hrd]
    have hupc : u.pc = s.pc + 4 := by rw [← hu]
    have hus : ∀ v, u.setX rd v = { s.setX rd v with pc := s.pc + 4 } := fun v => by
      rw [← hu, State.setX_withPc_setX]
    have e1 := exec_addi (P := P) (σ := σ) rd rd (imm12 (d - v0)) u
    have hv : s.x rs + UInt32.ofInt v0 + UInt32.ofInt (d - v0) = s.x rs + UInt32.ofInt d := by
      rw [UInt32.add_assoc, ofInt_add32, show v0 + (d - v0) = d by omega]
    have hp : s.pc + 4 + 4 = after s.pc 2 := by
      rw [after_eq, UInt32.add_assoc]
      rfl
    rw [sext_imm12 hv2 hv3, hux, hus, hupc, hv, hp] at e1
    rw [← hupc] at c1
    exact steps_exec c0 e0 (steps_exec c1 e1 (Steps.refl _))

/-! ## The code -/

/-- The prologue of a frame of `F` bytes whose return address's slot lies at the offset `lr`, for
the bias `b`, the stack's limit `lim`, and the offset `oq` of the `JAL` to the stub of the
stack. -/
def prologueCode (b : Nat) (lim : UInt32) (F lr : Nat) (oq : Int) : List Instr :=
  addConst 3 sp (-((F + divFrame : Nat) : Int)) ++ liWord 4 (lim.toNat + b) ++
    [Instr.bTo (.bgeu 3 4) 8, Instr.jalTo 0 oq] ++ addConst sp sp (-(F : Int)) ++
    [swImm ra sp (imm12 ((lr : Int) - b))]

/-- The epilogue of a frame of `F` bytes whose return address's slot lies at the offset `lr`, for
the bias `b`, after the copies of the results. -/
def epilogueCode (b F lr : Nat) : List Instr :=
  [Instr.lw ra sp (imm12 ((lr : Int) - b))] ++ addConst sp sp (F : Int) ++ [Instr.jalr 0 ra 0]

theorem prologueCode_length (b : Nat) (lim : UInt32) (F lr : Nat) (oq : Int) :
    (prologueCode b lim F lr oq).length = prologueSize F := by
  simp only [prologueCode, prologueSize, List.length_append, addConst_length, liWord_length,
    List.length_cons, List.length_nil]

theorem epilogueCode_length (b F lr : Nat) : (epilogueCode b F lr).length = addSize F + 2 := by
  simp only [epilogueCode, List.length_append, addConst_length, List.length_cons, List.length_nil]
  omega

/-- The clearing `clear` of the named declared locals of the frame `fr`, for the bias `b`: for the
`j`-th named local, the stores of x0 into the two words of its slot at the offset `offs[j]`. -/
def ClearCode (b : Nat) (fr : Frame) (clear : List Instr) : Prop :=
  ∃ offs : List Nat, offs.length = fr.named.length ∧
    (∀ j (hj : j < offs.length), ∃ i, fr.named[j]? = some i ∧ fr.localOff i = some offs[j] ∧
      b ≤ offs[j] + 2048 ∧ offs[j] + 4 < b + 2048) ∧
    clear = (offs.map (st2 b 0 0)).flatten

theorem length_zeros (b : Nat) : ∀ offs : List Nat,
    ((offs.map (st2 b 0 0)).flatten).length = 2 * offs.length
  | [] => rfl
  | o :: os => by
      rw [List.map_cons, List.flatten_cons, List.length_append, length_zeros b os,
        List.length_cons]
      simp only [st2, List.length_cons, List.length_nil]
      omega

/-- The clearing has the length that `clearSize` gives. -/
theorem ClearCode.length {b : Nat} {fr : Frame} {clear : List Instr} (h : ClearCode b fr clear) :
    clear.length = clearSize fr := by
  obtain ⟨offs, hl, -, rfl⟩ := h
  rw [length_zeros, hl]
  rfl

theorem frameOf_named_ge {sig : Nat → Option (Nat × Nat)} {f : Function} {i : Nat}
    (h : i ∈ (frameOf sig f).named) : f.params.length ≤ i := by
  simp only [frameOf, List.mem_filterMap, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  split at hj
  · simp at hj
    omega
  · cases hj

/-- What the generator's code `is` of the function `f`, with the frame `fr`, placed at `entry`,
consists of: the prologue, the clearing of the named locals, the body, the copies of the results,
and the epilogue, with the checks that the generator made. -/
def FunctionCode (callee : Table) (S : Shared) (entry : UInt32) (f : Function) (fr : Frame)
    (is : List Instr) : Prop :=
  (f.params ++ f.results).all intType = true ∧
    (∀ i ∈ fr.named, ∃ t, (f.params ++ f.locals)[i]? = some t ∧ intType t = true) ∧
    fr.size + divFrame ≤ 4096 ∧
    fr.size + 8 * max f.params.length f.results.length ≤ S.bias + 2048 ∧
    S.bias ≤ fr.lrOff + 2048 ∧ fr.lrOff < S.bias + 2048 ∧
    ∃ (oq : Int) (clear body : List Instr) (fin : Option (List ValueType))
      (results : List (List Instr)),
      oq % 2 = 0 ∧ -1048576 ≤ oq ∧ oq < 1048576 ∧
      after (after entry (addSize (-((fr.size + divFrame : Nat) : Int)) + 2)) 1 +
        UInt32.ofInt oq = S.trapStack ∧
      ClearCode S.bias fr clear ∧
      genList { toShared := S, frame := fr, localTypes := f.params ++ f.locals, callee }
        [⟨after (after entry (prologueSize fr.size + clear.length))
            (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩] []
        (after entry (prologueSize fr.size + clear.length)) f.body = .ok (body, fin) ∧
      (∀ x, fin = some x → x = f.results.reverse) ∧ results.length = f.results.length ∧
      (∀ k (hk : k < results.length), k < fr.height ∧
        CopyCode S.bias results[k] (fr.opAt k) (fr.size + 8 * k)) ∧
      is = prologueCode S.bias S.limit fr.size fr.lrOff oq ++ clear ++ body ++ results.flatten ++
        epilogueCode S.bias fr.size fr.lrOff

theorem gen_function {callee : Table} {S : Shared} {entry : UInt32} {f : Function}
    {is : List Instr} {fr : Frame} (hfr : frameOf (sigOf callee) f = fr)
    (hg : genFunction callee S entry f = .ok is) : FunctionCode callee S entry f fr is := by
  subst hfr
  by_cases h1 : (f.params ++ f.results).all intType = true
  case neg =>
    simp [genFunction, h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  by_cases h2 : (frameOf (sigOf callee) f).named.all
      (fun i => ((f.params ++ f.locals)[i]?.map intType).getD false) = true
  case neg =>
    simp [genFunction, h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  by_cases h3 : 4096 < (frameOf (sigOf callee) f).size + divFrame ∨
      S.bias + 2048 < (frameOf (sigOf callee) f).size + 8 * max f.params.length f.results.length
  · simp [genFunction, h1, h2, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
  simp only [genFunction, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    except_bind_ok] at hg
  obtain ⟨i0, hi0, c1, hc1, v2, hv2, v3, hv3, hg⟩ := hg
  split at hg
  · simp only [except_bind_ok] at hg
    obtain ⟨_, h, -⟩ := hg
    exact absurd h except_throw_ok
  rename_i hend
  simp only [except_bind_ok, except_pure_ok] at hg
  obtain ⟨v4, hv4, c5, hc5, rfl⟩ := hg
  obtain ⟨oq, rfl, q1, q2, q3, q4⟩ := bLong_ok hi0
  obtain ⟨hlr1, hlr2, rfl⟩ := spOff_ok hc1
  obtain ⟨-, -, rfl⟩ := spOff_ok hc5
  generalize frameOf (sigOf callee) f = fr at *
  -- the clearing
  obtain ⟨hl2, hr2⟩ := mapM_ok hv2
  have hst : ∀ j (hj : j < fr.named.length), ∃ o, fr.localOff fr.named[j] = some o ∧
      S.bias ≤ o + 2048 ∧ o + 4 < S.bias + 2048 ∧ v2[j]'(by omega) = st2 S.bias 0 0 o := by
    intro j hj
    obtain ⟨o, ho, hs⟩ := except_bind_ok.mp (hr2 j hj (by omega))
    obtain ⟨q1, q2, e⟩ := stPair_st2 hs
    exact ⟨o, Env.loc_ok ho, q1, q2, e⟩
  have hcc : ClearCode S.bias fr v2.flatten := by
    let offs := (List.range fr.named.length).map fun j => ((fr.named[j]?).bind fr.localOff).getD 0
    have hlo : offs.length = fr.named.length := by simp [offs]
    have hoj : ∀ j (hj : j < offs.length),
        offs[j] = ((fr.named[j]?).bind fr.localOff).getD 0 := by
      intro j hj
      simp [offs]
    refine ⟨offs, hlo, fun j hj => ?_, ?_⟩
    · have hj' : j < fr.named.length := by omega
      obtain ⟨o, ho, q1, q2, -⟩ := hst j hj'
      rw [hoj j hj, List.getElem?_eq_getElem hj', Option.bind_some, ho, Option.getD_some]
      exact ⟨fr.named[j], rfl, ho, q1, q2⟩
    · have hv : v2 = offs.map (st2 S.bias 0 0) :=
        List.ext_getElem (by simp [hl2, hlo]) fun j h1 h2 => by
          have hj' : j < fr.named.length := by omega
          obtain ⟨o, ho, -, -, e⟩ := hst j hj'
          rw [List.getElem_map, hoj j (by omega), List.getElem?_eq_getElem hj', Option.bind_some,
            ho, Option.getD_some]
          exact e
      rw [hv]
  rw [← hcc.length] at hv3
  -- the copies of the results
  obtain ⟨hl4, hr4⟩ := mapM_ok hv4
  simp only [List.length_range] at hl4
  refine ⟨h1, fun i hi => ?_, by omega, by omega, hlr1, hlr2, oq, v2.flatten, v3.1, v3.2, v4, q1,
    q2, q3, q4, hcc, hv3, fun x hx => ?_, hl4, fun k hk => ?_, ?_⟩
  · have := List.all_eq_true.mp h2 i hi
    cases ht : (f.params ++ f.locals)[i]? with
    | none => rw [ht] at this; simp at this
    | some t => rw [ht] at this; exact ⟨t, rfl, by simpa using this⟩
  · rw [hx] at hend
    simpa using hend
  · have := hr4 k (by simp; omega) hk
    simp only [List.getElem_range] at this
    obtain ⟨o, ho, hc⟩ := except_bind_ok.mp this
    obtain ⟨hkh, rfl⟩ := Env.op_ok ho
    exact ⟨hkh, copyCode_of hc⟩
  · simp only [prologueCode, epilogueCode, List.append_assoc]

/-- The copies of the results and the epilogue have the length that `epilogueSize` gives. -/
theorem copies_epilogue_length {b F lr : Nat} {results : List (List Instr)} {src dst : Nat → Nat}
    (h : ∀ k (hk : k < results.length), CopyCode b results[k] (src k) (dst k)) :
    results.flatten.length + (epilogueCode b F lr).length = epilogueSize results.length F := by
  rw [length_copies h, epilogueCode_length, epilogueSize]
  omega

/-- The code of a function has the length that `functionSize` gives. -/
theorem FunctionCode.length {callee : Table} {S : Shared} {entry : UInt32} {f : Function}
    {is : List Instr} (hcov : coveredList f.body = true)
    (h : FunctionCode callee S entry f (frameOf (sigOf callee) f) is) :
    is.length = functionSize (sigOf callee) f := by
  unfold functionSize
  generalize frameOf (sigOf callee) f = fr at h ⊢
  obtain ⟨-, -, -, -, -, -, oq, clear, body, fin, results, -, -, -, -, hcc, hbody, -, hrl, hres,
    his⟩ := h
  have hb := (genList_size _ _ _ _ _ _ hcov hbody).1
  simp only [List.map_cons, List.map_nil, Ctl.arity, List.length_reverse, List.length_nil] at hb
  have he := copies_epilogue_length (F := fr.size) (lr := fr.lrOff) fun k hk => (hres k hk).2
  rw [hrl] at he
  rw [his]
  simp only [List.length_append, prologueCode_length, hcc.length, hb, ← he]
  omega

/-! ## The prologue -/

/-- The prologue of a frame of `F` bytes whose return address's slot lies at the offset `lr`, for
the bias `b`, placed at a multiple of 4, from a state whose frame's base lies at least
`F + divFrame` bytes above the stack's limit `lim` and whose x2 does not wrap: `BGEU x3, x4` skips
the `JAL` to the stub of the stack, x2 drops by `F`, and the slot of the return address holds x1,
in at most `prologueSize F` steps. -/
theorem run_prologue {b F lr : Nat} {lim : UInt32} {oq : Int} {entry : UInt32}
    (hF : F + divFrame ≤ 4096) (hlr1 : b ≤ lr + 2048) (hlr2 : lr < b + 2048)
    (hcode : CodeAt code entry (prologueCode b lim F lr oq)) (hent : entry.toNat % 4 = 0)
    {ms : State} (hpc : ms.pc = entry) (hsp : (ms.base b).toNat + b < 4294967296)
    (hfit : lim.toNat + F + divFrame ≤ (ms.base b).toNat)
    (hw : WordOk P (ms.base b - UInt32.ofNat F + UInt32.ofNat lr)) :
    ∃ s, Steps P σ code (prologueSize F) ms s ∧ s.pc = after entry (prologueSize F) ∧
      s.sp = ms.sp - UInt32.ofNat F ∧ s.ra = ms.ra ∧ s.trace = ms.trace ∧ s.reads = ms.reads ∧
      s.mem = store32 ms.mem (ms.base b - UInt32.ofNat F + UInt32.ofNat lr) ms.ra := by
  have hd : divFrame = 16 := rfl
  have hspn := sp_toNat hsp
  have hw4 : lim.toNat + b < 4294967296 := by omega
  have hle0 := limit_le_sub hspn hsp hfit
  unfold prologueCode at hcode
  obtain ⟨hc4, hcW⟩ := CodeAt.append.mp hcode
  obtain ⟨hc3, hcC⟩ := CodeAt.append.mp hc4
  obtain ⟨hc2, hcB⟩ := CodeAt.append.mp hc3
  obtain ⟨hcA, hcL⟩ := CodeAt.append.mp hc2
  simp only [List.length_append, addConst_length, liWord_length, List.length_cons,
    List.length_nil] at hcL hcB hcC hcW
  generalize hk1 : addSize (-((F + divFrame : Nat) : Int)) = k1 at hcL hcB hcC hcW
  generalize hk2 : addSize (-(F : Int)) = k2 at hcW
  have hsteps : k1 + (2 + (1 + (k2 + (0 + 1)))) ≤ prologueSize F := by
    rw [prologueSize, hk1, hk2]
    omega
  have hend : after entry (k1 + 4 + k2) + 4 = after entry (prologueSize F) := by
    rw [prologueSize, hk1, hk2]
    addr_eq
  -- `ADDI x3, x2` once or twice
  rw [← hpc] at hcA
  have rA := steps_addConst (P := P) (σ := σ) (rd := 3) (rs := sp) (by decide) (by omega)
    (by omega) hcA
  rw [hk1] at rA
  generalize hs1 : ({ ms.setX 3 (ms.x sp + UInt32.ofInt (-((F + divFrame : Nat) : Int))) with
    pc := after ms.pc k1 } : State) = s1 at rA
  have s1x3 : s1.x 3 = ms.sp + UInt32.ofInt (-((F + divFrame : Nat) : Int)) := by
    rw [← hs1, State.x_withPc, State.x_setX_same _ _ _ (by decide), x_sp_eq]
  have s1sp : s1.sp = ms.sp := by
    rw [← hs1, State.sp_withPc, State.sp_setX,
      ite_eq_right (show ¬ (3 : Fin 8).val = 2 by decide)]
  have s1ra : s1.ra = ms.ra := by
    rw [← hs1, ra_eq_x1, State.x_withPc, State.x_setX_ne _ _ (show (1 : Fin 8) ≠ 3 by decide),
      ← ra_eq_x1]
  have s1mem : s1.mem = ms.mem := by rw [← hs1]; rfl
  have s1tr : s1.trace = ms.trace := by rw [← hs1]; rfl
  have s1rd : s1.reads = ms.reads := by rw [← hs1]; rfl
  have s1pc : s1.pc = after entry k1 := by
    rw [← hs1]
    show after ms.pc k1 = _
    rw [hpc]
  -- `LUI x4` and `ADDI x4`
  obtain ⟨rL, pL, kL⟩ := steps_slots (σ := σ)
    (slotsOk_ops (P := P) (x2 := s1.sp) (liWord_ops 4 (by decide) (lim.toNat + b)))
    (hcL.at_eq (by rw [s1pc, after_eq]))
  obtain ⟨x4L, xoL⟩ := slotRun_liWord (P := P) (σ := σ) 4 (by decide) hw4 s1
  obtain ⟨mL, -⟩ := slotRun_ops (P := P) (σ := σ) (liWord_ops 4 (by decide) (lim.toNat + b)) s1
  generalize hs2 : slotRun P σ (liWord 4 (lim.toNat + b)) s1 = s2 at rL pL kL x4L xoL mL
  have s2pc : s2.pc = after entry (k1 + 2) := by
    rw [pL, s1pc]
    addr_eq
  -- `BGEU x3, x4`, taken
  have hle : s2.x 4 ≤ s2.x 3 := by
    rw [x4L, xoL 3 (by decide), s1x3]
    exact hle0
  have eB : exec P σ (Instr.bTo (.bgeu 3 4) 8) s2 =
      some { s2 with pc := s2.pc + UInt32.ofInt 8 } := by
    rw [exec_bTo_bgeu 3 4 (by decide) (by decide) (by decide) s2, ite_eq_left hle]
    exact jump_ok s2 (add8_mod4 (by rw [s2pc]; exact mod4_of_toNat (after_mod4 hent _)))
  have rB := steps_bLong_skip (hcB.at_eq (by rw [s2pc]; addr_eq)) eB
  generalize hs3 : ({ s2 with pc := s2.pc + UInt32.ofInt 8 } : State) = s3 at rB
  have s3pc : s3.pc = after entry (k1 + 4) := by
    rw [← hs3]
    show s2.pc + UInt32.ofInt 8 = _
    rw [s2pc]
    addr_eq
  have s3sp : s3.x sp = ms.sp := by
    rw [← hs3, State.x_withPc, x_sp_eq, kL.sp, s1sp]
  -- `ADDI x2, x2` once or twice
  have rC := steps_addConst (P := P) (σ := σ) (rd := sp) (rs := sp) (s := s3) (by decide)
    (by omega) (by omega) (hcC.at_eq (by rw [s3pc]; addr_eq))
  rw [hk2] at rC
  generalize hs4 : ({ s3.setX sp (s3.x sp + UInt32.ofInt (-(F : Int))) with
    pc := after s3.pc k2 } : State) = s4 at rC
  have s4sp : s4.x sp = ms.sp - UInt32.ofNat F := by
    rw [← hs4, State.x_withPc, State.x_setX_same _ _ _ (by decide), s3sp, add_ofInt_neg]
  have s4ra : s4.x ra = ms.ra := by
    rw [← hs4, State.x_withPc, State.x_setX_ne _ _ (show ra ≠ sp by decide), ← hs3,
      State.x_withPc, x_ra_eq, kL.ra, s1ra]
  have s4mem : s4.mem = ms.mem := by
    have e : s4.mem = s2.mem := by rw [← hs4, ← hs3]; rfl
    rw [e, mL, s1mem]
  have s4tr : s4.trace = ms.trace := by
    have e : s4.trace = s2.trace := by rw [← hs4, ← hs3]; rfl
    rw [e, kL.trace, s1tr]
  have s4rd : s4.reads = ms.reads := by
    have e : s4.reads = s2.reads := by rw [← hs4, ← hs3]; rfl
    rw [e, kL.reads, s1rd]
  have s4pc : s4.pc = after entry (k1 + 4 + k2) := by
    rw [← hs4]
    show after s3.pc k2 = _
    rw [s3pc, after_after]
  -- `SW x1`
  have ea : s4.x sp + sext 12 (imm12 ((lr : Int) - b)).val =
      ms.base b - UInt32.ofNat F + UInt32.ofNat lr := by
    rw [add_spOff hlr1 hlr2, s4sp, sub_sub_swap32]
    rfl
  have eW := exec_sw_ok (P := P) (σ := σ) (s := s4) (t := ra) (n := sp)
    (imm := imm12 ((lr : Int) - b)) (by rw [ea]; exact hw)
  rw [ea, s4ra, s4mem] at eW
  have rW := steps_exec (s := s4) (hcW.at_eq (by rw [s4pc]; addr_eq)) eW (Steps.refl _)
  generalize hs5 : ({ s4 with
    mem := store32 ms.mem (ms.base b - UInt32.ofNat F + UInt32.ofNat lr) ms.ra
    pc := s4.pc + 4 } : State) = s5 at rW
  have s5pc : s5.pc = after entry (prologueSize F) := by
    rw [← hs5]
    show s4.pc + 4 = _
    rw [s4pc, hend]
  have s5sp : s5.sp = ms.sp - UInt32.ofNat F := by
    rw [← x_sp_eq s5, ← hs5, State.x_withMem]
    exact s4sp
  have s5ra : s5.ra = ms.ra := by
    rw [← x_ra_eq s5, ← hs5, State.x_withMem]
    exact s4ra
  have s5tr : s5.trace = ms.trace := by rw [← hs5]; exact s4tr
  have s5rd : s5.reads = ms.reads := by rw [← hs5]; exact s4rd
  have s5mem : s5.mem = store32 ms.mem (ms.base b - UInt32.ofNat F + UInt32.ofNat lr) ms.ra := by
    rw [← hs5]
  exact ⟨s5, (rA.trans (rL.trans (rB.trans (rC.trans rW)))).mono hsteps, s5pc, s5sp, s5ra, s5tr,
    s5rd, s5mem⟩

/-! ## The clearing of the named locals -/

/-- Two word stores at the offsets `x` and `x + 4` from `c0` leave every byte at least 8 bytes
above `c0 + x`, modulo 2^32. -/
theorem store2_keep_far {m : UInt32 → UInt8} {c0 w0 w1 c : UInt32} {x : Nat}
    (h : 8 ≤ (c - (c0 + UInt32.ofNat x)).toNat) :
    store32 (store32 m (c0 + UInt32.ofNat x) w0) (c0 + UInt32.ofNat (x + 4)) w1 c = m c := by
  have e : (c - (c0 + UInt32.ofNat (x + 4))).toNat = (c - (c0 + UInt32.ofNat x)).toNat - 4 := by
    rw [UInt32.toNat_sub, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at *
    have := toNat_lt32 c0
    have := toNat_lt32 c
    simp only [Nat.reducePow] at *
    omega
  rw [store32_far, store32_far]
  · rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl]; omega
  · rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl, e]; omega

/-- Two word stores of 0 at the offsets `x` and `x + 4` from `c0` give 0 to every byte less than 8
bytes above `c0 + x`, modulo 2^32. -/
theorem store2_zero_near {m : UInt32 → UInt8} {c0 c : UInt32} {x : Nat}
    (h : ¬ 8 ≤ (c - (c0 + UInt32.ofNat x)).toNat) :
    store32 (store32 m (c0 + UInt32.ofNat x) 0) (c0 + UInt32.ofNat (x + 4)) 0 c = 0 := by
  have hc := toNat_lt32 c
  have hs := toNat_lt32 c0
  have e1 : (c - (c0 + UInt32.ofNat x)).toNat =
      (c.toNat + 4294967296 - (c0.toNat + x % 4294967296) % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  have e2 : (c - (c0 + UInt32.ofNat (x + 4))).toNat =
      (c.toNat + 4294967296 - (c0.toNat + (x + 4) % 4294967296) % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  simp only [store32]
  by_cases h2 : c - (c0 + UInt32.ofNat (x + 4)) < 4
  · rw [ite_eq_left h2, UInt32.zero_shiftRight]
    rfl
  · by_cases h1 : c - (c0 + UInt32.ofNat x) < 4
    · rw [ite_eq_right h2, ite_eq_left h1, UInt32.zero_shiftRight]
      rfl
    · exfalso
      rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl] at h1 h2
      omega

/-- Placed stores of x0 into the two words of each slot at an offset of `offs` from the frame's
base, whose words pass the checks, in two steps each: every byte less than 8 bytes above the start
of one of the slots holds 0, and every byte at least 8 bytes above the start of each keeps its
value, each distance modulo 2^32. -/
theorem run_zeros {b : Nat} : ∀ {offs : List Nat} {s : State},
    (∀ o ∈ offs, b ≤ o + 2048 ∧ o + 4 < b + 2048 ∧ WordOk P (s.base b + UInt32.ofNat o) ∧
      WordOk P (s.base b + UInt32.ofNat (o + 4))) →
    CodeAt code s.pc (offs.map (st2 b 0 0)).flatten →
    ∃ t, Steps P σ code (2 * offs.length) s t ∧ t.pc = after s.pc (2 * offs.length) ∧
      Keeps s t ∧
      (∀ o ∈ offs, ∀ c, ¬ 8 ≤ (c - (s.base b + UInt32.ofNat o)).toNat → t.mem c = 0) ∧
      ∀ c, (∀ o ∈ offs, 8 ≤ (c - (s.base b + UInt32.ofNat o)).toNat) → t.mem c = s.mem c
  | [], s, _, _ => ⟨s, .refl _, by rw [List.length_nil, Nat.mul_zero, after_zero], Keeps.refl _,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | o :: os, s, hz, hc => by
      obtain ⟨q1, q2, w0, w1⟩ := hz o List.mem_cons_self
      have hok : SlotsOk P s.sp (st2 b 0 0 o) :=
        slotsOk_sw q1 (by omega) w0 (slotsOk_sw (by omega) q2 w1 (slotsOk_nil _))
      rw [List.map_cons, List.flatten_cons] at hc
      obtain ⟨hc1, hc2⟩ := CodeAt.append.mp hc
      obtain ⟨r1, p1, k1⟩ := steps_slots (σ := σ) hok hc1
      have hm1 := slotRun_st2 (P := P) (σ := σ) s 0 0 q1 q2
      rw [State.x_zero] at hm1
      have hb1 : (slotRun P σ (st2 b 0 0 o) s).base b = s.base b := base_eq k1.sp
      rw [← p1] at hc2
      generalize slotRun P σ (st2 b 0 0 o) s = s1 at r1 p1 k1 hm1 hb1 hc2
      obtain ⟨t, rt, pt, kt, hzt, hkt⟩ := run_zeros (s := s1) (fun o' ho' => by
        rw [hb1]; exact hz o' (List.mem_cons_of_mem _ ho')) hc2
      refine ⟨t, (r1.trans rt).mono (by simp only [st2, List.length_cons, List.length_nil]; omega),
        ?_, k1.trans kt, fun o' ho' c hin => ?_, fun c hout => ?_⟩
      · rw [pt, p1]
        addr_eq
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · by_cases hin' : ∃ o'' ∈ os, ¬ 8 ≤ (c - (s1.base b + UInt32.ofNat o'')).toNat
          · obtain ⟨o'', ho'', hn⟩ := hin'
            exact hzt o'' ho'' c hn
          · rw [hkt c (fun o'' ho'' => Classical.byContradiction fun hn => hin' ⟨o'', ho'', hn⟩),
              hm1]
            exact store2_zero_near hin
        · exact hzt o' ho' c (by rw [hb1]; exact hin)
      · rw [hkt c (fun o' ho' => by rw [hb1]; exact hout o' (List.mem_cons_of_mem _ ho')), hm1]
        exact store2_keep_far (hout o List.mem_cons_self)

/-- The clearing of the named locals of the frame `fr`, whose names lie at or above its
parameters, for the bias `b`: every byte of the slot of a named local holds 0, and every byte at
least 8 bytes above the start of each named local's slot, modulo 2^32, keeps its value, in one
step for each instruction. -/
theorem run_clearing {b : Nat} {fr : Frame} {clear : List Instr} (hcc : ClearCode b fr clear)
    (hge : ∀ i ∈ fr.named, fr.params ≤ i) {s : State}
    (hw : ∀ j < fr.named.length, WordOk P (s.base b + UInt32.ofNat (8 * (fr.out + j))) ∧
      WordOk P (s.base b + UInt32.ofNat (8 * (fr.out + j) + 4)))
    (hc : CodeAt code s.pc clear) :
    ∃ t, Steps P σ code clear.length s t ∧ t.pc = after s.pc clear.length ∧ Keeps s t ∧
      (∀ i o, fr.params ≤ i → fr.localOff i = some o → ∀ c,
        ¬ 8 ≤ (c - (s.base b + UInt32.ofNat o)).toNat → t.mem c = 0) ∧
      ∀ c, (∀ j < fr.named.length,
        8 ≤ (c - (s.base b + UInt32.ofNat (8 * (fr.out + j)))).toNat) → t.mem c = s.mem c := by
  obtain ⟨offs, hl, hoffs, rfl⟩ := hcc
  have hon : ∀ o ∈ offs, ∃ j, j < fr.named.length ∧ o = 8 * (fr.out + j) := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    obtain ⟨i, hi, hoi, -, -⟩ := hoffs j hj
    rcases Frame.localOff_eq hoi with ⟨hip, -⟩ | ⟨j', hj', -, e⟩
    · have := hge i (List.mem_of_getElem? hi)
      omega
    · exact ⟨j', hj', e⟩
  obtain ⟨t, rt, pt, kt, hz, hk⟩ := run_zeros (P := P) (σ := σ) (b := b) (offs := offs) (s := s)
    (fun o ho => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
      obtain ⟨i, -, -, q1, q2⟩ := hoffs j hj
      obtain ⟨j', hj', e⟩ := hon _ ho
      refine ⟨q1, q2, ?_, ?_⟩
      · rw [e]; exact (hw j' hj').1
      · rw [e]; exact (hw j' hj').2) hc
  rw [length_zeros]
  refine ⟨t, rt, pt, kt, fun i o hi ho c hin => ?_, fun c hout => ?_⟩
  · rcases Frame.localOff_eq ho with ⟨hip, -⟩ | ⟨j, hj, hji, -⟩
    · omega
    · obtain ⟨i', hi', ho', -, -⟩ := hoffs j (by omega)
      rw [hji, Option.some.injEq] at hi'
      subst hi'
      rw [ho, Option.some.injEq] at ho'
      rw [ho'] at hin
      exact hz _ (List.getElem_mem ..) c hin
  · exact hk c fun o ho => by
      obtain ⟨j, hj, rfl⟩ := hon o ho
      exact hout j hj

/-! ## The epilogue -/

/-- The epilogue's reload of x1 from the slot at the offset `lr`, for the bias `b`, which holds a
multiple of 4, the rise of x2 by `F`, and the return, in at most `2 + addSize F` steps. -/
theorem run_epilogue {b F lr : Nat} (hF : F ≤ 4094) (hlr1 : b ≤ lr + 2048)
    (hlr2 : lr < b + 2048) {a : UInt32} {s : State} (hc : CodeAt code a (epilogueCode b F lr))
    (hpc : s.pc = a) (hw : WordOk P (s.base b + UInt32.ofNat lr))
    (h4 : load32 s.mem (s.base b + UInt32.ofNat lr) % 4 = 0) :
    ∃ t, Steps P σ code (2 + addSize F) s t ∧
      t.pc = load32 s.mem (s.base b + UInt32.ofNat lr) ∧ t.sp = s.sp + UInt32.ofNat F ∧
      t.ra = load32 s.mem (s.base b + UInt32.ofNat lr) ∧ t.mem = s.mem ∧ t.trace = s.trace ∧
      t.reads = s.reads := by
  unfold epilogueCode at hc
  obtain ⟨hc2, hcJ⟩ := CodeAt.append.mp hc
  obtain ⟨hcL, hcA⟩ := CodeAt.append.mp hc2
  rw [← hpc] at hcL
  -- `LW x1`
  have e : s.x sp + sext 12 (imm12 ((lr : Int) - b)).val = s.base b + UInt32.ofNat lr :=
    sp_add_spOff hlr1 hlr2 s
  have eL := exec_lw_ok (P := P) (σ := σ) (s := s) (t := ra) (n := sp)
    (imm := imm12 ((lr : Int) - b)) (by rw [e]; exact hw)
  rw [e] at eL
  generalize hw0 : load32 s.mem (s.base b + UInt32.ofNat lr) = w at eL h4 ⊢
  generalize hu1 : ({ s.setX ra w with pc := s.pc + 4 } : State) = u1 at eL
  have u1pc : u1.pc = after a 1 := by
    rw [← hu1]
    show s.pc + 4 = _
    rw [hpc, after_one]
  have u1ra : u1.x ra = w := by rw [← hu1, State.x_withPc, State.x_setX_same _ _ _ (by decide)]
  have u1sp : u1.x sp = s.sp := by
    rw [← hu1, State.x_withPc, State.x_setX_ne _ _ (show sp ≠ ra by decide), x_sp_eq]
  have u1mem : u1.mem = s.mem := by rw [← hu1]; rfl
  have u1tr : u1.trace = s.trace := by rw [← hu1]; rfl
  have u1rd : u1.reads = s.reads := by rw [← hu1]; rfl
  -- `ADDI x2, x2` once or twice
  have rA := steps_addConst (P := P) (σ := σ) (rd := sp) (rs := sp) (s := u1) (by decide)
    (by omega) (by omega) (hcA.at_eq (by rw [u1pc]; addr_eq))
  generalize hu2 : ({ u1.setX sp (u1.x sp + UInt32.ofInt (F : Int)) with
    pc := after u1.pc (addSize F) } : State) = u2 at rA
  have u2pc : u2.pc = after a (1 + addSize F) := by
    rw [← hu2]
    show after u1.pc (addSize (F : Int)) = _
    rw [u1pc, after_after]
  have u2ra : u2.x ra = w := by
    rw [← hu2, State.x_withPc, State.x_setX_ne _ _ (show ra ≠ sp by decide), u1ra]
  have u2sp : u2.sp = s.sp + UInt32.ofNat F := by
    rw [← hu2, State.sp_withPc, State.sp_setX, ite_eq_left (show sp.val = 2 from rfl), u1sp,
      ofInt_natCast32]
  have u2mem : u2.mem = s.mem := by
    have e2 : u2.mem = u1.mem := by rw [← hu2]; rfl
    rw [e2, u1mem]
  have u2tr : u2.trace = s.trace := by
    have e2 : u2.trace = u1.trace := by rw [← hu2]; rfl
    rw [e2, u1tr]
  have u2rd : u2.reads = s.reads := by
    have e2 : u2.reads = u1.reads := by rw [← hu2]; rfl
    rw [e2, u1rd]
  -- `JALR x0, 0(x1)`
  have eJ : exec P σ (.jalr 0 ra 0) u2 = some { u2 with pc := w } := by
    rw [exec_jalr, setX_zero, u2ra, show sext 12 (0 : Fin 4096).val = 0 by decide,
      UInt32.add_zero, and_even h4]
    exact jump_ok u2 h4
  have rJ := steps_exec (s := u2)
    (hcJ.at_eq (by rw [u2pc, List.length_append, addConst_length]; addr_eq)) eJ (Steps.refl _)
  generalize hu3 : ({ u2 with pc := w } : State) = u3 at rJ
  have u3sp : u3.sp = s.sp + UInt32.ofNat F := by rw [← hu3, State.sp_withPc]; exact u2sp
  have u3ra : u3.ra = w := by
    rw [← x_ra_eq u3, ← hu3, State.x_withPc]
    exact u2ra
  have u3pc : u3.pc = w := by rw [← hu3]
  have u3mem : u3.mem = s.mem := by rw [← hu3]; exact u2mem
  have u3tr : u3.trace = s.trace := by rw [← hu3]; exact u2tr
  have u3rd : u3.reads = s.reads := by rw [← hu3]; exact u2rd
  exact ⟨u3, (steps_exec hcL eL (rA.trans rJ)).mono (by omega), u3pc, u3sp, u3ra, u3mem, u3tr,
    u3rd⟩

end LeanExe.RV32
