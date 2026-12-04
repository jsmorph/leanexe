module

public import Demos.Scheme.Refinement.ReadDeliver

@[expose] public section

/-! The steps of the machine's reader against the steps `rstep` of the reference reader, for part
R4.  `RS src m0 m K prog` is the machine at the start of a step of the run from `m0`: it holds the
frames `K` and the program's data `prog` (`Holds`), in the mode `READ`, with the registers of
`m0` that the reader does not write, the shape `WF` of the frames, and the potential
`m.top - 1 + pot K ≤ 8 m.pos`, which bounds the slots in use.  `readBody` is the reader's step after
the atmosphere with the flags of the export `run`, and this module proves the end of the input,
the parentheses, the dot, `#(`, and the read errors that allocate nothing. -/

namespace Demos.Scheme.Refinement

namespace ReadM

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (Datum Sym ReadError ReadFault abbreviation)

/-! ## The state at a step -/

/-- The machine at the start of a step of the run from `m0`, for the frames `K` and the program's
data `prog`, last first. -/
structure RS (src : LeanExe.Bytes) (m0 m : Machine) (K : List RF) (prog : List Datum) : Prop where
  holds : ∃ F G, Holds m K prog F G
  mode : m.mode = READ
  regs : ReadRegs m0 m
  flags : m.flags = F_CIN_EOF
  pos : m.pos.toNat ≤ src.data.size
  wf : WF K
  cost : m.top.toNat - 1 + pot K ≤ 8 * m.pos.toNat

/-- The end of a step that the reference continues at the frames `K'`, the data `prog'`, and the
offset `p'`: the machine there, or out of space with fewer slots free at the start than
`readCost src`. -/
def NextOk (src : LeanExe.Bytes) (m0 m' : Machine) (K' : List RF) (prog' : List Datum)
    (p' : Nat) : Prop :=
  (RS src m0 m' K' prog' ∧ m'.pos.toNat = p') ∨ (Spent m0 m' ∧ room m0 < readCost src)

/-- The reader's step after the atmosphere at `p` with the location `tl` of its token, as
`readStep` takes it when no console input is read. -/
def readBody (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) (p tl : UInt64) :
    Machine :=
  let fr := m.k
  let listState := if fr != NONE && subAt m.heap fr == R_LIST then fd m.heap fr else 0
  if p ≥ src.size then
    if fr == NONE then
      { m with mode := TOP, pos := p, forms := if m.forms == NONE then NILV else m.forms }
    else if subAt m.heap fr == R_BASE then baseEnd m fr p
    else fail m (S_READ + M_INCOMPLETE) p
  else
    let c := src.get p
    if listState == 2 && c != 41 then fail m (S_READ + M_DOT) p
    else if c == 40 then pushFrameN { m with pos := p + 1 } R_LIST tl NONE NONE 0
    else if c == 41 then readClose m p
    else if c == 39 then
      let m := internKeyword names src m KW_QUOTE
      pushFrameN { m with pos := p + 1 } R_ABBREV tl m.val 0 0
    else if c == 96 then
      let m := internKeyword names src m KW_QUASIQUOTE
      pushFrameN { m with pos := p + 1 } R_ABBREV tl m.val 0 0
    else if c == 44 && p + 1 < src.size && src.get (p + 1) == 64 then
      let m := internKeyword names src m KW_UNQUOTE_SPLICING
      pushFrameN { m with pos := p + 2 } R_ABBREV tl m.val 0 0
    else if c == 44 then
      let m := internKeyword names src m KW_UNQUOTE
      pushFrameN { m with pos := p + 1 } R_ABBREV tl m.val 0 0
    else if c == 34 then readString src m (p + 1)
    else if c == 35 then
      if p + 1 ≥ src.size then fail m (S_READ + M_INCOMPLETE) (p + 1)
      else if src.get (p + 1) == 40 then pushFrame { m with pos := p + 2 } R_VEC NONE NONE 0
      else if src.get (p + 1) == 92 then readChar src m (p + 2)
      else readHash src m p
    else if c == 46 && (p + 1 ≥ src.size || isDelimiter (src.get (p + 1))) then
      if listState == 0 && fr != NONE && subAt m.heap fr == R_LIST && fb m.heap fr != NONE then
        setD { m with pos := p + 1 } fr 1
      else fail m (S_READ + M_DOT) p
    else readAtom names src m p

theorem readStep_eq (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine}
    (hf : m.flags = F_CIN_EOF) : ∃ lc tl, readStep names src m =
      readBody names src
        { m with lcol := lc, lpos := skipAtmosphere src m.pos, tloc := tl, loc := tl }
        (skipAtmosphere src m.pos) tl := by
  refine ⟨advanceLoc src m.lcol m.lpos (skipAtmosphere src m.pos),
    packLoc (advanceLoc src m.lcol m.lpos (skipAtmosphere src m.pos) >>> 32)
      (advanceLoc src m.lcol m.lpos (skipAtmosphere src m.pos) &&& 4294967295), ?_⟩
  unfold readStep
  have h1 : (F_CIN_EOF &&& F_CONSOLE != 0) = false := by decide
  rw [ite_eq_right (by rw [hf, h1]; simp)]
  rfl

theorem step_read (names : Array UInt64) (src : LeanExe.Bytes) {m : Machine} (h : m.mode = READ) :
    step names src m = readStep names src m := by
  unfold step; simp [h, EVAL, RETURN, APPLY, READ]

/-! ## Offsets and bytes -/

theorem toNat_ofNat' {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)

theorem srcBytes_length (src : LeanExe.Bytes) : (srcBytes src).length = src.data.size := by
  simp [srcBytes]

theorem srcGet {src : LeanExe.Bytes} {q : Nat} {c : UInt8} {rest : List UInt8}
    (hq : q < 2 ^ 64) (hb : (srcBytes src).drop q = c :: rest) :
    src.get (UInt64.ofNat q) = c.toUInt64 := by
  have hlt : q < src.data.size := by
    rw [← srcBytes_length]
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hb
    cases hb
  have e := congrArg (fun l : List UInt8 => l[0]?) hb
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at e
  unfold LeanExe.Bytes.get
  rw [dite_eq_left (by rw [toNat_ofNat' hq]; exact hlt)]
  simp only [toNat_ofNat' hq]
  rw [List.getElem?_eq_getElem (by rw [srcBytes_length]; exact hlt)] at e
  simp only [srcBytes, Option.some.injEq] at e
  simp [ByteArray.getElem_eq_getElem_data, ← e]

theorem srcSize (src : LeanExe.Bytes) : src.size = UInt64.ofNat src.data.size := rfl

theorem ofNat_ge_size {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32) {q : Nat}
    (hq : q < 2 ^ 32) : (UInt64.ofNat q ≥ src.size) ↔ src.data.size ≤ q := by
  rw [srcSize src, GE.ge, UInt64.le_iff_toNat_le, toNat_ofNat' (by omega), toNat_ofNat' (by omega)]

theorem byte_beq (c : UInt8) (k : UInt8) : (c.toUInt64 == k.toUInt64) = (c == k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h; exact UInt8.toUInt64_inj.mp h
  · rintro rfl; rfl

/-- The atmosphere from the machine's offset, against the reference's. -/
theorem skip_m {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32) {m : Machine}
    (hp : m.pos.toNat ≤ src.data.size) :
    m.pos.toNat ≤ (skipAtmosphere src m.pos).toNat ∧
      (skipAtmosphere src m.pos).toNat ≤ src.data.size ∧
      Demos.Scheme.Semantics.skipAtmosphere false m.pos.toNat ((srcBytes src).drop m.pos.toNat) =
        ((skipAtmosphere src m.pos).toNat, (srcBytes src).drop (skipAtmosphere src m.pos).toNat) ∧
      skipAtmosphere src m.pos = UInt64.ofNat (skipAtmosphere src m.pos).toNat := by
  have e : m.pos = UInt64.ofNat m.pos.toNat := UInt64.ofNat_toNat.symm
  have := skipAtmosphere_eq src m.pos.toNat hs hp
  rw [← e] at this
  exact ⟨this.1, this.2.1, this.2.2, UInt64.ofNat_toNat.symm⟩

theorem _root_.Demos.Scheme.Refinement.Inv.lt_size_readM {m : Machine} (hm : Inv m) {i : Nat}
    (h1 : 1 ≤ i) (h2 : i < m.top.toNat) : i < m.heap.size := by
  have := hm.size; have := hm.top_le
  rcases Nat.le_total m.cap.toNat 1 with h | h
  · rw [Nat.max_eq_right h] at *; omega
  · rw [Nat.max_eq_left h] at *; omega

/-! ## Frames pushed -/

/-- A frame pushed at `top`: the frames below and the data stay, and the frame's slot is fresh. -/
theorem push_gen {M : Machine} {K : List RF} {prog : List Datum} {F G : List Nat}
    (hH : Holds M K prog F G) (hc : M.top < M.cap) (sub n b c d : UInt64) (hsub : sub < 256)
    (hb : Anchored M.heap M.top.toNat b) (hcc : Anchored M.heap M.top.toNat c)
    (hd : Anchored M.heap M.top.toNat d) :
    Inv (pushFrameN M sub n b c d) ∧
      (pushFrameN M sub n b c d).top.toNat = M.top.toNat + 1 ∧
      (pushFrameN M sub n b c d).k = ref M.top.toNat ∧
      (pushFrameN M sub n b c d).heap[M.top.toNat]! = ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩ ∧
      DRegs M (pushFrameN M sub n b c d) ∧
      Glob (pushFrameN M sub n b c d).heap (M.top.toNat + 1) M.syms ∧
      FrRep (pushFrameN M sub n b c d).heap (M.top.toNat + 1) M.k K F ∧
      LRep (pushFrameN M sub n b c d).heap (M.top.toNat + 1) M.forms M.aux prog.reverse G ∧
      (pushFrameN M sub n b c d).forms = M.forms ∧ (pushFrameN M sub n b c d).aux = M.aux ∧
      (pushFrameN M sub n b c d).syms = M.syms ∧ (pushFrameN M sub n b c d).pos = M.pos ∧
      (pushFrameN M sub n b c d).status = M.status ∧
      (pushFrameN M sub n b c d).free = M.free := by
  have hm := hH.inv
  have hfree := hH.free
  obtain ⟨htop, hcap, h24⟩ := top_alloc hm hc
  have e : pushFrameN M sub n b c d =
      { M with heap := M.heap.set! M.top.toNat ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩,
               val := ref M.top.toNat, top := M.top + 1, k := ref M.top.toNat } := by
    unfold pushFrameN; rw [alloc_eq hm hfree hc]
  have hinv : Inv (pushFrameN M sub n b c d) := by
    unfold pushFrameN
    exact (allocSlot_inv hm (mkKind_and_marked (by decide)
      (by show sub.toNat < 65536; have : sub.toNat < 256 := hsub; omega)) _ _ _ _).of_eq
      rfl rfl rfl rfl rfl rfl
  rw [e] at hinv ⊢
  have hsz : M.top.toNat < M.heap.size := by rw [hm.size]; exact hcap
  have ev := Evo.alloc M.heap M.top.toNat ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩
  have hko := ev.keepsOther
  have hlt := hH.lt
  have hget : (M.heap.set! M.top.toNat ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩)[M.top.toNat]! =
      ⟨mkKind K_FRAME sub n, M.k, b, c, d⟩ := by rw [set_get hsz, ite_eq_left rfl]
  refine ⟨hinv, htop, rfl, hget, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine hH.glob.tr (by omega) hko (fun x _ hx => ev.kind x hx) (fun x h1 h2 => by
      rw [show x = M.top.toNat by omega, hget]
      exact Or.inr (frameKind_byte _ _ hsub)) fun x hu hx => ?_
    rcases ev.changed hx with hx | hx
    · rw [show x = M.top.toNat by have := hu.2.1; omega]
      exact slotFixed_all hget (fixedKind_frame (frameKind_byte _ _ hsub))
        (Anchored.mono (fun _ => ev.used) hH.frames.anchored) (Anchored.mono (fun _ => ev.used) hb)
        (Anchored.mono (fun _ => ev.used) hcc) (Anchored.mono (fun _ => ev.used) hd)
    · exact absurd hx List.not_mem_nil
  · exact hH.frames.tr hko (by omega) fun x hx =>
      ev.keep x (hlt x (List.mem_append_left _ hx)).2 List.not_mem_nil
  · exact hH.prog.tr hko (by omega) fun x hx =>
      ev.keep x (hlt x (List.mem_append_right _ hx)).2 List.not_mem_nil

theorem pushFrame_eqN (M : Machine) (sub b c d : UInt64) :
    pushFrame M sub b c d = pushFrameN M sub 0 b c d := rfl

/-- A failed push of a frame. -/
theorem push_full {m0 M : Machine} (hm : Inv M) (hf : M.free = NONE) (hc : ¬ M.top < M.cap)
    (hl : M.status = 0) (hr : ReadRegs m0 M) (sub n b c d : UInt64) :
    Spent m0 (pushFrameN M sub n b c d) := by
  unfold pushFrameN
  exact (Spent.of_alloc hm hr hf hc hl _ _ _ _ _).upd _ _ _ _ _ _

theorem holds_loc {M : Machine} {K : List RF} {prog : List Datum} {F G : List Nat}
    (hH : Holds M K prog F G) (a b c d : UInt64) :
    Holds { M with lcol := a, lpos := b, tloc := c, loc := d } K prog F G :=
  ⟨hH.inv.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hH.free, hH.frames, hH.prog, hH.nodup, hH.glob⟩

theorem holds_pos {M : Machine} {K : List RF} {prog : List Datum} {F G : List Nat}
    (hH : Holds M K prog F G) (p : UInt64) : Holds { M with pos := p } K prog F G :=
  ⟨hH.inv.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hH.free, hH.frames, hH.prog, hH.nodup, hH.glob⟩

/-! ## The end of the input -/

theorem PL.progRep {h : Array Slot} {t : Nat} {w last : UInt64} {ds : List Datum} {F : List Nat}
    (hp : PL h t w last ds NILV .nil F) : ProgRep h t w ds ∧ progFoot h w ds = F := by
  generalize htw : NILV = tw at hp
  generalize htd : Datum.nil = td at hp
  induction hp with
  | @one w i n d tw td ho hk ha hb _ =>
    subst htw htd
    refine ⟨.cons ho hk ha (by rw [hb]; exact .nil), ?_⟩
    rw [ho.1]
    show refIdx (ref i) :: (footList h (h[refIdx (ref i)]!).a d ++ progFoot h (h[refIdx (ref i)]!).b []) = _
    rw [refIdx_ref' ho.lt]
    rfl
  | @cons w i n d ds last tw td F ho hk ha _ ih =>
    subst htw htd
    obtain ⟨h1, h2⟩ := ih rfl rfl
    refine ⟨.cons ho hk ha h1, ?_⟩
    rw [ho.1]
    show refIdx (ref i) :: (footList h (h[refIdx (ref i)]!).a d ++
      progFoot h (h[refIdx (ref i)]!).b ds) = _
    rw [refIdx_ref' ho.lt, h2]

theorem room_start {m0 m : Machine} (hm0 : Inv m0) (hm : Inv m) (hf0 : m0.free = NONE)
    (hf : m.free = NONE) (h1 : m0.top.toNat = 1) (hc : m.cap = m0.cap) :
    room m0 ≤ room m + (m.top.toNat - 1) := by
  rw [room_eq hm0 hf0, room_eq hm hf, h1, hc]
  have := hm.top_le
  rw [hc] at this
  have := hm.top_pos
  rcases Nat.le_total m0.cap.toNat 1 with h | h
  · omega
  · rw [Nat.max_eq_left h] at *; omega

/-- The end of the input with no frame: the mode `TOP` with the program's data. -/
theorem step_end {src : LeanExe.Bytes} {m0 M : Machine} {prog : List Datum} {F G : List Nat}
    (names : Array UInt64) (hs : src.data.size < 2 ^ 32) (hH : Holds M [] prog F G)
    (hr : ReadRegs m0 M) {q : Nat} (hq : src.data.size ≤ q) (hq32 : q < 2 ^ 32)
    (hcost : M.top.toNat - 1 ≤ 8 * src.data.size) (tl : UInt64) :
    ReadEnd src m0 (readBody names src M (UInt64.ofNat q) tl) (.ok prog.reverse) := by
  obtain ⟨hk, hF⟩ := holds_k_none hH
  subst hF
  have hge : UInt64.ofNat q ≥ src.size := (ofNat_ge_size hs hq32).mpr hq
  have e : readBody names src M (UInt64.ofNat q) tl =
      { M with mode := TOP, pos := UInt64.ofNat q,
               forms := if M.forms == NONE then NILV else M.forms } := by
    unfold readBody
    rw [ite_eq_left hge, ite_eq_left (by rw [hk]; rfl)]
  rw [e]
  refine ⟨hH.inv.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl, Or.inr (Or.inr (Or.inr
    ⟨prog.reverse, rfl, ?_⟩))⟩
  have hnd : G.Nodup := by have := hH.nodup; simpa using this
  have hg := hH.glob
  have hprog : ProgRep M.heap M.top.toNat (if M.forms == NONE then NILV else M.forms) prog.reverse ∧
      (progFoot M.heap (if M.forms == NONE then NILV else M.forms) prog.reverse).Nodup := by
    rcases hH.prog with ⟨hnil, hfo, rfl⟩ | hpl
    · rw [hnil, hfo]
      exact ⟨.nil, List.nodup_nil⟩
    · obtain ⟨i, ho⟩ := hpl.first
      have hne : (M.forms == NONE) = false := by
        rw [ho.1]; simp [ref_ne_none ho.2.1 ho.lt]
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := hpl.progRep
      exact ⟨h1, by rw [h2]; exact hnd⟩
  exact ⟨hH.live, rfl, hk, by show src.size ≤ UInt64.ofNat q; exact hge, hprog.1, hprog.2, hg.uniq,
    hg.symsOk, hg.chain, hg.links, hg.kinds, hg.pad, hg.ends, hH.free,
    by show M.top.toNat ≤ readCost src + 1; unfold readCost; omega, hg.fixed⟩

/-! ## The dispatch on the token's first byte -/

/-- The state of the list frame on top, as the reader reads it. -/
def lstate : List RF → UInt64
  | .lst _ :: _ => 0
  | .dot _ :: _ => 1
  | .tl _ _ :: _ => 2
  | _ => 0

theorem listState_eq {h : Array Slot} {t : Nat} {k : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t k K F) :
    (if (k != NONE && subAt h k == R_LIST) = true then fd h k else 0) = lstate K := by
  cases hr with
  | nil => simp [lstate]
  | lst ho hk hd _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, fd_ref _ ho.lt, hk, subOf_frame _ _ (by decide), hd]
    simp [lstate, ref_ne_none ho.2.1 ho.lt]
  | dot ho hk hd _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, fd_ref _ ho.lt, hk, subOf_frame _ _ (by decide), hd]
    simp [lstate, ref_ne_none ho.2.1 ho.lt]
  | tl ho hk hd _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, fd_ref _ ho.lt, hk, subOf_frame _ _ (by decide), hd]
    simp [lstate, ref_ne_none ho.2.1 ho.lt]
  | vec ho hk _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
    simp [lstate, R_VEC, R_LIST]
  | abb ho hk _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
    simp [lstate, R_ABBREV, R_LIST]

theorem lstate_two (K : List RF) : (lstate K == 2) = topTl K := by
  rcases K with _ | ⟨_ | _ | _ | _ | _, K⟩ <;> rfl

theorem delim_byte : ∀ c : UInt8, isDelimiter c.toUInt64 = Demos.Scheme.Semantics.isDelimiter c := by
  decide +kernel

theorem lit_beq (c d : UInt8) : (c.toUInt64 == d.toUInt64) = decide (c = d) := by
  rw [byte_beq]; by_cases h : c = d <;> simp [h]

/-- The dot condition of the machine, against `atDot`. -/
theorem dot_cond {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32) {q : Nat} {c : UInt8}
    {rest : List UInt8} (hb : (srcBytes src).drop q = c :: rest) (hq : q < src.data.size) :
    (c.toUInt64 == 46 && (UInt64.ofNat q + 1 ≥ src.size ||
      isDelimiter (src.get (UInt64.ofNat q + 1)))) = Demos.Scheme.Semantics.atDot (c :: rest) := by
  rw [show UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) from (UInt64.ofNat_add q 1).symm,
    show (46 : UInt64) = (46 : UInt8).toUInt64 from rfl, lit_beq]
  have hb1 : (srcBytes src).drop (q + 1) = rest := by rw [← List.drop_drop, hb]; rfl
  by_cases hc : c = 46
  · subst hc
    cases rest with
    | nil =>
      have : src.data.size ≤ q + 1 := by
        rw [← srcBytes_length]; by_contra h
        rw [List.drop_eq_getElem_cons (by omega)] at hb1; cases hb1
      rw [decide_eq_true ((ofNat_ge_size hs (by omega)).mpr this)]; rfl
    | cons x xs =>
      have : ¬ src.data.size ≤ q + 1 := by
        rw [← srcBytes_length]; intro h
        rw [List.drop_eq_nil_of_le h] at hb1; cases hb1
      rw [decide_eq_false (fun h => this ((ofNat_ge_size hs (by omega)).mp h)),
        srcGet (by omega) hb1, delim_byte]
      simp [Demos.Scheme.Semantics.atDot]
  · rw [decide_eq_false hc, Bool.false_and]
    unfold Demos.Scheme.Semantics.atDot
    split <;> simp_all

theorem ne_lit {c k : UInt8} (h : c ≠ k) {K : UInt64} (hK : K = k.toUInt64) :
    ¬ ((c.toUInt64 == K) = true) := by
  subst hK; rw [lit_beq]; simpa using h

theorem eq_lit (k : UInt8) {K : UInt64} (hK : K = k.toUInt64) : (k.toUInt64 == K) = true := by
  subst hK; simp

theorem dot_ok_eq {h : Array Slot} {t : Nat} {k : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t k K F) :
    (lstate K == 0 && k != NONE && subAt h k == R_LIST && fb h k != NONE) = dotsTop K := by
  cases hr with
  | nil => simp [lstate, dotsTop]
  | @lst w i n acc K G F ho hk _ hl _ =>
    rw [ho.1, subAt_ref _ ho.lt, fb_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
    rcases hl with ⟨hnil, hb, _⟩ | hpl
    · have : acc = [] := List.reverse_eq_nil_iff.mp hnil
      subst this
      rw [hb]; simp [lstate, dotsTop]
    · obtain ⟨j, hoj⟩ := hpl.first
      have hne := hpl.ne_nil
      cases acc with
      | nil => exact absurd rfl hne
      | cons a acc =>
        rw [hoj.1]; simp [lstate, dotsTop, ref_ne_none ho.2.1 ho.lt, ref_ne_none hoj.2.1 hoj.lt]
  | dot ho hk hd _ _ => simp [lstate, dotsTop]
  | tl ho hk hd _ _ => simp [lstate, dotsTop]
  | vec ho hk _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
    simp [lstate, dotsTop, R_VEC, R_LIST]
  | abb ho hk _ _ =>
    rw [ho.1, subAt_ref _ ho.lt, hk, subOf_frame _ _ (by decide)]
    simp [lstate, dotsTop, R_ABBREV, R_LIST]

/-- The keyword frame of an abbreviation: the keyword's symbol, interned, in a frame pushed after
the prefix ending at `q`. -/
def abbPush (names : Array UInt64) (src : LeanExe.Bytes) (M : Machine) (kw : UInt64) (q : Nat)
    (tl : UInt64) : Machine :=
  pushFrameN { internKeyword names src M kw with pos := UInt64.ofNat q } R_ABBREV tl
    (internKeyword names src M kw).val 0 0

/-- The reader's step at the byte `c` of `c :: rest` at the offset `q`, in the order of `rbody`. -/
theorem readBody_eq (names : Array UInt64) {src : LeanExe.Bytes} (hs : src.data.size < 2 ^ 32)
    {M : Machine} {K : List RF} {F : List Nat} (hK : FrRep M.heap M.top.toNat M.k K F) {q : Nat}
    {c : UInt8} {rest : List UInt8} (hb : (srcBytes src).drop q = c :: rest)
    (hq : q < src.data.size) (tl : UInt64) :
    readBody names src M (UInt64.ofNat q) tl =
      if topTl K = true ∧ c ≠ 41 then fail M (S_READ + M_DOT) (UInt64.ofNat q)
      else if c = 40 then pushFrameN { M with pos := UInt64.ofNat (q + 1) } R_LIST tl NONE NONE 0
      else if c = 41 then readClose M (UInt64.ofNat q)
      else if c = 39 then abbPush names src M KW_QUOTE (q + 1) tl
      else if c = 96 then abbPush names src M KW_QUASIQUOTE (q + 1) tl
      else if c = 44 ∧ rest.head? = some 64 then abbPush names src M KW_UNQUOTE_SPLICING (q + 2) tl
      else if c = 44 then abbPush names src M KW_UNQUOTE (q + 1) tl
      else if c = 34 then readString src M (UInt64.ofNat (q + 1))
      else if c = 35 then
        match rest with
        | [] => fail M (S_READ + M_INCOMPLETE) (UInt64.ofNat (q + 1))
        | e :: _ =>
          if e = 40 then pushFrame { M with pos := UInt64.ofNat (q + 2) } R_VEC NONE NONE 0
          else if e = 92 then readChar src M (UInt64.ofNat (q + 2))
          else readHash src M (UInt64.ofNat q)
      else if Demos.Scheme.Semantics.atDot (c :: rest) = true then
        (if dotsTop K = true then setD { M with pos := UInt64.ofNat (q + 1) } M.k 1
         else fail M (S_READ + M_DOT) (UInt64.ofNat q))
      else readAtom names src M (UInt64.ofNat q) := by
  have hq64 : q < 2 ^ 64 := by omega
  have hlt : ¬ (UInt64.ofNat q ≥ src.size) := fun h => by
    have := (ofNat_ge_size hs (by omega)).mp h; omega
  have hb1 : (srcBytes src).drop (q + 1) = rest := by rw [← List.drop_drop, hb]; rfl
  have h1 : UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) := (UInt64.ofNat_add q 1).symm
  have h2 : UInt64.ofNat q + 2 = UInt64.ofNat (q + 2) := (UInt64.ofNat_add q 2).symm
  have hdot := dot_cond hs hb hq
  unfold readBody
  rw [ite_eq_right hlt]
  simp only [srcGet hq64 hb, listState_eq hK, h1, h2]
  have e41 : (c.toUInt64 != 41) = !decide (c = 41) := by
    rw [show (41 : UInt64) = (41 : UInt8).toUInt64 from rfl, bne, lit_beq]
  by_cases ht : topTl K = true ∧ c ≠ 41
  · rw [ite_eq_left (by rw [lstate_two, e41]; simp [ht.1, ht.2]), ite_eq_left ht]
  rw [ite_eq_right (by rw [lstate_two, e41]; simpa using ht), ite_eq_right ht]
  by_cases c40 : c = 40
  · subst c40; rw [ite_eq_left (eq_lit 40 (K := 40) rfl), ite_eq_left rfl]
  rw [ite_eq_right (ne_lit c40 (K := 40) rfl), ite_eq_right c40]
  by_cases c41 : c = 41
  · subst c41; rw [ite_eq_left (eq_lit 41 (K := 41) rfl), ite_eq_left rfl]
  rw [ite_eq_right (ne_lit c41 (K := 41) rfl), ite_eq_right c41]
  by_cases c39 : c = 39
  · subst c39; rw [ite_eq_left (eq_lit 39 (K := 39) rfl), ite_eq_left rfl]; rfl
  rw [ite_eq_right (ne_lit c39 (K := 39) rfl), ite_eq_right c39]
  by_cases c96 : c = 96
  · subst c96; rw [ite_eq_left (eq_lit 96 (K := 96) rfl), ite_eq_left rfl]; rfl
  rw [ite_eq_right (ne_lit c96 (K := 96) rfl), ite_eq_right c96]
  have hlen : q + 1 < src.data.size ↔ rest ≠ [] := by
    rw [← srcBytes_length]
    constructor
    · intro h e; rw [e, List.drop_eq_nil_iff] at hb1; omega
    · intro h; by_contra h'; exact h (by rw [← hb1]; exact List.drop_eq_nil_of_le (by omega))
  have hlt1 : (UInt64.ofNat (q + 1) < src.size) ↔ rest ≠ [] := by
    rw [srcSize, UInt64.lt_iff_toNat_lt, toNat_ofNat' (by omega), toNat_ofNat' (by omega), hlen]
  by_cases c44 : c = 44
  · subst c44
    cases rest with
    | nil =>
      have hf : ¬ ((UInt8.toUInt64 44 == 44 && decide (UInt64.ofNat (q + 1) < src.size) &&
          src.get (UInt64.ofNat (q + 1)) == 64) = true) := by
        rw [decide_eq_false (fun h => absurd (hlt1.mp h) (by simp))]
        simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      have hf2 : ¬ ((44 : UInt8) = 44 ∧ ([] : List UInt8).head? = some 64) := by simp
      rw [ite_eq_right hf, ite_eq_right hf2, ite_eq_left (eq_lit 44 (K := 44) rfl), ite_eq_left rfl]
      rfl
    | cons x xs =>
      rw [srcGet (by omega) hb1]
      have ht1 : decide (UInt64.ofNat (q + 1) < src.size) = true :=
        decide_eq_true (hlt1.mpr (by simp))
      by_cases x64 : x = 64
      · subst x64
        have hf : (UInt8.toUInt64 44 == 44 && decide (UInt64.ofNat (q + 1) < src.size) &&
            UInt8.toUInt64 64 == 64) = true := by rw [ht1]; decide
        rw [ite_eq_left hf, ite_eq_left (by simp)]
        rfl
      · have hf : ¬ ((UInt8.toUInt64 44 == 44 && decide (UInt64.ofNat (q + 1) < src.size) &&
            x.toUInt64 == 64) = true) := by
          rw [ht1, show (64 : UInt64) = (64 : UInt8).toUInt64 from rfl, lit_beq]
          simpa using x64
        have hf2 : ¬ ((44 : UInt8) = 44 ∧ (x :: xs).head? = some 64) := by simpa using x64
        rw [ite_eq_right hf, ite_eq_right hf2, ite_eq_left (eq_lit 44 (K := 44) rfl),
          ite_eq_left rfl]
        rfl
  have hf : ¬ ((c.toUInt64 == 44 && decide (UInt64.ofNat (q + 1) < src.size) &&
      src.get (UInt64.ofNat (q + 1)) == 64) = true) := by
    rw [Bool.and_assoc, Bool.and_eq_true]
    exact fun h => ne_lit c44 (K := 44) rfl h.1
  rw [ite_eq_right hf, ite_eq_right (show ¬ (c = 44 ∧ rest.head? = some 64) from fun h => c44 h.1),
    ite_eq_right (ne_lit c44 (K := 44) rfl), ite_eq_right c44]
  by_cases c34 : c = 34
  · subst c34; rw [ite_eq_left (eq_lit 34 (K := 34) rfl), ite_eq_left rfl]
  rw [ite_eq_right (ne_lit c34 (K := 34) rfl), ite_eq_right c34]
  by_cases c35 : c = 35
  · subst c35
    rw [ite_eq_left (eq_lit 35 (K := 35) rfl), ite_eq_left rfl]
    cases rest with
    | nil =>
      have hge : UInt64.ofNat (q + 1) ≥ src.size := (ofNat_ge_size hs (by omega)).mpr
        (by have := hlen.not.mpr (by simp); omega)
      rw [ite_eq_left hge]
    | cons x xs =>
      have hge : ¬ (UInt64.ofNat (q + 1) ≥ src.size) := fun h => by
        have := (ofNat_ge_size hs (by omega)).mp h; have := hlen.mpr (by simp); omega
      rw [ite_eq_right hge, srcGet (by omega) hb1]
      dsimp only
      by_cases x40 : x = 40
      · subst x40; rw [ite_eq_left (eq_lit 40 (K := 40) rfl), ite_eq_left rfl]
      rw [ite_eq_right (ne_lit x40 (K := 40) rfl), ite_eq_right x40]
      by_cases x92 : x = 92
      · subst x92; rw [ite_eq_left (eq_lit 92 (K := 92) rfl), ite_eq_left rfl]
      rw [ite_eq_right (ne_lit x92 (K := 92) rfl), ite_eq_right x92]
  rw [ite_eq_right (ne_lit c35 (K := 35) rfl), ite_eq_right c35]
  rw [h1] at hdot
  rw [hdot, dot_ok_eq hK]

/-! ## The ends of a step -/

/-- The end of a step against the reference's step `o`. -/
def StepOk (src : LeanExe.Bytes) (m0 m' : Machine) : Out → Prop
  | .next K' prog' p' => NextOk src m0 m' K' prog' p'
  | .stop r => ReadEnd src m0 m' r

/-- The facts of the initial machine that the bounds of the reading use. -/
structure Start (m0 : Machine) : Prop where
  inv : Inv m0
  free : m0.free = NONE
  top : m0.top.toNat = 1

/-- A step that continues at `p'` with the frames `K'` from the machine `M` at the frames `K`. -/
theorem next_of {src : LeanExe.Bytes} {m0 M m' : Machine} {K K' : List RF} {prog' : List Datum}
    {F' G' : List Nat} {p0 p' : Nat} (hr : ReadRegs m0 M) (hregs : ReadRegs M m')
    (hH' : Holds m' K' prog' F' G') (hmode : m'.mode = READ) (hfl : m'.flags = F_CIN_EOF)
    (hpos : m'.pos.toNat = p') (hp' : p' ≤ src.data.size) (hwf : WF K')
    (hcost : M.top.toNat - 1 + pot K ≤ 8 * p0) (hp : p0 ≤ p')
    (hc : m'.top.toNat + pot K' ≤ M.top.toNat + pot K + 8 * (p' - p0))
    (h1 : 1 ≤ M.top.toNat) : NextOk src m0 m' K' prog' p' :=
  Or.inl ⟨⟨⟨F', G', hH'⟩, hmode, regs_trans hr hregs, hfl, by rw [hpos]; exact hp', hwf,
    by have := hH'.inv.top_pos; rw [hpos]; omega⟩, hpos⟩

/-- A step that ran out of space while it needed `c` slots, with `c` within the potential. -/
theorem space_of {src : LeanExe.Bytes} {m0 M m' : Machine} {K K' : List RF} {prog' : List Datum}
    {p0 p' c : Nat} (h0 : Start m0) (hM : Inv M) (hfree : M.free = NONE) (hcap : M.cap = m0.cap)
    (hsp : Spent m0 m') (hroom : room M < c) (hcost : M.top.toNat - 1 + pot K ≤ 8 * p0)
    (hp : p0 ≤ p') (hp' : p' ≤ src.data.size) (hc : c + pot K' ≤ pot K + 8 * (p' - p0)) :
    NextOk src m0 m' K' prog' p' := by
  refine Or.inr ⟨hsp, ?_⟩
  have := room_start h0.inv hM h0.free hfree h0.top hcap
  unfold readCost
  omega

theorem delOk_of {K : List RF} (hwf : WF K) (ht : topTl K = false) : DelOk K := by
  match K, hwf, ht with
  | [], _, _ => trivial
  | .lst _ :: _, _, _ => trivial
  | .dot _ :: _, _, _ => trivial
  | .vec _ :: _, _, _ => trivial
  | .tl _ _ :: _, _, ht => simp [topTl] at ht
  | .abb _ :: K, hwf, _ =>
    show DelOk K
    exact delOk_of (wf_tail hwf) (wf_top hwf)

theorem FrRep.ne_none {h : Array Slot} {t : Nat} {w : UInt64} {K : List RF} {F : List Nat}
    (hr : FrRep h t w K F) (hK : K ≠ []) : w ≠ NONE := by
  cases hr with
  | nil => exact absurd rfl hK
  | lst ho _ _ _ _ | dot ho _ _ _ _ | tl ho _ _ _ _ | vec ho _ _ _ | abb ho _ _ _ =>
    rw [ho.1]; exact ref_ne_none ho.2.1 ho.lt

/-- A read error that the step finds before any allocation. -/
theorem end_error {src : LeanExe.Bytes} {m0 M : Machine} (hm : Inv M) (hl : M.status = 0)
    (hr : ReadRegs m0 M) (e : ReadError) (q : Nat) :
    ReadEnd src m0 (fail M (S_READ + readEntry e) (UInt64.ofNat q)) (.error (.error e q)) := by
  rw [fail_of_zero hl]
  exact ⟨hm.of_eq rfl rfl rfl rfl rfl rfl, regs_trans hr rfl,
    Or.inr (Or.inl ⟨e, q, rfl, rfl, rfl⟩)⟩

/-- The end of the input inside a frame: the datum is incomplete. -/
theorem step_incomplete {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} (names : Array UInt64) (hs : src.data.size < 2 ^ 32)
    (hH : Holds M K prog F G) (hr : ReadRegs m0 M) (hK : K ≠ []) {q : Nat}
    (hq : src.data.size ≤ q) (hq32 : q < 2 ^ 32) (tl : UInt64) :
    ReadEnd src m0 (readBody names src M (UInt64.ofNat q) tl) (.error (.error .incomplete q)) := by
  have hge : UInt64.ofNat q ≥ src.size := (ofNat_ge_size hs hq32).mpr hq
  have hnb := hH.frames.noBase
  have hkn : M.k ≠ NONE := hH.frames.ne_none hK
  have e : readBody names src M (UInt64.ofNat q) tl =
      fail M (S_READ + readEntry .incomplete) (UInt64.ofNat q) := by
    unfold readBody
    rw [ite_eq_left hge, ite_eq_right (by simpa using hkn)]
    rcases hnb with h | ⟨i, h, hi, hsub⟩
    · exact absurd h hkn
    · rw [ite_eq_right (by rw [h, subAt_ref _ hi]; simpa using hsub)]; rfl
  rw [e]
  exact end_error hH.inv hH.live hr _ q

/-- The context of a step: the machine `M` after the atmosphere, at the token from `q`. -/
structure Ctx (src : LeanExe.Bytes) (m0 M : Machine) (K : List RF) (prog : List Datum)
    (F G : List Nat) (p0 q : Nat) : Prop where
  hs : src.data.size < 2 ^ 32
  start : Start m0
  holds : Holds M K prog F G
  regs : ReadRegs m0 M
  flags : M.flags = F_CIN_EOF
  mode : M.mode = READ
  cap : M.cap = m0.cap
  wf : WF K
  cost : M.top.toNat - 1 + pot K ≤ 8 * p0
  le : p0 ≤ q
  lt : q < src.data.size

theorem Ctx.mut {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) :
    M.flags &&& MUTABLE = 0 := by rw [hc.flags]; decide

theorem Ctx.pos {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (p : UInt64) :
    Ctx src m0 { M with pos := p } K prog F G p0 q :=
  ⟨hc.hs, hc.start, holds_pos hc.holds p, regs_trans hc.regs rfl, hc.flags, hc.mode, hc.cap, hc.wf,
    hc.cost, hc.le, hc.lt⟩

theorem toNat_succ {q k : Nat} (h : q + k < 2 ^ 32) : (UInt64.ofNat (q + k)).toNat = q + k :=
  toNat_ofNat' (by omega)

/-- `(`: a list frame with no element. -/
theorem step_open {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    (tl : UInt64) :
    NextOk src m0 (pushFrameN { M with pos := UInt64.ofNat (q + 1) } R_LIST tl NONE NONE 0)
      (.lst [] :: K) prog (q + 1) := by
  have hH := holds_pos hc.holds (UInt64.ofNat (q + 1))
  have hlt := hc.holds.lt
  by_cases hcap : M.top < M.cap
  · obtain ⟨hinv, htop, hk, hget, hregs, hglob, hfr, hpr, hfo, hau, hsy, hpo, hst, hfr'⟩ :=
      push_gen hH hcap R_LIST tl NONE NONE 0 (by decide) (anchored_none _ _) (anchored_none _ _)
        (anchored_zero _ _)
    have htop' : (pushFrameN { M with pos := UInt64.ofNat (q + 1) } R_LIST tl NONE NONE 0).top.toNat =
        M.top.toNat + 1 := htop
    have hle := hc.le
    refine next_of (M := M) (K := K) (F' := M.top.toNat :: ([] ++ F)) (G' := G) hc.regs
      (regs_trans (show ReadRegs M { M with pos := UInt64.ofNat (q + 1) } from rfl) hregs.readRegs)
      ⟨hinv, by rw [hst]; exact hc.holds.live, by rw [hfr']; exact hc.holds.free, ?_, ?_, ?_,
        by rw [hsy, htop]; exact hglob⟩
      (by rw [hregs.mode]; exact hc.mode) (by rw [hregs.flags]; exact hc.flags)
      (by rw [hpo]; exact toNat_succ (by have := hc.hs; have := hc.lt; omega))
      (by have := hc.lt; omega) (wf_push hc.wf ht) hc.cost (by have := hc.le; omega)
      (by rw [htop']; simp only [pot]; omega) hc.holds.inv.top_pos
    · rw [hk, htop]
      exact .lst (n := tl) ⟨rfl, hc.holds.inv.top_pos, by omega,
          by have := hc.holds.inv.top_lt; have := hc.holds.inv.cap_le; have : M.top.toNat < M.cap.toNat := hcap; omega⟩
        (by rw [hget]) (by rw [hget]) (Or.inl ⟨rfl, by rw [hget], rfl⟩) (by rw [hget]; exact hfr)
    · rw [hfo, hau, htop]; exact hpr
    · rw [List.nil_append]
      exact nodup_fresh hc.holds.nodup fun x hx => (hlt x hx).2
  · have hle := hc.le
    refine space_of (c := 1) hc.start hc.holds.inv hc.holds.free hc.cap
      (push_full hH.inv hH.free hcap hH.live (regs_trans hc.regs rfl) _ _ _ _ _) ?_ hc.cost
      (by omega) (by have := hc.lt; omega) (by simp only [pot]; omega)
    have := (lt_cap_iff hc.holds.inv hc.holds.free).not.mp hcap
    omega

/-- A datum `d` at `w` delivered from `M'`, which follows the step's machine `M` with `extra` more
slots. -/
theorem deliver_next {src : LeanExe.Bytes} {m0 M M' : Machine} {K K2 : List RF}
    {prog : List Datum} {F2 G Fd : List Nat} {w : UInt64} {d : Datum} {p0 p' extra : Nat}
    (h0 : Start m0) (hM : Inv M) (hfreeM : M.free = NONE) (hcapM : M.cap = m0.cap)
    (hrM : ReadRegs m0 M) (hcostM : M.top.toNat - 1 + pot K ≤ 8 * p0)
    (hH : Holds M' K2 prog F2 G) (hfl : Flight M' w d Fd F2 G) (hr : ReadRegs M M')
    (hmode : M'.mode = READ) (hflags : M'.flags = F_CIN_EOF) (hpos : M'.pos.toNat = p')
    (hp' : p' ≤ src.data.size) (hp : p0 ≤ p') (hwf : WF K2) (hdel : DelOk K2)
    (htop : M'.top.toNat = M.top.toNat + extra)
    (hextra : extra + 2 + pot K2 ≤ pot K + 8 * (p' - p0)) :
    NextOk src m0 (deliver M' w) (deliverR K2 prog d).1 (deliverR K2 prog d).2 p' := by
  have hmut : M'.flags &&& MUTABLE = 0 := by rw [hflags]; decide
  have hdp := dcost_pot K2 prog d
  have hcap' : M'.cap = M.cap := regs_cap hr
  rcases deliver_spec (m0 := m0) hH hfl (regs_trans hrM hr) hmut hdel with
    ⟨hc, F', G', hH', htop', hregs⟩ | ⟨hc, hsp⟩
  · exact next_of hrM (regs_trans hr hregs.readRegs) hH' (by rw [hregs.mode]; exact hmode)
      (by rw [hregs.flags]; exact hflags) (by rw [hregs.pos]; exact hpos) hp'
      (deliverR_wf hwf) hcostM hp (by rw [htop', htop]; omega) hM.top_pos
  · refine space_of (c := extra + dcost K2) h0 hM hfreeM hcapM hsp ?_ hcostM hp hp' (by omega)
    have h1 := room_eq hM hfreeM
    have h2 := room_eq hH.inv hH.free
    rw [hcap'] at h2
    omega

/-- The datum of a list frame at slot `i` whose list is `LRep` of the elements `ds`: `()` or its
first pair. -/
theorem lrep_datum {h : Array Slot} {t : Nat} {b c : UInt64} {ds : List Datum} {G : List Nat}
    (hl : LRep h t b c ds G) :
    DatumRep h t (if b == NONE then NILV else b) (Datum.list ds) ∧
      footList h (if b == NONE then NILV else b) (Datum.list ds) = G := by
  rcases hl with ⟨rfl, rfl, rfl⟩ | hpl
  · exact ⟨.nil, rfl⟩
  · obtain ⟨i, ho⟩ := hpl.first
    have hne : (b == NONE) = false := by rw [ho.1]; simp [ref_ne_none ho.2.1 ho.lt]
    rw [hne]
    exact hpl.datum

theorem pl_datum {h : Array Slot} {t : Nat} {b c tw : UInt64} {ds : List Datum} {td : Datum}
    {G : List Nat} (hp : PL h t b c ds tw td G) :
    DatumRep h t (if b == NONE then NILV else b) (Datum.ofList ds td) ∧
      footList h (if b == NONE then NILV else b) (Datum.ofList ds td) = G := by
  obtain ⟨i, ho⟩ := hp.first
  have hne : (b == NONE) = false := by rw [ho.1]; simp [ref_ne_none ho.2.1 ho.lt]
  rw [hne]
  exact hp.datum

theorem FrRep.inv_tl {h : Array Slot} {t : Nat} {w : UInt64} {acc : List Datum} {d : Datum}
    {K : List RF} {F : List Nat} (hr : FrRep h t w (.tl acc d :: K) F) :
    ∃ i n tw Gf F2, Obj t w i ∧ (h[i]!).kind = mkKind K_FRAME R_LIST n ∧ (h[i]!).d = 2 ∧
      PL h t (h[i]!).b (h[i]!).c acc.reverse tw d Gf ∧ FrRep h t (h[i]!).a K F2 ∧
      F = i :: (Gf ++ F2) := by
  cases hr with
  | tl ho hk hd hl hr => exact ⟨_, _, _, _, _, ho, hk, hd, hl, hr, rfl⟩

/-- The machine with the frame below the frame at slot `i` on top, at the offset `p`. -/
def popM (M : Machine) (i : Nat) (p : UInt64) : Machine :=
  { M with k := (M.heap[i]!).a, pos := p }

/-- The frame below a popped list frame, with its list as the datum in flight. -/
theorem pop_holds {M : Machine} {fr : RF} {K2 : List RF} {prog : List Datum} {i : Nat}
    {Gf F2 G : List Nat} (hH : Holds M (fr :: K2) prog (i :: (Gf ++ F2)) G)
    (hrest : FrRep M.heap M.top.toNat (M.heap[i]!).a K2 F2) (p : UInt64) :
    Holds (popM M i p) K2 prog F2 G := by
  refine ⟨hH.inv.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hH.free, hrest, hH.prog, ?_, hH.glob⟩
  refine nodup_tool hH.nodup fun x => ?_
  simp only [List.count_append, List.count_cons]
  omega

theorem pop_flight {M : Machine} {fr : RF} {K2 : List RF} {prog : List Datum} {i : Nat}
    {Gf F2 G : List Nat} {w : UInt64} {d : Datum}
    (hH : Holds M (fr :: K2) prog (i :: (Gf ++ F2)) G) (hd : DatumRep M.heap M.top.toNat w d)
    (hfd : footList M.heap w d = Gf) (p : UInt64) : Flight (popM M i p) w d Gf F2 G := by
  refine ⟨hd, hfd, nodup_tool hH.nodup fun x => ?_⟩
  simp only [List.count_append, List.count_cons]
  omega

/-- `)`: the list of the frame on top delivered, or the error of `)` where no list is open. -/
theorem step_close {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q)
    (hnv : ∀ acc K2, K ≠ .vec acc :: K2) :
    StepOk src m0 (readClose M (UInt64.ofNat q)) (closeR K prog q) := by
  have hH := hc.holds
  have hq1 : UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) := (UInt64.ofNat_add q 1).symm
  have hle := hc.le
  have hlt := hc.lt
  have hs := hc.hs
  cases K with
  | nil =>
    have e : readClose M (UInt64.ofNat q) = fail M (S_READ + readEntry .unexpectedClose)
        (UInt64.ofNat q) := by
      unfold readClose; rw [ite_eq_left (by rw [(holds_k_none hH).1]; rfl)]; rfl
    rw [e]; exact end_error hH.inv hH.live hc.regs _ q
  | cons fr K2 =>
    cases fr with
    | lst acc =>
      obtain ⟨i, n, Gf, F2, ho, hkind, hd0, hl, hrest, hF⟩ := hH.frames.inv_lst
      subst hF
      have e : readClose M (UInt64.ofNat q) = deliver (popM M i (UInt64.ofNat (q + 1)))
          (if (M.heap[i]!).b == NONE then NILV else (M.heap[i]!).b) := by
        unfold readClose
        rw [ho.1, ite_eq_right (by simp [ref_ne_none ho.2.1 ho.lt])]
        simp only [subAt_ref _ ho.lt, fd_ref _ ho.lt, fb_ref _ ho.lt, fa_ref _ ho.lt, hkind,
          subOf_frame _ _ (by decide : R_LIST < 256), hd0, hq1]
        simp [R_LIST]; rfl
      rw [e]
      obtain ⟨hd, hfd⟩ := lrep_datum hl
      show NextOk _ _ _ (deliverR K2 prog (Datum.list acc.reverse)).1
        (deliverR K2 prog (Datum.list acc.reverse)).2 (q + 1)
      exact deliver_next (extra := 0) hc.start hH.inv hH.free hc.cap hc.regs hc.cost
        (pop_holds hH hrest _) (pop_flight hH hd hfd _) rfl hc.mode hc.flags
        (toNat_succ (by omega)) (by omega) (by omega) (wf_tail hc.wf)
        (delOk_of (wf_tail hc.wf) (wf_top hc.wf)) rfl (by simp only [pot]; omega)
    | tl acc dd =>
      obtain ⟨i, n, tw, Gf, F2, ho, hkind, hd2, hpl, hrest, hF⟩ := hH.frames.inv_tl
      subst hF
      have e : readClose M (UInt64.ofNat q) = deliver (popM M i (UInt64.ofNat (q + 1)))
          (if (M.heap[i]!).b == NONE then NILV else (M.heap[i]!).b) := by
        unfold readClose
        rw [ho.1, ite_eq_right (by simp [ref_ne_none ho.2.1 ho.lt])]
        simp only [subAt_ref _ ho.lt, fd_ref _ ho.lt, fb_ref _ ho.lt, fa_ref _ ho.lt, hkind,
          subOf_frame _ _ (by decide : R_LIST < 256), hd2, hq1]
        simp [R_LIST]; rfl
      rw [e]
      obtain ⟨hd, hfd⟩ := pl_datum hpl
      show NextOk _ _ _ (deliverR K2 prog (Datum.ofList acc.reverse dd)).1
        (deliverR K2 prog (Datum.ofList acc.reverse dd)).2 (q + 1)
      exact deliver_next (extra := 0) hc.start hH.inv hH.free hc.cap hc.regs hc.cost
        (pop_holds hH hrest _) (pop_flight hH hd hfd _) rfl hc.mode hc.flags
        (toNat_succ (by omega)) (by omega) (by omega) (wf_tail hc.wf)
        (delOk_of (wf_tail hc.wf) (wf_top hc.wf)) rfl (by simp only [pot]; omega)
    | dot acc =>
      obtain ⟨i, n, Gf, F2, ho, hkind, hd1, hpl, hrest, hF⟩ := hH.frames.inv_dot
      have e : readClose M (UInt64.ofNat q) = fail M (S_READ + readEntry .unexpectedClose)
          (UInt64.ofNat q) := by
        unfold readClose
        rw [ho.1, ite_eq_right (by simp [ref_ne_none ho.2.1 ho.lt])]
        simp only [subAt_ref _ ho.lt, fd_ref _ ho.lt, hkind,
          subOf_frame _ _ (by decide : R_LIST < 256), hd1]
        simp [R_LIST]; rfl
      rw [e]; exact end_error hH.inv hH.live hc.regs _ q
    | abb s =>
      obtain ⟨i, n, F', ho, hkind, -, -, -⟩ := hH.frames.inv_abb
      have e : readClose M (UInt64.ofNat q) = fail M (S_READ + readEntry .unexpectedClose)
          (UInt64.ofNat q) := by
        unfold readClose
        rw [ho.1, ite_eq_right (by simp [ref_ne_none ho.2.1 ho.lt])]
        simp only [subAt_ref _ ho.lt, hkind, subOf_frame _ _ (by decide : R_ABBREV < 256)]
        simp [R_LIST, R_VEC, R_ABBREV]; rfl
      rw [e]; exact end_error hH.inv hH.live hc.regs _ q
    | vec acc => exact absurd rfl (hnv acc K2)

/-- `#(`: a vector frame with no element. -/
theorem step_vec {src : LeanExe.Bytes} {m0 M : Machine} {K : List RF} {prog : List Datum}
    {F G : List Nat} {p0 q : Nat} (hc : Ctx src m0 M K prog F G p0 q) (ht : topTl K = false)
    (hq2 : q + 2 ≤ src.data.size) :
    NextOk src m0 (pushFrame { M with pos := UInt64.ofNat (q + 2) } R_VEC NONE NONE 0)
      (.vec [] :: K) prog (q + 2) := by
  rw [pushFrame_eqN]
  have hH := holds_pos hc.holds (UInt64.ofNat (q + 2))
  have hlt := hc.holds.lt
  have hle := hc.le
  by_cases hcap : M.top < M.cap
  · obtain ⟨hinv, htop, hk, hget, hregs, hglob, hfr, hpr, hfo, hau, hsy, hpo, hst, hfr'⟩ :=
      push_gen hH hcap R_VEC 0 NONE NONE 0 (by decide) (anchored_none _ _) (anchored_none _ _)
        (anchored_zero _ _)
    have htop' : (pushFrameN { M with pos := UInt64.ofNat (q + 2) } R_VEC 0 NONE NONE 0).top.toNat =
        M.top.toNat + 1 := htop
    refine next_of (M := M) (K := K) (F' := M.top.toNat :: ([] ++ F)) (G' := G) hc.regs
      (regs_trans (show ReadRegs M { M with pos := UInt64.ofNat (q + 2) } from rfl) hregs.readRegs)
      ⟨hinv, by rw [hst]; exact hc.holds.live, by rw [hfr']; exact hc.holds.free, ?_, ?_, ?_,
        by rw [hsy, htop]; exact hglob⟩
      (by rw [hregs.mode]; exact hc.mode) (by rw [hregs.flags]; exact hc.flags)
      (by rw [hpo]; exact toNat_succ (by have := hc.hs; omega))
      hq2 (wf_push hc.wf ht) hc.cost (by omega)
      (by rw [htop']; simp only [pot, List.length_nil]; omega) hc.holds.inv.top_pos
    · rw [hk, htop]
      exact .vec ⟨rfl, hc.holds.inv.top_pos, by omega,
          by have := hc.holds.inv.cap_le; have : M.top.toNat < M.cap.toNat := hcap; omega⟩
        (by rw [hget]) (Or.inl ⟨rfl, by rw [hget], rfl⟩) (by rw [hget]; exact hfr)
    · rw [hfo, hau, htop]; exact hpr
    · rw [List.nil_append]
      exact nodup_fresh hc.holds.nodup fun x hx => (hlt x hx).2
  · refine space_of (c := 1) hc.start hc.holds.inv hc.holds.free hc.cap
      (push_full hH.inv hH.free hcap hH.live (regs_trans hc.regs rfl) _ _ _ _ _) ?_ hc.cost
      (by omega) hq2 (by simp only [pot, List.length_nil]; omega)
    have := (lt_cap_iff hc.holds.inv hc.holds.free).not.mp hcap
    omega

/-- A dot after an element of the list on top: the list's state becomes 1. -/
theorem step_dot {src : LeanExe.Bytes} {m0 M : Machine} {a : Datum} {acc : List Datum}
    {K2 : List RF} {prog : List Datum} {F G : List Nat} {p0 q : Nat}
    (hc : Ctx src m0 M (.lst (a :: acc) :: K2) prog F G p0 q) :
    NextOk src m0 (setD { M with pos := UInt64.ofNat (q + 1) } M.k 1) (.dot (a :: acc) :: K2) prog
      (q + 1) := by
  have hH := hc.holds
  have hle := hc.le
  have hlt := hc.lt
  obtain ⟨i, n, Gf, F2, ho, hkind, hd0, hl, hrest, hF⟩ := hH.frames.inv_lst
  subst hF
  have hpl : PL M.heap M.top.toNat (M.heap[i]!).b (M.heap[i]!).c (a :: acc).reverse NILV .nil Gf := by
    rcases hl with ⟨h, _, _⟩ | h
    · simp at h
    · exact h
  have hm := hH.inv
  have hit : i < M.top.toNat := ho.2.2.1
  have hsz : i < M.heap.size := hm.lt_size_readM ho.2.1 hit
  set Y : Slot := ⟨(M.heap[i]!).kind, (M.heap[i]!).a, (M.heap[i]!).b, (M.heap[i]!).c, 1⟩ with hY
  have e : setD { M with pos := UInt64.ofNat (q + 1) } M.k 1 =
      { M with pos := UInt64.ofNat (q + 1), heap := M.heap.set! i Y } := by
    rw [ho.1, setD_eq _ ho.lt]
  rw [e]
  have ev := Evo.write M.heap M.top.toNat (j := i) Y rfl fun _ => by
    rw [hkind]; exact Or.inr (frameKind_byte _ _ (by decide))
  have hko := ev.keepsOther
  have hgi : (M.heap.set! i Y)[i]! = Y := by rw [set_get hsz, ite_eq_left rfl]
  have hnd := List.nodup_cons.mp (List.nodup_append.mp hH.nodup).1
  have hlts := hH.lt
  have hkeep : ∀ x ∈ Gf ++ F2 ++ G, (M.heap.set! i Y)[x]! = M.heap[x]! := by
    intro x hx
    have hxi : x ≠ i := by
      rintro rfl
      rcases List.mem_append.mp hx with hx | hx
      · exact hnd.1 hx
      · exact disj_of_nodup hH.nodup (List.mem_cons_self ..) hx
    rw [set_get hsz, ite_eq_right hxi]
  have hpl' := hpl.tr hko le_rfl fun x hx => hkeep x (by simp [hx])
  have hrest' := hrest.tr hko le_rfl fun x hx => hkeep x (by simp [hx])
  have hprog' := hH.prog.tr hko le_rfl fun x hx => hkeep x (by simp [hx])
  have hinv' := inv_write hm hH.free hit Y rfl
  have hglob' : Glob (M.heap.set! i Y) M.top.toNat M.syms := by
    refine hH.glob.tr le_rfl hko (fun x _ hx => ev.kind x hx) (fun x h1 h2 =>
      absurd h2 (show ¬ x < M.top.toNat by omega)) fun x hu hx => ?_
    rcases ev.changed hx with hx | hx
    · have := hu.2.1; omega
    rw [List.mem_singleton.mp hx]
    exact SlotFixed.write4 (hH.glob.fixed i (hH.glob.used ho.2.1 hit)) hgi rfl (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inr (anchored_none _ _)) fun _ => ev.used
  refine next_of (M := M) (K := .lst (a :: acc) :: K2) (F' := i :: (Gf ++ F2)) (G' := G) hc.regs
    rfl ⟨hinv'.of_eq rfl rfl rfl rfl rfl rfl, hH.live, hH.free, ?_, hprog', hH.nodup, hglob'⟩
    hc.mode hc.flags (toNat_succ (by have := hc.hs; omega)) (by omega)
    (by have := hc.wf; exact fun f hf => this f hf) hc.cost (by omega)
    (by simp only [pot]; omega) hm.top_pos
  rw [ho.1]
  exact .dot (n := n) ⟨rfl, ho.2.1, ho.2.2.1, ho.2.2.2⟩ (by rw [hgi, hkind]) (by rw [hgi])
    (by rw [hgi]; exact hpl') (by rw [hgi]; exact hrest')

end ReadM

end Demos.Scheme.Refinement
