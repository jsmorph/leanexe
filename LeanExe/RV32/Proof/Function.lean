module

public import LeanExe.RV32.Proof.Prologue
public import LeanExe.RV32.Proof.Call
public import LeanExe.RV32.Proof.Simulation

@[expose] public section

/-!
The simulation of a function, after `LeanExe/M7/Proof/Function.lean`.  `fun_sim` runs the prologue
(`run_prologue`), which lowers x2 by the frame's size, the clearing of the named declared locals
(`run_clearing`), the body by `list_sim`, and, from the body's end, from a branch to the function's
label, or from a `return`, the copies of the results into the caller's outgoing area
(`run_copies`) and the epilogue (`run_epilogue`).  `frameOk_of_stack` gives the frame below the
caller's from `StackOk`, and `inv_entry` the relation at the body's start.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit LeanExe.CallGraph

variable {P : Platform} {σ : Nat → UInt32} {code : UInt32 → Option UInt32}

/-! ## The frame after the prologue -/

theorem toNat_sub_frame {x : UInt32} {F : Nat} (h : F ≤ x.toNat) :
    (x - UInt32.ofNat F).toNat = x.toNat - F := by
  have := toNat_lt32 x
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- An offset from a base less the frame's size at or above the frame's size, as an offset from
the base. -/
theorem sub_frame_above {x : UInt32} {F j : Nat} (h : F ≤ x.toNat) (hj : F ≤ j) :
    x - UInt32.ofNat F + UInt32.ofNat j = x + UInt32.ofNat (j - F) := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  rw [UInt32.toNat_add, UInt32.toNat_add, toNat_sub_frame h, UInt32.toNat_ofNat',
    UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- An offset from a base less the frame's size, as an offset from the stack's limit `lim`. -/
theorem sub_frame_below {x lim : UInt32} {F : Nat} (j : Nat) (h : lim.toNat + F ≤ x.toNat) :
    x - UInt32.ofNat F + UInt32.ofNat j = lim + UInt32.ofNat (x.toNat - lim.toNat - F + j) := by
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 x
  have := toNat_lt32 lim
  rw [UInt32.toNat_add, UInt32.toNat_add, toNat_sub_frame (by omega), UInt32.toNat_ofNat',
    UInt32.toNat_ofNat']
  simp only [Nat.reducePow]
  omega

/-- The base after x2 drops by `F` is the base less `F`. -/
theorem base_sub_frame {b F : Nat} {s t : State} (h : t.sp = s.sp - UInt32.ofNat F) :
    t.base b = s.base b - UInt32.ofNat F := by
  unfold State.base
  rw [h]
  apply UInt32.toNat_inj.mp
  have := toNat_lt32 s.sp
  simp only [UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- The frame of `fr` at the base of `s`, `F` bytes below the base of `ms`, from the stack of `ms`
for a call whose parameters lie in its outgoing area and whose stack needs at least the frame and
`divFrame`. -/
theorem frameOk_of_stack {b : Nat} {fr : Frame} {lim : UInt32} {n need : Nat} {ms s : State}
    (hst : StackOk P b lim n need ms) (hn : fr.params ≤ n) (hF8 : fr.size % 8 = 0)
    (hneed : fr.size + divFrame ≤ need) (hsp : s.sp = ms.sp - UInt32.ofNat fr.size) :
    FrameOk P b fr lim s ∧ s.base b = ms.base b - UInt32.ofNat fr.size ∧
      (s.base b).toNat = (ms.base b).toNat - fr.size := by
  obtain ⟨hal, hram, hfit, htop, ⟨hl1, hl2⟩, hbelow, hroom⟩ := hst
  have e := base_sub_frame (b := b) hsp
  have hal0 : (ms.base b).toNat % 4 = 0 := by
    have := congrArg UInt32.toNat hal
    simpa [UInt32.toNat_mod] using this
  simp only [divFrame] at hneed
  have hsub : (s.base b).toNat = (ms.base b).toNat - fr.size := by
    rw [e]; exact toNat_sub_frame (by omega)
  refine ⟨⟨mod4_of_toNat (by rw [hsub]; omega), fun j hj => ?_, by rw [hsub]; omega,
    by rw [hsub]; omega, ⟨hl1, by simp only [divFrame]; rw [hsub]; omega⟩, fun j hj => ?_⟩,
    e, hsub⟩
  · rw [e]
    by_cases hjF : j < fr.size
    · rw [sub_frame_below (lim := lim) j (by omega)]
      exact hbelow _ (by omega)
    · rw [sub_frame_above (by omega) (by omega)]
      exact hram _ (by omega)
  · rw [hsub] at hj
    exact hbelow j (by omega)

theorem load32_zero {m : UInt32 → UInt8} {a : UInt32}
    (h : ∀ k < 4, m (a + UInt32.ofNat k) = 0) :
    load32 m a = 0 := by
  rw [load32_congr (m' := m) (m := fun _ => 0) h]
  simp [load32]

/-- The relation at the body's start: the parameters in the caller's outgoing area, `F` bytes
above the frame's base, and the named declared locals' slots cleared to 0. -/
theorem inv_entry {S : Shared} {callee : Table} {f : Function} {fr : Frame} {vs : List Value}
    {ms s2 : State} (hframe : FrameOk P S.bias fr S.limit s2)
    (hbase : (s2.base S.bias).toNat + fr.size = (ms.base S.bias).toNat)
    (hfp : fr.params = f.params.length) (hp : f.params.length ≤ vs.length)
    (hvt : Typed f.params.reverse (vs.take f.params.length))
    (hargs : ArgsAt S.bias ms (vs.take f.params.length))
    (hkeep : ∀ c : UInt32, (ms.base S.bias).toNat ≤ c.toNat → s2.mem c = ms.mem c)
    (hzero : ∀ i o, fr.params ≤ i → fr.localOff i = some o → ∀ k < 8,
      s2.mem (s2.base S.bias + UInt32.ofNat (o + k)) = 0)
    (hnm : ∀ i ∈ fr.named, ∃ t, (f.params ++ f.locals)[i]? = some t ∧ intType t = true)
    (hge : ∀ i ∈ fr.named, fr.params ≤ i) :
    Inv P { toShared := S, frame := fr, localTypes := f.params ++ f.locals, callee } []
      (f.toLocals (vs.take f.params.length).reverse) s2 := by
  have hfit := hframe.fits
  have hsz := fr.size_eq
  have hlen_args : ((vs.take f.params.length).reverse).length = f.params.length := by
    simp
    omega
  have hargt : Typed f.params (vs.take f.params.length).reverse := by
    have := Typed.reverse hvt
    rwa [List.reverse_reverse] at this
  refine ⟨Nat.zero_le _, fun h v hv => by simp [Function.toLocals] at hv, ?_, ?_, ?_, hframe,
    trivial⟩
  · simp [Function.toLocals]
    try omega
  · intro i v o hv ho
    change fr.localOff i = some o at ho
    simp only [Function.toLocals] at hv
    rcases Frame.localOff_eq ho with ⟨hi, rfl⟩ | ⟨j, hj, hji, rfl⟩
    · rw [List.getElem?_append_left (by omega)] at hv
      have hva := hargs i v hv
      unfold ValAt at hva ⊢
      have e : ∀ x, x + 4 ≤ 8 * fr.params →
          load32 s2.mem (s2.base S.bias + UInt32.ofNat (fr.size + x)) =
            load32 ms.mem (ms.base S.bias + UInt32.ofNat x) := fun x hx => by
        have ea : s2.base S.bias + UInt32.ofNat (fr.size + x) =
            ms.base S.bias + UInt32.ofNat x := by
          apply UInt32.toNat_inj.mp
          have := toNat_lt32 (s2.base S.bias)
          have := toNat_lt32 (ms.base S.bias)
          simp only [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.reducePow]
          omega
        rw [ea]
        exact load32_above hkeep (by rw [toNat_add_ofNat (by omega)]; omega)
          (by rw [toNat_add_ofNat (by omega)]; omega)
      rw [show fr.size + 8 * i + 4 = fr.size + (8 * i + 4) by omega, e (8 * i) (by omega),
        e (8 * i + 4) (by omega)]
      exact hva
    · have hpi := hge i (List.mem_of_getElem? hji)
      rw [List.getElem?_append_right (by omega), hlen_args, List.getElem?_map] at hv
      obtain ⟨t, hnt, hit⟩ := hnm i (List.mem_of_getElem? hji)
      rw [List.getElem?_append_right (by omega)] at hnt
      rw [hnt] at hv
      simp at hv
      subst hv
      have ho' : fr.localOff i = some (8 * (fr.out + j)) := ho
      unfold ValAt
      rw [load32_zero (m := s2.mem) (a := s2.base S.bias + UInt32.ofNat (8 * (fr.out + j)))
          fun k hk => by
            rw [add_ofNat_add]
            exact hzero i _ hpi ho' k (by omega),
        load32_zero (m := s2.mem) (a := s2.base S.bias + UInt32.ofNat (8 * (fr.out + j) + 4))
          fun k hk => by
            rw [add_ofNat_add, show 8 * (fr.out + j) + 4 + k = 8 * (fr.out + j) + (4 + k) by omega]
            exact hzero i _ hpi ho' (4 + k) (by omega)]
      exact slotRel_zero hit
  · intro i v t o hv ht ho
    change fr.localOff i = some o at ho
    simp only [Function.toLocals] at hv
    rcases Frame.localOff_eq ho with ⟨hi, -⟩ | ⟨j, hj, hji, -⟩
    · rw [List.getElem?_append_left (by omega)] at hv
      rw [List.getElem?_append_left (by omega)] at ht
      exact hargt.of_getElem? ht hv
    · have hpi := hge i (List.mem_of_getElem? hji)
      rw [List.getElem?_append_right (by omega), hlen_args, List.getElem?_map] at hv
      obtain ⟨t', hnt, hit⟩ := hnm i (List.mem_of_getElem? hji)
      rw [ht] at hnt
      cases hnt
      rw [List.getElem?_append_right (by omega)] at ht
      rw [ht] at hv
      simp at hv
      subst hv
      exact hasType_zero hit

theorem addSize_le (d : Int) : addSize d ≤ 2 := by
  unfold addSize
  split <;> omega

/-! ## Functions -/

/-- The simulation of a function whose code `genFunction` places at `entry`, a multiple of 4, in a
module that imports nothing, when the functions that it calls simulate at its fuel and the code of
`udivmod64` lies at its shared address. -/
theorem fun_sim {callee : Table} {S : Shared} {entry : UInt32} {m : Module} {k : Nat}
    {f : Function} {is : List Instr} (hm : m.imports = []) (hk : m.funcs[k]? = some f)
    (hcov : coveredList f.body = true) (hg : genFunction callee S entry f = .ok is)
    (hcode : CodeAt code entry is) (hev : entry.toNat % 4 = 0) (hdiv : DivAt code S) {g : Nat}
    {need : Nat → Nat} (hcl : CallsOk P σ code g m callee S need)
    (hneed : NeedOk need ((frameOf (sigOf callee) f).size + divFrame) f.body (need k)) :
    FunSim P σ code m S need g k (entry, f.params, f.results) := by
  refine ⟨by simp [callCost, hm, hk], hev, ?_⟩
  intro α st vs ms hp hvt hpc hra hstk hargs hsr hal
  change f.params.length ≤ vs.length at hp
  change Typed f.params.reverse (vs.take f.params.length) at hvt
  change ms.pc = entry at hpc
  change StackOk P S.bias S.limit (max f.params.length f.results.length) (need k) ms at hstk
  change ArgsAt S.bias ms (vs.take f.params.length) at hargs
  change CallResult P σ code S f.params f.results vs (Wasm.run g m k st vs)
    (costRun g m k st vs {}) ms
  rw [costRun_some (f := f) (by simp [hm]) (by simp [hm, hk])]
  have hal' : S.area.isSome = true → m.memIs64 = false ∧
      AlignedExec g m st (f.toLocals (vs.take f.params.length).reverse) f.body {} := fun h => by
    obtain ⟨h64, ha⟩ := hal h
    simp only [AlignedRun, hm, List.getElem?_nil, List.length_nil, Nat.sub_zero, hk,
      Function.numParams] at ha
    exact ⟨h64, ha.1⟩
  simp only [Wasm.run, hm, List.getElem?_nil, List.length_nil, Nat.sub_zero, hk,
    Function.numParams]
  have hfp : (frameOf (sigOf callee) f).params = f.params.length := rfl
  have hge : ∀ i ∈ (frameOf (sigOf callee) f).named, (frameOf (sigOf callee) f).params ≤ i :=
    fun i hi => frameOf_named_ge hi
  have hcs : clearSize (frameOf (fun _ => none) f) = clearSize (frameOf (sigOf callee) f) := rfl
  obtain ⟨-, hnm, hF, hFm, hlr1, hlr2, oq, clear, body, fin, results, -, -, -, -, hcc, hbody,
    hfin, hrl, hres, his⟩ := gen_function rfl hg
  generalize frameOf (sigOf callee) f = fr at *
  have hsz := fr.size_eq
  have hlrE := fr.lrOff_eq
  have hop : ∀ j, fr.opAt j = 8 * (fr.out + fr.named.length + j) := fun _ => rfl
  have hd : divFrame = 16 := rfl
  -- the stack
  have hB0 := toNat_lt32 (ms.base S.bias)
  have hmax1 := Nat.le_max_left f.params.length f.results.length
  have hmax2 := Nat.le_max_right f.params.length f.results.length
  have hroom0 := hstk.room
  have hfit0 := hstk.fits
  have htop0 := hstk.top
  have hlim0 := hstk.limit
  have hneedk : fr.size + divFrame + callNeed need f.body ≤ need k := by
    rcases hneed with h | h
    · simp only [Nat.reducePow] at h
      omega
    · exact h
  have hF8 : fr.size % 8 = 0 := by rw [hsz, hlrE]; omega
  have hB1n : (ms.base S.bias - UInt32.ofNat fr.size).toNat = (ms.base S.bias).toNat - fr.size :=
    toNat_sub_frame (by omega)
  have hal0 : (ms.base S.bias).toNat % 4 = 0 := by
    have := congrArg UInt32.toNat hstk.aligned
    simpa [UInt32.toNat_mod] using this
  have hal1 : (ms.base S.bias - UInt32.ofNat fr.size) % 4 = 0 :=
    mod4_of_toNat (by rw [hB1n]; omega)
  have hramAll : ∀ j < fr.size + 8 * max f.params.length f.results.length,
      Ram P (ms.base S.bias - UInt32.ofNat fr.size + UInt32.ofNat j) := by
    intro j hj
    by_cases hjF : j < fr.size
    · rw [sub_frame_below (lim := S.limit) j (by omega)]
      exact hstk.below _ (by omega)
    · rw [sub_frame_above (by omega) (by omega)]
      exact hstk.ram _ (by omega)
  have hword : ∀ o, o % 4 = 0 → o + 4 ≤ fr.size + 8 * max f.params.length f.results.length →
      WordOk P (ms.base S.bias - UInt32.ofNat fr.size + UInt32.ofNat o) :=
    fun o h4 hn => wordOk_of_ram hramAll hal1 h4 hn
  -- the pieces of the code
  rw [his] at hcode
  obtain ⟨c4, cE⟩ := CodeAt.append.mp hcode
  obtain ⟨c3, cR⟩ := CodeAt.append.mp c4
  obtain ⟨c2, cB⟩ := CodeAt.append.mp c3
  obtain ⟨cP, cC⟩ := CodeAt.append.mp c2
  rw [prologueCode_length, ← after_eq] at cC
  rw [List.length_append, prologueCode_length, ← after_eq] at cB
  rw [List.length_append, List.length_append, prologueCode_length, ← after_eq,
    ← after_after] at cR
  rw [List.length_append, List.length_append, List.length_append, prologueCode_length, ← after_eq,
    ← after_after, ← after_after] at cE
  -- the prologue
  obtain ⟨u4, r4, p4, sp4, ra4, tr4, rd4, hm4⟩ := run_prologue (P := P) (σ := σ) (b := S.bias)
    (F := fr.size) (lr := fr.lrOff) (lim := S.limit) (oq := oq) hF hlr1 hlr2 cP hev hpc htop0
    (by omega) (hword _ (by omega) (by omega))
  rw [← p4] at cC
  have hu4B : u4.base S.bias = ms.base S.bias - UInt32.ofNat fr.size := base_sub_frame sp4
  -- the clearing
  obtain ⟨s2, r2, p2, k2, hz2, hm2⟩ := run_clearing (P := P) (σ := σ) hcc hge (s := u4)
    (fun j hj => by
      rw [hu4B]
      exact ⟨hword _ (by omega) (by omega), hword _ (by omega) (by omega)⟩) cC
  have hs2sp : s2.sp = ms.sp - UInt32.ofNat fr.size := k2.sp.trans sp4
  obtain ⟨hframe, hs2B, hs2Bn⟩ := frameOk_of_stack hstk (by omega) hF8 (by omega) hs2sp
  have hp2' : s2.pc = after entry (prologueSize fr.size + clear.length) := by
    rw [p2, p4, after_after]
  -- what the prologue and the clearing leave in memory
  have hkeep2 : ∀ c : UInt32, (ms.base S.bias).toNat ≤ c.toNat → s2.mem c = ms.mem c := by
    intro c hc
    have hc32 := toNat_lt32 c
    rw [hm2 c fun j hj => outside_above (by rw [hu4B, hB1n]; omega), hm4]
    apply store32_far
    rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl, UInt32.toNat_sub,
      toNat_add_ofNat (by rw [hB1n]; omega), hB1n]
    simp only [Nat.reducePow]
    omega
  have hkb2 : KeepsBelow S.limit ms s2 := by
    intro c hc
    have hc32 := toNat_lt32 c
    rw [hm2 c fun j hj => outside_below (by rw [hu4B, hB1n]; omega) (by rw [hu4B, hB1n]; omega),
      hm4]
    apply store32_far
    rw [UInt32.lt_iff_toNat_lt, show (4 : UInt32).toNat = 4 from rfl, UInt32.toNat_sub,
      toNat_add_ofNat (by rw [hB1n]; omega), hB1n]
    simp only [Nat.reducePow]
    omega
  have hlrw : load32 s2.mem (ms.base S.bias - UInt32.ofNat fr.size + UInt32.ofNat fr.lrOff) =
      ms.ra := by
    rw [load32_congr (m' := s2.mem) (m := u4.mem)
      (a := ms.base S.bias - UInt32.ofNat fr.size + UInt32.ofNat fr.lrOff) fun j hj => by
        rw [add_ofNat_add]
        exact hm2 _ fun j' hj' => by
          rw [hu4B]
          exact outside_of_disjoint (by omega) (by omega) (by omega) (by omega : j < 8)]
    rw [hm4, load32_store32]
  -- the relation at the body's start
  have hinv := inv_entry (S := S) (callee := callee) (f := f) hframe (by rw [hs2Bn]; omega) hfp
    hp hvt hargs hkeep2 (fun i o hi ho j hj => by
      rcases Frame.localOff_eq ho with ⟨hip, -⟩ | ⟨j', hj', -, rfl⟩
      · omega
      · rw [show s2.base S.bias = u4.base S.bias from base_eq k2.sp]
        apply hz2 i _ hi ho
        rw [toNat_sub_offsets _ (by omega) (by omega)]
        omega) hnm hge
  let E : Env :=
    { toShared := S, frame := fr, localTypes := f.params ++ f.locals, callee := callee }
  -- the body
  have hctl0 : CtlOk [(⟨after (after entry (prologueSize fr.size + clear.length))
      (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩ : Ctl)] :=
    ⟨List.cons_ne_nil _ _, fun t ht => by
      rw [List.mem_singleton] at ht
      subst ht
      exact Nat.le_refl _, fun t ht => by
      rw [List.mem_singleton] at ht
      subst ht
      exact after_mod4 (after_mod4 hev _) _⟩
  have ho := list_sim (P := P) (σ := σ) (code := code) g E
    [⟨after (after entry (prologueSize fr.size + clear.length))
      (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩] []
    _ f.body body fin hcov hbody cB (after_mod4 hev _) hdiv (Nat.le_refl _) hctl0 m st
    (f.toLocals (vs.take f.params.length).reverse) s2 hinv (hsr.congr hkb2) hp2' hal' need
    (callNeed need f.body) hcl (fun j hj => le_callNeed hj)
    (by show callNeed need f.body ≤ (s2.base S.bias).toNat - S.limit.toNat; rw [hs2Bn]; omega)
  simp only [List.map_cons, List.map_nil, Ctl.arity_mk, List.length_reverse] at ho
  have hbl : body.length = (listSize (sigOf callee) [f.results.length] 0 f.body).1 := by
    have hb := (genList_size _ _ _ _ _ _ hcov hbody).1
    simpa only [List.map_cons, List.map_nil, Ctl.arity, List.length_reverse, List.length_nil]
      using hb
  -- the copies of the results, the epilogue, and the return, from the body's end, from a branch to
  -- the function's label, or from a return
  have finish : ∀ (cb : Nat) (st' : Store α) (vals : List Value) (ms' : State),
      Steps P σ code cb s2 ms' →
      cb ≤ costExec g m st (f.toLocals (vs.take f.params.length).reverse) [f.results.length]
        f.body {} →
      ms'.pc = after (after entry (prologueSize fr.size + clear.length)) body.length →
      ms'.sp = s2.sp → ms'.trace = s2.trace → ms'.reads = s2.reads →
      BodyKeeps fr (s2.base S.bias) s2 ms' →
      Kept S.bias fr ⟨after (after entry (prologueSize fr.size + clear.length))
          (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩
        vals ms' →
      StoreOk P S st' ms' →
      CallResult P σ code S f.params f.results vs
        (.Success (vals.take f.results.length ++ vs.drop f.params.length) st')
        (frameCost f + costExec g m st (f.toLocals (vs.take f.params.length).reverse)
          [f.results.length] f.body {}) ms := by
    intro cb st' vals ms' hr' hcb hp' hsp' htr' hrd' hk' hkt hsr'
    have hl' : f.results.length ≤ vals.length := by
      have := hkt.len
      simpa only [Ctl.arity, List.length_reverse] using this
    have hms'B : ms'.base S.bias = ms.base S.bias - UInt32.ofNat fr.size := by
      rw [base_eq hsp', hs2B]
    have hms'Bn : (ms'.base S.bias).toNat = (ms.base S.bias).toNat - fr.size := by
      rw [hms'B, hB1n]
    -- the copies of the results
    have cR' := cR
    rw [← hp'] at cR'
    obtain ⟨t, rt, pt, kt, hwt, hmt⟩ := run_copies (P := P) (σ := σ) (s := ms')
      (src := fun j => fr.opAt j) (dst := fun j => fr.size + 8 * j) (fun j hj => (hres j hj).2)
      (fun j hj => by
        have := (hres j hj).1
        have := hop j
        rw [hms'B]
        exact ⟨hword _ (by omega) (by omega), hword _ (by omega) (by omega),
          hword _ (by omega) (by omega), hword _ (by omega) (by omega)⟩)
      (fun i hi j hj => by have := (hres i hi).1; have := hop i; omega)
      (fun i hi j hj hij => by omega)
      (fun i hi => by have := (hres i hi).1; have := hop i; omega) cR'
    have htsp : t.sp = ms.sp - UInt32.ofNat fr.size := kt.sp.trans (hsp'.trans hs2sp)
    have htB : t.base S.bias = ms.base S.bias - UInt32.ofNat fr.size := by
      rw [base_eq kt.sp, hms'B]
    -- the epilogue
    have cE' := cE
    rw [length_copies fun j hj => (hres j hj).2] at cE'
    have htpc : t.pc = after (after (after entry (prologueSize fr.size + clear.length))
        body.length) (4 * results.length) := by
      rw [pt, hp', after_eq (n := 4 * results.length)]
      congr 2
      omega
    have hcE : CodeAt code t.pc (epilogueCode S.bias fr.size fr.lrOff) := by
      rw [htpc]
      exact cE'
    have hlrT : load32 t.mem (t.base S.bias + UInt32.ofNat fr.lrOff) = ms.ra := by
      have hkl : load32 ms'.mem (s2.base S.bias + UInt32.ofNat fr.lrOff) =
          load32 s2.mem (s2.base S.bias + UInt32.ofNat fr.lrOff) := hk'.ra
      rw [hs2B] at hkl
      rw [htB, load32_congr (m' := t.mem) (m := ms'.mem)
        (a := ms.base S.bias - UInt32.ofNat fr.size + UInt32.ofNat fr.lrOff) fun j hj => by
          rw [add_ofNat_add]
          exact hmt _ fun i hi => by
            rw [hms'B]
            exact outside_of_disjoint (by omega) (by omega) (by omega) (by omega : j < 8)]
      rw [hkl, hlrw]
    obtain ⟨t3, rt3, pt3, spt3, rat3, mt3, trt3, rdt3⟩ := run_epilogue (P := P) (σ := σ)
      (s := t) (by omega) hlr1 hlr2 hcE rfl
      (by rw [htB]; exact hword _ (by omega) (by omega)) (by rw [hlrT]; exact hra)
    rw [hlrT] at pt3 rat3
    rw [htsp, UInt32.sub_add_cancel] at spt3
    have ht3B : t3.base S.bias = ms.base S.bias := base_eq spt3
    have htake : (vals.take f.results.length).length = f.results.length := by
      rw [List.length_take, Nat.min_eq_left hl']
    have hvals : (vals.take f.results.length ++ vs.drop f.params.length).take
        f.results.length = vals.take f.results.length :=
      List.take_left' htake
    refine ⟨t3, (r4.trans (r2.trans (hr'.trans (rt.trans rt3)))).mono ?_, pt3, spt3, rat3, ?_, ?_,
      fun a ha => ?_, by rw [List.length_append, htake, List.length_drop],
      List.drop_left' htake, ?_, ?_, hsr'.congr fun c hc => ?_⟩
    · rw [hcc.length, hrl]
      have := addSize_le (-((fr.size + divFrame : Nat) : Int))
      have := addSize_le (-(fr.size : Int))
      have := addSize_le (fr.size : Int)
      simp only [frameCost, prologueSize, prologueMax, epilogueMax, hcs]
      omega
    · rw [trt3, kt.trace, htr', k2.trace, tr4]
    · rw [rdt3, kt.reads, hrd', k2.reads, rd4]
    · have ha32 := toNat_lt32 a
      rw [mt3, hmt a fun i hi => outside_above (by rw [hms'Bn]; omega),
        hk'.above a (by rw [hs2Bn]; omega), hkeep2 a (by omega)]
    · rw [hvals]
      intro i v hv
      have hi : i < f.results.length := by
        have := getElem?_reverse_lt hv
        simp at this
        omega
      have hv0 := hkt.valAt (i := i) (v := v) (by
        simpa only [Ctl.arity, List.length_reverse] using hv)
      rw [Nat.zero_add] at hv0
      have e : slotWords S.bias t (fr.size + 8 * i) = slotWords S.bias ms' (fr.opAt i) :=
        hwt i (by omega)
      unfold slotWords at e
      rw [Prod.mk.injEq] at e
      unfold ValAt at hv0 ⊢
      have ha1 : t3.base S.bias + UInt32.ofNat (8 * i) =
          t.base S.bias + UInt32.ofNat (fr.size + 8 * i) := by
        rw [ht3B, htB, sub_frame_above (by omega) (by omega),
          show fr.size + 8 * i - fr.size = 8 * i by omega]
      have ha2 : t3.base S.bias + UInt32.ofNat (8 * i + 4) =
          t.base S.bias + UInt32.ofNat (fr.size + 8 * i + 4) := by
        rw [ht3B, htB, sub_frame_above (by omega) (by omega),
          show fr.size + 8 * i + 4 - fr.size = 8 * i + 4 by omega]
      rw [mt3, ha1, ha2, e.1, e.2]
      exact hv0
    · rw [hvals]
      have := hkt.types
      simpa only [Ctl.arity, List.length_reverse] using this
    · have hc32 := toNat_lt32 c
      rw [mt3, hmt c fun i hi => outside_below (by rw [hms'Bn]; omega)
        (by rw [hms'Bn]; omega)]
  generalize Wasm.exec g m st (f.toLocals (vs.take f.params.length).reverse) f.body = res at ho ⊢
  cases res with
  | Fallthrough st' sl' =>
      obtain ⟨σ', hf', ms', hr', hp', hsp', htr', hrd', hk', -, hinv', hsr'⟩ := ho
      have e := hfin σ' hf'
      subst e
      exact finish _ st' sl'.values ms' hr' (Nat.le_refl _) hp' hsp' htr' hrd' hk'
        (Kept.of_inv hinv' rfl rfl) hsr'
  | Break k st' sl' =>
      cases k with
      | zero =>
          obtain ⟨t, ht, ms', hr', hp', hsp', htr', hrd', hk', -, -, hkt, hsr'⟩ := ho
          have ht0 : t = ⟨after (after entry (prologueSize fr.size + clear.length))
              (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩ := by
            simpa using ht.symm
          subst ht0
          exact finish _ st' sl'.values ms' hr' (Nat.le_refl _) (by rw [hp', hbl]) hsp' htr' hrd'
            hk' hkt hsr'
      | succ k => trivial
  | Return st' vals =>
      obtain ⟨t, ht, ms', hr', hp', hsp', htr', hrd', hk', hkt, hsr'⟩ := ho
      have ht0 : t = ⟨after (after entry (prologueSize fr.size + clear.length))
          (listSize (sigOf callee) [f.results.length] 0 f.body).1, f.results.reverse, 0⟩ := by
        simpa using ht.symm
      subst ht0
      exact finish _ st' vals ms' hr' (Nat.le_refl _) (by rw [hp', hbl]) hsp' htr' hrd' hk' hkt
        hsr'
  | Trap _ _ => trivial
  | Invalid _ => trivial
  | OutOfFuel => trivial
  | ReturnCall _ _ _ => exact ho.elim
  | Throwing _ _ _ _ => exact ho.elim

end LeanExe.RV32
