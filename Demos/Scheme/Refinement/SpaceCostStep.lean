module

public import Demos.Scheme.Refinement.SpaceCostRep

@[expose] public section

/-! The cost of a rule against the space before and after it (part G8).

`stepCost_le_space` bounds the slots that the machine may allocate for the rule of a configuration
`c` that the evaluator covers and that a machine represents, `stepCost familyCost c`, by
`8 * (space c + space c') + t + 8`, where `c'` is the configuration after the rule in the console's
semantics and `t` the number of bytes that the rule writes.  The arguments of a call count in
`cfgSize c`.  The list that `apply`, `reverse`, and `list->vector` copy is an argument, and a
proper list that `c` reaches has no more elements than `c` has reached locations
(`SpaceCost.elems_length_le`).  The lists that `append` copies are fresh pairs that `c'` reaches.
The strings family's share is the size of a fresh string, vector, or symbol that `c'` holds, the
length of a symbol that `c` holds, the length of a proper list that `c` reaches, or the length of a
string or a vector that `c` reaches.  The ports family's share is the text that the rule writes.
`callBase_le_space` bounds the part of `stepCost` that every call has.

The strings and the vectors whose lengths the bound counts have distinct element locations in the
store (`SeqWF`), which a machine that represents `c` gives (`seqWF_of_rep`).  `stepCost_le_space_wf`
states the bound under `SeqWF` alone. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics (Sym Val Proc Frame State Loc Config Prim Fault RunError primVal)
open SpaceCost

namespace SpaceCost

/-! ## The arguments of a call -/

theorem arg_seq_le {f v : Val} {args : List Val} {k : List Frame} {s : State}
    (hwf : SeqWF (.apply f args k s)) (hv : v ∈ args) {tag : Loc} {ls : List Loc} {m : Bool}
    (he : v = .str tag ls m ∨ v = .vec tag ls m) :
    ls.length ≤ (rlocs (.apply f args k s)).length := by
  obtain ⟨hn, hlt⟩ := (hwf f args k s rfl v hv).1 tag ls m he
  refine length_le_rlocs rfl hn fun l hl => ⟨hlt l hl, arg_rloc hv l ?_⟩
  rcases he with rfl | rfl <;> simp [valLocs, hl]

/-- A vector in the car of an argument of a call has no more elements than the call has reached
locations. -/
theorem car_vec_le {f : Val} {args : List Val} {k : List Frame} {s : State}
    (hwf : SeqWF (.apply f args k s)) {la ld : Loc} {m : Bool} (hv : .pair la ld m ∈ args)
    {tag : Loc} {ls : List Loc} {m' : Bool} (he : s.read la = .vec tag ls m') :
    ls.length ≤ (rlocs (.apply f args k s)).length := by
  obtain ⟨hn, hin⟩ := (hwf f args k s rfl _ hv).2 la ld m rfl tag ls m' (.inr he)
  have hr : RLoc (.apply f args k s) la := arg_rloc hv la (by simp [valLocs])
  exact length_le_rlocs rfl hn fun l hl =>
    ⟨hin l hl, .step hr rfl (by rw [he]; simp [valLocs, hl])⟩

theorem elemCount_le {f v : Val} {args : List Val} {k : List Frame} {s : State} (hv : v ∈ args) :
    elemCount s v ≤ (rlocs (.apply f args k s)).length := by
  unfold elemCount
  cases h : s.elems? v with
  | none => simp
  | some xs => simpa using elems_length_le rfl (arg_rloc hv) h

theorem mapM_elems_isSome (s : State) : ∀ (vs : List Val),
    (vs.all fun v => (s.elems? v).isSome) = true → ∃ xss, vs.mapM s.elems? = some xss
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨xss, hxss⟩ := mapM_elems_isSome s vs h.2
    exact ⟨xs :: xss, by simp [List.mapM_cons, hxs, hxss]⟩

theorem mapM_elems_sum (s : State) : ∀ (vs : List Val) (xss : List (List Val)),
    vs.mapM s.elems? = some xss →
      (vs.map fun v => ((s.elems? v).map List.length).getD 0).sum = xss.flatten.length
  | [], xss, h => by
    simp only [List.mapM_nil] at h
    cases h
    simp
  | v :: vs, xss, h => by
    cases h1 : s.elems? v with
    | none => simp [h1] at h
    | some xs =>
      cases h2 : vs.mapM s.elems? with
      | none => simp [h1, h2] at h
      | some yss =>
        simp only [List.mapM_cons, h1, h2] at h
        cases h
        simp [h1, mapM_elems_sum s vs yss h2]


/-! ## Fresh objects after the rule -/

theorem newString_eq (s : State) (cs : List UInt8) (m : Bool) :
    Demos.Scheme.Semantics.Strings.newString s cs m =
      (.str s.store.length (List.range' (s.store.length + 1) cs.length) m,
        ⟨s.store ++ [.unspecified] ++ cs.map Val.char, s.globals⟩) := by
  simp [Demos.Scheme.Semantics.Strings.newString, State.alloc, allocAll_eq]

/-- A return of a string or a vector on the locations from `b` on, the first its identity, has
at least as many reached locations. -/
theorem fresh_seq_le {k : List Frame} {s : State} {b n : Nat} {v : Val}
    (hv : ∀ l ∈ List.range' b (n + 1), l ∈ valLocs v) (hlt : b + n + 1 ≤ s.store.length) :
    n + 1 ≤ (rlocs (.ret v k s)).length := by
  have h := ret_fresh_le (k := k) (s := s) hv List.nodup_range' fun l hl => by
    exact Nat.lt_of_lt_of_le (List.mem_range'_1.mp hl).2 (by omega)
  simpa using h

theorem newString_le (s : State) (cs : List UInt8) (m : Bool) (k : List Frame) :
    cs.length + 1 ≤ (rlocs (.ret (Demos.Scheme.Semantics.Strings.newString s cs m).1 k
      (Demos.Scheme.Semantics.Strings.newString s cs m).2)).length := by
  rw [newString_eq]
  refine fresh_seq_le (b := s.store.length) (fun l hl => ?_)
    (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega)
  rw [List.range'_succ] at hl
  simpa [valLocs] using hl

theorem listTail_le (s : State) (vs : List Val) (t : Val) (k : List Frame) :
    2 * vs.length ≤ (rlocs (.ret (s.listTail vs t).1 k (s.listTail vs t).2)).length := by
  obtain ⟨-, hlen, hr⟩ := listTail_fresh vs s t
  have h := length_le_rlocs (c := .ret (s.listTail vs t).1 k (s.listTail vs t).2) rfl
    (L := List.range' s.store.length (2 * vs.length)) List.nodup_range' fun l hl => by
      have := List.mem_range'_1.mp hl
      have h1 : s.store.length ≤ l := this.1
      have h2 : l < (s.listTail vs t).2.store.length := Nat.lt_of_lt_of_le this.2 (by omega)
      exact ⟨h2, (hr l h1 h2).rloc rfl ret_rloc⟩
  simpa using h

/-! ## The strings family -/

theorem stepIO_strings (tag : Loc) (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val)
    (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World) :
    (stepIO (.apply (.proc tag (.prim (.strings op))) args k s) w).1 =
      if op.arity.accepts args.length then
        Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum op args k s
      else .fault (.error .arity) := rfl


theorem strSlots_le (n : Nat) : strSlots n ≤ n + 1 := by unfold strSlots; omega

theorem vecSlots_le (n : Nat) : vecSlots n ≤ n + 1 := by unfold vecSlots; omega

/-- The strings family's share of a rule's cost: at most twice the reached locations, the
spellings, the space after the rule, and 1. -/
theorem strShare_le (tag : Loc) (op : Demos.Scheme.Semantics.Strings.Op) (args : List Val)
    (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World)
    (hwf : SeqWF (.apply (.proc tag (.prim (.strings op))) args k s)) :
    strShare op args s ≤
      2 * (rlocs (.apply (.proc tag (.prim (.strings op))) args k s)).length +
        symSum (.apply (.proc tag (.prim (.strings op))) args k s) +
        space (stepIO (.apply (.proc tag (.prim (.strings op))) args k s) w).1 + 1 := by
  unfold strShare
  split
  · -- `symbol->string`: the symbol's spelling
    rename_i x
    have := sym_le_symSum (arg_mem_allVals (f := .proc tag (.prim (.strings .symbolToString)))
      (k := k) (s := s) (List.mem_singleton_self (Val.sym x)))
    have := strSlots_le x.length
    omega
  · -- `string->symbol`: the fresh symbol
    rename_i v
    cases v
    case str tag' ls m =>
      rw [stepIO_strings]
      have e : Demos.Scheme.Semantics.Strings.apply Demos.Scheme.Semantics.Numeric.fixnum
          .stringToSymbol [.str tag' ls m] k s =
          .ret (.sym (Demos.Scheme.Semantics.Strings.chars s ls)) k s := rfl
      simp only [Demos.Scheme.Semantics.Strings.Op.arity,
        Demos.Scheme.Semantics.Numeric.Arity.accepts, List.length_singleton, beq_self_eq_true,
        ite_true, e]
      have h1 := sym_le_symSum
        (ret_mem_allVals (v := .sym (Demos.Scheme.Semantics.Strings.chars s ls)) (k := k) (s := s))
      have h2 := space_ge (.ret (.sym (Demos.Scheme.Semantics.Strings.chars s ls)) k s)
      have h3 := strSlots_le ls.length
      have h4 : (Demos.Scheme.Semantics.Strings.chars s ls).length = ls.length := by
        simp [Demos.Scheme.Semantics.Strings.chars]
      simp only [strLength]
      omega
    all_goals (simp only [strLength, strSlots]; omega)
  · -- `list->string`: a proper list that the call reaches
    rename_i v
    have := elemCount_le (f := .proc tag (.prim (.strings .listToString))) (k := k) (s := s)
      (List.mem_singleton_self v)
    have := strSlots_le (elemCount s v)
    omega
  · -- `string->list`: a string that the call holds
    rename_i v
    cases v
    case str tag' ls m =>
      have := arg_seq_le hwf (List.mem_singleton_self _) (.inl rfl)
      simp only [strLength]
      omega
    all_goals (simp only [strLength]; omega)
  · -- `make-string` with the length alone: the fresh string
    rename_i n
    by_cases hn : n < 0
    · rw [Int.toNat_of_nonpos (by omega)]
      simp only [strSlots]
      omega
    · have hn' : 0 ≤ n := by omega
      have e : (stepIO (.apply (.proc tag (.prim (.strings .makeString))) [.int n] k s) w).1 =
          .ret (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat 32) true).1 k
            (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat 32) true).2 := by
        rw [stepIO_strings]
        simp [Demos.Scheme.Semantics.Strings.Op.arity,
          Demos.Scheme.Semantics.Numeric.Arity.accepts, Demos.Scheme.Semantics.Strings.apply,
          Demos.Scheme.Semantics.Strings.simple, hn']
      rw [e]
      have h1 := newString_le s (List.replicate n.toNat 32) true k
      have h2 := space_ge (.ret (Demos.Scheme.Semantics.Strings.newString s
        (List.replicate n.toNat 32) true).1 k
        (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat 32) true).2)
      have h3 := strSlots_le n.toNat
      simp only [List.length_replicate] at h1
      omega
  · -- `make-string` with a fill: the fresh string
    rename_i n ch
    by_cases hn : n < 0
    · rw [Int.toNat_of_nonpos (by omega)]
      simp only [strSlots]
      omega
    · have hn' : 0 ≤ n := by omega
      have e : (stepIO (.apply (.proc tag (.prim (.strings .makeString))) [.int n, .char ch] k s)
          w).1 =
          .ret (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat ch) true).1 k
            (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat ch) true).2 := by
        rw [stepIO_strings]
        simp [Demos.Scheme.Semantics.Strings.Op.arity,
          Demos.Scheme.Semantics.Numeric.Arity.accepts, Demos.Scheme.Semantics.Strings.apply,
          Demos.Scheme.Semantics.Strings.simple, hn']
      rw [e]
      have h1 := newString_le s (List.replicate n.toNat ch) true k
      have h2 := space_ge (.ret (Demos.Scheme.Semantics.Strings.newString s
        (List.replicate n.toNat ch) true).1 k
        (Demos.Scheme.Semantics.Strings.newString s (List.replicate n.toNat ch) true).2)
      have h3 := strSlots_le n.toNat
      simp only [List.length_replicate] at h1
      omega
  · -- `substring`: a string that the call holds
    rename_i v rest
    cases v
    case str tag' ls m =>
      have := arg_seq_le hwf List.mem_cons_self (.inl rfl)
      have := strSlots_le ls.length
      simp only [strLength]
      omega
    all_goals (simp only [strLength, strSlots]; omega)
  · -- `string-append`: the fresh string
    cases h : args.mapM (Demos.Scheme.Semantics.Strings.strOf s) with
    | none => simp
    | some css =>
      have e : (stepIO (.apply (.proc tag (.prim (.strings .stringAppend))) args k s) w).1 =
          .ret (Demos.Scheme.Semantics.Strings.newString s css.flatten true).1 k
            (Demos.Scheme.Semantics.Strings.newString s css.flatten true).2 := by
        rw [stepIO_strings]
        simp [Demos.Scheme.Semantics.Strings.Op.arity, Demos.Scheme.Semantics.Numeric.Arity.accepts,
          Demos.Scheme.Semantics.Strings.apply, Demos.Scheme.Semantics.Strings.simple, h]
      simp only [Option.map_some, Option.getD_some]
      rw [e]
      have h1 := newString_le s css.flatten true k
      have h2 := space_ge (.ret (Demos.Scheme.Semantics.Strings.newString s css.flatten true).1 k
        (Demos.Scheme.Semantics.Strings.newString s css.flatten true).2)
      have h3 := strSlots_le css.flatten.length
      omega
  · -- `make-vector`: the fresh vector
    rename_i n
    by_cases hn : n < 0
    · rw [Int.toNat_of_nonpos (by omega)]
      simp only [vecSlots]
      omega
    · have hn' : 0 ≤ n := by omega
      have e : (stepIO (.apply (.proc tag (.prim (.strings .makeVector))) [.int n] k s) w).1 =
          .ret (.vec s.store.length (List.range' (s.store.length + 1) n.toNat) true) k
            ⟨s.store ++ [.unspecified] ++ List.replicate n.toNat .unspecified, s.globals⟩ := by
        rw [stepIO_strings]
        simp [Demos.Scheme.Semantics.Strings.Op.arity, Demos.Scheme.Semantics.Numeric.Arity.accepts,
          Demos.Scheme.Semantics.Strings.apply, Demos.Scheme.Semantics.Strings.simple, hn',
          State.alloc, allocAll_eq]
      rw [e]
      have h1 := fresh_seq_le (k := k)
        (s := ⟨s.store ++ [.unspecified] ++ List.replicate n.toNat .unspecified, s.globals⟩)
        (v := .vec s.store.length (List.range' (s.store.length + 1) n.toNat) true)
        (b := s.store.length) (n := n.toNat)
        (fun l hl => by rw [List.range'_succ] at hl; simpa [valLocs] using hl)
        (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
            omega)
      have h2 := space_ge
        (.ret (.vec s.store.length (List.range' (s.store.length + 1) n.toNat) true) k
          ⟨s.store ++ [.unspecified] ++ List.replicate n.toNat .unspecified, s.globals⟩)
      have h3 := vecSlots_le n.toNat
      omega
  · -- `vector->list`: a vector that the call holds
    rename_i v
    cases v
    case vec tag' ls m =>
      have := arg_seq_le hwf (List.mem_singleton_self _) (.inr rfl)
      simp only [vecLength]
      omega
    all_goals (simp only [vecLength]; omega)
  · -- `equalNext`: a vector that the call reaches
    rename_i wl
    cases wl
    case pair la ld m =>
      cases hv : s.read la
      case vec tag' ls m' =>
        have := car_vec_le hwf (List.mem_singleton_self _) hv
        simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]
        omega
      all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]; omega)
    all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, vecLength]; omega)
  · -- `memberNext`: a vector that the call reaches
    rename_i x p wl
    cases wl
    case pair la ld m =>
      cases hv : s.read la
      case vec tag' ls m' =>
        have := car_vec_le hwf (la := la) (ld := ld) (m := m) (by simp) hv
        simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]
        omega
      all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]; omega)
    all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, vecLength]; omega)
  · -- `assocNext`: a vector that the call reaches
    rename_i x p wl
    cases wl
    case pair la ld m =>
      cases hv : s.read la
      case vec tag' ls m' =>
        have := car_vec_le hwf (la := la) (ld := ld) (m := m) (by simp) hv
        simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]
        omega
      all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, hv, vecLength]; omega)
    all_goals (simp only [Demos.Scheme.Semantics.Strings.carVal, vecLength]; omega)
  · omega

/-! ## The ports family -/

/-- The ports family's share of a rule's cost is the number of bytes that the rule writes. -/
theorem portsCost_le (tag : Loc) (op : Demos.Scheme.Semantics.Ports.Op) (args : List Val)
    (k : List Frame) (s : State) (w : Demos.Scheme.Semantics.Ports.World) :
    portsCost (.ports op) args s ≤
      (stepIO (.apply (.proc tag (.prim (.ports op))) args k s) w).2.out.length - w.out.length := by
  cases op
  case write =>
    rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩
    · exact Nat.zero_le _
    · have e : stepIO (.apply (.proc tag (.prim (.ports .write))) [v] k s) w =
          match Demos.Scheme.Semantics.Console.print false s v with
          | some t => (.ret .unspecified k s, { w with out := w.out ++ t })
          | none => (.apply (primVal (.ports .write)) [v] k s, w) := rfl
      rw [e]
      cases h : Demos.Scheme.Semantics.Console.print false s v with
      | none => simp [portsCost, h]
      | some t => simp [portsCost, h]
    · exact Nat.zero_le _
  case display =>
    rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩
    · exact Nat.zero_le _
    · have e : stepIO (.apply (.proc tag (.prim (.ports .display))) [v] k s) w =
          match Demos.Scheme.Semantics.Console.print true s v with
          | some t => (.ret .unspecified k s, { w with out := w.out ++ t })
          | none => (.apply (primVal (.ports .display)) [v] k s, w) := rfl
      rw [e]
      cases h : Demos.Scheme.Semantics.Console.print true s v with
      | none => simp [portsCost, h]
      | some t => simp [portsCost, h]
    · exact Nat.zero_le _
  all_goals exact Nat.zero_le _

/-! ## The procedures that copy lists -/

/-- The copies of `apply`, `append`, `reverse`, and `list->vector`: at most four times the reached
locations and twice the space after the rule. -/
theorem copy_le (tag : Loc) (p : Prim) (args : List Val) (k : List Frame) (s : State)
    (w : Demos.Scheme.Semantics.Ports.World) :
    4 * copyLen s p args ≤ 4 * (rlocs (.apply (.proc tag (.prim p)) args k s)).length +
      2 * space (stepIO (.apply (.proc tag (.prim p)) args k s) w).1 := by
  unfold copyLen
  split
  · rename_i a l
    have := elemCount_le (f := .proc tag (.prim .apply)) (k := k) (s := s)
      (List.mem_cons_of_mem a (List.mem_singleton_self l))
    omega
  · rename_i l
    have := elemCount_le (f := .proc tag (.prim .reverse)) (k := k) (s := s)
      (List.mem_singleton_self l)
    omega
  · rename_i l
    have := elemCount_le (f := .proc tag (.prim .listToVector)) (k := k) (s := s)
      (List.mem_singleton_self l)
    omega
  · split
    · rename_i hall
      have e0 : (stepIO (.apply (.proc tag (.prim .append)) args k s) w).1 =
          (match Demos.Scheme.Semantics.applySimple Demos.Scheme.Semantics.Numeric.fixnum .append
            args s with
          | .ok (v, s) => .ret v k s
          | .error f => .fault f : Config) := rfl
      have e1 :
          Demos.Scheme.Semantics.applySimple Demos.Scheme.Semantics.Numeric.fixnum .append args s =
          (match args.reverse with
          | [] => .ok (.nil, s)
          | last :: firstsRev =>
            match firstsRev.reverse.mapM s.elems? with
            | some xss => .ok (s.listTail xss.flatten last)
            | none => .error (.error .wrongType) : Except Fault (Val × State)) := rfl
      cases hrev : args.reverse with
      | nil =>
        have : args = [] := List.reverse_eq_nil_iff.mp hrev
        subst this
        simp
      | cons last firstsRev =>
        have hargs : args = firstsRev.reverse ++ [last] := by
          rw [← List.reverse_reverse args, hrev]
          simp
        have hd : args.dropLast = firstsRev.reverse := by rw [hargs, List.dropLast_concat]
        rw [hd] at hall ⊢
        obtain ⟨xss, hm⟩ := mapM_elems_isSome s _ hall
        rw [e0, e1, hrev]
        simp only [hm]
        have h1 := listTail_le s xss.flatten last k
        have h2 := space_ge (.ret (s.listTail xss.flatten last).1 k (s.listTail xss.flatten last).2)
        have h3 : (firstsRev.reverse.map (elemCount s)).sum = xss.flatten.length :=
          mapM_elems_sum s _ xss hm
        omega
    · omega
  · omega

end SpaceCost

/-! ## The bound -/

/-- The part of `stepCost` that every call has, eight slots for the procedure and for each
argument, is at most eight times the space of the call. -/
theorem callBase_le_space (f : Val) (args : List Val) (k : List Frame) (s : State) :
    8 * (args.length + 1) ≤ 8 * space (.apply f args k s) := by
  have := space_ge (.apply f args k s)
  have hcs : cfgSize (.apply f args k s) = args.length + 1 + kontSize k := rfl
  omega

/-- Part G8, the cost of a rule against the space, for a configuration `c` that meets `SeqWF`: when
the evaluator covers the rule of `c`, the slots `stepCost familyCost c` that the machine may
allocate for the rule are at most eight times the space before and after the rule, plus the bytes
that the rule writes, plus 8. -/
theorem stepCost_le_space_wf (c : Config) (w : Demos.Scheme.Semantics.Ports.World)
    (hr : EvalRule c) (hwf : SeqWF c) :
    stepCost familyCost c ≤
      8 * (space c + space (stepIO c w).1) + ((stepIO c w).2.out.length - w.out.length) + 8 := by
  have hsp := space_ge c
  cases c with
  | eval e ρ k s => show 8 ≤ _; omega
  | apply f args k s =>
    have hcs : cfgSize (.apply f args k s) = args.length + 1 + kontSize k := rfl
    cases f
    case proc tag pr =>
      cases pr
      case prim p =>
        show 8 * (args.length + 1) + 4 * copyLen s p args +
          (strCost p args s + portsCost p args s) ≤ _
        have h1 := copy_le tag p args k s w
        have h2 : strCost p args s ≤
            2 * (rlocs (.apply (.proc tag (.prim p)) args k s)).length +
              symSum (.apply (.proc tag (.prim p)) args k s) +
              space (stepIO (.apply (.proc tag (.prim p)) args k s) w).1 + 1 := by
          cases p
          case strings op => exact strShare_le tag op args k s w hwf
          all_goals exact Nat.zero_le _
        have h3 : portsCost p args s ≤
            (stepIO (.apply (.proc tag (.prim p)) args k s) w).2.out.length - w.out.length := by
          cases p
          case ports op => exact portsCost_le tag op args k s w
          all_goals exact Nat.zero_le _
        omega
      all_goals (show 8 * (args.length + 1) ≤ _; omega)
    all_goals (show 8 * (args.length + 1) ≤ _; omega)
  | ret v k s =>
    cases k with
    | nil => exact (hr : False).elim
    | cons fr k =>
      have hcs : cfgSize (.ret v (fr :: k) s) = frameSize fr + kontSize k + 1 := rfl
      cases fr
      case top => exact (hr : False).elim
      case map f lists done =>
        show 8 * (lists.length + done.length + 2) ≤ _
        simp only [frameSize] at hcs
        omega
      case forEach f lists =>
        show 8 * (lists.length + 2) ≤ _
        simp only [frameSize] at hcs
        omega
      all_goals (show 8 ≤ _; omega)
  | halt v s => exact (hr : False).elim
  | fault f => exact (hr : False).elim

/-- Part G8, the cost of a rule against the space: for a configuration `c` whose rule the
evaluator covers and that a machine represents, the slots `stepCost familyCost c` that the machine
may allocate for the rule are at most eight times the space before and after the rule, plus the
bytes that the rule writes, plus 8. -/
theorem stepCost_le_space {φ : LocMap} {T : TopRel} {m : Demos.Scheme.Machine.Machine}
    (c : Config) (w : Demos.Scheme.Semantics.Ports.World) (hc : ConfigRep φ T m c)
    (hr : EvalRule c) :
    stepCost familyCost c ≤
      8 * (space c + space (stepIO c w).1) + ((stepIO c w).2.out.length - w.out.length) + 8 :=
  stepCost_le_space_wf c w hr (seqWF_of_rep hc)

end Demos.Scheme.Refinement
