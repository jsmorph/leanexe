module

public import Demos.Scheme.Semantics.Console

@[expose] public section

/-! The reference's printers as one printer with a flag: `printVal`, `printTail`, and
`printElems` with the flag `false` are `writeVal`, `writeTailVal`, and `writeElemsVal`, and with
the flag `true` they are `displayVal`, `displayTail`, and `displayElems`, so the machine's printer
is proved against them once.

The fuel of the printer is monotone: a result `some b` stays `some b` at every larger fuel.  A
result `none` at a fuel is a path of that many calls, each of which has a next call (`Path`).  The
fuel `s.fuel` suffices when every location belongs to one value, a pair or a vector, and a
vector's locations are distinct (`Owned`): a path through more calls than the store has locations
enters a value twice, and a path that enters a value twice repeats forever, so the result is
`none` at every fuel. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Semantics


/-- The bytes of the characters at the locations `ls`. -/
def charsOf (s : State) (ls : List Loc) : List UInt8 :=
  ls.map fun l => match s.read l with | .char c => c | _ => 0

/-- The printed form of a value that holds no other value to print: its written form, or with
`display`, its displayed form. -/
def atomText (display : Bool) (s : State) : Val → List UInt8
  | .bool b => if b then bytes "#t" else bytes "#f"
  | .int n => writeInt n
  | .char c => if display then [c] else writeChar c
  | .sym x => x
  | .nil => bytes "()"
  | .unspecified => bytes "#<unspecified>"
  | .undefined => bytes "#<undefined>"
  | .eof => bytes "#<eof>"
  | .proc .. => bytes "#<procedure>"
  | .str _ ls _ => if display then charsOf s ls else writeStr (charsOf s ls)
  | .pair .. => []
  | .vec .. => []

/-- Two results combined by `f`, or `none` when either is `none`. -/
def both2 (f : List UInt8 → List UInt8 → List UInt8) :
    Option (List UInt8) → Option (List UInt8) → Option (List UInt8)
  | some x, some y => some (f x y)
  | _, _ => none

mutual

/-- The printed form of a value through at most `fuel` calls on any path: the written form, or
with `display`, the displayed form. -/
def printVal (display : Bool) (s : State) : Nat → Val → Option (List UInt8)
  | 0, _ => none
  | fuel + 1, v =>
    match v with
    | .pair a d _ =>
      both2 (fun x y => 40 :: x ++ y) (printVal display s fuel (s.read a))
        (printTail display s fuel (s.read d))
    | .vec _ ls _ =>
      match ls with
      | [] => some (bytes "#()")
      | l :: rest =>
        both2 (fun x y => 35 :: 40 :: x ++ y) (printVal display s fuel (s.read l))
          (printElems display s fuel (rest.map s.read))
    | v => some (atomText display s v)

/-- The printed rest of a list after its first element, through the closing parenthesis. -/
def printTail (display : Bool) (s : State) : Nat → Val → Option (List UInt8)
  | 0, _ => none
  | _ + 1, .nil => some [41]
  | fuel + 1, .pair a d _ =>
    both2 (fun x y => 32 :: x ++ y) (printVal display s fuel (s.read a))
      (printTail display s fuel (s.read d))
  | fuel + 1, v => (printVal display s fuel v).map fun x => bytes " . " ++ x ++ [41]

/-- The printed elements of a vector after its first, through the closing parenthesis. -/
def printElems (display : Bool) (s : State) : Nat → List Val → Option (List UInt8)
  | 0, _ => none
  | _ + 1, [] => some [41]
  | fuel + 1, v :: vs =>
    both2 (fun x y => 32 :: x ++ y) (printVal display s fuel v) (printElems display s fuel vs)

end

/-! ## Unfolding -/

section unfold

variable {display : Bool} {s : State} {n : Nat}

theorem both2_none {f : List UInt8 → List UInt8 → List UInt8} {o o' : Option (List UInt8)} :
    both2 f o o' = none ↔ o = none ∨ o' = none := by
  cases o <;> cases o' <;> simp [both2]

theorem both2_some {f : List UInt8 → List UInt8 → List UInt8} {o o' : Option (List UInt8)}
    {b : List UInt8} : both2 f o o' = some b ↔ ∃ x y, o = some x ∧ o' = some y ∧ b = f x y := by
  cases o <;> cases o' <;> simp [both2, eq_comm]

theorem printVal_zero (v : Val) : printVal display s 0 v = none := by simp only [printVal]

theorem printVal_pair (a d : Loc) (m : Bool) :
    printVal display s (n + 1) (.pair a d m) =
      both2 (fun x y => 40 :: x ++ y) (printVal display s n (s.read a))
        (printTail display s n (s.read d)) := by simp only [printVal]

theorem printVal_vec_nil (tag : Loc) (m : Bool) :
    printVal display s (n + 1) (.vec tag [] m) = some (bytes "#()") := by simp only [printVal]

theorem printVal_vec_cons (tag l : Loc) (rest : List Loc) (m : Bool) :
    printVal display s (n + 1) (.vec tag (l :: rest) m) =
      both2 (fun x y => 35 :: 40 :: x ++ y) (printVal display s n (s.read l))
        (printElems display s n (rest.map s.read)) := by simp only [printVal]

/-- A value that is no pair and no vector is an atom of the printer. -/
def IsAtom : Val → Prop
  | .pair .. => False
  | .vec .. => False
  | .bool _ | .int _ | .char _ | .sym _ | .nil | .unspecified | .undefined | .eof | .str ..
  | .proc .. => True

theorem printVal_atom {v : Val} (hv : IsAtom v) :
    printVal display s (n + 1) v = some (atomText display s v) := by
  cases v <;> first | rfl | exact absurd hv id

theorem printTail_zero (v : Val) : printTail display s 0 v = none := by simp only [printTail]

theorem printTail_nil : printTail display s (n + 1) .nil = some [41] := by simp only [printTail]

theorem printTail_pair (a d : Loc) (m : Bool) :
    printTail display s (n + 1) (.pair a d m) =
      both2 (fun x y => 32 :: x ++ y) (printVal display s n (s.read a))
        (printTail display s n (s.read d)) := by simp only [printTail]

theorem printTail_other {v : Val} (hn : v ≠ .nil) (hp : ∀ a d m, v ≠ .pair a d m) :
    printTail display s (n + 1) v =
      (printVal display s n v).map fun x => bytes " . " ++ x ++ [41] := by
  cases v with
  | nil => exact absurd rfl hn
  | pair a d m => exact absurd rfl (hp a d m)
  | _ => rfl

theorem printElems_zero (vs : List Val) : printElems display s 0 vs = none := by
  simp only [printElems]

theorem printElems_nil : printElems display s (n + 1) [] = some [41] := by simp only [printElems]

theorem printElems_cons (v : Val) (vs : List Val) :
    printElems display s (n + 1) (v :: vs) =
      both2 (fun x y => 32 :: x ++ y) (printVal display s n v) (printElems display s n vs) := by
  simp only [printElems]

end unfold

/-! ## The written and the displayed form -/

theorem print_write (s : State) : ∀ n, (∀ v, printVal false s n v = writeVal s n v) ∧
    (∀ v, printTail false s n v = writeTailVal s n v) ∧
    (∀ vs, printElems false s n vs = writeElemsVal s n vs)
  | 0 => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := print_write s n
    refine ⟨fun v => ?_, fun v => ?_, fun vs => ?_⟩
    · cases v with
      | pair a d m =>
        simp only [printVal, writeVal, h1, h2]
        cases writeVal s n (s.read a) <;> cases writeTailVal s n (s.read d) <;> rfl
      | vec tag ls m =>
        cases ls with
        | nil => rfl
        | cons l rest =>
          simp only [printVal, writeVal, h1, h3]
          cases writeVal s n (s.read l) <;> cases writeElemsVal s n (rest.map s.read) <;> rfl
      | _ => rfl
    · cases v with
      | pair a d m =>
        simp only [printTail, writeTailVal, h1, h2]
        cases writeVal s n (s.read a) <;> cases writeTailVal s n (s.read d) <;> rfl
      | nil => rfl
      | _ => simp only [printTail, writeTailVal, h1]
    · cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [printElems, writeElemsVal, h1, h3]
        cases writeVal s n v <;> cases writeElemsVal s n vs <;> rfl

theorem print_display (s : State) : ∀ n, (∀ v, printVal true s n v = Console.displayVal s n v) ∧
    (∀ v, printTail true s n v = Console.displayTail s n v) ∧
    (∀ vs, printElems true s n vs = Console.displayElems s n vs)
  | 0 => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := print_display s n
    refine ⟨fun v => ?_, fun v => ?_, fun vs => ?_⟩
    · cases v with
      | pair a d m =>
        simp only [printVal, Console.displayVal, h1, h2]
        cases Console.displayVal s n (s.read a) <;> cases Console.displayTail s n (s.read d) <;> rfl
      | vec tag ls m =>
        cases ls with
        | nil => rfl
        | cons l rest =>
          simp only [printVal, Console.displayVal, h1, h3]
          cases Console.displayVal s n (s.read l) <;>
            cases Console.displayElems s n (rest.map s.read) <;> rfl
      | _ => rfl
    · cases v with
      | pair a d m =>
        simp only [printTail, Console.displayTail, h1, h2]
        cases Console.displayVal s n (s.read a) <;> cases Console.displayTail s n (s.read d) <;> rfl
      | nil => rfl
      | _ => simp only [printTail, Console.displayTail, h1]
    · cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [printElems, Console.displayElems, h1, h3]
        cases Console.displayVal s n v <;> cases Console.displayElems s n vs <;> rfl

/-- The printer of the ports family's rules is `printVal` at the fuel `s.fuel`. -/
theorem print_eq (display : Bool) (s : State) (v : Val) :
    Console.print display s v = printVal display s s.fuel v := by
  cases display
  · exact ((print_write s _).1 v).symm
  · exact ((print_display s _).1 v).symm

/-! ## Monotonicity of the fuel -/

theorem print_mono (display : Bool) (s : State) : ∀ n,
    (∀ v b, printVal display s n v = some b → printVal display s (n + 1) v = some b) ∧
    (∀ v b, printTail display s n v = some b → printTail display s (n + 1) v = some b) ∧
    (∀ vs b, printElems display s n vs = some b → printElems display s (n + 1) vs = some b)
  | 0 => ⟨(fun _ _ h => by rw [printVal_zero] at h; cases h),
      (fun _ _ h => by rw [printTail_zero] at h; cases h),
      (fun _ _ h => by rw [printElems_zero] at h; cases h)⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := print_mono display s n
    refine ⟨fun v b h => ?_, fun v b h => ?_, fun vs b h => ?_⟩
    · cases v with
      | pair a d m =>
        rw [printVal_pair] at h ⊢
        obtain ⟨x, y, hx, hy, rfl⟩ := both2_some.mp h
        rw [h1 _ _ hx, h2 _ _ hy]; rfl
      | vec tag ls m =>
        cases ls with
        | nil => rw [printVal_vec_nil] at h ⊢; exact h
        | cons l rest =>
          rw [printVal_vec_cons] at h ⊢
          obtain ⟨x, y, hx, hy, rfl⟩ := both2_some.mp h
          rw [h1 _ _ hx, h3 _ _ hy]; rfl
      | _ => simp only [printVal] at h ⊢; exact h
    · cases v with
      | pair a d m =>
        rw [printTail_pair] at h ⊢
        obtain ⟨x, y, hx, hy, rfl⟩ := both2_some.mp h
        rw [h1 _ _ hx, h2 _ _ hy]; rfl
      | nil => rw [printTail_nil] at h ⊢; exact h
      | _ =>
        rw [printTail_other (by simp) (by simp)] at h ⊢
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [h1 _ _ hx]; rfl
    · cases vs with
      | nil => rw [printElems_nil] at h ⊢; exact h
      | cons v vs =>
        rw [printElems_cons] at h ⊢
        obtain ⟨x, y, hx, hy, rfl⟩ := both2_some.mp h
        rw [h1 _ _ hx, h3 _ _ hy]; rfl

theorem printVal_mono {display : Bool} {s : State} {n n' : Nat} {v : Val} {b : List UInt8}
    (h : printVal display s n v = some b) (hn : n ≤ n') : printVal display s n' v = some b := by
  induction hn with
  | refl => exact h
  | step _ ih => exact (print_mono display s _).1 _ _ ih

theorem printTail_mono {display : Bool} {s : State} {n n' : Nat} {v : Val} {b : List UInt8}
    (h : printTail display s n v = some b) (hn : n ≤ n') : printTail display s n' v = some b := by
  induction hn with
  | refl => exact h
  | step _ ih => exact (print_mono display s _).2.1 _ _ ih

theorem printElems_mono {display : Bool} {s : State} {n n' : Nat} {vs : List Val}
    {b : List UInt8} (h : printElems display s n vs = some b) (hn : n ≤ n') :
    printElems display s n' vs = some b := by
  induction hn with
  | refl => exact h
  | step _ ih => exact (print_mono display s _).2.2 _ _ ih

/-! ## Paths of calls -/

/-- A call of the printer: of `printVal`, `printTail`, or `printElems`. -/
inductive Item where
  | val (v : Val)
  | tail (v : Val)
  | elems (vs : List Val)

/-- The calls that a call makes at the next lower fuel. -/
def Item.next (s : State) : Item → List Item
  | .val (.pair a d _) => [.val (s.read a), .tail (s.read d)]
  | .val (.vec _ (l :: rest) _) => [.val (s.read l), .elems (rest.map s.read)]
  | .val _ => []
  | .tail .nil => []
  | .tail (.pair a d _) => [.val (s.read a), .tail (s.read d)]
  | .tail v => [.val v]
  | .elems [] => []
  | .elems (v :: vs) => [.val v, .elems vs]

/-- The result of a call. -/
def printItem (display : Bool) (s : State) (n : Nat) : Item → Option (List UInt8)
  | .val v => printVal display s n v
  | .tail v => printTail display s n v
  | .elems vs => printElems display s n vs

/-- A path of `n` calls from `x`, each of which makes the next. -/
def Path (s : State) : Nat → Item → Prop
  | 0, _ => True
  | n + 1, x => ∃ y ∈ x.next s, Path s n y

theorem path_succ {s : State} {n : Nat} {x : Item} :
    Path s (n + 1) x ↔ ∃ y ∈ x.next s, Path s n y := Iff.rfl

theorem printItem_succ (display : Bool) (s : State) (n : Nat) (x : Item) :
    printItem display s (n + 1) x = none ↔ ∃ y ∈ x.next s, printItem display s n y = none := by
  cases x with
  | val v =>
    cases v with
    | pair a d m => simp [printItem, printVal_pair, both2_none, Item.next]
    | vec tag ls m =>
      cases ls with
      | nil => simp [printItem, printVal_vec_nil, Item.next]
      | cons l rest => simp [printItem, printVal_vec_cons, both2_none, Item.next]
    | _ => simp [printItem, printVal, Item.next]
  | tail v =>
    cases v with
    | pair a d m => simp [printItem, printTail_pair, both2_none, Item.next]
    | nil => simp [printItem, printTail_nil, Item.next]
    | _ => simp [printItem, printTail_other, Item.next]
  | elems vs =>
    cases vs with
    | nil => simp [printItem, printElems_nil, Item.next]
    | cons v vs => simp [printItem, printElems_cons, both2_none, Item.next]

/-- A result `none` at fuel `n` is a path of `n` calls. -/
theorem printItem_none_iff (display : Bool) (s : State) :
    ∀ n x, printItem display s n x = none ↔ Path s n x
  | 0, x => by cases x <;> simp [printItem, printVal_zero, printTail_zero, printElems_zero, Path]
  | n + 1, x => by
    rw [printItem_succ, path_succ]
    exact exists_congr fun y => and_congr_right fun _ => printItem_none_iff display s n y

/-! ## Cycles -/

/-- A chain of calls from `x` to `z`. -/
inductive Star (s : State) : Item → Item → Prop
  | refl (x : Item) : Star s x x
  | step {x y z : Item} : y ∈ x.next s → Star s y z → Star s x z

theorem Star.snoc {s : State} {x y z : Item} (h : Star s x y) (hz : z ∈ y.next s) : Star s x z := by
  induction h with
  | refl => exact .step hz (.refl _)
  | step hy _ ih => exact .step hy (ih hz)

/-- A call that leads back to itself has a path of every length, and so has every call that leads
to it. -/
theorem path_of_cycle {s : State} {x y : Item} (hy : y ∈ x.next s) (hyx : Star s y x) :
    ∀ n w, Star s w x → Path s n w
  | 0, _, _ => trivial
  | n + 1, w, hw => by
    rw [path_succ]
    cases hw with
    | refl => exact ⟨y, hy, path_of_cycle hy hyx n y hyx⟩
    | step hw' hrest => exact ⟨_, hw', path_of_cycle hy hyx n _ hrest⟩

theorem path_all_of {s : State} {x y : Item} (hy : y ∈ x.next s) (h : ∀ n, Path s n y) :
    ∀ n, Path s n x
  | 0 => trivial
  | n + 1 => ⟨y, hy, h n⟩

/-- A call of a pair that leads to a call of the same pair repeats forever. -/
theorem reenter_pair {s : State} {a d : Loc} {m : Bool} {x y z : Item}
    (hx : x = .val (.pair a d m) ∨ x = .tail (.pair a d m))
    (hz : z = .val (.pair a d m) ∨ z = .tail (.pair a d m)) (hy : y ∈ x.next s)
    (hyz : Star s y z) : ∀ n, Path s n x := by
  have hnext : x.next s = z.next s := by
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> rfl
  rw [hnext] at hy
  have := path_of_cycle hy hyz
  intro n
  cases n with
  | zero => trivial
  | succ n => exact ⟨y, by rw [hnext]; exact hy, this n y hyz⟩

/-- A call of a vector that leads to a call of the same vector repeats forever. -/
theorem reenter_vec {s : State} {tag : Loc} {ls : List Loc} {m : Bool} {y z : Item}
    (hz : z = .val (.vec tag ls m) ∨ z = .tail (.vec tag ls m))
    (hy : y ∈ (Item.val (.vec tag ls m)).next s) (hyz : Star s y z) :
    ∀ n, Path s n (.val (.vec tag ls m)) := by
  have hyx : Star s y (.val (.vec tag ls m)) := by
    rcases hz with rfl | rfl
    · exact hyz
    · exact hyz.snoc (by simp [Item.next])
  exact fun n => path_of_cycle hy hyx n _ (.refl _)

/-! ## Owners of locations -/

/-- The locations of a value that the printer reads: a pair's two, and a vector's elements. -/
def locs : Val → List Loc
  | .pair a d _ => [a, d]
  | .vec _ ls _ => ls
  | _ => []

/-- A set `G` of values that holds the values at the locations that the printer reads from its
members, in which every location belongs to one member, a member's locations are distinct, and
every location is in use.  In the machine's states, the values that the relation of values relates
form such a set. -/
structure Owned (s : State) (G : Val → Prop) : Prop where
  pair : ∀ {a d m}, G (.pair a d m) → G (s.read a) ∧ G (s.read d)
  vec : ∀ {tag ls m}, G (.vec tag ls m) → ∀ l ∈ ls, G (s.read l)
  nodup : ∀ {v}, G v → (locs v).Nodup
  lt : ∀ {v}, G v → ∀ l ∈ locs v, l < s.store.length
  own : ∀ {v v'}, G v → G v' → ∀ l, l ∈ locs v → l ∈ locs v' → v = v'

/-- A list of distinct naturals below `n` has at most `n` elements. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, h => absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, l, hl, h => by
    have hl' := hl.erase n
    have hlt : ∀ x ∈ l.erase n, x < n := by
      intro x hx
      obtain ⟨hne, hx⟩ := (List.Nodup.mem_erase_iff hl).mp hx
      have := h x hx
      omega
    have := nodup_length_le n _ hl' hlt
    rw [List.length_erase] at this
    split at this <;> omega

/-- The values whose calls lie above a call on a path, with their locations distinct and in use. -/
structure AncOk (s : State) (G : Val → Prop) (A : List Val) : Prop where
  good : ∀ O ∈ A, G O
  nodup : (A.flatMap locs).Nodup
  lt : ∀ l ∈ A.flatMap locs, l < s.store.length

def cnt (A : List Val) : Nat := (A.flatMap locs).length

theorem AncOk.cnt_le {s : State} {G : Val → Prop} {A : List Val} (h : AncOk s G A) :
    cnt A ≤ s.store.length :=
  nodup_length_le _ _ h.nodup h.lt

theorem AncOk.cons {s : State} {G : Val → Prop} {A : List Val} (hG : Owned s G) (h : AncOk s G A)
    {O : Val} (hO : G O) (hA : O ∉ A) : AncOk s G (O :: A) where
  good O' hO' := by
    rcases List.mem_cons.mp hO' with rfl | hO'
    · exact hO
    · exact h.good O' hO'
  nodup := by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hG.nodup hO, h.nodup, fun l hl l' hl' heq => ?_⟩
    subst heq
    obtain ⟨O', hO', hl'⟩ := List.mem_flatMap.mp hl'
    exact hA (by rw [hG.own hO (h.good O' hO') l hl hl']; exact hO')
  lt l hl := by
    rw [List.flatMap_cons, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hG.lt hO l hl
    · exact h.lt l hl

theorem cnt_cons (O : Val) (A : List Val) : cnt (O :: A) = (locs O).length + cnt A := by
  simp [cnt, List.flatMap_cons]

/-- A call of a value of `A`. -/
def Entry (A : List Val) (z : Item) : Prop := ∃ O ∈ A, z = .val O ∨ z = .tail O

/-- The calls from `x` lead to a call of a value of `A`. -/
def Hits (s : State) (A : List Val) (x : Item) : Prop :=
  ∃ y ∈ x.next s, ∃ z, Star s y z ∧ Entry A z

/-- The length of a path from a call below the values `A`. -/
def Bound (len : Nat) (A : List Val) : Nat → Item → Prop
  | n, .val _ => n + cnt A ≤ len
  | n, .tail _ => n + cnt A ≤ len + 1
  | n, .elems vs => n + cnt A ≤ vs.length + len

/-- A call of a value of `G` outside `A`, or of elements of `G`. -/
def ItemOk (G : Val → Prop) (A : List Val) : Item → Prop
  | .val v => G v ∧ v ∉ A
  | .tail v => G v ∧ v ∉ A
  | .elems vs => ∀ v ∈ vs, G v

section bound

variable {s : State} {G : Val → Prop}

/-- The statement of `path_bound` at one length. -/
def PathBound (s : State) (G : Val → Prop) (n : Nat) : Prop :=
  ∀ x A, AncOk s G A → ItemOk G A x → Path s n x →
    Bound s.store.length A n x ∨ Hits s A x ∨ ∀ m, Path s m x

/-- A call `x` of the value `O` makes the call `y`, below `O`: a bound for `y` below `O :: A`, a
call of a value of `A`, or a repetition. -/
theorem descend {n : Nat} (ih : PathBound s G n) {A : List Val} {O : Val} {x y : Item}
    (hA : AncOk s G (O :: A)) (hy : y ∈ x.next s) (hp : Path s n y)
    (hok : ItemOk G (O :: A) y ∨ Entry (O :: A) y)
    (hre : ∀ z, Star s y z → (z = .val O ∨ z = .tail O) → ∀ m, Path s m x) :
    Bound s.store.length (O :: A) n y ∨ Hits s A x ∨ ∀ m, Path s m x := by
  rcases hok with hok | ⟨O', hO', hz⟩
  · rcases ih y _ hA hok hp with hb | ⟨y', hy', z, hz, O', hO', hzO⟩ | hall
    · exact Or.inl hb
    · rcases List.mem_cons.mp hO' with rfl | hO'
      · exact Or.inr (Or.inr (hre z (.step hy' hz) hzO))
      · exact Or.inr (Or.inl ⟨y, hy, z, .step hy' hz, O', hO', hzO⟩)
    · exact Or.inr (Or.inr (path_all_of hy hall))
  · rcases List.mem_cons.mp hO' with rfl | hO'
    · exact Or.inr (Or.inr (hre y (.refl _) hz))
    · exact Or.inr (Or.inl ⟨y, hy, y, .refl _, O', hO', hz⟩)

/-- A call `x` makes the call `y` below the same values. -/
theorem descend_same {n : Nat} (ih : PathBound s G n) {A : List Val} {x y : Item}
    (hA : AncOk s G A) (hy : y ∈ x.next s) (hp : Path s n y) (hok : ItemOk G A y ∨ Entry A y) :
    Bound s.store.length A n y ∨ Hits s A x ∨ ∀ m, Path s m x := by
  rcases hok with hok | hz
  · rcases ih y _ hA hok hp with hb | ⟨y', hy', z, hz, hzA⟩ | hall
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨y, hy, z, .step hy' hz, hzA⟩)
    · exact Or.inr (Or.inr (path_all_of hy hall))
  · exact Or.inr (Or.inl ⟨y, hy, y, .refl _, hz⟩)

/-- The call of a value `O2` is below `A`, or a call of a value of `A`. -/
theorem entry_or {A : List Val} {O2 : Val} (hO2 : G O2) (y : Item)
    (hy : y = .val O2 ∨ y = .tail O2) : ItemOk G A y ∨ Entry A y := by
  by_cases h : O2 ∈ A
  · exact Or.inr ⟨O2, h, hy⟩
  · rcases hy with rfl | rfl
    · exact Or.inl ⟨hO2, h⟩
    · exact Or.inl ⟨hO2, h⟩

theorem path_bound (hG : Owned s G) : ∀ n, PathBound s G n
  | 0 => fun x A hA _ _ => by
    have := hA.cnt_le
    left; cases x <;> simp only [Bound] <;> omega
  | n + 1 => fun x A hA hx hp => by
    have ih := path_bound hG n
    have hcnt := hA.cnt_le
    obtain ⟨y, hy, hp⟩ := hp
    cases x with
    | val O =>
      obtain ⟨hO, hOA⟩ := hx
      have hA' := hA.cons hG hO hOA
      cases O with
      | pair a d m =>
        have hre : ∀ z, Star s y z → (z = .val (.pair a d m) ∨ z = .tail (.pair a d m)) →
            ∀ m', Path s m' (.val (.pair a d m)) :=
          fun z hz hzO => reenter_pair (Or.inl rfl) hzO hy hz
        have hok : ItemOk G (Val.pair a d m :: A) y ∨ Entry (Val.pair a d m :: A) y := by
          simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact entry_or (hG.pair hO).1 _ (Or.inl rfl)
          · exact entry_or (hG.pair hO).2 _ (Or.inr rfl)
        rcases descend ih hA' hy hp hok hre with hb | h | h
        · left
          simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> simp only [Bound, cnt_cons, locs, List.length_cons,
            List.length_nil] at hb ⊢ <;> omega
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      | vec tag ls m =>
        cases ls with
        | nil => simp [Item.next] at hy
        | cons l rest =>
          have hre : ∀ z, Star s y z →
              (z = .val (.vec tag (l :: rest) m) ∨ z = .tail (.vec tag (l :: rest) m)) →
              ∀ m', Path s m' (.val (.vec tag (l :: rest) m)) :=
            fun z hz hzO => reenter_vec hzO hy hz
          have hok : ItemOk G (Val.vec tag (l :: rest) m :: A) y ∨
              Entry (Val.vec tag (l :: rest) m :: A) y := by
            simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact entry_or (hG.vec hO l (List.mem_cons_self ..)) _ (Or.inl rfl)
            · left
              intro v hv
              obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hv
              exact hG.vec hO l' (List.mem_cons_of_mem _ hl')
          rcases descend ih hA' hy hp hok hre with hb | h | h
          · left
            simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> simp only [Bound, cnt_cons, locs, List.length_cons,
              List.length_map] at hb ⊢ <;> omega
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      | _ => simp [Item.next] at hy
    | tail O =>
      obtain ⟨hO, hOA⟩ := hx
      by_cases hpair : ∃ a d m, O = .pair a d m
      · obtain ⟨a, d, m, rfl⟩ := hpair
        have hA' := hA.cons hG hO hOA
        have hre : ∀ z, Star s y z → (z = .val (.pair a d m) ∨ z = .tail (.pair a d m)) →
            ∀ m', Path s m' (.tail (.pair a d m)) :=
          fun z hz hzO => reenter_pair (Or.inr rfl) hzO hy hz
        have hok : ItemOk G (Val.pair a d m :: A) y ∨ Entry (Val.pair a d m :: A) y := by
          simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact entry_or (hG.pair hO).1 _ (Or.inl rfl)
          · exact entry_or (hG.pair hO).2 _ (Or.inr rfl)
        rcases descend ih hA' hy hp hok hre with hb | h | h
        · left
          simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> simp only [Bound, cnt_cons, locs, List.length_cons,
            List.length_nil] at hb ⊢ <;> omega
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      by_cases hnil : O = .nil
      · subst hnil; simp [Item.next] at hy
      have hnext : (Item.tail O).next s = [.val O] := by
        cases O with
        | nil => exact absurd rfl hnil
        | pair a d m => exact absurd ⟨a, d, m, rfl⟩ hpair
        | _ => rfl
      rw [hnext, List.mem_singleton] at hy
      subst hy
      rcases descend_same ih hA (x := .tail O) (by rw [hnext]; exact List.mem_singleton_self _) hp
        (Or.inl ⟨hO, hOA⟩) with hb | h | h
      · left; simp only [Bound] at hb ⊢; omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    | elems vs =>
      cases vs with
      | nil => simp [Item.next] at hy
      | cons v vs =>
        have hv : G v := hx v (List.mem_cons_self ..)
        have hvs : ∀ v' ∈ vs, G v' := fun v' h => hx v' (List.mem_cons_of_mem _ h)
        simp only [Item.next, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rcases descend_same ih hA (x := .elems (v :: vs)) (by simp [Item.next]) hp
            (entry_or hv _ (Or.inl rfl)) with hb | h | h
          · left; simp only [Bound, List.length_cons] at hb ⊢; omega
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases descend_same ih hA (x := .elems (v :: vs)) (by simp [Item.next]) hp (Or.inl hvs)
            with hb | h | h
          · left; simp only [Bound, List.length_cons] at hb ⊢; omega
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)

end bound

/-- A value of an owned set whose calls have a path longer than the store's length has paths of
every length. -/
theorem path_all {s : State} {G : Val → Prop} (hG : Owned s G) {v : Val} (hv : G v) {n : Nat}
    (hn : s.store.length < n) (hp : Path s n (.val v)) : ∀ m, Path s m (.val v) := by
  have hA : AncOk s G [] := ⟨(fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩
  rcases path_bound hG n (.val v) [] hA ⟨hv, List.not_mem_nil⟩ hp with
    hb | ⟨_, _, _, _, O, hO, _⟩ | h
  · simp only [Bound, cnt, List.flatMap_nil, List.length_nil] at hb; omega
  · exact absurd hO List.not_mem_nil
  · exact h

/-- Fuel sufficiency: the printer's result at `s.fuel` is `none` only if it is `none` at every
fuel, for a value of an owned set. -/
theorem printVal_none_all {display : Bool} {s : State} {G : Val → Prop} (hG : Owned s G) {v : Val}
    (hv : G v) (h : printVal display s s.fuel v = none) : ∀ n, printVal display s n v = none := by
  have hp := (printItem_none_iff display s s.fuel (.val v)).mp h
  have hall := path_all hG hv (by unfold State.fuel; omega) hp
  exact fun n => (printItem_none_iff display s n (.val v)).mpr (hall n)

end Demos.Scheme.Refinement
