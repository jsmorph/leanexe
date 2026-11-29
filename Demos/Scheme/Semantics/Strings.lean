module

public import Demos.Scheme.Semantics.Value

@[expose] public section

/-! The rules of the family `Demos.Scheme.Semantics.Strings.Op`, the procedures of strings,
characters, and symbols and the other milestone-4 data procedures, which
`Demos.Scheme.Semantics.applyPrim` reaches.  The family's operations, arities, and names are in
`Demos/Scheme/Semantics/Syntax.lean`.

A string made at run time is fresh and mutable, a string that `symbol->string` returns is fresh
and immutable (§6.4), and a literal stays immutable (§3.5), so `string-set!` on either is an error.
A string's characters are ASCII, and a comparison that ignores case folds upper-case letters to
lower case, as the reader folds identifiers.

`equal?`, `member`, and `assoc` compare one pair of values at each rule, so that a comparison of
circular structures diverges, as §6.2 permits, instead of ending.  The pending comparisons form a
list in the store, two values for each comparison, which the procedures without names
`equalNext`, `memberNext`, and `assocNext` take as an argument: a comparison of two pairs puts
the comparisons of their cars and of their cdrs before the rest, one of two vectors of the same
length those of their elements in order, and one of two strings compares their characters.

`string->number` returns `#f` for bytes that are no numeral of §7.1.1's syntax in the radix, and
for a numeral the value that the reader gives it, so a numeral outside the profile, such as `1.5`
or `1/2`, violates the implementation restriction as it does in a program's text. -/

namespace Demos.Scheme.Semantics.Strings

/-! ## Characters and strings -/

/-- The characters at the locations of a string. -/
def chars (s : State) (ls : List Loc) : List UInt8 :=
  ls.map fun l => match s.read l with | .char c => c | _ => 0

/-- A fresh string of the characters `cs`, with the mutability flag `m`. -/
def newString (s : State) (cs : List UInt8) (m : Bool) : Val × State :=
  let (tag, s) := s.alloc .unspecified
  let (ls, s) := s.allocAll (cs.map Val.char)
  (.str tag ls m, s)

/-- The characters of values that all are characters. -/
def charsOf (vs : List Val) : Option (List UInt8) :=
  vs.mapM fun | .char c => some c | _ => none

/-- The characters of a string. -/
def strOf (s : State) : Val → Option (List UInt8)
  | .str _ ls _ => some (chars s ls)
  | _ => none

/-- The upper-case letter of a lower-case letter, and any other byte unchanged (§6.6). -/
def upcase (c : UInt8) : UInt8 := if 97 ≤ c && c ≤ 122 then c - 32 else c

/-- The byte that a comparison compares: folded to lower case when it ignores case. -/
def key (ci : Bool) (c : UInt8) : UInt8 := if ci then fold c else c

/-- The order of two bytes. -/
def compareByte (a b : UInt8) : Ordering := if a < b then .lt else if a == b then .eq else .gt

/-- The lexicographic order of two strings of bytes, in which a proper prefix comes first. -/
def compareBytes : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compareByte a b with
    | .eq => compareBytes as bs
    | o => o

/-- Whether an order meets the relation of a comparison. -/
def Order.holds : Order → Ordering → Bool
  | .eq, o => o == .eq
  | .lt, o => o == .lt
  | .gt, o => o == .gt
  | .le, o => o != .gt
  | .ge, o => o != .lt

/-! ## Numbers and their texts (§6.5.6) -/

/-- The radix of the optional argument of `number->string` and `string->number`: 10 without the
argument, and 2, 8, 10, or 16. -/
def radixArg : List Val → Option Nat
  | [] => some 10
  | [.int r] => if r == 2 || r == 8 || r == 10 || r == 16 then some r.toNat else none
  | _ => none

/-- The byte of a digit, with the letters `a` to `f` for 10 to 15. -/
def digitByte (d : Nat) : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8

/-- The digits of `n` in radix `r`, at most `fuel` of them, before `acc`. -/
def radixDigits (r : Nat) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < r then digitByte n :: acc else radixDigits r fuel (n / r) (digitByte (n % r) :: acc)

/-- The text of an integer in radix `r`: its digits, after a minus sign when it is negative, and
no prefix. -/
def writeIntRadix (r : Nat) (n : Int) : List UInt8 :=
  (if n < 0 then [45] else []) ++ radixDigits r (n.natAbs + 1) n.natAbs []

/-- The text of a number in radix `r`, or `none` for a value that is no number. -/
def numberText (v : Val) (r : Nat) : Option (List UInt8) :=
  match v with
  | .int n => some (writeIntRadix r n)
  | _ => none

/-- The prefixes of a numeral (§7.1.1): its radix, if it names one, its exactness, and the bytes
after them, or `none` for a repeated or unknown prefix. -/
def numberPrefix : Option Nat → Option Bool → List UInt8 →
    Option (Option Nat × Option Bool × List UInt8)
  | r, e, 35 :: c :: rest =>
    let k := fold c
    if k == 98 || k == 111 || k == 100 || k == 120 then
      if r.isSome then none
      else numberPrefix (some (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10
        else 16)) e rest
    else if k == 101 || k == 105 then
      if e.isSome then none else numberPrefix r (some (k == 101)) rest
    else none
  | r, e, body => some (r, e, body)

def isDigitR (r : Nat) (c : UInt8) : Bool := digitValue c < r

/-- The exponent markers `e s f d l` (§7.1.1). -/
def isExpMarker (c : UInt8) : Bool :=
  let k := fold c
  k == 101 || k == 115 || k == 102 || k == 100 || k == 108

def isI (c : UInt8) : Bool := fold c == 105

/-- The bytes after one or more digits of radix `r` (`<digit R>+`), or `none`. -/
def digits1 (r : Nat) : List UInt8 → Option (List UInt8)
  | c :: cs => if isDigitR r c then some (cs.dropWhile (isDigitR r)) else none
  | [] => none

def dropHashes (bs : List UInt8) : List UInt8 := bs.dropWhile (· == 35)

/-- The bytes after a `<uinteger R>`: digits, then `#`s. -/
def uinteger (r : Nat) (bs : List UInt8) : Option (List UInt8) := (digits1 r bs).map dropHashes

/-- The bytes after a `<suffix>`: an exponent marker, an optional sign, and decimal digits, or
none of them. -/
def suffix (bs : List UInt8) : List UInt8 :=
  match bs with
  | c :: cs =>
    if isExpMarker c then
      let t := match cs with
        | 43 :: t => t
        | 45 :: t => t
        | t => t
      (digits1 10 t).getD bs
    else bs
  | [] => []

/-- The bytes after a `<ureal R>`: an integer, a ratio of integers, or in radix 10 a decimal. -/
def ureal (r : Nat) (bs : List UInt8) : Option (List UInt8) :=
  if r == 10 then
    match bs with
    | 46 :: cs => (digits1 10 cs).map fun t => suffix (dropHashes t)
    | _ =>
      match digits1 10 bs with
      | none => none
      | some t =>
        match t with
        | 46 :: u => some (suffix (dropHashes (u.dropWhile (isDigitR 10))))
        | 47 :: u => uinteger 10 u
        | 35 :: _ =>
          match dropHashes t with
          | 46 :: u => some (suffix (dropHashes u))
          | 47 :: u => uinteger 10 u
          | u => some (suffix u)
        | _ => some (suffix t)
  else
    match uinteger r bs with
    | some (47 :: u) => uinteger r u
    | t => t

/-- The bytes after a `<real R>`: an optional sign and a `<ureal R>`. -/
def real (r : Nat) : List UInt8 → Option (List UInt8)
  | 43 :: t => ureal r t
  | 45 :: t => ureal r t
  | bs => ureal r bs

/-- Whether the bytes after the sign of an imaginary part are `i`, or a `<ureal R>` and `i`. -/
def imaginary (r : Nat) (bs : List UInt8) : Bool :=
  (match bs with
    | [c] => isI c
    | _ => false) ||
  (match ureal r bs with
    | some [c] => isI c
    | _ => false)

/-- Whether the bytes are a `<complex R>` (§7.1.1): a real, two reals around `@`, a real and an
imaginary part, or a signed imaginary part. -/
def complex (r : Nat) (bs : List UInt8) : Bool :=
  let (signed, body) := match bs with
    | 43 :: t => (true, t)
    | 45 :: t => (true, t)
    | _ => (false, bs)
  (signed && (match body with
    | [c] => isI c
    | _ => false)) ||
  match ureal r body with
  | some [] => true
  | some [c] => signed && isI c
  | some (64 :: t) => real r t == some []
  | some (43 :: t) => imaginary r t
  | some (45 :: t) => imaginary r t
  | _ => false

/-- Whether the bytes are a numeral of §7.1.1 whose radix, when no prefix names one, is `r`. -/
def isNumeral (r : Nat) (bs : List UInt8) : Bool :=
  match numberPrefix none none bs with
  | some (r', _, body) => complex (r'.getD r) body
  | none => false

/-- The bytes of a numeral with the prefix of the radix `r` before them when they name no radix
and `r` is not 10, the reader's radix. -/
def withRadix (r : Nat) (bs : List UInt8) : List UInt8 :=
  match numberPrefix none none bs with
  | some (none, _, _) =>
    if r == 10 then bs else 35 :: (if r == 2 then 98 else if r == 8 then 111 else 120) :: bs
  | _ => bs

/-- `(string->number s r)` of the bytes of `s` (§6.5.6): `#f` for bytes that are no numeral, and
for a numeral the reader's value or its violation of the restriction. -/
def stringToNumber (P : Numeric.Profile) (r : Nat) (bs : List UInt8) (s : State) :
    Except Fault (Val × State) :=
  if isNumeral r bs then
    match readNumeral P 0 (withRadix r bs) with
    | .ok d => .ok (s.ofDatum true d)
    | .error (.restriction x) => .error (.restriction x)
    | .error (.error _ _) => .ok (.bool false, s)
  else .ok (.bool false, s)

/-! ## Equivalence (§6.2, §6.3) -/

/-- The comparisons that `equal?` of `a` and `b` needs after this one, two values for each, or
`none` when `a` and `b` differ: none for values that are `eqv?` or for two strings of the same
characters, those of the cars and the cdrs for two pairs, and those of the elements for two vectors
of the same length. -/
def equalChildren (s : State) (a b : Val) : Option (List Val) :=
  if eqv a b then some [] else
  match a, b with
  | .pair a1 d1 _, .pair a2 d2 _ => some [s.read a1, s.read a2, s.read d1, s.read d2]
  | .vec _ l1 _, .vec _ l2 _ =>
    if l1.length == l2.length then some ((l1.zip l2).flatMap fun (x, y) => [s.read x, s.read y])
    else none
  | .str _ l1 _, .str _ l2 _ => if chars s l1 == chars s l2 then some [] else none
  | _, _ => none

/-- The car of a pair. -/
def carVal (s : State) : Val → Val
  | .pair a _ _ => s.read a
  | _ => .undefined

/-- The cdr of a pair. -/
def cdrVal (s : State) : Val → Val
  | .pair _ d _ => s.read d
  | _ => .undefined

/-- One comparison of `equal?` with the pending comparisons `wl`: `#t` when none remain, `#f` when
the first two values differ, and otherwise a call of `equalNext` on the comparisons that remain. -/
def equalNext (wl : Val) (k : List Frame) (s : State) : Config :=
  match wl with
  | .pair la ld _ =>
    match s.read ld with
    | .pair lb lr _ =>
      match equalChildren s (s.read la) (s.read lb) with
      | some xs =>
        let (wl, s) := s.listTail xs (s.read lr)
        .apply (primVal (.strings .equalNext)) [wl] k s
      | none => .ret (.bool false) k s
    | _ => .ret (.bool true) k s
  | _ => .ret (.bool true) k s

/-- The value that `member` (`assoc` when `assoc` holds) compares with its key at the pair `p` of
its list: the car of `p`, or the car of that car. -/
def memberKey (assoc : Bool) (s : State) (p : Val) : Val :=
  if assoc then carVal s (carVal s p) else carVal s p

/-- One comparison of `member` or `assoc` of the key `x` at the pair `p` of the list, with the
pending comparisons `wl`: the pair `p`, or for `assoc` its car, when none remain; the comparison
at the next pair when the first two values differ, or `#f` at the end of the list; and otherwise a
call on the comparisons that remain. -/
def memberNext (assoc : Bool) (x p wl : Val) (k : List Frame) (s : State) : Config :=
  let op := if assoc then Op.assocNext else Op.memberNext
  match wl with
  | .pair la ld _ =>
    match s.read ld with
    | .pair lb lr _ =>
      match equalChildren s (s.read la) (s.read lb) with
      | some xs =>
        let (wl, s) := s.listTail xs (s.read lr)
        .apply (primVal (.strings op)) [x, p, wl] k s
      | none =>
        let q := cdrVal s p
        if isPairVal q then
          let (wl, s) := s.list [x, memberKey assoc s q]
          .apply (primVal (.strings op)) [x, q, wl] k s
        else .ret (.bool false) k s
    | _ => .ret (.bool false) k s
  | _ => .ret (if assoc then carVal s p else p) k s

/-! ## The procedures -/

/-- A procedure of the family other than `equal?`, `member`, and `assoc` and their continuations,
on arguments that meet its arity.  An argument of the wrong type is an error, then an index out of
range, then a store into an immutable object. -/
def simple (P : Numeric.Profile) (op : Op) (args : List Val) (s : State) :
    Except Fault (Val × State) :=
  let pure (v : Val) : Except Fault (Val × State) := .ok (v, s)
  let wrong : Except Fault (Val × State) := .error (.error .wrongType)
  let index : Except Fault (Val × State) := .error (.error .index)
  let immutable : Except Fault (Val × State) := .error (.error .immutable)
  match op, args with
  | .isSymbol, [v] => pure (.bool (match v with | .sym _ => true | _ => false))
  | .symbolToString, [.sym x] => .ok (newString s x false)
  | .stringToSymbol, [.str _ ls _] => pure (.sym (chars s ls))
  | .numberToString, v :: rs =>
    match (radixArg rs).bind (numberText v) with
    | some t => .ok (newString s t true)
    | none => wrong
  | .stringToNumber, .str _ ls _ :: rs =>
    match radixArg rs with
    | some r => stringToNumber P r (chars s ls) s
    | none => wrong
  | .isChar, [v] => pure (.bool (match v with | .char _ => true | _ => false))
  | .isAlphabetic, [.char c] => pure (.bool (isLetter c))
  | .isNumeric, [.char c] => pure (.bool (isDigit c))
  | .isWhitespace, [.char c] => pure (.bool (isWhite c))
  | .isUpperCase, [.char c] => pure (.bool (65 ≤ c && c ≤ 90))
  | .isLowerCase, [.char c] => pure (.bool (97 ≤ c && c ≤ 122))
  | .charToInteger, [.char c] => pure (.int c.toNat)
  | .integerToChar, [.int n] => if 0 ≤ n ∧ n < 128 then pure (.char n.toNat.toUInt8) else wrong
  | .charUpcase, [.char c] => pure (.char (upcase c))
  | .charDowncase, [.char c] => pure (.char (fold c))
  | .charCompare ci r, [.char a, .char b] =>
    pure (.bool (r.holds (compareByte (key ci a) (key ci b))))
  | .isString, [v] => pure (.bool (match v with | .str .. => true | _ => false))
  | .stringLength, [.str _ ls _] => pure (.int ls.length)
  | .stringToList, [.str _ ls _] => .ok (s.list (ls.map s.read))
  | .listToString, [v] =>
    match (s.elems? v).bind charsOf with
    | some cs => .ok (newString s cs true)
    | none => wrong
  | .makeString, .int n :: rs =>
    let fill := match rs with
      | [] => some 32
      | [.char c] => some c
      | _ => none
    match fill with
    | some c => if 0 ≤ n then .ok (newString s (List.replicate n.toNat c) true) else wrong
    | none => wrong
  | .string, vs =>
    match charsOf vs with
    | some cs => .ok (newString s cs true)
    | none => wrong
  | .stringRef, [.str _ ls _, .int k] =>
    if 0 ≤ k ∧ k < ls.length then pure (s.read (ls.getD k.toNat 0)) else index
  | .stringSet, [.str _ ls m, .int k, .char c] =>
    if 0 ≤ k ∧ k < ls.length then
      if m then .ok (.unspecified, s.write (ls.getD k.toNat 0) (.char c)) else immutable
    else index
  | .substring, [.str _ ls _, .int a, .int b] =>
    if 0 ≤ a ∧ a ≤ b ∧ b ≤ ls.length then
      .ok (newString s (((chars s ls).drop a.toNat).take (b - a).toNat) true)
    else index
  | .stringCompare ci r, [.str _ l1 _, .str _ l2 _] =>
    pure (.bool (r.holds (compareBytes ((chars s l1).map (key ci)) ((chars s l2).map (key ci)))))
  | .stringAppend, vs =>
    match vs.mapM (strOf s) with
    | some css => .ok (newString s css.flatten true)
    | none => wrong
  | .makeVector, [.int n] =>
    if 0 ≤ n then
      let (tag, s) := s.alloc .unspecified
      let (ls, s) := s.allocAll (List.replicate n.toNat .unspecified)
      .ok (.vec tag ls true, s)
    else wrong
  | .vectorLength, [.vec _ ls _] => pure (.int ls.length)
  | .vectorToList, [.vec _ ls _] => .ok (s.list (ls.map s.read))
  | .vector, vs =>
    let (tag, s) := s.alloc .unspecified
    let (ls, s) := s.allocAll vs
    .ok (.vec tag ls true, s)
  | .vectorRef, [.vec _ ls _, .int k] =>
    if 0 ≤ k ∧ k < ls.length then pure (s.read (ls.getD k.toNat 0)) else index
  | .vectorSet, [.vec _ ls m, .int k, v] =>
    if 0 ≤ k ∧ k < ls.length then
      if m then .ok (.unspecified, s.write (ls.getD k.toNat 0) v) else immutable
    else index
  | _, _ => wrong

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`.
`equal?` starts its comparisons, and `member` and `assoc` check their list, as `memv` and `assv`
do, before the comparison at its first pair. -/
def apply (P : Numeric.Profile) (op : Op) (args : List Val) (k : List Frame) (s : State) :
    Config :=
  let wrong : Config := .fault (.error .wrongType)
  match op, args with
  | .equal, [a, b] =>
    let (wl, s) := s.list [a, b]
    .apply (primVal (.strings .equalNext)) [wl] k s
  | .member, [x, lst] =>
    match s.pairs? lst with
    | some (p :: _) =>
      let (wl, s) := s.list [x, memberKey false s p]
      .apply (primVal (.strings .memberNext)) [x, p, wl] k s
    | some [] => .ret (.bool false) k s
    | none => wrong
  | .assoc, [x, lst] =>
    match s.elems? lst with
    | some es =>
      if !es.all isPairVal then wrong
      else if isPairVal lst then
        let (wl, s) := s.list [x, memberKey true s lst]
        .apply (primVal (.strings .assocNext)) [x, lst, wl] k s
      else .ret (.bool false) k s
    | none => wrong
  | .equalNext, [wl] => equalNext wl k s
  | .memberNext, [x, p, wl] => memberNext false x p wl k s
  | .assocNext, [x, p, wl] => memberNext true x p wl k s
  | _, _ =>
    match simple P op args s with
    | .ok (v, s) => .ret v k s
    | .error f => .fault f

end Demos.Scheme.Semantics.Strings
