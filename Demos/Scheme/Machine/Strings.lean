module

public import Demos.Scheme.Machine.Numeric

@[expose] public section

/-! The family of strings, characters, and symbols and the other milestone-4 data procedures
(track B), which `primArity` and `applyPrim` reach for the codes from `P_STRINGS` below
`P_FLONUM`.  The functions follow the rules of `Demos.Scheme.Semantics.Strings`.

A string is a slot of kind `K_STRING` with its length in field `a` and its first chunk in field
`b`, and each chunk holds 24 bytes in its last three words, eight to a word with the lowest byte
first.  The bytes of the last chunk past the length are 0, as the reader and `spellingString`
leave them and as every function here keeps them.  A string made at run time is mutable, and a
string that `symbol->string` returns is immutable and shares the chunks of the symbol's spelling,
which no procedure changes.  The mutability flag of a string or a vector that the family makes is
on its slot and on each of its chunks, and a literal's slot and chunks carry none.  A cursor into a string is a chunk and an offset from 0 to 23 in it.

`equal?`, `member`, and `assoc` compare one pair of values at each step, as the reference does,
with the pending comparisons in a fresh list, two values for each, which the procedures without
names `S_EQUALNEXT`, `S_MEMBERNEXT`, and `S_ASSOCNEXT` take as their argument.  The arguments of a
procedure are the list `args`, last first, so `x` names the last argument, `y` the one before it,
and `z` the one before that. -/

namespace Demos.Scheme.Machine.Strings

open Demos.Scheme.Machine

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (p : UInt64) : UInt64 × UInt64 :=
  if p == S_NUMBERTOSTRING || p == S_STRINGTONUMBER || p == S_MAKESTRING then (1, 2)
  else if p == S_STRING || p == S_STRINGAPPEND || p == S_VECTOR then (0, 16777216)
  else if p == S_STRINGSET || p == S_SUBSTRING || p == S_VECTORSET || p == S_MEMBERNEXT ||
      p == S_ASSOCNEXT then (3, 3)
  else if p == S_EQUAL || p == S_MEMBER || p == S_ASSOC || (S_CHARCMP ≤ p && p < S_ISSTRING) ||
      p == S_STRINGREF || (S_STRINGCMP ≤ p && p < S_STRINGAPPEND) || p == S_VECTORREF then (2, 2)
  else (1, 1)

/-- The kind word of the pairs of lists that the family builds. -/
def PAIR : UInt64 := 257

/-! ## Strings of chunks -/

/-- The word of `k` bytes `b` from the lowest, for `k` up to 8, and of 8 bytes `b` for a greater
`k`. -/
@[inline] def fillWord (b k : UInt64) : UInt64 :=
  let w := b * (72340172838076673 : UInt64)
  if k ≥ 8 then w else w &&& (((1 : UInt64) <<< (8 * k)) - 1)

/-- A fresh string of `n` bytes `b` with the mutability flag `flag` on its slot and on each of
its chunks, whose reference becomes `val`, or the outcome *out of space* when the arena lacks its
slots. -/
def newString (m : Machine) (n b flag : UInt64) : Machine :=
  let chunks := (n + 23) / 24
  if chunks ≥ freeCount m then fail m S_SPACE 0
  else
    -- the chunks from the last to the first, each linked to the next
    let st := LeanExe.loop chunks (m, NONE) fun i st =>
      let base := 24 * (chunks - 1 - i)
      let m := allocSlot st.1 (mkKind K_CHUNK CH_BYTES 0 ||| flag) st.2 (fillWord b (n - base))
        (fillWord b (if n > base + 8 then n - base - 8 else 0))
        (fillWord b (if n > base + 16 then n - base - 16 else 0))
      let v := m.val
      (m, v)
    allocSlot st.1 (mkKind K_STRING 0 0 ||| flag) n st.2 0 0

/-- The byte at offset `j` of the chunk `ch`. -/
@[inline] def chunkByte (heap : Array Slot) (ch j : UInt64) : UInt64 :=
  let s := slotAt heap ch
  let w := if j < 8 then s.b else if j < 16 then s.c else s.d
  (w >>> (8 * (j % 8))) &&& 255

/-- The chunk of the cursor after the byte at offset `j` of the chunk `ch`. -/
@[inline] def nextChunk (heap : Array Slot) (ch j : UInt64) : UInt64 :=
  if j == 23 then fa heap ch else ch

/-- The offset of the cursor after offset `j`. -/
@[inline] def nextOffset (j : UInt64) : UInt64 := if j == 23 then 0 else j + 1

/-- The chunk that holds position `i` of the string `s`. -/
@[inline] def chunkAt (heap : Array Slot) (s i : UInt64) : UInt64 :=
  LeanExe.repeatWhile (i / 24) (fb heap s) (fun _ => true) fun ch => fa heap ch

/-- The machine with the byte at offset `j` of the chunk `ch` replaced by `b`. -/
def setChunkByte (m : Machine) (ch j b : UInt64) : Machine :=
  let s := slotAt m.heap ch
  let sh := 8 * (j % 8)
  let w := if j < 8 then s.b else if j < 16 then s.c else s.d
  let w' := (w &&& ((18446744073709551615 : UInt64) ^^^ ((255 : UInt64) <<< sh))) ||| (b <<< sh)
  let s' : Slot := ⟨s.kind, s.a, if j < 8 then w' else s.b, if 8 ≤ j && j < 16 then w' else s.c,
    if 16 ≤ j then w' else s.d⟩
  { m with heap := m.heap.set! (ch >>> 3).toNat s' }

/-- The machine with `count` bytes of the string `src` from position `p0` copied into the string
`dst` from position `q0`. -/
def copyBytes (m : Machine) (src p0 dst q0 count : UInt64) : Machine :=
  let sch := chunkAt m.heap src p0
  let dch := chunkAt m.heap dst q0
  -- (machine, source chunk, source offset, destination chunk, destination offset)
  let st := LeanExe.loop count (m, sch, p0 % 24, dch, q0 % 24) fun _ st =>
    let h := st.1.heap
    let b := chunkByte h st.2.1 st.2.2.1
    let sch := nextChunk h st.2.1 st.2.2.1
    let dch := st.2.2.2.1
    let dj := st.2.2.2.2
    let dnext := nextChunk h dch dj
    let m := setChunkByte st.1 dch dj b
    (m, sch, nextOffset st.2.2.1, dnext, nextOffset dj)
  st.1

/-- The machine with the characters of the list `l` written into the string `s` from position
0, one for each byte of `s`. -/
@[inline] def fillFromList (m : Machine) (s l : UInt64) : Machine :=
  let n := fa m.heap s
  let ch0 := fb m.heap s
  -- (machine, rest of the list, chunk, offset)
  let st := LeanExe.loop n (m, l, ch0, (0 : UInt64)) fun _ st =>
    let h := st.1.heap
    let b := charCode (fa h st.2.1)
    let next := fb h st.2.1
    let dch := st.2.2.1
    let dj := st.2.2.2
    let dnext := nextChunk h dch dj
    let m := setChunkByte st.1 dch dj b
    (m, next, dnext, nextOffset dj)
  st.1

/-- The order of the strings `a` and `b`: 0 when `a` comes first, 1 when they are equal, and 2
when `b` comes first, by their bytes, folded to lower case when `ci` holds, and with a proper
prefix first. -/
def compareStrings (heap : Array Slot) (a b : UInt64) (ci : Bool) : UInt64 :=
  let la := fa heap a
  let lb := fa heap b
  let n := min la lb
  -- (position, chunk of a, chunk of b, order so far)
  let st := LeanExe.repeatWhile n ((0 : UInt64), fb heap a, fb heap b, (1 : UInt64))
    (fun st => st.1 < n && st.2.2.2 == 1)
    fun st =>
      let j := st.1 % 24
      let x := chunkByte heap st.2.1 j
      let y := chunkByte heap st.2.2.1 j
      let x := if ci then foldByte x else x
      let y := if ci then foldByte y else y
      (st.1 + 1, nextChunk heap st.2.1 j, nextChunk heap st.2.2.1 j,
        if x < y then 0 else if x > y then 2 else 1)
  if st.2.2.2 != 1 then st.2.2.2 else if la < lb then 0 else if la > lb then 2 else 1

/-- Whether the order `o` of `compareStrings` meets the relation `r`: 0 to 4 for `=`, `<`, `>`,
`<=`, and `>=`. -/
@[inline] def holds (r o : UInt64) : Bool :=
  if r == 0 then o == 1 else if r == 1 then o == 0 else if r == 2 then o == 2
  else if r == 3 then o != 2 else o != 0

/-! ## Lists and vectors -/

/-- The length of a list, and whether it is a proper list: one that reaches `()` within the
arena's number of pairs. -/
@[inline] def properCount (heap : Array Slot) (cap l : UInt64) : UInt64 × Bool :=
  let r := LeanExe.repeatWhile (cap + 1) (l, (0 : UInt64)) (fun s => isPair heap s.1)
    fun s => (fb heap s.1, s.2 + 1)
  (r.2, r.1 == NILV)

/-- The length of a list of characters, and whether it is a proper list whose elements are all
characters. -/
@[inline] def charListCount (heap : Array Slot) (cap l : UInt64) : UInt64 × Bool :=
  let r := LeanExe.repeatWhile (cap + 1) (l, (0 : UInt64))
    (fun s => isPair heap s.1 && isChar (fa heap s.1)) fun s => (fb heap s.1, s.2 + 1)
  (r.2, r.1 == NILV)

/-- Whether every element of a proper list is a pair. -/
@[inline] def allPairsOf (heap : Array Slot) (l : UInt64) : Bool :=
  LeanExe.repeatWhile 16777216 l (fun l => isPair heap l && isPair heap (fa heap l))
    (fun l => fb heap l) == NILV

/-- A fresh list of the elements of the proper list `l` in reverse order, whose reference becomes
`val`. -/
def reverseList (m : Machine) (l : UInt64) : Machine :=
  let st := LeanExe.repeatWhile 16777216 (m, l, NILV)
    (fun s => s.1.status == 0 && isPair s.1.heap s.2.1)
    fun s =>
      let x := fa s.1.heap s.2.1
      let next := fb s.1.heap s.2.1
      let m := allocSlot s.1 (mkKind K_PAIR 0 0 ||| MUTABLE) x s.2.2 0 0
      let v := m.val
      (m, next, v)
  let v := st.2.2
  let m := st.1
  { m with val := v }

/-- A fresh list of the characters of the string `s` in order, whose reference becomes `val`. -/
@[inline] def stringToList (m : Machine) (s : UInt64) : Machine :=
  let n := fa m.heap s
  let ch0 := fb m.heap s
  -- (machine, chunk, offset, first pair, last pair)
  let st := LeanExe.loop n (m, ch0, (0 : UInt64), NILV, NONE) fun _ st =>
    let h := st.1.heap
    let b := chunkByte h st.2.1 st.2.2.1
    let next := nextChunk h st.2.1 st.2.2.1
    let last := st.2.2.2.2
    let first := st.2.2.2.1
    let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| MUTABLE) (mkChar b) NILV 0 0
    let p := m.val
    let m := if last == NONE then m else setB m last p
    (m, next, nextOffset st.2.2.1, if last == NONE then p else first, p)
  let first := st.2.2.2.1
  let m := st.1
  { m with val := first }

/-- A fresh list of the elements of the vector `v` in order, whose reference becomes `val`. -/
@[inline] def vectorToList (m : Machine) (v : UInt64) : Machine :=
  let n := fa m.heap v
  let ch0 := fb m.heap v
  -- (machine, chunk, index in the chunk, first pair, last pair)
  let st := LeanExe.loop n (m, ch0, (0 : UInt64), NILV, NONE) fun _ st =>
    let s := slotAt st.1.heap st.2.1
    let r := st.2.2.1
    let x := if r == 0 then s.b else if r == 1 then s.c else s.d
    let next := if r == 2 then s.a else st.2.1
    let last := st.2.2.2.2
    let first := st.2.2.2.1
    let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| MUTABLE) x NILV 0 0
    let p := m.val
    let m := if last == NONE then m else setB m last p
    (m, next, if r == 2 then 0 else r + 1, if last == NONE then p else first, p)
  let first := st.2.2.2.1
  let m := st.1
  { m with val := first }

/-- A fresh mutable vector of `n` elements `x`, with the mutability flag on its slot and on each of
its chunks, whose reference becomes `val`, or the outcome *out of space* when the arena lacks its
slots. -/
@[inline] def newVector (m : Machine) (n x : UInt64) : Machine :=
  let chunks := (n + 2) / 3
  if chunks ≥ freeCount m then fail m S_SPACE 0
  else
    let st := LeanExe.loop chunks (m, NONE) fun i st =>
      let c := chunks - 1 - i
      let m := allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) st.2 x
        (if 3 * c + 1 < n then x else 0) (if 3 * c + 2 < n then x else 0)
      let v := m.val
      (m, v)
    allocSlot st.1 (mkKind K_VECTOR 0 0 ||| MUTABLE) n st.2 0 0

/-- A fresh mutable vector of the `n` arguments `args`, a list whose last element is first, with
the mutability flag on its slot and on each of its chunks, whose reference becomes `val`.  The
chunks are built from the last, whose elements come first in `args`. -/
@[inline] def vectorOfArgs (m : Machine) (args n : UInt64) : Machine :=
  let chunks := (n + 2) / 3
  -- (machine, rest of the arguments, the chunk after the next one to build)
  let st := LeanExe.loop chunks (m, args, NONE) fun i st =>
    let c := chunks - 1 - i
    let cnt := if 3 * c + 3 ≤ n then 3 else n - 3 * c
    let h := st.1.heap
    let l0 := st.2.1
    let x0 := fa h l0
    let l1 := fb h l0
    let x1 := if cnt ≥ 2 then fa h l1 else 0
    let l2 := if cnt ≥ 2 then fb h l1 else l1
    let x2 := if cnt ≥ 3 then fa h l2 else 0
    let l3 := if cnt ≥ 3 then fb h l2 else l2
    let e0 := if cnt == 3 then x2 else if cnt == 2 then x1 else x0
    let e1 := if cnt == 3 then x1 else if cnt == 2 then x0 else 0
    let e2 := if cnt == 3 then x0 else 0
    let next := st.2.2
    let m := allocSlot st.1 (mkKind K_CHUNK CH_VALUES 0 ||| MUTABLE) next e0 e1 e2
    let v := m.val
    (m, l3, v)
  let first := st.2.2
  allocSlot st.1 (mkKind K_VECTOR 0 0 ||| MUTABLE) n first 0 0

/-- The machine with element `i` of the vector `v` replaced by `x`. -/
@[inline] def vectorSet (m : Machine) (v i x : UInt64) : Machine :=
  let ch := LeanExe.repeatWhile (i / 3) (fb m.heap v) (fun _ => true) fun c => fa m.heap c
  let r := i % 3
  if r == 0 then setB m ch x else if r == 1 then setC m ch x else setD m ch x

/-! ## Equivalence (§6.2, §6.3) -/

/-- The comparisons that `equal?` of `a` and `b` needs after this one, before the comparisons
`rest`, as `Demos.Scheme.Semantics.Strings.equalChildren` gives them: the list, whose reference
becomes `val`, and whether `a` and `b` can be equal.  Two pairs add the comparisons of their cars
and of their cdrs, and two vectors of the same length those of their elements in order. -/
def equalChildren (m : Machine) (a b rest : UInt64) : Machine × Bool :=
  let h := m.heap
  let pairs := isPair h a && isPair h b
  let vectors := isKind h a K_VECTOR && isKind h b K_VECTOR
  let n := if vectors then fa h a else 0
  let sameLength := vectors && n == fa h b
  let strings := isKind h a K_STRING && isKind h b K_STRING
  let sameBytes := strings && compareStrings h a b false == 1
  let a1 := if pairs then fa h a else 0
  let d1 := if pairs then fb h a else 0
  let a2 := if pairs then fa h b else 0
  let d2 := if pairs then fb h b else 0
  let ca := if vectors then fb h a else 0
  let cb := if vectors then fb h b else 0
  if a == b then ({ m with val := rest }, true)
  else if pairs then
    let m := allocSlot m PAIR d2 rest 0 0
    let v := m.val
    let m := allocSlot m PAIR d1 v 0 0
    let v := m.val
    let m := allocSlot m PAIR a2 v 0 0
    let v := m.val
    let m := allocSlot m PAIR a1 v 0 0
    (m, true)
  else if sameLength then
    -- (machine, chunk of a, chunk of b, index in the chunks, first pair, last pair)
    let st := LeanExe.loop n (m, ca, cb, (0 : UInt64), NONE, NONE) fun _ st =>
      let sa := slotAt st.1.heap st.2.1
      let sb := slotAt st.1.heap st.2.2.1
      let r := st.2.2.2.1
      let x := if r == 0 then sa.b else if r == 1 then sa.c else sa.d
      let y := if r == 0 then sb.b else if r == 1 then sb.c else sb.d
      let na := if r == 2 then sa.a else st.2.1
      let nb := if r == 2 then sb.a else st.2.2.1
      let first := st.2.2.2.2.1
      let last := st.2.2.2.2.2
      let m := allocSlot st.1 PAIR y NONE 0 0
      let py := m.val
      let m := allocSlot m PAIR x py 0 0
      let px := m.val
      let m := if last == NONE then m else setB m last px
      (m, na, nb, if r == 2 then 0 else r + 1, if last == NONE then px else first, py)
    let first := st.2.2.2.2.1
    let last := st.2.2.2.2.2
    let m := st.1
    let m := if last == NONE then m else setB m last rest
    ({ m with val := if last == NONE then rest else first }, true)
  else if strings then ({ m with val := rest }, sameBytes)
  else (m, false)

/-- The machine applying the continuation `code` of `member` or `assoc` to the key `x`, the pair
`p` of the list, and the pending comparisons `wl`: the arguments `(wl p x)`, last first. -/
@[inline] def continueMember (m : Machine) (code x p wl : UInt64) : Machine :=
  let m := allocSlot m PAIR x NILV 0 0
  let v := m.val
  let m := allocSlot m PAIR p v 0 0
  let v := m.val
  let m := allocSlot m PAIR wl v 0 0
  let args := m.val
  { m with val := mkPrim code, args := args, nargs := 3, mode := APPLY }

/-- `equal?`, `member`, and `assoc` (§6.2, §6.3): the first comparison, after `member` and
`assoc` check their list as `memv` and `assv` do. -/
@[inline] def startEqual (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := fa h (fb h m.args)
  if p == S_EQUAL then
    let m := allocSlot m PAIR x NILV 0 0
    let v := m.val
    let m := allocSlot m PAIR y v 0 0
    let wl := m.val
    let m := allocSlot m PAIR wl NILV 0 0
    let args := m.val
    { m with val := mkPrim S_EQUALNEXT, args := args, nargs := 1, mode := APPLY }
  else
    let assoc := p == S_ASSOC
    let ok := (properCount h m.cap x).2 && (!assoc || allPairsOf h x)
    let pair := isPair h x
    let key := if !pair then 0 else if assoc then fa h (fa h x) else fa h x
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if !pair then { m with val := FALSE, mode := RETURN }
    else
      let m := allocSlot m PAIR key NILV 0 0
      let v := m.val
      let m := allocSlot m PAIR y v 0 0
      let wl := m.val
      continueMember m (if assoc then S_ASSOCNEXT else S_MEMBERNEXT) y x wl

/-- One comparison of `equal?`, with the pending comparisons in its argument: `#t` when none
remain, `#f` when the first two values differ, and otherwise the call on the comparisons that
remain. -/
@[inline] def equalNext (m : Machine) : Machine :=
  let h := m.heap
  let wl := fa h m.args
  let more := isPair h wl && isPair h (fb h wl)
  let a := if more then fa h wl else 0
  let b := if more then fa h (fb h wl) else 0
  let rest := if more then fb h (fb h wl) else 0
  if !more then { m with val := TRUE, mode := RETURN }
  else
    let r := equalChildren m a b rest
    let ok := r.2
    let m := r.1
    if !ok then { m with val := FALSE, mode := RETURN }
    else
      let wl := m.val
      let m := allocSlot m PAIR wl NILV 0 0
      let args := m.val
      { m with val := mkPrim S_EQUALNEXT, args := args, nargs := 1, mode := APPLY }

/-- One comparison of `member`, or of `assoc` when `assoc` holds, with the arguments `(wl p x)`:
the key `x`, the pair `p` of the list, and the pending comparisons `wl`.  When none remain, the
result is `p`, or its car for `assoc`; when the first two values differ, the comparison moves to
the next pair, or the result is `#f` at the end of the list.  The car or the cdr of a value that is
no pair, which no call from `member` or `assoc` produces, is the undefined value, as the reference's
`carVal` and `cdrVal` give it. -/
def memberNext (m : Machine) (assoc : Bool) : Machine :=
  let h := m.heap
  let wl := fa h m.args
  let p := fa h (fb h m.args)
  let x := fa h (fb h (fb h m.args))
  let more := isPair h wl && isPair h (fb h wl)
  let a := if more then fa h wl else 0
  let b := if more then fa h (fb h wl) else 0
  let rest := if more then fb h (fb h wl) else 0
  let q := if isPair h p then fb h p else UNDEF
  let qPair := isPair h q
  let key := if !qPair then 0
    else if assoc then (if isPair h (fa h q) then fa h (fa h q) else UNDEF) else fa h q
  let found := if assoc then (if isPair h p then fa h p else UNDEF) else p
  let code := if assoc then S_ASSOCNEXT else S_MEMBERNEXT
  if !isPair h wl then { m with val := found, mode := RETURN }
  else if !more then { m with val := FALSE, mode := RETURN }
  else
    let r := equalChildren m a b rest
    let ok := r.2
    let m := r.1
    if ok then
      let wl := m.val
      continueMember m code x p wl
    else if qPair then
      let m := allocSlot m PAIR key NILV 0 0
      let v := m.val
      let m := allocSlot m PAIR x v 0 0
      let wl := m.val
      continueMember m code x q wl
    else { m with val := FALSE, mode := RETURN }

/-! ## Symbols and numbers (§6.4, §6.5.6) -/

/-- Word `j` of the bytes of the string `s` of `len` bytes, with 0 past its end. -/
@[inline] def wordOf (heap : Array Slot) (s len j : UInt64) : UInt64 :=
  if 8 * j ≥ len then 0
  else if len - 8 * j ≥ 8 then stringWord heap s j
  else stringWord heap s j &&& (((1 : UInt64) <<< (8 * (len - 8 * j))) - 1)

/-- The entry of the table whose name is the bytes of the string `s` of `len` bytes, among the
keywords and the procedures, or the number of entries when no entry has that name. -/
@[inline] def stringEntry (names : Array UInt64) (heap : Array Slot) (s len : UInt64) : UInt64 :=
  let n := names.size.toUInt64 / 6
  if len > 32 then n else
  let w0 := wordOf heap s len 0
  let w1 := wordOf heap s len 1
  let w2 := wordOf heap s len 2
  let w3 := wordOf heap s len 3
  LeanExe.repeatWhile n (0 : UInt64)
    (fun i => i < n && !(names[(i * 6).toNat]! != 0 && names[(i * 6).toNat]! < 1000 &&
      names[(i * 6 + 1).toNat]! == len && names[(i * 6 + 2).toNat]! == w0 &&
      names[(i * 6 + 3).toNat]! == w1 && names[(i * 6 + 4).toNat]! == w2 &&
      names[(i * 6 + 5).toNat]! == w3))
    fun i => i + 1

/-- `string->symbol` (§6.4): the interned symbol whose spelling is the bytes of the string `s`,
without folding their case.  A new symbol's spelling is an immutable copy of the bytes, and its
keyword code and initial top-level value come from the table, as `intern` gives them to a symbol
that the reader interns. -/
@[inline] def stringToSymbol (names : Array UInt64) (m : Machine) (s : UInt64) : Machine :=
  let found := LeanExe.repeatWhile m.cap m.syms
    (fun y => y != NONE && compareStrings m.heap (fa m.heap y) s false != 1) fun y => fc m.heap y
  let len := fa m.heap s
  let n := names.size.toUInt64 / 6
  let t := stringEntry names m.heap s len
  let code := if t < n then names[(t * 6).toNat]! else 0
  let kw := if 1 ≤ code && code ≤ 20 then code else 0
  let value := if 64 ≤ code && code < 1000 then mkPrim code else UNBOUND
  if found != NONE then { m with val := found, mode := RETURN }
  else
    let m := newString m len 0 0
    let spelling := m.val
    let m := copyBytes m s 0 spelling 0 len
    let syms := m.syms
    let m := allocSlot m (mkKind K_SYMBOL kw 0) spelling value syms 0
    let y := m.val
    { m with syms := y, val := y, mode := RETURN }

/-- A fresh mutable string of the digits of the fixnum `v` in radix `r`, after a minus sign when
`v` is negative, whose reference becomes `val`: `number->string` of an exact integer (§6.5.6). -/
@[inline] def numberToString (m : Machine) (v r : UInt64) : Machine :=
  let n := fixVal v
  let neg := decide (n < 0)
  let mag := if neg then (0 - n).toUInt64 else n.toUInt64
  let nd := (LeanExe.repeatWhile 64 ((1 : UInt64), mag / r) (fun s => s.2 != 0)
    fun s => (s.1 + 1, s.2 / r)).1
  let pow := LeanExe.loop (nd - 1) (1 : UInt64) fun _ q => q * r
  let m := newString m (nd + (if neg then 1 else 0)) 0 MUTABLE
  let s := m.val
  let ch0 := fb m.heap s
  let m := if neg then setChunkByte m ch0 0 45 else m
  -- (machine, chunk, offset, power of the radix of the next digit)
  let st := LeanExe.loop nd (m, ch0, (if neg then 1 else 0), pow) fun _ st =>
    let d := (mag / st.2.2.2) % r
    let dch := st.2.1
    let dj := st.2.2.1
    let dnext := nextChunk st.1.heap dch dj
    let m := setChunkByte st.1 dch dj (if d < 10 then 48 + d else 87 + d)
    (m, dnext, nextOffset dj, st.2.2.2 / r)
  let m := st.1
  { m with val := s, mode := RETURN }

/-- The state of the recognizer of numerals after the byte `c` in radix `r`, from the state `u` of
an unsigned real (`<ureal R>` of §7.1.1), or 15 when `c` does not continue it.  The states are 0
at the start, 1 in the digits of an integer, 2 in its `#`s, 3 after a leading `.`, 4 in the digits
after a `.`, 5 in the `#`s after them, 6 after an exponent marker, 7 after its sign, 8 in its
digits, 9 after a `/`, 10 in the digits of a denominator, and 11 in its `#`s. -/
@[inline] def urealStep (u r c : UInt64) : UInt64 :=
  let digit := decide (digitValueB c < r)
  let dec := isDigitB c
  let dot := c == 46 && r == 10
  let hash := c == 35
  let slash := c == 47
  let k := foldByte c
  let marker := r == 10 && (k == 101 || k == 115 || k == 102 || k == 100 || k == 108)
  let sign := c == 43 || c == 45
  if u == 0 then (if digit then 1 else if dot then 3 else 15)
  else if u == 1 then
    (if digit then 1 else if hash then 2 else if dot then 4 else if slash then 9
      else if marker then 6 else 15)
  else if u == 2 then (if hash then 2 else if dot then 5 else if slash then 9 else if marker then 6
    else 15)
  else if u == 3 then (if dec then 4 else 15)
  else if u == 4 then (if dec then 4 else if hash then 5 else if marker then 6 else 15)
  else if u == 5 then (if hash then 5 else if marker then 6 else 15)
  else if u == 6 then (if sign then 7 else if dec then 8 else 15)
  else if u == 7 || u == 8 then (if dec then 8 else 15)
  else if u == 9 || u == 10 then (if digit then 10 else if hash && u == 10 then 11 else 15)
  else if u == 11 then (if hash then 11 else 15)
  else 15

/-- Whether an unsigned real ends in the state `u`. -/
@[inline] def urealEnds (u : UInt64) : Bool :=
  u == 1 || u == 2 || u == 4 || u == 5 || u == 8 || u == 10 || u == 11

/-- The state of the recognizer of numerals (`<complex R>` of §7.1.1) after the byte `c` in radix
`r`.  A state is `u + 16 part + 64 signed`: `part` is 0 in the first real, 1 in the real after
`@`, and 2 in an imaginary part after its sign; `u` is the state of `urealStep`, or 12 at the start
of a real and 13 after the sign of the first real or of an imaginary part; and `signed` is 1 when
the first real has a sign.  The state 48 follows the final `i`, and 255 rejects. -/
@[inline] def numeralStep (q r c : UInt64) : UInt64 :=
  let u := q &&& 15
  let part := (q >>> 4) &&& 3
  let signed := q &&& 64
  let sign := c == 43 || c == 45
  let isI := foldByte c == 105
  if q == 255 || q == 48 then 255
  else if u == 12 then
    if sign then (if part == 0 then 77 else part * 16)
    else
      let u' := urealStep 0 r c
      if u' == 15 then 255 else u' + part * 16 + signed
  else if u == 13 then
    if isI then 48
    else
      let u' := urealStep 0 r c
      if u' == 15 then 255 else u' + part * 16 + signed
  else
    let u' := urealStep u r c
    if u' != 15 then u' + part * 16 + signed
    else if !urealEnds u then 255
    else if part == 0 then
      if c == 64 then 28 else if sign then 45 else if isI && signed != 0 then 48 else 255
    else if part == 2 && isI then 48
    else 255

/-- `(string->number s r0)` (§6.5.6): `#f` for a string that is no numeral of radix `r0`, an exact
integer for a numeral of an optional sign and digits without the prefix `#i`, and otherwise the
restriction that the reader reports for the numeral. -/
@[inline] def stringToNumber (m : Machine) (s r0 : UInt64) : Machine :=
  let h := m.heap
  let len := fa h s
  -- the prefixes: (position, radix or 0, exactness: 0 none, 1 #e, 2 #i, valid)
  let pre := LeanExe.repeatWhile 2 ((0 : UInt64), (0 : UInt64), (0 : UInt64), true)
    (fun st => st.2.2.2 && st.1 + 1 < len && stringByte h s st.1 == 35)
    fun st =>
      let k := foldByte (stringByte h s (st.1 + 1))
      if k == 98 || k == 111 || k == 100 || k == 120 then
        if st.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
        else (st.1 + 2, (if k == 98 then 2 else if k == 111 then 8 else if k == 100 then 10
          else 16), st.2.2.1, true)
      else if k == 101 || k == 105 then
        if st.2.2.1 != 0 then (st.1, st.2.1, st.2.2.1, false)
        else (st.1 + 2, st.2.1, (if k == 101 then 1 else 2), true)
      else (st.1, st.2.1, st.2.2.1, false)
  let p0 := pre.1
  let r := if pre.2.1 == 0 then r0 else pre.2.1
  let ch0 := chunkAt h s p0
  -- (chunk, offset, state, magnitude of an integer's digits)
  let st := LeanExe.loop (len - p0) (ch0, p0 % 24, (12 : UInt64), (0 : UInt64)) fun _ st =>
    let c := chunkByte h st.1 st.2.1
    let q := numeralStep st.2.2.1 r c
    let mag := st.2.2.2
    let mag := if q &&& 63 == 1 then
        (if mag > Numeric.LIMIT / r then Numeric.LIMIT + Numeric.LIMIT
          else mag * r + digitValueB c)
      else mag
    (nextChunk h st.1 st.2.1, nextOffset st.2.1, q, mag)
  let q := st.2.2.1
  let mag := st.2.2.2
  let neg := p0 < len && stringByte h s p0 == 45
  let accepts := q == 48 || (((q >>> 4) &&& 3) ≤ 1 && urealEnds (q &&& 15))
  if !pre.2.2.2 || !accepts then { m with val := FALSE, mode := RETURN }
  else if q &&& 63 == 1 && pre.2.2.1 != 2 then
    if neg then
      if mag ≤ Numeric.LIMIT then { m with val := mkFix (0 - mag.toInt64), mode := RETURN }
      else fail m (S_RESTRICTION + M_RANGE) 0
    else if mag < Numeric.LIMIT then { m with val := mkFix mag.toInt64, mode := RETURN }
    else fail m (S_RESTRICTION + M_RANGE) 0
  else fail m (S_RESTRICTION + M_NUMBER) 0

/-- Whether `v` is a radix of `number->string` and `string->number`: the fixnum 2, 8, 10, or
16. -/
@[inline] def isRadix (v : UInt64) : Bool :=
  v == mkFix 2 || v == mkFix 8 || v == mkFix 10 || v == mkFix 16

/-- The procedures of symbols and the conversions between numbers and strings. -/
def applySymbols (names : Array UInt64) (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := if m.nargs == 2 then fa h (fb h m.args) else 0
  -- the conversion's first argument and its radix
  let first := if m.nargs == 2 then y else x
  let radix := if m.nargs == 2 then x else mkFix 10
  let spelling := if isKind h x K_SYMBOL then fa h x else 0
  let len := fa h spelling
  let chunk := fb h spelling
  let isSym := isKind h x K_SYMBOL
  let isStr := isKind h first K_STRING
  if p == S_ISSYMBOL then { m with val := boolV isSym, mode := RETURN }
  else if p == S_SYMBOLTOSTRING then
    if !isSym then fail m (S_ERROR + M_TYPE) 0
    else
      let m := allocSlot m (mkKind K_STRING 0 0) len chunk 0 0
      let v := m.val
      { m with val := v, mode := RETURN }
  else if p == S_STRINGTOSYMBOL then
    if !isStr then fail m (S_ERROR + M_TYPE) 0 else stringToSymbol names m x
  else if p == S_NUMBERTOSTRING then
    if !isFix first || !isRadix radix then fail m (S_ERROR + M_TYPE) 0
    else numberToString m first (fixVal radix).toUInt64
  else if !isStr || !isRadix radix then fail m (S_ERROR + M_TYPE) 0
  else stringToNumber m first (fixVal radix).toUInt64

/-! ## Characters (§6.6) -/

/-- The procedures of characters. -/
def applyChars (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := if m.nargs == 2 then fa h (fb h m.args) else 0
  let c := charCode x
  if p == S_ISCHAR then { m with val := boolV (isChar x), mode := RETURN }
  else if p == S_INTEGERTOCHAR then
    if isFix x && 0 ≤ fixVal x && fixVal x < 128 then
      { m with val := mkChar (fixVal x).toUInt64, mode := RETURN }
    else fail m (S_ERROR + M_TYPE) 0
  else if p ≥ S_CHARCMP then
    if !isChar x || !isChar y then fail m (S_ERROR + M_TYPE) 0
    else
      let q := p - S_CHARCMP
      let a := if q ≥ 5 then foldByte (charCode y) else charCode y
      let b := if q ≥ 5 then foldByte c else c
      { m with val := boolV (holds (q % 5) (if a < b then 0 else if a == b then 1 else 2)),
               mode := RETURN }
  else if !isChar x then fail m (S_ERROR + M_TYPE) 0
  else
    let v :=
      if p == S_ISALPHABETIC then boolV (isLetterB c)
      else if p == S_ISNUMERIC then boolV (isDigitB c)
      else if p == S_ISWHITESPACE then boolV (isWhite c)
      else if p == S_ISUPPERCASE then boolV (65 ≤ c && c ≤ 90)
      else if p == S_ISLOWERCASE then boolV (97 ≤ c && c ≤ 122)
      else if p == S_CHARTOINTEGER then mkFix c.toInt64
      else if p == S_CHARUPCASE then mkChar (if 97 ≤ c && c ≤ 122 then c - 32 else c)
      else mkChar (foldByte c)
    { m with val := v, mode := RETURN }

/-! ## Strings (§6.7) -/

/-- The procedures of strings that build no string: `string?`, `string-length`, `string-ref`,
`string-set!`, and the comparisons.  An argument of the wrong type is an error, then an index out
of range, then a store into an immutable string. -/
def applyStringReads (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := if m.nargs ≥ 2 then fa h (fb h m.args) else 0
  let z := if m.nargs == 3 then fa h (fb h (fb h m.args)) else 0
  let isStr := isKind h x K_STRING
  let len := if isStr then fa h x else 0
  if p == S_ISSTRING then { m with val := boolV isStr, mode := RETURN }
  else if p == S_STRINGLENGTH then
    if isStr then { m with val := mkFix len.toInt64, mode := RETURN }
    else fail m (S_ERROR + M_TYPE) 0
  else if p == S_STRINGREF then
    let ok := isKind h y K_STRING && isFix x
    let ylen := if ok then fa h y else 0
    let k := (fixVal x).toUInt64
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if fixVal x < 0 || k ≥ ylen then fail m (S_ERROR + M_INDEX) 0
    else
      let b := stringByte h y k
      { m with val := mkChar b, mode := RETURN }
  else if p == S_STRINGSET then
    let ok := isKind h z K_STRING && isFix y && isChar x
    let zlen := if ok then fa h z else 0
    let k := (fixVal y).toUInt64
    let mutable := isMutable h z
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if fixVal y < 0 || k ≥ zlen then fail m (S_ERROR + M_INDEX) 0
    else if !mutable then fail m (S_ERROR + M_IMMUTABLE) 0
    else
      let ch := chunkAt h z k
      let m := setChunkByte m ch (k % 24) (charCode x)
      { m with val := UNSPEC, mode := RETURN }
  else if !isStr || !isKind h y K_STRING then fail m (S_ERROR + M_TYPE) 0
  else
    let q := p - S_STRINGCMP
    let v := boolV (holds (q % 5) (compareStrings h y x (decide (q ≥ 5))))
    { m with val := v, mode := RETURN }

/-- The procedures of strings that build a fresh mutable string or list: `string->list`,
`list->string`, `make-string`, `string`, `substring`, and `string-append`. -/
def applyStringBuilds (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := if m.nargs ≥ 2 then fa h (fb h m.args) else 0
  let z := if m.nargs == 3 then fa h (fb h (fb h m.args)) else 0
  let args := m.args
  if p == S_STRINGTOLIST then
    if isKind h x K_STRING then
      let m := stringToList m x
      { m with mode := RETURN }
    else fail m (S_ERROR + M_TYPE) 0
  else if p == S_LISTTOSTRING || p == S_STRING then
    let r := charListCount h m.cap (if p == S_STRING then args else x)
    if !r.2 then fail m (S_ERROR + M_TYPE) 0
    else
      let m := if p == S_STRING then reverseList m args else { m with val := x }
      let l := m.val
      let m := newString m r.1 0 MUTABLE
      let s := m.val
      let m := fillFromList m s l
      { m with val := s, mode := RETURN }
  else if p == S_MAKESTRING then
    let k := if m.nargs == 2 then y else x
    let fill := if m.nargs == 2 then charCode x else 32
    if !isFix k || (m.nargs == 2 && !isChar x) || fixVal k < 0 then fail m (S_ERROR + M_TYPE) 0
    else
      let m := newString m (fixVal k).toUInt64 fill MUTABLE
      { m with mode := RETURN }
  else if p == S_SUBSTRING then
    let ok := isKind h z K_STRING && isFix y && isFix x
    let zlen := if ok then fa h z else 0
    let a := fixVal y
    let b := fixVal x
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if a < 0 || a > b || b.toUInt64 > zlen then fail m (S_ERROR + M_INDEX) 0
    else
      let n := (b - a).toUInt64
      let m := newString m n 0 MUTABLE
      let s := m.val
      let m := copyBytes m z a.toUInt64 s 0 n
      { m with val := s, mode := RETURN }
  else
    -- `string-append`: every argument a string, and their total length
    let strs := LeanExe.repeatWhile 16777216 (args, (0 : UInt64), true)
      (fun s => s.2.2 && isPair h s.1)
      fun s =>
        let v := fa h s.1
        (fb h s.1, s.2.1 + (if isKind h v K_STRING then fa h v else 0), isKind h v K_STRING)
    let total := strs.2.1
    if !strs.2.2 then fail m (S_ERROR + M_TYPE) 0
    else
      let m := newString m total 0 MUTABLE
      let dst := m.val
      -- the arguments, last first, end at the positions from the end
      let st := LeanExe.repeatWhile 16777216 (m, args, total)
        (fun s => s.1.status == 0 && isPair s.1.heap s.2.1)
        fun s =>
          let src := fa s.1.heap s.2.1
          let next := fb s.1.heap s.2.1
          let n := fa s.1.heap src
          let m := copyBytes s.1 src 0 dst (s.2.2 - n) n
          (m, next, s.2.2 - n)
      let m := st.1
      { m with val := dst, mode := RETURN }

/-! ## Vectors (§6.8) -/

/-- The procedures of vectors beyond `vector?` and `list->vector`.  An argument of the wrong type
is an error, then an index out of range, then a store into an immutable vector. -/
def applyVectors (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let y := if m.nargs ≥ 2 then fa h (fb h m.args) else 0
  let z := if m.nargs == 3 then fa h (fb h (fb h m.args)) else 0
  let isVec := isKind h x K_VECTOR
  let args := m.args
  if p == S_MAKEVECTOR then
    if !isFix x || fixVal x < 0 then fail m (S_ERROR + M_TYPE) 0
    else
      let m := newVector m (fixVal x).toUInt64 UNSPEC
      { m with mode := RETURN }
  else if p == S_VECTORLENGTH then
    let n := if isVec then fa h x else 0
    if isVec then { m with val := mkFix n.toInt64, mode := RETURN }
    else fail m (S_ERROR + M_TYPE) 0
  else if p == S_VECTORTOLIST then
    if isVec then
      let m := vectorToList m x
      { m with mode := RETURN }
    else fail m (S_ERROR + M_TYPE) 0
  else if p == S_VECTOR then
    let n := m.nargs
    let m := vectorOfArgs m args n
    { m with mode := RETURN }
  else if p == S_VECTORREF then
    let ok := isKind h y K_VECTOR && isFix x
    let ylen := if ok then fa h y else 0
    let k := (fixVal x).toUInt64
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if fixVal x < 0 || k ≥ ylen then fail m (S_ERROR + M_INDEX) 0
    else
      let v := vectorRef h y k
      { m with val := v, mode := RETURN }
  else
    let ok := isKind h z K_VECTOR && isFix y
    let zlen := if ok then fa h z else 0
    let k := (fixVal y).toUInt64
    let mutable := isMutable h z
    if !ok then fail m (S_ERROR + M_TYPE) 0
    else if fixVal y < 0 || k ≥ zlen then fail m (S_ERROR + M_INDEX) 0
    else if !mutable then fail m (S_ERROR + M_IMMUTABLE) 0
    else
      let m := vectorSet m z k x
      { m with val := UNSPEC, mode := RETURN }

/-! ## The family's dispatch -/

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity.  `string->symbol`
reads the table of names.  The compile lists this function under a name of its own, since the
declarations that `verified_compile` generates for a listed function and its export take the last
component of its name, which `Numeric.apply` already has. -/
def stringsApply (names : Array UInt64) (m : Machine) (p : UInt64) : Machine :=
  if p ≤ S_ASSOC then startEqual m p
  else if p ≤ S_STRINGTONUMBER then applySymbols names m p
  else if p < S_ISSTRING then applyChars m p
  else if p == S_STRINGTOLIST || (S_LISTTOSTRING ≤ p && p ≤ S_STRING) || p == S_SUBSTRING ||
      p == S_STRINGAPPEND then applyStringBuilds m p
  else if p < S_MAKEVECTOR then applyStringReads m p
  else if p ≤ S_VECTORSET then applyVectors m p
  else if p == S_EQUALNEXT then equalNext m
  else if p == S_MEMBERNEXT then memberNext m false
  else if p == S_ASSOCNEXT then memberNext m true
  else fail m (S_ERROR + M_NOTPROC) 0

/-- The family's application, which `applyPrim` reaches for the codes of its range. -/
@[inline] def apply (names : Array UInt64) (m : Machine) (p : UInt64) : Machine :=
  stringsApply names m p

end Demos.Scheme.Machine.Strings
