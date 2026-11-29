module

public import Demos.Scheme.Machine.Numeric

@[expose] public section

/-! The reader of the executable interpreter: one token at each step of the machine, with the
data under construction in frames of the arena, so no traversal depends on the host's stack.  The
reader builds the program's text as immutable data (§3.5): quotations denote it, and `quote`
allocates nothing.  It detects each error at the offset where the reference reader
(`Demos.Scheme.Semantics.readProgram`) detects it, in the same order of tests.

A list frame holds its first pair, its last pair, and a state: 0 before a dot, 1 after a dot,
and 2 after the datum that follows the dot.  A vector frame holds the list of its elements, and an
abbreviation frame its symbol.  A list frame and an abbreviation frame hold in their count the
location of their first token, which the first pair of the datum receives, and a cell of the
program's data holds the location of its datum.

The procedure `read`, an interactive session's next form, and `load` read the bytes of the input
port `inPort`, which the input buffer holds, above a frame `R_BASE`, whose field `b` is 0 for
`read`, 1 for the session's form, and 2 for `load`, under the flag `F_PORTREAD`.  `read` and the
session's form read one datum; `load` reads every datum to the end of the file into the program's
data.  Before its end, a port's input may end inside a token, so a step that finds no whole token
after the offset requests more input and runs again after the reply (`tokenReady`); at its end,
the reader reads as it reads a program.  The datum of `read` has fresh mutable storage, under the
flag `MUTABLE` (§6.10.2).  Each step records the line and the column of its token in `tloc` and in
`loc`. -/

namespace Demos.Scheme.Machine

def R_LIST : UInt64 := 1
def R_VEC : UInt64 := 2
def R_ABBREV : UInt64 := 3
def R_BASE : UInt64 := 4

/-- The largest input buffer of a session, and the most bytes that one read request accepts. -/
def MAXIN : UInt64 := 16777216
def READ_MAX : UInt64 := 65536

/-- The line and the column, in the high and the low half of `lc`, after the bytes from `p` before
`q`: a line feed starts the next line at column 1. -/
def advanceLoc (src : LeanExe.Bytes) (lc p q : UInt64) : UInt64 :=
  LeanExe.loop (q - p) lc fun i lc =>
    if src.get (p + i) == 10 then (((lc >>> 32) + 1) <<< 32) ||| 1 else lc + 1

/-- The location of the datum `d`: that of a list's first pair, or the token's `tl`. -/
@[inline] def datumLoc (heap : Array Slot) (tl d : UInt64) : UInt64 :=
  if isPair heap d then countOf (slotAt heap d).kind else tl

/-- Whether the string from `q`, after its opening double quote, has its closing double quote in
the input. -/
def stringEnds (src : LeanExe.Bytes) (q : UInt64) : Bool :=
  (LeanExe.repeatWhile src.size (q, false) (fun s => !s.2 && s.1 < src.size) fun s =>
    let c := src.get s.1
    if c == 34 then (s.1, true) else if c == 92 then (s.1 + 2, false) else (s.1 + 1, false)).2

/-- Whether the input from `p` holds a whole token, whose last byte the input fixes, so that more
input would not change the reader's step at `p`. -/
def tokenReady (src : LeanExe.Bytes) (p : UInt64) : Bool :=
  let n := src.size
  if p ≥ n then false
  else
    let c := src.get p
    if c == 40 || c == 41 || c == 39 || c == 96 then true
    else if c == 44 then p + 1 < n
    else if c == 34 then stringEnds src (p + 1)
    else if c == 35 then
      if p + 1 ≥ n then false
      else if src.get (p + 1) == 40 then true
      else if src.get (p + 1) == 92 then p + 2 < n && tokenEnd src (p + 3) < n
      else tokenEnd src p < n
    else tokenEnd src p < n

/-- Whether `v` is an input port or an output port: a console port or a file port. -/
@[inline] def isInPort (heap : Array Slot) (v : UInt64) : Bool :=
  v == CINV || (isKind heap v K_PORT && subAt heap v == PORT_IN)

@[inline] def isOutPort (heap : Array Slot) (v : UInt64) : Bool :=
  v == COUTV || (isKind heap v K_PORT && subAt heap v == PORT_OUT)

/-- The identity of the port `v`. -/
@[inline] def portId (heap : Array Slot) (v : UInt64) : UInt64 :=
  if v == CINV then PORT_CIN else if v == COUTV then PORT_COUT else fa heap v

/-- Whether the port `v` is closed. -/
@[inline] def portClosed (m : Machine) (v : UInt64) : Bool :=
  if v == CINV then m.flags &&& F_CIN_CLOSED != 0
  else if v == COUTV then m.flags &&& F_COUT_CLOSED != 0
  else fb m.heap v &&& P_CLOSED != 0

/-- Whether the input of the input port `v` has ended. -/
@[inline] def portEof (m : Machine) (v : UInt64) : Bool :=
  if v == CINV then m.flags &&& F_CIN_EOF != 0 else fb m.heap v &&& P_EOF != 0

/-- The request for more bytes of the input port `inPort`, after whose reply the phase `next` runs
again, or the outcome *out of space* when the input buffer holds `MAXIN` bytes. -/
def inputRequest (src : LeanExe.Bytes) (m : Machine) (next : UInt64) : Machine :=
  let keep := src.size - m.pos
  let id := portId m.heap m.inPort
  if keep ≥ MAXIN then fail m S_SPACE 0
  else
    { m with
      req := R_READ
      reqPort := id
      reqStart := 0
      reqLen := min READ_MAX (MAXIN - keep)
      reqMode := next
      mode := WAIT }

/-- The machine with `d` appended to the list of the frame `fr`, or to the program's data when
`fr` is `NONE`.  `forms` holds the program's first pair and `aux` its last.  The first pair of a
list receives the list's location, and a cell of the program's data its datum's. -/
def appendElem (m : Machine) (fr d : UInt64) : Machine :=
  let l := if fr == NONE then datumLoc m.heap m.tloc d
    else if fb m.heap fr == NONE then countOf (slotAt m.heap fr).kind else 0
  let flag := if fr == NONE then 0 else m.flags &&& MUTABLE
  let m := allocSlot m (mkKind K_PAIR 0 l ||| flag) d NILV 0 0
  let r := m.val
  if fr == NONE then
    let m := if m.forms == NONE then { m with forms := r } else setB m m.aux r
    { m with aux := r }
  else
    let m := if fb m.heap fr == NONE then setB m fr r else setB m (fc m.heap fr) r
    setC m fr r

/-- The flags without those of a read from a port. -/
@[inline] def portFlags (flags : UInt64) : UInt64 := flags - (flags &&& (F_PORTREAD ||| MUTABLE))

/-- The datum `d` read above the frame `R_BASE` `fr`: the value of `read`, an interactive session's
next form, which runs as a program of one datum, or a datum of the file that `load` reads, which
joins the program's data. -/
def baseDeliver (m : Machine) (fr d : UInt64) : Machine :=
  let next := fa m.heap fr
  let kind := fb m.heap fr
  let dl := datumLoc m.heap m.tloc d
  if kind == 2 then appendElem m NONE d
  else
    let m := { m with k := next, flags := portFlags m.flags }
    if kind == 1 then
      let m := allocSlot m (mkKind K_PAIR 0 dl) d NILV 0 0
      { m with forms := m.val, mode := TOP }
    else { m with val := d, mode := RETURN }

/-- The end of the port's input at the frame `R_BASE` `fr` after the atmosphere before `p`: the
end-of-file object as the value of `read`, the end of an interactive session, whose outcome is the
status byte 0 alone, or the end of the file that `load` reads. -/
def baseEnd (m : Machine) (fr p : UInt64) : Machine :=
  let next := fa m.heap fr
  let kind := fb m.heap fr
  let m := { m with k := next, flags := portFlags m.flags, pos := p }
  if kind == 1 then { m with out := m.out.set! (0 : UInt64).toNat 0, outLen := 1, mode := DONE }
  else if kind == 2 then { m with mode := LOADEND }
  else { m with val := EOFV, mode := RETURN }

/-- The machine after the datum `d` is complete: each abbreviation frame on top becomes the list
of its symbol and the datum, and the result joins the list frame, the vector frame, or the
program's data below them. -/
def deliver (m : Machine) (d : UInt64) : Machine :=
  let flag := m.flags &&& MUTABLE
  let st := LeanExe.repeatWhile m.cap (m, d)
    (fun st => st.1.status == 0 && st.1.k != NONE && subAt st.1.heap st.1.k == R_ABBREV)
    fun st =>
      let fr := st.1.k
      let l := countOf (slotAt st.1.heap fr).kind
      let m := allocSlot st.1 (mkKind K_PAIR 0 0 ||| flag) st.2 NILV 0 0
      let m := allocSlot m (mkKind K_PAIR 0 l ||| flag) (fb m.heap fr) m.val 0 0
      let next := fa m.heap fr
      let v := m.val
      ({ m with k := next }, v)
  let m := st.1
  let fr := m.k
  if fr != NONE && subAt m.heap fr == R_LIST && fd m.heap fr == 1 then
    setD (setB m (fc m.heap fr) st.2) fr 2
  else if fr != NONE && subAt m.heap fr == R_BASE then baseDeliver m fr st.2
  else appendElem m fr st.2

/-- The string after the double quote at `p - 1` (§6.7): the offset after its closing quote and
its object, or the read error at the first excluded byte, at a backslash before another byte than
`"` or `\`, or at the end of the input. -/
def readString (src : LeanExe.Bytes) (m : Machine) (p : UInt64) : Machine :=
  -- (offset, count, error status, error offset)
  let scan := LeanExe.repeatWhile src.size (p, (0 : UInt64), (0 : UInt64), (0 : UInt64))
    (fun s => s.2.2.1 == 0 && s.1 < src.size && src.get s.1 != 34)
    fun s =>
      let c := src.get s.1
      if c == 92 then
        if s.1 + 1 ≥ src.size then (s.1, s.2.1, S_READ + M_INCOMPLETE, s.1 + 1)
        else if src.get (s.1 + 1) == 34 || src.get (s.1 + 1) == 92 then
          (s.1 + 2, s.2.1 + 1, 0, 0)
        else (s.1, s.2.1, S_READ + M_STRING, s.1)
      else if c ≥ 128 then (s.1, s.2.1, S_READ + M_BYTE, s.1)
      else (s.1 + 1, s.2.1 + 1, 0, 0)
  if scan.2.2.1 != 0 then fail m scan.2.2.1 scan.2.2.2
  else if scan.1 ≥ src.size then fail m (S_READ + M_INCOMPLETE) src.size
  else
    let n := scan.2.1
    let chunks := (n + 23) / 24
    -- the chunks from the first, each filled with 24 bytes of the string and linked from the
    -- previous one: (machine, source offset, first chunk, last chunk)
    let st := LeanExe.loop chunks (m, p, NONE, NONE) fun c st =>
      let w := LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64), st.2.1) fun j acc =>
        let b := LeanExe.loop 8 ((0 : UInt64), acc.2.2.2) fun i bs =>
          if 24 * c + 8 * j + i < n then
            let q := bs.2
            let byte := if src.get q == 92 then src.get (q + 1) else src.get q
            (bs.1 ||| (byte <<< (8 * i)), if src.get q == 92 then q + 2 else q + 1)
          else bs
        if j == 0 then (b.1, acc.2.1, acc.2.2.1, b.2)
        else if j == 1 then (acc.1, b.1, acc.2.2.1, b.2)
        else (acc.1, acc.2.1, b.1, b.2)
      let m := allocSlot st.1 (mkKind K_CHUNK CH_BYTES 0) NONE w.1 w.2.1 w.2.2.1
      let r := m.val
      let m := if st.2.2.2 == NONE then m else setA m st.2.2.2 r
      (m, w.2.2.2, (if st.2.2.1 == NONE then r else st.2.2.1), r)
    let flag := st.1.flags &&& MUTABLE
    let m := allocSlot st.1 (mkKind K_STRING 0 0 ||| flag) n st.2.2.1 0 0
    deliver { m with pos := scan.1 + 1 } m.val

/-- The token after `#` at `p`, which neither `(` nor `\` follows: a boolean or a prefixed
numeral. -/
def readHash (src : LeanExe.Bytes) (m : Machine) (p : UInt64) : Machine :=
  let e := tokenEnd src p
  let bad := firstBadByte src p e
  if bad < e then fail m (S_READ + M_BYTE) bad
  else
    let k := foldByte (src.get (p + 1))
    if e == p + 2 && k == 116 then deliver { m with pos := e } TRUE
    else if e == p + 2 && k == 102 then deliver { m with pos := e } FALSE
    else if e ≥ p + 2 && (k == 98 || k == 111 || k == 100 || k == 120 || k == 101 || k == 105)
    then
      let r := Numeric.readNumeral src p e
      if r.1 == 0 then deliver { m with pos := e } r.2 else fail m r.1 r.2
    else fail m (S_READ + M_HASH) p

/-- The character after `#\` at `p - 2` (§6.6): the byte at `p`, or the name `space` or
`newline` that the bytes from `p` spell. -/
def readChar (src : LeanExe.Bytes) (m : Machine) (p : UInt64) : Machine :=
  if p ≥ src.size then fail m (S_READ + M_INCOMPLETE) p
  else
    let c := src.get p
    if c ≥ 128 then fail m (S_READ + M_BYTE) p
    else
      let e := tokenEnd src (p + 1)
      if e == p + 1 then deliver { m with pos := e } (mkChar c)
      else
        let bad := firstBadByte src (p + 1) e
        if bad < e then fail m (S_READ + M_BYTE) bad
        else
          let w := sourceWord src p e 0
          if e == p + 5 && w == 435459027059 then deliver { m with pos := e } (mkChar 32)
          else if e == p + 7 && w == 28550371718161774 then deliver { m with pos := e } (mkChar 10)
          else fail m (S_READ + M_CHARNAME) (p - 2)

/-- An atom from `p` that begins with neither a parenthesis, a quote, a double quote, nor `#`: a
peculiar identifier, a numeral, or an identifier (§7.1.1). -/
def readAtom (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) (p : UInt64) : Machine :=
  let e := tokenEnd src p
  let bad := firstBadByte src p e
  if bad < e then fail m (S_READ + M_BYTE) bad
  else
    let c := src.get p
    let len := e - p
    let peculiar := (len == 1 && (c == 43 || c == 45)) ||
      (len == 3 && c == 46 && src.get (p + 1) == 46 && src.get (p + 2) == 46)
    if peculiar || (isInitialB c && allSubsequent src p e) then
      let m := intern names src m 0 p e len
      deliver { m with pos := e } m.val
    else if isDigitB c || c == 43 || c == 45 || c == 46 then
      let r := Numeric.readNumeral src p e
      if r.1 == 0 then deliver { m with pos := e } r.2 else fail m r.1 r.2
    else fail m (S_READ + M_TOKEN) p

/-- The `)` at `p`. -/
def readClose (m : Machine) (p : UInt64) : Machine :=
  let fr := m.k
  if fr == NONE then fail m (S_READ + M_CLOSE) p
  else
    let sub := subAt m.heap fr
    if sub == R_LIST then
      if fd m.heap fr == 1 then fail m (S_READ + M_CLOSE) p
      else
        let d := if fb m.heap fr == NONE then NILV else fb m.heap fr
        let next := fa m.heap fr
        deliver { m with k := next, pos := p + 1 } d
    else if sub == R_VEC then
      let lst := if fb m.heap fr == NONE then NILV else fb m.heap fr
      let next := fa m.heap fr
      let flag := m.flags &&& MUTABLE
      let m := listToVector { m with k := next, pos := p + 1 } lst flag
      deliver m m.val
    else fail m (S_READ + M_CLOSE) p

/-- One token of the program or of the console input.  At the end of the input the program's data
are complete, a read from the console reaches the end of the file, or a datum is incomplete. -/
def readStep (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) : Machine :=
  let p := skipAtmosphere src m.pos
  if m.flags &&& F_PORTREAD != 0 && !portEof m m.inPort && !tokenReady src p then
    inputRequest src m READ
  else
    let lc := advanceLoc src m.lcol m.lpos p
    let tl := packLoc (lc >>> 32) (lc &&& 4294967295)
    let m := { m with lcol := lc, lpos := p, tloc := tl, loc := tl }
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

end Demos.Scheme.Machine
