module

public import Demos.Scheme.Machine.Run
public import Demos.Scheme.Machine.Names
public import Demos.Scheme.Semantics.Datum

@[expose] public section

/-! The case executable's resource cases and checks of the collector, which
`TestSupport.Scheme.Cases.cases` runs after those of the ports family.  The checks print nothing on
success, and each failure prints a line to the standard error.

`checkedRun` runs the steps of `runWith` one at a time and checks the machine after every collection
with `faults`: the slots in use below `top` are exactly those that the roots of the mode reach
through the traced fields, no traced word refers to a free slot or to a slot at or above `top`, no
mark remains and the mark stack is empty, every symbol in use is interned, and the free list holds
every free slot once, in ascending order, with its length in `nfree`.  Each program of the case
lists and of `loops` runs in mode 2 with a collection at every boundary of the evaluator's modes,
and then in an arena of twice the most slots in use after any step of that run, with the collections
of `runStep`, and both runs must give the outcome of the arena of 65,536 slots.  The reader and the
expander never collect, so the arena must also hold their allocations between two boundaries of the
evaluator, and that run's most slots in use bound them.  The arena has at least 8 slots, so that it
holds slots 2 to 6, which the words of the constants from `()` to the end-of-file object index: the
machine reads some of them as fields, such as field `a` of `()` when it returns to the frame `E_TOP`
of a program without forms.  The space checks find the least arena that completes a program, by
trying each arena from 1 up, for several sizes of the same loop, and require the same least arena
for each size. -/

namespace TestSupport.Scheme.Cases.Collector

open Demos.Scheme.Machine
open Demos.Scheme.Semantics (bytes)

/-- The faults of the machine `m` right after a collection, at most one for each check. -/
def faults (m : Machine) : List String := Id.run do
  let top := m.top.toNat
  let h := m.heap
  let mut out : List String := []
  let mut work : List UInt64 := [m.k]
  if m.mode == EVAL then work := m.x :: m.env :: work
  if m.mode == RETURN || m.mode == APPLY then work := m.val :: work
  if m.mode == APPLY then work := m.args :: work
  -- the chain of interned symbols, whose symbols with the flag `ASSIGNED` are roots
  let mut interned : Array Bool := Array.replicate top false
  let mut y := m.syms
  while y != NONE do
    let i := (y >>> 3).toNat
    if !isRef y || i == 0 || i ≥ top || interned[i]! || kindByte h[i]!.kind != K_SYMBOL then
      out := s!"the chain of interned symbols reaches the word {y}" :: out
      break
    interned := interned.set! i true
    if h[i]!.kind &&& ASSIGNED != 0 then work := y :: work
    y := h[i]!.c
  -- the slots that the roots reach through the traced fields
  let mut seen : Array Bool := Array.replicate top false
  let mut above := false
  repeat
    match work with
    | [] => break
    | w :: rest =>
      work := rest
      let i := (w >>> 3).toNat
      if isRef w && i != 0 then
        if i ≥ top then above := true
        else if !seen[i]! then
          seen := seen.set! i true
          let s := h[i]!
          let t := tracedFields s.kind
          if t &&& 1 != 0 then work := s.a :: work
          if t &&& 2 != 0 then work := s.b :: work
          if t &&& 4 != 0 then work := s.c :: work
          if t &&& 8 != 0 then work := s.d :: work
  if above then out := s!"a root or a traced field refers to a slot at or above top {top}" :: out
  let mut free := 0
  let mut marked := 0
  let mut unreached := 0
  let mut dangling := 0
  let mut lost := 0
  for i in [1:top] do
    let s := h[i]!
    let used := kindByte s.kind != 0
    if s.kind &&& MARKED != 0 then marked := marked + 1
    if used && !seen[i]! then unreached := unreached + 1
    if !used && seen[i]! then dangling := dangling + 1
    if used && kindByte s.kind == K_SYMBOL && !interned[i]! then lost := lost + 1
    if !used then free := free + 1
  if marked != 0 then out := s!"{marked} slots keep their marks" :: out
  let depth := m.out[m.outCap.toNat]!
  if depth != 0 then out := s!"the mark stack holds {depth} slots" :: out
  if unreached != 0 then out := s!"{unreached} slots in use are unreachable" :: out
  if dangling != 0 then out := s!"{dangling} free slots are reachable" :: out
  if lost != 0 then out := s!"{lost} symbols in use are not interned" :: out
  let mut f := m.free
  let mut n := 0
  let mut last := 0
  while f != NONE do
    let i := (f >>> 3).toNat
    if !isRef f || i ≤ last || i ≥ top || kindByte h[i]!.kind != 0 then
      out := s!"the free list reaches the word {f}" :: out
      break
    last := i
    n := n + 1
    f := h[i]!.a
  if n != free || m.nfree.toNat != free then
    out := s!"the free list holds {n} slots and nfree is {m.nfree}, with {free} free slots" :: out
  return out

/-- The output buffer of the checked runs. -/
def outCap : UInt64 := 65536

/-- The result of `checkedRun`: the outcome's bytes, the number of collections, the most slots in
use after any step, and the faults of the first collection that has any. -/
structure Checked where
  outcome : List UInt8
  collections : Nat
  most : Nat
  faults : List String

/-- The run of `runWith names 2 cap outCap fuel` on `src`, one step at a time, with the check of
each collection: with `force`, a collection before every step of `EVAL`, `RETURN`, and `APPLY`,
and otherwise the collections of `runStep`. -/
def checkedRun (force : Bool) (cap fuel : UInt64) (src : List UInt8) : Checked := Id.run do
  let b : LeanExe.Bytes := ⟨⟨src.toArray⟩⟩
  let mut m := initMachine H_RUN cap outCap 2
  let mut n : UInt64 := 0
  let mut count := 0
  let mut most := 0
  let mut errs : List String := []
  while n < fuel && m.status == 0 && m.mode != DONE do
    let mode := m.mode
    if (mode == EVAL || mode == RETURN || mode == APPLY) && (force || collectDue m) then
      let c := collect m
      count := count + 1
      errs := faults c
      if !errs.isEmpty then break
      m := step names b c
    else m := step names b m
    most := max most (m.top.toNat - 1 - m.nfree.toNat)
    n := n + 1
  return ⟨(finish names (outSize outCap) m).data.toList, count, most, errs⟩

/-- The outcome of `runWith` in mode 2 with the output buffer of the checked runs. -/
def outcome (cap fuel : UInt64) (src : List UInt8) : List UInt8 :=
  (runWith names 2 cap outCap fuel ⟨⟨src.toArray⟩⟩).data.toList

/-- The least arena of at most `hi` slots in which `src` gives the outcome `want`, by trying each
arena from 1 up. -/
def leastArena (fuel hi : UInt64) (src : List UInt8) (want : List UInt8) : Option UInt64 :=
  (List.range hi.toNat).find? (fun c => outcome (c + 1).toUInt64 fuel src == want) |>.map
    fun c => (c + 1).toUInt64

/-- The tail loop of the design's statement A, for `n` iterations. -/
def tailLoop (n : Nat) : String :=
  s!"(define loop (lambda (n acc) (if (= n 0) acc (loop (- n 1) (+ acc 1))))) (loop {n} 0)"

/-- The tail loop with its call wrapped in `(+ 0 …)`, which keeps a frame for each pending call. -/
def wrappedLoop (n : Nat) : String :=
  s!"(define loop (lambda (n acc) (if (= n 0) acc (+ 0 (loop (- n 1) (+ acc 1)))))) (loop {n} 0)"

/-- A loop that interns the symbol of a fresh string at each of its `n` iterations. -/
def symbolLoop (n : Nat) : String :=
  "(define f (lambda (i) (if (= i 0) 'done (begin (string->symbol (number->string i)) " ++
    s!"(f (- i 1)))))) (f {n})"

/-- An escape out of `map`, after which a loop extends the tail of the mapped list with
`set-cdr!` and drops the earlier pairs, for `n` iterations. -/
def growLoop (n : Nat) : String :=
  "(define grow (lambda (p n) (if (= n 0) 'done (let ((q (list n))) (set-cdr! p q) " ++
    "(grow q (- n 1)))))) (define l (list 0 0)) " ++
    "(call-with-current-continuation (lambda (k) (map (lambda (x) (k 0)) l))) " ++
    s!"(let ((p (cdr l))) (set! l 0) (grow p {n}))"

/-- The resource cases of the collector, with the export's arguments `cap`, `outCap`, and `fuel`,
and the expected bytes: the tail loop in 1,024 slots, the wrapped loop and a list longer than the
arena out of space in the same arena, and the symbol and `set-cdr!` loops in it. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) :=
  [(tailLoop 1000, 1024, 64, 100000000, 0 :: bytes "1000"),
    (tailLoop 10000, 1024, 64, 100000000, 0 :: bytes "10000"),
    (wrappedLoop 10000, 1024, 64, 100000000, [5]),
    ("(define build (lambda (n acc) (if (= n 0) acc (build (- n 1) (cons n acc))))) " ++
      "(length (build 2000 '()))", 1024, 64, 100000000, [5]),
    (symbolLoop 10000, 1024, 64, 100000000, 0 :: bytes "done"),
    (growLoop 10000, 1024, 64, 100000000, 0 :: bytes "done")]

/-- The checks of the collections of the programs `programs`, which print a line to the standard
error for each failure and return the number of failures. -/
def checkPrograms (programs : List String) : IO Nat := do
  let mut failures := 0
  for src in programs do
    let b := bytes src
    let want := outcome 65536 10000000 b
    let forced := checkedRun true 65536 10000000 b
    if !forced.faults.isEmpty then
      failures := failures + 1
      IO.eprintln s!"scheme collector: {forced.faults} after a forced collection of {repr src}"
    else if forced.outcome != want then
      failures := failures + 1
      IO.eprintln s!"scheme collector: forced collections change the outcome of {repr src}"
    else if forced.collections != 0 then
      let cap := (max 8 (2 * forced.most)).toUInt64
      let r := checkedRun false cap 10000000 b
      if !r.faults.isEmpty then
        failures := failures + 1
        IO.eprintln s!"scheme collector: {r.faults} after a collection of {repr src} in {cap} slots"
      else if r.outcome != want then
        failures := failures + 1
        IO.eprintln s!"scheme collector: {repr src} in {cap} slots gives {r.outcome}"
      else if r.outcome != outcome cap 10000000 b then
        failures := failures + 1
        IO.eprintln s!"scheme collector: the checked run of {repr src} differs from runWith"
  return failures

/-- The check that the programs of `cases` have one least arena, of at most `hi` slots, for their
outcomes, with the line of a failure naming them `name`. -/
def checkSameArena (name : String) (hi : UInt64) (cases : List (String × List UInt8)) :
    IO Nat := do
  let arenas := cases.map fun (src, want) => leastArena 100000000 hi (bytes src) want
  match arenas with
  | some a :: rest =>
    if rest.all (· == some a) then return 0
    IO.eprintln s!"scheme collector: the least arenas of {name} are {arenas}"
    return 1
  | _ =>
    IO.eprintln s!"scheme collector: {name} has no arena of at most {hi} slots"
    return 1

/-- The space checks: the same least arena for the tail loop at 1,000 and 10,000 iterations, the
symbol loop and the `set-cdr!` loop at 100, 1,000, and 10,000. -/
def checkSpace : IO Nat := do
  let mut failures := 0
  failures := failures + (← checkSameArena "the tail loop" 1024
    ([1000, 10000].map fun n => (tailLoop n, 0 :: bytes (toString n))))
  failures := failures + (← checkSameArena "the symbol loop" 1024
    ([100, 1000, 10000].map fun n => (symbolLoop n, 0 :: bytes "done")))
  failures := failures + (← checkSameArena "the set-cdr! loop" 1024
    ([100, 1000, 10000].map fun n => (growLoop n, 0 :: bytes "done")))
  return failures

/-- The loops of the space checks at sizes whose checked runs are short. -/
def loops : List String := [tailLoop 1000, wrappedLoop 100, symbolLoop 1000, growLoop 1000]

/-- The collector's checks on the programs `programs` and `loops`, with the number of failures. -/
def checks (programs : List String) : IO UInt32 := do
  (← IO.getStdout).flush
  let all := programs ++ loops
  let failures := (← checkPrograms all) + (← checkSpace)
  if failures != 0 then
    IO.eprintln s!"scheme collector: {all.length} programs and 3 space checks; {failures} failures"
  return failures.toUInt32

end TestSupport.Scheme.Cases.Collector
