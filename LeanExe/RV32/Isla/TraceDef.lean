module

public import Lean
public import LeanExe.A64.Isla.Trace
public meta import LeanExe.A64.Isla.Trace

@[expose] public section

/-!
The command `rv_trace NAME "PATH"`, which reads a footprint as `isla_trace%` of
`LeanExe/A64/Isla/TraceElab.lean` does, with the reader `parse`, and defines it as `NAME` with each
node of its trace a reducible constant of its own, `NAME.t0` for the root and the next free number
for each node below.  A node refers to the nodes below it by name, so a proof that unfolds `run`
one event at a time holds the rest of the trace as one constant: a simplification of the
hypothesis or goal after each event visits the event and not the trace after it.  `rw [run]`
unfolds the reducible constant of a node when it matches the equation of the node's constructor.
-/

namespace LeanExe.RV32.Isla

open Lean Elab Command Meta LeanExe.A64.Isla

/-- Adds the reducible definition `n : Trace := v`. -/
meta def addNode (n : Name) (v : Expr) : CommandElabM Unit := liftCoreM do
  addDecl (forceExpose := true) (.defnDecl
    { name := n, levelParams := [], type := mkConst ``Trace, value := v, hints := .abbrev,
      safety := .safe })
  setReducibilityStatus n .reducible

/-- Defines the node of `t` and the nodes below it, numbered from `k` under `base`, and returns
the node's name and the next free number. -/
meta partial def defineNodes (base : Name) (t : Trace) (k : Nat) : CommandElabM (Name × Nat) := do
  let n := base ++ Name.mkSimple s!"t{k}"
  match t with
  | .done =>
    addNode n (mkConst ``Trace.done)
    return (n, k + 1)
  | .event e t' =>
    let (c, k') ← defineNodes base t' (k + 1)
    addNode n (mkApp2 (mkConst ``Trace.event) (toExpr e) (mkConst c))
    return (n, k')
  | .cases ts =>
    let mut k' := k + 1
    let mut cs := #[]
    for t' in ts do
      let (c, k'') ← defineNodes base t' k'
      cs := cs.push (mkConst c)
      k' := k''
    let l ← liftTermElabM (mkListLit (mkConst ``Trace) cs.toList)
    addNode n (mkApp (mkConst ``Trace.cases) l)
    return (n, k')

/-- `rv_trace NAME "PATH"` defines the footprint of the files `PATH.opcode` and `PATH.trace` as
`NAME`, with the trace's nodes as the constants `NAME.t0`, `NAME.t1`, and so on. -/
elab "rv_trace " id:ident path:str : command => do
  let o ← IO.FS.readFile (path.getString ++ ".opcode")
  let s ← IO.FS.readFile (path.getString ++ ".trace")
  match parse o s with
  | .error e => throwError "{path.getString}: {e}"
  | .ok F =>
    let base := (← getCurrNamespace) ++ id.getId
    let (root, _) ← defineNodes base F.trace 0
    let value := mkApp3 (mkConst ``Footprint.mk) (toExpr F.opcode) (toExpr F.segments)
      (mkConst root)
    liftCoreM <| addDecl (forceExpose := true) (.defnDecl
      { name := base, levelParams := [], type := mkConst ``Footprint, value, hints := .abbrev,
        safety := .safe })
    liftCoreM <| setReducibilityStatus base .reducible

end LeanExe.RV32.Isla
