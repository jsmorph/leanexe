module

public import Verified.Compile

@[expose] public section

/-! The module of `compileWith` with each function's flag `depth` taken from the program, where
the compiler's definitions compute it from the function's body (`Verified.Func.depth` and
`Verified.TailFunc.depth`, which evaluate `depthCalls` over the body).  `verified_compile` states
the theorems that the kernel checks by evaluation, such as `p.rest_ok` and `p.func_ok_k`, about
`p.module` and checks them on `compileWithStated` of the same program, through
`compileWith_eq_stated`.  The kernel caches nothing from one declaration to the next, so every
such check of `compileWith` that reached the functions' types, the entries, the exports, or a
callee's signature evaluated the body of every function again.  The stated lists of functions,
types, entries, and exports put each element in front of an accumulator, so that the kernel reaches
any element of a program of `n` functions in `n` steps. -/

namespace Verified

open Wasm

/-- `TailFunc.function` with the flag `depth` in place of `func.depth`. -/
def TailFunc.functionWith (func : TailFunc S) (depth : Bool) (typeIdx : Nat)
    (pool : Bytes.LiteralPool) : Wasm.Function :=
  let p0 := if depth then 1 else 0
  let stateBase := p0 + widthSum func.params
  let slots := paramSlots func.params func.modes stateBase
  let h := (if depth then 1 else 0) + 2 * widthSum func.params + func.result.width +
    func.body.width func.modes
  let resultBase := stateBase + widthSum func.params
  { params := codeParams func.params depth
    locals := List.replicate
      (widthSum func.params + func.result.width + func.body.width func.modes) .i64 ++
      List.replicate h .f64 ++ List.replicate h .f32
    body := (if depth then guardCode else []) ++
      paramCopyCode h p0 (func.params.flatMap Ty.types) ++
      loadCode h p0 (func.params.flatMap Ty.types) ++ storeParamsCode h stateBase func.params ++
      [.block 0 0 [.loop 0 0
        (releaseWhere func.params slots (fun i => !func.body.usesFast i) ++
          func.body.codeMask func.modes h stateBase resultBase slots
            (resultBase + func.result.width) 1 0 pool)
        [] []] [] []] ++ loadCode h resultBase func.result.types
    results := func.result.types
    typeIdx := some typeIdx }

theorem TailFunc.function_eq_with (func : TailFunc S) (typeIdx : Nat)
    (pool : Bytes.LiteralPool) : func.function typeIdx pool = func.functionWith func.depth typeIdx pool :=
  rfl

/-- `Prog.functions` with the stated flags, followed by `acc`.  Each step puts a function in front
of the accumulator, so the kernel reaches any function of a program of `n` in `n` steps, where the
form `rest.functions ++ [f]` takes it through `n` nested appends for each function before it. -/
def Prog.functionsStatedOnto (pool : Bytes.LiteralPool) :
    {S : List Sig} → Prog S → List Wasm.Function → List Wasm.Function
  | _, .nil, acc => acc
  | _, .cons (S := S) f _ depth _ rest, acc =>
    rest.functionsStatedOnto pool (bodyFunction f.modes f.body depth (2 + S.length) pool :: acc)
  | _, .consRec (S := S) f rest, acc =>
    rest.functionsStatedOnto pool (f.function (2 + S.length) pool :: acc)
  | _, .consTail (S := S) f _ depth _ rest, acc =>
    rest.functionsStatedOnto pool (f.functionWith depth (2 + S.length) pool :: acc)

/-- `Prog.functions` with the stated flags. -/
def Prog.functionsStated (pool : Bytes.LiteralPool) (prog : Prog S) : List Wasm.Function :=
  prog.functionsStatedOnto pool []

/-- `Prog.types` with the stated flags, followed by `acc`, as `Prog.functionsStatedOnto`. -/
def Prog.typesStatedOnto : {S : List Sig} → Prog S → List FuncType → List FuncType
  | _, .nil, acc => acc
  | _, .cons f _ depth _ rest, acc =>
    rest.typesStatedOnto ({ params := codeParams f.params depth, results := f.result.types } :: acc)
  | _, .consRec f rest, acc => rest.typesStatedOnto (f.type :: acc)
  | _, .consTail f _ depth _ rest, acc =>
    rest.typesStatedOnto ({ params := codeParams f.params depth, results := f.result.types } :: acc)

/-- `Prog.types` with the stated flags. -/
def Prog.typesStated (prog : Prog S) : List FuncType :=
  prog.typesStatedOnto []

/-- `Prog.depthFuns` with the stated flags, followed by `acc`, as `Prog.functionsStatedOnto`. -/
def Prog.depthFunsStatedOnto :
    {S : List Sig} → Prog S → List (Nat × List Ty × Ty) → List (Nat × List Ty × Ty)
  | _, .nil, acc => acc
  | _, .cons (S := S) f _ depth _ rest, acc =>
    rest.depthFunsStatedOnto (if depth then (2 + S.length, f.params, f.result) :: acc else acc)
  | _, .consRec (S := S) f rest, acc =>
    rest.depthFunsStatedOnto ((2 + S.length, f.params, f.result) :: acc)
  | _, .consTail (S := S) f _ depth _ rest, acc =>
    rest.depthFunsStatedOnto (if depth then (2 + S.length, f.params, f.result) :: acc else acc)

/-- `Prog.depthFuns` with the stated flags. -/
def Prog.depthFunsStated (prog : Prog S) : List (Nat × List Ty × Ty) :=
  prog.depthFunsStatedOnto []

/-- `Prog.exports n` with the stated flags, followed by `acc`, where `d` is the number of the
program's functions whose code takes the call depth.  An export's index counts the entries before
its function's own as `d` less the entries from that function on, so that no step counts the
entries of the program's rest again, as `rest.depthFuns.length` in `Prog.exports` does. -/
def Prog.exportsStatedOnto (n : Nat) : {S : List Sig} → Prog S → Nat → List Export → List Export
  | _, .nil, _, acc => acc
  | _, .cons (S := S) f _ depth _ rest, d, acc =>
    rest.exportsStatedOnto n (if depth then d - 1 else d)
      ({ name := f.name, funcIdx := if depth then 2 + n + (d - 1) else 2 + S.length } :: acc)
  | _, .consRec f rest, d, acc =>
    rest.exportsStatedOnto n (d - 1) ({ name := f.name, funcIdx := 2 + n + (d - 1) } :: acc)
  | _, .consTail (S := S) f _ depth _ rest, d, acc =>
    rest.exportsStatedOnto n (if depth then d - 1 else d)
      ({ name := f.name, funcIdx := if depth then 2 + n + (d - 1) else 2 + S.length } :: acc)

/-- `Prog.exports` with the stated flags. -/
def Prog.exportsStated (n : Nat) (prog : Prog S) : List Export :=
  prog.exportsStatedOnto n prog.depthFunsStated.length []

theorem Prog.depthFuns_append_eq_onto : {S : List Sig} → (prog : Prog S) →
    (acc : List (Nat × List Ty × Ty)) → prog.depthFuns ++ acc = prog.depthFunsStatedOnto acc
  | _, .nil, _ => rfl
  | _, .cons _ _ depth h rest, acc => by
    rw [Prog.depthFuns, Prog.depthFunsStatedOnto, (Func.flags_of_sig_eq h).2, List.append_assoc,
      ← rest.depthFuns_append_eq_onto]
    cases depth <;> rfl
  | _, .consRec _ rest, acc => by
    rw [Prog.depthFuns, Prog.depthFunsStatedOnto, List.append_assoc, List.singleton_append,
      rest.depthFuns_append_eq_onto]
  | _, .consTail _ _ depth h rest, acc => by
    rw [Prog.depthFuns, Prog.depthFunsStatedOnto, (TailFunc.flags_of_sig_eq h).2,
      List.append_assoc, ← rest.depthFuns_append_eq_onto]
    cases depth <;> rfl

theorem Prog.depthFuns_eq_stated {S : List Sig} (prog : Prog S) :
    prog.depthFuns = prog.depthFunsStated := by
  rw [Prog.depthFunsStated, ← prog.depthFuns_append_eq_onto [], List.append_nil]

theorem Prog.functions_append_eq_onto (pool : Bytes.LiteralPool) : {S : List Sig} →
    (prog : Prog S) → (acc : List Wasm.Function) →
    prog.functions (pool := pool) ++ acc = prog.functionsStatedOnto pool acc
  | _, .nil, _ => rfl
  | _, .cons _ _ _ h rest, acc => by
    rw [Prog.functions, Prog.functionsStatedOnto, Func.function, (Func.flags_of_sig_eq h).2,
      List.append_assoc, List.singleton_append, rest.functions_append_eq_onto pool]
  | _, .consRec _ rest, acc => by
    rw [Prog.functions, Prog.functionsStatedOnto, List.append_assoc, List.singleton_append,
      rest.functions_append_eq_onto pool]
  | _, .consTail _ _ _ h rest, acc => by
    rw [Prog.functions, Prog.functionsStatedOnto, TailFunc.function_eq_with,
      (TailFunc.flags_of_sig_eq h).2, List.append_assoc, List.singleton_append,
      rest.functions_append_eq_onto pool]

theorem Prog.functions_eq_stated (pool : Bytes.LiteralPool) {S : List Sig} (prog : Prog S) :
    prog.functions (pool := pool) = prog.functionsStated pool := by
  rw [Prog.functionsStated, ← prog.functions_append_eq_onto pool [], List.append_nil]

theorem Prog.types_append_eq_onto : {S : List Sig} → (prog : Prog S) → (acc : List FuncType) →
    prog.types ++ acc = prog.typesStatedOnto acc
  | _, .nil, _ => rfl
  | _, .cons _ _ _ h rest, acc => by
    rw [Prog.types, Prog.typesStatedOnto, Func.type, (Func.flags_of_sig_eq h).2,
      List.append_assoc, List.singleton_append, rest.types_append_eq_onto]
  | _, .consRec _ rest, acc => by
    rw [Prog.types, Prog.typesStatedOnto, List.append_assoc, List.singleton_append,
      rest.types_append_eq_onto]
  | _, .consTail _ _ _ h rest, acc => by
    rw [Prog.types, Prog.typesStatedOnto, TailFunc.type, (TailFunc.flags_of_sig_eq h).2,
      List.append_assoc, List.singleton_append, rest.types_append_eq_onto]

theorem Prog.types_eq_stated {S : List Sig} (prog : Prog S) : prog.types = prog.typesStated := by
  rw [Prog.typesStated, ← prog.types_append_eq_onto [], List.append_nil]

theorem Prog.exports_append_eq_onto (n : Nat) : {S : List Sig} → (prog : Prog S) →
    (acc : List Export) → prog.exports n ++ acc = prog.exportsStatedOnto n prog.depthFuns.length acc
  | _, .nil, _ => rfl
  | _, .cons _ _ depth h rest, acc => by
    rw [Prog.exports, Prog.depthFuns, Prog.exportsStatedOnto, (Func.flags_of_sig_eq h).2,
      List.append_assoc, List.singleton_append]
    cases depth <;> simp [rest.exports_append_eq_onto n]
  | _, .consRec _ rest, acc => by
    rw [Prog.exports, Prog.depthFuns, Prog.exportsStatedOnto, List.append_assoc,
      List.singleton_append]
    simp [rest.exports_append_eq_onto n]
  | _, .consTail _ _ depth h rest, acc => by
    rw [Prog.exports, Prog.depthFuns, Prog.exportsStatedOnto, (TailFunc.flags_of_sig_eq h).2,
      List.append_assoc, List.singleton_append]
    cases depth <;> simp [rest.exports_append_eq_onto n]

theorem Prog.exports_eq_stated (n : Nat) {S : List Sig} (prog : Prog S) :
    prog.exports n = prog.exportsStated n := by
  rw [Prog.exportsStated, ← prog.depthFuns_eq_stated, ← prog.exports_append_eq_onto n [],
    List.append_nil]

/-- `compileWith` with the stated flags of the program's functions. -/
def compileWithStated (prog : Prog S) (tables : List (Array UInt64))
    (wrappers : List (Wrapper S tables.length)) (pool : Bytes.LiteralPool) (minPages : Nat) :
    Module :=
  let n := 2 + S.length + prog.depthFunsStated.length
  let types := [wordToWord, wordToNone] ++ prog.typesStated ++
    prog.depthFunsStated.map (fun (_, params, result) =>
      ({ params := params.flatMap Ty.types, results := result.types } : FuncType)) ++
    wrappers.map Wrapper.type
  { funcs := [LeanExe.Runtime.allocFunction 0, LeanExe.Runtime.releaseFunction 1] ++
      prog.functionsStated pool ++
      prog.depthFunsStated.mapIdx (fun j (idx, params, result) =>
        entryFunction params result idx (2 + S.length + j)) ++
      wrappers.mapIdx fun j w => wrapperFunction (w.tables.map fun k => tableAddr tables k.val)
        w.params w.result w.depth w.callee.callIndex (n + j)
    exports := [{ name := "alloc", funcIdx := 0 }, { name := "release", funcIdx := 1 }] ++
      prog.exportsStated S.length ++ wrappers.mapIdx fun j w => { name := w.name, funcIdx := n + j }
    memory := some { pagesMin := UInt32.ofNat (max minPages ((pool.top + 65535) / 65536))
                     pagesMax := some 65535, data := tableSegments tables ++ pool.segments }
    globals := runtimeGlobals (UInt64.ofNat pool.top)
    types
    gcTypes := types.map fun type => { comp := .func type }
    globalExports := [("allocCount", 2), ("freeCount", 3)]
    memoryExports := [("memory", 0)] }

/-- The module of `compileWith` at the pool `pool`, which equals `pool'`, is `compileWithStated` at
`pool'`. -/
theorem compileWith_eq_stated {prog : Prog S} {tables : List (Array UInt64)}
    {wrappers : List (Wrapper S tables.length)} {pool pool' : Bytes.LiteralPool}
    (hPool : pool = pool') (minPages : Nat) :
    compileWith prog tables wrappers pool minPages =
      compileWithStated prog tables wrappers pool' minPages := by
  subst hPool
  simp only [compileWith, compileWithStated, Prog.entries, Prog.entryTypes,
    Prog.functions_eq_stated, Prog.types_eq_stated, Prog.depthFuns_eq_stated,
    Prog.exports_eq_stated]

/-- The literal pool of a program without byte literals. -/
theorem Prog.literalPool_of_literals_nil {prog : Prog S} (h : prog.literals = []) (base : Nat) :
    prog.literalPool base = ⟨base, []⟩ := by
  simp only [Prog.literalPool, h, List.eraseDups_nil]

theorem Bytes.LiteralPool.eq_mk {pool : Bytes.LiteralPool} {base : Nat}
    {values : List Bytes.Literal} (hBase : pool.base = base) (hValues : pool.values = values) :
    pool = ⟨base, values⟩ := by
  cases pool
  cases hBase
  cases hValues
  rfl

end Verified
