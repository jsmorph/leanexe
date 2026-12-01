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
callee's signature evaluated the body of every function again. -/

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

/-- `Prog.functions` with the stated flags. -/
def Prog.functionsStated (pool : Bytes.LiteralPool) :
    {S : List Sig} → Prog S → List Wasm.Function
  | _, .nil => []
  | _, .cons (S := S) f _ depth _ rest =>
    rest.functionsStated pool ++ [bodyFunction f.modes f.body depth (2 + S.length) pool]
  | _, .consRec (S := S) f rest => rest.functionsStated pool ++ [f.function (2 + S.length) pool]
  | _, .consTail (S := S) f _ depth _ rest =>
    rest.functionsStated pool ++ [f.functionWith depth (2 + S.length) pool]

/-- `Prog.types` with the stated flags. -/
def Prog.typesStated : {S : List Sig} → Prog S → List FuncType
  | _, .nil => []
  | _, .cons f _ depth _ rest =>
    rest.typesStated ++ [{ params := codeParams f.params depth, results := f.result.types }]
  | _, .consRec f rest => rest.typesStated ++ [f.type]
  | _, .consTail f _ depth _ rest =>
    rest.typesStated ++ [{ params := codeParams f.params depth, results := f.result.types }]

/-- `Prog.depthFuns` with the stated flags. -/
def Prog.depthFunsStated : {S : List Sig} → Prog S → List (Nat × List Ty × Ty)
  | _, .nil => []
  | _, .cons (S := S) f _ depth _ rest =>
    rest.depthFunsStated ++ (if depth then [(2 + S.length, f.params, f.result)] else [])
  | _, .consRec (S := S) f rest => rest.depthFunsStated ++ [(2 + S.length, f.params, f.result)]
  | _, .consTail (S := S) f _ depth _ rest =>
    rest.depthFunsStated ++ (if depth then [(2 + S.length, f.params, f.result)] else [])

/-- `Prog.exports` with the stated flags. -/
def Prog.exportsStated (n : Nat) : {S : List Sig} → Prog S → List Export
  | _, .nil => []
  | _, .cons (S := S) f _ depth _ rest => rest.exportsStated n ++
    [{ name := f.name
       funcIdx := if depth then 2 + n + rest.depthFunsStated.length else 2 + S.length }]
  | _, .consRec f rest => rest.exportsStated n ++
    [{ name := f.name, funcIdx := 2 + n + rest.depthFunsStated.length }]
  | _, .consTail (S := S) f _ depth _ rest => rest.exportsStated n ++
    [{ name := f.name
       funcIdx := if depth then 2 + n + rest.depthFunsStated.length else 2 + S.length }]

theorem Prog.depthFuns_eq_stated : {S : List Sig} → (prog : Prog S) →
    prog.depthFuns = prog.depthFunsStated
  | _, .nil => rfl
  | _, .cons _ _ _ h rest => by
    rw [Prog.depthFuns, Prog.depthFunsStated, (Func.flags_of_sig_eq h).2, rest.depthFuns_eq_stated]
  | _, .consRec _ rest => by
    rw [Prog.depthFuns, Prog.depthFunsStated, rest.depthFuns_eq_stated]
  | _, .consTail _ _ _ h rest => by
    rw [Prog.depthFuns, Prog.depthFunsStated, (TailFunc.flags_of_sig_eq h).2,
      rest.depthFuns_eq_stated]

theorem Prog.functions_eq_stated (pool : Bytes.LiteralPool) : {S : List Sig} → (prog : Prog S) →
    prog.functions (pool := pool) = prog.functionsStated pool
  | _, .nil => rfl
  | _, .cons _ _ _ h rest => by
    rw [Prog.functions, Prog.functionsStated, Func.function, (Func.flags_of_sig_eq h).2,
      rest.functions_eq_stated pool]
  | _, .consRec _ rest => by
    rw [Prog.functions, Prog.functionsStated, rest.functions_eq_stated pool]
  | _, .consTail _ _ _ h rest => by
    rw [Prog.functions, Prog.functionsStated, TailFunc.function_eq_with,
      (TailFunc.flags_of_sig_eq h).2, rest.functions_eq_stated pool]

theorem Prog.types_eq_stated : {S : List Sig} → (prog : Prog S) →
    prog.types = prog.typesStated
  | _, .nil => rfl
  | _, .cons _ _ _ h rest => by
    rw [Prog.types, Prog.typesStated, Func.type, (Func.flags_of_sig_eq h).2, rest.types_eq_stated]
  | _, .consRec _ rest => by
    rw [Prog.types, Prog.typesStated, rest.types_eq_stated]
  | _, .consTail _ _ _ h rest => by
    rw [Prog.types, Prog.typesStated, TailFunc.type, (TailFunc.flags_of_sig_eq h).2,
      rest.types_eq_stated]

theorem Prog.exports_eq_stated (n : Nat) : {S : List Sig} → (prog : Prog S) →
    prog.exports n = prog.exportsStated n
  | _, .nil => rfl
  | _, .cons _ _ _ h rest => by
    rw [Prog.exports, Prog.exportsStated, (Func.flags_of_sig_eq h).2, rest.depthFuns_eq_stated,
      rest.exports_eq_stated n]
  | _, .consRec _ rest => by
    rw [Prog.exports, Prog.exportsStated, rest.depthFuns_eq_stated, rest.exports_eq_stated n]
  | _, .consTail _ _ _ h rest => by
    rw [Prog.exports, Prog.exportsStated, (TailFunc.flags_of_sig_eq h).2,
      rest.depthFuns_eq_stated, rest.exports_eq_stated n]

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
