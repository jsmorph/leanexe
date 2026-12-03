module

public import Interpreter.Wasm.Syntax
public import Lean.ToExpr

@[expose] public section

/-!
The `Lean.ToExpr` instances of Talos's functions, in a module of their own so that
`verified_compile` can state each function of a module as a literal at the meta phase
(`p.code_k`).
-/

namespace Verified.Reflect

deriving instance Lean.ToExpr for Wasm.GcHeapType
deriving instance Lean.ToExpr for Wasm.ValueType
deriving instance Lean.ToExpr for Wasm.Simd.Shape
deriving instance Lean.ToExpr for Wasm.Simd.UnOp
deriving instance Lean.ToExpr for Wasm.Simd.ICmp
deriving instance Lean.ToExpr for Wasm.Simd.FCmp
deriving instance Lean.ToExpr for Wasm.Simd.BinOp
deriving instance Lean.ToExpr for Wasm.Simd.TestOp
deriving instance Lean.ToExpr for Wasm.Simd.ShiftOp
deriving instance Lean.ToExpr for Wasm.StorageType
deriving instance Lean.ToExpr for Wasm.FieldType
deriving instance Lean.ToExpr for Wasm.GcOp
deriving instance Lean.ToExpr for Wasm.CatchClause
deriving instance Lean.ToExpr for Wasm.Instruction
deriving instance Lean.ToExpr for Wasm.Function

end Verified.Reflect
