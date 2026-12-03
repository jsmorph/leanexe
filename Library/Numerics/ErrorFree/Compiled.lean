module

public import Library.Numerics.ErrorFree.Program
public import Verified.Reflect.Command

@[expose] public section

/-! The verified compiler's module of the error-free transformations and compensated sums.  The
program lists the software fused multiply-add of `Library.Numerics.Arithmetic.Fma`, which
`twoProductFma` calls, before the family's functions, so the module also exports the FMA's
functions, and the family's exports are functions 16 to 26.  No function allocates, so the
generated bounds are 0 and the generated `trapFree` theorems have the precondition `True`.  The
compiler translates the folds of `kahanSum` and `sum2` and the loop of `dot2` into loops, so no
theorem has a call-depth premise. -/

namespace Library.Numerics.ErrorFree

open Library.Numerics.Arithmetic.Fma in
verified_compile compiled := [msb64, msb128, mul128, shl128, shr128, lowBits128, sticky128, bit128,
  lt128, add128, sub128, roundPack, fmaBits, fma, twoSum, fastTwoSum, split, twoProduct,
  twoProductFma, kahanStep, kahanSum, sum2Step, sum2, dot2Step, dot2]

theorem twoSum_export :
    ({ name := "twoSum", funcIdx := 16 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem fastTwoSum_export :
    ({ name := "fastTwoSum", funcIdx := 17 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem split_export :
    ({ name := "split", funcIdx := 18 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem twoProduct_export :
    ({ name := "twoProduct", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem twoProductFma_export :
    ({ name := "twoProductFma", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem kahanSum_export :
    ({ name := "kahanSum", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem sum2_export :
    ({ name := "sum2", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem dot2_export :
    ({ name := "dot2", funcIdx := 26 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

#print axioms compiled.twoSum.trapFree
#print axioms compiled.fastTwoSum.trapFree
#print axioms compiled.split.trapFree
#print axioms compiled.twoProduct.trapFree
#print axioms compiled.twoProductFma.trapFree
#print axioms compiled.kahanSum.trapFree
#print axioms compiled.sum2.trapFree
#print axioms compiled.dot2.trapFree
#print axioms dot2_export

end Library.Numerics.ErrorFree
