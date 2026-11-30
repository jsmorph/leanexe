module

public import Verified.Examples.ListRecursion
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-listrecursion` writes `build/verified/listrecursion.wasm`: the file holds
`encode ListRecursion.compiled.module`, and it decodes to the module of
`ListRecursion.compiled.bytes`. -/

namespace Verified.Examples.ListRecursionFile

file_theorems listrecursion ListRecursion.compiled "../../build/verified/listrecursion.wasm"
  from ListRecursion.compiled.bytes

end Verified.Examples.ListRecursionFile
