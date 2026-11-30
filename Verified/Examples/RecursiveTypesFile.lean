module

public import Verified.Examples.RecursiveTypes
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-recursivetypes` writes `build/verified/recursivetypes.wasm`: the file
holds `encode RecursiveTypes.compiled.module`, and it decodes to the module of
`RecursiveTypes.compiled.bytes`. -/

namespace Verified.Examples.RecursiveTypesFile

file_theorems recursivetypes RecursiveTypes.compiled "../../build/verified/recursivetypes.wasm"
  from RecursiveTypes.compiled.bytes

end Verified.Examples.RecursiveTypesFile
