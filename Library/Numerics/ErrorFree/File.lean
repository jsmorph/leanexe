module

public import Library.Numerics.ErrorFree.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-errorfree` writes `build/verified/errorfree.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.ErrorFree.File

file_theorems errorfree compiled "../../../build/verified/errorfree.wasm" from compiled.bytes

end Library.Numerics.ErrorFree.File
