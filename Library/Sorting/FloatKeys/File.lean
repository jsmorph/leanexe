module

public import Library.Sorting.FloatKeys.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-floatKeys` writes `build/verified/floatKeys.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Sorting.FloatKeys.File

file_theorems floatKeys compiled "../../../build/verified/floatKeys.wasm" from compiled.bytes

end Library.Sorting.FloatKeys.File
