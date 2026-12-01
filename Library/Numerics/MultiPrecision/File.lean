module

public import Library.Numerics.MultiPrecision.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-multiPrecision` writes `build/verified/multiPrecision.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.MultiPrecision.File

file_theorems multiPrecision compiled "../../../build/verified/multiPrecision.wasm" from compiled.bytes

end Library.Numerics.MultiPrecision.File
