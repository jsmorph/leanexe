module

public import Library.Numerics.Polynomial.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-polynomial` writes `build/verified/polynomial.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Polynomial.File

file_theorems polynomial compiled "../../../build/verified/polynomial.wasm" from compiled.bytes

end Library.Numerics.Polynomial.File
