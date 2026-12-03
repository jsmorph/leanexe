module

public import Library.Numerics.Float64.Cbrt.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-cbrt` writes `build/verified/cbrt.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.Cbrt.File

file_theorems cbrt compiled "../../../../build/verified/cbrt.wasm"
  from compiled.bytes, cbrt_master

end Library.Numerics.Float64.Cbrt.File
