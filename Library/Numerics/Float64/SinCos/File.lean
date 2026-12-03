module

public import Library.Numerics.Float64.SinCos.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-sincos` writes `build/verified/sincos.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.SinCos.File

file_theorems sincos compiled "../../../../build/verified/sincos.wasm"
  from compiled.bytes, sincos_master

end Library.Numerics.Float64.SinCos.File
