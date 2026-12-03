module

public import Library.Numerics.Float64.Hypot.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-hypot` writes `build/verified/hypot.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.Hypot.File

file_theorems hypot compiled "../../../../build/verified/hypot.wasm"
  from compiled.bytes, hypot_master

end Library.Numerics.Float64.Hypot.File
