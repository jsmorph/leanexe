module

public import Library.Numerics.Float64.Remainder.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-remainder` writes `build/verified/remainder.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.Remainder.File

file_theorems remainder compiled "../../../../build/verified/remainder.wasm"
  from compiled.bytes, fmod_master, remquo_master, remainder_master

end Library.Numerics.Float64.Remainder.File
