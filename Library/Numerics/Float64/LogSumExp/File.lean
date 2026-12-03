module

public import Library.Numerics.Float64.LogSumExp.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-logsumexp` writes `build/verified/logsumexp.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.LogSumExp.File

file_theorems logsumexp compiled "../../../../build/verified/logsumexp.wasm"
  from compiled.bytes, logistic_master, log1pexp_master, logsumexp_master

end Library.Numerics.Float64.LogSumExp.File
