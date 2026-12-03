module

public import Library.Numerics.Float64.Rounding.Master
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-rounding` writes `build/verified/rounding.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`, whose master
theorems the decoding's proof names. -/

namespace Library.Numerics.Float64.Rounding.File

file_theorems rounding compiled "../../../../build/verified/rounding.wasm"
  from compiled.bytes, trunc_master, floor_master, ceil_master, round_master, rint_master,
    frexp_master, ilogb_master, logb_master, copysign_master, ldexp_master, scalbn_master

end Library.Numerics.Float64.Rounding.File
