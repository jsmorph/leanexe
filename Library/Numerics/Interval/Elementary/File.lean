module

public import Library.Numerics.Interval.Elementary.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libelementary` writes `build/verified/libelementary.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Numerics.Interval.Elementary.File

file_theorems libelementary compiled "../../../../build/verified/libelementary.wasm"
  from compiled.bytes

end Library.Numerics.Interval.Elementary.File
