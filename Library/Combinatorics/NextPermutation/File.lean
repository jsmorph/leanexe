module

public import Library.Combinatorics.NextPermutation.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-nextPermutation` writes `build/verified/nextPermutation.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Combinatorics.NextPermutation.File

file_theorems nextPermutation compiled "../../../build/verified/nextPermutation.wasm"
  from compiled.bytes

end Library.Combinatorics.NextPermutation.File
