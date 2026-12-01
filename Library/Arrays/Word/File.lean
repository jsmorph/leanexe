module

public import Library.Arrays.Word.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-libwordarray` writes `build/verified/libwordarray.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Arrays.Word.File

file_theorems libwordarray compiled "../../../build/verified/libwordarray.wasm" from compiled.bytes

end Library.Arrays.Word.File
