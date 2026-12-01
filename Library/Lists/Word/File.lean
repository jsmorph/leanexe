module

public import Library.Lists.Word.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-liblists` writes `build/verified/liblists.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Lists.Word.File

file_theorems liblists compiled "../../../build/verified/liblists.wasm" from compiled.bytes

end Library.Lists.Word.File
