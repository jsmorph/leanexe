module

public import Library.Sorting.Heapsort.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-heapsort` writes `build/verified/heapsort.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.Sorting.Heapsort.File

file_theorems heapsort compiled "../../../build/verified/heapsort.wasm" from compiled.bytes

end Library.Sorting.Heapsort.File
