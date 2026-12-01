module

public import Library.HashTables.LinearProbing.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-hashTable` writes `build/verified/hashTable.wasm`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Library.HashTables.LinearProbing.File

file_theorems hashTable compiled "../../../build/verified/hashTable.wasm" from compiled.bytes

end Library.HashTables.LinearProbing.File
