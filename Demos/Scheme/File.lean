module

public import Demos.Scheme.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! The file theorems of `build/verified/scheme.wasm`, which `make file-theorems` checks with
`lake env lean Demos/Scheme/File.lean` after it writes the file: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.Scheme.File

open Demos.Scheme.Machine

file_theorems scheme compiled "../../build/verified/scheme.wasm" from compiled.bytes

end Demos.Scheme.File
