module

public import Demos.Conjunction.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-conjunction` writes `build/verified/conjunction.wasm`, with
`tools/leanrun --timeout 10m lake env lean Demos/Conjunction/File.lean`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.Conjunction.File

open Demos.Conjunction

file_theorems conjunction compiled "../../build/verified/conjunction.wasm" from compiled.bytes

end Demos.Conjunction.File
