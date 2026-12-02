module

public import Demos.Scheme.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `tests/verified/run.sh` writes `build/verified/scheme.wasm`, with
`tools/leanrun --timeout 10m lake env lean Demos/Scheme/File.lean`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.Scheme.File

open Demos.Scheme.Machine

file_theorems scheme compiled "../../build/verified/scheme.wasm" from compiled.bytes

end Demos.Scheme.File
