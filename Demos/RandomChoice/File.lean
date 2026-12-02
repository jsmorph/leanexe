module

public import Demos.RandomChoice.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-randomChoice` writes `build/verified/randomChoice.wasm`: the file
holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.RandomChoice.File

open Demos.RandomChoice

file_theorems randomChoice compiled "../../build/verified/randomChoice.wasm" from compiled.bytes

end Demos.RandomChoice.File
