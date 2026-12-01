module

public import Verified.Examples.Modes
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-modes` writes `build/verified/modes.wasm`: the file holds
`encode Modes.compiled.module`, and it decodes to the module of `Modes.compiled.bytes`. -/

namespace Verified.Examples.ModesFile

file_theorems modes Modes.compiled "../../build/verified/modes.wasm" from Modes.compiled.bytes

end Verified.Examples.ModesFile
