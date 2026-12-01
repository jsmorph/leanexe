module

public import Demos.Attitude.QVerified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make file-qmethod cases-qmethod` writes `build/verified/qmethod.wasm`,
with `lake env lean Demos/Attitude/QFile.lean`: the file holds
`encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.Attitude.QMethod.File

open Demos.Attitude.QMethod

file_theorems qmethod compiled "../../build/verified/qmethod.wasm" from compiled.bytes

end Demos.Attitude.QMethod.File
