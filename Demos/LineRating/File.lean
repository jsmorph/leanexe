module

public import Demos.LineRating.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! The file theorems of `build/verified/linerating.wasm`, which `lake env lean
Demos/LineRating/File.lean` checks after `tools/Emit.lean` writes the file.  The file holds
`encode compiled.module`, which `compiled.encoded` states as literal bytes, so it decodes to the
module whose exports `Demos.LineRating.Module` describes. -/

namespace Demos.LineRating.File

open Demos.LineRating.Verified

file_theorems linerating compiled "../../build/verified/linerating.wasm" from compiled.bytes

end Demos.LineRating.File
