module

public import Demos.LineRating.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! The file theorems of `build/verified/linerating.wasm`, which `tests/verified/run.sh` checks with
`tools/leanrun --timeout 10m lake env lean Demos/LineRating/File.lean` after it writes the file.
The file holds `encode compiled.module`, which `compiled.encoded` states as literal bytes, so it
decodes to the module whose exports `Demos.LineRating.Module` describes. -/

namespace Demos.LineRating.File

open Demos.LineRating.Verified

file_theorems linerating compiled "../../build/verified/linerating.wasm" from compiled.bytes

end Demos.LineRating.File
