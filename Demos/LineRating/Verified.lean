module

public import Verified.Reflect.Command
public import Demos.LineRating.Flat
public meta import Demos.LineRating.Line
public meta import Demos.LineRating.NetworkGrid

@[expose] public section

/-! The line rating authorizer and the network check, compiled by the verified compiler with the
test line's profile table and the tables of the test grid and the WSCC 9-bus grid.  `rate` and
`short` pass the table `line` to `rateWith` and `shortWith`, and `check` and `checkWscc` pass the
tables `grid` and `wscc` to `checkWith`. -/

namespace Demos.LineRating.Verified

open _root_.Demos.LineRating
open _root_.Demos.LineRating.Network

verified_compile compiled := [rangeOk, ambientOk, coolCoeff, heatOut, solarIn, passes, search,
  reject, rateWith, rejectShort, duration, shortWith, rate, short, boxOk, limitsOk, orderOk,
  flowRange, lineOk, firstOverload, checkWith, check, checkWscc]

end Demos.LineRating.Verified
