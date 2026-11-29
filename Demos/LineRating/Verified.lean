module

public import Verified.Reflect.Command
public import Demos.LineRating.Flat
public meta import Demos.LineRating.Line
public meta import Demos.LineRating.NetworkGrid

@[expose] public section

/-! The line rating authorizer and the network check, compiled by the verified compiler with the
test line's profile table and the test grid's table.  `rate` and `short` pass the table `line` to
`rateWith` and `shortWith`, and `check` passes the table `grid` to `checkWith`. -/

namespace Demos.LineRating.Verified

open _root_.Demos.LineRating
open _root_.Demos.LineRating.Network

verified_compile compiled := [rangeOk, ambientOk, coolCoeff, heatOut, solarIn, passes, search,
  reject, rateWith, rejectShort, duration, shortWith, rate, short, boxOk, limitsOk, orderOk,
  flowRange, lineOk, firstOverload, checkWith, check]

end Demos.LineRating.Verified
