module

public import Verified.Reflect.Command
public import Demos.LineRating.Flat
public import Demos.LineRating.AssessRule
public meta import Demos.LineRating.Line
public meta import Demos.LineRating.NetworkGrid
public meta import Demos.LineRating.AssessRule

@[expose] public section

/-! The line rating authorizer, the network check, and the combined assessment, compiled by the
verified compiler with the test lines' profile table, the tables of the test grid and the WSCC
9-bus grid, and the WSCC grid's conversion rule.  `rate` and `short` pass the table `line` to
`rateWith` and `shortWith`, `check` and `checkWscc` pass the tables `grid` and `wscc` to
`checkWith`, and `assess` passes `line`, `wscc`, and `wsccRule` to `assessWith`.  The compilation raises `maxRecDepth`: at the default
limit it stopped with "maximum recursion depth has been reached" once the test lines' table grew
from 25 words to 163, and the table now has 562. -/

namespace Demos.LineRating.Verified

open _root_.Demos.LineRating
open _root_.Demos.LineRating.Network

set_option maxRecDepth 100000 in
verified_compile compiled := [rangeOk, ambientOk, attack, coolCoeff, heatOut, solarIn, passes,
  search, reject, rateWith, rejectShort, duration, shortWith, rate, short, boxOk, limitsOk,
  orderOk, flowRange, lineOk, firstOverload, checkWith, check, checkWscc, snapshotAt, ratedPower,
  convertLimit, lineResult, checkInputOf, faultOf, faultStatus, rejectAssess, assessWith, assess]

end Demos.LineRating.Verified
