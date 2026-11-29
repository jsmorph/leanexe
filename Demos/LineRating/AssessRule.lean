module

public import Demos.LineRating.Line
public import Demos.LineRating.NetworkGrid
public import Demos.LineRating.AssessProgram

@[expose] public section

/-! The conversion rule of the WSCC grid, and the assessment under the test lines' profile table,
the WSCC grid's table, and that rule.  The factor 215,718,267 mW per A is `⌊√3 · 124.545 · 10⁶⌋`,
`√3` times a line-to-line voltage of 0.95 · 138 kV times a power factor of 0.95, rounded down, so
that a rating's power never exceeds the real power of that current at those bounds.  The margin
of 68 kW exceeds the bound of `Demos.LineRating.Network.Wscc.wscc_margin_le` on the rounding error
of the grid table's PTDFs.  The transformers' limits are their ratings of 275 MVA, 475 MVA, and
350 MVA times 0.95, less the margin of 68 kW, 261,182 kW, 451,182 kW, and 332,432 kW, the limits
that the console sends.  Under this rule a power is below the margin only for a rating of 0 A, since a
rating of 1 A has a power of 215 kW. -/

namespace Demos.LineRating

def wsccRule : Array UInt64 := #[1, 215718267, 68, 261182, 451182, 332432]

def assess (xs : Array UInt64) : Assessment := assessWith line Network.wscc wsccRule xs

end Demos.LineRating
