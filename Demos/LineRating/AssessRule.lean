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
of the grid table's PTDFs.  The transformers' limits are their ratings of 250 MVA, 450 MVA, and
325 MVA times 0.95.  Under this rule a power is below the margin only for a rating of 0 A, since a
rating of 1 A has a power of 215 kW. -/

namespace Demos.LineRating

def wsccRule : Array UInt64 := #[1, 215718267, 68, 237500, 427500, 308750]

def assess (xs : Array UInt64) : Assessment := assessWith line Network.wscc wsccRule xs

end Demos.LineRating
