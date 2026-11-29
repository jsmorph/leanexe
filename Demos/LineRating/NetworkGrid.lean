module

public import Demos.LineRating.NetworkProgram

@[expose] public section

/-! The grid table of the test network: four buses, the slack bus 0, and five lines of equal
reactance, 0–1, 1–2, 2–3, 3–0, and 0–2, whose PTDFs in ppm `tests/linerating/ieee738.py network`
computes exactly from the reduced susceptance matrix.  Each PTDF is a multiple of 125,000 ppm.
`check` is the network check under this table. -/

namespace Demos.LineRating.Network

def grid : Array UInt64 :=
  #[1, 5, 3,
    18446744073708926616, 18446744073709301616, 18446744073709426616,
    375000, 18446744073709301616, 18446744073709426616,
    125000, 250000, 18446744073709176616,
    125000, 250000, 625000,
    18446744073709301616, 18446744073709051616, 18446744073709301616]

def check (xs : Array UInt64) : Check := checkWith grid xs

end Demos.LineRating.Network
