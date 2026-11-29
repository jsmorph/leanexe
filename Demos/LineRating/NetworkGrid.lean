module

public import Demos.LineRating.NetworkProgram

@[expose] public section

/-! The grid tables of the network check, with the check under each.

The test network has four buses, the slack bus 0, and five lines of equal reactance, 0–1, 1–2,
2–3, 3–0, and 0–2, whose PTDFs in ppm `tests/linerating/ieee738.py network` computes exactly from
the reduced susceptance matrix.  Each PTDF is a multiple of 125,000 ppm.  `check` is the network
check under this table.

The WSCC 9-bus system is the network of Anderson and Fouad, *Power System Control and
Stability*, with their bus numbers: generators at buses 1, 2, and 3 connect through transformers
to buses 4, 7, and 9, and loads sit at buses 5, 6, and 8.  MATPOWER's `case9` holds the same
branches and reactances and numbers the buses 5, 6, 7, 8, and 9 as 9, 5, 8, 7, and 6.  The table
`wscc` takes bus 1 as the slack and the buses 2 to 9 in order as its buses 0 to 7, and it lists
the lines 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9 as lines 0 to 5 and the transformers 1–4, 2–7, and 3–9
as lines 6 to 8.  `ieee738.py network` computes its PTDFs from the branch reactances per unit on
100 MVA, 1–4 0.0576, 2–7 0.0625, 3–9 0.0586, 4–5 0.085, 4–6 0.092, 5–7 0.161, 6–9 0.170, 7–8
0.072, and 8–9 0.1008, with exact rational arithmetic on the reduced susceptance matrix, and
rounds each to the nearest ppm.  `Demos.LineRating.Network.Wscc.wscc_ptdf` proves that each entry
is the PTDF of the DC model of these reactances rounded to the nearest ppm.  `checkWscc` is the
network check under this table. -/

namespace Demos.LineRating.Network

def grid : Array UInt64 :=
  #[1, 5, 3,
    18446744073708926616, 18446744073709301616, 18446744073709426616,
    375000, 18446744073709301616, 18446744073709426616,
    125000, 250000, 18446744073709176616,
    125000, 250000, 625000,
    18446744073709301616, 18446744073709051616, 18446744073709301616]

def check (xs : Array UInt64) : Check := checkWith grid xs

def wscc : Array UInt64 :=
  #[1, 9, 8,
    18446744073708912956, 18446744073709166775, 0, 18446744073708676469,
    18446744073709416481, 18446744073708912956, 18446744073709018714, 18446744073709166775,
    18446744073709190276, 18446744073708936457, 0, 18446744073709426763,
    18446744073708686751, 18446744073709190276, 18446744073709084518, 18446744073708936457,
    18446744073708912956, 18446744073709166775, 0, 124853,
    18446744073709416481, 18446744073708912956, 18446744073709018714, 18446744073709166775,
    18446744073709190276, 18446744073708936457, 0, 18446744073709426763,
    135135, 18446744073709190276, 18446744073709084518, 18446744073708936457,
    361340, 18446744073709166775, 0, 124853,
    18446744073709416481, 361340, 18446744073709018714, 18446744073709166775,
    361340, 18446744073709166775, 0, 124853,
    18446744073709416481, 361340, 467098, 18446744073709166775,
    18446744073708551616, 18446744073708551616, 18446744073708551616, 18446744073708551616,
    18446744073708551616, 18446744073708551616, 18446744073708551616, 18446744073708551616,
    1000000, 0, 0, 0,
    0, 0, 0, 0,
    0, 1000000, 0, 0,
    0, 0, 0, 0]

def checkWscc (xs : Array UInt64) : Check := checkWith wscc xs

end Demos.LineRating.Network
