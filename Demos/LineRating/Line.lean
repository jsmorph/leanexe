module

public import Demos.LineRating.Program

@[expose] public section

/-! The profile table of the test line, a Drake 795 kcmil 26/7 ACSR conductor, the conductor of
the worked example of IEEE Std 738-2012, at sea level: a maximum temperature of 100 °C, 37,315 cK,
a resistance bound of 93,905 nΩ/m, the standard's interpolation at 100 °C rounded up, an
absorptivity of 0.8 times a diameter of 28.14 mm, 22,512 μm, an ambient range from −40 °C to
50 °C, a window of 900 s, a heat capacity bound of 1,300 J/(m·K), a critical span of azimuth 77°,
that of line 7–8 of the console's grid, and 51 cooling entries from
`tests/linerating/ieee738.py table`.  The entries are triples of wind speed, least attack angle,
and coefficient: attack angles of 0° to 90° in steps of 15° at each wind speed from 0.5 to 5 m/s,
and the angle 0° alone at 0 and 0.3 m/s, so that the table gives no credit for the attack angle
below 0.5 m/s.  `rate` and `short` are the authorizer's two functions under this table. -/

namespace Demos.LineRating

def line : Array UInt64 :=
  #[2, 37315, 93905, 22512, 23315, 32315, 900, 13000000000, 51, 770,
    0, 0, 13225606, 30, 0, 13225606, 50, 0, 13225606, 50, 150, 13338022,
    50, 300, 13700771, 50, 450, 15007339, 50, 600, 15747354, 50, 750, 16179098,
    50, 900, 16773358, 61, 0, 13225606, 61, 150, 13478973, 61, 300, 14618467,
    61, 450, 16116367, 61, 600, 16935262, 61, 750, 17413026, 61, 900, 18070629,
    100, 0, 13257742, 100, 150, 14662860, 100, 300, 17499868, 100, 450, 19428702,
    100, 600, 20483186, 100, 750, 21098398, 100, 900, 21945188, 150, 0, 13599149,
    150, 150, 17433625, 150, 300, 21052014, 150, 450, 23512096, 150, 600, 24857011,
    150, 750, 25641668, 150, 900, 26721685, 200, 0, 14801857, 200, 150, 19850958,
    200, 300, 24151058, 200, 450, 27074624, 200, 600, 28672922, 200, 750, 29605411,
    200, 900, 30888904, 300, 0, 17610905, 300, 150, 24050653, 300, 300, 29535106,
    300, 450, 33263892, 300, 600, 35302402, 300, 750, 36491720, 300, 900, 38128719,
    500, 0, 22276301, 500, 150, 31025697, 500, 300, 38477178, 500, 450, 43543313,
    500, 600, 46312945, 500, 750, 47928818, 500, 900, 50152935]

def rate (xs : Array UInt64) : Decision := rateWith line xs

def short (xs : Array UInt64) : Short := shortWith line xs

end Demos.LineRating
