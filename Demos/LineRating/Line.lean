module

public import Demos.LineRating.Program

@[expose] public section

/-! The profile table of the test line, a Drake 795 kcmil 26/7 ACSR conductor, the conductor of
the worked example of IEEE Std 738-2012, at sea level: a maximum temperature of 100 °C, 37,315 cK,
a resistance bound of 93,905 nΩ/m, the standard's interpolation at 100 °C rounded up, an
absorptivity of 0.8 times a diameter of 28.14 mm, 22,512 μm, an ambient range from −40 °C to
50 °C, a window of 900 s, a heat capacity bound of 1,300 J/(m·K), and eight cooling entries from
`tests/linerating/ieee738.py table`, for wind speeds from 0 to 5 m/s parallel to the conductor.
`rate` and `short` are the authorizer's two functions under this table. -/

namespace Demos.LineRating

def line : Array UInt64 :=
  #[1, 37315, 93905, 22512, 23315, 32315, 900, 13000000000, 8,
    0, 13225606, 30, 13225606, 61, 13225606, 100, 13257742,
    150, 13599149, 200, 14801857, 300, 17610905, 500, 22276301]

def rate (xs : Array UInt64) : Decision := rateWith line xs

def short (xs : Array UInt64) : Short := shortWith line xs

end Demos.LineRating
