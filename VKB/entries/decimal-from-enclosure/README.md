# Deciding decimal digits from an enclosure

A program that retains an exact rational reference can use a binary64 interval to decide a rounded decimal. Recover each endpoint as a dyadic rational using `Wasm.IEEE64.scaledValue` in units of the least subnormal. Its cast to the reals equals `CodeLib.IEEE64.value` by definition.

Under the acceptance premise of `Library.Numerics.Interval.Encloses`, the reference lies between the endpoints. Apply the same monotone rounding function to both inequalities. When both rounded endpoints agree, that value is the rounded reference. When they differ, round the exact reference. This last branch covers ties even when the interval is very narrow.

`Demos.Pump.digits_correct` proves this for rounding a nonnegative probability to four decimal places. On the observations in `tests/pump/wasm.mjs` whose posterior is exactly 5/32, the two endpoints round to different values, and `Demos.Pump.digits` returns 1563.
