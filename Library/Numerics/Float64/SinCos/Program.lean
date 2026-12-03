module

public import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! A program of the verified compiler: `sincos x`, the pair `(sin x, cos x)` of the Trig family
with one argument reduction.  The tests on the high word and the reduction `Trig.remPio2` are
those of `Trig.sinWith` and `Trig.cosWith`, which `sincosWith` runs once and whose quadrant it
uses for both kernels, so its two results are the words of `Trig.sin x` and `Trig.cos x`
(`SinCosTheorem.sincos_eq`) and their accuracy theorems apply.  The program is the repository's
own, built from the port of fdlibm in `Trig.Program`. -/

namespace Library.Numerics.Float64.SinCos

open Library.Numerics.Float64

/-- `(sin x, cos x)` with the tables `inv` and `half` of `2/π` and `π/2`. -/
def sincosWith (inv half : Array UInt64) (x : Float) : Float × Float :=
  let ix := (x.toBits >>> 32) &&& 0x7fffffff
  if ix ≤ 0x3fe921fb then
    (if ix < 0x3e500000 then x else Trig.kernelSin x 0.0 false,
      if ix < 0x3e46a09e then 1.0 else Trig.kernelCos x 0.0)
  else if 0x7ff00000 ≤ ix then (x - x, x - x)
  else
    let (n, y0, y1) := Trig.remPio2 inv half x.abs
    let q := n &&& 3
    let s := if q == 0 then Trig.kernelSin y0 y1 true
      else if q == 1 then Trig.kernelCos y0 y1
      else if q == 2 then -Trig.kernelSin y0 y1 true
      else -Trig.kernelCos y0 y1
    let c := if q == 0 then Trig.kernelCos y0 y1
      else if q == 1 then -Trig.kernelSin y0 y1 true
      else if q == 2 then -Trig.kernelCos y0 y1
      else Trig.kernelSin y0 y1 true
    (if x < 0.0 then -s else s, c)

/-- `(sin x, cos x)`, from the tables `Trig.invPi` and `Trig.halfPi`. -/
def sincos (x : Float) : Float × Float := sincosWith Trig.invPi Trig.halfPi x

end Library.Numerics.Float64.SinCos
