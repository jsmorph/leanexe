module

public import Library.Numerics.ErrorFree.Dot2
public import Library.Numerics.ErrorFree.TwoProductErr

@[expose] public section

/-!
The bound of the program's `dot2`, whose TwoProduct is Dekker's product.  Under the splitting and
product bounds of each pair, `TwoProductErrProof.twoProduct_err` gives `Dot2Proof.TPGood` with
`η = 2 ^ -1073`, and `Dot2Proof.dot2_bound_of` gives the bound with that `η`.
-/

namespace Library.Numerics.ErrorFree.Dot2DekkerProof

open CodeLib.IEEE64 (value Finite)
open Spec

/-- The conditions of Dekker's product at every pair: finite elements whose splittings do not
overflow and whose product times `(1 + 2 ^ -26) ^ 2` lies below the overflow threshold. -/
def PairsOk (xs ys : Array Float) : Prop :=
  ∀ i : Fin xs.size, Finite xs[i].toBits ∧ Finite ys[i.1]!.toBits ∧
    |val xs[i]| * (2 ^ 27 + 1) < overflow ∧ |val ys[i.1]!| * (2 ^ 27 + 1) < overflow ∧
    |val xs[i] * val ys[i.1]!| * (1 + 1 / 2 ^ 26) ^ 2 < overflow

/-- Dot2 of Ogita, Rump, and Oishi with Dekker's product: for `n` pairs that meet `PairsOk`, with
`n u < 1` and `(1 + u) ^ (2 n) (Σ |x_i y_i| + n (2 ^ -1073 + 1))` below the largest finite value,
the result is finite and lies within
`u |xᵀy| + γ_n² Σ |x_i y_i| + (1 + u) n (η + γ_n ((γ_n + 1) 2 ^ -1075 + η))` of `xᵀy`, where
`η = 2 ^ -1073`. -/
theorem dot2_bound (xs ys : Array Float) (hp : PairsOk xs ys) (hn : xs.size * u < 1)
    (hov : (1 + u) ^ (2 * xs.size) * (absDot xs ys + xs.size * (1 / 2 ^ 1073 + 1)) < maxFinite) :
    Finite (dot2 xs ys).toBits ∧
      |val (dot2 xs ys) - dot xs ys| ≤ u * |dot xs ys| + gamma xs.size ^ 2 * absDot xs ys +
        (1 + u) * xs.size * (1 / 2 ^ 1073 +
          gamma xs.size * ((gamma xs.size + 1) * (1 / 2 ^ 1075) + 1 / 2 ^ 1073)) :=
  Dot2Proof.dot2_bound_of xs ys (1 / 2 ^ 1073) (by positivity)
    (fun i => let h := hp i
      TwoProductErrProof.twoProduct_err _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hn hov

#print axioms dot2_bound

end Library.Numerics.ErrorFree.Dot2DekkerProof
