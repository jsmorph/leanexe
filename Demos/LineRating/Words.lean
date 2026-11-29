module

public import Demos.LineRating.Program
public import Demos.LineRating.Spec

@[expose] public section

/-! The meaning of the authorizer's words in the specification's terms.  `profileOf` and
`snapshotOf` read the profile table and the input words into the records of `Spec`, and
`currentOf` the proposed short-term current.  `LineValid` is the validity condition of a profile
table, which `line_valid` proves for the test line, and `InputValid` the condition on the first
nine input words that the authorizer's checks before the hot test accept. -/

namespace Demos.LineRating.Words

open Spec

/-- The profile that a table holds. -/
def profileOf (tab : Array UInt64) : Profile where
  tMax := tab[1]!.toNat
  resMax := tab[2]!.toNat
  absorb := tab[3]!.toNat
  ambMin := tab[4]!.toNat
  ambMax := tab[5]!.toNat
  window := tab[6]!.toNat
  capMin := tab[7]!.toNat
  entries := tab[8]!.toNat
  azimuth := tab[9]!.toNat
  speed j := tab[10 + 3 * j]!.toNat
  angle j := tab[11 + 3 * j]!.toNat
  coeff j := tab[12 + 3 * j]!.toNat

/-- The snapshot that input words hold. -/
def snapshotOf (xs : Array UInt64) : Snapshot where
  time := xs[1]!.toNat
  tempHigh := xs[2]!.toNat
  ambLow := xs[3]!.toNat
  ambHigh := xs[4]!.toNat
  windLow := xs[5]!.toNat
  irrHigh := xs[6]!.toNat
  dirStart := xs[7]!.toNat
  dirWidth := xs[8]!.toNat

/-- The proposed short-term current that input words hold. -/
def currentOf (xs : Array UInt64) : ℕ := xs[9]!.toNat

/-- The validity condition of a profile table: the ranges that keep the authorizer's arithmetic
exact, an ambient range below `T_max`, an azimuth below 1,800, at most 256 entries, and a size of
10 words and 3 for each entry. -/
structure LineValid (tab : Array UInt64) : Prop where
  size : tab.size = 10 + 3 * tab[8]!.toNat
  version : tab[0]! = 2
  tMax : tab[1]!.toNat ≤ 2 ^ 16
  resMax : tab[2]!.toNat ≤ 2 ^ 20
  absorb : tab[3]!.toNat ≤ 2 ^ 17
  ambOrder : tab[4]!.toNat ≤ tab[5]!.toNat
  ambBelow : tab[5]!.toNat < tab[1]!.toNat
  window : tab[6]!.toNat ≤ 2 ^ 12
  capMin : tab[7]!.toNat ≤ 2 ^ 36
  entries : tab[8]!.toNat ≤ 256
  azimuth : tab[9]!.toNat < 1800
  coeff : ∀ j < tab[8]!.toNat, tab[12 + 3 * j]!.toNat ≤ 2 ^ 30

/-- The first nine input words that the authorizer's checks before the hot test accept. -/
structure InputValid (tab xs : Array UInt64) : Prop where
  version : xs[0]! = 2
  time : xs[1]!.toNat < 2 ^ 40
  tempHigh : xs[2]!.toNat ≤ 2 ^ 16
  ambLow : xs[3]!.toNat ≤ 2 ^ 16
  ambHigh : xs[4]!.toNat ≤ 2 ^ 16
  wind : xs[5]!.toNat ≤ 2 ^ 16
  irr : xs[6]!.toNat ≤ 2 ^ 11
  dirStart : xs[7]!.toNat < 3600
  dirWidth : xs[8]!.toNat ≤ 3600
  ambOrder : xs[3]!.toNat ≤ xs[4]!.toNat
  ambRange : (profileOf tab).ambMin ≤ (snapshotOf xs).ambLow ∧
    (snapshotOf xs).ambHigh ≤ (profileOf tab).ambMax

end Demos.LineRating.Words
