module

public import Demos.Scheme.Semantics.Datum

@[expose] public section

/-! A case of the corpus: a program with the outcome that the report and
[the profile](../profile.md) give it, written by hand. -/

namespace Demos.Scheme.Corpus

open Demos.Scheme.Semantics (bytes)

/-- A program, its expected status, and its expected text. -/
structure Case where
  name : String
  src : String
  status : UInt8
  text : String

/-- The expected bytes of a case's outcome. -/
def Case.expected (c : Case) : List UInt8 := c.status :: bytes c.text

end Demos.Scheme.Corpus
