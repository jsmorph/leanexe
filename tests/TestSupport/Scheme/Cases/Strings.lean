module

@[expose] public section

/-! The case executable's programs of the family of strings, characters, and symbols and the
other milestone-4 data procedures (track B), which `TestSupport.Scheme.Cases.cases` runs after
those of milestones 1 and 2. -/

namespace TestSupport.Scheme.Cases.Strings

/-- Programs beyond the family's corpus that the case executable runs in the three modes and
compares with the reference semantics. -/
def programs : List String := []

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments, `cap`, `outCap`, and `fuel`, and the expected bytes. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) := []

end TestSupport.Scheme.Cases.Strings
