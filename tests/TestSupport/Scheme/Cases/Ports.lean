module

@[expose] public section

/-! The case executable's programs of the family of ports, input, and output (track D), which
`TestSupport.Scheme.Cases.cases` runs after those of the floating-point family. -/

namespace TestSupport.Scheme.Cases.Ports

/-- Programs beyond the family's corpus that the case executable runs in the three modes and
compares with the reference semantics. -/
def programs : List String := []

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments, `cap`, `outCap`, and `fuel`, and the expected bytes. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) := []

end TestSupport.Scheme.Cases.Ports
