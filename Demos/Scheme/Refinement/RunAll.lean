module

public import Demos.Scheme.Refinement.RunProof
public import Demos.Scheme.Refinement.PrepProof
public import Demos.Scheme.Refinement.StartProof

@[expose] public section

/-! Part R7's main statement: `runSound` from the composition `runSound_of` with the preparation
(`prepSpec`) and the start of the evaluation (`startSpec`). -/

namespace Demos.Scheme.Refinement

theorem runSound : RunSound := runSound_of prepSpec startSpec

end Demos.Scheme.Refinement
