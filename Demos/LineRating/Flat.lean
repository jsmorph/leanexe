module

public import Demos.LineRating.Line
public import Demos.LineRating.NetworkGrid
public import LeanExe.Pipeline.Implements

@[expose] public section

/-! Representations for the verified compiler: a status is the index of its constructor, and a
result is the tuple of its fields. -/

namespace Demos.LineRating

open LeanExe.Pipeline

instance : Flat Status UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat Decision (Status × UInt64 × UInt64) :=
  ⟨fun d => (d.status, d.rating, d.expiry)⟩

instance : Flat Short (Status × UInt64 × UInt64) :=
  ⟨fun d => (d.status, d.duration, d.ends)⟩

instance : Flat Network.Status UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat Network.Check (Network.Status × UInt64) := ⟨fun d => (d.status, d.line)⟩

end Demos.LineRating
