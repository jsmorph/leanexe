module

public import Demos.LineRating.Line
public import Demos.LineRating.NetworkGrid
public import Demos.LineRating.AssessProgram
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

instance : Flat AssessStatus UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat LineResult (Status × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.status, r.rating, r.expiry, r.limit)⟩

instance : Flat Assessment (AssessStatus × UInt64 × LineResult × LineResult × LineResult ×
    LineResult × LineResult × LineResult × Network.Check) :=
  ⟨fun a => (a.status, a.line, a.line0, a.line1, a.line2, a.line3, a.line4, a.line5, a.check)⟩

end Demos.LineRating
