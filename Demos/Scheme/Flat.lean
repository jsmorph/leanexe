module

public import Demos.Scheme.Machine.Run
public import Demos.Scheme.Machine.Names
public import LeanExe.Pipeline.Implements

@[expose] public section

/-! The flattenings of the arena's slot and of the machine record, the tuples of their fields,
which the verified compiler needs for arrays of slots and for the record. -/

namespace Demos.Scheme.Machine

open LeanExe.Pipeline

instance : Flat Demos.Scheme.Machine.Slot (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.kind, s.a, s.b, s.c, s.d)⟩

instance : Flat Machine (Array Demos.Scheme.Machine.Slot × Array UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Array UInt64) :=
  ⟨fun m => (m.heap, m.out, m.top, m.cap, m.outLen, m.outCap, m.mode, m.status, m.detail, m.pos,
    m.x, m.env, m.val, m.args, m.nargs, m.k, m.forms, m.syms, m.aux, m.runMode, m.scr)⟩

end Demos.Scheme.Machine
