module

public import Demos.Scheme.Machine.Engine
public import Demos.Scheme.Machine.Names
public import LeanExe.Pipeline.Implements

@[expose] public section

/-! The flattenings of the arena's slot, of the machine record, and of a session, the tuples of
their fields, which the verified compiler needs for arrays of slots and for the records. -/

namespace Demos.Scheme.Machine

open LeanExe.Pipeline

instance : Flat Demos.Scheme.Machine.Slot (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.kind, s.a, s.b, s.c, s.d)⟩

instance : Flat Machine (Array Demos.Scheme.Machine.Slot × Array UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64) :=
  ⟨fun m => (m.heap, m.out, m.top, m.cap, m.outLen, m.outCap, m.mode, m.status, m.detail, m.pos,
    m.x, m.env, m.val, m.args, m.nargs, m.k, m.forms, m.syms, m.aux, m.runMode, m.host, m.req,
    m.reqPort, m.reqStart, m.reqLen, m.reqMode, m.outMark, m.inBase, m.lcol, m.lpos, m.tloc, m.loc,
    m.flags, m.inPort, m.nextPort, m.cinSaved)⟩

instance : Flat Session (Machine × LeanExe.Bytes × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.m, s.inp, s.sid, s.reqId, s.yield, s.reply)⟩

end Demos.Scheme.Machine
