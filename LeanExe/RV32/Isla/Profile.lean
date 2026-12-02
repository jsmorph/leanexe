module

public import LeanExe.A64.Isla.Trace

@[expose] public section

/-!
The profile of the traces of `tests/isla/rv32-traces.sh`: the registers outside the model that some
committed trace reads, with the values that the configuration gives them, and the values that it
leaves unknown as the fields of `Unknown`.  A theorem of `Agrees` takes `sys u` as its profile and
holds for every `u`.  `-R` sets `cur_privilege` to `Machine` and `misa` to `0x40001104`, and the
harness writes `nextPC` before the trace reads it, so its initial value is unknown.  The traces of
the loads and stores assume the reset values of `mstatus`, `menvcfg`, and `mhartid`, no HTIF
address, and the three PMA regions of the configuration as sail-riscv generates it, which
`tests/isla/rv32-config.diff` leaves: RAM from 0x80000000, I/O from 0x02000000 with the CLINT and
the MMIO window, and read-only I/O from 0x1000.  They read `senvcfg`, which the configuration leaves
unknown.
-/

namespace LeanExe.RV32.Isla

open LeanExe.A64.Isla (Val Sys acc)

/-- The values that the configuration leaves unknown and some committed trace reads: the initial
`nextPC` and `senvcfg`. -/
structure Unknown where
  nextPC : BitVec 32
  senvcfg : BitVec 64

/-- The attributes of a PMA region of the configuration, with the fields of Sail's
`PMA_Attributes` in the order of the traces. -/
def pmaAttributes (atomic : String) (cacheable coherent executable : Bool) (memType : String)
    (granule : Nat) (readIdempotent : Bool) (reservability : String) (cbo pte : Bool)
    (writable writeIdempotent : Bool) : Val :=
  .struct [("atomic_support", .enum atomic), ("cacheable", .bool cacheable),
    ("coherent", .bool coherent), ("executable", .bool executable), ("mem_type", .enum memType),
    ("misaligned_atomicity_granule_size_exp", .bits 128 granule),
    ("misaligned_exceptions", .struct [("amo", .enum "AccessFault"), ("load_store", .enum "None"),
      ("lrsc", .enum "AccessFault"), ("vector", .enum "None")]),
    ("read_idempotent", .bool readIdempotent), ("readable", .bool true),
    ("reservability", .enum reservability), ("supports_cbo_zero", .bool cbo),
    ("supports_pte_read", .bool pte), ("supports_pte_write", .bool pte),
    ("vector_misaligned_atomicity_granule_size_exp", .bits 128 granule),
    ("writable", .bool writable), ("write_idempotent", .bool writeIdempotent)]

/-- A PMA region of the configuration: its attributes, base, and size. -/
def pmaRegion (attributes : Val) (base : Nat) (inDeviceTree : Bool) (size : Nat) : Val :=
  .struct [("attributes", attributes), ("base", .bits 64 base),
    ("include_in_device_tree", .bool inDeviceTree), ("size", .bits 64 size)]

/-- The configuration's PMA regions: RAM, the I/O region of the CLINT and the MMIO window, and the
read-only I/O region from 0x1000. -/
def pmaRegions : Val :=
  .vec [pmaRegion (pmaAttributes "AMOCASQ" true true true "MainMemory" 4 true "RsrvEventual" true
      true true true) 0x80000000 true 0x80000000,
    pmaRegion (pmaAttributes "AMONone" false true false "IOMemory" 0 false "RsrvNone" false false
      true false) 0x02000000 false 0x10000000,
    pmaRegion (pmaAttributes "AMONone" true false false "IOMemory" 0 true "RsrvNone" false false
      false true) 0x1000 false 0x1000]

/-- The registers outside the model of the traces of `rv32-traces.sh`. -/
def sys (u : Unknown) : Sys
  | "cur_privilege" => some (.enum "Machine")
  | "misa" => some (.struct [("bits", .bits 32 0x40001104)])
  | "nextPC" => some (.bits 32 u.nextPC.toNat)
  | "mstatus" => some (.struct [("bits", .bits 64 0)])
  | "menvcfg" => some (.struct [("bits", .bits 64 0)])
  | "senvcfg" => some (.struct [("bits", .bits 64 u.senvcfg.toNat)])
  | "mhartid" => some (.bits 32 0)
  | "htif_tohost_base" => some (.enum "None")
  | "pma_regions" => some pmaRegions
  | "__monomorphize_reads" => some (.bool false)
  | "__monomorphize_writes" => some (.bool false)
  | _ => none

theorem sys_get (u : Unknown) (r : String) (al : List String) :
    (sys u).get r al = (sys u r).bind (acc al) := rfl

end LeanExe.RV32.Isla
