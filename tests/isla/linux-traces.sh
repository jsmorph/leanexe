#!/usr/bin/env bash
# The Isla traces of a Linux process at EL0 (PSTATE.EL 0b00, PSTATE.SP 0b0, the state in which
# Linux runs a process, PSR_MODE_EL0t, arch/arm64/include/asm/processor.h line 339 of Linux 7.0)
# in one of two profiles of the kernel.  Under vhe, the host's kernel at EL2 with FEAT_VHE, under
# which HCR_EL2.{E2H, TGE} is {1, 1} and the registers of EL2 govern EL0, the script traces the
# forms of the A64 back end's Linux executables (LeanExe/A64/Linux.lean) whose behaviour depends
# on the exception level, and SVC #0.  Under el1, a kernel at EL1 under KVM on a host with VHE,
# with HCR_EL2.TGE clear, it traces SVC #0 alone.  The traces come from the Sail model, Isla, Z3,
# the IR copies, and the features of the profile kvm of tests/isla/traces.sh, those of the KVM
# guest on the host's cores, which lack FEAT_SPE: the host's cores implement it, and with it a
# taken branch and exception entry also update the sampling state of the Statistical Profiling
# Extension, which no form of the model reads.
#
# The registers of the kernel's or the firmware's configuration that a trace reads are symbolic,
# but for the debug registers OSLSR_EL1, OSDLR_EL1, DBGPRCR_EL1, MDCCSR_EL0, and _EDSCR, and
# VTCR_EL2, which take the values of traces.sh, and FPCR.  A reset constraint fixes some of their
# bits at the values that Linux 7.0 or the boot protocol gives them, and the traces cover every
# value of the bits that they test and no constraint fixes:
#   HCR_EL2.E2H (34) 1 and TGE (27) 1 under vhe, HCR_HOST_VHE_FLAGS (kvm_arm.h line 106); E2H 1,
#     TGE 0, and RW (31) 1 under el1, HCR_GUEST_FLAGS of a 64-bit guest (kvm_arm.h line 100 and
#     kvm_emulate.h line 107) on a host with VHE, where KVM sets E2H (arch/arm64/kvm/sys_regs.c
#     lines 5594 to 5595).
#   SCR_EL3.NS (0) 1 and RW (10) 1: the kernel runs in Non-secure state with AArch64 below EL3
#     (Documentation/arch/arm64/booting.rst).
#   For the floating-point forms, CPTR_EL2.{FPEN, ZEN} (21:20, 17:16), which E2H gives
#     CPACR_EL1's layout, at 0b11 and 0b01: floating point enabled at EL0 and EL1
#     (cpu_enable_fpsimd, arch/arm64/kernel/fpsimd.c lines 2026 to 2031) and SVE at EL1 alone
#     (line 1093), since exec clears TIF_SVE (fpsimd_flush_thread) and the program executes no SVE
#     instruction; CPTR_EL3.TFP (10) 0 (booting.rst); ZCR_EL2.LEN (3:0) 0, the vector length of
#     128 bits, which Linux writes through ZCR_EL1 under E2H (fpsimd.c line 1096) and which is
#     the only one that the host's cores implement; FPCR at 0x02000000, which the executable's
#     runtime writes first.
#   For SVC #0, MDCR_EL2.TDE (8) 0, which KVM sets only for a guest that its VMM debugs
#     (arch/arm64/kvm/debug.c line 57), MDSCR_EL1.SS (0) 0, no software step, which a tracer or a
#     uprobe sets, and HFGITR_EL2.SVC_EL0 (52) 0, no trap of SVC.  SCTLR_ELx, TCR_ELx, and
#     VBAR_ELx of the kernel's level and every field of PSTATE but EL, SP, and nRW are symbolic.
#     The trace leaves MaybeZeroSVEUppers abstract with --abstract: with SVE enabled at the
#     target level it zeroes, at each CONSTRAINED UNPREDICTABLE choice, the bits of Z0 to Z31
#     above the vector length, of P0 to P15, and of FFR, whose 2^49 paths exceed Isla's memory.
# The branches leave TCR_EL2 symbolic, as traces.sh leaves TCR_EL1.
#
# Usage: tests/isla/linux-traces.sh vhe|el1 [DIR [FORM...]]
# DIR defaults to tests/isla/linux-PROFILE, and the forms FORM, when given, limit the run.  Under
# el1 the script traces svc alone.  For each form, the script writes DIR/FORM.opcode and
# DIR/FORM.trace.  Isla prints the fields of a struct value in an order that changes from run to
# run, and tests/isla/canonical-trace.py sorts them by name.  ISLA_IR names the directory of the IR
# copies, ~/isla-probe/ir unless set, which the commands of traces.sh make.
set -euo pipefail
profile=$1
dir=${2:-tests/isla/linux-$profile}
shift $(($# < 2 ? $# : 2))
probe=$HOME/isla-probe
export LD_LIBRARY_PATH=$probe/z3/install/lib
case $profile in
  vhe) tge=1 el=2 ;;
  el1) tge=0 el=1 ;;
esac
mkdir -p $dir
base=(-C $probe/isla-patched/configs/armv9p4.toml -f isla_footprint_no_init -s --simplify-registers --tree
  -I __isla_vector_gpr=true -I __supported_pa_size=40)
while read -r setting; do
  base+=(-I "$setting")
done <tests/isla/kvm/features
base+=(-R PSTATE.EL=0b00 -R PSTATE.SP=0b0
  -R "OSLSR_EL1={bits=0x0000000000000008}" -R "OSDLR_EL1={bits=0x0000000000000000}"
  -R "DBGPRCR_EL1={bits=0x0000000000000000}" -R "MDCCSR_EL0={bits=0x0000000000000000}"
  -R "_EDSCR={bits=0x02000002}" -R "VTCR_EL2={bits=0x0000000000000000}"
  -R "HCR_EL2=undefined:%struct HCR_EL2_Type" -R "SCR_EL3=undefined:%struct SCR_EL3_Type"
  --reset-constraint "= ((_ extract 34 34) HCR_EL2.bits) #b1"
  --reset-constraint "= ((_ extract 27 27) HCR_EL2.bits) #b$tge")
[ $profile = vhe ] || base+=(--reset-constraint "= ((_ extract 31 31) HCR_EL2.bits) #b1")
base+=(--reset-constraint "= ((_ extract 0 0) SCR_EL3.bits) #b1"
  --reset-constraint "= ((_ extract 10 10) SCR_EL3.bits) #b1")
branch=(-R "TCR_EL$el=undefined:%struct TCR_EL${el}_Type")
fp=(-R "CPTR_EL2=undefined:%struct CPTR_EL2_Type" -R "CPTR_EL3=undefined:%struct CPTR_EL3_Type"
  -R "ZCR_EL2=undefined:%struct ZCR_EL2_Type" -R "ZCR_EL3=undefined:%struct ZCR_EL3_Type"
  -R "SMCR_EL2=undefined:%struct SMCR_EL2_Type" -R "SMCR_EL3=undefined:%struct SMCR_EL3_Type"
  --reset-constraint "= ((_ extract 21 20) CPTR_EL2.bits) #b11"
  --reset-constraint "= ((_ extract 17 16) CPTR_EL2.bits) #b01"
  --reset-constraint "= ((_ extract 10 10) CPTR_EL3.bits) #b0"
  --reset-constraint "= ((_ extract 3 0) ZCR_EL2.bits) #b0000"
  --reset-constraint "= ((_ extract 3 0) SMCR_EL3.bits) #b0000"
  -R "FPCR={bits=0x0000000002000000}")
svc=(-R "MDCR_EL2=undefined:%struct MDCR_EL2_Type" -R "MDSCR_EL1=undefined:%struct MDSCR_EL1_Type"
  -R "HFGITR_EL2=undefined:%struct HFGITR_EL2_Type" -R "SCTLR_EL$el=undefined:%struct SCTLR_EL${el}_Type"
  -R "TCR_EL$el=undefined:%struct TCR_EL${el}_Type" -R "VBAR_EL$el=undefined:%bv64" --abstract MaybeZeroSVEUppers
  --reset-constraint "= ((_ extract 8 8) MDCR_EL2.bits) #b0"
  --reset-constraint "= ((_ extract 0 0) MDSCR_EL1.bits) #b0"
  --reset-constraint "= ((_ extract 52 52) HFGITR_EL2.bits) #b0")
while IFS='|' read -r name ir group flag value opcode; do
  [ $profile = vhe ] || [ $name = svc ] || continue
  [ $# = 0 ] || printf '%s\n' "$@" | grep -qx $name || continue
  case $group in
    none) opts=() ;;
    branch) opts=("${branch[@]}") ;;
    fp) opts=("${fp[@]}") ;;
    svc) opts=("${svc[@]}") ;;
  esac
  [ -z "$flag" ] || opts+=("$flag" "$value")
  echo "$opcode" >$dir/$name.opcode
  $probe/isla-patched/target/release/isla-footprint -A ${ISLA_IR:-$probe/ir}/armv9p4-$ir.ir "${base[@]}" "${opts[@]}" \
    --partial -i "$opcode" </dev/null | uv run tests/isla/canonical-trace.py >$dir/$name.trace
done <<'EOF'
svc|checked|svc|||11010100000000000000000000000001
add-imm|checked|none|-L|AddWithCarry|1001000100 imm12:12 Rn:5 Rd:5
sub-imm|checked|none|-L|AddWithCarry|1101000100 imm12:12 Rn:5 Rd:5
subs-imm|checked|none|-L|AddWithCarry|1111000100 imm12:12 Rn:5 Rd:5
b|checked|branch|||000101 imm26:26
bl|checked|branch|||100101 imm26:26
cbz|checked|branch|||10110100 imm19:19 Rt:5
cbnz|checked|branch|||10110101 imm19:19 Rt:5
ret|checked|branch|||1101011001011111000000 Rn:5 00000
b-cond|checked|branch|-L|ConditionHolds|01010100 imm19:19 0 cond:4
fmov-dx|checked-fp|fp|||1001111001100111000000 Rn:5 Rd:5
fmov-xd|checked-fp|fp|||1001111001100110000000 Rn:5 Rd:5
fadd|checked-fp|fp|--abstract|FPAdd64|00011110011 Rm:5 001010 Rn:5 Rd:5
fsub|checked-fp|fp|--abstract|FPSub64|00011110011 Rm:5 001110 Rn:5 Rd:5
fmul|checked-fp|fp|--abstract|FPMul64|00011110011 Rm:5 000010 Rn:5 Rd:5
fdiv|checked-fp|fp|--abstract|FPDiv64|00011110011 Rm:5 000110 Rn:5 Rd:5
fsqrt|checked-fp|fp|--abstract|FPSqrt64|0001111001100001110000 Rn:5 Rd:5
ucvtf|checked-fp|fp|--abstract|FixedToFP64|1001111001100011000000 Rn:5 Rd:5
fcvtzu|checked-fp|fp|--abstract|FPToFixed64|1001111001111001000000 Rn:5 Rd:5
fcmp|checked-fp|fp|--abstract|FPCompare|00011110011 Rm:5 001000 Rn:5 00000
fmov-sw|checked-fp|fp|||0001111000100111000000 Rn:5 Rd:5
fmov-ws|checked-fp|fp|||0001111000100110000000 Rn:5 Rd:5
fadd-s|checked-fp|fp|--abstract|FPAdd32|00011110001 Rm:5 001010 Rn:5 Rd:5
fsub-s|checked-fp|fp|--abstract|FPSub32|00011110001 Rm:5 001110 Rn:5 Rd:5
fmul-s|checked-fp|fp|--abstract|FPMul32|00011110001 Rm:5 000010 Rn:5 Rd:5
fdiv-s|checked-fp|fp|--abstract|FPDiv32|00011110001 Rm:5 000110 Rn:5 Rd:5
fsqrt-s|checked-fp|fp|--abstract|FPSqrt32|0001111000100001110000 Rn:5 Rd:5
frintn-s|checked-fp|fp|--abstract|FPRoundInt32|0001111000100100010000 Rn:5 Rd:5
ucvtf-sx|checked-fp|fp|--abstract|FixedToFP64_32|1001111000100011000000 Rn:5 Rd:5
scvtf-sw|checked-fp|fp|--abstract|FixedToFP32_32|0001111000100010000000 Rn:5 Rd:5
fcvtzu-xs|checked-fp|fp|--abstract|FPToFixed32_64|1001111000111001000000 Rn:5 Rd:5
fcvtzs-ws|checked-fp|fp|--abstract|FPToFixed32_32|0001111000111000000000 Rn:5 Rd:5
fcmp-s|checked-fp|fp|--abstract|FPCompare|00011110001 Rm:5 001000 Rn:5 00000
EOF
