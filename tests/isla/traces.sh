#!/usr/bin/env bash
# The Isla traces of every instruction form of LeanExe/A64/Machine.lean other than the system
# forms, in one of two processor profiles: tcg, QEMU 8.2.2's Cortex-A57 under TCG, and kvm, the
# guest of KVM in Linux 7.0 on Cortex-X925 and Cortex-A725 cores.  The
# traces come from the Armv9.4-A snapshot of the Sail model (isla-snapshots d8b31014, armv9p4.ir),
# Z3 4.12.6, and Isla e9b5d945 with tests/isla/isla-e9b5d945.patch applied, built in
# ~/isla-probe/isla-patched:
#   cp -a ~/isla-probe/isla ~/isla-probe/isla-patched && cd ~/isla-probe/isla-patched &&
#   patch -p1 < isla-e9b5d945.patch && PATH=$HOME/.cargo/bin:$PATH
#   LIBRARY_PATH=$HOME/isla-probe/z3/install/lib cargo build --release
#
# Every opcode field is symbolic, and Isla reads the general registers as a vector
# (__isla_vector_gpr), so register 31 is the only register number with paths of its own.  The
# entry point isla_footprint_no_init skips the reset, so every register that the configuration
# leaves unset is a fresh variable.  The processor runs at EL1 with SP_EL1 and the startup's
# SCTLR_EL1, TCR_EL1, and MAIR_EL1 (LeanExe/A64/Boot.lean: sctlrOn, tcrValue, mairValue); the
# branches leave TCR_EL1 symbolic.  -L AddWithCarry and -L ConditionHolds replace the flag
# computations of the forms that use them by Isla's linearized versions.
#
# The loads and stores keep TTBR0_EL1 (Sail's TTBR0_NS) symbolic over every 32-byte-aligned
# address in the RAM GiB, and the patch answers the walk's reads at TTBR0_EL1 and TTBR0_EL1 + 8
# with the startup's descriptors (LeanExe/A64/Table.lean), recording each as a read-mem event at
# the address that the walk computed.  A reset constraint, which the patch lets name the opcode's
# fields, keeps every byte of the access in the RAM GiB, X[Rn] being SP_EL1 for Rn = 31; the
# byte store's second trace, strb-uart, puts the access at the UART's data register 0x09000000,
# which descriptor 0 maps as Device memory, and the 32-bit load ldr-w-uart puts it at that register
# or at the UART's flag register 0x09000018.  The byte load ldrb keeps its byte in the RAM GiB.
#
# Each profile's directory holds its feature settings, `features`, derived from the guest's ID
# registers with Arm's feature constraints (AARCHMRS 2026-09), and
# __supported_pa_size is the guest's physical address size, 44 bits under tcg and 40 under kvm.
# The Sail model's HaveEL is true at every exception level, so the registers of EL2 and EL3 that
# the traces read take values that reproduce the profile: under tcg, EL2 and EL3 are absent, and
# every control that the traces test has the value that gives the absent level's effect; under
# kvm, the controls are those of KVM in Linux 7.0 and of Linux's boot protocol, except
# HCR_EL2.VM, whose second stage the trusted base covers, and SCR_EL3.EA and NMEA, which only the
# exception entry of the SP alignment fault tests and whose firmware values are unknown.  Runs with
# HCR_EL2, SCR_EL3, MDCR_EL2, and VTCR_EL2 symbolic except for the tested bits show no other bit
# tested, and the other bits are 0.  The debug registers, PSTATE.D, and PSTATE.PAN take QEMU's and
# KVM's reset values, which the startup leaves, except EDSCR.PipeAdv, which __InstructionExecute
# sets before the decode, where the traces start (fetch.sail 284 in the Sail model).  In both
# profiles, no other write before the decode changes a register that the traces read.  On the
# fault's exception entry, VBAR_EL1 is symbolic, and ZCR_EL3 and SMCR_EL3 are 0, Isla's
# configuration value, which keeps that path's vector length concrete.
#
# The features derive from these ID registers of the guests.  Every other ID_AA64 register reads
# 0 in both profiles, and under kvm only MIDR_EL1 and REVIDR_EL1 differ between the core types.
#   Register          tcg                 kvm
#   ID_AA64PFR0_EL1   0x0000000000000022  0x1101001121111111
#   ID_AA64PFR1_EL1   0x0                 0x0000000000000021
#   ID_AA64ZFR0_EL1   0x0                 0x0000110100110021
#   ID_AA64DFR0_EL1   0x0000000010305106  0x000000f010305609
#   ID_AA64ISAR0_EL1  0x0000000000011120  0x0221111110212120
#   ID_AA64ISAR1_EL1  0x0                 0x0111111100211002
#   ID_AA64ISAR2_EL1  0x0                 0x0000000000005102
#   ID_AA64MMFR0_EL1  0x0000000000001124  0x2100022200101122
#   ID_AA64MMFR1_EL1  0x0                 0x1000111010312122
#   ID_AA64MMFR2_EL1  0x0                 0x1221011110001011
#
# Edits apply to copies of the IR, and each diff's header states what it replaces.  Isla's harness
# function isla_footprint_common catches every exception that the decoder throws, so a path that
# ends in SEE, UNDEFINED, or UNPREDICTABLE would look complete.  tests/isla/armv9p4-checked.diff
# makes such an exception fail an assertion, which stops the run, and keeps the exception that every
# exception entry throws.  Every integer and memory form runs on armv9p4-checked.ir.  The Sail model
# computes UDIV's quotient by dividing real numbers, which Isla does not implement, so UDIV runs on
# armv9p4-checked-udiv.ir, which tests/isla/armv9p4-udiv.diff edits further to compute the quotient
# with Sail's tdiv_int on the same integers.  The floating-point forms run on
# armv9p4-checked-fp.ir, to which tests/isla/armv9p4-checked-fp.diff adds 64-bit wrappers of the
# floating-point functions, such as FPAdd64, called only at 64 bits, and the arithmetic forms,
# UCVTF, and FCVTZU leave their wrapper abstract with --abstract, since Arm's pseudocode rounds a
# real number.  FCMP leaves FPCompare itself abstract, whose result has 4 bits at every width.
# The copies sit beside the IR:
#   ir=~/isla-probe/ir && cp $ir/armv9p4.ir $ir/armv9p4-checked.ir &&
#   patch $ir/armv9p4-checked.ir < tests/isla/armv9p4-checked.diff &&
#   cp $ir/armv9p4-checked.ir $ir/armv9p4-checked-udiv.ir &&
#   patch $ir/armv9p4-checked-udiv.ir < tests/isla/armv9p4-udiv.diff &&
#   cp $ir/armv9p4-checked.ir $ir/armv9p4-checked-fp.ir &&
#   patch $ir/armv9p4-checked-fp.ir < tests/isla/armv9p4-checked-fp.diff
#
# The floating-point forms run with the startup's CPACR_EL1, 0x300000, FPEN 0b11, and FPCR,
# 0x02000000, DN set, and with the profile's CPTR_EL2 and CPTR_EL3, of which the traces test TFP
# under tcg and FPEN, ZEN, TFP, and EZ under kvm.  Under tcg both are 0, which gives the absent
# levels' effect.  Under kvm, CPTR_EL3 is 0x100, EZ set as Linux's boot protocol requires on a
# processor with SVE, and CPTR_EL2 is 0x50330000, which KVM in Linux 7.0 writes through CPACR_EL1
# under VHE once the guest owns the floating-point registers: TAM, TTA, FPEN 0b11, and ZEN 0b11 for
# a vCPU with SVE (__activate_cptr_traps_vhe, arch/arm64/kvm/hyp/include/hyp/switch.h).  Before
# that, KVM traps the guest's first floating-point instruction, loads the guest's registers, and
# resumes the guest at the instruction (kvm_hyp_handle_fpsimd).
#
# A third profile, sme, traces the floating-point forms, ldr-w-uart, and ldrb, with kvm's settings
# on a processor that also implements FEAT_SME and FEAT_SME_FA64, a check that their results do not
# depend on PSTATE.SM or SMCR_ELx.FA64, which Linux's boot protocol leaves free.  The traces leave
# PSTATE.SM, SMCR_EL1, and SMCR_EL2 unknown, and set what booting.rst requires of such a
# processor: ESM besides EZ in CPTR_EL3, 0x1100, SMEN 0b11 besides kvm's fields in CPTR_EL2,
# 0x53330000, and FA64 in SMCR_EL3, 0x80000000, whose LEN, which booting.rst leaves to the
# firmware, is 0.
#
# Usage: tests/isla/traces.sh tcg|kvm|sme [DIR [FORM...]]
# DIR defaults to the profile's directory beside this script, and the forms FORM, when given,
# limit the run.  For each form, the script writes DIR/FORM.opcode, the pattern of the opcode's
# bits that it passes to Isla with -i, and DIR/FORM.trace.  Isla prints the fields of a struct
# value in an order that changes from run to run, and tests/isla/canonical-trace.py sorts them by
# name.  ISLA_IR names the directory of the IR copies, ~/isla-probe/ir unless set, where the
# commands above made armv9p4-checked.ir, armv9p4-checked-udiv.ir, and armv9p4-checked-fp.ir from
# the committed diffs.
set -euo pipefail
profile=$1
dir=${2:-tests/isla/$profile}
mkdir -p $dir
shift $(($# < 2 ? $# : 2))
probe=$HOME/isla-probe
export LD_LIBRARY_PATH=$probe/z3/install/lib
smcr3=() fp_only=
case $profile in
  tcg)
    hcr=0x0000000080000000 oslsr=0x000000000000000a pa=44
    cptr2=0x0000000000000000 cptr3=0x0000000000000000 ;;
  kvm)
    hcr=0x0000000480000000 oslsr=0x0000000000000008 pa=40
    cptr2=0x0000000050330000 cptr3=0x0000000000000100 ;;
  sme)
    hcr=0x0000000480000000 oslsr=0x0000000000000008 pa=40
    cptr2=0x0000000053330000 cptr3=0x0000000000001100 fp_only=1
    smcr3=(-R "SMCR_EL3={bits=0x0000000080000000}") ;;
esac
base=(-C $probe/isla-patched/configs/armv9p4.toml -f isla_footprint_no_init -s --simplify-registers --tree
  -I __isla_vector_gpr=true -I __supported_pa_size=$pa)
while read -r setting; do
  base+=(-I "$setting")
done <tests/isla/$profile/features
base+=(-R PSTATE.EL=0b01 -R PSTATE.SP=0b1 -R PSTATE.D=0b1 -R PSTATE.PAN=0b0
  -R "SCTLR_EL1={bits=0x0000000030d0198d}" -R "MAIR_EL1={bits=0x000000000000ff00}"
  -R "HCR_EL2={bits=$hcr}" -R "SCR_EL3={bits=0x0000000000000401}"
  -R "MDCR_EL2={bits=0x0000000000000000}" -R "VTCR_EL2={bits=0x0000000000000000}"
  -R "MDSCR_EL1={bits=0x0000000000000000}" -R "OSLSR_EL1={bits=$oslsr}"
  -R "OSDLR_EL1={bits=0x0000000000000000}" -R "DBGPRCR_EL1={bits=0x0000000000000000}"
  -R "MDCCSR_EL0={bits=0x0000000000000000}" -R "_EDSCR={bits=0x02000002}")
tcr=(-R "TCR_EL1={bits=0x0000000080a03520}")
branch=(-R "TCR_EL1=undefined:%struct TCR_EL1_Type")
memory=("${tcr[@]}" -R VBAR_EL1=undefined:%bv64 -R "ZCR_EL3={bits=0x0000000000000000}"
  -R "SMCR_EL3={bits=0x0000000000000000}"
  --reset-constraint "= (bvand TTBR0_NS.bits 0xffffffffc000001f) 0x0000000040000000"
  --fixed-memory "TTBR0_NS.bits=0x0060000000000401"
  --fixed-memory "bvadd TTBR0_NS.bits 0x0000000000000008=0x0040000040000705"
  --reset-constraint-fields)
fp=("${tcr[@]}" -R "CPACR_EL1={bits=0x0000000000300000}" -R "CPTR_EL2={bits=$cptr2}"
  -R "CPTR_EL3={bits=$cptr3}" -R "FPCR={bits=0x0000000002000000}" "${smcr3[@]}")
# X[Rn], the general register that Rn names, with SP_EL1 for 31.
x=R0
for r in $(seq 1 30); do
  bin=
  for i in 4 3 2 1 0; do
    bin+=$((r >> i & 1))
  done
  x="ite (= Rn #b$bin) R$r ($x)"
done
x="ite (= Rn #b11111) SP_EL1 ($x)"
dword="bvadd ($x) ((_ zero_extend 49) (concat imm12 #b000))"
byte="bvadd ($x) ((_ zero_extend 52) imm12)"
word="bvadd ($x) ((_ zero_extend 50) (concat imm12 #b00))"
while IFS='|' read -r name ir group flag value opcode; do
  [ $# = 0 ] || printf '%s\n' "$@" | grep -qx $name || continue
  [ -z "$fp_only" ] || [ $ir = checked-fp ] || [ $name = ldr-w-uart ] || [ $name = ldrb ] || continue
  case $group in
    tcr) opts=("${tcr[@]}") ;;
    memory) opts=("${memory[@]}") ;;
    branch) opts=("${branch[@]}") ;;
    fp) opts=("${fp[@]}") ;;
  esac
  [ -z "$flag" ] || opts+=("$flag" "$value")
  echo "$opcode" >$dir/$name.opcode
  $probe/isla-patched/target/release/isla-footprint -A ${ISLA_IR:-$probe/ir}/armv9p4-$ir.ir "${base[@]}" "${opts[@]}" \
    --partial -i "$opcode" </dev/null | uv run tests/isla/canonical-trace.py >$dir/$name.trace
done <<EOF
movz|checked|tcr|||110100101 hw:2 imm16:16 Rd:5
movk|checked|tcr|||111100101 hw:2 imm16:16 Rd:5
add-imm|checked|tcr|-L|AddWithCarry|1001000100 imm12:12 Rn:5 Rd:5
sub-imm|checked|tcr|-L|AddWithCarry|1101000100 imm12:12 Rn:5 Rd:5
subs-imm|checked|tcr|-L|AddWithCarry|1111000100 imm12:12 Rn:5 Rd:5
subs-reg|checked|tcr|-L|AddWithCarry|11101011000 Rm:5 000000 Rn:5 Rd:5
csinc|checked|tcr|-L|ConditionHolds|10011010100 Rm:5 cond:4 01 Rn:5 Rd:5
orr-reg|checked|tcr|||10101010000 Rm:5 000000 Rn:5 Rd:5
lsr-imm|checked|tcr|||1101001101 immr:6 111111 Rn:5 Rd:5
ldr|checked|memory|--reset-constraint|and (bvuge ($dword) 0x0000000040000000) (bvule ($dword) 0x000000007ffffff8)|1111100101 imm12:12 Rn:5 Rt:5
str|checked|memory|--reset-constraint|and (bvuge ($dword) 0x0000000040000000) (bvule ($dword) 0x000000007ffffff8)|1111100100 imm12:12 Rn:5 Rt:5
strb|checked|memory|--reset-constraint|and (bvuge ($byte) 0x0000000040000000) (bvule ($byte) 0x000000007fffffff)|0011100100 imm12:12 Rn:5 Rt:5
strb-uart|checked|memory|--reset-constraint|= ($byte) 0x0000000009000000|0011100100 imm12:12 Rn:5 Rt:5
ldrb|checked|memory|--reset-constraint|and (bvuge ($byte) 0x0000000040000000) (bvule ($byte) 0x000000007fffffff)|0011100101 imm12:12 Rn:5 Rt:5
ldr-w-uart|checked|memory|--reset-constraint|or (= ($word) 0x0000000009000000) (= ($word) 0x0000000009000018)|1011100101 imm12:12 Rn:5 Rt:5
b|checked|branch|||000101 imm26:26
bl|checked|branch|||100101 imm26:26
cbz|checked|branch|||10110100 imm19:19 Rt:5
cbnz|checked|branch|||10110101 imm19:19 Rt:5
ret|checked|branch|||1101011001011111000000 Rn:5 00000
b-cond|checked|branch|-L|ConditionHolds|01010100 imm19:19 0 cond:4
msub|checked|tcr|||10011011000 Rm:5 1 Ra:5 Rn:5 Rd:5
madd|checked|tcr|||10011011000 Rm:5 0 Ra:5 Rn:5 Rd:5
add-reg|checked|tcr|-L|AddWithCarry|10001011000 Rm:5 000000 Rn:5 Rd:5
sub-reg|checked|tcr|-L|AddWithCarry|11001011000 Rm:5 000000 Rn:5 Rd:5
and-reg|checked|tcr|||10001010000 Rm:5 000000 Rn:5 Rd:5
eor-reg|checked|tcr|||11001010000 Rm:5 000000 Rn:5 Rd:5
lslv|checked|tcr|||10011010110 Rm:5 001000 Rn:5 Rd:5
lsrv|checked|tcr|||10011010110 Rm:5 001001 Rn:5 Rd:5
orr-w|checked|tcr|||00101010000 Rm:5 000000 Rn:5 Rd:5
adr|checked|tcr|||0 immlo:2 10000 immhi:19 Rd:5
adrp|checked|tcr|||1 immlo:2 10000 immhi:19 Rd:5
udiv|checked-udiv|tcr|||10011010110 Rm:5 000010 Rn:5 Rd:5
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
