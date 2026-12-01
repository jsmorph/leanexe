#!/usr/bin/env bash
# The Isla traces of every instruction form of LeanExe/M7/Machine.lean, in AArch32 Thumb state at
# EL0 under an AArch64 EL1, from the Armv9.4-A snapshot of the Sail model (isla-snapshots d8b31014,
# armv9p4.ir), Z3 4.12.6, and the patched Isla of tests/isla/traces.sh, built in
# ~/isla-probe/isla-patched.  No machine-readable specification of the M-profile
# is public, so the traces check each form against the A-profile's AArch32 pseudocode.
#
# Two diffs make the IR of the traces.  tests/isla/armv9p4-t32.diff edits armv9p4-checked.ir so
# that the decode of B T3 takes its condition from the opcode's cond field, as CurrentCond() of
# DDI 0403E.e A7.3.1 does, and appends the harness functions isla_footprint_t32 and
# isla_footprint_t16, which do for a 32-bit and a 16-bit Thumb opcode what isla_footprint_no_init
# does for an A64 one.  tests/isla/armv9p4-t32-udiv.diff edits a copy for UDIV, whose quotient the
# Sail model computes by dividing real numbers.  Each diff's header states what it changes.  The
# copies sit beside the IR:
#   ir=~/isla-probe/ir && cp $ir/armv9p4-checked.ir $ir/armv9p4-t32.ir &&
#   patch $ir/armv9p4-t32.ir < tests/isla/armv9p4-t32.diff &&
#   cp $ir/armv9p4-t32.ir $ir/armv9p4-t32-udiv.ir &&
#   patch $ir/armv9p4-t32-udiv.ir < tests/isla/armv9p4-t32-udiv.diff
#
# A register field of a form of the model names r0 to r7, so each opcode below writes the top bit of
# a 4-bit register field as 0 and leaves the other three symbolic.  The processor runs in AArch32
# User mode in Thumb state outside an IT block, with the features of tests/isla/tcg/features, which
# implement AArch32 at EL0 and EL1, and with the EL2, EL3, and debug controls of that profile in
# tests/isla/traces.sh.  Isla reads the general registers as a vector (__isla_vector_gpr), so a
# symbolic register field adds no path.  -L AddWithCarry and -L ConditionHolds replace the flag
# computations by Isla's linearized versions.
#
# The loads and stores run with the stage 1 translation of the EL1&0 regime, which AArch32 EL0
# uses under an AArch64 EL1 with the VMSAv8-64 tables.  TCR_EL1 selects TTBR0_EL1 for the 32-bit
# virtual address space with the 4 KiB granule and a 36-bit physical address space, so the walk
# reads one level-1 descriptor for each GiB.  TTBR0_EL1 (Sail's TTBR0_NS) holds 0x100000000, above
# every address of the M7, and the patch's --fixed-memory answers the walk's reads there with two
# block descriptors: the GiB from 0, which holds DTCM at 0x20000000, as Normal memory, and the GiB
# from 0x40000000, which holds the device window, as Device-nGnRnE memory, both read-write at EL0.
# MAIR_EL1 gives attribute 0 Device-nGnRnE and attribute 1 Normal write-back, and SCTLR_EL1 is the
# A64 startup's value with alignment checks off.  A reset constraint, which the patch lets name the
# opcode's fields, keeps the access word-aligned and inside DTCM (the -dtcm forms) or inside the
# device window (the -dev forms), R[Rn] being R0 to R7, and SP (R13) for the SP-relative forms.
#
# Usage: tests/isla/m7-traces.sh [DIR [FORM...]]
# DIR defaults to tests/isla/m7, the forms FORM, when given, limit the run, and IR_DIR, the
# directory of the two IR copies, defaults to ~/isla-probe/ir.  For each form, the script writes
# DIR/FORM.opcode, the pattern of the opcode's bits that it passes to Isla with -i, and
# DIR/FORM.trace.  Isla prints the fields of a struct value in an order that changes from run to
# run, and tests/isla/canonical-trace.py sorts them by name.  Each line of the table below is a
# form: its name, Isla's entry isla_footprint_FN, the IR copy, the options, of which memory stands
# for the memory configuration, and the reset constraint, when given.
set -euo pipefail
dir=${1:-tests/isla/m7}
mkdir -p $dir
shift $(($# < 1 ? $# : 1))
probe=$HOME/isla-probe
export LD_LIBRARY_PATH=$probe/z3/install/lib
base=(-C $probe/isla-patched/configs/armv9p4.toml -s --simplify-registers --tree
  -I __isla_vector_gpr=true -I __supported_pa_size=44)
while read -r setting; do
  base+=(-I "$setting")
done <tests/isla/tcg/features
base+=(-R PSTATE.nRW=0b1 -R PSTATE.T=0b1 -R PSTATE.EL=0b00 -R PSTATE.M=0b10000
  -R PSTATE.IT=0x00 -R PSTATE.E=0b0
  -R "HCR_EL2={bits=0x0000000080000000}" -R "SCR_EL3={bits=0x0000000000000401}"
  -R "MDCR_EL2={bits=0x0000000000000000}" -R "VTCR_EL2={bits=0x0000000000000000}"
  -R "MDSCR_EL1={bits=0x0000000000000000}" -R "OSLSR_EL1={bits=0x000000000000000a}"
  -R "OSDLR_EL1={bits=0x0000000000000000}" -R "DBGPRCR_EL1={bits=0x0000000000000000}"
  -R "MDCCSR_EL0={bits=0x0000000000000000}" -R "_EDSCR={bits=0x02000002}")
memory=(-R "SCTLR_EL1={bits=0x0000000030d0198d}" -R "MAIR_EL1={bits=0x000000000000ff00}"
  -R "TCR_EL1={bits=0x0000000180a03520}" -R "TTBR0_NS={bits=0x0000000100000000}"
  -R VBAR_EL1=undefined:%bv64 -R "ZCR_EL3={bits=0x0000000000000000}"
  -R "SMCR_EL3={bits=0x0000000000000000}"
  --fixed-memory "0x0000000100000000=0x0000000000000745"
  --fixed-memory "0x0000000100000008=0x0060000040000441"
  --reset-constraint-fields)
# R[Rn] for Rn of R0 to R7, and the word that the forms with imm12 access from it and from SP.
r=R0
for i in $(seq 1 7); do
  r="ite (= Rn #b$((i >> 2 & 1))$((i >> 1 & 1))$((i & 1))) R$i ($r)"
done
a="bvadd ((_ zero_extend 32) ((_ extract 31 0) ($r))) ((_ zero_extend 52) imm12)"
sp="bvadd ((_ zero_extend 32) ((_ extract 31 0) (R13))) ((_ zero_extend 52) imm12)"
while IFS='|' read -r name fn ir flags constraint opcode; do
  [ $# = 0 ] || printf '%s\n' "$@" | grep -qx $name || continue
  opts=()
  for f in $flags; do
    if [ $f = memory ]; then opts+=("${memory[@]}"); else opts+=($f); fi
  done
  [ -z "$constraint" ] || opts+=(--reset-constraint "$constraint")
  echo "$opcode" >$dir/$name.opcode
  $probe/isla-patched/target/release/isla-footprint -A ${IR_DIR:-$probe/ir}/armv9p4-$ir.ir -f isla_footprint_$fn \
    "${base[@]}" "${opts[@]}" --partial -i "$opcode" </dev/null | uv run tests/isla/canonical-trace.py >$dir/$name.trace
done <<EOF
add-reg|t32|t32|-L AddWithCarry||11101011000 S:1 0 Rn:3 0 imm3:3 0 Rd:3 imm2:2 00 0 Rm:3
adc-reg|t32|t32|-L AddWithCarry||1110101101000 Rn:3 00000 Rd:3 00000 Rm:3
sub-reg|t32|t32|-L AddWithCarry||11101011101 S:1 0 Rn:3 00000 Rd:3 00000 Rm:3
sbc-reg|t32|t32|-L AddWithCarry||11101011011 S:1 0 Rn:3 00000 Rd:3 00000 Rm:3
and-reg|t32|t32|||1110101000000 Rn:3 00000 Rd:3 00000 Rm:3
orr-reg|t32|t32|||11101010010 S:1 0 Rn:3 00000 Rd:3 00000 Rm:3
eor-reg|t32|t32|||1110101010000 Rn:3 00000 Rd:3 00000 Rm:3
cmp-reg|t32|t32|-L AddWithCarry||1110101110110 Rn:3 0000111100000 Rm:3
lsl-reg|t32|t32|||1111101000000 Rn:3 11110 Rd:3 00000 Rm:3
lsr-reg|t32|t32|||1111101000100 Rn:3 11110 Rd:3 00000 Rm:3
lsl-imm|t32|t32|||11101010010011110 imm3:3 0 Rd:3 imm2:2 000 Rm:3
lsr-imm|t32|t32|||11101010010011110 imm3:3 0 Rd:3 imm2:2 010 Rm:3
sub-imm|t32|t32|-L AddWithCarry||1111000110100 Rn:3 00000 Rd:3 imm8:8
and-imm|t32|t32|||1111000000000 Rn:3 00000 Rd:3 imm8:8
eor-imm|t32|t32|||1111000010000 Rn:3 00000 Rd:3 imm8:8
cmp-imm|t32|t32|-L AddWithCarry||1111000110110 Rn:3 00001111 imm8:8
mov-imm|t32|t32|||111100000100111100000 Rd:3 imm8:8
movw|t32|t32|||11110 i:1 100100 imm4:4 0 imm3:3 0 Rd:3 imm8:8
movt|t32|t32|||11110 i:1 101100 imm4:4 0 imm3:3 0 Rd:3 imm8:8
addw-sp|t32|t32|-L AddWithCarry||11110 i:1 1000001101 0 imm3:3 0 Rd:3 imm8:8
subw-sp|t32|t32|-L AddWithCarry||11110 i:1 1010101101 0 imm3:3 0 Rd:3 imm8:8
addw-sp-sp|t32|t32|-L AddWithCarry||11110 i:1 1000001101 0 imm3:3 1101 imm8:8
subw-sp-sp|t32|t32|-L AddWithCarry||11110 i:1 1010101101 0 imm3:3 1101 imm8:8
clz|t32|t32|--reset-constraint-fields|= Rm Rm2|1111101010110 Rm:3 11110 Rd:3 10000 Rm2:3
umull|t32|t32|--reset-constraint-fields|not (= RdLo RdHi)|1111101110100 Rn:3 0 RdLo:3 0 RdHi:3 00000 Rm:3
mla|t32|t32|||1111101100000 Rn:3 0 Ra:3 0 Rd:3 00000 Rm:3
mls|t32|t32|||1111101100000 Rn:3 0 Ra:3 0 Rd:3 00010 Rm:3
ldr-dtcm|t32|t32|memory|and (= ((_ extract 1 0) ($a)) #b00) (and (bvuge ($a) 0x0000000020000000) (bvule ($a) 0x000000002001fffc))|1111100011010 Rn:3 0 Rt:3 imm12:12
ldr-dev|t32|t32|memory|and (= ((_ extract 1 0) ($a)) #b00) (and (bvuge ($a) 0x0000000040000000) (bvule ($a) 0x000000004003fffc))|1111100011010 Rn:3 0 Rt:3 imm12:12
str-dtcm|t32|t32|memory|and (= ((_ extract 1 0) ($a)) #b00) (and (bvuge ($a) 0x0000000020000000) (bvule ($a) 0x000000002001fffc))|1111100011000 Rn:3 0 Rt:3 imm12:12
str-dev|t32|t32|memory|and (= ((_ extract 1 0) ($a)) #b00) (and (bvuge ($a) 0x0000000040000000) (bvule ($a) 0x000000004003fffc))|1111100011000 Rn:3 0 Rt:3 imm12:12
ldr-sp|t32|t32|memory|and (= ((_ extract 1 0) ($sp)) #b00) (and (bvuge ($sp) 0x0000000020000000) (bvule ($sp) 0x000000002001fffc))|11111000110111010 Rt:3 imm12:12
str-sp|t32|t32|memory|and (= ((_ extract 1 0) ($sp)) #b00) (and (bvuge ($sp) 0x0000000020000000) (bvule ($sp) 0x000000002001fffc))|11111000110011010 Rt:3 imm12:12
ldr-lr|t32|t32|memory|and (= ((_ extract 1 0) ($sp)) #b00) (and (bvuge ($sp) 0x0000000020000000) (bvule ($sp) 0x000000002001fffc))|11111000110111011110 imm12:12
str-lr|t32|t32|memory|and (= ((_ extract 1 0) ($sp)) #b00) (and (bvuge ($sp) 0x0000000020000000) (bvule ($sp) 0x000000002001fffc))|11111000110011011110 imm12:12
b-cond|t32|t32|-L ConditionHolds --reset-constraint-fields|bvule cond #b1101|11110 S:1 cond:4 imm6:6 10 J1:1 0 J2:1 imm11:11
b|t32|t32|||11110 S:1 imm10:10 10 J1:1 1 J2:1 imm11:11
bl|t32|t32|||11110 S:1 imm10:10 11 J1:1 1 J2:1 imm11:11
bx-lr|t16|t32|||0100011101110000
dsb|t32|t32|||11110011101111111000111101001111
udiv|t32|t32-udiv|||1111101110110 Rn:3 11110 Rd:3 11110 Rm:3
EOF
