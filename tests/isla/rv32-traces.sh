#!/usr/bin/env bash
# The Isla traces of every instruction form of LeanExe/RV32/Machine.lean, from the RISC-V Sail model
# sail-riscv bf5e69dd with tests/isla/sail-riscv-rv32.diff, Sail 0.20.3, Z3 4.12.6, and the patched
# Isla of tests/isla/traces.sh, built in ~/isla-probe/isla-patched.  The IR comes from Isla's Sail
# plugin of the same tree, with the configuration rv32imc.json that tests/isla/rv32-config.diff
# makes from sail-riscv's generated rv32d_v256_e32.json:
#   cd ~/isla-probe/isla-patched/isla-sail && dune build --release
#   cd ~/isla-probe/sail-riscv && git checkout bf5e69dd &&
#   patch -p1 < tests/isla/sail-riscv-rv32.diff && cmake -S . -B build &&
#   cp build/config/rv32d_v256_e32.json ~/isla-probe/config/rv32imc.json &&
#   patch ~/isla-probe/config/rv32imc.json < tests/isla/rv32-config.diff &&
#   cd model && sail -plugin ~/isla-probe/isla-patched/isla-sail/_build/default/sail_plugin_isla.cmxs \
#     -isla --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.3 \
#     --isla-preserve isla_footprint_rv32 --isla-output-dir ~/isla-probe/ir -o rv32imc \
#     --config ~/isla-probe/config/rv32imc.json --all-modules riscv.sail_project
# The configuration describes an RV32IMC hart: M, Zca, Zicsr, and Zifencei, no other extension, no
# Supervisor or User mode, no PMP entry, and the memory map of the generated configuration.  The IR
# of the current sail-riscv, which reads memory through version 2 of Sail's concurrency interface
# since 4f8ce828, stops Isla at every load with a type error in gt: it assigns read_ram's 64-bit
# width to the 128-bit integer field size of Mem_request without a conversion.  bf5e69dd is the
# revision before 4f8ce828.
#
# A register field of a form of the model names x0 to x7, so each opcode below writes the top two
# bits of a 5-bit register field as 0 and leaves the other three symbolic.  The hart runs in
# Machine mode with misa 0x40001104, MXL 1 with I, M, and C, the reset value of misa under the
# configuration.  -L rX replaces the read of a register, a match on its number, by Isla's linearized
# version, which reads x1 to x31 and selects the value with an ite chain, so a symbolic register
# field adds no path to a read; a write of rd still forks on its number.  --test-linearize makes
# Isla prove the linearized rX equal to the original before each trace.  rv32.toml is Isla's
# configs/riscv32.toml with the GNU tools for RISC-V that make rv32-encode uses and without its
# stale register defaults; Isla runs no tool for an opcode given with --partial.
#
# The loads and stores take a reset constraint, which the patch lets name the opcode's fields:
# the address rs1 + imm, rs1 being x0 to x7 and x0 reading as 0, is a multiple of 4 and lies in
# the configuration's RAM region from 0x80000000 (the -ram forms) or in its MMIO region from
# 0x10000000 to 0x11ffffff (the -dev forms), which holds neither the CLINT nor the configuration's
# interrupt generator.
#
# Usage: tests/isla/rv32-traces.sh [DIR [FORM...]]
# DIR defaults to tests/isla/rv32, the forms FORM, when given, limit the run, and IR names the IR,
# ~/isla-probe/ir/rv32imc.ir unless set.  For each form, the script writes DIR/FORM.opcode, the
# pattern of the opcode's bits that it passes to Isla with -i, and DIR/FORM.trace.  Isla prints the
# fields of a struct value in an order that changes from run to run, and
# tests/isla/canonical-trace.py sorts them by name.  Each line of the table below is a form: its
# name, the memory configuration of a load or store, when given, and the opcode.
set -euo pipefail
dir=${1:-tests/isla/rv32}
mkdir -p $dir
shift $(($# < 1 ? $# : 1))
probe=$HOME/isla-probe
export LD_LIBRARY_PATH=$probe/z3/install/lib
base=(-C tests/isla/rv32.toml -f isla_footprint_rv32 -s --simplify-registers --tree -L rX --test-linearize
  -R cur_privilege=Machine -R "misa={bits=0x40001104}")
# x[rs1] for rs1 of x0 to x7, and the address of a load or store, rs1 + imm.
r="#x00000000"
for i in $(seq 1 7); do
  r="ite (= rs1 #b$((i >> 2 & 1))$((i >> 1 & 1))$((i & 1))) x$i ($r)"
done
lw="bvadd ($r) ((_ sign_extend 20) imm)"
sw="bvadd ($r) ((_ sign_extend 20) (concat imm7 imm5))"
while IFS='|' read -r name mem opcode; do
  [ $# = 0 ] || printf '%s\n' "$@" | grep -qx $name || continue
  opts=()
  case $name in lw-*) a=$lw ;; sw-*) a=$sw ;; esac
  case $mem in
    ram) opts=(--reset-constraint-fields --reset-constraint
      "and (= ((_ extract 1 0) ($a)) #b00) (bvuge ($a) #x80000000)") ;;
    dev) opts=(--reset-constraint-fields --reset-constraint
      "and (= ((_ extract 1 0) ($a)) #b00) (and (bvuge ($a) #x10000000) (bvule ($a) #x11fffffc))") ;;
  esac
  echo "$opcode" >$dir/$name.opcode
  $probe/isla-patched/target/release/isla-footprint -A ${IR:-$probe/ir/rv32imc.ir} "${base[@]}" "${opts[@]}" \
    --partial -i "$opcode" </dev/null | uv run tests/isla/canonical-trace.py >$dir/$name.trace
done <<EOF
add||0000000 00 rs2:3 00 rs1:3 000 00 rd:3 0110011
sub||0100000 00 rs2:3 00 rs1:3 000 00 rd:3 0110011
and||0000000 00 rs2:3 00 rs1:3 111 00 rd:3 0110011
or||0000000 00 rs2:3 00 rs1:3 110 00 rd:3 0110011
xor||0000000 00 rs2:3 00 rs1:3 100 00 rd:3 0110011
sll||0000000 00 rs2:3 00 rs1:3 001 00 rd:3 0110011
srl||0000000 00 rs2:3 00 rs1:3 101 00 rd:3 0110011
sra||0100000 00 rs2:3 00 rs1:3 101 00 rd:3 0110011
slt||0000000 00 rs2:3 00 rs1:3 010 00 rd:3 0110011
sltu||0000000 00 rs2:3 00 rs1:3 011 00 rd:3 0110011
mul||0000001 00 rs2:3 00 rs1:3 000 00 rd:3 0110011
mulhu||0000001 00 rs2:3 00 rs1:3 011 00 rd:3 0110011
divu||0000001 00 rs2:3 00 rs1:3 101 00 rd:3 0110011
remu||0000001 00 rs2:3 00 rs1:3 111 00 rd:3 0110011
addi||imm:12 00 rs1:3 000 00 rd:3 0010011
andi||imm:12 00 rs1:3 111 00 rd:3 0010011
ori||imm:12 00 rs1:3 110 00 rd:3 0010011
xori||imm:12 00 rs1:3 100 00 rd:3 0010011
slti||imm:12 00 rs1:3 010 00 rd:3 0010011
sltiu||imm:12 00 rs1:3 011 00 rd:3 0010011
slli||0000000 shamt:5 00 rs1:3 001 00 rd:3 0010011
srli||0000000 shamt:5 00 rs1:3 101 00 rd:3 0010011
srai||0100000 shamt:5 00 rs1:3 101 00 rd:3 0010011
lui||imm:20 00 rd:3 0110111
lw-ram|ram|imm:12 00 rs1:3 010 00 rd:3 0000011
lw-dev|dev|imm:12 00 rs1:3 010 00 rd:3 0000011
sw-ram|ram|imm7:7 00 rs2:3 00 rs1:3 010 imm5:5 0100011
sw-dev|dev|imm7:7 00 rs2:3 00 rs1:3 010 imm5:5 0100011
beq||b12:1 imm6:6 00 rs2:3 00 rs1:3 000 imm4:4 b11:1 1100011
bne||b12:1 imm6:6 00 rs2:3 00 rs1:3 001 imm4:4 b11:1 1100011
blt||b12:1 imm6:6 00 rs2:3 00 rs1:3 100 imm4:4 b11:1 1100011
bge||b12:1 imm6:6 00 rs2:3 00 rs1:3 101 imm4:4 b11:1 1100011
bltu||b12:1 imm6:6 00 rs2:3 00 rs1:3 110 imm4:4 b11:1 1100011
bgeu||b12:1 imm6:6 00 rs2:3 00 rs1:3 111 imm4:4 b11:1 1100011
jal||b20:1 imm10:10 b11:1 imm8:8 00 rd:3 1101111
jalr||imm:12 00 rs1:3 000 00 rd:3 1100111
EOF
