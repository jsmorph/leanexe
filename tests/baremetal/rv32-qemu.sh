#!/usr/bin/env bash
# The RV32IM back end's image of the step NAME on QEMU's sifive_e machine, with requests over UART0:
# echo (sifiveTick).  rv32-windows writes the image that tests/TestSupport/RV32/Sifive.lean lays
# out, and the kernel checks the step's file module, tests/TestSupport/RV32/SifiveFile.lean, in the
# image's directory: the file holds the image's bytes.  QEMU loads the image into the XIP flash at
# 0x20400000, where its reset vector jumps, with UART0 on a Unix-domain socket, and
# tests/baremetal/uart_echo.py plays the far end and checks each reply, without the held bytes,
# since QEMU's SiFive UART has no trace event for a waiting transmitter.
# Usage: tests/baremetal/rv32-qemu.sh NAME.  Needs qemu-system-riscv32 and uv.
set -euo pipefail
out=build/baremetal/rv32-qemu
mkdir -p $out
case $1 in
  echo) image=echo-sifive file=SifiveFile host="uart_echo.py --no-held" ;;
  *) echo "rv32-qemu.sh: no step $1" >&2; exit 2 ;;
esac
lake env .lake/build/bin/rv32-windows image $image $out/$image.bin
tests/axioms.sh tests/TestSupport/RV32/$file.lean $out
uv run tests/baremetal/$host $out/$1.trace qemu-system-riscv32 -M sifive_e -display none \
  -monitor none -device loader,file=$out/$image.bin,addr=0x20400000
