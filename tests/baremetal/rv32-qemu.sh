#!/usr/bin/env bash
# The RV32IM back end's image of the step NAME on QEMU's sifive_e machine, with requests over UART0:
# echo (sifiveTick), signed (sgSifiveTick), delim (the echo of records dlSifiveTick), gateway (the
# energy controller's gwTickSifive), or bms (bmsTickSifive).  rv32-windows writes the image that
# tests/TestSupport/RV32/Sifive.lean and its Sifive* modules lay out.  For the echo, the signed
# step, and the echo of records, the kernel checks the step's file module,
# tests/TestSupport/RV32/SifiveFile.lean, SifiveSignedFile.lean, or SifiveDelimFile.lean, in the
# image's directory: the file holds the image's bytes.  QEMU's generic loader takes a raw image of
# at most the machine's RAM size, 16 KiB on sifive_e (hw/core/generic-loader.c of QEMU 10.0.13), so
# the GNU assembler and linker wrap the image in an ELF file at 0x20400000 with .incbin, objcopy
# must give back the image's bytes from it, and QEMU loads the ELF file into the XIP flash at
# 0x20400000, where its reset vector jumps, with UART0 on a Unix-domain socket, and the step's
# script, tests/baremetal/uart_echo.py, uart_signed.py, uart_delim.py, uart_gateway.py, or
# uart_bms.py, plays the far end and checks each reply, as the script describes; the echo's and the
# signed step's without held bytes, since QEMU's SiFive UART has no trace event for a waiting
# transmitter.  QEMU runs with -icount shift=auto,sleep=on: on a 20-core AArch64 host without it,
# the guest's polling of the UART's status kept QEMU's main loop from passing the socket's input to
# the UART, and the echo received no byte.  For the gateway, native-bare gateway-run then runs the gateway in native Lean on
# the same input records, whose output records must equal the image's, and for the BMS step,
# bms-replay checks every answer against the machine of Demos/Bms/Spec.lean.
# Usage: tests/baremetal/rv32-qemu.sh NAME.  Needs riscv64-unknown-elf-as, -ld, and -objcopy,
# qemu-system-riscv32, uv, the built rv32-windows, for the gateway SERIES, the minute series that
# "Running the gateway" in Demos/Energy/README.md prepares, and the built native-bare, and for the
# BMS step the built bms-replay.
set -euo pipefail
out=build/baremetal/rv32-qemu
mkdir -p $out
file=
case $1 in
  echo) image=echo-sifive file=SifiveFile host="uart_echo.py --no-held" ;;
  signed) image=signed-sifive file=SifiveSignedFile host="uart_signed.py --no-held" ;;
  delim) image=delim-sifive file=SifiveDelimFile host=uart_delim.py ;;
  gateway) image=gateway-sifive host="uart_gateway.py $SERIES $out/gateway.records" ;;
  bms) image=bms-sifive host="uart_bms.py qemu $out/bms" ;;
  *) echo "rv32-qemu.sh: no step $1" >&2; exit 2 ;;
esac
lake env .lake/build/bin/rv32-windows image $image $out/$image.bin
if [ -n "$file" ]; then tests/axioms.sh tests/TestSupport/RV32/$file.lean $out; fi
printf '  .text\n  .incbin "%s"\n' $out/$image.bin > $out/$image.s
riscv64-unknown-elf-as -march=rv32im_zifencei -mabi=ilp32 -o $out/$image.o $out/$image.s
riscv64-unknown-elf-ld -m elf32lriscv -Ttext=0x20400000 -e 0x20400000 -o $out/$image.elf \
  $out/$image.o
riscv64-unknown-elf-objcopy -O binary -j .text $out/$image.elf $out/$image.back
cmp $out/$image.bin $out/$image.back
uv run tests/baremetal/$host $out/$1.trace qemu-system-riscv32 -M sifive_e \
  -icount shift=auto,sleep=on -display none \
  -monitor none -device loader,file=$out/$image.elf
case $1 in
  gateway)
    lake env .lake/build/bin/native-bare gateway-run $out/gateway.records.in \
      $out/gateway.records.lean
    cmp $out/gateway.records.out $out/gateway.records.lean ;;
  bms) lake env .lake/build/bin/bms-replay $out/bms ;;
esac
