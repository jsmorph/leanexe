#!/usr/bin/env bash
# The Cortex-M7 back end's Image of the step NAME on QEMU's mps2-an500 board, with requests over
# UART0: echo (cmsdkTick), gateway (the energy controller's gwTick), crc (crcCmsdkTick), sha
# (shaCmsdkTick), signed (sgCmsdkTick), delim (the echo of records dlCmsdkTick), or bms (bmsTick).
# m7-windows writes the Image that tests/TestSupport/M7/*Images.lean lays out, and the kernel checks
# the step's file module, tests/TestSupport/M7/QemuFile.lean, GwQemuFile.lean, CrcQemuFile.lean,
# ShaQemuFile.lean, SignedQemuFile.lean, DelimQemuFile.lean, or BmsQemuFile.lean, in the Image's
# directory: the file holds the Image's bytes, and the loop theorem holds of it.  QEMU runs the
# Image with UART0 on a Unix-domain socket, and the step's script, tests/baremetal/uart_echo.py,
# uart_gateway.py, uart_crc.py, uart_sha.py, uart_signed.py, uart_delim.py, or uart_bms.py, plays
# the far end and checks each reply, as the script describes.  For the gateway, native-bare
# gateway-run then runs the gateway in native Lean on the same input records, whose output records
# must equal the Image's, and for the BMS step, bms-replay checks every answer against the machine
# of Demos/Bms/Spec.lean.
# Usage: tests/baremetal/m7-qemu.sh NAME.  Needs qemu-system-arm, uv, and for the gateway SERIES,
# the minute series that "Running the gateway" in Demos/Energy/README.md prepares.
set -euo pipefail
out=build/baremetal/m7-qemu
mkdir -p $out
case $1 in
  echo) image=echo-cmsdk-qemu cmd=qemu file=QemuFile host=uart_echo.py ;;
  gateway) image=gateway-cmsdk-qemu cmd=gateway-qemu file=GwQemuFile host="uart_gateway.py $SERIES $out/gateway.records" ;;
  crc) image=crc-cmsdk-qemu cmd=crc-qemu file=CrcQemuFile host=uart_crc.py ;;
  sha) image=sha-cmsdk-qemu cmd=sha-qemu file=ShaQemuFile host=uart_sha.py ;;
  signed) image=signed-cmsdk-qemu cmd=signed-qemu file=SignedQemuFile host=uart_signed.py ;;
  delim) image=delim-cmsdk-qemu cmd=delim-qemu file=DelimQemuFile host=uart_delim.py ;;
  bms) image=bms-cmsdk-qemu cmd=bms-qemu file=BmsQemuFile host="uart_bms.py qemu $out/bms" ;;
esac
lake env .lake/build/bin/m7-windows $cmd $out/$image.bin
tests/axioms.sh tests/TestSupport/M7/$file.lean $out
uv run tests/baremetal/$host $out/$1.trace qemu-system-arm -M mps2-an500 -display none -monitor none \
  -kernel $out/$image.bin
case $1 in
  gateway)
    lake env .lake/build/bin/native-bare gateway-run $out/gateway.records.in $out/gateway.records.lean
    cmp $out/gateway.records.out $out/gateway.records.lean ;;
  bms) lake env .lake/build/bin/bms-replay $out/bms ;;
esac
