#!/usr/bin/env bash
# The programs with requests through the C path on QEMU's mps2-an500, a Cortex-M7.  native-bare
# emit-req writes each program's C text, its translation followed by the board's startup and the
# request loop; clightgen reads it back, and native-bare check-req compares the whole program with
# the program of the theorem.  Each program, built with baremetal/armv7m/build.sh, whose stack
# bound and access check must hold, runs under QEMU with UART0 on a Unix-domain socket, and its far
# end checks each reply: tests/baremetal/uart_echo.py for the echo and, holding each reply 2 s, for
# the deadline, uart_records.py for the records, and uart_gateway.py for the gateway, over TICKS
# minutes, 10,080 unless set.  The gateway's output records must equal those of native-bare
# gateway-run on the same input records.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 configured armv7m-eabihf,
# qemu-system-arm, uv, and SERIES, the minute series that "Building, running, and testing" in
# Demos/Energy/README.md prepares.
set -euo pipefail
out=build/baremetal/req
rm -rf build/baremetal/req
lake env .lake/build/bin/native-bare emit-req $out
for c in $out/*.c; do
  (cd $out && ${CLIGHTGEN:-clightgen} ${c##*/})
done
lake env .lake/build/bin/native-bare check-req $out
for c in $out/*.c; do
  t=${c%.c}
  STACK_DEPTHS=$t.depth baremetal/armv7m/build.sh $t.elf $c
  case ${t##*/} in
    deadline) host="uart_echo.py --hold 2" ;;
    records) host=uart_records.py ;;
    gateway) host="uart_gateway.py ${TICKS:+--ticks $TICKS} $SERIES $t.records" ;;
    *) host=uart_echo.py ;;
  esac
  uv run tests/baremetal/$host $t.trace qemu-system-arm -M mps2-an500 -display none -monitor none \
    -semihosting-config enable=on,target=native -kernel $t.elf
done
lake env .lake/build/bin/native-bare gateway-run $out/gateway.records.in $out/gateway.records.lean
cmp $out/gateway.records.out $out/gateway.records.lean
