#!/usr/bin/env bash
# The C path's programs with requests for USART3 of the NUCLEO-F767ZI: the echo of usart3Tick
# (tests/TestSupport/Bare/Req.lean) and the energy controller of gwTickUsart3
# (Demos/Energy/Loop.lean).  native-bare emit-usart3 writes each program's C text, the translation
# of its module followed by the main that runs the step forever and performs each request with a
# volatile 32-bit load or store of lx_reg; the ARMv7-M tree's clightgen reads it back, and
# native-bare check-usart3 compares the whole program with the program of the theorem.  Each
# program is built with baremetal/armv7m/build.sh for nucleo-f767zi, whose stack bound and access
# check must hold, and objcopy writes NAME.bin, its loadable sections from 0x08000000, and the
# address of main in NAME.addr.  guard and ldrd are the echo built with GUARD_TEST, a store to the
# word below the stack, and with UNALIGNED_LDRD_TEST, an LDRD from an odd address, without the
# bound and the check, which rejects that LDRD; NAME.report holds the beginning of the fault report
# that each must give: a MemManage fault with DACCVIOL and MMARVALID and MMFAR at the word below
# the stack, and a UsageFault with UNALIGNED.  tests/baremetal/m7-board.sh runs the images.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 configured armv7m-eabihf and the
# arm-none-eabi binutils, which NM and OBJCOPY may name.
set -euo pipefail
out=build/baremetal/usart3
nm=${NM:-arm-none-eabi-nm}
rm -rf build/baremetal/usart3
lake env .lake/build/bin/native-bare emit-usart3 $out
for c in $out/*.c; do
  (cd $out && ${CLIGHTGEN:-clightgen} ${c##*/})
done
lake env .lake/build/bin/native-bare check-usart3 $out
for c in $out/*.c; do
  BOARD=nucleo-f767zi STACK_DEPTHS=${c%.c}.depth baremetal/armv7m/build.sh ${c%.c}.elf $c
done
BOARD=nucleo-f767zi baremetal/armv7m/build.sh $out/guard.elf $out/echo.c -- -DGUARD_TEST
BOARD=nucleo-f767zi baremetal/armv7m/build.sh $out/ldrd.elf $out/echo.c -- -DUNALIGNED_LDRD_TEST
for e in $out/*.elf; do
  ${OBJCOPY:-arm-none-eabi-objcopy} -O binary $e ${e%.elf}.bin
  printf ' main 0x%x,\n' $((0x$($nm $e | awk '$3 == "main" { print $1 }') & ~1)) >${e%.elf}.addr
done
printf 'R:fault 4 cfsr 0x00000082 hfsr 0x00000000 mmfar 0x%08x ' \
  $(($($nm $out/guard.elf | awk '$3 == "__stack_bottom" { print "0x" $1 }') - 4)) >$out/guard.report
printf 'R:fault 6 cfsr 0x01000000 ' >$out/ldrd.report
