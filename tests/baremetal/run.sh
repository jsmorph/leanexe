#!/usr/bin/env bash
# The startup code of baremetal under QEMU's virt machine for AArch64, the experiments of
# docs/native-bare-metal.md.  tests/baremetal/probe.c must print the words of probe.expected and
# exit with status 42 and a stack high-water mark of 16,048 bytes, naming no undefined symbol but
# lx_out, and do the same after an unaligned 8-byte load.  A store below the stack, a store to
# _start, a call into .bss, and floating point without its enabling must each stop at vector 4 with
# the exception's syndrome and address and the status 255.  entry.c must report exception level 1,
# DAIF 0x3c0, and under TCG SCTLR_EL1 0x00c50838, and under TCG it must refuse to run at EL2 and
# EL3 with the status 254.  QEMU's exit status must be the program's under TCG, which exits through
# semihosting, and 0 under KVM, which exits through PSCI SYSTEM_OFF.  QEMU's device tree must place
# the PL011 at lx_out of baremetal/link.ld and the RAM at __ram_start, and name PSCI with the method
# hvc.  ACCEL selects QEMU's accelerator, as tests/baremetal/qemu.sh describes.
# Needs CCOMP and CCOMP_STDLIB of CompCert 3.18 for AArch64, qemu-system-aarch64, NM, nm for
# AArch64 objects unless set, and dtc.
set -euo pipefail
out=build/baremetal/run
t=tests/baremetal
mkdir -p $out
baremetal/build.sh $out/probe.elf $t/probe.c
baremetal/build.sh $out/entry.elf $t/entry.c
for v in unaligned:UNALIGNED_TEST guard:GUARD_TEST codewrite:CODE_WRITE_TEST dataexec:DATA_EXEC_TEST nofp:NO_FPEN; do
  baremetal/build.sh $out/${v%:*}.elf $t/probe.c -- -D${v#*:}
done
for e in probe unaligned guard codewrite dataexec nofp entry; do
  s=0
  tests/baremetal/qemu.sh virt -monitor none -serial file:$out/$e.serial -kernel $out/$e.elf </dev/null || s=$?
  echo $s
done >$out/statuses
grep -v '^R:' $out/probe.serial | cmp - $t/probe.expected
grep -v '^R:' $out/unaligned.serial | cmp - $t/probe.expected
lines=3
[ ${ACCEL:-tcg} = tcg ] || lines=2
grep -v '^R:' $out/entry.serial | head -n $lines | cmp - <(head -n $lines $t/entry.expected)
tests/baremetal/qemu.sh virt,dumpdtb=$out/virt.dtb -monitor none </dev/null
dtc -q -I dtb -O dts -o $out/virt.dts $out/virt.dtb
uart=$(sed -n 's/^ *lx_out = 0x0*\([0-9a-f]*\);$/\1/p' baremetal/link.ld)
ram=$(sed -n 's/^ *__ram_start = 0x0*\([0-9a-f]*\);$/\1/p' baremetal/link.ld)
end=$(sed -n 's/^ *__ram_end = \(0x[0-9a-f]*\);$/\1/p' baremetal/link.ld)
bottom=$(${NM:-nm} $out/guard.elf | awk '$3 == "__stack_bottom" { print $1 }')
start=$(${NM:-nm} $out/codewrite.elf | awk '$3 == "_start" { print $1 }')
boot=$(${NM:-nm} $out/dataexec.elf | awk '$3 == "lx_boot_el" { print $1 }')
{
  paste -sd' ' $out/statuses
  ${NM:-nm} -u $out/probe.elf.probe.o | awk '{ print $2 }'
  tail -n 1 $out/probe.serial
  tail -n 1 $out/unaligned.serial | cut -d' ' -f1-2
  tail -n 1 $out/guard.serial | sed 's/ elr 0x[0-9a-f]*//'
  tail -n 1 $out/codewrite.serial | sed 's/ elr 0x[0-9a-f]*//'
  tail -n 1 $out/dataexec.serial | sed 's/8600000f /8600000e /'
  tail -n 1 $out/nofp.serial | cut -d' ' -f1-4
  tail -n 1 $out/entry.serial
  if [ ${ACCEL:-tcg} = tcg ]; then
    for m in virtualization secure; do
      s=0
      tests/baremetal/qemu.sh virt,$m=on -monitor none -serial file:$out/$m.serial -kernel $out/entry.elf </dev/null || s=$?
      echo "$s $(tail -n 1 $out/$m.serial)"
    done
  fi
  grep -o "pl011@$uart {" $out/virt.dts
  grep -o "stdout-path = \"/pl011@$uart\";" $out/virt.dts
  sed -n "/memory@$ram {/,/};/p" $out/virt.dts | grep -o 'reg = <[^>]*>;'
  sed -n '/psci {/,/};/p' $out/virt.dts | grep -o 'method = "[a-z]*";'
} >$out/report
{
  if [ ${ACCEL:-tcg} = tcg ]; then echo 42 42 255 255 255 255 0; else echo 0 0 0 0 0 0 0; fi
  echo lx_out
  echo "R:exit 42 el 1 stack 16048"
  echo "R:exit 42"
  printf 'R:exception 4 esr 0x0000000096000047 far 0x%016x\n' $((0x$bottom - 8))
  echo "R:exception 4 esr 0x000000009600004e far 0x$start"
  echo "R:exception 4 esr 0x000000008600000e elr 0x$boot far 0x$boot"
  echo "R:exception 4 esr 0x000000001fe00000"
  echo "R:exit 0 el 1 stack 32"
  [ ${ACCEL:-tcg} != tcg ] || printf '254 R:level %s\n' 2 3
  echo "pl011@$uart {"
  echo "stdout-path = \"/pl011@$uart\";"
  printf 'reg = <0x00 0x%s 0x00 0x%x>;\n' $ram $((end - 0x$ram))
  echo 'method = "hvc";'
} | diff - $out/report
