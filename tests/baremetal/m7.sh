#!/usr/bin/env bash
# The startup code of baremetal/armv7m and the controller programs on QEMU's mps2-an500, a
# Cortex-M7.  QEMU's memory map must place ZBT SSRAM1 and SSRAM2 and 3 at the CODE and SRAM regions
# of baremetal/armv7m/mps2-an500/link.ld, PSRAM's 16 MiB at lx_in, and UART0 at lx_out.
# tests/baremetal/m7probe.c must print the words of m7probe.expected and exit with status 42 through
# semihosting, with a high-water mark of 16,032 bytes, the static bound of its main, and name no
# undefined symbol but lx_out and CompCert's run-time functions; with an unaligned word load before
# main it must do the same.  Without the floating-point enable it must stop at UsageFault with NOCP
# in CFSR, and with an unaligned LDRD at UsageFault with UNALIGNED, which access-check.sh must
# report.  A store below the stack must stop at MemManage with DACCVIOL and MMARVALID and that
# word's address in MMFAR, and a stack of 8 KiB, below the bound, at MemManage with MSTKERR too and
# an address of the guard; each fault ends with 255.  With the UART disabled it must write nothing
# and exit with 42.  native-bare emit-ctl writes the controller programs, whose clightgen reading
# check-ctl compares with the program of the theorem; each, built with baremetal/armv7m/build.sh,
# whose stack bound and access check must hold, runs with NAME.in at lx_in until its UART output
# has the size of NAME.expected, which it must equal.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 configured armv7m-eabihf,
# qemu-system-arm, and the arm-none-eabi binutils, which NM and OBJDUMP may name.
set -euo pipefail
out=build/baremetal/m7
t=tests/baremetal
ld=baremetal/armv7m/mps2-an500/link.ld
qemu="timeout 120 qemu-system-arm -M mps2-an500 -display none -semihosting-config enable=on,target=native"
nm=${NM:-arm-none-eabi-nm}
objdump=${OBJDUMP:-arm-none-eabi-objdump}
rm -rf build/baremetal/m7
lake env .lake/build/bin/native-bare emit-ctl $out
for c in $out/*.c; do
  (cd $out && ${CLIGHTGEN:-clightgen} ${c##*/})
done
lake env .lake/build/bin/native-bare check-ctl $out
baremetal/armv7m/build.sh $out/probe.elf $t/m7probe.c
for v in unaligned:UNALIGNED_TEST nofp:NO_FPEN ldrd:UNALIGNED_LDRD_TEST guard:GUARD_TEST nouart:NO_UART; do
  baremetal/armv7m/build.sh $out/${v%:*}.elf $t/m7probe.c -- -D${v#*:}
done
STACK_SIZE=0x2000 baremetal/armv7m/build.sh $out/small.elf $t/m7probe.c
for e in probe unaligned nofp ldrd guard small nouart; do
  s=0
  $qemu -monitor none -serial file:$out/$e.serial -kernel $out/$e.elf </dev/null || s=$?
  echo $s
done >$out/statuses
grep -v '^R:' $out/probe.serial | cmp - $t/m7probe.expected
grep -v '^R:' $out/unaligned.serial | cmp - $t/m7probe.expected
echo lxf_depth >$out/probe.depth
${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} -fno-common -S $t/m7probe.c -o $out/probe.s
$objdump -d --no-show-raw-insn $out/probe.elf >$out/probe.dis
$objdump -d --no-show-raw-insn $out/ldrd.elf >$out/ldrd.dis
printf 'info mtree\nquit\n' | $qemu -monitor stdio -serial null -S 2>&1 | tr -d '\r' |
  sed -n 's/^ *\([0-9a-f]*-[0-9a-f]*\) (prio 0, [a-z/]*): \(.*\)$/\1 \2/p' | sort -u >$out/mtree
input=$(sed -n 's/^ *lx_in = \(0x[0-9a-fA-F]*\);$/\1/p' $ld)
uart=$(sed -n 's/^ *lx_out = \(0x[0-9a-fA-F]*\);$/\1/p' $ld)
bottom=$($nm $out/guard.elf | awk '$3 == "__stack_bottom" { print "0x" $1 }')
guard=$($nm $out/small.elf | awk '$3 == "__stack_guard" { print "0x" $1 }')
mmfar=$(sed -n 's/^R:fault 4 .* mmfar \(0x[0-9a-f]*\) .*$/\1/p' $out/small.serial)
{
  paste -sd' ' $out/statuses
  $nm -u $out/probe.elf.m7probe.o | awk '$2 != "lx_out" && $2 !~ /^__compcert_i64_/'
  tail -n 1 $out/probe.serial
  tail -n 1 $out/unaligned.serial
  baremetal/armv7m/stack-bound.sh -r main -d $out/probe.dis $out/probe.depth $out/probe.s
  tail -n 1 $out/nofp.serial | cut -d' ' -f1-4
  tail -n 1 $out/ldrd.serial | cut -d' ' -f1-4
  baremetal/armv7m/access-check.sh $out/ldrd.dis >$out/ldrd.access 2>&1 && echo access-check accepts the ldrd
  grep -q '^access-check: _start: .*ldrd' $out/ldrd.access && echo access-check reports the ldrd of _start
  tail -n 1 $out/guard.serial | cut -d' ' -f1-8
  echo $(tail -n 1 $out/small.serial | cut -d' ' -f1-6) $((mmfar >= guard && mmfar < guard + 0x1000))
  cat $out/nouart.serial
  read -r code_at code_length < <(sed -n 's/^ *CODE ([a-z]*) : ORIGIN = \(0x[0-9a-fA-F]*\), LENGTH = \(0x[0-9a-fA-F]*\)$/\1 \2/p' $ld)
  read -r sram_at sram_length < <(sed -n 's/^ *SRAM ([a-z]*) : ORIGIN = \(0x[0-9a-fA-F]*\), LENGTH = \(0x[0-9a-fA-F]*\)$/\1 \2/p' $ld)
  {
    echo mps.ssram1 $code_at $code_length
    echo mps.ssram23 $sram_at $sram_length
    echo mps.ram $input 0x1000000
    echo uart $uart 0x1000
  } | while read -r name origin length; do
    printf '%016x-%016x %s\n' $origin $((origin + length - 1)) $name
  done | sort | comm -23 - $out/mtree | sed 's/^/missing region /'
} >$out/report
{
  echo 42 42 255 255 255 255 42
  echo R:exit 42 stack 16032
  echo R:exit 42 stack 16032
  echo 16032 main
  echo R:fault 6 cfsr 0x00080000
  echo R:fault 6 cfsr 0x01000000
  echo access-check reports the ldrd of _start
  printf 'R:fault 4 cfsr 0x00000082 hfsr 0x00000000 mmfar 0x%08x\n' $((bottom - 4))
  echo R:fault 4 cfsr 0x00000092 hfsr 0x00000000 1
} | diff - $out/report
for e in $out/*.expected; do
  c=${e%.expected}
  STACK_DEPTHS=$c.depth baremetal/armv7m/build.sh $c.elf $c.c
  mkfifo $c.fifo
  $qemu -monitor none -serial stdio -device loader,file=$c.in,addr=$input,force-raw=on -kernel $c.elf </dev/null >$c.fifo &
  head -c $(stat -c %s $e) $c.fifo >$c.serial
  kill $! || true
  wait $!
  cmp $e $c.serial
done
