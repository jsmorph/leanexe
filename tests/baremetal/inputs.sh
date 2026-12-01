#!/usr/bin/env bash
# The program with input under QEMU's virt machine for AArch64 (docs/native-bare-metal.md, B7).
# native-bare writes sha256in's C text, its translation followed by lx_in, lx_out, and the main
# that reads the input; clightgen reads it back, and native-bare check-in compares the whole
# program with the program of the theorem.  The program, built with baremetal/build.sh, whose stack
# bound must hold, runs under QEMU once for each message, which QEMU's loader places at lx_in,
# 0x70000000, after its length in eight bytes: its UART output must be the message's SHA-256
# digest, as sha256sum computes it, and the report of status 0, with a stack high-water mark within
# the bound of main, and a length above 2^24 - 8 must give the status 64 alone.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 for AArch64, qemu-system-aarch64, and
# python3.
set -euo pipefail
out=build/baremetal/inputs
rm -rf build/baremetal/inputs
p=$out/sha256in
lake env .lake/build/bin/native-bare emit-in $out
(cd $out && ${CLIGHTGEN:-clightgen} sha256in.c)
lake env .lake/build/bin/native-bare check-in $out
STACK_DEPTHS=$p.depth baremetal/build.sh $p.elf $p.c
{
  for len in 0 3 55 56 63 64 65 1000 65536 1048576 16777208; do
    python3 -c 'import struct, sys; sys.stdout.buffer.write(struct.pack("<Q", int(sys.argv[1])))' $len >$out/in$len
    if [ $len = 3 ]; then printf abc; else head -c $len /dev/urandom; fi >>$out/in$len
    tail -c +9 $out/in$len | sha256sum | cut -c1-64 | xxd -r -p >$out/in$len.digest
    TIMEOUT=1200 tests/baremetal/qemu.sh virt -monitor none -serial file:$out/in$len.serial \
      -device loader,file=$out/in$len,addr=0x70000000,force-raw=on -kernel $p.elf </dev/null || true
    head -c 32 $out/in$len.serial | cmp - $out/in$len.digest >&2
    echo "$len 0 $(cut -d' ' -f1 $p.elf.bound) $(tail -c +33 $out/in$len.serial)"
  done
  for len in 16777209 18446744073709551615; do
    python3 -c 'import struct, sys; sys.stdout.buffer.write(struct.pack("<Q", int(sys.argv[1])))' $len >$out/in$len
    tests/baremetal/qemu.sh virt -monitor none -serial file:$out/in$len.serial \
      -device loader,file=$out/in$len,addr=0x70000000,force-raw=on -kernel $p.elf </dev/null || true
    echo "$len 64 $(cut -d' ' -f1 $p.elf.bound) $(cat $out/in$len.serial)"
  done
} | awk '$4 != "R:exit" || $5 != $2 || $9 > $3' | diff /dev/null -
