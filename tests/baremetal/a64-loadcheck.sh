#!/usr/bin/env bash
# QEMU's virt machine loads the arm64 Linux Image IMAGE where hw/arm/boot.c of QEMU 8.2 places it
# (https://www.kernel.org/doc/html/latest/arch/arm64/booting.html): at 0x40000000, the base of RAM,
# plus the header's text_offset when its image_size is not 0, with 2 MiB added when text_offset is
# below 4 KiB, where QEMU's boot stub lies, or plus 0x80000 when image_size is 0.  The header must
# hold the magic "ARM\x64" at offset 56.  QEMU starts stopped, so the CPU has run no instruction,
# and its monitor saves the guest RAM over the file's length at that address, which must equal the
# file.
# Usage: tests/baremetal/a64-loadcheck.sh IMAGE.  Needs qemu-system-aarch64.
set -euo pipefail
[ "$(od -An -tx1 -j 56 -N 4 $1 | tr -d ' ')" = 41524d64 ]
offset=$(od -An -tu8 -j 8 -N 8 $1 | tr -d ' ')
[ $offset -ge 4096 ] || offset=$((offset + 0x200000))
[ "$(od -An -tu8 -j 16 -N 8 $1 | tr -d ' ')" != 0 ] || offset=$((0x80000))
printf 'pmemsave %s %s "%s"\nquit\n' $((0x40000000 + offset)) $(stat -c %s $1) $1.ram |
  tests/baremetal/qemu.sh virt -S -monitor stdio -serial none -kernel $1 >/dev/null
cmp $1 $1.ram
