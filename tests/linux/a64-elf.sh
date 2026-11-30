#!/usr/bin/env bash
# The AArch64 back end's Linux executables, on an AArch64 Linux host and under qemu-aarch64.
# a64-elf emit writes flip.elf (tests/TestSupport/A64/FlipElf.lean), which writes standard input
# to standard output with bit 5 of each byte flipped, and stamp.elf (StampElf.lean), which writes
# to stamp.out the realtime clock's 16 bytes, 16 random bytes, and the bytes of stamp.in, each
# flipped the same way, with the messages of the cases and the bytes that they must give.  The
# kernel checks ImageFilesFlipElf.lean and ImageFilesStampElf.lean in their directory: each file
# holds the bytes that its generator gives, and its theorems hold.  The results of the runs below
# must be those of tests/linux/a64-elf.expected.
# flip.elf, from a file and from a pipe in pieces: a message of at most 8,800,000 bytes gives the
# flipped message and status 0, and a longer one no output and status 64.  On the host, standard
# input closed or a directory gives 65, standard output closed or /dev/full 66, a file size limit
# with SIGXFSZ ignored 66 after a prefix, and a reader that closes early SIGPIPE, 141.
# stamp.elf, each run in a directory of its own, from a file over a longer stamp.out and from a
# FIFO in pieces: an input of at most 8,799,968 bytes gives status 0 and a clock reading within a
# second of the run.  An input of 8,799,969 bytes gives 64 with stamp.out unchanged, a missing
# stamp.in 67, stamp.in a directory 68, and a directory without write permission 70, each without
# stamp.out; umask 0 gives the mode 644.  On the host, standard input closed gives 0, three runs
# differ at each random byte, a file size limit gives 74 after a prefix, and the executable run as
# stamp.out 70 from ETXTBSY, which QEMU 8.2.2 does not return.
# Needs qemu-aarch64.
set -euo pipefail
out=build/linux/a64-elf
elf=$PWD/$out/stamp.elf
rm -rf build/linux/a64-elf
mkdir -p $out/stamp
lake env .lake/build/bin/a64-elf emit $out
chmod +x $out/flip.elf $out/stamp.elf
tests/axioms.sh tests/TestSupport/A64/ImageFilesFlipElf.lean $out
tests/axioms.sh tests/TestSupport/A64/ImageFilesStampElf.lean $out
: >$out/flipover-8800001.want
{
  for name in flip-0 flip-1 flip-4095 flip-4096 flip-65536 flip-1000000 flip-8800000 flipover-8800001; do
    t=$out/$name
    for run in "" qemu-aarch64; do
      s=0; $run $out/flip.elf <$t.in >$t.file || s=$?
      p=0; tests/pieces.sh $t.in | $run $out/flip.elf >$t.pipe || p=$?
      cmp $t.want $t.file >&2
      cmp $t.want $t.pipe >&2
      echo $name ${run:-native} $s $p
    done
  done
  s=0; $out/flip.elf <&- >$out/closed-in.out || s=$?
  echo stdin-closed $s $(stat -c %s $out/closed-in.out)
  s=0; $out/flip.elf <$out >$out/dir-in.out || s=$?
  echo stdin-directory $s $(stat -c %s $out/dir-in.out)
  s=0; $out/flip.elf <$out/flip-4096.in >&- || s=$?
  echo stdout-closed $s
  s=0; $out/flip.elf <$out/flip-4096.in >/dev/full || s=$?
  echo stdout-full $s
  s=0; (trap '' XFSZ; ulimit -f 64; exec $out/flip.elf <$out/flip-1000000.in >$out/limit.out) || s=$?
  cmp -n $(stat -c %s $out/limit.out) $out/limit.out $out/flip-1000000.want >&2
  echo limit $s $(($(stat -c %s $out/limit.out) < 1000000))
  s=0; $out/flip.elf <$out/flip-8800000.in | head -c 100 >/dev/null || s=$?
  echo early-close $s
  head -c 8799968 $out/flip-8800000.in >$out/flip-8799968.in
  head -c 8799968 $out/flip-8800000.want >$out/flip-8799968.want
  for n in 0 1 4095 4096 65536 1000000 8799968; do
    for run in "" qemu-aarch64; do
      for kind in file fifo; do
        d=$out/stamp/$n-${run:-native}-$kind
        mkdir $d
        if [ $kind = file ]; then
          cp $out/flip-$n.in $d/stamp.in
          head -c $((n + 4128)) /dev/zero >$d/stamp.out
        else
          mkfifo $d/stamp.in
          tests/pieces.sh $out/flip-$n.in >$d/stamp.in &
        fi
        t0=$(date +%s)
        s=0; (cd $d && $run $elf) </dev/null >/dev/null || s=$?
        t1=$(date +%s)
        [ $kind = file ] || exec 3<>$d/stamp.in 3<&-
        wait
        tail -c +33 $d/stamp.out | cmp - $out/flip-$n.want >&2
        read -r sec nsec < <($out/flip.elf <$d/stamp.out | od -An -tu8 -N16)
        echo stamp-$n ${run:-native} $kind $s $((sec >= t0 - 1 && sec <= t1 + 1 && nsec < 1000000000)) \
          $(($(stat -c %s $d/stamp.out) - n))
      done
    done
  done
  for run in "" qemu-aarch64; do
    d=$out/stamp/over-${run:-native}
    mkdir $d
    head -c 8799969 $out/flipover-8800001.in >$d/stamp.in
    head -c 100 /dev/zero >$d/stamp.out
    s=0; (cd $d && $run $elf) </dev/null >/dev/null || s=$?
    head -c 100 /dev/zero | cmp - $d/stamp.out >&2
    echo over ${run:-native} $s $(ls $d)
    d=$out/stamp/missing-${run:-native}
    mkdir $d
    s=0; (cd $d && $run $elf) </dev/null >/dev/null || s=$?
    echo missing ${run:-native} $s $(ls $d)
    d=$out/stamp/directory-${run:-native}
    mkdir -p $d/stamp.in
    s=0; (cd $d && $run $elf) </dev/null >/dev/null || s=$?
    echo directory ${run:-native} $s $(ls $d)
    d=$out/stamp/readonly-${run:-native}
    mkdir $d
    cp $out/flip-1.in $d/stamp.in
    chmod a-w $d
    s=0; (cd $d && $run $elf) </dev/null >/dev/null || s=$?
    chmod u+w $d
    echo readonly ${run:-native} $s $(ls $d)
    d=$out/stamp/umask-${run:-native}
    mkdir $d
    cp $out/flip-4096.in $d/stamp.in
    t0=$(date +%s)
    s=0; (umask 0 && cd $d && $run $elf) </dev/null >/dev/null || s=$?
    t1=$(date +%s)
    tail -c +33 $d/stamp.out | cmp - $out/flip-4096.want >&2
    read -r sec nsec < <($out/flip.elf <$d/stamp.out | od -An -tu8 -N16)
    echo umask ${run:-native} $s $(stat -c %a $d/stamp.out) $((sec >= t0 - 1 && sec <= t1 + 1 && nsec < 1000000000))
  done
  d=$out/stamp/closed-in
  mkdir $d
  cp $out/flip-4096.in $d/stamp.in
  t0=$(date +%s)
  s=0; (cd $d && $elf) <&- >/dev/null || s=$?
  t1=$(date +%s)
  tail -c +33 $d/stamp.out | cmp - $out/flip-4096.want >&2
  read -r sec nsec < <($out/flip.elf <$d/stamp.out | od -An -tu8 -N16)
  echo stamp-stdin-closed $s $((sec >= t0 - 1 && sec <= t1 + 1 && nsec < 1000000000))
  for i in 1 2 3; do
    mkdir $out/stamp/random-$i
    cp $out/flip-1.in $out/stamp/random-$i/stamp.in
    (cd $out/stamp/random-$i && $elf) </dev/null >/dev/null
    od -An -tx1 -v -j 16 -N 16 $out/stamp/random-$i/stamp.out
  done | awk 'NR == 1 { split($0, a) } NR == 2 { split($0, b) }
    NR == 3 { for (i = 1; i <= 16; i++) if (a[i] == b[i] && b[i] == $i) print "random byte", i, "repeated" }'
  d=$out/stamp/limit
  mkdir $d
  cp $out/flip-1000000.in $d/stamp.in
  s=0; (trap '' XFSZ; ulimit -f 64; cd $d && exec $elf) </dev/null >/dev/null || s=$?
  size=$(stat -c %s $d/stamp.out)
  tail -c +33 $d/stamp.out | cmp - <(head -c $((size - 32)) $out/flip-1000000.want) >&2
  echo stamp-limit $s $((size > 32 && size < 1000032))
  d=$out/stamp/txtbsy
  mkdir $d
  cp $out/flip-1.in $d/stamp.in
  cp $elf $d/stamp.out
  s=0; (cd $d && ./stamp.out) </dev/null >/dev/null || s=$?
  cmp $elf $d/stamp.out >&2
  echo stamp-txtbsy $s
} | diff tests/linux/a64-elf.expected -
