#!/usr/bin/env bash
# The AArch64 back end's WASI executables that read the preopened directory, on an AArch64 Linux
# host: prestat.elf (Verified/Examples/WasiPrestat.lean), which writes what fd_prestat_get and
# fd_prestat_dir_name answer for descriptor 3, and numbers.elf, from
# tests/linux/wasi/prestat-numbers.wat, which writes their answers for descriptors 0 to 5, 1023,
# 1024, 2^31 - 1, 2^31, and 2^32 - 1.  The kernel checks ImageFilesWasiPrestat.lean in the files'
# directory.  The results must be those of tests/linux/a64-wasi-preopen.expected.  With descriptor
# 3 a directory, which the Wasmtime host takes with --dir, closed, or a file, the executable,
# natively and under qemu-aarch64, must give the module's status and output in the Wasmtime host.
# With standard input closed it must end with 67 and write nothing; strace shows that the startup's
# openat of descriptor 3, with the path in the shim's scratch, 1,080 bytes past the area of 4,096
# pages, and the flags 0x84000, returned 0, and exit_group(67) followed.  Otherwise the startup
# closes the descriptor that openat returns.  openat failing with EPERM or EACCES or returning 3,
# and close returning 5, injected by strace, must end the run with 67, no output, and no call but
# the startup's before exit_group(67); close failing with EIO must give the run's usual output.
# Needs wasm-tools, qemu-aarch64, strace, and the Wasmtime host.
set -euo pipefail
out=build/linux/a64-wasi-preopen
rm -rf build/linux/a64-wasi-preopen
mkdir -p $out/granted
lake env .lake/build/bin/a64-wasi emit $out
wasm-tools parse tests/linux/wasi/prestat-numbers.wat -o $out/numbers.wasm
lake env .lake/build/bin/a64-wasi wasm $out/numbers.wasm $out/numbers.elf
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiPrestat Verified.Examples.WasiPrestat.command.module \
  $out/prestat.wasm
tests/axioms.sh tests/TestSupport/A64/ImageFilesWasiPrestat.lean $out
chmod +x $out/prestat.elf $out/numbers.elf
printf x >$out/file
{
  for name in prestat numbers; do
    elf=$out/$name.elf
    for c in granted closed file; do
      flag=
      [ $c != granted ] || flag="--dir $out/granted"
      w=0
      build/tools/leanexe-wasmtime-host $flag --stdin-file /dev/null --stdout-file $out/$name-$c.wasmtime \
        run $out/$name.wasm || w=$?
      for run in "" qemu-aarch64; do
        o=$out/$name-$c.${run:-native}
        s=0
        case $c in
          granted) $run $elf </dev/null >$o 3<$out/granted || s=$? ;;
          closed) $run $elf </dev/null >$o 3<&- || s=$? ;;
          file) $run $elf </dev/null >$o 3<$out/file || s=$? ;;
        esac
        cmp $out/$name-$c.wasmtime $o >&2
        echo $name $c ${run:-native} $((s == w))
      done
    done
    for run in "" qemu-aarch64; do
      s=0; $run $elf <&- >$out/$name-stdin.${run:-native} 3<$out/granted || s=$?
      echo $name stdin-closed ${run:-native} $s $(stat -c %s $out/$name-stdin.${run:-native})
    done
    path=$(printf '0x%x' $(($(od -An -tu8 -j 136 -N 8 $elf) + 4096 + 4096 * 65536 + 1080)))
    s=0; strace -e raw=openat,close $elf <&- >$out/$name-strace-stdin.out 2>$out/$name-strace-stdin.log 3<$out/granted || s=$?
    first=$(grep -m1 '^openat(' $out/$name-strace-stdin.log)
    call=${first% = *}
    echo $name strace-stdin-closed $s ${call/$path/PATH} $((${first##*= })) \
      $(sed -n 's/^\([a-z0-9_]*\)(.*/\1/p' $out/$name-strace-stdin.log) $(grep -o '^exit_group(67)' $out/$name-strace-stdin.log)
    s=0; strace -f -e trace=openat,close -e raw=openat,close -o $out/$name-strace.log $elf </dev/null \
      >$out/$name-strace.out 3<$out/granted || s=$?
    first=$(sed 's/^[0-9]* *//' $out/$name-strace.log | grep -m1 '^openat(')
    call=${first% = *}
    cmp $out/$name-granted.native $out/$name-strace.out >&2
    echo $name strace $s ${call/$path/PATH} $((${first##*= } >= 4)) \
      $(grep -q "close(${first##*= }) *= 0$" $out/$name-strace.log && echo closed)
    for fault in openat:error=EPERM openat:error=EACCES openat:retval=3 close:retval=5; do
      log=$out/$name-$fault.log
      s=0; strace -f -e inject=$fault -o $log $elf </dev/null >$out/$name-$fault.out 3<$out/granted || s=$?
      echo $name $fault $s $(stat -c %s $out/$name-$fault.out) \
        $(sed -n 's/^[0-9]* *\([a-z0-9_]*\)(.*/\1/p' $log) $(sed 's/^[0-9]* *//' $log | grep -o '^exit_group(67)')
    done
    s=0; strace -f -e inject=close:error=EIO -o $out/$name-eio.log $elf </dev/null >$out/$name-eio.out 3<$out/granted || s=$?
    cmp $out/$name-granted.wasmtime $out/$name-eio.out >&2
    echo $name close:error=EIO $s
  done
} | diff tests/linux/a64-wasi-preopen.expected -
