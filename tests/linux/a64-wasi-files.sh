#!/usr/bin/env bash
# The AArch64 back end's WASI executables that open, read, write, and close files under the
# preopened directory, on an AArch64 Linux host: files.elf (Verified/Examples/WasiFiles.lean), which
# writes a file in one bracket of withOpen and reads it back in another, and cases.elf, the module
# of tests/linux/wasi/files-cases.py, whose scenarios exercise path_open, fd_close, fd_read, and
# fd_write.  The kernel checks ImageFilesWasiFiles.lean in the files' directory.  Each run takes a
# copy of a fixture directory, with a file, a subdirectory, and symbolic links to a file, to
# /etc/hostname, to .., to sub/.., to a missing name, and to sub, as descriptor 3, and the Wasmtime
# host takes it with --dir.  The results must be those of tests/linux/a64-wasi-files.expected.
# files.elf and each scenario must give the Wasmtime host's status and directory, and the
# scenarios its output but for the cases that tests/linux/wasi/files-expected.txt lists.  The
# scenario of magic links runs on /proc/self, and that of closes also without descriptor 3.  Under
# strace, the calls of the scenarios of closes and handles name only standard streams and the
# shim's descriptors (files-names.py), and the open_how records of openat2 hold the flag scenario's
# flags (files-flags.py), with descriptor 3 and the path and record in the shim's scratch.  Under
# qemu-aarch64 each scenario must give the native run's status, output, and directory, with ENOSYS
# injected into each openat2 when QEMU is older than 9.2, which lacks openat2, and files.elf then
# ends with 29.  The descriptor limits, the shim's traps, and the faults that strace injects give
# the statuses and openat2 calls of the expected file.
# Needs uv, wasm-tools, qemu-aarch64, strace, and the Wasmtime host.
set -euo pipefail
out=build/linux/a64-wasi-files
runs=$out/runs
fix=$out/fixture
host=build/tools/leanexe-wasmtime-host
rm -rf build/linux/a64-wasi-files
mkdir -p $runs $fix/sub
lake env .lake/build/bin/a64-wasi emit $out
uv run tests/linux/wasi/files-cases.py $out/cases.wat $out/cases.txt $out/flags.txt
wasm-tools parse $out/cases.wat -o $out/cases.wasm
lake env .lake/build/bin/a64-wasi wasm $out/cases.wasm $out/cases.elf
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiFiles Verified.Examples.WasiFiles.command.module \
  $out/files.wasm
tests/axioms.sh tests/TestSupport/A64/ImageFilesWasiFiles.lean $out
chmod +x $out/files.elf $out/cases.elf
printf abcd >$fix/f
printf xy >$fix/sub/g
ln -s f $fix/in
ln -s /etc/hostname $fix/out
ln -s .. $fix/up
ln -s sub/.. $fix/subup
ln -s nothere $fix/dangling
ln -s sub $fix/sublink
for s in p f c h t m l 1 2 3 4 5 6 7 8 9; do printf $s >$runs/in-$s; done
printf '\376\377\000\377' >$runs/trap.want
enosys=
version=$(qemu-aarch64 --version | sed -n '1s/.* version \([0-9]*\.[0-9]*\).*/\1/p')
[ $version ]
printf '9.2\n%s\n' $version | sort -V -C ||
  enosys="strace -f -o /dev/null -e trace=openat2 -e inject=openat2:error=ENOSYS"
{
  cp -a $fix $runs/n-files
  cp -a $fix $runs/w-files
  n=0; $out/files.elf </dev/null >$runs/n-files.out 3<$runs/n-files || n=$?
  w=0; $host --dir $runs/w-files --stdin-file /dev/null --stdout-file $runs/w-files.out run $out/files.wasm || w=$?
  cmp $runs/w-files.out $runs/n-files.out >&2
  diff <(tests/linux/listing.sh $runs/w-files) <(tests/linux/listing.sh $runs/n-files) >&2
  echo files $((n == w))
  for s in p f c h t m c-closed; do
    cp -a $fix $runs/n-$s
    cp -a $fix $runs/w-$s
    a=0
    b=0
    case $s in
      m)
        $out/cases.elf <$runs/in-m >$runs/n-m.out 3</proc/self || a=$?
        $host --dir /proc/self --stdin-file $runs/in-m --stdout-file $runs/w-m.out run $out/cases.wasm || b=$? ;;
      c-closed)
        $out/cases.elf <$runs/in-c >$runs/n-$s.out 3<&- || a=$?
        $host --stdin-file $runs/in-c --stdout-file $runs/w-$s.out run $out/cases.wasm || b=$? ;;
      *)
        $out/cases.elf <$runs/in-$s >$runs/n-$s.out 3<$runs/n-$s || a=$?
        $host --dir $runs/w-$s --stdin-file $runs/in-$s --stdout-file $runs/w-$s.out run $out/cases.wasm || b=$? ;;
    esac
    uv run tests/linux/wasi/files-compare.py $out/cases.txt tests/linux/wasi/files-expected.txt ${s%-closed} \
      "scenario $s native against the Wasmtime host" $runs/n-$s.out $runs/w-$s.out >&2
    diff <(tests/linux/listing.sh $runs/w-$s) <(tests/linux/listing.sh $runs/n-$s) >&2
    echo scenario $s $a $b
  done
  for s in c h t; do
    cp -a $fix $runs/s-$s
    a=0
    strace -o $runs/s-$s.log -e trace=openat,openat2,close,read,write -e signal=none $out/cases.elf <$runs/in-$s \
      >$runs/s-$s.out 3<$runs/s-$s || a=$?
    uv run tests/linux/wasi/files-names.py "scenario $s" $runs/s-$s.log >&2
    echo strace $s $a
  done
  for s in p f c h t 1 2 3 4 5 6 7 8 9; do
    cp -a $fix $runs/q-$s
    cp -a $fix $runs/e-$s
    q=0; qemu-aarch64 $out/cases.elf <$runs/in-$s >$runs/q-$s.out 3<$runs/q-$s || q=$?
    e=0; $enosys $out/cases.elf <$runs/in-$s >$runs/e-$s.out 3<$runs/e-$s || e=$?
    cmp $runs/e-$s.out $runs/q-$s.out >&2
    diff <(tests/linux/listing.sh $runs/e-$s) <(tests/linux/listing.sh $runs/q-$s) >&2
    echo qemu $s $((q == e))
  done
  cp -a $fix $runs/q-files
  q=0; qemu-aarch64 $out/files.elf </dev/null >$runs/q-files.out 3<$runs/q-files || q=$?
  if [ -z "$enosys" ]; then
    cmp $runs/n-files.out $runs/q-files.out >&2
    diff <(tests/linux/listing.sh $runs/n-files) <(tests/linux/listing.sh $runs/q-files) >&2
    echo qemu files $((q == n))
  else
    echo qemu files $((q == 29))
  fi
  cp -a $fix $runs/n-l
  s=0; (ulimit -n 1024 && exec $out/cases.elf <$runs/in-l >$runs/n-l.out 3<$runs/n-l) || s=$?
  echo limit 1024 $s $(stat -c %s $runs/n-l.out) $(tail -c 4 $runs/n-l.out | od -An -tu1)
  s=0; (ulimit -n 2048 && exec $out/cases.elf <$runs/in-l >$runs/n-l2.out 3<$runs/n-l) || s=$?
  echo limit 2048 $s $(stat -c %s $runs/n-l2.out)
  for k in 1 2 3 4 5 6 7 8 9; do
    cp -a $fix $runs/n-$k
    s=0; $out/cases.elf <$runs/in-$k >$runs/n-$k.out 3<$runs/n-$k || s=$?
    cmp $runs/trap.want $runs/n-$k.out >&2
    echo trap $k $s
  done
  cp -a $fix $runs/x-f
  strace -f -X raw -o $runs/x-f.log -e trace=openat2 $out/cases.elf <$runs/in-f >$runs/x-f.out 3<$runs/x-f
  uv run tests/linux/wasi/files-flags.py $out/flags.txt $runs/x-f.log >&2
  scratch=$(($(od -An -tu8 -j 136 -N 8 $out/cases.elf) + 4096 + 4096 * 65536))
  cp -a $fix $runs/r-p
  strace -f -e raw=openat2 -o $runs/r-p.log -e trace=openat2 $out/cases.elf <$runs/in-p >$runs/r-p.out 3<$runs/r-p
  grep -o 'openat2(0x3, [^)]*)' $runs/r-p.log | sort -u |
    sed "s/$(printf 0x%x $((scratch + 1080)))/PATH/; s/$(printf 0x%x $((scratch + 1056)))/HOW/"
  while read -r name inject; do
    cp -a $fix $runs/fault-$name
    s=0
    strace -f -o $runs/fault-$name.log -e trace=openat2,close,read,write -e inject=$inject $out/files.elf </dev/null \
      >$runs/fault-$name.out 3<$runs/fault-$name || s=$?
    echo fault $name $s $(grep -c 'openat2(' $runs/fault-$name.log)
  done <<'EOF'
again3 openat2:error=EAGAIN:when=1..3
again4 openat2:error=EAGAIN:when=1..4
again openat2:error=EAGAIN
d1024 openat2:retval=1024:when=1
d4096 openat2:retval=4096:when=1
eio close:error=EIO:when=2
five close:retval=5:when=2
max-openat2 openat2:error=4095:when=1
max-close close:error=4095:when=2
max-read read:error=4095:when=1
max-write write:error=4095:when=1
EOF
} | diff tests/linux/a64-wasi-files.expected -
