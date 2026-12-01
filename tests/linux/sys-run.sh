#!/usr/bin/env bash
# The Linux call layer on an AArch64 Linux host.  tools/linux-calls.py --check compares
# LeanExe/Linux/CallTable.lean and tests/linux/sys/frame.c with the syzlang files of
# tests/linux/syzlang, those of syzkaller commit a3e64cfc0d091fba81397847a5ab9790a4a944ca, and
# tests/linux/syzlang-lowering.py compares the table with its own lowering of them.  Each seeded
# fault of the table below, an edit of a file in a copy of the tree, must make the check that it
# names fail.  The frame test, built static, must exit with status 0 natively and under qemu-aarch64
# with --qemu, which skips the steps that QEMU 8.2.2 does not run as Linux does.  Each frame test of
# linux-calls.py --frame-faults must exit with the status that the generator predicts, natively and,
# unless QEMU skips the first step that the fault alters, under qemu-aarch64.  Each frame test runs
# in an empty directory of its own.
# Needs uv, CC, a C compiler, cc unless set, and qemu-aarch64.
set -euo pipefail
root=$PWD
out=build/linux/sys
copy=$out/copy
rm -rf build/linux/sys
mkdir -p $copy/LeanExe $copy/tests/linux $out/faults
uv run python -I tools/linux-calls.py --check
uv run python -I tests/linux/syzlang-lowering.py tests/linux/syzlang
cp -R LeanExe/Linux $copy/LeanExe/
cp -R tests/linux/sys tests/linux/syzlang $copy/tests/linux/
(cd $copy && uv run python -I $root/tools/linux-calls.py --check)
while IFS='|' read -r check file edit; do
  sed -i "$edit" $copy/$file
  s=0
  case $check in
    generator) (cd $copy && uv run python -I $root/tools/linux-calls.py --check) ;;
    lowering) uv run python -I tests/linux/syzlang-lowering.py tests/linux/syzlang $copy/$file ;;
  esac >$out/fault.log 2>&1 || s=$?
  cp $file $copy/$file
  echo "$s $check $file $edit"
done <<'EOF' | awk '$1 == 0' | diff /dev/null -
generator|LeanExe/Linux/CallTable.lean|0,/\.record 16/s//.record 8/
generator|LeanExe/Linux/CallTable.lean|0,/56, 257/s//56, 258/
generator|tests/linux/sys/frame.c|0,/\.fills = 16/s//.fills = 15/
generator|LeanExe/Linux/Replies.lean|$a def strayCall : Call := ⟨"close", 57, 3, [.fd], false, false⟩
generator|tests/linux/syzlang/sys.txt|$a # An added line.
lowering|LeanExe/Linux/CallTable.lean|0,/\.record 16/s//.record 8/
lowering|LeanExe/Linux/CallTable.lean|0,/56, 257/s//56, 258/
lowering|LeanExe/Linux/CallTable.lean|0,/\.value\], true, false⟩/s//.value], false, false⟩/
lowering|LeanExe/Linux/CallTable.lean|0,/⟨"mode", 8, 8⟩/s//⟨"mode", 4, 8⟩/
lowering|LeanExe/Linux/CallTable.lean|0,/lines 886 to 889/s//lines 885 to 889/
lowering|LeanExe/Linux/CallTable.lean|0,/\[(x1, x2\.toNat)\] := /s//[(x1, x3.toNat)] := /
EOF
${CC:-cc} -O1 -static -o $out/frame tests/linux/sys/frame.c
mkdir $out/native $out/qemu
(cd $out/native && ../frame) </dev/null
(cd $out/qemu && qemu-aarch64 ../frame --qemu) </dev/null
uv run python -I tools/linux-calls.py --frame-faults $out/faults >$out/faults.txt
[ -s $out/faults.txt ]
while read -r name expected where; do
  ${CC:-cc} -O1 -static -o $out/faults/$name $out/faults/$name.c
  mkdir $out/faults/$name.native $out/faults/$name.qemu
  s=0
  (cd $out/faults/$name.native && ../$name) </dev/null >$out/faults/$name.native.out 2>&1 || s=$?
  echo "$name native $expected $s"
  [ $where = native ] && continue
  s=0
  (cd $out/faults/$name.qemu && qemu-aarch64 ../$name --qemu) </dev/null >$out/faults/$name.qemu.out 2>&1 || s=$?
  echo "$name qemu $expected $s"
done <$out/faults.txt | awk '$3 != $4' | diff /dev/null -
