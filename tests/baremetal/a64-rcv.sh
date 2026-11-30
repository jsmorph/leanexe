#!/usr/bin/env bash
# A tabulator's AArch64 Image, which reads a canonical file over the UART, on the canonical files
# NAME.rcv of each DIR under QEMU's virt machine.  MODULE selects the tabulator: oakland, the
# default, the Image rcv.img of tests/TestSupport/A64/Rcv.lean, or maine, the Image maine.img of
# tests/TestSupport/A64/RcvMaine.lean.  a64-rcv emit writes both Images.  The selected Image must
# load where the theorems assume, and the kernel checks its theorems, ImageFilesRcv.lean or
# ImageFilesRcvMaine.lean, in the Images' directory.  For each file, the report of the module's C
# translation, rcv-tabulate-c or rcv-maine-c, must equal that of its WASI process in the Wasmtime
# host, which must end with status 0 and write nothing to standard error.  With the UART's input the
# file's length in eight bytes and then the file, the Image must end with status 0 after showing
# that report and the status byte 0.  ACCEL selects QEMU's accelerator, as tests/baremetal/qemu.sh
# describes.
# Usage: tests/baremetal/a64-rcv.sh DIR...  Needs qemu-system-aarch64, python3, the Wasmtime host,
# and the references that "Running the tabulator" in Demos/Rcv/README.md and "Running the module"
# in Demos/Rcv/Maine/README.md build.
set -euo pipefail
out=build/baremetal/a64-rcv
case ${MODULE:-oakland} in
  oakland) image=rcv theorems=ImageFilesRcv native=build/rcv/native/rcv-tabulate-c process=build/rcv/process.wasm ;;
  maine) image=maine theorems=ImageFilesRcvMaine native=build/rcv/maine/native/rcv-maine-c process=build/rcv/maine/process.wasm ;;
esac
lake env .lake/build/bin/a64-rcv emit $out
tests/baremetal/a64-loadcheck.sh $out/$image.img
tests/axioms.sh tests/TestSupport/A64/$theorems.lean $out
for d; do
  for f in $d/*.rcv; do
    $native $f >$out/native
    build/tools/leanexe-wasmtime-host --stdin-file $f --stdout-file $out/wasi --stderr-file $out/wasi.err \
      --control-file $out/control run $process
    cmp $out/native $out/wasi
    echo 'wasi-exit 0' | cmp - $out/control
    cmp /dev/null $out/wasi.err
    python3 -c 'import struct, sys; sys.stdout.buffer.write(struct.pack("<Q", int(sys.argv[1])))' \
      $(stat -c %s $f) >$out/input
    cat $f >>$out/input
    TIMEOUT=600 tests/baremetal/qemu.sh virt -monitor none -chardev file,id=u0,path=$out/uart,input-path=$out/input \
      -serial chardev:u0 -kernel $out/$image.img </dev/null
    { cat $out/native; printf '\0'; } | cmp - $out/uart
  done
done
