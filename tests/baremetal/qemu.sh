#!/usr/bin/env bash
# QEMU's machine MACHINE for AArch64, virt or a variant of it, with 1 GiB of RAM, no display, and the
# options given, under the accelerator ACCEL: tcg, the default, which emulates a Cortex-A57 with
# semihosting, through which the startup code's exit gives QEMU's exit status, or kvm, which runs
# the guest on this machine's AArch64 processor, where the startup code ends with PSCI SYSTEM_OFF.
# QEMU stops after TIMEOUT seconds, 120 unless set.
# Usage: tests/baremetal/qemu.sh MACHINE QEMU-OPTION...  Needs qemu-system-aarch64.
set -eu
case ${ACCEL:-tcg} in
  tcg) accel="-cpu cortex-a57 -semihosting-config enable=on,target=native" ;;
  kvm) accel="-accel kvm -cpu host" ;;
esac
exec timeout ${TIMEOUT:-120} qemu-system-aarch64 -M "$1" $accel -m 1G -display none "${@:2}"
