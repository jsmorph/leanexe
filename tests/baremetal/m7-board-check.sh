#!/usr/bin/env bash
# The kernel's check of the Cortex-M7 back end's Image of the step NAME for the NUCLEO-F767ZI:
# echo (usart3Tick), gateway (gwTickUsart3), area (the echo after the setup of CRC-32's area), crc
# (crcUsart3Tick), sha (shaUsart3Tick), sha-ovrdis (the same with initOvrdis), signed
# (sgUsart3Tick), delim (dlUsart3Tick), or bms (bmsTickUsart3).  m7-windows writes the Image that
# LeanExe/M7/Board.lean lays out, NAME.bin, with the addresses of main and of its loop's head in
# NAME.addr, and for area the area's bytes as the setup leaves them in area.expected.  The kernel
# checks the step's file module in the Image's directory, tests/TestSupport/M7/NucleoFile.lean,
# GwBoardFile.lean, AreaFile.lean, CrcBoardFile.lean, ShaBoardFile.lean, ShaOvrdisBoardFile.lean,
# SignedBoardFile.lean, DelimBoardFile.lean, or BmsBoardFile.lean: the file holds the Image's bytes,
# and the theorems hold of it.  tests/baremetal/m7-board.sh runs the Images on the board.
# Usage: tests/baremetal/m7-board-check.sh NAME
set -euo pipefail
out=build/baremetal/m7-board
mkdir -p $out
case $1 in
  echo) cmd=board file=NucleoFile ;;
  gateway) cmd=gateway-board file=GwBoardFile ;;
  area) cmd=area-board file=AreaFile expected=$out/area.expected ;;
  crc) cmd=crc-board file=CrcBoardFile ;;
  sha) cmd=sha-board file=ShaBoardFile ;;
  sha-ovrdis) cmd=sha-ovrdis-board file=ShaOvrdisBoardFile ;;
  signed) cmd=signed-board file=SignedBoardFile ;;
  delim) cmd=delim-board file=DelimBoardFile ;;
  bms) cmd=bms-board file=BmsBoardFile ;;
esac
lake env .lake/build/bin/m7-windows $cmd $out/$1.bin ${expected:-} >$out/$1.addr
tests/axioms.sh tests/TestSupport/M7/$file.lean $out
