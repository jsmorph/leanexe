#!/usr/bin/env bash
# Runs of the NUCLEO-F767ZI's images through its ST-LINK, on the host with the board.  The images
# come from a host with Lean: make m7-board-NAME writes the Lean back end's IMAGE, NAME.bin, with
# the addresses of main and its loop's head in NAME.addr, make m7-board-dwt, m7-board-diag, and
# m7-board-cosim-image its measurement, diagnostic, and co-simulation images, and
# tests/baremetal/usart3.sh the C path's images.
#   run IMAGE KIND DEVICE   writes IMAGE to the flash at 0x08000000, reads the flash back, and
#                           requires its first bytes to be IMAGE's, resets the board with st-flash,
#                           and plays the far end of USART3 for KIND through the serial port DEVICE,
#                           the virtual COM port of the ST-LINK
#   nrst IMAGE KIND DEVICE  does what run does with the reset of baremetal/stlink_nrst.py, which
#                           sets the debug registers that a system reset keeps to their power-on
#                           values, leaves debug mode, and pulses NRST, followed by usbreset
#                           USBRESET when that is set; the BMS step's scenarios with a board reset
#                           use it too
#   host IMAGE KIND DEVICE  plays the far end alone, after a replug's power-on reset
#   measure IMAGE KIND DEVICE  does what run does for the measurement image IMAGE of KIND, echo,
#                           gateway, crc, sha, or bms, and reads its window table and boot log over
#                           SWD, which tests/baremetal/m7_dwt.py checks
#   diag IMAGE DEVICE       writes the diagnostic image and requires with uart_diag.py the state
#                           that st-flash's reset leaves, then three NRST resets with the debug
#                           registers at their power-on values and the start count rising by one
#   area-read IMAGE         writes area.bin and requires DTCM, read over SWD 2 s after the reset,
#                           to hold area.expected
#   measure-div IMAGE       writes div-dwt.bin and reads its records and boot log 3 s after the reset
#   cosim IMAGE             writes cosim.bin and reads, 3 s after the reset, the results that
#                           cosim.layout places, whose header must hold 0x600DCAFE and every case
# The far ends are tests/baremetal/uart_echo.py for echo and area, uart_crc.py, uart_sha.py,
# uart_sha.py --overrun for sha-ovrdis, uart_signed.py, uart_delim.py --overrun for delim,
# uart_bms.py for bms, uart_gateway.py for gateway over TICKS minutes, 1,440 unless set, of the
# minute series SERIES, and uart_report.py for the C path's guard and ldrd, whose fault report must
# begin with IMAGE's .report.  These two report at every start, so run and nrst reset the board 2 s
# after the far end starts.  When USBRESET is set, run, nrst, and measure reset the ST-LINK's USB
# device before the far end, since its serial port passes nothing after SWD access until then.
# After the far end, USART_ISR must have ORE clear for gateway, crc, sha, and signed, and USART_CR3
# OVRDIS set for sha-ovrdis, delim, and bms.  Each read over SWD attaches with st-flash --hot-plug.  The gateway's records and the BMS
# step's logs lie beside IMAGE, for make m7-board-compare and m7-board-replay on the host with Lean.
# Needs st-flash, uv, and with USBRESET usbreset.
set -euo pipefail
cmd=$1
image=$2
kind=${3:-}
p=${image%.bin}
case $cmd in
  run | nrst | measure | diag | area-read | measure-div | cosim)
    st-flash write $image 0x08000000
    st-flash read $p.readback 0x08000000 $(stat -c %s $image)
    cmp -n $(stat -c %s $image) $image $p.readback ;;
esac
case $cmd:$kind in
  *:guard | *:ldrd | host:*) ;;
  nrst:*) uv run baremetal/stlink_nrst.py ;;
  *) st-flash reset ;;
esac
case $cmd:$kind in
  run:* | nrst:* | measure:*)
    [ -z "${USBRESET:-}" ] || { usbreset $USBRESET; sleep 2; } ;;
esac
case $cmd in
  run | nrst | host | measure)
    device=$4
    case $kind in
      echo | area) uv run tests/baremetal/uart_echo.py --device $device ;;
      crc) uv run tests/baremetal/uart_crc.py --device $device ;;
      sha) uv run tests/baremetal/uart_sha.py --device $device ;;
      sha-ovrdis) uv run tests/baremetal/uart_sha.py --overrun --device $device ;;
      signed) uv run tests/baremetal/uart_signed.py --device $device ;;
      delim) uv run tests/baremetal/uart_delim.py --overrun --device $device ;;
      gateway) uv run tests/baremetal/uart_gateway.py --ticks ${TICKS:-1440} --device $device $SERIES $p.records ;;
      bms)
        case $cmd:${USBRESET:-} in
          nrst:) uv run tests/baremetal/uart_bms.py device --reset-command "uv run baremetal/stlink_nrst.py" $device $p ;;
          nrst:*)
            uv run tests/baremetal/uart_bms.py device --reopen \
              --reset-command "sh -c 'uv run baremetal/stlink_nrst.py && usbreset $USBRESET && sleep 2'" $device $p ;;
          *) uv run tests/baremetal/uart_bms.py device $device $p ;;
        esac ;;
      guard | ldrd)
        case $cmd in
          run) sleep 2 && st-flash reset ;;
          nrst) sleep 2 && uv run baremetal/stlink_nrst.py ;;
        esac &
        reset=$!
        uv run tests/baremetal/uart_report.py --device $device >$p.echo
        wait $reset
        cat $p.echo
        [ "$(head -c $(stat -c %s $p.report) $p.echo)" = "$(cat $p.report)" ] ;;
      *) exit 2 ;;
    esac
    case $cmd:$kind in
      *:gateway | *:crc | *:sha | *:signed)
        st-flash --hot-plug read $p.isr 0x4000481C 4
        isr=$(od -An -tu4 -N4 $p.isr)
        echo USART_ISR ORE $((isr >> 3 & 1))
        [ $((isr >> 3 & 1)) = 0 ] ;;
      *:sha-ovrdis | *:delim | *:bms)
        st-flash --hot-plug read $p.cr3 0x40004808 4
        cr3=$(od -An -tu4 -N4 $p.cr3)
        echo USART_CR3 OVRDIS $((cr3 >> 12 & 1))
        [ $((cr3 >> 12 & 1)) = 1 ] ;;
    esac ;;
esac
case $cmd in
  measure)
    case $3 in
      echo | bms) table=528 at=0x20000000 ;;
      gateway) table=2064 at=0x20000000 ;;
      crc) table=528 at=0x2001C000 ;;
      sha) table=2064 at=0x2001C000 ;;
    esac
    st-flash --hot-plug read $p.results $at $table
    st-flash --hot-plug read $p.bootlog 0x2001E000 264
    uv run tests/baremetal/m7_dwt.py bootlog $p.bootlog
    uv run tests/baremetal/m7_dwt.py $3 $p.results ;;
  diag)
    uv run tests/baremetal/uart_diag.py --device $3 --expect probe | tee $p.0.echo
    start=$(sed -n 's/^start \([0-9]*\) .*/\1/p' $p.0.echo)
    for i in 1 2 3; do
      uv run baremetal/stlink_nrst.py
      uv run tests/baremetal/uart_diag.py --device $3 --expect nrst --start $((start + i))
    done ;;
  area-read)
    sleep 2
    st-flash --hot-plug read $p.read 0x20000000 $(stat -c %s $p.expected)
    cmp $p.expected $p.read ;;
  measure-div)
    sleep 3
    st-flash --hot-plug read $p.results 0x20000000 8192
    st-flash --hot-plug read $p.bootlog 0x2001E000 264
    uv run tests/baremetal/m7_dwt.py bootlog $p.bootlog
    uv run tests/baremetal/m7_dwt.py div $p.results ;;
  cosim)
    sleep 3
    read -r at length < <(sed -n 's/^results \(0x[0-9a-f]*\) \([0-9]*\)$/\1 \2/p' $p.layout)
    st-flash --hot-plug read $p.results $at $length
    read -r magic saved _ count _ < <(od -An -tx4 -j 64 -N 16 $p.results)
    echo header 0x$magic, $((0x$saved)) of $((0x$count)) cases saved
    [ $magic = 600dcafe ] && [ $saved = $count ] ;;
esac
