#!/usr/bin/env bash
# Runs of the ESP32-C3 board's images, on the host with the board, for make esp32-board-TEST.  The
# images come from a host with Lean: make esp32-images writes NAME.bin and its SHA-256 in
# NAME.bin.sha256 to build/baremetal/rv32-esp32c3, and the two files go to the same place on the
# host with the board.  For TEST the script requires the image's SHA-256 to equal NAME.bin.sha256,
# writes the image at flash offset 0 with esptool 4.8.1 through uvx, whose output gives the chip's
# revision and MAC, requires revision v0.3 or later, which direct boot needs, resets the chip with
# esp32c3_reset.py, and plays the far end of UART0 at 115,200 baud against its Python reference:
#   echo          echo-esp32c3.bin, uart_echo.py --device at 115,200 baud
#   int           int-sram-esp32c3.bin, esp32c3_int.py with LINES lines, 120 unless set
#   pump-run, pump-burst, pump-invalid   pump-esp32c3.bin, esp32c3_pump.py in that mode
#   pump-bound    pump-bound-esp32c3.bin, esp32c3_pump.py bound
#   pumpwin       pumpwin-esp32c3.bin, esp32c3_pumpwin.py for CYCLES cycles, 400 unless set
# SEED, 1 unless set, seeds the integers and the pump's patterns.  The script backs up nothing: back
# up the board's flash once, before the first run, with esptool's read_flash.  ESP32_JTAG names the
# board's USB Serial/JTAG port and ESP32_UART the serial port wired to UART0, each by its name in
# /dev/serial/by-id.  The far end starts 2 s after the reset, when the ROM's boot messages are
# over and the program reads UART0, and for pumpwin 0.3 s after it, before the first cycle's line.
# Logs go to OUT, build/baremetal/rv32-esp32c3/board/TEST unless set.  With CAMERA naming a V4L2
# device, ffmpeg saves a frame of the board every FRAMES seconds, 20 unless set, and at the end in
# OUT, with the input options CAMERA_OPTS, for example "-input_format mjpeg -video_size 1280x960".
# A capture that takes more than 30 s fails, with SIGKILL 5 s later if SIGTERM does not end it, and
# the script then exits with status 1 after the far end.  A capture delays the host's reads of the
# serial port for about a second, which shows in the reply times.  On a host whose USB serial ports
# pass no data from the device after their first close until a reset of the USB device,
# JTAG_USBRESET and UART_USBRESET name the two devices for usbreset, for example by VID:PID, and the
# script resets each before its session.  Needs uv, and with CAMERA ffmpeg, and with JTAG_USBRESET
# or UART_USBRESET usbreset.
set -euo pipefail
test=$1
dir=build/baremetal/rv32-esp32c3
case $test in
  echo) name=echo-esp32c3 ;;
  int) name=int-sram-esp32c3 ;;
  pump-run | pump-burst | pump-invalid) name=pump-esp32c3 ;;
  pump-bound) name=pump-bound-esp32c3 ;;
  pumpwin) name=pumpwin-esp32c3 ;;
  *) echo "esp32c3-board.sh: TEST is echo, int, pump-run, pump-burst, pump-invalid, pump-bound," \
       "or pumpwin" >&2; exit 2 ;;
esac
: "${ESP32_JTAG:?names the USB Serial/JTAG port of the board in /dev/serial/by-id}"
: "${ESP32_UART:?names the serial port wired to UART0 in /dev/serial/by-id}"
out=${OUT:-$dir/board/$test}
mkdir -p "$out"
(cd $dir && sha256sum -c $name.bin.sha256)
usb_reset() {
  [ -z "${1:-}" ] || { usbreset "$1"; sleep 3; }
}
usb_reset "${JTAG_USBRESET:-}"
uvx --from esptool==4.8.1 esptool.py --port "$ESP32_JTAG" --before default_reset \
  --after hard_reset write_flash 0 $dir/$name.bin | tee "$out/esptool.log"
read -r major minor < <(sed -n 's/^Chip is .*(revision v\([0-9]*\)\.\([0-9]*\)).*/\1 \2/p' \
  "$out/esptool.log")
[ $((major * 100 + minor)) -ge 3 ] || {
  echo "esp32c3-board.sh: revision v$major.$minor is below v0.3, which direct boot needs" >&2
  exit 1
}
usb_reset "${UART_USBRESET:-}"
uv run tests/baremetal/esp32c3_reset.py "$ESP32_JTAG"
case $test in pumpwin) sleep 0.3 ;; *) sleep 2 ;; esac
frame() {
  timeout -k 5 30 ffmpeg -hide_banner -loglevel error -f v4l2 ${CAMERA_OPTS:-} -i "$CAMERA" \
    -vf 'select=gte(n\,4)' -frames:v 1 -y "$out/$1.jpg" < /dev/null ||
    { echo "esp32c3-board.sh: the capture of $1 failed" >&2; touch "$out/frame-failed"; }
}
frames() {
  local i=0 j
  while [ ! -e "$out/frames-stop" ]; do
    frame frame-$(printf %03d $i)
    i=$((i + 1))
    j=0
    while [ $j -lt ${FRAMES:-20} ] && [ ! -e "$out/frames-stop" ]; do sleep 1; j=$((j + 1)); done
  done
}
rm -f "$out/frame-failed" "$out/frames-stop"
[ -z "${CAMERA:-}" ] || { frames & cam=$!; }
seed=${SEED:-1}
status=0
case $test in
  echo) uv run tests/baremetal/uart_echo.py --device "$ESP32_UART" --baud 115200 || status=$? ;;
  int) uv run tests/baremetal/esp32c3_int.py "$ESP32_UART" ${LINES:-120} $seed "$out" ||
         status=$? ;;
  pump-*) uv run tests/baremetal/esp32c3_pump.py "$ESP32_UART" ${test#pump-} $seed "$out" ||
            status=$? ;;
  pumpwin) uv run tests/baremetal/esp32c3_pumpwin.py "$ESP32_UART" ${CYCLES:-400} "$out" ||
             status=$? ;;
esac
if [ -n "${CAMERA:-}" ]; then
  touch "$out/frames-stop"
  wait $cam
  rm "$out/frames-stop"
  frame frame-end
  [ ! -e "$out/frame-failed" ] || [ $status -ne 0 ] || status=1
fi
exit $status
