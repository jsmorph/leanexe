# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Resets an ESP32-C3 through its USB Serial/JTAG port PORT so that it boots from flash.  The
port's CDC-ACM interface takes the RTS and DTR lines as commands (ESP32-C3 Technical Reference
Manual, version 1.4, Table 30.3-2): RTS 0 and DTR 0 clear the download mode flag, and RTS 1 and
DTR 0 reset the chip.  The script clears both lines, sets RTS for 0.2 s, and clears it again, as
esptool's hard reset does.  Control requests reach the chip even when the port passes no data from
it.  Usage: esp32c3_reset.py PORT"""
import fcntl
import os
import struct
import sys
import termios
import time

fd = os.open(sys.argv[1], os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
try:
    fcntl.ioctl(fd, termios.TIOCMBIC, struct.pack("I", termios.TIOCM_RTS | termios.TIOCM_DTR))
    time.sleep(0.1)
    fcntl.ioctl(fd, termios.TIOCMBIS, struct.pack("I", termios.TIOCM_RTS))
    time.sleep(0.2)
    fcntl.ioctl(fd, termios.TIOCMBIC, struct.pack("I", termios.TIOCM_RTS))
finally:
    os.close(fd)
