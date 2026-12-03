"""Writes the Lean function `glyph` of a 5 x 7 BDF font for the characters 0x20 to 0x7E.

Usage: python3 bdf_glyphs.py FONT.bdf.  The function maps a character to its five columns, column
0 in the low byte, each column's bit 0 the top row, the order of an SSD1306 page byte, and it
chooses among the 95 glyphs by a balanced tree of comparisons."""
import sys

def glyphs(path):
    out, enc, bbx, rows, inbits = {}, None, None, [], False
    for line in open(path):
        f = line.split()
        if not f:
            continue
        if f[0] == "ENCODING":
            enc = int(f[1])
        elif f[0] == "BBX":
            bbx = tuple(int(x) for x in f[1:5])
        elif f[0] == "BITMAP":
            inbits, rows = True, []
        elif f[0] == "ENDCHAR":
            inbits = False
            if enc is not None and 0x20 <= enc <= 0x7E:
                w, h, xo, yo = bbx
                cols = [0] * 5
                bottom = 5 - yo
                for i, r in enumerate(rows):
                    y = bottom - (h - 1) + i
                    bits = int(r, 16)
                    nb = 4 * len(r)
                    for x in range(w):
                        if bits >> (nb - 1 - x) & 1:
                            cx = xo + x
                            if not (0 <= cx < 5 and 0 <= y < 7):
                                sys.exit(f"glyph {enc:#x} leaves the 5 x 7 cell")
                            cols[cx] |= 1 << y
                out[enc] = sum(c << (8 * i) for i, c in enumerate(cols))
        elif inbits:
            rows.append(f[0])
    return out

def tree(g, lo, hi, ind):
    if lo == hi:
        return f"{ind}0x{g[lo]:010X}"
    mid = (lo + hi + 1) // 2
    return (f"{ind}if c < 0x{mid:02X} then\n{tree(g, lo, mid - 1, ind + '  ')}\n"
            f"{ind}else\n{tree(g, mid, hi, ind + '  ')}")

g = glyphs(sys.argv[1])
missing = [c for c in range(0x20, 0x7F) if c not in g]
if missing:
    sys.exit(f"missing glyphs {missing}")
print("def glyph (c : UInt64) : UInt64 :=")
print(tree(g, 0x20, 0x7E, "  "))
